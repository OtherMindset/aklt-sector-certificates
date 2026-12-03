import PDCert.Null
/-!
# Exact null vectors of `ρ B − C`, by keys (core Lean only)

`B = symOf Bz`, `C = symOf Cz` are read from lower triangles. A sparse integer matrix `V` is given by its
entries `(j, l, s)` (`V j l = s`, `s = ±1`), with `j` strictly increasing. For every column ("key") `m`
the checker proves `ρ ∑ s B i j = ∑ s C i j` for all rows `i`, the sums over the entries of key `m`.

For row `i` and an entry in column `j`, the value `B i j` sits in row `j` (position `i`) when `i ≤ j` and
in row `i` (position `j`) when `j < i`. The first is read through a cursor on row `j` that advances by one
each row. The second would need row `i` read again for every key; instead the entries below the diagonal of
the columns `j` of `V` are given as data, cut into chunks of rows ("segments", one per column and chunk):

* `t1OK` (one check per chunk of rows): the segments are the matrix entries (one pass over each row);
* `t2OK` (one check per key): `ρ ∑ s B i j = ∑ s C i j` for every row, cursors on rows `j` above the
  diagonal and on the segments below it.

Hot loops are written with recursors (`List.rec`, `Nat.rec`, `Bool.rec`, `Int.rec`, `Option.rec`) and
explicit `Nat` operations, which the kernel evaluates several times faster than compiled pattern matching
and `Int` arithmetic; sums are kept as pairs of `Nat`s.
-/

namespace PDCert.NullK
open PDCert PDCert.SoundS PDCert.Null PDCert.Link

noncomputable section

theorem nsome {α : Type} {r : α} (h : (none : Option α) = some r) : False := by cases h
theorem ftrue (h : false = true) : False := by cases h

/-- Lists related elementwise. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a : α} {b : β} {l1 : List α} {l2 : List β} : R a b → F2 R l1 l2 → F2 R (a :: l1) (b :: l2)

theorem F2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l1 : List α} {l2 : List β}, F2 R l1 l2 → F2 S l1 l2
  | _, _, F2.nil => F2.nil
  | _, _, F2.cons hab t => F2.cons (h _ _ hab) (F2.imp h t)

theorem F2.mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, F2 R l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, R x y
  | _, _, F2.nil, y, hy => by simp at hy
  | _, _, F2.cons hab t, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨x, hx, hr⟩ := F2.mem_right t y hy; exact ⟨x, by simp [hx], hr⟩

theorem F2.map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (hR : ∀ a b, R a b → g b = f a) :
    ∀ {l1 : List α} {l2 : List β}, F2 R l1 l2 → l2.map g = l1.map f
  | _, _, F2.nil => rfl
  | _, _, F2.cons hab t => by rw [List.map_cons, List.map_cons, hR _ _ hab, F2.map_eq hR t]

theorem beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b
theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

/-! ### Primitives -/

def andB (a b : Bool) : Bool := Bool.rec false b a

theorem andB_true : ∀ {a b : Bool}, andB a b = true → a = true ∧ b = true := by
  intro a b; cases a <;> cases b <;> decide

def intEq (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a

theorem intEq_eq : ∀ {a b : Int}, intEq a b = true → a = b
  | .ofNat m, .ofNat n, h => by
    have h' : Nat.beq m n = true := h
    rw [Nat.beq_eq] at h'; rw [h']
  | .negSucc m, .negSucc n, h => by
    have h' : Nat.beq m n = true := h
    rw [Nat.beq_eq] at h'; rw [h']
  | .ofNat _, .negSucc _, h => (ftrue (h : false = true)).elim
  | .negSucc _, .ofNat _, h => (ftrue (h : false = true)).elim

def hd (l : List Int) : Int := List.rec (motive := fun _ => Int) 0 (fun x _ _ => x) l
def tl {α : Type} (l : List α) : List α := List.rec (motive := fun _ => List α) [] (fun _ xs _ => xs) l
def hdL (l : List (List Int)) : List Int := List.rec (motive := fun _ => List Int) [] (fun x _ _ => x) l

theorem hd_drop (l : List Int) : ∀ p, hd (l.drop p) = l.getD p 0 := by
  induction l with
  | nil => intro p; simp [hd]
  | cons x xs ih => intro p; cases p with
    | zero => rfl
    | succ p => simp only [List.drop_succ_cons, List.getD_cons_succ]; exact ih p

theorem hdL_drop (l : List (List Int)) : ∀ p, hdL (l.drop p) = l.getD p [] := by
  induction l with
  | nil => intro p; simp [hdL]
  | cons x xs ih => intro p; cases p with
    | zero => rfl
    | succ p => simp only [List.drop_succ_cons, List.getD_cons_succ]; exact ih p

theorem tl_drop {α : Type} (l : List α) : ∀ p, tl (l.drop p) = l.drop (p + 1) := by
  induction l with
  | nil => intro p; simp [tl]
  | cons x xs ih => intro p; cases p with
    | zero => rfl
    | succ p => simp only [List.drop_succ_cons]; exact ih p

theorem drop_getD_cons {α : Type} (d : α) : ∀ (l : List α) (p : Nat), p < l.length →
    l.drop p = l.getD p d :: l.drop (p + 1)
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp
  | x :: xs, p + 1, h => by
    simp only [List.drop_succ_cons, List.getD_cons_succ]
    exact drop_getD_cons d xs p (by simp at h; omega)

/-- Drop, by explicit `Nat` operations. -/
def dropN {α : Type} (n : Nat) (l : List α) : List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x xs ih m => Bool.rec (ih (Nat.sub m 1)) (x :: xs) (Nat.beq m 0)) l n

theorem dropN_eq {α : Type} : ∀ (l : List α) (n : Nat), dropN n l = l.drop n
  | [], n => by cases n <;> rfl
  | x :: xs, 0 => rfl
  | x :: xs, n + 1 => by
    have e : dropN (n + 1) (x :: xs) = dropN n xs := rfl
    rw [e, dropN_eq xs n]; rfl

/-! ### Column segments -/

/-- The entries `M i j` of column `j`, for the rows `i` with `a ≤ i < e` and `j < i`. -/
def colSeg (M : List (List Int)) (j a e : Nat) : List Int :=
  (List.range' (max a (j + 1)) (e - max a (j + 1))).map (fun i => (M.getD i []).getD j 0)

theorem colSeg_self (M : List (List Int)) (j a : Nat) : colSeg M j a a = [] := by
  simp only [colSeg]
  rw [show a - max a (j + 1) = 0 by omega]; rfl

theorem colSeg_succ (M : List (List Int)) (j a i : Nat) (h : a ≤ i) :
    colSeg M j a (i + 1) = colSeg M j a i ++ (if j < i then [(M.getD i []).getD j 0] else []) := by
  simp only [colSeg]
  by_cases hj : j < i
  · rw [if_pos hj, show i + 1 - max a (j + 1) = (i - max a (j + 1)) + 1 by omega, List.range'_concat,
      List.map_append]
    congr 2
    simp only [List.map_cons, List.map_nil]
    rw [show max a (j + 1) + 1 * (i - max a (j + 1)) = i by omega]
  · rw [if_neg hj, show i + 1 - max a (j + 1) = 0 by omega, show i - max a (j + 1) = 0 by omega]; rfl

theorem colSeg_cons (M : List (List Int)) (j i e : Nat) (he : i < e) (hj : j < i) :
    colSeg M j i e = (M.getD i []).getD j 0 :: colSeg M j (i + 1) e := by
  simp only [colSeg]
  rw [show max i (j + 1) = i by omega, show max (i + 1) (j + 1) = i + 1 by omega,
    show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem colSeg_skip (M : List (List Int)) (j i e : Nat) (hj : i ≤ j) :
    colSeg M j i e = colSeg M j (i + 1) e := by
  simp only [colSeg]
  rw [show max i (j + 1) = j + 1 by omega, show max (i + 1) (j + 1) = j + 1 by omega]

/-! ### T1: the segments of one chunk of rows -/

/-- `(j, sb, sc)`: column `j`, its segments in `B` and `C`. -/
abbrev SegJ := Nat × List Int × List Int

/-- Check the heads of column `c` against the row's entries `b` (and `hd rC`), drop them, prepend to `res`. -/
def segHit (b : Int) (rC : List Int) (c : SegJ) (res : Option (List SegJ)) : Option (List SegJ) :=
  List.rec (motive := fun _ => Option (List SegJ)) none
    (fun x xs _ => List.rec (motive := fun _ => Option (List SegJ)) none
      (fun y ys _ => Bool.rec none
          (Option.rec (motive := fun (_ : Option (List SegJ)) => Option (List SegJ)) none (fun r => some ((c.1, xs, ys) :: r)) res)
          (andB (intEq x b) (intEq y (hd rC))))
      c.2.2)
    c.2.1

/-- One position `p` of a row: `b` the entry, `rest` the rest of the row, `ih` the walk of `rest`. -/
def segCons (b : Int) (rest : List Int) (ih : Nat → List Int → List SegJ → Option (List SegJ))
    (p : Nat) (rC : List Int) (cs : List SegJ) : Option (List SegJ) :=
  List.rec (motive := fun _ => Option (List SegJ)) (some cs)
    (fun _ _ _ => List.rec (motive := fun _ => Option (List SegJ)) (some [])
      (fun c cs' _ => Bool.rec (ih (Nat.add p 1) (tl rC) (c :: cs'))
        (segHit b rC c (ih (Nat.add p 1) (tl rC) cs')) (Nat.beq p c.1))
      cs)
    rest

/-- Walk a row (`B` entries from position `p`, the same positions of `C` in `rC`) up to, not including,
its last entry (the diagonal), consuming the segment heads of the columns met on the way. -/
def segRow (rB : List Int) : Nat → List Int → List SegJ → Option (List SegJ) :=
  List.rec (motive := fun _ => Nat → List Int → List SegJ → Option (List SegJ))
    (fun _ _ _ => none) (fun b rest ih => segCons b rest ih) rB

theorem segRow_last (b : Int) (p : Nat) (rC : List Int) (cs : List SegJ) : segRow [b] p rC cs = some cs := rfl

theorem segRow_nilc (b b' : Int) (r : List Int) (p : Nat) (rC : List Int) :
    segRow (b :: b' :: r) p rC [] = some [] := rfl

theorem segRow_cons (b b' : Int) (r : List Int) (p : Nat) (rC : List Int) (c : SegJ) (cs : List SegJ) :
    segRow (b :: b' :: r) p rC (c :: cs) = Bool.rec (segRow (b' :: r) (p + 1) (tl rC) (c :: cs))
      (segHit b rC c (segRow (b' :: r) (p + 1) (tl rC) cs)) (Nat.beq p c.1) := rfl

theorem segHit_some {b : Int} {rC : List Int} {c : SegJ} {res : Option (List SegJ)} {r : List SegJ}
    (h : segHit b rC c res = some r) :
    ∃ xs ys r', c.2.1 = b :: xs ∧ c.2.2 = hd rC :: ys ∧ res = some r' ∧ r = (c.1, xs, ys) :: r' := by
  obtain ⟨j, sb, sc⟩ := c
  cases sb with
  | nil => exact (nsome (h : (none : Option _) = some r)).elim
  | cons x xs =>
    cases sc with
    | nil => exact (nsome (h : (none : Option _) = some r)).elim
    | cons y ys =>
      have e : segHit b rC (j, x :: xs, y :: ys) res = Bool.rec none
          (Option.rec (motive := fun (_ : Option (List SegJ)) => Option (List SegJ)) none (fun r => some ((j, xs, ys) :: r)) res)
          (andB (intEq x b) (intEq y (hd rC))) := rfl
      rw [e] at h
      generalize hB : andB (intEq x b) (intEq y (hd rC)) = B at h
      cases B with
      | false => exact (nsome (h : (none : Option _) = some r)).elim
      | true =>
        obtain ⟨h1, h2⟩ := andB_true hB
        cases res with
        | none => exact (nsome (h : (none : Option _) = some r)).elim
        | some r' =>
          have h' : some ((j, xs, ys) :: r') = some r := h
          refine ⟨xs, ys, r', ?_, ?_, rfl, (Option.some.inj h').symm⟩
          · rw [intEq_eq h1]
          · rw [intEq_eq h2]

/-- What one row does to the columns: `c'` is `c` with its heads dropped if `c.1 < i`, else `c`. -/
def RowRel (rowB rowC : List Int) (i : Nat) (c c' : SegJ) : Prop :=
  c'.1 = c.1 ∧ (c.1 < i → c.2.1 = rowB.getD c.1 0 :: c'.2.1 ∧ c.2.2 = rowC.getD c.1 0 :: c'.2.2) ∧
    (i ≤ c.1 → c'.2 = c.2)

theorem forall2_refl_of {α : Type} {R : α → α → Prop} : ∀ (l : List α), (∀ x ∈ l, R x x) → F2 R l l
  | [], _ => F2.nil
  | x :: xs, h => F2.cons (h x (by simp)) (forall2_refl_of xs (fun y hy => h y (by simp [hy])))

theorem segRow_sound (rowB rowC : List Int) (i : Nat) (hl : rowB.length = i + 1) :
    ∀ (d p : Nat) (cs cs' : List SegJ), i - p = d → p ≤ i → (cs.map (·.1)).Pairwise (· < ·) →
      (∀ c ∈ cs, p ≤ c.1) → segRow (rowB.drop p) p (rowC.drop p) cs = some cs' →
      F2 (RowRel rowB rowC i) cs cs'
  | 0, p, cs, cs', hd0, hpi, _, hp, h => by
    have hpe : p = i := by omega
    subst hpe
    rw [drop_getD_cons 0 rowB p (by omega), show rowB.drop (p + 1) = [] by
      apply List.eq_nil_of_length_eq_zero; simp; omega, segRow_last] at h
    cases h
    exact forall2_refl_of cs (fun c hc => ⟨rfl, fun h' => absurd h' (by have := hp c hc; omega), fun _ => rfl⟩)
  | d + 1, p, cs, cs', hd0, hpi, hs, hp, h => by
    have hpl : p < i := by omega
    rw [drop_getD_cons 0 rowB p (by omega), drop_getD_cons 0 rowB (p + 1) (by omega)] at h
    cases cs with
    | nil =>
      rw [segRow_nilc] at h; cases h; exact F2.nil
    | cons c cs =>
      rw [segRow_cons, ← drop_getD_cons 0 rowB (p + 1) (by omega), tl_drop] at h
      have hs' := List.pairwise_cons.mp (by simpa using hs : (c.1 :: cs.map (·.1)).Pairwise (· < ·))
      have hgt : ∀ c' ∈ cs, c.1 < c'.1 := fun c' hc' => hs'.1 c'.1 (List.mem_map_of_mem hc')
      generalize hb : Nat.beq p c.1 = B at h
      cases B with
      | false =>
        have hne : p ≠ c.1 := by intro he; rw [he, Nat.beq_refl] at hb; cases hb
        have hc1 : p + 1 ≤ c.1 := by have := hp c (by simp); omega
        exact segRow_sound rowB rowC i hl d (p + 1) (c :: cs) cs' (by omega) (by omega) hs
          (fun c' hc' => by
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact hc1
            · have := hgt c' hc'; omega) h
      | true =>
        have hpe : p = c.1 := Nat.eq_of_beq_eq_true hb
        obtain ⟨xs, ys, r', h1, h2, h3, h4⟩ := segHit_some h
        subst h4
        have ih := segRow_sound rowB rowC i hl d (p + 1) cs r' (by omega) (by omega) hs'.2
          (fun c' hc' => by have := hgt c' hc'; omega) h3
        refine F2.cons ⟨rfl, fun _ => ?_, fun h' => absurd h' (by omega)⟩ ih
        rw [h1, h2, hd_drop, ← hpe]
        exact ⟨rfl, rfl⟩

/-- All segments used up. -/
def allNil (cs : List SegJ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => List.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) ih (fun _ _ _ => false) c.2.2) (fun _ _ _ => false) c.2.1) cs

theorem allNil_sound : ∀ (cs : List SegJ), allNil cs = true → ∀ c ∈ cs, c.2.1 = [] ∧ c.2.2 = []
  | [], _, c, hc => by simp at hc
  | (j, sb, sc) :: cs, h, c, hc => by
    cases sb with
    | cons _ _ => exact (ftrue (h : false = true)).elim
    | nil =>
      cases sc with
      | cons _ _ => exact (ftrue (h : false = true)).elim
      | nil =>
        have h' : allNil cs = true := h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨rfl, rfl⟩
        · exact allNil_sound cs h' c hc

/-- The next `cnt` rows (`R`, `RC`). -/
def t1loop (cnt : Nat) : List (List Int) → List (List Int) → List SegJ → Bool :=
  Nat.rec (motive := fun _ => List (List Int) → List (List Int) → List SegJ → Bool)
    (fun _ _ cs => allNil cs)
    (fun _ ih R RC cs => Option.rec (motive := fun (_ : Option (List SegJ)) => Bool) false (fun cs' => ih (tl R) (tl RC) cs')
       (segRow (hdL R) 0 (hdL RC) cs))
    cnt

/-- **T1**: the segments `cs` of the rows `a, …, a + cnt − 1`. -/
def t1OK (Bz Cz : List (List Int)) (a cnt : Nat) (cs : List SegJ) : Bool :=
  andB (incr (cs.map (·.1))) (t1loop cnt (dropN a Bz) (dropN a Cz) cs)

/-- The invariant of `t1loop`: `c0` (given) is the part already passed (rows `a … i−1`) followed by `c`. -/
def SegInv (Bz Cz : List (List Int)) (a i : Nat) (c0 c : SegJ) : Prop :=
  c.1 = c0.1 ∧ c0.2.1 = colSeg Bz c0.1 a i ++ c.2.1 ∧ c0.2.2 = colSeg Cz c0.1 a i ++ c.2.2

theorem forall2_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hT : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l1 : List α} {l2 : List β} {l3 : List γ}, F2 R l1 l2 → F2 S l2 l3 → F2 T l1 l3
  | _, _, _, F2.nil, F2.nil => F2.nil
  | _, _, _, F2.cons h1 t1, F2.cons h2 t2 => F2.cons (hT _ _ _ h1 h2) (forall2_comp hT t1 t2)

theorem forall2_map_fst {R : SegJ → SegJ → Prop} (hR : ∀ c c', R c c' → c'.1 = c.1) :
    ∀ {l1 l2 : List SegJ}, F2 R l1 l2 → l2.map (·.1) = l1.map (·.1)
  | _, _, F2.nil => rfl
  | _, _, F2.cons h t => by rw [List.map_cons, List.map_cons, hR _ _ h, forall2_map_fst hR t]

theorem forall2_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, F2 R l1 l2 → ∀ x ∈ l1, ∃ y ∈ l2, R x y
  | _, _, F2.nil, x, hx => by simp at hx
  | _, _, F2.cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by simp, h⟩
    · obtain ⟨y, hy, hr⟩ := forall2_mem_left t x hx; exact ⟨y, by simp [hy], hr⟩

theorem t1loop_sound (Bz Cz : List (List Int)) (n a : Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1) :
    ∀ (cnt i : Nat) (cs0 cs : List SegJ), i + cnt ≤ n → a ≤ i → (cs.map (·.1)).Pairwise (· < ·) →
      F2 (SegInv Bz Cz a i) cs0 cs → t1loop cnt (Bz.drop i) (Cz.drop i) cs = true →
      ∀ c0 ∈ cs0, c0.2.1 = colSeg Bz c0.1 a (i + cnt) ∧ c0.2.2 = colSeg Cz c0.1 a (i + cnt)
  | 0, i, cs0, cs, _, _, _, hinv, h, c0, hc0 => by
    have hn := allNil_sound cs h
    obtain ⟨c, hc, h1, h2, h3⟩ := forall2_mem_left hinv c0 hc0
    obtain ⟨e1, e2⟩ := hn c hc
    rw [e1, List.append_nil] at h2; rw [e2, List.append_nil] at h3
    exact ⟨h2, h3⟩
  | cnt + 1, i, cs0, cs, hn, hai, hs, hinv, h, c0, hc0 => by
    have e : t1loop (cnt + 1) (Bz.drop i) (Cz.drop i) cs = Option.rec (motive := fun (_ : Option (List SegJ)) => Bool) false
        (fun cs' => t1loop cnt (tl (Bz.drop i)) (tl (Cz.drop i)) cs') (segRow (hdL (Bz.drop i)) 0 (hdL (Cz.drop i)) cs) := rfl
    rw [e, tl_drop, tl_drop, hdL_drop, hdL_drop] at h
    generalize hr : segRow (Bz.getD i []) 0 (Cz.getD i []) cs = res at h
    cases res with
    | none => exact (ftrue (h : false = true)).elim
    | some cs' =>
      have h' : t1loop cnt (Bz.drop (i + 1)) (Cz.drop (i + 1)) cs' = true := h
      have hrel := segRow_sound (Bz.getD i []) (Cz.getD i []) i (hB i (by omega)) i 0 cs cs' (by omega)
        (Nat.zero_le _) hs (fun _ _ => Nat.zero_le _) (by simpa using hr)
      have hinv' : F2 (SegInv Bz Cz a (i + 1)) cs0 cs' := by
        refine forall2_comp (fun c0 c c' (h1 : SegInv Bz Cz a i c0 c) (h2 : RowRel _ _ i c c') => ?_) hinv hrel
        obtain ⟨a1, a2, a3⟩ := h1
        obtain ⟨b1, b2, b3⟩ := h2
        refine ⟨by rw [b1, a1], ?_, ?_⟩
        · rw [colSeg_succ Bz c0.1 a i hai, a2]
          by_cases hj : c.1 < i
          · rw [if_pos (by rw [← a1]; exact hj), (b2 hj).1, a1]; simp
          · rw [if_neg (by rw [← a1]; exact hj), b3 (by omega)]; simp
        · rw [colSeg_succ Cz c0.1 a i hai, a3]
          by_cases hj : c.1 < i
          · rw [if_pos (by rw [← a1]; exact hj), (b2 hj).2, a1]; simp
          · rw [if_neg (by rw [← a1]; exact hj), b3 (by omega)]; simp
      have hs' : (cs'.map (·.1)).Pairwise (· < ·) := by
        rw [forall2_map_fst (fun c c' (hc : RowRel _ _ i c c') => hc.1) hrel]; exact hs
      have := t1loop_sound Bz Cz n a hB cnt (i + 1) cs0 cs' (by omega) (by omega) hs' hinv' h' c0 hc0
      rwa [show i + 1 + cnt = i + (cnt + 1) by omega] at this

/-- **T1 soundness.** -/
theorem t1_sound (Bz Cz : List (List Int)) (n a cnt : Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hn : a + cnt ≤ n) (cs : List SegJ) (h : t1OK Bz Cz a cnt cs = true) :
    ∀ c ∈ cs, c.2.1 = colSeg Bz c.1 a (a + cnt) ∧ c.2.2 = colSeg Cz c.1 a (a + cnt) := by
  obtain ⟨h1, h2⟩ := andB_true h
  rw [dropN_eq, dropN_eq] at h2
  exact t1loop_sound Bz Cz n a hB cnt a cs cs hn (Nat.le_refl _) (incr_pairwise _ h1)
    (forall2_refl_of cs (fun c _ => ⟨rfl, by rw [colSeg_self]; rfl, by rw [colSeg_self]; rfl⟩)) h2

/-! ### T2: one key -/

/-- `±1` as read by the checker: `ofNat _ ↦ 1`, `negSucc _ ↦ -1`. -/
def sg (s : Int) : Int := Int.rec (motive := fun _ => Int) (fun _ => 1) (fun _ => -1) s

/-- `∑ sg s · f j` over the entries. -/
def wsum (f : Nat → Int) : List Ent → Int
  | [] => 0
  | e :: E => sg e.2.2 * f e.1 + wsum f E

/-- Add `sg s · x` to `(P, N)`, which stands for `P − N`. -/
def addS (s x : Int) (P N : Nat) : Nat × Nat :=
  Int.rec (motive := fun _ => Nat × Nat)
    (fun _ => Int.rec (motive := fun _ => Nat × Nat) (fun a => (Nat.add P a, N)) (fun a => (P, Nat.add N (Nat.add a 1))) x)
    (fun _ => Int.rec (motive := fun _ => Nat × Nat) (fun a => (P, Nat.add N a)) (fun a => (Nat.add P (Nat.add a 1), N)) x)
    s

theorem addS_spec (s x : Int) (P N : Nat) :
    ((addS s x P N).1 : Int) - (addS s x P N).2 = (P : Int) - N + sg s * x := by
  cases s with
  | ofNat k =>
    cases x with
    | ofNat a =>
      show ((P + a : Nat) : Int) - (N : Int) = (P : Int) - N + 1 * (a : Int)
      push_cast; omega
    | negSucc a =>
      show ((P : Nat) : Int) - ((N + (a + 1) : Nat) : Int) = (P : Int) - N + 1 * Int.negSucc a
      rw [Int.negSucc_eq]; push_cast; omega
  | negSucc k =>
    cases x with
    | ofNat a =>
      show ((P : Nat) : Int) - ((N + a : Nat) : Int) = (P : Int) - N + (-1) * (a : Int)
      push_cast; omega
    | negSucc a =>
      show ((P + (a + 1) : Nat) : Int) - (N : Int) = (P : Int) - N + (-1) * Int.negSucc a
      rw [Int.negSucc_eq]; push_cast; omega

/-- A cursor: the entry `(j, l, s)`; row `j` of `Bz`, `Cz` from position `i` on; the rest of the segments. -/
abbrev Cur := Ent × List Int × List Int × List Int × List Int

/-- The value at the current row and the advanced cursor. -/
def curVal (u : Cur) : Int × Int × Cur :=
  List.rec (motive := fun _ => Int × Int × Cur)
    (hd u.2.2.2.1, hd u.2.2.2.2, (u.1, [], tl u.2.2.1, tl u.2.2.2.1, tl u.2.2.2.2))
    (fun x xs _ => (x, hd u.2.2.1, (u.1, xs, tl u.2.2.1, u.2.2.2.1, u.2.2.2.2)))
    u.2.1

/-- Fold one cursor's value into the sums. -/
def rowAdd (s : Int) (v : Int × Int × Cur) (r : Nat × Nat × Nat × Nat × List Cur) :
    Nat × Nat × Nat × Nat × List Cur :=
  (fun pb pc => (pb.1, pb.2, pc.1, pc.2, v.2.2 :: r.2.2.2.2))
    (addS s v.1 r.1 r.2.1) (addS s v.2.1 r.2.2.1 r.2.2.2.1)

/-- The sums `(PB, NB, PC, NC)` of a row and the advanced cursors. -/
def rowSum (us : List Cur) : Nat × Nat × Nat × Nat × List Cur :=
  List.rec (motive := fun _ => Nat × Nat × Nat × Nat × List Cur) (0, 0, 0, 0, [])
    (fun u _ ih => rowAdd u.1.2.2 (curVal u) ih) us

theorem rowSum_nil : rowSum [] = (0, 0, 0, 0, []) := rfl
theorem rowSum_cons (u : Cur) (us : List Cur) : rowSum (u :: us) = rowAdd u.1.2.2 (curVal u) (rowSum us) := rfl

/-- `ρ (PB − NB) = PC − NC`. -/
def rowOK (rho : Nat) (r : Nat × Nat × Nat × Nat × List Cur) : Bool :=
  Nat.beq (Nat.add (Nat.mul rho r.1) r.2.2.2.1) (Nat.add (Nat.mul rho r.2.1) r.2.2.1)

def t2row (rho : Nat) (r : Nat × Nat × Nat × Nat × List Cur) (ih : List Cur → Option (List Cur)) : Option (List Cur) :=
  Bool.rec none (ih r.2.2.2.2) (rowOK rho r)

/-- The next `cnt` rows. -/
def t2rows (rho cnt : Nat) : List Cur → Option (List Cur) :=
  Nat.rec (motive := fun _ => List Cur → Option (List Cur)) (fun us => some us)
    (fun _ ih us => t2row rho (rowSum us) ih) cnt

/-- Load the segments of a chunk into the cursors (matching columns `j`). -/
def gload (cs : List SegJ) : List Cur → Option (List Cur) :=
  List.rec (motive := fun _ => List Cur → Option (List Cur))
    (fun us => List.rec (motive := fun _ => Option (List Cur)) (some []) (fun _ _ _ => none) us)
    (fun c _ ih us => List.rec (motive := fun _ => Option (List Cur)) (some [])
       (fun u us' _ => Bool.rec (ih (u :: us'))
          (Option.rec (motive := fun (_ : Option (List Cur)) => Option (List Cur)) none
            (fun r => some ((u.1, u.2.1, u.2.2.1, c.2.1, c.2.2) :: r)) (ih us'))
          (Nat.beq u.1.1 c.1))
       us)
    cs

/-- All chunks `(a, cnt, segments)`. -/
def t2chunks (rho : Nat) (chs : List (Nat × Nat × List SegJ)) : List Cur → Bool :=
  List.rec (motive := fun _ => List Cur → Bool) (fun _ => true)
    (fun ch _ ih us => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false
        (fun us1 => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false ih (t2rows rho ch.2.1 us1))
        (gload ch.2.2 us))
    chs

/-- The entries of key `m`. -/
def keyF (m : Nat) (E : List Ent) : List Ent :=
  List.rec (motive := fun _ => List Ent) [] (fun e _ ih => Bool.rec ih (e :: ih) (Nat.beq e.2.1 m)) E

/-- `picks`, by explicit `Nat` operations. -/
def picksF {α : Type} (p : Nat) (row : List α) (js : List Nat) : List α :=
  List.rec (motive := fun _ => Nat → List Nat → List α) (fun _ _ => [])
    (fun x _ ih q ks => List.rec (motive := fun _ => List α) []
      (fun k ks' _ => Bool.rec (ih (Nat.add q 1) (k :: ks')) (x :: ih (Nat.add q 1) ks') (Nat.beq q k)) ks)
    row p js

theorem picksF_eq {α : Type} : ∀ (row : List α) (p : Nat) (js : List Nat), picksF p row js = picks p row js
  | [], p, js => by cases js <;> rfl
  | x :: xs, p, [] => rfl
  | x :: xs, p, k :: ks => by
    have e : picksF p (x :: xs) (k :: ks) = Bool.rec (picksF (p + 1) xs (k :: ks)) (x :: picksF (p + 1) xs ks)
        (Nat.beq p k) := rfl
    rw [e]
    by_cases h : p = k
    · subst h; rw [Nat.beq_refl]
      simp only [picks, ↓reduceIte]; rw [picksF_eq xs (p + 1) ks]
    · rw [beq_f h]; simp only [picks, if_neg h]; exact picksF_eq xs (p + 1) (k :: ks)

def mkCurs : List Ent → List (List Int) → List (List Int) → Option (List Cur)
  | [], [], [] => some []
  | e :: es, rb :: rbs, rc :: rcs => (mkCurs es rbs rcs).map ((e, rb, rc, [], []) :: ·)
  | _, _, _ => none

/-- **T2** for key `m`. -/
def t2OK (rho m : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ)) : Bool :=
  Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunks rho chs)
    (mkCurs (keyF m E) (picksF 0 Bz ((keyF m E).map (·.1))) (picksF 0 Cz ((keyF m E).map (·.1))))

/-! #### Soundness of T2 -/

/-- Upper cursors at row `i`. -/
def UpInv (Bz Cz : List (List Int)) (i : Nat) (u : Cur) : Prop :=
  u.2.1 = (Bz.getD u.1.1 []).drop i ∧ u.2.2.1 = (Cz.getD u.1.1 []).drop i

/-- All cursors at row `i` of a chunk ending at row `e`. -/
def CurInv (Bz Cz : List (List Int)) (i e : Nat) (u : Cur) : Prop :=
  UpInv Bz Cz i u ∧ u.2.2.2.1 = colSeg Bz u.1.1 i e ∧ u.2.2.2.2 = colSeg Cz u.1.1 i e

theorem curVal_sound (Bz Cz : List (List Int)) (n i e : Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (u : Cur) (hu : CurInv Bz Cz i e u) (hj : u.1.1 < n) (hie : i < e) :
    (curVal u).1 = symOf Bz i u.1.1 ∧ (curVal u).2.1 = symOf Cz i u.1.1 ∧ (curVal u).2.2.1 = u.1 ∧
      CurInv Bz Cz (i + 1) e (curVal u).2.2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  obtain ⟨⟨j, l, s⟩, ub, uc, lb, lc⟩ := u
  simp only at h1 h2 h3 h4 hj ⊢
  have hlen := hB j hj
  by_cases hij : i ≤ j
  · rw [drop_getD_cons 0 _ i (by omega)] at h1
    subst h1
    have hc : curVal ((j, l, s), (Bz.getD j []).getD i 0 :: (Bz.getD j []).drop (i + 1), uc, lb, lc) =
        ((Bz.getD j []).getD i 0, hd uc, ((j, l, s), (Bz.getD j []).drop (i + 1), tl uc, lb, lc)) := rfl
    rw [hc]
    have sB : symOf Bz i j = (Bz.getD j []).getD i 0 := by
      unfold symOf
      by_cases hji : j ≤ i
      · have : i = j := by omega
        subst this; rw [if_pos hji]
      · rw [if_neg hji]
    have sC : symOf Cz i j = (Cz.getD j []).getD i 0 := by
      unfold symOf
      by_cases hji : j ≤ i
      · have : i = j := by omega
        subst this; rw [if_pos hji]
      · rw [if_neg hji]
    refine ⟨sB.symm, ?_, rfl, ⟨rfl, ?_⟩, ?_, ?_⟩
    · show hd uc = symOf Cz i j
      rw [h2, hd_drop, sC]
    · show tl uc = (Cz.getD j []).drop (i + 1)
      rw [h2, tl_drop]
    · show lb = colSeg Bz j (i + 1) e
      rw [h3, colSeg_skip Bz j i e hij]
    · show lc = colSeg Cz j (i + 1) e
      rw [h4, colSeg_skip Cz j i e hij]
  · have hnil : (Bz.getD j []).drop i = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    rw [hnil] at h1; subst h1
    have hc : curVal ((j, l, s), [], uc, lb, lc) = (hd lb, hd lc, ((j, l, s), [], tl uc, tl lb, tl lc)) := rfl
    rw [hc]
    have sB : symOf Bz i j = (Bz.getD i []).getD j 0 := by unfold symOf; rw [if_pos (show j ≤ i by omega)]
    have sC : symOf Cz i j = (Cz.getD i []).getD j 0 := by unfold symOf; rw [if_pos (show j ≤ i by omega)]
    refine ⟨?_, ?_, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
    · show hd lb = symOf Bz i j
      rw [h3, colSeg_cons Bz j i e hie (by omega), sB]; rfl
    · show hd lc = symOf Cz i j
      rw [h4, colSeg_cons Cz j i e hie (by omega), sC]; rfl
    · show [] = (Bz.getD j []).drop (i + 1)
      symm; apply List.eq_nil_of_length_eq_zero; rw [List.length_drop]; omega
    · show tl uc = (Cz.getD j []).drop (i + 1)
      rw [h2, tl_drop]
    · show tl lb = colSeg Bz j (i + 1) e
      rw [h3, colSeg_cons Bz j i e hie (by omega)]; rfl
    · show tl lc = colSeg Cz j (i + 1) e
      rw [h4, colSeg_cons Cz j i e hie (by omega)]; rfl

theorem rowSum_sound (Bz Cz : List (List Int)) (n i e : Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hie : i < e) : ∀ (us : List Cur), (∀ u ∈ us, CurInv Bz Cz i e u ∧ u.1.1 < n) →
      ((rowSum us).1 : Int) - (rowSum us).2.1 = wsum (symOf Bz i) (us.map (·.1)) ∧
      ((rowSum us).2.2.1 : Int) - (rowSum us).2.2.2.1 = wsum (symOf Cz i) (us.map (·.1)) ∧
      (rowSum us).2.2.2.2.map (·.1) = us.map (·.1) ∧
      ∀ u ∈ (rowSum us).2.2.2.2, CurInv Bz Cz (i + 1) e u ∧ u.1.1 < n
  | [], _ => by
    rw [rowSum_nil]
    exact ⟨by simp [wsum], by simp [wsum], rfl, fun u hu => by simp at hu⟩
  | u :: us, hus => by
    obtain ⟨i1, i2, i3, i4⟩ := rowSum_sound Bz Cz n i e hB hie us (fun v hv => hus v (by simp [hv]))
    obtain ⟨hu, hjn⟩ := hus u (by simp)
    obtain ⟨v1, v2, v3, v4⟩ := curVal_sound Bz Cz n i e hB u hu hjn hie
    rw [rowSum_cons]
    simp only [rowAdd, List.map_cons, wsum]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [addS_spec, i1, v1]; omega
    · rw [addS_spec, i2, v2]; omega
    · rw [v3, i3]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨v4, by rw [v3]; exact hjn⟩
      · exact i4 w hw

theorem rowOK_sound (rho : Nat) (r : Nat × Nat × Nat × Nat × List Cur) (h : rowOK rho r = true) :
    (rho : Int) * ((r.1 : Int) - r.2.1) = (r.2.2.1 : Int) - r.2.2.2.1 := by
  have h' : rho * r.1 + r.2.2.2.1 = rho * r.2.1 + r.2.2.1 := Nat.eq_of_beq_eq_true h
  have h'' : ((rho * r.1 + r.2.2.2.1 : Nat) : Int) = ((rho * r.2.1 + r.2.2.1 : Nat) : Int) := by rw [h']
  push_cast at h''
  rw [Int.mul_sub]; omega

theorem t2rows_sound (Bz Cz : List (List Int)) (n e rho : Nat) (EK : List Ent)
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1) :
    ∀ (cnt i : Nat) (us us' : List Cur), i + cnt ≤ e → (∀ u ∈ us, CurInv Bz Cz i e u ∧ u.1.1 < n) →
      us.map (·.1) = EK → t2rows rho cnt us = some us' →
      (∀ i', i ≤ i' → i' < i + cnt → (rho : Int) * wsum (symOf Bz i') EK = wsum (symOf Cz i') EK) ∧
      (∀ u ∈ us', CurInv Bz Cz (i + cnt) e u ∧ u.1.1 < n) ∧ us'.map (·.1) = EK
  | 0, i, us, us', _, hus, hk, h => by
    have h' : some us = some us' := h
    cases h'
    exact ⟨fun i' h1 h2 => absurd h2 (by omega), hus, hk⟩
  | cnt + 1, i, us, us', hle, hus, hk, h => by
    have e1 : t2rows rho (cnt + 1) us = t2row rho (rowSum us) (t2rows rho cnt) := rfl
    have e2 : t2row rho (rowSum us) (t2rows rho cnt) = Bool.rec none (t2rows rho cnt (rowSum us).2.2.2.2)
        (rowOK rho (rowSum us)) := rfl
    rw [e1, e2] at h
    obtain ⟨r1, r2, r3, r4⟩ := rowSum_sound Bz Cz n i e hB (by omega) us hus
    generalize hb : rowOK rho (rowSum us) = B at h
    cases B with
    | false => exact (nsome (h : (none : Option _) = some us')).elim
    | true =>
      have h' : t2rows rho cnt (rowSum us).2.2.2.2 = some us' := h
      have hrow := rowOK_sound rho (rowSum us) hb
      obtain ⟨q1, q2, q3⟩ := t2rows_sound Bz Cz n e rho EK hB cnt (i + 1) _ us' (by omega) r4 (by rw [r3, hk]) h'
      refine ⟨fun i' h1 h2 => ?_, by rw [show i + (cnt + 1) = i + 1 + cnt by omega]; exact q2, q3⟩
      by_cases hi : i' = i
      · subst hi; rw [← hk, ← r1, ← r2]; exact hrow
      · exact q1 i' (by omega) (by omega)

theorem gload_sound : ∀ (cs : List SegJ) (us us' : List Cur), gload cs us = some us' →
    F2 (fun u u' => u'.1 = u.1 ∧ u'.2.1 = u.2.1 ∧ u'.2.2.1 = u.2.2.1 ∧
      ∃ c ∈ cs, c.1 = u.1.1 ∧ u'.2.2.2.1 = c.2.1 ∧ u'.2.2.2.2 = c.2.2) us us'
  | [], [], us', h => by
    have h' : some [] = some us' := h
    cases h'; exact F2.nil
  | [], _ :: _, us', h => (nsome (h : (none : Option _) = some us')).elim
  | c :: cs, [], us', h => by
    have h' : some [] = some us' := h
    cases h'; exact F2.nil
  | c :: cs, u :: us, us', h => by
    have e : gload (c :: cs) (u :: us) = Bool.rec (gload cs (u :: us))
        (Option.rec (motive := fun (_ : Option (List Cur)) => Option (List Cur)) none
          (fun r => some ((u.1, u.2.1, u.2.2.1, c.2.1, c.2.2) :: r)) (gload cs us)) (Nat.beq u.1.1 c.1) := rfl
    rw [e] at h
    generalize hb : Nat.beq u.1.1 c.1 = B at h
    have mono : ∀ {vs vs' : List Cur}, F2 (fun u u' => u'.1 = u.1 ∧ u'.2.1 = u.2.1 ∧ u'.2.2.1 = u.2.2.1 ∧
        ∃ c ∈ cs, c.1 = u.1.1 ∧ u'.2.2.2.1 = c.2.1 ∧ u'.2.2.2.2 = c.2.2) vs vs' →
        F2 (fun u u' => u'.1 = u.1 ∧ u'.2.1 = u.2.1 ∧ u'.2.2.1 = u.2.2.1 ∧
        ∃ c' ∈ c :: cs, c'.1 = u.1.1 ∧ u'.2.2.2.1 = c'.2.1 ∧ u'.2.2.2.2 = c'.2.2) vs vs' := by
      intro vs vs' hf
      exact F2.imp (fun a b ⟨p1, p2, p3, c', hc', p4⟩ => ⟨p1, p2, p3, c', by simp [hc'], p4⟩) hf
    cases B with
    | false => exact mono (gload_sound cs (u :: us) us' h)
    | true =>
      generalize hr : gload cs us = res at h
      cases res with
      | none => exact (nsome (h : (none : Option _) = some us')).elim
      | some r =>
        have h' : some ((u.1, u.2.1, u.2.2.1, c.2.1, c.2.2) :: r) = some us' := h
        cases h'
        have hj : u.1.1 = c.1 := by simpa [Nat.beq_eq] using hb
        exact F2.cons ⟨rfl, rfl, rfl, c, by simp, hj.symm, rfl, rfl⟩ (mono (gload_sound cs us r hr))

/-- Consecutive chunks from row `i` to row `n`. -/
def chAdj : Nat → Nat → List (Nat × Nat × List SegJ) → Bool
  | i, n, [] => Nat.beq i n
  | i, n, ch :: chs => Nat.beq ch.1 i && chAdj (i + ch.2.1) n chs

theorem t2chunks_sound (Bz Cz : List (List Int)) (n rho : Nat) (EK : List Ent)
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1) :
    ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat) (us : List Cur),
      chAdj i n chs = true →
      (∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧ c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1)) →
      (∀ u ∈ us, UpInv Bz Cz i u ∧ u.1.1 < n) → us.map (·.1) = EK → t2chunks rho chs us = true →
      ∀ i', i ≤ i' → i' < n → (rho : Int) * wsum (symOf Bz i') EK = wsum (symOf Cz i') EK
  | [], i, us, hadj, _, _, _, _, i', h1, h2 => by
    have : i = n := Nat.eq_of_beq_eq_true hadj
    omega
  | ch :: chs, i, us, hadj, hT1, hus, hk, h, i', h1, h2 => by
    simp only [chAdj, Bool.and_eq_true] at hadj
    obtain ⟨ha, hadj'⟩ := hadj
    have ha' : ch.1 = i := Nat.eq_of_beq_eq_true ha
    have e : t2chunks rho (ch :: chs) us = Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false
        (fun us1 => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunks rho chs) (t2rows rho ch.2.1 us1))
        (gload ch.2.2 us) := rfl
    rw [e] at h
    generalize hg : gload ch.2.2 us = g at h
    cases g with
    | none => exact (ftrue (h : false = true)).elim
    | some us1 =>
      have hrel := gload_sound ch.2.2 us us1 hg
      have h0 : Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunks rho chs)
          (t2rows rho ch.2.1 us1) = true := h
      clear h
      generalize hr : t2rows rho ch.2.1 us1 = rr at h0
      cases rr with
      | none => exact (ftrue (h0 : false = true)).elim
      | some us2 =>
        have h' : t2chunks rho chs us2 = true := h0
        -- the loaded cursors satisfy the chunk invariant
        have hinv : ∀ u ∈ us1, CurInv Bz Cz i (i + ch.2.1) u ∧ u.1.1 < n := by
          intro u' hu'
          obtain ⟨u, hu, q1, q2, q3, c, hc, q4, q5, q6⟩ := F2.mem_right hrel u' hu'
          obtain ⟨⟨w1, w2⟩, wn⟩ := hus u hu
          obtain ⟨s1, s2⟩ := hT1 ch (by simp) c hc
          rw [ha'] at s1 s2
          refine ⟨⟨⟨by rw [q2, w1, q1], by rw [q3, w2, q1]⟩, ?_, ?_⟩, by rw [q1]; exact wn⟩
          · rw [q5, s1, q4, q1]
          · rw [q6, s2, q4, q1]
        have hk1 : us1.map (·.1) = EK := by
          rw [← hk]; exact F2.map_eq (fun a b hab => hab.1) hrel
        obtain ⟨p1, p2, p3⟩ := t2rows_sound Bz Cz n (i + ch.2.1) rho EK hB ch.2.1 i us1 us2 (by omega) hinv hk1 hr
        by_cases hi : i' < i + ch.2.1
        · exact p1 i' h1 hi
        · exact t2chunks_sound Bz Cz n rho EK hB chs (i + ch.2.1) us2 hadj'
            (fun ch' hch' => hT1 ch' (by simp [hch'])) (fun u hu => ⟨(p2 u hu).1.1, (p2 u hu).2⟩) p3 h' i' (by omega) h2

theorem keyF_eq (m : Nat) : ∀ E : List Ent, keyF m E = E.filter (fun e => Nat.beq e.2.1 m)
  | [] => rfl
  | e :: E => by
    have h : keyF m (e :: E) = Bool.rec (keyF m E) (e :: keyF m E) (Nat.beq e.2.1 m) := rfl
    rw [h, keyF_eq m E]
    cases hb : Nat.beq e.2.1 m <;> simp [hb]

theorem mkCurs_sound : ∀ (es : List Ent) (rbs rcs : List (List Int)) (us : List Cur), mkCurs es rbs rcs = some us →
    rbs.length = es.length ∧ rcs.length = es.length ∧ us = (es.zip (rbs.zip rcs)).map (fun x => (x.1, x.2.1, x.2.2, [], []))
  | [], [], [], us, h => by simp [mkCurs] at h; subst h; simp
  | e :: es, rb :: rbs, rc :: rcs, us, h => by
    simp only [mkCurs] at h
    cases hm : mkCurs es rbs rcs with
    | none => rw [hm] at h; simp at h
    | some r =>
      rw [hm] at h
      simp only [Option.map, Option.some.injEq] at h
      obtain ⟨l1, l2, l3⟩ := mkCurs_sound es rbs rcs r hm
      subst h; simp [l1, l2, l3]
  | [], _ :: _, _, us, h => by simp [mkCurs] at h
  | [], [], _ :: _, us, h => by simp [mkCurs] at h
  | _ :: _, [], _, us, h => by simp [mkCurs] at h
  | _ :: _, _ :: _, [], us, h => by simp [mkCurs] at h

/-- **T2 soundness**, for key `m`. -/
theorem t2_sound (rho m n : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ))
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hE : (E.map (·.1)).Pairwise (· < ·)) (hEn : ∀ e ∈ E, e.1 < n)
    (hadj : chAdj 0 n chs = true)
    (hT1 : ∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧ c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1))
    (h : t2OK rho m E Bz Cz chs = true) :
    ∀ i, i < n → (rho : Int) * wsum (symOf Bz i) (keyF m E) = wsum (symOf Cz i) (keyF m E) := by
  have hsub : (keyF m E).Sublist E := by rw [keyF_eq]; exact List.filter_sublist
  have hKs : ((keyF m E).map (·.1)).Pairwise (· < ·) := List.Pairwise.sublist (hsub.map _) hE
  have hKn : ∀ e ∈ keyF m E, e.1 < n := fun e he => hEn e (hsub.subset he)
  unfold t2OK at h
  rw [picksF_eq, picksF_eq] at h
  generalize hm : mkCurs (keyF m E) (picks 0 Bz ((keyF m E).map (·.1))) (picks 0 Cz ((keyF m E).map (·.1))) = mc at h
  cases mc with
  | none => exact (ftrue (h : false = true)).elim
  | some us =>
    have h' : t2chunks rho chs us = true := h
    obtain ⟨l1, l2, hus⟩ := mkCurs_sound _ _ _ us hm
    have pB := picks_spec ([] : List Int) 0 Bz _ hKs (fun _ _ => Nat.zero_le _) (by rw [l1, List.length_map])
    have pC := picks_spec ([] : List Int) 0 Cz _ hKs (fun _ _ => Nat.zero_le _) (by rw [l2, List.length_map])
    simp only [Nat.sub_zero] at pB pC
    rw [pB, pC] at hus
    have hus' : us = (keyF m E).map (fun e => (e, Bz.getD e.1 [], Cz.getD e.1 [], ([] : List Int), ([] : List Int))) := by
      rw [hus]
      generalize keyF m E = K
      induction K with
      | nil => rfl
      | cons e K ih => simp only [List.map_cons, List.zip_cons_cons, Nat.sub_zero]; rw [ih]
    have hk : us.map (·.1) = keyF m E := by
      rw [hus']
      generalize keyF m E = K
      induction K with
      | nil => rfl
      | cons e K ih => rw [List.map_cons, List.map_cons, ih]
    refine fun i hi => t2chunks_sound Bz Cz n rho (keyF m E) hB chs 0 us hadj hT1 ?_ hk h' i (Nat.zero_le _) hi
    intro u hu
    rw [hus'] at hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact ⟨⟨by simp, by simp⟩, hKn e he⟩

/-! ### All keys -/

/-- Every sign is `±1`. -/
def unitOK : List Ent → Bool
  | [] => true
  | e :: E => (e.2.2 == 1 || e.2.2 == -1) && unitOK E

theorem unitOK_sound : ∀ E : List Ent, unitOK E = true → ∀ e ∈ E, sg e.2.2 = e.2.2
  | [], _, e, he => by simp at he
  | e :: E, h, e', he => by
    simp only [unitOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp he with rfl | he
    · rcases h.1 with h1 | h1 <;> rw [h1] <;> rfl
    · exact unitOK_sound E h.2 e' he

theorem esum_keyF (m : Nat) (f : Nat → Int) : ∀ E : List Ent, (∀ e ∈ E, sg e.2.2 = e.2.2) →
    esum m f E = wsum f (keyF m E)
  | [], _ => rfl
  | e :: E, hu => by
    have h : keyF m (e :: E) = Bool.rec (keyF m E) (e :: keyF m E) (Nat.beq e.2.1 m) := rfl
    rw [h]
    simp only [esum]
    rw [esum_keyF m f E (fun e' he' => hu e' (by simp [he']))]
    by_cases he : e.2.1 = m
    · rw [if_pos he, beq_t he]
      show _ = sg e.2.2 * f e.1 + wsum f (keyF m E)
      rw [hu e (by simp)]
    · rw [if_neg he, beq_f he]
      show 0 + _ = _
      rw [Int.zero_add]

theorem esum_lin (m : Nat) (rho : Int) (f g : Nat → Int) : ∀ E : List Ent,
    esum m (fun j => rho * f j - g j) E = rho * esum m f E - esum m g E
  | [] => by simp [esum]
  | e :: E => by
    simp only [esum]
    rw [esum_lin m rho f g E]
    by_cases he : e.2.1 = m
    · simp only [if_pos he]
      rw [Int.mul_sub e.2.2 (rho * f e.1) (g e.1), Int.mul_left_comm e.2.2 rho (f e.1), Int.mul_add rho]; omega
    · simp only [if_neg he, Int.zero_add]

/-- **The null vectors**, from T1 for every chunk and T2 for every key. -/
theorem null_of_keys (rho k n : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ))
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hE : (E.map (·.1)).Pairwise (· < ·)) (hEn : ∀ e ∈ E, e.1 < n) (hunit : unitOK E = true)
    (hadj : chAdj 0 n chs = true)
    (hT1 : ∀ ch ∈ chs, t1OK Bz Cz ch.1 ch.2.1 ch.2.2 = true)
    (hkeys : ∀ m, m < k → t2OK rho m E Bz Cz chs = true) :
    ∀ i, i < n → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) E = 0 := by
  have hT1' : ∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧
      c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1) := by
    -- every chunk ends at or before row `n`
    have hend : ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat), chAdj i n chs = true →
        ∀ ch ∈ chs, ch.1 + ch.2.1 ≤ n := by
      intro chs
      induction chs with
      | nil => intro i _ ch hch; simp at hch
      | cons ch chs ih =>
        intro i ha ch' hch'
        simp only [chAdj, Bool.and_eq_true] at ha
        have ha1 : ch.1 = i := Nat.eq_of_beq_eq_true ha.1
        have hrest : ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat), chAdj i n chs = true → i ≤ n := by
          intro chs
          induction chs with
          | nil => intro i h; have := Nat.eq_of_beq_eq_true h; omega
          | cons c cs ih2 =>
            intro i h
            simp only [chAdj, Bool.and_eq_true] at h
            have := ih2 _ h.2; omega
        rcases List.mem_cons.mp hch' with rfl | hch'
        · have := hrest chs _ ha.2; omega
        · exact ih _ ha.2 ch' hch'
    intro ch hch
    exact t1_sound Bz Cz n ch.1 ch.2.1 hB (hend chs 0 hadj ch hch) ch.2.2 (hT1 ch hch)
  intro i hi m hm
  have hu := unitOK_sound E hunit
  rw [esum_lin, esum_keyF m _ E hu, esum_keyF m _ E hu,
    t2_sound rho m n E Bz Cz chs hB hE hEn hadj hT1' (hkeys m hm) i hi]
  omega

/-! ### Row lengths from the link -/

theorem catLB_rows (k w beta g tq tc kap : Nat) (V : List Nat) :
    ∀ (chs : List LChunk) (ch0 : LChunk),
      (∀ ch ∈ ch0 :: chs, lchunkOK k w beta g tq tc kap ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg V = true) →
      ladj (ch0 :: chs) = true →
      (catLB (ch0 :: chs)).length = (catLM (ch0 :: chs)).length ∧
      ∀ r, r < (catLB (ch0 :: chs)).length → ((catLB (ch0 :: chs)).getD r []).length = ch0.a + r + 1
  | [], ch0, hok, _ => by
    have h := hok ch0 (by simp)
    simp only [lchunkOK, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hM, hB⟩, hC⟩, hU⟩, hBl⟩, hCl⟩, hp⟩, hr⟩ := h
    simp only [catLB, catLM, List.append_nil]
    exact ⟨hBl, rowsShape_getD ch0.a ch0.Bs hB⟩
  | ch1 :: chs, ch0, hok, hl => by
    simp only [ladj, Bool.and_eq_true, Nat.beq_eq] at hl
    obtain ⟨ha, hl'⟩ := hl
    have h := hok ch0 (by simp)
    simp only [lchunkOK, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hM, hB⟩, hC⟩, hU⟩, hBl⟩, hCl⟩, hp⟩, hr⟩ := h
    obtain ⟨r1, r2⟩ := catLB_rows k w beta g tq tc kap V chs ch1 (fun ch hch => hok ch (List.mem_cons_of_mem _ hch)) hl'
    have e1 : catLB (ch0 :: ch1 :: chs) = ch0.Bs ++ catLB (ch1 :: chs) := rfl
    have e2 : catLM (ch0 :: ch1 :: chs) = ch0.M ++ catLM (ch1 :: chs) := rfl
    rw [e1, e2]
    refine ⟨by simp [r1, hBl], fun r hr' => ?_⟩
    by_cases hra : r < ch0.Bs.length
    · rw [getD_append_l _ _ _ _ hra]; exact rowsShape_getD ch0.a ch0.Bs hB r hra
    · rw [getD_append_r _ _ _ _ (by omega), r2 _ (by simp at hr'; omega), ha]
      omega

end

end PDCert.NullK
