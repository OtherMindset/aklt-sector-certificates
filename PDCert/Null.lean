import PDCert.Link
/-!
# Exact null vectors of `ρ B − C` (core Lean only)

A sparse integer `n × k` matrix `V` is given by its entries `(j, l, s)` (`V j l = s`), listed in order
of strictly increasing row `j`. The checker verifies, row by row, that for every `i < n` and every
column `m < k`

  `∑_{(j, m, s)} s · (ρ · B i j − C i j) = 0`,

with `B = symOf Bz`, `C = symOf Cz` read from the lower triangles `Bz`, `Cz`. For a row `i` the entries
with `j ≤ i` are read off row `i` in one pass (`picks`); those with `j > i` come from row `j`, through a
cursor (the row dropped to position `i`) that advances by one each row.
-/

namespace PDCert.Null
open PDCert PDCert.SoundS

/-- An entry `(j, l, s)`: `V j l = s`. -/
abbrev Ent := Nat × Nat × Int

/-- `∑ s · f j` over the entries of column `m`. -/
def esum (m : Nat) (f : Nat → Int) : List Ent → Int
  | [] => 0
  | e :: E => (if e.2.1 = m then e.2.2 * f e.1 else 0) + esum m f E

/-- `ρ b − c`. -/
def nval (rho : Nat) (b c : Int) : Int := (rho : Int) * b - c

/-- Entries of `row` (its head at position `p`) at the strictly increasing positions `js`. -/
def picks {α : Type} : Nat → List α → List Nat → List α
  | _, _, [] => []
  | _, [], _ :: _ => []
  | p, x :: xs, j :: js => if p = j then x :: picks (p + 1) xs js else picks (p + 1) xs (j :: js)

/-- `addAt acc l v`: add `v` to entry `l` (by comparison and subtraction, not by matching on `l`). -/
def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | a :: as, n, v => if n = 0 then (a + v) :: as else a :: addAt as (n - 1) v

/-- `List.drop`, by recursion on the list. -/
def dropL {α : Type} : Nat → List α → List α
  | _, [] => []
  | n, x :: xs => if n = 0 then x :: xs else dropL (n - 1) xs

/-- Add `s · v` to slot `l`, for each entry `(j, l, s)` and value `v`. -/
def accum : List Int → List Ent → List Int → List Int
  | acc, e :: E, v :: vs => accum (addAt acc e.2.1 (e.2.2 * v)) E vs
  | acc, _, _ => acc

def allZero : List Int → Bool
  | [] => true
  | a :: as => (a == 0) && allZero as

def lowOf (i : Nat) (E : List Ent) : List Ent := E.filter (fun e => decide (e.1 ≤ i))
def upOf (i : Nat) (E : List Ent) : List Ent := E.filter (fun e => decide (i < e.1))

/-- Cursors at row `i`: for each entry with `j > i`, rows `j` of `Bz` and `Cz` dropped to position `i`. -/
def initCur (i : Nat) (E : List Ent) (Bz Cz : List (List Int)) : List (Ent × List Int × List Int) :=
  (upOf i E).map (fun e => (e, (Bz.getD e.1 []).drop i, (Cz.getD e.1 []).drop i))

/-- Values `ρ B i j − C i j` of row `i`, for the entries with `j ≤ i` (then those with `j > i`). -/
def rowVals (rho : Nat) (rowB rowC : List Int) (lowJ : List Nat) (cur : List (Ent × List Int × List Int)) : List Int :=
  List.zipWith (nval rho) (picks 0 rowB lowJ) (picks 0 rowC lowJ) ++
    cur.map (fun c => nval rho (c.2.1.headD 0) (c.2.2.headD 0))

def stepCur (i : Nat) (cur : List (Ent × List Int × List Int)) : List (Ent × List Int × List Int) :=
  (cur.filter (fun c => decide (i + 1 < c.1.1))).map (fun c => (c.1, c.2.1.tail, c.2.2.tail))

/-- Rows `i, …, i + cnt − 1`; `rowsB`, `rowsC` are the rows from `i` on. -/
def nrows (rho : Nat) (z : List Int) (E : List Ent) :
    Nat → List (List Int) → List (List Int) → Nat → List (Ent × List Int × List Int) → Bool
  | _, _, _, 0, _ => true
  | i, rB :: rsB, rC :: rsC, cnt + 1, cur =>
      (let low := lowOf i E
       let vals := rowVals rho rB rC (low.map (·.1)) cur
       Nat.beq vals.length (low.length + cur.length) &&
         allZero (accum z (low ++ cur.map (·.1)) vals)) &&
      nrows rho z E (i + 1) rsB rsC cnt (stepCur i cur)
  | _, _, _, _ + 1, _ => false

def mkCur (a : Nat) : List Ent → List (List Int) → List (List Int) → List (Ent × List Int × List Int)
  | e :: es, rb :: rbs, rc :: rcs => (e, dropL a rb, dropL a rc) :: mkCur a es rbs rcs
  | _, _, _ => []

/-- One chunk: rows `a, …, a + cnt − 1`. `z` is a list of `k` zeros. -/
def nchunkOK (rho k : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int)) (a cnt : Nat) : Bool :=
  let rowsB := dropL a Bz
  let rowsC := dropL a Cz
  let up := upOf a E
  let cur := mkCur a up (picks a rowsB (up.map (·.1))) (picks a rowsC (up.map (·.1)))
  Nat.beq z.length k && allZero z && Nat.beq cur.length up.length &&
    nrows rho z E a rowsB rowsC cnt cur

/-- Strictly increasing. -/
def incr : List Nat → Bool
  | a :: b :: r => Nat.blt a b && incr (b :: r)
  | _ => true

/-- Every entry has `j < n`, `l < k`, `s ≠ 0`; rows strictly increasing; every column `< k` occurs. -/
def suppOK (n k : Nat) (E : List Ent) : Bool :=
  incr (E.map (·.1)) && E.all (fun e => decide (e.1 < n) && decide (e.2.1 < k) && !(e.2.2 == 0)) &&
    (List.range k).all (fun m => E.any (fun e => e.2.1 == m))

/-! ### Soundness -/

theorem incr_pairwise : ∀ l : List Nat, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp
  | a :: b :: r, h => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := incr_pairwise (b :: r) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem picks_length_le {α : Type} : ∀ (p : Nat) (row : List α) (js : List Nat), (picks p row js).length ≤ js.length
  | _, _, [] => by simp [picks]
  | _, [], _ :: _ => by simp [picks]
  | p, x :: xs, j :: js => by
    unfold picks
    split
    · simp only [List.length_cons]; have := picks_length_le (p + 1) xs js; omega
    · have := picks_length_le (p + 1) xs (j :: js); simp only [List.length_cons] at this ⊢; omega

/-- If `picks` returned a value for every position, they are the entries at those positions. -/
theorem picks_spec {α : Type} (d : α) : ∀ (p : Nat) (row : List α) (js : List Nat), js.Pairwise (· < ·) →
    (∀ j ∈ js, p ≤ j) → (picks p row js).length = js.length → picks p row js = js.map (fun j => row.getD (j - p) d)
  | _, _, [], _, _, _ => by simp [picks]
  | _, [], _ :: _, _, _, h => by simp [picks] at h
  | p, x :: xs, j :: js, hs, hp, hl => by
    by_cases he : p = j
    · subst he
      simp only [picks, ↓reduceIte, List.length_cons] at hl ⊢
      have hl' : (picks (p + 1) xs js).length = js.length := by omega
      have hs' := List.pairwise_cons.mp hs
      rw [picks_spec d (p + 1) xs js hs'.2 (fun y hy => hs'.1 y hy) hl']
      simp only [List.map_cons, Nat.sub_self, List.getD_cons_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro y hy
      have := hs'.1 y hy
      rw [show y - p = (y - (p + 1)) + 1 by omega, List.getD_cons_succ]
    · simp only [picks] at hl ⊢
      rw [if_neg he] at hl ⊢
      have hj : p + 1 ≤ j := by have := hp j (by simp); omega
      rw [picks_spec d (p + 1) xs (j :: js) hs (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hj
        · have := List.rel_of_pairwise_cons hs hy; omega) hl]
      apply List.map_congr_left
      intro y hy
      have : p + 1 ≤ y := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hj
        · have := List.rel_of_pairwise_cons hs hy; omega
      rw [show y - p = (y - (p + 1)) + 1 by omega, List.getD_cons_succ]

theorem dropL_eq {α : Type} : ∀ (n : Nat) (l : List α), dropL n l = l.drop n
  | _, [] => by simp [dropL]
  | n, x :: xs => by
    unfold dropL
    by_cases h : n = 0
    · subst h; simp
    · rw [if_neg h, dropL_eq (n - 1) xs]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp

theorem drop_cons_eq {α : Type} (d : α) : ∀ (l : List α) (i : Nat) (r : α) (rs : List α), l.drop i = r :: rs →
    l.getD i d = r ∧ l.drop (i + 1) = rs
  | [], i, r, rs, h => by simp at h
  | x :: xs, 0, r, rs, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | x :: xs, i + 1, r, rs, h => by
    simp only [List.drop_succ_cons] at h
    obtain ⟨h1, h2⟩ := drop_cons_eq d xs i r rs h
    exact ⟨by simpa using h1, by simpa using h2⟩

theorem addAt_length : ∀ (acc : List Int) (l : Nat) (v : Int), (addAt acc l v).length = acc.length
  | [], _, _ => rfl
  | a :: as, n, v => by
    unfold addAt
    split
    · rfl
    · simp [addAt_length as (n - 1) v]

theorem addAt_getD : ∀ (acc : List Int) (l : Nat) (v : Int) (m : Nat), m < acc.length →
    (addAt acc l v).getD m 0 = acc.getD m 0 + (if l = m then v else 0)
  | [], _, _, _, h => by simp at h
  | a :: as, l, v, m, h => by
    unfold addAt
    by_cases hl : l = 0
    · subst hl
      cases m with
      | zero => simp
      | succ m => simp
    · rw [if_neg hl]
      cases m with
      | zero => simp [hl]
      | succ m =>
        simp only [List.getD_cons_succ]
        rw [addAt_getD as (l - 1) v m (by simp at h; omega)]
        by_cases hm : l = m + 1
        · subst hm; simp
        · have : l - 1 ≠ m := by omega
          simp [hm, this]

/-- `∑ s · h e` over the entries of column `m`. -/
def esumH (m : Nat) (h : Ent → Int) : List Ent → Int
  | [] => 0
  | e :: E => (if e.2.1 = m then e.2.2 * h e else 0) + esumH m h E

theorem accum_getD (h : Ent → Int) : ∀ (acc : List Int) (E : List Ent) (m : Nat), m < acc.length →
    (accum acc E (E.map h)).getD m 0 = acc.getD m 0 + esumH m h E
  | acc, [], m, _ => by simp [accum, esumH]
  | acc, e :: E, m, hm => by
    simp only [List.map_cons, accum, esumH]
    rw [accum_getD h (addAt acc e.2.1 (e.2.2 * h e)) E m (by rw [addAt_length]; exact hm),
      addAt_getD acc e.2.1 _ m hm]
    omega

theorem accum_length : ∀ (acc : List Int) (E : List Ent) (vs : List Int), (accum acc E vs).length = acc.length
  | acc, e :: E, v :: vs => by simp only [accum]; rw [accum_length _ E vs, addAt_length]
  | acc, [], _ => by simp [accum]
  | acc, _ :: _, [] => by simp [accum]

theorem allZero_getD : ∀ (acc : List Int), allZero acc = true → ∀ m, m < acc.length → acc.getD m 0 = 0
  | [], _, m, hm => by simp at hm
  | a :: as, h, m, hm => by
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    cases m with
    | zero => simpa using h.1
    | succ m => simpa using allZero_getD as h.2 m (by simp at hm; omega)

theorem esumH_append (m : Nat) (h : Ent → Int) : ∀ A B : List Ent, esumH m h (A ++ B) = esumH m h A + esumH m h B
  | [], B => by simp [esumH]
  | e :: A, B => by simp only [List.cons_append, esumH, esumH_append m h A B]; omega

theorem esumH_split (m i : Nat) (h : Ent → Int) : ∀ E : List Ent,
    esumH m h (lowOf i E) + esumH m h (upOf i E) = esumH m h E
  | [] => by simp [lowOf, upOf, esumH]
  | e :: E => by
    have ih := esumH_split m i h E
    unfold lowOf upOf at ih ⊢
    by_cases he : e.1 ≤ i
    · have hn : ¬ i < e.1 := by omega
      simp [he, hn, esumH]
      omega
    · have hn : i < e.1 := by omega
      simp [he, hn, esumH]
      omega

theorem esumH_eq_esum (m : Nat) (f : Nat → Int) : ∀ E : List Ent, esumH m (fun e => f e.1) E = esum m f E
  | [] => rfl
  | e :: E => by simp only [esumH, esum, esumH_eq_esum m f E]

theorem stepCur_initCur (i : Nat) (Bz Cz : List (List Int)) : ∀ E : List Ent,
    stepCur i (initCur i E Bz Cz) = initCur (i + 1) E Bz Cz
  | [] => by simp [stepCur, initCur, upOf]
  | e :: E => by
    have ih := stepCur_initCur i Bz Cz E
    unfold stepCur initCur upOf at ih ⊢
    by_cases h1 : i < e.1
    · by_cases h2 : i + 1 < e.1
      · simp only [List.filter_cons, h1, h2, decide_true, ↓reduceIte, List.map_cons, List.tail_drop]
        rw [ih]
      · simp only [List.filter_cons, h1, h2, decide_true, decide_false, ↓reduceIte, List.map_cons,
          Bool.false_eq_true]
        exact ih
    · have h2 : ¬ i + 1 < e.1 := by omega
      simp only [List.filter_cons, h1, h2, decide_false, ↓reduceIte, Bool.false_eq_true]
      exact ih

theorem headD_drop (l : List Int) (i : Nat) : (l.drop i).headD 0 = l.getD i 0 := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem initCur_fst (i : Nat) (E : List Ent) (Bz Cz : List (List Int)) :
    (initCur i E Bz Cz).map (·.1) = upOf i E := by
  simp [initCur, List.map_map, Function.comp_def]

/-- **One row.** -/
theorem row_sound (rho k : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int)) (i : Nat)
    (hzl : z.length = k) (hz0 : ∀ m, m < k → z.getD m 0 = 0)
    (hs : (E.map (·.1)).Pairwise (· < ·))
    (hlen : Nat.beq (rowVals rho (Bz.getD i []) (Cz.getD i []) ((lowOf i E).map (·.1)) (initCur i E Bz Cz)).length
      ((lowOf i E).length + (initCur i E Bz Cz).length) = true)
    (hz : allZero (accum z (lowOf i E ++ (initCur i E Bz Cz).map (·.1))
      (rowVals rho (Bz.getD i []) (Cz.getD i []) ((lowOf i E).map (·.1)) (initCur i E Bz Cz))) = true) :
    ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) E = 0 := by
  intro m hm
  have hsl : ((lowOf i E).map (·.1)).Pairwise (· < ·) :=
    hs.sublist ((List.filter_sublist).map _)
  rw [Nat.beq_eq] at hlen
  rw [initCur_fst] at hz
  generalize hrB : Bz.getD i [] = rowB at hlen hz
  generalize hrC : Cz.getD i [] = rowC at hlen hz
  have hpB := picks_length_le 0 rowB ((lowOf i E).map (·.1))
  have hpC := picks_length_le 0 rowC ((lowOf i E).map (·.1))
  simp only [rowVals, List.length_append, List.length_zipWith, List.length_map] at hlen
  have hB : (picks 0 rowB ((lowOf i E).map (·.1))).length = ((lowOf i E).map (·.1)).length := by
    simp only [List.length_map] at hpB hpC ⊢; omega
  have hC : (picks 0 rowC ((lowOf i E).map (·.1))).length = ((lowOf i E).map (·.1)).length := by
    simp only [List.length_map] at hpB hpC ⊢; omega
  have eB := picks_spec (0 : Int) 0 rowB _ hsl (fun _ _ => Nat.zero_le _) hB
  have eC := picks_spec (0 : Int) 0 rowC _ hsl (fun _ _ => Nat.zero_le _) hC
  let h : Ent → Int := fun e => nval rho (symOf Bz i e.1) (symOf Cz i e.1)
  have hv : rowVals rho rowB rowC ((lowOf i E).map (·.1)) (initCur i E Bz Cz) = (lowOf i E ++ upOf i E).map h := by
    unfold rowVals
    rw [eB, eC, List.map_append]
    congr 1
    · rw [List.zipWith_map, List.zipWith_self, List.map_map]
      apply List.map_congr_left
      intro e he
      have hle : e.1 ≤ i := by
        unfold lowOf at he; simpa using (List.mem_filter.mp he).2
      simp only [h, symOf, hle, ↓reduceIte, Nat.sub_zero, ← hrB, ← hrC, Function.comp_apply]
    · unfold initCur
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      have hlt : i < e.1 := by
        unfold upOf at he; simpa using (List.mem_filter.mp he).2
      have hn : ¬ e.1 ≤ i := by omega
      simp only [Function.comp, h, symOf, hn, ↓reduceIte, headD_drop]
  rw [hv] at hz
  have hacc := accum_getD h z (lowOf i E ++ upOf i E) m (by omega)
  have h0 := allZero_getD _ hz m (by rw [accum_length]; omega)
  rw [h0, esumH_append, esumH_split, hz0 m hm, Int.zero_add] at hacc
  rw [← esumH_eq_esum]
  have : (fun e : Ent => (rho : Int) * symOf Bz i e.1 - symOf Cz i e.1) = h := rfl
  rw [this]; omega

theorem nrows_sound (rho k : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int))
    (hzl : z.length = k) (hz0 : ∀ m, m < k → z.getD m 0 = 0)
    (hs : (E.map (·.1)).Pairwise (· < ·)) : ∀ (cnt i : Nat),
    nrows rho z E i (Bz.drop i) (Cz.drop i) cnt (initCur i E Bz Cz) = true →
    ∀ r, r < cnt → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz (i + r) j - symOf Cz (i + r) j) E = 0
  | 0, _, _, r, hr => by omega
  | cnt + 1, i, h, r, hr => by
    cases hB : Bz.drop i with
    | nil => rw [hB] at h; simp [nrows] at h
    | cons rB rsB =>
      cases hC : Cz.drop i with
      | nil => rw [hB, hC] at h; simp [nrows] at h
      | cons rC rsC =>
        obtain ⟨gB, tB⟩ := drop_cons_eq ([] : List Int) Bz i rB rsB hB
        obtain ⟨gC, tC⟩ := drop_cons_eq ([] : List Int) Cz i rC rsC hC
        rw [hB, hC] at h
        simp only [nrows, Bool.and_eq_true] at h
        obtain ⟨⟨hl, hz⟩, hrest⟩ := h
        cases r with
        | zero =>
          rw [← gB, ← gC] at hl hz
          simpa using row_sound rho k z E Bz Cz i hzl hz0 hs hl hz
        | succ r =>
          rw [stepCur_initCur, ← tB, ← tC] at hrest
          have := nrows_sound rho k z E Bz Cz hzl hz0 hs cnt (i + 1) hrest r (by omega)
          rwa [show i + 1 + r = i + (r + 1) by omega] at this

theorem mkCur_map (a : Nat) (g g' : Ent → List Int) : ∀ es : List Ent,
    mkCur a es (es.map g) (es.map g') = es.map (fun e => (e, dropL a (g e), dropL a (g' e)))
  | [] => by simp [mkCur]
  | e :: es => by simp [mkCur, mkCur_map a g g' es]

theorem mkCur_length (a : Nat) : ∀ (es : List Ent) (xs ys : List (List Int)),
    (mkCur a es xs ys).length ≤ xs.length ∧ (mkCur a es xs ys).length ≤ ys.length
  | e :: es, x :: xs, y :: ys => by
    have := mkCur_length a es xs ys; simp [mkCur]; omega
  | [], _, _ => by simp [mkCur]
  | _ :: _, [], _ => by simp [mkCur]
  | _ :: _, _ :: _, [] => by simp [mkCur]

theorem getD_drop_sub {α : Type} (l : List α) (a j : Nat) (d : α) (h : a ≤ j) :
    (l.drop a).getD (j - a) d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show a + (j - a) = j by omega]

/-- **One chunk.** -/
theorem nchunk_sound (rho k : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int)) (a cnt : Nat)
    (hs : (E.map (·.1)).Pairwise (· < ·)) (h : nchunkOK rho k z E Bz Cz a cnt = true) :
    ∀ r, r < cnt → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz (a + r) j - symOf Cz (a + r) j) E = 0 := by
  simp only [nchunkOK, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨hzl, hz⟩, hcl⟩, hn⟩ := h
  have hz0 : ∀ m, m < k → z.getD m 0 = 0 := fun m hm => allZero_getD z hz m (by omega)
  rw [dropL_eq, dropL_eq] at hn hcl
  -- the starting cursors are `initCur a`
  have hup : ((upOf a E).map (·.1)).Pairwise (· < ·) := hs.sublist ((List.filter_sublist).map _)
  have hge : ∀ j ∈ (upOf a E).map (·.1), a ≤ j := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    unfold upOf at he; have := (List.mem_filter.mp he).2; simp at this; omega
  obtain ⟨l1, l2⟩ := mkCur_length a (upOf a E) (picks a (Bz.drop a) ((upOf a E).map (·.1)))
    (picks a (Cz.drop a) ((upOf a E).map (·.1)))
  have p1 := picks_length_le a (Bz.drop a) ((upOf a E).map (·.1))
  have p2 := picks_length_le a (Cz.drop a) ((upOf a E).map (·.1))
  simp only [List.length_map] at p1 p2
  have eB := picks_spec ([] : List Int) a (Bz.drop a) _ hup hge (by simp only [List.length_map]; omega)
  have eC := picks_spec ([] : List Int) a (Cz.drop a) _ hup hge (by simp only [List.length_map]; omega)
  rw [eB, eC, List.map_map, List.map_map, mkCur_map] at hn
  have hcur : (upOf a E).map (fun e => (e, dropL a (((fun j => (Bz.drop a).getD (j - a) []) ∘ (·.1)) e),
      dropL a (((fun j => (Cz.drop a).getD (j - a) []) ∘ (·.1)) e))) = initCur a E Bz Cz := by
    unfold initCur
    apply List.map_congr_left
    intro e he
    have : a ≤ e.1 := hge e.1 (List.mem_map_of_mem he)
    simp only [Function.comp_apply, getD_drop_sub _ _ _ _ this, dropL_eq]
  rw [hcur] at hn
  exact nrows_sound rho k z E Bz Cz hzl hz0 hs cnt a hn

/-- Consecutive chunks `(a, cnt)` covering rows `a₀, …, n − 1`. -/
def coverOK (a n : Nat) : List (Nat × Nat) → Bool
  | [] => Nat.beq a n
  | c :: cs => Nat.beq c.1 a && coverOK (a + c.2) n cs

theorem coverOK_mem : ∀ (cs : List (Nat × Nat)) (a n : Nat), coverOK a n cs = true →
    ∀ i, a ≤ i → i < n → ∃ c ∈ cs, c.1 ≤ i ∧ i < c.1 + c.2
  | [], a, n, h, i, h1, h2 => by simp only [coverOK, Nat.beq_eq] at h; omega
  | c :: cs, a, n, h, i, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases hi : i < a + c.2
    · exact ⟨c, by simp, by omega, by omega⟩
    · obtain ⟨d, hd, h3⟩ := coverOK_mem cs (a + c.2) n h.2 i (by omega) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, h3⟩

/-- **Null vectors.** If every chunk passes and the chunks cover rows `0, …, n − 1`, every column of the
sparse matrix `E` is a null vector of `ρ B − C`. -/
theorem null_of_chunks (rho k n : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int)) (cs : List (Nat × Nat))
    (hsupp : suppOK n k E = true)
    (hc : ∀ c ∈ cs, nchunkOK rho k z E Bz Cz c.1 c.2 = true) (hcov : coverOK 0 n cs = true) :
    ∀ i, i < n → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) E = 0 := by
  intro i hi m hm
  have hs : (E.map (·.1)).Pairwise (· < ·) := by
    simp only [suppOK, Bool.and_eq_true] at hsupp
    exact incr_pairwise _ hsupp.1.1
  obtain ⟨c, hc', h1, h2⟩ := coverOK_mem cs 0 n hcov i (Nat.zero_le _) hi
  have := nchunk_sound rho k z E Bz Cz c.1 c.2 hs (hc c hc') (i - c.1) (by omega) m hm
  rwa [show c.1 + (i - c.1) = i by omega] at this

end PDCert.Null
