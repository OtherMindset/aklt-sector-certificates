import PDCert.NullP
/-!
# Null vectors of a spin block, all at once per chunk of rows (core Lean only)

`PDCert.NullP` checks the vectors group by group (disjoint supports), and its row pass walks a list of all `k`
columns for every entry, so its cost grows with the group's width. Here one pass per chunk of rows serves every
vector:

* `R` (as entries `(j, 0, 1)`, rows `j` strictly increasing) lists the rows of `V` that carry an entry;
* for each row `i` of the chunk, `vrows` extracts the values `ρ B i j − C i j` for all `j ∈ R` (row `i` read once
  for `j ≤ i`, cursors on the rows `j > i`), with the row machinery of `PDCert.Null`;
* `transp` turns the chunk's rows into the columns of `R`;
* a vector ("key") is a list of `(r, s)`: `V (R r) l = s`. `keyOK` checks `∑ s · column r = 0`, elementwise.

`null_blockZ` gives `(ρ B − C) V = 0` and the linear independence of the columns of `V` (pivot rows), for the matrix
`V j l = vval j l (kents E 0 keys)`.
-/

namespace PDCert.NullZ
open PDCert PDCert.SoundS PDCert.Null PDCert.NullP

/-- The value `ρ B i j − C i j` at the row `j = e.1` of an entry. -/
def hv (rho : Nat) (Bz Cz : List (List Int)) (i : Nat) (e : Ent) : Int := nval rho (symOf Bz i e.1) (symOf Cz i e.1)

/-! ### Rows split at `i` -/

theorem lowOf_nil_of (i : Nat) : ∀ E : List Ent, (∀ e ∈ E, i < e.1) → lowOf i E = []
  | [], _ => rfl
  | e :: E, h => by
    have h1 : ¬ e.1 ≤ i := by have := h e (by simp); omega
    have ih := lowOf_nil_of i E (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    unfold lowOf at ih ⊢
    simp [h1, ih]

theorem upOf_self_of (i : Nat) : ∀ E : List Ent, (∀ e ∈ E, i < e.1) → upOf i E = E
  | [], _ => rfl
  | e :: E, h => by
    have h1 : i < e.1 := h e (by simp)
    have ih := upOf_self_of i E (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    unfold upOf at ih ⊢
    simp [h1, ih]

/-- For rows in increasing order, the rows `≤ i` followed by the rows `> i` are all the rows. -/
theorem low_up_eq (i : Nat) : ∀ E : List Ent, (E.map (·.1)).Pairwise (· < ·) → lowOf i E ++ upOf i E = E
  | [], _ => rfl
  | e :: E, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    by_cases he : e.1 ≤ i
    · have ih := low_up_eq i E h.2
      have hn : ¬ i < e.1 := by omega
      unfold lowOf upOf at ih ⊢
      simp only [List.filter_cons, he, hn, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      rw [ih]
    · have hgt : ∀ e' ∈ E, i < e'.1 := by
        intro e' he'
        have := h.1 e'.1 (List.mem_map_of_mem he')
        omega
      have hall : ∀ e' ∈ e :: E, i < e'.1 := by
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · omega
        · exact hgt e' he'
      rw [lowOf_nil_of i (e :: E) hall, upOf_self_of i (e :: E) hall]
      rfl

/-- **The values of one row.** With the cursors of `initCur`, `rowVals` gives `hv` at every entry of `E`. -/
theorem rowVals_eq (rho : Nat) (E : List Ent) (Bz Cz : List (List Int)) (i : Nat)
    (hs : (E.map (·.1)).Pairwise (· < ·))
    (hlen : (rowVals rho (Bz.getD i []) (Cz.getD i []) ((lowOf i E).map (·.1)) (initCur i E Bz Cz)).length
      = (lowOf i E).length + (initCur i E Bz Cz).length) :
    rowVals rho (Bz.getD i []) (Cz.getD i []) ((lowOf i E).map (·.1)) (initCur i E Bz Cz) = E.map (hv rho Bz Cz i) := by
  have hsl : ((lowOf i E).map (·.1)).Pairwise (· < ·) :=
    hs.sublist ((List.filter_sublist).map _)
  generalize hrB : Bz.getD i [] = rowB at hlen
  generalize hrC : Cz.getD i [] = rowC at hlen
  have hpB := picks_length_le 0 rowB ((lowOf i E).map (·.1))
  have hpC := picks_length_le 0 rowC ((lowOf i E).map (·.1))
  simp only [rowVals, List.length_append, List.length_zipWith, List.length_map] at hlen
  have hB : (picks 0 rowB ((lowOf i E).map (·.1))).length = ((lowOf i E).map (·.1)).length := by
    simp only [List.length_map] at hpB hpC ⊢; omega
  have hC : (picks 0 rowC ((lowOf i E).map (·.1))).length = ((lowOf i E).map (·.1)).length := by
    simp only [List.length_map] at hpB hpC ⊢; omega
  have eB := picks_spec (0 : Int) 0 rowB _ hsl (fun _ _ => Nat.zero_le _) hB
  have eC := picks_spec (0 : Int) 0 rowC _ hsl (fun _ _ => Nat.zero_le _) hC
  rw [show List.map (hv rho Bz Cz i) E = List.map (hv rho Bz Cz i) (lowOf i E ++ upOf i E) by
    rw [low_up_eq i E hs], List.map_append]
  unfold rowVals
  rw [eB, eC]
  congr 1
  · rw [List.zipWith_map, List.zipWith_self, List.map_map]
    apply List.map_congr_left
    intro e he
    have hle : e.1 ≤ i := by
      unfold lowOf at he; simpa using (List.mem_filter.mp he).2
    simp only [hv, nval, symOf, hle, ↓reduceIte, Nat.sub_zero, ← hrB, ← hrC, Function.comp_apply]
  · unfold initCur
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    have hlt : i < e.1 := by
      unfold upOf at he; simpa using (List.mem_filter.mp he).2
    have hn : ¬ e.1 ≤ i := by omega
    simp only [Function.comp, hv, nval, symOf, hn, ↓reduceIte, headD_drop]

/-! ### All rows of a chunk -/

/-- The value lists of rows `i, …, i + cnt − 1` (`rowsB`, `rowsC` are the rows from `i` on). -/
def vrows (rho : Nat) (E : List Ent) :
    Nat → List (List Int) → List (List Int) → Nat → List (Ent × List Int × List Int) → Option (List (List Int))
  | _, _, _, 0, _ => some []
  | i, rB :: rsB, rC :: rsC, cnt + 1, cur =>
      if Nat.beq (rowVals rho rB rC ((lowOf i E).map (·.1)) cur).length ((lowOf i E).length + cur.length) = true then
        Option.map (fun rs => rowVals rho rB rC ((lowOf i E).map (·.1)) cur :: rs)
          (vrows rho E (i + 1) rsB rsC cnt (stepCur i cur))
      else none
  | _, _, _, _ + 1, _ => none

theorem vrows_sound (rho : Nat) (E : List Ent) (Bz Cz : List (List Int)) (hs : (E.map (·.1)).Pairwise (· < ·)) :
    ∀ (cnt i : Nat) (rows : List (List Int)),
    vrows rho E i (Bz.drop i) (Cz.drop i) cnt (initCur i E Bz Cz) = some rows →
    rows.length = cnt ∧ ∀ t, t < cnt → rows.getD t [] = E.map (hv rho Bz Cz (i + t))
  | 0, i, rows, h => by
    simp only [vrows, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | cnt + 1, i, rows, h => by
    cases hB : Bz.drop i with
    | nil => rw [hB] at h; simp [vrows] at h
    | cons rB rsB =>
      cases hC : Cz.drop i with
      | nil => rw [hB, hC] at h; simp [vrows] at h
      | cons rC rsC =>
        obtain ⟨gB, tB⟩ := drop_cons_eq ([] : List Int) Bz i rB rsB hB
        obtain ⟨gC, tC⟩ := drop_cons_eq ([] : List Int) Cz i rC rsC hC
        rw [hB, hC] at h
        simp only [vrows] at h
        split at h
        · rename_i hl
          rw [Nat.beq_eq] at hl
          cases hrest : vrows rho E (i + 1) rsB rsC cnt (stepCur i (initCur i E Bz Cz)) with
          | none => rw [hrest] at h; simp at h
          | some rs =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [stepCur_initCur, ← tB, ← tC] at hrest
            obtain ⟨ih1, ih2⟩ := vrows_sound rho E Bz Cz hs cnt (i + 1) rs hrest
            rw [← gB, ← gC] at hl
            have hrow := rowVals_eq rho E Bz Cz i hs hl
            rw [gB, gC] at hrow
            refine ⟨by simp [ih1], fun t ht => ?_⟩
            cases t with
            | zero => simpa using hrow
            | succ t =>
              simp only [List.getD_cons_succ]
              rw [ih2 t (by omega)]
              rw [show i + 1 + t = i + (t + 1) by omega]
        · simp at h

/-- One chunk: the cursors at row `a`, then `vrows`. -/
def vchunk (rho : Nat) (E : List Ent) (Bz Cz : List (List Int)) (a cnt : Nat) : Option (List (List Int)) :=
  if Nat.beq (mkCur a (upOf a E) (picks a (dropL a Bz) ((upOf a E).map (·.1)))
      (picks a (dropL a Cz) ((upOf a E).map (·.1)))).length (upOf a E).length = true then
    vrows rho E a (dropL a Bz) (dropL a Cz) cnt
      (mkCur a (upOf a E) (picks a (dropL a Bz) ((upOf a E).map (·.1))) (picks a (dropL a Cz) ((upOf a E).map (·.1))))
  else none

theorem vchunk_sound (rho : Nat) (E : List Ent) (Bz Cz : List (List Int)) (a cnt : Nat) (rows : List (List Int))
    (hs : (E.map (·.1)).Pairwise (· < ·)) (h : vchunk rho E Bz Cz a cnt = some rows) :
    rows.length = cnt ∧ ∀ t, t < cnt → rows.getD t [] = E.map (hv rho Bz Cz (a + t)) := by
  unfold vchunk at h
  split at h
  · rename_i hcl
    rw [Nat.beq_eq] at hcl
    rw [dropL_eq, dropL_eq] at h hcl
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
    rw [eB, eC, List.map_map, List.map_map, mkCur_map] at h
    have hcur : (upOf a E).map (fun e => (e, dropL a (((fun j => (Bz.drop a).getD (j - a) []) ∘ (·.1)) e),
        dropL a (((fun j => (Cz.drop a).getD (j - a) []) ∘ (·.1)) e))) = initCur a E Bz Cz := by
      unfold initCur
      apply List.map_congr_left
      intro e he
      have : a ≤ e.1 := hge e.1 (List.mem_map_of_mem he)
      simp only [Function.comp_apply, getD_drop_sub _ _ _ _ this, dropL_eq]
    rw [hcur] at h
    exact vrows_sound rho E Bz Cz hs cnt a rows h
  · simp at h

/-! ### Columns -/

/-- The columns of a list of rows of width `w`. -/
def transp (w : Nat) : List (List Int) → List (List Int)
  | [] => List.replicate w []
  | row :: rows => List.zipWith List.cons row (transp w rows)

theorem zipWith_getD {α β γ : Type} (f : α → β → γ) (a : α) (b : β) (c : γ) :
    ∀ (l1 : List α) (l2 : List β) (r : Nat), r < l1.length → r < l2.length →
    (List.zipWith f l1 l2).getD r c = f (l1.getD r a) (l2.getD r b)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, y :: ys, 0, _, _ => rfl
  | x :: xs, y :: ys, r + 1, h1, h2 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact zipWith_getD f a b c xs ys r (by simp at h1; omega) (by simp at h2; omega)

theorem transp_length (w : Nat) : ∀ rows : List (List Int), (∀ v ∈ rows, v.length = w) → (transp w rows).length = w
  | [], _ => by simp [transp]
  | row :: rows, h => by
    simp only [transp, List.length_zipWith]
    rw [transp_length w rows (fun v hv => h v (List.mem_cons_of_mem _ hv)), h row (by simp)]
    omega

theorem getD_map_zero (r : Nat) : ∀ (rows : List (List Int)) (t : Nat),
    (rows.map (fun v => v.getD r 0)).getD t 0 = (rows.getD t []).getD r 0
  | [], t => by simp
  | v :: vs, 0 => rfl
  | v :: vs, t + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_zero r vs t

/-- Column `r`: the entries at position `r` of the rows. -/
theorem transp_getD (w : Nat) : ∀ rows : List (List Int), (∀ v ∈ rows, v.length = w) → ∀ r, r < w →
    (transp w rows).getD r [] = rows.map (fun v => v.getD r 0)
  | [], _, r, hr => by
    simp only [transp, List.map_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hr]
  | row :: rows, h, r, hr => by
    have hl := transp_length w rows (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hrow := h row (by simp)
    simp only [transp, List.map_cons]
    rw [zipWith_getD List.cons 0 [] [] row (transp w rows) r (by omega) (by omega),
      transp_getD w rows (fun v hv => h v (List.mem_cons_of_mem _ hv)) r hr]

/-! ### Keys -/

/-- `∑ s · column r` over the entries `(r, s)` of a key, elementwise. -/
def lin (cols : List (List Int)) (cnt : Nat) : List (Nat × Int) → List Int
  | [] => List.replicate cnt 0
  | rs :: es => List.zipWith (fun x y => rs.2 * x + y) (cols.getD rs.1 []) (lin cols cnt es)

/-- The same sum at position `t`. -/
def csum (cols : List (List Int)) (t : Nat) : List (Nat × Int) → Int
  | [] => 0
  | rs :: es => rs.2 * (cols.getD rs.1 []).getD t 0 + csum cols t es

theorem lin_spec (cols : List (List Int)) (cnt : Nat) : ∀ key : List (Nat × Int),
    (∀ rs ∈ key, (cols.getD rs.1 []).length = cnt) →
    (lin cols cnt key).length = cnt ∧ ∀ t, t < cnt → (lin cols cnt key).getD t 0 = csum cols t key
  | [], _ => by
    refine ⟨by simp [lin], fun t ht => ?_⟩
    simp only [lin, csum]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [ht]
  | rs :: es, h => by
    obtain ⟨ih1, ih2⟩ := lin_spec cols cnt es (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc := h rs (by simp)
    refine ⟨by simp only [lin, List.length_zipWith]; omega, fun t ht => ?_⟩
    simp only [lin, csum]
    rw [zipWith_getD _ 0 0 0 _ _ t (by omega) (by omega), ih2 t ht]

/-- A key passes: its positions are `< w` and its combination of columns vanishes. -/
def keyOK (w cnt : Nat) (cols : List (List Int)) (key : List (Nat × Int)) : Bool :=
  key.all (fun rs => Nat.blt rs.1 w) && allZero (lin cols cnt key)

/-- **One chunk** of rows `a, …, a + cnt − 1`: every key passes. -/
noncomputable def zchunkOK (rho cnt : Nat) (E : List Ent) (keys : List (List (Nat × Int))) (Bz Cz : List (List Int)) (a : Nat) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun rows => keys.all (keyOK E.length cnt (transp E.length rows))) (vchunk rho E Bz Cz a cnt)

/-- `∑ s · f (R r)` over the entries of a key. -/
def ksum (f : Ent → Int) (E : List Ent) : List (Nat × Int) → Int
  | [] => 0
  | rs :: es => rs.2 * f (E.getD rs.1 (0, 0, 0)) + ksum f E es

theorem getD_map_lt {α β : Type} (f : α → β) (d : α) (b : β) : ∀ (l : List α) (r : Nat), r < l.length →
    (l.map f).getD r b = f (l.getD r d)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, _ => rfl
  | x :: xs, r + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_lt f d b xs r (by simp at h; omega)

theorem zchunk_sound (rho cnt : Nat) (E : List Ent) (keys : List (List (Nat × Int))) (Bz Cz : List (List Int)) (a : Nat)
    (hs : (E.map (·.1)).Pairwise (· < ·)) (h : zchunkOK rho cnt E keys Bz Cz a = true) :
    ∀ t, t < cnt → ∀ key ∈ keys, ksum (hv rho Bz Cz (a + t)) E key = 0 := by
  intro t ht key hkey
  unfold zchunkOK at h
  cases hv' : vchunk rho E Bz Cz a cnt with
  | none => rw [hv'] at h; exact absurd h (by simp)
  | some rows =>
    rw [hv'] at h
    obtain ⟨hlen, hrows⟩ := vchunk_sound rho E Bz Cz a cnt rows hs hv'
    have hw : ∀ v ∈ rows, v.length = E.length := by
      intro v hvm
      obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hvm
      have := hrows t' (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some] at this
      rw [this, List.length_map]
    have hk := List.all_eq_true.mp h key hkey
    simp only [keyOK, Bool.and_eq_true] at hk
    obtain ⟨hb, hz⟩ := hk
    have hbound : ∀ rs ∈ key, rs.1 < E.length := by
      intro rs hrs
      have := List.all_eq_true.mp hb rs hrs
      simpa [Nat.blt_eq] using this
    have hcol : ∀ rs ∈ key, (transp E.length rows).getD rs.1 [] = rows.map (fun v => v.getD rs.1 0) :=
      fun rs hrs => transp_getD E.length rows hw rs.1 (hbound rs hrs)
    obtain ⟨l1, l2⟩ := lin_spec (transp E.length rows) cnt key (fun rs hrs => by
      rw [hcol rs hrs, List.length_map, hlen])
    have h0 := allZero_getD _ hz t (by omega)
    rw [l2 t ht] at h0
    -- csum over the columns is ksum of hv
    have key_eq : ∀ es : List (Nat × Int), (∀ rs ∈ es, rs ∈ key) →
        csum (transp E.length rows) t es = ksum (hv rho Bz Cz (a + t)) E es := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons rs es ih =>
        intro hsub
        have hrs : rs ∈ key := hsub rs (by simp)
        simp only [csum, ksum]
        rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)), hcol rs hrs, getD_map_zero, hrows t ht,
          getD_map_lt _ (0, 0, 0) 0 E rs.1 (hbound rs hrs)]
    rw [← key_eq key (fun x hx => hx)]
    exact h0

/-- **All rows.** If every chunk passes and the chunks cover rows `0, …, n − 1`, every key sums to zero at every row. -/
theorem keys_null (rho n : Nat) (E : List Ent) (keys : List (List (Nat × Int))) (Bz Cz : List (List Int))
    (cs : List (Nat × Nat)) (hinc : incr (E.map (·.1)) = true)
    (hc : ∀ c ∈ cs, zchunkOK rho c.2 E keys Bz Cz c.1 = true) (hcov : coverOK 0 n cs = true) :
    ∀ i, i < n → ∀ key ∈ keys, ksum (hv rho Bz Cz i) E key = 0 := by
  intro i hi key hkey
  have hs := incr_pairwise _ hinc
  obtain ⟨c, hc', h1, h2⟩ := coverOK_mem cs 0 n hcov i (Nat.zero_le _) hi
  have := zchunk_sound rho c.2 E keys Bz Cz c.1 hs (hc c hc') (i - c.1) (by omega) key hkey
  rwa [show c.1 + (i - c.1) = i by omega] at this

/-! ### The matrix `V` -/

/-- The entries `(R r, l, s)` of `V`, key `l` after key `l − 1`. -/
def kents (E : List Ent) : Nat → List (List (Nat × Int)) → List Ent
  | _, [] => []
  | l, key :: ks => key.map (fun rs => ((E.getD rs.1 (0, 0, 0)).1, l, rs.2)) ++ kents E (l + 1) ks

theorem esum_key (m l : Nat) (f : Nat → Int) (E : List Ent) : ∀ key : List (Nat × Int),
    esum m f (key.map (fun rs => ((E.getD rs.1 (0, 0, 0)).1, l, rs.2))) = if l = m then ksum (fun e => f e.1) E key else 0
  | [] => by simp [esum, ksum]
  | rs :: es => by
    simp only [List.map_cons, esum]
    rw [esum_key m l f E es]
    by_cases h : l = m
    · simp [h, ksum]
    · simp [h]

theorem esum_kents (m : Nat) (f : Nat → Int) (E : List Ent) : ∀ (keys : List (List (Nat × Int))) (l : Nat),
    (∀ key ∈ keys, ksum (fun e => f e.1) E key = 0) → esum m f (kents E l keys) = 0
  | [], _, _ => rfl
  | key :: ks, l, h => by
    simp only [kents]
    rw [esum_append, esum_key, esum_kents m f E ks (l + 1) (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]
    have := h key (by simp)
    split <;> simp [this]

/-- **Null vectors of a spin block**, in matrix form: `V j l = vval j l (kents E 0 keys)` is an `n × k` integer
matrix (`k` = the number of keys) with `(ρ B − C) V = 0` (`B = symOf Bz`, `ρ C = symOf Cz`) and linearly
independent columns. -/
theorem null_blockZ (rho n : Nat) (E : List Ent) (keys : List (List (Nat × Int))) (Bz Cz : List (List Int))
    (cs : List (Nat × Nat)) (P : List Nat) (hinc : incr (E.map (·.1)) = true)
    (hc : ∀ c ∈ cs, zchunkOK rho c.2 E keys Bz Cz c.1 = true) (hcov : coverOK 0 n cs = true)
    (hrows : ∀ e ∈ kents E 0 keys, e.1 < n) (hp : pivOK n keys.length (kents E 0 keys) P = true) :
    (∀ i, i < n → ∀ m, m < keys.length →
      sumTo (fun j => vval j m (kents E 0 keys) * ((rho : Int) * symOf Bz i j - symOf Cz i j)) n = 0) ∧
    (∀ c : Nat → Int, (∀ i, i < n → sumTo (fun l => c l * vval i l (kents E 0 keys)) keys.length = 0) →
      ∀ l, l < keys.length → c l = 0) := by
  refine ⟨fun i hi m _ => ?_, pivOK_indep n keys.length (kents E 0 keys) P hp⟩
  rw [← esum_eq_sumTo m _ n (kents E 0 keys) hrows]
  exact esum_kents m _ E keys 0 (keys_null rho n E keys Bz Cz cs hinc hc hcov i hi)

end PDCert.NullZ
