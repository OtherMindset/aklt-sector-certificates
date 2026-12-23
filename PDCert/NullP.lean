import PDCert.Null
/-!
# Exact null vectors with small integer entries, in groups, with pivot rows (core Lean only)

For the SU(2) spin blocks of the kagome sectors, the exact null vectors of `ρ B − C` have a few small
nonzero entries each, but two vectors may share rows. So the disjoint-support format of
`PDCert.Null.suppOK` (and the `±1` entries of `PDCert.NullK`) does not apply. Here:

* the entries `(j, l, s)` (`V j l = s`) come as a list of groups; within a group the rows strictly
  increase, so the vectors of one group have disjoint supports. Each group is checked, chunk by chunk,
  by `PDCert.Null.nchunkOK`, which takes arbitrary `Int` entries;
* `pivOK n k E P`: for every column `l < k` a pivot row `P l < n` where every entry of `E` lies in
  column `l`, and `V (P l) l ≠ 0`.

`groups_null` gives `(ρ B − C) V = 0` and `pivOK_indep` the linear independence of the `k` columns of
`V`, both stated for the matrix `V j l = vval j l E` (`esum_eq_sumTo` relates the two forms).
-/

namespace PDCert.NullP
open PDCert PDCert.SoundS PDCert.Null

/-! ### Sums over entries -/

theorem esum_append (m : Nat) (f : Nat → Int) : ∀ A B : List Ent, esum m f (A ++ B) = esum m f A + esum m f B
  | [], B => by simp [esum]
  | e :: A, B => by simp only [List.cons_append, esum, esum_append m f A B]; omega

/-- The matrix entry `V i l`: the sum of `s` over the entries `(i, l, s)`. -/
def vval (i l : Nat) : List Ent → Int
  | [] => 0
  | e :: E => (if e.1 = i ∧ e.2.1 = l then e.2.2 else 0) + vval i l E

theorem sumTo_zero_fn : ∀ n : Nat, sumTo (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_zero_fn n]; rfl

/-- A sum with a single nonzero term. -/
theorem sumTo_single (a : Int) (p : Nat) : ∀ n : Nat, p < n → sumTo (fun j => if j = p then a else 0) n = a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [sumTo_succ]
    by_cases hp : p = n
    · subst hp
      have h0 : sumTo (fun j => if j = p then a else 0) p = 0 := by
        rw [sumTo_congr p (g := fun _ => (0 : Int)) (fun i hi => by
          have : i ≠ p := Nat.ne_of_lt hi
          simp [this])]
        exact sumTo_zero_fn p
      rw [h0]; simp
    · rw [sumTo_single a p n (by omega)]
      have : ¬ n = p := fun h' => hp h'.symm
      simp [this]

/-- **The column form.** If every entry has row `< n`, the sum over the entries of column `m` is
`∑_{j < n} V j m · f j`. -/
theorem esum_eq_sumTo (m : Nat) (f : Nat → Int) (n : Nat) : ∀ E : List Ent, (∀ e ∈ E, e.1 < n) →
    esum m f E = sumTo (fun j => vval j m E * f j) n
  | [], _ => by
    simp only [esum, vval]
    rw [sumTo_congr n (g := fun _ => (0 : Int)) (fun i _ => by simp)]
    exact (sumTo_zero_fn n).symm
  | e :: E, h => by
    have ih := esum_eq_sumTo m f n E (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he : e.1 < n := h e (by simp)
    have split : sumTo (fun j => vval j m (e :: E) * f j) n
        = sumTo (fun j => if j = e.1 then (if e.2.1 = m then e.2.2 * f e.1 else 0) else 0) n
          + sumTo (fun j => vval j m E * f j) n := by
      rw [← sumTo_add]
      apply sumTo_congr
      intro j _
      simp only [vval]
      by_cases h1 : j = e.1
      · subst h1
        by_cases h2 : e.2.1 = m
        · simp [h2, Int.add_mul]
        · simp [h2]
      · have h1' : ¬ e.1 = j := fun h' => h1 h'.symm
        simp [h1, h1']
    rw [split, sumTo_single _ e.1 n he, ← ih]
    simp only [esum]

/-- `P` holds for every element (a conjunction, built with anonymous constructors). -/
def LAll {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ LAll P l

theorem LAll.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, LAll P l → ∀ x ∈ l, P x
  | [], _, x, h => by simp at h
  | _ :: _, ⟨ha, hl⟩, x, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ha
    · exact LAll.mem hl x h

/-! ### Groups of disjoint-support vectors -/

/-- One group passes: rows strictly increase, its chunks pass and cover rows `0, …, n − 1`. -/
theorem group_null (rho k n : Nat) (z : List Int) (E : List Ent) (Bz Cz : List (List Int)) (cs : List (Nat × Nat))
    (hinc : incr (E.map (·.1)) = true)
    (hc : ∀ c ∈ cs, nchunkOK rho k z E Bz Cz c.1 c.2 = true) (hcov : coverOK 0 n cs = true) :
    ∀ i, i < n → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) E = 0 := by
  intro i hi m hm
  have hs := incr_pairwise _ hinc
  obtain ⟨c, hc', h1, h2⟩ := coverOK_mem cs 0 n hcov i (Nat.zero_le _) hi
  have := nchunk_sound rho k z E Bz Cz c.1 c.2 hs (hc c hc') (i - c.1) (by omega) m hm
  rwa [show c.1 + (i - c.1) = i by omega] at this

/-- A group: its entries and its chunks `(first row, row count)`. -/
abbrev Grp := List Ent × List (Nat × Nat)

/-- All the entries of a list of groups. -/
def flat : List Grp → List Ent
  | [] => []
  | g :: gs => g.1 ++ flat gs

/-- What one group must satisfy. -/
def GrpOK (rho k n : Nat) (z : List Int) (Bz Cz : List (List Int)) (g : Grp) : Prop :=
  incr (g.1.map (·.1)) = true ∧ coverOK 0 n g.2 = true ∧ ∀ c ∈ g.2, nchunkOK rho k z g.1 Bz Cz c.1 c.2 = true

theorem groups_null (rho k n : Nat) (z : List Int) (Bz Cz : List (List Int)) : ∀ gs : List Grp,
    (∀ g ∈ gs, GrpOK rho k n z Bz Cz g) →
    ∀ i, i < n → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) (flat gs) = 0
  | [], _, _, _, _, _ => rfl
  | g :: gs, h, i, hi, m, hm => by
    simp only [flat]
    rw [esum_append]
    have h1 := h g (by simp)
    rw [group_null rho k n z g.1 Bz Cz g.2 h1.1 h1.2.2 h1.2.1 i hi m hm,
      groups_null rho k n z Bz Cz gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) i hi m hm]
    rfl

/-! ### Pivot rows and linear independence -/

/-- Every entry at row `p` lies in column `l`. -/
def rowOnly (p l : Nat) (E : List Ent) : Bool := E.all (fun e => !(Nat.beq e.1 p) || Nat.beq e.2.1 l)

theorem rowOnly_zero (p l l' : Nat) (hl : l' ≠ l) : ∀ E : List Ent, rowOnly p l E = true → vval p l' E = 0
  | [], _ => rfl
  | e :: E, h => by
    simp only [rowOnly, List.all_cons, Bool.and_eq_true] at h
    have ih := rowOnly_zero p l l' hl E h.2
    simp only [vval, ih, Int.add_zero]
    by_cases h1 : e.1 = p
    · have h2 : e.2.1 = l := by
        have := h.1
        rw [h1, Nat.beq_refl] at this
        simpa [Nat.beq_eq] using this
      have h3 : ¬ (e.1 = p ∧ e.2.1 = l') := fun ⟨_, h'⟩ => hl (h'.symm.trans h2)
      simp [h3]
    · have h3 : ¬ (e.1 = p ∧ e.2.1 = l') := fun ⟨h', _⟩ => h1 h'
      simp [h3]

/-- **Pivot rows.** `P` has length `k`; for each `l < k`, the row `P l` is `< n`, carries entries of column
`l` only, and `V (P l) l ≠ 0`. -/
def pivOK (n k : Nat) (E : List Ent) (P : List Nat) : Bool :=
  Nat.beq P.length k && (List.range k).all (fun l =>
    Nat.blt (P.getD l 0) n && rowOnly (P.getD l 0) l E && !(vval (P.getD l 0) l E == 0))

/-- **Linear independence** of the columns of `V`: an integer combination vanishing on rows `0, …, n − 1`
has all coefficients zero. (A rational one, cleared of denominators, is an integer one.) -/
theorem pivOK_indep (n k : Nat) (E : List Ent) (P : List Nat) (h : pivOK n k E P = true) (c : Nat → Int)
    (hc : ∀ i, i < n → sumTo (fun l => c l * vval i l E) k = 0) : ∀ l, l < k → c l = 0 := by
  intro l hl
  simp only [pivOK, Bool.and_eq_true] at h
  have hl' := List.all_eq_true.mp h.2 l (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hl'
  obtain ⟨⟨hp, hrow⟩, hv⟩ := hl'
  have hsum := hc (P.getD l 0) hp
  have e : sumTo (fun l' => c l' * vval (P.getD l 0) l' E) k
      = sumTo (fun l' => if l' = l then c l * vval (P.getD l 0) l E else 0) k := by
    apply sumTo_congr
    intro l' _
    by_cases h' : l' = l
    · subst h'; simp
    · rw [rowOnly_zero (P.getD l 0) l l' h' E hrow]; simp [h']
  rw [e, sumTo_single _ l k hl] at hsum
  rcases Int.mul_eq_zero.mp hsum with h0 | h0
  · exact h0
  · exact absurd h0 hv

/-- **Null vectors of a spin block**, in matrix form: if the groups pass and `P` gives pivot rows, then
`V j l = vval j l (flat gs)` is an `n × k` integer matrix with `(ρ B − C) V = 0` (`B = symOf Bz`,
`ρ C = symOf Cz`) and linearly independent columns. -/
theorem null_block (rho k n : Nat) (z : List Int) (Bz Cz : List (List Int)) (gs : List Grp) (P : List Nat)
    (hg : ∀ g ∈ gs, GrpOK rho k n z Bz Cz g) (hrows : ∀ e ∈ flat gs, e.1 < n)
    (hp : pivOK n k (flat gs) P = true) :
    (∀ i, i < n → ∀ m, m < k →
      sumTo (fun j => vval j m (flat gs) * ((rho : Int) * symOf Bz i j - symOf Cz i j)) n = 0) ∧
    (∀ c : Nat → Int, (∀ i, i < n → sumTo (fun l => c l * vval i l (flat gs)) k = 0) → ∀ l, l < k → c l = 0) := by
  refine ⟨fun i hi m hm => ?_, pivOK_indep n k (flat gs) P hp⟩
  rw [← esum_eq_sumTo m _ n (flat gs) hrows]
  exact groups_null rho k n z Bz Cz gs hg i hi m hm

end PDCert.NullP
