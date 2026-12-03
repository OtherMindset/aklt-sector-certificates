import PDCert.Sum
/-!
# The mathematics behind the certificate (core Lean only)

* `qf A n x = ∑_{i,j<n} A i j x i x j`, and `PosDefZ A n` : `qf A n x > 0` for every integer
  vector `x ≠ 0` (on indices `< n`). For a symmetric rational matrix this is equivalent to
  positive definiteness over `ℝ` (Mathlib's `Matrix.PosDef`): see the report.
* `sdd_posDef`: a symmetric integer matrix with `E i i > ∑_{j ≠ i} |E i j|` is `PosDefZ`.
* `gram_nonneg`: `qf (L Lᵀ) ≥ 0`.
* `posDef_of_cert`: if `M` is symmetric, `c > 0`, and `E = c • M - L Lᵀ` is strictly diagonally
  dominant, then `M` is `PosDefZ`.
-/

namespace PDCert

/-- `|a|` as an integer. -/
def iabs (a : Int) : Int := (a.natAbs : Int)

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := Int.natCast_nonneg _

/-- Quadratic form `∑_{i,j<n} A i j * (x i * x j)`. -/
def qf (A : Nat → Nat → Int) (n : Nat) (x : Nat → Int) : Int :=
  sumTo (fun i => sumTo (fun j => A i j * (x i * x j)) n) n

/-- Positive definiteness over integer vectors. -/
def PosDefZ (A : Nat → Nat → Int) (n : Nat) : Prop :=
  ∀ x : Nat → Int, (∃ k, k < n ∧ x k ≠ 0) → 0 < qf A n x

/-- Off-diagonal absolute row sum. -/
def offSum (E : Nat → Nat → Int) (n i : Nat) : Int :=
  sumTo (fun j => if j = i then 0 else iabs (E i j)) n

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_or_le a 0 with h | h
  · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg h h

theorem sq_pos' (a : Int) (h : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_le a 0 with h1 | h1
  · rw [← Int.neg_mul_neg]; exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)

theorem two_mul_ge (a x y : Int) : -(iabs a * (x * x + y * y)) ≤ 2 * (a * (x * y)) := by
  unfold iabs
  rcases Int.lt_or_le a 0 with h | h
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    have h1 : 0 ≤ (-a) * ((x - y) * (x - y)) := Int.mul_nonneg (by omega) (sq_nonneg' _)
    grind
  · rw [Int.natAbs_of_nonneg h]
    have h1 : 0 ≤ a * ((x + y) * (x + y)) := Int.mul_nonneg h (sq_nonneg' _)
    grind

theorem sdd_posDef (E : Nat → Nat → Int) (n : Nat)
    (hsym : ∀ i j, i < n → j < n → E i j = E j i)
    (hdd : ∀ i, i < n → offSum E n i < E i i) : PosDefZ E n := by
  intro x ⟨k, hk, hxk⟩
  -- T i j: lower bound of 2 E i j x i x j
  let D : Nat → Nat → Int := fun i j => if j = i then 2 * (E i i * (x i * x i)) else 0
  let A : Nat → Nat → Int := fun i j => if j = i then 0 else iabs (E i j)
  have hpt : ∀ i j, D i j - A i j * (x i * x i) - A i j * (x j * x j) ≤ 2 * (E i j * (x i * x j)) := by
    intro i j
    simp only [D, A]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, ite_false]
      have := two_mul_ge (E i j) (x i) (x j)
      grind
  -- sum the pointwise bound
  have h2 : sumTo (fun i => sumTo (fun j => D i j - A i j * (x i * x i) - A i j * (x j * x j)) n) n
      ≤ 2 * qf E n x := by
    unfold qf
    rw [← sumTo_mul_left]
    apply sumTo_le; intro i _
    rw [← sumTo_mul_left]
    apply sumTo_le; intro j _
    exact hpt i j
  -- evaluate the three parts
  have hD : ∀ i, i < n → sumTo (fun j => D i j) n = 2 * (E i i * (x i * x i)) := by
    intro i hi
    exact sumTo_ite_eq _ i n hi
  have hA1 : ∀ i, sumTo (fun j => A i j * (x i * x i)) n = offSum E n i * (x i * x i) := by
    intro i; unfold offSum; rw [sumTo_mul_right]
  have hA2 : sumTo (fun i => sumTo (fun j => A i j * (x j * x j)) n) n
      = sumTo (fun j => offSum E n j * (x j * x j)) n := by
    rw [sumTo_comm]
    apply sumTo_congr; intro j hj
    unfold offSum
    rw [sumTo_mul_right]
    congr 1
    apply sumTo_congr; intro i hi
    simp only [A]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, ite_false, show i ≠ j from fun h => hij h.symm]
      rw [hsym i j hi hj]
  have hsplit : sumTo (fun i => sumTo (fun j => D i j - A i j * (x i * x i) - A i j * (x j * x j)) n) n
      = sumTo (fun i => 2 * (E i i * (x i * x i)) - offSum E n i * (x i * x i)) n
        - sumTo (fun j => offSum E n j * (x j * x j)) n := by
    rw [← hA2, ← sumTo_sub]
    apply sumTo_congr; intro i hi
    rw [sumTo_sub, sumTo_sub, hD i hi, hA1 i]
  -- the final sum is positive
  have hpos : 0 < sumTo (fun i => 2 * (E i i * (x i * x i)) - offSum E n i * (x i * x i)) n
      - sumTo (fun j => offSum E n j * (x j * x j)) n := by
    rw [← sumTo_sub]
    apply sumTo_pos n _ k hk
    · have h1 := hdd k hk
      have h2 : 0 < x k * x k := sq_pos' _ hxk
      have h3 : 0 < (E k k - offSum E n k) * (x k * x k) := Int.mul_pos (by omega) h2
      grind
    · intro i hi
      have h1 := hdd i hi
      have h2 : 0 ≤ x i * x i := sq_nonneg' _
      have h3 : 0 ≤ (E i i - offSum E n i) * (x i * x i) := Int.mul_nonneg (by omega) h2
      grind
  omega

/-- `qf (L Lᵀ) ≥ 0`. -/
theorem gram_nonneg (L : Nat → Nat → Int) (n m : Nat) (x : Nat → Int) :
    0 ≤ qf (fun i j => sumTo (fun k => L i k * L j k) m) n x := by
  unfold qf
  have : sumTo (fun i => sumTo (fun j => sumTo (fun k => L i k * L j k) m * (x i * x j)) n) n
      = sumTo (fun k => sumTo (fun i => L i k * x i) n * sumTo (fun j => L j k * x j) n) m := by
    have e1 : ∀ i j, sumTo (fun k => L i k * L j k) m * (x i * x j)
        = sumTo (fun k => (L i k * x i) * (L j k * x j)) m := by
      intro i j
      rw [← sumTo_mul_right]
      apply sumTo_congr; intro k _
      grind
    simp only [e1]
    rw [sumTo_congr (g := fun i => sumTo (fun k => sumTo (fun j => (L i k * x i) * (L j k * x j)) n) m) n
      (fun i _ => sumTo_comm _ n m)]
    rw [sumTo_comm]
    apply sumTo_congr; intro k _
    rw [sumTo_mul_sumTo]
  rw [this]
  apply sumTo_nonneg; intro k _
  exact sq_nonneg' _

/-- Linearity of `qf` in the matrix. -/
theorem qf_sub_smul (c : Int) (M G : Nat → Nat → Int) (n : Nat) (x : Nat → Int) :
    qf (fun i j => c * M i j - G i j) n x = c * qf M n x - qf G n x := by
  unfold qf
  rw [← sumTo_mul_left, ← sumTo_sub]
  apply sumTo_congr; intro i _
  rw [← sumTo_mul_left, ← sumTo_sub]
  apply sumTo_congr; intro j _
  grind

/-- **The certificate theorem.** `M` symmetric, `c > 0`, and `E = c • M - L Lᵀ` strictly diagonally
dominant (on indices `< n`; `L` has `m` columns) imply that `M` is positive definite. -/
theorem posDef_of_cert (M L : Nat → Nat → Int) (n m : Nat) (c : Int) (hc : 0 < c)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hdd : ∀ i, i < n →
      offSum (fun i j => c * M i j - sumTo (fun k => L i k * L j k) m) n i
        < c * M i i - sumTo (fun k => L i k * L i k) m) :
    PosDefZ M n := by
  intro x hx
  have hE := sdd_posDef (fun i j => c * M i j - sumTo (fun k => L i k * L j k) m) n
    (by
      intro i j hi hj
      show c * M i j - _ = c * M j i - _
      rw [hsym i j hi hj]
      congr 1
      apply sumTo_congr; intro k _
      exact Int.mul_comm _ _)
    hdd x hx
  rw [qf_sub_smul] at hE
  have hG := gram_nonneg L n m x
  have : 0 < c * qf M n x := by omega
  rcases Int.lt_or_le 0 (qf M n x) with h | h
  · exact h
  · have : c * qf M n x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
    omega

end PDCert
