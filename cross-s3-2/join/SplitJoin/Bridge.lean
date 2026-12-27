import PDCert.SDD
import PDCert.SoundS
import PDCert.Sum
import PDCert.NullP
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real

/-!
# From the checker's integer statements to Mathlib

The block certificates (core Lean, `PDCert`) state positivity on nonzero integer vectors (`PosDefZ`),
integer null vectors independent over ℤ, and an integer lift. This file proves, in Mathlib, that these give:

* `posDef_real`: a symmetric integer matrix positive on nonzero integer vectors is positive definite over ℝ
  (rational positivity by clearing denominators, real semidefiniteness by density, and definiteness because a
  real kernel vector would give a rational one through the determinant);
* `indep_real`: integer vectors independent over ℤ are independent over ℝ (through the Gram determinant);
* `lift_real`: the integer lift `tq B - tc C + kap Y Yᵀ`, with `tq = q tc`, gives a real lift
  `q B - C + Y' Y'ᵀ`.
-/

open Finset Matrix

namespace SplitJoin

theorem sumTo_fin (g : ℕ → ℤ) (n : ℕ) : PDCert.sumTo g n = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [PDCert.sumTo_succ, ih, sum_range_succ]

/-- The real matrix of an integer function. -/
def toMat (A : ℕ → ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ)

/-- The rational matrix of an integer function. -/
def toMatQ (A : ℕ → ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (A i j : ℚ)

/-- A common denominator. -/
theorem exists_int_scale {m : ℕ} (q : Fin m → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Fin m → ℤ, ∀ i, (z i : ℚ) = d * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i =>
    (q i).num * ((∏ j, (q j).den) / (q i).den : ℕ), fun i => ?_⟩
  have hdvd : (q i).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd : ((∏ j, (q j).den : ℕ) : ℚ) = (q i).den * (((∏ j, (q j).den) / (q i).den : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [Int.cast_mul, Int.cast_natCast, hd,
    show ((q i).den : ℚ) * (((∏ j, (q j).den) / (q i).den : ℕ) : ℚ) * q i =
      (((∏ j, (q j).den) / (q i).den : ℕ) : ℚ) * (q i * (q i).den) by ring, Rat.mul_den_eq_num]
  ring

theorem posZ_fin {A : ℕ → ℕ → ℤ} {n : ℕ} (h : PDCert.PosDefZ A n) (z : Fin n → ℤ) (hz : z ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, A i j * (z i * z j) := by
  set x : ℕ → ℤ := fun i => if hi : i < n then z ⟨i, hi⟩ else 0 with hxdef
  have hx : ∃ k, k < n ∧ x k ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact ⟨i, i.2, by simpa [hxdef, i.2] using hi⟩
  have hpos := h x hx
  unfold PDCert.qf at hpos
  simp only [sumTo_fin] at hpos
  convert hpos using 3 with i _ j _
  simp [hxdef, i.2, j.2]

theorem posQ {A : ℕ → ℕ → ℤ} {n : ℕ} (h : PDCert.PosDefZ A n) (q : Fin n → ℚ) (hq : q ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * (q i * q j) := by
  obtain ⟨d, hd, z, hz⟩ := exists_int_scale q
  have hz0 : z ≠ 0 := by
    intro h0
    apply hq
    funext i
    have := hz i
    rw [h0, Pi.zero_apply, Int.cast_zero] at this
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa [hd'] using this.symm
  have hZ := posZ_fin h z hz0
  have hcast : ((∑ i : Fin n, ∑ j : Fin n, A i j * (z i * z j) : ℤ) : ℚ) =
      (d : ℚ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * (q i * q j) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz i, hz j]; ring
  have hZq : (0 : ℚ) < ((∑ i : Fin n, ∑ j : Fin n, A i j * (z i * z j) : ℤ) : ℚ) := by
    exact_mod_cast hZ
  rw [hcast] at hZq
  have hd2 : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
  exact pos_of_mul_pos_right hZq hd2.le

theorem quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, M i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem psd_real {A : ℕ → ℕ → ℤ} {n : ℕ} (h : PDCert.PosDefZ A n) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j : ℝ) * (x i * x j) := by
  have hdense : DenseRange (Pi.map fun _ : Fin n => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hcont : Continuous fun x : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n, (A i j : ℝ) * (x i * x j) := by
    fun_prop
  refine hdense.induction_on (p := fun x => 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j : ℝ) * (x i * x j))
    x (isClosed_le continuous_const hcont) fun q => ?_
  by_cases hq : q = 0
  · simp [hq]
  · have := posQ h q hq
    have hc : ((∑ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * (q i * q j) : ℚ) : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℝ) * ((Pi.map fun _ => ((↑) : ℚ → ℝ)) q i *
          (Pi.map fun _ => ((↑) : ℚ → ℝ)) q j) := by
      push_cast; rfl
    rw [← hc]; exact_mod_cast this.le

/-- **Integer positivity gives positive definiteness over ℝ** (for a symmetric integer matrix). -/
theorem posDef_real {A : ℕ → ℕ → ℤ} {n : ℕ} (hsymm : ∀ i j, A i j = A j i)
    (h : PDCert.PosDefZ A n) : (toMat A n).PosDef := by
  have herm : (toMat A n).IsHermitian := by
    ext i j; simp [toMat, hsymm]
  have hpsd : (toMat A n).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg herm fun x => ?_
    rw [star_trivial, quad_eq]; exact psd_real h x
  refine PosDef.of_dotProduct_mulVec_pos herm fun x hx => ?_
  rw [star_trivial]
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
  rw [star_trivial] at h0
  rcases h0.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hz : toMat A n *ᵥ x = 0 :=
      (hpsd.dotProduct_mulVec_zero_iff).mp (by rw [star_trivial]; exact heq.symm)
    have hdet : (toMat A n).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x, hx, hz⟩
    have hmap : toMat A n = (Rat.castHom ℝ).mapMatrix (toMatQ A n) := by
      ext i j; simp [toMat, toMatQ]
    rw [hmap, ← RingHom.map_det] at hdet
    have hdetQ : (toMatQ A n).det = 0 := (Rat.castHom ℝ).injective (by rw [hdet, map_zero])
    obtain ⟨q, hq, hqz⟩ := exists_mulVec_eq_zero_iff.mpr hdetQ
    have hpos := posQ h q hq
    have : q ⬝ᵥ (toMatQ A n *ᵥ q) = ∑ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * (q i * q j) := by
      simp only [dotProduct, mulVec, toMatQ, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hqz, dotProduct_zero] at this
    linarith

/-- Integer independence (as the null statements give it) implies rational independence. -/
theorem indepQ {n k : ℕ} (v : ℕ → ℕ → ℤ)
    (hind : ∀ c : ℕ → ℤ, (∀ i, i < n → PDCert.sumTo (fun l => c l * v i l) k = 0) → ∀ l, l < k → c l = 0)
    (c : Fin k → ℚ) (hc : ∀ i : Fin n, ∑ l : Fin k, c l * (v i l : ℚ) = 0) : c = 0 := by
  obtain ⟨d, hd, z, hz⟩ := exists_int_scale c
  set c' : ℕ → ℤ := fun l => if hl : l < k then z ⟨l, hl⟩ else 0 with hc'
  have hsum : ∀ i, i < n → PDCert.sumTo (fun l => c' l * v i l) k = 0 := by
    intro i hi
    rw [sumTo_fin]
    have hq : ((∑ l : Fin k, c' l * v i l : ℤ) : ℚ) = (d : ℚ) * ∑ l : Fin k, c l * (v i l : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hc', l.2, dite_true]
      rw [hz l]; ring
    have h0 : ((∑ l : Fin k, c' l * v i l : ℤ) : ℚ) = 0 := by rw [hq, hc ⟨i, hi⟩, mul_zero]
    exact_mod_cast h0
  have hz0 := hind c' hsum
  funext l
  have h1 := hz0 l l.2
  simp only [hc', l.2, dite_true] at h1
  have h2 := hz l
  rw [h1, Int.cast_zero] at h2
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simpa [hd'] using h2.symm

theorem quad_transpose {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (c : Fin k → R) :
    c ⬝ᵥ ((Aᵀ * A) *ᵥ c) = (A *ᵥ c) ⬝ᵥ (A *ᵥ c) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Integer independence gives real independence** of the null vectors. -/
theorem indep_real {n k : ℕ} (v : ℕ → ℕ → ℤ)
    (hind : ∀ c : ℕ → ℤ, (∀ i, i < n → PDCert.sumTo (fun l => c l * v i l) k = 0) → ∀ l, l < k → c l = 0) :
    LinearIndependent ℝ (fun (l : Fin k) (i : Fin n) => (v i l : ℝ)) := by
  set WQ : Matrix (Fin n) (Fin k) ℚ := Matrix.of fun i l => (v i l : ℚ) with hWQ
  have hdetQ : (WQᵀ * WQ).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hGc⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have h1 := quad_transpose WQ c
    rw [hGc, dotProduct_zero] at h1
    have h2 : WQ *ᵥ c = 0 := dotProduct_self_eq_zero.mp h1.symm
    apply hc
    refine indepQ v hind c fun i => ?_
    have := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, hWQ, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  set WR : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i l => (v i l : ℝ) with hWR
  have hmap : WRᵀ * WR = (Rat.castHom ℝ).mapMatrix (WQᵀ * WQ) := by
    ext a b; simp [hWR, hWQ, Matrix.mul_apply]
  have hdetR : (WRᵀ * WR).det ≠ 0 := by
    rw [hmap, ← RingHom.map_det]
    exact (map_ne_zero (Rat.castHom ℝ)).mpr hdetQ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hWg : WR *ᵥ g = 0 := by
    funext i
    have := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, hWR, Matrix.of_apply, Pi.zero_apply]
    rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  by_contra hne
  push Not at hne
  obtain ⟨l, hl⟩ := hne
  apply hdetR
  refine exists_mulVec_eq_zero_iff.mp ⟨g, fun h => hl (by rw [h]; rfl), ?_⟩
  rw [← Matrix.mulVec_mulVec, hWg, Matrix.mulVec_zero]

theorem symm_lift {Bz Cz : ℕ → ℕ → ℤ} (hB : ∀ i j, Bz i j = Bz j i) (hC : ∀ i j, Cz i j = Cz j i)
    (tq tc kap : ℤ) (Y : ℕ → ℕ → ℤ) (k : ℕ) (i j : ℕ) :
    tq * Bz i j - tc * Cz i j + kap * PDCert.sumTo (fun l => Y i l * Y j l) k =
      tq * Bz j i - tc * Cz j i + kap * PDCert.sumTo (fun l => Y j l * Y i l) k := by
  rw [hB, hC, PDCert.sumTo_congr k fun l _ => mul_comm (Y i l) (Y j l)]

/-- **The integer lift gives a real lift**: `tq B - tc C + kap Y Yᵀ` positive on integer vectors, with `tc > 0`
and `kap ≥ 0`, gives `(tq/tc) B - C + Y' Y'ᵀ` positive definite over ℝ, `Y' = √(kap/tc) Y`. -/
theorem lift_real {n k : ℕ} {Bz Cz : ℕ → ℕ → ℤ} (hB : ∀ i j, Bz i j = Bz j i) (hC : ∀ i j, Cz i j = Cz j i)
    (tq tc kap : ℤ) (htc : 0 < tc) (hkap : 0 ≤ kap) (Y : ℕ → ℕ → ℤ)
    (h : PDCert.PosDefZ (fun i j => tq * Bz i j - tc * Cz i j + kap * PDCert.sumTo (fun l => Y i l * Y j l) k) n) :
    ∃ Y' : Matrix (Fin n) (Fin k) ℝ, (((tq : ℝ) / tc) • toMat Bz n - toMat Cz n + Y' * Y'ᵀ).PosDef := by
  have hM := posDef_real (symm_lift hB hC tq tc kap Y k) h
  have htcR : (0 : ℝ) < tc := by exact_mod_cast htc
  have hkR : (0 : ℝ) ≤ kap := by exact_mod_cast hkap
  set Y0 : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i l => (Y i l : ℝ) with hY0
  set s : ℝ := Real.sqrt ((kap : ℝ) / tc) with hs
  have hss : s * s = (kap : ℝ) / tc := Real.mul_self_sqrt (div_nonneg hkR htcR.le)
  refine ⟨s • Y0, ?_⟩
  have hYY : (s • Y0) * (s • Y0)ᵀ = ((kap : ℝ) / tc) • (Y0 * Y0ᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hss]
  have hT : toMat (fun i j => tq * Bz i j - tc * Cz i j + kap * PDCert.sumTo (fun l => Y i l * Y j l) k) n =
      (tq : ℝ) • toMat Bz n - (tc : ℝ) • toMat Cz n + (kap : ℝ) • (Y0 * Y0ᵀ) := by
    ext i j
    simp only [toMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, hY0, sumTo_fin]
    push_cast; ring
  have hEq : ((tq : ℝ) / tc) • toMat Bz n - toMat Cz n + (s • Y0) * (s • Y0)ᵀ =
      ((tc : ℝ)⁻¹) • toMat (fun i j => tq * Bz i j - tc * Cz i j + kap * PDCert.sumTo (fun l => Y i l * Y j l) k) n := by
    rw [hT, hYY, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ htcR.ne', one_smul,
      div_eq_inv_mul, div_eq_inv_mul]
  rw [hEq]
  exact hM.smul (inv_pos.mpr htcR)

/-- **One block, from the checker's statements to Mathlib.** For a block's integer data with `ρ = 1`. -/
theorem block_real {n k : ℕ} (Bz Cz : List (List Int)) (nvE : List PDCert.Null.Ent) (tq tc kap : ℤ)
    (htc : 0 < tc) (hkap : 0 ≤ kap) (q : ℝ) (hq : (tq : ℝ) / tc = q)
    (hBpos : PDCert.PosDefZ (PDCert.SoundS.symOf Bz) n)
    (hsec : ∃ Y : ℕ → ℕ → ℤ, PDCert.PosDefZ (fun i j => tq * PDCert.SoundS.symOf Bz i j -
      tc * PDCert.SoundS.symOf Cz i j + kap * PDCert.sumTo (fun l => Y i l * Y j l) k) n)
    (hnull : (∀ i, i < n → ∀ m, m < k → PDCert.sumTo (fun j => PDCert.NullP.vval j m nvE *
        (1 * PDCert.SoundS.symOf Bz i j - PDCert.SoundS.symOf Cz i j)) n = 0) ∧
      ∀ c : ℕ → ℤ, (∀ i, i < n → PDCert.sumTo (fun l => c l * PDCert.NullP.vval i l nvE) k = 0) →
        ∀ l, l < k → c l = 0) :
    (toMat (PDCert.SoundS.symOf Bz) n).PosDef ∧
      ∃ w : Fin k → Fin n → ℝ, LinearIndependent ℝ w ∧
        (∀ l, (toMat (PDCert.SoundS.symOf Bz) n - toMat (PDCert.SoundS.symOf Cz) n) *ᵥ w l = 0) ∧
        ∃ Y : Matrix (Fin n) (Fin k) ℝ,
          (q • toMat (PDCert.SoundS.symOf Bz) n - toMat (PDCert.SoundS.symOf Cz) n + Y * Yᵀ).PosDef := by
  refine ⟨posDef_real (PDCert.SoundS.symOf_symm Bz) hBpos,
    fun l i => (PDCert.NullP.vval i l nvE : ℝ), indep_real (fun i l => PDCert.NullP.vval i l nvE) hnull.2,
    fun l => ?_, ?_⟩
  · funext i
    have h0 := hnull.1 i i.2 l l.2
    rw [sumTo_fin] at h0
    have h1 : ((∑ j : Fin n, PDCert.NullP.vval j l nvE *
        (1 * PDCert.SoundS.symOf Bz i j - PDCert.SoundS.symOf Cz i j) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h0
    simp only [Matrix.mulVec, dotProduct, toMat, Matrix.sub_apply, Matrix.of_apply, Pi.zero_apply]
    rw [← h1]; push_cast
    exact Finset.sum_congr rfl fun j _ => by ring
  · obtain ⟨Y, hY⟩ := hsec
    obtain ⟨Y', hY'⟩ := lift_real (PDCert.SoundS.symOf_symm Bz) (PDCert.SoundS.symOf_symm Cz) tq tc kap htc hkap Y hY
    exact ⟨Y', hq ▸ hY'⟩

/-- The null statement is empty for a block with no null vectors. -/
theorem null_empty (n : ℕ) (Bz Cz : List (List Int)) :
    (∀ i, i < n → ∀ m, m < 0 → PDCert.sumTo (fun j => PDCert.NullP.vval j m [] *
        (1 * PDCert.SoundS.symOf Bz i j - PDCert.SoundS.symOf Cz i j)) n = 0) ∧
      ∀ c : ℕ → ℤ, (∀ i, i < n → PDCert.sumTo (fun l => c l * PDCert.NullP.vval i l []) 0 = 0) →
        ∀ l, l < 0 → c l = 0 :=
  ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

end SplitJoin
