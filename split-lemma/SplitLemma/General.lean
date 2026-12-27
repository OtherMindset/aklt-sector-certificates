import SplitLemma.Main

/-!
# The assembly for any block-orthogonal family

The proofs of parts B and C use only two facts about the vectors `u ⟨s, a⟩`: a form vanishes between
different blocks, and inside block `s` it is `c s > 0` times the block's matrix. This file states the
assembly on exactly these facts (`BlockGram`), so that it applies to the weight-0 vectors `f^J h` and
equally to all the vectors `f^r h`, `r ≤ 2J`, of the whole space (`SplitLemma.Full`).
-/

open Finset Matrix Module

namespace SplitLemma
namespace Gen

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ s, Fintype (ι s)]

/-- A form is block diagonal on the family `u`, with positive scalings `c` of the matrices `G`. -/
structure BlockGram (D : LinearMap.BilinForm ℝ V) (u : (Σ s, ι s) → V) (c : σ → ℝ)
    (G : (s : σ) → Matrix (ι s) (ι s) ℝ) : Prop where
  cross : ∀ s s', s ≠ s' → ∀ a b, D (u ⟨s, a⟩) (u ⟨s', b⟩) = 0
  diag : ∀ s a b, D (u ⟨s, a⟩) (u ⟨s, b⟩) = c s * G s a b

variable {u : (Σ s, ι s) → V} {c : σ → ℝ}

theorem form_single {D : LinearMap.BilinForm ℝ V} {G : (s : σ) → Matrix (ι s) (ι s) ℝ}
    (h : BlockGram D u c G) (s : σ) (x : ι s → ℝ) (y : (Σ s, ι s) → ℝ) :
    D (∑ a, x a • u ⟨s, a⟩) (∑ p, y p • u p) = c s * ∑ a, ∑ b, x a * y ⟨s, b⟩ * G s a b := by
  rw [bilin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single s, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun b _ => by rw [h.diag]; ring
  · intro s' _ hs'
    exact Finset.sum_eq_zero fun b _ => by rw [h.cross s s' (Ne.symm hs'), mul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

theorem form_lc {D : LinearMap.BilinForm ℝ V} {G : (s : σ) → Matrix (ι s) (ι s) ℝ}
    (h : BlockGram D u c G) (x y : (Σ s, ι s) → ℝ) :
    D (∑ p, x p • u p) (∑ p, y p • u p) =
      ∑ s, c s * ∑ a, ∑ b, x ⟨s, a⟩ * y ⟨s, b⟩ * G s a b := by
  have hsplit : ∑ p, x p • u p = ∑ s, ∑ a, x ⟨s, a⟩ • u ⟨s, a⟩ := Fintype.sum_sigma _
  rw [hsplit, LinearMap.map_sum₂]
  exact Finset.sum_congr rfl fun s _ => form_single h s _ y

theorem block_pos (hc : ∀ s, 0 < c s) (M : (s : σ) → Matrix (ι s) (ι s) ℝ)
    (hM : ∀ s, (M s).PosDef) (x : (Σ s, ι s) → ℝ) (hx : x ≠ 0) :
    0 < ∑ s, c s * ∑ a, ∑ b, x ⟨s, a⟩ * x ⟨s, b⟩ * M s a b := by
  obtain ⟨⟨s, a⟩, hxa⟩ : ∃ p, x p ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hq : ∀ s', 0 ≤ ∑ a, ∑ b, x ⟨s', a⟩ * x ⟨s', b⟩ * M s' a b := fun s' => by
    rw [block_dot]
    by_cases h0 : (fun a => x ⟨s', a⟩) = 0
    · rw [h0]; simp
    · have := (hM s').dotProduct_mulVec_pos h0
      rw [star_trivial] at this; exact this.le
  refine Finset.sum_pos' (fun s' _ => mul_nonneg (hc s').le (hq s'))
    ⟨s, Finset.mem_univ _, mul_pos (hc s) ?_⟩
  rw [block_dot]
  have h0 : (fun a => x ⟨s, a⟩) ≠ 0 := fun h => hxa (congrFun h a)
  have := (hM s).dotProduct_mulVec_pos h0
  rwa [star_trivial] at this

variable {B C : LinearMap.BilinForm ℝ V} {GB GC : (s : σ) → Matrix (ι s) (ι s) ℝ}

theorem u_indep (hB : BlockGram B u c GB) (hc : ∀ s, 0 < c s) (hGB : ∀ s, (GB s).PosDef) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  have hg0 : g ≠ 0 := fun h => by obtain ⟨i, hi⟩ := hne; exact hi (by simp [h])
  have hpos := block_pos hc GB hGB g hg0
  have hzero := form_lc hB g g
  rw [hg, LinearMap.map_zero₂] at hzero
  linarith

theorem span_eq (hB : BlockGram B u c GB) (hc : ∀ s, 0 < c s) (hGB : ∀ s, (GB s).PosDef)
    (V₀ : Submodule ℝ V) (hu : ∀ p, u p ∈ V₀) (hcard : finrank ℝ V₀ = Fintype.card (Σ s, ι s)) :
    Submodule.span ℝ (Set.range u) = V₀ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hu p
  · rw [finrank_span_eq_card (u_indep hB hc hGB), hcard]

/-- The hypotheses of the assembly, gathered. -/
structure Hyp (B C : LinearMap.BilinForm ℝ V) (u : (Σ s, ι s) → V) (c : σ → ℝ)
    (GB GC : (s : σ) → Matrix (ι s) (ι s) ℝ) (V₀ : Submodule ℝ V) : Prop where
  symmB : ∀ x y, B x y = B y x
  symmC : ∀ x y, C x y = C y x
  bgB : BlockGram B u c GB
  bgC : BlockGram C u c GC
  cpos : ∀ s, 0 < c s
  posB : ∀ s, (GB s).PosDef
  symmGC : ∀ s, (GC s)ᵀ = GC s
  mem : ∀ p, u p ∈ V₀
  card : finrank ℝ V₀ = Fintype.card (Σ s, ι s)

variable {V₀ : Submodule ℝ V}

theorem sector_T1 (H : Hyp B C u c GB GC V₀) : ∀ x ∈ V₀, x ≠ 0 → 0 < B x x := by
  intro x hx hx0
  rw [← span_eq H.bgB H.cpos H.posB V₀ H.mem H.card, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c', rfl⟩ := hx
  have hc : c' ≠ 0 := by rintro rfl; simp at hx0
  rw [form_lc H.bgB]
  exact block_pos H.cpos GB H.posB c' hc

theorem sector_T2 (H : Hyp B C u c GB GC V₀) (k : σ → ℕ) (w : (s : σ) → Fin (k s) → ι s → ℝ)
    (hwi : ∀ s, LinearIndependent ℝ (w s)) (hwn : ∀ s l, (GB s - GC s) *ᵥ w s l = 0) :
    ∃ v : (Σ s, Fin (k s)) → V, LinearIndependent ℝ v ∧ (∀ i, v i ∈ V₀) ∧
      ∀ i, ∀ y ∈ V₀, B (v i) y = C (v i) y := by
  refine ⟨fun i => ∑ a, w i.1 i.2 a • u ⟨i.1, a⟩, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hre : ∑ i : (Σ s, Fin (k s)), g i • ∑ a, w i.1 i.2 a • u ⟨i.1, a⟩ =
        ∑ p : (Σ s, ι s), (∑ l, g ⟨p.1, l⟩ * w p.1 l p.2) • u p := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm (s := (Finset.univ : Finset (Fin (k s))))
        (t := (Finset.univ : Finset (ι s)))
    rw [hre] at hg
    have hc := (Fintype.linearIndependent_iff.mp (u_indep H.bgB H.cpos H.posB)) _ hg
    rintro ⟨s, l⟩
    have hs : ∑ l, g ⟨s, l⟩ • w s l = 0 := by
      funext a; simpa [Finset.sum_apply] using hc ⟨s, a⟩
    exact (Fintype.linearIndependent_iff.mp (hwi s)) (fun l => g ⟨s, l⟩) hs l
  · intro i; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (H.mem _)
  · intro i y hy
    rw [← span_eq H.bgB H.cpos H.posB V₀ H.mem H.card,
      Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨d, rfl⟩ := hy
    rw [form_single H.bgB, form_single H.bgC]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hBs : (GB i.1)ᵀ = GB i.1 := (H.posB i.1).isHermitian.isSymm.eq
    have key : ∀ b, ∑ a, (GB i.1 a b - GC i.1 a b) * w i.1 i.2 a = 0 := fun b => by
      have := congrFun (hwn i.1 i.2) b
      simp only [mulVec, dotProduct, Matrix.sub_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.transpose_apply (GB i.1) a b, hBs, ← Matrix.transpose_apply (GC i.1) a b,
        H.symmGC]
    calc ∑ a, (∑ b, w i.1 i.2 a * d ⟨i.1, b⟩ * GB i.1 a b -
          ∑ b, w i.1 i.2 a * d ⟨i.1, b⟩ * GC i.1 a b)
        = ∑ b, d ⟨i.1, b⟩ * ∑ a, (GB i.1 a b - GC i.1 a b) * w i.1 i.2 a := by
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp [key]

theorem sector_T3 (H : Hyp B C u c GB GC V₀) (k : σ → ℕ) (q : ℝ)
    (Y : (s : σ) → Matrix (ι s) (Fin (k s)) ℝ)
    (hY : ∀ s, (q • GB s - GC s + Y s * (Y s)ᵀ).PosDef) :
    ∃ ℓ : (Σ s, Fin (k s)) → (V₀ →ₗ[ℝ] ℝ), ∀ x : V₀, x ≠ 0 →
      0 < q * B (x : V) (x : V) - C (x : V) (x : V) + ∑ i, (ℓ i x) ^ 2 := by
  have hli := u_indep H.bgB H.cpos H.posB
  set bu : Basis (Σ s, ι s) ℝ V₀ :=
    (Basis.span hli).map (LinearEquiv.ofEq _ _ (span_eq H.bgB H.cpos H.posB V₀ H.mem H.card))
    with hbu
  have hbu_apply : ∀ p, (bu p : V) = u p := fun p => by simp [hbu]
  refine ⟨fun i => Real.sqrt (c i.1) • ∑ a, Y i.1 a i.2 • bu.coord ⟨i.1, a⟩, ?_⟩
  intro x hx
  set d : (Σ s, ι s) → ℝ := fun p => bu.repr x p with hddef
  have hxd : (x : V) = ∑ p, d p • u p := by
    conv_lhs => rw [← bu.sum_repr x]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [Submodule.coe_smul, hbu_apply]
  have hd : d ≠ 0 := by
    intro h; apply hx
    have h0 : bu.repr x = 0 := Finsupp.ext fun p => congrFun h p
    simpa using h0
  have hl : ∀ i : (Σ s, Fin (k s)),
      (Real.sqrt (c i.1) • ∑ a, Y i.1 a i.2 • bu.coord ⟨i.1, a⟩) x =
        Real.sqrt (c i.1) * ∑ a, Y i.1 a i.2 * d ⟨i.1, a⟩ := by
    intro i; simp [LinearMap.sum_apply, Basis.coord_apply, hddef, smul_eq_mul]
  simp only [hl]
  rw [hxd, form_lc H.bgB, form_lc H.bgC, Fintype.sum_sigma]
  have hsq : ∀ s, ∑ l, (Real.sqrt (c s) * ∑ a, Y s a l * d ⟨s, a⟩) ^ 2 =
      c s * ∑ l, (∑ a, Y s a l * d ⟨s, a⟩) ^ 2 := by
    intro s
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (H.cpos s).le]
  simp only [hsq]
  have hpos := block_pos H.cpos (fun s => q • GB s - GC s + Y s * (Y s)ᵀ) hY d hd
  have key : ∀ s, ∑ a, ∑ b, d ⟨s, a⟩ * d ⟨s, b⟩ * (q • GB s - GC s + Y s * (Y s)ᵀ) a b =
      q * ∑ a, ∑ b, d ⟨s, a⟩ * d ⟨s, b⟩ * GB s a b - ∑ a, ∑ b, d ⟨s, a⟩ * d ⟨s, b⟩ * GC s a b +
        ∑ l, (∑ a, Y s a l * d ⟨s, a⟩) ^ 2 := fun s => quad_identity q (GB s) (GC s) (Y s) _
  simp only [key, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpos
  rw [Finset.mul_sum]
  convert hpos using 2
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **The assembly with the rank-lift lemma, for any block-orthogonal family.** -/
theorem sector_main (H : Hyp B C u c GB GC V₀) (k : σ → ℕ)
    (w : (s : σ) → Fin (k s) → ι s → ℝ) (hwi : ∀ s, LinearIndependent ℝ (w s))
    (hwn : ∀ s l, (GB s - GC s) *ᵥ w s l = 0) (q : ℝ) (hq1 : q < 1)
    (Y : (s : σ) → Matrix (ι s) (Fin (k s)) ℝ)
    (hY : ∀ s, (q • GB s - GC s + Y s * (Y s)ᵀ).PosDef)
    {n : ℕ} (b : Basis (Fin n) ℝ V₀) :
    (gramIn B b).PosDef ∧
      finrank ℝ (RankLift.eig1 (gramIn B b) (gramIn C b)) = ∑ s, k s ∧
      ∀ (lam : ℝ) (x : Fin n → ℝ), x ≠ 0 → gramIn C b *ᵥ x = lam • (gramIn B b *ᵥ x) →
        lam ≠ 1 → lam < q := by
  have hBs : (gramIn B b).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_transpose (gramIn_transpose H.symmB b))
      fun z hz => ?_
    rw [star_trivial, quadIn, ← coe_comb]
    exact sector_T1 H _ (Submodule.coe_mem _)
      (by rw [ne_eq, Submodule.coe_eq_zero]; exact comb_ne_zero b hz)
  have hCs : (gramIn C b)ᵀ = gramIn C b := gramIn_transpose H.symmC b
  obtain ⟨ℓ, hℓ⟩ := sector_T3 H k q Y hY
  set K := ∑ s, k s
  have hK : Fintype.card (Σ s, Fin (k s)) = K := by simp [K]
  set eK := Fintype.equivFinOfCardEq hK
  set Ys : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun i l => ℓ (eK.symm l) (b i)
  have hM : (q • gramIn B b - gramIn C b + Ys * Ysᵀ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_transpose ?_) fun z hz => ?_
    · rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
        gramIn_transpose H.symmB, hCs, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [star_trivial, ← block_dot, quad_identity, block_dot, block_dot, quadIn, quadIn,
      ← coe_comb]
    have hx := hℓ (∑ i, z i • b i) (comb_ne_zero b hz)
    have hsum : ∑ l, (∑ a, Ys a l * z a) ^ 2 =
        ∑ i : (Σ s, Fin (k s)), (ℓ i (∑ i, z i • b i)) ^ 2 := by
      rw [← Equiv.sum_comp eK.symm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Ys, map_sum, map_smul, mul_comm]
    rw [hsum]; exact hx
  obtain ⟨v, hvi, hvV, hvn⟩ := sector_T2 H k w hwi hwn
  set v₀ : (Σ s, Fin (k s)) → V₀ := fun i => ⟨v i, hvV i⟩
  have hv₀ : LinearIndependent ℝ v₀ := LinearIndependent.of_comp V₀.subtype hvi
  set zv : (Σ s, Fin (k s)) → (Fin n → ℝ) := b.equivFun ∘ v₀
  have hzv : LinearIndependent ℝ zv := hv₀.map' b.equivFun.toLinearMap b.equivFun.ker
  set E := Submodule.span ℝ (Set.range zv)
  have hEk : K ≤ finrank ℝ E := by rw [finrank_span_eq_card hzv, hK]
  have hE : ∀ x ∈ E, gramIn C b *ᵥ x = gramIn B b *ᵥ x := by
    have hle : E ≤ RankLift.eig1 (gramIn B b) (gramIn C b) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RankLift.mem_eig1]
      funext j
      have hrep : (∑ a, b.equivFun (v₀ i) a • (b a : V)) = v i := by
        rw [← coe_comb, b.sum_equivFun]
      simp only [mulVec, dotProduct, gramIn, Matrix.of_apply]
      have hC : ∑ a, C (b j : V) (b a : V) * b.equivFun (v₀ i) a = C (b j : V) (v i) := by
        rw [← hrep, map_sum]; simp [mul_comm]
      have hB : ∑ a, B (b j : V) (b a : V) * b.equivFun (v₀ i) a = B (b j : V) (v i) := by
        rw [← hrep, map_sum]; simp [mul_comm]
      simp only [zv, Function.comp_apply]
      rw [hC, hB, H.symmC, H.symmB, hvn i _ (Submodule.coe_mem (b j))]
    exact fun x hx => RankLift.mem_eig1.mp (hle hx)
  refine ⟨hBs, RankLift.rankLift_b hBs hq1 hM E hEk hE, fun lam x hx hev hlam => ?_⟩
  exact RankLift.rankLift_c hBs hCs hq1 hM E hEk hE hx hev hlam

end Gen
end SplitLemma
