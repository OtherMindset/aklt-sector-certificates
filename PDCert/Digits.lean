import PDCert.Pack
import PDCert.Kron
/-!
# What `revChk` certifies, and digit sums

`revChk w B tb k x acc v = true` (with `B = 2^w`) means: the `k` low base-`B` digits of `x` are all
`< tb`, `x` has no further digits, and `v = acc * B^k + rpack (digits)`. With `acc = 0`, `x` and `v`
are the forward and reversed packings of one digit list (`revChk_spec`). The digit sum of a packing
is its residue mod `B - 1` (`pack_mod`, `rpack_mod`).
-/

namespace PDCert.Pack
open PDCert.Kron

/-- The `k` low base-`B` digits of `x` (lowest first), `B = 2^w`. -/
def digits (B w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => x % B :: digits B w k (x >>> w)

theorem digits_length (B w : Nat) : ∀ k x, (digits B w k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [digits, digits_length B w k]

theorem revChk_spec (w B tb : Nat) (hB : B = 2 ^ w) :
    ∀ (k x acc v : Nat), revChk w B tb k x acc v = true →
      (∀ d ∈ digits B w k x, d < tb) ∧ x = pack B (digits B w k x) ∧
        v = acc * B ^ k + rpack B (digits B w k x)
  | 0, x, acc, v, h => by
      simp only [revChk, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h1, h2⟩ := h
      simp [digits, pack, rpack, h1, h2]
  | k + 1, x, acc, v, h => by
      simp only [revChk, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨h1, h2⟩ := h
      have ih := revChk_spec w B tb hB k _ _ _ h2
      obtain ⟨ih1, ih2, ih3⟩ := ih
      have r1 : Nat.shiftRight x w = x >>> w := rfl
      have r2 : Nat.mod x B = x % B := rfl
      have r3 : Nat.shiftLeft acc w = acc <<< w := rfl
      have r4 : Nat.add (acc <<< w) (x % B) = acc <<< w + x % B := rfl
      rw [r1] at ih1 ih2 ih3
      rw [r2] at h1 ih3
      rw [r3, r4] at ih3
      have hsr : x >>> w = x / B := by rw [Nat.shiftRight_eq_div_pow, hB]
      have hsl : acc <<< w = acc * B := by rw [Nat.shiftLeft_eq, hB]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        simp only [digits, List.mem_cons] at hd
        rcases hd with hd | hd
        · subst hd; exact h1
        · exact ih1 d hd
      · simp only [digits, pack]
        rw [← ih2, hsr]
        exact (Nat.mod_add_div x B).symm
      · simp only [digits, rpack, digits_length]
        rw [ih3, hsl, Nat.pow_succ]
        generalize B ^ k = Q
        generalize rpack B (digits B w k (x >>> w)) = R
        generalize x % B = d
        grind

/-- Sum of a list of naturals. -/
def lsum : List Nat → Nat
  | [] => 0
  | d :: ds => d + lsum ds

theorem mul_mod_pred (B X : Nat) (hB : 1 ≤ B) : (B * X) % (B - 1) = X % (B - 1) := by
  have : B * X = (B - 1) * X + X := by
    have hc := Nat.sub_add_cancel hB
    calc B * X = (B - 1 + 1) * X := by rw [hc]
      _ = (B - 1) * X + X := by rw [Nat.add_mul, Nat.one_mul]
  rw [this, Nat.mul_add_mod]

theorem pow_mul_mod_pred (B X : Nat) (hB : 1 ≤ B) : ∀ k, (X * B ^ k) % (B - 1) = X % (B - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (X * B ^ k) B, mul_mod_pred B _ hB,
      pow_mul_mod_pred B X hB k]

theorem pack_mod (B : Nat) (hB : 1 ≤ B) : ∀ ds, pack B ds % (B - 1) = lsum ds % (B - 1)
  | [] => rfl
  | d :: ds => by
    simp only [pack, lsum]
    rw [Nat.add_mod, mul_mod_pred B _ hB, ← Nat.add_mod, Nat.add_mod, pack_mod B hB ds, ← Nat.add_mod]

theorem rpack_mod (B : Nat) (hB : 1 ≤ B) : ∀ ds, rpack B ds % (B - 1) = lsum ds % (B - 1)
  | [] => rfl
  | d :: ds => by
    simp only [rpack, lsum]
    rw [Nat.add_mod, pow_mul_mod_pred B d hB, ← Nat.add_mod, Nat.add_mod, rpack_mod B hB ds,
      ← Nat.add_mod]

theorem lsum_le (T : Nat) : ∀ ds : List Nat, (∀ d ∈ ds, d < T) → lsum ds ≤ ds.length * (T - 1)
  | [], _ => by simp [lsum]
  | d :: ds, h => by
    simp only [lsum, List.length_cons, Nat.succ_mul]
    have := h d (by simp)
    have := lsum_le T ds (fun x hx => h x (by simp [hx]))
    omega

/-- The digit sum is read off as a residue when it is `< B - 1`. -/
theorem pack_mod_eq (B T : Nat) (ds : List Nat) (hT : ∀ d ∈ ds, d < T)
    (hB : ds.length * (T - 1) < B - 1) : pack B ds % (B - 1) = lsum ds := by
  rw [pack_mod B (by omega), Nat.mod_eq_of_lt]
  have := lsum_le T ds hT; omega

theorem rpack_mod_eq (B T : Nat) (ds : List Nat) (hT : ∀ d ∈ ds, d < T)
    (hB : ds.length * (T - 1) < B - 1) : rpack B ds % (B - 1) = lsum ds := by
  rw [rpack_mod B (by omega), Nat.mod_eq_of_lt]
  have := lsum_le T ds hT; omega

end PDCert.Pack
