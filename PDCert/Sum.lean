/-!
# Finite sums over `Nat` indices (core Lean only)
-/

namespace PDCert

/-- `sumTo f n = ∑_{i < n} f i`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f n

@[simp] theorem sumTo_zero (f : Nat → Int) : sumTo f 0 = 0 := rfl
@[simp] theorem sumTo_succ (f : Nat → Int) (n : Nat) : sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_congr {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

theorem sumTo_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumTo_succ, ih, Int.mul_add]

theorem sumTo_mul_right (c : Int) (f : Nat → Int) (n : Nat) :
    sumTo (fun i => f i * c) n = sumTo f n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumTo_succ, ih, Int.add_mul]

theorem sumTo_le {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumTo_succ]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

@[simp] theorem sumTo_zero_fun (n : Nat) : sumTo (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih]; rfl

theorem sumTo_nonneg {f : Nat → Int} (n : Nat) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo f n := by
  have := sumTo_le (f := fun _ => 0) (g := f) n h
  rw [sumTo_zero_fun] at this
  exact this

theorem sumTo_pos {f : Nat → Int} (n : Nat) (h : ∀ i, i < n → 0 ≤ f i) (k : Nat) (hk : k < n)
    (hpos : 0 < f k) : 0 < sumTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo_succ]
    by_cases hkn : k = n
    · subst hkn
      have := sumTo_nonneg (f := f) k (fun i hi => h i (by omega))
      omega
    · have := ih (fun i hi => h i (by omega)) (by omega)
      have := h n (by omega)
      omega

/-- Fubini for finite double sums. -/
theorem sumTo_comm (f : Nat → Nat → Int) (n m : Nat) :
    sumTo (fun i => sumTo (fun j => f i j) m) n = sumTo (fun j => sumTo (fun i => f i j) n) m := by
  induction n with
  | zero =>
    show (0 : Int) = sumTo (fun j => sumTo (fun i => f i j) 0) m
    rw [sumTo_congr (f := fun j => sumTo (fun i => f i j) 0) (g := fun _ => 0) m (fun j _ => rfl),
      sumTo_zero_fun]
  | succ n ih =>
    simp only [sumTo_succ, ih]
    rw [← sumTo_add]

/-- A sum with a single nonzero term. -/
theorem sumTo_ite_eq (a : Int) (k n : Nat) (hk : k < n) :
    sumTo (fun j => if j = k then a else 0) n = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo_succ]
    by_cases hkn : k = n
    · subst hkn
      have : sumTo (fun j => if j = k then a else 0) k = 0 := by
        rw [sumTo_congr (g := fun _ => 0) k (fun i hi => by simp; omega), sumTo_zero_fun]
      simp [this]
    · rw [ih (by omega)]
      simp [show n ≠ k from fun h => hkn h.symm]

theorem sumTo_mul_sumTo (f g : Nat → Int) (n m : Nat) :
    sumTo f n * sumTo g m = sumTo (fun i => sumTo (fun j => f i * g j) m) n := by
  rw [← sumTo_mul_right]
  apply sumTo_congr
  intro i _
  rw [← sumTo_mul_left]

end PDCert
