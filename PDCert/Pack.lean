/-!
# Kronecker substitution: one big product gives a dot product (core Lean only)

`pack B [d₀, d₁, …] = d₀ + B d₁ + B² d₂ + …` and `rpack B [d₀, …, d_{m-1}] = ∑ d_k B^(m-1-k)`.
If all digits are `< T` and `m (T-1)² < B`, then
  `(pack B a * rpack B b / B^(m-1)) % B = ∑_k a_k b_k`   (`kron_extract`).
-/

namespace PDCert.Pack

def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * pack B ds

def rpack (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * B ^ ds.length + rpack B ds

def ldot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + ldot as bs

/-- Low part of the product (digits below position `m - 1`). -/
def low (B : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, _ :: bs => a * rpack B bs + B * low B as bs

/-- High part of the product (digits above position `m - 1`), divided by `B^m`. -/
def high (B : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | _ :: as, b :: bs => pack B as * b + high B as bs

/-- Geometric sum `∑_{e<k} B^e`. -/
def geo (B : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + B * geo B k

theorem geo_succ' (B k : Nat) : geo B (k + 1) = geo B k + B ^ k := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    show 1 + B * geo B (k + 1) = (1 + B * geo B k) + B ^ (k + 1)
    rw [ih, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (B ^ k) B]
    omega

theorem geo_mul (B k : Nat) (hB : 1 ≤ B) : (B - 1) * geo B k + 1 = B ^ k := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo_succ', Nat.mul_add, Nat.pow_succ]
    have h1 : (B - 1) * B ^ k + B ^ k = B ^ k * B := by
      have hc := Nat.sub_add_cancel hB
      calc (B - 1) * B ^ k + B ^ k = (B - 1 + 1) * B ^ k := by rw [Nat.add_mul, Nat.one_mul]
        _ = B ^ k * B := by rw [hc, Nat.mul_comm]
    omega

/-- The algebraic identity behind Kronecker substitution. -/
theorem kron_split (B : Nat) (a b : List Nat) (h : a.length = b.length) :
    pack B a * rpack B b = low B a b + ldot a b * B ^ (a.length - 1) + B ^ a.length * high B a b := by
  induction a generalizing b with
  | nil => simp [pack, low, ldot, high]
  | cons a0 as ih =>
    cases b with
    | nil => simp at h
    | cons b0 bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih bs h
      cases as with
      | nil =>
        cases bs with
        | nil => simp [pack, rpack, low, ldot, high]
        | cons _ _ => simp at h
      | cons a1 as' =>
        have hbs : bs.length = as'.length + 1 := by simp at h; omega
        have hl1 : (a0 :: a1 :: as').length - 1 = as'.length + 1 := by simp
        have hl2 : (a0 :: a1 :: as').length = as'.length + 1 + 1 := by simp
        have hl3 : (a1 :: as').length - 1 = as'.length := by simp
        have hl4 : (a1 :: as').length = as'.length + 1 := by simp
        rw [hl3, hl4] at ih'
        rw [hl1, hl2]
        show (a0 + B * pack B (a1 :: as')) * (b0 * B ^ bs.length + rpack B bs) =
          (a0 * rpack B bs + B * low B (a1 :: as') bs) + (a0 * b0 + ldot (a1 :: as') bs) * B ^ (as'.length + 1)
          + B ^ (as'.length + 1 + 1) * (pack B (a1 :: as') * b0 + high B (a1 :: as') bs)
        have hq : B ^ (as'.length + 1 + 1) = B ^ as'.length * B * B := by simp [Nat.pow_succ]
        have hq1 : B ^ (as'.length + 1) = B ^ as'.length * B := Nat.pow_succ ..
        rw [hbs, hq, hq1]
        rw [hq1] at ih'
        generalize pack B (a1 :: as') = P at ih' ⊢
        generalize rpack B bs = R at ih' ⊢
        generalize low B (a1 :: as') bs = Lo at ih' ⊢
        generalize ldot (a1 :: as') bs = D at ih' ⊢
        generalize high B (a1 :: as') bs = H at ih' ⊢
        generalize B ^ as'.length = Q at ih' ⊢
        grind

theorem rpack_le (B T : Nat) (b : List Nat) (hb : ∀ x ∈ b, x < T) :
    rpack B b ≤ (T - 1) * geo B b.length := by
  induction b with
  | nil => simp [rpack, geo]
  | cons b0 bs ih =>
    simp only [rpack, List.length_cons]
    have h0 : b0 ≤ T - 1 := by have := hb b0 (by simp); omega
    have ih' := ih (fun x hx => hb x (by simp [hx]))
    rw [geo_succ', Nat.mul_add]
    have : b0 * B ^ bs.length ≤ (T - 1) * B ^ bs.length := Nat.mul_le_mul_right _ h0
    omega

theorem pack_le_geo (B T : Nat) (a : List Nat) (ha : ∀ x ∈ a, x < T) :
    pack B a ≤ (T - 1) * geo B a.length := by
  induction a with
  | nil => simp [pack, geo]
  | cons a0 as ih =>
    simp only [pack, List.length_cons, geo]
    have h0 : a0 ≤ T - 1 := by have := ha a0 (by simp); omega
    have ih' := ih (fun x hx => ha x (by simp [hx]))
    have : B * pack B as ≤ B * ((T - 1) * geo B as.length) := Nat.mul_le_mul_left _ ih'
    rw [Nat.mul_add, Nat.mul_one]
    have : B * ((T - 1) * geo B as.length) = (T - 1) * (B * geo B as.length) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    omega

theorem ldot_le (T : Nat) (a b : List Nat) (ha : ∀ x ∈ a, x < T) (hb : ∀ x ∈ b, x < T) :
    ldot a b ≤ a.length * ((T - 1) * (T - 1)) := by
  induction a generalizing b with
  | nil => simp [ldot]
  | cons a0 as ih =>
    cases b with
    | nil => simp [ldot]
    | cons b0 bs =>
      simp only [ldot, List.length_cons]
      have h0 : a0 ≤ T - 1 := by have := ha a0 (by simp); omega
      have h1 : b0 ≤ T - 1 := by have := hb b0 (by simp); omega
      have := ih bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
      have : a0 * b0 ≤ (T - 1) * (T - 1) := Nat.mul_le_mul h0 h1
      rw [Nat.succ_mul]
      omega

/-- Bound on the low part: `low ≤ m (T-1)² geo (m-1)`. -/
theorem low_le (B T : Nat) (a b : List Nat) (h : a.length = b.length)
    (ha : ∀ x ∈ a, x < T) (hb : ∀ x ∈ b, x < T) :
    low B a b ≤ a.length * ((T - 1) * (T - 1)) * geo B (a.length - 1) := by
  induction a generalizing b with
  | nil => simp [low]
  | cons a0 as ih =>
    cases b with
    | nil => simp at h
    | cons b0 bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [low, List.length_cons, Nat.add_sub_cancel]
      have h0 : a0 ≤ T - 1 := by have := ha a0 (by simp); omega
      have ih' := ih bs h (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
      have hr := rpack_le B T bs (fun x hx => hb x (by simp [hx]))
      rw [← h] at hr
      have t1 : a0 * rpack B bs ≤ (T - 1) * (T - 1) * geo B as.length := by
        calc a0 * rpack B bs ≤ (T - 1) * ((T - 1) * geo B as.length) := Nat.mul_le_mul h0 hr
          _ = (T - 1) * (T - 1) * geo B as.length := by rw [Nat.mul_assoc]
      -- B * geo (k-1) ≤ geo k
      have hg : B * geo B (as.length - 1) ≤ geo B as.length := by
        cases hk : as.length with
        | zero => simp [geo]
        | succ k => simp only [Nat.add_sub_cancel, geo]; omega
      have t2 : B * low B as bs ≤ as.length * ((T - 1) * (T - 1)) * geo B as.length := by
        calc B * low B as bs ≤ B * (as.length * ((T - 1) * (T - 1)) * geo B (as.length - 1)) :=
              Nat.mul_le_mul_left _ ih'
          _ = as.length * ((T - 1) * (T - 1)) * (B * geo B (as.length - 1)) := by
              simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
          _ ≤ as.length * ((T - 1) * (T - 1)) * geo B as.length := Nat.mul_le_mul_left _ hg
      rw [Nat.succ_mul, Nat.add_mul]
      omega

/-- **Kronecker extraction.** -/
theorem kron_extract (B T : Nat) (a b : List Nat) (h : a.length = b.length) (ha0 : 0 < a.length)
    (ha : ∀ x ∈ a, x < T) (hb : ∀ x ∈ b, x < T) (hB : a.length * ((T - 1) * (T - 1)) < B) :
    (pack B a * rpack B b / B ^ (a.length - 1)) % B = ldot a b := by
  rw [kron_split B a b h]
  have hlow : low B a b < B ^ (a.length - 1) := by
    have h1 := low_le B T a b h ha hb
    have h2 := geo_mul B (a.length - 1) (by omega)
    have h3 : a.length * ((T - 1) * (T - 1)) * geo B (a.length - 1) ≤ (B - 1) * geo B (a.length - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hdot : ldot a b < B := by
    have := ldot_le T a b ha hb
    omega
  have hpos : 0 < B ^ (a.length - 1) := Nat.pow_pos (by omega)
  have hpow : B ^ a.length = B ^ (a.length - 1) * B := by
    cases hk : a.length with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  rw [hpow]
  have e : low B a b + ldot a b * B ^ (a.length - 1) + B ^ (a.length - 1) * B * high B a b
      = low B a b + B ^ (a.length - 1) * (ldot a b + B * high B a b) := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdot]

end PDCert.Pack
