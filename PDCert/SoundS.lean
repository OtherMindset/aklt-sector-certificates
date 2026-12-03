import PDCert.SDD
import PDCert.Digits
import PDCert.Fast
/-!
# Soundness of the packed, scaled checker (part 1: entries)

For row data `U i`, `V j` satisfying `revChk` and the parameter bounds, the quantities computed by
`PDCert.Fast.rowS` for an entry `(i, j)` satisfy
  `(X - Y : Int) = c * M i j - 2^s2 * ∑_{k<n} L i k * L j k`,   `L i k = digit_k (U i) - β`.
-/

namespace PDCert.SoundS
open PDCert PDCert.Pack PDCert.Kron PDCert.Fast

theorem shiftLeft_one (w : Nat) : Nat.shiftLeft 1 w = 2 ^ w := by
  show 1 <<< w = 2 ^ w
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem posPart_sub_negPart (m : Int) : ((posPart m : Nat) : Int) - ((negPart m : Nat) : Int) = m := by
  cases m with
  | ofNat k => simp [posPart, negPart]
  | negSucc k => simp [posPart, negPart, Int.negSucc_eq]

/-- `packOK` gives `revChk` at every index. -/
theorem packOK_getD (w B tb n : Nat) :
    ∀ (U V : List Nat), packOK w B tb n U V = true →
      U.length = V.length ∧ ∀ i, i < U.length → revChk w B tb n (U.getD i 0) 0 (V.getD i 0) = true
  | [], [], _ => ⟨rfl, fun i hi => by simp at hi⟩
  | [], _ :: _, h => by simp [packOK] at h
  | _ :: _, [], h => by simp [packOK] at h
  | u :: us, v :: vs, h => by
    simp only [packOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := packOK_getD w B tb n us vs h2
    refine ⟨by simp [ih1], ?_⟩
    intro i hi
    cases i with
    | zero => simpa using h1
    | succ i => simpa using ih2 i (by simp at hi; omega)

/-- Shift a `sumTo` by one index. -/
theorem sumTo_shift (f : Nat → Int) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n
  | 0 => by simp
  | n + 1 => by
    rw [sumTo_succ, sumTo_shift f n, sumTo_succ]
    omega

/-- The offset dot product. -/
theorem offset_dot (β : Int) : ∀ (a b : List Nat), a.length = b.length →
    sumTo (fun k => (((a.getD k 0 : Nat) : Int) - β) * (((b.getD k 0 : Nat) : Int) - β)) a.length
      = (ldot a b : Int) - β * (lsum a : Int) - β * (lsum b : Int) + (a.length : Int) * (β * β)
  | [], [], _ => by simp [ldot, lsum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, sumTo_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [offset_dot β xs ys h]
    simp only [ldot, lsum, Int.natCast_add, Int.natCast_mul]
    grind

theorem shl (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem tagsS_getD (beta mask s2 : Nat) :
    ∀ (L : List Nat) (i : Nat), i < L.length →
      (tagsS beta mask s2 L).getD i 0 = Nat.shiftLeft (Nat.mul beta (Nat.mod (L.getD i 0) mask)) s2
  | [], i, h => by simp at h
  | u :: us, 0, _ => by simp [tagsS]
  | u :: us, i + 1, h => by
    simp only [tagsS, List.getD_cons_succ]
    exact tagsS_getD beta mask s2 us i (by simp at h; omega)

/-- Digits and packings of row `i`, from `packOK`. -/
theorem row_digits (w beta n : Nat) (U V : List Nat)
    (hpack : packOK w (2 ^ w) (2 * beta) n U V = true) (i : Nat) (hi : i < U.length) :
    (∀ d ∈ digits (2 ^ w) w n (U.getD i 0), d < 2 * beta) ∧
      U.getD i 0 = pack (2 ^ w) (digits (2 ^ w) w n (U.getD i 0)) ∧
      V.getD i 0 = rpack (2 ^ w) (digits (2 ^ w) w n (U.getD i 0)) := by
  obtain ⟨_, h2⟩ := packOK_getD w (2 ^ w) (2 * beta) n U V hpack
  obtain ⟨a, b, c⟩ := revChk_spec w (2 ^ w) (2 * beta) rfl n _ 0 _ (h2 i hi)
  exact ⟨a, b, by simpa using c⟩

/-- **Entry identity.** The `Nat` quantities `X`, `Y` formed by the checker for entry `(i, j)`
satisfy `X - Y = c m - 2^s2 ∑_k L i k L j k`. -/
theorem entry_eq (n c w beta s2 : Nat) (U V : List Nat)
    (hpar : n * (4 * (beta * beta)) < 2 ^ w) (hn : 0 < n)
    (hU : U.length = n) (hpack : packOK w (2 ^ w) (2 * beta) n U V = true)
    (i j : Nat) (hi : i < n) (hj : j < n) (m : Int) :
    ((xPart c (Nat.shiftLeft (Nat.mul beta (Nat.mod (U.getD i 0) (2 ^ w - 1))) s2)
        (Nat.shiftLeft (Nat.mul beta (Nat.mod (V.getD j 0) (2 ^ w - 1))) s2) m : Nat) : Int)
      - ((yPartS c (Nat.shiftLeft (Nat.mul n (Nat.mul beta beta)) s2) (2 ^ w) (Nat.mul w (Nat.sub n 1)) s2
          (U.getD i 0) (V.getD j 0) m : Nat) : Int)
    = c * m - 2 ^ s2 * sumTo (fun k =>
        ((((digits (2 ^ w) w n (U.getD i 0)).getD k 0 : Nat) : Int) - beta) *
        ((((digits (2 ^ w) w n (U.getD j 0)).getD k 0 : Nat) : Int) - beta)) n := by
  obtain ⟨di, hUi, hVi⟩ := row_digits w beta n U V hpack i (by omega)
  obtain ⟨dj, hUj, hVj⟩ := row_digits w beta n U V hpack j (by omega)
  generalize hDi : digits (2 ^ w) w n (U.getD i 0) = Di at di hUi hVi
  generalize hDj : digits (2 ^ w) w n (U.getD j 0) = Dj at dj hUj hVj
  have hli : Di.length = n := by rw [← hDi, digits_length]
  have hlj : Dj.length = n := by rw [← hDj, digits_length]
  -- beta ≥ 1 (some digit exists and is < 2 beta)
  have hb1 : 1 ≤ beta := by
    cases Di with
    | nil => simp at hli; omega
    | cons d _ => have := di d (by simp); omega
  have hB : n * ((2 * beta - 1) * (2 * beta - 1)) < 2 ^ w := by
    have : (2 * beta - 1) * (2 * beta - 1) ≤ 4 * (beta * beta) := by
      have := Nat.mul_le_mul (Nat.sub_le (2 * beta) 1) (Nat.sub_le (2 * beta) 1)
      calc (2 * beta - 1) * (2 * beta - 1) ≤ 2 * beta * (2 * beta) := this
        _ = 4 * (beta * beta) := by grind
    calc n * ((2 * beta - 1) * (2 * beta - 1)) ≤ n * (4 * (beta * beta)) := Nat.mul_le_mul_left _ this
      _ < 2 ^ w := hpar
  have hB2 : n * (2 * beta - 1) < 2 ^ w - 1 := by
    have h1 : n * (2 * beta - 1) + n ≤ n * (4 * (beta * beta)) := by
      rw [← Nat.mul_succ]
      apply Nat.mul_le_mul_left
      have : 2 * beta ≤ 4 * (beta * beta) := by
        have := Nat.mul_le_mul (Nat.le_refl (2 * beta)) (show 1 ≤ 2 * beta by omega)
        calc 2 * beta = 2 * beta * 1 := by omega
          _ ≤ 2 * beta * (2 * beta) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (beta * beta) := by grind
      omega
    omega
  -- the packed product
  have hS : Nat.mod (Nat.shiftRight (Nat.mul (U.getD i 0) (V.getD j 0)) (Nat.mul w (Nat.sub n 1))) (2 ^ w)
      = ldot Di Dj := by
    show (U.getD i 0 * V.getD j 0) >>> (w * (n - 1)) % 2 ^ w = ldot Di Dj
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, hUi, hVj, ← hli]
    exact kron_extract (2 ^ w) (2 * beta) Di Dj (by omega) (by omega) di dj (by rw [hli]; exact hB)
  have hti : Nat.mod (U.getD i 0) (2 ^ w - 1) = lsum Di := by
    show U.getD i 0 % (2 ^ w - 1) = lsum Di
    rw [hUi]; exact pack_mod_eq (2 ^ w) (2 * beta) Di di (by rw [hli]; exact hB2)
  have htj : Nat.mod (V.getD j 0) (2 ^ w - 1) = lsum Dj := by
    show V.getD j 0 % (2 ^ w - 1) = lsum Dj
    rw [hVj]; exact rpack_mod_eq (2 ^ w) (2 * beta) Dj dj (by rw [hlj]; exact hB2)
  have hsum := offset_dot (beta : Int) Di Dj (by omega)
  rw [hli] at hsum
  rw [hsum]
  unfold xPart yPartS
  rw [hS, hti, htj]
  have hpm := posPart_sub_negPart m
  simp only [shl, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul,
    Int.natCast_pow]
  generalize ((posPart m : Nat) : Int) = P at hpm ⊢
  generalize ((negPart m : Nat) : Int) = Q at hpm ⊢
  subst hpm
  grind

/-! ### The row pass -/

/-- `∑_{j<k} f j` over `Nat`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => nsum f k + f k

theorem nsum_shift (f : Nat → Nat) : ∀ k, nsum f (k + 1) = f 0 + nsum (fun j => f (j + 1)) k
  | 0 => by simp [nsum]
  | k + 1 => by
    show nsum f (k + 1) + f (k + 1) = f 0 + (nsum (fun j => f (j + 1)) k + f (k + 1))
    rw [nsum_shift f k]; omega

theorem nsum_congr {f g : Nat → Nat} : ∀ k, (∀ j, j < k → f j = g j) → nsum f k = nsum g k
  | 0, _ => rfl
  | k + 1, h => by
    show nsum f k + f k = nsum g k + g k
    rw [nsum_congr k (fun j hj => h j (by omega)), h k (by omega)]

section row
variable (c K0 B sh s2 Ui ti : Nat)

/-- `|E i j|` as computed by the checker. -/
def absE (m : Int) (v t : Nat) : Nat :=
  Nat.add (Nat.sub (xPart c ti t m) (yPartS c K0 B sh s2 Ui v m)) (Nat.sub (yPartS c K0 B sh s2 Ui v m) (xPart c ti t m))

/-- `max(E i j, 0)` as computed by the checker. -/
def posE (m : Int) (v t : Nat) : Nat :=
  Nat.sub (xPart c ti t m) (yPartS c K0 B sh s2 Ui v m)

theorem rowS_spec : ∀ (Mi : List Int) (Vs Ts acc out : List Nat) (R : Nat),
    rowS c K0 B sh s2 Ui ti R Mi Vs Ts acc = some out →
      0 < Mi.length ∧ acc.length = Mi.length ∧ Mi.length ≤ Vs.length ∧ Mi.length ≤ Ts.length ∧
      out.length = Mi.length - 1 ∧
      (∀ j, j < Mi.length - 1 →
        out.getD j 0 = acc.getD j 0 + absE c K0 B sh s2 Ui ti (Mi.getD j 0) (Vs.getD j 0) (Ts.getD j 0)) ∧
      R + nsum (fun j => absE c K0 B sh s2 Ui ti (Mi.getD j 0) (Vs.getD j 0) (Ts.getD j 0)) (Mi.length - 1)
        + acc.getD (Mi.length - 1) 0
        < posE c K0 B sh s2 Ui ti (Mi.getD (Mi.length - 1) 0) (Vs.getD (Mi.length - 1) 0) (Ts.getD (Mi.length - 1) 0)
  | [], _, _, _, _, _, h => by simp [rowS] at h
  | [_], [], _, _, _, _, h => by simp [rowS] at h
  | [_], _ :: _, [], _, _, _, h => by simp [rowS] at h
  | [_], _ :: _, _ :: _, [], _, _, h => by simp [rowS] at h
  | [_], _ :: _, _ :: _, _ :: _ :: _, _, _, h => by simp [rowS] at h
  | [m], v :: vs, t :: ts, [a], out, R, h => by
    simp only [rowS] at h
    split at h
    · next hb =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Nat.blt_eq] at hb
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun j hj => by simp at hj, ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, nsum, List.getD_cons_zero]
      unfold posE
      simpa using hb
    · simp at h
  | _ :: _ :: _, [], _, _, _, _, h => by simp [rowS] at h
  | _ :: _ :: _, _ :: _, [], _, _, _, h => by simp [rowS] at h
  | _ :: _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [rowS] at h
  | _ :: _ :: _, _ :: _, _ :: _, [_], _, _, h => by simp [rowS] at h
  | m :: m' :: ms, v :: vs, t :: ts, a :: a' :: as, out, R, h => by
    simp only [rowS] at h
    split at h
    · simp at h
    · next rest hrest =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := rowS_spec (m' :: ms) vs ts (a' :: as) rest _ hrest
      simp only [List.length_cons] at h2 h3 h4 h5 h6 h7 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp [absE]
        | succ j =>
          simp only [List.getD_cons_succ]
          exact h6 j (by omega)
      · have hk : ms.length + 1 + 1 - 1 = (ms.length + 1 - 1) + 1 := by omega
        rw [hk, nsum_shift]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        unfold absE at h7 ⊢
        simp only [Nat.add_eq] at h7 ⊢
        omega

end row

/-! ### The run over all rows -/

theorem rowsShape_spec : ∀ (a : Nat) (M : List (List Int)), rowsShape a M = true →
    ∀ i, i < M.length → (M.getD i []).length = a + i + 1
  | _, [], _, i, h => by simp at h
  | a, r :: rs, h, i, hi => by
    simp only [rowsShape, Bool.and_eq_true, Nat.beq_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      have := rowsShape_spec (a + 1) rs h.2 i (by simp at hi; omega)
      omega

theorem drop_cons_getD {α : Type} (l : List α) (d : α) (a : Nat) (h : a < l.length) :
    l.drop a = l.getD a d :: l.drop (a + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

section run
variable (c K0 B sh s2 n : Nat) (M : List (List Int)) (U Tu V Ts : List Nat)

/-- `|E i j|` with global indices. -/
def A (i j : Nat) : Nat :=
  absE c K0 B sh s2 (U.getD i 0) (Tu.getD i 0) ((M.getD i []).getD j 0) (V.getD j 0) (Ts.getD j 0)

/-- `max(E i i, 0)` with global indices. -/
def P (i : Nat) : Nat :=
  posE c K0 B sh s2 (U.getD i 0) (Tu.getD i 0) ((M.getD i []).getD i 0) (V.getD i 0) (Ts.getD i 0)

theorem runRowsS_spec (hM : M.length = n) (hU : U.length = n) (hT : Tu.length = n)
    (hshape : rowsShape 0 M = true) :
    ∀ k, k ≤ n → ∀ s, runRowsS c K0 B sh s2 V Ts (M.drop (n - k)) (U.drop (n - k)) (Tu.drop (n - k))
        (some (List.replicate n 0)) = some s →
      s.length = n - k ∧
      (∀ j, j < n - k → s.getD j 0 = nsum (fun q => A c K0 B sh s2 M U Tu V Ts (n - k + q) j) k) ∧
      (∀ i, n - k ≤ i → i < n →
        nsum (fun j => A c K0 B sh s2 M U Tu V Ts i j) i
          + nsum (fun q => A c K0 B sh s2 M U Tu V Ts (i + 1 + q) i) (n - 1 - i)
          < P c K0 B sh s2 M U Tu V Ts i)
  | 0, _, s, h => by
    simp only [Nat.sub_zero] at h ⊢
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega),
      List.drop_of_length_le (by omega)] at h
    simp only [runRowsS, Option.some.injEq] at h
    subst h
    refine ⟨by simp, fun j hj => ?_, fun i h1 h2 => by omega⟩
    simp only [nsum]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
    rfl
  | k + 1, hk, s, h => by
    have ha : n - (k + 1) < n := by omega
    rw [drop_cons_getD M [] _ (by omega), drop_cons_getD U 0 _ (by omega),
      drop_cons_getD Tu 0 _ (by omega)] at h
    simp only [runRowsS] at h
    have e1 : n - (k + 1) + 1 = n - k := by omega
    rw [e1] at h
    split at h
    · simp at h
    · next acc hacc =>
      obtain ⟨i1, i2, i3⟩ := runRowsS_spec hM hU hT hshape k (by omega) acc hacc
      have hlen := rowsShape_spec 0 M hshape (n - (k + 1)) (by omega)
      obtain ⟨_, r2, _, _, r5, r6, r7⟩ := rowS_spec c K0 B sh s2 _ _ _ _ _ _ _ _ h
      simp only [Nat.zero_add] at hlen
      rw [hlen] at r2 r5 r6 r7
      simp only [Nat.add_sub_cancel] at r5 r6 r7
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj
        rw [r6 j hj, i2 j (by omega), nsum_shift]
        simp only [Nat.add_zero]
        have : ∀ q, n - (k + 1) + (q + 1) = n - k + q := by intro q; omega
        simp only [this]
        unfold A
        omega
      · intro i h1 h2
        by_cases hi : i = n - (k + 1)
        · subst hi
          have e2 : n - 1 - (n - (k + 1)) = k := by omega
          rw [e2]
          have hacc' := i2 (n - (k + 1)) (by omega)
          have e3 : ∀ q, n - k + q = n - (k + 1) + 1 + q := by intro q; omega
          simp only [e3] at hacc'
          rw [← hacc']
          unfold A P
          simpa using r7
        · exact i3 i (by omega) h2

end run

/-! ### Assembly -/

/-- Variant of `posDef_of_cert` with a factor `d ≥ 0` in front of the Gram matrix. -/
theorem posDef_of_cert_d (M L : Nat → Nat → Int) (n m : Nat) (c d : Int) (hc : 0 < c) (hd : 0 ≤ d)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hdd : ∀ i, i < n →
      offSum (fun i j => c * M i j - d * sumTo (fun k => L i k * L j k) m) n i
        < c * M i i - d * sumTo (fun k => L i k * L i k) m) :
    PosDefZ M n := by
  intro x hx
  have hE := sdd_posDef (fun i j => c * M i j - d * sumTo (fun k => L i k * L j k) m) n
    (by
      intro i j hi hj
      show c * M i j - _ = c * M j i - _
      rw [hsym i j hi hj]
      congr 2
      apply sumTo_congr; intro k _
      exact Int.mul_comm _ _)
    hdd x hx
  have hlin := qf_sub_smul c M (fun i j => d * sumTo (fun k => L i k * L j k) m) n x
  have hG : qf (fun i j => d * sumTo (fun k => L i k * L j k) m) n x
      = d * qf (fun i j => sumTo (fun k => L i k * L j k) m) n x := by
    unfold qf
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro i _
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro j _
    rw [Int.mul_assoc]
  have hG0 := gram_nonneg L n m x
  have hdG : 0 ≤ d * qf (fun i j => sumTo (fun k => L i k * L j k) m) n x := Int.mul_nonneg hd hG0
  rw [hlin, hG] at hE
  have : 0 < c * qf M n x := by omega
  rcases Int.lt_or_le 0 (qf M n x) with h | h
  · exact h
  · have : c * qf M n x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
    omega

theorem nsum_cast (f : Nat → Nat) : ∀ k, ((nsum f k : Nat) : Int) = sumTo (fun j => (f j : Int)) k
  | 0 => rfl
  | k + 1 => by
    show ((nsum f k + f k : Nat) : Int) = sumTo _ k + _
    rw [Int.natCast_add, nsum_cast f k]

theorem sumTo_split (f : Nat → Int) (n i : Nat) (hi : i < n) :
    sumTo f n = sumTo f i + f i + sumTo (fun q => f (i + 1 + q)) (n - 1 - i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - 1 - i, by omega⟩
  have e : i + 1 + k - 1 - i = k := by omega
  rw [e]
  clear hi e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega, sumTo_succ, ih, sumTo_succ]
    omega

/-- Lower-triangle storage of a symmetric matrix. -/
def symOf (M : List (List Int)) (i j : Nat) : Int :=
  if j ≤ i then (M.getD i []).getD j 0 else (M.getD j []).getD i 0

theorem symOf_symm (M : List (List Int)) (i j : Nat) : symOf M i j = symOf M j i := by
  unfold symOf
  by_cases h1 : j ≤ i
  · by_cases h2 : i ≤ j
    · have : i = j := by omega
      subst this; rfl
    · simp [h1, h2]
  · simp [h1, show i ≤ j by omega]

/-- The full (unchunked) packed check. -/
def fullOK (n c w beta s2 : Nat) (M : List (List Int)) (U V : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub n 1)
  let K0 := Nat.shiftLeft (Nat.mul n (Nat.mul beta beta)) s2
  Nat.blt 0 c && Nat.blt 0 n && Nat.blt (Nat.mul n (Nat.mul 4 (Nat.mul beta beta))) B &&
    Nat.beq M.length n && Nat.beq U.length n && rowsShape 0 M &&
    packOK w B (Nat.mul 2 beta) n U V &&
    optBeq (runRowsS c K0 B sh s2 V (tagsS beta (Nat.sub B 1) s2 V) M U
      (tagsS beta (Nat.sub B 1) s2 U) (some (List.replicate n 0))) []

theorem tagsS_length (beta mask s2 : Nat) : ∀ L : List Nat, (tagsS beta mask s2 L).length = L.length
  | [] => rfl
  | _ :: us => by simp [tagsS, tagsS_length beta mask s2 us]

theorem abs_sub_nat (X Y : Nat) :
    ((Nat.add (Nat.sub X Y) (Nat.sub Y X) : Nat) : Int) = iabs ((X : Int) - (Y : Int)) := by
  unfold iabs
  rcases Nat.le_total X Y with h | h
  · have e : (X : Int) - Y = -((Y - X : Nat) : Int) := by omega
    rw [e, Int.natAbs_neg, Int.natAbs_natCast]
    show ((X - Y + (Y - X) : Nat) : Int) = ((Y - X : Nat) : Int)
    omega
  · have e : (X : Int) - Y = ((X - Y : Nat) : Int) := by omega
    rw [e, Int.natAbs_natCast]
    show ((X - Y + (Y - X) : Nat) : Int) = ((X - Y : Nat) : Int)
    omega

/-- **Soundness of the packed, scaled checker.** If `fullOK` accepts, the symmetric matrix stored
(lower triangle) in `M` is positive definite (over integer, hence rational, vectors). -/
theorem fullOK_sound (n c w beta s2 : Nat) (M : List (List Int)) (U V : List Nat)
    (h : fullOK n c w beta s2 M U V = true) : PosDefZ (symOf M) n := by
  simp only [fullOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hn⟩, hpar⟩, hM⟩, hU⟩, hshape⟩, hpack⟩, hrun⟩ := h
  rw [shiftLeft_one] at hpar hpack hrun
  generalize hTu : tagsS beta (Nat.sub (2 ^ w) 1) s2 U = Tu at hrun
  generalize hTs : tagsS beta (Nat.sub (2 ^ w) 1) s2 V = Ts at hrun
  generalize hK : Nat.shiftLeft (Nat.mul n (Nat.mul beta beta)) s2 = K0 at hrun
  generalize hsh : Nat.mul w (Nat.sub n 1) = sh at hrun
  have hTl : Tu.length = n := by rw [← hTu, tagsS_length]; exact hU
  have hrun' : runRowsS c K0 (2 ^ w) sh s2 V Ts (M.drop (n - n)) (U.drop (n - n)) (Tu.drop (n - n))
      (some (List.replicate n 0)) = some [] := by
    simp only [Nat.sub_self, List.drop_zero]
    revert hrun
    cases runRowsS c K0 (2 ^ w) sh s2 V Ts M U Tu (some (List.replicate n 0)) with
    | none => simp [optBeq]
    | some l =>
      intro hl
      cases l with
      | nil => rfl
      | cons _ _ => simp [optBeq, listBeq] at hl
  obtain ⟨_, _, hcond⟩ := runRowsS_spec c K0 (2 ^ w) sh s2 n M U Tu V Ts hM hU hTl hshape n (Nat.le_refl n) [] hrun'
  -- the factor
  let D := fun i => digits (2 ^ w) w n (U.getD i 0)
  let L : Nat → Nat → Int := fun i k => (((D i).getD k 0 : Nat) : Int) - beta
  have hV : V.length = n := by
    have := (packOK_getD w (2 ^ w) (Nat.mul 2 beta) n U V hpack).1; omega
  -- entries
  have hentry : ∀ i j, j ≤ i → i < n →
      ((xPart c (Tu.getD i 0) (Ts.getD j 0) ((M.getD i []).getD j 0) : Nat) : Int)
        - ((yPartS c K0 (2 ^ w) sh s2 (U.getD i 0) (V.getD j 0) ((M.getD i []).getD j 0) : Nat) : Int)
      = c * symOf M i j - 2 ^ s2 * sumTo (fun k => L i k * L j k) n := by
    intro i j hji hi
    subst hTu hTs hK hsh
    rw [tagsS_getD _ _ _ U i (by omega), tagsS_getD _ _ _ V j (by omega)]
    have := entry_eq n c w beta s2 U V hpar hn hU hpack i j hi (by omega) ((M.getD i []).getD j 0)
    simp only [Nat.sub_eq] at this ⊢
    rw [this]
    simp [symOf, hji, L, D]
  apply posDef_of_cert_d (symOf M) L n n c (2 ^ s2) (by omega) (Int.pow_nonneg (by omega))
    (fun i j _ _ => symOf_symm M i j)
  intro i hi
  have hci := hcond i (by omega) hi
  let E : Nat → Nat → Int := fun i j => c * symOf M i j - 2 ^ s2 * sumTo (fun k => L i k * L j k) n
  have hEsym : ∀ i j, E i j = E j i := by
    intro i j
    show c * symOf M i j - _ = c * symOf M j i - _
    rw [symOf_symm M i j]
    congr 2
    apply sumTo_congr; intro k _
    exact Int.mul_comm _ _
  have hA : ∀ i j, j ≤ i → i < n → ((A c K0 (2 ^ w) sh s2 M U Tu V Ts i j : Nat) : Int) = iabs (E i j) := by
    intro i j hji hi'
    unfold A absE
    rw [abs_sub_nat, hentry i j hji hi']
  have hP : ((P c K0 (2 ^ w) sh s2 M U Tu V Ts i : Nat) : Int) = E i i := by
    have hpos : 0 < P c K0 (2 ^ w) sh s2 M U Tu V Ts i := by omega
    have := hentry i i (Nat.le_refl i) hi
    show _ = c * symOf M i i - 2 ^ s2 * sumTo (fun k => L i k * L i k) n
    rw [← this]
    unfold P posE at hpos ⊢
    simp only [Nat.sub_eq] at hpos ⊢
    omega
  show offSum E n i < E i i
  rw [← hP]
  unfold offSum
  rw [sumTo_split _ n i hi]
  simp only [ite_true]
  have h1 : sumTo (fun j => if j = i then 0 else iabs (E i j)) i
      = ((nsum (fun j => A c K0 (2 ^ w) sh s2 M U Tu V Ts i j) i : Nat) : Int) := by
    rw [nsum_cast]
    apply sumTo_congr; intro j hj
    rw [if_neg (by omega), hA i j (by omega) hi]
  have h2 : sumTo (fun q => if i + 1 + q = i then 0 else iabs (E i (i + 1 + q))) (n - 1 - i)
      = ((nsum (fun q => A c K0 (2 ^ w) sh s2 M U Tu V Ts (i + 1 + q) i) (n - 1 - i) : Nat) : Int) := by
    rw [nsum_cast]
    apply sumTo_congr; intro q hq
    rw [if_neg (by omega), hEsym, hA (i + 1 + q) i (by omega) (by omega)]
  rw [h1, h2]
  omega

/-! ### Chunks -/

theorem runRowsS_append (c K0 B sh s2 : Nat) (Vs Ts : List Nat) :
    ∀ (Ma : List (List Int)) (Mb : List (List Int)) (Ua Ub Ta Tb : List Nat) (s : Option (List Nat)),
      Ma.length = Ua.length → Ma.length = Ta.length →
      runRowsS c K0 B sh s2 Vs Ts (Ma ++ Mb) (Ua ++ Ub) (Ta ++ Tb) s
        = runRowsS c K0 B sh s2 Vs Ts Ma Ua Ta (runRowsS c K0 B sh s2 Vs Ts Mb Ub Tb s)
  | [], Mb, [], Ub, [], Tb, s, _, _ => rfl
  | [], _, _ :: _, _, _, _, _, h, _ => by simp at h
  | [], _, [], _, _ :: _, _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, _, _ :: _, _, [], _, _, _, h => by simp at h
  | Mi :: Ma, Mb, u :: Ua, Ub, t :: Ta, Tb, s, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [List.cons_append, runRowsS]
    rw [runRowsS_append c K0 B sh s2 Vs Ts Ma Mb Ua Ub Ta Tb s h1 h2]

theorem tagsS_append (beta mask s2 : Nat) : ∀ (a b : List Nat),
    tagsS beta mask s2 (a ++ b) = tagsS beta mask s2 a ++ tagsS beta mask s2 b
  | [], _ => rfl
  | _ :: a, b => by simp [tagsS, tagsS_append beta mask s2 a b]

theorem packOK_append (w B tb n : Nat) : ∀ (Ua Ub Va Vb : List Nat), Ua.length = Va.length →
    packOK w B tb n (Ua ++ Ub) (Va ++ Vb) = (packOK w B tb n Ua Va && packOK w B tb n Ub Vb)
  | [], _, [], _, _ => by simp [packOK]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | u :: Ua, Ub, v :: Va, Vb, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, packOK, packOK_append w B tb n Ua Ub Va Vb h, Bool.and_assoc]

theorem rowsShape_append : ∀ (a : Nat) (Ma Mb : List (List Int)),
    rowsShape a (Ma ++ Mb) = (rowsShape a Ma && rowsShape (a + Ma.length) Mb)
  | a, [], Mb => by simp [rowsShape]
  | a, r :: Ma, Mb => by
    simp only [List.cons_append, rowsShape, List.length_cons, rowsShape_append (a + 1) Ma Mb, Bool.and_assoc]
    rw [show a + 1 + Ma.length = a + (Ma.length + 1) by omega]

theorem listBeq_eq : ∀ (a b : List Nat), listBeq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listBeq] at h
  | _ :: _, [], h => by simp [listBeq] at h
  | x :: a, y :: b, h => by
    simp only [listBeq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, listBeq_eq a b h.2]

theorem listBeq_refl : ∀ (a : List Nat), listBeq a a = true
  | [] => rfl
  | x :: a => by simp [listBeq, listBeq_refl a]

theorem optBeq_eq (o : Option (List Nat)) (b : List Nat) (h : optBeq o b = true) : o = some b := by
  cases o with
  | none => simp [optBeq] at h
  | some l => simp only [optBeq] at h; rw [listBeq_eq l b h]

/-- A chunk of rows `a, …, a + M.length - 1`. -/
structure Chunk where
  a : Nat
  M : List (List Int)
  U : List Nat
  Vseg : List Nat
  sIn : List Nat
  sOut : List Nat

def catM : List Chunk → List (List Int)
  | [] => []
  | ch :: r => ch.M ++ catM r

def catU : List Chunk → List Nat
  | [] => []
  | ch :: r => ch.U ++ catU r

def catV : List Chunk → List Nat
  | [] => []
  | ch :: r => ch.Vseg ++ catV r

/-- Consecutive chunks are adjacent and pass the state along; the last one starts from `last`. -/
def linked (last : List Nat) : List Chunk → Bool
  | [] => true
  | [ch] => listBeq ch.sIn last
  | ch :: ch' :: r => Nat.beq ch'.a (ch.a + ch.M.length) && listBeq ch.sIn ch'.sOut && linked last (ch' :: r)

theorem chunks_combine (n c w beta s2 : Nat) (V last : List Nat) :
    ∀ (chs : List Chunk) (ch0 : Chunk), (∀ ch ∈ ch0 :: chs, chunkOKS n c w beta s2 ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true) →
      linked last (ch0 :: chs) = true →
      rowsShape ch0.a (catM (ch0 :: chs)) = true ∧ (catU (ch0 :: chs)).length = (catM (ch0 :: chs)).length ∧
      (catU (ch0 :: chs)).length = (catV (ch0 :: chs)).length ∧
      packOK w (Nat.shiftLeft 1 w) (Nat.mul 2 beta) n (catU (ch0 :: chs)) (catV (ch0 :: chs)) = true ∧
      runRowsS c (Nat.shiftLeft (Nat.mul n (Nat.mul beta beta)) s2) (Nat.shiftLeft 1 w) (Nat.mul w (Nat.sub n 1)) s2
        V (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) s2 V) (catM (ch0 :: chs)) (catU (ch0 :: chs))
        (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) s2 (catU (ch0 :: chs))) (some last) = some ch0.sOut
  | [], ch0, hok, hl => by
    have h := hok ch0 (by simp)
    simp only [chunkOKS, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [linked] at hl
    have hs := listBeq_eq _ _ hl
    have hlen := (packOK_getD _ _ _ _ _ _ h3).1
    simp only [catM, catU, catV, List.append_nil]
    refine ⟨h1, h2, hlen, h3, ?_⟩
    rw [← hs]; exact optBeq_eq _ _ h4
  | ch1 :: chs, ch0, hok, hl => by
    have h := hok ch0 (by simp)
    simp only [chunkOKS, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [linked, Bool.and_eq_true, Nat.beq_eq] at hl
    obtain ⟨⟨ha, hs⟩, hl'⟩ := hl
    have hs' := listBeq_eq _ _ hs
    obtain ⟨r1, r2, r3, r4, r5⟩ := chunks_combine n c w beta s2 V last chs ch1
      (fun ch hch => hok ch (List.mem_cons_of_mem _ hch)) hl'
    have hlen := (packOK_getD _ _ _ _ _ _ h3).1
    have hT : ch0.M.length = (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) s2 ch0.U).length := by
      rw [tagsS_length]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show rowsShape ch0.a (ch0.M ++ catM (ch1 :: chs)) = true
      rw [rowsShape_append, h1, ← ha, r1]; rfl
    · show (ch0.U ++ catU (ch1 :: chs)).length = (ch0.M ++ catM (ch1 :: chs)).length
      simp only [List.length_append]; omega
    · show (ch0.U ++ catU (ch1 :: chs)).length = (ch0.Vseg ++ catV (ch1 :: chs)).length
      simp only [List.length_append]; omega
    · show packOK _ _ _ n (ch0.U ++ catU (ch1 :: chs)) (ch0.Vseg ++ catV (ch1 :: chs)) = true
      rw [packOK_append _ _ _ _ _ _ _ _ hlen, h3, r4]; rfl
    · show runRowsS _ _ _ _ _ _ _ (ch0.M ++ catM (ch1 :: chs)) (ch0.U ++ catU (ch1 :: chs))
          (tagsS _ _ _ (ch0.U ++ catU (ch1 :: chs))) _ = _
      rw [tagsS_append, runRowsS_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hT, r5, ← hs']
      exact optBeq_eq _ _ h4

/-- **Chunked certificate ⇒ positive definite.** -/
theorem posDef_of_chunks (n c w beta s2 : Nat) (V : List Nat) (ch0 : Chunk) (chs : List Chunk)
    (hpar : (Nat.blt 0 c && Nat.blt 0 n && Nat.blt (Nat.mul n (Nat.mul 4 (Nat.mul beta beta))) (Nat.shiftLeft 1 w))
      = true)
    (hok : ∀ ch ∈ ch0 :: chs, chunkOKS n c w beta s2 ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true)
    (hl : linked (List.replicate n 0) (ch0 :: chs) = true)
    (ha : ch0.a = 0) (hout : ch0.sOut = []) (hM : (catM (ch0 :: chs)).length = n)
    (hV : catV (ch0 :: chs) = V) :
    PosDefZ (symOf (catM (ch0 :: chs))) n := by
  obtain ⟨r1, r2, _, r4, r5⟩ := chunks_combine n c w beta s2 V (List.replicate n 0) chs ch0 hok hl
  apply fullOK_sound n c w beta s2 (catM (ch0 :: chs)) (catU (ch0 :: chs)) V
  simp only [Bool.and_eq_true, Nat.blt_eq] at hpar
  rw [ha] at r1
  rw [hV] at r4
  rw [hout] at r5
  simp only [fullOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨hpar.1.1, hpar.1.2⟩, hpar.2⟩, hM⟩, by omega⟩, r1⟩, r4⟩, ?_⟩
  rw [r5]; exact listBeq_refl []

end PDCert.SoundS
