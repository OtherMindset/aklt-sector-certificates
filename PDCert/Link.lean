import PDCert.SoundS
/-!
# Linking the certified matrix to the sector data (core Lean only)

For a sector the data are integer matrices `Bz`, `Cz` (lower triangles, rows `0, …, n-1`) and an
integer `n × k` matrix `Y`. Row `i` of `Y` is stored as `k + 2` offset digits
`D i = (β + i + 1, Y i 0 + β, …, Y i (k-1) + β, β - i - 1)`, packed in base `2^w` (`U i`) and in
reversed order (`V i`) as in `PDCert.Kron`. The two extra digits make the packed numbers of different
rows differ in their lowest digit (the kernel hashes a number by its low 64 bits); their contribution
`2 (i + 1) (j + 1)` to `⟨D i, D j⟩` is subtracted exactly. The checker `lchunkOK` verifies, for every
entry `j ≤ i` of its rows,

  `g * M i j = tq * Bz i j - tc * Cz i j + kap * ∑_{l<k} Y i l * Y j l`,

where `M` is the matrix of the positive-definiteness certificate. With `g > 0` this transfers
`PosDefZ M` to the matrix on the right, which is `qd * ρ * t2d * (q B - C + Y' Y'ᵀ)` for
`tq = t2d * qn * ρ`, `tc = t2d * qd`, `kap = qd * ρ * t2n`, `B = Bz`, `C = Cz / ρ`, `q = qn / qd`,
`Y' = 2^J Y`, `t2n / t2d = 4^J`.
-/

namespace PDCert.Link
open PDCert PDCert.Pack PDCert.Kron PDCert.Fast PDCert.SoundS

/-- `⟨D i, D j⟩` from packed data. -/
def ldotY (K0 B sh Ui ti Vj tj : Nat) : Int :=
  Int.subNatNat (yPartS 1 K0 B sh 0 Ui Vj 0) (xPart 1 ti tj 0)

/-- One entry, `g m + 2 kap ri cj = tq b - tc c + kap ⟨D i, D j⟩` with `ri = i + 1`, `cj = j + 1`,
rearranged so that every term is a natural number. -/
def lentry (g tq tc kap K0 B sh Ui ti ri : Nat) (m b c : Int) (Vj tj cj : Nat) : Bool :=
  Nat.beq
    (Nat.add (Nat.add (Nat.mul g (posPart m)) (Nat.mul tq (negPart b)))
      (Nat.add (Nat.mul tc (posPart c))
        (Nat.add (Nat.mul kap (xPart 1 ti tj 0)) (Nat.mul (Nat.mul 2 kap) (Nat.mul ri cj)))))
    (Nat.add (Nat.add (Nat.mul g (negPart m)) (Nat.mul tq (posPart b)))
      (Nat.add (Nat.mul tc (negPart c)) (Nat.mul kap (yPartS 1 K0 B sh 0 Ui Vj 0))))

/-- One row (`ri = i + 1`): entries `j = cj - 1, cj, …` of `M`, `Bz`, `Cz` against columns `V j`, `t j`. -/
def lrow (g tq tc kap K0 B sh Ui ti ri : Nat) : Nat → List Int → List Int → List Int → List Nat → List Nat → Bool
  | _, [], [], [], _, _ => true
  | cj, m :: ms, b :: bs, c :: cs, v :: vs, t :: ts =>
      lentry g tq tc kap K0 B sh Ui ti ri m b c v t cj && lrow g tq tc kap K0 B sh Ui ti ri (Nat.succ cj) ms bs cs vs ts
  | _, _, _, _, _, _ => false

/-- The salt digits of row `ri - 1`: the lowest is `β + ri`, the highest (digit `k + 1`) is `β - ri`. -/
def saltOK (B w k beta ri u : Nat) : Bool :=
  Nat.beq (Nat.mod u B) (Nat.add beta ri) && Nat.beq (Nat.mod (Nat.shiftRight u (Nat.mul w (k + 1))) B) (Nat.sub beta ri)

def lrows (g tq tc kap K0 B sh w k beta : Nat) (Vs Ts : List Nat) :
    Nat → List (List Int) → List (List Int) → List (List Int) → List Nat → List Nat → Bool
  | _, [], [], [], [], [] => true
  | ri, Mi :: Ms, Bi :: Bs, Ci :: Cs, u :: us, t :: ts =>
      saltOK B w k beta ri u && lrow g tq tc kap K0 B sh u t ri 1 Mi Bi Ci Vs Ts &&
        lrows g tq tc kap K0 B sh w k beta Vs Ts (Nat.succ ri) Ms Bs Cs us ts
  | _, _, _, _, _, _ => false

/-- One chunk of rows `a, …, a + M.length - 1`. `V` is the full list of reversed packings. -/
def lchunkOK (k w beta g tq tc kap a : Nat) (M Bs Cs : List (List Int)) (U Vseg V : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 w
  let sh := Nat.mul w (Nat.sub (k + 2) 1)
  let K0 := Nat.shiftLeft (Nat.mul (k + 2) (Nat.mul beta beta)) 0
  rowsShape a M && rowsShape a Bs && rowsShape a Cs && Nat.beq U.length M.length &&
    Nat.beq Bs.length M.length && Nat.beq Cs.length M.length &&
    packOK w B (Nat.mul 2 beta) (k + 2) U Vseg &&
    lrows g tq tc kap K0 B sh w k beta V (tagsS beta (Nat.sub B 1) 0 V) (Nat.succ a) M Bs Cs U (tagsS beta (Nat.sub B 1) 0 U)

/-! ### Soundness -/

theorem lentry_sound {g tq tc kap K0 B sh Ui ti ri : Nat} {m b c : Int} {Vj tj cj : Nat}
    (h : lentry g tq tc kap K0 B sh Ui ti ri m b c Vj tj cj = true) :
    (g : Int) * m + 2 * (kap : Int) * ((ri : Int) * (cj : Int))
      = (tq : Int) * b - (tc : Int) * c + (kap : Int) * ldotY K0 B sh Ui ti Vj tj := by
  simp only [lentry, Nat.beq_eq] at h
  have hI := congrArg (fun x : Nat => (x : Int)) h
  simp only [Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul] at hI
  have hm := posPart_sub_negPart m
  have hb := posPart_sub_negPart b
  have hc := posPart_sub_negPart c
  unfold ldotY
  rw [Int.subNatNat_eq_coe]
  generalize ((posPart m : Nat) : Int) = Pm at hm hI
  generalize ((negPart m : Nat) : Int) = Nm at hm hI
  generalize ((posPart b : Nat) : Int) = Pb at hb hI
  generalize ((negPart b : Nat) : Int) = Nb at hb hI
  generalize ((posPart c : Nat) : Int) = Pc at hc hI
  generalize ((negPart c : Nat) : Int) = Nc at hc hI
  generalize ((xPart 1 ti tj 0 : Nat) : Int) = X at hI ⊢
  generalize ((yPartS 1 K0 B sh 0 Ui Vj 0 : Nat) : Int) = Yv at hI ⊢
  subst hm hb hc
  grind

theorem lrow_sound (g tq tc kap K0 B sh Ui ti ri : Nat) :
    ∀ (cj : Nat) (ms bs cs : List Int) (vs ts : List Nat), lrow g tq tc kap K0 B sh Ui ti ri cj ms bs cs vs ts = true →
      ∀ j, j < ms.length →
        lentry g tq tc kap K0 B sh Ui ti ri (ms.getD j 0) (bs.getD j 0) (cs.getD j 0) (vs.getD j 0) (ts.getD j 0) (cj + j) = true
  | _, [], _, _, _, _, _, j, hj => by simp at hj
  | _, m :: ms, [], _, _, _, h, _, _ => by simp [lrow] at h
  | _, m :: ms, b :: bs, [], _, _, h, _, _ => by simp [lrow] at h
  | _, m :: ms, b :: bs, c :: cs, [], _, h, _, _ => by simp [lrow] at h
  | _, m :: ms, b :: bs, c :: cs, v :: vs, [], h, _, _ => by simp [lrow] at h
  | cj, m :: ms, b :: bs, c :: cs, v :: vs, t :: ts, h, j, hj => by
    simp only [lrow, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := lrow_sound g tq tc kap K0 B sh Ui ti ri (Nat.succ cj) ms bs cs vs ts h.2 j (by simp at hj; omega)
      rw [show Nat.succ cj + j = cj + (j + 1) by omega] at this
      simpa using this

theorem lrows_sound (g tq tc kap K0 B sh w k beta : Nat) (Vs Ts : List Nat) :
    ∀ (ri : Nat) (Ms Bs Cs : List (List Int)) (us ts : List Nat),
      lrows g tq tc kap K0 B sh w k beta Vs Ts ri Ms Bs Cs us ts = true →
      ∀ r, r < Ms.length →
        saltOK B w k beta (ri + r) (us.getD r 0) = true ∧
        lrow g tq tc kap K0 B sh (us.getD r 0) (ts.getD r 0) (ri + r) 1 (Ms.getD r []) (Bs.getD r []) (Cs.getD r []) Vs Ts = true
  | _, [], _, _, _, _, _, r, hr => by simp at hr
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [lrows] at h
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [lrows] at h
  | _, _ :: _, _ :: _, _ :: _, [], _, h, _, _ => by simp [lrows] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], h, _, _ => by simp [lrows] at h
  | ri, Mi :: Ms, Bi :: Bs, Ci :: Cs, u :: us, t :: ts, h, r, hr => by
    simp only [lrows, Bool.and_eq_true] at h
    cases r with
    | zero => simpa using h.1
    | succ r =>
      have := lrows_sound g tq tc kap K0 B sh w k beta Vs Ts (Nat.succ ri) Ms Bs Cs us ts h.2 r (by simp at hr; omega)
      rw [show Nat.succ ri + r = ri + (r + 1) by omega] at this
      simpa using this

/-- **Packed dot product of rows of `Y`.** -/
theorem dot_eq (k w beta : Nat) (U V : List Nat)
    (hpar : k * (4 * (beta * beta)) < 2 ^ w) (hk : 0 < k)
    (hpack : packOK w (2 ^ w) (2 * beta) k U V = true)
    (i j : Nat) (hi : i < U.length) (hj : j < U.length) :
    ldotY (Nat.shiftLeft (Nat.mul k (Nat.mul beta beta)) 0) (2 ^ w) (Nat.mul w (Nat.sub k 1))
        (U.getD i 0) (Nat.shiftLeft (Nat.mul beta (Nat.mod (U.getD i 0) (2 ^ w - 1))) 0)
        (V.getD j 0) (Nat.shiftLeft (Nat.mul beta (Nat.mod (V.getD j 0) (2 ^ w - 1))) 0)
      = sumTo (fun l => ((((digits (2 ^ w) w k (U.getD i 0)).getD l 0 : Nat) : Int) - beta) *
          ((((digits (2 ^ w) w k (U.getD j 0)).getD l 0 : Nat) : Int) - beta)) k := by
  obtain ⟨di, hUi, hVi⟩ := row_digits w beta k U V hpack i hi
  obtain ⟨dj, hUj, hVj⟩ := row_digits w beta k U V hpack j hj
  generalize hDi : digits (2 ^ w) w k (U.getD i 0) = Di at di hUi hVi
  generalize hDj : digits (2 ^ w) w k (U.getD j 0) = Dj at dj hUj hVj
  have hli : Di.length = k := by rw [← hDi, digits_length]
  have hlj : Dj.length = k := by rw [← hDj, digits_length]
  have hb1 : 1 ≤ beta := by
    cases Di with
    | nil => simp at hli; omega
    | cons d _ => have := di d (by simp); omega
  have hB : k * ((2 * beta - 1) * (2 * beta - 1)) < 2 ^ w := by
    have : (2 * beta - 1) * (2 * beta - 1) ≤ 4 * (beta * beta) := by
      have := Nat.mul_le_mul (Nat.sub_le (2 * beta) 1) (Nat.sub_le (2 * beta) 1)
      calc (2 * beta - 1) * (2 * beta - 1) ≤ 2 * beta * (2 * beta) := this
        _ = 4 * (beta * beta) := by grind
    calc k * ((2 * beta - 1) * (2 * beta - 1)) ≤ k * (4 * (beta * beta)) := Nat.mul_le_mul_left _ this
      _ < 2 ^ w := hpar
  have hB2 : k * (2 * beta - 1) < 2 ^ w - 1 := by
    have h1 : k * (2 * beta - 1) + k ≤ k * (4 * (beta * beta)) := by
      rw [← Nat.mul_succ]
      apply Nat.mul_le_mul_left
      have : 2 * beta ≤ 4 * (beta * beta) := by
        calc 2 * beta = 2 * beta * 1 := by omega
          _ ≤ 2 * beta * (2 * beta) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (beta * beta) := by grind
      omega
    omega
  have hS : Nat.mod (Nat.shiftRight (Nat.mul (U.getD i 0) (V.getD j 0)) (Nat.mul w (Nat.sub k 1))) (2 ^ w)
      = ldot Di Dj := by
    show (U.getD i 0 * V.getD j 0) >>> (w * (k - 1)) % 2 ^ w = ldot Di Dj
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
  unfold ldotY xPart yPartS
  rw [hS, hti, htj]
  simp only [shl, Nat.add_eq, Nat.mul_eq, posPart, negPart, Int.subNatNat_eq_coe, Int.natCast_add,
    Int.natCast_mul, Int.natCast_pow]
  grind

/-! ### Chunks -/

structure LChunk where
  a : Nat
  M : List (List Int)
  Bs : List (List Int)
  Cs : List (List Int)
  U : List Nat
  Vseg : List Nat

def catLM : List LChunk → List (List Int)
  | [] => []
  | ch :: r => ch.M ++ catLM r

def catLB : List LChunk → List (List Int)
  | [] => []
  | ch :: r => ch.Bs ++ catLB r

def catLC : List LChunk → List (List Int)
  | [] => []
  | ch :: r => ch.Cs ++ catLC r

def catLU : List LChunk → List Nat
  | [] => []
  | ch :: r => ch.U ++ catLU r

def catLV : List LChunk → List Nat
  | [] => []
  | ch :: r => ch.Vseg ++ catLV r

/-- Consecutive chunks are adjacent. -/
def ladj : List LChunk → Bool
  | [] => true
  | [_] => true
  | ch :: ch' :: r => Nat.beq ch'.a (ch.a + ch.M.length) && ladj (ch' :: r)

/-- What a chunk check gives, stated for rows `a + r`. -/
def RowsOK (g tq tc kap K0 B sh w k beta : Nat) (V T : List Nat) (a : Nat)
    (M Bs Cs : List (List Int)) (U Tu : List Nat) : Prop :=
  M.length = Bs.length ∧ M.length = Cs.length ∧ M.length = U.length ∧ M.length = Tu.length ∧
  ∀ r, r < M.length → saltOK B w k beta (a + r + 1) (U.getD r 0) = true ∧ ∀ j, j ≤ a + r →
    lentry g tq tc kap K0 B sh (U.getD r 0) (Tu.getD r 0) (a + r + 1) ((M.getD r []).getD j 0)
      ((Bs.getD r []).getD j 0) ((Cs.getD r []).getD j 0) (V.getD j 0) (T.getD j 0) (j + 1) = true

theorem rowsShape_getD : ∀ (a : Nat) (M : List (List Int)), rowsShape a M = true →
    ∀ r, r < M.length → (M.getD r []).length = a + r + 1
  | _, [], _, r, hr => by simp at hr
  | a, x :: M, h, r, hr => by
    simp only [rowsShape, Bool.and_eq_true, Nat.beq_eq] at h
    cases r with
    | zero => simpa using h.1
    | succ r =>
      have := rowsShape_getD (a + 1) M h.2 r (by simp at hr; omega)
      simp only [List.getD_cons_succ]; omega

theorem chunk_rowsOK (k w beta g tq tc kap a : Nat) (M Bs Cs : List (List Int)) (U Vseg V : List Nat)
    (h : lchunkOK k w beta g tq tc kap a M Bs Cs U Vseg V = true) :
    RowsOK g tq tc kap (Nat.shiftLeft (Nat.mul (k + 2) (Nat.mul beta beta)) 0) (Nat.shiftLeft 1 w)
        (Nat.mul w (Nat.sub (k + 2) 1)) w k beta V (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 V) a M Bs Cs U
        (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 U) ∧
      packOK w (Nat.shiftLeft 1 w) (Nat.mul 2 beta) (k + 2) U Vseg = true := by
  simp only [lchunkOK, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hB⟩, hC⟩, hU⟩, hBl⟩, hCl⟩, hp⟩, hr⟩ := h
  refine ⟨⟨by omega, by omega, by omega, by rw [tagsS_length]; omega, ?_⟩, hp⟩
  intro r hrl
  obtain ⟨hs, hrow⟩ := lrows_sound _ _ _ _ _ _ _ _ _ _ _ _ _ M Bs Cs U _ hr r hrl
  have hlen := rowsShape_getD a M hM r hrl
  refine ⟨by rw [show a + r + 1 = Nat.succ a + r by omega]; exact hs, ?_⟩
  intro j hj
  have := lrow_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrow j (by omega)
  rw [show Nat.succ a + r = a + r + 1 by omega, show 1 + j = j + 1 by omega] at this
  exact this

theorem getD_append_l {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_r {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem rowsOK_append {g tq tc kap K0 B sh w k beta : Nat} {V T : List Nat} {a : Nat}
    {Ma Ba Ca Mb Bb Cb : List (List Int)} {Ua Ta Ub Tb : List Nat}
    (ha : RowsOK g tq tc kap K0 B sh w k beta V T a Ma Ba Ca Ua Ta)
    (hb : RowsOK g tq tc kap K0 B sh w k beta V T (a + Ma.length) Mb Bb Cb Ub Tb) :
    RowsOK g tq tc kap K0 B sh w k beta V T a (Ma ++ Mb) (Ba ++ Bb) (Ca ++ Cb) (Ua ++ Ub) (Ta ++ Tb) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
  intro r hr
  by_cases hra : r < Ma.length
  · have hB' : r < Ba.length := by omega
    have hC' : r < Ca.length := by omega
    have hU' : r < Ua.length := by omega
    have hT' : r < Ta.length := by omega
    obtain ⟨s1, s2⟩ := a5 r hra
    rw [getD_append_l _ _ _ _ hra, getD_append_l _ _ _ _ hB', getD_append_l _ _ _ _ hC',
      getD_append_l _ _ _ _ hU', getD_append_l _ _ _ _ hT']
    exact ⟨s1, s2⟩
  · have h1 : Ma.length ≤ r := by omega
    have hB' : Ba.length ≤ r := by omega
    have hC' : Ca.length ≤ r := by omega
    have hU' : Ua.length ≤ r := by omega
    have hT' : Ta.length ≤ r := by omega
    have hr' : r - Ma.length < Mb.length := by simp at hr; omega
    obtain ⟨s1, s2⟩ := b5 (r - Ma.length) hr'
    have e : a + Ma.length + (r - Ma.length) = a + r := by omega
    rw [e] at s1 s2
    rw [getD_append_r _ _ _ _ h1, getD_append_r _ _ _ _ hB',
      getD_append_r _ _ _ _ hC', getD_append_r _ _ _ _ hU',
      getD_append_r _ _ _ _ hT', ← a1, ← a2, ← a3, ← a4]
    exact ⟨s1, s2⟩

theorem chunks_rowsOK (k w beta g tq tc kap : Nat) (V : List Nat) :
    ∀ (chs : List LChunk) (ch0 : LChunk),
      (∀ ch ∈ ch0 :: chs, lchunkOK k w beta g tq tc kap ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg V = true) →
      ladj (ch0 :: chs) = true →
      RowsOK g tq tc kap (Nat.shiftLeft (Nat.mul (k + 2) (Nat.mul beta beta)) 0) (Nat.shiftLeft 1 w)
          (Nat.mul w (Nat.sub (k + 2) 1)) w k beta V (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 V) ch0.a
          (catLM (ch0 :: chs)) (catLB (ch0 :: chs)) (catLC (ch0 :: chs)) (catLU (ch0 :: chs))
          (tagsS beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 (catLU (ch0 :: chs))) ∧
        packOK w (Nat.shiftLeft 1 w) (Nat.mul 2 beta) (k + 2) (catLU (ch0 :: chs)) (catLV (ch0 :: chs)) = true
  | [], ch0, hok, _ => by
    obtain ⟨h1, h2⟩ := chunk_rowsOK k w beta g tq tc kap ch0.a ch0.M ch0.Bs ch0.Cs ch0.U ch0.Vseg V (hok ch0 (by simp))
    simpa [catLM, catLB, catLC, catLU, catLV] using And.intro h1 h2
  | ch1 :: chs, ch0, hok, hl => by
    simp only [ladj, Bool.and_eq_true, Nat.beq_eq] at hl
    obtain ⟨ha, hl'⟩ := hl
    obtain ⟨h1, h2⟩ := chunk_rowsOK k w beta g tq tc kap ch0.a ch0.M ch0.Bs ch0.Cs ch0.U ch0.Vseg V (hok ch0 (by simp))
    obtain ⟨r1, r2⟩ := chunks_rowsOK k w beta g tq tc kap V chs ch1
      (fun ch hch => hok ch (List.mem_cons_of_mem _ hch)) hl'
    rw [ha] at r1
    have hlen := (packOK_getD _ _ _ _ _ _ h2).1
    refine ⟨?_, ?_⟩
    · show RowsOK _ _ _ _ _ _ _ _ _ _ _ _ _ (ch0.M ++ catLM (ch1 :: chs)) (ch0.Bs ++ catLB (ch1 :: chs))
        (ch0.Cs ++ catLC (ch1 :: chs)) (ch0.U ++ catLU (ch1 :: chs)) (tagsS _ _ _ (ch0.U ++ catLU (ch1 :: chs)))
      rw [tagsS_append]
      exact rowsOK_append h1 r1
    · show packOK _ _ _ (k + 2) (ch0.U ++ catLU (ch1 :: chs)) (ch0.Vseg ++ catLV (ch1 :: chs)) = true
      rw [packOK_append _ _ _ _ _ _ _ _ hlen, h2, r2]; rfl

/-! ### The linked matrix is positive definite -/

/-- Digit `l` of `x` in base `2^w`. -/
theorem digits_getD (w : Nat) : ∀ (m x l : Nat), l < m → (digits (2 ^ w) w m x).getD l 0 = (x >>> (w * l)) % 2 ^ w
  | 0, _, _, h => by omega
  | m + 1, x, 0, _ => by simp [digits]
  | m + 1, x, l + 1, h => by
    simp only [digits, List.getD_cons_succ]
    rw [digits_getD w m (x >>> w) l (by omega), ← Nat.shiftRight_add]
    congr 2
    rw [Nat.mul_succ, Nat.add_comm]

/-- Column `l` of `Y`, row `i`: digit `l + 1` of `D i`, minus `β`. -/
def Yd (w beta k : Nat) (U : List Nat) (i l : Nat) : Int :=
  (((digits (2 ^ w) w (k + 2) (U.getD i 0)).getD (l + 1) 0 : Nat) : Int) - beta

theorem qf_scale (A A' : Nat → Nat → Int) (n : Nat) (g : Int) (h : ∀ i j, i < n → j < n → A' i j = g * A i j)
    (x : Nat → Int) : qf A' n x = g * qf A n x := by
  unfold qf
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro i hi
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro j hj
  rw [h i j hi hj, Int.mul_assoc]

theorem posDef_scale (A A' : Nat → Nat → Int) (n : Nat) (g : Int) (hg : 0 < g) (hA : PosDefZ A n)
    (h : ∀ i j, i < n → j < n → A' i j = g * A i j) : PosDefZ A' n := by
  intro x hx
  rw [qf_scale A A' n g h x]
  exact Int.mul_pos hg (hA x hx)

/-- The salt digits of row `i`. -/
theorem salt_digits (w k beta i u : Nat) (h : saltOK (Nat.shiftLeft 1 w) w k beta (i + 1) u = true)
    (hb : i + 1 ≤ beta) :
    (((digits (2 ^ w) w (k + 2) u).getD 0 0 : Nat) : Int) - beta = (i + 1 : Int) ∧
      (((digits (2 ^ w) w (k + 2) u).getD (k + 1) 0 : Nat) : Int) - beta = -((i + 1 : Nat) : Int) := by
  simp only [saltOK, Bool.and_eq_true, Nat.beq_eq, shiftLeft_one] at h
  obtain ⟨h0, h1⟩ := h
  have h0' : u % 2 ^ w = beta + (i + 1) := h0
  have h1' : u >>> (w * (k + 1)) % 2 ^ w = beta - (i + 1) := h1
  rw [digits_getD w (k + 2) u 0 (by omega), digits_getD w (k + 2) u (k + 1) (by omega)]
  simp only [Nat.mul_zero, Nat.shiftRight_zero]
  rw [h0', h1']
  constructor <;> omega

/-- **Main link theorem.** If the chunks pass, the matrix `tq * Bz - tc * Cz + kap * Y Yᵀ` (with `Y` of
width `k`) is positive definite whenever the certificate's matrix `catLM` is. -/
theorem posDef_link (n k w beta g tq tc kap : Nat) (V : List Nat) (ch0 : LChunk) (chs : List LChunk)
    (hpar : (Nat.blt 0 g && Nat.blt n beta && Nat.blt (Nat.mul (k + 2) (Nat.mul 4 (Nat.mul beta beta))) (Nat.shiftLeft 1 w)) = true)
    (hok : ∀ ch ∈ ch0 :: chs, lchunkOK k w beta g tq tc kap ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg V = true)
    (hl : ladj (ch0 :: chs) = true) (ha : ch0.a = 0) (hM : (catLM (ch0 :: chs)).length = n)
    (hV : catLV (ch0 :: chs) = V)
    (hpd : PosDefZ (symOf (catLM (ch0 :: chs))) n) :
    PosDefZ (fun i j => (tq : Int) * symOf (catLB (ch0 :: chs)) i j - (tc : Int) * symOf (catLC (ch0 :: chs)) i j
      + (kap : Int) * sumTo (fun l => Yd w beta k (catLU (ch0 :: chs)) i l * Yd w beta k (catLU (ch0 :: chs)) j l) k) n := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at hpar
  obtain ⟨⟨hg, hbn⟩, hw⟩ := hpar
  have hw' : (k + 2) * (4 * (beta * beta)) < 2 ^ w := by rw [← shiftLeft_one]; exact hw
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, hp⟩ := chunks_rowsOK k w beta g tq tc kap V chs ch0 hok hl
  rw [hV, shiftLeft_one] at hp
  rw [ha] at r5
  generalize catLM (ch0 :: chs) = M at *
  generalize catLB (ch0 :: chs) = Bs at *
  generalize catLC (ch0 :: chs) = Cs at *
  generalize catLU (ch0 :: chs) = U at *
  have hUV := (packOK_getD _ _ _ _ _ _ hp).1
  -- digit values of the salts
  have salt : ∀ i, i < n → (((digits (2 ^ w) w (k + 2) (U.getD i 0)).getD 0 0 : Nat) : Int) - beta = (i + 1 : Int) ∧
      (((digits (2 ^ w) w (k + 2) (U.getD i 0)).getD (k + 1) 0 : Nat) : Int) - beta = -((i + 1 : Nat) : Int) := by
    intro i hi
    have hs := (r5 i (by omega)).1
    rw [show 0 + i + 1 = i + 1 by omega] at hs
    exact salt_digits w k beta i _ hs (by omega)
  -- the identity on the lower triangle
  have key : ∀ i j, j ≤ i → i < n →
      (g : Int) * symOf M i j = (tq : Int) * symOf Bs i j - (tc : Int) * symOf Cs i j
        + (kap : Int) * sumTo (fun l => Yd w beta k U i l * Yd w beta k U j l) k := by
    intro i j hji hin
    have he := lentry_sound ((r5 i (by omega)).2 j (by omega))
    have hti := tagsS_getD beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 U i (by omega)
    have htj := tagsS_getD beta (Nat.sub (Nat.shiftLeft 1 w) 1) 0 V j (by omega)
    rw [hti, htj] at he
    simp only [shiftLeft_one] at he
    have hd := dot_eq (k + 2) w beta U V hw' (by omega) hp i j (by omega) (by omega)
    simp only [Nat.sub_eq] at hd he
    rw [hd] at he
    rw [sumTo_shift, sumTo_succ] at he
    obtain ⟨si0, siK⟩ := salt i hin
    obtain ⟨sj0, sjK⟩ := salt j (by omega)
    rw [si0, sj0, siK, sjK] at he
    simp only [symOf, hji, ↓reduceIte]
    unfold Yd
    simp only [Int.natCast_add] at he ⊢
    generalize sumTo (fun l => ((((digits (2 ^ w) w (k + 2) (U.getD i 0)).getD (l + 1) 0 : Nat) : Int) - beta) *
      ((((digits (2 ^ w) w (k + 2) (U.getD j 0)).getD (l + 1) 0 : Nat) : Int) - beta)) k = S at he ⊢
    grind
  apply posDef_scale (symOf M) _ n (g : Int) (by omega) hpd
  intro i j hi hj
  by_cases hji : j ≤ i
  · exact (key i j hji hi).symm
  · have := key j i (by omega) hj
    rw [symOf_symm M i j, symOf_symm Bs i j, symOf_symm Cs i j, this]
    congr 2
    apply sumTo_congr; intro l _; exact Int.mul_comm _ _

end PDCert.Link
