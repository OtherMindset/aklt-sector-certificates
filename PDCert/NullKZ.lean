import PDCert.NullK
import PDCert.NullP
/-!
# Null vectors with integer entries and shared rows, key by key (core Lean only)

`PDCert.NullK` with two changes, for the SU(2) spin blocks:

* the entries `s` of `V` are any integers (sums `∑ s · x` instead of `∑ sg s · x`: `wsumZ`, `addZ`);
* vectors may share rows. The column segments (T1, `PDCert.NullK.t1OK`, unchanged) are given once per row `j` of
  `V` that carries an entry; each key (T2, `t2OKZ`) needs its own rows in increasing order only.

T1, the cursors and the segment loading are those of `PDCert.NullK`; the definitions below are its T2 with
integer weights, and their proofs are its proofs. `null_blockK` states the result in matrix form, with pivot
rows for linear independence (`PDCert.NullP.pivOK`).
-/

namespace PDCert.NullKZ
open PDCert PDCert.SoundS PDCert.Null PDCert.NullK PDCert.NullP

noncomputable section

/-- `∑ s · f j` over the entries (`s` any integer). -/
def wsumZ (f : Nat → Int) : List Ent → Int
  | [] => 0
  | e :: E => e.2.2 * f e.1 + wsumZ f E

/-- Add `s · x` to `(P, N)`, which stands for `P − N`. -/
def addZ (s x : Int) (P N : Nat) : Nat × Nat :=
  Int.rec (motive := fun _ => Nat × Nat) (fun a => (Nat.add P a, N)) (fun a => (P, Nat.add N (Nat.add a 1))) (Int.mul s x)

theorem addZ_spec (s x : Int) (P N : Nat) :
    ((addZ s x P N).1 : Int) - (addZ s x P N).2 = (P : Int) - N + s * x := by
  unfold addZ
  generalize hp : Int.mul s x = p
  have hp' : s * x = p := hp
  rw [hp']
  cases p with
  | ofNat a =>
    show ((P + a : Nat) : Int) - (N : Int) = (P : Int) - N + (a : Int)
    push_cast; omega
  | negSucc a =>
    show ((P : Nat) : Int) - ((N + (a + 1) : Nat) : Int) = (P : Int) - N + Int.negSucc a
    rw [Int.negSucc_eq]; push_cast; omega

/-- Fold one cursor's value into the sums. -/
def rowAddZ (s : Int) (v : Int × Int × Cur) (r : Nat × Nat × Nat × Nat × List Cur) :
    Nat × Nat × Nat × Nat × List Cur :=
  (fun pb pc => (pb.1, pb.2, pc.1, pc.2, v.2.2 :: r.2.2.2.2))
    (addZ s v.1 r.1 r.2.1) (addZ s v.2.1 r.2.2.1 r.2.2.2.1)

/-- The sums `(PB, NB, PC, NC)` of a row and the advanced cursors. -/
def rowSumZ (us : List Cur) : Nat × Nat × Nat × Nat × List Cur :=
  List.rec (motive := fun _ => Nat × Nat × Nat × Nat × List Cur) (0, 0, 0, 0, [])
    (fun u _ ih => rowAddZ u.1.2.2 (curVal u) ih) us

theorem rowSumZ_nil : rowSumZ [] = (0, 0, 0, 0, []) := rfl
theorem rowSumZ_cons (u : Cur) (us : List Cur) : rowSumZ (u :: us) = rowAddZ u.1.2.2 (curVal u) (rowSumZ us) := rfl

def t2rowZ (rho : Nat) (r : Nat × Nat × Nat × Nat × List Cur) (ih : List Cur → Option (List Cur)) : Option (List Cur) :=
  Bool.rec none (ih r.2.2.2.2) (rowOK rho r)

/-- The next `cnt` rows. -/
def t2rowsZ (rho cnt : Nat) : List Cur → Option (List Cur) :=
  Nat.rec (motive := fun _ => List Cur → Option (List Cur)) (fun us => some us)
    (fun _ ih us => t2rowZ rho (rowSumZ us) ih) cnt

/-- All chunks `(a, cnt, segments)`. -/
def t2chunksZ (rho : Nat) (chs : List (Nat × Nat × List SegJ)) : List Cur → Bool :=
  List.rec (motive := fun _ => List Cur → Bool) (fun _ => true)
    (fun ch _ ih us => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false
        (fun us1 => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false ih (t2rowsZ rho ch.2.1 us1))
        (gload ch.2.2 us))
    chs

/-- **T2** for key `m`. -/
def t2OKZ (rho m : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ)) : Bool :=
  Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunksZ rho chs)
    (mkCurs (keyF m E) (picksF 0 Bz ((keyF m E).map (·.1))) (picksF 0 Cz ((keyF m E).map (·.1))))

/-! #### Soundness of T2 -/

theorem rowSumZ_sound (Bz Cz : List (List Int)) (n i e : Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hie : i < e) : ∀ (us : List Cur), (∀ u ∈ us, CurInv Bz Cz i e u ∧ u.1.1 < n) →
      ((rowSumZ us).1 : Int) - (rowSumZ us).2.1 = wsumZ (symOf Bz i) (us.map (·.1)) ∧
      ((rowSumZ us).2.2.1 : Int) - (rowSumZ us).2.2.2.1 = wsumZ (symOf Cz i) (us.map (·.1)) ∧
      (rowSumZ us).2.2.2.2.map (·.1) = us.map (·.1) ∧
      ∀ u ∈ (rowSumZ us).2.2.2.2, CurInv Bz Cz (i + 1) e u ∧ u.1.1 < n
  | [], _ => by
    rw [rowSumZ_nil]
    exact ⟨by simp [wsumZ], by simp [wsumZ], rfl, fun u hu => by simp at hu⟩
  | u :: us, hus => by
    obtain ⟨i1, i2, i3, i4⟩ := rowSumZ_sound Bz Cz n i e hB hie us (fun v hv => hus v (by simp [hv]))
    obtain ⟨hu, hjn⟩ := hus u (by simp)
    obtain ⟨v1, v2, v3, v4⟩ := curVal_sound Bz Cz n i e hB u hu hjn hie
    rw [rowSumZ_cons]
    simp only [rowAddZ, List.map_cons, wsumZ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [addZ_spec, i1, v1]; omega
    · rw [addZ_spec, i2, v2]; omega
    · rw [v3, i3]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨v4, by rw [v3]; exact hjn⟩
      · exact i4 w hw

theorem t2rowsZ_sound (Bz Cz : List (List Int)) (n e rho : Nat) (EK : List Ent)
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1) :
    ∀ (cnt i : Nat) (us us' : List Cur), i + cnt ≤ e → (∀ u ∈ us, CurInv Bz Cz i e u ∧ u.1.1 < n) →
      us.map (·.1) = EK → t2rowsZ rho cnt us = some us' →
      (∀ i', i ≤ i' → i' < i + cnt → (rho : Int) * wsumZ (symOf Bz i') EK = wsumZ (symOf Cz i') EK) ∧
      (∀ u ∈ us', CurInv Bz Cz (i + cnt) e u ∧ u.1.1 < n) ∧ us'.map (·.1) = EK
  | 0, i, us, us', _, hus, hk, h => by
    have h' : some us = some us' := h
    cases h'
    exact ⟨fun i' h1 h2 => absurd h2 (by omega), hus, hk⟩
  | cnt + 1, i, us, us', hle, hus, hk, h => by
    have e1 : t2rowsZ rho (cnt + 1) us = t2rowZ rho (rowSumZ us) (t2rowsZ rho cnt) := rfl
    have e2 : t2rowZ rho (rowSumZ us) (t2rowsZ rho cnt) = Bool.rec none (t2rowsZ rho cnt (rowSumZ us).2.2.2.2)
        (rowOK rho (rowSumZ us)) := rfl
    rw [e1, e2] at h
    obtain ⟨r1, r2, r3, r4⟩ := rowSumZ_sound Bz Cz n i e hB (by omega) us hus
    generalize hb : rowOK rho (rowSumZ us) = B at h
    cases B with
    | false => exact (nsome (h : (none : Option _) = some us')).elim
    | true =>
      have h' : t2rowsZ rho cnt (rowSumZ us).2.2.2.2 = some us' := h
      have hrow := rowOK_sound rho (rowSumZ us) hb
      obtain ⟨q1, q2, q3⟩ := t2rowsZ_sound Bz Cz n e rho EK hB cnt (i + 1) _ us' (by omega) r4 (by rw [r3, hk]) h'
      refine ⟨fun i' h1 h2 => ?_, by rw [show i + (cnt + 1) = i + 1 + cnt by omega]; exact q2, q3⟩
      by_cases hi : i' = i
      · subst hi; rw [← hk, ← r1, ← r2]; exact hrow
      · exact q1 i' (by omega) (by omega)

theorem t2chunksZ_sound (Bz Cz : List (List Int)) (n rho : Nat) (EK : List Ent)
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1) :
    ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat) (us : List Cur),
      chAdj i n chs = true →
      (∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧ c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1)) →
      (∀ u ∈ us, UpInv Bz Cz i u ∧ u.1.1 < n) → us.map (·.1) = EK → t2chunksZ rho chs us = true →
      ∀ i', i ≤ i' → i' < n → (rho : Int) * wsumZ (symOf Bz i') EK = wsumZ (symOf Cz i') EK
  | [], i, us, hadj, _, _, _, _, i', h1, h2 => by
    have : i = n := Nat.eq_of_beq_eq_true hadj
    omega
  | ch :: chs, i, us, hadj, hT1, hus, hk, h, i', h1, h2 => by
    simp only [chAdj, Bool.and_eq_true] at hadj
    obtain ⟨ha, hadj'⟩ := hadj
    have ha' : ch.1 = i := Nat.eq_of_beq_eq_true ha
    have e : t2chunksZ rho (ch :: chs) us = Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false
        (fun us1 => Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunksZ rho chs) (t2rowsZ rho ch.2.1 us1))
        (gload ch.2.2 us) := rfl
    rw [e] at h
    generalize hg : gload ch.2.2 us = g at h
    cases g with
    | none => exact (ftrue (h : false = true)).elim
    | some us1 =>
      have hrel := gload_sound ch.2.2 us us1 hg
      have h0 : Option.rec (motive := fun (_ : Option (List Cur)) => Bool) false (t2chunksZ rho chs)
          (t2rowsZ rho ch.2.1 us1) = true := h
      clear h
      generalize hr : t2rowsZ rho ch.2.1 us1 = rr at h0
      cases rr with
      | none => exact (ftrue (h0 : false = true)).elim
      | some us2 =>
        have h' : t2chunksZ rho chs us2 = true := h0
        -- the loaded cursors satisfy the chunk invariant
        have hinv : ∀ u ∈ us1, CurInv Bz Cz i (i + ch.2.1) u ∧ u.1.1 < n := by
          intro u' hu'
          obtain ⟨u, hu, q1, q2, q3, c, hc, q4, q5, q6⟩ := F2.mem_right hrel u' hu'
          obtain ⟨⟨w1, w2⟩, wn⟩ := hus u hu
          obtain ⟨s1, s2⟩ := hT1 ch (by simp) c hc
          rw [ha'] at s1 s2
          refine ⟨⟨⟨by rw [q2, w1, q1], by rw [q3, w2, q1]⟩, ?_, ?_⟩, by rw [q1]; exact wn⟩
          · rw [q5, s1, q4, q1]
          · rw [q6, s2, q4, q1]
        have hk1 : us1.map (·.1) = EK := by
          rw [← hk]; exact F2.map_eq (fun a b hab => hab.1) hrel
        obtain ⟨p1, p2, p3⟩ := t2rowsZ_sound Bz Cz n (i + ch.2.1) rho EK hB ch.2.1 i us1 us2 (by omega) hinv hk1 hr
        by_cases hi : i' < i + ch.2.1
        · exact p1 i' h1 hi
        · exact t2chunksZ_sound Bz Cz n rho EK hB chs (i + ch.2.1) us2 hadj'
            (fun ch' hch' => hT1 ch' (by simp [hch'])) (fun u hu => ⟨(p2 u hu).1.1, (p2 u hu).2⟩) p3 h' i' (by omega) h2

/-- **T2 soundness**, for key `m`. -/
theorem t2Z_sound (rho m n : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ))
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hKs : ((keyF m E).map (·.1)).Pairwise (· < ·)) (hKn : ∀ e ∈ keyF m E, e.1 < n)
    (hadj : chAdj 0 n chs = true)
    (hT1 : ∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧ c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1))
    (h : t2OKZ rho m E Bz Cz chs = true) :
    ∀ i, i < n → (rho : Int) * wsumZ (symOf Bz i) (keyF m E) = wsumZ (symOf Cz i) (keyF m E) := by
  unfold t2OKZ at h
  rw [picksF_eq, picksF_eq] at h
  generalize hm : mkCurs (keyF m E) (picks 0 Bz ((keyF m E).map (·.1))) (picks 0 Cz ((keyF m E).map (·.1))) = mc at h
  cases mc with
  | none => exact (ftrue (h : false = true)).elim
  | some us =>
    have h' : t2chunksZ rho chs us = true := h
    obtain ⟨l1, l2, hus⟩ := mkCurs_sound _ _ _ us hm
    have pB := picks_spec ([] : List Int) 0 Bz _ hKs (fun _ _ => Nat.zero_le _) (by rw [l1, List.length_map])
    have pC := picks_spec ([] : List Int) 0 Cz _ hKs (fun _ _ => Nat.zero_le _) (by rw [l2, List.length_map])
    simp only [Nat.sub_zero] at pB pC
    rw [pB, pC] at hus
    have hus' : us = (keyF m E).map (fun e => (e, Bz.getD e.1 [], Cz.getD e.1 [], ([] : List Int), ([] : List Int))) := by
      rw [hus]
      generalize keyF m E = K
      induction K with
      | nil => rfl
      | cons e K ih => simp only [List.map_cons, List.zip_cons_cons, Nat.sub_zero]; rw [ih]
    have hk : us.map (·.1) = keyF m E := by
      rw [hus']
      generalize keyF m E = K
      induction K with
      | nil => rfl
      | cons e K ih => rw [List.map_cons, List.map_cons, ih]
    refine fun i hi => t2chunksZ_sound Bz Cz n rho (keyF m E) hB chs 0 us hadj hT1 ?_ hk h' i (Nat.zero_le _) hi
    intro u hu
    rw [hus'] at hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact ⟨⟨by simp, by simp⟩, hKn e he⟩

/-! ### All keys -/

theorem esum_keyFZ (m : Nat) (f : Nat → Int) : ∀ E : List Ent, esum m f E = wsumZ f (keyF m E)
  | [] => rfl
  | e :: E => by
    have h : keyF m (e :: E) = Bool.rec (keyF m E) (e :: keyF m E) (Nat.beq e.2.1 m) := rfl
    rw [h]
    simp only [esum]
    rw [esum_keyFZ m f E]
    by_cases he : e.2.1 = m
    · rw [if_pos he, beq_t he]
      rfl
    · rw [if_neg he, beq_f he]
      show 0 + _ = _
      rw [Int.zero_add]

/-- Each key's rows strictly increase. -/
def keysSorted (k : Nat) (E : List Ent) : Bool := (List.range k).all (fun m => incr ((keyF m E).map (·.1)))

/-- **The null vectors**, from T1 for every chunk and T2 for every key. -/
theorem null_of_keysZ (rho k n : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ))
    (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hsort : keysSorted k E = true) (hEn : ∀ e ∈ E, e.1 < n)
    (hadj : chAdj 0 n chs = true)
    (hT1 : ∀ ch ∈ chs, t1OK Bz Cz ch.1 ch.2.1 ch.2.2 = true)
    (hkeys : ∀ m, m < k → t2OKZ rho m E Bz Cz chs = true) :
    ∀ i, i < n → ∀ m, m < k → esum m (fun j => (rho : Int) * symOf Bz i j - symOf Cz i j) E = 0 := by
  have hT1' : ∀ ch ∈ chs, ∀ c ∈ ch.2.2, c.2.1 = colSeg Bz c.1 ch.1 (ch.1 + ch.2.1) ∧
      c.2.2 = colSeg Cz c.1 ch.1 (ch.1 + ch.2.1) := by
    have hrest : ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat), chAdj i n chs = true → i ≤ n := by
      intro chs
      induction chs with
      | nil => intro i h; have := Nat.eq_of_beq_eq_true h; omega
      | cons c cs ih2 =>
        intro i h
        simp only [chAdj, Bool.and_eq_true] at h
        have := ih2 _ h.2; omega
    have hend : ∀ (chs : List (Nat × Nat × List SegJ)) (i : Nat), chAdj i n chs = true →
        ∀ ch ∈ chs, ch.1 + ch.2.1 ≤ n := by
      intro chs
      induction chs with
      | nil => intro i _ ch hch; simp at hch
      | cons ch chs ih =>
        intro i ha ch' hch'
        simp only [chAdj, Bool.and_eq_true] at ha
        have ha1 : ch.1 = i := Nat.eq_of_beq_eq_true ha.1
        rcases List.mem_cons.mp hch' with rfl | hch'
        · have := hrest chs _ ha.2; omega
        · exact ih _ ha.2 ch' hch'
    intro ch hch
    exact t1_sound Bz Cz n ch.1 ch.2.1 hB (hend chs 0 hadj ch hch) ch.2.2 (hT1 ch hch)
  intro i hi m hm
  have hKs : ((keyF m E).map (·.1)).Pairwise (· < ·) :=
    incr_pairwise _ (List.all_eq_true.mp hsort m (List.mem_range.mpr hm))
  have hsub : (keyF m E).Sublist E := by rw [keyF_eq]; exact List.filter_sublist
  have hKn : ∀ e ∈ keyF m E, e.1 < n := fun e he => hEn e (hsub.subset he)
  rw [esum_lin, esum_keyFZ m _ E, esum_keyFZ m _ E,
    t2Z_sound rho m n E Bz Cz chs hB hKs hKn hadj hT1' (hkeys m hm) i hi]
  omega

/-- **Null vectors of a spin block**, in matrix form: `V j l = vval j l E` is an `n × k` integer matrix with
`(ρ B − C) V = 0` (`B = symOf Bz`, `ρ C = symOf Cz`) and linearly independent columns. -/
theorem null_blockK (rho k n : Nat) (E : List Ent) (Bz Cz : List (List Int)) (chs : List (Nat × Nat × List SegJ))
    (P : List Nat) (hB : ∀ i, i < n → (Bz.getD i []).length = i + 1)
    (hsort : keysSorted k E = true) (hEn : ∀ e ∈ E, e.1 < n)
    (hadj : chAdj 0 n chs = true)
    (hT1 : ∀ ch ∈ chs, t1OK Bz Cz ch.1 ch.2.1 ch.2.2 = true)
    (hkeys : ∀ m, m < k → t2OKZ rho m E Bz Cz chs = true) (hp : pivOK n k E P = true) :
    (∀ i, i < n → ∀ m, m < k →
      sumTo (fun j => vval j m E * ((rho : Int) * symOf Bz i j - symOf Cz i j)) n = 0) ∧
    (∀ c : Nat → Int, (∀ i, i < n → sumTo (fun l => c l * vval i l E) k = 0) → ∀ l, l < k → c l = 0) := by
  refine ⟨fun i hi m hm => ?_, pivOK_indep n k E P hp⟩
  rw [← esum_eq_sumTo m _ n E hEn]
  exact null_of_keysZ rho k n E Bz Cz chs hB hsort hEn hadj hT1 hkeys i hi m hm

end

end PDCert.NullKZ
