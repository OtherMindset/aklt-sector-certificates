import Cert.t_mm_mm_x.Link
import Cert.t_mm_mm_x.NV
import Cert.t_mm_mm_x.NData
import Cert.t_mm_mm_x.NCh
import Cert.t_mm_mm_x.NT0
import Cert.t_mm_mm_x.NT1
import Cert.t_mm_mm_x.NK0
import Cert.t_mm_mm_x.NK1
import Cert.t_mm_mm_x.NK2
import Cert.t_mm_mm_x.NK3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_x

open PDCert PDCert.SoundS PDCert.Null PDCert.NullK PDCert.Link

def CListAll (P : Nat × Nat × List SegJ → Prop) : List (Nat × Nat × List SegJ) → Prop
  | [] => True
  | a :: l => P a ∧ CListAll P l

theorem CListAll.mem {P : Nat × Nat × List SegJ → Prop} : ∀ {l : List (Nat × Nat × List SegJ)}, CListAll P l → ∀ c ∈ l, P c
  | [], _, c, h => by simp at h
  | _ :: _, ⟨ha, hl⟩, c, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ha
    · exact CListAll.mem hl c h

def KListAll (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ KListAll P l

theorem KListAll.mem {P : Nat → Prop} : ∀ {l : List Nat}, KListAll P l → ∀ m ∈ l, P m
  | [], _, m, h => by simp at h
  | _ :: _, ⟨ha, hl⟩, m, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ha
    · exact KListAll.mem hl m h

theorem nt1_ok : ∀ ch ∈ nchs, t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true :=
  CListAll.mem (P := fun ch => t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true)
    ⟨t1_0, t1_1, trivial⟩

def nkeys : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem nkeys_eq : nkeys = List.range 32 := by decide +kernel

theorem nt2_ok : ∀ m, m < 32 → t2OK 203684205598439088596457972102589475772956404681833955878100897797333187853589586689592876953539098371690474959284867576597014553837855752867811372697735360974313849368329216000 m nvE nBz nCz nchs = true := by
  intro m hm
  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm
  exact KListAll.mem (P := fun m => t2OK 203684205598439088596457972102589475772956404681833955878100897797333187853589586689592876953539098371690474959284867576597014553837855752867811372697735360974313849368329216000 m nvE nBz nCz nchs = true) (l := nkeys)
    ⟨t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7, t2_8, t2_9, t2_10, t2_11, t2_12, t2_13, t2_14, t2_15, t2_16, t2_17, t2_18, t2_19, t2_20, t2_21, t2_22, t2_23, t2_24, t2_25, t2_26, t2_27, t2_28, t2_29, t2_30, t2_31, trivial⟩ m hm'

theorem nrows_len : ∀ i, i < 342 → (nBz.getD i []).length = i + 1 := by
  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok
  have hlen : (catLB (lch0 :: lchs)).length = 342 := by rw [h1]; exact llen_ok
  intro i hi
  have := h2 i (by rw [hlen]; exact hi)
  rw [show nBz = catLB (lch0 :: lchs) from rfl]
  rw [this, show lch0.a = 0 from rfl]; omega

theorem nsupp_ok : suppOK 342 32 nvE = true := by decide +kernel

theorem nincr_ok : incr (nvE.map (·.1)) = true := by decide +kernel

theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 342) = true := by decide +kernel

theorem nunit_ok : unitOK nvE = true := by decide +kernel

theorem nadj_ok : chAdj 0 342 nchs = true := by decide +kernel

/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`): the columns of the sparse matrix `nvE`
(nonzero entries `±1`, distinct rows, every column `< k` used), for the same `Bz`, `Cz` as `sector_statement`. -/
theorem null_statement : suppOK 342 32 nvE = true ∧ ∀ i, i < 342 → ∀ m, m < 32 →
    esum m (fun j => (203684205598439088596457972102589475772956404681833955878100897797333187853589586689592876953539098371690474959284867576597014553837855752867811372697735360974313849368329216000 : Int) * symOf Bz i j - symOf Cz i j) nvE = 0 :=
  ⟨nsupp_ok, by
    have hEn : ∀ e ∈ nvE, e.1 < 342 := by
      intro e he
      have := List.all_eq_true.mp nlt_ok e he
      simpa [Nat.blt_eq] using this
    have h := null_of_keys 203684205598439088596457972102589475772956404681833955878100897797333187853589586689592876953539098371690474959284867576597014553837855752867811372697735360974313849368329216000 32 342 nvE nBz nCz nchs nrows_len (incr_pairwise _ nincr_ok) hEn nunit_ok
      nadj_ok nt1_ok nt2_ok
    rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h⟩

#print axioms null_statement

end Cert.t_mm_mm_x
