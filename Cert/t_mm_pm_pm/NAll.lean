import Cert.t_mm_pm_pm.Link
import Cert.t_mm_pm_pm.NV
import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NCh
import Cert.t_mm_pm_pm.NT0
import Cert.t_mm_pm_pm.NT1
import Cert.t_mm_pm_pm.NT2
import Cert.t_mm_pm_pm.NT3
import Cert.t_mm_pm_pm.NT4
import Cert.t_mm_pm_pm.NT5
import Cert.t_mm_pm_pm.NT6
import Cert.t_mm_pm_pm.NT7
import Cert.t_mm_pm_pm.NT8
import Cert.t_mm_pm_pm.NT9
import Cert.t_mm_pm_pm.NT10
import Cert.t_mm_pm_pm.NT11
import Cert.t_mm_pm_pm.NT12
import Cert.t_mm_pm_pm.NT13
import Cert.t_mm_pm_pm.NT14
import Cert.t_mm_pm_pm.NK0
import Cert.t_mm_pm_pm.NK1
import Cert.t_mm_pm_pm.NK2
import Cert.t_mm_pm_pm.NK3
import Cert.t_mm_pm_pm.NK4
import Cert.t_mm_pm_pm.NK5
import Cert.t_mm_pm_pm.NK6
import Cert.t_mm_pm_pm.NK7
import Cert.t_mm_pm_pm.NK8
import Cert.t_mm_pm_pm.NK9
import Cert.t_mm_pm_pm.NK10
import Cert.t_mm_pm_pm.NK11
import Cert.t_mm_pm_pm.NK12
import Cert.t_mm_pm_pm.NK13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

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
    ⟨t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8, t1_9, t1_10, t1_11, t1_12, t1_13, t1_14, trivial⟩

def nkeys : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]

theorem nkeys_eq : nkeys = List.range 105 := by decide +kernel

theorem nt2_ok : ∀ m, m < 105 → t2OK 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000 m nvE nBz nCz nchs = true := by
  intro m hm
  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm
  exact KListAll.mem (P := fun m => t2OK 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000 m nvE nBz nCz nchs = true) (l := nkeys)
    ⟨t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7, t2_8, t2_9, t2_10, t2_11, t2_12, t2_13, t2_14, t2_15, t2_16, t2_17, t2_18, t2_19, t2_20, t2_21, t2_22, t2_23, t2_24, t2_25, t2_26, t2_27, t2_28, t2_29, t2_30, t2_31, t2_32, t2_33, t2_34, t2_35, t2_36, t2_37, t2_38, t2_39, t2_40, t2_41, t2_42, t2_43, t2_44, t2_45, t2_46, t2_47, t2_48, t2_49, t2_50, t2_51, t2_52, t2_53, t2_54, t2_55, t2_56, t2_57, t2_58, t2_59, t2_60, t2_61, t2_62, t2_63, t2_64, t2_65, t2_66, t2_67, t2_68, t2_69, t2_70, t2_71, t2_72, t2_73, t2_74, t2_75, t2_76, t2_77, t2_78, t2_79, t2_80, t2_81, t2_82, t2_83, t2_84, t2_85, t2_86, t2_87, t2_88, t2_89, t2_90, t2_91, t2_92, t2_93, t2_94, t2_95, t2_96, t2_97, t2_98, t2_99, t2_100, t2_101, t2_102, t2_103, t2_104, trivial⟩ m hm'

theorem nrows_len : ∀ i, i < 1258 → (nBz.getD i []).length = i + 1 := by
  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok
  have hlen : (catLB (lch0 :: lchs)).length = 1258 := by rw [h1]; exact llen_ok
  intro i hi
  have := h2 i (by rw [hlen]; exact hi)
  rw [show nBz = catLB (lch0 :: lchs) from rfl]
  rw [this, show lch0.a = 0 from rfl]; omega

theorem nsupp_ok : suppOK 1258 105 nvE = true := by decide +kernel

theorem nincr_ok : incr (nvE.map (·.1)) = true := by decide +kernel

theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 1258) = true := by decide +kernel

theorem nunit_ok : unitOK nvE = true := by decide +kernel

theorem nadj_ok : chAdj 0 1258 nchs = true := by decide +kernel

/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`): the columns of the sparse matrix `nvE`
(nonzero entries `±1`, distinct rows, every column `< k` used), for the same `Bz`, `Cz` as `sector_statement`. -/
theorem null_statement : suppOK 1258 105 nvE = true ∧ ∀ i, i < 1258 → ∀ m, m < 105 →
    esum m (fun j => (12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000 : Int) * symOf Bz i j - symOf Cz i j) nvE = 0 :=
  ⟨nsupp_ok, by
    have hEn : ∀ e ∈ nvE, e.1 < 1258 := by
      intro e he
      have := List.all_eq_true.mp nlt_ok e he
      simpa [Nat.blt_eq] using this
    have h := null_of_keys 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000 105 1258 nvE nBz nCz nchs nrows_len (incr_pairwise _ nincr_ok) hEn nunit_ok
      nadj_ok nt1_ok nt2_ok
    rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h⟩

#print axioms null_statement

end Cert.t_mm_pm_pm
