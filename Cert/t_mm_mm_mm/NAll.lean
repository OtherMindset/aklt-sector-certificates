import Cert.t_mm_mm_mm.Link
import Cert.t_mm_mm_mm.NV
import Cert.t_mm_mm_mm.NData
import Cert.t_mm_mm_mm.NCh
import Cert.t_mm_mm_mm.NT0
import Cert.t_mm_mm_mm.NK0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_mm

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
    ⟨t1_0, trivial⟩

def nkeys : List Nat := [0, 1, 2, 3, 4, 5, 6]

theorem nkeys_eq : nkeys = List.range 7 := by decide +kernel

theorem nt2_ok : ∀ m, m < 7 → t2OK 24303806599945157935471805878615992517551191040 m nvE nBz nCz nchs = true := by
  intro m hm
  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm
  exact KListAll.mem (P := fun m => t2OK 24303806599945157935471805878615992517551191040 m nvE nBz nCz nchs = true) (l := nkeys)
    ⟨t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, trivial⟩ m hm'

theorem nrows_len : ∀ i, i < 83 → (nBz.getD i []).length = i + 1 := by
  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok
  have hlen : (catLB (lch0 :: lchs)).length = 83 := by rw [h1]; exact llen_ok
  intro i hi
  have := h2 i (by rw [hlen]; exact hi)
  rw [show nBz = catLB (lch0 :: lchs) from rfl]
  rw [this, show lch0.a = 0 from rfl]; omega

theorem nsupp_ok : suppOK 83 7 nvE = true := by decide +kernel

theorem nincr_ok : incr (nvE.map (·.1)) = true := by decide +kernel

theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 83) = true := by decide +kernel

theorem nunit_ok : unitOK nvE = true := by decide +kernel

theorem nadj_ok : chAdj 0 83 nchs = true := by decide +kernel

/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`): the columns of the sparse matrix `nvE`
(nonzero entries `±1`, distinct rows, every column `< k` used), for the same `Bz`, `Cz` as `sector_statement`. -/
theorem null_statement : suppOK 83 7 nvE = true ∧ ∀ i, i < 83 → ∀ m, m < 7 →
    esum m (fun j => (24303806599945157935471805878615992517551191040 : Int) * symOf Bz i j - symOf Cz i j) nvE = 0 :=
  ⟨nsupp_ok, by
    have hEn : ∀ e ∈ nvE, e.1 < 83 := by
      intro e he
      have := List.all_eq_true.mp nlt_ok e he
      simpa [Nat.blt_eq] using this
    have h := null_of_keys 24303806599945157935471805878615992517551191040 7 83 nvE nBz nCz nchs nrows_len (incr_pairwise _ nincr_ok) hEn nunit_ok
      nadj_ok nt1_ok nt2_ok
    rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h⟩

#print axioms null_statement

end Cert.t_mm_mm_mm
