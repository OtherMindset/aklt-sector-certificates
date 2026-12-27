import Cert.cross_j2.Link
import Cert.cross_j2.NV
import Cert.cross_j2.NData
import Cert.cross_j2.NCh
import Cert.cross_j2.NT0
import Cert.cross_j2.NT1
import Cert.cross_j2.NT2
import Cert.cross_j2.NK0
import Cert.cross_j2.NK1
import Cert.cross_j2.NK2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j2

open PDCert PDCert.SoundS PDCert.Null PDCert.NullK PDCert.NullP PDCert.NullKZ PDCert.Link

theorem nt1_ok : ∀ ch ∈ nchs, t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true := by
  intro ch hch
  rcases List.mem_cons.mp hch with rfl | hch
  · exact t1_0
  rcases List.mem_cons.mp hch with rfl | hch
  · exact t1_1
  rcases List.mem_cons.mp hch with rfl | hch
  · exact t1_2
  exact absurd hch List.not_mem_nil

def nkeys : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem nkeys_eq : nkeys = List.range 20 := by decide +kernel

theorem nt2_ok : ∀ m, m < 20 → t2OKZ 1 m nvE nBz nCz nchs = true := by
  intro m hm
  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_0
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_1
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_2
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_3
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_4
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_5
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_6
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_7
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_8
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_9
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_10
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_11
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_12
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_13
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_14
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_15
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_16
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_17
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_18
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_19
  exact absurd hm' List.not_mem_nil

theorem nrows_len : ∀ i, i < 550 → (nBz.getD i []).length = i + 1 := by
  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok
  have hlen : (catLB (lch0 :: lchs)).length = 550 := by rw [h1]; exact llen_ok
  intro i hi
  have := h2 i (by rw [hlen]; exact hi)
  rw [show nBz = catLB (lch0 :: lchs) from rfl]
  rw [this, show lch0.a = 0 from rfl]; omega

theorem nsort_ok : keysSorted 20 nvE = true := by decide +kernel

theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 550) = true := by decide +kernel

theorem nadj_ok : chAdj 0 550 nchs = true := by decide +kernel

/-- Pivot rows: for column `l`, a row where only column `l` of `V` is nonzero. -/
def npiv : List Nat := [12, 13, 4, 3, 8, 46, 44, 43, 6, 94, 92, 91, 96, 138, 169, 167, 166, 171, 213, 240]

theorem npiv_ok : pivOK 550 20 nvE npiv = true := by decide +kernel

/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`, the same `Bz`, `Cz` as `sector_statement`):
the `n × k` integer matrix `V j l = vval j l nvE` satisfies `(ρ B − C) V = 0`, and its columns are
linearly independent. -/
theorem null_statement :
    (∀ i, i < 550 → ∀ m, m < 20 →
      sumTo (fun j => vval j m nvE * ((1 : Int) * symOf Bz i j - symOf Cz i j)) 550 = 0) ∧
    (∀ c : Nat → Int, (∀ i, i < 550 → sumTo (fun l => c l * vval i l nvE) 20 = 0) → ∀ l, l < 20 → c l = 0) := by
  have hEn : ∀ e ∈ nvE, e.1 < 550 := by
    intro e he
    have := List.all_eq_true.mp nlt_ok e he
    simpa [Nat.blt_eq] using this
  have h := null_blockK 1 20 550 nvE nBz nCz nchs npiv nrows_len nsort_ok hEn nadj_ok nt1_ok nt2_ok npiv_ok
  rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h

#print axioms null_statement

end Cert.cross_j2
