import Cert.cross_j4.Link
import Cert.cross_j4.NV
import Cert.cross_j4.NData
import Cert.cross_j4.NCh
import Cert.cross_j4.NT0
import Cert.cross_j4.NK0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j4

open PDCert PDCert.SoundS PDCert.Null PDCert.NullK PDCert.NullP PDCert.NullKZ PDCert.Link

theorem nt1_ok : ∀ ch ∈ nchs, t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true := by
  intro ch hch
  rcases List.mem_cons.mp hch with rfl | hch
  · exact t1_0
  exact absurd hch List.not_mem_nil

def nkeys : List Nat := [0]

theorem nkeys_eq : nkeys = List.range 1 := by decide +kernel

theorem nt2_ok : ∀ m, m < 1 → t2OKZ 1 m nvE nBz nCz nchs = true := by
  intro m hm
  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm
  rcases List.mem_cons.mp hm' with rfl | hm'
  · exact t2_0
  exact absurd hm' List.not_mem_nil

theorem nrows_len : ∀ i, i < 108 → (nBz.getD i []).length = i + 1 := by
  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok
  have hlen : (catLB (lch0 :: lchs)).length = 108 := by rw [h1]; exact llen_ok
  intro i hi
  have := h2 i (by rw [hlen]; exact hi)
  rw [show nBz = catLB (lch0 :: lchs) from rfl]
  rw [this, show lch0.a = 0 from rfl]; omega

theorem nsort_ok : keysSorted 1 nvE = true := by decide +kernel

theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 108) = true := by decide +kernel

theorem nadj_ok : chAdj 0 108 nchs = true := by decide +kernel

/-- Pivot rows: for column `l`, a row where only column `l` of `V` is nonzero. -/
def npiv : List Nat := [0]

theorem npiv_ok : pivOK 108 1 nvE npiv = true := by decide +kernel

/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`, the same `Bz`, `Cz` as `sector_statement`):
the `n × k` integer matrix `V j l = vval j l nvE` satisfies `(ρ B − C) V = 0`, and its columns are
linearly independent. -/
theorem null_statement :
    (∀ i, i < 108 → ∀ m, m < 1 →
      sumTo (fun j => vval j m nvE * ((1 : Int) * symOf Bz i j - symOf Cz i j)) 108 = 0) ∧
    (∀ c : Nat → Int, (∀ i, i < 108 → sumTo (fun l => c l * vval i l nvE) 1 = 0) → ∀ l, l < 1 → c l = 0) := by
  have hEn : ∀ e ∈ nvE, e.1 < 108 := by
    intro e he
    have := List.all_eq_true.mp nlt_ok e he
    simpa [Nat.blt_eq] using this
  have h := null_blockK 1 1 108 nvE nBz nCz nchs npiv nrows_len nsort_ok hEn nadj_ok nt1_ok nt2_ok npiv_ok
  rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h

#print axioms null_statement

end Cert.cross_j4
