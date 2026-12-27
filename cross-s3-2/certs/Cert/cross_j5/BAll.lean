import Cert.cross_j5.Link
import Cert.cross_j5.BC0
import PDCert.SoundS

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j5
open PDCert PDCert.SoundS PDCert.Link

/-- Chunks of the certificate for `B`; their rows are the link's `Bz` rows `LB<k>`. -/
noncomputable def bch0 : Chunk := ⟨0, LB0, BU0, BVseg0,
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    []⟩

noncomputable def bchs : List Chunk := [
]

theorem bchunks_ok : ∀ ch ∈ bch0 :: bchs, PDCert.Fast.chunkOKS 22 1 31 4096 8 ch.a ch.M ch.U ch.Vseg BV ch.sIn ch.sOut = true :=
  ListAll.mem (P := fun ch => PDCert.Fast.chunkOKS 22 1 31 4096 8 ch.a ch.M ch.U ch.Vseg BV ch.sIn ch.sOut = true)
    ⟨bchunk0, trivial⟩

theorem blinked_ok : linked (List.replicate 22 0) (bch0 :: bchs) = true := by decide +kernel

theorem blen_ok : (catM (bch0 :: bchs)).length = 22 := by decide +kernel

theorem bV_ok : catV (bch0 :: bchs) = BV := by decide +kernel

theorem bparams_ok : (Nat.blt 0 1 && Nat.blt 0 22 && Nat.blt (Nat.mul 22 (Nat.mul 4 (Nat.mul 4096 4096))) (Nat.shiftLeft 1 31)) = true := by decide +kernel

theorem B_posDef_cat : PosDefZ (symOf (catM (bch0 :: bchs))) 22 :=
  posDef_of_chunks 22 1 31 4096 8 BV bch0 bchs bparams_ok bchunks_ok blinked_ok rfl rfl blen_ok bV_ok

/-- The rows of this certificate are the link's `Bz` rows. -/
theorem bM_eq : catM (bch0 :: bchs) = Bz := rfl

/-- **`B` is positive definite**, for the same `Bz` as in `sector_statement`. -/
theorem B_posDef : PosDefZ (symOf Bz) 22 := by
  rw [← bM_eq]; exact B_posDef_cat

#print axioms B_posDef

end Cert.cross_j5
