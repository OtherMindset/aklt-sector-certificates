import Cert.cross_j5.C0
import PDCert.SoundS

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j5
open PDCert PDCert.SoundS

/-- The chunk records (rows, packed factor rows, reversed rows, states). -/
noncomputable def ch0 : Chunk := ⟨0, M0, U0, Vseg0,
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    []⟩

noncomputable def chs : List Chunk := [
]

/-- The matrix (lower triangle, rows in order). -/
noncomputable def Mat : List (List Int) := catM (ch0 :: chs)

def ListAll (P : Chunk → Prop) : List Chunk → Prop
  | [] => True
  | a :: l => P a ∧ ListAll P l

theorem ListAll.mem {P : Chunk → Prop} : ∀ {l : List Chunk}, ListAll P l → ∀ ch ∈ l, P ch
  | [], _, ch, h => by simp at h
  | _ :: _, ⟨ha, hl⟩, ch, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ha
    · exact ListAll.mem hl ch h

theorem chunks_ok : ∀ ch ∈ ch0 :: chs, PDCert.Fast.chunkOKS 22 1 31 4096 8 ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true :=
  ListAll.mem (P := fun ch => PDCert.Fast.chunkOKS 22 1 31 4096 8 ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true)
    ⟨chunk0, trivial⟩

theorem linked_ok : linked (List.replicate 22 0) (ch0 :: chs) = true := by decide +kernel

theorem len_ok : (catM (ch0 :: chs)).length = 22 := by decide +kernel

theorem V_ok : catV (ch0 :: chs) = V := by decide +kernel

theorem params_ok : (Nat.blt 0 1 && Nat.blt 0 22 && Nat.blt (Nat.mul 22 (Nat.mul 4 (Nat.mul 4096 4096))) (Nat.shiftLeft 1 31)) = true := by decide +kernel

/-- **The matrix is positive definite** (over integer vectors). -/
theorem Mat_posDef : PosDefZ (symOf Mat) 22 :=
  posDef_of_chunks 22 1 31 4096 8 V ch0 chs params_ok chunks_ok linked_ok rfl rfl len_ok V_ok

#print axioms Mat_posDef

end Cert.cross_j5
