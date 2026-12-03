import Cert.b856s.All
import Cert.b856s.K0
import Cert.b856s.K1
import Cert.b856s.K2
import Cert.b856s.K3
import Cert.b856s.K4
import Cert.b856s.K5
import Cert.b856s.K6
import Cert.b856s.K7
import Cert.b856s.K8
import Cert.b856s.K9
import Cert.b856s.K10
import Cert.b856s.K11
import Cert.b856s.K12
import Cert.b856s.K13
import Cert.b856s.K14
import Cert.b856s.K15
import Cert.b856s.K16
import Cert.b856s.K17
import Cert.b856s.K18
import Cert.b856s.K19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.b856s
open PDCert PDCert.SoundS PDCert.Link

/-! Block test ppp (parity types p,p,p, q = 2/3): n = 856, k = 38. Data: `Bz` = the Gram matrix `G`, `Cz` = `C` (lower
triangles), `Y = G V` (n × k, packed in `LU`), `V` an exact basis of the null space of `C - G`; `rho = 1`.
`tq = t2d * qn`, `tc = t2d * qd`, `kap = qd * t2n`, `t2d = 67108864`, `t2n = 1`, `g = 1`. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨120, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨232, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨306, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨365, M4, LB4, LC4, LU4, LVseg4⟩,
  ⟨416, M5, LB5, LC5, LU5, LVseg5⟩,
  ⟨461, M6, LB6, LC6, LU6, LVseg6⟩,
  ⟨502, M7, LB7, LC7, LU7, LVseg7⟩,
  ⟨540, M8, LB8, LC8, LU8, LVseg8⟩,
  ⟨575, M9, LB9, LC9, LU9, LVseg9⟩,
  ⟨608, M10, LB10, LC10, LU10, LVseg10⟩,
  ⟨640, M11, LB11, LC11, LU11, LVseg11⟩,
  ⟨670, M12, LB12, LC12, LU12, LVseg12⟩,
  ⟨699, M13, LB13, LC13, LU13, LVseg13⟩,
  ⟨727, M14, LB14, LC14, LU14, LVseg14⟩,
  ⟨753, M15, LB15, LC15, LU15, LVseg15⟩,
  ⟨779, M16, LB16, LC16, LU16, LVseg16⟩,
  ⟨804, M17, LB17, LC17, LU17, LVseg17⟩,
  ⟨828, M18, LB18, LC18, LU18, LVseg18⟩,
  ⟨851, M19, LB19, LC19, LU19, LVseg19⟩]

/-- The sector's `B` (`Bz`) and `rho * C` (`Cz`), lower triangles. -/
noncomputable def Bz : List (List Int) := catLB (lch0 :: lchs)
noncomputable def Cz : List (List Int) := catLC (lch0 :: lchs)

def LListAll (P : LChunk → Prop) : List LChunk → Prop
  | [] => True
  | a :: l => P a ∧ LListAll P l

theorem LListAll.mem {P : LChunk → Prop} : ∀ {l : List LChunk}, LListAll P l → ∀ ch ∈ l, P ch
  | [], _, ch, h => by simp at h
  | _ :: _, ⟨ha, hl⟩, ch, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ha
    · exact LListAll.mem hl ch h

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 38 74 8375220001 1 134217728 201326592 3 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 38 74 8375220001 1 134217728 201326592 3 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, lchunk17, lchunk18, lchunk19, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 1 && Nat.blt 856 8375220001 && Nat.blt (Nat.mul (38 + 2) (Nat.mul 4 (Nat.mul 8375220001 8375220001))) (Nat.shiftLeft 1 74)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 856 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (134217728 : Int) * symOf Bz i j - (201326592 : Int) * symOf Cz i j
    + (3 : Int) * sumTo (fun l => Yd 74 8375220001 38 (catLU (lch0 :: lchs)) i l * Yd 74 8375220001 38 (catLU (lch0 :: lchs)) j l) 38) 856 :=
  posDef_link 856 38 74 8375220001 1 134217728 201326592 3 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **The block's rank-lift test**, in integer form: some integer `n × k` matrix `Y` makes
`tq G - tc C + kap Y Yᵀ` positive definite (`tq = t2d qn`, `tc = t2d qd`); dividing by `qd t2d` gives
`q G - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem block_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (134217728 : Int) * symOf Bz i j - (201326592 : Int) * symOf Cz i j
    + (3 : Int) * sumTo (fun l => Y i l * Y j l) 38) 856 :=
  ⟨_, sector_posDef⟩

#print axioms block_statement

end Cert.b856s
