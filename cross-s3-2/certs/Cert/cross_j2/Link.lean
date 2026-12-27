import Cert.cross_j2.All
import Cert.cross_j2.K0
import Cert.cross_j2.K1
import Cert.cross_j2.K2
import Cert.cross_j2.K3
import Cert.cross_j2.K4
import Cert.cross_j2.K5
import Cert.cross_j2.K6
import Cert.cross_j2.K7
import Cert.cross_j2.K8
import Cert.cross_j2.K9
import Cert.cross_j2.K10
import Cert.cross_j2.K11
import Cert.cross_j2.K12
import Cert.cross_j2.K13
import Cert.cross_j2.K14
import Cert.cross_j2.K15
import Cert.cross_j2.K16

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j2
open PDCert PDCert.SoundS PDCert.Link

/-! Sector cross 4.6.12,spin-3/2,J2: n = 550, k = 20. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 1), `tc = t2d * qd` (qd = 5), `kap = qd * rho * t2n`, `t2d = 17592186044416`, `t2n = 1`, `g = 1`,
`rho` (1 bits) = 1. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨40, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨80, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨120, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨160, M4, LB4, LC4, LU4, LVseg4⟩,
  ⟨200, M5, LB5, LC5, LU5, LVseg5⟩,
  ⟨240, M6, LB6, LC6, LU6, LVseg6⟩,
  ⟨280, M7, LB7, LC7, LU7, LVseg7⟩,
  ⟨319, M8, LB8, LC8, LU8, LVseg8⟩,
  ⟨354, M9, LB9, LC9, LU9, LVseg9⟩,
  ⟨386, M10, LB10, LC10, LU10, LVseg10⟩,
  ⟨415, M11, LB11, LC11, LU11, LVseg11⟩,
  ⟨442, M12, LB12, LC12, LU12, LVseg12⟩,
  ⟨468, M13, LB13, LC13, LU13, LVseg13⟩,
  ⟨492, M14, LB14, LC14, LU14, LVseg14⟩,
  ⟨515, M15, LB15, LC15, LU15, LVseg15⟩,
  ⟨537, M16, LB16, LC16, LU16, LVseg16⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 1 && Nat.blt 550 649451376010 && Nat.blt (Nat.mul (20 + 2) (Nat.mul 4 (Nat.mul 649451376010 649451376010))) (Nat.shiftLeft 1 85)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 550 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (17592186044416 : Int) * symOf Bz i j - (87960930222080 : Int) * symOf Cz i j
    + (5 : Int) * sumTo (fun l => Yd 85 649451376010 20 (catLU (lch0 :: lchs)) i l * Yd 85 649451376010 20 (catLU (lch0 :: lchs)) j l) 20) 550 :=
  posDef_link 550 20 85 649451376010 1 17592186044416 87960930222080 5 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (17592186044416 : Int) * symOf Bz i j - (87960930222080 : Int) * symOf Cz i j
    + (5 : Int) * sumTo (fun l => Y i l * Y j l) 20) 550 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.cross_j2
