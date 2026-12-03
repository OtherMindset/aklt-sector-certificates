import Cert.p_mm_pp.All
import Cert.p_mm_pp.K0
import Cert.p_mm_pp.K1
import Cert.p_mm_pp.K2
import Cert.p_mm_pp.K3
import Cert.p_mm_pp.K4
import Cert.p_mm_pp.K5
import Cert.p_mm_pp.K6
import Cert.p_mm_pp.K7
import Cert.p_mm_pp.K8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_pp
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mm,pp: n = 332, k = 33. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 70368744177664`, `t2n = 1`, `g = 67630273029734400`,
`rho` (505 bits) = 104110248252589668206821230871836522128274054584167864549905112508884154420701415104378417081345808819367167891175390975151706368760737131658752193536000. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨40, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨80, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨120, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨160, M4, LB4, LC4, LU4, LVseg4⟩,
  ⟨200, M5, LB5, LC5, LU5, LVseg5⟩,
  ⟨240, M6, LB6, LC6, LU6, LVseg6⟩,
  ⟨280, M7, LB7, LC7, LU7, LVseg7⟩,
  ⟨319, M8, LB8, LC8, LU8, LVseg8⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 33 119 64528660581580801 67630273029734400 358979263852419069387302820002810561658331982837377810811846831117337226146394828954944481867510136942537400613736283679559126992956486769656334881044295636322615296000 112589990684262400 166576397204143469130913969394938435405238487334668583279848180014214647073122264167005467330153294110987468625880625560242730190017179410654003509657600000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 33 119 64528660581580801 67630273029734400 358979263852419069387302820002810561658331982837377810811846831117337226146394828954944481867510136942537400613736283679559126992956486769656334881044295636322615296000 112589990684262400 166576397204143469130913969394938435405238487334668583279848180014214647073122264167005467330153294110987468625880625560242730190017179410654003509657600000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 67630273029734400 && Nat.blt 332 64528660581580801 && Nat.blt (Nat.mul (33 + 2) (Nat.mul 4 (Nat.mul 64528660581580801 64528660581580801))) (Nat.shiftLeft 1 119)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 332 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (358979263852419069387302820002810561658331982837377810811846831117337226146394828954944481867510136942537400613736283679559126992956486769656334881044295636322615296000 : Int) * symOf Bz i j - (112589990684262400 : Int) * symOf Cz i j
    + (166576397204143469130913969394938435405238487334668583279848180014214647073122264167005467330153294110987468625880625560242730190017179410654003509657600000 : Int) * sumTo (fun l => Yd 119 64528660581580801 33 (catLU (lch0 :: lchs)) i l * Yd 119 64528660581580801 33 (catLU (lch0 :: lchs)) j l) 33) 332 :=
  posDef_link 332 33 119 64528660581580801 67630273029734400 358979263852419069387302820002810561658331982837377810811846831117337226146394828954944481867510136942537400613736283679559126992956486769656334881044295636322615296000 112589990684262400 166576397204143469130913969394938435405238487334668583279848180014214647073122264167005467330153294110987468625880625560242730190017179410654003509657600000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (358979263852419069387302820002810561658331982837377810811846831117337226146394828954944481867510136942537400613736283679559126992956486769656334881044295636322615296000 : Int) * symOf Bz i j - (112589990684262400 : Int) * symOf Cz i j
    + (166576397204143469130913969394938435405238487334668583279848180014214647073122264167005467330153294110987468625880625560242730190017179410654003509657600000 : Int) * sumTo (fun l => Y i l * Y j l) 33) 332 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.p_mm_pp
