import Cert.p_mm_mp.All
import Cert.p_mm_mp.K0
import Cert.p_mm_mp.K1
import Cert.p_mm_mp.K2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_mp
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mm,mp: n = 109, k = 12. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 4503599627370496`, `t2n = 1`, `g = 12962468997365760`,
`rho` (234 bits) = 13920712988460302645597622760491889783456638997360874198417515757306880. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨40, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨80, M2, LB2, LC2, LU2, LVseg2⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 12 118 68003929622052865 12962468997365760 3071972573550510696141264611915844778371010034463582259371309857692648377317093560811520 7205759403792793600 22273140781536484232956196416787023653530622395777398717468025211691008000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 12 118 68003929622052865 12962468997365760 3071972573550510696141264611915844778371010034463582259371309857692648377317093560811520 7205759403792793600 22273140781536484232956196416787023653530622395777398717468025211691008000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 12962468997365760 && Nat.blt 109 68003929622052865 && Nat.blt (Nat.mul (12 + 2) (Nat.mul 4 (Nat.mul 68003929622052865 68003929622052865))) (Nat.shiftLeft 1 118)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 109 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (3071972573550510696141264611915844778371010034463582259371309857692648377317093560811520 : Int) * symOf Bz i j - (7205759403792793600 : Int) * symOf Cz i j
    + (22273140781536484232956196416787023653530622395777398717468025211691008000 : Int) * sumTo (fun l => Yd 118 68003929622052865 12 (catLU (lch0 :: lchs)) i l * Yd 118 68003929622052865 12 (catLU (lch0 :: lchs)) j l) 12) 109 :=
  posDef_link 109 12 118 68003929622052865 12962468997365760 3071972573550510696141264611915844778371010034463582259371309857692648377317093560811520 7205759403792793600 22273140781536484232956196416787023653530622395777398717468025211691008000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (3071972573550510696141264611915844778371010034463582259371309857692648377317093560811520 : Int) * symOf Bz i j - (7205759403792793600 : Int) * symOf Cz i j
    + (22273140781536484232956196416787023653530622395777398717468025211691008000 : Int) * sumTo (fun l => Y i l * Y j l) 12) 109 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.p_mm_mp
