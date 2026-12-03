import Cert.t_mm_pp_mp.All
import Cert.t_mm_pp_mp.K0
import Cert.t_mm_pp_mp.K1
import Cert.t_mm_pp_mp.K2
import Cert.t_mm_pp_mp.K3
import Cert.t_mm_pp_mp.K4
import Cert.t_mm_pp_mp.K5
import Cert.t_mm_pp_mp.K6
import Cert.t_mm_pp_mp.K7
import Cert.t_mm_pp_mp.K8
import Cert.t_mm_pp_mp.K9
import Cert.t_mm_pp_mp.K10
import Cert.t_mm_pp_mp.K11
import Cert.t_mm_pp_mp.K12
import Cert.t_mm_pp_mp.K13
import Cert.t_mm_pp_mp.K14
import Cert.t_mm_pp_mp.K15
import Cert.t_mm_pp_mp.K16
import Cert.t_mm_pp_mp.K17

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pp_mp
open PDCert PDCert.SoundS PDCert.Link

/-! Sector triple mm,pp,mp: n = 575, k = 58. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 1), `tc = t2d * qd` (qd = 20), `kap = qd * rho * t2n`, `t2d = 1180591620717411303424`, `t2n = 1`, `g = 466648883905167360`,
`rho` (234 bits) = 13920712988460302645597622760491889783456638997360874198417515757306880. -/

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
  ⟨537, M16, LB16, LC16, LU16, LVseg16⟩,
  ⟨558, M17, LB17, LC17, LU17, LVseg17⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 58 167 810182286156172256870401 466648883905167360 16434677108588266855699095314817698236352858254580026689808829619081257473947187232762757120 23611832414348226068480 278414259769206052911952455209837795669132779947217483968350315146137600 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 58 167 810182286156172256870401 466648883905167360 16434677108588266855699095314817698236352858254580026689808829619081257473947187232762757120 23611832414348226068480 278414259769206052911952455209837795669132779947217483968350315146137600 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, lchunk17, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 466648883905167360 && Nat.blt 575 810182286156172256870401 && Nat.blt (Nat.mul (58 + 2) (Nat.mul 4 (Nat.mul 810182286156172256870401 810182286156172256870401))) (Nat.shiftLeft 1 167)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 575 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (16434677108588266855699095314817698236352858254580026689808829619081257473947187232762757120 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (278414259769206052911952455209837795669132779947217483968350315146137600 : Int) * sumTo (fun l => Yd 167 810182286156172256870401 58 (catLU (lch0 :: lchs)) i l * Yd 167 810182286156172256870401 58 (catLU (lch0 :: lchs)) j l) 58) 575 :=
  posDef_link 575 58 167 810182286156172256870401 466648883905167360 16434677108588266855699095314817698236352858254580026689808829619081257473947187232762757120 23611832414348226068480 278414259769206052911952455209837795669132779947217483968350315146137600 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (16434677108588266855699095314817698236352858254580026689808829619081257473947187232762757120 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (278414259769206052911952455209837795669132779947217483968350315146137600 : Int) * sumTo (fun l => Y i l * Y j l) 58) 575 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.t_mm_pp_mp
