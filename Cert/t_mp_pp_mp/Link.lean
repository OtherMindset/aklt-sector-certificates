import Cert.t_mp_pp_mp.All
import Cert.t_mp_pp_mp.K0
import Cert.t_mp_pp_mp.K1
import Cert.t_mp_pp_mp.K2
import Cert.t_mp_pp_mp.K3
import Cert.t_mp_pp_mp.K4
import Cert.t_mp_pp_mp.K5
import Cert.t_mp_pp_mp.K6
import Cert.t_mp_pp_mp.K7
import Cert.t_mp_pp_mp.K8
import Cert.t_mp_pp_mp.K9
import Cert.t_mp_pp_mp.K10
import Cert.t_mp_pp_mp.K11
import Cert.t_mp_pp_mp.K12
import Cert.t_mp_pp_mp.K13
import Cert.t_mp_pp_mp.K14
import Cert.t_mp_pp_mp.K15
import Cert.t_mp_pp_mp.K16
import Cert.t_mp_pp_mp.K17
import Cert.t_mp_pp_mp.K18
import Cert.t_mp_pp_mp.K19
import Cert.t_mp_pp_mp.K20
import Cert.t_mp_pp_mp.K21
import Cert.t_mp_pp_mp.K22
import Cert.t_mp_pp_mp.K23
import Cert.t_mp_pp_mp.K24
import Cert.t_mp_pp_mp.K25
import Cert.t_mp_pp_mp.K26
import Cert.t_mp_pp_mp.K27
import Cert.t_mp_pp_mp.K28
import Cert.t_mp_pp_mp.K29
import Cert.t_mp_pp_mp.K30
import Cert.t_mp_pp_mp.K31
import Cert.t_mp_pp_mp.K32
import Cert.t_mp_pp_mp.K33
import Cert.t_mp_pp_mp.K34
import Cert.t_mp_pp_mp.K35
import Cert.t_mp_pp_mp.K36
import Cert.t_mp_pp_mp.K37
import Cert.t_mp_pp_mp.K38
import Cert.t_mp_pp_mp.K39
import Cert.t_mp_pp_mp.K40
import Cert.t_mp_pp_mp.K41
import Cert.t_mp_pp_mp.K42
import Cert.t_mp_pp_mp.K43
import Cert.t_mp_pp_mp.K44
import Cert.t_mp_pp_mp.K45
import Cert.t_mp_pp_mp.K46
import Cert.t_mp_pp_mp.K47
import Cert.t_mp_pp_mp.K48
import Cert.t_mp_pp_mp.K49
import Cert.t_mp_pp_mp.K50
import Cert.t_mp_pp_mp.K51
import Cert.t_mp_pp_mp.K52
import Cert.t_mp_pp_mp.K53
import Cert.t_mp_pp_mp.K54

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pp_mp
open PDCert PDCert.SoundS PDCert.Link

/-! Sector triple mp,pp,mp: n = 1084, k = 112. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 1), `tc = t2d * qd` (qd = 20), `kap = qd * rho * t2n`, `t2d = 295147905179352825856`, `t2n = 1`, `g = 4199839955146506240`,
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
  ⟨558, M17, LB17, LC17, LU17, LVseg17⟩,
  ⟨579, M18, LB18, LC18, LU18, LVseg18⟩,
  ⟨599, M19, LB19, LC19, LU19, LVseg19⟩,
  ⟨618, M20, LB20, LC20, LU20, LVseg20⟩,
  ⟨637, M21, LB21, LC21, LU21, LVseg21⟩,
  ⟨655, M22, LB22, LC22, LU22, LVseg22⟩,
  ⟨673, M23, LB23, LC23, LU23, LVseg23⟩,
  ⟨690, M24, LB24, LC24, LU24, LVseg24⟩,
  ⟨707, M25, LB25, LC25, LU25, LVseg25⟩,
  ⟨723, M26, LB26, LC26, LU26, LVseg26⟩,
  ⟨739, M27, LB27, LC27, LU27, LVseg27⟩,
  ⟨755, M28, LB28, LC28, LU28, LVseg28⟩,
  ⟨770, M29, LB29, LC29, LU29, LVseg29⟩,
  ⟨785, M30, LB30, LC30, LU30, LVseg30⟩,
  ⟨800, M31, LB31, LC31, LU31, LVseg31⟩,
  ⟨814, M32, LB32, LC32, LU32, LVseg32⟩,
  ⟨828, M33, LB33, LC33, LU33, LVseg33⟩,
  ⟨842, M34, LB34, LC34, LU34, LVseg34⟩,
  ⟨856, M35, LB35, LC35, LU35, LVseg35⟩,
  ⟨869, M36, LB36, LC36, LU36, LVseg36⟩,
  ⟨882, M37, LB37, LC37, LU37, LVseg37⟩,
  ⟨895, M38, LB38, LC38, LU38, LVseg38⟩,
  ⟨908, M39, LB39, LC39, LU39, LVseg39⟩,
  ⟨921, M40, LB40, LC40, LU40, LVseg40⟩,
  ⟨933, M41, LB41, LC41, LU41, LVseg41⟩,
  ⟨945, M42, LB42, LC42, LU42, LVseg42⟩,
  ⟨957, M43, LB43, LC43, LU43, LVseg43⟩,
  ⟨969, M44, LB44, LC44, LU44, LVseg44⟩,
  ⟨981, M45, LB45, LC45, LU45, LVseg45⟩,
  ⟨993, M46, LB46, LC46, LU46, LVseg46⟩,
  ⟨1005, M47, LB47, LC47, LU47, LVseg47⟩,
  ⟨1016, M48, LB48, LC48, LU48, LVseg48⟩,
  ⟨1027, M49, LB49, LC49, LU49, LVseg49⟩,
  ⟨1038, M50, LB50, LC50, LU50, LVseg50⟩,
  ⟨1049, M51, LB51, LC51, LU51, LVseg51⟩,
  ⟨1060, M52, LB52, LC52, LU52, LVseg52⟩,
  ⟨1071, M53, LB53, LC53, LU53, LVseg53⟩,
  ⟨1082, M54, LB54, LC54, LU54, LVseg54⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 112 168 779603365521632998195201 4199839955146506240 4108669277147066713924773828704424559088214563645006672452207404770314368486796808190689280 5902958103587056517120 278414259769206052911952455209837795669132779947217483968350315146137600 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 112 168 779603365521632998195201 4199839955146506240 4108669277147066713924773828704424559088214563645006672452207404770314368486796808190689280 5902958103587056517120 278414259769206052911952455209837795669132779947217483968350315146137600 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, lchunk17, lchunk18, lchunk19, lchunk20, lchunk21, lchunk22, lchunk23, lchunk24, lchunk25, lchunk26, lchunk27, lchunk28, lchunk29, lchunk30, lchunk31, lchunk32, lchunk33, lchunk34, lchunk35, lchunk36, lchunk37, lchunk38, lchunk39, lchunk40, lchunk41, lchunk42, lchunk43, lchunk44, lchunk45, lchunk46, lchunk47, lchunk48, lchunk49, lchunk50, lchunk51, lchunk52, lchunk53, lchunk54, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 4199839955146506240 && Nat.blt 1084 779603365521632998195201 && Nat.blt (Nat.mul (112 + 2) (Nat.mul 4 (Nat.mul 779603365521632998195201 779603365521632998195201))) (Nat.shiftLeft 1 168)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 1084 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (4108669277147066713924773828704424559088214563645006672452207404770314368486796808190689280 : Int) * symOf Bz i j - (5902958103587056517120 : Int) * symOf Cz i j
    + (278414259769206052911952455209837795669132779947217483968350315146137600 : Int) * sumTo (fun l => Yd 168 779603365521632998195201 112 (catLU (lch0 :: lchs)) i l * Yd 168 779603365521632998195201 112 (catLU (lch0 :: lchs)) j l) 112) 1084 :=
  posDef_link 1084 112 168 779603365521632998195201 4199839955146506240 4108669277147066713924773828704424559088214563645006672452207404770314368486796808190689280 5902958103587056517120 278414259769206052911952455209837795669132779947217483968350315146137600 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (4108669277147066713924773828704424559088214563645006672452207404770314368486796808190689280 : Int) * symOf Bz i j - (5902958103587056517120 : Int) * symOf Cz i j
    + (278414259769206052911952455209837795669132779947217483968350315146137600 : Int) * sumTo (fun l => Y i l * Y j l) 112) 1084 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.t_mp_pp_mp
