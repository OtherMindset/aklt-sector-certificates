import Cert.t_mm_pm_pm.All
import Cert.t_mm_pm_pm.K0
import Cert.t_mm_pm_pm.K1
import Cert.t_mm_pm_pm.K2
import Cert.t_mm_pm_pm.K3
import Cert.t_mm_pm_pm.K4
import Cert.t_mm_pm_pm.K5
import Cert.t_mm_pm_pm.K6
import Cert.t_mm_pm_pm.K7
import Cert.t_mm_pm_pm.K8
import Cert.t_mm_pm_pm.K9
import Cert.t_mm_pm_pm.K10
import Cert.t_mm_pm_pm.K11
import Cert.t_mm_pm_pm.K12
import Cert.t_mm_pm_pm.K13
import Cert.t_mm_pm_pm.K14
import Cert.t_mm_pm_pm.K15
import Cert.t_mm_pm_pm.K16
import Cert.t_mm_pm_pm.K17
import Cert.t_mm_pm_pm.K18
import Cert.t_mm_pm_pm.K19
import Cert.t_mm_pm_pm.K20
import Cert.t_mm_pm_pm.K21
import Cert.t_mm_pm_pm.K22
import Cert.t_mm_pm_pm.K23
import Cert.t_mm_pm_pm.K24
import Cert.t_mm_pm_pm.K25
import Cert.t_mm_pm_pm.K26
import Cert.t_mm_pm_pm.K27
import Cert.t_mm_pm_pm.K28
import Cert.t_mm_pm_pm.K29
import Cert.t_mm_pm_pm.K30
import Cert.t_mm_pm_pm.K31
import Cert.t_mm_pm_pm.K32
import Cert.t_mm_pm_pm.K33
import Cert.t_mm_pm_pm.K34
import Cert.t_mm_pm_pm.K35
import Cert.t_mm_pm_pm.K36
import Cert.t_mm_pm_pm.K37
import Cert.t_mm_pm_pm.K38
import Cert.t_mm_pm_pm.K39
import Cert.t_mm_pm_pm.K40
import Cert.t_mm_pm_pm.K41
import Cert.t_mm_pm_pm.K42
import Cert.t_mm_pm_pm.K43
import Cert.t_mm_pm_pm.K44
import Cert.t_mm_pm_pm.K45
import Cert.t_mm_pm_pm.K46
import Cert.t_mm_pm_pm.K47
import Cert.t_mm_pm_pm.K48
import Cert.t_mm_pm_pm.K49
import Cert.t_mm_pm_pm.K50
import Cert.t_mm_pm_pm.K51
import Cert.t_mm_pm_pm.K52
import Cert.t_mm_pm_pm.K53
import Cert.t_mm_pm_pm.K54
import Cert.t_mm_pm_pm.K55
import Cert.t_mm_pm_pm.K56
import Cert.t_mm_pm_pm.K57
import Cert.t_mm_pm_pm.K58
import Cert.t_mm_pm_pm.K59
import Cert.t_mm_pm_pm.K60
import Cert.t_mm_pm_pm.K61
import Cert.t_mm_pm_pm.K62
import Cert.t_mm_pm_pm.K63
import Cert.t_mm_pm_pm.K64
import Cert.t_mm_pm_pm.K65
import Cert.t_mm_pm_pm.K66
import Cert.t_mm_pm_pm.K67
import Cert.t_mm_pm_pm.K68
import Cert.t_mm_pm_pm.K69
import Cert.t_mm_pm_pm.K70
import Cert.t_mm_pm_pm.K71
import Cert.t_mm_pm_pm.K72

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm
open PDCert PDCert.SoundS PDCert.Link

/-! Sector triple mm,pm,pm: n = 1258, k = 105. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 1), `tc = t2d * qd` (qd = 20), `kap = qd * rho * t2n`, `t2d = 1180591620717411303424`, `t2n = 1`, `g = 324625310542725120`,
`rho` (453 bits) = 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000. -/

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
  ⟨1082, M54, LB54, LC54, LU54, LVseg54⟩,
  ⟨1093, M55, LB55, LC55, LU55, LVseg55⟩,
  ⟨1103, M56, LB56, LC56, LU56, LVseg56⟩,
  ⟨1113, M57, LB57, LC57, LU57, LVseg57⟩,
  ⟨1123, M58, LB58, LC58, LU58, LVseg58⟩,
  ⟨1133, M59, LB59, LC59, LU59, LVseg59⟩,
  ⟨1143, M60, LB60, LC60, LU60, LVseg60⟩,
  ⟨1153, M61, LB61, LC61, LU61, LVseg61⟩,
  ⟨1163, M62, LB62, LC62, LU62, LVseg62⟩,
  ⟨1173, M63, LB63, LC63, LU63, LVseg63⟩,
  ⟨1183, M64, LB64, LC64, LU64, LVseg64⟩,
  ⟨1193, M65, LB65, LC65, LU65, LVseg65⟩,
  ⟨1203, M66, LB66, LC66, LU66, LVseg66⟩,
  ⟨1212, M67, LB67, LC67, LU67, LVseg67⟩,
  ⟨1221, M68, LB68, LC68, LU68, LVseg68⟩,
  ⟨1230, M69, LB69, LC69, LU69, LVseg69⟩,
  ⟨1239, M70, LB70, LC70, LU70, LVseg70⟩,
  ⟨1248, M71, LB71, LC71, LU71, LVseg71⟩,
  ⟨1257, M72, LB72, LC72, LU72, LVseg72⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 105 166 421344201235223347200001 324625310542725120 14731814887758109935612289404993070067062652791348626449390415252581633262311988035275498225752279773994597823347979584846298677308901382376954169667878912000 23611832414348226068480 249566651655650632059206129668696861254142125202532560435516237938220252558343799637366618450581337518144599220125077222138801903349760000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 105 166 421344201235223347200001 324625310542725120 14731814887758109935612289404993070067062652791348626449390415252581633262311988035275498225752279773994597823347979584846298677308901382376954169667878912000 23611832414348226068480 249566651655650632059206129668696861254142125202532560435516237938220252558343799637366618450581337518144599220125077222138801903349760000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, lchunk17, lchunk18, lchunk19, lchunk20, lchunk21, lchunk22, lchunk23, lchunk24, lchunk25, lchunk26, lchunk27, lchunk28, lchunk29, lchunk30, lchunk31, lchunk32, lchunk33, lchunk34, lchunk35, lchunk36, lchunk37, lchunk38, lchunk39, lchunk40, lchunk41, lchunk42, lchunk43, lchunk44, lchunk45, lchunk46, lchunk47, lchunk48, lchunk49, lchunk50, lchunk51, lchunk52, lchunk53, lchunk54, lchunk55, lchunk56, lchunk57, lchunk58, lchunk59, lchunk60, lchunk61, lchunk62, lchunk63, lchunk64, lchunk65, lchunk66, lchunk67, lchunk68, lchunk69, lchunk70, lchunk71, lchunk72, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 324625310542725120 && Nat.blt 1258 421344201235223347200001 && Nat.blt (Nat.mul (105 + 2) (Nat.mul 4 (Nat.mul 421344201235223347200001 421344201235223347200001))) (Nat.shiftLeft 1 166)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 1258 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (14731814887758109935612289404993070067062652791348626449390415252581633262311988035275498225752279773994597823347979584846298677308901382376954169667878912000 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (249566651655650632059206129668696861254142125202532560435516237938220252558343799637366618450581337518144599220125077222138801903349760000 : Int) * sumTo (fun l => Yd 166 421344201235223347200001 105 (catLU (lch0 :: lchs)) i l * Yd 166 421344201235223347200001 105 (catLU (lch0 :: lchs)) j l) 105) 1258 :=
  posDef_link 1258 105 166 421344201235223347200001 324625310542725120 14731814887758109935612289404993070067062652791348626449390415252581633262311988035275498225752279773994597823347979584846298677308901382376954169667878912000 23611832414348226068480 249566651655650632059206129668696861254142125202532560435516237938220252558343799637366618450581337518144599220125077222138801903349760000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (14731814887758109935612289404993070067062652791348626449390415252581633262311988035275498225752279773994597823347979584846298677308901382376954169667878912000 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (249566651655650632059206129668696861254142125202532560435516237938220252558343799637366618450581337518144599220125077222138801903349760000 : Int) * sumTo (fun l => Y i l * Y j l) 105) 1258 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.t_mm_pm_pm
