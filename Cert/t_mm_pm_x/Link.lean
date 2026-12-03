import Cert.t_mm_pm_x.All
import Cert.t_mm_pm_x.K0
import Cert.t_mm_pm_x.K1
import Cert.t_mm_pm_x.K2
import Cert.t_mm_pm_x.K3
import Cert.t_mm_pm_x.K4
import Cert.t_mm_pm_x.K5
import Cert.t_mm_pm_x.K6
import Cert.t_mm_pm_x.K7
import Cert.t_mm_pm_x.K8
import Cert.t_mm_pm_x.K9
import Cert.t_mm_pm_x.K10
import Cert.t_mm_pm_x.K11
import Cert.t_mm_pm_x.K12
import Cert.t_mm_pm_x.K13
import Cert.t_mm_pm_x.K14
import Cert.t_mm_pm_x.K15
import Cert.t_mm_pm_x.K16
import Cert.t_mm_pm_x.K17
import Cert.t_mm_pm_x.K18
import Cert.t_mm_pm_x.K19
import Cert.t_mm_pm_x.K20
import Cert.t_mm_pm_x.K21
import Cert.t_mm_pm_x.K22
import Cert.t_mm_pm_x.K23
import Cert.t_mm_pm_x.K24
import Cert.t_mm_pm_x.K25
import Cert.t_mm_pm_x.K26
import Cert.t_mm_pm_x.K27
import Cert.t_mm_pm_x.K28
import Cert.t_mm_pm_x.K29
import Cert.t_mm_pm_x.K30
import Cert.t_mm_pm_x.K31
import Cert.t_mm_pm_x.K32
import Cert.t_mm_pm_x.K33
import Cert.t_mm_pm_x.K34
import Cert.t_mm_pm_x.K35
import Cert.t_mm_pm_x.K36
import Cert.t_mm_pm_x.K37
import Cert.t_mm_pm_x.K38
import Cert.t_mm_pm_x.K39
import Cert.t_mm_pm_x.K40
import Cert.t_mm_pm_x.K41
import Cert.t_mm_pm_x.K42
import Cert.t_mm_pm_x.K43
import Cert.t_mm_pm_x.K44
import Cert.t_mm_pm_x.K45
import Cert.t_mm_pm_x.K46
import Cert.t_mm_pm_x.K47
import Cert.t_mm_pm_x.K48
import Cert.t_mm_pm_x.K49
import Cert.t_mm_pm_x.K50
import Cert.t_mm_pm_x.K51
import Cert.t_mm_pm_x.K52
import Cert.t_mm_pm_x.K53
import Cert.t_mm_pm_x.K54
import Cert.t_mm_pm_x.K55
import Cert.t_mm_pm_x.K56
import Cert.t_mm_pm_x.K57
import Cert.t_mm_pm_x.K58
import Cert.t_mm_pm_x.K59
import Cert.t_mm_pm_x.K60
import Cert.t_mm_pm_x.K61
import Cert.t_mm_pm_x.K62
import Cert.t_mm_pm_x.K63
import Cert.t_mm_pm_x.K64
import Cert.t_mm_pm_x.K65
import Cert.t_mm_pm_x.K66
import Cert.t_mm_pm_x.K67
import Cert.t_mm_pm_x.K68
import Cert.t_mm_pm_x.K69
import Cert.t_mm_pm_x.K70
import Cert.t_mm_pm_x.K71
import Cert.t_mm_pm_x.K72
import Cert.t_mm_pm_x.K73
import Cert.t_mm_pm_x.K74
import Cert.t_mm_pm_x.K75
import Cert.t_mm_pm_x.K76
import Cert.t_mm_pm_x.K77
import Cert.t_mm_pm_x.K78
import Cert.t_mm_pm_x.K79
import Cert.t_mm_pm_x.K80
import Cert.t_mm_pm_x.K81
import Cert.t_mm_pm_x.K82
import Cert.t_mm_pm_x.K83
import Cert.t_mm_pm_x.K84
import Cert.t_mm_pm_x.K85
import Cert.t_mm_pm_x.K86
import Cert.t_mm_pm_x.K87
import Cert.t_mm_pm_x.K88
import Cert.t_mm_pm_x.K89
import Cert.t_mm_pm_x.K90
import Cert.t_mm_pm_x.K91
import Cert.t_mm_pm_x.K92
import Cert.t_mm_pm_x.K93

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x
open PDCert PDCert.SoundS PDCert.Link

/-! Sector triple mm,pm,x: n = 1438, k = 130. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 1), `tc = t2d * qd` (qd = 20), `kap = qd * rho * t2n`, `t2d = 1180591620717411303424`, `t2n = 1`, `g = 40578163817840640`,
`rho` (586 bits) = 203684205598439088596457972102589475772956404681833955878100897797333187853589586689592876953539098371690474959284867576597014553837855752867811372697735360974313849368329216000. -/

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
  ⟨1257, M72, LB72, LC72, LU72, LVseg72⟩,
  ⟨1266, M73, LB73, LC73, LU73, LVseg73⟩,
  ⟨1275, M74, LB74, LC74, LU74, LVseg74⟩,
  ⟨1284, M75, LB75, LC75, LU75, LVseg75⟩,
  ⟨1293, M76, LB76, LC76, LU76, LVseg76⟩,
  ⟨1302, M77, LB77, LC77, LU77, LVseg77⟩,
  ⟨1311, M78, LB78, LC78, LU78, LVseg78⟩,
  ⟨1320, M79, LB79, LC79, LU79, LVseg79⟩,
  ⟨1329, M80, LB80, LC80, LU80, LVseg80⟩,
  ⟨1337, M81, LB81, LC81, LU81, LVseg81⟩,
  ⟨1345, M82, LB82, LC82, LU82, LVseg82⟩,
  ⟨1353, M83, LB83, LC83, LU83, LVseg83⟩,
  ⟨1361, M84, LB84, LC84, LU84, LVseg84⟩,
  ⟨1369, M85, LB85, LC85, LU85, LVseg85⟩,
  ⟨1377, M86, LB86, LC86, LU86, LVseg86⟩,
  ⟨1385, M87, LB87, LC87, LU87, LVseg87⟩,
  ⟨1393, M88, LB88, LC88, LU88, LVseg88⟩,
  ⟨1401, M89, LB89, LC89, LU89, LVseg89⟩,
  ⟨1409, M90, LB90, LC90, LU90, LVseg90⟩,
  ⟨1417, M91, LB91, LC91, LU91, LVseg91⟩,
  ⟨1425, M92, LB92, LC92, LU92, LVseg92⟩,
  ⟨1433, M93, LB93, LC93, LU93, LVseg93⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 130 167 509119194118776422400001 40578163817840640 240467866401999624502674028036366443913499899652563458713858975755258491474403065854253642007173656031117954823331775516566333678324711710060442991565836543005202938303789407070157781915700035584000 23611832414348226068480 4073684111968781771929159442051789515459128093636679117562017955946663757071791733791857539070781967433809499185697351531940291076757115057356227453954707219486276987366584320000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 130 167 509119194118776422400001 40578163817840640 240467866401999624502674028036366443913499899652563458713858975755258491474403065854253642007173656031117954823331775516566333678324711710060442991565836543005202938303789407070157781915700035584000 23611832414348226068480 4073684111968781771929159442051789515459128093636679117562017955946663757071791733791857539070781967433809499185697351531940291076757115057356227453954707219486276987366584320000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11, lchunk12, lchunk13, lchunk14, lchunk15, lchunk16, lchunk17, lchunk18, lchunk19, lchunk20, lchunk21, lchunk22, lchunk23, lchunk24, lchunk25, lchunk26, lchunk27, lchunk28, lchunk29, lchunk30, lchunk31, lchunk32, lchunk33, lchunk34, lchunk35, lchunk36, lchunk37, lchunk38, lchunk39, lchunk40, lchunk41, lchunk42, lchunk43, lchunk44, lchunk45, lchunk46, lchunk47, lchunk48, lchunk49, lchunk50, lchunk51, lchunk52, lchunk53, lchunk54, lchunk55, lchunk56, lchunk57, lchunk58, lchunk59, lchunk60, lchunk61, lchunk62, lchunk63, lchunk64, lchunk65, lchunk66, lchunk67, lchunk68, lchunk69, lchunk70, lchunk71, lchunk72, lchunk73, lchunk74, lchunk75, lchunk76, lchunk77, lchunk78, lchunk79, lchunk80, lchunk81, lchunk82, lchunk83, lchunk84, lchunk85, lchunk86, lchunk87, lchunk88, lchunk89, lchunk90, lchunk91, lchunk92, lchunk93, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 40578163817840640 && Nat.blt 1438 509119194118776422400001 && Nat.blt (Nat.mul (130 + 2) (Nat.mul 4 (Nat.mul 509119194118776422400001 509119194118776422400001))) (Nat.shiftLeft 1 167)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 1438 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (240467866401999624502674028036366443913499899652563458713858975755258491474403065854253642007173656031117954823331775516566333678324711710060442991565836543005202938303789407070157781915700035584000 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (4073684111968781771929159442051789515459128093636679117562017955946663757071791733791857539070781967433809499185697351531940291076757115057356227453954707219486276987366584320000 : Int) * sumTo (fun l => Yd 167 509119194118776422400001 130 (catLU (lch0 :: lchs)) i l * Yd 167 509119194118776422400001 130 (catLU (lch0 :: lchs)) j l) 130) 1438 :=
  posDef_link 1438 130 167 509119194118776422400001 40578163817840640 240467866401999624502674028036366443913499899652563458713858975755258491474403065854253642007173656031117954823331775516566333678324711710060442991565836543005202938303789407070157781915700035584000 23611832414348226068480 4073684111968781771929159442051789515459128093636679117562017955946663757071791733791857539070781967433809499185697351531940291076757115057356227453954707219486276987366584320000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (240467866401999624502674028036366443913499899652563458713858975755258491474403065854253642007173656031117954823331775516566333678324711710060442991565836543005202938303789407070157781915700035584000 : Int) * symOf Bz i j - (23611832414348226068480 : Int) * symOf Cz i j
    + (4073684111968781771929159442051789515459128093636679117562017955946663757071791733791857539070781967433809499185697351531940291076757115057356227453954707219486276987366584320000 : Int) * sumTo (fun l => Y i l * Y j l) 130) 1438 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.t_mm_pm_x
