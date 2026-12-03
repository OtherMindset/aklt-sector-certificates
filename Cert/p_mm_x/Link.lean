import Cert.p_mm_x.All
import Cert.p_mm_x.K0
import Cert.p_mm_x.K1
import Cert.p_mm_x.K2
import Cert.p_mm_x.K3
import Cert.p_mm_x.K4
import Cert.p_mm_x.K5
import Cert.p_mm_x.K6
import Cert.p_mm_x.K7
import Cert.p_mm_x.K8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_x
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mm,x: n = 342, k = 32. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 1125899906842624`, `t2n = 1`, `g = 5635856085811200`,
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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 32 119 66243801451069441 5635856085811200 11237073377321225739127185224325137855302329142547234990099992572791734773870229937418392618514546533131389414160973549186468458402548669617616373621679297072653717018972092577398043931836416000 1801439850948198400 325894728957502541754332755364143161236730247490934329404961436475733100565743338703348603125662557394704759934855788122555223286140569204588498196316376577558902158989326745600000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 32 119 66243801451069441 5635856085811200 11237073377321225739127185224325137855302329142547234990099992572791734773870229937418392618514546533131389414160973549186468458402548669617616373621679297072653717018972092577398043931836416000 1801439850948198400 325894728957502541754332755364143161236730247490934329404961436475733100565743338703348603125662557394704759934855788122555223286140569204588498196316376577558902158989326745600000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 5635856085811200 && Nat.blt 342 66243801451069441 && Nat.blt (Nat.mul (32 + 2) (Nat.mul 4 (Nat.mul 66243801451069441 66243801451069441))) (Nat.shiftLeft 1 119)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 342 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (11237073377321225739127185224325137855302329142547234990099992572791734773870229937418392618514546533131389414160973549186468458402548669617616373621679297072653717018972092577398043931836416000 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (325894728957502541754332755364143161236730247490934329404961436475733100565743338703348603125662557394704759934855788122555223286140569204588498196316376577558902158989326745600000 : Int) * sumTo (fun l => Yd 119 66243801451069441 32 (catLU (lch0 :: lchs)) i l * Yd 119 66243801451069441 32 (catLU (lch0 :: lchs)) j l) 32) 342 :=
  posDef_link 342 32 119 66243801451069441 5635856085811200 11237073377321225739127185224325137855302329142547234990099992572791734773870229937418392618514546533131389414160973549186468458402548669617616373621679297072653717018972092577398043931836416000 1801439850948198400 325894728957502541754332755364143161236730247490934329404961436475733100565743338703348603125662557394704759934855788122555223286140569204588498196316376577558902158989326745600000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (11237073377321225739127185224325137855302329142547234990099992572791734773870229937418392618514546533131389414160973549186468458402548669617616373621679297072653717018972092577398043931836416000 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (325894728957502541754332755364143161236730247490934329404961436475733100565743338703348603125662557394704759934855788122555223286140569204588498196316376577558902158989326745600000 : Int) * sumTo (fun l => Y i l * Y j l) 32) 342 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.p_mm_x
