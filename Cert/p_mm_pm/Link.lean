import Cert.p_mm_pm.All
import Cert.p_mm_pm.K0
import Cert.p_mm_pm.K1
import Cert.p_mm_pm.K2
import Cert.p_mm_pm.K3
import Cert.p_mm_pm.K4
import Cert.p_mm_pm.K5
import Cert.p_mm_pm.K6
import Cert.p_mm_pm.K7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_pm
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mm,pm: n = 292, k = 25. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 1125899906842624`, `t2n = 1`, `g = 22543424343244800`,
`rho` (453 bits) = 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨40, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨80, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨120, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨160, M4, LB4, LC4, LU4, LVseg4⟩,
  ⟨200, M5, LB5, LC5, LU5, LVseg5⟩,
  ⟨240, M6, LB6, LC6, LU6, LVseg6⟩,
  ⟨280, M7, LB7, LC7, LU7, LVseg7⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 25 118 53436479056773121 22543424343244800 688418321132800471158029728741321976934499727989275642414217326523304014066016591766833699285375317502723019928027152688473353565345924126120333017088000 1801439850948198400 19965332132452050564736490373495748900331370016202604834841299035057620204667503970989329476046507001451567937610006177771104152267980800000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 25 118 53436479056773121 22543424343244800 688418321132800471158029728741321976934499727989275642414217326523304014066016591766833699285375317502723019928027152688473353565345924126120333017088000 1801439850948198400 19965332132452050564736490373495748900331370016202604834841299035057620204667503970989329476046507001451567937610006177771104152267980800000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 22543424343244800 && Nat.blt 292 53436479056773121 && Nat.blt (Nat.mul (25 + 2) (Nat.mul 4 (Nat.mul 53436479056773121 53436479056773121))) (Nat.shiftLeft 1 118)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 292 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (688418321132800471158029728741321976934499727989275642414217326523304014066016591766833699285375317502723019928027152688473353565345924126120333017088000 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (19965332132452050564736490373495748900331370016202604834841299035057620204667503970989329476046507001451567937610006177771104152267980800000 : Int) * sumTo (fun l => Yd 118 53436479056773121 25 (catLU (lch0 :: lchs)) i l * Yd 118 53436479056773121 25 (catLU (lch0 :: lchs)) j l) 25) 292 :=
  posDef_link 292 25 118 53436479056773121 22543424343244800 688418321132800471158029728741321976934499727989275642414217326523304014066016591766833699285375317502723019928027152688473353565345924126120333017088000 1801439850948198400 19965332132452050564736490373495748900331370016202604834841299035057620204667503970989329476046507001451567937610006177771104152267980800000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (688418321132800471158029728741321976934499727989275642414217326523304014066016591766833699285375317502723019928027152688473353565345924126120333017088000 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (19965332132452050564736490373495748900331370016202604834841299035057620204667503970989329476046507001451567937610006177771104152267980800000 : Int) * sumTo (fun l => Y i l * Y j l) 25) 292 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.p_mm_pm
