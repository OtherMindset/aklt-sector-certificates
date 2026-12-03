import Cert.p_mp_mp.All
import Cert.p_mp_mp.K0
import Cert.p_mp_mp.K1
import Cert.p_mp_mp.K2
import Cert.p_mp_mp.K3
import Cert.p_mp_mp.K4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mp_mp
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mp,mp: n = 194, k = 20. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 1125899906842624`, `t2n = 1`, `g = 116662220976291840`,
`rho` (234 bits) = 13920712988460302645597622760491889783456638997360874198417515757306880. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨40, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨80, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨120, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨160, M4, LB4, LC4, LU4, LVseg4⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 20 119 71412803345055745 116662220976291840 767993143387627674035316152978961194592752508615895564842827464423162094329273390202880 1801439850948198400 22273140781536484232956196416787023653530622395777398717468025211691008000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 20 119 71412803345055745 116662220976291840 767993143387627674035316152978961194592752508615895564842827464423162094329273390202880 1801439850948198400 22273140781536484232956196416787023653530622395777398717468025211691008000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 116662220976291840 && Nat.blt 194 71412803345055745 && Nat.blt (Nat.mul (20 + 2) (Nat.mul 4 (Nat.mul 71412803345055745 71412803345055745))) (Nat.shiftLeft 1 119)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 194 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (767993143387627674035316152978961194592752508615895564842827464423162094329273390202880 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (22273140781536484232956196416787023653530622395777398717468025211691008000 : Int) * sumTo (fun l => Yd 119 71412803345055745 20 (catLU (lch0 :: lchs)) i l * Yd 119 71412803345055745 20 (catLU (lch0 :: lchs)) j l) 20) 194 :=
  posDef_link 194 20 119 71412803345055745 116662220976291840 767993143387627674035316152978961194592752508615895564842827464423162094329273390202880 1801439850948198400 22273140781536484232956196416787023653530622395777398717468025211691008000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (767993143387627674035316152978961194592752508615895564842827464423162094329273390202880 : Int) * symOf Bz i j - (1801439850948198400 : Int) * symOf Cz i j
    + (22273140781536484232956196416787023653530622395777398717468025211691008000 : Int) * sumTo (fun l => Y i l * Y j l) 20) 194 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.p_mp_mp
