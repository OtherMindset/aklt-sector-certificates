import Cert.b462s.All
import Cert.b462s.K0
import Cert.b462s.K1
import Cert.b462s.K2
import Cert.b462s.K3
import Cert.b462s.K4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.b462s
open PDCert PDCert.SoundS PDCert.Link

/-! Block test ppm (parity types p,p,m, q = 2/3): n = 462, k = 20. Data: `Bz` = the Gram matrix `G`, `Cz` = `C` (lower
triangles), `Y = G V` (n × k, packed in `LU`), `V` an exact basis of the null space of `C - G`; `rho = 1`.
`tq = t2d * qn`, `tc = t2d * qd`, `kap = qd * t2n`, `t2d = 1073741824`, `t2n = 1`, `g = 1`. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
  ⟨223, M1, LB1, LC1, LU1, LVseg1⟩,
  ⟨315, M2, LB2, LC2, LU2, LVseg2⟩,
  ⟨386, M3, LB3, LC3, LU3, LVseg3⟩,
  ⟨446, M4, LB4, LC4, LU4, LVseg4⟩]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 1 && Nat.blt 462 25870124001 && Nat.blt (Nat.mul (20 + 2) (Nat.mul 4 (Nat.mul 25870124001 25870124001))) (Nat.shiftLeft 1 76)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 462 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (2147483648 : Int) * symOf Bz i j - (3221225472 : Int) * symOf Cz i j
    + (3 : Int) * sumTo (fun l => Yd 76 25870124001 20 (catLU (lch0 :: lchs)) i l * Yd 76 25870124001 20 (catLU (lch0 :: lchs)) j l) 20) 462 :=
  posDef_link 462 20 76 25870124001 1 2147483648 3221225472 3 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **The block's rank-lift test**, in integer form: some integer `n × k` matrix `Y` makes
`tq G - tc C + kap Y Yᵀ` positive definite (`tq = t2d qn`, `tc = t2d qd`); dividing by `qd t2d` gives
`q G - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem block_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (2147483648 : Int) * symOf Bz i j - (3221225472 : Int) * symOf Cz i j
    + (3 : Int) * sumTo (fun l => Y i l * Y j l) 20) 462 :=
  ⟨_, sector_posDef⟩

#print axioms block_statement

end Cert.b462s
