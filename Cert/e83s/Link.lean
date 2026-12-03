import Cert.e83s.All
import Cert.e83s.K0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e83s
open PDCert PDCert.SoundS PDCert.Link

/-! Sector pair mm,mm: n = 83, k = 7. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).
`tq = t2d * qn * rho` (qn = 49), `tc = t2d * qd` (qd = 1600), `kap = qd * rho * t2n`, `t2d = 4503599627370496`, `t2n = 1`, `g = 146114787409920`,
`rho` (155 bits) = 24303806599945157935471805878615992517551191040. -/

noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩

noncomputable def lchs : List LChunk := [
]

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

theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK 7 116 38837039453831169 146114787409920 5363276103012683116806309616662185715085020238561687019622236160 7205759403792793600 38886090559912252696754889405785588028081905664000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=
  LListAll.mem (P := fun ch => lchunkOK 7 116 38837039453831169 146114787409920 5363276103012683116806309616662185715085020238561687019622236160 7205759403792793600 38886090559912252696754889405785588028081905664000 ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)
    ⟨lchunk0, trivial⟩

theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel

theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel

theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl

theorem lparams_ok : (Nat.blt 0 146114787409920 && Nat.blt 83 38837039453831169 && Nat.blt (Nat.mul (7 + 2) (Nat.mul 4 (Nat.mul 38837039453831169 38837039453831169))) (Nat.shiftLeft 1 116)) = true := by decide +kernel

theorem llen_ok : (catLM (lch0 :: lchs)).length = 83 := by rw [lM_eq]; exact len_ok

/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):
`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/
theorem sector_posDef : PosDefZ (fun i j => (5363276103012683116806309616662185715085020238561687019622236160 : Int) * symOf Bz i j - (7205759403792793600 : Int) * symOf Cz i j
    + (38886090559912252696754889405785588028081905664000 : Int) * sumTo (fun l => Yd 116 38837039453831169 7 (catLU (lch0 :: lchs)) i l * Yd 116 38837039453831169 7 (catLU (lch0 :: lchs)) j l) 7) 83 :=
  posDef_link 83 7 116 38837039453831169 146114787409920 5363276103012683116806309616662185715085020238561687019622236160 7205759403792793600 38886090559912252696754889405785588028081905664000 LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)

/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes
`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives
`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/
theorem sector_statement : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (5363276103012683116806309616662185715085020238561687019622236160 : Int) * symOf Bz i j - (7205759403792793600 : Int) * symOf Cz i j
    + (38886090559912252696754889405785588028081905664000 : Int) * sumTo (fun l => Y i l * Y j l) 7) 83 :=
  ⟨_, sector_posDef⟩

#print axioms sector_statement

end Cert.e83s
