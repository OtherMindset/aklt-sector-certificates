import PDCert.Kron
/-! Recursor-based versions of the hot loops (kernel-only; `noncomputable`). -/
namespace PDCert.KronR
open PDCert.Kron

noncomputable def kRow (c K0 B sh Ui ti : Nat) (Mi : List Int) : List (Nat × Nat) → List Int :=
  List.rec (motive := fun _ => List (Nat × Nat) → List Int) (fun _ => [])
    (fun m _ ih cs => List.rec (motive := fun _ => List Int) []
      (fun p cs' _ => entry c K0 B sh Ui ti m p.1 p.2 :: ih cs') cs) Mi

noncomputable def kRows (c K0 B sh : Nat) (cols : List (Nat × Nat)) (M : List (List Int)) :
    List (Nat × Nat) → List (List Int) :=
  List.rec (motive := fun _ => List (Nat × Nat) → List (List Int)) (fun _ => [])
    (fun Mi _ ih rs => List.rec (motive := fun _ => List (List Int)) []
      (fun p rs' _ => kRow c K0 B sh p.1 p.2 Mi cols :: ih rs') rs) M

end PDCert.KronR
