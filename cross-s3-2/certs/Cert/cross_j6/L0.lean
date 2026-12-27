import PDCert.Link

set_option maxRecDepth 100000

namespace Cert.cross_j6

local macro "p!" k:num : term => `(Int.ofNat (nat_lit $k))
local macro "n!" k:num : term => `(Int.negSucc (nat_lit $k))

noncomputable def LB0 : List (List Int) :=
[[p! 201629],
 [p! 0, p! 201629]]

noncomputable def LC0 : List (List Int) :=
[[p! 0],
 [p! 2378, p! 0]]

noncomputable def LU0 : List Nat :=
[(nat_lit 0x305),
 (nat_lit 0x206)]

end Cert.cross_j6
