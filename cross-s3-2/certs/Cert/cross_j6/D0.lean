import PDCert.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j6

local macro "p!" k:num : term => `(Int.ofNat (nat_lit $k))
local macro "n!" k:num : term => `(Int.negSucc (nat_lit $k))

noncomputable def M0 : List (List Int) :=
[[p! 201629],
 [n! 11889, p! 201629]]

noncomputable def U0 : List Nat :=
[(nat_lit 0x11),
 (nat_lit 0x11)]

end Cert.cross_j6
