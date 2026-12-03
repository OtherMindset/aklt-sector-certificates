import Cert.p_pp_mp.NS0
import Cert.p_pp_mp.NS1
import Cert.p_pp_mp.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pp_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 143, nsg1), (488, 87, nsg2)]

end Cert.p_pp_mp
