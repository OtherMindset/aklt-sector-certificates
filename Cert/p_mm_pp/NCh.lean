import Cert.p_mm_pp.NS0
import Cert.p_mm_pp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_pp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 279, nsg0), (279, 53, nsg1)]

end Cert.p_mm_pp
