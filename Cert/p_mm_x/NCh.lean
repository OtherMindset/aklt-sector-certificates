import Cert.p_mm_x.NS0
import Cert.p_mm_x.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_x

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 263, nsg0), (263, 79, nsg1)]

end Cert.p_mm_x
