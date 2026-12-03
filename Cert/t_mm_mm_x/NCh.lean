import Cert.t_mm_mm_x.NS0
import Cert.t_mm_mm_x.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_x

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 258, nsg0), (258, 84, nsg1)]

end Cert.t_mm_mm_x
