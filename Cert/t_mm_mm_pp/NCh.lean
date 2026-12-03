import Cert.t_mm_mm_pp.NS0
import Cert.t_mm_mm_pp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_pp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 273, nsg0), (273, 59, nsg1)]

end Cert.t_mm_mm_pp
