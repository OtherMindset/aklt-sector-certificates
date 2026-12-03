import Cert.t_mm_x_mp.NS0
import Cert.t_mm_x_mp.NS1
import Cert.t_mm_x_mp.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_x_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 143, nsg1), (488, 64, nsg2)]

end Cert.t_mm_x_mp
