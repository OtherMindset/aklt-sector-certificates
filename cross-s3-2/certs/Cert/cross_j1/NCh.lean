import Cert.cross_j1.NS0
import Cert.cross_j1.NS1
import Cert.cross_j1.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j1

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 143, nsg1), (488, 106, nsg2)]

end Cert.cross_j1
