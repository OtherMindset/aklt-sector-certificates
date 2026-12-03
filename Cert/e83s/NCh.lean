import Cert.e83s.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e83s

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 83, nsg0)]

end Cert.e83s
