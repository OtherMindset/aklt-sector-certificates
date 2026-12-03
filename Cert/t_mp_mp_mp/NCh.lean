import Cert.t_mp_mp_mp.NS0
import Cert.t_mp_mp_mp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_mp_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 13, nsg1)]

end Cert.t_mp_mp_mp
