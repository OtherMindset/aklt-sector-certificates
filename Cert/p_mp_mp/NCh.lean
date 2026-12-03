import Cert.p_mp_mp.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mp_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 194, nsg0)]

end Cert.p_mp_mp
