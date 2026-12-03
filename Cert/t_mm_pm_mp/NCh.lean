import Cert.t_mm_pm_mp.NS0
import Cert.t_mm_pm_mp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 98, nsg1)]

end Cert.t_mm_pm_mp
