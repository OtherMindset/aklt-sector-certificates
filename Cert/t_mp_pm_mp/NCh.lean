import Cert.t_mp_pm_mp.NS0
import Cert.t_mp_pm_mp.NS1
import Cert.t_mp_pm_mp.NS2
import Cert.t_mp_pm_mp.NS3
import Cert.t_mp_pm_mp.NS4
import Cert.t_mp_pm_mp.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pm_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 143, nsg1), (488, 110, nsg2), (598, 93, nsg3), (691, 81, nsg4), (772, 52, nsg5)]

end Cert.t_mp_pm_mp
