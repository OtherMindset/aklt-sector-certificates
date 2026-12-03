import Cert.t_mp_x_mp.NS0
import Cert.t_mp_x_mp.NS1
import Cert.t_mp_x_mp.NS2
import Cert.t_mp_x_mp.NS3
import Cert.t_mp_x_mp.NS4
import Cert.t_mp_x_mp.NS5
import Cert.t_mp_x_mp.NS6
import Cert.t_mp_x_mp.NS7
import Cert.t_mp_x_mp.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_x_mp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 345, nsg0), (345, 143, nsg1), (488, 110, nsg2), (598, 93, nsg3), (691, 81, nsg4), (772, 74, nsg5), (846, 68, nsg6), (914, 63, nsg7), (977, 41, nsg8)]

end Cert.t_mp_x_mp
