import Cert.t_mp_x_mp.NData
import Cert.t_mp_x_mp.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_x_mp

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 691 81 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.t_mp_x_mp
