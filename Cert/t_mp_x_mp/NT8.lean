import Cert.t_mp_x_mp.NData
import Cert.t_mp_x_mp.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_x_mp

theorem t1_8 : PDCert.NullK.t1OK nBz nCz 977 41 nsg8 = true := by decide +kernel

#print axioms t1_8

end Cert.t_mp_x_mp
