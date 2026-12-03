import Cert.t_mp_mp_mp.NData
import Cert.t_mp_mp_mp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_mp_mp

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 345 13 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.t_mp_mp_mp
