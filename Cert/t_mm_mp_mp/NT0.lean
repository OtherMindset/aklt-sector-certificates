import Cert.t_mm_mp_mp.NData
import Cert.t_mm_mp_mp.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mp_mp

theorem t1_0 : PDCert.NullK.t1OK nBz nCz 0 194 nsg0 = true := by decide +kernel

#print axioms t1_0

end Cert.t_mm_mp_mp
