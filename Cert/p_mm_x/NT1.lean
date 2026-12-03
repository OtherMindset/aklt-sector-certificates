import Cert.p_mm_x.NData
import Cert.p_mm_x.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_x

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 263 79 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.p_mm_x
