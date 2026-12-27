import Cert.cross_j2.NData
import Cert.cross_j2.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j2

theorem t1_2 : PDCert.NullK.t1OK nBz nCz 488 62 nsg2 = true := by decide +kernel

#print axioms t1_2

end Cert.cross_j2
