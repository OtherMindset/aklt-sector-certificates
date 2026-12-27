import Cert.cross_j1.NData
import Cert.cross_j1.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j1

theorem t1_2 : PDCert.NullK.t1OK nBz nCz 488 106 nsg2 = true := by decide +kernel

#print axioms t1_2

end Cert.cross_j1
