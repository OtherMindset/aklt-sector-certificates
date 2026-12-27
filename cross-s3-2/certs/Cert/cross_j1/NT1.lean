import Cert.cross_j1.NData
import Cert.cross_j1.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j1

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 345 143 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.cross_j1
