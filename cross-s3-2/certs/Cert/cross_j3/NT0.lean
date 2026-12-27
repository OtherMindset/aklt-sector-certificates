import Cert.cross_j3.NData
import Cert.cross_j3.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j3

theorem t1_0 : PDCert.NullK.t1OK nBz nCz 0 308 nsg0 = true := by decide +kernel

#print axioms t1_0

end Cert.cross_j3
