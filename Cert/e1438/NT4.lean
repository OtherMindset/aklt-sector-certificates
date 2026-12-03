import Cert.e1438.NData
import Cert.e1438.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 593 66 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.e1438
