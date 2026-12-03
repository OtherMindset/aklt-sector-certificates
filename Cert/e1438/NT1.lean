import Cert.e1438.NData
import Cert.e1438.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 298 131 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.e1438
