import Cert.e1438.NData
import Cert.e1438.NS15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_15 : PDCert.NullK.t1OK nBz nCz 1201 39 nsg15 = true := by decide +kernel

#print axioms t1_15

end Cert.e1438
