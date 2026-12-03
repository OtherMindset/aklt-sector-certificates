import Cert.e1438.NData
import Cert.e1438.NS13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_13 : PDCert.NullK.t1OK nBz nCz 1098 53 nsg13 = true := by decide +kernel

#print axioms t1_13

end Cert.e1438
