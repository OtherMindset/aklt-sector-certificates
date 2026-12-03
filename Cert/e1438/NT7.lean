import Cert.e1438.NData
import Cert.e1438.NS7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_7 : PDCert.NullK.t1OK nBz nCz 781 65 nsg7 = true := by decide +kernel

#print axioms t1_7

end Cert.e1438
