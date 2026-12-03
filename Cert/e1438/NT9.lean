import Cert.e1438.NData
import Cert.e1438.NS9

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_9 : PDCert.NullK.t1OK nBz nCz 904 52 nsg9 = true := by decide +kernel

#print axioms t1_9

end Cert.e1438
