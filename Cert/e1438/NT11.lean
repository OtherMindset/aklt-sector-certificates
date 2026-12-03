import Cert.e1438.NData
import Cert.e1438.NS11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_11 : PDCert.NullK.t1OK nBz nCz 1005 48 nsg11 = true := by decide +kernel

#print axioms t1_11

end Cert.e1438
