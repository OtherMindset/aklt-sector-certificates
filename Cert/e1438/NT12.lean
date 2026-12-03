import Cert.e1438.NData
import Cert.e1438.NS12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_12 : PDCert.NullK.t1OK nBz nCz 1053 45 nsg12 = true := by decide +kernel

#print axioms t1_12

end Cert.e1438
