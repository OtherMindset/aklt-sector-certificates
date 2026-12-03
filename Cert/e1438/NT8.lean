import Cert.e1438.NData
import Cert.e1438.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_8 : PDCert.NullK.t1OK nBz nCz 846 58 nsg8 = true := by decide +kernel

#print axioms t1_8

end Cert.e1438
