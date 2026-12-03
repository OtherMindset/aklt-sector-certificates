import Cert.e1438.NData
import Cert.e1438.NS18

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_18 : PDCert.NullK.t1OK nBz nCz 1320 44 nsg18 = true := by decide +kernel

#print axioms t1_18

end Cert.e1438
