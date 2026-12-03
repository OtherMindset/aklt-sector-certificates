import Cert.e1438.NData
import Cert.e1438.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 659 63 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.e1438
