import Cert.e1438.NData
import Cert.e1438.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_14 : PDCert.NullK.t1OK nBz nCz 1151 50 nsg14 = true := by decide +kernel

#print axioms t1_14

end Cert.e1438
