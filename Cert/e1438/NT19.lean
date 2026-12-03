import Cert.e1438.NData
import Cert.e1438.NS19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_19 : PDCert.NullK.t1OK nBz nCz 1364 43 nsg19 = true := by decide +kernel

#print axioms t1_19

end Cert.e1438
