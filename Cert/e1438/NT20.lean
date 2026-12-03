import Cert.e1438.NData
import Cert.e1438.NS20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_20 : PDCert.NullK.t1OK nBz nCz 1407 31 nsg20 = true := by decide +kernel

#print axioms t1_20

end Cert.e1438
