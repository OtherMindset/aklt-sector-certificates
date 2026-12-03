import Cert.e1438.NData
import Cert.e1438.NS17

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_17 : PDCert.NullK.t1OK nBz nCz 1278 42 nsg17 = true := by decide +kernel

#print axioms t1_17

end Cert.e1438
