import Cert.e1438.NData
import Cert.e1438.NS6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e1438

theorem t1_6 : PDCert.NullK.t1OK nBz nCz 722 59 nsg6 = true := by decide +kernel

#print axioms t1_6

end Cert.e1438
