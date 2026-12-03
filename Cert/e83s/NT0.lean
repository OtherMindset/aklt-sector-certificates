import Cert.e83s.NData
import Cert.e83s.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e83s

theorem t1_0 : PDCert.NullK.t1OK nBz nCz 0 83 nsg0 = true := by decide +kernel

#print axioms t1_0

end Cert.e83s
