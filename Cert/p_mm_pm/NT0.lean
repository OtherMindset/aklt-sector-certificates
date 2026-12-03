import Cert.p_mm_pm.NData
import Cert.p_mm_pm.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_mm_pm

theorem t1_0 : PDCert.NullK.t1OK nBz nCz 0 292 nsg0 = true := by decide +kernel

#print axioms t1_0

end Cert.p_mm_pm
