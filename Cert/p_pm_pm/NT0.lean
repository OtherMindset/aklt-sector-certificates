import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_0 : PDCert.NullK.t1OK nBz nCz 0 323 nsg0 = true := by decide +kernel

#print axioms t1_0

end Cert.p_pm_pm
