import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_14 : PDCert.NullK.t1OK nBz nCz 1254 4 nsg14 = true := by decide +kernel

#print axioms t1_14

end Cert.p_pm_pm
