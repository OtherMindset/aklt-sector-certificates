import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_13 : PDCert.NullK.t1OK nBz nCz 1206 48 nsg13 = true := by decide +kernel

#print axioms t1_13

end Cert.p_pm_pm
