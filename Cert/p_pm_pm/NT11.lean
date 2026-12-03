import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_11 : PDCert.NullK.t1OK nBz nCz 1103 53 nsg11 = true := by decide +kernel

#print axioms t1_11

end Cert.p_pm_pm
