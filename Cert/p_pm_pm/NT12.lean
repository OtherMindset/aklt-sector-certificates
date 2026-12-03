import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_12 : PDCert.NullK.t1OK nBz nCz 1156 50 nsg12 = true := by decide +kernel

#print axioms t1_12

end Cert.p_pm_pm
