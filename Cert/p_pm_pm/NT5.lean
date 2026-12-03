import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 718 79 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.p_pm_pm
