import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_7 : PDCert.NullK.t1OK nBz nCz 866 65 nsg7 = true := by decide +kernel

#print axioms t1_7

end Cert.p_pm_pm
