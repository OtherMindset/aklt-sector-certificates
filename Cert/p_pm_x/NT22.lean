import Cert.p_pm_x.NData
import Cert.p_pm_x.NS22

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_22 : PDCert.NullK.t1OK nBz nCz 1366 43 nsg22 = true := by decide +kernel

#print axioms t1_22

end Cert.p_pm_x
