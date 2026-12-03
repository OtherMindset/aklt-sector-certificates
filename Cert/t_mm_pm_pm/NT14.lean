import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_14 : PDCert.NullK.t1OK nBz nCz 1239 19 nsg14 = true := by decide +kernel

#print axioms t1_14

end Cert.t_mm_pm_pm
