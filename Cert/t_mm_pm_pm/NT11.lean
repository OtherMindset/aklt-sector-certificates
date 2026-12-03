import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_11 : PDCert.NullK.t1OK nBz nCz 1099 46 nsg11 = true := by decide +kernel

#print axioms t1_11

end Cert.t_mm_pm_pm
