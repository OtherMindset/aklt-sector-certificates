import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 738 72 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.t_mm_pm_pm
