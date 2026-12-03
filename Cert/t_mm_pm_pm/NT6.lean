import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_6 : PDCert.NullK.t1OK nBz nCz 810 70 nsg6 = true := by decide +kernel

#print axioms t1_6

end Cert.t_mm_pm_pm
