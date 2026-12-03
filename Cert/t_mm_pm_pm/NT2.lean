import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_2 : PDCert.NullK.t1OK nBz nCz 478 103 nsg2 = true := by decide +kernel

#print axioms t1_2

end Cert.t_mm_pm_pm
