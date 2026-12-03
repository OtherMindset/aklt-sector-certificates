import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS9

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_9 : PDCert.NullK.t1OK nBz nCz 1000 52 nsg9 = true := by decide +kernel

#print axioms t1_9

end Cert.t_mm_pm_pm
