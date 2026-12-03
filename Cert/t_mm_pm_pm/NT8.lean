import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_8 : PDCert.NullK.t1OK nBz nCz 945 55 nsg8 = true := by decide +kernel

#print axioms t1_8

end Cert.t_mm_pm_pm
