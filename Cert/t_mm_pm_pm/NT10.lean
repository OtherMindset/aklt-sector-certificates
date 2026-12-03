import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_10 : PDCert.NullK.t1OK nBz nCz 1052 47 nsg10 = true := by decide +kernel

#print axioms t1_10

end Cert.t_mm_pm_pm
