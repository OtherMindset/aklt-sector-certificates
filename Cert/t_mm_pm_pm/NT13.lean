import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_13 : PDCert.NullK.t1OK nBz nCz 1191 48 nsg13 = true := by decide +kernel

#print axioms t1_13

end Cert.t_mm_pm_pm
