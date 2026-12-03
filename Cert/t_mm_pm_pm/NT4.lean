import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 663 75 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.t_mm_pm_pm
