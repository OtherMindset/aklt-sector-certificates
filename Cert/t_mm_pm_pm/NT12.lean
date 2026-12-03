import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NS12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t1_12 : PDCert.NullK.t1OK nBz nCz 1145 46 nsg12 = true := by decide +kernel

#print axioms t1_12

end Cert.t_mm_pm_pm
