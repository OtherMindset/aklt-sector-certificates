import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS23

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_23 : PDCert.NullK.t1OK nBz nCz 1392 28 nsg23 = true := by decide +kernel

#print axioms t1_23

end Cert.t_mm_pm_x
