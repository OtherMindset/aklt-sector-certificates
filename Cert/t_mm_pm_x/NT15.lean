import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_15 : PDCert.NullK.t1OK nBz nCz 1148 33 nsg15 = true := by decide +kernel

#print axioms t1_15

end Cert.t_mm_pm_x
