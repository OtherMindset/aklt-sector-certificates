import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_15 : PDCert.NullK.t1OK nBz nCz 1212 35 nsg15 = true := by decide +kernel

#print axioms t1_15

end Cert.t_mm_pm_pp
