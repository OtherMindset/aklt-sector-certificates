import Cert.p_pm_x.NData
import Cert.p_pm_x.NS15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_15 : PDCert.NullK.t1OK nBz nCz 1094 42 nsg15 = true := by decide +kernel

#print axioms t1_15

end Cert.p_pm_x
