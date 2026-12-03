import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS21

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_21 : PDCert.NullK.t1OK nBz nCz 1331 29 nsg21 = true := by decide +kernel

#print axioms t1_21

end Cert.t_mm_pm_x
