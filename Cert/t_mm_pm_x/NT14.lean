import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_14 : PDCert.NullK.t1OK nBz nCz 1113 35 nsg14 = true := by decide +kernel

#print axioms t1_14

end Cert.t_mm_pm_x
