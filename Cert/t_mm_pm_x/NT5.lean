import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 669 54 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.t_mm_pm_x
