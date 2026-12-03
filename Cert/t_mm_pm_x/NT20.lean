import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_20 : PDCert.NullK.t1OK nBz nCz 1301 30 nsg20 = true := by decide +kernel

#print axioms t1_20

end Cert.t_mm_pm_x
