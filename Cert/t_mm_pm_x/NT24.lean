import Cert.t_mm_pm_x.NData
import Cert.t_mm_pm_x.NS24

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_x

theorem t1_24 : PDCert.NullK.t1OK nBz nCz 1420 18 nsg24 = true := by decide +kernel

#print axioms t1_24

end Cert.t_mm_pm_x
