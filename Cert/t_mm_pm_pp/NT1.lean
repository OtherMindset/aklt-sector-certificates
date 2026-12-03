import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 301 133 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.t_mm_pm_pp
