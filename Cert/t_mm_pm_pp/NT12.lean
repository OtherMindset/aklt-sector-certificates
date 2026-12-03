import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_12 : PDCert.NullK.t1OK nBz nCz 1095 41 nsg12 = true := by decide +kernel

#print axioms t1_12

end Cert.t_mm_pm_pp
