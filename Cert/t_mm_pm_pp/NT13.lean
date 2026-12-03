import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_13 : PDCert.NullK.t1OK nBz nCz 1136 39 nsg13 = true := by decide +kernel

#print axioms t1_13

end Cert.t_mm_pm_pp
