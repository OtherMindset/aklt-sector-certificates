import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS21

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_21 : PDCert.NullK.t1OK nBz nCz 1423 15 nsg21 = true := by decide +kernel

#print axioms t1_21

end Cert.t_mm_pm_pp
