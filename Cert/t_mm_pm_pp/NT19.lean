import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_19 : PDCert.NullK.t1OK nBz nCz 1350 38 nsg19 = true := by decide +kernel

#print axioms t1_19

end Cert.t_mm_pm_pp
