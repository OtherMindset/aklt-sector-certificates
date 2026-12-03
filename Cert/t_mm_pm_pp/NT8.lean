import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_8 : PDCert.NullK.t1OK nBz nCz 872 52 nsg8 = true := by decide +kernel

#print axioms t1_8

end Cert.t_mm_pm_pp
