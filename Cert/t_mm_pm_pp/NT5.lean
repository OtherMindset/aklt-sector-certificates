import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 700 58 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.t_mm_pm_pp
