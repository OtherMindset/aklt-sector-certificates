import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS18

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_18 : PDCert.NullK.t1OK nBz nCz 1316 34 nsg18 = true := by decide +kernel

#print axioms t1_18

end Cert.t_mm_pm_pp
