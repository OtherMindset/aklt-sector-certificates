import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS9

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_9 : PDCert.NullK.t1OK nBz nCz 924 62 nsg9 = true := by decide +kernel

#print axioms t1_9

end Cert.t_mm_pm_pp
