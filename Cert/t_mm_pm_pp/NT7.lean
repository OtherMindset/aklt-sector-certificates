import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_7 : PDCert.NullK.t1OK nBz nCz 816 56 nsg7 = true := by decide +kernel

#print axioms t1_7

end Cert.t_mm_pm_pp
