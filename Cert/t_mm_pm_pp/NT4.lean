import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 632 68 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.t_mm_pm_pp
