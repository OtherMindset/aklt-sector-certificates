import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS16

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_16 : PDCert.NullK.t1OK nBz nCz 1247 34 nsg16 = true := by decide +kernel

#print axioms t1_16

end Cert.t_mm_pm_pp
