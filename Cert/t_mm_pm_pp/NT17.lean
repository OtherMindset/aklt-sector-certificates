import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS17

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_17 : PDCert.NullK.t1OK nBz nCz 1281 35 nsg17 = true := by decide +kernel

#print axioms t1_17

end Cert.t_mm_pm_pp
