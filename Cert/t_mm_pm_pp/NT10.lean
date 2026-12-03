import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_10 : PDCert.NullK.t1OK nBz nCz 986 59 nsg10 = true := by decide +kernel

#print axioms t1_10

end Cert.t_mm_pm_pp
