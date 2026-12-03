import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NS20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t1_20 : PDCert.NullK.t1OK nBz nCz 1388 35 nsg20 = true := by decide +kernel

#print axioms t1_20

end Cert.t_mm_pm_pp
