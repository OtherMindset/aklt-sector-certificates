import Cert.p_pm_x.NData
import Cert.p_pm_x.NS19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_19 : PDCert.NullK.t1OK nBz nCz 1258 32 nsg19 = true := by decide +kernel

#print axioms t1_19

end Cert.p_pm_x
