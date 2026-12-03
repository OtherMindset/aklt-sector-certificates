import Cert.p_pm_x.NData
import Cert.p_pm_x.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_2 : PDCert.NullK.t1OK nBz nCz 400 85 nsg2 = true := by decide +kernel

#print axioms t1_2

end Cert.p_pm_x
