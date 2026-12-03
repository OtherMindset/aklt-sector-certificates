import Cert.p_pm_x.NData
import Cert.p_pm_x.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 615 56 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.p_pm_x
