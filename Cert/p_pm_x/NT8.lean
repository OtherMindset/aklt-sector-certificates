import Cert.p_pm_x.NData
import Cert.p_pm_x.NS8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_8 : PDCert.NullK.t1OK nBz nCz 774 55 nsg8 = true := by decide +kernel

#print axioms t1_8

end Cert.p_pm_x
