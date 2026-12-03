import Cert.p_pm_x.NData
import Cert.p_pm_x.NS21

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_21 : PDCert.NullK.t1OK nBz nCz 1325 41 nsg21 = true := by decide +kernel

#print axioms t1_21

end Cert.p_pm_x
