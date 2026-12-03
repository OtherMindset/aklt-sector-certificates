import Cert.p_pm_x.NData
import Cert.p_pm_x.NS18

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_18 : PDCert.NullK.t1OK nBz nCz 1225 33 nsg18 = true := by decide +kernel

#print axioms t1_18

end Cert.p_pm_x
