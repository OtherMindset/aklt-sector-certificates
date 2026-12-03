import Cert.p_pm_x.NData
import Cert.p_pm_x.NS17

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_17 : PDCert.NullK.t1OK nBz nCz 1187 38 nsg17 = true := by decide +kernel

#print axioms t1_17

end Cert.p_pm_x
