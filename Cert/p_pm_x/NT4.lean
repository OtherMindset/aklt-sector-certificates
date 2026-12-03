import Cert.p_pm_x.NData
import Cert.p_pm_x.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 554 61 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.p_pm_x
