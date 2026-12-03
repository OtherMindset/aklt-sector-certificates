import Cert.p_pm_x.NData
import Cert.p_pm_x.NS16

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

theorem t1_16 : PDCert.NullK.t1OK nBz nCz 1136 51 nsg16 = true := by decide +kernel

#print axioms t1_16

end Cert.p_pm_x
