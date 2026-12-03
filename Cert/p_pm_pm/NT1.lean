import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_1 : PDCert.NullK.t1OK nBz nCz 323 132 nsg1 = true := by decide +kernel

#print axioms t1_1

end Cert.p_pm_pm
