import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_4 : PDCert.NullK.t1OK nBz nCz 635 83 nsg4 = true := by decide +kernel

#print axioms t1_4

end Cert.p_pm_pm
