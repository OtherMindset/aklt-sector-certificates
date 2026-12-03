import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_10 : PDCert.NullK.t1OK nBz nCz 1051 52 nsg10 = true := by decide +kernel

#print axioms t1_10

end Cert.p_pm_pm
