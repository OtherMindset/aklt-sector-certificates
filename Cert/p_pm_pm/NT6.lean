import Cert.p_pm_pm.NData
import Cert.p_pm_pm.NS6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

theorem t1_6 : PDCert.NullK.t1OK nBz nCz 797 69 nsg6 = true := by decide +kernel

#print axioms t1_6

end Cert.p_pm_pm
