import Cert.t_mp_pm_mp.NData
import Cert.t_mp_pm_mp.NS2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pm_mp

theorem t1_2 : PDCert.NullK.t1OK nBz nCz 488 110 nsg2 = true := by decide +kernel

#print axioms t1_2

end Cert.t_mp_pm_mp
