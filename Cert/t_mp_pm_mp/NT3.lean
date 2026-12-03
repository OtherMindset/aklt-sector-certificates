import Cert.t_mp_pm_mp.NData
import Cert.t_mp_pm_mp.NS3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pm_mp

theorem t1_3 : PDCert.NullK.t1OK nBz nCz 598 93 nsg3 = true := by decide +kernel

#print axioms t1_3

end Cert.t_mp_pm_mp
