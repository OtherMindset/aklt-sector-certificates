import Cert.t_mp_pm_mp.NData
import Cert.t_mp_pm_mp.NS5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pm_mp

theorem t1_5 : PDCert.NullK.t1OK nBz nCz 772 52 nsg5 = true := by decide +kernel

#print axioms t1_5

end Cert.t_mp_pm_mp
