import Cert.t_mp_pp_mp.NData
import Cert.t_mp_pp_mp.NS9

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pp_mp

theorem t1_9 : PDCert.NullK.t1OK nBz nCz 1036 48 nsg9 = true := by decide +kernel

#print axioms t1_9

end Cert.t_mp_pp_mp
