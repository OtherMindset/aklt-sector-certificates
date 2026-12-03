import Cert.t_mp_pp_mp.NData
import Cert.t_mp_pp_mp.NS7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pp_mp

theorem t1_7 : PDCert.NullK.t1OK nBz nCz 914 63 nsg7 = true := by decide +kernel

#print axioms t1_7

end Cert.t_mp_pp_mp
