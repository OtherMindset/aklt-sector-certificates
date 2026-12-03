import Cert.t_mp_pp_mp.NData
import Cert.t_mp_pp_mp.NS6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mp_pp_mp

theorem t1_6 : PDCert.NullK.t1OK nBz nCz 846 68 nsg6 = true := by decide +kernel

#print axioms t1_6

end Cert.t_mp_pp_mp
