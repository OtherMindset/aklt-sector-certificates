import Cert.cross_j4.NData
import Cert.cross_j4.NV
import Cert.cross_j4.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j4

theorem t2_0 : PDCert.NullKZ.t2OKZ 1 0 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_0

end Cert.cross_j4
