import Cert.cross_j2.NData
import Cert.cross_j2.NV
import Cert.cross_j2.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j2

theorem t2_16 : PDCert.NullKZ.t2OKZ 1 16 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_17 : PDCert.NullKZ.t2OKZ 1 17 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_18 : PDCert.NullKZ.t2OKZ 1 18 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_19 : PDCert.NullKZ.t2OKZ 1 19 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_19

end Cert.cross_j2
