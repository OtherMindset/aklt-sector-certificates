import Cert.cross_j0.NData
import Cert.cross_j0.NV
import Cert.cross_j0.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j0

theorem t2_8 : PDCert.NullKZ.t2OKZ 1 8 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_9 : PDCert.NullKZ.t2OKZ 1 9 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_10 : PDCert.NullKZ.t2OKZ 1 10 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_11 : PDCert.NullKZ.t2OKZ 1 11 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_12 : PDCert.NullKZ.t2OKZ 1 12 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_13 : PDCert.NullKZ.t2OKZ 1 13 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_13

end Cert.cross_j0
