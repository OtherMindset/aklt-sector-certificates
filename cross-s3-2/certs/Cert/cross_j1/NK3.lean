import Cert.cross_j1.NData
import Cert.cross_j1.NV
import Cert.cross_j1.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j1

theorem t2_24 : PDCert.NullKZ.t2OKZ 1 24 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_25 : PDCert.NullKZ.t2OKZ 1 25 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_26 : PDCert.NullKZ.t2OKZ 1 26 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_27 : PDCert.NullKZ.t2OKZ 1 27 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_27

end Cert.cross_j1
