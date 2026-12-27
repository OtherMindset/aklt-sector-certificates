import Cert.cross_j1.NData
import Cert.cross_j1.NV
import Cert.cross_j1.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j1

theorem t2_0 : PDCert.NullKZ.t2OKZ 1 0 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_1 : PDCert.NullKZ.t2OKZ 1 1 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_2 : PDCert.NullKZ.t2OKZ 1 2 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_3 : PDCert.NullKZ.t2OKZ 1 3 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_4 : PDCert.NullKZ.t2OKZ 1 4 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_5 : PDCert.NullKZ.t2OKZ 1 5 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_6 : PDCert.NullKZ.t2OKZ 1 6 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_7 : PDCert.NullKZ.t2OKZ 1 7 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_7

end Cert.cross_j1
