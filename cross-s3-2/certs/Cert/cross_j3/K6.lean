import Cert.cross_j3.D6
import Cert.cross_j3.L6
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk6 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 240 M6 LB6 LC6 LU6 LVseg6 LV = true := by decide +kernel

#print axioms lchunk6

end Cert.cross_j3
