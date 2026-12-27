import Cert.cross_j3.D0
import Cert.cross_j3.L0
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk0 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.cross_j3
