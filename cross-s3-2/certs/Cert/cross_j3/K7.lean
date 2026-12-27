import Cert.cross_j3.D7
import Cert.cross_j3.L7
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk7 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 280 M7 LB7 LC7 LU7 LVseg7 LV = true := by decide +kernel

#print axioms lchunk7

end Cert.cross_j3
