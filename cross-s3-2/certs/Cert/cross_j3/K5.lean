import Cert.cross_j3.D5
import Cert.cross_j3.L5
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk5 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 200 M5 LB5 LC5 LU5 LVseg5 LV = true := by decide +kernel

#print axioms lchunk5

end Cert.cross_j3
