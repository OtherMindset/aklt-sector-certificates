import Cert.cross_j3.D4
import Cert.cross_j3.L4
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk4 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 160 M4 LB4 LC4 LU4 LVseg4 LV = true := by decide +kernel

#print axioms lchunk4

end Cert.cross_j3
