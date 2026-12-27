import Cert.cross_j3.D1
import Cert.cross_j3.L1
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk1 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.cross_j3
