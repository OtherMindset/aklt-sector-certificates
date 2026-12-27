import Cert.cross_j3.D3
import Cert.cross_j3.L3
import Cert.cross_j3.LV

set_option maxRecDepth 100000

namespace Cert.cross_j3

theorem lchunk3 : PDCert.Link.lchunkOK 7 85 738659799092 1 70368744177664 351843720888320 5 120 M3 LB3 LC3 LU3 LVseg3 LV = true := by decide +kernel

#print axioms lchunk3

end Cert.cross_j3
