import Cert.cross_j1.D2
import Cert.cross_j1.L2
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk2 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 80 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.cross_j1
