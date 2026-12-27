import Cert.cross_j1.D1
import Cert.cross_j1.L1
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk1 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.cross_j1
