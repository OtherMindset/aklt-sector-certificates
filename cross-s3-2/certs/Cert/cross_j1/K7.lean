import Cert.cross_j1.D7
import Cert.cross_j1.L7
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk7 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 280 M7 LB7 LC7 LU7 LVseg7 LV = true := by decide +kernel

#print axioms lchunk7

end Cert.cross_j1
