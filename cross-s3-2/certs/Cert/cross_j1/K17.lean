import Cert.cross_j1.D17
import Cert.cross_j1.L17
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk17 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 558 M17 LB17 LC17 LU17 LVseg17 LV = true := by decide +kernel

#print axioms lchunk17

end Cert.cross_j1
