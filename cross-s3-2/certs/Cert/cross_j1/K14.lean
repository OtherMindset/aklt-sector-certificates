import Cert.cross_j1.D14
import Cert.cross_j1.L14
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk14 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 492 M14 LB14 LC14 LU14 LVseg14 LV = true := by decide +kernel

#print axioms lchunk14

end Cert.cross_j1
