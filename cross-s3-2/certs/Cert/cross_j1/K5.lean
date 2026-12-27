import Cert.cross_j1.D5
import Cert.cross_j1.L5
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk5 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 200 M5 LB5 LC5 LU5 LVseg5 LV = true := by decide +kernel

#print axioms lchunk5

end Cert.cross_j1
