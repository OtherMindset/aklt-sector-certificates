import Cert.cross_j1.D9
import Cert.cross_j1.L9
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk9 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 354 M9 LB9 LC9 LU9 LVseg9 LV = true := by decide +kernel

#print axioms lchunk9

end Cert.cross_j1
