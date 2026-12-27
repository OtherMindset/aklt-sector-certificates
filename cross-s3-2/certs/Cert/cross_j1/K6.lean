import Cert.cross_j1.D6
import Cert.cross_j1.L6
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk6 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 240 M6 LB6 LC6 LU6 LVseg6 LV = true := by decide +kernel

#print axioms lchunk6

end Cert.cross_j1
