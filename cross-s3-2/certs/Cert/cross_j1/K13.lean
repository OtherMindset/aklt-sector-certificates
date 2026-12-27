import Cert.cross_j1.D13
import Cert.cross_j1.L13
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk13 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 468 M13 LB13 LC13 LU13 LVseg13 LV = true := by decide +kernel

#print axioms lchunk13

end Cert.cross_j1
