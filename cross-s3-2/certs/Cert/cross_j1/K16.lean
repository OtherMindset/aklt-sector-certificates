import Cert.cross_j1.D16
import Cert.cross_j1.L16
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk16 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 537 M16 LB16 LC16 LU16 LVseg16 LV = true := by decide +kernel

#print axioms lchunk16

end Cert.cross_j1
