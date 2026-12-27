import Cert.cross_j1.D18
import Cert.cross_j1.L18
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk18 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 579 M18 LB18 LC18 LU18 LVseg18 LV = true := by decide +kernel

#print axioms lchunk18

end Cert.cross_j1
