import Cert.cross_j1.D15
import Cert.cross_j1.L15
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk15 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 515 M15 LB15 LC15 LU15 LVseg15 LV = true := by decide +kernel

#print axioms lchunk15

end Cert.cross_j1
