import Cert.cross_j1.D10
import Cert.cross_j1.L10
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk10 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 386 M10 LB10 LC10 LU10 LVseg10 LV = true := by decide +kernel

#print axioms lchunk10

end Cert.cross_j1
