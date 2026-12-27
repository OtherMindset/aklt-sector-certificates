import Cert.cross_j1.D8
import Cert.cross_j1.L8
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk8 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 319 M8 LB8 LC8 LU8 LVseg8 LV = true := by decide +kernel

#print axioms lchunk8

end Cert.cross_j1
