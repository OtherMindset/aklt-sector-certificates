import Cert.cross_j1.D11
import Cert.cross_j1.L11
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk11 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 415 M11 LB11 LC11 LU11 LVseg11 LV = true := by decide +kernel

#print axioms lchunk11

end Cert.cross_j1
