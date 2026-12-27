import Cert.cross_j1.D12
import Cert.cross_j1.L12
import Cert.cross_j1.LV

set_option maxRecDepth 100000

namespace Cert.cross_j1

theorem lchunk12 : PDCert.Link.lchunkOK 28 86 722256855983 1 70368744177664 351843720888320 5 442 M12 LB12 LC12 LU12 LVseg12 LV = true := by decide +kernel

#print axioms lchunk12

end Cert.cross_j1
