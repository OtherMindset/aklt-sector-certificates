import Cert.cross_j0.D4
import Cert.cross_j0.L4
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk4 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 160 M4 LB4 LC4 LU4 LVseg4 LV = true := by decide +kernel

#print axioms lchunk4

end Cert.cross_j0
