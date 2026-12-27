import Cert.cross_j0.D5
import Cert.cross_j0.L5
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk5 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 200 M5 LB5 LC5 LU5 LVseg5 LV = true := by decide +kernel

#print axioms lchunk5

end Cert.cross_j0
