import Cert.cross_j0.D2
import Cert.cross_j0.L2
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk2 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 80 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.cross_j0
