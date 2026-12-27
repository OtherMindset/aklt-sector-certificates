import Cert.cross_j0.D6
import Cert.cross_j0.L6
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk6 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 240 M6 LB6 LC6 LU6 LVseg6 LV = true := by decide +kernel

#print axioms lchunk6

end Cert.cross_j0
