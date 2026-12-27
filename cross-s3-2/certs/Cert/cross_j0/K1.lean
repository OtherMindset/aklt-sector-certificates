import Cert.cross_j0.D1
import Cert.cross_j0.L1
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk1 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.cross_j0
