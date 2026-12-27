import Cert.cross_j0.D3
import Cert.cross_j0.L3
import Cert.cross_j0.LV

set_option maxRecDepth 100000

namespace Cert.cross_j0

theorem lchunk3 : PDCert.Link.lchunkOK 14 85 578735171797 1 17592186044416 87960930222080 5 120 M3 LB3 LC3 LU3 LVseg3 LV = true := by decide +kernel

#print axioms lchunk3

end Cert.cross_j0
