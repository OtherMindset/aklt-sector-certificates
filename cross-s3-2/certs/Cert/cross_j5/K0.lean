import Cert.cross_j5.D0
import Cert.cross_j5.L0
import Cert.cross_j5.LV

set_option maxRecDepth 100000

namespace Cert.cross_j5

theorem lchunk0 : PDCert.Link.lchunkOK 0 13 24 1 1 5 5 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.cross_j5
