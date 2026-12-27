import Cert.cross_j4.D0
import Cert.cross_j4.L0
import Cert.cross_j4.LV

set_option maxRecDepth 100000

namespace Cert.cross_j4

theorem lchunk0 : PDCert.Link.lchunkOK 1 83 836929801422 1 281474976710656 1407374883553280 5 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.cross_j4
