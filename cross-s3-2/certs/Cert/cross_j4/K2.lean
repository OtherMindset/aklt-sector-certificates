import Cert.cross_j4.D2
import Cert.cross_j4.L2
import Cert.cross_j4.LV

set_option maxRecDepth 100000

namespace Cert.cross_j4

theorem lchunk2 : PDCert.Link.lchunkOK 1 83 836929801422 1 281474976710656 1407374883553280 5 80 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.cross_j4
