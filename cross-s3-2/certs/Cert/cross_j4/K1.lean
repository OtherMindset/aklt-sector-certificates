import Cert.cross_j4.D1
import Cert.cross_j4.L1
import Cert.cross_j4.LV

set_option maxRecDepth 100000

namespace Cert.cross_j4

theorem lchunk1 : PDCert.Link.lchunkOK 1 83 836929801422 1 281474976710656 1407374883553280 5 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.cross_j4
