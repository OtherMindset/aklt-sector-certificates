import Cert.b462s.D1
import Cert.b462s.L1
import Cert.b462s.LV

set_option maxRecDepth 100000

namespace Cert.b462s

theorem lchunk1 : PDCert.Link.lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 223 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.b462s
