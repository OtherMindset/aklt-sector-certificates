import Cert.b462s.D2
import Cert.b462s.L2
import Cert.b462s.LV

set_option maxRecDepth 100000

namespace Cert.b462s

theorem lchunk2 : PDCert.Link.lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 315 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.b462s
