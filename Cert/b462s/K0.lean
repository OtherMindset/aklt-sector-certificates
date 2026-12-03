import Cert.b462s.D0
import Cert.b462s.L0
import Cert.b462s.LV

set_option maxRecDepth 100000

namespace Cert.b462s

theorem lchunk0 : PDCert.Link.lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.b462s
