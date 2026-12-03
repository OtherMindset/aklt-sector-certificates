import Cert.b462s.D4
import Cert.b462s.L4
import Cert.b462s.LV

set_option maxRecDepth 100000

namespace Cert.b462s

theorem lchunk4 : PDCert.Link.lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 446 M4 LB4 LC4 LU4 LVseg4 LV = true := by decide +kernel

#print axioms lchunk4

end Cert.b462s
