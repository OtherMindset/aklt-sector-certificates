import Cert.b462s.D3
import Cert.b462s.L3
import Cert.b462s.LV

set_option maxRecDepth 100000

namespace Cert.b462s

theorem lchunk3 : PDCert.Link.lchunkOK 20 76 25870124001 1 2147483648 3221225472 3 386 M3 LB3 LC3 LU3 LVseg3 LV = true := by decide +kernel

#print axioms lchunk3

end Cert.b462s
