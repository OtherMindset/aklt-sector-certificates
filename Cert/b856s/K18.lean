import Cert.b856s.D18
import Cert.b856s.L18
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk18 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 828 M18 LB18 LC18 LU18 LVseg18 LV = true := by decide +kernel

#print axioms lchunk18

end Cert.b856s
