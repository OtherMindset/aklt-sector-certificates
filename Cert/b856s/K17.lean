import Cert.b856s.D17
import Cert.b856s.L17
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk17 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 804 M17 LB17 LC17 LU17 LVseg17 LV = true := by decide +kernel

#print axioms lchunk17

end Cert.b856s
