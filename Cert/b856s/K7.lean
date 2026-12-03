import Cert.b856s.D7
import Cert.b856s.L7
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk7 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 502 M7 LB7 LC7 LU7 LVseg7 LV = true := by decide +kernel

#print axioms lchunk7

end Cert.b856s
