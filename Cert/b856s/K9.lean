import Cert.b856s.D9
import Cert.b856s.L9
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk9 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 575 M9 LB9 LC9 LU9 LVseg9 LV = true := by decide +kernel

#print axioms lchunk9

end Cert.b856s
