import Cert.b856s.D6
import Cert.b856s.L6
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk6 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 461 M6 LB6 LC6 LU6 LVseg6 LV = true := by decide +kernel

#print axioms lchunk6

end Cert.b856s
