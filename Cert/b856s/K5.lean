import Cert.b856s.D5
import Cert.b856s.L5
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk5 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 416 M5 LB5 LC5 LU5 LVseg5 LV = true := by decide +kernel

#print axioms lchunk5

end Cert.b856s
