import Cert.b856s.D4
import Cert.b856s.L4
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk4 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 365 M4 LB4 LC4 LU4 LVseg4 LV = true := by decide +kernel

#print axioms lchunk4

end Cert.b856s
