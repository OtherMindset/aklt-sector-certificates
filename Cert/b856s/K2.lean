import Cert.b856s.D2
import Cert.b856s.L2
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk2 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 232 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.b856s
