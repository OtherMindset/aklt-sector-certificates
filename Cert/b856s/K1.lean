import Cert.b856s.D1
import Cert.b856s.L1
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk1 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 120 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.b856s
