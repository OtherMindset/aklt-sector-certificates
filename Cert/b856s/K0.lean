import Cert.b856s.D0
import Cert.b856s.L0
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk0 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.b856s
