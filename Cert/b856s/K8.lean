import Cert.b856s.D8
import Cert.b856s.L8
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk8 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 540 M8 LB8 LC8 LU8 LVseg8 LV = true := by decide +kernel

#print axioms lchunk8

end Cert.b856s
