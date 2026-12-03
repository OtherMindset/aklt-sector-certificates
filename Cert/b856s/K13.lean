import Cert.b856s.D13
import Cert.b856s.L13
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk13 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 699 M13 LB13 LC13 LU13 LVseg13 LV = true := by decide +kernel

#print axioms lchunk13

end Cert.b856s
