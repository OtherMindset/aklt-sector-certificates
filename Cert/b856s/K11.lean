import Cert.b856s.D11
import Cert.b856s.L11
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk11 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 640 M11 LB11 LC11 LU11 LVseg11 LV = true := by decide +kernel

#print axioms lchunk11

end Cert.b856s
