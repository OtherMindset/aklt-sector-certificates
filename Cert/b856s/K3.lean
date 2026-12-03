import Cert.b856s.D3
import Cert.b856s.L3
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk3 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 306 M3 LB3 LC3 LU3 LVseg3 LV = true := by decide +kernel

#print axioms lchunk3

end Cert.b856s
