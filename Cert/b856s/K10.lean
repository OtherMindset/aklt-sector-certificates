import Cert.b856s.D10
import Cert.b856s.L10
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk10 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 608 M10 LB10 LC10 LU10 LVseg10 LV = true := by decide +kernel

#print axioms lchunk10

end Cert.b856s
