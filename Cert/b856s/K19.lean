import Cert.b856s.D19
import Cert.b856s.L19
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk19 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 851 M19 LB19 LC19 LU19 LVseg19 LV = true := by decide +kernel

#print axioms lchunk19

end Cert.b856s
