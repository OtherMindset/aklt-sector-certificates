import Cert.b856s.D16
import Cert.b856s.L16
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk16 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 779 M16 LB16 LC16 LU16 LVseg16 LV = true := by decide +kernel

#print axioms lchunk16

end Cert.b856s
