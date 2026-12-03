import Cert.b856s.D14
import Cert.b856s.L14
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk14 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 727 M14 LB14 LC14 LU14 LVseg14 LV = true := by decide +kernel

#print axioms lchunk14

end Cert.b856s
