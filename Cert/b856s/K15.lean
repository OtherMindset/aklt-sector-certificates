import Cert.b856s.D15
import Cert.b856s.L15
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk15 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 753 M15 LB15 LC15 LU15 LVseg15 LV = true := by decide +kernel

#print axioms lchunk15

end Cert.b856s
