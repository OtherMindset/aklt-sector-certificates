import Cert.b856s.D12
import Cert.b856s.L12
import Cert.b856s.LV

set_option maxRecDepth 100000

namespace Cert.b856s

theorem lchunk12 : PDCert.Link.lchunkOK 38 74 8375220001 1 134217728 201326592 3 670 M12 LB12 LC12 LU12 LVseg12 LV = true := by decide +kernel

#print axioms lchunk12

end Cert.b856s
