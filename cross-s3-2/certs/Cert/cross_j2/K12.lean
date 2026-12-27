import Cert.cross_j2.D12
import Cert.cross_j2.L12
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk12 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 442 M12 LB12 LC12 LU12 LVseg12 LV = true := by decide +kernel

#print axioms lchunk12

end Cert.cross_j2
