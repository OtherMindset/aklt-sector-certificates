import Cert.cross_j2.D6
import Cert.cross_j2.L6
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk6 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 240 M6 LB6 LC6 LU6 LVseg6 LV = true := by decide +kernel

#print axioms lchunk6

end Cert.cross_j2
