import Cert.cross_j2.D0
import Cert.cross_j2.L0
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk0 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.cross_j2
