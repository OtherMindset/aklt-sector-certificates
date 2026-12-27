import Cert.cross_j2.D7
import Cert.cross_j2.L7
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk7 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 280 M7 LB7 LC7 LU7 LVseg7 LV = true := by decide +kernel

#print axioms lchunk7

end Cert.cross_j2
