import Cert.cross_j2.D9
import Cert.cross_j2.L9
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk9 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 354 M9 LB9 LC9 LU9 LVseg9 LV = true := by decide +kernel

#print axioms lchunk9

end Cert.cross_j2
