import Cert.cross_j2.D16
import Cert.cross_j2.L16
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk16 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 537 M16 LB16 LC16 LU16 LVseg16 LV = true := by decide +kernel

#print axioms lchunk16

end Cert.cross_j2
