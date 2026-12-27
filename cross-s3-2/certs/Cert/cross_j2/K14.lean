import Cert.cross_j2.D14
import Cert.cross_j2.L14
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk14 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 492 M14 LB14 LC14 LU14 LVseg14 LV = true := by decide +kernel

#print axioms lchunk14

end Cert.cross_j2
