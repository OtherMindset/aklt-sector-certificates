import Cert.cross_j2.D15
import Cert.cross_j2.L15
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk15 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 515 M15 LB15 LC15 LU15 LVseg15 LV = true := by decide +kernel

#print axioms lchunk15

end Cert.cross_j2
