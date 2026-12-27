import Cert.cross_j2.D10
import Cert.cross_j2.L10
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk10 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 386 M10 LB10 LC10 LU10 LVseg10 LV = true := by decide +kernel

#print axioms lchunk10

end Cert.cross_j2
