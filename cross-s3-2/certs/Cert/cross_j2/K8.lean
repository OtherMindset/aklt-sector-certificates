import Cert.cross_j2.D8
import Cert.cross_j2.L8
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk8 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 319 M8 LB8 LC8 LU8 LVseg8 LV = true := by decide +kernel

#print axioms lchunk8

end Cert.cross_j2
