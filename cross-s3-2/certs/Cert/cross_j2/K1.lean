import Cert.cross_j2.D1
import Cert.cross_j2.L1
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk1 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.cross_j2
