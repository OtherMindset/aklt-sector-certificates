import Cert.cross_j2.D13
import Cert.cross_j2.L13
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk13 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 468 M13 LB13 LC13 LU13 LVseg13 LV = true := by decide +kernel

#print axioms lchunk13

end Cert.cross_j2
