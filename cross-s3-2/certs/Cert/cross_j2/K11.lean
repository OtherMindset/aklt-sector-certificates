import Cert.cross_j2.D11
import Cert.cross_j2.L11
import Cert.cross_j2.LV

set_option maxRecDepth 100000

namespace Cert.cross_j2

theorem lchunk11 : PDCert.Link.lchunkOK 20 85 649451376010 1 17592186044416 87960930222080 5 415 M11 LB11 LC11 LU11 LVseg11 LV = true := by decide +kernel

#print axioms lchunk11

end Cert.cross_j2
