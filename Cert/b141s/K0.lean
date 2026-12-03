import Cert.b141s.D0
import Cert.b141s.L0
import Cert.b141s.LV

set_option maxRecDepth 100000

namespace Cert.b141s

theorem lchunk0 : PDCert.Link.lchunkOK 7 81 243916777441 16 549755813888 824633720832 3 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.b141s
