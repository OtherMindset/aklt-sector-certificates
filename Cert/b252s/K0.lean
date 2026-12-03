import Cert.b252s.D0
import Cert.b252s.L0
import Cert.b252s.LV

set_option maxRecDepth 100000

namespace Cert.b252s

theorem lchunk0 : PDCert.Link.lchunkOK 12 79 79436498401 3 34359738368 51539607552 3 0 M0 LB0 LC0 LU0 LVseg0 LV = true := by decide +kernel

#print axioms lchunk0

end Cert.b252s
