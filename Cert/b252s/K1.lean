import Cert.b252s.D1
import Cert.b252s.L1
import Cert.b252s.LV

set_option maxRecDepth 100000

namespace Cert.b252s

theorem lchunk1 : PDCert.Link.lchunkOK 12 79 79436498401 3 34359738368 51539607552 3 223 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.b252s
