import Cert.e83s.BV
import Cert.e83s.BD0
import Cert.e83s.L0

set_option maxRecDepth 100000

namespace Cert.e83s

theorem bchunk0 : PDCert.Fast.chunkOKS 83 1 33 4096 32 0 LB0 BU0 BVseg0 BV
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [] = true := by decide +kernel

#print axioms bchunk0

end Cert.e83s
