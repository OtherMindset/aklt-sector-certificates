import Cert.cross_j5.BV
import Cert.cross_j5.BD0
import Cert.cross_j5.L0

set_option maxRecDepth 100000

namespace Cert.cross_j5

theorem bchunk0 : PDCert.Fast.chunkOKS 22 1 31 4096 8 0 LB0 BU0 BVseg0 BV
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [] = true := by decide +kernel

#print axioms bchunk0

end Cert.cross_j5
