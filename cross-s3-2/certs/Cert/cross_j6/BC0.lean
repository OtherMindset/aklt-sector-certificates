import Cert.cross_j6.BV
import Cert.cross_j6.BD0
import Cert.cross_j6.L0

set_option maxRecDepth 100000

namespace Cert.cross_j6

theorem bchunk0 : PDCert.Fast.chunkOKS 2 1 4 1 32 0 LB0 BU0 BVseg0 BV
    [0, 0]
    [] = true := by decide +kernel

#print axioms bchunk0

end Cert.cross_j6
