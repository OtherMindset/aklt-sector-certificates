import Cert.cross_j5.V
import Cert.cross_j5.D0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j5

theorem chunk0 : PDCert.Fast.chunkOKS 22 1 31 4096 8 0 M0 U0 Vseg0 V
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [] = true := by decide +kernel

#print axioms chunk0

end Cert.cross_j5
