import Cert.cross_j6.V
import Cert.cross_j6.D0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j6

theorem chunk0 : PDCert.Fast.chunkOKS 2 1 4 1 32 0 M0 U0 Vseg0 V
    [0, 0]
    [] = true := by decide +kernel

#print axioms chunk0

end Cert.cross_j6
