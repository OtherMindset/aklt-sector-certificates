import Cert.t_mm_pm_pp.NData
import Cert.t_mm_pm_pp.NV
import Cert.t_mm_pm_pp.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

theorem t2_136 : PDCert.NullK.t2OK 104110248252589668206821230871836522128274054584167864549905112508884154420701415104378417081345808819367167891175390975151706368760737131658752193536000 136 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_136

end Cert.t_mm_pm_pp
