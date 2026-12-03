import Cert.t_mm_pm_pm.NData
import Cert.t_mm_pm_pm.NV
import Cert.t_mm_pm_pm.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

theorem t2_104 : PDCert.NullK.t2OK 12478332582782531602960306483434843062707106260126628021775811896911012627917189981868330922529066875907229961006253861106940095167488000 104 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_104

end Cert.t_mm_pm_pm
