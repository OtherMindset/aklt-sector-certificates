import Cert.t_mm_pm_pp.NS0
import Cert.t_mm_pm_pp.NS1
import Cert.t_mm_pm_pp.NS2
import Cert.t_mm_pm_pp.NS3
import Cert.t_mm_pm_pp.NS4
import Cert.t_mm_pm_pp.NS5
import Cert.t_mm_pm_pp.NS6
import Cert.t_mm_pm_pp.NS7
import Cert.t_mm_pm_pp.NS8
import Cert.t_mm_pm_pp.NS9
import Cert.t_mm_pm_pp.NS10
import Cert.t_mm_pm_pp.NS11
import Cert.t_mm_pm_pp.NS12
import Cert.t_mm_pm_pp.NS13
import Cert.t_mm_pm_pp.NS14
import Cert.t_mm_pm_pp.NS15
import Cert.t_mm_pm_pp.NS16
import Cert.t_mm_pm_pp.NS17
import Cert.t_mm_pm_pp.NS18
import Cert.t_mm_pm_pp.NS19
import Cert.t_mm_pm_pp.NS20
import Cert.t_mm_pm_pp.NS21

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pp

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 301, nsg0), (301, 133, nsg1), (434, 121, nsg2), (555, 77, nsg3), (632, 68, nsg4), (700, 58, nsg5), (758, 58, nsg6), (816, 56, nsg7), (872, 52, nsg8), (924, 62, nsg9), (986, 59, nsg10), (1045, 50, nsg11), (1095, 41, nsg12), (1136, 39, nsg13), (1175, 37, nsg14), (1212, 35, nsg15), (1247, 34, nsg16), (1281, 35, nsg17), (1316, 34, nsg18), (1350, 38, nsg19), (1388, 35, nsg20), (1423, 15, nsg21)]

end Cert.t_mm_pm_pp
