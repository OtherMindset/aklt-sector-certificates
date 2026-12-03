import Cert.t_mm_pm_pm.NS0
import Cert.t_mm_pm_pm.NS1
import Cert.t_mm_pm_pm.NS2
import Cert.t_mm_pm_pm.NS3
import Cert.t_mm_pm_pm.NS4
import Cert.t_mm_pm_pm.NS5
import Cert.t_mm_pm_pm.NS6
import Cert.t_mm_pm_pm.NS7
import Cert.t_mm_pm_pm.NS8
import Cert.t_mm_pm_pm.NS9
import Cert.t_mm_pm_pm.NS10
import Cert.t_mm_pm_pm.NS11
import Cert.t_mm_pm_pm.NS12
import Cert.t_mm_pm_pm.NS13
import Cert.t_mm_pm_pm.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_pm_pm

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 330, nsg0), (330, 148, nsg1), (478, 103, nsg2), (581, 82, nsg3), (663, 75, nsg4), (738, 72, nsg5), (810, 70, nsg6), (880, 65, nsg7), (945, 55, nsg8), (1000, 52, nsg9), (1052, 47, nsg10), (1099, 46, nsg11), (1145, 46, nsg12), (1191, 48, nsg13), (1239, 19, nsg14)]

end Cert.t_mm_pm_pm
