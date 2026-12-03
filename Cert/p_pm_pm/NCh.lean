import Cert.p_pm_pm.NS0
import Cert.p_pm_pm.NS1
import Cert.p_pm_pm.NS2
import Cert.p_pm_pm.NS3
import Cert.p_pm_pm.NS4
import Cert.p_pm_pm.NS5
import Cert.p_pm_pm.NS6
import Cert.p_pm_pm.NS7
import Cert.p_pm_pm.NS8
import Cert.p_pm_pm.NS9
import Cert.p_pm_pm.NS10
import Cert.p_pm_pm.NS11
import Cert.p_pm_pm.NS12
import Cert.p_pm_pm.NS13
import Cert.p_pm_pm.NS14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_pm

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 323, nsg0), (323, 132, nsg1), (455, 96, nsg2), (551, 84, nsg3), (635, 83, nsg4), (718, 79, nsg5), (797, 69, nsg6), (866, 65, nsg7), (931, 62, nsg8), (993, 58, nsg9), (1051, 52, nsg10), (1103, 53, nsg11), (1156, 50, nsg12), (1206, 48, nsg13), (1254, 4, nsg14)]

end Cert.p_pm_pm
