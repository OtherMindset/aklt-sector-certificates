import Cert.p_pm_x.NS0
import Cert.p_pm_x.NS1
import Cert.p_pm_x.NS2
import Cert.p_pm_x.NS3
import Cert.p_pm_x.NS4
import Cert.p_pm_x.NS5
import Cert.p_pm_x.NS6
import Cert.p_pm_x.NS7
import Cert.p_pm_x.NS8
import Cert.p_pm_x.NS9
import Cert.p_pm_x.NS10
import Cert.p_pm_x.NS11
import Cert.p_pm_x.NS12
import Cert.p_pm_x.NS13
import Cert.p_pm_x.NS14
import Cert.p_pm_x.NS15
import Cert.p_pm_x.NS16
import Cert.p_pm_x.NS17
import Cert.p_pm_x.NS18
import Cert.p_pm_x.NS19
import Cert.p_pm_x.NS20
import Cert.p_pm_x.NS21
import Cert.p_pm_x.NS22
import Cert.p_pm_x.NS23

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.p_pm_x

/-- The chunks of rows `(a, cnt, segments)`. -/
noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [(0, 283, nsg0), (283, 117, nsg1), (400, 85, nsg2), (485, 69, nsg3), (554, 61, nsg4), (615, 56, nsg5), (671, 53, nsg6), (724, 50, nsg7), (774, 55, nsg8), (829, 52, nsg9), (881, 47, nsg10), (928, 44, nsg11), (972, 42, nsg12), (1014, 41, nsg13), (1055, 39, nsg14), (1094, 42, nsg15), (1136, 51, nsg16), (1187, 38, nsg17), (1225, 33, nsg18), (1258, 32, nsg19), (1290, 35, nsg20), (1325, 41, nsg21), (1366, 43, nsg22), (1409, 29, nsg23)]

end Cert.p_pm_x
