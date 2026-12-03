import Cert.t_mm_mm_mp.NData
import Cert.t_mm_mm_mp.NV
import Cert.t_mm_mm_mp.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_mp

theorem t2_0 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 0 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_1 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 1 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_2 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 2 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_3 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 3 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_4 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 4 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_5 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 5 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_6 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 6 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_7 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 7 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_7

end Cert.t_mm_mm_mp
