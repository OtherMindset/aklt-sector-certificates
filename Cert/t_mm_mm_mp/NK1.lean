import Cert.t_mm_mm_mp.NData
import Cert.t_mm_mm_mp.NV
import Cert.t_mm_mm_mp.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_mp

theorem t2_8 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 8 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_9 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 9 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_10 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 10 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_11 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 11 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_11

end Cert.t_mm_mm_mp
