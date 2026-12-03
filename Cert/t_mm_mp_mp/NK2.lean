import Cert.t_mm_mp_mp.NData
import Cert.t_mm_mp_mp.NV
import Cert.t_mm_mp_mp.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mp_mp

theorem t2_16 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 16 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_17 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 17 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_18 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 18 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_19 : PDCert.NullK.t2OK 13920712988460302645597622760491889783456638997360874198417515757306880 19 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_19

end Cert.t_mm_mp_mp
