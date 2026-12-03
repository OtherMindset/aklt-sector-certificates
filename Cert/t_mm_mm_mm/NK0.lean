import Cert.t_mm_mm_mm.NData
import Cert.t_mm_mm_mm.NV
import Cert.t_mm_mm_mm.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_mm

theorem t2_0 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 0 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_1 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 1 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_2 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 2 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_3 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 3 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_4 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 4 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_5 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 5 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_6 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 6 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_6

end Cert.t_mm_mm_mm
