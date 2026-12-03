import Cert.e83s.NData
import Cert.e83s.NV
import Cert.e83s.NCh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.e83s

theorem t2_0 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 0 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_1 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 1 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_2 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 2 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_3 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 3 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_4 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 4 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_5 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 5 nvE nBz nCz nchs = true := by decide +kernel

theorem t2_6 : PDCert.NullK.t2OK 24303806599945157935471805878615992517551191040 6 nvE nBz nCz nchs = true := by decide +kernel

#print axioms t2_6

end Cert.e83s
