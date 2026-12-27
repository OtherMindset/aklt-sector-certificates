import PDCert.NullKZ

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.cross_j4

/-- The sparse null-space basis: entries `(j, l, s)` with `V j l = s`, rows `j` increasing. -/
def nvE : List PDCert.Null.Ent := [
  (0, 0, -1),
  (1, 0, -1),
  (2, 0, -1),
  (3, 0, -2),
  (4, 0, -1),
  (5, 0, -1),
  (6, 0, -2),
  (7, 0, -2),
  (8, 0, -1),
  (9, 0, -1),
  (10, 0, -2),
  (11, 0, -2),
  (12, 0, -2),
  (13, 0, -1),
  (14, 0, -1),
  (15, 0, -1),
  (16, 0, -1),
  (17, 0, -1),
  (18, 0, -1),
  (19, 0, -1),
  (72, 0, -1),
  (73, 0, -1)]

end Cert.cross_j4
