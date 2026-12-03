import PDCert.NullK

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert.t_mm_mm_mm

/-- The sparse null-space basis: entries `(j, l, s)` with `V j l = s`, rows `j` increasing. -/
def nvE : List PDCert.Null.Ent := [
  (5, 0, -1),
  (8, 0, 1),
  (9, 0, 1),
  (14, 0, -1),
  (15, 1, -1),
  (18, 1, 1),
  (20, 1, 1),
  (24, 1, -1),
  (26, 2, -1),
  (29, 2, 1),
  (30, 2, 1),
  (35, 2, -1),
  (36, 3, -1),
  (39, 3, 1),
  (41, 3, 1),
  (45, 3, -1),
  (48, 4, -1),
  (52, 4, 1),
  (54, 4, 1),
  (56, 4, -1),
  (57, 5, -1),
  (60, 5, 1),
  (62, 5, 1),
  (66, 5, -1),
  (69, 6, -1),
  (73, 6, 1),
  (75, 6, 1),
  (77, 6, -1)]

end Cert.t_mm_mm_mm
