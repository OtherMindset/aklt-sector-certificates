import Cert.t_mm_mm_mm.D2
import Cert.t_mm_mm_mm.L2
import Cert.t_mm_mm_mm.LV

set_option maxRecDepth 100000

namespace Cert.t_mm_mm_mm

theorem lchunk2 : PDCert.Link.lchunkOK 7 163 462700767359814909820929 3117115464744960 1836343707099633375310462991869769158655017202177978621481601927741440 1511157274518286468382720 486076131998903158709436117572319850351023820800 80 M2 LB2 LC2 LU2 LVseg2 LV = true := by decide +kernel

#print axioms lchunk2

end Cert.t_mm_mm_mm
