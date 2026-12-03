import Cert.t_mm_mm_mm.D1
import Cert.t_mm_mm_mm.L1
import Cert.t_mm_mm_mm.LV

set_option maxRecDepth 100000

namespace Cert.t_mm_mm_mm

theorem lchunk1 : PDCert.Link.lchunkOK 7 163 462700767359814909820929 3117115464744960 1836343707099633375310462991869769158655017202177978621481601927741440 1511157274518286468382720 486076131998903158709436117572319850351023820800 40 M1 LB1 LC1 LU1 LVseg1 LV = true := by decide +kernel

#print axioms lchunk1

end Cert.t_mm_mm_mm
