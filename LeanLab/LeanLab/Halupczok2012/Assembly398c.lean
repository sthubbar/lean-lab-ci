import LeanLab.Halupczok2012.Display4Proof398c

/-!
Assembly of the Decomp398c input `PPS1984Uniform` on the paper's own cut,
PPS1984 page 531 displays 4, 5 and 6, downstream of the proof of display 4.
Source: Perelli, Pintz, Salerno, Bombieri's theorem in short intervals,
Ann. Sc. Norm. Sup. Pisa 11, 1984, pages 529 to 539, copy papers/PPS1984.pdf.

Display 4 is `Display4Proof398c.display4_reduction_proved`, proved.
Displays 5 and 6 are the two LEAFs of Resplit398c, `huxley_iwaniec_small_conductor`,
citation wall Huxley Iwaniec 1975, and `primitive_dyadic`, PPS1984 pages 532 to 538.
Re-cut of lean 20261205T1625Z, design queue item Q1 of run 20261206T1127Z-6017:
the S91 modulus cut at x to the 1/100 is off the route.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Assembly398c

/-- PPS1984 page 531, displays 4, 5 and 6, with display 4 proved. -/
theorem pps_uniform : PPS1984Uniform :=
  Resplit398c.pps_uniform_of_display4 Resplit398c.display4_reduction_proved

end LeanLab.Halupczok2012.Assembly398c
