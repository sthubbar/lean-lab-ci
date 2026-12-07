/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21 and page 9 display 2.58,
Table 2 on page 13. ROUTE BURST S3 burst-20261207, unit S3-01-p3. Per row SPLIT of the HARD leaf
envelope_F_low_S3 of SPLIT_envelope_sigma2_low.lean: one LEAF per row of log index at most 57,
each stating that the normalized weighted L1 mass higherFactor m delta of the m-th derivative of
the weight (4 t (1 - t))^m in display 2.21, at the m and delta of that row, is at most the
rounded up mpmath value envelopeFLowS3. The proved assembly envelope_F_low_split_P3 derives the
exact leaf statement by cases over Table 2. AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_sigma2_low

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64 Task259

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 0, m = 5,
delta = 35800 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 0, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row0_P3 :
    higherFactor 5 (((⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 0 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 43, m = 5,
delta = 33490 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 43, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row43_P3 :
    higherFactor 5 (((⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 43 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 44, m = 6,
delta = 23300 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 44, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row44_P3 :
    higherFactor 6 (((⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 44 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 45, m = 7,
delta = 16280 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 45, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row45_P3 :
    higherFactor 7 (((⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 45 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 46, m = 8,
delta = 11340 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 46, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row46_P3 :
    higherFactor 8 (((⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 46 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 47, m = 9,
delta = 8080 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 47, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row47_P3 :
    higherFactor 9 (((⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 47 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 48, m = 11,
delta = 6000 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 48, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row48_P3 :
    higherFactor 11 (((⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 48 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 49, m = 15,
delta = 4682 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 49, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row49_P3 :
    higherFactor 15 (((⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 49 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 50, m = 20,
delta = 3889 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 50, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row50_P3 :
    higherFactor 20 (((⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 50 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 51, m = 28,
delta = 3625 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 51, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row51_P3 :
    higherFactor 28 (((⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 51 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 52, m = 39,
delta = 3803 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 52, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row52_P3 :
    higherFactor 39 (((⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 52 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 53, m = 48,
delta = 4088 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 53, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row53_P3 :
    higherFactor 48 (((⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 53 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 54, m = 54,
delta = 4311 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 54, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row54_P3 :
    higherFactor 54 (((⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 54 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 55, m = 56,
delta = 4386 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 55, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row55_P3 :
    higherFactor 56 (((⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 55 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 56, m = 59,
delta = 4508 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 56, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row56_P3 :
    higherFactor 59 (((⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 56 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 57, m = 59,
delta = 4506 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 57, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row57_P3 :
    higherFactor 59 (((⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 57 := by
  sorry

/-- Assembly: the exact statement of the LEAF envelope_F_low_S3 of SPLIT_envelope_sigma2_low.lean
from the sixteen per row leaves, by cases over Table 2 on page 13. -/
theorem envelope_F_low_split_P3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact envelope_F_row0_P3
  · exact envelope_F_row43_P3
  · exact envelope_F_row44_P3
  · exact envelope_F_row45_P3
  · exact envelope_F_row46_P3
  · exact envelope_F_row47_P3
  · exact envelope_F_row48_P3
  · exact envelope_F_row49_P3
  · exact envelope_F_row50_P3
  · exact envelope_F_row51_P3
  · exact envelope_F_row52_P3
  · exact envelope_F_row53_P3
  · exact envelope_F_row54_P3
  · exact envelope_F_row55_P3
  · exact envelope_F_row56_P3
  · exact envelope_F_row57_P3
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow

end LeanLab.KadiriLumley2014.Task92
