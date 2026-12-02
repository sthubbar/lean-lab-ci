import LeanLab.HelfgottMajor.BookTailMidSupport757

/-!
Thirty eight rational intervals check the scalar estimate for conductor three.
The columns supply the ratio endpoints, two height cutoffs, lower angle and decay witnesses,
and the two exponential tangent comparisons. The cutoffs follow from the ratio and height
constraints of the corrected envelope in Helfgott Part IV pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
/-- The corrected scalar comparison at conductor 3 for ratios from one to two. -/
theorem book_tail_scalar_mid_three (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hrl : 1 ≤ T / (π * δ) ^ 2) (hru : T / (π * δ) ^ 2 ≤ 2) :
    let L := log (3 * T / (2 * π))
    let a := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain 3 δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * (ZeroCount1623.bookError 3 T) ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))) := by
  let r := T / (π * δ) ^ 2
  have hpos : 0 < T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  have hpi : log (2 * π) ≤ 1.838 := by
    apply (log_le_iff_le_exp (by positivity)).2
    apply (show 2 * π ≤ (6.283186 : ℝ) by linarith [pi_lt_d6]).trans
    refine le_trans ?_ (exp_scaled_enclosure (by norm_num) (by norm_num [Real.expNear, Finset.sum_range_succ])).1
    norm_num [Real.expNear, Finset.sum_range_succ]
  have hs : log (3 * T) = log (3 * T / (2 * π)) + log (2 * π) := by
    rw [log_div (by positivity) (by positivity)]
    ring
  have hb : 2 * (ZeroCount1623.bookError 3 T) ≤ 0.3 * log (3 * T / (2 * π)) + 7.3294 := by
    norm_num only [ZeroCount1623.bookError, Nat.cast_ofNat]
    linarith
  rcases le_or_gt r 1.4140625 with hhi2 | hlo2
  · rcases le_or_gt r 1.3671875 with hhi4 | hlo4
    · rcases le_or_gt r 1.3125 with hhi6 | hlo6
      · rcases le_or_gt r 1.25 with hhi8 | hlo8
        · rcases le_or_gt r 1.125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1 1.125 140.3676 145.3676 0.3 7.3294 1.329341 (-0.044944823) 0.006307023
                1.4142135623 0.4550898605 0.427078583 0.114855177 0.126907902
                4.20498 24.39971 17.04602 0.048136 41.31461
                4.23999 24.23574 17.06631 145.3676 0.038448 42.688985
                hδ hT hrl hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1)
                  (sL := 1.4142135623) (sU := 1.4142135624) (XL := 0.4550898605) (uU := 1.0986841135) (A := 0.427078583)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125)
                  (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.125 1.25 126.3308 131.3308 0.3 7.3294 1.401248 (-0.032892098) 0.004753043
                1.5051993223 0.5025929378 0.465719786 0.126907902 0.138406159
                4.09962 25.66341 15.34797 0.414699 27.978507
                4.13844 25.46022 15.36793 131.3308 0.35181 28.688648
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125)
                  (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25)
                  (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.28125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.25 1.28125 123.2496 128.2496 0.3 7.3294 1.418656 (-0.021393841) 0.004627632
                1.6007810593 0.5480789447 0.501366993 0.138406159 0.141196448
                4.07493 25.63808 15.01328 1.893263 26.556821
                4.1147 25.42571 15.03167 128.2496 1.701198 27.211752
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25)
                  (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125)
                  (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.28125 1.3125 120.3151 125.3151 0.3 7.3294 1.435852 (-0.018603552) 0.004073149
                1.6253004529 0.5591513448 0.50984185 0.141196448 0.143953745
                4.05083 25.97693 14.65609 2.820167 23.924784
                4.09155 25.75368 14.67446 125.3151 2.569672 24.44763
                hδ hT hlo10.le hhi6 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125)
                  (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125)
                  (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.34375 with hhi8 | hlo8
        · rcases le_or_gt r 1.328125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.3125 1.328125 118.8996 123.8996 0.3 7.3294 1.444374 (-0.015846255) 0.003829243
                1.6500473478 0.5701084755 0.518150123 0.143953745 0.145320142
                4.039 26.09727 14.48921 4.018752 22.844202
                4.08019 25.86869 14.50735 123.8996 3.712628 23.314949
                hδ hT hlo6.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125)
                  (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125)
                  (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.328125 1.34375 117.5171 122.5171 0.3 7.3294 1.452845 (-0.014479858) 0.003527559
                1.662502937 0.5755444974 0.522243052 0.145320142 0.146678435
                4.0273 26.26829 14.32079 4.823278 21.677144
                4.06897 26.03405 14.33892 122.5171 4.486418 22.090805
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125)
                  (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375)
                  (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3515625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.34375 1.3515625 116.8378 121.8378 0.3 7.3294 1.457062 (-0.013121565) 0.003393422
                1.6750116604 0.5809525197 0.526295843 0.146678435 0.147354558
                4.02151 26.33026 14.24061 5.708693 21.169793
                4.06341 26.09331 14.25863 121.8378 5.34618 21.559295
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375)
                  (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625)
                  (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.359375 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.3515625 1.359375 116.1663 121.1663 0.3 7.3294 1.461268 (-0.012445442) 0.003236528
                  1.6812855769 0.5836461157 0.528307341 0.147354558 0.148028674
                  4.01574 26.41616 14.15878 6.229798 20.62096
                  4.05788 26.17633 14.17679 125.6433 5.536699 21.290305
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625)
                    (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375)
                    (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.359375 1.3671875 115.5025 120.5025 0.3 7.3294 1.465461 (-0.011771326) 0.003077631
                  1.6875723364 0.5863328135 0.53030899 0.148028674 0.148700788
                  4.01001 26.50207 14.07789 6.790111 20.087087
                  4.05239 26.25933 14.0959 132.717 5.544625 21.20709
                  hδ hT hlo12.le hhi4 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375)
                    (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875)
                    (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.390625 with hhi6 | hlo6
      · rcases le_or_gt r 1.37890625 with hhi8 | hlo8
        · rcases le_or_gt r 1.375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.3671875 1.375 114.8462 119.8462 0.3 7.3294 1.469642 (-0.011099212) 0.00291674
                1.6938717956 0.5890126465 0.532300851 0.148700788 0.149370908
                4.00431 26.58803 13.99792 7.391884 19.567751
                4.04693 26.34238 14.01592 140.647 5.551199 21.124261
                hδ hT hlo4.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875)
                  (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375)
                  (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.375 1.37890625 114.5209 119.5209 0.3 7.3294 1.471728 (-0.010429092) 0.002843626
                1.7001838135 0.5916856485 0.534282985 0.149370908 0.149705221
                4.00148 26.61968 13.95949 8.010362 19.332967
                4.04421 26.37266 13.97744 145.9507 5.771613 21.167594
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375)
                  (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625)
                  (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.37890625 1.3828125 114.1974 119.1974 0.3 7.3294 1.473811 (-0.010094779) 0.002761683
                1.7033444884 0.5930195984 0.535270423 0.149705221 0.150039038
                3.99865 26.66274 13.92006 8.350217 19.081238
                4.0415 26.41425 13.93801 150.636 5.780255 21.12857
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625)
                  (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125)
                  (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.38671875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.3828125 1.38671875 113.8757 123.8757 0.3 7.3294 1.475891 (-0.009760962) 0.002679243
                  1.7065082508 0.5943518531 0.536255452 0.150039038 0.150372359
                  3.99583 26.70581 13.88085 8.701963 18.832959
                  4.08 26.22304 13.91529 155.5405 5.794214 21.109362
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125)
                    (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875)
                    (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.38671875 1.390625 113.5558 123.5558 0.3 7.3294 1.477968 (-0.009427641) 0.002596309
                  1.7096750836 0.5956824168 0.53723808 0.150372359 0.150705186
                  3.99301 26.74891 13.84187 9.065915 18.5881
                  4.07741 26.26334 13.87629 160.884 5.802729 21.070708
                  hδ hT hlo12.le hhi6 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875)
                    (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625)
                    (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.3984375 with hhi8 | hlo8
        · rcases le_or_gt r 1.39453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.390625 1.39453125 113.2377 123.2377 0.3 7.3294 1.480043 (-0.009094814) 0.002512881
                1.7128449698 0.5970112937 0.538218314 0.150705186 0.151037518
                3.99021 26.79199 13.8031 9.442391 18.346589
                4.07484 26.3036 13.83752 166.6117 5.811172 21.032245
                hδ hT hlo6.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625)
                  (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125)
                  (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.39453125 1.3984375 112.9214 122.9214 0.3 7.3294 1.482114 (-0.008762482) 0.002428959
                1.7160178924 0.5983384879 0.539196161 0.151037518 0.151369357
                3.98741 26.8351 13.76454 9.831715 18.108379
                4.07227 26.34388 13.79895 172.767 5.819516 20.993945
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125)
                  (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375)
                  (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.40234375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.3984375 1.40234375 112.6069 127.6069 0.3 7.3294 1.484183 (-0.008430643) 0.002344544
                1.7191938347 0.5996640037 0.540171629 0.151369357 0.151700703
                3.98462 26.87822 13.72621 10.234215 17.873453
                4.10967 26.16193 13.77579 179.2968 5.832801 20.973916
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375)
                  (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375)
                  (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.40625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.40234375 1.40625 112.2941 127.2941 0.3 7.3294 1.486248 (-0.008099297) 0.002259638
                  1.7223727799 0.600987845 0.541144726 0.151700703 0.152031558
                  3.98184 26.92133 13.68808 10.650234 17.641727
                  4.10722 26.20098 13.73765 186.4593 5.840963 20.935963
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375)
                    (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625)
                    (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.40625 1.4140625 111.6737 131.6737 0.3 7.3294 1.490371 (-0.007768442) 0.002082569
                  1.7255547115 0.6023100163 0.542115459 0.152031558 0.152691796
                  3.9763 27.01848 13.6113 11.106766 17.175193
                  4.14105 26.0784 13.67501 200.587 5.566889 20.765729
                  hδ hT hlo12.le hhi2 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625)
                    (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625)
                    (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
  · rcases le_or_gt r 1.4765625 with hhi4 | hlo4
    · rcases le_or_gt r 1.4453125 with hhi6 | hlo6
      · rcases le_or_gt r 1.4296875 with hhi8 | hlo8
        · rcases le_or_gt r 1.421875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4140625 1.421875 111.0601 136.0601 0.3 7.3294 1.494482 (-0.007108204) 0.001909835
                1.7319274678 0.6049493647 0.544049863 0.152691796 0.153350075
                3.97079 27.1047 13.53653 12.008891 16.734894
                4.17382 25.95378 13.61317 219.3695 5.560909 20.697127
                hδ hT hlo2.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625)
                  (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875)
                  (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.421875 1.4296875 110.4532 140.4532 0.3 7.3294 1.498583 (-0.006449925) 0.001735151
                1.738311973 0.6075820821 0.545974899 0.153350075 0.154006404
                3.96531 27.19099 13.46257 12.970406 16.306499
                4.20559 25.83725 13.55118 242.0977 5.548751 20.625895
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875)
                  (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875)
                  (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.4375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4296875 1.4375 109.8529 144.8529 0.3 7.3294 1.502671 (-0.005793596) 0.00155852
                1.7447080981 0.6102082013 0.547890627 0.154006404 0.154660787
                3.95986 27.27728 13.38941 13.994185 15.889676
                4.23644 25.72798 13.4891 270.1565 5.528448 20.551294
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875)
                  (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375)
                  (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4375 1.4453125 109.2591 159.2591 0.3 7.3294 1.506749 (-0.005139213) 0.001379951
                1.7511157157 0.6128277554 0.549797105 0.154660787 0.155313232
                3.95444 27.36364 13.31705 15.083168 15.484119
                4.33125 25.30709 13.44588 305.4482 5.503154 20.494856
                hδ hT hlo10.le hhi6 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375)
                  (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125)
                  (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.4609375 with hhi8 | hlo8
        · rcases le_or_gt r 1.453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4453125 1.453125 108.6717 168.6717 0.3 7.3294 1.510816 (-0.004486768) 0.001199447
                1.7575347002 0.615440777 0.551694392 0.155313232 0.155963744
                3.94905 27.45003 13.24547 16.240377 15.089499
                4.38867 25.0832 13.39064 351.6933 5.458197 20.417473
                hδ hT hlo6.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125)
                  (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125)
                  (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.453125 1.4609375 108.0905 168.0905 0.3 7.3294 1.514872 (-0.003836256) 0.001017018
                1.7639649275 0.6180472989 0.553582546 0.155963744 0.15661233
                3.94369 27.53646 13.17465 17.468905 14.705507
                4.38522 25.14663 13.31954 414.87 5.384569 20.310947
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125)
                  (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375)
                  (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.46875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4609375 1.46875 107.5156 167.5156 0.3 7.3294 1.518917 (-0.00318767) 0.000832668
                1.770406275 0.6206473535 0.555461624 0.15661233 0.157258996
                3.93836 27.62292 13.10458 18.7719 14.331847
                4.3818 25.20998 13.2492 505.8184 5.273544 20.188509
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375)
                  (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875)
                  (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.47265625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.46875 1.47265625 107.2304 167.2304 0.3 7.3294 1.520936 (-0.002541004) 0.000741747
                  1.7768586219 0.6232409734 0.557331683 0.157258996 0.157581611
                  3.9357 27.65602 13.0709 20.138078 14.152959
                  4.38009 25.23189 13.21499 586.4113 5.959648 20.415986
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875)
                    (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625)
                    (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.47265625 1.4765625 106.9467 166.9467 0.3 7.3294 1.522951 (-0.002218389) 0.000648123
                  1.7800888827 0.6245353803 0.558263348 0.157581611 0.157903749
                  3.93305 27.69931 13.03632 20.860053 13.971946
                  4.37839 25.26357 13.18027 672.1838 5.953145 20.376381
                  hδ hT hlo12.le hhi4 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625)
                    (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625)
                    (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.49609375 with hhi6 | hlo6
      · rcases le_or_gt r 1.484375 with hhi8 | hlo8
        · rcases le_or_gt r 1.48046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.4765625 1.48046875 106.6645 166.6645 0.3 7.3294 1.524964 (-0.001896251) 0.000554021
                1.7833218487 0.6258281907 0.559192781 0.157903749 0.158225409
                3.93041 27.74262 13.00193 21.602795 13.793393
                4.3767 25.29524 13.14574 787.4316 5.941234 20.335111
                hδ hT hlo4.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625)
                  (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875)
                  (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.48046875 1.484375 106.3839 166.3839 0.3 7.3294 1.526975 (-0.001574591) 0.000459443
                1.7865575052 0.6271194085 0.560119986 0.158225409 0.158546593
                3.92777 27.78597 12.96771 22.366722 13.617248
                4.37502 25.32689 13.11139 950.4966 5.920622 20.29101
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875)
                  (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375)
                  (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.48828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.484375 1.48828125 106.1046 166.1046 0.3 7.3294 1.528983 (-0.001253407) 0.000364389
                1.7897958376 0.6284090378 0.561044973 0.158546593 0.158867302
                3.92515 27.82927 12.93368 23.152277 13.443498
                4.37334 25.35854 13.07722 1198.9242 5.884636 20.241687
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375)
                  (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125)
                  (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.4921875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.48828125 1.4921875 105.8269 165.8269 0.3 7.3294 1.530988 (-0.000932698) 0.000268862
                  1.7930368314 0.6296970824 0.561967747 0.158867302 0.159187537
                  3.92252 27.87265 12.89982 23.959882 13.272095
                  4.37166 25.39019 13.04323 1623.4744 5.817517 20.18132
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125)
                    (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875)
                    (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.4921875 1.49609375 105.5506 165.5506 0.3 7.3294 1.532991 (-0.000612463) 0.000172861
                  1.7962804722 0.6309835466 0.562888317 0.159187537 0.159507298
                  3.91991 27.91599 12.86615 24.789981 13.103022
                  4.37 25.42179 13.00941 2514.1415 5.670437 20.090912
                  hδ hT hlo12.le hhi6 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875)
                    (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375)
                    (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.5 with hhi8 | hlo8
        · rcases le_or_gt r 1.498046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.49609375 1.498046875 105.4129 165.4129 0.3 7.3294 1.533991 (-0.000292702) 0.000124844
                1.7995267457 0.6322684341 0.563806688 0.159507298 0.159667
                3.91861 27.9327 12.84989 25.64198 13.020082
                4.36916 25.43288 12.9929 3742.7611 8.842515 20.731659
                hδ hT hlo6.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375)
                  (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875)
                  (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.498046875 1.5 105.2757 165.2757 0.3 7.3294 1.534991 (-0.000133) 0.000076485
                1.8011508653 0.6329102879 0.564265051 0.159667 0.159826585
                3.9173 27.95444 12.83316 26.077784 12.936877
                4.36834 25.44865 12.9761 6039.7317 11.843756 20.595152
                hδ hT hlo10.le hhi8 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875)
                  (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5)
                  (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                1.5 1.625 100 160 0.3 7.3294 1.597669 0.000026585 (-0.003263942)
                1.8027756377 0.6335517491 0.564722867 0.159826585 0.169798558
                3.86589 29.44283 11.82731 26.515883 8.533627
                4.33589 26.64584 11.97062 1220.9932 27.317992 0.222506
                hδ hT hlo8.le hhi10 hb
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5)
                  (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625)
                  (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.75 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.625 1.75 100 105 0.3 7.3294 1.657979 0.009998558 (-0.007064647)
                  1.9080421903 0.6738108749 0.59292385 0.169798558 0.179310354
                  3.86589 30.242 11.0098 71.875937 5.432059
                  3.91468 29.89668 11.0254 105 75.560551 5.25096
                  hδ hT hlo10.le hhi12 hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625)
                    (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75)
                    (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T)
                  1.75 2 100 105 0.3 7.3294 1.772454 0.019510354 (-0.0159875)
                  2.015564437 0.7125883934 0.619098238 0.179310354 0.1970125
                  3.86589 32.04812 9.65405 186.069709 1.951551
                  3.91468 31.68048 9.66672 105 205.136 1.803985
                  hδ hT hlo12.le hru hb
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75)
                    (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
                  (le_trans (by norm_num) (BookT143Range.E_at (b := 2)
                    (sL := 2.2360679774) (sU := 2.2360679775) (XL := 0.7861513777) (uU := 1.2720196496) (A := 0.666044651)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num)
                    (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))

end LeanLab.HelfgottMajor.BookTail757
