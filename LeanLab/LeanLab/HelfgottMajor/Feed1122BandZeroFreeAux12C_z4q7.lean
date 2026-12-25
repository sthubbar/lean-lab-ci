import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
/-!
# Cast lemmas for conductor twelve EL (tag z4q7)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
set_option maxHeartbeats 40000000
lemma hc_2_3_z4q7 : ((((2:ℚ)/(3)) : ℚ) : ℝ) = ((2:ℝ)/3) := by norm_num
lemma hc_3_4_z4q7 : ((((3:ℚ)/(4)) : ℚ) : ℝ) = ((3:ℝ)/4) := by norm_num
lemma hc_4_7_z4q7 : ((((4:ℚ)/(7)) : ℚ) : ℝ) = ((4:ℝ)/7) := by norm_num
lemma hc_5_8_z4q7 : ((((5:ℚ)/(8)) : ℚ) : ℝ) = ((5:ℝ)/8) := by norm_num
lemma hc_7_8_z4q7 : ((((7:ℚ)/(8)) : ℚ) : ℝ) = ((7:ℝ)/8) := by norm_num
lemma hc_8_13_z4q7 : ((((8:ℚ)/(13)) : ℚ) : ℝ) = ((8:ℝ)/13) := by norm_num
lemma hc_8_15_z4q7 : ((((8:ℚ)/(15)) : ℚ) : ℝ) = ((8:ℝ)/15) := by norm_num
lemma hc_9_16_z4q7 : ((((9:ℚ)/(16)) : ℚ) : ℝ) = ((9:ℝ)/16) := by norm_num
lemma hc_11_16_z4q7 : ((((11:ℚ)/(16)) : ℚ) : ℝ) = ((11:ℝ)/16) := by norm_num
lemma hc_13_16_z4q7 : ((((13:ℚ)/(16)) : ℚ) : ℝ) = ((13:ℝ)/16) := by norm_num
lemma hc_15_16_z4q7 : ((((15:ℚ)/(16)) : ℚ) : ℝ) = ((15:ℝ)/16) := by norm_num
lemma hc_27_20_z4q7 : ((((27:ℚ)/(20)) : ℚ) : ℝ) = ((27:ℝ)/20) := by norm_num
lemma hc_32_25_z4q7 : ((((32:ℚ)/(25)) : ℚ) : ℝ) = ((32:ℝ)/25) := by norm_num
lemma hc_47_40_z4q7 : ((((47:ℚ)/(40)) : ℚ) : ℝ) = ((47:ℝ)/40) := by norm_num
lemma hc_57_50_z4q7 : ((((57:ℚ)/(50)) : ℚ) : ℝ) = ((57:ℝ)/50) := by norm_num
lemma hc_71_50_z4q7 : ((((71:ℚ)/(50)) : ℚ) : ℝ) = ((71:ℝ)/50) := by norm_num
lemma hc_107_100_z4q7 : ((((107:ℚ)/(100)) : ℚ) : ℝ) = ((107:ℝ)/100) := by norm_num
lemma hc_121_100_z4q7 : ((((121:ℚ)/(100)) : ℚ) : ℝ) = ((121:ℝ)/100) := by norm_num
lemma hc_207_200_z4q7 : ((((207:ℚ)/(200)) : ℚ) : ℝ) = ((207:ℝ)/200) := by norm_num
lemma hc_221_200_z4q7 : ((((221:ℚ)/(200)) : ℚ) : ℝ) = ((221:ℝ)/200) := by norm_num
lemma hc_249_200_z4q7 : ((((249:ℚ)/(200)) : ℚ) : ℝ) = ((249:ℝ)/200) := by norm_num
lemma hc_263_200_z4q7 : ((((263:ℚ)/(200)) : ℚ) : ℝ) = ((263:ℝ)/200) := by norm_num
lemma hc_277_200_z4q7 : ((((277:ℚ)/(200)) : ℚ) : ℝ) = ((277:ℝ)/200) := by norm_num
lemma hc_291_200_z4q7 : ((((291:ℚ)/(200)) : ℚ) : ℝ) = ((291:ℝ)/200) := by norm_num
lemma height_twelve_le_z4q7 : 2 * Real.pi * Real.exp 1 / (12 : ℝ) ≤ 143/100 := by
  have h := two_pi_exp_le_z4q7
  norm_num at h ⊢
  linarith
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
