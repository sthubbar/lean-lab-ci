import LeanLab.HelfgottMajor.BandEndpointCertificate746
import LeanLab.HelfgottMajor.ZetaHorizontalEM746

/-!
The positive real-part enclosure on the horizontal Backlund counting segment at height 93 over 2.
The finite bounds use the cutoff 49 Euler Maclaurin sum. See Helfgott Part I pages 72 and 73.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.HardySample746
open Complex

private def sigmaNumerator : Fin 7 → ℕ := ![8, 9, 11, 13, 16, 24, 32]

private def powerNumerator : Fin 7 → Fin 48 → ℕ := ![
  ![
    1000000, 707106, 577350, 500000, 447213, 408248, 377964, 353553,
    333333, 316227, 301511, 288675, 277350, 267261, 258198, 250000,
    242535, 235702, 229415, 223606, 218217, 213200, 208514, 204124,
    200000, 196116, 192450, 188982, 185695, 182574, 179605, 176776,
    174077, 171498, 169030, 166666, 164398, 162221, 160128, 158113,
    156173, 154303, 152498, 150755, 149071, 147441, 145864, 144337
  ],
  ![
    1000000, 677127, 539037, 458502, 404416, 364997, 334681, 310464,
    290561, 273841, 259547, 247149, 236269, 226622, 217996, 210224,
    203176, 196747, 190853, 185425, 180406, 175746, 171406, 167352,
    163553, 159984, 156623, 153452, 150453, 147611, 144913, 142348,
    139905, 137576, 135351, 133223, 131185, 129232, 127357, 125557,
    123825, 122158, 120551, 119002, 117508, 116064, 114668, 113318
  ],
  ![
    1000000, 620928, 469871, 385552, 330718, 291756, 262418, 239400,
    220779, 205352, 192328, 181160, 171460, 162943, 155395, 148650,
    142582, 137088, 132086, 127509, 123303, 119422, 115827, 112487,
    109374, 106464, 103737, 101176, 98764, 96489, 94338, 92301,
    90369, 88533, 86786, 85122, 83533, 82016, 80564, 79174,
    77841, 76562, 75333, 74152, 73015, 71920, 70865, 69846
  ],
  ![
    1000000, 569394, 409580, 324209, 270449, 233212, 205758, 184603,
    167755, 153992, 142517, 132789, 124428, 117157, 110770, 105112,
    100059, 95519, 91413, 87682, 84274, 81148, 78270, 75609,
    73143, 70849, 68709, 66708, 64833, 63072, 61414, 59850,
    58372, 56973, 55647, 54388, 53190, 52050, 50963, 49925,
    48934, 47985, 47076, 46205, 45369, 44566, 43794, 43051
  ],
  ![
    1000000, 500000, 333333, 250000, 200000, 166666, 142857, 125000,
    111111, 100000, 90909, 83333, 76923, 71428, 66666, 62500,
    58823, 55555, 52631, 50000, 47619, 45454, 43478, 41666,
    40000, 38461, 37037, 35714, 34482, 33333, 32258, 31250,
    30303, 29411, 28571, 27777, 27027, 26315, 25641, 25000,
    24390, 23809, 23255, 22727, 22222, 21739, 21276, 20833
  ],
  ![
    1000000, 353553, 192450, 125000, 89442, 68041, 53994, 44194,
    37037, 31622, 27410, 24056, 21334, 19090, 17213, 15625,
    14266, 13094, 12074, 11180, 10391, 9690, 9065, 8505,
    8000, 7542, 7127, 6749, 6403, 6085, 5793, 5524,
    5275, 5044, 4829, 4629, 4443, 4268, 4105, 3952,
    3809, 3673, 3546, 3426, 3312, 3205, 3103, 3007
  ],
  ![
    1000000, 250000, 111111, 62500, 40000, 27777, 20408, 15625,
    12345, 10000, 8264, 6944, 5917, 5102, 4444, 3906,
    3460, 3086, 2770, 2500, 2267, 2066, 1890, 1736,
    1600, 1479, 1371, 1275, 1189, 1111, 1040, 976,
    918, 865, 816, 771, 730, 692, 657, 625,
    594, 566, 540, 516, 493, 472, 452, 434
  ]
]

private def powerLower (i : Fin 7) (j : Fin 48) : ℚ := (powerNumerator i j : ℚ) / 1000000

private def powerUpper (i : Fin 7) (j : Fin 48) : ℚ := powerLower i j + 1 / 1000000

private theorem dirichlet_power_enclosure (i : Fin 7) (j : Fin 48) :
    (powerLower i j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-(sigmaNumerator i : ℝ) / 16) ∧
      ((j.val : ℝ) + 1) ^ (-(sigmaNumerator i : ℝ) / 16) ≤ (powerUpper i j : ℝ) := by
  have hc : ∀ i : Fin 7, ∀ j : Fin 48,
      0 ≤ powerLower i j ∧ powerLower i j ^ 16 * ((j.val : ℚ) + 1) ^ sigmaNumerator i ≤ 1 ∧
      1 ≤ powerUpper i j ^ 16 * ((j.val : ℚ) + 1) ^ sigmaNumerator i := by decide +kernel
  obtain ⟨hL, hleft, hright⟩ := hc i j
  let x : ℝ := (j.val : ℝ) + 1
  let m := sigmaNumerator i
  let r := x ^ (-(m : ℝ) / 16)
  have hx : 0 < x := by dsimp [x]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hx.le _
  have hl : (0 : ℝ) ≤ (powerLower i j : ℝ) := by exact_mod_cast hL
  have hu : (0 : ℝ) ≤ (powerUpper i j : ℝ) := by
    simp only [powerUpper, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    positivity
  have hpower : r ^ (16 : ℕ) * x ^ m = 1 := by
    dsimp only [r]
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x m,
      ← Real.rpow_add hx]
    norm_num
  have hl' : (powerLower i j : ℝ) ^ (16 : ℕ) * x ^ m ≤ 1 := by
    dsimp only [x, m]
    exact_mod_cast hleft
  have hu' : 1 ≤ (powerUpper i j : ℝ) ^ (16 : ℕ) * x ^ m := by
    dsimp only [x, m]
    exact_mod_cast hright
  have hxm : 0 < x ^ m := pow_pos hx _
  refine ⟨(pow_le_pow_iff_left₀ hl hr (by norm_num : (16 : ℕ) ≠ 0)).mp ?_,
    (pow_le_pow_iff_left₀ hr hu (by norm_num : (16 : ℕ) ≠ 0)).mp ?_⟩
  · exact (mul_le_mul_iff_left₀ hxm).mp (hpower ▸ hl')
  · exact (mul_le_mul_iff_left₀ hxm).mp (hpower ▸ hu')

private theorem sigma_partition (σ : ℝ) (hmin : 1 / 2 ≤ σ) (hmax : σ ≤ 2) :
    ∃ i : Fin 6, (sigmaNumerator i.castSucc : ℝ) / 16 ≤ σ ∧
      σ ≤ (sigmaNumerator i.succ : ℝ) / 16 := by
  by_cases h9 : σ ≤ 9 / 16
  · refine ⟨0, ?_⟩
    change (8 / 16 : ℝ) ≤ σ ∧ σ ≤ 9 / 16
    exact ⟨by linarith, h9⟩
  by_cases h11 : σ ≤ 11 / 16
  · refine ⟨1, ?_⟩
    change (9 / 16 : ℝ) ≤ σ ∧ σ ≤ 11 / 16
    exact ⟨le_of_not_ge h9, h11⟩
  by_cases h13 : σ ≤ 13 / 16
  · refine ⟨2, ?_⟩
    change (11 / 16 : ℝ) ≤ σ ∧ σ ≤ 13 / 16
    exact ⟨le_of_not_ge h11, h13⟩
  by_cases h16 : σ ≤ 1
  · refine ⟨3, ?_⟩
    change (13 / 16 : ℝ) ≤ σ ∧ σ ≤ 16 / 16
    exact ⟨le_of_not_ge h13, by linarith⟩
  by_cases h24 : σ ≤ 24 / 16
  · refine ⟨4, ?_⟩
    change (16 / 16 : ℝ) ≤ σ ∧ σ ≤ 24 / 16
    exact ⟨by linarith [lt_of_not_ge h16], h24⟩
  · refine ⟨5, ?_⟩
    change (24 / 16 : ℝ) ≤ σ ∧ σ ≤ 32 / 16
    exact ⟨le_of_not_ge h24, by linarith⟩

private def termLower (i : Fin 6) (j : Fin 48) : ℚ :=
  if 0 ≤ horizontalCosLower j then horizontalCosLower j * powerLower i.succ j
  else horizontalCosLower j * powerUpper i.castSucc j

private theorem dirichlet_term_lower (σ : ℝ) (i : Fin 6)
    (hi : (sigmaNumerator i.castSucc : ℝ) / 16 ≤ σ ∧ σ ≤ (sigmaNumerator i.succ : ℝ) / 16)
    (j : Fin 48) :
    (termLower i j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-σ) *
      Real.cos ((93 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
  let x := (j.val : ℝ) + 1
  have hx : 1 ≤ x := by
    dsimp [x]
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hxp : 0 ≤ x ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hl : (powerLower i.succ j : ℝ) ≤ x ^ (-σ) :=
    (dirichlet_power_enclosure i.succ j).1.trans
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hi.2]))
  have hu : x ^ (-σ) ≤ (powerUpper i.castSucc j : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hi.1])).trans
      (dirichlet_power_enclosure i.castSucc j).2
  have hc := horizontal_cos_lower j
  have hlast := mul_le_mul_of_nonneg_left hc hxp
  change (termLower i j : ℝ) ≤ _
  by_cases h : 0 ≤ horizontalCosLower j
  · have hr : (0 : ℝ) ≤ (horizontalCosLower j : ℝ) := by exact_mod_cast h
    simpa only [termLower, ite_eq_left h, Rat.cast_mul, mul_comm] using
      (mul_le_mul_of_nonneg_left hl hr).trans (by simpa only [mul_comm] using hlast)
  · have hr : (horizontalCosLower j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    simpa only [termLower, ite_eq_right h, Rat.cast_mul, mul_comm] using
      (mul_le_mul_of_nonpos_left hu hr).trans (by simpa only [mul_comm] using hlast)

private theorem dirichlet_re_formula (σ : ℝ) (x : ℝ) (hx : 0 < x) :
    (((x : ℂ) ^ (-((σ : ℂ) + (93 / 2 : ℂ) * I)))).re =
      x ^ (-σ) * Real.cos ((93 / 2 : ℝ) * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), Complex.exp_re,
    ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have hre : ((Real.log x : ℂ) * (-((σ : ℂ) + (93 / 2 : ℂ) * I))).re = Real.log x * (-σ) := by
    norm_num [Complex.mul_re, Complex.mul_im]
  have him : ((Real.log x : ℂ) * (-((σ : ℂ) + (93 / 2 : ℂ) * I))).im =
      -((93 / 2 : ℝ) * Real.log x) := by
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, him, Real.cos_neg]

/-- The real part of zeta is positive across the horizontal path at height 93 over 2. -/
theorem zeta_re_pos_at_horizontal (σ : ℝ) (hmin : 1 / 2 ≤ σ) (hmax : σ ≤ 2) :
    0 < (riemannZeta ((σ : ℂ) + (93 / 2 : ℂ) * I)).re := by
  let s := (σ : ℂ) + (93 / 2 : ℂ) * I
  let P := ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)
  obtain ⟨i, hi⟩ := sigma_partition σ hmin hmax
  have hc : ∀ i : Fin 6, (7 / 10 : ℚ) ≤ ∑ j : Fin 48, termLower i j := by decide +kernel
  have hc' : (7 / 10 : ℝ) ≤ ∑ j : Fin 48, (termLower i j : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hc i)
    push_cast at h
    exact h
  have hsum : P.re = ∑ j : Fin 48, ((j.val : ℝ) + 1) ^ (-σ) *
      Real.cos ((93 / 2 : ℝ) * Real.log ((j.val : ℝ) + 1)) := by
    change Complex.reCLM (∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) = _
    rw [map_sum]
    change (∑ n ∈ Finset.range 48, (((n : ℂ) + 1) ^ (-s)).re) = _
    rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => (((n : ℂ) + 1) ^ (-s)).re) 48]
    apply Finset.sum_congr rfl
    intro j _
    simpa [s] using dirichlet_re_formula σ ((j.val : ℝ) + 1) (by positivity)
  have hP : (7 / 10 : ℝ) ≤ P.re := hc'.trans (by
    rw [hsum]
    exact Finset.sum_le_sum (fun j _ => dirichlet_term_lower σ i hi j))
  have herr : ‖riemannZeta s - P‖ ≤ 3 / 5 := zeta_horizontal_EM49_error σ hmin hmax
  have hreal := (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re] at hreal
  change 0 < (riemannZeta s).re
  linarith [(abs_le.mp hreal).1]

#print axioms dirichlet_power_enclosure
#print axioms sigma_partition
#print axioms dirichlet_term_lower
#print axioms dirichlet_re_formula

end LeanLab.HelfgottMajor.HardySample746
