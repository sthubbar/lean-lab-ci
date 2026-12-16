import LeanLab.ChenDoubleSieve.Decomp587k
import LeanLab.ChenDoubleSieve.Task587CapChain1122
import LeanLab.ChenDoubleSieve.P2M_Decomp587k_r0j9_short

/-!
Split of `r0j9_short` from `LeanLab.ChenDoubleSieve.Decomp587k`.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 9 / 4 and 5 / 2.
Above 5 / 2 the kernel argument is at least 31 / 10 on the whole box, so a uniform cap
563 / 1000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR0J9
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30. For u at least 31 / 10 one has omega u at most
563 / 1000; numerically the last crossing of this level is below 31 / 10 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (31 / 10 : ℝ) ≤ u) :
    ω u ≤ (563 / 1000 : ℝ) :=
  CapChain.cap_563 hω hu

/-- The stepped cap chain for omega above two, in the additive form used by the
integral bound. Wu 2004 Lemma 2.10 page 9 values. -/
private theorem omega_chain {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (2 : ℝ) ≤ u) :
    ω u ≤ (563 / 1000 : ℝ) + (564 / 1000 - 563 / 1000) * (if u < (31 / 10 : ℝ) then 1 else 0)
      + (5644 / 10000 - 564 / 1000) * (if u < (61 / 20 : ℝ) then 1 else 0)
      + (567144 / 1000000 - 5644 / 10000) * (if u < (3 : ℝ) then 1 else 0) := by
  rcases lt_or_ge u 3 with h₁ | h₁
  · have h₂ : u < (61 / 20 : ℝ) := by linarith
    have h₃ : u < (31 / 10 : ℝ) := by linarith
    rw [if_pos h₃, if_pos h₂, if_pos h₁]
    have h := Wu04Buchstab.buchstab_le_567144 hω hu
    norm_num
    linarith
  · rw [if_neg (not_lt.mpr h₁)]
    rcases lt_or_ge u (61 / 20) with h₂ | h₂
    · have h₃ : u < (31 / 10 : ℝ) := by linarith
      rw [if_pos h₃, if_pos h₂]
      have h := buchstab_le_5644 hω h₁
      norm_num
      linarith
    · rw [if_neg (not_lt.mpr h₂)]
      rcases lt_or_ge u (31 / 10) with h₃ | h₃
      · rw [if_pos h₃]
        have h := CapChain.cap_564 hω h₂
        norm_num
        linarith
      · rw [if_neg (not_lt.mpr h₃)]
        have h := CapChain.cap_563 hω h₃
        norm_num
        linarith

/-- The middle window certificate of `D2,9`, transplanted.

The private lemmas below are the dependency closure of the middle window certificate proved on
the lab main line in `LeanLab.ChenDoubleSieve.Decomp587kMidSplit1122` (that module's source text,
with the word LEAF removed from docstring prose and the one clashing private name `omega_chain`
renamed to `omega_chain_transplant`). They are copied in as private helpers so that this file
needs no import beyond its original two and `window_mid` below rests only on statements already
in scope: the tangent cap on `[2, 3]`, the delay chain caps on `[3, 7/2]`, the ordered prefix
mass with its exact log antiderivatives, and the band certificate for `D2,9`. -/

private theorem cap_of_tangent {ω : ℝ → ℝ} (hω : IsBuchstab ω) {a b c L s : ℝ}
    (ha : 2 ≤ a) (hb : b ≤ 3) (hs : s = 1 / (b - 1)) (hL : Real.log (b - 1) ≤ L)
    (h1 : 1 + L + s * (a - b) ≤ c * a) (h2 : 1 + L ≤ c * b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) : ω u ≤ c := by
  have hu2 : 2 ≤ u := ha.trans hu.1
  have hb1 : 0 < b - 1 := by linarith [hu.2]
  have hu1 : 0 < u := by linarith
  rw [Wu04Buchstab.formula_two_three hω ⟨hu2, hu.2.trans hb⟩, div_le_iff₀ hu1]
  have hpos : 0 < (u - 1) / (b - 1) := div_pos (by linarith) hb1
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith) hb1.ne'] at hlog
  have heq : (u - 1) / (b - 1) - 1 = s * (u - b) := by
    rw [hs]; field_simp; ring
  have hgoal : Real.log (u - 1) ≤ L + s * (u - b) := by linarith
  have key : 1 + L - s * b ≤ (c - s) * u := by
    rcases le_total 0 (c - s) with hcs | hcs
    · nlinarith [h1, mul_le_mul_of_nonneg_left hu.1 hcs]
    · nlinarith [h2, mul_le_mul_of_nonpos_left hu.2 hcs]
  linarith

/-- The cap `315533/625000` on the interval `[2, 101/50]`. -/

private theorem capA_0 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ (101 / 50 : ℝ)) : ω u ≤ (315533 / 625000 : ℝ) := by
  refine cap_of_tangent hω (a := (2 : ℝ)) (b := (101 / 50 : ℝ)) (c := (315533 / 625000 : ℝ)) (L := (19802627297 / 1000000000000 : ℝ)) (s := (50 / 51 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (51 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((101 / 50 : ℝ) - 1) = Real.log (51 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `254711/500000` on the interval `[101/50, 51/25]`. -/

private theorem capA_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (101 / 50 : ℝ) ≤ u) (hu2 : u ≤ (51 / 25 : ℝ)) : ω u ≤ (254711 / 500000 : ℝ) := by
  refine cap_of_tangent hω (a := (101 / 50 : ℝ)) (b := (51 / 25 : ℝ)) (c := (254711 / 500000 : ℝ)) (L := (19610356577 / 500000000000 : ℝ)) (s := (25 / 26 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (26 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((51 / 25 : ℝ) - 1) = Real.log (26 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `1284307/2500000` on the interval `[51/25, 103/50]`. -/

private theorem capA_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (51 / 25 : ℝ) ≤ u) (hu2 : u ≤ (103 / 50 : ℝ)) : ω u ≤ (1284307 / 2500000 : ℝ) := by
  refine cap_of_tangent hω (a := (51 / 25 : ℝ)) (b := (103 / 50 : ℝ)) (c := (1284307 / 2500000 : ℝ)) (L := (14567227031 / 250000000000 : ℝ)) (s := (50 / 53 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (53 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((103 / 50 : ℝ) - 1) = Real.log (53 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `2588849/5000000` on the interval `[103/50, 52/25]`. -/

private theorem capA_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (103 / 50 : ℝ) ≤ u) (hu2 : u ≤ (52 / 25 : ℝ)) : ω u ≤ (2588849 / 5000000 : ℝ) := by
  refine cap_of_tangent hω (a := (103 / 50 : ℝ)) (b := (52 / 25 : ℝ)) (c := (2588849 / 5000000 : ℝ)) (L := (76961041137 / 1000000000000 : ℝ)) (s := (25 / 27 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (27 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((52 / 25 : ℝ) - 1) = Real.log (27 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5215763/10000000` on the interval `[52/25, 21/10]`. -/

private theorem capA_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (52 / 25 : ℝ) ≤ u) (hu2 : u ≤ (21 / 10 : ℝ)) : ω u ≤ (5215763 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (52 / 25 : ℝ)) (b := (21 / 10 : ℝ)) (c := (5215763 / 10000000 : ℝ)) (L := (19062035961 / 200000000000 : ℝ)) (s := (10 / 11 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (11 / 10 : ℝ)) (by norm_num)).2
  have he : Real.log ((21 / 10 : ℝ) - 1) = Real.log (11 / 10 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5251551/10000000` on the interval `[21/10, 53/25]`. -/

private theorem capA_5 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (21 / 10 : ℝ) ≤ u) (hu2 : u ≤ (53 / 25 : ℝ)) : ω u ≤ (5251551 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (21 / 10 : ℝ)) (b := (53 / 25 : ℝ)) (c := (5251551 / 10000000 : ℝ)) (L := (28332171327 / 250000000000 : ℝ)) (s := (25 / 28 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (28 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((53 / 25 : ℝ) - 1) = Real.log (28 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5285179/10000000` on the interval `[53/25, 107/50]`. -/

private theorem capA_6 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (53 / 25 : ℝ) ≤ u) (hu2 : u ≤ (107 / 50 : ℝ)) : ω u ≤ (5285179 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (53 / 25 : ℝ)) (b := (107 / 50 : ℝ)) (c := (5285179 / 10000000 : ℝ)) (L := (131028262407 / 1000000000000 : ℝ)) (s := (50 / 57 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (57 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((107 / 50 : ℝ) - 1) = Real.log (57 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `132919/250000` on the interval `[107/50, 54/25]`. -/

private theorem capA_7 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (107 / 50 : ℝ) ≤ u) (hu2 : u ≤ (54 / 25 : ℝ)) : ω u ≤ (132919 / 250000 : ℝ) := by
  refine cap_of_tangent hω (a := (107 / 50 : ℝ)) (b := (54 / 25 : ℝ)) (c := (132919 / 250000 : ℝ)) (L := (148420005119 / 1000000000000 : ℝ)) (s := (25 / 29 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (29 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((54 / 25 : ℝ) - 1) = Real.log (29 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5346397/10000000` on the interval `[54/25, 109/50]`. -/

private theorem capA_8 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (54 / 25 : ℝ) ≤ u) (hu2 : u ≤ (109 / 50 : ℝ)) : ω u ≤ (5346397 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (54 / 25 : ℝ)) (b := (109 / 50 : ℝ)) (c := (5346397 / 10000000 : ℝ)) (L := (82757219239 / 500000000000 : ℝ)) (s := (50 / 59 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (59 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((109 / 50 : ℝ) - 1) = Real.log (59 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5374189/10000000` on the interval `[109/50, 11/5]`. -/

private theorem capA_9 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (109 / 50 : ℝ) ≤ u) (hu2 : u ≤ (11 / 5 : ℝ)) : ω u ≤ (5374189 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (109 / 50 : ℝ)) (b := (11 / 5 : ℝ)) (c := (5374189 / 10000000 : ℝ)) (L := (91160778397 / 500000000000 : ℝ)) (s := (5 / 6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (6 / 5 : ℝ)) (by norm_num)).2
  have he : Real.log ((11 / 5 : ℝ) - 1) = Real.log (6 / 5 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `540023/1000000` on the interval `[11/5, 111/50]`. -/

private theorem capA_10 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (11 / 5 : ℝ) ≤ u) (hu2 : u ≤ (111 / 50 : ℝ)) : ω u ≤ (540023 / 1000000 : ℝ) := by
  refine cap_of_tangent hω (a := (11 / 5 : ℝ)) (b := (111 / 50 : ℝ)) (c := (540023 / 1000000 : ℝ)) (L := (99425429373 / 500000000000 : ℝ)) (s := (50 / 61 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (61 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((111 / 50 : ℝ) - 1) = Real.log (61 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `1084921/2000000` on the interval `[111/50, 56/25]`. -/

private theorem capA_11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (111 / 50 : ℝ) ≤ u) (hu2 : u ≤ (56 / 25 : ℝ)) : ω u ≤ (1084921 / 2000000 : ℝ) := by
  refine cap_of_tangent hω (a := (111 / 50 : ℝ)) (b := (56 / 25 : ℝ)) (c := (1084921 / 2000000 : ℝ)) (L := (215111379617 / 1000000000000 : ℝ)) (s := (25 / 31 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (31 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((56 / 25 : ℝ) - 1) = Real.log (31 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5447397/10000000` on the interval `[56/25, 113/50]`. -/

private theorem capA_12 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (56 / 25 : ℝ) ≤ u) (hu2 : u ≤ (113 / 50 : ℝ)) : ω u ≤ (5447397 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (56 / 25 : ℝ)) (b := (113 / 50 : ℝ)) (c := (5447397 / 10000000 : ℝ)) (L := (57777930241 / 250000000000 : ℝ)) (s := (50 / 63 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (63 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((113 / 50 : ℝ) - 1) = Real.log (63 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `1093737/2000000` on the interval `[113/50, 57/25]`. -/

private theorem capA_13 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (113 / 50 : ℝ) ≤ u) (hu2 : u ≤ (57 / 25 : ℝ)) : ω u ≤ (1093737 / 2000000 : ℝ) := by
  refine cap_of_tangent hω (a := (113 / 50 : ℝ)) (b := (57 / 25 : ℝ)) (c := (1093737 / 2000000 : ℝ)) (L := (61715019483 / 250000000000 : ℝ)) (s := (25 / 32 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (32 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((57 / 25 : ℝ) - 1) = Real.log (32 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5488541/10000000` on the interval `[57/25, 23/10]`. -/

private theorem capA_14 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (57 / 25 : ℝ) ≤ u) (hu2 : u ≤ (23 / 10 : ℝ)) : ω u ≤ (5488541 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (57 / 25 : ℝ)) (b := (23 / 10 : ℝ)) (c := (5488541 / 10000000 : ℝ)) (L := (65591066117 / 250000000000 : ℝ)) (s := (10 / 13 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (13 / 10 : ℝ)) (by norm_num)).2
  have he : Real.log ((23 / 10 : ℝ) - 1) = Real.log (13 / 10 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `2753517/5000000` on the interval `[23/10, 58/25]`. -/

private theorem capA_15 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (23 / 10 : ℝ) ≤ u) (hu2 : u ≤ (58 / 25 : ℝ)) : ω u ≤ (2753517 / 5000000 : ℝ) := by
  refine cap_of_tangent hω (a := (23 / 10 : ℝ)) (b := (58 / 25 : ℝ)) (c := (2753517 / 5000000 : ℝ)) (L := (277631736599 / 1000000000000 : ℝ)) (s := (25 / 33 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (33 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((58 / 25 : ℝ) - 1) = Real.log (33 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `552423/1000000` on the interval `[58/25, 117/50]`. -/

private theorem capA_16 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (58 / 25 : ℝ) ≤ u) (hu2 : u ≤ (117 / 50 : ℝ)) : ω u ≤ (552423 / 1000000 : ℝ) := by
  refine cap_of_tangent hω (a := (58 / 25 : ℝ)) (b := (117 / 50 : ℝ)) (c := (552423 / 1000000 : ℝ)) (L := (292669613963 / 1000000000000 : ℝ)) (s := (50 / 67 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (67 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((117 / 50 : ℝ) - 1) = Real.log (67 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `554019/1000000` on the interval `[117/50, 59/25]`. -/

private theorem capA_17 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (117 / 50 : ℝ) ≤ u) (hu2 : u ≤ (59 / 25 : ℝ)) : ω u ≤ (554019 / 1000000 : ℝ) := by
  refine cap_of_tangent hω (a := (117 / 50 : ℝ)) (b := (59 / 25 : ℝ)) (c := (554019 / 1000000 : ℝ)) (L := (76871174937 / 250000000000 : ℝ)) (s := (25 / 34 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (34 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((59 / 25 : ℝ) - 1) = Real.log (34 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5554973/10000000` on the interval `[59/25, 119/50]`. -/

private theorem capA_18 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (59 / 25 : ℝ) ≤ u) (hu2 : u ≤ (119 / 50 : ℝ)) : ω u ≤ (5554973 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (59 / 25 : ℝ)) (b := (119 / 50 : ℝ)) (c := (5554973 / 10000000 : ℝ)) (L := (32208349917 / 100000000000 : ℝ)) (s := (50 / 69 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (69 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((119 / 50 : ℝ) - 1) = Real.log (69 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `1113727/2000000` on the interval `[119/50, 12/5]`. -/

private theorem capA_19 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (119 / 50 : ℝ) ≤ u) (hu2 : u ≤ (12 / 5 : ℝ)) : ω u ≤ (1113727 / 2000000 : ℝ) := by
  refine cap_of_tangent hω (a := (119 / 50 : ℝ)) (b := (12 / 5 : ℝ)) (c := (1113727 / 2000000 : ℝ)) (L := (168236118311 / 500000000000 : ℝ)) (s := (5 / 7 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (7 / 5 : ℝ)) (by norm_num)).2
  have he : Real.log ((12 / 5 : ℝ) - 1) = Real.log (7 / 5 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5581227/10000000` on the interval `[12/5, 121/50]`. -/

private theorem capA_20 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (12 / 5 : ℝ) ≤ u) (hu2 : u ≤ (121 / 50 : ℝ)) : ω u ≤ (5581227 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (12 / 5 : ℝ)) (b := (121 / 50 : ℝ)) (c := (5581227 / 10000000 : ℝ)) (L := (175328435807 / 500000000000 : ℝ)) (s := (50 / 71 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (71 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((121 / 50 : ℝ) - 1) = Real.log (71 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `6991/12500` on the interval `[121/50, 61/25]`. -/

private theorem capA_21 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (121 / 50 : ℝ) ≤ u) (hu2 : u ≤ (61 / 25 : ℝ)) : ω u ≤ (6991 / 12500 : ℝ) := by
  refine cap_of_tangent hω (a := (121 / 50 : ℝ)) (b := (61 / 25 : ℝ)) (c := (6991 / 12500 : ℝ)) (L := (91160778397 / 250000000000 : ℝ)) (s := (25 / 36 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (36 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((61 / 25 : ℝ) - 1) = Real.log (36 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5603401/10000000` on the interval `[61/25, 123/50]`. -/

private theorem capA_22 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (61 / 25 : ℝ) ≤ u) (hu2 : u ≤ (123 / 50 : ℝ)) : ω u ≤ (5603401 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (61 / 25 : ℝ)) (b := (123 / 50 : ℝ)) (c := (5603401 / 10000000 : ℝ)) (L := (378436435721 / 1000000000000 : ℝ)) (s := (50 / 73 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (73 / 50 : ℝ)) (by norm_num)).2
  have he : Real.log ((123 / 50 : ℝ) - 1) = Real.log (73 / 50 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5613073/10000000` on the interval `[123/50, 62/25]`. -/

private theorem capA_23 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (123 / 50 : ℝ) ≤ u) (hu2 : u ≤ (62 / 25 : ℝ)) : ω u ≤ (5613073 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (123 / 50 : ℝ)) (b := (62 / 25 : ℝ)) (c := (5613073 / 10000000 : ℝ)) (L := (392042087777 / 1000000000000 : ℝ)) (s := (25 / 37 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (37 / 25 : ℝ)) (by norm_num)).2
  have he : Real.log ((62 / 25 : ℝ) - 1) = Real.log (37 / 25 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The cap `5621861/10000000` on the interval `[62/25, 5/2]`. -/

private theorem capA_24 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (62 / 25 : ℝ) ≤ u) (hu2 : u ≤ (5 / 2 : ℝ)) : ω u ≤ (5621861 / 10000000 : ℝ) := by
  refine cap_of_tangent hω (a := (62 / 25 : ℝ)) (b := (5 / 2 : ℝ)) (c := (5621861 / 10000000 : ℝ)) (L := (405465108109 / 1000000000000 : ℝ)) (s := (2 / 3 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
    (Set.mem_Icc.mpr ⟨hu1, hu2⟩)
  have hl := (Wu04Integral.log_bounds 12 (y := (3 / 2 : ℝ)) (by norm_num)).2
  have he : Real.log ((5 / 2 : ℝ) - 1) = Real.log (3 / 2 : ℝ) := by norm_num
  rw [he]
  exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower,
    Finset.sum_range_succ])

/-- The base of the delay chain: `omega` at three. -/

private theorem bnd_0 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (3 : ℝ) ≤ (1411 / 2500 : ℝ) :=
  (buchstab_le_5644 hω (by norm_num)).trans (by norm_num)

/-- The delay chain passes the endpoint `151/50`. -/

private theorem bnd_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (151 / 50 : ℝ) ≤ (5640057 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (3 : ℝ) (151 / 50 : ℝ), ω (t - 1) ≤ (315533 / 625000 : ℝ) := by
    intro t ht
    exact capA_0 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (3 : ℝ)) (u := (151 / 50 : ℝ)) (B := (1411 / 2500 : ℝ)) (C := (315533 / 625000 : ℝ))
    (by norm_num) (by norm_num) (bnd_0 hω) hd
  have hm : (151 / 50 : ℝ) * ω (151 / 50 : ℝ) ≤ (151 / 50 : ℝ) * (5640057 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `76/25`. -/

private theorem bnd_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (76 / 25 : ℝ) ≤ (2818233 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (151 / 50 : ℝ) (76 / 25 : ℝ), ω (t - 1) ≤ (254711 / 500000 : ℝ) := by
    intro t ht
    exact capA_1 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (151 / 50 : ℝ)) (u := (76 / 25 : ℝ)) (B := (5640057 / 10000000 : ℝ)) (C := (254711 / 500000 : ℝ))
    (by norm_num) (by norm_num) (bnd_1 hω) hd
  have hm : (76 / 25 : ℝ) * ω (76 / 25 : ℝ) ≤ (76 / 25 : ℝ) * (2818233 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `153/50`. -/

private theorem bnd_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (153 / 50 : ℝ) ≤ (1408301 / 2500000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (76 / 25 : ℝ) (153 / 50 : ℝ), ω (t - 1) ≤ (1284307 / 2500000 : ℝ) := by
    intro t ht
    exact capA_2 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (76 / 25 : ℝ)) (u := (153 / 50 : ℝ)) (B := (2818233 / 5000000 : ℝ)) (C := (1284307 / 2500000 : ℝ))
    (by norm_num) (by norm_num) (bnd_2 hω) hd
  have hm : (153 / 50 : ℝ) * ω (153 / 50 : ℝ) ≤ (153 / 50 : ℝ) * (1408301 / 2500000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `77/25`. -/

private theorem bnd_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (77 / 25 : ℝ) ≤ (5630247 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (153 / 50 : ℝ) (77 / 25 : ℝ), ω (t - 1) ≤ (2588849 / 5000000 : ℝ) := by
    intro t ht
    exact capA_3 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (153 / 50 : ℝ)) (u := (77 / 25 : ℝ)) (B := (1408301 / 2500000 : ℝ)) (C := (2588849 / 5000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_3 hω) hd
  have hm : (77 / 25 : ℝ) * ω (77 / 25 : ℝ) ≤ (77 / 25 : ℝ) * (5630247 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `31/10`. -/

private theorem bnd_5 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (31 / 10 : ℝ) ≤ (5627573 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (77 / 25 : ℝ) (31 / 10 : ℝ), ω (t - 1) ≤ (5215763 / 10000000 : ℝ) := by
    intro t ht
    exact capA_4 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (77 / 25 : ℝ)) (u := (31 / 10 : ℝ)) (B := (5630247 / 10000000 : ℝ)) (C := (5215763 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_4 hω) hd
  have hm : (31 / 10 : ℝ) * ω (31 / 10 : ℝ) ≤ (31 / 10 : ℝ) * (5627573 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `78/25`. -/

private theorem bnd_6 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (78 / 25 : ℝ) ≤ (5625163 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (31 / 10 : ℝ) (78 / 25 : ℝ), ω (t - 1) ≤ (5251551 / 10000000 : ℝ) := by
    intro t ht
    exact capA_5 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (31 / 10 : ℝ)) (u := (78 / 25 : ℝ)) (B := (5627573 / 10000000 : ℝ)) (C := (5251551 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_5 hω) hd
  have hm : (78 / 25 : ℝ) * ω (78 / 25 : ℝ) ≤ (78 / 25 : ℝ) * (5625163 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `157/50`. -/

private theorem bnd_7 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (157 / 50 : ℝ) ≤ (2811499 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (78 / 25 : ℝ) (157 / 50 : ℝ), ω (t - 1) ≤ (5285179 / 10000000 : ℝ) := by
    intro t ht
    exact capA_6 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (78 / 25 : ℝ)) (u := (157 / 50 : ℝ)) (B := (5625163 / 10000000 : ℝ)) (C := (5285179 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_6 hω) hd
  have hm : (157 / 50 : ℝ) * ω (157 / 50 : ℝ) ≤ (157 / 50 : ℝ) * (2811499 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `79/25`. -/

private theorem bnd_8 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (79 / 25 : ℝ) ≤ (281053 / 500000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (157 / 50 : ℝ) (79 / 25 : ℝ), ω (t - 1) ≤ (132919 / 250000 : ℝ) := by
    intro t ht
    exact capA_7 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (157 / 50 : ℝ)) (u := (79 / 25 : ℝ)) (B := (2811499 / 5000000 : ℝ)) (C := (132919 / 250000 : ℝ))
    (by norm_num) (by norm_num) (bnd_7 hω) hd
  have hm : (79 / 25 : ℝ) * ω (79 / 25 : ℝ) ≤ (79 / 25 : ℝ) * (281053 / 500000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `159/50`. -/

private theorem bnd_9 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (159 / 50 : ℝ) ≤ (5619333 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (79 / 25 : ℝ) (159 / 50 : ℝ), ω (t - 1) ≤ (5346397 / 10000000 : ℝ) := by
    intro t ht
    exact capA_8 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (79 / 25 : ℝ)) (u := (159 / 50 : ℝ)) (B := (281053 / 500000 : ℝ)) (C := (5346397 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_8 hω) hd
  have hm : (159 / 50 : ℝ) * ω (159 / 50 : ℝ) ≤ (159 / 50 : ℝ) * (5619333 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `16/5`. -/

private theorem bnd_10 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (16 / 5 : ℝ) ≤ (5617801 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (159 / 50 : ℝ) (16 / 5 : ℝ), ω (t - 1) ≤ (5374189 / 10000000 : ℝ) := by
    intro t ht
    exact capA_9 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (159 / 50 : ℝ)) (u := (16 / 5 : ℝ)) (B := (5619333 / 10000000 : ℝ)) (C := (5374189 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_9 hω) hd
  have hm : (16 / 5 : ℝ) * ω (16 / 5 : ℝ) ≤ (16 / 5 : ℝ) * (5617801 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `161/50`. -/

private theorem bnd_11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (161 / 50 : ℝ) ≤ (112329 / 200000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (16 / 5 : ℝ) (161 / 50 : ℝ), ω (t - 1) ≤ (540023 / 1000000 : ℝ) := by
    intro t ht
    exact capA_10 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (16 / 5 : ℝ)) (u := (161 / 50 : ℝ)) (B := (5617801 / 10000000 : ℝ)) (C := (540023 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_10 hω) hd
  have hm : (161 / 50 : ℝ) * ω (161 / 50 : ℝ) ≤ (161 / 50 : ℝ) * (112329 / 200000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `81/25`. -/

private theorem bnd_12 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (81 / 25 : ℝ) ≤ (2807633 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (161 / 50 : ℝ) (81 / 25 : ℝ), ω (t - 1) ≤ (1084921 / 2000000 : ℝ) := by
    intro t ht
    exact capA_11 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (161 / 50 : ℝ)) (u := (81 / 25 : ℝ)) (B := (112329 / 200000 : ℝ)) (C := (1084921 / 2000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_11 hω) hd
  have hm : (81 / 25 : ℝ) * ω (81 / 25 : ℝ) ≤ (81 / 25 : ℝ) * (2807633 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `163/50`. -/

private theorem bnd_13 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (163 / 50 : ℝ) ≤ (5614237 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (81 / 25 : ℝ) (163 / 50 : ℝ), ω (t - 1) ≤ (5447397 / 10000000 : ℝ) := by
    intro t ht
    exact capA_12 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (81 / 25 : ℝ)) (u := (163 / 50 : ℝ)) (B := (2807633 / 5000000 : ℝ)) (C := (5447397 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_12 hω) hd
  have hm : (163 / 50 : ℝ) * ω (163 / 50 : ℝ) ≤ (163 / 50 : ℝ) * (5614237 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `82/25`. -/

private theorem bnd_14 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (82 / 25 : ℝ) ≤ (112267 / 200000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (163 / 50 : ℝ) (82 / 25 : ℝ), ω (t - 1) ≤ (1093737 / 2000000 : ℝ) := by
    intro t ht
    exact capA_13 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (163 / 50 : ℝ)) (u := (82 / 25 : ℝ)) (B := (5614237 / 10000000 : ℝ)) (C := (1093737 / 2000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_13 hω) hd
  have hm : (82 / 25 : ℝ) * ω (82 / 25 : ℝ) ≤ (82 / 25 : ℝ) * (112267 / 200000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `33/10`. -/

private theorem bnd_15 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (33 / 10 : ℝ) ≤ (2806297 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (82 / 25 : ℝ) (33 / 10 : ℝ), ω (t - 1) ≤ (5488541 / 10000000 : ℝ) := by
    intro t ht
    exact capA_14 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (82 / 25 : ℝ)) (u := (33 / 10 : ℝ)) (B := (112267 / 200000 : ℝ)) (C := (5488541 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_14 hω) hd
  have hm : (33 / 10 : ℝ) * ω (33 / 10 : ℝ) ≤ (33 / 10 : ℝ) * (2806297 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `83/25`. -/

private theorem bnd_16 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (83 / 25 : ℝ) ≤ (5611959 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (33 / 10 : ℝ) (83 / 25 : ℝ), ω (t - 1) ≤ (2753517 / 5000000 : ℝ) := by
    intro t ht
    exact capA_15 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (33 / 10 : ℝ)) (u := (83 / 25 : ℝ)) (B := (2806297 / 5000000 : ℝ)) (C := (2753517 / 5000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_15 hω) hd
  have hm : (83 / 25 : ℝ) * ω (83 / 25 : ℝ) ≤ (83 / 25 : ℝ) * (5611959 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `167/50`. -/

private theorem bnd_17 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (167 / 50 : ℝ) ≤ (2805717 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (83 / 25 : ℝ) (167 / 50 : ℝ), ω (t - 1) ≤ (552423 / 1000000 : ℝ) := by
    intro t ht
    exact capA_16 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (83 / 25 : ℝ)) (u := (167 / 50 : ℝ)) (B := (5611959 / 10000000 : ℝ)) (C := (552423 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_16 hω) hd
  have hm : (167 / 50 : ℝ) * ω (167 / 50 : ℝ) ≤ (167 / 50 : ℝ) * (2805717 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `84/25`. -/

private theorem bnd_18 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (84 / 25 : ℝ) ≤ (561101 / 1000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (167 / 50 : ℝ) (84 / 25 : ℝ), ω (t - 1) ≤ (554019 / 1000000 : ℝ) := by
    intro t ht
    exact capA_17 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (167 / 50 : ℝ)) (u := (84 / 25 : ℝ)) (B := (2805717 / 5000000 : ℝ)) (C := (554019 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_17 hω) hd
  have hm : (84 / 25 : ℝ) * ω (84 / 25 : ℝ) ≤ (84 / 25 : ℝ) * (561101 / 1000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `169/50`. -/

private theorem bnd_19 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (169 / 50 : ℝ) ≤ (5610679 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (84 / 25 : ℝ) (169 / 50 : ℝ), ω (t - 1) ≤ (5554973 / 10000000 : ℝ) := by
    intro t ht
    exact capA_18 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (84 / 25 : ℝ)) (u := (169 / 50 : ℝ)) (B := (561101 / 1000000 : ℝ)) (C := (5554973 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_18 hω) hd
  have hm : (169 / 50 : ℝ) * ω (169 / 50 : ℝ) ≤ (169 / 50 : ℝ) * (5610679 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `17/5`. -/

private theorem bnd_20 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (17 / 5 : ℝ) ≤ (87663 / 156250 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (169 / 50 : ℝ) (17 / 5 : ℝ), ω (t - 1) ≤ (1113727 / 2000000 : ℝ) := by
    intro t ht
    exact capA_19 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (169 / 50 : ℝ)) (u := (17 / 5 : ℝ)) (B := (5610679 / 10000000 : ℝ)) (C := (1113727 / 2000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_19 hω) hd
  have hm : (17 / 5 : ℝ) * ω (17 / 5 : ℝ) ≤ (17 / 5 : ℝ) * (87663 / 156250 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `171/50`. -/

private theorem bnd_21 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (171 / 50 : ℝ) ≤ (2805131 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (17 / 5 : ℝ) (171 / 50 : ℝ), ω (t - 1) ≤ (5581227 / 10000000 : ℝ) := by
    intro t ht
    exact capA_20 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (17 / 5 : ℝ)) (u := (171 / 50 : ℝ)) (B := (87663 / 156250 : ℝ)) (C := (5581227 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_20 hω) hd
  have hm : (171 / 50 : ℝ) * ω (171 / 50 : ℝ) ≤ (171 / 50 : ℝ) * (2805131 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `86/25`. -/

private theorem bnd_22 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (86 / 25 : ℝ) ≤ (5610161 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (171 / 50 : ℝ) (86 / 25 : ℝ), ω (t - 1) ≤ (6991 / 12500 : ℝ) := by
    intro t ht
    exact capA_21 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (171 / 50 : ℝ)) (u := (86 / 25 : ℝ)) (B := (2805131 / 5000000 : ℝ)) (C := (6991 / 12500 : ℝ))
    (by norm_num) (by norm_num) (bnd_21 hω) hd
  have hm : (86 / 25 : ℝ) * ω (86 / 25 : ℝ) ≤ (86 / 25 : ℝ) * (5610161 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `173/50`. -/

private theorem bnd_23 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (173 / 50 : ℝ) ≤ (2805061 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (86 / 25 : ℝ) (173 / 50 : ℝ), ω (t - 1) ≤ (5603401 / 10000000 : ℝ) := by
    intro t ht
    exact capA_22 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (86 / 25 : ℝ)) (u := (173 / 50 : ℝ)) (B := (5610161 / 10000000 : ℝ)) (C := (5603401 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_22 hω) hd
  have hm : (173 / 50 : ℝ) * ω (173 / 50 : ℝ) ≤ (173 / 50 : ℝ) * (2805061 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `87/25`. -/

private theorem bnd_24 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (87 / 25 : ℝ) ≤ (5610139 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (173 / 50 : ℝ) (87 / 25 : ℝ), ω (t - 1) ≤ (5613073 / 10000000 : ℝ) := by
    intro t ht
    exact capA_23 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (173 / 50 : ℝ)) (u := (87 / 25 : ℝ)) (B := (2805061 / 5000000 : ℝ)) (C := (5613073 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_23 hω) hd
  have hm : (87 / 25 : ℝ) * ω (87 / 25 : ℝ) ≤ (87 / 25 : ℝ) * (5610139 / 10000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The delay chain passes the endpoint `7/2`. -/

private theorem slab_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (3 : ℝ) (151 / 50 : ℝ)) : ω u ≤ (1411 / 2500 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (3 : ℝ) (151 / 50 : ℝ), ω (t - 1) ≤ (315533 / 625000 : ℝ) := by
    intro t ht
    exact capA_0 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (3 : ℝ) u, ω (t - 1) ≤ (315533 / 625000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (3 : ℝ)) (u := u) (B := (1411 / 2500 : ℝ)) (C := (315533 / 625000 : ℝ))
    (by norm_num) hu.1 (bnd_0 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (1411 / 2500 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5640057/10000000` holds on the whole delay step `[151/50, 76/25]`. -/

private theorem slab_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (151 / 50 : ℝ) (76 / 25 : ℝ)) : ω u ≤ (5640057 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (151 / 50 : ℝ) (76 / 25 : ℝ), ω (t - 1) ≤ (254711 / 500000 : ℝ) := by
    intro t ht
    exact capA_1 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (151 / 50 : ℝ) u, ω (t - 1) ≤ (254711 / 500000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (151 / 50 : ℝ)) (u := u) (B := (5640057 / 10000000 : ℝ)) (C := (254711 / 500000 : ℝ))
    (by norm_num) hu.1 (bnd_1 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5640057 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2818233/5000000` holds on the whole delay step `[76/25, 153/50]`. -/

private theorem slab_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (76 / 25 : ℝ) (153 / 50 : ℝ)) : ω u ≤ (2818233 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (76 / 25 : ℝ) (153 / 50 : ℝ), ω (t - 1) ≤ (1284307 / 2500000 : ℝ) := by
    intro t ht
    exact capA_2 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (76 / 25 : ℝ) u, ω (t - 1) ≤ (1284307 / 2500000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (76 / 25 : ℝ)) (u := u) (B := (2818233 / 5000000 : ℝ)) (C := (1284307 / 2500000 : ℝ))
    (by norm_num) hu.1 (bnd_2 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2818233 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `1408301/2500000` holds on the whole delay step `[153/50, 77/25]`. -/

private theorem slab_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (153 / 50 : ℝ) (77 / 25 : ℝ)) : ω u ≤ (1408301 / 2500000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (153 / 50 : ℝ) (77 / 25 : ℝ), ω (t - 1) ≤ (2588849 / 5000000 : ℝ) := by
    intro t ht
    exact capA_3 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (153 / 50 : ℝ) u, ω (t - 1) ≤ (2588849 / 5000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (153 / 50 : ℝ)) (u := u) (B := (1408301 / 2500000 : ℝ)) (C := (2588849 / 5000000 : ℝ))
    (by norm_num) hu.1 (bnd_3 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (1408301 / 2500000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5630247/10000000` holds on the whole delay step `[77/25, 31/10]`. -/

private theorem slab_5 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (77 / 25 : ℝ) (31 / 10 : ℝ)) : ω u ≤ (5630247 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (77 / 25 : ℝ) (31 / 10 : ℝ), ω (t - 1) ≤ (5215763 / 10000000 : ℝ) := by
    intro t ht
    exact capA_4 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (77 / 25 : ℝ) u, ω (t - 1) ≤ (5215763 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (77 / 25 : ℝ)) (u := u) (B := (5630247 / 10000000 : ℝ)) (C := (5215763 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_4 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5630247 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5627573/10000000` holds on the whole delay step `[31/10, 78/25]`. -/

private theorem slab_6 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (31 / 10 : ℝ) (78 / 25 : ℝ)) : ω u ≤ (5627573 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (31 / 10 : ℝ) (78 / 25 : ℝ), ω (t - 1) ≤ (5251551 / 10000000 : ℝ) := by
    intro t ht
    exact capA_5 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (31 / 10 : ℝ) u, ω (t - 1) ≤ (5251551 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (31 / 10 : ℝ)) (u := u) (B := (5627573 / 10000000 : ℝ)) (C := (5251551 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_5 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5627573 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5625163/10000000` holds on the whole delay step `[78/25, 157/50]`. -/

private theorem slab_7 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (78 / 25 : ℝ) (157 / 50 : ℝ)) : ω u ≤ (5625163 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (78 / 25 : ℝ) (157 / 50 : ℝ), ω (t - 1) ≤ (5285179 / 10000000 : ℝ) := by
    intro t ht
    exact capA_6 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (78 / 25 : ℝ) u, ω (t - 1) ≤ (5285179 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (78 / 25 : ℝ)) (u := u) (B := (5625163 / 10000000 : ℝ)) (C := (5285179 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_6 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5625163 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2811499/5000000` holds on the whole delay step `[157/50, 79/25]`. -/

private theorem slab_8 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (157 / 50 : ℝ) (79 / 25 : ℝ)) : ω u ≤ (2811499 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (157 / 50 : ℝ) (79 / 25 : ℝ), ω (t - 1) ≤ (132919 / 250000 : ℝ) := by
    intro t ht
    exact capA_7 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (157 / 50 : ℝ) u, ω (t - 1) ≤ (132919 / 250000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (157 / 50 : ℝ)) (u := u) (B := (2811499 / 5000000 : ℝ)) (C := (132919 / 250000 : ℝ))
    (by norm_num) hu.1 (bnd_7 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2811499 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `281053/500000` holds on the whole delay step `[79/25, 159/50]`. -/

private theorem slab_9 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (79 / 25 : ℝ) (159 / 50 : ℝ)) : ω u ≤ (281053 / 500000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (79 / 25 : ℝ) (159 / 50 : ℝ), ω (t - 1) ≤ (5346397 / 10000000 : ℝ) := by
    intro t ht
    exact capA_8 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (79 / 25 : ℝ) u, ω (t - 1) ≤ (5346397 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (79 / 25 : ℝ)) (u := u) (B := (281053 / 500000 : ℝ)) (C := (5346397 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_8 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (281053 / 500000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5619333/10000000` holds on the whole delay step `[159/50, 16/5]`. -/

private theorem slab_10 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (159 / 50 : ℝ) (16 / 5 : ℝ)) : ω u ≤ (5619333 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (159 / 50 : ℝ) (16 / 5 : ℝ), ω (t - 1) ≤ (5374189 / 10000000 : ℝ) := by
    intro t ht
    exact capA_9 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (159 / 50 : ℝ) u, ω (t - 1) ≤ (5374189 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (159 / 50 : ℝ)) (u := u) (B := (5619333 / 10000000 : ℝ)) (C := (5374189 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_9 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5619333 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5617801/10000000` holds on the whole delay step `[16/5, 161/50]`. -/

private theorem slab_11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (16 / 5 : ℝ) (161 / 50 : ℝ)) : ω u ≤ (5617801 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (16 / 5 : ℝ) (161 / 50 : ℝ), ω (t - 1) ≤ (540023 / 1000000 : ℝ) := by
    intro t ht
    exact capA_10 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (16 / 5 : ℝ) u, ω (t - 1) ≤ (540023 / 1000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (16 / 5 : ℝ)) (u := u) (B := (5617801 / 10000000 : ℝ)) (C := (540023 / 1000000 : ℝ))
    (by norm_num) hu.1 (bnd_10 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5617801 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `112329/200000` holds on the whole delay step `[161/50, 81/25]`. -/

private theorem slab_12 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (161 / 50 : ℝ) (81 / 25 : ℝ)) : ω u ≤ (112329 / 200000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (161 / 50 : ℝ) (81 / 25 : ℝ), ω (t - 1) ≤ (1084921 / 2000000 : ℝ) := by
    intro t ht
    exact capA_11 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (161 / 50 : ℝ) u, ω (t - 1) ≤ (1084921 / 2000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (161 / 50 : ℝ)) (u := u) (B := (112329 / 200000 : ℝ)) (C := (1084921 / 2000000 : ℝ))
    (by norm_num) hu.1 (bnd_11 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (112329 / 200000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2807633/5000000` holds on the whole delay step `[81/25, 163/50]`. -/

private theorem slab_13 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (81 / 25 : ℝ) (163 / 50 : ℝ)) : ω u ≤ (2807633 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (81 / 25 : ℝ) (163 / 50 : ℝ), ω (t - 1) ≤ (5447397 / 10000000 : ℝ) := by
    intro t ht
    exact capA_12 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (81 / 25 : ℝ) u, ω (t - 1) ≤ (5447397 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (81 / 25 : ℝ)) (u := u) (B := (2807633 / 5000000 : ℝ)) (C := (5447397 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_12 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2807633 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5614237/10000000` holds on the whole delay step `[163/50, 82/25]`. -/

private theorem slab_14 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (163 / 50 : ℝ) (82 / 25 : ℝ)) : ω u ≤ (5614237 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (163 / 50 : ℝ) (82 / 25 : ℝ), ω (t - 1) ≤ (1093737 / 2000000 : ℝ) := by
    intro t ht
    exact capA_13 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (163 / 50 : ℝ) u, ω (t - 1) ≤ (1093737 / 2000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (163 / 50 : ℝ)) (u := u) (B := (5614237 / 10000000 : ℝ)) (C := (1093737 / 2000000 : ℝ))
    (by norm_num) hu.1 (bnd_13 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5614237 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `112267/200000` holds on the whole delay step `[82/25, 33/10]`. -/

private theorem slab_15 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (82 / 25 : ℝ) (33 / 10 : ℝ)) : ω u ≤ (112267 / 200000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (82 / 25 : ℝ) (33 / 10 : ℝ), ω (t - 1) ≤ (5488541 / 10000000 : ℝ) := by
    intro t ht
    exact capA_14 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (82 / 25 : ℝ) u, ω (t - 1) ≤ (5488541 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (82 / 25 : ℝ)) (u := u) (B := (112267 / 200000 : ℝ)) (C := (5488541 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_14 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (112267 / 200000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2806297/5000000` holds on the whole delay step `[33/10, 83/25]`. -/

private theorem slab_16 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (33 / 10 : ℝ) (83 / 25 : ℝ)) : ω u ≤ (2806297 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (33 / 10 : ℝ) (83 / 25 : ℝ), ω (t - 1) ≤ (2753517 / 5000000 : ℝ) := by
    intro t ht
    exact capA_15 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (33 / 10 : ℝ) u, ω (t - 1) ≤ (2753517 / 5000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (33 / 10 : ℝ)) (u := u) (B := (2806297 / 5000000 : ℝ)) (C := (2753517 / 5000000 : ℝ))
    (by norm_num) hu.1 (bnd_15 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2806297 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5611959/10000000` holds on the whole delay step `[83/25, 167/50]`. -/

private theorem slab_17 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (83 / 25 : ℝ) (167 / 50 : ℝ)) : ω u ≤ (5611959 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (83 / 25 : ℝ) (167 / 50 : ℝ), ω (t - 1) ≤ (552423 / 1000000 : ℝ) := by
    intro t ht
    exact capA_16 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (83 / 25 : ℝ) u, ω (t - 1) ≤ (552423 / 1000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (83 / 25 : ℝ)) (u := u) (B := (5611959 / 10000000 : ℝ)) (C := (552423 / 1000000 : ℝ))
    (by norm_num) hu.1 (bnd_16 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5611959 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2805717/5000000` holds on the whole delay step `[167/50, 84/25]`. -/

private theorem slab_18 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (167 / 50 : ℝ) (84 / 25 : ℝ)) : ω u ≤ (2805717 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (167 / 50 : ℝ) (84 / 25 : ℝ), ω (t - 1) ≤ (554019 / 1000000 : ℝ) := by
    intro t ht
    exact capA_17 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (167 / 50 : ℝ) u, ω (t - 1) ≤ (554019 / 1000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (167 / 50 : ℝ)) (u := u) (B := (2805717 / 5000000 : ℝ)) (C := (554019 / 1000000 : ℝ))
    (by norm_num) hu.1 (bnd_17 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2805717 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `561101/1000000` holds on the whole delay step `[84/25, 169/50]`. -/

private theorem slab_19 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (84 / 25 : ℝ) (169 / 50 : ℝ)) : ω u ≤ (561101 / 1000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (84 / 25 : ℝ) (169 / 50 : ℝ), ω (t - 1) ≤ (5554973 / 10000000 : ℝ) := by
    intro t ht
    exact capA_18 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (84 / 25 : ℝ) u, ω (t - 1) ≤ (5554973 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (84 / 25 : ℝ)) (u := u) (B := (561101 / 1000000 : ℝ)) (C := (5554973 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_18 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (561101 / 1000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5610679/10000000` holds on the whole delay step `[169/50, 17/5]`. -/

private theorem slab_20 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (169 / 50 : ℝ) (17 / 5 : ℝ)) : ω u ≤ (5610679 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (169 / 50 : ℝ) (17 / 5 : ℝ), ω (t - 1) ≤ (1113727 / 2000000 : ℝ) := by
    intro t ht
    exact capA_19 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (169 / 50 : ℝ) u, ω (t - 1) ≤ (1113727 / 2000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (169 / 50 : ℝ)) (u := u) (B := (5610679 / 10000000 : ℝ)) (C := (1113727 / 2000000 : ℝ))
    (by norm_num) hu.1 (bnd_19 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5610679 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `87663/156250` holds on the whole delay step `[17/5, 171/50]`. -/

private theorem slab_21 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (17 / 5 : ℝ) (171 / 50 : ℝ)) : ω u ≤ (87663 / 156250 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (17 / 5 : ℝ) (171 / 50 : ℝ), ω (t - 1) ≤ (5581227 / 10000000 : ℝ) := by
    intro t ht
    exact capA_20 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (17 / 5 : ℝ) u, ω (t - 1) ≤ (5581227 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (17 / 5 : ℝ)) (u := u) (B := (87663 / 156250 : ℝ)) (C := (5581227 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_20 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (87663 / 156250 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2805131/5000000` holds on the whole delay step `[171/50, 86/25]`. -/

private theorem slab_22 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (171 / 50 : ℝ) (86 / 25 : ℝ)) : ω u ≤ (2805131 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (171 / 50 : ℝ) (86 / 25 : ℝ), ω (t - 1) ≤ (6991 / 12500 : ℝ) := by
    intro t ht
    exact capA_21 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (171 / 50 : ℝ) u, ω (t - 1) ≤ (6991 / 12500 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (171 / 50 : ℝ)) (u := u) (B := (2805131 / 5000000 : ℝ)) (C := (6991 / 12500 : ℝ))
    (by norm_num) hu.1 (bnd_21 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2805131 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5610161/10000000` holds on the whole delay step `[86/25, 173/50]`. -/

private theorem slab_23 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (86 / 25 : ℝ) (173 / 50 : ℝ)) : ω u ≤ (5610161 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (86 / 25 : ℝ) (173 / 50 : ℝ), ω (t - 1) ≤ (5603401 / 10000000 : ℝ) := by
    intro t ht
    exact capA_22 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (86 / 25 : ℝ) u, ω (t - 1) ≤ (5603401 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (86 / 25 : ℝ)) (u := u) (B := (5610161 / 10000000 : ℝ)) (C := (5603401 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_22 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5610161 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `5610139/10000000` holds on the whole delay step `[173/50, 87/25]`. -/

private theorem slab_24 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (173 / 50 : ℝ) (87 / 25 : ℝ)) : ω u ≤ (5610139 / 10000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (173 / 50 : ℝ) (87 / 25 : ℝ), ω (t - 1) ≤ (5613073 / 10000000 : ℝ) := by
    intro t ht
    exact capA_23 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (173 / 50 : ℝ) u, ω (t - 1) ≤ (5613073 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (173 / 50 : ℝ)) (u := u) (B := (2805061 / 5000000 : ℝ)) (C := (5613073 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_23 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (5610139 / 10000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The cap `2805103/5000000` holds on the whole delay step `[87/25, 7/2]`. -/

private theorem slab_25 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Set.Icc (87 / 25 : ℝ) (7 / 2 : ℝ)) : ω u ≤ (2805103 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (87 / 25 : ℝ) (7 / 2 : ℝ), ω (t - 1) ≤ (5621861 / 10000000 : ℝ) := by
    intro t ht
    exact capA_24 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hd' : ∀ t ∈ Set.Icc (87 / 25 : ℝ) u, ω (t - 1) ≤ (5621861 / 10000000 : ℝ) :=
    fun t ht => hd t ⟨ht.1, ht.2.trans hu.2⟩
  have hh := delay_affine_upper hω (a := (87 / 25 : ℝ)) (u := u) (B := (5610139 / 10000000 : ℝ)) (C := (5621861 / 10000000 : ℝ))
    (by norm_num) hu.1 (bnd_24 hω) hd'
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hm : u * ω u ≤ u * (2805103 / 5000000 : ℝ) := by nlinarith [hh, hu.1, hu.2]
  exact le_of_mul_le_mul_left hm hu0

/-- The uniform cap `omega u ≤ 5624/10000` from `3.14` on. -/

private theorem mc32 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (32 / 10 : ℝ) ≤ u) : ω u ≤ (5618 / 10000 : ℝ) := by
  by_cases h : u ≤ (7 / 2 : ℝ)
  · rcases le_total u (161 / 50 : ℝ) with h1 | h1
    · exact (slab_11 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (81 / 25 : ℝ) with h1 | h1
    · exact (slab_12 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (163 / 50 : ℝ) with h1 | h1
    · exact (slab_13 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (82 / 25 : ℝ) with h1 | h1
    · exact (slab_14 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (33 / 10 : ℝ) with h1 | h1
    · exact (slab_15 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (83 / 25 : ℝ) with h1 | h1
    · exact (slab_16 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (167 / 50 : ℝ) with h1 | h1
    · exact (slab_17 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (84 / 25 : ℝ) with h1 | h1
    · exact (slab_18 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (169 / 50 : ℝ) with h1 | h1
    · exact (slab_19 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (17 / 5 : ℝ) with h1 | h1
    · exact (slab_20 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (171 / 50 : ℝ) with h1 | h1
    · exact (slab_21 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (86 / 25 : ℝ) with h1 | h1
    · exact (slab_22 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (173 / 50 : ℝ) with h1 | h1
    · exact (slab_23 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (87 / 25 : ℝ) with h1 | h1
    · exact (slab_24 hω ⟨by linarith, h1⟩).trans (by norm_num)
    · exact (slab_25 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact buchstab_le_5618 hω (le_of_not_ge h)

private theorem ord_integral_fin_one {g : ℝ → ℝ} :
    (∫ y : Fin 1 → ℝ, g (y 0)) = ∫ t : ℝ, g t := by
  have h := integral_fin_nat_prod_volume_eq_prod (n := 1) (E := fun _ : Fin 1 => ℝ)
    (f := fun _ t => g t)
  simpa using h

/-- A set integral over `Fin 1` of a function of the single coordinate. -/

private theorem ord_fin_one_setIntegral {g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ y : Fin 1 → ℝ in {y : Fin 1 → ℝ | y 0 ∈ s}, g (y 0)) = ∫ t in s, g t := by
  have hm : MeasurableSet {y : Fin 1 → ℝ | y 0 ∈ s} :=
    hs.preimage (measurable_pi_apply (0 : Fin 1))
  rw [← MeasureTheory.integral_indicator hm, ← MeasureTheory.integral_indicator hs]
  have he : (fun y : Fin 1 → ℝ =>
        {y : Fin 1 → ℝ | y 0 ∈ s}.indicator (fun y : Fin 1 → ℝ => g (y 0)) y)
      = fun y : Fin 1 → ℝ => s.indicator g (y 0) := rfl
  rw [he, ord_integral_fin_one]

/-- Peeling the ordered pair: `∫_{l ≤ y0 ≤ y1 ≤ H} F (y 1) / (y 0 * y 1 ^ 2)`. -/

private theorem ord_peel_pair {F : ℝ → ℝ} {l H : ℝ} (hl : 0 < l) (hlH : l ≤ H)
    (hF : ContinuousOn F (Set.Icc l H)) :
    (∫ y in domain (fun _ : Fin 2 => l) (fun _ => H), F (y 1) / (y 0 * (y 1) ^ 2))
      = ∫ v in l..H, F v * Real.log (v / l) / v ^ 2 := by
  have hD : MeasurableSet (domain (fun _ : Fin 2 => l) (fun _ => H)) :=
    (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
  have hc : ContinuousOn (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2))
      (domain (fun _ : Fin 2 => l) (fun _ => H)) := by
    refine ContinuousOn.div ?_ (by fun_prop) ?_
    · exact hF.comp (by fun_prop) (fun y hy => ⟨(hy.2 1).1, (hy.2 1).2⟩)
    · intro y hy
      have h0 : 0 < y 0 := hl.trans_le (hy.2 0).1
      have h1 : 0 < y 1 := hl.trans_le (hy.2 1).1
      exact (mul_pos h0 (pow_pos h1 2)).ne'
  have hfi : IntegrableOn (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2))
      (domain (fun _ : Fin 2 => l) (fun _ => H)) volume :=
    ContinuousOn.integrableOn_compact (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _) hc
  rw [← integral_indicator hD]
  rw [Task562.integral_last _ (hfi.integrable_indicator hD)]
  have hinner (u : ℝ) :
      (∫ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => l) (fun _ => H)).indicator
          (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2)) (Fin.snoc y u))
        = (Icc l H).indicator (fun u => F u * Real.log (u / l) / u ^ 2) u := by
    by_cases hu : u ∈ Icc l H
    · have hfun : (fun y : Fin 1 → ℝ => (domain (fun _ : Fin 2 => l) (fun _ => H)).indicator
            (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2)) (Fin.snoc y u))
          = (domain (fun _ : Fin 1 => l) (fun _ => u)).indicator
            (fun y : Fin 1 → ℝ => F u / (u ^ 2 * y 0)) := by
        funext y
        by_cases hy : y ∈ domain (fun _ : Fin 1 => l) (fun _ => u)
        · rw [indicator_of_mem ((Task562.domain_snoc hu y).mpr hy), indicator_of_mem hy]
          have hlast : (Fin.snoc y u : Fin 2 → ℝ) (1 : Fin 2) = u := by simp [Fin.snoc]
          have hcast : (Fin.snoc y u : Fin 2 → ℝ) (0 : Fin 2) = y 0 := by simp [Fin.snoc]
          rw [hlast, hcast]
          ring
        · rw [indicator_of_notMem (fun h => hy ((Task562.domain_snoc hu y).mp h)), indicator_of_notMem hy]
      rw [hfun]
      have hD1 : MeasurableSet (domain (fun _ : Fin 1 => l) (fun _ => u)) :=
        (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
      rw [integral_indicator hD1]
      have hset : domain (fun _ : Fin 1 => l) (fun _ => u)
          = {y : Fin 1 → ℝ | y 0 ∈ Set.Icc l u} := by
        ext y
        constructor
        · intro hy; exact ⟨(hy.2 0).1, (hy.2 0).2⟩
        · intro hy
          refine ⟨?_, ?_⟩
          · intro i j hij
            fin_cases i
            fin_cases j
            simp
          · intro j; fin_cases j; exact hy
      rw [hset]
      have hstep : (∫ y : Fin 1 → ℝ in {y : Fin 1 → ℝ | y 0 ∈ Set.Icc l u},
            F u / (u ^ 2 * y 0)) = F u * Real.log (u / l) / u ^ 2 := by
        have hstep0 := ord_fin_one_setIntegral (g := fun t => F u / (u ^ 2 * t))
          (s := Set.Icc l u) measurableSet_Icc
        rw [hstep0, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1]
        rw [show (fun t => F u / (u ^ 2 * t)) = fun t => (F u / u ^ 2) * t⁻¹ by
          funext t; ring]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hl (hl.trans_le hu.1)]
        field_simp
      rw [hstep]
      exact (indicator_of_mem hu (f := fun u => F u * Real.log (u / l) / u ^ 2)).symm
    · have hz : ∀ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => l) (fun _ => H)).indicator
          (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2)) (Fin.snoc y u) = 0 := by
        intro y
        exact Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => l) (fun _ => H))
          (f := fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2))
          (fun h => by
            have h1 : (Fin.snoc y u : Fin 2 → ℝ) (1 : Fin 2) = u := by simp [Fin.snoc]
            have h2 := h.2 1
            rw [h1] at h2
            exact hu h2)
      have hz' : (∫ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => l) (fun _ => H)).indicator
          (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2)) (Fin.snoc y u)) = 0 := by
        have hfun0 : (fun y : Fin 1 → ℝ => (domain (fun _ : Fin 2 => l) (fun _ => H)).indicator
            (fun y : Fin 2 → ℝ => F (y 1) / (y 0 * (y 1) ^ 2)) (Fin.snoc y u)) = fun _ => (0 : ℝ) :=
          funext hz
        simp only [hfun0, Pi.zero_apply, integral_zero]
      rw [hz']
      exact (Set.indicator_of_notMem (s := Set.Icc l H) hu
        (fun u => F u * Real.log (u / l) / u ^ 2)).symm
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlH]




/-- Splitting the last coordinate of a product of an ordered pair with an interval. -/

private theorem ord_cap_formula {ω : ℝ → ℝ} (hω : IsBuchstab ω) {A C : ℝ}
    (hA : (2763 / 1000 : ℝ) ≤ A) (hC1 : 1 / (A - 1) ≤ C) (hC3 : (5644 / 10000 : ℝ) ≤ C)
    (hC2 : 1 + Real.log (A - 1) ≤ C * A) {u : ℝ} (hu : A ≤ u) : ω u ≤ C := by
  by_cases h : u ≤ 3
  · have hu2 : 2 ≤ u := by linarith
    rw [Wu04Buchstab.formula_two_three hω ⟨hu2, h⟩, div_le_iff₀ (by linarith)]
    have hpos : 0 < A - 1 := by linarith
    have hs : 0 < u - 1 := by linarith
    have hlog : Real.log (u - 1) ≤ Real.log (A - 1) + (u - A) / (A - 1) := by
      have h1 : Real.log ((u - 1) / (A - 1)) ≤ (u - 1) / (A - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hs hpos)
      rw [Real.log_div hs.ne' hpos.ne'] at h1
      have he : (u - 1) / (A - 1) - 1 = (u - A) / (A - 1) := by
        field_simp
        ring
      linarith [he]
    have hstep : (u - A) / (A - 1) ≤ (u - A) * C := by
      have h1 : 0 ≤ u - A := by linarith
      have h2 := mul_le_mul_of_nonneg_left hC1 h1
      calc (u - A) / (A - 1) = (u - A) * (1 / (A - 1)) := by ring
        _ ≤ (u - A) * C := h2
    nlinarith [hlog, hstep, hC2]
  · exact (buchstab_le_5644 hω (le_of_not_ge h)).trans hC3

/-- `omega` is at most `56715/100000` from `277/100` on. -/

private theorem ord_cap_277 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (277 / 100 : ℝ) ≤ u) : ω u ≤ (56715 / 100000 : ℝ) := by
  have hlog : Real.log ((177 : ℝ) / 100) ≤ (570980 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((177 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (277 / 100 : ℝ) - 1 = 177 / 100 := by norm_num
  refine ord_cap_formula hω (A := (277 / 100 : ℝ)) (C := (56715 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56711/100000` from `279/100` on. -/

private theorem ord_cap_289 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (289 / 100 : ℝ) ≤ u) : ω u ≤ (56629 / 100000 : ℝ) := by
  have hlog : Real.log ((189 : ℝ) / 100) ≤ (636577 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((189 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (289 / 100 : ℝ) - 1 = 189 / 100 := by norm_num
  refine ord_cap_formula hω (A := (289 / 100 : ℝ)) (C := (56629 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56602/100000` from `291/100` on. -/

private theorem m1_cap_32 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (32 / 10 : ℝ) ≤ u) : ω u ≤ (5618 / 10000 : ℝ) := by
  by_cases h : u ≤ (7 / 2 : ℝ)
  · rcases le_total u (161 / 50 : ℝ) with h1 | h1
    · exact (slab_11 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (81 / 25 : ℝ) with h1 | h1
    · exact (slab_12 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (163 / 50 : ℝ) with h1 | h1
    · exact (slab_13 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (82 / 25 : ℝ) with h1 | h1
    · exact (slab_14 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (33 / 10 : ℝ) with h1 | h1
    · exact (slab_15 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (83 / 25 : ℝ) with h1 | h1
    · exact (slab_16 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (167 / 50 : ℝ) with h1 | h1
    · exact (slab_17 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (84 / 25 : ℝ) with h1 | h1
    · exact (slab_18 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (169 / 50 : ℝ) with h1 | h1
    · exact (slab_19 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (17 / 5 : ℝ) with h1 | h1
    · exact (slab_20 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (171 / 50 : ℝ) with h1 | h1
    · exact (slab_21 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (86 / 25 : ℝ) with h1 | h1
    · exact (slab_22 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (173 / 50 : ℝ) with h1 | h1
    · exact (slab_23 hω ⟨by linarith, h1⟩).trans (by norm_num)
    rcases le_total u (87 / 25 : ℝ) with h1 | h1
    · exact (slab_24 hω ⟨by linarith, h1⟩).trans (by norm_num)
    · exact (slab_25 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact buchstab_le_5618 hω (le_of_not_ge h)

/-- `omega` is at most `5619333 / 10000000` from `159 / 50` on. -/

private theorem m1_cap_318 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (159 / 50 : ℝ) ≤ u) : ω u ≤ (5619333 / 10000000 : ℝ) := by
  by_cases h : u ≤ (16 / 5 : ℝ)
  · exact (slab_10 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc32 (u := u) hω (by linarith)).trans (by norm_num)

/-- `omega` is at most `562106 / 1000000` from `79 / 25` on. -/

private theorem m1_cap_316 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (79 / 25 : ℝ) ≤ u) : ω u ≤ (562106 / 1000000 : ℝ) := by
  by_cases h : u ≤ (159 / 50 : ℝ)
  · exact (slab_9 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_318 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `2811499 / 5000000` from `157 / 50` on. -/

private theorem m1_cap_314 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (157 / 50 : ℝ) ≤ u) : ω u ≤ (2811499 / 5000000 : ℝ) := by
  by_cases h : u ≤ (79 / 25 : ℝ)
  · exact (slab_8 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_316 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5625163 / 10000000` from `78 / 25` on. -/

private theorem m1_cap_312 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (78 / 25 : ℝ) ≤ u) : ω u ≤ (5625163 / 10000000 : ℝ) := by
  by_cases h : u ≤ (157 / 50 : ℝ)
  · exact (slab_7 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_314 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5627573 / 10000000` from `31 / 10` on. -/

private theorem m1_cap_31 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (31 / 10 : ℝ) ≤ u) : ω u ≤ (5627573 / 10000000 : ℝ) := by
  by_cases h : u ≤ (78 / 25 : ℝ)
  · exact (slab_6 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_312 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5630247 / 10000000` from `77 / 25` on. -/

private theorem m1_cap_308 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (77 / 25 : ℝ) ≤ u) : ω u ≤ (5630247 / 10000000 : ℝ) := by
  by_cases h : u ≤ (31 / 10 : ℝ)
  · exact (slab_5 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_31 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5633204 / 10000000` from `153 / 50` on. -/

private theorem m1_cap_306 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (153 / 50 : ℝ) ≤ u) : ω u ≤ (5633204 / 10000000 : ℝ) := by
  by_cases h : u ≤ (77 / 25 : ℝ)
  · exact (slab_4 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_308 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5636466 / 10000000` from `76 / 25` on. -/

private theorem m1_cap_304 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (76 / 25 : ℝ) ≤ u) : ω u ≤ (5636466 / 10000000 : ℝ) := by
  by_cases h : u ≤ (153 / 50 : ℝ)
  · exact (slab_3 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_306 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `5640057 / 10000000` from `151 / 50` on. -/

private theorem m1_cap_302 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (151 / 50 : ℝ) ≤ u) : ω u ≤ (5640057 / 10000000 : ℝ) := by
  by_cases h : u ≤ (76 / 25 : ℝ)
  · exact (slab_2 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_304 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `1411 / 2500` from `3` on. -/

private theorem m1_cap_30 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (3 : ℝ) ≤ u) : ω u ≤ (1411 / 2500 : ℝ) := by
  by_cases h : u ≤ (151 / 50 : ℝ)
  · exact (slab_1 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (m1_cap_302 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `566/1000` from `22799333/7766000` on, from the formula on `2` to `3`. -/

private theorem n9_log_integral {l w : ℝ} (hl : 0 < l) (hlw : l ≤ w) :
    (∫ v in l..w, Real.log (v / l) / v ^ 2) = 1 / l - (Real.log (w / l) + 1) / w := by
  have hne : ∀ v ∈ Set.uIcc l w, v ≠ 0 := by
    intro v hv
    rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (lt_of_lt_of_le hl h1).ne'
    · exact (lt_of_lt_of_le (hl.trans_le hlw) h1).ne'
  have hderiv : ∀ v ∈ Set.uIcc l w,
      HasDerivAt (fun v : ℝ => -(Real.log (v / l) + 1) / v) (Real.log (v / l) / v ^ 2) v := by
    intro v hv
    have hv0 : v ≠ 0 := hne v hv
    have hin : HasDerivAt (fun v : ℝ => v / l) (1 / l) v := by
      simpa using (hasDerivAt_id v).div_const l
    have hlog : HasDerivAt (fun v : ℝ => Real.log (v / l)) (1 / v) v := by
      have h := (Real.hasDerivAt_log (div_ne_zero hv0 hl.ne')).comp v hin
      have h3 : (v / l)⁻¹ * (1 / l) = 1 / v := by field_simp
      rw [h3] at h
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun v : ℝ => -(Real.log (v / l) + 1)) (-(1 / v)) v :=
      (hlog.add_const 1).neg
    have hid : HasDerivAt (fun v : ℝ => v) 1 v := hasDerivAt_id v
    have h3 := h2.div hid hv0
    convert h3 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun v : ℝ => Real.log (v / l) / v ^ 2) (Set.uIcc l w) := by
    have hc1 : ContinuousOn (fun v : ℝ => Real.log (v / l)) (Set.uIcc l w) :=
      Real.continuousOn_log.comp (by fun_prop) (fun v hv => div_ne_zero (hne v hv) hl.ne')
    exact hc1.div (by fun_prop) (fun v hv => pow_ne_zero 2 (hne v hv))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hl1 : Real.log (l / l) = 0 := by rw [div_self hl.ne', Real.log_one]
  rw [h, hl1]
  field_simp
  ring

/-- The reciprocal mass of the ordered pair `l ≤ y 0 ≤ y 1 ≤ w`. -/

private theorem n9_pair_mass {l w : ℝ} (hl : 0 < l) (hlw : l ≤ w) :
    (∫ y in domain (fun _ : Fin 2 => l) (fun _ : Fin 2 => w),
        1 / (y 0 * (y 1) ^ 2)) = 1 / l - (Real.log (w / l) + 1) / w := by
  have h := ord_peel_pair (F := fun _ => (1 : ℝ)) hl hlw continuousOn_const
  simp only [one_mul] at h
  rw [h]
  exact n9_log_integral hl hlw

/-- `u ↦ log (u / l) / l + (log (u / l) + 2) / u` is an antiderivative of `G u / u`. -/

private theorem n9_anti {l a : ℝ} (hl : 0 < l) (hla : l ≤ a) :
    (∫ u in l..a, u⁻¹ * (l⁻¹ - (Real.log (u / l) + 1) * u⁻¹))
      = (Real.log (a / l) * l⁻¹ + (Real.log (a / l) + 2) * a⁻¹) - 2 * l⁻¹ := by
  have hne : ∀ u ∈ Set.uIcc l a, u ≠ 0 := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (lt_of_lt_of_le hl h1).ne'
    · exact (lt_of_lt_of_le (hl.trans_le hla) h1).ne'
  have hderiv : ∀ u ∈ Set.uIcc l a,
      HasDerivAt (fun u : ℝ => Real.log (u / l) * l⁻¹ + (Real.log (u / l) + 2) * u⁻¹)
        (u⁻¹ * (l⁻¹ - (Real.log (u / l) + 1) * u⁻¹)) u := by
    intro u hu
    have hu0 : u ≠ 0 := hne u hu
    have hin : HasDerivAt (fun u : ℝ => u / l) (1 / l) u := by
      simpa using (hasDerivAt_id u).div_const l
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u / l)) (1 / u) u := by
      have h := (Real.hasDerivAt_log (div_ne_zero hu0 hl.ne')).comp u hin
      have h3 : (u / l)⁻¹ * (1 / l) = 1 / u := by field_simp
      rw [h3] at h
      simpa [Function.comp_def] using h
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
    have h1 : HasDerivAt (fun u : ℝ => Real.log (u / l) * l⁻¹) ((1/u) * l⁻¹) u :=
      hlog.mul_const l⁻¹
    have h2 : HasDerivAt (fun u : ℝ => (Real.log (u / l) + 2) * u⁻¹)
        ((1/u) * u⁻¹ + (Real.log (u / l) + 2) * (-(u ^ 2)⁻¹)) u :=
      (hlog.add_const 2).mul hinv
    have h3 := h1.add h2
    convert h3 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun u : ℝ => u⁻¹ * (l⁻¹ - (Real.log (u / l) + 1) * u⁻¹))
      (Set.uIcc l a) := by
    have hc1 : ContinuousOn (fun u : ℝ => Real.log (u / l)) (Set.uIcc l a) :=
      Real.continuousOn_log.comp (by fun_prop) (fun u hu => div_ne_zero (hne u hu) hl.ne')
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuousOn_const.sub (ContinuousOn.mul (hc1.add continuousOn_const) (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [h]
  have hl1 : Real.log (l / l) = 0 := by rw [div_self hl.ne', Real.log_one]
  rw [hl1]
  norm_num


/-- The reciprocal mass of the prefix `{x 1 ≤ a}` in the symmetric ordered cell. -/

private theorem n9_prefix {a : ℝ} (hla : (100 / 353 : ℝ) ≤ a) (haH : a ≤ (25 / 61 : ℝ)) :
    (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)),
        ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
      = Real.log (a / (100 / 353)) / (100 / 353) + (Real.log (a / (100 / 353)) + 2) / a
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (a / (100 / 353)) + 1) / a)
            * Real.log ((25 / 61) / a) := by
  have hl : (0 : ℝ) < 100 / 353 := by norm_num
  have hlH : (100 / 353 : ℝ) ≤ 25 / 61 := by norm_num
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hl hla
  have hD3 : MeasurableSet (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) :=
    (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
  have hS : MeasurableSet {x : Fin 3 → ℝ | x 1 ≤ a} :=
    measurableSet_le (measurable_pi_apply (1 : Fin 3)) measurable_const
  have hKc : ContinuousOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have hp : ∀ j : Fin 3, 0 < x j := fun j => hl.trans_le (hx.2 j).1
    exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hKi : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    hKc.integrableOn_compact (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _)
  have hInnerEq : ∀ u : ℝ, (∫ y : Fin 2 → ℝ,
        (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))).indicator
          (fun x : Fin 3 → ℝ =>
            ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
          (Fin.snoc y u))
      = (Set.Icc (100 / 353 : ℝ) (25 / 61 : ℝ)).indicator
          (fun u : ℝ => (1 / u) * (1 / (100 / 353) -
            (Real.log (min u a / (100 / 353)) + 1) / min u a)) u := by
    intro u
    by_cases hu : u ∈ Set.Icc (100 / 353 : ℝ) (25 / 61 : ℝ)
    · have hfun : (fun y : Fin 2 → ℝ =>
          (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))).indicator
            (fun x : Fin 3 → ℝ =>
              ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
            (Fin.snoc y u))
          = (domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => u)).indicator
              (fun y : Fin 2 → ℝ => (1 / u) *
                (({y : Fin 2 → ℝ | y 1 ≤ a}).indicator (fun y => 1 / (y 0 * (y 1) ^ 2)) y)) := by
        funext y
        by_cases hy : y ∈ domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => u)
        · have hmem : Fin.snoc y u ∈ domain (fun _ : Fin 3 => (100 / 353 : ℝ))
              (fun _ : Fin 3 => (25 / 61 : ℝ)) :=
            (LeanLab.ChenDoubleSieve.Task562.domain_snoc hu y).mpr hy
          have h1 : (Fin.snoc y u : Fin 3 → ℝ) 1 = y 1 := by simp [Fin.snoc]
          have hprod : (∏ j : Fin 3, (Fin.snoc y u) j) = y 0 * y 1 * u := by
            rw [Fin.prod_univ_three]
            simp [Fin.snoc]
          rw [Set.indicator_of_mem (s := domain (fun _ : Fin 3 => (100 / 353 : ℝ))
            (fun _ : Fin 3 => (25 / 61 : ℝ))) hmem]
          rw [Set.indicator_of_mem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
            (fun _ : Fin 2 => u)) hy]
          by_cases h1a : y 1 ≤ a
          · have hs : (Fin.snoc y u : Fin 3 → ℝ) 1 ≤ a := by rw [h1]; exact h1a
            rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ≤ a}) hs,
              Set.indicator_of_mem (s := {y : Fin 2 → ℝ | y 1 ≤ a})
                (f := fun y => 1 / (y 0 * (y 1) ^ 2)) h1a]
            rw [hprod, h1]
            field_simp
          · have hs : ¬ ((Fin.snoc y u : Fin 3 → ℝ) 1 ≤ a) := by rw [h1]; exact h1a
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ≤ a}) hs,
              Set.indicator_of_notMem (s := {y : Fin 2 → ℝ | y 1 ≤ a})
                (f := fun y => 1 / (y 0 * (y 1) ^ 2)) h1a]
            simp
        · have hmem : Fin.snoc y u ∉ domain (fun _ : Fin 3 => (100 / 353 : ℝ))
              (fun _ : Fin 3 => (25 / 61 : ℝ)) :=
            fun h => hy ((LeanLab.ChenDoubleSieve.Task562.domain_snoc hu y).mp h)
          rw [Set.indicator_of_notMem (s := domain (fun _ : Fin 3 => (100 / 353 : ℝ))
            (fun _ : Fin 3 => (25 / 61 : ℝ))) hmem,
            Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
              (fun _ : Fin 2 => u)) hy]
      rw [hfun]
      have hDu : MeasurableSet (domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => u)) :=
        (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
      rw [integral_indicator hDu, MeasureTheory.integral_const_mul]
      have hpt : (fun y : Fin 2 → ℝ =>
            (domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => u)).indicator
              (fun y : Fin 2 → ℝ =>
                ({y : Fin 2 → ℝ | y 1 ≤ a}).indicator (fun y => 1 / (y 0 * (y 1) ^ 2)) y) y)
          = (fun y : Fin 2 → ℝ =>
            (domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => min u a)).indicator
              (fun y => 1 / (y 0 * (y 1) ^ 2)) y) := by
        funext y
        by_cases hy : y ∈ domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => u)
        · rw [Set.indicator_of_mem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
            (fun _ : Fin 2 => u)) hy]
          by_cases h1a : y 1 ≤ a
          · have hmem : y ∈ domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => min u a) := by
              refine ⟨hy.1, fun j => ⟨(hy.2 j).1, ?_⟩⟩
              have hja : y j ≤ a := by
                fin_cases j
                · exact le_trans (hy.1 (show (0 : Fin 2) ≤ 1 by decide)) h1a
                · exact h1a
              exact le_min (hy.2 j).2 hja
            rw [Set.indicator_of_mem (s := {y : Fin 2 → ℝ | y 1 ≤ a}) h1a,
              Set.indicator_of_mem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
                (fun _ : Fin 2 => min u a)) hmem]
          · have hmem : y ∉ domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => min u a) := by
              intro hh
              exact h1a (le_trans (hh.2 1).2 (min_le_right _ _))
            rw [Set.indicator_of_notMem (s := {y : Fin 2 → ℝ | y 1 ≤ a}) h1a,
              Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
                (fun _ : Fin 2 => min u a)) hmem]
        · have hmem : y ∉ domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => min u a) := by
            intro hh
            exact hy ⟨hh.1, fun j => ⟨(hh.2 j).1, le_trans (hh.2 j).2 (min_le_left _ _)⟩⟩
          rw [Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
            (fun _ : Fin 2 => u)) hy,
            Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => (100 / 353 : ℝ))
              (fun _ : Fin 2 => min u a)) hmem]
      have hDm : MeasurableSet (domain (fun _ : Fin 2 => (100 / 353 : ℝ)) (fun _ : Fin 2 => min u a)) :=
        (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
      rw [← integral_indicator hDu, hpt, integral_indicator hDm]
      rw [n9_pair_mass hl (le_min hu.1 hla)]
      rw [Set.indicator_of_mem (s := Set.Icc (100 / 353 : ℝ) (25 / 61 : ℝ)) hu]
    · rw [Set.indicator_of_notMem (s := Set.Icc (100 / 353 : ℝ) (25 / 61 : ℝ)) hu]
      have hzero : ∀ y : Fin 2 → ℝ,
          (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))).indicator
            (fun x : Fin 3 → ℝ =>
              ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
            (Fin.snoc y u) = 0 := by
        intro y
        exact Set.indicator_of_notMem
          (s := domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)))
          (f := fun x : Fin 3 → ℝ =>
            ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
          (fun hmem => hu (by have hh := hmem.2 (2 : Fin 3); simpa [Fin.snoc] using hh))
      have hf0 : (fun y : Fin 2 → ℝ =>
          (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))).indicator
            (fun x : Fin 3 → ℝ =>
              ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
            (Fin.snoc y u)) = fun _ => (0 : ℝ) := funext hzero
      rw [hf0, integral_zero]
  rw [← integral_indicator hD3]
  rw [LeanLab.ChenDoubleSieve.Task562.integral_last
    (f := fun x : Fin 3 → ℝ =>
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))).indicator
        (fun x : Fin 3 → ℝ =>
          ({x : Fin 3 → ℝ | x 1 ≤ a}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x) x)
    ((hKi.indicator hS).integrable_indicator hD3)]
  simp_rw [hInnerEq]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlH]
  have hminpos : ∀ u ∈ Set.uIcc (100 / 353 : ℝ) (25 / 61), (0 : ℝ) < min u a := by
    intro u hu
    refine lt_min ?_ ha0
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  have hminc : ContinuousOn (fun u : ℝ => min u a) (Set.uIcc (100 / 353 : ℝ) (25 / 61)) := by
    fun_prop
  have hcontLH : ContinuousOn (fun u : ℝ => (1 / u) * (1 / (100 / 353) -
      (Real.log (min u a / (100 / 353)) + 1) / min u a)) (Set.uIcc (100 / 353 : ℝ) (25 / 61)) := by
    have hlog : ContinuousOn (fun u : ℝ => Real.log (min u a / (100 / 353)))
        (Set.uIcc (100 / 353 : ℝ) (25 / 61)) :=
      Real.continuousOn_log.comp (hminc.div_const _)
        (fun u hu => (div_pos (hminpos u hu) hl).ne')
    exact ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id
        (fun u hu => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 100/353) (by
          rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith
          · linarith)).ne'))
      (ContinuousOn.sub continuousOn_const (ContinuousOn.div (hlog.add continuousOn_const)
        hminc (fun u hu => (hminpos u hu).ne')))
  have hsub1 : Set.uIcc (100 / 353 : ℝ) a ⊆ Set.uIcc (100 / 353 : ℝ) (25 / 61) := by
    rw [Set.uIcc_of_le hla, Set.uIcc_of_le hlH]
    exact Set.Icc_subset_Icc le_rfl haH
  have hsub2 : Set.uIcc a (25 / 61 : ℝ) ⊆ Set.uIcc (100 / 353 : ℝ) (25 / 61) := by
    rw [Set.uIcc_of_le haH, Set.uIcc_of_le hlH]
    exact Set.Icc_subset_Icc hla le_rfl
  have hII1 : IntervalIntegrable (fun u : ℝ => (1 / u) * (1 / (100 / 353) -
      (Real.log (min u a / (100 / 353)) + 1) / min u a)) volume (100 / 353) a :=
    (hcontLH.mono hsub1).intervalIntegrable
  have hII2 : IntervalIntegrable (fun u : ℝ => (1 / u) * (1 / (100 / 353) -
      (Real.log (min u a / (100 / 353)) + 1) / min u a)) volume a (25 / 61) :=
    (hcontLH.mono hsub2).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hII1 hII2
  rw [← hsplit]
  have e1 : (∫ u in (100 / 353 : ℝ)..a, (1 / u) * (1 / (100 / 353) -
      (Real.log (min u a / (100 / 353)) + 1) / min u a))
      = ∫ u in (100 / 353 : ℝ)..a,
          u⁻¹ * ((100 / 353 : ℝ)⁻¹ - (Real.log (u / (100 / 353)) + 1) * u⁻¹) := by
    apply intervalIntegral.integral_congr
    intro u hu
    show (1 / u) * (1 / (100 / 353) - (Real.log (min u a / (100 / 353)) + 1) / min u a)
      = u⁻¹ * ((100 / 353 : ℝ)⁻¹ - (Real.log (u / (100 / 353)) + 1) * u⁻¹)
    rw [Set.uIcc_of_le hla] at hu
    rw [min_eq_left hu.2]
    ring
  have e2 : (∫ u in a..(25 / 61 : ℝ), (1 / u) * (1 / (100 / 353) -
      (Real.log (min u a / (100 / 353)) + 1) / min u a))
      = (1 / (100 / 353) - (Real.log (a / (100 / 353)) + 1) / a) *
          ∫ u in a..(25 / 61 : ℝ), u⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    show (1 / u) * (1 / (100 / 353) - (Real.log (min u a / (100 / 353)) + 1) / min u a)
      = (1 / (100 / 353) - (Real.log (a / (100 / 353)) + 1) / a) * u⁻¹
    rw [Set.uIcc_of_le haH] at hu
    rw [min_eq_right hu.1]
    ring
  rw [e1, e2, n9_anti hl hla]
  have hlogint : (∫ u in a..(25 / 61 : ℝ), u⁻¹) = Real.log ((25 / 61) / a) :=
    integral_inv_of_pos ha0 (ha0.trans_le haH)
  rw [hlogint]
  norm_num
  ring


/-- A cut-off at zero in the second coordinate does not change the prefix mass. -/

private theorem n9_band0 {q : ℝ} (hq' : (100 / 353 : ℝ) ≤ q) (hq : q ≤ (25 / 61 : ℝ)) :
    (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)),
        ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) q}).indicator
          (fun x => 1 / ((∏ j, x j) * x 1)) x)
      = Real.log (q / (100 / 353)) / (100 / 353) + (Real.log (q / (100 / 353)) + 2) / q
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (q / (100 / 353)) + 1) / q)
            * Real.log ((25 / 61) / q) := by
  have hl : (0 : ℝ) < 100 / 353 := by norm_num
  have hD3 : MeasurableSet (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) :=
    (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
  rw [← n9_prefix (a := q) hq' hq]
  refine setIntegral_congr_fun hD3 (fun x hx => ?_)
  have hx1 : (0 : ℝ) < x 1 := hl.trans_le (hx.2 1).1
  by_cases h1a : x 1 ≤ q
  · rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) q}) (a := x)
        (show x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) q} from ⟨hx1, h1a⟩),
      Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ≤ q}) (a := x) (show x 1 ≤ q from h1a)]
  · rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) q}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) q} from fun h => h1a h.2),
      Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ≤ q}) (a := x) (show ¬ (x 1 ≤ q) from h1a)]

/-- The band mass: the mass of `p < x 1 ≤ q` is a difference of two prefix masses. -/

private theorem n9_band {p q : ℝ} (hp : (100 / 353 : ℝ) ≤ p) (hpq : p ≤ q) (hq : q ≤ (25 / 61 : ℝ)) :
    (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)),
        ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q}).indicator
          (fun x => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log (q / (100 / 353)) / (100 / 353) + (Real.log (q / (100 / 353)) + 2) / q
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (q / (100 / 353)) + 1) / q) * Real.log ((25 / 61) / q))
      - (Real.log (p / (100 / 353)) / (100 / 353) + (Real.log (p / (100 / 353)) + 2) / p
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (p / (100 / 353)) + 1) / p) * Real.log ((25 / 61) / p)) := by
  have hl : (0 : ℝ) < 100 / 353 := by norm_num
  have hKc : ContinuousOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have hpp : ∀ j : Fin 3, 0 < x j := fun j => hl.trans_le (hx.2 j).1
    exact (mul_pos (prod_pos fun j _ => hpp j) (hpp 1)).ne'
  have hKi : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    hKc.integrableOn_compact (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _)
  have hSq : MeasurableSet {x : Fin 3 → ℝ | x 1 ≤ q} :=
    measurableSet_le (measurable_pi_apply (1 : Fin 3)) measurable_const
  have hSp : MeasurableSet {x : Fin 3 → ℝ | x 1 ≤ p} :=
    measurableSet_le (measurable_pi_apply (1 : Fin 3)) measurable_const
  have hD3 : MeasurableSet (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) :=
    (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
  rw [show (Real.log (q / (100 / 353)) / (100 / 353) + (Real.log (q / (100 / 353)) + 2) / q
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (q / (100 / 353)) + 1) / q) * Real.log ((25 / 61) / q))
      = (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)),
          ({x : Fin 3 → ℝ | x 1 ≤ q}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
      from (n9_prefix (a := q) (le_trans hp hpq) hq).symm,
    show (Real.log (p / (100 / 353)) / (100 / 353) + (Real.log (p / (100 / 353)) + 2) / p
          - 2 / (100 / 353)
        + (1 / (100 / 353) - (Real.log (p / (100 / 353)) + 1) / p) * Real.log ((25 / 61) / p))
      = (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)),
          ({x : Fin 3 → ℝ | x 1 ≤ p}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x)
      from (n9_prefix (a := p) hp (le_trans hpq hq)).symm]
  have hpt : (fun x : Fin 3 → ℝ => ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q}).indicator
        (fun x => 1 / ((∏ j, x j) * x 1)) x)
      = (fun x : Fin 3 → ℝ => ({x : Fin 3 → ℝ | x 1 ≤ q}).indicator
            (fun x => 1 / ((∏ j, x j) * x 1)) x
          - ({x : Fin 3 → ℝ | x 1 ≤ p}).indicator (fun x => 1 / ((∏ j, x j) * x 1)) x) := by
    funext x
    by_cases h : x 1 ≤ q
    · by_cases h2 : x 1 ≤ p
      · rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q} from fun hh => absurd hh.1 (not_lt.mpr h2)),
          Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ≤ q}) (a := x) (show x 1 ≤ q from h),
          Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ≤ p}) (a := x) (show x 1 ≤ p from h2)]
        simp
      · rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q}) (a := x)
            (show x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q} from ⟨lt_of_not_ge h2, h⟩),
          Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ≤ q}) (a := x) (show x 1 ≤ q from h),
          Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ≤ p}) (a := x) (show ¬ (x 1 ≤ p) from h2)]
        simp
    · have h2 : ¬ (x 1 ≤ p) := fun hh => h (le_trans hh hpq)
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc p q} from fun hh => h hh.2),
        Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ≤ q}) (a := x) (show ¬ (x 1 ≤ q) from h),
        Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ≤ p}) (a := x) h2]
      simp
  rw [hpt, integral_sub (hKi.indicator hSq) (hKi.indicator hSp)]

/-- `omega`-free monotonicity: the prefix mass is increasing in both logarithms. -/

private theorem n9_mass_mono {a La La' Lm Lm' : ℝ} (ha : 0 < a)
    (h1 : La ≤ La') (h2 : Lm ≤ Lm')
    (h3 : 0 ≤ 1 / (100 / 353) + 1 / a - Lm' / a)
    (h4 : 0 ≤ 1 / (100 / 353) - (La' + 1) / a) :
    La / (100 / 353) + (La + 2) / a + (1 / (100 / 353) - (La + 1) / a) * Lm
      ≤ La' / (100 / 353) + (La' + 2) / a + (1 / (100 / 353) - (La' + 1) / a) * Lm' := by
  have hfac : La' / (100 / 353) + (La' + 2) / a + (1 / (100 / 353) - (La' + 1) / a) * Lm'
      - (La / (100 / 353) + (La + 2) / a + (1 / (100 / 353) - (La + 1) / a) * Lm)
      = (La' - La) * (1 / (100 / 353) + 1 / a - Lm' / a)
        + (Lm' - Lm) * (1 / (100 / 353) - (La + 1) / a) := by
    field_simp
    ring
  have e1 : 0 ≤ (La' - La) * (1 / (100 / 353) + 1 / a - Lm' / a) := mul_nonneg (by linarith) h3
  have e2 : 0 ≤ (Lm' - Lm) * (1 / (100 / 353) - (La + 1) / a) := by
    refine mul_nonneg (by linarith) ?_
    have : (La + 1) / a ≤ (La' + 1) / a := by
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    linarith
  linarith [hfac, e1, e2]

private theorem mid_r0j9 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (9 / 4 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤
      ((870161 / 62500000) : ℝ) := by
  have hloE : (fun j : Fin 3 => (r0j9_lo j : ℝ)) = fun _ => (100 / 353 : ℝ) := by
    funext j; fin_cases j <;> norm_num [r0j9_lo]
  have hhiE : (fun j : Fin 3 => (r0j9_hi j : ℝ)) = fun _ => (25 / 61 : ℝ) := by
    funext j; fin_cases j <;> norm_num [r0j9_hi]
  rw [hloE, hhiE]
  have hCELL : MeasurableSet (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) :=
    (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _).measurableSet
  have hl : (0 : ℝ) < 100 / 353 := by norm_num
  have hKc : ContinuousOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have hp : ∀ j : Fin 3, 0 < x j := fun j => hl.trans_le (hx.2 j).1
    exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hKi : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    hKc.integrableOn_compact (LeanLab.ChenDoubleSieve.Wu04I1.domain_isCompact _ _)
  have hI0 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) = (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) :=
    n9_band0 (by norm_num) (by norm_num)
  have hI1 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) :=
    n9_band (p := (2245 / 6344 : ℝ)) (q := (2245 / 6222 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hI2 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) :=
    n9_band (p := (2245 / 6222 : ℝ)) (q := (449 / 1220 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hI3 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) :=
    n9_band (p := (449 / 1220 : ℝ)) (q := (2245 / 5978 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hI4 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) :=
    n9_band (p := (2245 / 5978 : ℝ)) (q := (11225 / 29097 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hI5 : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)
      = (Real.log ((25 / 61 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 2) / (25 / 61 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 1) / (25 / 61 : ℝ)) * Real.log ((25 / 61) / (25 / 61 : ℝ))) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) :=
    n9_band (p := (11225 / 29097 : ℝ)) (q := (25 / 61 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hLau1 : Real.log (((2245 / 6344 : ℝ)) / (100 / 353)) ≤ (0.22249390780688 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 6344 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal1 : (0.22249390780687 : ℝ) ≤ Real.log (((2245 / 6344 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 6344 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu1 : Real.log ((25 / 61) / ((2245 / 6344 : ℝ))) ≤ (0.14680592383322 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 6344 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLml1 : (0.14680592383321 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 6344 : ℝ))) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 6344 : ℝ)))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu1 : (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) ≤ (0.01687910078305 : ℝ) := by
    have h1 : Real.log (((2245 / 6344 : ℝ)) / (100 / 353)) ≤ (0.22249390780688 : ℝ) := hLau1
    have h2 : Real.log ((25 / 61) / ((2245 / 6344 : ℝ))) ≤ (0.14680592383322 : ℝ) := hLmu1
    have hm := n9_mass_mono (a := (2245 / 6344 : ℝ)) (La := Real.log (((2245 / 6344 : ℝ)) / (100 / 353)))
      (La' := (0.22249390780688 : ℝ)) (Lm := Real.log ((25 / 61) / ((2245 / 6344 : ℝ)))) (Lm' := (0.14680592383322 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have hMl1 : (0.01687910078298 : ℝ) ≤ (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) := by
    have h1 : (0.22249390780687 : ℝ) ≤ Real.log (((2245 / 6344 : ℝ)) / (100 / 353)) := hLal1
    have h2 : (0.14680592383321 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 6344 : ℝ))) := hLml1
    have hm := n9_mass_mono (a := (2245 / 6344 : ℝ)) (La := (0.22249390780687 : ℝ))
      (La' := Real.log (((2245 / 6344 : ℝ)) / (100 / 353))) (Lm := (0.14680592383321 : ℝ)) (Lm' := Real.log ((25 / 61) / ((2245 / 6344 : ℝ))))
      (by norm_num) h1 h2
      (by nlinarith [hLmu1, (by norm_num : (0:ℝ) < (2245 / 6344 : ℝ))])
      (by nlinarith [hLau1, (by norm_num : (0:ℝ) < (2245 / 6344 : ℝ))])
    linarith [hm]
  have hLau2 : Real.log (((2245 / 6222 : ℝ)) / (100 / 353)) ≤ (0.24191199366398 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 6222 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal2 : (0.24191199366397 : ℝ) ≤ Real.log (((2245 / 6222 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 6222 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu2 : Real.log ((25 / 61) / ((2245 / 6222 : ℝ))) ≤ (0.12738783797612 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 6222 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLml2 : (0.12738783797611 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 6222 : ℝ))) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 6222 : ℝ)))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu2 : (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) ≤ (0.01860752648704 : ℝ) := by
    have h1 : Real.log (((2245 / 6222 : ℝ)) / (100 / 353)) ≤ (0.24191199366398 : ℝ) := hLau2
    have h2 : Real.log ((25 / 61) / ((2245 / 6222 : ℝ))) ≤ (0.12738783797612 : ℝ) := hLmu2
    have hm := n9_mass_mono (a := (2245 / 6222 : ℝ)) (La := Real.log (((2245 / 6222 : ℝ)) / (100 / 353)))
      (La' := (0.24191199366398 : ℝ)) (Lm := Real.log ((25 / 61) / ((2245 / 6222 : ℝ)))) (Lm' := (0.12738783797612 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have hMl2 : (0.01860752648697 : ℝ) ≤ (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) := by
    have h1 : (0.24191199366397 : ℝ) ≤ Real.log (((2245 / 6222 : ℝ)) / (100 / 353)) := hLal2
    have h2 : (0.12738783797611 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 6222 : ℝ))) := hLml2
    have hm := n9_mass_mono (a := (2245 / 6222 : ℝ)) (La := (0.24191199366397 : ℝ))
      (La' := Real.log (((2245 / 6222 : ℝ)) / (100 / 353))) (Lm := (0.12738783797611 : ℝ)) (Lm' := Real.log ((25 / 61) / ((2245 / 6222 : ℝ))))
      (by norm_num) h1 h2
      (by nlinarith [hLmu2, (by norm_num : (0:ℝ) < (2245 / 6222 : ℝ))])
      (by nlinarith [hLau2, (by norm_num : (0:ℝ) < (2245 / 6222 : ℝ))])
    linarith [hm]
  have hLau3 : Real.log (((449 / 1220 : ℝ)) / (100 / 353)) ≤ (0.26171462096016 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((449 / 1220 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal3 : (0.26171462096015 : ℝ) ≤ Real.log (((449 / 1220 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((449 / 1220 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu3 : Real.log ((25 / 61) / ((449 / 1220 : ℝ))) ≤ (0.10758521067994 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((449 / 1220 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLml3 : (0.10758521067993 : ℝ) ≤ Real.log ((25 / 61) / ((449 / 1220 : ℝ))) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((449 / 1220 : ℝ)))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu3 : (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) ≤ (0.02021370842534 : ℝ) := by
    have h1 : Real.log (((449 / 1220 : ℝ)) / (100 / 353)) ≤ (0.26171462096016 : ℝ) := hLau3
    have h2 : Real.log ((25 / 61) / ((449 / 1220 : ℝ))) ≤ (0.10758521067994 : ℝ) := hLmu3
    have hm := n9_mass_mono (a := (449 / 1220 : ℝ)) (La := Real.log (((449 / 1220 : ℝ)) / (100 / 353)))
      (La' := (0.26171462096016 : ℝ)) (Lm := Real.log ((25 / 61) / ((449 / 1220 : ℝ)))) (Lm' := (0.10758521067994 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have hMl3 : (0.02021370842527 : ℝ) ≤ (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) := by
    have h1 : (0.26171462096015 : ℝ) ≤ Real.log (((449 / 1220 : ℝ)) / (100 / 353)) := hLal3
    have h2 : (0.10758521067993 : ℝ) ≤ Real.log ((25 / 61) / ((449 / 1220 : ℝ))) := hLml3
    have hm := n9_mass_mono (a := (449 / 1220 : ℝ)) (La := (0.26171462096015 : ℝ))
      (La' := Real.log (((449 / 1220 : ℝ)) / (100 / 353))) (Lm := (0.10758521067993 : ℝ)) (Lm' := Real.log ((25 / 61) / ((449 / 1220 : ℝ))))
      (by norm_num) h1 h2
      (by nlinarith [hLmu3, (by norm_num : (0:ℝ) < (449 / 1220 : ℝ))])
      (by nlinarith [hLau3, (by norm_num : (0:ℝ) < (449 / 1220 : ℝ))])
    linarith [hm]
  have hLau4 : Real.log (((2245 / 5978 : ℝ)) / (100 / 353)) ≤ (0.28191732827768 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 5978 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal4 : (0.28191732827767 : ℝ) ≤ Real.log (((2245 / 5978 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((2245 / 5978 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu4 : Real.log ((25 / 61) / ((2245 / 5978 : ℝ))) ≤ (0.08738250336242 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 5978 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLml4 : (0.08738250336241 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 5978 : ℝ))) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((2245 / 5978 : ℝ)))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu4 : (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) ≤ (0.02165214473100 : ℝ) := by
    have h1 : Real.log (((2245 / 5978 : ℝ)) / (100 / 353)) ≤ (0.28191732827768 : ℝ) := hLau4
    have h2 : Real.log ((25 / 61) / ((2245 / 5978 : ℝ))) ≤ (0.08738250336242 : ℝ) := hLmu4
    have hm := n9_mass_mono (a := (2245 / 5978 : ℝ)) (La := Real.log (((2245 / 5978 : ℝ)) / (100 / 353)))
      (La' := (0.28191732827768 : ℝ)) (Lm := Real.log ((25 / 61) / ((2245 / 5978 : ℝ)))) (Lm' := (0.08738250336242 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have hMl4 : (0.02165214473092 : ℝ) ≤ (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) := by
    have h1 : (0.28191732827767 : ℝ) ≤ Real.log (((2245 / 5978 : ℝ)) / (100 / 353)) := hLal4
    have h2 : (0.08738250336241 : ℝ) ≤ Real.log ((25 / 61) / ((2245 / 5978 : ℝ))) := hLml4
    have hm := n9_mass_mono (a := (2245 / 5978 : ℝ)) (La := (0.28191732827767 : ℝ))
      (La' := Real.log (((2245 / 5978 : ℝ)) / (100 / 353))) (Lm := (0.08738250336241 : ℝ)) (Lm' := Real.log ((25 / 61) / ((2245 / 5978 : ℝ))))
      (by norm_num) h1 h2
      (by nlinarith [hLmu4, (by norm_num : (0:ℝ) < (2245 / 5978 : ℝ))])
      (by nlinarith [hLau4, (by norm_num : (0:ℝ) < (2245 / 5978 : ℝ))])
    linarith [hm]
  have hLau5 : Real.log (((11225 / 29097 : ℝ)) / (100 / 353)) ≤ (0.30880622849401 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((11225 / 29097 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal5 : (0.30880622849400 : ℝ) ≤ Real.log (((11225 / 29097 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((11225 / 29097 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu5 : Real.log ((25 / 61) / ((11225 / 29097 : ℝ))) ≤ (0.06049360314609 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((11225 / 29097 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLml5 : (0.06049360314608 : ℝ) ≤ Real.log ((25 / 61) / ((11225 / 29097 : ℝ))) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((11225 / 29097 : ℝ)))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu5 : (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) ≤ (0.02319162888582 : ℝ) := by
    have h1 : Real.log (((11225 / 29097 : ℝ)) / (100 / 353)) ≤ (0.30880622849401 : ℝ) := hLau5
    have h2 : Real.log ((25 / 61) / ((11225 / 29097 : ℝ))) ≤ (0.06049360314609 : ℝ) := hLmu5
    have hm := n9_mass_mono (a := (11225 / 29097 : ℝ)) (La := Real.log (((11225 / 29097 : ℝ)) / (100 / 353)))
      (La' := (0.30880622849401 : ℝ)) (Lm := Real.log ((25 / 61) / ((11225 / 29097 : ℝ)))) (Lm' := (0.06049360314609 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have hMl5 : (0.02319162888575 : ℝ) ≤ (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) := by
    have h1 : (0.30880622849400 : ℝ) ≤ Real.log (((11225 / 29097 : ℝ)) / (100 / 353)) := hLal5
    have h2 : (0.06049360314608 : ℝ) ≤ Real.log ((25 / 61) / ((11225 / 29097 : ℝ))) := hLml5
    have hm := n9_mass_mono (a := (11225 / 29097 : ℝ)) (La := (0.30880622849400 : ℝ))
      (La' := Real.log (((11225 / 29097 : ℝ)) / (100 / 353))) (Lm := (0.06049360314608 : ℝ)) (Lm' := Real.log ((25 / 61) / ((11225 / 29097 : ℝ))))
      (by norm_num) h1 h2
      (by nlinarith [hLmu5, (by norm_num : (0:ℝ) < (11225 / 29097 : ℝ))])
      (by nlinarith [hLau5, (by norm_num : (0:ℝ) < (11225 / 29097 : ℝ))])
    linarith [hm]
  have hLau6 : Real.log (((25 / 61 : ℝ)) / (100 / 353)) ≤ (0.36929983164010 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((25 / 61 : ℝ)) / (100 / 353))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLal6 : (0.36929983164009 : ℝ) ≤ Real.log (((25 / 61 : ℝ)) / (100 / 353)) := by
    have h := (Wu04Integral.log_bounds 12 (y := (((25 / 61 : ℝ)) / (100 / 353))) (by norm_num)).1
    refine le_trans ?_ h
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hLmu6 : Real.log ((25 / 61) / ((25 / 61 : ℝ))) ≤ (0.00000000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((25 / 61) / ((25 / 61 : ℝ)))) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hMu6 : (Real.log ((25 / 61 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 2) / (25 / 61 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 1) / (25 / 61 : ℝ)) * Real.log ((25 / 61) / (25 / 61 : ℝ))) ≤ (0.02471999489140 : ℝ) := by
    have h1 : Real.log (((25 / 61 : ℝ)) / (100 / 353)) ≤ (0.36929983164010 : ℝ) := hLau6
    have h2 : Real.log ((25 / 61) / ((25 / 61 : ℝ))) ≤ (0.00000000000000 : ℝ) := hLmu6
    have hm := n9_mass_mono (a := (25 / 61 : ℝ)) (La := Real.log (((25 / 61 : ℝ)) / (100 / 353)))
      (La' := (0.36929983164010 : ℝ)) (Lm := Real.log ((25 / 61) / ((25 / 61 : ℝ)))) (Lm' := (0.00000000000000 : ℝ))
      (by norm_num) h1 h2 (by norm_num) (by norm_num)
    linarith [hm]
  have ht0 : IntegrableOn (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (5618 / 10000 : ℝ)
  have ht1 : IntegrableOn (fun x : Fin 3 → ℝ => (5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (5627573 / 10000000 : ℝ)
  have ht2 : IntegrableOn (fun x : Fin 3 → ℝ => (1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (1411 / 2500 : ℝ)
  have ht3 : IntegrableOn (fun x : Fin 3 → ℝ => (56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (56629 / 100000 : ℝ)
  have ht4 : IntegrableOn (fun x : Fin 3 → ℝ => (56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (56715 / 100000 : ℝ)
  have ht5 : IntegrableOn (fun x : Fin 3 → ℝ => (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    (hKi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 3)))).const_mul (567144 / 1000000 : ℝ)
  have harg2 : ∀ x ∈ (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (by norm_num : (0:ℝ) < 100/353).trans_le (hx.2 1).1
    have hx01 : x 0 ≤ x 1 := hx.1 (by decide)
    have hsum : ∑ j, x j = x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]
    have hx2 : x 2 ≤ (25 / 61 : ℝ) := by
      have h := (hx.2 2).2; simpa using h
    have hx1top : x 1 ≤ (25 / 61 : ℝ) := by
      have h := (hx.2 1).2; simpa using h
    rw [le_div_iff₀ hx1]
    nlinarith [hφ, hsum, hx01, hx2, hx1top]
  have hptI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    kernel_integrable_above_one hω _ _ φ (fun j => (by norm_num : (0:ℝ) < 100/353))
      (fun x hx => le_trans (by norm_num : (1:ℝ) ≤ 2) (by simpa using harg2 x hx))
  have hpt : ∀ x ∈ (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ ((5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))) := by
    intro x hx
    have hxpos : ∀ j : Fin 3, 0 < x j := by
      intro j; exact (by norm_num : (0:ℝ) < 100/353).trans_le (hx.2 j).1
    have hx1 : (0 : ℝ) < x 1 := hxpos 1
    have hDp : (0 : ℝ) < (∏ j, x j) * x 1 :=
      mul_pos (prod_pos fun j _ => hxpos j) hx1
    have hx01 : x 0 ≤ x 1 := hx.1 (by decide)
    have hsum : ∑ j, x j = x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]
    have hx2 : x 2 ≤ (25 / 61 : ℝ) := by
      have h := (hx.2 2).2; simpa using h
    have hx1top : x 1 ≤ (25 / 61 : ℝ) := by
      have h := (hx.2 1).2; simpa using h
    by_cases h1 : x 1 ≤ (2245 / 6344 : ℝ)
    · -- band 0
      have hmem0 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} := ⟨hx1, h1⟩
      have hcap0 : ω ((φ - ∑ j, x j) / x 1) ≤ (5618 / 10000 : ℝ) := by
        apply m1_cap_32 hω
        rw [le_div_iff₀ hx1]
        nlinarith [hφ, hsum, hx01, hx2, h1]
      have hstep0 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
          (5618 / 10000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
        have h := div_le_div_of_nonneg_right hcap0 hDp.le
        calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (5618 / 10000 : ℝ) / ((∏ j, x j) * x 1) := h
          _ = (5618 / 10000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
      rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x) hmem0]
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
          have hE : (2245 / 6344 : ℝ) ≤ (2245 / 6344 : ℝ) := by norm_num
          linarith [hE, h1])))]
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
          have hE : (2245 / 6344 : ℝ) ≤ (2245 / 6222 : ℝ) := by norm_num
          linarith [hE, h1])))]
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
          have hE : (2245 / 6344 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
          linarith [hE, h1])))]
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
          have hE : (2245 / 6344 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
          linarith [hE, h1])))]
      rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x)
        (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
          have hE : (2245 / 6344 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
          linarith [hE, h1])))]
      linarith [hstep0]
    · -- above band 0
      have hl1 : (2245 / 6344 : ℝ) < x 1 := lt_of_not_ge h1
      by_cases h2 : x 1 ≤ (2245 / 6222 : ℝ)
      · -- band 1
        have hmem1 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} := ⟨hl1, h2⟩
        have hcap1 : ω ((φ - ∑ j, x j) / x 1) ≤ (5627573 / 10000000 : ℝ) := by
          apply m1_cap_31 hω
          rw [le_div_iff₀ hx1]
          nlinarith [hφ, hsum, hx01, hx2, h2]
        have hstep1 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
            (5627573 / 10000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
          have h := div_le_div_of_nonneg_right hcap1 hDp.le
          calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (5627573 / 10000000 : ℝ) / ((∏ j, x j) * x 1) := h
            _ = (5627573 / 10000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
        rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x) hmem1]
        rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
            have hE : (2245 / 6344 : ℝ) ≤ (2245 / 6344 : ℝ) := by norm_num
            linarith [hE, hl1])))]
        rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
            have hE : (2245 / 6222 : ℝ) ≤ (2245 / 6222 : ℝ) := by norm_num
            linarith [hE, h2])))]
        rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
            have hE : (2245 / 6222 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
            linarith [hE, h2])))]
        rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
            have hE : (2245 / 6222 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
            linarith [hE, h2])))]
        rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x)
          (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
            have hE : (2245 / 6222 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
            linarith [hE, h2])))]
        linarith [hstep1]
      · -- above band 1
        have hl2 : (2245 / 6222 : ℝ) < x 1 := lt_of_not_ge h2
        by_cases h3 : x 1 ≤ (449 / 1220 : ℝ)
        · -- band 2
          have hmem2 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} := ⟨hl2, h3⟩
          have hcap2 : ω ((φ - ∑ j, x j) / x 1) ≤ (1411 / 2500 : ℝ) := by
            apply m1_cap_30 hω
            rw [le_div_iff₀ hx1]
            nlinarith [hφ, hsum, hx01, hx2, h3]
          have hstep2 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
              (1411 / 2500 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
            have h := div_le_div_of_nonneg_right hcap2 hDp.le
            calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (1411 / 2500 : ℝ) / ((∏ j, x j) * x 1) := h
              _ = (1411 / 2500 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
          rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x) hmem2]
          rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
              have hE : (2245 / 6344 : ℝ) ≤ (2245 / 6222 : ℝ) := by norm_num
              linarith [hE, hl2])))]
          rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
              have hE : (2245 / 6222 : ℝ) ≤ (2245 / 6222 : ℝ) := by norm_num
              linarith [hE, hl2])))]
          rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
              have hE : (449 / 1220 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
              linarith [hE, h3])))]
          rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
              have hE : (449 / 1220 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
              linarith [hE, h3])))]
          rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x)
            (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
              have hE : (449 / 1220 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
              linarith [hE, h3])))]
          linarith [hstep2]
        · -- above band 2
          have hl3 : (449 / 1220 : ℝ) < x 1 := lt_of_not_ge h3
          by_cases h4 : x 1 ≤ (2245 / 5978 : ℝ)
          · -- band 3
            have hmem3 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} := ⟨hl3, h4⟩
            have hcap3 : ω ((φ - ∑ j, x j) / x 1) ≤ (56629 / 100000 : ℝ) := by
              apply ord_cap_289 hω
              rw [le_div_iff₀ hx1]
              nlinarith [hφ, hsum, hx01, hx2, h4]
            have hstep3 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
                (56629 / 100000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
              have h := div_le_div_of_nonneg_right hcap3 hDp.le
              calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (56629 / 100000 : ℝ) / ((∏ j, x j) * x 1) := h
                _ = (56629 / 100000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
            rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x) hmem3]
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x)
              (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                have hE : (2245 / 6344 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
                linarith [hE, hl3])))]
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x)
              (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                have hE : (2245 / 6222 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
                linarith [hE, hl3])))]
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x)
              (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                have hE : (449 / 1220 : ℝ) ≤ (449 / 1220 : ℝ) := by norm_num
                linarith [hE, hl3])))]
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x)
              (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
                have hE : (2245 / 5978 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
                linarith [hE, h4])))]
            rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x)
              (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
                have hE : (2245 / 5978 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                linarith [hE, h4])))]
            linarith [hstep3]
          · -- above band 3
            have hl4 : (2245 / 5978 : ℝ) < x 1 := lt_of_not_ge h4
            by_cases h5 : x 1 ≤ (11225 / 29097 : ℝ)
            · -- band 4
              have hmem4 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} := ⟨hl4, h5⟩
              have hcap4 : ω ((φ - ∑ j, x j) / x 1) ≤ (56715 / 100000 : ℝ) := by
                apply ord_cap_277 hω
                rw [le_div_iff₀ hx1]
                nlinarith [hφ, hsum, hx01, hx2, h5]
              have hstep4 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
                  (56715 / 100000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
                have h := div_le_div_of_nonneg_right hcap4 hDp.le
                calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (56715 / 100000 : ℝ) / ((∏ j, x j) * x 1) := h
                  _ = (56715 / 100000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
              rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x) hmem4]
              rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x)
                (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                  have hE : (2245 / 6344 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
                  linarith [hE, hl4])))]
              rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x)
                (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                  have hE : (2245 / 6222 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
                  linarith [hE, hl4])))]
              rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x)
                (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                  have hE : (449 / 1220 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
                  linarith [hE, hl4])))]
              rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x)
                (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                  have hE : (2245 / 5978 : ℝ) ≤ (2245 / 5978 : ℝ) := by norm_num
                  linarith [hE, hl4])))]
              rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x)
                (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} from fun hh => absurd hh.1 (not_lt.mpr (by
                  have hE : (11225 / 29097 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                  linarith [hE, h5])))]
              linarith [hstep4]
            · -- above band 4
              have hl5 : (11225 / 29097 : ℝ) < x 1 := lt_of_not_ge h5
              by_cases h6 : x 1 ≤ (25 / 61 : ℝ)
              · -- band 5
                have hmem5 : x ∈ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)} := ⟨hl5, hx1top⟩
                have hcap5 : ω ((φ - ∑ j, x j) / x 1) ≤ (567144 / 1000000 : ℝ) := by
                  apply Wu04Buchstab.buchstab_le_567144 hω
                  rw [le_div_iff₀ hx1]
                  nlinarith [hφ, hsum, hx01, hx2, hx1top]
                have hstep5 : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
                    (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
                  have h := div_le_div_of_nonneg_right hcap5 hDp.le
                  calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ (567144 / 1000000 : ℝ) / ((∏ j, x j) * x 1) := h
                    _ = (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by ring
                rw [Set.indicator_of_mem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}) (a := x) hmem5]
                rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}) (a := x)
                  (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                    have hE : (2245 / 6344 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                    linarith [hE, hl5])))]
                rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}) (a := x)
                  (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                    have hE : (2245 / 6222 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                    linarith [hE, hl5])))]
                rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}) (a := x)
                  (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                    have hE : (449 / 1220 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                    linarith [hE, hl5])))]
                rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}) (a := x)
                  (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                    have hE : (2245 / 5978 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                    linarith [hE, hl5])))]
                rw [Set.indicator_of_notMem (s := {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}) (a := x)
                  (show x ∉ {x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)} from fun hh => absurd hh.2 (not_le.mpr (by
                    have hE : (11225 / 29097 : ℝ) ≤ (11225 / 29097 : ℝ) := by norm_num
                    linarith [hE, hl5])))]
                linarith [hstep5]
              · -- beyond the cell
                exfalso
                linarith [hx1top, h6]
  have hR1 : IntegrableOn (fun x : Fin 3 → ℝ => ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    ht1.add (ht2.add (ht3.add (ht4.add ht5)))
  have hR2 : IntegrableOn (fun x : Fin 3 → ℝ => ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)))) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    ht2.add (ht3.add (ht4.add ht5))
  have hR3 : IntegrableOn (fun x : Fin 3 → ℝ => ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    ht3.add (ht4.add ht5)
  have hR4 : IntegrableOn (fun x : Fin 3 → ℝ => ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    ht4.add ht5
  have hsumint : IntegrableOn (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))) (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))) volume :=
    ht0.add hR1
  have hmono := setIntegral_mono_on hptI hsumint hCELL hpt
  have hGv : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))) =
      (5618 / 10000 : ℝ) * (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ)))
      + (5627573 / 10000000 : ℝ) * ((Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))))
      + (1411 / 2500 : ℝ) * ((Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))))
      + (56629 / 100000 : ℝ) * ((Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))))
      + (56715 / 100000 : ℝ) * ((Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))))
      + (567144 / 1000000 : ℝ) * ((Real.log ((25 / 61 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 2) / (25 / 61 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 1) / (25 / 61 : ℝ)) * Real.log ((25 / 61) / (25 / 61 : ℝ))) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ)))) := by
    have e1 : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)))))
        = (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (5618 / 10000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (0 : ℝ) (2245 / 6344 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) + (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))) :=
      MeasureTheory.integral_add ht0 hR1
    have e2 : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)))))
        = (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (5627573 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6344 : ℝ) (2245 / 6222 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) + (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)))) :=
      MeasureTheory.integral_add ht1 hR2
    have e3 : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))))
        = (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (1411 / 2500 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 6222 : ℝ) (449 / 1220 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) + (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))) :=
      MeasureTheory.integral_add ht2 hR3
    have e4 : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)))
        = (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (56629 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (449 / 1220 : ℝ) (2245 / 5978 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) + (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x)) :=
      MeasureTheory.integral_add ht3 hR4
    have e5 : (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), ((56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x + (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x))
        = (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (56715 / 100000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (2245 / 5978 : ℝ) (11225 / 29097 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) + (∫ x in (domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ))), (567144 / 1000000 : ℝ) * ({x : Fin 3 → ℝ | x 1 ∈ Set.Ioc (11225 / 29097 : ℝ) (25 / 61 : ℝ)}).indicator (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) x) :=
      MeasureTheory.integral_add ht4 ht5
    rw [e1, e2, e3, e4, e5]
    simp only [MeasureTheory.integral_const_mul, hI0, hI1, hI2, hI3, hI4, hI5]
    ring
  have hkey : (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) ≤
      (5618 / 10000 : ℝ) * (0.01687910078305 : ℝ) + (5627573 / 10000000 : ℝ) * ((0.01860752648704 : ℝ) - (0.01687910078298 : ℝ)) + (1411 / 2500 : ℝ) * ((0.02021370842534 : ℝ) - (0.01860752648697 : ℝ)) + (56629 / 100000 : ℝ) * ((0.02165214473100 : ℝ) - (0.02021370842527 : ℝ)) + (56715 / 100000 : ℝ) * ((0.02319162888582 : ℝ) - (0.02165214473092 : ℝ)) + (567144 / 1000000 : ℝ) * ((0.02471999489140 : ℝ) - (0.02319162888575 : ℝ)) := by
    rw [hGv] at hmono
    have b0 : (5618 / 10000 : ℝ) * (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) ≤ (5618 / 10000 : ℝ) * (0.01687910078305 : ℝ) :=
      mul_le_mul_of_nonneg_left hMu1 (by norm_num : (0:ℝ) ≤ 5618 / 10000)
    have b1 : (5627573 / 10000000 : ℝ) * ((Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ)))) ≤ (5627573 / 10000000 : ℝ) * ((0.01860752648704 : ℝ) - (0.01687910078298 : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hMu2 (by norm_num : (0:ℝ) ≤ (5627573 / 10000000 : ℝ))
      have e2 := mul_le_mul_of_nonneg_left hMl1 (by norm_num : (0:ℝ) ≤ (5627573 / 10000000 : ℝ))
      linarith [e1, e2]
    have b2 : (1411 / 2500 : ℝ) * ((Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ)))) ≤ (1411 / 2500 : ℝ) * ((0.02021370842534 : ℝ) - (0.01860752648697 : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hMu3 (by norm_num : (0:ℝ) ≤ (1411 / 2500 : ℝ))
      have e2 := mul_le_mul_of_nonneg_left hMl2 (by norm_num : (0:ℝ) ≤ (1411 / 2500 : ℝ))
      linarith [e1, e2]
    have b3 : (56629 / 100000 : ℝ) * ((Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ)))) ≤ (56629 / 100000 : ℝ) * ((0.02165214473100 : ℝ) - (0.02021370842527 : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hMu4 (by norm_num : (0:ℝ) ≤ (56629 / 100000 : ℝ))
      have e2 := mul_le_mul_of_nonneg_left hMl3 (by norm_num : (0:ℝ) ≤ (56629 / 100000 : ℝ))
      linarith [e1, e2]
    have b4 : (56715 / 100000 : ℝ) * ((Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ)))) ≤ (56715 / 100000 : ℝ) * ((0.02319162888582 : ℝ) - (0.02165214473092 : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hMu5 (by norm_num : (0:ℝ) ≤ (56715 / 100000 : ℝ))
      have e2 := mul_le_mul_of_nonneg_left hMl4 (by norm_num : (0:ℝ) ≤ (56715 / 100000 : ℝ))
      linarith [e1, e2]
    have b5 : (567144 / 1000000 : ℝ) * ((Real.log ((25 / 61 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 2) / (25 / 61 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 1) / (25 / 61 : ℝ)) * Real.log ((25 / 61) / (25 / 61 : ℝ))) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ)))) ≤ (567144 / 1000000 : ℝ) * ((0.02471999489140 : ℝ) - (0.02319162888575 : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hMu6 (by norm_num : (0:ℝ) ≤ (567144 / 1000000 : ℝ))
      have e2 := mul_le_mul_of_nonneg_left hMl5 (by norm_num : (0:ℝ) ≤ (567144 / 1000000 : ℝ))
      linarith [e1, e2]
    have hub : (5618 / 10000 : ℝ) * (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ))) + (5627573 / 10000000 : ℝ) * ((Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ))) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 2) / (2245 / 6344 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6344 : ℝ) / (100 / 353)) + 1) / (2245 / 6344 : ℝ)) * Real.log ((25 / 61) / (2245 / 6344 : ℝ)))) + (1411 / 2500 : ℝ) * ((Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ))) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 2) / (2245 / 6222 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 6222 : ℝ) / (100 / 353)) + 1) / (2245 / 6222 : ℝ)) * Real.log ((25 / 61) / (2245 / 6222 : ℝ)))) + (56629 / 100000 : ℝ) * ((Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ))) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 2) / (449 / 1220 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((449 / 1220 : ℝ) / (100 / 353)) + 1) / (449 / 1220 : ℝ)) * Real.log ((25 / 61) / (449 / 1220 : ℝ)))) + (56715 / 100000 : ℝ) * ((Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 2) / (2245 / 5978 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((2245 / 5978 : ℝ) / (100 / 353)) + 1) / (2245 / 5978 : ℝ)) * Real.log ((25 / 61) / (2245 / 5978 : ℝ)))) + (567144 / 1000000 : ℝ) * ((Real.log ((25 / 61 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 2) / (25 / 61 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((25 / 61 : ℝ) / (100 / 353)) + 1) / (25 / 61 : ℝ)) * Real.log ((25 / 61) / (25 / 61 : ℝ))) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) / (100 / 353) + (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 2) / (11225 / 29097 : ℝ) - 2 / (100 / 353) + (1 / (100 / 353) - (Real.log ((11225 / 29097 : ℝ) / (100 / 353)) + 1) / (11225 / 29097 : ℝ)) * Real.log ((25 / 61) / (11225 / 29097 : ℝ))))
        ≤ (5618 / 10000 : ℝ) * (0.01687910078305 : ℝ) + (5627573 / 10000000 : ℝ) * ((0.01860752648704 : ℝ) - (0.01687910078298 : ℝ)) + (1411 / 2500 : ℝ) * ((0.02021370842534 : ℝ) - (0.01860752648697 : ℝ)) + (56629 / 100000 : ℝ) * ((0.02165214473100 : ℝ) - (0.02021370842527 : ℝ)) + (56715 / 100000 : ℝ) * ((0.02319162888582 : ℝ) - (0.02165214473092 : ℝ)) + (567144 / 1000000 : ℝ) * ((0.02471999489140 : ℝ) - (0.02319162888575 : ℝ)) := by linarith [b0, b1, b2, b3, b4, b5]
    exact le_trans hmono hub
  rw [show buchstabIntegral ω 1 (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)) φ
      = (∫ x in domain (fun _ : Fin 3 => (100 / 353 : ℝ)) (fun _ : Fin 3 => (25 / 61 : ℝ)), ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) from rfl]
  exact le_trans hkey (by norm_num)

/-! ## Calculus base for the low window `φ ≤ 9 / 4`

Two exact one dimensional masses.  The cell certificate for `window_low` needs the ordered
triple masses `∫_p^q log (q/x)/x^2`, `∫_p^q log (x/p)/x^2` (already `n9_log_integral`) and
`∫_p^q log (x/p) log (q/x)/x^2`, which is a combination of the two below.  Proved here so that
the low window development starts from a compiled base. -/

/-- `∫ log (q/x)/x^2 = 1/q - (1 - log (q/p))/p`. -/
private theorem r0j9_int_log_hi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) :
    (∫ x in p..q, Real.log (q / x) / x ^ 2) = 1 / q - (1 - Real.log (q / p)) / p := by
  have hne : ∀ v ∈ Set.uIcc p q, v ≠ 0 := by
    intro v hv
    rw [Set.uIcc_of_le hpq] at hv
    exact (lt_of_lt_of_le hp hv.1).ne'
  have hderiv : ∀ v ∈ Set.uIcc p q,
      HasDerivAt (fun v : ℝ => (1 - Real.log (q / v)) / v) (Real.log (q / v) / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hpq] at hv
    have hv0 : 0 < v := lt_of_lt_of_le hp hv.1
    have hin : HasDerivAt ((fun _ : ℝ => q) / id) (-(q / v ^ 2)) v := by
      have h := (hasDerivAt_const (x := v) (c := q)).div (hasDerivAt_id v) hv0.ne'
      exact h.congr_deriv (by simp only [id_eq, Pi.sub_apply]; field_simp; ring)
    have hlog : HasDerivAt (fun w : ℝ => Real.log (q / w)) (-(1 / v)) v := by
      have h := (Real.hasDerivAt_log (div_ne_zero hq.ne' hv0.ne')).comp v hin
      have h3 : (q / v)⁻¹ * -(q / v ^ 2) = -(1 / v) := by
        field_simp
      rw [h3] at h
      simpa [Function.comp_def] using h
    have hnum : HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun w => Real.log (q / w))
        (0 - -(1 / v)) v :=
      (hasDerivAt_const (x := v) (c := (1 : ℝ))).sub hlog
    have h := hnum.div (hasDerivAt_id v) hv0.ne'
    exact h.congr_deriv (by simp only [id_eq, Pi.sub_apply]; field_simp; ring)
  have hcont : ContinuousOn (fun v : ℝ => Real.log (q / v) / v ^ 2) (Set.uIcc p q) := by
    have hc1 : ContinuousOn (fun v : ℝ => Real.log (q / v)) (Set.uIcc p q) :=
      Real.continuousOn_log.comp (by fun_prop) (fun v hv => div_ne_zero hq.ne' (hne v hv))
    exact hc1.div (by fun_prop) (fun v hv => pow_ne_zero 2 (hne v hv))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hqq : Real.log (q / q) = 0 := by rw [div_self hq.ne', Real.log_one]
  rw [h, hqq]
  ring

/-- `∫ log (x/p)^2/x^2 = 2/p - (log (q/p)^2 + 2 log (q/p) + 2)/q`. -/
private theorem r0j9_int_log_sq {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫ x in p..q, Real.log (x / p) * Real.log (x / p) / x ^ 2)
      = 2 / p - (Real.log (q / p) * Real.log (q / p) + 2 * Real.log (q / p) + 2) / q := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hne : ∀ v ∈ Set.uIcc p q, v ≠ 0 := by
    intro v hv
    rw [Set.uIcc_of_le hpq] at hv
    exact (lt_of_lt_of_le hp hv.1).ne'
  have hderiv : ∀ v ∈ Set.uIcc p q,
      HasDerivAt
        (fun v : ℝ => -((Real.log (v / p) * Real.log (v / p) + 2 * Real.log (v / p) + 2) / v))
        (Real.log (v / p) * Real.log (v / p) / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hpq] at hv
    have hv0 : 0 < v := lt_of_lt_of_le hp hv.1
    have hin : HasDerivAt (fun w : ℝ => w / p) (1 / p) v := by
      simpa using (hasDerivAt_id v).div_const p
    have hlog : HasDerivAt (fun w : ℝ => Real.log (w / p)) (1 / v) v := by
      have h := (Real.hasDerivAt_log (div_ne_zero hv0.ne' hp.ne')).comp v hin
      have h3 : (v / p)⁻¹ * (1 / p) = 1 / v := by field_simp
      rw [h3] at h
      simpa [Function.comp_def] using h
    have hsq : HasDerivAt (fun w : ℝ => Real.log (w / p) * Real.log (w / p))
        ((1 / v) * Real.log (v / p) + Real.log (v / p) * (1 / v)) v := hlog.mul hlog
    have hlin : HasDerivAt (fun w : ℝ => 2 * Real.log (w / p)) (2 * (1 / v)) v :=
      hlog.const_mul 2
    have hpoly : HasDerivAt
        (fun w : ℝ => Real.log (w / p) * Real.log (w / p) + 2 * Real.log (w / p) + 2)
        ((1 / v) * Real.log (v / p) + Real.log (v / p) * (1 / v) + 2 * (1 / v) + 0) v := by
      have h1 := hsq.add hlin
      simpa using h1.add_const 2
    have h := (hpoly.div (hasDerivAt_id v) hv0.ne').neg
    exact h.congr_deriv (by simp only [id_eq]; field_simp; ring)
  have hcont : ContinuousOn (fun v : ℝ => Real.log (v / p) * Real.log (v / p) / v ^ 2)
      (Set.uIcc p q) := by
    have hc1 : ContinuousOn (fun v : ℝ => Real.log (v / p)) (Set.uIcc p q) :=
      Real.continuousOn_log.comp (by fun_prop) (fun v hv => div_ne_zero (hne v hv) hp.ne')
    exact (hc1.mul hc1).div (by fun_prop) (fun v hv => pow_ne_zero 2 (hne v hv))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hpp : Real.log (p / p) = 0 := by rw [div_self hp.ne', Real.log_one]
  rw [h, hpp]
  norm_num
  ring

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 9 / 4. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (9 / 4 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  exact LeanLab.P2M.Decomp587k_r0j9.solution hω hz hφ (le_trans hφtop (by norm_num))

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 9 / 4 and 5 / 2. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (9 / 4 : ℝ) ≤ φ) (hφtop : φ ≤ (5 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) :=
  mid_r0j9 hω hφ

/-- A corner bound puts the kernel argument above `A` on the whole box.
Wu 2004 page 26, derived corner arithmetic. -/
theorem argument_ge {d : ℕ} (k : Fin d) {lo hi : Fin d → ℚ} {φ P A : ℝ}
    (hA : 0 ≤ A) (hlo : ∀ j, 0 < lo j) (hφ : P ≤ φ)
    (hcorner : A * (hi k : ℝ) + ∑ j, (hi j : ℝ) ≤ P)
    {x : Fin d → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    A ≤ (φ - ∑ j, x j) / x k := by
  have hxk : (0 : ℝ) < x k := by
    have h : (0 : ℝ) < (lo k : ℝ) := by exact_mod_cast hlo k
    exact h.trans_le (hx.2 k).1
  exact Task562.argument_ge_of_box (k := k) (a := A) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hA ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hxk hφ hcorner

/-- The reciprocal certificate with an arbitrary cap `C` valid from `A ≥ 1` on.
Wu 2004 pages 9 and 26, derived uniform polynomial reduction. -/
theorem cell_integral_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {n : ℕ}
    (N : ℕ) (lo hi : Fin (n + 2) → ℚ) {φ A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hcap : ∀ u : ℝ, A ≤ u → ω u ≤ C)
    (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    (harg : ∀ x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
      A ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩) :
    buchstabIntegral ω n (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ ≤
      C * ∫ x in domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
        cellPoly N ⟨n, by omega⟩ lo hi x := by
  have hl (j : Fin (n + 2)) : (0 : ℝ) < lo j := by exact_mod_cast hlo j
  have hf := kernel_integrable_above_one hω (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ hl
    (fun x hx => hA.trans (harg x hx))
  have hm := setIntegral_mono_on hf
    ((cellPoly_integrable N ⟨n, by omega⟩ lo hi).const_mul C)
    (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => by
      have hp (j : Fin (n + 2)) : 0 < x j := (hl j).trans_le (hx.2 j).1
      have hd : 0 < (∏ j, x j) * x ⟨n, by omega⟩ := mul_pos (prod_pos fun j _ => hp j) (hp _)
      have hw := div_le_div_of_nonneg_right (hcap _ (harg x hx)) hd.le
      calc
        _ ≤ C / ((∏ j, x j) * x ⟨n, by omega⟩) := hw
        _ = C * (1 / ((∏ j, x j) * x ⟨n, by omega⟩)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_le_cellPoly N _ lo hi hlo hle hx) hC)
  simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm

/-- The window phi at least 5 / 2, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (5 / 2 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 6 r0j9_lo r0j9_hi (A := (31 / 10 : ℝ)) (C := (563 / 1000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r0j9_lo])
    (by intro j; fin_cases j <;> norm_num [r0j9_lo, r0j9_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r0j9_lo) (hi := r0j9_hi)
      (A := (31 / 10 : ℝ)) (P := (5 / 2 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r0j9_lo]) hφ
      (by norm_num [r0j9_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤
    (563 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)),
      cellPoly 6 (1 : Fin 3) r0j9_lo r0j9_hi x) at h
  rw [r0j9_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r0j9_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30. -/
theorem r0j9_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  rcases le_total φ (9 / 4 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (5 / 2 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR0J9
