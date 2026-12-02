import LeanLab.ChenDoubleSieve.Decomp587k
import LeanLab.ChenDoubleSieve.Task587CapChain1122
import LeanLab.ChenDoubleSieve.Task587SharpTail
import LeanLab.ChenDoubleSieve.Task587CellCertificate

/-!
Phi sub window split of the middle window LEAFs `window_mid` of the cells r0j9, r0j10, r0j11
and r0j13 from the files `Decomp587kSplitR0J9` and siblings.
Wu 2004 Lemma 5.2 page 26, D2,9 to D2,13, Table 1 row 1 page 30. Source: https://arxiv.org/abs/0705.1652.
Each middle window is cut into four equal phi sub windows. This is the first step of the
zeroth order certificate plan of CLOUD S122: on a short phi sub window the range of the kernel
argument on each grid cell is short, so a per cell supremum of omega is close to its value.
Each sub window is a LEAF; the reductions `window_mid_of_leaves` are PROVED and have exactly the
statements of the parent LEAFs `window_mid`.
Numerical margins of the middle windows, from the S122 notes: r0j9 0.248 percent, r0j10 0.512,
r0j11 0.478, r0j13 0.213. A sub window maximum is at most the window maximum, so every
sub window LEAF holds numerically with at least that margin.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 400000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.MidSplit1122
open Wu04Functional
open LeanLab.ChenDoubleSieve.Task587.CapChain
open LeanLab.ChenDoubleSieve.Task587

/-- Four consecutive closed windows cover their union. Derived bookkeeping for the phi
cuts of Wu 2004 Lemma 5.2 page 26. -/
theorem cover4 (P : ℝ → Prop) {a b c d e φ : ℝ} (ha : a ≤ φ) (he : φ ≤ e)
    (H1 : a ≤ φ → φ ≤ b → P φ) (H2 : b ≤ φ → φ ≤ c → P φ)
    (H3 : c ≤ φ → φ ≤ d → P φ) (H4 : d ≤ φ → φ ≤ e → P φ) : P φ := by
  rcases le_total φ b with h1 | h1
  · exact H1 ha h1
  rcases le_total φ c with h2 | h2
  · exact H2 h1 h2
  rcases le_total φ d with h3 | h3
  · exact H3 h2 h3
  · exact H4 h3 he

/-! ## A uniform cap on Buchstab's function from `3.14` on

The tangent form of `log` at the right endpoint of each quarter-hundredth interval
`[2 + j/50, 2 + (j+1)/50]`, propagated along the delay equation from `3 * omega 3`. -/

/-- `log` is at most its tangent at `b - 1`, and the affine majorant of `omega` on `[a, b]`
is checked at the two endpoints. -/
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
private theorem bnd_25 {ω : ℝ → ℝ} (hω : IsBuchstab ω) : ω (7 / 2 : ℝ) ≤ (2805103 / 5000000 : ℝ) := by
  have hd : ∀ t ∈ Set.Icc (87 / 25 : ℝ) (7 / 2 : ℝ), ω (t - 1) ≤ (5621861 / 10000000 : ℝ) := by
    intro t ht
    exact capA_24 hω (by linarith [ht.1]) (by linarith [ht.2])
  have hh := delay_affine_upper hω (a := (87 / 25 : ℝ)) (u := (7 / 2 : ℝ)) (B := (5610139 / 10000000 : ℝ)) (C := (5621861 / 10000000 : ℝ))
    (by norm_num) (by norm_num) (bnd_24 hω) hd
  have hm : (7 / 2 : ℝ) * ω (7 / 2 : ℝ) ≤ (7 / 2 : ℝ) * (2805103 / 5000000 : ℝ) := by nlinarith [hh]
  exact le_of_mul_le_mul_left hm (by norm_num)

/-- The cap `1411/2500` holds on the whole delay step `[3, 151/50]`. -/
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
private theorem cap_5624 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (314 / 100 : ℝ) ≤ u) : ω u ≤ (5624 / 10000 : ℝ) := by
  refine propagate_upper_from hω (a := (314 / 100 : ℝ)) (by norm_num) ?_ u hu
  intro t ht
  by_cases h35 : t ≤ (7 / 2 : ℝ)
  · rcases le_total t (79 / 25 : ℝ) with h1 | h1
    · exact (slab_8 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (159 / 50 : ℝ) with h1 | h1
    · exact (slab_9 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (16 / 5 : ℝ) with h1 | h1
    · exact (slab_10 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (161 / 50 : ℝ) with h1 | h1
    · exact (slab_11 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (81 / 25 : ℝ) with h1 | h1
    · exact (slab_12 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (163 / 50 : ℝ) with h1 | h1
    · exact (slab_13 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (82 / 25 : ℝ) with h1 | h1
    · exact (slab_14 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (33 / 10 : ℝ) with h1 | h1
    · exact (slab_15 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (83 / 25 : ℝ) with h1 | h1
    · exact (slab_16 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (167 / 50 : ℝ) with h1 | h1
    · exact (slab_17 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (84 / 25 : ℝ) with h1 | h1
    · exact (slab_18 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (169 / 50 : ℝ) with h1 | h1
    · exact (slab_19 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (17 / 5 : ℝ) with h1 | h1
    · exact (slab_20 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (171 / 50 : ℝ) with h1 | h1
    · exact (slab_21 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (86 / 25 : ℝ) with h1 | h1
    · exact (slab_22 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (173 / 50 : ℝ) with h1 | h1
    · exact (slab_23 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    rcases le_total t (87 / 25 : ℝ) with h1 | h1
    · exact (slab_24 hω ⟨by linarith [ht.1], h1⟩).trans (by norm_num)
    · exact (slab_25 hω ⟨by linarith [ht.1], by linarith [h35]⟩).trans (by norm_num)
  · exact (buchstab_le_5618 hω (le_of_lt (lt_of_not_ge h35))).trans (by norm_num)

/-! ## Tools for the fourth `r0j13` middle sub window

Two inputs: the exact reciprocal mass of the separated box against the plain kernel
`1 / ((∏ x) * x 1)`, and the uniform cap `omega u ≤ 5624 / 10000` from `3.14` on. -/

/-- `∫ y in a..b, (y * y)⁻¹ = a⁻¹ - b⁻¹` for `0 < a ≤ b`. -/
private theorem inv_sq_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y * y)⁻¹) = a⁻¹ - b⁻¹ := by
  have hy0 : ∀ y ∈ Set.uIcc a b, y ≠ 0 := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (lt_of_lt_of_le ha h1).ne'
    · exact (lt_of_lt_of_le (ha.trans_le hab) h1).ne'
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y * y)⁻¹) y := by
    intro y hy
    have h := (hasDerivAt_inv (hy0 y hy)).neg
    have he : (y * y)⁻¹ = -(-((y ^ 2)⁻¹)) := by rw [pow_two, neg_neg]
    rw [he]
    exact h
  have hcont : ContinuousOn (fun y : ℝ => (y * y)⁻¹) (Set.uIcc a b) := by
    have hm : ContinuousOn (fun y : ℝ => y * y) (Set.uIcc a b) := by fun_prop
    exact hm.inv₀ (fun y hy => mul_ne_zero (hy0 y hy) (hy0 y hy))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h' : (∫ y in a..b, (y * y)⁻¹) = -(b⁻¹) - -(a⁻¹) := by simpa using h
  rw [h']
  ring

/-- The exact reciprocal mass of the separated box of `r0j13`, bounded by `43794 / 1000000`
through the closed form `log (454 / 353) * (63 / 100) * log (29 / 22)`. -/
private theorem r0j13_kernel_mass_le :
    (∫ x in domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)),
      1 / ((∏ j, x j) * x 1)) ≤ (43796 / 1000000 : ℝ) := by
  classical
  have hsep : ∀ i j : Fin 3, i < j →
      ((r0j13_hi i : ℝ)) ≤ ((r0j13_lo j : ℝ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r0j13_lo, r0j13_hi] <;> norm_num
  have hpos : ∀ j : Fin 3, (0 : ℝ) < (r0j13_lo j : ℝ) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo]
  have hle : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ ((r0j13_hi j : ℝ)) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi]
  have hlog1 : Real.log ((454 : ℝ) / 353) ≤ (251629142 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((454 : ℝ) / 353)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hlog2 : Real.log ((29 : ℝ) / 22) ≤ (276253378 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((29 : ℝ) / 22)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hbox : domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) =
      Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) := by
    rw [domain_eq_box_of_separated _ _ hsep]
    ext x
    exact ⟨fun h j _ => ⟨h.1 j, h.2 j⟩,
      fun h => ⟨fun j => (h j (Set.mem_univ j)).1, fun j => (h j (Set.mem_univ j)).2⟩⟩
  rw [hbox]
  set g : (j : Fin 3) → ℝ → ℝ := fun j y =>
    (Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))).indicator
      (fun y => if j = 1 then (y * y)⁻¹ else y⁻¹) y with hg
  have hfac : ∀ x : Fin 3 → ℝ, (∏ j, g j (x j)) =
      (Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ)))).indicator
        (fun x => 1 / ((∏ j, x j) * x 1)) x := by
    intro x
    by_cases hx : x ∈ Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ)))
    · rw [Set.indicator_of_mem hx]
      have hxj : ∀ j : Fin 3, x j ∈ Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ)) :=
        fun j => hx j (Set.mem_univ j)
      have hgx : ∀ j : Fin 3, g j (x j) = if j = 1 then (x j * x j)⁻¹ else (x j)⁻¹ := by
        intro j
        rw [hg]
        exact Set.indicator_of_mem (hxj j) _
      rw [Finset.prod_congr rfl (fun j _ => hgx j), Fin.prod_univ_three]
      simp only [show ((0 : Fin 3) = 1) = False by decide,
        show ((1 : Fin 3) = 1) = True by decide,
        show ((2 : Fin 3) = 1) = False by decide, if_true, if_false]
      have h0 : x 0 ≠ 0 := ((hpos 0).trans_le (hxj 0).1).ne'
      have h1 : x 1 ≠ 0 := ((hpos 1).trans_le (hxj 1).1).ne'
      have h2 : x 2 ≠ 0 := ((hpos 2).trans_le (hxj 2).1).ne'
      rw [Fin.prod_univ_three (f := fun j : Fin 3 => x j)]
      field_simp
      try ring
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      obtain ⟨j, hj⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [hg]
        exact Set.indicator_of_notMem
          (f := fun y => if j = 1 then (y * y)⁻¹ else y⁻¹) hj)
  have e0 : (∫ y : ℝ, g 0 y) = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) := by
    rw [hg]
    simp only [show ((0 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 0),
      integral_inv_of_pos (hpos 0) ((hpos 0).trans_le (hle 0))]
  have e1 : (∫ y : ℝ, g 1 y) = ((r0j13_lo 1 : ℝ))⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹ := by
    rw [hg]
    simp only [show ((1 : Fin 3) = 1) = True by decide, if_true]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 1)]
    exact inv_sq_interval (hpos 1) (hle 1)
  have e2 : (∫ y : ℝ, g 2 y) = Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) := by
    rw [hg]
    simp only [show ((2 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 2),
      integral_inv_of_pos (hpos 2) ((hpos 2).trans_le (hle 2))]
  have hmass : (∫ x in Set.univ.pi
        (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))),
        1 / ((∏ j, x j) * x 1)) =
      Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
        (((r0j13_lo 1 : ℝ))⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) := by
    have hstep : (∫ x in Set.univ.pi
        (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))),
        1 / ((∏ j, x j) * x 1)) = ∫ x : Fin 3 → ℝ, ∏ j, g j (x j) := by
      rw [← MeasureTheory.integral_indicator
        (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      exact (hfac x).symm
    rw [hstep, MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod g, Fin.prod_univ_three, e0, e1, e2]
  rw [hmass,
    show (((r0j13_lo 1 : ℝ))⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) = (63 : ℝ) / 100 by
      norm_num [r0j13_lo, r0j13_hi]]
  have hl0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ (251629142 / 1000000000 : ℝ) := by
    have he : ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) = (454 : ℝ) / 353 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]; exact hlog1
  have hl2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ (276253378 / 1000000000 : ℝ) := by
    have he : ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) = (29 : ℝ) / 22 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]; exact hlog2
  have hp2 : (0 : ℝ) ≤ Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (hpos 2)]; linarith [hle 2])
  calc Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * ((63 : ℝ) / 100) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))
      ≤ (251629142 / 1000000000 : ℝ) * (63 / 100) * (276253378 / 1000000000 : ℝ) := by
        refine mul_le_mul (mul_le_mul hl0 le_rfl (by norm_num) (by norm_num)) hl2 hp2
          (by norm_num)
    _ ≤ (43796 / 1000000 : ℝ) := by norm_num

/-- A corner bound puts the kernel argument above `A` on the whole ordered box. -/
private theorem corner_ge {lo hi : Fin 3 → ℚ} {φ A P : ℝ} (hA : 0 ≤ A)
    (hlo : ∀ j, 0 < lo j) (hφ : P ≤ φ)
    (hcorner : A * (hi 1 : ℝ) + ∑ j, (hi j : ℝ) ≤ P)
    {x : Fin 3 → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    A ≤ (φ - ∑ j, x j) / x 1 := by
  have hx1 : (0 : ℝ) < x 1 := by
    have h : (0 : ℝ) < (lo 1 : ℝ) := by exact_mod_cast hlo 1
    exact h.trans_le (hx.2 1).1
  exact Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := A) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hA ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ hcorner

/-- A uniform cap on the whole ordered box, compared against the plain reciprocal kernel. -/
private theorem integral_le_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {n : ℕ}
    (lo hi : Fin (n + 2) → ℚ) {φ A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hcap : ∀ u : ℝ, A ≤ u → ω u ≤ C) (hlo : ∀ j, 0 < lo j)
    (harg : ∀ x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
      A ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩) :
    buchstabIntegral ω n (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ ≤
      C * ∫ x in domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
        1 / ((∏ j, x j) * x ⟨n, by omega⟩) := by
  have hl (j : Fin (n + 2)) : (0 : ℝ) < lo j := by exact_mod_cast hlo j
  have hf := kernel_integrable_above_one hω (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ hl
    (fun x hx => hA.trans (harg x hx))
  have hp (x : Fin (n + 2) → ℝ) (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)))
      (j : Fin (n + 2)) : 0 < x j := (hl j).trans_le (hx.2 j).1
  have hcont : ContinuousOn
      (fun x : Fin (n + 2) → ℝ => ((∏ j, x j) * x ⟨n, by omega⟩)⁻¹)
      (domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) := by
    have hd : ContinuousOn (fun x : Fin (n + 2) → ℝ => (∏ j, x j) * x ⟨n, by omega⟩)
        (domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) := by fun_prop
    exact hd.inv₀ (fun x hx => (mul_pos (prod_pos fun j _ => hp x hx j) (hp x hx _)).ne')
  have hK : IsCompact (domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :=
    Wu04I1.domain_isCompact _ _
  have hg : IntegrableOn
      (fun x : Fin (n + 2) → ℝ => 1 / ((∏ j, x j) * x ⟨n, by omega⟩))
      (domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) volume := by
    have h2 : IntegrableOn
        (fun x : Fin (n + 2) → ℝ => ((∏ j, x j) * x ⟨n, by omega⟩)⁻¹)
        (domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) volume :=
      ContinuousOn.integrableOn_compact hK hcont
    simpa only [one_div] using h2
  have hm := setIntegral_mono_on hf (hg.const_mul C) hK.measurableSet (fun x hx => by
      have hd : 0 < (∏ j, x j) * x ⟨n, by omega⟩ :=
        mul_pos (prod_pos fun j _ => hp x hx j) (hp x hx _)
      have hw := div_le_div_of_nonneg_right (hcap _ (harg x hx)) hd.le
      calc _ ≤ C / ((∏ j, x j) * x ⟨n, by omega⟩) := hw
        _ = C * (1 / ((∏ j, x j) * x ⟨n, by omega⟩)) := by ring)
  simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm



/-! ## The middle window of `r0j10` from a corner quadrature of the kernel argument

The step cap on Buchstab's function above two, combined with a six slice corner cover of the
sublevel sets of the kernel argument. Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. -/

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

/-- The reciprocal kernel is integrable on the ordered domain of the cell.
Wu 2004 pages 9 and 26, derived compact-domain fact. -/
private theorem recip_integrable :
    IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
  have hpos : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ∀ j, 0 < x j := by
    intro x hx j
    have h : (0 : ℝ) < (r0j10_lo j : ℝ) := by fin_cases j <;> norm_num [r0j10_lo]
    exact h.trans_le (hx.2 j).1
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  exact ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx =>
    (mul_pos (prod_pos fun j _ => hpos x hx j) (hpos x hx 1)).ne')

/-- The reciprocal kernel integral over the whole cell is at most its polynomial moment.
Wu 2004 page 26, derived polynomial quadrature. -/
private theorem recip_integral_le :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) ≤
      ((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000) := by
  have h := setIntegral_mono_on recip_integrable (cellPoly_integrable 4 (1 : Fin 3) r0j10_lo r0j10_hi)
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      simpa using reciprocal_le_cellPoly 4 (1 : Fin 3) r0j10_lo r0j10_hi
        (fun j => by fin_cases j <;> norm_num [r0j10_lo])
        (fun j => by fin_cases j <;> norm_num [r0j10_lo, r0j10_hi]) hx)
  rw [r0j10_integral] at h
  exact h

/-- The domain of the cell has finite volume. -/
private theorem domain_ne_top :
    volume (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) ≠ ⊤ := by
  have hle : volume (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) ≤
      volume (Set.Icc (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) :=
    measure_mono (fun x hx => ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩)
  refine ne_top_of_le_ne_top ?_ hle
  rw [volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- The integral of a box indicator over the cell is at most the box volume.
Wu 2004 page 26, derived volume bookkeeping. -/
private theorem box_integral_le {blo bhi : Fin 3 → ℝ} (hle : blo ≤ bhi) :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (Set.Icc blo bhi).indicator (fun _ => (1 : ℝ)) x) ≤ ∏ j, (bhi j - blo j) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have hb : volume (Set.Icc blo bhi) ≠ ⊤ := by
    rw [volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
  exact (ENNReal.toReal_mono hb (measure_mono (Set.inter_subset_right))).trans_eq
    (volume_Icc_pi_toReal hle)

/-- On the part of the cell where the kernel argument is below `A`, the reciprocal kernel
lies below a six step majorant built from the corner geometry.
Wu 2004 page 26, derived corner bookkeeping. -/
private theorem recip_step {φ A : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hA : (-2 : ℝ) < A)
    (t : Fin 7 → ℚ) (z : Fin 6 → ℚ)
    (ht0 : (t 0 : ℝ) ≤ (21 / 10 - 5 / 11) / (2 + A))
    (ht6 : (t 6 : ℝ) = 10 / 29)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc) (hzp : ∀ i : Fin 6, (0 : ℚ) < z i)
    (hz : ∀ i : Fin 6, (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)))
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)))
    (hlt : (φ - ∑ j, x j) / x 1 < A) :
    1 / ((∏ j, x j) * x 1) ≤ ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
      (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x := by
  have hxlo : ∀ j, (0 : ℝ) < x j := by
    intro j
    have h : (0 : ℝ) < (r0j10_lo j : ℝ) := by fin_cases j <;> norm_num [r0j10_lo]
    exact h.trans_le (hx.2 j).1
  have hx1 : (0 : ℝ) < x 1 := hxlo 1
  have h01 : x 0 ≤ x 1 := hx.1 (by decide)
  have hx2top : x 2 ≤ (5 / 11 : ℝ) := by
    have h := (hx.2 2).2
    simpa [r0j10_hi] using h
  -- the argument bound forces `x₂` to be large
  have hdiv : φ - ∑ j, x j < A * x 1 := (div_lt_iff₀ hx1).mp hlt
  have hsum : ∑ j, x j = x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]
  have hx2low : (21 / 10 : ℝ) - (2 + A) * x 1 < x 2 := by
    have := hdiv
    rw [hsum] at this
    nlinarith [this, hφ, h01]
  have hx1low : (t 0 : ℝ) ≤ x 1 := by
    have h2A : (0 : ℝ) < 2 + A := by linarith
    have h5 : (21 / 10 : ℝ) - (2 + A) * x 1 < 5 / 11 := lt_of_lt_of_le hx2low hx2top
    have h6 := ht0
    rw [le_div_iff₀ h2A] at h6
    nlinarith [h5, h6]
  obtain ⟨hx0lo, hx0hi⟩ := hx.2 0
  obtain ⟨hx1lo, hx1hi⟩ := hx.2 1
  have hmain : ∀ i : Fin 6, (t i.castSucc : ℝ) ≤ x 1 → x 1 ≤ (t i.succ : ℝ) →
      1 / ((∏ j, x j) * x 1) ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x := by
    intro i h1 h2
    have htpos : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
    have hzpos : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
    have hzi : (z i : ℝ) ≤ x 2 := by
      have h1' : (21 / 10 : ℝ) - (2 + A) * (t i.succ : ℝ) ≤
          (21 / 10 : ℝ) - (2 + A) * x 1 := by nlinarith [h2, hA]
      have h2' : (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)) := hz i
      have h3' : (10 / 29 : ℝ) ≤ x 2 := by
        have h : (r0j10_lo 2 : ℝ) ≤ x 2 := (hx.2 2).1
        norm_num [r0j10_lo] at h
        exact h
      have := max_le h3' (le_of_lt (lt_of_le_of_lt h1' hx2low))
      linarith [h2']
    have hmem : x ∈ Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ)) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · fin_cases j
        · simpa [r0j10_lo] using hx0lo
        · simpa using h1
        · simpa using hzi
      · fin_cases j
        · simpa [r0j10_hi] using hx0hi
        · simpa using h2
        · simpa using hx2top
    rw [Set.indicator_of_mem hmem, mul_one]
    have hpR : (0 : ℝ) < (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) := by
      refine mul_pos (mul_pos (by norm_num) (pow_pos htpos 2)) hzpos
    have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
        1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
      push_cast
      ring
    have hcpos : (0 : ℝ) < (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) := by
      rw [hcoe]
      exact one_div_pos.mpr hpR
    rw [div_le_iff₀ (mul_pos (prod_pos fun j _ => hxlo j) hx1)]
    have hprod : (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) ≤ (∏ j, x j) * x 1 := by
      rw [Fin.prod_univ_three]
      have s1 : (100 / 353 : ℝ) * (t i.castSucc : ℝ) ≤ x 0 * x 1 :=
        mul_le_mul (by simpa [r0j10_lo] using hx0lo) h1 (le_of_lt htpos) (le_of_lt (hxlo 0))
      have s2 : ((100 / 353 : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ) ≤
          (x 0 * x 1) * x 1 :=
        mul_le_mul s1 h1 (le_of_lt htpos) (mul_pos (hxlo 0) (hxlo 1)).le
      have s3 : (((100 / 353 : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ)) * (z i : ℝ) ≤
          ((x 0 * x 1) * x 1) * x 2 :=
        mul_le_mul s2 hzi (le_of_lt hzpos) (mul_pos (mul_pos (hxlo 0) (hxlo 1)) (hxlo 1)).le
      nlinarith [s3]
    have hcast : (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) * ((100 / 353 : ℝ) *
        (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) = 1 := by
      rw [hcoe]
      exact div_mul_cancel₀ 1 hpR.ne'
    calc (1 : ℝ) = (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
          ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := hcast.symm
      _ ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
          ((∏ j, x j) * x 1) := mul_le_mul_of_nonneg_left hprod (le_of_lt hcpos)
  have hnonneg : ∀ i : Fin 6, (0 : ℝ) ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
      (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x := by
    intro i
    refine mul_nonneg (le_of_lt ?_) ?_
    · have hp : (0 : ℚ) < (100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i) :=
        mul_pos (mul_pos (by norm_num) (pow_pos (hcp i) 2)) (hzp i)
      have hpR : (0 : ℝ) < (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) := by
        have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
        have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
        exact mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2
      have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
          1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
        push_cast
        ring
      rw [hcoe]
      exact one_div_pos.mpr hpR
    · rw [Set.indicator]
      split_ifs <;> norm_num
  rcases le_total (x 1) (t 1 : ℝ) with h1 | h1
  · refine (hmain 0 hx1low h1).trans ?_
    exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
      (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 0)
  · rcases le_total (x 1) (t 2 : ℝ) with h2 | h2
    · refine (hmain 1 h1 h2).trans ?_
      exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
        (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 1)
    · rcases le_total (x 1) (t 3 : ℝ) with h3 | h3
      · refine (hmain 2 h2 h3).trans ?_
        exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
          (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 2)
      · rcases le_total (x 1) (t 4 : ℝ) with h4 | h4
        · refine (hmain 3 h3 h4).trans ?_
          exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
            (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
              (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
              (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 3)
        · rcases le_total (x 1) (t 5 : ℝ) with h5 | h5
          · refine (hmain 4 h4 h5).trans ?_
            exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
              (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
                (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
                (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 4)
          · refine (hmain 5 h5 ?_).trans ?_
            · rw [show (t (Fin.succ 5) : ℚ) = t 6 from rfl, ht6]
              simpa [r0j10_hi] using hx1hi
            · exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
                (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
                  (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 5)

/-- The corner quadrature bound for one window. Wu 2004 page 26, derived corner bookkeeping. -/
private theorem window_step_bound {φ A : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hA : (-2 : ℝ) < A)
    (t : Fin 7 → ℚ) (z : Fin 6 → ℚ)
    (ht0 : (t 0 : ℝ) ≤ (21 / 10 - 5 / 11) / (2 + A))
    (ht6 : (t 6 : ℝ) = 10 / 29)
    (htmono : ∀ i : Fin 6, t i.castSucc ≤ t i.succ)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc) (hzp : ∀ i : Fin 6, (0 : ℚ) < z i)
    (hzb : ∀ i : Fin 6, z i ≤ 5 / 11)
    (hz : ∀ i : Fin 6, (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)))
    {Q : ℚ}
    (hQ : (∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ)) ≤ Q) :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)) ≤ (Q : ℝ) := by
  have hvol : ∀ i : Fin 6,
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) ≤
      ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) := by
    intro i
    have hle : (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ)) ≤
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ)) := by
      intro j
      fin_cases j
      · norm_num
      · simpa using htmono i
      · have h' : ((z i : ℚ) : ℝ) ≤ ((5 / 11 : ℚ) : ℝ) := by exact_mod_cast hzb i
        simpa using h'
    refine (box_integral_le hle).trans_eq ?_
    rw [Fin.prod_univ_three]
    push_cast
    norm_num
  have hSmeas : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < A} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hInt2 : IntegrableOn (fun x : Fin 3 → ℝ =>
      ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    apply integrable_finset_sum
    intro i _
    exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  refine (setIntegral_mono_on
    (show IntegrableOn (fun x : Fin 3 → ℝ =>
        if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume from
      MeasureTheory.IntegrableOn.indicator recip_integrable hSmeas) hInt2
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      by_cases h : (φ - ∑ j, x j) / x 1 < A
      · rw [if_pos h]
        exact recip_step hφ hA t z ht0 ht6 hcp hzp hz hx h
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun i _ => by
          refine mul_nonneg ?_ ?_
          · have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
            have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
            have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
                1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
              push_cast
              ring
            rw [hcoe]
            exact (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2)).le
          · rw [Set.indicator]
            split_ifs <;> norm_num))).trans ?_
  have hstep : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) =
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [MeasureTheory.integral_const_mul]
    · intro i _
      exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  rw [hstep]
  have hmid : (∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x)) ≤
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℝ) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
    have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
    have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
        1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
      push_cast
      ring
    have hpos : (0 : ℝ) ≤ ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) := by
      rw [hcoe]
      exact (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2)).le
    exact mul_le_mul_of_nonneg_left (hvol i) hpos
  have hQ' : (∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) ≤ Q := hQ
  have hcastsum : ((∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) : ℝ) =
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) := by
    push_cast
    ring
  have hQ'' : ((∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hQ'
  rw [hcastsum] at hQ''
  linarith [hmid, hQ'']

/-- The middle window of `r0j10` for every `phi` from `21 / 10` on, by the corner quadrature
of the sublevel sets of the kernel argument against the step cap. Wu 2004 Lemma 5.2 page 26,
D2,10, Table 1 row 1 page 30. -/
private theorem mid_r0j10 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {φ : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  have hlopos : ∀ j, (0 : ℝ) < (r0j10_lo j : ℝ) := fun j => by
    fin_cases j <;> norm_num [r0j10_lo]
  have harg2 : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (hlopos 1).trans_le (hx.2 1).1
    refine Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (21 / 10 : ℝ))
      (lo := fun j => (r0j10_lo j : ℝ)) (hi := fun j => (r0j10_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ ?_
    norm_num [r0j10_hi, Fin.sum_univ_three]
  have hT1 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (3469 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (3 : ℝ)) (by norm_num) (Q := (3469 / 1000000 : ℚ))
        (t := ![329 / 1000, 3847 / 11600, 4847 / 14500, 19541 / 58000, 9847 / 29000, 19847 / 58000, 10 / 29])
        (z := ![205 / 464, 1243 / 2900, 4819 / 11600, 2333 / 5800, 4513 / 11600, 109 / 290])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT2 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (5314 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (61 / 20 : ℝ)) (by norm_num) (Q := (5314 / 1000000 : ℚ))
        (t := ![1629 / 5000, 57241 / 174000, 72241 / 217500, 97241 / 290000, 147241 / 435000, 297241 / 870000, 10 / 29])
        (z := ![1526659 / 3480000, 1838659 / 4350000, 2358659 / 5800000, 3398659 / 8700000, 6518659 / 17400000, 52 / 145])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT3 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (7549 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (31 / 10 : ℝ)) (by norm_num) (Q := (7549 / 1000000 : ℚ))
        (t := ![1613 / 5000, 56777 / 174000, 71777 / 217500, 96777 / 290000, 146777 / 435000, 296777 / 870000, 10 / 29])
        (z := ![252791 / 580000, 302291 / 725000, 1154373 / 2900000, 549791 / 1450000, 1044791 / 2900000, 10 / 29])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT1' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (3469 / 1000000 : ℝ) := hT1
  have hT2' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (5314 / 1000000 : ℝ) := hT2
  have hT3' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (7549 / 1000000 : ℝ) := hT3
  have hgI : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := recip_integrable
  have hm1 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm2 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm3 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hf1I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm1
  have hf2I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm2
  have hf3I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm3
  have hfI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    kernel_integrable_above_one hω _ _ φ hlopos (fun x hx => le_trans (by norm_num) (harg2 x hx))
  set P1 : (Fin 3 → ℝ) → ℝ := fun x => (563 / 1000 : ℝ) * (1 / ((∏ j, x j) * x 1)) with hP1
  set P2 : (Fin 3 → ℝ) → ℝ := fun x => (1 / 1000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP2
  set P3 : (Fin 3 → ℝ) → ℝ := fun x => (4 / 10000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP3
  set P4 : (Fin 3 → ℝ) → ℝ := fun x => (2744 / 1000000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP4
  have hP1I : IntegrableOn P1 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP1]; exact hgI.const_mul _
  have hP2I : IntegrableOn P2 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP2]; exact hf1I.const_mul _
  have hP3I : IntegrableOn P3 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP3]; exact hf2I.const_mul _
  have hP4I : IntegrableOn P4 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP4]; exact hf3I.const_mul _
  have hpt : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ P1 x + P2 x + P3 x + P4 x := by
    intro x hx
    have hDp : (0 : ℝ) < (∏ j, x j) * x 1 := by
      have hp : ∀ j, (0 : ℝ) < x j := fun j => (hlopos j).trans_le (hx.2 j).1
      exact mul_pos (prod_pos fun j _ => hp j) (hp 1)
    have hc := omega_chain hω (harg2 x hx)
    have e1 : (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} from h),
          if_neg h, zero_div]
    have e2 : (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} from h),
          if_neg h, zero_div]
    have e3 : (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (3 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h),
          if_neg h, zero_div]
    calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)
        ≤ ((563 / 1000 : ℝ) + (564 / 1000 - 563 / 1000) *
              (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then 1 else 0)
            + (5644 / 10000 - 564 / 1000) *
              (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then 1 else 0)
            + (567144 / 1000000 - 5644 / 10000) *
              (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 else 0)) /
            ((∏ j, x j) * x 1) := div_le_div_of_nonneg_right hc hDp.le
      _ = (563 / 1000 : ℝ) * (1 / ((∏ j, x j) * x 1))
            + (1 / 1000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1))
            + (4 / 10000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1))
            + (2744 / 1000000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1)) := by
          field_simp
          ring
      _ = P1 x + P2 x + P3 x + P4 x := by
          rw [hP1, hP2, hP3, hP4, e1, e2, e3]
  have hRint : IntegrableOn (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    ((hP1I.add hP2I).add hP3I).add hP4I
  have hmono := setIntegral_mono_on hfI hRint
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  have hP1v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x) =
      (563 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) := by
    rw [hP1]
    exact MeasureTheory.integral_const_mul _ _
  have hP2v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P2 x) =
      (1 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP2]
    exact MeasureTheory.integral_const_mul _ _
  have hP3v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P3 x) =
      (4 / 10000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP3]
    exact MeasureTheory.integral_const_mul _ _
  have hP4v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P4 x) =
      (2744 / 1000000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP4]
    exact MeasureTheory.integral_const_mul _ _
  have h12 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x) = (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P2 x) :=
    MeasureTheory.integral_add hP1I hP2I
  have h123 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x + P3 x) =
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x + P2 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P3 x) :=
    MeasureTheory.integral_add (hP1I.add hP2I) hP3I
  have h1234 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x + P3 x + P4 x) =
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x + P2 x + P3 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P4 x) :=
    MeasureTheory.integral_add ((hP1I.add hP2I).add hP3I) hP4I
  have hM : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      1 / ((∏ j, x j) * x 1)) ≤
      ((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000) := recip_integral_le
  have hfin : (563 / 1000 : ℝ) * (((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000))
      + (1 / 1000 : ℝ) * (7549 / 1000000 : ℝ) + (4 / 10000 : ℝ) * (5314 / 1000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (3469 / 1000000 : ℝ) ≤ ((9342453 / 1000000000) : ℝ) := by
    norm_num
  have key : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) ≤
      (563 / 1000 : ℝ) * (((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000))
      + (1 / 1000 : ℝ) * (7549 / 1000000 : ℝ) + (4 / 10000 : ℝ) * (5314 / 1000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (3469 / 1000000 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 563 / 1000)
    have e2 := mul_le_mul_of_nonneg_left hT3' (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have e3 := mul_le_mul_of_nonneg_left hT2' (by norm_num : (0 : ℝ) ≤ 4 / 10000)
    have e4 := mul_le_mul_of_nonneg_left hT1' (by norm_num : (0 : ℝ) ≤ 2744 / 1000000)
    rw [h1234, h123, h12, hP1v, hP2v, hP3v, hP4v] at hmono
    linarith [hmono, e1, e2, e3, e4]
  calc buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ
      = (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) := rfl
    _ ≤ _ := key
    _ ≤ _ := hfin

set_option maxHeartbeats 4000000

/-! ## The middle window of `r0j11` from a corner quadrature of the kernel argument

The step cap on Buchstab's function above two, combined with a three by six corner cover of the
sublevel sets of the kernel argument. Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30. -/

/-- The reciprocal kernel is integrable on the ordered domain of the `r0j11` cell. -/
private theorem recip_integrable_11 :
    IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by
  have hpos : ∀ x ∈ domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)),
      ∀ j, 0 < x j := by
    intro x hx j
    have h : (0 : ℝ) < (r0j11_lo j : ℝ) := by fin_cases j <;> norm_num [r0j11_lo]
    exact h.trans_le (hx.2 j).1
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  exact ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx =>
    (mul_pos (prod_pos fun j _ => hpos x hx j) (hpos x hx 1)).ne')

/-- The reciprocal kernel integral over the whole `r0j11` cell is at most its polynomial moment. -/
private theorem recip_integral_le_11 :
    (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) ≤
      ((9839993996114040077656413833130680045727607699 : ℝ) /
        1224531946652053838544588869179773775692214788000) := by
  have h := setIntegral_mono_on recip_integrable_11
    (cellPoly_integrable 4 (1 : Fin 3) r0j11_lo r0j11_hi)
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      simpa using reciprocal_le_cellPoly 4 (1 : Fin 3) r0j11_lo r0j11_hi
        (fun j => by fin_cases j <;> norm_num [r0j11_lo])
        (fun j => by fin_cases j <;> norm_num [r0j11_lo, r0j11_hi]) hx)
  rw [r0j11_integral] at h
  exact h

/-- The `r0j11` cell has finite volume. -/
private theorem domain_ne_top_11 :
    volume (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) ≠ ⊤ := by
  have hle : volume (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) ≤
      volume (Set.Icc (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) :=
    measure_mono (fun x hx => ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩)
  refine ne_top_of_le_ne_top ?_ hle
  rw [volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- The integral of a box indicator over the `r0j11` cell is at most the box volume. -/
private theorem box_integral_le_11 {blo bhi : Fin 3 → ℝ} (hle : blo ≤ bhi) :
    (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)),
        (Set.Icc blo bhi).indicator (fun _ => (1 : ℝ)) x) ≤ ∏ j, (bhi j - blo j) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have hb : volume (Set.Icc blo bhi) ≠ ⊤ := by
    rw [volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
  exact (ENNReal.toReal_mono hb (measure_mono (Set.inter_subset_right))).trans_eq
    (volume_Icc_pi_toReal hle)

/-- On the part of the `r0j11` cell where the kernel argument is below `A`, the reciprocal kernel
lies below an eighteen box majorant built from the corner geometry. -/
private theorem recip_step_11 {φ A : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) (hA : (-1 : ℝ) < A)
    (s : Fin 4 → ℚ) (t : Fin 7 → ℚ) (z : Fin 3 → Fin 6 → ℚ)
    (hs0 : (s 0 : ℝ) = 100 / 353) (hs3 : (s 3 : ℝ) = 10 / 29)
    (hsmono : ∀ j : Fin 3, s j.castSucc ≤ s j.succ) (hsp : ∀ j : Fin 4, (0 : ℚ) < s j)
    (ht0 : (t 0 : ℝ) ≤ (11 / 5 - 10 / 29 - 25 / 61) / (1 + A))
    (ht6 : (t 6 : ℝ) = 25 / 61) (htmono : ∀ i : Fin 6, t i.castSucc ≤ t i.succ)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc)
    (hzp : ∀ (j : Fin 3) (i : Fin 6), (0 : ℚ) < z j i)
    (hz : ∀ (j : Fin 3) (i : Fin 6), (z j i : ℝ) ≤
      max (10 / 29) (max (t i.castSucc : ℝ) (11 / 5 - (s j.succ : ℝ) - (1 + A) * (t i.succ : ℝ))))
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))
    (hlt : (φ - ∑ j, x j) / x 1 < A) :
    1 / ((∏ j, x j) * x 1) ≤
      ∑ j : Fin 3, ∑ i : Fin 6,
        (1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) *
          (Set.Icc (fun k => (((![(s j.castSucc : ℚ), (t i.castSucc : ℚ), (z j i : ℚ)] : Fin 3 → ℚ) k) : ℝ))
            (fun k => (((![(s j.succ : ℚ), (t i.succ : ℚ), (25 / 61 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
            (fun _ => (1 : ℝ)) x := by
  set c : Fin 3 → Fin 6 → ℝ :=
    fun j i => ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ) with hc
  set bx : Fin 3 → Fin 6 → Set (Fin 3 → ℝ) := fun j i =>
    Set.Icc (fun k => (((![(s j.castSucc : ℚ), (t i.castSucc : ℚ), (z j i : ℚ)] : Fin 3 → ℚ) k) : ℝ))
      (fun k => (((![(s j.succ : ℚ), (t i.succ : ℚ), (25 / 61 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) with hbx
  have hxlo : ∀ k : Fin 3, (0 : ℝ) < x k := by
    intro k
    have h : (0 : ℝ) < (r0j11_lo k : ℝ) := by fin_cases k <;> norm_num [r0j11_lo]
    exact h.trans_le (hx.2 k).1
  have hx1 : (0 : ℝ) < x 1 := hxlo 1
  have hx2top : x 2 ≤ (25 / 61 : ℝ) := by
    have h := (hx.2 2).2
    simpa [r0j11_hi] using h
  have hx0top : x 0 ≤ (10 / 29 : ℝ) := by
    have h := (hx.2 0).2
    simpa [r0j11_hi] using h
  have hx2bot : (10 / 29 : ℝ) ≤ x 2 := by
    have h := (hx.2 2).1
    simpa [r0j11_lo] using h
  have hx0lo : (100 / 353 : ℝ) ≤ x 0 := by
    have h := (hx.2 0).1
    simpa [r0j11_lo] using h
  have h12 : x 1 ≤ x 2 := hx.1 (by decide)
  have hdiv : φ - ∑ j, x j < A * x 1 := (div_lt_iff₀ hx1).mp hlt
  have hsum : ∑ j, x j = x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]
  have hx2low : (11 / 5 : ℝ) - 10 / 29 - (1 + A) * x 1 < x 2 := by
    have h := hdiv
    rw [hsum] at h
    nlinarith [h, hφ, hx0top]
  have hx1low : (t 0 : ℝ) ≤ x 1 := by
    have h1A : (0 : ℝ) < 1 + A := by linarith
    have h5 : (11 / 5 : ℝ) - 10 / 29 - (1 + A) * x 1 < 25 / 61 := lt_of_lt_of_le hx2low hx2top
    have h6 := ht0
    rw [le_div_iff₀ h1A] at h6
    nlinarith [h5, h6]
  have hzi : ∀ (j : Fin 3) (i : Fin 6), x 0 ≤ (s j.succ : ℝ) → (t i.castSucc : ℝ) ≤ x 1 →
      x 1 ≤ (t i.succ : ℝ) → (z j i : ℝ) ≤ x 2 := by
    intro j i h0b h1 h2
    have hdiv' : φ - x 0 - x 1 - x 2 < A * x 1 := by
      have h := hdiv
      rw [hsum] at h
      linarith [h]
    have hmul : (1 + A) * x 1 ≤ (1 + A) * (t i.succ : ℝ) := by nlinarith [h2, hA]
    have hlow : (11 / 5 : ℝ) - (s j.succ : ℝ) - (1 + A) * (t i.succ : ℝ) < x 2 := by
      nlinarith [hdiv', hφ, h0b, hmul]
    have hb := hz j i
    have hm : (t i.castSucc : ℝ) ≤ x 2 := le_trans h1 h12
    exact le_trans hb (max_le hx2bot (max_le hm hlow.le))
  have hmain : ∀ (j : Fin 3) (i : Fin 6), (s j.castSucc : ℝ) ≤ x 0 → x 0 ≤ (s j.succ : ℝ) →
      (t i.castSucc : ℝ) ≤ x 1 → x 1 ≤ (t i.succ : ℝ) → 1 / ((∏ k, x k) * x 1) ≤ c j i := by
    intro j i h0 h0' h1 h2
    have htp : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
    have hsp' : (0 : ℝ) < (s j.castSucc : ℝ) := by exact_mod_cast hsp j.castSucc
    have hzp' : (0 : ℝ) < (z j i : ℝ) := by exact_mod_cast hzp j i
    have hzi' : (z j i : ℝ) ≤ x 2 := hzi j i h0' h1 h2
    have hpR : (0 : ℝ) < (s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ) :=
      mul_pos (mul_pos hsp' (pow_pos htp 2)) hzp'
    have hcoe : ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ) =
        1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ)) := by
      push_cast
      ring
    have hcv : c j i = 1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ)) := hcoe
    rw [hcv, div_le_iff₀ (mul_pos (prod_pos fun k _ => hxlo k) hx1)]
    have hprod : (s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ) ≤
        (∏ k, x k) * x 1 := by
      rw [Fin.prod_univ_three]
      have s1 : (s j.castSucc : ℝ) * (t i.castSucc : ℝ) ≤ x 0 * x 1 :=
        mul_le_mul h0 h1 (le_of_lt htp) (le_of_lt (hxlo 0))
      have s2 : ((s j.castSucc : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ) ≤
          (x 0 * x 1) * x 1 :=
        mul_le_mul s1 h1 (le_of_lt htp) (mul_pos (hxlo 0) (hxlo 1)).le
      have s3 : (((s j.castSucc : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ)) * (z j i : ℝ) ≤
          ((x 0 * x 1) * x 1) * x 2 :=
        mul_le_mul s2 hzi' (le_of_lt hzp')
          (mul_pos (mul_pos (hxlo 0) (hxlo 1)) (hxlo 1)).le
      nlinarith [s3]
    calc (1 : ℝ) = (1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ))) *
          ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ)) := by
          exact (div_mul_cancel₀ 1 hpR.ne').symm
      _ ≤ (1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ))) *
          ((∏ k, x k) * x 1) :=
          mul_le_mul_of_nonneg_left hprod (one_div_pos.mpr hpR).le
  have hnn : ∀ (j : Fin 3) (i : Fin 6), (0 : ℝ) ≤ c j i * (bx j i).indicator (fun _ => (1 : ℝ)) x := by
    intro j i
    have h1 : (0 : ℝ) ≤ c j i := by
      show (0 : ℝ) ≤ ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ)
      have hcoe : ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ) =
          1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ)) := by
        push_cast
        ring
      rw [hcoe]
      exact (one_div_pos.mpr (mul_pos (mul_pos (by exact_mod_cast hsp j.castSucc)
        (pow_pos (by exact_mod_cast hcp i) 2)) (by exact_mod_cast hzp j i))).le
    have h2 : (0 : ℝ) ≤ (bx j i).indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx' : x ∈ bx j i
      · rw [Set.indicator_of_mem hx']
        norm_num
      · rw [Set.indicator_of_notMem hx']
    exact mul_nonneg h1 h2
  obtain ⟨j0, hj0a, hj0b⟩ : ∃ j : Fin 3, (s j.castSucc : ℝ) ≤ x 0 ∧ x 0 ≤ (s j.succ : ℝ) := by
    have h0 : (s 0 : ℝ) ≤ x 0 := by rw [hs0]; exact hx0lo
    have h3 : x 0 ≤ (s 3 : ℝ) := by rw [hs3]; exact hx0top
    rcases le_total (x 0) (s 1 : ℝ) with h | h
    · exact ⟨0, h0, h⟩
    rcases le_total (x 0) (s 2 : ℝ) with h2 | h2
    · exact ⟨1, h, h2⟩
    · exact ⟨2, h2, h3⟩
  obtain ⟨i0, hi0a, hi0b⟩ : ∃ i : Fin 6, (t i.castSucc : ℝ) ≤ x 1 ∧ x 1 ≤ (t i.succ : ℝ) := by
    have h6 : x 1 ≤ (t 6 : ℝ) := by
      rw [ht6]
      have h := (hx.2 1).2
      simpa [r0j11_hi] using h
    rcases le_total (x 1) (t 1 : ℝ) with h | h
    · exact ⟨0, hx1low, h⟩
    rcases le_total (x 1) (t 2 : ℝ) with h2 | h2
    · exact ⟨1, h, h2⟩
    rcases le_total (x 1) (t 3 : ℝ) with h3 | h3
    · exact ⟨2, h2, h3⟩
    rcases le_total (x 1) (t 4 : ℝ) with h4 | h4
    · exact ⟨3, h3, h4⟩
    rcases le_total (x 1) (t 5 : ℝ) with h5 | h5
    · exact ⟨4, h4, h5⟩
    · exact ⟨5, h5, h6⟩
  have hcell : x ∈ bx j0 i0 := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · fin_cases k
      · simpa using hj0a
      · simpa using hi0a
      · simpa using hzi j0 i0 hj0b hi0a hi0b
    · fin_cases k
      · simpa using hj0b
      · simpa using hi0b
      · simpa using hx2top
  have hAt : (bx j0 i0).indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hcell _
  refine le_trans (hmain j0 i0 hj0a hj0b hi0a hi0b) ?_
  calc c j0 i0 = c j0 i0 * (bx j0 i0).indicator (fun _ => (1 : ℝ)) x := by rw [hAt, mul_one]
    _ ≤ ∑ i : Fin 6, c j0 i * (bx j0 i).indicator (fun _ => (1 : ℝ)) x :=
        Finset.single_le_sum (f := fun i : Fin 6 => c j0 i * (bx j0 i).indicator (fun _ => (1 : ℝ)) x)
          (fun i _ => hnn j0 i) (Finset.mem_univ i0)
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 6, c j i * (bx j i).indicator (fun _ => (1 : ℝ)) x :=
        Finset.single_le_sum
          (f := fun j : Fin 3 => ∑ i : Fin 6, c j i * (bx j i).indicator (fun _ => (1 : ℝ)) x)
          (fun j _ => Finset.sum_nonneg (fun i _ => hnn j i)) (Finset.mem_univ j0)

/-- The corner quadrature bound for one window of the `r0j11` cell. -/
private theorem window_step_bound_11 {φ A : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) (hA : (-1 : ℝ) < A)
    (s : Fin 4 → ℚ) (t : Fin 7 → ℚ) (z : Fin 3 → Fin 6 → ℚ)
    (hs0 : (s 0 : ℝ) = 100 / 353) (hs3 : (s 3 : ℝ) = 10 / 29)
    (hsmono : ∀ j : Fin 3, s j.castSucc ≤ s j.succ) (hsp : ∀ j : Fin 4, (0 : ℚ) < s j)
    (ht0 : (t 0 : ℝ) ≤ (11 / 5 - 10 / 29 - 25 / 61) / (1 + A))
    (ht6 : (t 6 : ℝ) = 25 / 61) (htmono : ∀ i : Fin 6, t i.castSucc ≤ t i.succ)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc)
    (hzp : ∀ (j : Fin 3) (i : Fin 6), (0 : ℚ) < z j i)
    (hzb : ∀ (j : Fin 3) (i : Fin 6), z j i ≤ 25 / 61)
    (hz : ∀ (j : Fin 3) (i : Fin 6), (z j i : ℝ) ≤
      max (10 / 29) (max (t i.castSucc : ℝ) (11 / 5 - (s j.succ : ℝ) - (1 + A) * (t i.succ : ℝ))))
    {Q : ℚ}
    (hQ : (∑ j : Fin 3, ∑ i : Fin 6,
        (1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) *
          ((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ)) ≤ Q) :
    (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)) ≤ (Q : ℝ) := by
  set cc : Fin 3 → Fin 6 → ℝ :=
    fun j i => ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ) with hcc
  set ind : Fin 3 → Fin 6 → (Fin 3 → ℝ) → ℝ := fun j i =>
    (Set.Icc (fun k => (((![(s j.castSucc : ℚ), (t i.castSucc : ℚ), (z j i : ℚ)] : Fin 3 → ℚ) k) : ℝ))
      (fun k => (((![(s j.succ : ℚ), (t i.succ : ℚ), (25 / 61 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
      (fun _ => (1 : ℝ)) with hind
  have hvol : ∀ (j : Fin 3) (i : Fin 6),
      (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)), ind j i x) ≤
        (((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ) : ℝ) := by
    intro j i
    have hle : (fun k => (((![(s j.castSucc : ℚ), (t i.castSucc : ℚ), (z j i : ℚ)] : Fin 3 → ℚ) k) : ℝ)) ≤
        (fun k => (((![(s j.succ : ℚ), (t i.succ : ℚ), (25 / 61 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
      intro k
      fin_cases k
      · simpa using (by exact_mod_cast hsmono j : ((s j.castSucc : ℚ) : ℝ) ≤ ((s j.succ : ℚ) : ℝ))
      · simpa using (by exact_mod_cast htmono i : ((t i.castSucc : ℚ) : ℝ) ≤ ((t i.succ : ℚ) : ℝ))
      · simpa using (by exact_mod_cast hzb j i : ((z j i : ℚ) : ℝ) ≤ ((25 / 61 : ℚ) : ℝ))
    refine (box_integral_le_11 hle).trans_eq ?_
    rw [Fin.prod_univ_three]
    push_cast
    ring
  have hnn : ∀ (j : Fin 3) (i : Fin 6), (0 : ℝ) ≤ cc j i := by
    intro j i
    show (0 : ℝ) ≤ ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ)
    have hcoe : ((1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) : ℝ) =
        1 / ((s j.castSucc : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z j i : ℝ)) := by
      push_cast
      ring
    rw [hcoe]
    exact (one_div_pos.mpr (mul_pos (mul_pos (by exact_mod_cast hsp j.castSucc)
      (pow_pos (by exact_mod_cast hcp i) 2)) (by exact_mod_cast hzp j i))).le
  have hnn2 : ∀ (x : Fin 3 → ℝ) (j : Fin 3) (i : Fin 6), (0 : ℝ) ≤ ind j i x := by
    intro x j i
    simp only [hind]
    by_cases hx' : x ∈ Set.Icc (fun k => (((![(s j.castSucc : ℚ), (t i.castSucc : ℚ), (z j i : ℚ)] : Fin 3 → ℚ) k) : ℝ))
      (fun k => (((![(s j.succ : ℚ), (t i.succ : ℚ), (25 / 61 : ℚ)] : Fin 3 → ℚ) k) : ℝ))
    · rw [Set.indicator_of_mem hx']
      norm_num
    · rw [Set.indicator_of_notMem hx']
  have hII : ∀ (j : Fin 3) (i : Fin 6), IntegrableOn (fun x : Fin 3 → ℝ => cc j i * ind j i x)
      (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by
    intro j i
    simp only [hind, hcc]
    exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top_11).indicator measurableSet_Icc).const_mul _
  have hSmeas : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < A} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hInt2 : IntegrableOn (fun x : Fin 3 → ℝ => ∑ j : Fin 3, ∑ i : Fin 6, cc j i * ind j i x)
      (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by
    exact integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => hII j i))
  have hmono := setIntegral_mono_on
    (show IntegrableOn (fun x : Fin 3 → ℝ =>
        if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)
      (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume from
      IntegrableOn.indicator recip_integrable_11 hSmeas)
    hInt2 (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      by_cases h : (φ - ∑ j, x j) / x 1 < A
      · rw [if_pos h]
        exact recip_step_11 hφ hA s t z hs0 hs3 hsmono hsp ht0 ht6 htmono hcp hzp hz hx h
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ =>
          mul_nonneg (hnn j i) (hnn2 x j i))))
  have hstep : (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)),
        ∑ j : Fin 3, ∑ i : Fin 6, cc j i * ind j i x) =
      ∑ j : Fin 3, ∑ i : Fin 6, cc j i *
        (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)), ind j i x) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [MeasureTheory.integral_finsetSum Finset.univ]
      · exact Finset.sum_congr rfl (fun i _ => by rw [MeasureTheory.integral_const_mul])
      · intro i _; exact hII j i
    · intro j _; exact integrable_finsetSum Finset.univ (fun i _ => hII j i)
  rw [hstep] at hmono
  have hmid : (∑ j : Fin 3, ∑ i : Fin 6, cc j i *
        (∫ x in domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)), ind j i x)) ≤
      ∑ j : Fin 3, ∑ i : Fin 6, cc j i *
        (((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ) : ℝ) := by
    refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => ?_))
    exact mul_le_mul_of_nonneg_left (hvol j i) (hnn j i)
  have hQ'' : (∑ j : Fin 3, ∑ i : Fin 6, cc j i *
        (((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ) : ℝ)) ≤ (Q : ℝ) := by
    have h1 : ((∑ j : Fin 3, ∑ i : Fin 6,
        (1 / ((s j.castSucc : ℚ) * (t i.castSucc : ℚ) ^ 2 * (z j i)) : ℚ) *
          ((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ) : ℚ) : ℝ) =
        ∑ j : Fin 3, ∑ i : Fin 6, cc j i *
          (((s j.succ - s j.castSucc : ℚ) * (t i.succ - t i.castSucc) * (25 / 61 - z j i) : ℚ) : ℝ) := by
      simp only [hcc]
      push_cast
      ring
    rw [← h1]
    exact_mod_cast hQ
  linarith [hmono, hmid, hQ'']

/-! ## Local copies of the cap chain used by the `r0j11` middle window
Re-proved here because the shared copies are declared later in the file. -/

private theorem ocp11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {A C : ℝ}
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

private theorem oc289 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (289 / 100 : ℝ) ≤ u) : ω u ≤ (56629 / 100000 : ℝ) := by
  have hlog : Real.log ((189 : ℝ) / 100) ≤ (636577 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((189 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (289 / 100 : ℝ) - 1 = 189 / 100 := by norm_num
  refine ocp11 hω (A := (289 / 100 : ℝ)) (C := (56629 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

private theorem oc295 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (295 / 100 : ℝ) ≤ u) : ω u ≤ (56537 / 100000 : ℝ) := by
  have hlog : Real.log ((195 : ℝ) / 100) ≤ (667830 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((195 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (295 / 100 : ℝ) - 1 = 195 / 100 := by norm_num
  refine ocp11 hω (A := (295 / 100 : ℝ)) (C := (56537 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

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

private theorem mc318 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (159 / 50 : ℝ) ≤ u) : ω u ≤ (5619333 / 10000000 : ℝ) := by
  by_cases h : u ≤ (16 / 5 : ℝ)
  · exact (slab_10 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc32 (u := u) hω (by linarith)).trans (by norm_num)

private theorem mc316 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (79 / 25 : ℝ) ≤ u) : ω u ≤ (562106 / 1000000 : ℝ) := by
  by_cases h : u ≤ (159 / 50 : ℝ)
  · exact (slab_9 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc318 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc314 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (157 / 50 : ℝ) ≤ u) : ω u ≤ (2811499 / 5000000 : ℝ) := by
  by_cases h : u ≤ (79 / 25 : ℝ)
  · exact (slab_8 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc316 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc312 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (78 / 25 : ℝ) ≤ u) : ω u ≤ (5625163 / 10000000 : ℝ) := by
  by_cases h : u ≤ (157 / 50 : ℝ)
  · exact (slab_7 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc314 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc31 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (31 / 10 : ℝ) ≤ u) : ω u ≤ (5627573 / 10000000 : ℝ) := by
  by_cases h : u ≤ (78 / 25 : ℝ)
  · exact (slab_6 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc312 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc308 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (77 / 25 : ℝ) ≤ u) : ω u ≤ (5630247 / 10000000 : ℝ) := by
  by_cases h : u ≤ (31 / 10 : ℝ)
  · exact (slab_5 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc31 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc306 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (153 / 50 : ℝ) ≤ u) : ω u ≤ (5633204 / 10000000 : ℝ) := by
  by_cases h : u ≤ (77 / 25 : ℝ)
  · exact (slab_4 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc308 hω (le_of_not_ge h)).trans (by norm_num)

private theorem mc304 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (76 / 25 : ℝ) ≤ u) : ω u ≤ (5636466 / 10000000 : ℝ) := by
  by_cases h : u ≤ (153 / 50 : ℝ)
  · exact (slab_3 hω ⟨by linarith, h⟩).trans (by norm_num)
  · exact (mc306 hω (le_of_not_ge h)).trans (by norm_num)

/-- The seven step cap on Buchstab's function above two used by the `r0j11` middle window.
Wu 2004 Lemma 2.10 page 9 values. -/
private theorem chain_11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (2 : ℝ) ≤ u) :
    ω u ≤ (2809 / 5000 : ℝ)
      + (427 / 500000 : ℝ) * (if u < (289 / 100 : ℝ) then 1 else 0)
      + (23 / 25000 : ℝ) * (if u < (59 / 20 : ℝ) then 1 else 0)
      + (97 / 100000 : ℝ) * (if u < (3 : ℝ) then 1 else 0)
      + (3767 / 5000000 : ℝ) * (if u < (76 / 25 : ℝ) then 1 else 0)
      + (6219 / 10000000 : ℝ) * (if u < (77 / 25 : ℝ) then 1 else 0)
      + (1271 / 2500000 : ℝ) * (if u < (78 / 25 : ℝ) then 1 else 0)
      + (7163 / 10000000 : ℝ) * (if u < (16 / 5 : ℝ) then 1 else 0) := by
  rcases lt_or_ge u (16 / 5 : ℝ) with e6 | e6
  · rcases lt_or_ge u (78 / 25 : ℝ) with e5 | e5
    · rcases lt_or_ge u (77 / 25 : ℝ) with e4 | e4
      · rcases lt_or_ge u (76 / 25 : ℝ) with e3 | e3
        · rcases lt_or_ge u (3 : ℝ) with e2 | e2
          · rcases lt_or_ge u (59 / 20 : ℝ) with e1 | e1
            · rcases lt_or_ge u (289 / 100 : ℝ) with e0 | e0
              · rw [if_pos e0, if_pos e1, if_pos e2, if_pos e3, if_pos e4, if_pos e5, if_pos e6]
                norm_num
                linarith [Wu04Buchstab.buchstab_le_567144 hω hu]
              · rw [if_neg (by linarith), if_pos e1, if_pos e2, if_pos e3, if_pos e4, if_pos e5, if_pos e6]
                norm_num
                linarith [oc289 (u := u) hω e0]
            · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith), if_pos e2, if_pos e3,
                if_pos e4, if_pos e5, if_pos e6]
              norm_num
              linarith [oc295 (u := u) hω (by linarith)]
          · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith : ¬ u < (59 / 20 : ℝ)),
              if_neg (by linarith), if_pos e3, if_pos e4, if_pos e5, if_pos e6]
            norm_num
            linarith [buchstab_le_5644 (u := u) hω e2]
        · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith : ¬ u < (59 / 20 : ℝ)),
            if_neg (by linarith : ¬ u < (3 : ℝ)), if_neg (by linarith), if_pos e4, if_pos e5, if_pos e6]
          norm_num
          linarith [mc304 (u := u) hω (by linarith)]
      · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith : ¬ u < (59 / 20 : ℝ)),
          if_neg (by linarith : ¬ u < (3 : ℝ)), if_neg (by linarith : ¬ u < (76 / 25 : ℝ)), if_neg (by linarith),
          if_pos e5, if_pos e6]
        norm_num
        linarith [mc308 (u := u) hω (by linarith)]
    · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith : ¬ u < (59 / 20 : ℝ)),
        if_neg (by linarith : ¬ u < (3 : ℝ)), if_neg (by linarith : ¬ u < (76 / 25 : ℝ)),
        if_neg (by linarith : ¬ u < (77 / 25 : ℝ)), if_neg (by linarith), if_pos e6]
      norm_num
      linarith [mc312 (u := u) hω (by linarith)]
  · rw [if_neg (by linarith : ¬ u < (289 / 100 : ℝ)), if_neg (by linarith : ¬ u < (59 / 20 : ℝ)),
      if_neg (by linarith : ¬ u < (3 : ℝ)), if_neg (by linarith : ¬ u < (76 / 25 : ℝ)),
      if_neg (by linarith : ¬ u < (77 / 25 : ℝ)), if_neg (by linarith : ¬ u < (78 / 25 : ℝ)), if_neg (by linarith)]
    norm_num
    linarith [mc32 (u := u) hω (by linarith)]

/-- The middle window of `r0j11` for every `phi` from `11 / 5` on. -/
private theorem mid_r0j11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤
      ((2272569 / 500000000 : ℝ)) := by
  have hlopos : ∀ j, (0 : ℝ) < (r0j11_lo j : ℝ) := fun j => by
    fin_cases j <;> norm_num [r0j11_lo]
  have harg2 : ∀ x ∈ (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (hlopos 1).trans_le (hx.2 1).1
    refine Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (11 / 5 : ℝ))
      (lo := fun j => (r0j11_lo j : ℝ)) (hi := fun j => (r0j11_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ ?_
    norm_num [r0j11_hi, Fin.sum_univ_three]
  have hT1 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((2002959818324 : ℝ) / 928617365794191) := by
    have hgoal := window_step_bound_11 hφ (A := (289 / 100 : ℝ)) (Q := (2002959818324 / 928617365794191 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(371/1000 : ℚ), (27631/73200 : ℚ), (35131/91500 : ℚ), (47631/122000 : ℚ), (72631/183000 : ℚ), (147631/366000 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (37715887717/93668550000 : ℚ), (35131/91500 : ℚ), (47631/122000 : ℚ), (72631/183000 : ℚ), (147631/366000 : ℚ)], ![(30522273217/74934840000 : ℚ), (35794387717/93668550000 : ℚ), (35131/91500 : ℚ), (47631/122000 : ℚ), (72631/183000 : ℚ), (147631/366000 : ℚ)], ![(82110689/212280000 : ℚ), (27631/73200 : ℚ), (35131/91500 : ℚ), (47631/122000 : ℚ), (72631/183000 : ℚ), (147631/366000 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT2 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((1793803498249 : ℝ) / 584524086711941) := by
    have hgoal := window_step_bound_11 hφ (A := (59 / 20 : ℝ)) (Q := (1793803498249 / 584524086711941 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(73/200 : ℚ), (5453/14640 : ℚ), (6953/18300 : ℚ), (9453/24400 : ℚ), (14453/36600 : ℚ), (29453/73200 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (1481521381/3746742000 : ℚ), (6953/18300 : ℚ), (9453/24400 : ℚ), (14453/36600 : ℚ), (29453/73200 : ℚ)], ![(1212203401/2997393600 : ℚ), (1404661381/3746742000 : ℚ), (6953/18300 : ℚ), (9453/24400 : ℚ), (14453/36600 : ℚ), (29453/73200 : ℚ)], ![(3259817/8491200 : ℚ), (5453/14640 : ℚ), (6953/18300 : ℚ), (9453/24400 : ℚ), (14453/36600 : ℚ), (29453/73200 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT3 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((1723799554337 : ℝ) / 440678037983749) := by
    have hgoal := window_step_bound_11 hφ (A := (3 : ℝ)) (Q := (1723799554337 / 440678037983749 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(361/1000 : ℚ), (9007/24400 : ℚ), (11507/30500 : ℚ), (47021/122000 : ℚ), (24007/61000 : ℚ), (49007/122000 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (30214766/78057125 : ℚ), (11507/30500 : ℚ), (47021/122000 : ℚ), (24007/61000 : ℚ), (49007/122000 : ℚ)], ![(24923881/62445700 : ℚ), (9007/24400 : ℚ), (11507/30500 : ℚ), (47021/122000 : ℚ), (24007/61000 : ℚ), (49007/122000 : ℚ)], ![(66977/176900 : ℚ), (9007/24400 : ℚ), (11507/30500 : ℚ), (47021/122000 : ℚ), (24007/61000 : ℚ), (49007/122000 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT4 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((3319870253867 : ℝ) / 707193439936976) := by
    have hgoal := window_step_bound_11 hφ (A := (76 / 25 : ℝ)) (Q := (3319870253867 / 707193439936976 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(357/1000 : ℚ), (26777/73200 : ℚ), (34277/91500 : ℚ), (46777/122000 : ℚ), (71777/183000 : ℚ), (146777/366000 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (8963318951/23417137500 : ℚ), (34277/91500 : ℚ), (46777/122000 : ℚ), (71777/183000 : ℚ), (146777/366000 : ℚ)], ![(7452830951/18733710000 : ℚ), (26777/73200 : ℚ), (34277/91500 : ℚ), (46777/122000 : ℚ), (71777/183000 : ℚ), (146777/366000 : ℚ)], ![(20024167/53070000 : ℚ), (26777/73200 : ℚ), (34277/91500 : ℚ), (46777/122000 : ℚ), (71777/183000 : ℚ), (146777/366000 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT5 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((3235789926422 : ℝ) / 589826887719219) := by
    have hgoal := window_step_bound_11 hφ (A := (77 / 25 : ℝ)) (Q := (3235789926422 / 589826887719219 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(177/500 : ℚ), (13297/36600 : ℚ), (17047/45750 : ℚ), (23297/61000 : ℚ), (35797/91500 : ℚ), (73297/183000 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (733625762/1951428125 : ℚ), (17047/45750 : ℚ), (23297/61000 : ℚ), (35797/91500 : ℚ), (73297/183000 : ℚ)], ![(614149887/1561142500 : ℚ), (13297/36600 : ℚ), (17047/45750 : ℚ), (23297/61000 : ℚ), (35797/91500 : ℚ), (73297/183000 : ℚ)], ![(1649079/4422500 : ℚ), (13297/36600 : ℚ), (17047/45750 : ℚ), (23297/61000 : ℚ), (35797/91500 : ℚ), (73297/183000 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT6 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((3183576322615 : ℝ) / 495539711756603) := by
    have hgoal := window_step_bound_11 hφ (A := (78 / 25 : ℝ)) (Q := (3183576322615 / 495539711756603 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(7/20 : ℚ), (527/1464 : ℚ), (677/1830 : ℚ), (927/2440 : ℚ), (1427/3660 : ℚ), (2927/7320 : ℚ), (25/61 : ℚ)])
      (z := ![![(25/61 : ℚ), (174235303/468342750 : ℚ), (677/1830 : ℚ), (927/2440 : ℚ), (1427/3660 : ℚ), (2927/7320 : ℚ)], ![(147096643/374674200 : ℚ), (527/1464 : ℚ), (677/1830 : ℚ), (927/2440 : ℚ), (1427/3660 : ℚ), (2927/7320 : ℚ)], ![(394931/1061400 : ℚ), (527/1464 : ℚ), (677/1830 : ℚ), (927/2440 : ℚ), (1427/3660 : ℚ), (2927/7320 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hT7 :
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
        (if (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
        ((3075991808679 : ℝ) / 363791273441222) := by
    have hgoal := window_step_bound_11 hφ (A := (16 / 5 : ℝ)) (Q := (3075991808679 / 363791273441222 : ℚ))
      (s := ![(100/353 : ℚ), (3110/10237 : ℚ), (3320/10237 : ℚ), (10/29 : ℚ)]) (t := ![(43/125 : ℚ), (1624/4575 : ℚ), (8371/22875 : ℚ), (2874/7625 : ℚ), (8873/22875 : ℚ), (9124/22875 : ℚ), (25/61 : ℚ)])
      (z := ![![(31637709/78057125 : ℚ), (140202136/390285625 : ℚ), (8371/22875 : ℚ), (2874/7625 : ℚ), (8873/22875 : ℚ), (9124/22875 : ℚ)], ![(30036459/78057125 : ℚ), (1624/4575 : ℚ), (8371/22875 : ℚ), (2874/7625 : ℚ), (8873/22875 : ℚ), (9124/22875 : ℚ)], ![(80553/221125 : ℚ), (1624/4575 : ℚ), (8371/22875 : ℚ), (2874/7625 : ℚ), (8873/22875 : ℚ), (9124/22875 : ℚ)]])
      (hA := by norm_num) (hs0 := by norm_num) (hs3 := by norm_num)
      (hsmono := by intro i; fin_cases i <;> norm_num)
      (hsp := by intro i; fin_cases i <;> norm_num)
      (ht0 := by norm_num) (ht6 := by norm_num)
      (htmono := by intro i; fin_cases i <;> norm_num)
      (hcp := by intro i; fin_cases i <;> norm_num)
      (hzp := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hzb := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hz := by intro j i; fin_cases j <;> fin_cases i <;> norm_num)
      (hQ := by norm_num [Fin.sum_univ_three, Fin.sum_univ_six])
    simpa using hgoal
  have hgI : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := recip_integrable_11
  have hIm0 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm1 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm2 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm3 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm4 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm5 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIm6 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hIf0 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm0)
  have hIf1 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm1)
  have hIf2 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm2)
  have hIf3 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm3)
  have hIf4 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm4)
  have hIf5 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm5)
  have hIf6 : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1))) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := hgI.indicator (hIm6)
  set P1 : (Fin 3 → ℝ) → ℝ := fun x => (2809 / 5000 : ℝ) * (1 / ((∏ j, x j) * x 1)) with hP1
  set P2 : (Fin 3 → ℝ) → ℝ := fun x => (427 / 500000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP2
  set P3 : (Fin 3 → ℝ) → ℝ := fun x => (23 / 25000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP3
  set P4 : (Fin 3 → ℝ) → ℝ := fun x => (97 / 100000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP4
  set P5 : (Fin 3 → ℝ) → ℝ := fun x => (3767 / 5000000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP5
  set P6 : (Fin 3 → ℝ) → ℝ := fun x => (6219 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP6
  set P7 : (Fin 3 → ℝ) → ℝ := fun x => (1271 / 2500000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP7
  set P8 : (Fin 3 → ℝ) → ℝ := fun x => (7163 / 10000000 : ℝ) * ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP8
  have hP1I : IntegrableOn P1 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP1]; exact hgI.const_mul _
  have hP2I : IntegrableOn P2 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP2]; exact (hIf0).const_mul _
  have hP3I : IntegrableOn P3 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP3]; exact (hIf1).const_mul _
  have hP4I : IntegrableOn P4 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP4]; exact (hIf2).const_mul _
  have hP5I : IntegrableOn P5 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP5]; exact (hIf3).const_mul _
  have hP6I : IntegrableOn P6 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP6]; exact (hIf4).const_mul _
  have hP7I : IntegrableOn P7 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP7]; exact (hIf5).const_mul _
  have hP8I : IntegrableOn P8 (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume := by rw [hP8]; exact (hIf6).const_mul _
  have e1 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)} from h),
        zero_div]
  have e2 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)} from h),
        zero_div]
  have e3 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (3 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h),
        zero_div]
  have e4 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)} from h),
        zero_div]
  have e5 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)} from h),
        zero_div]
  have e6 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)} from h),
        zero_div]
  have e7 : ∀ x : Fin 3 → ℝ, (if (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ) then (1 : ℝ) else 0) /
        ((∏ j, x j) * x 1) = ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x) := by
    intro x
    by_cases h : (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)
    · rw [if_pos h, Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)} from h),
        zero_div]
  have hpt : ∀ x ∈ (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x + P8 x := by
    intro x hx
    have hDp : (0 : ℝ) < ((∏ j, x j) * x 1) := by
      have hp : ∀ j, (0 : ℝ) < x j := fun j => (hlopos j).trans_le (hx.2 j).1
      exact mul_pos (prod_pos fun j _ => hp j) (hp 1)
    have hc := chain_11 hω (harg2 x hx)
    calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)
        ≤ ((2809 / 5000 : ℝ) + (427 / 500000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ) then 1 else 0) + (23 / 25000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ) then 1 else 0) + (97 / 100000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 else 0) + (3767 / 5000000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ) then 1 else 0) + (6219 / 10000000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ) then 1 else 0) + (1271 / 2500000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ) then 1 else 0) + (7163 / 10000000 : ℝ) * (if (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ) then 1 else 0)) / ((∏ j, x j) * x 1) := div_le_div_of_nonneg_right hc hDp.le
      _ = (2809 / 5000 : ℝ) * (1 / ((∏ j, x j) * x 1)) + (427 / 500000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (23 / 25000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (97 / 100000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (3767 / 5000000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (6219 / 10000000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (1271 / 2500000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) + (7163 / 10000000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ) then (1 : ℝ) else 0) / ((∏ j, x j) * x 1)) := by
          field_simp
      _ = P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x + P8 x := by
          rw [hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, e1, e2, e3, e4, e5, e6, e7]
  have hfI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume :=
    kernel_integrable_above_one hω _ _ φ hlopos (fun x hx => le_trans (by norm_num) (harg2 x hx))
  have hRint : IntegrableOn (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x + P8 x) (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))) volume :=
    (((((((hP1I).add hP2I).add hP3I).add hP4I).add hP5I).add hP6I).add hP7I).add hP8I
  have hmono := setIntegral_mono_on hfI hRint (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  have hadd2 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P2 x) := MeasureTheory.integral_add hP1I hP2I
  have hadd3 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P3 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from (hP1I).add hP2I) hP3I
  have hadd4 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P4 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from ((hP1I).add hP2I).add hP3I) hP4I
  have hadd5 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P5 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from (((hP1I).add hP2I).add hP3I).add hP4I) hP5I
  have hadd6 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x + P6 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P6 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x + P5 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from ((((hP1I).add hP2I).add hP3I).add hP4I).add hP5I) hP6I
  have hadd7 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x + P6 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P7 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x + P5 x + P6 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from (((((hP1I).add hP2I).add hP3I).add hP4I).add hP5I).add hP6I) hP7I
  have hadd8 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x + P8 x) =
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x) + (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P8 x) :=
    MeasureTheory.integral_add
      (show Integrable (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x + P5 x + P6 x + P7 x) (volume.restrict (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)))) from ((((((hP1I).add hP2I).add hP3I).add hP4I).add hP5I).add hP6I).add hP7I) hP8I
  rw [hadd8, hadd7, hadd6, hadd5, hadd4, hadd3, hadd2] at hmono
  have hP1v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x) = (2809 / 5000 : ℝ) * (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), 1 / ((∏ j, x j) * x 1)) := by
    rw [hP1]
    exact MeasureTheory.integral_const_mul _ _
  have hP2v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P2 x) = (427 / 500000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP2]
    exact MeasureTheory.integral_const_mul _ _
  have hP3v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P3 x) = (23 / 25000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP3]
    exact MeasureTheory.integral_const_mul _ _
  have hP4v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P4 x) = (97 / 100000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP4]
    exact MeasureTheory.integral_const_mul _ _
  have hP5v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P5 x) = (3767 / 5000000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP5]
    exact MeasureTheory.integral_const_mul _ _
  have hP6v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P6 x) = (6219 / 10000000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP6]
    exact MeasureTheory.integral_const_mul _ _
  have hP7v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P7 x) = (1271 / 2500000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP7]
    exact MeasureTheory.integral_const_mul _ _
  have hP8v : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P8 x) = (7163 / 10000000 : ℝ) *
      (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP8]
    exact MeasureTheory.integral_const_mul _ _
  have hT1' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (289 / 100 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((2002959818324 / 928617365794191 : ℝ)) := hT1
  have hT2' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (59 / 20 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((1793803498249 / 584524086711941 : ℝ)) := hT2
  have hT3' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((1723799554337 / 440678037983749 : ℝ)) := hT3
  have hT4' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (76 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((3319870253867 / 707193439936976 : ℝ)) := hT4
  have hT5' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (77 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((3235789926422 / 589826887719219 : ℝ)) := hT5
  have hT6' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (78 / 25 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((3183576322615 / 495539711756603 : ℝ)) := hT6
  have hT7' : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (16 / 5 : ℝ)}.indicator (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((3075991808679 / 363791273441222 : ℝ)) := hT7
  have hM : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), 1 / ((∏ j, x j) * x 1)) ≤
      ((9839993996114040077656413833130680045727607699 : ℝ) /
        1224531946652053838544588869179773775692214788000) := recip_integral_le_11
  have hb1 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P2 x) ≤ (427 / 500000 : ℝ) * ((2002959818324 / 928617365794191 : ℝ)) := by
    rw [hP2v]
    exact mul_le_mul_of_nonneg_left hT1' (by norm_num)
  have hb2 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P3 x) ≤ (23 / 25000 : ℝ) * ((1793803498249 / 584524086711941 : ℝ)) := by
    rw [hP3v]
    exact mul_le_mul_of_nonneg_left hT2' (by norm_num)
  have hb3 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P4 x) ≤ (97 / 100000 : ℝ) * ((1723799554337 / 440678037983749 : ℝ)) := by
    rw [hP4v]
    exact mul_le_mul_of_nonneg_left hT3' (by norm_num)
  have hb4 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P5 x) ≤ (3767 / 5000000 : ℝ) * ((3319870253867 / 707193439936976 : ℝ)) := by
    rw [hP5v]
    exact mul_le_mul_of_nonneg_left hT4' (by norm_num)
  have hb5 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P6 x) ≤ (6219 / 10000000 : ℝ) * ((3235789926422 / 589826887719219 : ℝ)) := by
    rw [hP6v]
    exact mul_le_mul_of_nonneg_left hT5' (by norm_num)
  have hb6 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P7 x) ≤ (1271 / 2500000 : ℝ) * ((3183576322615 / 495539711756603 : ℝ)) := by
    rw [hP7v]
    exact mul_le_mul_of_nonneg_left hT6' (by norm_num)
  have hb7 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P8 x) ≤ (7163 / 10000000 : ℝ) * ((3075991808679 / 363791273441222 : ℝ)) := by
    rw [hP8v]
    exact mul_le_mul_of_nonneg_left hT7' (by norm_num)
  have hfin : (2809 / 5000 : ℝ) * ((9839993996114040077656413833130680045727607699 : ℝ) / 1224531946652053838544588869179773775692214788000) + (427 / 500000 : ℝ) * ((2002959818324 / 928617365794191 : ℝ)) + (23 / 25000 : ℝ) * ((1793803498249 / 584524086711941 : ℝ)) + (97 / 100000 : ℝ) * ((1723799554337 / 440678037983749 : ℝ)) + (3767 / 5000000 : ℝ) * ((3319870253867 / 707193439936976 : ℝ)) + (6219 / 10000000 : ℝ) * ((3235789926422 / 589826887719219 : ℝ)) + (1271 / 2500000 : ℝ) * ((3183576322615 / 495539711756603 : ℝ)) + (7163 / 10000000 : ℝ) * ((3075991808679 / 363791273441222 : ℝ)) ≤ ((2272569 / 500000000 : ℝ)) := by
    norm_num
  have hb0 : (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))), P1 x) ≤
      (2809 / 5000 : ℝ) * ((9839993996114040077656413833130680045727607699 : ℝ) /
        1224531946652053838544588869179773775692214788000) := by
    rw [hP1v]
    exact mul_le_mul_of_nonneg_left hM (by norm_num)
  rw [show buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ
      = (∫ x in (domain (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ))),
          ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) from rfl]
  linarith [hmono, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hfin]

namespace R0J10

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 1 of 4, phi between 21 / 10 and 17 / 8. Class HARD. -/
theorem window_mid_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hφtop : φ ≤ (17 / 8 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  exact mid_r0j10 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 2 of 4, phi between 17 / 8 and 43 / 20. Class HARD. -/
theorem window_mid_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (17 / 8 : ℝ) ≤ φ) (hφtop : φ ≤ (43 / 20 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  exact mid_r0j10 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 3 of 4, phi between 43 / 20 and 87 / 40. Class HARD. -/
theorem window_mid_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (43 / 20 : ℝ) ≤ φ) (hφtop : φ ≤ (87 / 40 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  exact mid_r0j10 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 4 of 4, phi between 87 / 40 and 11 / 5. Class HARD. -/
theorem window_mid_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (87 / 40 : ℝ) ≤ φ) (hφtop : φ ≤ (11 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  exact mid_r0j10 hω (by linarith)

/-- Exactly the statement of the LEAF `SplitR0J10.window_mid`, PROVED from the four sub window
LEAFs above. CONDITIONAL ON those LEAFs. Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. -/
theorem window_mid_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hφtop : φ ≤ (11 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) :=
  cover4 (fun φ => buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤
      ((9342453 / 1000000000) : ℝ)) (b := 17 / 8) (c := 43 / 20) (d := 87 / 40) hφ hφtop
    (window_mid_1 hω hz) (window_mid_2 hω hz) (window_mid_3 hω hz) (window_mid_4 hω hz)

end R0J10

namespace R0J11

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 1 of 4, phi between 11 / 5 and 9 / 4. Class HARD. -/
theorem window_mid_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) (hφtop : φ ≤ (9 / 4 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤ ((2272569 / 500000000) : ℝ) := by
  exact mid_r0j11 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 2 of 4, phi between 9 / 4 and 23 / 10. Class HARD. -/
theorem window_mid_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (9 / 4 : ℝ) ≤ φ) (hφtop : φ ≤ (23 / 10 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤ ((2272569 / 500000000) : ℝ) := by
  exact mid_r0j11 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 3 of 4, phi between 23 / 10 and 47 / 20. Class HARD. -/
theorem window_mid_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (23 / 10 : ℝ) ≤ φ) (hφtop : φ ≤ (47 / 20 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤ ((2272569 / 500000000) : ℝ) := by
  exact mid_r0j11 hω (by linarith)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 4 of 4, phi between 47 / 20 and 12 / 5. Class HARD. -/
theorem window_mid_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (47 / 20 : ℝ) ≤ φ) (hφtop : φ ≤ (12 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤ ((2272569 / 500000000) : ℝ) := by
  exact mid_r0j11 hω (by linarith)

/-- Exactly the statement of the LEAF `SplitR0J11.window_mid`, PROVED from the four sub window
LEAFs above. CONDITIONAL ON those LEAFs. Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 1 page 30. -/
theorem window_mid_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) (hφtop : φ ≤ (12 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤ ((2272569 / 500000000) : ℝ) :=
  cover4 (fun φ => buchstabIntegral ω 1 (fun j => (r0j11_lo j : ℝ)) (fun j => (r0j11_hi j : ℝ)) φ ≤
      ((2272569 / 500000000) : ℝ)) (b := 9 / 4) (c := 23 / 10) (d := 47 / 20) hφ hφtop
    (window_mid_1 hω hz) (window_mid_2 hω hz) (window_mid_3 hω hz) (window_mid_4 hω hz)

end R0J11



/-! ## Caps past `31/10` and `16/5`, and the exact reciprocal mass of a `x 1` slab

Wu 2004 Lemma 5.2 page 26.  The three coordinate slabs used by the `r0j13` middle window
carry uniform caps on `omega`, and their reciprocal masses are exact. -/

/-- `omega` is at most `5627573/10000000` from `31/10` on. -/
private theorem cap_5627573 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (31 / 10 : ℝ) ≤ u) :
    ω u ≤ (5627573 / 10000000 : ℝ) := by
  rcases le_total u (78 / 25 : ℝ) with h | h
  · exact (slab_6 hω ⟨hu, h⟩).trans (by norm_num)
  rcases le_total u (157 / 50 : ℝ) with h2 | h2
  · exact (slab_7 hω ⟨h, h2⟩).trans (by norm_num)
  exact (cap_5624 hω (by linarith)).trans (by norm_num)

/-- `omega` is at most `5618/10000` from `16/5` on. -/
private theorem cap_5618_from {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (16 / 5 : ℝ) ≤ u) : ω u ≤ (5618 / 10000 : ℝ) := by
  rcases le_total u (161/50 : ℝ) with h1 | h1
  · exact (slab_11 hω ⟨hu, h1⟩).trans (by norm_num)
  rcases le_total u (81/25 : ℝ) with h2 | h2
  · exact (slab_12 hω ⟨h1, h2⟩).trans (by norm_num)
  rcases le_total u (163/50 : ℝ) with h3 | h3
  · exact (slab_13 hω ⟨h2, h3⟩).trans (by norm_num)
  rcases le_total u (82/25 : ℝ) with h4 | h4
  · exact (slab_14 hω ⟨h3, h4⟩).trans (by norm_num)
  rcases le_total u (33/10 : ℝ) with h5 | h5
  · exact (slab_15 hω ⟨h4, h5⟩).trans (by norm_num)
  rcases le_total u (83/25 : ℝ) with h6 | h6
  · exact (slab_16 hω ⟨h5, h6⟩).trans (by norm_num)
  rcases le_total u (167/50 : ℝ) with h7 | h7
  · exact (slab_17 hω ⟨h6, h7⟩).trans (by norm_num)
  rcases le_total u (84/25 : ℝ) with h8 | h8
  · exact (slab_18 hω ⟨h7, h8⟩).trans (by norm_num)
  rcases le_total u (169/50 : ℝ) with h9 | h9
  · exact (slab_19 hω ⟨h8, h9⟩).trans (by norm_num)
  rcases le_total u (17/5 : ℝ) with h10 | h10
  · exact (slab_20 hω ⟨h9, h10⟩).trans (by norm_num)
  rcases le_total u (171/50 : ℝ) with h11 | h11
  · exact (slab_21 hω ⟨h10, h11⟩).trans (by norm_num)
  rcases le_total u (86/25 : ℝ) with h12 | h12
  · exact (slab_22 hω ⟨h11, h12⟩).trans (by norm_num)
  rcases le_total u (173/50 : ℝ) with h13 | h13
  · exact (slab_23 hω ⟨h12, h13⟩).trans (by norm_num)
  rcases le_total u (87/25 : ℝ) with h14 | h14
  · exact (slab_24 hω ⟨h13, h14⟩).trans (by norm_num)
  rcases le_total u (7/2 : ℝ) with h15 | h15
  · exact (slab_25 hω ⟨h14, h15⟩).trans (by norm_num)
  · exact (buchstab_le_5618 hω (by linarith [h15])).trans (by norm_num)

/-- The exact reciprocal mass of a slab in the second coordinate of a positive box. -/
private theorem band_mass3 (lo hi : Fin 3 → ℝ) (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hla : lo 1 ≤ a) (hbh : b ≤ hi 1) :
    (∫ x in Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j)),
      {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}.indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x)
      = Real.log (hi 0 / lo 0) * (a⁻¹ - b⁻¹) * Real.log (hi 2 / lo 2) := by
  classical
  have hboxm : MeasurableSet (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hSm : MeasurableSet {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply 1)
  set g : (j : Fin 3) → ℝ → ℝ := fun j y =>
    (Set.Icc (if j = 1 then a else lo j) (if j = 1 then b else hi j)).indicator
      (fun y => if j = 1 then (y * y)⁻¹ else y⁻¹) y with hg
  have hfac : ∀ x : Fin 3 → ℝ, (∏ j, g j (x j)) =
      ((Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}).indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x := by
    intro x
    by_cases hx : x ∈ (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}
    · rw [Set.indicator_of_mem hx]
      obtain ⟨hxb, hxs⟩ := hx
      have hxj : ∀ j : Fin 3, x j ∈ Set.Icc (lo j) (hi j) := fun j => hxb j (Set.mem_univ j)
      have hgx : ∀ j : Fin 3, g j (x j) = if j = 1 then (x j * x j)⁻¹ else (x j)⁻¹ := by
        intro j
        by_cases hj : j = 1
        · subst hj
          have h' := Set.indicator_of_mem (s := Set.Icc a b)
            (f := fun y : ℝ => (y * y)⁻¹) hxs (a := x 1)
          simpa [hg] using h'
        · have h' := Set.indicator_of_mem (s := Set.Icc (lo j) (hi j))
            (f := fun y : ℝ => y⁻¹) (hxj j) (a := x j)
          simpa [hg, hj] using h'
      rw [Finset.prod_congr rfl (fun j _ => hgx j), Fin.prod_univ_three]
      simp only [show ((0 : Fin 3) = 1) = False by decide,
        show ((1 : Fin 3) = 1) = True by decide,
        show ((2 : Fin 3) = 1) = False by decide, if_true, if_false]
      have h0 : x 0 ≠ 0 := (hlo 0).trans_le (hxj 0).1 |>.ne'
      have h1 : x 1 ≠ 0 := (ha.trans_le hxs.1).ne'
      have h2 : x 2 ≠ 0 := (hlo 2).trans_le (hxj 2).1 |>.ne'
      rw [Fin.prod_univ_three (f := fun j : Fin 3 => x j)]
      field_simp
      try ring
    · rw [Set.indicator_of_notMem hx]
      by_cases hxb : x ∈ Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))
      · refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
        have h' := Set.indicator_of_notMem (s := Set.Icc a b)
          (f := fun y : ℝ => (y * y)⁻¹) (fun hc => hx ⟨hxb, hc⟩) (a := x 1)
        simpa [hg] using h'
      · rw [Set.mem_univ_pi] at hxb
        obtain ⟨j, hj⟩ := not_forall.mp hxb
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hj1 : j = 1
        · subst hj1
          have h' := Set.indicator_of_notMem (s := Set.Icc a b)
            (f := fun y : ℝ => (y * y)⁻¹)
            (fun hc => hj ⟨hla.trans hc.1, hc.2.trans hbh⟩) (a := x 1)
          simpa [hg] using h'
        · have h' := Set.indicator_of_notMem (s := Set.Icc (lo j) (hi j))
            (f := fun y : ℝ => y⁻¹) hj (a := x j)
          simpa [hg, hj1] using h'
  have e0 : (∫ y : ℝ, g 0 y) = Real.log (hi 0 / lo 0) := by
    rw [hg]
    simp only [show ((0 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 0),
      integral_inv_of_pos (hlo 0) ((hlo 0).trans_le (hle 0))]
  have e1 : (∫ y : ℝ, g 1 y) = a⁻¹ - b⁻¹ := by
    rw [hg]
    simp only [show ((1 : Fin 3) = 1) = True by decide, if_true]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    exact inv_sq_interval ha hab
  have e2 : (∫ y : ℝ, g 2 y) = Real.log (hi 2 / lo 2) := by
    rw [hg]
    simp only [show ((2 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 2),
      integral_inv_of_pos (hlo 2) ((hlo 2).trans_le (hle 2))]
  have hmass : (∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b},
        ((∏ j, x j) * x 1)⁻¹) = Real.log (hi 0 / lo 0) * (a⁻¹ - b⁻¹) * Real.log (hi 2 / lo 2) := by
    have hstep : (∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
          {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}, ((∏ j, x j) * x 1)⁻¹)
        = ∫ x : Fin 3 → ℝ, ∏ j, g j (x j) := by
      rw [← MeasureTheory.integral_indicator (hboxm.inter hSm)]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      exact (hfac x).symm
    rw [hstep, MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod g,
      Fin.prod_univ_three, e0, e1, e2]
  have hfin : (∫ x in Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j)),
      {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}.indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x)
      = ∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
          {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}, ((∏ j, x j) * x 1)⁻¹ := by
    rw [MeasureTheory.integral_indicator hSm,
      MeasureTheory.Measure.restrict_restrict hSm, Set.inter_comm]
  rw [hfin, hmass]

/-! ## Peeling the ordered pair

The two coordinate ordered chamber `l ≤ y 0 ≤ y 1 ≤ H` is integrated out against the kernel weight
`1 / (y 0 * y 1 ^ 2)`, leaving the one dimensional integral `Real.log (v / l) / v ^ 2`.
Wu 2004 Lemma 5.2 page 26, derived iterated integral. -/

/-- `Fin 1` integration of a function of the single coordinate. -/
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
private theorem ord_snoc_mem_prod {l H p q : ℝ} (hHp : H ≤ p) {y : Fin 2 → ℝ} {u : ℝ} :
    Fin.snoc y u ∈ domain (fun j : Fin 3 => (![l, l, p] : Fin 3 → ℝ) j)
        (fun j => (![H, H, q] : Fin 3 → ℝ) j)
      ↔ (l ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ H) ∧ (p ≤ u ∧ u ≤ q) := by
  have h0 : (Fin.snoc y u : Fin 3 → ℝ) 0 = y 0 := by simp [Fin.snoc]
  have h1 : (Fin.snoc y u : Fin 3 → ℝ) 1 = y 1 := by simp [Fin.snoc]
  have h2 : (Fin.snoc y u : Fin 3 → ℝ) 2 = u := by simp [Fin.snoc]
  constructor
  · rintro ⟨hmono, hbox⟩
    have m01 : y 0 ≤ y 1 := by
      have h := hmono (show (0 : Fin 3) ≤ 1 by decide)
      simpa [h0, h1] using h
    have b0 := hbox 0
    have b1 := hbox 1
    have b2 := hbox 2
    simp at b0 b1 b2
    exact ⟨⟨b0.1, m01, b1.2⟩, b2⟩
  · rintro ⟨⟨l0, m01, u1⟩, ⟨up, uq⟩⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith [l0, m01, u1, up, uq, hHp]
    · intro j
      fin_cases j
      · exact ⟨by simpa [h0] using l0, by simpa [h0] using m01.trans u1⟩
      · exact ⟨by simpa [h1] using l0.trans m01, by simpa [h1] using u1⟩
      · exact ⟨by simpa [h2] using up, by simpa [h2] using uq⟩



/-! ## The argument cap from the formula on `2` to `3`

Between `2.763` and `3` Wu 2004 Lemma 2.10 page 9 gives `omega u = (1 + log (u - 1)) / u`, and
the tangent of `log` at `A - 1` turns it into an affine cap. -/

/-- Between `2.763` and `3` the delay formula of Wu 2004 Lemma 2.10 page 9 bounds `omega`
above by the tangent at `A - 1`, and `buchstab_le_5644` handles the tail. -/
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
private theorem ord_cap_279 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (279 / 100 : ℝ) ≤ u) : ω u ≤ (56711 / 100000 : ℝ) := by
  have hlog : Real.log ((179 : ℝ) / 100) ≤ (582216 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((179 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (279 / 100 : ℝ) - 1 = 179 / 100 := by norm_num
  refine ord_cap_formula hω (A := (279 / 100 : ℝ)) (C := (56711 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56703/100000` from `281/100` on. -/
private theorem ord_cap_281 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (281 / 100 : ℝ) ≤ u) : ω u ≤ (56703 / 100000 : ℝ) := by
  have hlog : Real.log ((181 : ℝ) / 100) ≤ (593327 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((181 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (281 / 100 : ℝ) - 1 = 181 / 100 := by norm_num
  refine ord_cap_formula hω (A := (281 / 100 : ℝ)) (C := (56703 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56690/100000` from `283/100` on. -/
private theorem ord_cap_283 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (283 / 100 : ℝ) ≤ u) : ω u ≤ (56690 / 100000 : ℝ) := by
  have hlog : Real.log ((183 : ℝ) / 100) ≤ (604316 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((183 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (283 / 100 : ℝ) - 1 = 183 / 100 := by norm_num
  refine ord_cap_formula hω (A := (283 / 100 : ℝ)) (C := (56690 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56674/100000` from `285/100` on. -/
private theorem ord_cap_285 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (285 / 100 : ℝ) ≤ u) : ω u ≤ (56674 / 100000 : ℝ) := by
  have hlog : Real.log ((185 : ℝ) / 100) ≤ (615186 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((185 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (285 / 100 : ℝ) - 1 = 185 / 100 := by norm_num
  refine ord_cap_formula hω (A := (285 / 100 : ℝ)) (C := (56674 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56653/100000` from `287/100` on. -/
private theorem ord_cap_287 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (287 / 100 : ℝ) ≤ u) : ω u ≤ (56653 / 100000 : ℝ) := by
  have hlog : Real.log ((187 : ℝ) / 100) ≤ (625939 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((187 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (287 / 100 : ℝ) - 1 = 187 / 100 := by norm_num
  refine ord_cap_formula hω (A := (287 / 100 : ℝ)) (C := (56653 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56629/100000` from `289/100` on. -/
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
private theorem ord_cap_291 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (291 / 100 : ℝ) ≤ u) : ω u ≤ (56602 / 100000 : ℝ) := by
  have hlog : Real.log ((191 : ℝ) / 100) ≤ (647104 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((191 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (291 / 100 : ℝ) - 1 = 191 / 100 := by norm_num
  refine ord_cap_formula hω (A := (291 / 100 : ℝ)) (C := (56602 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56571/100000` from `293/100` on. -/
private theorem ord_cap_293 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (293 / 100 : ℝ) ≤ u) : ω u ≤ (56571 / 100000 : ℝ) := by
  have hlog : Real.log ((193 : ℝ) / 100) ≤ (657521 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((193 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (293 / 100 : ℝ) - 1 = 193 / 100 := by norm_num
  refine ord_cap_formula hω (A := (293 / 100 : ℝ)) (C := (56571 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56537/100000` from `295/100` on. -/
private theorem ord_cap_295 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (295 / 100 : ℝ) ≤ u) : ω u ≤ (56537 / 100000 : ℝ) := by
  have hlog : Real.log ((195 : ℝ) / 100) ≤ (667830 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((195 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (295 / 100 : ℝ) - 1 = 195 / 100 := by norm_num
  refine ord_cap_formula hω (A := (295 / 100 : ℝ)) (C := (56537 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56500/100000` from `297/100` on. -/
private theorem ord_cap_297 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (297 / 100 : ℝ) ≤ u) : ω u ≤ (56500 / 100000 : ℝ) := by
  have hlog : Real.log ((197 : ℝ) / 100) ≤ (678034 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((197 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (297 / 100 : ℝ) - 1 = 197 / 100 := by norm_num
  refine ord_cap_formula hω (A := (297 / 100 : ℝ)) (C := (56500 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `omega` is at most `56460/100000` from `299/100` on. -/
private theorem ord_cap_299 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (299 / 100 : ℝ) ≤ u) : ω u ≤ (56460 / 100000 : ℝ) := by
  have hlog : Real.log ((199 : ℝ) / 100) ≤ (688135 / 1000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 12 (y := ((199 : ℝ) / 100)) (by norm_num)).2
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have he : (299 / 100 : ℝ) - 1 = 199 / 100 := by norm_num
  refine ord_cap_formula hω (A := (299 / 100 : ℝ)) (C := (56460 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) ?_ hu
  rw [he]
  linarith

/-- `∫ log (v / l) / v ^ 2 = G b - G a` with `G v = -(log (v / l) + 1) / v`. -/
private theorem ord_integral_log_div_sq {l : ℝ} (hl : 0 < l) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, Real.log (v / l) / v ^ 2)
      = -(Real.log (b / l) + 1) / b + (Real.log (a / l) + 1) / a := by
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun v : ℝ => -(Real.log (v / l) + 1) / v) (Real.log (v / l) / v ^ 2) v := by
    intro v hv
    have hav : a ≤ v := by
      rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact hab.trans h1
    have hv0 : v ≠ 0 := (ha.trans_le hav).ne'
    have hd : HasDerivAt (fun v : ℝ => v / l) (1 / l) v := by
      simpa using (hasDerivAt_id v).div_const l
    have hlog : HasDerivAt (fun v : ℝ => Real.log (v / l)) v⁻¹ v := by
      have hbase : HasDerivAt (fun v : ℝ => Real.log v - Real.log l) v⁻¹ v :=
        (Real.hasDerivAt_log hv0).sub_const (Real.log l)
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hv0] with w hw
      exact Real.log_div hw hl.ne'
    have hnum : HasDerivAt (fun v : ℝ => -(Real.log (v / l) + 1)) (-(v⁻¹)) v :=
      (hlog.add_const 1).neg
    have hquot := hnum.div (hasDerivAt_id v) hv0
    have hfun : ((fun v : ℝ => -(Real.log (v / l) + 1)) / id)
        = fun v => -(Real.log (v / l) + 1) / v := rfl
    rw [hfun] at hquot
    simp only [id] at hquot
    have hval : (-(v⁻¹) * v - -(Real.log (v / l) + 1) * 1) / v ^ 2
        = Real.log (v / l) / v ^ 2 := by
      field_simp
      ring
    rw [hval] at hquot
    simpa using hquot
  have hcont : IntervalIntegrable (fun v : ℝ => Real.log (v / l) / v ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ (by fun_prop) ?_
    · have hd : ContinuousOn (fun v : ℝ => v / l) (Set.uIcc a b) := by fun_prop
      exact ContinuousOn.log hd (fun v hv => by
        have hav : a ≤ v := by
          rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact hab.trans h1
        exact (div_pos (ha.trans_le hav) hl).ne')
    · intro v hv
      have hav : a ≤ v := by
        rcases Set.mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact hab.trans h1
      exact (pow_pos (ha.trans_le hav) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  ring



/-! ## The twelve band bound of the `r0j13` first middle sub window

On the separated box of `r0j13` the kernel argument at a point is at least `t / x 1 - 1` with
`t = 419 / 200 - 100 / 353 - 5 / 11 = 1053977 / 776600`.  The inverse sub windows of `x 1` below
are cut at the argument thresholds `16/5, 159/50, ..., 3`, carry the caps `5618/10000` up to
`1411/2500`, and the top sub window carries `566/1000`.  Wu 2004 Lemma 5.2 page 26, D2,13. -/

/-- `omega` is at most `5618/10000` from `16/5` on. -/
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
private theorem m1_cap_top {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : (22799333 / 7766000 : ℝ) ≤ u) : ω u ≤ (566 / 1000 : ℝ) := by
  by_cases h : u ≤ 3
  · exact cap_of_tangent hω (a := (22799333 / 7766000 : ℝ)) (b := 3) (c := (566 / 1000 : ℝ))
      (L := (6932 / 10000 : ℝ)) (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (3 : ℝ) - 1 = 2 from by norm_num]; exact sharp_tail_log_certificates.1)
      (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (buchstab_le_5644 hω (le_of_not_ge h)).trans (by norm_num)

/-- The twelve band bound of the `r0j13` first middle sub window. -/
private theorem m1_band_le {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ}
    (hφ : (419 / 200 : ℝ) ≤ φ) {L0 L2 : ℝ}
    (hL0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ L0)
    (hL2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ L2) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤
      L0 * L2 * (29174552854 / 82341953125 : ℝ) := by
  classical
  have hlo : ∀ j : Fin 3, (0 : ℝ) < (r0j13_lo j : ℝ) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo]
  have hle : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ ((r0j13_hi j : ℝ)) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi]
  have hsep : ∀ i j : Fin 3, i < j → ((r0j13_hi i : ℝ)) ≤ ((r0j13_lo j : ℝ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r0j13_lo, r0j13_hi] <;> norm_num
  have hbox : domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) =
      Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) := by
    rw [domain_eq_box_of_separated _ _ hsep]
    ext x
    exact ⟨fun h j _ => ⟨h.1 j, h.2 j⟩,
      fun h => ⟨fun j => (h j (Set.mem_univ j)).1, fun j => (h j (Set.mem_univ j)).2⟩⟩
  set bb : Fin 13 → ℝ := ![100/353, 1053977/3261720, 1053977/3246188, 1053977/3230656, 1053977/3215124, 1053977/3199592, 1053977/3184060, 1053977/3168528, 1053977/3152996, 1053977/3137464, 1053977/3121932, 1053977/3106400, 10/29] with hbb
  set Cc : Fin 12 → ℝ := ![5618/10000, 5619333/10000000, 562106/1000000, 2811499/5000000, 5625163/10000000, 5627573/10000000, 5630247/10000000, 5633204/10000000, 5636466/10000000, 5640057/10000000, 1411/2500, 566/1000] with hCc
  set box : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) with hbox'
  set Kk : (Fin 3 → ℝ) → ℝ := fun x => ((∏ j, x j) * x 1)⁻¹ with hKk
  set ff : (Fin 3 → ℝ) → ℝ :=
    fun x => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) with hff
  set Ss : Fin 12 → Set (Fin 3 → ℝ) :=
    fun j => {y : Fin 3 → ℝ | y 1 ∈ Set.Icc (bb j.castSucc) (bb j.succ)} with hSs
  have hbb0 : bb (0 : Fin 13) = (100 / 353 : ℝ) := by rw [hbb]; norm_num
  have hbb12 : bb (⟨12, by norm_num⟩ : Fin 13) = (10 / 29 : ℝ) := by rw [hbb]; norm_num
  have hbbpos : ∀ j : Fin 13, 0 < bb j := by
    intro j; fin_cases j <;> norm_num [hbb]
  have hbbstep : ∀ j : Fin 12, bb j.castSucc ≤ bb j.succ := by
    intro j; fin_cases j <;> norm_num [hbb, Fin.castSucc, Fin.succ]
  have hCcpos : ∀ j : Fin 12, 0 < Cc j := by
    intro j; fin_cases j <;> norm_num [hCc]
  have hcover : ∀ y : ℝ, bb 0 ≤ y → y ≤ bb ⟨12, by norm_num⟩ →
      ∃ j : Fin 12, y ∈ Set.Icc (bb j.castSucc) (bb j.succ) := by
    intro y h0 hy
    rcases le_total y (bb ⟨1, by norm_num⟩) with h1 | h1
    · exact ⟨⟨0, by norm_num⟩, h0, h1⟩
    rcases le_total y (bb ⟨2, by norm_num⟩) with h2 | h2
    · exact ⟨⟨1, by norm_num⟩, h1, h2⟩
    rcases le_total y (bb ⟨3, by norm_num⟩) with h3 | h3
    · exact ⟨⟨2, by norm_num⟩, h2, h3⟩
    rcases le_total y (bb ⟨4, by norm_num⟩) with h4 | h4
    · exact ⟨⟨3, by norm_num⟩, h3, h4⟩
    rcases le_total y (bb ⟨5, by norm_num⟩) with h5 | h5
    · exact ⟨⟨4, by norm_num⟩, h4, h5⟩
    rcases le_total y (bb ⟨6, by norm_num⟩) with h6 | h6
    · exact ⟨⟨5, by norm_num⟩, h5, h6⟩
    rcases le_total y (bb ⟨7, by norm_num⟩) with h7 | h7
    · exact ⟨⟨6, by norm_num⟩, h6, h7⟩
    rcases le_total y (bb ⟨8, by norm_num⟩) with h8 | h8
    · exact ⟨⟨7, by norm_num⟩, h7, h8⟩
    rcases le_total y (bb ⟨9, by norm_num⟩) with h9 | h9
    · exact ⟨⟨8, by norm_num⟩, h8, h9⟩
    rcases le_total y (bb ⟨10, by norm_num⟩) with h10 | h10
    · exact ⟨⟨9, by norm_num⟩, h9, h10⟩
    rcases le_total y (bb ⟨11, by norm_num⟩) with h11 | h11
    · exact ⟨⟨10, by norm_num⟩, h10, h11⟩
    · exact ⟨⟨11, by norm_num⟩, h11, hy⟩
  have hargj : ∀ (j : Fin 12) (x : Fin 3 → ℝ), x ∈ box → x ∈ Ss j →
      ((1053977 / 776600 : ℝ) * ((bb j.succ))⁻¹ - 1) ≤ (φ - ∑ i, x i) / x 1 := by
    intro j x hxbox hx
    have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
      fun i => ⟨(hxbox i (Set.mem_univ i)).1, (hxbox i (Set.mem_univ i)).2⟩
    have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
    have hx1le : x 1 ≤ bb j.succ := hx.2
    have hnum : (1053977 / 776600 : ℝ) ≤ φ - x 0 - x 2 := by
      have htp : (1053977 / 776600 : ℝ) = 419 / 200 - (r0j13_hi 0 : ℝ) - (r0j13_hi 2 : ℝ) := by
        norm_num [r0j13_hi]
      rw [htp]
      linarith [hφ, (hmem 0).2, (hmem 2).2]
    have hinv : ((bb j.succ))⁻¹ ≤ (x 1)⁻¹ := inv_anti₀ hx1pos hx1le
    have hstep1 : (1053977 / 776600 : ℝ) * ((bb j.succ))⁻¹
        ≤ (1053977 / 776600 : ℝ) * (x 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hstep2 : (1053977 / 776600 : ℝ) * (x 1)⁻¹ ≤ (φ - x 0 - x 2) * (x 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    have hfin : (φ - x 0 - x 2) * (x 1)⁻¹ = (φ - ∑ i, x i) / x 1 + 1 := by
      rw [Fin.sum_univ_three, div_eq_mul_inv]
      field_simp
      ring
    linarith [hstep1, hstep2, hfin]
  have hcapj : ∀ j : Fin 12, ∀ u : ℝ,
      ((1053977 / 776600 : ℝ) * ((bb j.succ))⁻¹ - 1) ≤ u → ω u ≤ Cc j := by
    intro j u hu
    fin_cases j
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨0, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (32 / 10 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨0, by norm_num⟩ : Fin 12) = (5618 / 10000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_32 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨1, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (159 / 50 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨1, by norm_num⟩ : Fin 12) = (5619333 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_318 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨2, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (79 / 25 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨2, by norm_num⟩ : Fin 12) = (562106 / 1000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_316 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨3, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (157 / 50 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨3, by norm_num⟩ : Fin 12) = (2811499 / 5000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_314 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨4, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (78 / 25 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨4, by norm_num⟩ : Fin 12) = (5625163 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_312 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨5, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (31 / 10 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨5, by norm_num⟩ : Fin 12) = (5627573 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_31 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨6, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (77 / 25 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨6, by norm_num⟩ : Fin 12) = (5630247 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_308 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨7, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (153 / 50 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨7, by norm_num⟩ : Fin 12) = (5633204 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_306 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨8, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (76 / 25 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨8, by norm_num⟩ : Fin 12) = (5636466 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_304 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨9, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (151 / 50 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨9, by norm_num⟩ : Fin 12) = (5640057 / 10000000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_302 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨10, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (3 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨10, by norm_num⟩ : Fin 12) = (1411 / 2500 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_30 hω hu
    · have ht : ((1053977 / 776600 : ℝ) * ((bb (⟨11, by norm_num⟩ : Fin 12).succ)⁻¹) - 1)
        = (22799333 / 7766000 : ℝ) := by
        rw [hbb]; norm_num [Fin.succ]
      have hc : Cc (⟨11, by norm_num⟩ : Fin 12) = (566 / 1000 : ℝ) := by rw [hCc]; norm_num
      rw [ht] at hu
      rw [hc]
      exact m1_cap_top hω hu
  have hpt : ∀ x ∈ box, ff x ≤ ∑ j : Fin 12, Cc j * (Ss j).indicator Kk x := by
    intro x hxbox
    have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
      fun i => ⟨(hxbox i (Set.mem_univ i)).1, (hxbox i (Set.mem_univ i)).2⟩
    have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
    have hKpos : 0 < Kk x := by
      rw [hKk]
      exact inv_pos.mpr (mul_pos (prod_pos fun i _ => (hlo i).trans_le (hmem i).1) hx1pos)
    have hlow1 : bb 0 ≤ x 1 := by rw [hbb0]; simpa [r0j13_lo] using (hmem 1).1
    have hhigh1 : x 1 ≤ bb ⟨12, by norm_num⟩ := by rw [hbb12]; simpa [r0j13_hi] using (hmem 1).2
    obtain ⟨j0, hj0⟩ := hcover (x 1) hlow1 hhigh1
    have hmemj : x ∈ Ss j0 := hj0
    have hcap := hcapj j0 ((φ - ∑ i, x i) / x 1) (hargj j0 x hxbox hmemj)
    have hffeq : ff x = ω ((φ - ∑ i, x i) / x 1) * Kk x := by
      rw [hff, hKk]
      rfl
    rw [hffeq]
    refine le_trans (mul_le_mul_of_nonneg_right hcap hKpos.le) ?_
    have hsingle : Cc j0 * Kk x ≤ ∑ j : Fin 12, Cc j * (Ss j).indicator Kk x := by
      have hle := Finset.single_le_sum
        (f := fun j : Fin 12 => Cc j * (Ss j).indicator Kk x) (fun i _ => by
          have hik : 0 ≤ (Ss i).indicator Kk x := by
            by_cases hi : x ∈ Ss i
            · rw [Set.indicator_of_mem hi]; exact hKpos.le
            · rw [Set.indicator_of_notMem hi]
          exact mul_nonneg (le_of_lt (hCcpos i)) hik) (Finset.mem_univ j0)
      rwa [Set.indicator_of_mem hmemj] at hle
    exact hsingle
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hmeas : ∀ j : Fin 12, MeasurableSet (Ss j) := by
    intro j
    rw [hSs]
    exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hKint : IntegrableOn Kk box volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc)) ?_
    rw [hKk]
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    have hp : ∀ i : Fin 3, 0 < x i := fun i => (hlo i).trans_le (hx i (Set.mem_univ i)).1
    exact (mul_pos (prod_pos fun i _ => hp i) (hp 1)).ne'
  have hSint : ∀ j : Fin 12, IntegrableOn ((Ss j).indicator Kk) box volume :=
    fun j => hKint.indicator (hmeas j)
  have hsumint : IntegrableOn (fun x => ∑ j : Fin 12, Cc j * (Ss j).indicator Kk x) box volume := by
    have h : ∀ j ∈ (Finset.univ : Finset (Fin 12)),
        Integrable (fun x => Cc j * (Ss j).indicator Kk x) (volume.restrict box) :=
      fun j _ => (hSint j).const_mul _
    exact integrable_finset_sum _ h
  have hfint : IntegrableOn ff box volume := by
    rw [hff]
    have hinner : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j) / x 1) box := by
      have h1 : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j)) box := by fun_prop
      have h2 : ContinuousOn (fun x : Fin 3 → ℝ => x 1) box := by fun_prop
      exact h1.div h2 (fun x hx => ((hlo 1).trans_le (hx 1 (Set.mem_univ 1)).1).ne')
    have hbig : ∀ x ∈ box, (1 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
      intro x hx
      have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
        fun i => ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2⟩
      have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
      have h0v : x 0 ≤ (100 / 353 : ℝ) := by simpa [r0j13_hi] using (hmem 0).2
      have h1v : x 1 ≤ (10 / 29 : ℝ) := by simpa [r0j13_hi] using (hmem 1).2
      have h2v : x 2 ≤ (5 / 11 : ℝ) := by simpa [r0j13_hi] using (hmem 2).2
      rw [le_div_iff₀ hx1pos, Fin.sum_univ_three]
      linarith
    have hden : ContinuousOn (fun x : Fin 3 → ℝ => (∏ j, x j) * x 1) box := by fun_prop
    have hcont : ContinuousOn
        (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) box :=
      ContinuousOn.div (hω.1.comp hinner (fun x hx => Set.mem_Ici.mpr (hbig x hx))) hden
        (fun x hx => by
          have hp : ∀ i : Fin 3, 0 < x i := fun i => (hlo i).trans_le (hx i (Set.mem_univ i)).1
          exact (mul_pos (prod_pos fun i _ => hp i) (hp 1)).ne')
    exact hcont.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hband : ∀ j : Fin 12, (∫ x in box, (Ss j).indicator Kk x) =
      Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) := by
    intro j
    have hla : ((r0j13_lo 1 : ℝ)) ≤ bb j.castSucc := by
      fin_cases j <;> norm_num [hbb, Fin.castSucc, r0j13_lo]
    have hbh : bb j.succ ≤ ((r0j13_hi 1 : ℝ)) := by
      fin_cases j <;> norm_num [hbb, Fin.succ, r0j13_hi]
    have hres := band_mass3 (fun i => (r0j13_lo i : ℝ)) (fun i => (r0j13_hi i : ℝ)) hlo hle
      (a := bb j.castSucc) (b := bb j.succ) (hbbpos j.castSucc) (hbbstep j) hla hbh
    simpa [hSs, hbox', hKk] using hres
  have hfirst : buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ
      = ∫ x in box, ff x := by
    rw [buchstabIntegral, hbox]
    rfl
  rw [hfirst]
  refine le_trans (setIntegral_mono_on hfint hsumint hboxm hpt) ?_
  have hsum_eval : (∫ x in box, (∑ j : Fin 12, Cc j * (Ss j).indicator Kk x))
      = ∑ j : Fin 12, Cc j * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
          ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) *
            Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by
    rw [integral_finsetSum _ (fun j _ => (hSint j).const_mul (Cc j))]
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul, hband j])
  rw [hsum_eval]
  have hl0 : 0 ≤ Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hl2 : 0 ≤ Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hL0' : 0 ≤ L0 := le_trans hl0 hL0
  have hstep : ∀ j : Fin 12, Cc j * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
        ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
      ≤ Cc j * (L0 * L2 * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹)) := by
    intro j
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hCcpos j))
    have hd : 0 ≤ (bb j.castSucc)⁻¹ - (bb j.succ)⁻¹ := by
      linarith [inv_anti₀ (hbbpos j.castSucc) (hbbstep j)]
    have h1 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ L0 * L2 :=
      mul_le_mul hL0 hL2 hl2 hL0'
    calc Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
          ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))
        = (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
            Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) := by
          ring
      _ ≤ L0 * L2 * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 hd
  refine le_trans (Finset.sum_le_sum (fun j _ => hstep j)) ?_
  have hfac : (∑ j : Fin 12, Cc j * (L0 * L2 * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹)))
      = L0 * L2 * (∑ j : Fin 12, Cc j * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hfac]
  have hRsum : (∑ j : Fin 12, Cc j * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹))
      = (29174552854 / 82341953125 : ℝ) := by
    rw [hbb, hCc]
    simp only [Fin.sum_univ_succ]
    norm_num [Fin.castSucc, Fin.succ]
  exact le_of_eq (congrArg (fun t => L0 * L2 * t) hRsum)


/-- `∫_l^w log (v / l) / v ^ 2 = 1 / l - (log (w / l) + 1) / w`. -/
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

namespace R0J9

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 1 of 4, phi between 9 / 4 and 37 / 16. Class HARD. -/
theorem window_mid_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (9 / 4 : ℝ) ≤ φ) (hφtop : φ ≤ (37 / 16 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  exact mid_r0j9 hω (by linarith [hφ])

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 2 of 4, phi between 37 / 16 and 19 / 8. Class HARD. -/
theorem window_mid_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (37 / 16 : ℝ) ≤ φ) (hφtop : φ ≤ (19 / 8 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  exact mid_r0j9 hω (by linarith [hφ])

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 3 of 4, phi between 19 / 8 and 39 / 16. Class HARD. -/
theorem window_mid_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (19 / 8 : ℝ) ≤ φ) (hφtop : φ ≤ (39 / 16 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  exact mid_r0j9 hω (by linarith [hφ])

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 4 of 4, phi between 39 / 16 and 5 / 2. Class HARD. -/
theorem window_mid_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (39 / 16 : ℝ) ≤ φ) (hφtop : φ ≤ (5 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) := by
  exact mid_r0j9 hω (by linarith [hφ])

/-- Exactly the statement of the LEAF `SplitR0J9.window_mid`, PROVED from the four sub window
LEAFs above. CONDITIONAL ON those LEAFs. Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 1 page 30. -/
theorem window_mid_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (9 / 4 : ℝ) ≤ φ) (hφtop : φ ≤ (5 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤ ((870161 / 62500000) : ℝ) :=
  cover4 (fun φ => buchstabIntegral ω 1 (fun j => (r0j9_lo j : ℝ)) (fun j => (r0j9_hi j : ℝ)) φ ≤
      ((870161 / 62500000) : ℝ)) (b := 37 / 16) (c := 19 / 8) (d := 39 / 16) hφ hφtop
    (window_mid_1 hω hz) (window_mid_2 hω hz) (window_mid_3 hω hz) (window_mid_4 hω hz)

end R0J9

namespace R0J13

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 1 of 4, phi between 419 / 200 and 339 / 160. Class HARD. -/
theorem window_mid_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (339 / 160 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  have hlog0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ (251629142 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((454 : ℝ) / 353)) (by norm_num)).2
    have he : ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) = (454 : ℝ) / 353 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hlog2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ (276253378 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((29 : ℝ) / 22)) (by norm_num)).2
    have he : ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) = (29 : ℝ) / 22 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  refine (m1_band_le hω hφ hlog0 hlog2).trans ?_
  norm_num

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 2 of 4, phi between 339 / 160 and 857 / 400. Class HARD. -/
theorem window_mid_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (339 / 160 : ℝ) ≤ φ) (hφtop : φ ≤ (857 / 400 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  classical
  have hlo : ∀ j : Fin 3, (0 : ℝ) < (r0j13_lo j : ℝ) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo]
  have hle : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ ((r0j13_hi j : ℝ)) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi]
  have hsep : ∀ i j : Fin 3, i < j → ((r0j13_hi i : ℝ)) ≤ ((r0j13_lo j : ℝ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r0j13_lo, r0j13_hi] <;> norm_num
  have hbox : domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) =
      Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) := by
    rw [domain_eq_box_of_separated _ _ hsep]
    ext x
    exact ⟨fun h j _ => ⟨h.1 j, h.2 j⟩,
      fun h => ⟨fun j => (h j (Set.mem_univ j)).1, fun j => (h j (Set.mem_univ j)).2⟩⟩
  set t : ℝ := (339 / 160 : ℝ) - ∑ j, (r0j13_hi j : ℝ) with ht
  have htval : t = (18667373 / 18017120 : ℝ) := by
    rw [ht]; norm_num [r0j13_hi, Fin.sum_univ_three]
  have ht0 : (0 : ℝ) < t := by rw [htval]; norm_num
  set e1 : ℝ := t / (31 / 10 : ℝ) with he1
  set e2 : ℝ := t / (16 / 5 : ℝ) with he2
  have he1pos : (0 : ℝ) < e1 := by rw [he1]; exact div_pos ht0 (by norm_num)
  have he2pos : (0 : ℝ) < e2 := by rw [he2]; exact div_pos ht0 (by norm_num)
  have he2le1 : e2 ≤ e1 := by
    rw [he1, he2]
    exact div_le_div_of_nonneg_left ht0.le (by norm_num) (by norm_num)
  have hT3 : (30 / 29 : ℝ) ≤ t := by rw [htval]; norm_num
  have hloe2 : (r0j13_lo 1 : ℝ) ≤ e2 := by rw [he2, htval, r0j13_lo]; norm_num
  have he1hi : e1 ≤ (r0j13_hi 1 : ℝ) := by rw [he1, htval, r0j13_hi]; norm_num
  set box : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) with hbox'
  have hboxm : MeasurableSet box := by
    rw [hbox']; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  set K : (Fin 3 → ℝ) → ℝ := fun x => ((∏ j, x j) * x 1)⁻¹ with hK
  set S1 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc e1 ((r0j13_hi 1 : ℝ))} with hS1
  set S2 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc e2 e1} with hS2
  set S3 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc ((r0j13_lo 1 : ℝ)) e2} with hS3
  have hS1m : MeasurableSet S1 := by
    rw [hS1]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hS2m : MeasurableSet S2 := by
    rw [hS2]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hS3m : MeasurableSet S3 := by
    rw [hS3]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hKc : ContinuousOn K box := by
    rw [hK, hbox']
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
    exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hcomp : IsCompact box := by
    rw [hbox']; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKint : IntegrableOn K box volume := hKc.integrableOn_compact hcomp
  have h1int : IntegrableOn (S1.indicator K) box volume := hKint.indicator hS1m
  have h2int : IntegrableOn (S2.indicator K) box volume := hKint.indicator hS2m
  have h3int : IntegrableOn (S3.indicator K) box volume := hKint.indicator hS3m
  have hkerc : ContinuousOn
      (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) box := by
    rw [hbox']
    have hinn : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j) / x 1)
        (Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ)))) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro x hx
      exact ((hlo 1).trans_le (hx 1 (Set.mem_univ 1)).1).ne'
    have hu3 : ∀ x ∈ Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))),
        (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
      intro x hx
      have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
      have hsum : ∑ j, x j ≤ ∑ j, (r0j13_hi j : ℝ) := Finset.sum_le_sum (fun j _ => (hx j (Set.mem_univ j)).2)
      have hT : t ≤ φ - ∑ j, x j := by rw [ht]; linarith
      rw [le_div_iff₀ (hp 1)]
      have hxle : x 1 ≤ (10 / 29 : ℝ) := by
        have hh := (hx 1 (Set.mem_univ 1)).2
        rw [r0j13_hi] at hh
        norm_num at hh ⊢
        exact hh
      have h3t : (3 : ℝ) * (10 / 29) ≤ t := by linarith [hT3]
      nlinarith
    refine ContinuousOn.div ?_ (by fun_prop) ?_
    · exact hω.1.comp hinn (fun x hx => Set.mem_Ici.mpr (by linarith [hu3 x hx]))
    · intro x hx
      have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
      exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hpt : ∀ x ∈ box, ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
      (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x := by
    intro x hx
    rw [hbox'] at hx
    have hxb : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ x j ∧ x j ≤ ((r0j13_hi j : ℝ)) :=
      fun j => ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2⟩
    have hxpos : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hxb j).1
    have hx1pos : (0 : ℝ) < x 1 := hxpos 1
    have hsum : ∑ j, x j ≤ ∑ j, (r0j13_hi j : ℝ) := Finset.sum_le_sum (fun j _ => (hxb j).2)
    have hT : t ≤ φ - ∑ j, x j := by
      rw [ht]; linarith
    have hKpos : 0 < K x := by
      rw [hK]
      exact inv_pos.mpr (mul_pos (prod_pos fun j _ => hxpos j) hx1pos)
    have hker : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)
        = ω ((φ - ∑ j, x j) / x 1) * K x := by
      rw [hK, div_eq_mul_inv]
    rw [hker]
    have h1nn : (0 : ℝ) ≤ (5644 / 10000 : ℝ) * S1.indicator K x := by
      by_cases hm : x ∈ S1
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    have h2nn : (0 : ℝ) ≤ (5627573 / 10000000 : ℝ) * S2.indicator K x := by
      by_cases hm : x ∈ S2
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    have h3nn : (0 : ℝ) ≤ (5618 / 10000 : ℝ) * S3.indicator K x := by
      by_cases hm : x ∈ S3
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    rcases le_total (x 1) e2 with h | h
    · have hS3x : x ∈ S3 := by rw [hS3]; exact ⟨(hxb 1).1, h⟩
      have hu : (16 / 5 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : (16 / 5 : ℝ) * x 1 ≤ t := by
          have h1 : x 1 ≤ t / (16 / 5 : ℝ) := h
          calc (16 / 5 : ℝ) * x 1 ≤ (16 / 5) * (t / (16 / 5)) := by nlinarith
            _ = t := by field_simp
        linarith
      have hc := cap_5618_from hω hu
      have h3 : S3.indicator K x = K x := Set.indicator_of_mem hS3x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5618 / 10000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5618 / 10000 : ℝ) * S3.indicator K x := by rw [h3]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h1nn, h2nn]
    rcases le_total (x 1) e1 with h2' | h2'
    · have hS2x : x ∈ S2 := by rw [hS2]; exact ⟨h, h2'⟩
      have hu : (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : (31 / 10 : ℝ) * x 1 ≤ t := by
          have h1 : x 1 ≤ t / (31 / 10 : ℝ) := h2'
          calc (31 / 10 : ℝ) * x 1 ≤ (31 / 10) * (t / (31 / 10)) := by nlinarith
            _ = t := by field_simp
        linarith
      have hc := cap_5627573 hω hu
      have h2 : S2.indicator K x = K x := Set.indicator_of_mem hS2x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5627573 / 10000000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5627573 / 10000000 : ℝ) * S2.indicator K x := by rw [h2]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h1nn, h3nn]
    · have hS1x : x ∈ S1 := by rw [hS1]; exact ⟨h2', (hxb 1).2⟩
      have hu : (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : x 1 ≤ (10 / 29 : ℝ) := by
          have hh := (hxb 1).2
          rw [r0j13_hi] at hh
          norm_num at hh ⊢
          exact hh
        have h3t : (3 : ℝ) * (10 / 29) ≤ t := by
          have h' : (30 / 29 : ℝ) ≤ t := hT3
          linarith
        nlinarith
      have hc := buchstab_le_5644 hω hu
      have h1 : S1.indicator K x = K x := Set.indicator_of_mem hS1x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5644 / 10000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5644 / 10000 : ℝ) * S1.indicator K x := by rw [h1]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h2nn, h3nn]
  have hAint : IntegrableOn (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x)
      box volume := h1int.const_mul _
  have hBint : IntegrableOn (fun x : Fin 3 → ℝ => (5627573 / 10000000 : ℝ) * S2.indicator K x)
      box volume := h2int.const_mul _
  have hCint : IntegrableOn (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * S3.indicator K x)
      box volume := h3int.const_mul _
  have hRint : IntegrableOn
      (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x) box volume :=
    (hAint.add hBint).add hCint
  have hbound := setIntegral_mono_on (hkerc.integrableOn_compact hcomp) hRint hboxm hpt
  have hL0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ (251629142 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((454 : ℝ) / 353)) (by norm_num)).2
    have he : ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) = (454 : ℝ) / 353 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hL2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ (276253378 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((29 : ℝ) / 22)) (by norm_num)).2
    have he : ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) = (29 : ℝ) / 22 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hL0n : (0 : ℝ) ≤ Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hL2n : (0 : ℝ) ≤ Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hm1 : (∫ x in box, S1.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := e1) (b := (r0j13_hi 1 : ℝ)) he1pos he1hi (hloe2.trans he2le1) le_rfl
  have hm2 : (∫ x in box, S2.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (e2⁻¹ - e1⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := e2) (b := e1) he2pos he2le1 hloe2 he1hi
  have hm3 : (∫ x in box, S3.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := (r0j13_lo 1 : ℝ)) (b := e2) (hlo 1) hloe2 le_rfl (he2le1.trans he1hi)
  have hsumint : (∫ x in box, ((5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x))
      = ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
        + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by
    rw [show (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x
          + (5627573 / 10000000 : ℝ) * S2.indicator K x
          + (5618 / 10000 : ℝ) * S3.indicator K x)
        = ((fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x)
            + (fun x : Fin 3 → ℝ => (5627573 / 10000000 : ℝ) * S2.indicator K x))
          + (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * S3.indicator K x) from rfl]
    rw [integral_add' (hAint.add hBint) hCint, integral_add' hAint hBint,
      integral_const_mul, integral_const_mul, integral_const_mul, hm1, hm2, hm3]
  have hSval : (5644 / 10000 : ℝ) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
      + (5627573 / 10000000 : ℝ) * (e2⁻¹ - e1⁻¹)
      + (5618 / 10000 : ℝ) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹)
      = (16533021922649 / 46668432500000 : ℝ) := by
    rw [he1, he2, htval, r0j13_lo, r0j13_hi]
    norm_num
  have hkey : ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
          * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
        + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
      ≤ (24633499 / 1000000000 : ℝ) := by
    have hfac : ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
          + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
          + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
          = ((5644 / 10000 : ℝ) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
              + (5627573 / 10000000 : ℝ) * (e2⁻¹ - e1⁻¹)
              + (5618 / 10000 : ℝ) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹))
            * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by ring
    rw [hfac, hSval]
    have hLL : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
        * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))
        ≤ (251629142 / 1000000000 : ℝ) * (276253378 / 1000000000 : ℝ) :=
      mul_le_mul hL0 hL2 hL2n (by norm_num)
    calc (16533021922649 / 46668432500000 : ℝ)
          * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        ≤ (16533021922649 / 46668432500000 : ℝ)
            * ((251629142 / 1000000000 : ℝ) * (276253378 / 1000000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLL (by norm_num)
      _ ≤ (24633499 / 1000000000 : ℝ) := by norm_num
  have hfirst : buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ
      = ∫ x in box, ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) := by
    rw [buchstabIntegral, hbox]
    rfl
  have hlast : (∫ x in box, ((5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x)) ≤ (24633499 / 1000000000 : ℝ) := by
    rw [hsumint]
    exact hkey
  exact le_trans hfirst.le (le_trans hbound hlast)


/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 3 of 4, phi between 857 / 400 and 1733 / 800. Class HARD. -/
theorem window_mid_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (857 / 400 : ℝ) ≤ φ) (hφtop : φ ≤ (1733 / 800 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  classical
  have hlo : ∀ j : Fin 3, (0 : ℝ) < (r0j13_lo j : ℝ) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo]
  have hle : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ ((r0j13_hi j : ℝ)) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi]
  have hsep : ∀ i j : Fin 3, i < j → ((r0j13_hi i : ℝ)) ≤ ((r0j13_lo j : ℝ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r0j13_lo, r0j13_hi] <;> norm_num
  have hbox : domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) =
      Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) := by
    rw [domain_eq_box_of_separated _ _ hsep]
    ext x
    exact ⟨fun h j _ => ⟨h.1 j, h.2 j⟩,
      fun h => ⟨fun j => (h j (Set.mem_univ j)).1, fun j => (h j (Set.mem_univ j)).2⟩⟩
  set t : ℝ := (857 / 400 : ℝ) - ∑ j, (r0j13_hi j : ℝ) with ht
  have htval : t = (47738199 / 45042800 : ℝ) := by
    rw [ht]; norm_num [r0j13_hi, Fin.sum_univ_three]
  have ht0 : (0 : ℝ) < t := by rw [htval]; norm_num
  set e1 : ℝ := t / (31 / 10 : ℝ) with he1
  set e2 : ℝ := t / (16 / 5 : ℝ) with he2
  have he1pos : (0 : ℝ) < e1 := by rw [he1]; exact div_pos ht0 (by norm_num)
  have he2pos : (0 : ℝ) < e2 := by rw [he2]; exact div_pos ht0 (by norm_num)
  have he2le1 : e2 ≤ e1 := by
    rw [he1, he2]
    exact div_le_div_of_nonneg_left ht0.le (by norm_num) (by norm_num)
  have hT3 : (30 / 29 : ℝ) ≤ t := by rw [htval]; norm_num
  have hloe2 : (r0j13_lo 1 : ℝ) ≤ e2 := by rw [he2, htval, r0j13_lo]; norm_num
  have he1hi : e1 ≤ (r0j13_hi 1 : ℝ) := by rw [he1, htval, r0j13_hi]; norm_num
  set box : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) with hbox'
  have hboxm : MeasurableSet box := by
    rw [hbox']; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  set K : (Fin 3 → ℝ) → ℝ := fun x => ((∏ j, x j) * x 1)⁻¹ with hK
  set S1 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc e1 ((r0j13_hi 1 : ℝ))} with hS1
  set S2 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc e2 e1} with hS2
  set S3 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | y 1 ∈ Set.Icc ((r0j13_lo 1 : ℝ)) e2} with hS3
  have hS1m : MeasurableSet S1 := by
    rw [hS1]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hS2m : MeasurableSet S2 := by
    rw [hS2]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hS3m : MeasurableSet S3 := by
    rw [hS3]; exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hKc : ContinuousOn K box := by
    rw [hK, hbox']
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
    exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hcomp : IsCompact box := by
    rw [hbox']; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKint : IntegrableOn K box volume := hKc.integrableOn_compact hcomp
  have h1int : IntegrableOn (S1.indicator K) box volume := hKint.indicator hS1m
  have h2int : IntegrableOn (S2.indicator K) box volume := hKint.indicator hS2m
  have h3int : IntegrableOn (S3.indicator K) box volume := hKint.indicator hS3m
  have hkerc : ContinuousOn
      (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) box := by
    rw [hbox']
    have hinn : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j) / x 1)
        (Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ)))) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro x hx
      exact ((hlo 1).trans_le (hx 1 (Set.mem_univ 1)).1).ne'
    have hu3 : ∀ x ∈ Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))),
        (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
      intro x hx
      have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
      have hsum : ∑ j, x j ≤ ∑ j, (r0j13_hi j : ℝ) := Finset.sum_le_sum (fun j _ => (hx j (Set.mem_univ j)).2)
      have hT : t ≤ φ - ∑ j, x j := by rw [ht]; linarith
      rw [le_div_iff₀ (hp 1)]
      have hxle : x 1 ≤ (10 / 29 : ℝ) := by
        have hh := (hx 1 (Set.mem_univ 1)).2
        rw [r0j13_hi] at hh
        norm_num at hh ⊢
        exact hh
      have h3t : (3 : ℝ) * (10 / 29) ≤ t := by linarith [hT3]
      nlinarith
    refine ContinuousOn.div ?_ (by fun_prop) ?_
    · exact hω.1.comp hinn (fun x hx => Set.mem_Ici.mpr (by linarith [hu3 x hx]))
    · intro x hx
      have hp : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hx j (Set.mem_univ j)).1
      exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  have hpt : ∀ x ∈ box, ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
      (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x := by
    intro x hx
    rw [hbox'] at hx
    have hxb : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ x j ∧ x j ≤ ((r0j13_hi j : ℝ)) :=
      fun j => ⟨(hx j (Set.mem_univ j)).1, (hx j (Set.mem_univ j)).2⟩
    have hxpos : ∀ j : Fin 3, 0 < x j := fun j => (hlo j).trans_le (hxb j).1
    have hx1pos : (0 : ℝ) < x 1 := hxpos 1
    have hsum : ∑ j, x j ≤ ∑ j, (r0j13_hi j : ℝ) := Finset.sum_le_sum (fun j _ => (hxb j).2)
    have hT : t ≤ φ - ∑ j, x j := by
      rw [ht]; linarith
    have hKpos : 0 < K x := by
      rw [hK]
      exact inv_pos.mpr (mul_pos (prod_pos fun j _ => hxpos j) hx1pos)
    have hker : ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)
        = ω ((φ - ∑ j, x j) / x 1) * K x := by
      rw [hK, div_eq_mul_inv]
    rw [hker]
    have h1nn : (0 : ℝ) ≤ (5644 / 10000 : ℝ) * S1.indicator K x := by
      by_cases hm : x ∈ S1
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    have h2nn : (0 : ℝ) ≤ (5627573 / 10000000 : ℝ) * S2.indicator K x := by
      by_cases hm : x ∈ S2
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    have h3nn : (0 : ℝ) ≤ (5618 / 10000 : ℝ) * S3.indicator K x := by
      by_cases hm : x ∈ S3
      · rw [Set.indicator_of_mem hm]; nlinarith [hKpos]
      · rw [Set.indicator_of_notMem hm]; norm_num
    rcases le_total (x 1) e2 with h | h
    · have hS3x : x ∈ S3 := by rw [hS3]; exact ⟨(hxb 1).1, h⟩
      have hu : (16 / 5 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : (16 / 5 : ℝ) * x 1 ≤ t := by
          have h1 : x 1 ≤ t / (16 / 5 : ℝ) := h
          calc (16 / 5 : ℝ) * x 1 ≤ (16 / 5) * (t / (16 / 5)) := by nlinarith
            _ = t := by field_simp
        linarith
      have hc := cap_5618_from hω hu
      have h3 : S3.indicator K x = K x := Set.indicator_of_mem hS3x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5618 / 10000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5618 / 10000 : ℝ) * S3.indicator K x := by rw [h3]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h1nn, h2nn]
    rcases le_total (x 1) e1 with h2' | h2'
    · have hS2x : x ∈ S2 := by rw [hS2]; exact ⟨h, h2'⟩
      have hu : (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : (31 / 10 : ℝ) * x 1 ≤ t := by
          have h1 : x 1 ≤ t / (31 / 10 : ℝ) := h2'
          calc (31 / 10 : ℝ) * x 1 ≤ (31 / 10) * (t / (31 / 10)) := by nlinarith
            _ = t := by field_simp
        linarith
      have hc := cap_5627573 hω hu
      have h2 : S2.indicator K x = K x := Set.indicator_of_mem hS2x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5627573 / 10000000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5627573 / 10000000 : ℝ) * S2.indicator K x := by rw [h2]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h1nn, h3nn]
    · have hS1x : x ∈ S1 := by rw [hS1]; exact ⟨h2', (hxb 1).2⟩
      have hu : (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
        rw [le_div_iff₀ hx1pos]
        have hxle : x 1 ≤ (10 / 29 : ℝ) := by
          have hh := (hxb 1).2
          rw [r0j13_hi] at hh
          norm_num at hh ⊢
          exact hh
        have h3t : (3 : ℝ) * (10 / 29) ≤ t := by
          have h' : (30 / 29 : ℝ) ≤ t := hT3
          linarith
        nlinarith
      have hc := buchstab_le_5644 hω hu
      have h1 : S1.indicator K x = K x := Set.indicator_of_mem hS1x _
      calc ω ((φ - ∑ j, x j) / x 1) * K x ≤ (5644 / 10000 : ℝ) * K x :=
            mul_le_mul_of_nonneg_right hc hKpos.le
        _ = (5644 / 10000 : ℝ) * S1.indicator K x := by rw [h1]
        _ ≤ (5644 / 10000 : ℝ) * S1.indicator K x + (5627573 / 10000000 : ℝ) * S2.indicator K x
              + (5618 / 10000 : ℝ) * S3.indicator K x := by nlinarith [h2nn, h3nn]
  have hAint : IntegrableOn (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x)
      box volume := h1int.const_mul _
  have hBint : IntegrableOn (fun x : Fin 3 → ℝ => (5627573 / 10000000 : ℝ) * S2.indicator K x)
      box volume := h2int.const_mul _
  have hCint : IntegrableOn (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * S3.indicator K x)
      box volume := h3int.const_mul _
  have hRint : IntegrableOn
      (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x) box volume :=
    (hAint.add hBint).add hCint
  have hbound := setIntegral_mono_on (hkerc.integrableOn_compact hcomp) hRint hboxm hpt
  have hL0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ (251629142 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((454 : ℝ) / 353)) (by norm_num)).2
    have he : ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) = (454 : ℝ) / 353 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hL2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ (276253378 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((29 : ℝ) / 22)) (by norm_num)).2
    have he : ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) = (29 : ℝ) / 22 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hL0n : (0 : ℝ) ≤ Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hL2n : (0 : ℝ) ≤ Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hm1 : (∫ x in box, S1.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := e1) (b := (r0j13_hi 1 : ℝ)) he1pos he1hi (hloe2.trans he2le1) le_rfl
  have hm2 : (∫ x in box, S2.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (e2⁻¹ - e1⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := e2) (b := e1) he2pos he2le1 hloe2 he1hi
  have hm3 : (∫ x in box, S3.indicator K x)
      = Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹)
          * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    band_mass3 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) hlo hle
      (a := (r0j13_lo 1 : ℝ)) (b := e2) (hlo 1) hloe2 le_rfl (he2le1.trans he1hi)
  have hsumint : (∫ x in box, ((5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x))
      = ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
        + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by
    rw [show (fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x
          + (5627573 / 10000000 : ℝ) * S2.indicator K x
          + (5618 / 10000 : ℝ) * S3.indicator K x)
        = ((fun x : Fin 3 → ℝ => (5644 / 10000 : ℝ) * S1.indicator K x)
            + (fun x : Fin 3 → ℝ => (5627573 / 10000000 : ℝ) * S2.indicator K x))
          + (fun x : Fin 3 → ℝ => (5618 / 10000 : ℝ) * S3.indicator K x) from rfl]
    rw [integral_add' (hAint.add hBint) hCint, integral_add' hAint hBint,
      integral_const_mul, integral_const_mul, integral_const_mul, hm1, hm2, hm3]
  have hSval : (5644 / 10000 : ℝ) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
      + (5627573 / 10000000 : ℝ) * (e2⁻¹ - e1⁻¹)
      + (5618 / 10000 : ℝ) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹)
      = (338071652393 / 954763980000 : ℝ) := by
    rw [he1, he2, htval, r0j13_lo, r0j13_hi]
    norm_num
  have hkey : ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
          * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
        + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
      ≤ (24633499 / 1000000000 : ℝ) := by
    have hfac : ((5644 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
          + (5627573 / 10000000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * (e2⁻¹ - e1⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
          + (5618 / 10000 : ℝ) * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹) * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
          = ((5644 / 10000 : ℝ) * (e1⁻¹ - ((r0j13_hi 1 : ℝ))⁻¹)
              + (5627573 / 10000000 : ℝ) * (e2⁻¹ - e1⁻¹)
              + (5618 / 10000 : ℝ) * (((r0j13_lo 1 : ℝ))⁻¹ - e2⁻¹))
            * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
              * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by ring
    rw [hfac, hSval]
    have hLL : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
        * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))
        ≤ (251629142 / 1000000000 : ℝ) * (276253378 / 1000000000 : ℝ) :=
      mul_le_mul hL0 hL2 hL2n (by norm_num)
    calc (338071652393 / 954763980000 : ℝ)
          * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ))
            * Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)))
        ≤ (338071652393 / 954763980000 : ℝ)
            * ((251629142 / 1000000000 : ℝ) * (276253378 / 1000000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLL (by norm_num)
      _ ≤ (24633499 / 1000000000 : ℝ) := by norm_num
  have hfirst : buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ
      = ∫ x in box, ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) := by
    rw [buchstabIntegral, hbox]
    rfl
  have hlast : (∫ x in box, ((5644 / 10000 : ℝ) * S1.indicator K x
        + (5627573 / 10000000 : ℝ) * S2.indicator K x
        + (5618 / 10000 : ℝ) * S3.indicator K x)) ≤ (24633499 / 1000000000 : ℝ) := by
    rw [hsumint]
    exact hkey
  exact le_trans hfirst.le (le_trans hbound hlast)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the
Buchstab integral, middle window sub window 4 of 4, phi between 1733 / 800 and 219 / 100. Class HARD. -/
theorem window_mid_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (1733 / 800 : ℝ) ≤ φ) (hφtop : φ ≤ (219 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  have h := integral_le_cap hω (n := 1) r0j13_lo r0j13_hi (φ := φ) (A := (314 / 100 : ℝ))
    (C := (5624 / 10000 : ℝ)) (by norm_num) (by norm_num) (fun u hu => cap_5624 hω hu)
    (by intro j; fin_cases j <;> norm_num [r0j13_lo])
    (fun x hx => corner_ge (lo := r0j13_lo) (hi := r0j13_hi) (φ := φ)
      (A := (314 / 100 : ℝ)) (P := (1733 / 800 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r0j13_lo]) hφ
      (by norm_num [r0j13_hi, Fin.sum_univ_three]) hx)
  have hm := r0j13_kernel_mass_le
  calc buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ
      ≤ (5624 / 10000 : ℝ) * (∫ x in domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)),
          1 / ((∏ j, x j) * x 1)) := h
    _ ≤ (5624 / 10000 : ℝ) * (43796 / 1000000 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ (24633499 / 1000000000 : ℝ) := by norm_num

/-- Exactly the statement of the LEAF `SplitR0J13.window_mid`, PROVED from the four sub window
LEAFs above. CONDITIONAL ON those LEAFs. Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30. -/
theorem window_mid_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (219 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) :=
  cover4 (fun φ => buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤
      ((24633499 / 1000000000) : ℝ)) (b := 339 / 160) (c := 857 / 400) (d := 1733 / 800) hφ hφtop
    (window_mid_1 hω hz) (window_mid_2 hω hz) (window_mid_3 hω hz) (window_mid_4 hω hz)

end R0J13

end LeanLab.ChenDoubleSieve.Task587.MidSplit1122
