import LeanLab.BHP1997.UpperShortC165Leaves
import LeanLab.BHP1997.UpperProfileExcess
import LeanLab.BHP1997.UpperBuchstabGrowth

/-!
P0069 pages 51 and 53. Formalization of the explicit raw upper profile at
arbitrarily large scales where the upper sieve level is an integer.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open DecompC165b
open LeanLab.ChenDoubleSieve.Wu04Functional
open scoped BigOperators

/-- Page 53, the two terms in the density display. On a cofinal set of scales
the raw upper weight tracks the sum of the explicit rough and deleted profiles.
The error is of size Y divided by the cube of log x. -/
theorem upper_raw_explicit_profile_cofinal
    {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      |∑ m ∈ rightInterval ε x,
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          (ω ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) / upperC4 ε) /
              upperC4 ε +
            upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)))) /
            Real.log (x ^ (11 / 20 + ε)))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-3 : ℝ) := by
  obtain ⟨K, hK, hcof⟩ := upslack_deleted_cofactor_windows (ι := Unit) hω hz hε hε8
    (A := 3) (by norm_num)
  obtain ⟨C, hC⟩ := upslack_deleted_profile_prefix hω hz hε hε8 3 (by norm_num)
  refine ⟨8 * K + |C|, fun X => ?_⟩
  let b : ℝ := 11 / 20 + ε
  let c : ℝ := upperC4 ε
  let e : ℝ := b * c
  let T : ℝ := max X (max (Real.exp 2) (max C ((max K 2) ^ 2)))
  have hc : 0 < c := by dsimp [c, upperC4]; linarith
  have he : 0 < e := mul_pos (by dsimp [b]; linarith) hc
  have hTx : Real.exp 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0 < T := (Real.exp_pos 2).trans_le hTx
  let Z : ℕ := ⌈T ^ e⌉₊
  let x : ℝ := (Z : ℝ) ^ e⁻¹
  have hxT : T ≤ x := by
    calc
      T = (T ^ e) ^ e⁻¹ := by rw [← Real.rpow_mul hT.le, mul_inv_cancel₀ he.ne', Real.rpow_one]
      _ ≤ x := Real.rpow_le_rpow (Real.rpow_nonneg hT.le _) (Nat.le_ceil _)
        (inv_nonneg.mpr he.le)
  refine ⟨x, (le_max_left _ _).trans hxT, ?_⟩
  let Y : ℝ := x ^ b
  let L : ℝ := Real.log Y
  have hxExp : Real.exp 2 ≤ x := hTx.trans hxT
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxExp
  have hlogx : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxExp
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hlarge : (max K 2) ^ 2 ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxT
  have hYlarge : max K 2 ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx1 hlarge
  have hY2 : 2 ≤ Y := (le_max_right _ _).trans hYlarge
  have hZeq : Y ^ c = (Z : ℝ) := by
    change (x ^ b) ^ c = _
    rw [← Real.rpow_mul hx0.le]
    change ((Z : ℝ) ^ e⁻¹) ^ e = _
    rw [← Real.rpow_mul (Nat.cast_nonneg Z), inv_mul_cancel₀ he.ne', Real.rpow_one]
  have hlogZ : Real.log (Z : ℝ) = c * L := by
    rw [← hZeq, Real.log_rpow hY0]
  let c₁ := upperC1 ε
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁, upperC1]; linarith
  have hc₁c : 2 * c₁ ≤ c := by dsimp [c₁, c, upperC1, upperC4]; linarith
  have hZsize : (2 * Y) ^ upperC1 ε ≤ (Z : ℝ) := by
    rw [← hZeq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY0.le]
    calc
      _ ≤ Y ^ c₁ * Y ^ c₁ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hY2 hc₁)
          (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (2 * c₁) := by rw [← Real.rpow_add hY0]; congr 1; ring
      _ ≤ Y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hc₁c
  have hKY : K ≤ 2 * Y := by linarith [le_max_left K 2]
  have hrough := hcof (2 * Y) hKY {()} (fun _ => 2) (fun _ => Z)
    (fun _ _ => ⟨le_rfl, by change (2 : ℝ) ≤ 2 * Y; linarith, hZsize⟩) (4 * Y) (by linarith) (by linarith)
  simp only [Finset.sum_singleton, Nat.cast_ofNat] at hrough
  rw [show 2 * Y / 2 = Y by ring, show 4 * Y / 2 = 2 * Y by ring,
    show K * (2 * Y) * Real.log (2 * Y) ^ (-3 : ℝ) * (2 : ℝ)⁻¹ =
      K * Y * Real.log (2 * Y) ^ (-3 : ℝ) by ring] at hrough
  change |∑ m ∈ rightInterval ε x,
      (upperRough m (Z : ℝ) - ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) /
        Real.log (Z : ℝ))| ≤ K * Y * Real.log (2 * Y) ^ (-3 : ℝ) at hrough
  rw [hlogZ, ← hZeq] at hrough
  have hxC : C ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxT
  have hdel := hC x hxC (2 * Y) le_rfl
  have hfilter : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y) =
      rightInterval ε x := by
    apply Finset.filter_true_of_mem
    intro m hm
    exact (upslack_del_mem_bounds hm).2.1
  rw [hfilter] at hdel
  have hsplit (m : ℕ) :
      upperRawWeight ε Y m -
          (ω ((Real.log (m : ℝ) / L) / c) / c +
            upperDeletedProfile ω ε (Real.log (m : ℝ) / L)) / L =
        (upperRough m (Y ^ c) - ω (Real.log (m : ℝ) / (c * L)) / (c * L)) +
          (upperK ε Y m - upperKept ε Y m -
            upperDeletedProfile ω ε (Real.log (m : ℝ) / L) / L) := by
    rw [upper_raw_eq_rough_add_deleted ε (by linarith) m]
    unfold upperDeletedSum
    rw [show Real.log (m : ℝ) / (c * L) = (Real.log (m : ℝ) / L) / c by
      rw [div_div, mul_comm L c]]
    ring
  change |∑ m ∈ rightInterval ε x,
      (upperRawWeight ε Y m -
        (ω ((Real.log (m : ℝ) / L) / c) / c +
          upperDeletedProfile ω ε (Real.log (m : ℝ) / L)) / L)| ≤ _
  simp only [hsplit, Finset.sum_add_distrib]
  have hlogx0 : 0 < Real.log x := by linarith
  have hlog : Real.log x / 2 ≤ Real.log (2 * Y) :=
    (Decomp514a.log_scale_bounds hε hε8 hx0 (by linarith)).1
  have hinv (a : ℝ) (ha : 0 ≤ a) : a ^ (-3 : ℝ) = (a ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg ha]
    norm_cast
  have hpow : Real.log (2 * Y) ^ (-3 : ℝ) ≤ 8 * Real.log x ^ (-3 : ℝ) := by
    calc
      _ ≤ (Real.log x / 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by norm_num)
      _ = _ := by rw [hinv _ (by positivity), hinv _ hlogx0.le]; field_simp <;> ring
  refine (abs_add_le _ _).trans ((add_le_add hrough hdel).trans ?_)
  calc
    _ ≤ (K * Y) * (8 * Real.log x ^ (-3 : ℝ)) + |C| * Y * Real.log x ^ (-3 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hY0.le)
          (Real.rpow_nonneg hlogx0.le _))
    _ = _ := by ring

/-- Page 3 display 1.8 and page 53. An eventual majorant at the exact density
forces the deleted profile to lose nearly 0.022 times the increment along
exponents arbitrarily close to one. -/
theorem upper_exact_distribution_forces_deleted_loss
    {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (∃ lam : ℝ → ℕ → ℝ,
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε)
        (upperNormCoeff ε lam)) →
    ∀ η κ : ℝ, 0 < η → κ < 22 / 1000 →
      ∃ s : ℝ, 1 < s ∧ s ≤ 1 + η ∧
        upperDeletedProfile ω ε s - upperDeletedProfile ω ε 1 < -κ * (s - 1) := by
  rintro ⟨lam, ⟨X, hX⟩, hdist⟩ η κ hη hκ
  let F (s : ℝ) := ω (s / upperC4 ε) / upperC4 ε + upperDeletedProfile ω ε s
  let f (x : ℝ) (m : ℕ) := upperRawWeight ε (x ^ (11 / 20 + ε)) m
  let ρ : ℝ := min η (1 / 1000)
  have hρ : 0 < ρ := lt_min hη (by norm_num)
  have hcl : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := by unfold upperC4; linarith
  have hcu : upperC4 ε ≤ 106249 / 400000 := by unfold upperC4; linarith
  by_contra hbad
  have hgrowth : ∀ s ∈ Set.Icc (1 : ℝ) (1 + ρ),
      (22 / 1000 - κ) * (s - 1) ≤ F s - F 1 := by
    intro s hs
    have hto : s ≤ (1001 / 1000 : ℝ) := by
      have h := min_le_right η (1 / 1000 : ℝ)
      change ρ ≤ _ at h
      linarith [hs.2]
    have hrough := upper_buchstab_scaled_growth hω hcl hcu ⟨hs.1, hto⟩
    have hdel : -κ * (s - 1) ≤ upperDeletedProfile ω ε s - upperDeletedProfile ω ε 1 := by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, sub_self, mul_zero, sub_self]
      · apply le_of_not_gt
        intro hslope
        have h := min_le_left η (1 / 1000 : ℝ)
        change ρ ≤ _ at h
        exact hbad ⟨s, hlt, by linarith [hs.2], hslope⟩
    dsimp only [F]
    linarith only [hrough, hdel]
  have hprofile : ∃ C : ℝ, ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      |∑ m ∈ rightInterval ε x,
        (f x m - F (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
          Real.log (x ^ (11 / 20 + ε)))| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-3 : ℝ) :=
    upper_raw_explicit_profile_cofinal hω hz hε hε8
  apply Upper312Route.short_majorant_false_of_growing_profile hε hε8 (sub_pos.mpr hκ) hρ
    hgrowth hprofile
  refine ⟨upperNormCoeff ε lam, ?_, max X 4, fun x hx m hm => ?_⟩
  · simpa only [F, upperDeletedProfile_one] using hdist
  have hY := upper_Y_ge_two hε ((le_max_right _ _).trans hx)
  have hraw := upper_raw_nonneg ε (by linarith : 1 ≤ x ^ (11 / 20 + ε)) m
  have hlam := hX x ((le_max_left _ _).trans hx) m hm
  simp only [upperNormCoeff, hY, hm, and_self, ↓reduceIte]
  simpa only [f, one_mul] using mul_le_mul_of_nonneg_right hlam hraw

end LeanLab.BHP1997.DecompC165d
