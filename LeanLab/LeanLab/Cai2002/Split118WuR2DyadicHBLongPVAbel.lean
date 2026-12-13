/-
Partial summation of the Polya-Vinogradov inequality against log n.
J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121: "Par sommation par parties et
l'inegalite de Polya-Vinogradov [17]". ROUTE BURST burst-20261212, session S2, KEEP GOING on
target Cai2002, branch claude/Cai2002-S2-b1212-p3, stacked on claude/Cai2002-S2-b1212-p2. See
notes/burst-20261212/Cai2002-S2-b1212-p3.md.

* `wu_hb_pv_interval_of_plain`: the exact statement of `leaf_wu_hb_pv_interval` from the plain
  Polya-Vinogradov LEAF `leaf_wu_pv_plain`, the log weighted bound by Abel summation.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBLongPVPlain

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Abel summation core: with partial sums `T n` of `c` over `Ioc a n` and nondecreasing `w`,
the weighted sum equals `T b * w b - R` with `R` bounded by `M * (w b - w a)`. -/
theorem abel_core (c : ℕ → ℂ) (w : ℕ → ℝ) (a : ℕ) (M : ℝ) (hw : Monotone w)
    (hM : ∀ n, ‖∑ k ∈ Ioc a n, c k‖ ≤ M) :
    ∀ b, a ≤ b → ∃ R : ℂ, ∑ n ∈ Ioc a b, c n * (w n : ℂ) =
        (∑ k ∈ Ioc a b, c k) * (w b : ℂ) - R ∧ ‖R‖ ≤ M * (w b - w a) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp⟩
  | succ b hab ih =>
    obtain ⟨R, hR, hRn⟩ := ih
    refine ⟨R + (∑ k ∈ Ioc a b, c k) * ((w (b + 1) : ℂ) - (w b : ℂ)), ?_, ?_⟩
    · rw [Finset.sum_Ioc_succ_top hab, Finset.sum_Ioc_succ_top hab, hR]
      ring
    · have h1 : ‖(∑ k ∈ Ioc a b, c k) * ((w (b + 1) : ℂ) - (w b : ℂ))‖ ≤ M * (w (b + 1) - w b) := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ b)))]
        exact mul_le_mul_of_nonneg_right (hM b) (sub_nonneg.mpr (hw (Nat.le_succ b)))
      calc _ ≤ ‖R‖ + ‖(∑ k ∈ Ioc a b, c k) * ((w (b + 1) : ℂ) - (w b : ℂ))‖ := norm_add_le _ _
        _ ≤ M * (w b - w a) + M * (w (b + 1) - w b) := add_le_add hRn h1
        _ = M * (w (b + 1) - w a) := by ring

/-- Abel summation bound: all sums of `c` over `Ioc a n` bounded by `M`, `w` nondecreasing and
nonnegative, gives `‖∑ c n w n‖ ≤ 2 M w b`. -/
theorem abel_bound (c : ℕ → ℂ) (w : ℕ → ℝ) (a b : ℕ) (M : ℝ) (hw : Monotone w)
    (hw0 : ∀ n, 0 ≤ w n) (hM : ∀ n, ‖∑ k ∈ Ioc a n, c k‖ ≤ M) :
    ‖∑ n ∈ Ioc a b, c n * (w n : ℂ)‖ ≤ 2 * M * w b := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a)
  by_cases hab : a ≤ b
  · obtain ⟨R, hR, hRn⟩ := abel_core c w a M hw hM b hab
    rw [hR]
    have h1 : ‖(∑ k ∈ Ioc a b, c k) * (w b : ℂ)‖ ≤ M * w b := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 b)]
      exact mul_le_mul_of_nonneg_right (hM b) (hw0 b)
    calc _ ≤ ‖(∑ k ∈ Ioc a b, c k) * (w b : ℂ)‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ M * w b + M * (w b - w a) := add_le_add h1 hRn
      _ ≤ 2 * M * w b := by nlinarith [mul_nonneg hM0 (hw0 a)]
  · have : Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this]
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM0) (hw0 b)

/-- PROVED: Wu 1993 page 121, "par sommation par parties": the exact statement of
`leaf_wu_hb_pv_interval` from `leaf_wu_pv_plain`, the log weighted sum by Abel summation with the
partial sums of chi, each at most 2 C sqrt f log f. Class EASY. -/
theorem wu_hb_pv_interval_of_plain : type_of% leaf_wu_hb_pv_interval := by
  obtain ⟨C, hC, hPV⟩ := leaf_wu_pv_plain
  refine ⟨3 * C, by positivity, ?_⟩
  intro f hf χ hχ a b
  have hflog : 0 ≤ Real.log f := Real.log_natCast_nonneg f
  have hM0 : 0 ≤ C * Real.sqrt f * Real.log f := by positivity
  refine ⟨?_, ?_⟩
  · have := hPV f hf χ hχ a b
    nlinarith
  · have hw : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
      intro m n hmn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using Real.log_natCast_nonneg n
      · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
    have key := abel_bound (fun n => χ (n : ZMod f)) (fun n : ℕ => Real.log (n : ℝ)) a b
      (C * Real.sqrt f * Real.log f) hw (fun n => Real.log_natCast_nonneg n)
      (fun n => hPV f hf χ hχ a n)
    have hb : Real.log (b : ℝ) ≤ Real.log ((b : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · exact Real.log_le_log (by exact_mod_cast hb) (by linarith)
    have hb0 : 0 ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)])
    calc _ ≤ _ := key
      _ ≤ 3 * C * Real.sqrt f * Real.log f * (1 + Real.log ((b : ℝ) + 1)) := by
        nlinarith [mul_nonneg hM0 hb0, mul_nonneg hM0 (sub_nonneg.mpr hb)]

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.wu_hb_pv_interval_of_plain
