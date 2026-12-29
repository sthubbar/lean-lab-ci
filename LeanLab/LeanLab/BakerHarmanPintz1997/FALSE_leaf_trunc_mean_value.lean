import LeanLab.BakerHarmanPintz1997.SPLIT_Decomp409b
import LeanLab.PNTSieve.MertensProduct

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.Decomp409b
open Finset Filter Topology Decomp1518 MeasureTheory intervalIntegral ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-! ### Helper copies for the FALSE witness of leaf_trunc_mean_value -/

private theorem sum_divisors_mul_coprime_x9k3q {m n : ℕ} (h : m.Coprime n) (f : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, f d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image]
  · exact Finset.sum_product ..
  · exact fun x hx y hy hxy => h.mul_injOn_divisors hx hy hxy

private theorem sum_divisors_prod_rpow_x9k3q (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) (σ : ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (d : ℝ) ^ (-σ) = ∏ p ∈ S, (1 + (p : ℝ) ^ (-σ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have haP : a.Prime := hP a (mem_insert_self a S)
      have hSP : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      have hcop : a.Coprime (∏ p ∈ S, p) := by
        refine Nat.Coprime.prod_right (fun p hp => ?_)
        exact (Nat.coprime_primes haP (hSP p hp)).mpr (fun h => ha (h ▸ hp))
      rw [Finset.prod_insert ha, sum_divisors_mul_coprime_x9k3q hcop]
      have hpt : ∀ x ∈ a.divisors, ∀ y ∈ (∏ p ∈ S, p).divisors,
          (((x * y : ℕ) : ℝ) ^ (-σ)) = (x : ℝ) ^ (-σ) * (y : ℝ) ^ (-σ) := by
        intro x hx y hy
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      have hsplit : ∑ x ∈ a.divisors, ∑ y ∈ (∏ p ∈ S, p).divisors,
            (((x * y : ℕ) : ℝ) ^ (-σ)) =
          (∑ x ∈ a.divisors, (x : ℝ) ^ (-σ)) *
            (∑ y ∈ (∏ p ∈ S, p).divisors, (y : ℝ) ^ (-σ)) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun x hx =>
          Finset.sum_congr rfl (fun y hy => hpt x hx y hy))
      rw [hsplit, ih hSP]
      rw [Nat.Prime.divisors haP, Finset.sum_insert (by simp [show (1 : ℕ) ≠ a from haP.ne_one.symm]),
        Finset.sum_singleton, Nat.cast_one, Real.one_rpow, Finset.prod_insert ha]

private theorem tail_le_rankin_x9k3q (z γ σ : ℝ) (hσ1 : σ ≤ 1) (hγ0 : 0 < γ) :
    ∑ d ∈ (siftingProduct z).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ)), (1 / (d : ℝ))
      ≤ γ ^ (σ - 1) * ∏ p ∈ primesBelow z, (1 + (p : ℝ) ^ (-σ)) := by
  have hpt : ∀ d ∈ (siftingProduct z).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ)),
      (1 / (d : ℝ)) ≤ γ ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
    intro d hd
    obtain ⟨hdmem, hge⟩ := Finset.mem_filter.mp hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hdmem
    have hexp : (d : ℝ) ^ (σ - 1) ≤ γ ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hγ0 hge (by linarith)
    calc (1 / (d : ℝ)) = (d : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ = (d : ℝ) ^ (-σ) * (d : ℝ) ^ (σ - 1) := by
          rw [← Real.rpow_add hd0, show -σ + (σ - 1) = (-1 : ℝ) by ring]
      _ ≤ (d : ℝ) ^ (-σ) * γ ^ (σ - 1) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hd0.le _)
      _ = γ ^ (σ - 1) * (d : ℝ) ^ (-σ) := by ring
  calc ∑ d ∈ (siftingProduct z).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ)), (1 / (d : ℝ))
      ≤ ∑ d ∈ (siftingProduct z).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ)),
          γ ^ (σ - 1) * (d : ℝ) ^ (-σ) := Finset.sum_le_sum hpt
    _ = γ ^ (σ - 1) * ∑ d ∈ (siftingProduct z).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ)), (d : ℝ) ^ (-σ) := by
        rw [Finset.mul_sum]
    _ ≤ γ ^ (σ - 1) * ∑ d ∈ (siftingProduct z).divisors, (d : ℝ) ^ (-σ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hγ0.le _)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro i _ _; positivity
    _ = γ ^ (σ - 1) * ∏ p ∈ primesBelow z, (1 + (p : ℝ) ^ (-σ)) := by
        rw [show siftingProduct z = ∏ p ∈ primesBelow z, p from rfl,
          sum_divisors_prod_rpow_x9k3q (primesBelow z) (fun p hp => (mem_primesBelow.mp hp).1) σ]

private theorem prod_one_add_le_exp_sum_x9k3q (t : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ t, 0 ≤ f p) :
    ∏ p ∈ t, (1 + f p) ≤ Real.exp (∑ p ∈ t, f p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : (0 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : ∀ p ∈ s, (0 : ℝ) ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
      have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
      have h2 : ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := ih hs0
      have h4 : (0 : ℝ) ≤ ∏ p ∈ s, (1 + f p) :=
        Finset.prod_nonneg (fun p hp => by linarith [hs0 p hp])
      calc (1 + f a) * ∏ p ∈ s, (1 + f p) ≤ Real.exp (f a) * Real.exp (∑ p ∈ s, f p) :=
            mul_le_mul h1 h2 h4 (Real.exp_pos _).le
        _ = Real.exp (f a + ∑ p ∈ s, f p) := (Real.exp_add _ _).symm

private theorem prod_prime_rpow_le_x9k3q (w : ℝ) (hw : 64 ≤ w) :
    ∏ p ∈ primesBelow w, (1 + (p : ℝ) ^ (-(1 - 1 / Real.log w : ℝ))) ≤
      Real.exp (Real.exp 1 * (Real.log (Real.log w) + 12)) := by
  set W : ℝ := Real.log w with hWdef
  have hwpos : (0 : ℝ) < w := by linarith
  have hWpos : (0 : ℝ) < W := Real.log_pos (by linarith)
  have hWge : (1 : ℝ) ≤ W := by
    have h64 : Real.log 64 ≤ W := by
      rw [hWdef]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hlog64 : (4 : ℝ) ≤ Real.log 64 := by
      have h2eq : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [h2eq, Real.log_pow]
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      push_cast
      linarith
    linarith
  have hsigma : -(1 - 1 / W : ℝ) = (-1 : ℝ) + 1 / W := by ring
  have hterm : ∀ p ∈ primesBelow w,
      (p : ℝ) ^ (-(1 - 1 / W : ℝ)) ≤ Real.exp 1 * (1 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpp, hpw⟩ := mem_primesBelow.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (0 : ℝ) ≤ (p : ℝ) ^ (1 / W) := Real.rpow_nonneg hp0.le _
    have hle : (p : ℝ) ^ (1 / W) ≤ w ^ (1 / W) :=
      Real.rpow_le_rpow hp0.le (le_of_lt hpw) (by positivity)
    have hwe : w ^ (1 / W) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hwpos]
      congr 1
      rw [← hWdef]
      field_simp [ne_of_gt hWpos]
    have hpw1 : (p : ℝ) ^ (1 / W) ≤ Real.exp 1 := by rw [← hwe]; exact hle
    calc (p : ℝ) ^ (-(1 - 1 / W : ℝ)) = (p : ℝ) ^ ((-1 : ℝ) + 1 / W) := by rw [← hsigma]
      _ = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (1 / W) := Real.rpow_add hp0 _ _
      _ = (1 / (p : ℝ)) * (p : ℝ) ^ (1 / W) := by
          rw [Real.rpow_neg_one]
          simp only [one_div]
      _ ≤ (1 / (p : ℝ)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hpw1 (by positivity)
      _ = Real.exp 1 * (1 / (p : ℝ)) := by ring
  have hsum : ∑ p ∈ primesBelow w, (p : ℝ) ^ (-(1 - 1 / W : ℝ)) ≤
      Real.exp 1 * (Real.log (Real.log w) + 12) := by
    calc ∑ p ∈ primesBelow w, (p : ℝ) ^ (-(1 - 1 / W : ℝ))
        ≤ ∑ p ∈ primesBelow w, Real.exp 1 * (1 / (p : ℝ)) := Finset.sum_le_sum hterm
      _ = Real.exp 1 * ∑ p ∈ primesBelow w, (1 / (p : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ Real.exp 1 * (Real.log (Real.log w) + 12) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          set N : ℕ := Nat.floor w with hNdef
          have hN2 : 2 ≤ N := by
            have h2w : (2 : ℝ) ≤ w := by linarith
            exact Nat.le_floor h2w
          have hsub : primesBelow w ⊆ (Icc 1 N).filter Nat.Prime := by
            intro p hp
            obtain ⟨hpp, hpw⟩ := mem_primesBelow.mp hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, ?_⟩, hpp⟩
            exact Nat.le_floor (le_of_lt hpw)
          have h1 : ∑ p ∈ primesBelow w, (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          have h2 := LeanLab.PNTSieve.Mertens.sum_inv_primes_le N hN2
          have hNposNat : 0 < N := by omega
          have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
          have hlogN_le : Real.log N ≤ Real.log w :=
            Real.log_le_log hNposR (Nat.floor_le hwpos.le)
          have hlogNpos : (0 : ℝ) < Real.log N := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
            exact Real.log_pos (by linarith)
          have hll : Real.log (Real.log N) ≤ Real.log (Real.log w) :=
            Real.log_le_log hlogNpos hlogN_le
          calc ∑ p ∈ primesBelow w, (1 : ℝ) / p
              ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p := h1
            _ ≤ Real.log (Real.log N) + 12 := h2
            _ ≤ Real.log (Real.log w) + 12 := by linarith
  calc ∏ p ∈ primesBelow w, (1 + (p : ℝ) ^ (-(1 - 1 / W : ℝ)))
      ≤ Real.exp (∑ p ∈ primesBelow w, (p : ℝ) ^ (-(1 - 1 / W : ℝ))) :=
        prod_one_add_le_exp_sum_x9k3q _ _ (fun p _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ Real.exp (Real.exp 1 * (Real.log (Real.log w) + 12)) := Real.exp_le_exp.mpr hsum


private theorem sum_integral_error_x9k3q (f f' : ℝ → ℂ) (a b : ℕ) (hab : a ≤ b) {D : ℝ}
    (hD : 0 ≤ D)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' x) x)
    (hd : ∀ x ∈ Set.Icc (a : ℝ) b, ‖f' x‖ ≤ D) :
    ‖(∑ n ∈ Ico a b, f n) - ∫ x in (a : ℝ)..b, f x‖ ≤ (b - a : ℕ) * D := by
  have hc : ContinuousOn f (Set.Icc (a : ℝ) b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint : ∀ n ∈ Ico a b, IntervalIntegrable f volume (n : ℝ) (n + 1) := by
    intro n hn
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [Set.uIcc_of_le (by norm_num : (n : ℝ) ≤ n + 1)]
    intro x hx
    have hn' := mem_Ico.mp hn
    have hna : (a : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast hn'.2
    exact ⟨hna.trans hx.1, hx.2.trans hnb⟩
  have he : ∀ n ∈ Ico a b,
      ‖f n - ∫ x in (n : ℝ)..(n + 1), f x‖ ≤ D := by
    intro n hn
    have hn' := mem_Ico.mp hn
    have hna : (a : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast hn'.2
    have hsub : Set.Icc (n : ℝ) (n + 1) ⊆ Set.Icc (a : ℝ) b :=
      fun x hx => ⟨hna.trans hx.1, hx.2.trans hnb⟩
    have hpoint : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), ‖f n - f x‖ ≤ D := by
      intro x hx
      have hb := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun y hy => (hf y (hsub hy)).hasDerivWithinAt)
        (fun y hy => hd y (hsub ⟨hy.1, hy.2.le⟩)) x hx
      rw [norm_sub_rev] at hb
      exact hb.trans (by nlinarith [hx.2])
    have hid : f n - ∫ x in (n : ℝ)..(n + 1), f x =
        ∫ x in (n : ℝ)..(n + 1), (f n - f x) := by
      rw [integral_sub intervalIntegrable_const (hint n hn), intervalIntegral.integral_const]
      simp
    rw [hid]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := n + 1) (fun x hx => hpoint x (by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact ⟨hx.1.le, hx.2⟩))
    simpa using hh
  have hi := sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) hab
    (fun n hn => by simpa only [Nat.cast_add, Nat.cast_one] using hint n (Finset.mem_Ico.mpr hn))
  rw [← hi, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ico a b, ‖f n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ico a b, D := by
      apply sum_le_sum
      intro n hn
      simpa only [Nat.cast_add, Nat.cast_one] using he n hn
    _ = _ := by simp

private theorem principal_hasDerivAt_x9k3q (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-(half t)))
      ((-(half t)) * (x : ℂ) ^ (-(half t) - 1)) x := by
  apply hasDerivAt_ofReal_cpow_const hx.ne'
  intro h
  have hh := congrArg Complex.re h
  norm_num [half] at hh

private theorem principal_derivative_norm_x9k3q (t : ℝ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    ‖(-(half t)) * (x : ℂ) ^ (-(half t) - 1)‖ ≤ (|t| + 1) * a ^ (-3 / 2 : ℝ) := by
  have hx := ha.trans_le hax
  have hh : ‖half t‖ ≤ |t| + 1 := by
    unfold half
    calc
      _ ≤ ‖(1 : ℂ) / 2‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by simp [Real.norm_eq_abs]; linarith
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t) - 1).re = (-3 / 2 : ℝ) := by simp [half]; norm_num
  rw [hre]
  have h1 : x ^ (-3 / 2 : ℝ) ≤ a ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos ha hax (by norm_num)
  calc ‖half t‖ * x ^ (-3 / 2 : ℝ) ≤ (|t| + 1) * x ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (by positivity) _)
    _ ≤ (|t| + 1) * a ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem integral_half_x9k3q (a b : ℝ) (t : ℝ) :
    (∫ x in a..b, (x : ℂ) ^ (-(half t))) =
      (((b : ℂ) ^ (1 - half t) - (a : ℂ) ^ (1 - half t)) / (1 - half t)) := by
  have hr : -1 < (-(half t)).re := by norm_num [half]
  have h := integral_cpow (a := a) (b := b) (r := -(half t)) (Or.inl hr)
  have h1 : -(half t) + 1 = 1 - half t := by ring
  rw [h1] at h
  exact h

private theorem norm_one_sub_half_le_x9k3q {t : ℝ} (ht : 1 ≤ t) :
    ‖(1 : ℂ) - half t‖ ≤ 2 * t := by
  have heq : (1 : ℂ) - half t = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    unfold half; push_cast; ring
  rw [heq]
  calc
    _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖((-t : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 1 / 2 + t := by
      have ht0 : (0 : ℝ) < t := by linarith
      rw [norm_mul]
      simp [Real.norm_eq_abs, abs_of_pos ht0, abs_neg]
    _ ≤ 2 * t := by linarith

private theorem norm_num_main_ge_x9k3q (J : ℕ) (hJ : 0 < J) (t : ℝ) :
    Real.sqrt (J : ℝ) ≤
      ‖(((8 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t) - (((2 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t)‖ := by
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hre : (1 - half t).re = (1 / 2 : ℝ) := by simp [half]; norm_num
  have hn1 : ‖(((8 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t)‖ = Real.sqrt (8 * (J : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre, ← Real.sqrt_eq_rpow]
    norm_num
  have hn2 : ‖(((2 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t)‖ = Real.sqrt (2 * (J : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre, ← Real.sqrt_eq_rpow]
    norm_num
  have htri := norm_sub_norm_le
    ((((8 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t))
    ((((2 * J : ℕ) : ℝ) : ℂ) ^ (1 - half t))
  rw [hn1, hn2] at htri
  have h8 : Real.sqrt (8 * (J : ℝ)) = 2 * Real.sqrt (2 * (J : ℝ)) := by
    have he : (8 * (J : ℝ)) = (2 : ℝ) ^ 2 * (2 * (J : ℝ)) := by ring
    rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2)]
    norm_num
  rw [h8] at htri
  have hle : Real.sqrt (J : ℝ) ≤ Real.sqrt (2 * (J : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith


private theorem chi_one_mod_one_x9k3q (n : ℕ) :
    (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

private theorem cpow_nat_mul_x9k3q (d l : ℕ) (z : ℂ) :
    (((d * l : ℕ) : ℂ)) ^ (-z) = (d : ℂ) ^ (-z) * (l : ℂ) ^ (-z) := by
  have h := Complex.mul_cpow_ofReal_nonneg (a := (d : ℝ)) (b := (l : ℝ))
    (by positivity) (by positivity) (-z)
  simpa [Nat.cast_mul] using h

private theorem sum_dvd_Ioc_eq_x9k3q {A B d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ k ∈ (Finset.Ioc A B).filter (fun k => d ∣ k), f k =
      ∑ l ∈ Finset.Ioc (A / d) (B / d), f (d * l) := by
  symm
  refine Finset.sum_bij (fun l _ => d * l) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hl
    have hAd : A < d * l := by
      have h := (Nat.div_lt_iff_lt_mul hd).mp hlt
      simpa [Nat.mul_comm] using h
    have hB : d * l ≤ B := by
      have h := (Nat.le_div_iff_mul_le hd).mp hle
      simpa [Nat.mul_comm] using h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hAd, hB⟩, ⟨l, rfl⟩⟩
  · intro l1 hl1 l2 hl2 heq
    exact Nat.mul_left_cancel hd heq
  · intro k hk
    obtain ⟨hkIoc, hdk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hAk, hkB⟩ := Finset.mem_Ioc.mp hkIoc
    refine ⟨k / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd]
      have hk' : A < d * (k / d) := by rw [Nat.mul_div_cancel' hdk]; exact hAk
      simpa [Nat.mul_comm] using hk'
    · rw [Nat.le_div_iff_mul_le hd]
      have hk' : d * (k / d) ≤ B := by rw [Nat.mul_div_cancel' hdk]; exact hkB
      simpa [Nat.mul_comm] using hk'
    · exact Nat.mul_div_cancel' hdk
  · intro l hl
    rfl

private theorem sum_psiTrunc_eval_x9k3q (J : ℕ) (hJ : 1 ≤ J) (w γ : ℝ) (t : ℝ) :
    (∑ k ∈ Finset.Ioc (2 * J) (8 * J), psiTrunc k w γ * (k : ℂ) ^ (-(half t)))
      = ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ),
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
            ∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)) := by
  set D : Finset ℕ := (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ) with hDdef
  have hpsi : ∀ k ∈ Finset.Ioc (2 * J) (8 * J),
      psiTrunc k w γ = ∑ d ∈ D, if d ∣ k then (moebius d : ℂ) else 0 := by
    intro k hk
    unfold psiTrunc
    have hD : (siftingProduct w).divisors.filter (fun d : ℕ => d ∣ k ∧ (d : ℝ) < γ) =
        D.filter (fun d : ℕ => d ∣ k) := by
      ext d
      simp only [D, Finset.mem_filter, and_assoc, and_comm, and_left_comm]
    rw [hD, Finset.sum_filter]
  calc
    ∑ k ∈ Finset.Ioc (2 * J) (8 * J), psiTrunc k w γ * (k : ℂ) ^ (-(half t))
        = ∑ k ∈ Finset.Ioc (2 * J) (8 * J),
            (∑ d ∈ D, if d ∣ k then (moebius d : ℂ) else 0) * (k : ℂ) ^ (-(half t)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hpsi k hk]
    _ = ∑ k ∈ Finset.Ioc (2 * J) (8 * J), ∑ d ∈ D,
          if d ∣ k then (moebius d : ℂ) * (k : ℂ) ^ (-(half t)) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro d hd
          split_ifs <;> ring
    _ = ∑ d ∈ D, ∑ k ∈ Finset.Ioc (2 * J) (8 * J),
          if d ∣ k then (moebius d : ℂ) * (k : ℂ) ^ (-(half t)) else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ D, ∑ k ∈ (Finset.Ioc (2 * J) (8 * J)).filter (fun k => d ∣ k),
          (moebius d : ℂ) * (k : ℂ) ^ (-(half t)) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.sum_filter]
    _ = ∑ d ∈ D, ∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d),
          (moebius d : ℂ) * (((d * l : ℕ)) : ℂ) ^ (-(half t)) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdmem : d ∈ (siftingProduct w).divisors := (Finset.mem_filter.mp hd).1
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
          exact sum_dvd_Ioc_eq_x9k3q hdpos
            (fun k => (moebius d : ℂ) * (k : ℂ) ^ (-(half t)))
    _ = ∑ d ∈ D, (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
            ∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          rw [cpow_nat_mul_x9k3q d l (half t)]
          ring

private theorem conv2T_delta_x9k3q (w γ : ℝ) (k : ℕ) :
    conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
      (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2) w γ k =
      psiTrunc k w γ := by
  unfold conv2T
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hfl2 : ⌊2 * (1 / 2 : ℝ)⌋₊ = 1 := by norm_num [Nat.floor_one]
  rw [hfl, hfl2]
  have hI : Finset.Ioc 0 1 = ({1} : Finset ℕ) := by decide
  rw [hI]
  simp

private theorem eval_delta_eq_x9k3q (J : ℕ) (hJ : 1 ≤ J) (w γ : ℝ) (t : ℝ) :
    (⟨fun k => if k = 0 then (0 : ℂ) else
        conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
          (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2) w γ k,
      Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
        (1 : DirichletCharacter ℂ 1) (half t)
      = ∑ k ∈ Finset.Ioc (2 * J) (8 * J), psiTrunc k w γ * (k : ℂ) ^ (-(half t)) := by
  have hA : ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ = 2 * J := by
    have he : ((4 * J : ℕ) : ℝ) / 2 = ((2 * J : ℕ) : ℝ) := by push_cast; ring
    rw [he, Nat.floor_natCast]
  have hB : ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊ = 8 * J := by
    have he : 2 * ((4 * J : ℕ) : ℝ) = ((8 * J : ℕ) : ℝ) := by push_cast; ring
    rw [he, Nat.floor_natCast]
  rw [hA, hB]
  unfold DP.eval
  dsimp only
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hkA, hkB⟩ := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hcoef : (if k = 0 then (0 : ℂ) else
        conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
          (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2) w γ k) =
        psiTrunc k w γ := by
    rw [if_neg hk0, conv2T_delta_x9k3q]
  rw [hcoef, chi_one_mod_one_x9k3q]
  ring


private theorem Ioc_eq_Ico_succ_x9k3q (x y : ℕ) :
    Finset.Ioc x y = Finset.Ico (x + 1) (y + 1) := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega

private theorem norm_cpow_neg_half_x9k3q (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (-(half t))‖ = (Real.sqrt x)⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t)).re = -(1 / 2 : ℝ) := by simp [half]
  rw [hre, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private theorem inner_bound_x9k3q (J d : ℕ) (hJ : 0 < J) (hd : 0 < d) (hdJ : d ≤ J)
    (t : ℝ) (ht : 1 ≤ t) :
    ‖(∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
      - ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
          - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t)‖
      ≤ 6 * (t + 1) * (Real.sqrt (d : ℝ) / Real.sqrt (J : ℝ)) := by
  set A : ℕ := 2 * J
  set B : ℕ := 8 * J
  set a : ℕ := A / d + 1
  set b : ℕ := B / d + 1
  set u0 : ℝ := ((A : ℕ) : ℝ) / (d : ℝ)
  set u1 : ℝ := ((B : ℕ) : ℝ) / (d : ℝ)
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hApos : (0 : ℕ) < A := by omega
  have hu0pos : (0 : ℝ) < u0 := by dsimp [u0]; positivity
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hquot : A / d ≤ B / d := Nat.div_le_div_right hAB
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hfloorA : Nat.floor u0 = A / d := by
    dsimp [u0]
    exact Nat.floor_div_eq_div (K := ℝ) A d
  have hfloorB : Nat.floor u1 = B / d := by
    dsimp [u1]
    exact Nat.floor_div_eq_div (K := ℝ) B d
  have hA_le_u0 : ((A / d : ℕ) : ℝ) ≤ u0 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ u0 by positivity)
    rwa [hfloorA] at h
  have hu0_lt_a : u0 < (a : ℝ) := by
    have h := Nat.lt_floor_add_one u0
    rw [hfloorA] at h
    simpa [a, Nat.cast_add, Nat.cast_one] using h
  have hB_le_u1 : ((B / d : ℕ) : ℝ) ≤ u1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ u1 by positivity)
    rwa [hfloorB] at h
  have hu1_lt_b : u1 < (b : ℝ) := by
    have h := Nat.lt_floor_add_one u1
    rw [hfloorB] at h
    simpa [b, Nat.cast_add, Nat.cast_one] using h
  have hb_le_u1 : (b : ℝ) ≤ u1 + 1 := by
    have hA1 : (Nat.floor u1 : ℝ) + 1 = (b : ℝ) := by
      rw [hfloorB]; simp [b, Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (show (0 : ℝ) ≤ u1 by positivity)
    have h' : (b : ℝ) = ((B / d : ℕ) : ℝ) + 1 := by simp [b, Nat.cast_add, Nat.cast_one]
    rw [h']
    linarith
  have ha_le_u0 : (a : ℝ) ≤ u0 + 1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ u0 by positivity)
    have h' : (a : ℝ) = ((A / d : ℕ) : ℝ) + 1 := by simp [a, Nat.cast_add, Nat.cast_one]
    rw [h']
    have hle : ((A / d : ℕ) : ℝ) ≤ u0 := hA_le_u0
    linarith
  have hu0_ge_two : (2 : ℝ) ≤ u0 := by
    dsimp [u0, A]
    have hcast : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
    rw [hcast]
    rw [le_div_iff₀ hdpos]
    have hdJ' : (d : ℝ) ≤ (J : ℝ) := by exact_mod_cast hdJ
    nlinarith
  have hu1_ge : u1 = 4 * u0 := by
    dsimp [u1, u0, B, A]
    have hcastB : ((8 * J : ℕ) : ℝ) = 8 * (J : ℝ) := by push_cast; ring
    have hcastA : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
    rw [hcastB, hcastA]
    field_simp [hdpos.ne']
    ring
  have ha_le_u1 : (a : ℝ) ≤ u1 := by
    have h : (a : ℝ) ≤ u0 + 1 := ha_le_u0
    have h2 : u0 + 1 ≤ u1 := by rw [hu1_ge]; linarith
    linarith
  -- derivative and integral bound for the inner sum
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ (-(half t)) with hfdef
  set f' : ℝ → ℂ := fun x => (-(half t)) * (x : ℂ) ^ (-(half t) - 1) with hf'def
  have hInt : ∀ {p q : ℝ}, 0 < p → p ≤ q → IntervalIntegrable f volume p q := by
    intro p q hp hpq
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mono (s := Set.Icc p q)
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hp hx.1
      exact (principal_hasDerivAt_x9k3q t hxpos).continuousAt.continuousWithinAt
    · intro x hx
      rw [Set.uIcc_of_le hpq] at hx
      exact hx
  have hder : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_trans hu0pos hu0_lt_a) hx.1
    exact principal_hasDerivAt_x9k3q t hxpos
  have hd_bound : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      ‖f' x‖ ≤ (t + 1) * u0 ^ (-3 / 2 : ℝ) := by
    intro x hx
    have hxle : u0 ≤ x := le_trans (le_of_lt hu0_lt_a) hx.1
    have h1 := principal_derivative_norm_x9k3q (t := t) hu0pos hxle
    have habs : |t| = t := abs_of_pos (by linarith)
    rw [habs] at h1
    exact h1
  have herr0 := sum_integral_error_x9k3q f f' a b hab
    (mul_nonneg (by positivity) (Real.rpow_nonneg hu0pos.le _)) hder hd_bound
  have hIocSum : (∑ l ∈ Finset.Ioc (A / d) (B / d), (l : ℂ) ^ (-(half t)))
      = ∑ l ∈ Finset.Ico a b, f l := by
    rw [Ioc_eq_Ico_succ_x9k3q]
    rfl
  -- count the number of terms
  have hsubeq : b - a = B / d - A / d := by
    dsimp [a, b]
    omega
  have hcount_le : ((b - a : ℕ) : ℝ) ≤ ((6 * (J : ℝ)) / (d : ℝ) + 1) := by
    have hcast : ((b - a : ℕ) : ℝ) = ((B / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) := by
      rw [hsubeq]
      exact Nat.cast_sub hquot
    rw [hcast]
    have hlowA : u0 - 1 < ((A / d : ℕ) : ℝ) := by
      have h := Nat.sub_one_lt_floor (a := u0)
      rw [hfloorA] at h
      exact h
    have hdiff : u1 - u0 = 6 * (J : ℝ) / (d : ℝ) := by
      dsimp [u1, u0, B, A]
      have hcastB : ((8 * J : ℕ) : ℝ) = 8 * (J : ℝ) := by push_cast; ring
      have hcastA : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
      rw [hcastB, hcastA]
      field_simp [hdpos.ne']
      ring
    have := hB_le_u1
    have := hA_le_u0
    linarith
  -- bound the size of u0^(-3/2) in terms of sqrt(d)/sqrt(J)
  set sJ : ℝ := Real.sqrt (d : ℝ) / Real.sqrt (J : ℝ) with hsJdef
  have hsJ_nonneg : 0 ≤ sJ := by dsimp [sJ]; positivity
  have hu0_inv : u0 ^ (-1 : ℝ) = (d : ℝ) / (2 * (J : ℝ)) := by
    dsimp [u0, A]
    have hcastA : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
    rw [hcastA, Real.rpow_neg_one]
    field_simp [hdpos.ne', hJpos.ne']
  have hu0_neg_half : u0 ^ (-(1 / 2 : ℝ)) = (Real.sqrt u0)⁻¹ := by
    rw [Real.rpow_neg hu0pos.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  have hu0_neg_half_le : u0 ^ (-(1 / 2 : ℝ)) ≤ sJ := by
    rw [hu0_neg_half, ← Real.sqrt_inv]
    calc Real.sqrt u0⁻¹ ≤ Real.sqrt ((d : ℝ) / (J : ℝ)) := by
          apply Real.sqrt_le_sqrt
          rw [← Real.rpow_neg_one, hu0_inv]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hdpos, hJpos]
      _ = sJ := by
          rw [hsJdef, Real.sqrt_div (le_of_lt hdpos)]
  have hu0_pow : u0 ^ (-3 / 2 : ℝ) = u0 ^ (-1 : ℝ) * u0 ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_add hu0pos (-1 : ℝ) (-(1 / 2 : ℝ))
    have he : (-1 : ℝ) + (-(1 / 2 : ℝ)) = -3 / 2 := by ring
    rw [he] at h
    exact h
  have hterm1 : ((b - a : ℕ) : ℝ) * ((t + 1) * u0 ^ (-3 / 2 : ℝ))
      ≤ 4 * (t + 1) * sJ := by
    have hdJ' : (d : ℝ) ≤ (J : ℝ) := by exact_mod_cast hdJ
    have htpos : 0 ≤ t + 1 := by linarith
    have hpow_le : u0 ^ (-3 / 2 : ℝ) ≤ ((d : ℝ) / (2 * (J : ℝ))) * sJ := by
      rw [hu0_pow, hu0_inv]
      exact mul_le_mul_of_nonneg_left hu0_neg_half_le (by positivity)
    have hcount_nonneg : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by positivity
    calc ((b - a : ℕ) : ℝ) * ((t + 1) * u0 ^ (-3 / 2 : ℝ))
        = (t + 1) * (((b - a : ℕ) : ℝ) * u0 ^ (-3 / 2 : ℝ)) := by ring
      _ ≤ (t + 1) * (((6 * (J : ℝ)) / (d : ℝ) + 1) *
            (((d : ℝ) / (2 * (J : ℝ))) * sJ)) := by
          apply mul_le_mul_of_nonneg_left _ htpos
          exact mul_le_mul hcount_le hpow_le (by positivity) (by positivity)
      _ = (t + 1) * ((3 + (d : ℝ) / (2 * (J : ℝ))) * sJ) := by
          congr 1
          field_simp [hdpos.ne', hJpos.ne']
          ring
      _ ≤ (t + 1) * (4 * sJ) := by
          apply mul_le_mul_of_nonneg_left _ htpos
          apply mul_le_mul_of_nonneg_right _ hsJ_nonneg
          have hdJ2 : (d : ℝ) / (2 * (J : ℝ)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
      _ = 4 * (t + 1) * sJ := by ring
  -- integral mismatch
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hInt1 : IntervalIntegrable f volume (a : ℝ) (b : ℝ) := hInt (by
      have : (1 : ℝ) ≤ (a : ℝ) := by
        have ha1 : 1 ≤ a := by dsimp [a]; omega
        exact_mod_cast ha1
      linarith) habR
  have hIntent := integral_half_x9k3q (u0) (u1) t
  have hInt_ua : IntervalIntegrable f volume u0 (a : ℝ) := hInt hu0pos (le_of_lt hu0_lt_a)
  have hInt_au1 : IntervalIntegrable f volume (a : ℝ) u1 := hInt (lt_trans hu0pos hu0_lt_a) ha_le_u1
  have hInt_u1b : IntervalIntegrable f volume u1 (b : ℝ) := hInt (by linarith) (le_of_lt hu1_lt_b)
  have hInt_ab : IntervalIntegrable f volume (a : ℝ) (b : ℝ) := hInt (lt_trans hu0pos hu0_lt_a) habR
  have hadd1 : (∫ x in (a : ℝ)..(b : ℝ), f x) =
      (∫ x in (a : ℝ)..u1, f x) + ∫ x in u1..(b : ℝ), f x := by
    exact (intervalIntegral.integral_add_adjacent_intervals hInt_au1 hInt_u1b).symm
  have hadd2 : (∫ x in u0..u1, f x) =
      (∫ x in u0..(a : ℝ), f x) + ∫ x in (a : ℝ)..u1, f x := by
    exact (intervalIntegral.integral_add_adjacent_intervals hInt_ua hInt_au1).symm
  have hdiff_int : (∫ x in (a : ℝ)..(b : ℝ), f x) - (∫ x in u0..u1, f x) =
      (∫ x in u1..(b : ℝ), f x) - (∫ x in u0..(a : ℝ), f x) := by
    rw [hadd1, hadd2]; ring
  -- bounds on the two mismatch pieces
  have h_left : ‖∫ x in u0..(a : ℝ), f x‖ ≤ sJ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u0) (b := (a : ℝ))
      (f := f) (C := sJ) ?_
    · have hlen : |(a : ℝ) - u0| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hle : sJ * |(a : ℝ) - u0| ≤ sJ * 1 := mul_le_mul_of_nonneg_left hlen hsJ_nonneg
      simpa using h.trans hle
    · intro x hx
      rw [Set.uIoc_of_le (le_of_lt hu0_lt_a)] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hu0pos (le_of_lt hx.1)
      rw [norm_cpow_neg_half_x9k3q t hxpos]
      have hxge : u0 ≤ x := le_of_lt hx.1
      have hsqrt_ge : Real.sqrt u0 ≤ Real.sqrt x := Real.sqrt_le_sqrt hxge
      have hpos1 : 0 < Real.sqrt u0 := Real.sqrt_pos.mpr hu0pos
      have hpos2 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hinvle : (Real.sqrt x)⁻¹ ≤ (Real.sqrt u0)⁻¹ :=
        inv_anti₀ hpos1 hsqrt_ge
      have hle_s : (Real.sqrt u0)⁻¹ ≤ sJ := by
        have h := hu0_neg_half_le
        rw [hu0_neg_half] at h
        exact h
      exact le_trans hinvle hle_s
  have h_right : ‖∫ x in u1..(b : ℝ), f x‖ ≤ sJ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u1) (b := (b : ℝ))
      (f := f) (C := sJ) ?_
    · have hlen : |(b : ℝ) - u1| ≤ 1 := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hle : sJ * |(b : ℝ) - u1| ≤ sJ * 1 := mul_le_mul_of_nonneg_left hlen hsJ_nonneg
      simpa using h.trans hle
    · intro x hx
      rw [Set.uIoc_of_le (le_of_lt hu1_lt_b)] at hx
      have hxpos : 0 < x := lt_of_lt_of_le (by linarith : 0 < u1) (le_of_lt hx.1)
      rw [norm_cpow_neg_half_x9k3q t hxpos]
      have hxge : u0 ≤ x := by
        have h1 : u0 ≤ u1 := by rw [hu1_ge]; linarith
        exact le_trans h1 (le_of_lt hx.1)
      have hsqrt_ge : Real.sqrt u0 ≤ Real.sqrt x := Real.sqrt_le_sqrt hxge
      have hpos1 : 0 < Real.sqrt u0 := Real.sqrt_pos.mpr hu0pos
      have hpos2 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hinvle : (Real.sqrt x)⁻¹ ≤ (Real.sqrt u0)⁻¹ :=
        inv_anti₀ hpos1 hsqrt_ge
      have hle_s : (Real.sqrt u0)⁻¹ ≤ sJ := by
        have h := hu0_neg_half_le
        rw [hu0_neg_half] at h
        exact h
      exact le_trans hinvle hle_s
  -- combine
  have hu1pos : 0 < u1 := by rw [hu1_ge]; linarith
  have hmain : (∫ x in u0..u1, f x) =
      (((u1 : ℂ) ^ (1 - half t) - (u0 : ℂ) ^ (1 - half t)) / (1 - half t)) := by
    simpa [f] using hIntent
  have hsum_eq : (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
      = ∑ l ∈ Finset.Ico a b, (l : ℂ) ^ (-(half t)) := by
    rw [show (2 * J) = A from rfl, show (8 * J) = B from rfl, Ioc_eq_Ico_succ_x9k3q]
  have hsplit :
      ‖(∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
        - ((((u1 : ℂ) ^ (1 - half t) - (u0 : ℂ) ^ (1 - half t))) / (1 - half t))‖
      ≤ 4 * (t + 1) * sJ + 2 * sJ := by
    rw [hsum_eq]
    have hsum_f : (∑ l ∈ Finset.Ico a b, (l : ℂ) ^ (-(half t))) =
        ∑ l ∈ Finset.Ico a b, f l := by
      apply Finset.sum_congr rfl
      intro l hl
      dsimp [f]
    have heq : (∑ l ∈ Finset.Ico a b, (l : ℂ) ^ (-(half t))) -
          ((((u1 : ℂ) ^ (1 - half t) - (u0 : ℂ) ^ (1 - half t))) / (1 - half t)) =
        ((∑ l ∈ Finset.Ico a b, f l) - ∫ x in (a : ℝ)..(b : ℝ), f x) +
          ((∫ x in (a : ℝ)..(b : ℝ), f x) - ∫ x in u0..u1, f x) := by
      rw [hsum_f, hmain]
      ring
    rw [heq]
    have h1 : ‖(∑ l ∈ Finset.Ico a b, f l) - ∫ x in (a : ℝ)..(b : ℝ), f x‖ ≤ 4 * (t + 1) * sJ := by
      have h := herr0
      have hbound : ((b - a : ℕ) : ℝ) * ((t + 1) * u0 ^ (-3 / 2 : ℝ)) ≤ 4 * (t + 1) * sJ := hterm1
      exact h.trans hbound
    have h2 : ‖(∫ x in (a : ℝ)..(b : ℝ), f x) - ∫ x in u0..u1, f x‖ ≤ 2 * sJ := by
      rw [hdiff_int]
      calc ‖(∫ x in u1..(b : ℝ), f x) - (∫ x in u0..(a : ℝ), f x)‖
          ≤ ‖∫ x in u1..(b : ℝ), f x‖ + ‖∫ x in u0..(a : ℝ), f x‖ := norm_sub_le _ _
        _ ≤ sJ + sJ := add_le_add h_right h_left
        _ = 2 * sJ := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hfinal : 4 * (t + 1) * sJ + 2 * sJ ≤ 6 * (t + 1) * sJ := by
    have htwo : 2 * sJ ≤ 2 * (t + 1) * sJ := by
      have h1 : 1 ≤ t + 1 := by linarith
      have h := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * sJ by positivity)
      calc 2 * sJ = 2 * sJ * 1 := by ring
        _ ≤ 2 * sJ * (t + 1) := h
        _ = 2 * (t + 1) * sJ := by ring
    calc 4 * (t + 1) * sJ + 2 * sJ
        ≤ 4 * (t + 1) * sJ + 2 * (t + 1) * sJ := add_le_add le_rfl htwo
      _ = 6 * (t + 1) * sJ := by ring
  have hu1eq : u1 = (8 : ℝ) * (J : ℝ) / (d : ℝ) := by
    dsimp [u1, B]
    have hcastB : ((8 * J : ℕ) : ℝ) = 8 * (J : ℝ) := by push_cast; ring
    rw [hcastB]
  have hu0eq : u0 = (2 : ℝ) * (J : ℝ) / (d : ℝ) := by
    dsimp [u0, A]
    have hcastA : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by push_cast; ring
    rw [hcastA]
  have hu1eq' : (8 : ℝ) * (J : ℝ) / (d : ℝ) = u1 := hu1eq.symm
  have hu0eq' : (2 : ℝ) * (J : ℝ) / (d : ℝ) = u0 := hu0eq.symm
  simpa [hu1eq', hu0eq'] using hsplit.trans hfinal


private theorem cpow_mul_div_cancel_x9k3q (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    (Complex.ofReal (d : ℝ)) ^ (-z) * (Complex.ofReal (a / d)) ^ (1 - z)
      = (Complex.ofReal a) ^ (1 - z) * (Complex.ofReal (d : ℝ))⁻¹ := by
  have hdC : Complex.ofReal (d : ℝ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hadC : Complex.ofReal (a / d) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos ha hd).ne'
  have haC : Complex.ofReal a ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hdC, Complex.cpow_def_of_ne_zero hadC,
      Complex.cpow_def_of_ne_zero haC]
  have hlog : Complex.log (Complex.ofReal (a / d)) =
      Complex.log (Complex.ofReal a) - Complex.log (Complex.ofReal (d : ℝ)) := by
    rw [← Complex.ofReal_log (div_pos ha hd).le, ← Complex.ofReal_log ha.le,
        ← Complex.ofReal_log hd.le, ← Complex.ofReal_sub, Real.log_div ha.ne' hd.ne']
  have hdinv : (Complex.ofReal (d : ℝ))⁻¹ = Complex.exp (-Complex.log (Complex.ofReal (d : ℝ))) := by
    rw [Complex.exp_neg, Complex.exp_log hdC]
  rw [hlog, hdinv, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private theorem main_sum_factor_x9k3q (J : ℕ) (hJ : 0 < J) (w γ : ℝ) (t : ℝ) (ht : 1 ≤ t) :
    (∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ),
       (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
         (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
          - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t)))
    = Complex.ofReal (∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ),
          (moebius d : ℝ) / (d : ℝ)) *
       (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
         - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
  set D : Finset ℕ := (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ) with hDdef
  have hden : (1 - half t) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [half] at him
    linarith
  have hterm : ∀ d ∈ D,
      (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
         (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
          - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t))
      = Complex.ofReal ((moebius d : ℝ) / (d : ℝ)) *
         (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
           - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
    intro d hd
    have hdmem : d ∈ (siftingProduct w).divisors := (Finset.mem_filter.mp hd).1
    have hd0n : 0 < d := Nat.pos_of_mem_divisors hdmem
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0n
    have hdCeq : (d : ℂ) = Complex.ofReal (d : ℝ) := by norm_cast
    have h1 := cpow_mul_div_cancel_x9k3q (8 * (J : ℝ)) (d : ℝ)
      (by positivity) hd0 (half t)
    have h2 := cpow_mul_div_cancel_x9k3q (2 * (J : ℝ)) (d : ℝ)
      (by positivity) hd0 (half t)
    calc
      (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
         (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
          - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t))
          = (moebius d : ℂ) *
              (((Complex.ofReal (d : ℝ)) ^ (-(half t)) *
                  (Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t))
               - ((Complex.ofReal (d : ℝ)) ^ (-(half t)) *
                  (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t))) /
              (1 - half t) := by
                rw [hdCeq]; ring
      _ = (moebius d : ℂ) *
              (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t) * (Complex.ofReal (d : ℝ))⁻¹)
               - ((Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t) * (Complex.ofReal (d : ℝ))⁻¹)) /
              (1 - half t) := by
                rw [h1, h2]
      _ = ((moebius d : ℂ) * (Complex.ofReal (d : ℝ))⁻¹) *
              (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
                - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
                field_simp [hden]
      _ = Complex.ofReal ((moebius d : ℝ) / (d : ℝ)) *
              (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
                - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
                congr 1
                rw [Complex.ofReal_div]
                push_cast
                ring
  calc
    (∑ d ∈ D,
       (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
         (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
          - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t)))
        = ∑ d ∈ D, Complex.ofReal ((moebius d : ℝ) / (d : ℝ)) *
            (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) :=
          Finset.sum_congr rfl hterm
    _ = (∑ d ∈ D, Complex.ofReal ((moebius d : ℝ) / (d : ℝ))) *
            (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
          rw [Finset.sum_mul]
    _ = Complex.ofReal (∑ d ∈ D, (moebius d : ℝ) / (d : ℝ)) *
            (((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t)) := by
          rw [Complex.ofReal_sum D (fun d : ℕ => (moebius d : ℝ) / (d : ℝ))]

private theorem prod_neg_inv_prime_x9k3q (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, (-(1 / (p : ℝ))) =
      ((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have haP : a.Prime := hT a (Finset.mem_insert_self a s)
      have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast haP.ne_zero
      have hs0 : ((∏ p ∈ s, p : ℕ) : ℝ) ≠ 0 := by
        have hne : (∏ p ∈ s, p : ℕ) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro p hp
          exact (hsP p hp).ne_zero
        exact_mod_cast hne
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih hsP]
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      push_cast
      field_simp [ha0, hs0]

private theorem prod_subset_sum_x9k3q (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) :
    ∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  have h := Finset.prod_one_add (s := S) (f := fun p : ℕ => (-(1 / (p : ℝ))))
  have h' : (∏ p ∈ S, (1 + (-(1 / (p : ℝ))))) =
      ∑ T ∈ S.powerset, ∏ p ∈ T, (-(1 / (p : ℝ))) := h
  have hprod : ∏ p ∈ S, (1 + (-(1 / (p : ℝ)))) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    ring
  rw [hprod] at h'
  rw [h']
  apply Finset.sum_congr rfl
  intro T hT
  exact (prod_neg_inv_prime_x9k3q T (fun p hp => hP p ((Finset.mem_powerset.mp hT) hp))).symm

private theorem sum_mu_div_eq_prod_x9k3q (w : ℝ) :
    ∑ d ∈ (siftingProduct w).divisors, (moebius d : ℝ) / (d : ℝ) =
      ∏ p ∈ primesBelow w, (1 - 1 / (p : ℝ)) := by
  classical
  have hP : ∀ p ∈ primesBelow w, p.Prime := fun p hp => (mem_primesBelow.mp hp).1
  have hC := sum_divisors_prime_product (primesBelow w) hP
    (fun d : ℕ => Complex.ofReal ((moebius d : ℝ) / (d : ℝ)))
  have hterm : ∀ T ∈ (primesBelow w).powerset,
      Complex.ofReal ((moebius (∏ p ∈ T, p) : ℝ) / (((∏ p ∈ T, p : ℕ) : ℝ))) =
        Complex.ofReal (((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
    intro T hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p ((Finset.mem_powerset.mp hT) hp)
    have hmu := moebius_prime_product T hTp
    have hcast : (moebius (∏ p ∈ T, p) : ℝ) = (-1 : ℝ) ^ T.card := by
      rw [hmu]
      push_cast
      norm_num
    rw [hcast]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum (siftingProduct w).divisors
        (fun d : ℕ => (moebius d : ℝ) / (d : ℝ))]
  rw [show (∏ p ∈ primesBelow w, (1 - 1 / (p : ℝ)) : ℝ) =
        ∑ T ∈ (primesBelow w).powerset,
          ((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ) from
      (prod_subset_sum_x9k3q (primesBelow w) hP).symm]
  rw [Complex.ofReal_sum (primesBelow w).powerset
        (fun T : Finset ℕ => ((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ))]
  rw [show siftingProduct w = ∏ p ∈ primesBelow w, p from rfl, hC]
  apply Finset.sum_congr rfl
  intro T hT
  exact hterm T hT

private theorem prod_primes_ge_x9k3q (w : ℝ) (hw : 64 ≤ w) :
    Real.exp (-16) / Real.log w ≤ ∏ p ∈ primesBelow w, (1 - 1 / (p : ℝ)) := by
  set N : ℕ := Nat.floor w with hNdef
  have hwpos : (0 : ℝ) < w := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by linarith : (2 : ℝ) ≤ w)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hlogN_le : Real.log N ≤ Real.log w := Real.log_le_log hNpos (Nat.floor_le hwpos.le)
  have hmert := LeanLab.PNTSieve.Mertens.mertens_product_ge N hN2
  have hsub : primesBelow w ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hpw⟩ := mem_primesBelow.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor (le_of_lt hpw)⟩, hpp⟩
  have hf0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hf1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, p ∉ primesBelow w → (1 - 1 / (p : ℝ)) ≤ 1 := by
    intro p hp _
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hprodle : ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ primesBelow w, (1 - 1 / (p : ℝ)) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hsub hf0 hf1
  have hdiv : Real.exp (-16) / Real.log w ≤ Real.exp (-16) / Real.log N := by
    have he : 0 < Real.exp (-16) := Real.exp_pos _
    exact div_le_div_of_nonneg_left he.le hlogNpos hlogN_le
  exact hdiv.trans (hmert.trans hprodle)


private theorem exp_domination_x9k3q (a K A : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hA : 0 < A) :
    ∃ X0 : ℝ, ∀ u : ℝ, X0 ≤ u →
      Real.exp (K * (1 + Real.log u)) * Real.exp (-(a * u ^ (1 / 10 : ℝ))) ≤
        Real.exp (-(A * Real.log u)) := by
  set c : ℝ := max 1 (40 * (K + A) / a) with hcdef
  refine ⟨max (Real.exp 1) (c ^ 20), fun u hu => ?_⟩
  have hu01 : Real.exp 1 ≤ u := (le_max_left _ _).trans hu
  have huc : c ^ 20 ≤ u := (le_max_right _ _).trans hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (Real.exp_pos 1) hu01
  have hu1 : (1 : ℝ) ≤ u := by
    have h2 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    linarith
  have hc1 : (1 : ℝ) ≤ c := le_max_left _ _
  have hcpos : (0 : ℝ) < c := by linarith
  have hcKA : 40 * (K + A) / a ≤ c := by rw [hcdef]; exact le_max_right _ _
  have hu20 : c ≤ u ^ (1 / 20 : ℝ) := by
    calc c = (c ^ 20) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_natCast c 20, ← Real.rpow_mul (le_of_lt hcpos)]
          norm_num
      _ ≤ u ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) huc (by norm_num)
  have hu20pos : (0 : ℝ) < u ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hsplit : u ^ (1 / 10 : ℝ) = u ^ (1 / 20 : ℝ) * u ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have hlogu : Real.log u ≤ 20 * u ^ (1 / 20 : ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt hu0) (by norm_num : (0 : ℝ) < 1 / 20)
    calc Real.log u ≤ u ^ (1 / 20 : ℝ) / (1 / 20) := h
      _ = 20 * u ^ (1 / 20 : ℝ) := by ring
  have hKA0 : (0 : ℝ) ≤ K + A := by linarith
  have hstep2 : (K + A) * (20 * u ^ (1 / 20 : ℝ)) ≤ a / 2 * u ^ (1 / 10 : ℝ) := by
    have hg : 20 * (K + A) ≤ a / 2 * u ^ (1 / 20 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (le_trans hcKA hu20) (le_of_lt ha)
      have e : a * (40 * (K + A) / a) = 40 * (K + A) := by field_simp
      rw [e] at h
      linarith
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hg (le_of_lt hu20pos)]
  have hstep1 : (K + A) * Real.log u ≤ a / 2 * u ^ (1 / 10 : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogu hKA0).trans hstep2
  have hKle : K ≤ a / 2 * u ^ (1 / 10 : ℝ) := by
    have h1 : (1 : ℝ) ≤ u ^ (1 / 10 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h2 : (2 : ℝ) * K / a ≤ c ^ 2 := by
      have h3 : 2 * K ≤ 40 * (K + A) := by nlinarith
      have h4 : 2 * K / a ≤ 40 * (K + A) / a := by
        apply div_le_div_of_nonneg_right h3 (le_of_lt ha) |>.trans_eq rfl
      nlinarith [hc1]
    have h5 : (2 : ℝ) * K / a ≤ u ^ (1 / 10 : ℝ) := by
      have h6 : c ^ 2 ≤ u ^ (1 / 10 : ℝ) := by
        rw [hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hu20 (le_of_lt hu20pos), hu20]
      linarith
    rw [div_le_iff₀ ha] at h5
    linarith
  have hexp : K * (1 + Real.log u) - a * u ^ (1 / 10 : ℝ) ≤ -(A * Real.log u) := by
    nlinarith [hstep1, hKle]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp

private theorem tail_bound_eventually_x9k3q (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ 1 / 16) :
    Ev fun x =>
      ∑ d ∈ (siftingProduct (wof x)).divisors.filter
          (fun d : ℕ => cutoff ε x ≤ (d : ℝ)), (1 / (d : ℝ))
        ≤ Real.exp (-16) / (4 * Real.log (wof x)) := by
  obtain ⟨Xc, hXc⟩ := cutoff_eventually_eq hε
  obtain ⟨Xdom, hXdom⟩ := exp_domination_x9k3q (ε / 12) (Real.exp 1 * 13) 1
    (by positivity) (by positivity) (by norm_num)
  obtain ⟨U1, hU1⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop
      (4 * Real.exp 16))
  obtain ⟨U2, hU2⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually_ge_atTop
      (Real.log 64))
  obtain ⟨U3, hU3⟩ := Filter.eventually_atTop.mp
    (eventually_ge_atTop (1 : ℝ))
  refine ⟨max Xc (Real.exp (max (max U1 U2) (max U3 (max (max (Real.exp 1) Xdom) 1)))), ?_⟩
  intro x hx
  have hxXc : Xc ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp (max (max U1 U2) (max U3 (max (max (Real.exp 1) Xdom) 1))) ≤ x :=
    (le_max_right _ _).trans hx
  have hlog_lb : max (max U1 U2) (max U3 (max (max (Real.exp 1) Xdom) 1)) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at h
  have hU1' : U1 ≤ Real.log x := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hlog_lb
  have hU2' : U2 ≤ Real.log x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlog_lb
  have hU3' : U3 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_lb
  have hUdom' : Xdom ≤ Real.log x := by
    have h : max (Real.exp 1) Xdom ≤ Real.log x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_lb))
    exact (le_max_right _ _).trans h
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    have h : max (Real.exp 1) Xdom ≤ Real.log x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_lb))
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact hexp1.trans ((le_max_left _ _).trans h)
  set u : ℝ := L x with hudef
  have hux : u = Real.log x := rfl
  have hu0 : (0 : ℝ) < u := by rw [hux]; linarith
  have hu1 : (1 : ℝ) ≤ u := by rw [hux]; linarith
  have huU1 : U1 ≤ u := by rw [hux]; exact hU1'
  have huU2 : U2 ≤ u := by rw [hux]; exact hU2'
  have huUdom : Xdom ≤ u := by rw [hux]; exact hUdom'
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxexp
  set W : ℝ := u ^ (9 / 10 : ℝ) with hWdef
  have hWpos : (0 : ℝ) < W := Real.rpow_pos_of_pos hu0 _
  have hlogw : Real.log (wof x) = W := by
    rw [wof, Real.log_exp, hWdef, ← hux]
  have hw64 : (64 : ℝ) ≤ wof x := by
    have hlog64 : Real.log 64 ≤ W := by
      dsimp [W]; exact hU2 u huU2
    calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp W := Real.exp_le_exp.mpr hlog64
      _ = wof x := by
            rw [← hlogw]
            exact Real.exp_log (by rw [wof]; positivity)
  have hcutx : cutoff ε x = x ^ (ε / 12) := hXc x hxXc
  have hγpos : (0 : ℝ) < cutoff ε x := by
    rw [hcutx]; exact Real.rpow_pos_of_pos hxpos _
  set σ : ℝ := 1 - 1 / W with hσdef
  have hσ1 : σ ≤ 1 := by
    have : (0 : ℝ) < 1 / W := by positivity
    rw [hσdef]; linarith
  have hrankin := tail_le_rankin_x9k3q (wof x) (cutoff ε x) σ hσ1 hγpos
  have hprod_bound : ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) ≤
      Real.exp (Real.exp 1 * (Real.log (Real.log (wof x)) + 12)) := by
    have hσeq : σ = 1 - 1 / Real.log (wof x) := by rw [hlogw, hσdef]
    rw [hσeq]
    exact prod_prime_rpow_le_x9k3q (wof x) hw64
  have huW : u / W = u ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_sub hu0 (1 : ℝ) (9 / 10 : ℝ)
    rw [Real.rpow_one, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num] at h
    rw [hWdef]
    exact h.symm
  have hgain : (cutoff ε x) ^ (σ - 1) = Real.exp (-((ε / 12) * u ^ (1 / 10 : ℝ))) := by
    rw [Real.rpow_def_of_pos hγpos, hcutx, Real.log_rpow hxpos, ← hux]
    have hσm : σ - 1 = -(1 / W) := by rw [hσdef]; ring
    rw [hσm]
    have he : (ε / 12 * u) * -(1 / W) = -((ε / 12) * (u / W)) := by
      field_simp [hWpos.ne']
    rw [he, huW]
  have hloglogw : Real.log (Real.log (wof x)) = (9 / 10 : ℝ) * Real.log u := by
    rw [hlogw, hWdef, Real.log_rpow hu0]
  have hexp_le : Real.exp 1 * (Real.log (Real.log (wof x)) + 12) ≤
      (Real.exp 1 * 13) * (1 + Real.log u) := by
    rw [hloglogw]
    have hlogu0 : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1
    nlinarith [Real.exp_pos 1]
  have hmain_le : (cutoff ε x) ^ (σ - 1) *
        ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) ≤
      Real.exp (-((ε / 12) * u ^ (1 / 10 : ℝ))) *
        Real.exp ((Real.exp 1 * 13) * (1 + Real.log u)) := by
    rw [hgain]
    exact mul_le_mul_of_nonneg_left
      (hprod_bound.trans (Real.exp_le_exp.mpr hexp_le)) (Real.exp_pos _).le
  have hdom := hXdom u huUdom
  have hcombine : Real.exp (-((ε / 12) * u ^ (1 / 10 : ℝ))) *
        Real.exp ((Real.exp 1 * 13) * (1 + Real.log u)) ≤ Real.exp (-(1 * Real.log u)) := by
    rw [mul_comm]
    exact hdom
  have hu_pow_le : u ^ (-1 : ℝ) ≤ Real.exp (-16) / (4 * Real.log (wof x)) := by
    have hpow := hU1 u huU1
    have h4pos : (0 : ℝ) < 4 * Real.log (wof x) := by rw [hlogw]; positivity
    have hL : u ^ (-1 : ℝ) = 1 / u := by rw [Real.rpow_neg_one, one_div]
    rw [hL, div_le_div_iff₀ hu0 h4pos]
    -- 1 * (4 W) ≤ u * exp(-16)
    rw [one_mul]
    have hW_eq : W = u ^ (9 / 10 : ℝ) := rfl
    rw [hlogw, hW_eq]
    have hu_pow : u * u ^ (9 / 10 : ℝ) * u ^ (1 / 10 : ℝ) = u * u := by
      rw [mul_assoc, ← Real.rpow_add hu0]
      norm_num
    -- from hpow: 4 e^16 ≤ u^(1/10), so 4 e^16 u^(9/10) ≤ u
    have htmp : 4 * Real.exp 16 * u ^ (9 / 10 : ℝ) ≤ u := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu0.le (9 / 10 : ℝ))
      have hprod_eq : u ^ (1 / 10 : ℝ) * u ^ (9 / 10 : ℝ) = u := by
        rw [← Real.rpow_add hu0]; norm_num
      rw [hprod_eq] at hmul
      exact hmul
    have htmp2 : 4 * u ^ (9 / 10 : ℝ) ≤ u * Real.exp (-16) := by
      have he16 : Real.exp (-16) = (Real.exp 16)⁻¹ := by
        rw [Real.exp_neg]
      rw [he16]
      have hpos16 : 0 < Real.exp 16 := Real.exp_pos _
      rw [le_mul_inv_iff₀ hpos16]
      linarith [htmp]
    simpa [mul_comm] using htmp2
  have hu_exp_eq : Real.exp (-(1 * Real.log u)) = u ^ (-1 : ℝ) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    ring
  calc
    ∑ d ∈ (siftingProduct (wof x)).divisors.filter
          (fun d : ℕ => cutoff ε x ≤ (d : ℝ)), (1 / (d : ℝ))
        ≤ (cutoff ε x) ^ (σ - 1) *
            ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) := hrankin
    _ ≤ Real.exp (-((ε / 12) * u ^ (1 / 10 : ℝ))) *
          Real.exp ((Real.exp 1 * 13) * (1 + Real.log u)) := hmain_le
    _ ≤ Real.exp (-(1 * Real.log u)) := hcombine
    _ = u ^ (-1 : ℝ) := hu_exp_eq
    _ ≤ Real.exp (-16) / (4 * Real.log (wof x)) := hu_pow_le


private theorem Strunc_lower_eventually_x9k3q (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ 1 / 16) :
    Ev fun x =>
      Real.exp (-16) / (2 * Real.log (wof x)) ≤
        ∑ d ∈ (siftingProduct (wof x)).divisors.filter
            (fun d : ℕ => (d : ℝ) < cutoff ε x), (moebius d : ℝ) / (d : ℝ) := by
  obtain ⟨Xt, hXt⟩ := tail_bound_eventually_x9k3q ε hε hεs
  have hL_tend : Filter.Tendsto (fun x : ℝ => L x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hrpow_tend : Filter.Tendsto (fun x : ℝ => (L x) ^ (9 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hL_tend
  have hwof_tend : Filter.Tendsto (fun x : ℝ => wof x) Filter.atTop Filter.atTop := by
    have h := Real.tendsto_exp_atTop.comp hrpow_tend
    have hwof_eq : (fun x : ℝ => wof x) = fun x : ℝ => Real.exp ((L x) ^ (9 / 10 : ℝ)) := by
      funext x; rfl
    rw [hwof_eq]
    exact h
  have hw_event : ∀ᶠ x in Filter.atTop, (64 : ℝ) ≤ wof x :=
    hwof_tend.eventually_ge_atTop 64
  obtain ⟨Xw, hXw⟩ := Filter.eventually_atTop.mp hw_event
  refine ⟨max Xt Xw, fun x hx => ?_⟩
  have hxXt : Xt ≤ x := (le_max_left _ _).trans hx
  have hxXw : Xw ≤ x := (le_max_right _ _).trans hx
  have hw64 : (64 : ℝ) ≤ wof x := hXw x hxXw
  have hwpos : (0 : ℝ) < wof x := by linarith
  have hlogwpos : 0 < Real.log (wof x) := Real.log_pos (by linarith)
  set γ : ℝ := cutoff ε x with hγdef
  set S : Finset ℕ := (siftingProduct (wof x)).divisors with hSdef
  set Dlow : Finset ℕ := S.filter (fun d : ℕ => (d : ℝ) < γ) with hDlowdef
  set Dhigh : Finset ℕ := S.filter (fun d : ℕ => γ ≤ (d : ℝ)) with hDhighdef
  have hpart : (∑ d ∈ Dlow, (moebius d : ℝ) / (d : ℝ)) +
      (∑ d ∈ Dhigh, (moebius d : ℝ) / (d : ℝ)) =
      ∑ d ∈ S, (moebius d : ℝ) / (d : ℝ) := by
    have hp : Dlow = S.filter (fun d : ℕ => (d : ℝ) < γ) := rfl
    have hq : Dhigh = S.filter (fun d : ℕ => ¬ ((d : ℝ) < γ)) := by
      ext d; simp [Dhigh]
    rw [hp, hq]
    exact Finset.sum_filter_add_sum_filter_not S (fun d : ℕ => (d : ℝ) < γ)
      (fun d : ℕ => (moebius d : ℝ) / (d : ℝ))
  have hprod : Real.exp (-16) / Real.log (wof x) ≤
      ∑ d ∈ S, (moebius d : ℝ) / (d : ℝ) := by
    rw [show S = (siftingProduct (wof x)).divisors from rfl]
    rw [sum_mu_div_eq_prod_x9k3q (wof x)]
    exact prod_primes_ge_x9k3q (wof x) hw64
  have htail_sum : ∑ d ∈ Dhigh, (1 : ℝ) / (d : ℝ) ≤
      Real.exp (-16) / (4 * Real.log (wof x)) := by
    have h := hXt x hxXt
    have hfilt : Dhigh = S.filter (fun d : ℕ => cutoff ε x ≤ (d : ℝ)) := by
      ext d; simp [Dhigh, hγdef]
    rw [hfilt]
    exact h
  have htail_abs : |∑ d ∈ Dhigh, (moebius d : ℝ) / (d : ℝ)| ≤
      ∑ d ∈ Dhigh, (1 : ℝ) / (d : ℝ) := by
    calc |∑ d ∈ Dhigh, (moebius d : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ Dhigh, |(moebius d : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Dhigh, (1 : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdmem : d ∈ S := (Finset.mem_filter.mp hd).1
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            exact_mod_cast Nat.pos_of_mem_divisors hdmem
          rw [abs_div, abs_of_pos hdpos]
          apply div_le_div_of_nonneg_right _ hdpos.le
          have hmu : |(moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (abs_moebius_le_one (n := d))
          simpa using hmu
  have hlower : Real.exp (-16) / Real.log (wof x) -
      Real.exp (-16) / (4 * Real.log (wof x)) ≤
        ∑ d ∈ Dlow, (moebius d : ℝ) / (d : ℝ) := by
    have htail_le_hi : (∑ d ∈ Dhigh, (moebius d : ℝ) / (d : ℝ)) ≤
        ∑ d ∈ Dhigh, (1 : ℝ) / (d : ℝ) :=
      le_trans (le_abs_self _) htail_abs
    linarith
  have hfinal : Real.exp (-16) / (2 * Real.log (wof x)) ≤
      Real.exp (-16) / Real.log (wof x) -
        Real.exp (-16) / (4 * Real.log (wof x)) := by
    have h1 : Real.exp (-16) / Real.log (wof x) =
        4 * (Real.exp (-16) / (4 * Real.log (wof x))) := by
      field_simp [hlogwpos.ne']
    rw [h1]
    have h2 : 0 ≤ Real.exp (-16) / (4 * Real.log (wof x)) := by positivity
    have h3 : Real.exp (-16) / (2 * Real.log (wof x)) =
        2 * (Real.exp (-16) / (4 * Real.log (wof x))) := by
      field_simp [hlogwpos.ne']; ring
    rw [h3]; linarith
  exact hfinal.trans hlower

private theorem norm_d_cpow_x9k3q (d : ℕ) (hd : 0 < d) (t : ℝ) :
    ‖(d : ℂ) ^ (-(half t))‖ = (Real.sqrt (d : ℝ))⁻¹ := by
  have h := norm_cpow_neg_half_x9k3q t (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))
  simpa using h

private theorem norm_moebius_cplex_le_one_x9k3q (d : ℕ) :
    ‖(moebius d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have hmu : |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n := d))
  exact hmu

private theorem error_sum_bound_x9k3q (J : ℕ) (hJ : 0 < J) (D : Finset ℕ)
    (hDpos : ∀ d ∈ D, 0 < d) (hDJ : ∀ d ∈ D, d ≤ J) (t : ℝ) (ht : 1 ≤ t) :
    ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t))))
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
            - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
              (1 - half t))‖
      ≤ 6 * (t + 1) * (D.card : ℝ) / Real.sqrt (J : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hsqrtJpos : 0 < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJpos
  have hterm : ∀ d ∈ D,
      ‖(moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
        - (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
            - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
              (1 - half t)‖
      ≤ 6 * (t + 1) / Real.sqrt (J : ℝ) := by
    intro d hd
    have hd0n : 0 < d := hDpos d hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0n
    have hddJ : d ≤ J := hDJ d hd
    have hinner := inner_bound_x9k3q J d hJ hd0n hddJ t ht
    have hfact : ∀ z : ℂ,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * z =
          ((moebius d : ℂ) * (d : ℂ) ^ (-(half t))) * z := by intro z; rfl
    have hsub : (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
        - (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
            - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
              (1 - half t) =
        ((moebius d : ℂ) * (d : ℂ) ^ (-(half t))) *
          ((∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
            - (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
                (1 - half t))) := by
      ring
    rw [hsub, norm_mul, norm_mul, norm_d_cpow_x9k3q d hd0n t]
    have hμ := norm_moebius_cplex_le_one_x9k3q d
    have hsqrtdpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
    have hbound1 : ‖(moebius d : ℂ)‖ * (Real.sqrt (d : ℝ))⁻¹ *
        ‖(∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
            - (((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
                (1 - half t))‖
        ≤ 1 * (Real.sqrt (d : ℝ))⁻¹ *
          (6 * (t + 1) * (Real.sqrt (d : ℝ) / Real.sqrt (J : ℝ))) := by
      apply mul_le_mul (mul_le_mul hμ (le_refl _)
        (by positivity) (by norm_num)) hinner (norm_nonneg _) (by positivity)
    refine hbound1.trans_eq ?_
    field_simp [hsqrtdpos.ne', hsqrtJpos.ne']
  calc ‖∑ d ∈ D,
        ((moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)))
        - (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
            - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
              (1 - half t))‖
      ≤ ∑ d ∈ D, 6 * (t + 1) / Real.sqrt (J : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = 6 * (t + 1) * (D.card : ℝ) / Real.sqrt (J : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hsqrtJpos.ne']

private theorem norm_main_factor_ge_x9k3q (J : ℕ) (hJ : 0 < J) (t : ℝ) (ht : 1 ≤ t) :
    Real.sqrt (J : ℝ) / (2 * t) ≤
      ‖(((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
        - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t))‖ := by
  rw [norm_div]
  have hdenpos : 0 < ‖(1 : ℂ) - half t‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have him := congrArg Complex.im hz
    simp [half] at him
    linarith
  have hdenle : ‖(1 : ℂ) - half t‖ ≤ 2 * t := norm_one_sub_half_le_x9k3q ht
  have hN : Real.sqrt (J : ℝ) ≤
      ‖(Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
        - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)‖ := by
    have h := norm_num_main_ge_x9k3q J hJ t
    convert h using 3
    · push_cast; rfl
    · push_cast; rfl
  have hnum_nonneg : 0 ≤ ‖(Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
        - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)‖ := norm_nonneg _
  have htpos : 0 < 2 * t := by linarith
  rw [div_le_div_iff₀ htpos hdenpos]
  nlinarith [Real.sqrt_nonneg (J : ℝ), hN, hdenle]


private theorem card_filter_divisors_lt_x9k3q (w γ : ℝ) (hγ : 1 ≤ γ) :
    (((siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ)).card : ℝ) ≤ 2 * γ := by
  set D : Finset ℕ := (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ) with hDdef
  have hsub : D ⊆ Finset.range (Nat.floor γ + 1) := by
    intro d hd
    have hdlt : (d : ℝ) < γ := (Finset.mem_filter.mp hd).2
    have hdle : d ≤ Nat.floor γ := Nat.le_floor (le_of_lt hdlt)
    exact Finset.mem_range.mpr (by omega)
  have hcard : D.card ≤ Nat.floor γ + 1 := by
    calc D.card ≤ (Finset.range (Nat.floor γ + 1)).card := Finset.card_le_card hsub
      _ = Nat.floor γ + 1 := Finset.card_range _
  have hfloor_le : ((Nat.floor γ : ℕ) : ℝ) ≤ γ := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ γ)
    exact this
  have hcardR : (D.card : ℝ) ≤ (Nat.floor γ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private theorem continuous_cpow_half_x9k3q {n : ℕ} (hn : 0 < n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ (-(half t))) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have heq : (fun t : ℝ => (n : ℂ) ^ (-(half t))) =
      fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (-(half t))) := by
    funext t
    exact Complex.cpow_def_of_ne_zero hnC _
  rw [heq]
  apply Complex.continuous_exp.comp
  have hhalf : Continuous (fun t : ℝ => half t) := by
    have hlin : Continuous (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.mul continuous_const
    have heqhalf : (fun t : ℝ => half t) =
        fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
      funext t
      unfold half
      push_cast
      ring
    rw [heqhalf]
    exact continuous_const.add hlin
  exact continuous_const.mul (hhalf.neg)


private theorem continuous_eval_trunc_x9k3q (J : ℕ) (hJ : 1 ≤ J) (w γ : ℝ) :
    Continuous (fun t : ℝ =>
      ‖(⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2) w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖) := by
  have hcont : Continuous (fun t : ℝ => ‖∑ k ∈ Finset.Ioc (2 * J) (8 * J),
        psiTrunc k w γ * (k : ℂ) ^ (-(half t))‖) := by
    apply continuous_norm.comp
    apply continuous_finset_sum
    intro k hk
    obtain ⟨hkA, hkB⟩ := Finset.mem_Ioc.mp hk
    have hk0 : 0 < k := by omega
    exact continuous_const.mul (continuous_cpow_half_x9k3q hk0)
  refine hcont.congr ?_
  intro t
  exact (congrArg norm (eval_delta_eq_x9k3q J hJ w γ t)).symm

set_option maxHeartbeats 2000000 in
private theorem pointwise_lower_x9k3q (J : ℕ) (x : ℝ) (hxdef : x = ((4 * J : ℕ) : ℝ))
    (hJ : 1 ≤ J) (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ 1 / 16) (hL1 : 1 ≤ L x)
    (t : ℝ) (htT0 : T0 x ≤ t) (htT1 : t ≤ T1 ε x)
    (hStr : Real.exp (-16) / (2 * Real.log (wof x)) ≤
      ∑ d ∈ (siftingProduct (wof x)).divisors.filter
          (fun d : ℕ => (d : ℝ) < cutoff ε x), (moebius d : ℝ) / (d : ℝ))
    (hγJ : cutoff ε x ≤ (J : ℝ))
    (hErrCond : 768 * (T1 ε x) ^ 2 * cutoff ε x * L x / x ≤ Real.exp (-16)) :
    Real.exp (-16) * Real.sqrt (J : ℝ) / (8 * t * L x) ≤
      ‖(⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            (wof x) (cutoff ε x) k,
        Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖ := by
  subst x
  have hJpos : 0 < J := by omega
  have hJposR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hxpos : (0 : ℝ) < ((4 * J : ℕ) : ℝ) := by positivity
  have hx1 : (1 : ℝ) ≤ ((4 * J : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have : (J : ℝ) ≤ ((4 * J : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have ht1 : (1 : ℝ) ≤ t := by
    have hu_nonneg : (0 : ℝ) ≤ L ((4 * J : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by linarith [hL1]) _
    have hT0ge1 : (1 : ℝ) ≤ T0 ((4 * J : ℕ) : ℝ) := by
      rw [T0]
      exact Real.one_le_exp hu_nonneg
    linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hT1ge1 : (1 : ℝ) ≤ T1 ε ((4 * J : ℕ) : ℝ) := le_trans ht1 htT1
  have hT1pos : (0 : ℝ) < T1 ε ((4 * J : ℕ) : ℝ) := by linarith
  set w : ℝ := wof ((4 * J : ℕ) : ℝ) with hwdef
  set γ : ℝ := cutoff ε ((4 * J : ℕ) : ℝ) with hγdef
  set D : Finset ℕ := (siftingProduct w).divisors.filter (fun d : ℕ => (d : ℝ) < γ)
    with hDdef
  have hγ1 : (1 : ℝ) ≤ γ := by
    dsimp [γ, cutoff]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
  have hγpos : (0 : ℝ) < γ := by linarith
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hDJ : ∀ d ∈ D, d ≤ J := by
    intro d hd
    have hdlt : (d : ℝ) < γ := (Finset.mem_filter.mp hd).2
    have hdle : (d : ℝ) ≤ (J : ℝ) := le_trans (le_of_lt hdlt) hγJ
    exact_mod_cast hdle
  have hFeq : (⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)
      = ∑ d ∈ D,
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
            ∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)) := by
    rw [eval_delta_eq_x9k3q J hJ w γ t, sum_psiTrunc_eval_x9k3q J hJ w γ t]
  set inner : ℕ → ℂ := fun d : ℕ =>
      ∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t)) with hinnerdef
  set mainD : ℕ → ℂ := fun d : ℕ =>
      ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
        - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) / (1 - half t)
    with hmainDdef
  set Mfac : ℂ :=
      ((Complex.ofReal (8 * (J : ℝ))) ^ (1 - half t)
        - (Complex.ofReal (2 * (J : ℝ))) ^ (1 - half t)) / (1 - half t) with hMfacdef
  set Sval : ℝ := ∑ d ∈ D, (moebius d : ℝ) / (d : ℝ) with hSvaldef
  have herr_all := error_sum_bound_x9k3q J hJpos D hDpos hDJ t ht1
  have herr_all' : ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)‖
      ≤ 6 * (t + 1) * (D.card : ℝ) / Real.sqrt (J : ℝ) := by
    have hnorm_eq : ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)‖ =
      ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t))))
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
          ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
            - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
              (1 - half t))‖ := by
      have h1 : (∑ d ∈ D,
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d) =
          ∑ d ∈ D,
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
            (∑ l ∈ Finset.Ioc ((2 * J) / d) ((8 * J) / d), (l : ℂ) ^ (-(half t))) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hinnerdef]
      have h2 : (∑ d ∈ D,
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d) =
          ∑ d ∈ D,
          (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) *
            ((Complex.ofReal (8 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)
              - (Complex.ofReal (2 * (J : ℝ) / (d : ℝ))) ^ (1 - half t)) /
                (1 - half t) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hmainDdef]
        ring
      rw [h1, h2]
    rw [hnorm_eq]
    exact herr_all
  have hcard := card_filter_divisors_lt_x9k3q w γ hγ1
  have hsqrtJpos : (0 : ℝ) < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJposR
  have herr_le : ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)‖
      ≤ 12 * (t + 1) * γ / Real.sqrt (J : ℝ) := by
    refine herr_all'.trans ?_
    have hcoef : (0 : ℝ) ≤ 6 * (t + 1) / Real.sqrt (J : ℝ) := by positivity
    have hcardD : (D.card : ℝ) ≤ 2 * γ := by simpa [hDdef] using hcard
    have hmul := mul_le_mul_of_nonneg_right hcardD hcoef
    calc 6 * (t + 1) * (D.card : ℝ) / Real.sqrt (J : ℝ)
        = (D.card : ℝ) * (6 * (t + 1) / Real.sqrt (J : ℝ)) := by ring
      _ ≤ (2 * γ) * (6 * (t + 1) / Real.sqrt (J : ℝ)) := hmul
      _ = 12 * (t + 1) * γ / Real.sqrt (J : ℝ) := by ring
  have hmainfac := main_sum_factor_x9k3q J hJpos w γ t ht1
  have hFeq_main : (⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)
      = ∑ d ∈ D, (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d := hFeq
  have hmain_eq : (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)
      = Complex.ofReal Sval * Mfac := hmainfac
  -- lower bound for the main term
  have hlogw_le : Real.log (wof ((4 * J : ℕ) : ℝ)) ≤ L ((4 * J : ℕ) : ℝ) := by
    have hlogw : Real.log (wof ((4 * J : ℕ) : ℝ)) =
        (L ((4 * J : ℕ) : ℝ)) ^ (9 / 10 : ℝ) := by
      rw [wof, Real.log_exp]
      simp [L]
    rw [hlogw]
    calc (L ((4 * J : ℕ) : ℝ)) ^ (9 / 10 : ℝ)
        ≤ (L ((4 * J : ℕ) : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ((4 * J : ℕ) : ℝ) := Real.rpow_one _
  have hlogwpos : (0 : ℝ) < Real.log (wof ((4 * J : ℕ) : ℝ)) := by
    have hlogw : Real.log (wof ((4 * J : ℕ) : ℝ)) =
        (L ((4 * J : ℕ) : ℝ)) ^ (9 / 10 : ℝ) := by
      rw [wof, Real.log_exp]
      simp [L]
    rw [hlogw]
    exact Real.rpow_pos_of_pos (by linarith [hL1]) _
  have hSval_ge : Real.exp (-16) / (2 * L ((4 * J : ℕ) : ℝ)) ≤ Sval := by
    have hrat : Real.exp (-16) / (2 * L ((4 * J : ℕ) : ℝ)) ≤
        Real.exp (-16) / (2 * Real.log (wof ((4 * J : ℕ) : ℝ))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.exp_pos (-16), hlogw_le]
    exact hrat.trans hStr
  have hSval_nonneg : 0 ≤ Sval := le_trans (by positivity) hSval_ge
  have hMfac_ge := norm_main_factor_ge_x9k3q J hJpos t ht1
  have hmain_ge : Real.exp (-16) * Real.sqrt (J : ℝ) /
        (4 * t * L ((4 * J : ℕ) : ℝ)) ≤ ‖Complex.ofReal Sval * Mfac‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSval_nonneg]
    have hprod_le : (Real.exp (-16) / (2 * L ((4 * J : ℕ) : ℝ))) *
        (Real.sqrt (J : ℝ) / (2 * t)) ≤ Sval * ‖Mfac‖ := by
      apply mul_le_mul hSval_ge hMfac_ge (by positivity) hSval_nonneg
    refine hprod_le.trans_eq' ?_
    field_simp [htpos.ne', (by linarith [hL1] : L ((4 * J : ℕ) : ℝ) ≠ 0)]
    ring
  -- error is at most half the main term
  have hcond' : 192 * (T1 ε ((4 * J : ℕ) : ℝ)) ^ 2 * γ *
      L ((4 * J : ℕ) : ℝ) ≤ Real.exp (-16) * (J : ℝ) := by
    have hpos4 : (0 : ℝ) < ((4 * J : ℕ) : ℝ) := by positivity
    have h1 := (div_le_iff₀ hpos4).mp hErrCond
    have hco : ((4 * J : ℕ) : ℝ) = 4 * (J : ℝ) := by push_cast; ring
    have hX : 768 * (T1 ε ((4 * J : ℕ) : ℝ)) ^ 2 * γ * L ((4 * J : ℕ) : ℝ) =
        4 * (192 * (T1 ε ((4 * J : ℕ) : ℝ)) ^ 2 * γ * L ((4 * J : ℕ) : ℝ)) := by ring
    have hR : Real.exp (-16) * ((4 * J : ℕ) : ℝ) =
        4 * (Real.exp (-16) * (J : ℝ)) := by rw [hco]; ring
    rw [hX, hR] at h1
    nlinarith [h1]
  have hsqrt_sq : Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) = (J : ℝ) :=
    Real.mul_self_sqrt hJposR.le
  have hhalf_err : 24 * T1 ε ((4 * J : ℕ) : ℝ) * γ / Real.sqrt (J : ℝ) ≤
      Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ)) := by
    have hden1 : 0 < 8 * t * L ((4 * J : ℕ) : ℝ) := by
      have : 0 < L ((4 * J : ℕ) : ℝ) := by linarith [hL1]
      positivity
    calc 24 * T1 ε ((4 * J : ℕ) : ℝ) * γ / Real.sqrt (J : ℝ)
        ≤ Real.exp (-16) * Real.sqrt (J : ℝ) /
            (8 * T1 ε ((4 * J : ℕ) : ℝ) * L ((4 * J : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ hsqrtJpos (by positivity)]
          calc 24 * T1 ε ((4 * J : ℕ) : ℝ) * γ *
                (8 * T1 ε ((4 * J : ℕ) : ℝ) * L ((4 * J : ℕ) : ℝ))
              = 192 * (T1 ε ((4 * J : ℕ) : ℝ)) ^ 2 * γ *
                  L ((4 * J : ℕ) : ℝ) := by ring
            _ ≤ Real.exp (-16) * (J : ℝ) := hcond'
            _ = Real.exp (-16) * Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) := by
                rw [show Real.exp (-16) * Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) =
                  Real.exp (-16) * (Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ)) by ring]
                rw [hsqrt_sq]
      _ ≤ Real.exp (-16) * Real.sqrt (J : ℝ) /
            (8 * t * L ((4 * J : ℕ) : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity)
          · positivity
          · have : L ((4 * J : ℕ) : ℝ) > 0 := by linarith [hL1]
            nlinarith [htT1, htpos, hL1]
  have herr_le_half : ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)‖
      ≤ Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ)) := by
    have h1 : 12 * (t + 1) * γ / Real.sqrt (J : ℝ) ≤
        24 * T1 ε ((4 * J : ℕ) : ℝ) * γ / Real.sqrt (J : ℝ) := by
      have hle_t0 : 12 * (t + 1) ≤ 24 * T1 ε ((4 * J : ℕ) : ℝ) := by nlinarith [ht1, htT1]
      have hle_t := mul_le_mul_of_nonneg_right hle_t0 (le_of_lt hγpos)
      exact div_le_div_of_nonneg_right hle_t (le_of_lt hsqrtJpos)
    exact herr_le.trans (h1.trans hhalf_err)
  have htri : ‖Complex.ofReal Sval * Mfac‖ ≤
      ‖(⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖ +
      ‖(∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)‖ := by
    let Fval : ℂ := (⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)
    let Eval : ℂ := (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * inner d)
      - (∑ d ∈ D,
        (moebius d : ℂ) * (d : ℂ) ^ (-(half t)) * mainD d)
    have heq : Complex.ofReal Sval * Mfac = Fval - Eval := by
      dsimp [Fval, Eval]
      rw [hFeq_main]
      rw [← hmain_eq]
      ring
    rw [heq]
    exact norm_sub_le _ _
  -- combine
  have hhalf_main : Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ)) ≤ ‖Complex.ofReal Sval * Mfac‖ := by
    have hm := hmain_ge
    have hpos : (0 : ℝ) < Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ)) := by
      have : 0 < L ((4 * J : ℕ) : ℝ) := by linarith [hL1]
      positivity
    have e1 : Real.exp (-16) * Real.sqrt (J : ℝ) /
        (4 * t * L ((4 * J : ℕ) : ℝ)) =
        2 * (Real.exp (-16) * Real.sqrt (J : ℝ) /
          (8 * t * L ((4 * J : ℕ) : ℝ))) := by
      field_simp [htpos.ne', (by linarith [hL1] : L ((4 * J : ℕ) : ℝ) ≠ 0)]
      ring
    rw [e1] at hm
    linarith
  have hfinal : Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ)) ≤
      ‖(⟨fun k => if k = 0 then (0 : ℂ) else
          conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
            (fun k : ℕ => if k = 1 then (1 : ℂ) else 0) (1 / 2) (1 / 2)
            w γ k,
        Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖ := by
    have hm2 : 2 * (Real.exp (-16) * Real.sqrt (J : ℝ) /
        (8 * t * L ((4 * J : ℕ) : ℝ))) ≤ ‖Complex.ofReal Sval * Mfac‖ := by
      have h := hmain_ge
      have e1 : Real.exp (-16) * Real.sqrt (J : ℝ) /
          (4 * t * L ((4 * J : ℕ) : ℝ)) =
          2 * (Real.exp (-16) * Real.sqrt (J : ℝ) /
            (8 * t * L ((4 * J : ℕ) : ℝ))) := by
        field_simp [htpos.ne', (by linarith [hL1] : L ((4 * J : ℕ) : ℝ) ≠ 0)]
        ring
      rwa [e1] at h
    have htri' := htri
    have herrH := herr_le_half
    linarith
  have hwγ : wof ((4 * J : ℕ) : ℝ) = w := rfl
  have hγγ : cutoff ε ((4 * J : ℕ) : ℝ) = γ := rfl
  simpa [hwγ, hγγ, hwdef, hγdef] using hfinal

set_option maxHeartbeats 1000000 in
private theorem integral_lower_x9k3q (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ 1 / 16) :
    ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J →
      Real.exp (-16) * Real.sqrt (J : ℝ) / 25 ≤
        ∫ t in (T0 ((4 * J : ℕ) : ℝ))..(T1 ε ((4 * J : ℕ) : ℝ)),
          ‖(⟨fun k => if k = 0 then (0 : ℂ) else
              conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (1 / 2) (1 / 2) (wof ((4 * J : ℕ) : ℝ))
                (cutoff ε ((4 * J : ℕ) : ℝ)) k,
            Finset.Ioc ⌊((4 * J : ℕ) : ℝ) / 2⌋₊ ⌊2 * ((4 * J : ℕ) : ℝ)⌋₊⟩ : DP).eval
            (1 : DirichletCharacter ℂ 1) (half t)‖ := by
  obtain ⟨Xc, hXc⟩ := cutoff_eventually_eq hε
  obtain ⟨Xci, hXci⟩ := cutoff_inflation hε
  obtain ⟨Xs, hXs⟩ := Strunc_lower_eventually_x9k3q ε hε hεs
  obtain ⟨Xdom2, hXdom2⟩ := exp_domination_x9k3q 0.08 0 2
    (by norm_num) le_rfl (by norm_num)
  have hL_tend : Filter.Tendsto (fun x : ℝ => L x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hrpow_tend : Filter.Tendsto (fun x : ℝ => (L x) ^ (9 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hL_tend
  have hwof_tend : Filter.Tendsto (fun x : ℝ => wof x) Filter.atTop Filter.atTop := by
    have h := Real.tendsto_exp_atTop.comp hrpow_tend
    have hwof_eq : (fun x : ℝ => wof x) = fun x : ℝ => Real.exp ((L x) ^ (9 / 10 : ℝ)) := by
      funext x; rfl
    rw [hwof_eq]
    exact h
  obtain ⟨Xw, hXw⟩ := Filter.eventually_atTop.mp (hwof_tend.eventually_ge_atTop 64)
  have hratio_ev : ∀ᶠ u : ℝ in Filter.atTop, u ^ (-(2 / 3 : ℝ)) ≤ 0.01 := by
    have ht : Filter.Tendsto (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (y := 2 / 3) (by norm_num)
    exact ((tendsto_order.1 ht).2 (0.01 : ℝ) (by norm_num)).mono fun u hu => le_of_lt hu
  obtain ⟨Ur, hUr⟩ := Filter.eventually_atTop.mp hratio_ev
  set U0 : ℝ := max (max Ur (max Xdom2 (768 * Real.exp 16))) 1 with hU0def
  set X0 : ℝ := max (max Xc (max Xci Xs)) (max (max Xw (Real.exp U0)) 1) with hX0def
  obtain ⟨N, hN⟩ := exists_nat_gt X0
  refine ⟨max N 4, fun J hJle => ?_⟩
  have hJN : N ≤ J := (le_max_left _ _).trans hJle
  have hJ4 : 4 ≤ J := (le_max_right _ _).trans hJle
  have hJ1 : 1 ≤ J := by omega
  have hJpos : 0 < J := by omega
  set x : ℝ := ((4 * J : ℕ) : ℝ) with hxdef
  have hx4 : x = 4 * (J : ℝ) := by rw [hxdef]; push_cast; ring
  have hxpos : (0 : ℝ) < x := by rw [hx4]; positivity
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    nlinarith [hx4]
  have hNle : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJN
  have hX0le : X0 ≤ x := by
    have hNJ : (N : ℝ) ≤ x := by rw [hx4]; nlinarith [hNle, hxpos]
    linarith
  have hA1le : max Xc (max Xci Xs) ≤ x := (le_max_left _ _).trans hX0le
  have hA2le : max (max Xw (Real.exp U0)) 1 ≤ x := (le_max_right _ _).trans hX0le
  have hXc' : Xc ≤ x := (le_max_left _ _).trans hA1le
  have hXci' : Xci ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hA1le)
  have hXs' : Xs ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hA1le)
  have hXw' : Xw ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hA2le)
  have hXexp' : Real.exp U0 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hA2le)
  have hcutx : cutoff ε x = x ^ (ε / 12) := hXc x hXc'
  have hcin := hXci x hXci'
  have hStr := hXs x hXs'
  have hw64 : (64 : ℝ) ≤ wof x := hXw x hXw'
  have hlog_ge_U0 : U0 ≤ L x := by
    have hlogx : U0 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hXexp'
    simpa [L] using hlogx
  have hL1 : (1 : ℝ) ≤ L x := (le_max_right _ _ |>.trans hlog_ge_U0)
  have hLpos : (0 : ℝ) < L x := by linarith
  have hU0le : max (max Ur (max Xdom2 (768 * Real.exp 16))) 1 ≤ L x := hlog_ge_U0
  have hUr_x : Ur ≤ L x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hU0le)
  have hdom2_x : Xdom2 ≤ L x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hU0le))
  have h768_x : 768 * Real.exp 16 ≤ L x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hU0le))
  -- T0, T1 facts
  have hT0pos : (0 : ℝ) < T0 x := by rw [T0]; exact Real.exp_pos _
  have hT1pos : (0 : ℝ) < T1 ε x := by
    rw [T1]; exact Real.rpow_pos_of_pos hxpos _
  have hT0ge1 : (1 : ℝ) ≤ T0 x := by
    rw [T0]
    exact Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
  have hlogT0 : Real.log (T0 x) = (L x) ^ (1 / 3 : ℝ) := by
    rw [T0, Real.log_exp]
  have hlogT1 : Real.log (T1 ε x) = (0.45 - 2 * ε / 3) * L x := by
    rw [T1, Real.log_rpow hxpos]
    simp [L]
  have hratio_x : (L x) ^ (1 / 3 : ℝ) ≤ 0.01 * L x := by
    have hdiv : (L x) ^ (1 / 3 : ℝ) / L x = (L x) ^ (-(2 / 3 : ℝ)) := by
      rw [show -(2 / 3 : ℝ) = (1 / 3 : ℝ) - 1 by ring, Real.rpow_sub hLpos, Real.rpow_one]
    have hle : (L x) ^ (1 / 3 : ℝ) / L x ≤ 0.01 := by
      rw [hdiv]; exact hUr (L x) hUr_x
    exact (div_le_iff₀ hLpos).mp hle
  have halpha_ge : (0.4 : ℝ) ≤ 0.45 - 2 * ε / 3 := by linarith
  have hlogdiff_ge : 0.39 * L x ≤ Real.log (T1 ε x) - Real.log (T0 x) := by
    rw [hlogT1, hlogT0]
    nlinarith [hratio_x, hLpos, halpha_ge]
  have hT0leT1 : T0 x ≤ T1 ε x := by
    have hlog_le : Real.log (T0 x) ≤ Real.log (T1 ε x) := by linarith
    exact (Real.log_le_log_iff hT0pos hT1pos).mp hlog_le
  have hlogratio_ge : 0.39 * L x ≤ Real.log (T1 ε x / T0 x) := by
    rw [Real.log_div hT1pos.ne' hT0pos.ne']
    exact hlogdiff_ge
  -- gamma ≤ J
  have hJposR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hγJ : cutoff ε x ≤ (J : ℝ) := by
    have hJ4R : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ4
    have hxJ2 : x ≤ (J : ℝ) ^ 2 := by rw [hx4]; nlinarith
    have hexp_le : (ε / 8 : ℝ) ≤ 1 / 128 := by linarith [hεs]
    calc cutoff ε x ≤ x ^ (ε / 8 : ℝ) := hcin.1
      _ ≤ x ^ (1 / 128 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
      _ ≤ ((J : ℝ) ^ 2) ^ (1 / 128 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hxJ2 (by norm_num)
      _ = (J : ℝ) ^ ((2 : ℕ) * (1 / 128 : ℝ)) :=
          (Real.rpow_natCast_mul hJposR.le 2 (1 / 128)).symm
      _ = (J : ℝ) ^ (1 / 64 : ℝ) := by norm_num
      _ ≤ (J : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ1) (by norm_num)
      _ = (J : ℝ) := Real.rpow_one _
  -- error dominance
  have hγpos : (0 : ℝ) < cutoff ε x := by
    unfold cutoff
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hT1_sq_le : (T1 ε x) ^ 2 ≤ x ^ (0.9 : ℝ) := by
    have hsqeq : (T1 ε x) ^ 2 = x ^ ((0.45 - 2 * ε / 3) * 2) := by
      rw [T1]
      rw [← Real.rpow_mul_natCast hxpos.le (0.45 - 2 * ε / 3) 2]
      norm_num
    rw [hsqeq]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    nlinarith [hε]
  have hγ_le_128 : cutoff ε x ≤ x ^ (1 / 128 : ℝ) := by
    have hexp_le : (ε / 8 : ℝ) ≤ 1 / 128 := by linarith [hεs]
    calc cutoff ε x ≤ x ^ (ε / 8 : ℝ) := hcin.1
      _ ≤ x ^ (1 / 128 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  have hprod_le : (T1 ε x) ^ 2 * cutoff ε x ≤ x ^ (0.92 : ℝ) := by
    have h1 : (T1 ε x) ^ 2 * cutoff ε x ≤ x ^ (0.9 : ℝ) * x ^ (1 / 128 : ℝ) :=
      mul_le_mul hT1_sq_le hγ_le_128 (le_of_lt hγpos) (Real.rpow_nonneg hxpos.le _)
    have h2 : x ^ (0.9 : ℝ) * x ^ (1 / 128 : ℝ) = x ^ ((0.9 : ℝ) + 1 / 128) :=
      (Real.rpow_add hxpos _ _).symm
    have h3 : (0.9 : ℝ) + 1 / 128 ≤ 0.92 := by norm_num
    have h4 : x ^ ((0.9 : ℝ) + 1 / 128) ≤ x ^ (0.92 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 h3
    linarith
  have hxpow_div : x ^ (0.92 : ℝ) / x = x ^ (-(0.08 : ℝ)) := by
    have h := Real.rpow_sub hxpos (0.92 : ℝ) 1
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hxpow_eq : x ^ (-(0.08 : ℝ)) = Real.exp (-(0.08 * L x)) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    simp [L]
    ring
  have hdom2 : Real.exp (-(0.08 * (L x) ^ (1 / 10 : ℝ))) ≤
      Real.exp (-(2 * Real.log (L x))) := by
    have h := hXdom2 (L x) hdom2_x
    simpa using h
  have hu_pow_le : (L x) ^ (1 / 10 : ℝ) ≤ L x := by
    calc (L x) ^ (1 / 10 : ℝ) ≤ (L x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L x := Real.rpow_one _
  have harg_le : -(0.08 * L x) ≤ -(0.08 * (L x) ^ (1 / 10 : ℝ)) := by
    have h08 : 0.08 * (L x) ^ (1 / 10 : ℝ) ≤ 0.08 * L x :=
      mul_le_mul_of_nonneg_left hu_pow_le (by norm_num)
    linarith
  have hexp_le2 : Real.exp (-(0.08 * L x)) ≤ Real.exp (-(2 * Real.log (L x))) :=
    (Real.exp_le_exp.mpr harg_le).trans hdom2
  have hpow2 : Real.exp (-(2 * Real.log (L x))) = (L x) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hLpos]
    congr 1
    ring
  have hxpow_mul_le : x ^ (-(0.08 : ℝ)) * L x ≤ 1 / L x := by
    calc x ^ (-(0.08 : ℝ)) * L x = Real.exp (-(0.08 * L x)) * L x := by rw [hxpow_eq]
      _ ≤ (L x) ^ (-(2 : ℝ)) * L x := by
          rw [← hpow2]
          exact mul_le_mul_of_nonneg_right hexp_le2 hLpos.le
      _ = (L x) ^ (-(1 : ℝ)) := by
          have h := Real.rpow_add hLpos (-2 : ℝ) 1
          rw [Real.rpow_one, show (-2 : ℝ) + 1 = -(1 : ℝ) by norm_num] at h
          exact h.symm
      _ = 1 / L x := by rw [Real.rpow_neg_one, one_div]
  have hsmall768 : (1 : ℝ) / L x ≤ Real.exp (-16) / 768 := by
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 768)]
    rw [one_mul, Real.exp_neg]
    have hpos16 : 0 < Real.exp 16 := Real.exp_pos _
    rw [mul_comm (Real.exp 16)⁻¹ (L x), le_mul_inv_iff₀ hpos16]
    linarith [h768_x]
  have hErrCond : 768 * (T1 ε x) ^ 2 * cutoff ε x * L x / x ≤ Real.exp (-16) := by
    have hA : 768 * (T1 ε x) ^ 2 * cutoff ε x * L x ≤
        768 * x ^ (0.92 : ℝ) * L x := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 768)) hLpos.le
      nlinarith [h]
    have hdiv1 := div_le_div_of_nonneg_right hA hxpos.le
    have hdiv2 : 768 * x ^ (0.92 : ℝ) * L x / x =
        768 * (x ^ (-(0.08 : ℝ)) * L x) := by
      rw [← hxpow_div]
      field_simp [hxpos.ne']
    calc 768 * (T1 ε x) ^ 2 * cutoff ε x * L x / x
        ≤ 768 * x ^ (0.92 : ℝ) * L x / x := hdiv1
      _ = 768 * (x ^ (-(0.08 : ℝ)) * L x) := hdiv2
      _ ≤ 768 * (1 / L x) := by
          exact mul_le_mul_of_nonneg_left hxpow_mul_le (by norm_num)
      _ = 768 * (1 / L x) := rfl
      _ ≤ 768 * (Real.exp (-16) / 768) :=
          mul_le_mul_of_nonneg_left hsmall768 (by norm_num)
      _ = Real.exp (-16) := by field_simp
  -- monotone integral bound
  set c0 : ℝ := Real.exp (-16) * Real.sqrt (J : ℝ) / (8 * L x) with hc0def
  have hc0nonneg : 0 ≤ c0 := by positivity
  have hpoint : ∀ t ∈ Set.Icc (T0 x) (T1 ε x),
      c0 * t⁻¹ ≤ ‖(⟨fun k => if k = 0 then (0 : ℂ) else
              conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
            Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
            (1 : DirichletCharacter ℂ 1) (half t)‖ := by
    intro t ht
    have htT0 : T0 x ≤ t := ht.1
    have htT1 : t ≤ T1 ε x := ht.2
    have ht1 : (1 : ℝ) ≤ t := le_trans hT0ge1 htT0
    have htpos : (0 : ℝ) < t := by linarith
    have hStr_x : Real.exp (-16) / (2 * Real.log (wof x)) ≤
        ∑ d ∈ (siftingProduct (wof x)).divisors.filter
            (fun d : ℕ => (d : ℝ) < cutoff ε x), (moebius d : ℝ) / (d : ℝ) := hStr
    have hpt := pointwise_lower_x9k3q J x hxdef hJ1 ε hε hεs hL1 t htT0 htT1
      hStr_x hγJ hErrCond
    have heq : c0 * t⁻¹ = Real.exp (-16) * Real.sqrt (J : ℝ) / (8 * t * L x) := by
      rw [hc0def]
      field_simp [htpos.ne', hLpos.ne']
    rw [heq]
    exact hpt
  have hIntG : IntervalIntegrable (fun t : ℝ => c0 * t⁻¹) volume (T0 x) (T1 ε x) := by
    have hcont : ContinuousOn (fun t : ℝ => c0 * t⁻¹) (Set.Icc (T0 x) (T1 ε x)) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hT0pos ht.1
      simpa using (ne_of_gt htpos)
    have hcont' : ContinuousOn (fun t : ℝ => c0 * t⁻¹) (Set.uIcc (T0 x) (T1 ε x)) := by
      rw [Set.uIcc_of_le hT0leT1]
      exact hcont
    exact hcont'.intervalIntegrable
  have hIntF : IntervalIntegrable (fun t : ℝ =>
      ‖(⟨fun k => if k = 0 then (0 : ℂ) else
              conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
            Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
            (1 : DirichletCharacter ℂ 1) (half t)‖) volume (T0 x) (T1 ε x) := by
    have hcont := continuous_eval_trunc_x9k3q J hJ1 (wof x) (cutoff ε x)
    rw [hxdef] at hcont ⊢
    exact hcont.intervalIntegrable (T0 ((4 * J : ℕ) : ℝ)) (T1 ε ((4 * J : ℕ) : ℝ))
  have hmono : (∫ t in (T0 x)..(T1 ε x), c0 * t⁻¹) ≤
      (∫ t in (T0 x)..(T1 ε x),
        ‖(⟨fun k => if k = 0 then (0 : ℂ) else
              conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
            Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
            (1 : DirichletCharacter ℂ 1) (half t)‖) :=
    intervalIntegral.integral_mono_on hT0leT1 hIntG hIntF hpoint
  have hIntG_eq : (∫ t in (T0 x)..(T1 ε x), c0 * t⁻¹) =
      c0 * Real.log (T1 ε x / T0 x) := by
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos hT0pos hT1pos]
  have hbase : Real.exp (-16) * Real.sqrt (J : ℝ) / 25 ≤ c0 * (0.39 * L x) := by
    have hc0mul : c0 * (0.39 * L x) =
        (Real.exp (-16) * Real.sqrt (J : ℝ)) * (0.39 / 8) := by
      rw [hc0def]
      field_simp [hLpos.ne']
    rw [hc0mul]
    have hcoef : (1 : ℝ) / 25 ≤ 0.39 / 8 := by norm_num
    have hpos : (0 : ℝ) ≤ Real.exp (-16) * Real.sqrt (J : ℝ) := by positivity
    calc Real.exp (-16) * Real.sqrt (J : ℝ) / 25
        = (Real.exp (-16) * Real.sqrt (J : ℝ)) * (1 / 25) := by ring
      _ ≤ (Real.exp (-16) * Real.sqrt (J : ℝ)) * (0.39 / 8) :=
          mul_le_mul_of_nonneg_left hcoef hpos
  have hlogmul : c0 * (0.39 * L x) ≤ c0 * Real.log (T1 ε x / T0 x) :=
    mul_le_mul_of_nonneg_left hlogratio_ge hc0nonneg
  calc Real.exp (-16) * Real.sqrt (J : ℝ) / 25
      ≤ c0 * (0.39 * L x) := hbase
    _ ≤ c0 * Real.log (T1 ε x / T0 x) := hlogmul
    _ = (∫ t in (T0 x)..(T1 ε x), c0 * t⁻¹) := hIntG_eq.symm
    _ ≤ (∫ t in (T0 x)..(T1 ε x),
        ‖(⟨fun k => if k = 0 then (0 : ℂ) else
              conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
                (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
            Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
            (1 : DirichletCharacter ℂ 1) (half t)‖) := hmono

private theorem range_cond_piecewise_x9k3q (ε : ℝ) (hε : 0 < ε) (hεs : ε ≤ 1 / 16) :
    ∀ x : ℝ,
      max (x ^ (0.45 : ℝ)) (if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1)) *
          max (x ^ (0.225 : ℝ)) (if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1)) ≤
        x ^ (0.775 : ℝ) ∨
      max (if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1))
          (if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1)) ≤
        x ^ (0.46 + ε / 8) := by
  intro x
  right
  rw [max_self]
  set y : ℝ := 0.46 + ε / 8 with hydef
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hy1 : y ≤ 1 := by rw [hydef]; linarith [hεs]
  by_cases h1 : 1 ≤ x
  · rw [if_pos h1]
    have hxpow : (1 : ℝ) ≤ x ^ y := Real.one_le_rpow h1 hy0
    linarith
  · rw [if_neg h1]
    have hxlt : x < 1 := lt_of_not_ge h1
    by_cases hx0 : 0 ≤ x
    · have hxpow : (0 : ℝ) ≤ x ^ y := Real.rpow_nonneg hx0 y
      have hMneg : -(|x| + 1) ≤ 0 := by
        have : (0 : ℝ) ≤ |x| := abs_nonneg x
        linarith
      linarith
    · have hxneg : x < 0 := lt_of_not_ge hx0
      have habspos : (0 : ℝ) < |x| := abs_pos.mpr (ne_of_lt hxneg)
      have hle1 : |x| ^ y ≤ |x| + 1 := by
        by_cases hge : 1 ≤ |x|
        · calc |x| ^ y ≤ |x| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge hy1
            _ = |x| := Real.rpow_one _
            _ ≤ |x| + 1 := by linarith
        · have hle : |x| ≤ 1 := le_of_lt (lt_of_not_ge hge)
          calc |x| ^ y ≤ (1 : ℝ) ^ y :=
                Real.rpow_le_rpow (le_of_lt habspos) hle hy0
            _ = 1 := Real.one_rpow y
            _ ≤ |x| + 1 := by linarith
      have habs : |x ^ y| ≤ |x| ^ y := Real.abs_rpow_le_abs_rpow x y
      have hlow : -|x ^ y| ≤ x ^ y := neg_abs_le (x ^ y)
      linarith

set_option maxHeartbeats 1000000 in
theorem not_leaf_trunc_mean_value : ¬ (type_of% @leaf_trunc_mean_value) := by
  intro hleaf
  rcases hleaf with ⟨ε0, hε0, hleaf⟩
  set ε : ℝ := min (ε0 / 2) (1 / 16) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεs : ε ≤ 1 / 16 := min_le_right _ _
  have hεlt : ε < ε0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let a : ℝ → ℕ → ℂ := fun _ k => if k = 1 then (1 : ℂ) else 0
  let b : ℝ → ℕ → ℂ := fun _ k => if k = 1 then (1 : ℂ) else 0
  let M : ℝ → ℝ := fun x => if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1)
  let N : ℝ → ℝ := fun x => if 1 ≤ x then (1 / 2 : ℝ) else -(|x| + 1)
  have ha : ∀ x k, ‖a x k‖ ≤ tau k ^ (0 : ℝ) := by
    intro x k
    rw [Real.rpow_zero]
    dsimp [a]
    split_ifs <;> simp
  have hb : ∀ x k, ‖b x k‖ ≤ tau k ^ (0 : ℝ) := by
    intro x k
    rw [Real.rpow_zero]
    dsimp [b]
    split_ifs <;> simp
  have hr : ∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤
        x ^ (0.775 : ℝ) ∨ max (M x) (N x) ≤ x ^ (0.46 + ε / 8) := by
    intro x
    have h := range_cond_piecewise_x9k3q ε hε hεs x
    simpa [M, N, mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨C, X0, hbound⟩ := hleaf ε hε hεlt 0 a b M N ha hb hr 1 (by norm_num)
  obtain ⟨J0, hJ0⟩ := integral_lower_x9k3q ε hε hεs
  set Xreq : ℝ := max X0 (max (Real.exp (50 * (|C| + 1) * Real.exp 16)) 1) with hXreqdef
  obtain ⟨J, hJgt⟩ := exists_nat_gt (max (J0 : ℝ) (max (Xreq / 4) 1))
  have hJ0le : J0 ≤ J := by
    have h1 : (J0 : ℝ) < (J : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hJgt
    exact_mod_cast le_of_lt h1
  have hJ1R : (1 : ℝ) < (J : ℝ) := by
    have h1 : max (Xreq / 4) 1 ≤ max (J0 : ℝ) (max (Xreq / 4) 1) := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max (Xreq / 4) 1 := le_max_right _ _
    exact lt_of_le_of_lt (le_trans h2 h1) hJgt
  have hJ1 : 1 ≤ J := by exact_mod_cast le_of_lt hJ1R
  have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one hJ1
  have hJposR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hXreq4 : Xreq / 4 < (J : ℝ) := by
    have hle : max (Xreq / 4) 1 ≤ max (J0 : ℝ) (max (Xreq / 4) 1) := le_max_right _ _
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) hle) hJgt
  have hXreq_le : Xreq ≤ ((4 * J : ℕ) : ℝ) := by
    have hcast : ((4 * J : ℕ) : ℝ) = 4 * (J : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  set x : ℝ := ((4 * J : ℕ) : ℝ) with hxdef
  have hx4 : x = 4 * (J : ℝ) := by rw [hxdef]; push_cast; ring
  have hxpos : (0 : ℝ) < x := by rw [hx4]; positivity
  have hxX0 : X0 ≤ x := by
    have h1 : X0 ≤ Xreq := le_max_left _ _
    have h2 : Xreq ≤ x := by simpa [hxdef] using hXreq_le
    exact h1.trans h2
  have hxexp_le : Real.exp (50 * (|C| + 1) * Real.exp 16) ≤ x := by
    have h1 : Real.exp (50 * (|C| + 1) * Real.exp 16) ≤ Xreq :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Xreq ≤ x := by simpa [hxdef] using hXreq_le
    exact h1.trans h2
  have hx1 : (1 : ℝ) ≤ x := by
    have h2 : Xreq ≤ x := by simpa [hxdef] using hXreq_le
    have h1 : (1 : ℝ) ≤ Xreq := (le_max_right _ _).trans (le_max_right _ _)
    exact h1.trans h2
  have hlog_big : 50 * (|C| + 1) * Real.exp 16 ≤ L x := by
    have hlog := (Real.le_log_iff_exp_le hxpos).mpr hxexp_le
    simpa [L] using hlog
  have hLpos : (0 : ℝ) < L x := by
    have hEpos : 0 < Real.exp 16 := Real.exp_pos 16
    have hCpos : 0 ≤ |C| + 1 := by have := abs_nonneg C; linarith
    have : 0 < 50 * (|C| + 1) * Real.exp 16 := by positivity
    linarith
  have hqx : (1 : ℝ) ≤ L x ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have : 1 ≤ 50 * (|C| + 1) * Real.exp 16 := by
      have hE := Real.exp_pos 16
      have hC0 : 0 ≤ |C| := abs_nonneg C
      have hEge : (1 : ℝ) ≤ Real.exp 16 := by
        have := Real.add_one_le_exp (16 : ℝ); linarith
      nlinarith
    linarith
  have hqx' : ((1 : ℕ) : ℝ) ≤ L x ^ (1 : ℝ) := by simpa using hqx
  have hpair := hbound x hxX0 1 hqx' (1 : DirichletCharacter ℂ 1)
  have hMx : M x = (1 / 2 : ℝ) := by dsimp [M]; rw [if_pos hx1]
  have hNx : N x = (1 / 2 : ℝ) := by dsimp [N]; rw [if_pos hx1]
  have hpair_s : (∫ t in (T0 x)..(T1 ε x),
        ‖(⟨fun k => if k = 0 then (0 : ℂ) else
            conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
              (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
              (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
          Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖) ≤
      C * x ^ (1 / 2 : ℝ) / L x ^ (1 : ℝ) := by
    simpa [a, b, hMx, hNx] using hpair.1
  have hlow := hJ0 J hJ0le
  have hlowx : Real.exp (-16) * Real.sqrt (J : ℝ) / 25 ≤
      ∫ t in (T0 x)..(T1 ε x),
        ‖(⟨fun k => if k = 0 then (0 : ℂ) else
            conv2T (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
              (fun k : ℕ => if k = 1 then (1 : ℂ) else 0)
              (1 / 2) (1 / 2) (wof x) (cutoff ε x) k,
          Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval
          (1 : DirichletCharacter ℂ 1) (half t)‖ := by
    simpa [hxdef] using hlow
  have hineq := hlowx.trans hpair_s
  have hxhalf : x ^ (1 / 2 : ℝ) = 2 * Real.sqrt (J : ℝ) := by
    rw [← Real.sqrt_eq_rpow, hx4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (J : ℝ)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    rw [h4]
  have hRHS : C * x ^ (1 / 2 : ℝ) / L x ^ (1 : ℝ) =
      C * (2 * Real.sqrt (J : ℝ)) / L x := by
    rw [hxhalf, Real.rpow_one]
  rw [hRHS] at hineq
  have hsqrtJpos : (0 : ℝ) < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJposR
  have hmul := (le_div_iff₀ hLpos).mp hineq
  have hc_le : Real.exp (-16) * L x / 25 ≤ 2 * C := by
    have hnorm := div_le_div_of_nonneg_right hmul hsqrtJpos.le
    have hl : (Real.exp (-16) * Real.sqrt (J : ℝ) / 25 * L x) / Real.sqrt (J : ℝ) =
        Real.exp (-16) * L x / 25 := by
      field_simp [hsqrtJpos.ne']
    have hr : (C * (2 * Real.sqrt (J : ℝ))) / Real.sqrt (J : ℝ) = 2 * C := by
      field_simp [hsqrtJpos.ne']
    rwa [hl, hr] at hnorm
  have hbig : 2 * (|C| + 1) ≤ Real.exp (-16) * L x / 25 := by
    have hcalc : Real.exp (-16) * (50 * (|C| + 1) * Real.exp 16) / 25 =
        2 * (|C| + 1) := by
      have he : Real.exp (-16) * Real.exp 16 = 1 := by
        rw [← Real.exp_add]
        norm_num
      calc Real.exp (-16) * (50 * (|C| + 1) * Real.exp 16) / 25
          = 2 * (|C| + 1) * (Real.exp (-16) * Real.exp 16) := by ring
        _ = 2 * (|C| + 1) := by rw [he]; ring
    have hle := mul_le_mul_of_nonneg_left hlog_big (Real.exp_pos (-16)).le
    have hdiv : Real.exp (-16) * (50 * (|C| + 1) * Real.exp 16) / 25 ≤
        Real.exp (-16) * L x / 25 :=
      div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 25)
    rw [hcalc] at hdiv
    exact hdiv
  have hCle : C ≤ |C| := le_abs_self C
  have hcontra : 2 * (|C| + 1) ≤ 2 * C := hbig.trans hc_le
  linarith [hcontra, hCle, abs_nonneg C]

end LeanLab.BakerHarmanPintz1997.Decomp409b
