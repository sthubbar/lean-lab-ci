/-
P0069 pages 43 and 50. Assemble the finite terminal contributions for display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34ChainDivisors980
import LeanLab.BHP1997.S113L34Combine51
import LeanLab.BHP1997.Prep1122Lemma34Leaves51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex DecompC165b
open LeanLab.BHP1997.S113L34Combine51

/-- The depth cut in the page 50 iteration at the paper scales. -/
noncomputable def l34sTerminalDepth (ε x : ℝ) : ℕ :=
  ⌈(11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ)⌉₊

/-- A signed depth contribution in the page 50 iteration. The Boolean selects the
first threshold crossing when true and the constant rough cutoff when false. -/
noncomputable def l34sTerminalWeight (ε : ℝ) (a : ℝ → ℕ → ℝ) (crosses : Bool)
    (x : ℝ) (j m : ℕ) : ℝ :=
  let Y : ℝ := x ^ (11 / 20 + ε)
  let w : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let Z : ℝ := Y ^ ε
  (-1 : ℝ) ^ j * ∑ n ∈ m.divisors.filter (fun n : ℕ =>
    (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * l34sChainSum w Z (if crosses then l34sStopped w Z else fun _ r _ => upperRough r w)
      (j + 1) 1 (m / n) Z

/-- CONDITIONAL on uniform display 5.1 for both terminal families at each depth.
Their exceptional sets are combined using the logarithmic bound on the depth.
P0069 pages 43 and 50. -/
theorem l34s_small_of_terminal_estimates {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ)
    (hblocks : ∀ crosses : Bool, ∃ E : ℝ → ℝ → ℕ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j < l34sTerminalDepth ε x, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x j q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x j q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (l34sTerminalWeight ε a crosses x j m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  let c (crosses : Bool) (x : ℝ) (m : ℕ) :=
    ∑ j ∈ Finset.range (l34sTerminalDepth ε x), l34sTerminalWeight ε a crosses x j m
  have hFam (crosses : Bool) := s113_combine_blocks (ε := ε) (c crosses)
    (l34sTerminalWeight ε a crosses) (l34sTerminalDepth ε)
    ⟨Real.exp 2, fun x hx => ⟨l34s_depth_le_log hx hε hε8, fun m _ => rfl⟩⟩
    (hblocks crosses)
  refine l34s_add (c false) (fun x m => -c true x m) _ ?_ (hFam false) (l34s_neg _ (hFam true))
  have he : 0 < (11 / 20 + ε) * ε := by positivity
  obtain ⟨C, hC⟩ := l34s_w_le he
  refine ⟨max C (Real.exp 2), fun x hx m _ => ?_⟩
  have hx1 : 1 < x :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le ((le_max_right _ _).trans hx)
  have hwZ : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (x ^ (11 / 20 + ε)) ^ ε := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ x)]
    exact hC x ((le_max_left _ _).trans hx)
  simp only [c, l34sTerminalDepth, l34sTerminalWeight, Bool.false_eq_true, ite_false,
    ite_true, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← mul_sub]
  exact l34s_small_coefficient_expansion hx1 hε hwZ (a x) m

/-- CONDITIONAL on Theorem 4, Lemma 9 and the general Lemma 30 estimate.
All signed constant-cutoff terms satisfy display 5.1 uniformly in the depth.
The regrouped weights obey 3.1 and stay in range 5.5. P0069 pages 44 and 50. -/
theorem l34s_constant_terminal_estimates (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → ℕ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j < l34sTerminalDepth ε x, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x j q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x j q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (l34sTerminalWeight ε a false x j m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let w (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let Z (x : ℝ) := (Y x) ^ ε
  let e : ℝ := 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε
  let F (x : ℝ) (n : ℕ) := (n : ℝ) ≤ (Y x) ^ e
  let Q (j : ℕ) (x : ℝ) (d : ℕ) := d.primeFactors.card = j + 1 ∧
    (∀ p ∈ d.primeFactors, w x ≤ (p : ℝ) ∧ (p : ℝ) < Z x) ∧
    (∏ p ∈ d.primeFactors, p) = d ∧ (d : ℝ) < Z x
  let group (j : ℕ) (x : ℝ) (k : ℕ) :=
    ∑ n ∈ k.divisors, if F x n ∧ Q j x (k / n) then a x n else 0
  let b (j : ℕ) (x : ℝ) (k : ℕ) := (-1 : ℝ) ^ j * group j x k
  have hb : ∃ C : ℝ, ∀ j x k, |b j x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (|B| + 1) := by
    obtain ⟨C, hC⟩ := ha
    refine ⟨|C|, fun j x k => ?_⟩
    simpa only [b, group, Finset.filter_true, mul_ite, mul_one, mul_zero, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      l34s_gs30_bound (a x) (hC x) k (fun _ => True) (fun n => F x n ∧ Q j x (k / n))
  have hsupp : ∀ j x, 0 < x → ∀ k : ℕ, (Y x) ^ (e + ε) < (k : ℝ) → b j x k = 0 := by
    intro j x hx k hk
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun n hn => ite_eq_right_iff.mpr fun h => ?_
    have hd : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hn)).symm
    have hy0 : 0 < Y x := Real.rpow_pos_of_pos hx _
    have hlt : (k : ℝ) < (Y x) ^ (e + ε) := by
      rw [hd, Real.rpow_add hy0]
      exact (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left h.2.2.2.2 (Real.rpow_pos_of_pos hy0 _))
    exact (lt_asymm hk hlt).elim
  have he : e + ε = 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε := by dsimp [e]; ring
  rw [he] at hsupp
  have hEq (j : ℕ) (x : ℝ) (m : ℕ) :
      l34sTerminalWeight ε a false x j m =
        ∑ k ∈ m.divisors, b j x k * upperRough (m / k) (w x) := by
    change (-1 : ℝ) ^ j * ∑ n ∈ m.divisors.filter (F x), a x n *
        l34sChainSum (w x) (Z x) (fun _ r _ => upperRough r (w x)) (j + 1) 1 (m / n) (Z x) = _
    rw [l34s_chain_convolution (w x) (Z x) (j + 1) m (F x) (a x)
      (fun r => upperRough r (w x))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (-1 : ℝ) ^ j * (group j x k * upperRough (m / k) (w x)) =
      b j x k * upperRough (m / k) (w x)
    exact (mul_assoc _ _ _).symm
  dsimp only [w] at hEq
  obtain ⟨E, hE⟩ := l34L_lemma30_uniform_family h4 h9 hε hε8 b hb hsupp
  refine ⟨fun A x j q => E j A x q, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx j hj q hq1 hqQ => ?_⟩
  obtain ⟨hcard, henergy⟩ := hC x hx j q hq1 hqQ
  exact ⟨hcard, by simpa only [← hEq j x] using henergy⟩


/-- CONDITIONAL on Theorem 4, Lemma 9, the general Lemma 30 estimate and uniform
display 5.1 for the threshold-crossing terms. This is the small-prime estimate of
P0069 page 50 with the fixed-cutoff terms discharged. -/
theorem l34s_small_of_crossing_estimates (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcross : ∃ E : ℝ → ℝ → ℕ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j < l34sTerminalDepth ε x, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x j q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x j q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (l34sTerminalWeight ε a true x j m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine l34s_small_of_terminal_estimates hε hε8 a (fun crosses => ?_)
  cases crosses
  · exact l34s_constant_terminal_estimates h4 h9 hε hε8 a ha
  · exact hcross

/-- A crude count with one independent dyadic index per prime at the maximum depth
exceeds every fixed power of the logarithm. The depth count alone therefore cannot
control such a partition in the iteration on P0069 page 50. -/
theorem l34s_independent_dyadic_budget {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ A < Real.log x ^ (l34sTerminalDepth ε x : ℝ) := by
  have hc : 0 < (11 / 20 + ε) * ε := by positivity
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    Real.tendsto_log_atTop
  have hdepth := Filter.Tendsto.const_mul_atTop hc hroot
  filter_upwards [hdepth.eventually_gt_atTop A, Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with x hA hx
  exact Real.rpow_lt_rpow_of_exponent_lt hx (hA.trans_le (Nat.le_ceil _))

/-- At depth zero, the threshold-crossing contribution is exactly the two-prime
term of the first Buchstab split. P0069 page 50. -/
theorem l34s_first_crossing_coeff {ε x : ℝ} (hε : 0 < ε) (hx : 1 < x)
    (a : ℝ → ℕ → ℝ) (m : ℕ) :
    let Y : ℝ := x ^ (11 / 20 + ε)
    let w : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
    let Z : ℝ := Y ^ ε
    l34sTerminalWeight ε a true x 0 m =
      ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
          ∑ q ∈ (m / n / p).primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ∧ Z ≤ (p : ℝ) * (q : ℝ)),
            upperRough (m / n / p / q) (q : ℝ) := by
  intro Y w Z
  have hZ : 1 < Z := Real.one_lt_rpow (Real.one_lt_rpow hx (by linarith)) hε
  change ((-1 : ℝ) ^ 0 * ∑ n ∈ m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * l34sChainSum w Z (l34sStopped w Z) 1 1 (m / n) Z) = _
  simp only [pow_zero, one_mul, l34sChainSum, Nat.cast_one, hZ, ite_true]
  refine Finset.sum_congr rfl fun n _ => congrArg (fun r : ℝ => a x n * r) ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := (Finset.mem_filter.mp hp).2.2
  simp only [h, ite_true, l34sStopped, Nat.cast_mul, ← Finset.sum_filter, Finset.filter_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter]
  tauto


/-- In a continuing branch every new threshold-crossing prime product is below
the square of the threshold. This is the range on P0069 page 50. -/
theorem l34s_stopped_in_range (w Z : ℝ) (k n : ℕ) (z : ℝ)
    (hk : (k : ℝ) < Z) (hz : z ≤ Z) :
    l34sStopped w Z k n z =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ =>
        w ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ Z ≤ (k : ℝ) * (p : ℝ) ∧
          (k : ℝ) * (p : ℝ) < Z ^ 2),
        upperRough (n / p) p := by
  rw [l34sStopped, ← Finset.sum_filter, Finset.filter_filter]
  simp only [Nat.cast_mul]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, ⟨hw, hpz⟩, hl⟩
    have hZ : 0 < Z := lt_of_le_of_lt (Nat.cast_nonneg k) hk
    have hu : (k : ℝ) * (p : ℝ) < Z ^ 2 := by
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg p)).trans_lt
        (mul_lt_mul_of_pos_left (hpz.trans_le hz) hZ)
    exact ⟨hp, hw, hpz, hl, hu⟩
  · rintro ⟨hp, hw, hpz, hl, _⟩
    exact ⟨hp, ⟨hw, hpz⟩, hl⟩

/-- The three-prime term of the second Buchstab split is the crossing coefficient
at depth one, with that depth's sign removed. P0069 page 50. -/
theorem l34s_second_crossing_coeff {ε x : ℝ} (hε : 0 < ε) (hx : 1 < x)
    (a : ℝ → ℕ → ℝ) (m : ℕ) :
    let Y : ℝ := x ^ (11 / 20 + ε)
    let w : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
    let Z : ℝ := Y ^ ε
    (-l34sTerminalWeight ε a true x 1 m) =
      ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
          ∑ q ∈ (m / n / p).primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ∧ (p : ℝ) * (q : ℝ) < Z),
            ∑ r ∈ (m / n / p / q).primeFactors.filter
              (fun r : ℕ => w ≤ (r : ℝ) ∧ (r : ℝ) < (q : ℝ) ∧
                Z ≤ (p : ℝ) * (q : ℝ) * (r : ℝ)),
              upperRough (m / n / p / q / r) (r : ℝ) := by
  intro Y w Z
  have hZ : 1 < Z := Real.one_lt_rpow (Real.one_lt_rpow hx (by linarith)) hε
  change -((-1 : ℝ) ^ 1 * ∑ n ∈ m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * l34sChainSum w Z (l34sStopped w Z) 2 1 (m / n) Z) = _
  simp only [pow_one, neg_mul, one_mul, neg_neg, l34sChainSum, Nat.cast_one, hZ, ite_true]
  refine Finset.sum_congr rfl fun n _ => congrArg (fun s : ℝ => a x n * s) ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpZ := (Finset.mem_filter.mp hp).2.2
  simp only [hpZ, ite_true, Nat.cast_mul, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun q _ => ?_
  · ext q
    simp only [Finset.mem_filter]
    tauto
  · simp only [l34sStopped, Nat.cast_mul, ← Finset.sum_filter, Finset.filter_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter]
    tauto

end LeanLab.BHP1997.DecompC165d
