/-
P0069 pages 24 and 42. Uniform asymptotic for the final prime in a discarded C5 sum.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DQ517StrongPNTInput
import LeanLab.BHP1997.T131PrimeWindow861

namespace LeanLab.BHP1997.T131PrimeWindow866

open Filter
open scoped BigOperators

/-- P0069 pages 24 and 42. A stretched exponential error for psi also bounds theta
at the same scale. Prime powers contribute only an error of order the square root. -/
theorem theta_error_stretched (N : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ t : ℝ, X ≤ t →
      |Chebyshev.theta t - t| ≤ C * t * Real.exp (-N * Real.log t ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, X, hC, h⟩ := DQ517StrongPNTInput.psi_error_stretched N
  have hexp := DQ517StrongPNTInput.eventually_exp_sqrt_log_le
    (show (0 : ℝ) < 1 / 2 by norm_num) N
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨X', hX'⟩ := eventually_atTop.mp
    (hexp.and (eventually_ge_atTop (max X (Real.exp 1))))
  refine ⟨C + max B 0, X', add_nonneg hC (le_max_right _ _), fun t ht => ?_⟩
  obtain ⟨he, htX⟩ := hX' t ht
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le (le_trans (le_max_right _ _) htX)
  have hlog1 : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) htX)
  have hroot : Real.sqrt (Real.log t) ≤ Real.log t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ Real.log t by linarith)
        (show 0 ≤ Real.log t - 1 by linarith)]
  have hsmall : Real.sqrt t ≤ t * Real.exp (-N * Real.log t ^ (1 / 3 : ℝ)) := by
    calc
      Real.sqrt t = t * Real.exp (-(1 / 2) * Real.log t) := by
        rw [show -(1 / 2 : ℝ) * Real.log t = Real.log t * (-(1 / 2)) by ring,
          ← Real.rpow_def_of_pos ht0, Real.sqrt_eq_rpow, mul_comm t,
          ← Real.rpow_add_one ht0.ne']
        congr 1
        norm_num
      _ ≤ t * Real.exp (-(1 / 2) * Real.sqrt (Real.log t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht0.le
      _ ≤ t * Real.exp (-N * Real.log t ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left he ht0.le
  rw [show Chebyshev.theta t - t = (Chebyshev.psi t - t) -
    (Chebyshev.psi t - Chebyshev.theta t) by ring]
  calc
    _ ≤ |Chebyshev.psi t - t| + |Chebyshev.psi t - Chebyshev.theta t| := abs_sub _ _
    _ ≤ C * t * Real.exp (-N * Real.log t ^ (1 / 3 : ℝ)) + max B 0 * (t * Real.exp
          (-N * Real.log t ^ (1 / 3 : ℝ))) := by
      apply add_le_add (h t (le_trans (le_max_left _ _) htX))
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))]
      exact (hB t).trans (mul_le_mul (le_max_left _ _) hsmall
        (Real.sqrt_nonneg t) (le_max_right _ _))
    _ = _ := by ring

/-- P0069 pages 24 and 42. Transfer the endpoint theta error to the base scale.
The first and last factor bounds ensure that the moving endpoint has logarithm
at least a fixed positive multiple of the logarithm of the base. -/
theorem theta_error_scaled {a : ℝ} (ha : 0 < a) {N : ℝ} (hN : 0 < N) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ t : ℝ, x ^ a ≤ t →
      |Chebyshev.theta t - t| ≤ C * t * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, T, hC, hT⟩ := theta_error_stretched (N / a ^ (1 / 3 : ℝ))
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ha).eventually_ge_atTop T)
  refine ⟨C, max X 1, hC, fun x hx t ht => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hx0 a).trans_le ht
  have hlog : a * Real.log x ≤ Real.log t := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 a) ht
    rwa [Real.log_rpow hx0] at h
  have hpow : a ^ (1 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) ≤
      Real.log t ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow ha.le (Real.log_nonneg hx1)]
    exact Real.rpow_le_rpow (mul_nonneg ha.le (Real.log_nonneg hx1)) hlog (by norm_num)
  have hpa : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have hpow' := mul_le_mul_of_nonneg_left hpow (div_nonneg hN.le hpa.le)
  have he : Real.exp (-(N / a ^ (1 / 3 : ℝ)) * Real.log t ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hpa.ne'] at hpow'
    linarith
  exact (hT t ((hX x ((le_max_left _ _).trans hx)).trans ht)).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hC ht0.le))

/-- P0069 pages 24 and 42. In the window for the final prime, the strong theta
error gives a uniform prime count with every power of logarithmic saving. -/
theorem last_prime_window_error {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ u v : ℝ,
      x ^ a ≤ u → u ≤ v → v - u ≤ v * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - (v - u) / Real.log v| ≤
        C * v * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-A) := by
  obtain ⟨K, T, hK, hT⟩ := theta_error_scaled ha (show (0 : ℝ) < 6 by norm_num)
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 / 2 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 3 (by norm_num)).comp hroot
    have he := h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    simpa [Function.comp_def] using he
  have hsave : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ A * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * A) 3 (by norm_num)).comp hroot
    filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_nonneg hx1.le),
      show (1 / 3 : ℝ) * (3 * A) = A by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hsmall.and (hsave.and
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (Real.exp 1))))
  refine ⟨2 * K + 2, max (max T X) 2, by positivity, fun x hx u v hu huv hw => ?_⟩
  have hTX : max T X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  obtain ⟨hesmall, hesave, hxexp⟩ := hX x ((le_max_right _ _).trans hTX)
  let e := Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))
  have he0 : 0 < e := Real.exp_pos _
  have heL : e ≤ Real.log x ^ (-A) := by
    rw [Real.rpow_neg (Real.log_nonneg hx1.le), ← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hx1) _), mul_comm]
    exact hesave
  have hu1 : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) (hxexp.trans hu)
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (hxexp.trans hu)
  have hloguv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hlogv := hlogu.trans hloguv
  have hhalf : v / 2 ≤ u := by
    have h := hw.trans (mul_le_mul_of_nonneg_left hesmall hv0.le)
    linarith
  have hloggap : Real.log v - Real.log u ≤ 2 * e := by
    calc
      Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv0.ne' hu0.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      _ = (v - u) / u := by field_simp
      _ ≤ 2 * e := by
        apply (div_le_iff₀ hu0).2
        exact hw.trans (by nlinarith [mul_nonneg he0.le (show 0 ≤ u - v / 2 by linarith)])
  have hexp : Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) = e ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hθdiff : |Chebyshev.theta v - Chebyshev.theta u - (v - u)| ≤ 2 * K * v * e ^ 2 := by
    rw [show Chebyshev.theta v - Chebyshev.theta u - (v - u) =
      (Chebyshev.theta v - v) - (Chebyshev.theta u - u) by ring]
    have hup := hT x ((le_max_left _ _).trans hTX) v (hu.trans huv)
    have hlo := hT x ((le_max_left _ _).trans hTX) u hu
    rw [hexp] at hup hlo
    calc
      _ ≤ |Chebyshev.theta v - v| + |Chebyshev.theta u - u| := abs_sub _ _
      _ ≤ K * v * e ^ 2 + K * u * e ^ 2 := add_le_add hup hlo
      _ ≤ 2 * K * v * e ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hK) (sq_nonneg e)
        linarith
  refine (T131PrimeWindow861.prime_count_error_of_theta_window hu1 huv hθdiff).trans ?_
  have hnum : 0 ≤ (v - u) * (Real.log v - Real.log u) :=
    mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hloguv)
  have hden : 1 ≤ Real.log u * Real.log v := one_le_mul_of_one_le_of_one_le hlogu hlogv
  have hvar := (div_le_self hnum hden).trans
    (mul_le_mul hw hloggap (sub_nonneg.mpr hloguv) (mul_nonneg hv0.le he0.le))
  have herr := div_le_self (show 0 ≤ 2 * K * v * e ^ 2 by positivity) hlogu
  calc
    _ ≤ 2 * K * v * e ^ 2 + (v * e) * (2 * e) := add_le_add herr hvar
    _ = (2 * K + 2) * v * e * e := by ring
    _ ≤ (2 * K + 2) * v * e * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left heL (by positivity)

/-- P0069 page 42. The error for reciprocal prime mass in an exponent box
is controlled by the endpoint theta error and the variation of the weight. -/
theorem prime_reciprocal_cell_error {u v E : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hθ : |Chebyshev.theta v - Chebyshev.theta u - (v - u)| ≤ E) :
    |(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      (Real.log (Real.log v) - Real.log (Real.log u))| ≤
      E / (u * Real.log u) +
        (v - u) * (1 / (u * Real.log u) - 1 / (v * Real.log v)) := by
  classical
  let S := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
  let theta := ∑ p ∈ S, Real.log (p : ℝ)
  let weight := ∑ p ∈ S, (1 : ℝ) / p
  let lo := 1 / (v * Real.log v)
  let hi := 1 / (u * Real.log u)
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hv0 := hu0.trans_le huv
  have hlu : 0 < Real.log u := Real.log_pos hu
  have hlv : 0 < Real.log v := Real.log_pos (hu.trans_le huv)
  have hlo : 0 ≤ lo := by positivity
  have hhi : 0 ≤ hi := by positivity
  have hlohi : lo ≤ hi := one_div_le_one_div_of_le (mul_pos hu0 hlu)
    (mul_le_mul huv (Real.log_le_log hu0 huv) hlu.le hv0.le)
  have hnorm : ∀ p ∈ S, u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
    intro p hp
    obtain ⟨hpu, hpv⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨Nat.lt_of_floor_lt hpu, (Nat.cast_le.mpr hpv).trans (Nat.floor_le hv0.le)⟩
  have hpweight (p : ℕ) (hp : p ∈ S) :
      lo * Real.log p ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ hi * Real.log p := by
    obtain ⟨hpu, hpv⟩ := hnorm p hp
    have hp0 := hu0.trans hpu
    have hpL := Real.log_pos (hu.trans hpu)
    have he : 1 / ((p : ℝ) * Real.log p) * Real.log p = 1 / p := by
      field_simp
    rw [← he]
    constructor
    · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (mul_pos hp0 hpL)
        (mul_le_mul hpv (Real.log_le_log hp0 hpv) hpL.le hv0.le)) hpL.le
    · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (mul_pos hu0 hlu)
        (mul_le_mul hpu.le (Real.log_le_log hu0 hpu.le) hlu.le hp0.le)) hpL.le
  have hWlo : lo * theta ≤ weight := by
    change lo * (∑ p ∈ S, Real.log (p : ℝ)) ≤ weight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (hpweight p hp).1
  have hWhi : weight ≤ hi * theta := by
    change weight ≤ hi * (∑ p ∈ S, Real.log (p : ℝ))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (hpweight p hp).2
  have htotal : theta = Chebyshev.theta v - Chebyshev.theta u := by
    simp only [theta, S, Chebyshev.theta, Finset.sum_filter]
    have hsplit := Finset.sum_Ioc_consecutive
      (fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0)
      (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
    linarith
  have hlog_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (b - a) / b ≤ Real.log b - Real.log a ∧
        Real.log b - Real.log a ≤ (b - a) / a := by
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hl hh
    rw [inv_div] at hl
    constructor
    · calc
        (b - a) / b = 1 - a / b := by field_simp
        _ ≤ _ := hl
    · calc
        _ ≤ b / a - 1 := hh
        _ = (b - a) / a := by field_simp
  obtain ⟨hdlo, hdhi⟩ := hlog_ratio hu0 hv0
  obtain ⟨hllo, hlhi⟩ := hlog_ratio hlu hlv
  have hmainlo : lo * (v - u) ≤ Real.log (Real.log v) - Real.log (Real.log u) := by
    calc
      lo * (v - u) = (v - u) / v / Real.log v := by dsimp [lo]; ring
      _ ≤ (Real.log v - Real.log u) / Real.log v :=
        div_le_div_of_nonneg_right hdlo hlv.le
      _ ≤ _ := hllo
  have hmainhi : Real.log (Real.log v) - Real.log (Real.log u) ≤ hi * (v - u) := by
    calc
      _ ≤ (Real.log v - Real.log u) / Real.log u := hlhi
      _ ≤ (v - u) / u / Real.log u := div_le_div_of_nonneg_right hdhi hlu.le
      _ = hi * (v - u) := by dsimp [hi]; ring
  have hE := (abs_nonneg _).trans hθ
  rw [← htotal] at hθ
  obtain ⟨hθlo, hθhi⟩ := abs_le.mp hθ
  have hlow := (mul_le_mul_of_nonneg_left
    (show v - u - E ≤ theta by linarith) hlo).trans hWlo
  have hupp := hWhi.trans (mul_le_mul_of_nonneg_left
    (show theta ≤ v - u + E by linarith) hhi)
  have hE' := mul_le_mul_of_nonneg_right hlohi hE
  change |weight - _| ≤ _
  rw [show E / (u * Real.log u) = hi * E by dsimp [hi]; ring]
  change |weight - _| ≤ hi * E + (v - u) * (hi - lo)
  rw [abs_le]
  constructor <;> linarith

/-- P0069 page 42. On short exponent intervals, the reciprocal-prime mass
approximates the log-ratio increment. The error separates the prime number
theorem term and the quadratic variation in the exponent mesh. -/
theorem prime_reciprocal_exponent_cell_error {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ a b : ℝ,
      a₀ ≤ a → a ≤ b → (b - a) * Real.log x ≤ 1 →
      |(∑ p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        (Real.log b - Real.log a)| ≤
        C * (Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) + (b - a) ^ 2 * Real.log x) := by
  obtain ⟨K, T, hK, hT⟩ := theta_error_scaled ha₀ (show (0 : ℝ) < 3 by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha₀).eventually_ge_atTop (Real.exp 1))
  refine ⟨6 * K + 12 / a₀, max (max T X) 2, by positivity, ?_⟩
  intro x hx a b ha hab hmesh
  have hTX : max T X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  have hx0 := zero_lt_one.trans hx1
  let L := Real.log x
  let d := b - a
  let u := x ^ a
  let v := x ^ b
  let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  have hL : 0 < L := Real.log_pos hx1
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have he : 0 ≤ e := (Real.exp_pos _).le
  have haux : x ^ a₀ ≤ u := Real.rpow_le_rpow_of_exponent_le hx1.le ha
  have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hx1.le hab
  have hexpu : Real.exp 1 ≤ u := (hX x ((le_max_right _ _).trans hTX)).trans haux
  have hu1 : 1 < u := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hexpu
  have hu0 := zero_lt_one.trans hu1
  have hv0 := hu0.trans_le huv
  have hlu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hexpu
  have hlu0 : 0 < Real.log u := by linarith
  have huvlog := Real.log_le_log hu0 huv
  have hlv := hlu.trans huvlog
  have hlv0 : 0 < Real.log v := by linarith
  have heLogu : Real.log u = a * L := Real.log_rpow hx0 a
  have heLogv : Real.log v = b * L := Real.log_rpow hx0 b
  have hLlo : a₀ * L ≤ Real.log u := by
    rw [heLogu]
    exact mul_le_mul_of_nonneg_right ha hL.le
  have hratio : v / u = Real.exp (d * L) := by
    dsimp only [u, v]
    rw [← Real.rpow_sub hx0, Real.rpow_def_of_pos hx0]
    congr 1
    exact mul_comm _ _
  have hmesh' : d * L ≤ 1 := hmesh
  have hdexp : Real.exp (d * L) ≤ 3 :=
    (Real.exp_le_exp.mpr hmesh').trans
      Real.exp_one_lt_three.le
  have hrel : (v - u) / u ≤ 3 * (d * L) := by
    have h := Real.add_one_le_exp (-(d * L))
    have hp : 0 < Real.exp (d * L) := Real.exp_pos _
    rw [Real.exp_neg, ← one_div, le_div_iff₀ hp] at h
    calc
      (v - u) / u = v / u - 1 := by field_simp
      _ = Real.exp (d * L) - 1 := by rw [hratio]
      _ ≤ (d * L) * Real.exp (d * L) := by linarith
      _ ≤ 3 * (d * L) := by
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left hdexp (mul_nonneg hd hL.le)
  have hratio' : v ≤ 3 * u := (div_le_iff₀ hu0).mp (hratio.trans_le hdexp)
  have hθdiff : |Chebyshev.theta v - Chebyshev.theta u - (v - u)| ≤ 2 * K * v * e := by
    rw [show Chebyshev.theta v - Chebyshev.theta u - (v - u) =
      (Chebyshev.theta v - v) - (Chebyshev.theta u - u) by ring]
    have hX' := (le_max_left _ _).trans hTX
    calc
      _ ≤ |Chebyshev.theta v - v| + |Chebyshev.theta u - u| := abs_sub _ _
      _ ≤ K * v * e + K * u * e := add_le_add
        (hT x hX' v (haux.trans huv)) (hT x hX' u haux)
      _ ≤ 2 * K * v * e := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hK) he
        linarith
  have hlogdiff : Real.log (Real.log v) - Real.log (Real.log u) =
      Real.log b - Real.log a := by
    have ha0 := ha₀.trans_le ha
    have hb0 := ha0.trans_le hab
    rw [heLogv, heLogu, Real.log_mul hb0.ne' hL.ne', Real.log_mul ha0.ne' hL.ne']
    ring
  have hmass : (v - u) / (u * Real.log u) ≤ 3 / a₀ * d := by
    calc
      _ = ((v - u) / u) / Real.log u := by ring
      _ ≤ (3 * (d * L)) / Real.log u := div_le_div_of_nonneg_right hrel hlu0.le
      _ ≤ (3 * (d * L)) / (a₀ * L) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha₀ hL) hLlo
      _ = _ := by field_simp
  have hwidth : (v - u) / v ≤ 3 * (d * L) :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hu0 huv).trans hrel
  have hlogwidth : (Real.log v - Real.log u) / Real.log v ≤ d * L := by
    have heq : Real.log v - Real.log u = d * L := by rw [heLogv, heLogu]; dsimp [d]; ring
    rw [heq]
    exact div_le_self (mul_nonneg hd hL.le) hlv
  have hweightvar :
      (u * Real.log u) * (1 / (u * Real.log u) - 1 / (v * Real.log v)) ≤ 4 * (d * L) := by
    have hid : (u * Real.log u) * (1 / (u * Real.log u) - 1 / (v * Real.log v)) =
        (v - u) / v + (u / v) * ((Real.log v - Real.log u) / Real.log v) := by
      field_simp
      ring
    rw [hid]
    have hf : u / v ≤ 1 := (div_le_one hv0).mpr huv
    have h := hwidth
    have hh := mul_le_mul hf hlogwidth (div_nonneg (sub_nonneg.mpr huvlog) hlv0.le) (by norm_num)
    linarith
  have hvar : (v - u) * (1 / (u * Real.log u) - 1 / (v * Real.log v)) ≤
      (12 / a₀) * (d ^ 2 * L) := by
    calc
      _ = ((v - u) / (u * Real.log u)) *
          ((u * Real.log u) * (1 / (u * Real.log u) - 1 / (v * Real.log v))) := by field_simp
      _ ≤ ((v - u) / (u * Real.log u)) * (4 * (d * L)) :=
        mul_le_mul_of_nonneg_left hweightvar (by positivity)
      _ ≤ (3 / a₀ * d) * (4 * (d * L)) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by ring
  have herr : (2 * K * v * e) / (u * Real.log u) ≤ 6 * K * e := by
    calc
      _ = (2 * K * e * (v / u)) / Real.log u := by ring
      _ ≤ 2 * K * e * (v / u) := div_le_self (by positivity) hlu
      _ ≤ 2 * K * e * 3 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hu0).mpr hratio') (by positivity)
      _ = _ := by ring
  have hcell := prime_reciprocal_cell_error hu1 huv hθdiff
  rw [hlogdiff] at hcell
  refine hcell.trans ((add_le_add herr hvar).trans ?_)
  change 6 * K * e + 12 / a₀ * (d ^ 2 * L) ≤ (6 * K + 12 / a₀) * (e + d ^ 2 * L)
  nlinarith [mul_nonneg (show 0 ≤ 6 * K by positivity) (show 0 ≤ d ^ 2 * L by positivity),
    mul_nonneg (show 0 ≤ 12 / a₀ by positivity) he]


end LeanLab.BHP1997.T131PrimeWindow866
