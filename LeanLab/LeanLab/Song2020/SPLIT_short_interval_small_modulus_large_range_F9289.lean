/-
Split of the large subrange estimate in `LeanLab.Song2020.DecompF9289`.

The large subrange `N / log N ≤ A ≤ N` is separated into three
logarithmically scaled subranges of the short interval length `A`:
`N / log N ≤ A ≤ N / (log N)^{1/2}`,
`N / (log N)^{1/2} ≤ A ≤ N / (log N)^{1/4}`, and
`N / (log N)^{1/4} ≤ A ≤ N`.  Each leaf is one subrange estimate, and the
assembly splits an arbitrary admissible `A` into the three cases.

Binary Goldbach is open.
-/
import LeanLab.Song2020.SPLIT_short_interval_small_modulus_estimate_F9289
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

namespace LeanLab.Song2020.DecompF9289

open LeanLab.Song2020
open LeanLab.Song2020.State1562
open LeanLab.Zhan1991

noncomputable section

private lemma ee_add_v7n4b (x y : ℝ) : ee (x + y) = ee x * ee y := by
  simp only [ee, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ee_norm_v7n4b (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma ee_nat_mul_v7n4b (k : ℕ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  induction k with
  | zero => simp [ee]
  | succ k ih =>
      have h : ((Nat.succ k : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [h, ee_add_v7n4b, ih, pow_succ]

private lemma ee_sub_one_norm_ge_v7n4b (lam : ℝ) (hlam : |lam| ≤ 1 / 2) :
    4 * |lam| ≤ ‖ee lam - 1‖ := by
  have hpi : |Real.pi * lam| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, abs_nonneg lam]
  have hsin := Real.mul_abs_le_abs_sin hpi
  have hsin2 : 2 * |lam| ≤ |Real.sin (Real.pi * lam)| := by
    have heq : 2 / Real.pi * |Real.pi * lam| = 2 * |lam| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    linarith
  have hexp : ‖Complex.exp (Complex.I * (2 * Real.pi * lam : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * lam)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have harg : (2 * Real.pi * lam : ℝ) / 2 = Real.pi * lam := by ring
    rw [harg, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hee : ee lam - 1 = Complex.exp (Complex.I * (2 * Real.pi * lam : ℝ)) - 1 := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [hee, hexp]
  linarith

private lemma geom_sum_bound_v7n4b (lam : ℝ) (h0 : 0 < |lam|) (hlam : |lam| ≤ 1 / 2)
    (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M N, ee ((n : ℝ) * lam)‖ ≤ 1 / (2 * |lam|) := by
  by_cases hMN : M < N
  · have hfactor : ∑ n ∈ Finset.Ioc M N, ee ((n : ℝ) * lam) =
        ee (((M + 1 : ℕ) : ℝ) * lam) * ∑ k ∈ Finset.range (N - M), (ee lam) ^ k := by
      have hset : Finset.Ioc M N = Finset.Ico (M + 1) (N + 1) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_Ico_eq_sum_range]
      have hNM : N + 1 - (M + 1) = N - M := by omega
      rw [hNM, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hterm : (((M + 1) + k : ℕ) : ℝ) * lam =
          ((M + 1 : ℕ) : ℝ) * lam + (k : ℝ) * lam := by push_cast; ring
      rw [hterm, ee_add_v7n4b, ee_nat_mul_v7n4b (M + 1) lam, ee_nat_mul_v7n4b k lam]
    have hgeom : (∑ k ∈ Finset.range (N - M), (ee lam) ^ k) * (1 - ee lam) =
        1 - (ee lam) ^ (N - M) := by
      simpa using geom_sum_mul_neg (ee lam) (N - M)
    have hnorm1 : ‖1 - ee lam‖ ≠ 0 := by
      have hge := ee_sub_one_norm_ge_v7n4b lam hlam
      have : 0 < ‖1 - ee lam‖ := lt_of_lt_of_le (by linarith : 0 < 4 * |lam|)
        (by simpa [norm_sub_rev] using hge)
      exact this.ne'
    have hlower : 4 * |lam| ≤ ‖1 - ee lam‖ := by
      have := ee_sub_one_norm_ge_v7n4b lam hlam
      simpa [norm_sub_rev] using this
    have hsumle : ‖∑ k ∈ Finset.range (N - M), (ee lam) ^ k‖ ≤ 2 / ‖1 - ee lam‖ := by
      have hmul : ‖(∑ k ∈ Finset.range (N - M), (ee lam) ^ k) * (1 - ee lam)‖ ≤ 2 := by
        rw [hgeom]
        calc ‖1 - (ee lam) ^ (N - M)‖ ≤ ‖1‖ + ‖(ee lam) ^ (N - M)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [norm_one, norm_pow, ee_norm_v7n4b, one_pow]
          _ = 2 := by norm_num
      have hdiv : ‖∑ k ∈ Finset.range (N - M), (ee lam) ^ k‖ =
          ‖(∑ k ∈ Finset.range (N - M), (ee lam) ^ k) * (1 - ee lam)‖ / ‖1 - ee lam‖ := by
        rw [norm_mul]
        field_simp [hnorm1]
      rw [hdiv]
      exact div_le_div_of_nonneg_right hmul (norm_nonneg _)
    rw [hfactor, norm_mul, ee_norm_v7n4b, one_mul]
    calc ‖∑ k ∈ Finset.range (N - M), (ee lam) ^ k‖ ≤ 2 / ‖1 - ee lam‖ := hsumle
      _ ≤ 2 / (4 * |lam|) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hlower
      _ = 1 / (2 * |lam|) := by field_simp; ring
  · have hle : N ≤ M := by omega
    have hempty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

private lemma prefix_psi_v7n4b (q l n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (if i % q = l % q then (ArithmeticFunction.vonMangoldt i : ℂ) else 0))
      = ((HeathBrown1985.psi (n : ℝ) q l : ℝ) : ℂ) := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (if 0 % q = l % q then (ArithmeticFunction.vonMangoldt 0 : ℂ) else 0) = 0 := by
    simp
  rw [hset, Finset.sum_insert (by simp), h0, zero_add]
  unfold HeathBrown1985.psi
  rw [Nat.floor_natCast, ← Finset.sum_filter, Complex.ofReal_sum]

private lemma abel_linear_v7n4b (f : ℕ → ℂ) (M N : ℕ) (hMN : M < N) :
    f N * (N : ℂ) - f (M + 1) * (M : ℂ) -
        ∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) * (i : ℂ)
      = ∑ n ∈ Finset.Ioc M N, f n := by
  have hle : M + 1 ≤ N := by omega
  induction N, hle using Nat.le_induction with
  | base =>
      have hempty : Finset.Ioc M (M + 1 - 1) = ∅ := by
        rw [Nat.add_sub_cancel, Finset.Ioc_self]
      have hsingle : Finset.Ioc M (M + 1) = {M + 1} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hempty, Finset.sum_empty, sub_zero, hsingle, Finset.sum_singleton]
      push_cast
      ring
  | succ n hn ih =>
      have hMn : M < n := by omega
      have h1 : Finset.Ioc M (n + 1 - 1) = Finset.Ioc M ((n - 1) + 1) := by
        rw [show n + 1 - 1 = n by omega, show (n - 1) + 1 = n by omega]
      rw [h1, Finset.sum_Ioc_succ_top (by omega : M ≤ n - 1),
        Finset.sum_Ioc_succ_top (by omega : M ≤ n), ← ih hMn]
      have h6 : n - 1 + 1 + 1 = n + 1 := by omega
      have h7 : n - 1 + 1 = n := by omega
      rw [h6, h7]
      push_cast
      ring

private lemma abel_prefix_decomp_v7n4b (f g : ℕ → ℂ) (c : ℂ) (E : ℕ → ℂ) (M N : ℕ)
    (hMN : M < N)
    (hprefix : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), g i) = (n : ℂ) * c + E n) :
    ∑ n ∈ Finset.Ioc M N, g n * f n =
      c * (∑ n ∈ Finset.Ioc M N, f n) +
        (E N * f N - E M * f (M + 1) -
          ∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)) := by
  have hparts := Finset.sum_Ioc_by_parts (R := ℂ) (M := ℂ) (f := f) (g := g) hMN
  have hcomm : (∑ i ∈ Finset.Ioc M N, f i • g i) =
      ∑ i ∈ Finset.Ioc M N, g i * f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul, mul_comm]
  rw [hcomm] at hparts
  rw [hparts]
  simp_rw [hprefix, smul_eq_mul]
  have hexpand : ∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) * ((i : ℂ) * c + E i) =
      c * (∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) * (i : ℂ)) +
        ∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hexpand, ← abel_linear_v7n4b f M N hMN]
  ring

private lemma coprime_mod_v7n4b (n q : ℕ) : Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm n q, Nat.gcd_rec q n]

private lemma shortWin_eq_Ioc_v7n4b (N : ℕ) (A : ℝ) (hA0 : 0 ≤ (N : ℝ) - A) :
    shortWin N A = Finset.Ioc ⌊(N : ℝ) - A⌋₊ N := by
  unfold shortWin
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, hN⟩, hgt⟩
    exact ⟨(Nat.floor_lt hA0).mpr hgt, hN⟩
  · rintro ⟨hM, hN⟩
    refine ⟨⟨?_, hN⟩, (Nat.floor_lt hA0).mp hM⟩
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hM
    omega

private lemma card_reducedResidues_v7n4b (q : ℕ) :
    ((Finset.range q).filter (fun l => Nat.Coprime l q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime q]
  congr 1
  ext l
  simp [Nat.coprime_comm]

private lemma heath_psi_le_chebyshev_v7n4b (x : ℝ) (q l : ℕ) :
    HeathBrown1985.psi x q l ≤ Chebyshev.psi x := by
  unfold HeathBrown1985.psi Chebyshev.psi
  have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact (Finset.mem_filter.mp hn).1
  · intro n hn _
    exact ArithmeticFunction.vonMangoldt_nonneg

private lemma heath_psi_nonneg_v7n4b (x : ℝ) (q l : ℕ) :
    0 ≤ HeathBrown1985.psi x q l := by
  unfold HeathBrown1985.psi
  exact Finset.sum_nonneg fun n hn => ArithmeticFunction.vonMangoldt_nonneg

private lemma heath_psi_abs_sub_lin_v7n4b (x : ℝ) (q l : ℕ) (hq : 1 ≤ q) (hx : 0 ≤ x) :
    |HeathBrown1985.psi x q l - x / (Nat.totient q : ℝ)| ≤
      (Real.log 4 + 5) * x := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC0 : 0 ≤ Real.log 4 + 5 := by linarith
  have hpsi0 := heath_psi_nonneg_v7n4b x q l
  have hpsi_le := heath_psi_le_chebyshev_v7n4b x q l
  have hcheb : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
    Chebyshev.psi_le_const_mul_self hx
  have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
  have hdiv_nonneg : 0 ≤ x / (Nat.totient q : ℝ) := div_nonneg hx hφpos.le
  have hdiv_le : x / (Nat.totient q : ℝ) ≤ x := by
    rw [div_le_iff₀ hφpos]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma eventually_log_rpow_le_rpow_v7n4b {r s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ r ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog r),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) s)] at hx
  simpa using hx

private lemma eventually_log_rpow_le_log_div_v7n4b {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * (Real.log x) ^ a ≤ Real.log x / 2 := by
  have hneg : 0 < 1 - a := by linarith
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (-(1 - a))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hneg).comp Real.tendsto_log_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ (-(1 - a)) < 1 / 4 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : (Real.log x) ^ a = Real.log x * (Real.log x) ^ (-(1 - a)) := by
    calc (Real.log x) ^ a = (Real.log x) ^ ((1 : ℝ) + (-(1 - a))) := by congr 1; ring
      _ = (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-(1 - a)) := Real.rpow_add hlogpos _ _
      _ = _ := by rw [Real.rpow_one]
  have hlt := mul_lt_mul_of_pos_left hx hlogpos
  linarith

private lemma eventually_exp_neg_log_rpow_mul_log_rpow_le_one_v7n4b
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-a * (Real.log x) ^ b) * (Real.log x) ^ k ≤ 1 := by
  have htend : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ b) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (k / b) * Real.exp (-a * x)) Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / b) a ha
  have hcomp := hlim.comp htend
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      ((Real.log x) ^ b) ^ (k / b) * Real.exp (-a * (Real.log x) ^ b) < 1 :=
    hcomp.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : ((Real.log x) ^ b) ^ (k / b) = (Real.log x) ^ k := by
    rw [← Real.rpow_mul hlogpos.le]
    congr 1
    field_simp [hb.ne']
  rw [hpow] at hx
  rw [mul_comm]
  exact le_of_lt hx

private lemma sqrt_log_rpow_v7n4b {L a : ℝ} (hL : 0 ≤ L) :
    Real.sqrt (L ^ a) = L ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  congr 1
  ring

private lemma ee_int_v7n4b (z : ℤ) : ee (z : ℝ) = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((z : ℝ) : ℂ) =
      (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma ee_phase_factor_v7n4b (a : ℤ) (q : ℕ) (hq : 0 < q) (n l : ℕ)
    (hlq : l < q) (hnl : n % q = l) (lam : ℝ) :
    ee ((n : ℝ) * ((a : ℝ) / (q : ℝ) + lam))
      = ee ((l : ℝ) * ((a : ℝ) / (q : ℝ))) * ee ((n : ℝ) * lam) := by
  have hn_eq : (n : ℝ) = (l : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
    have h := Nat.mod_add_div n q
    have hcast : ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast h
    rw [hnl] at hcast
    linarith
  have hfirst : (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
      (l : ℝ) * ((a : ℝ) / (q : ℝ)) + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hcast : ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) =
        ((n / q : ℕ) : ℝ) * (a : ℝ) := by rw [Int.cast_mul, Int.cast_natCast]
    rw [hcast, hn_eq]
    field_simp [hqne]
  have harg : (n : ℝ) * ((a : ℝ) / (q : ℝ) + lam)
      = (l : ℝ) * ((a : ℝ) / (q : ℝ)) +
          ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) + (n : ℝ) * lam := by
    rw [mul_add, hfirst]
  rw [harg, ee_add_v7n4b, ee_add_v7n4b, ee_int_v7n4b, mul_one]

private lemma eventually_log_rpow_two_le_v7n4b (r : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * (Real.log x) ^ r ≤ x := by
  have h := eventually_log_rpow_le_rpow_v7n4b (r := r) (s := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (4 : ℝ)] with x hx hx4
  have hxpos : 0 < x := by linarith
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  have hsle : Real.sqrt x ≤ x / 2 := by nlinarith
  have hEq : x ^ ((1 : ℝ) / 2) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  linarith

private lemma tau_lower_v7n4b {A N L c1 : ℝ} (hN : 0 < N) (hL : 0 < L) (hA : 0 < A)
    (hAge : N / L ≤ A) :
    N * L ^ (-(c1 + 2)) ≤ A ^ 2 / N * L ^ (-c1) := by
  have hdivnonneg : 0 ≤ N / L := (div_pos hN hL).le
  have hA2 : (N / L) ^ 2 ≤ A ^ 2 := by
    exact pow_le_pow_left₀ hdivnonneg hAge 2
  have h1 : (N / L) ^ 2 / N ≤ A ^ 2 / N := div_le_div_of_nonneg_right hA2 hN.le
  have hLpow : 0 < L ^ (-c1) := Real.rpow_pos_of_pos hL _
  have h2 : (N / L) ^ 2 / N * L ^ (-c1) ≤ A ^ 2 / N * L ^ (-c1) :=
    mul_le_mul_of_nonneg_right h1 hLpow.le
  have hrel : L ^ (-c1) = L ^ (-(c1 + 2)) * L ^ (2 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hL2 : L ^ (2 : ℝ) = L ^ (2 : ℕ) := Real.rpow_natCast L 2
  have heq : (N / L) ^ 2 / N * L ^ (-c1) = N * L ^ (-(c1 + 2)) := by
    rw [hrel, hL2]
    field_simp [hN.ne', hL.ne']
  rw [heq] at h2
  exact h2

private lemma psi_sw_bound_v7n4b
    (q l : ℕ) (hq : 1 ≤ q) (hl : Nat.Coprime l q)
    (Aexp cSW KSW : ℝ)
    (hSW : ∀ x : ℝ, 2 ≤ x → ∀ k j : ℕ, 1 ≤ k → Nat.Coprime j k →
      (k : ℝ) ≤ Real.log x ^ Aexp →
      |HeathBrown1985.psi x k j - x / (Nat.totient k : ℝ)| ≤
        KSW * x * Real.exp (-cSW * Real.sqrt (Real.log x)))
    (x : ℝ) (hx2 : 2 ≤ x) (hxmod : (q : ℝ) ≤ Real.log x ^ Aexp) :
    ‖((HeathBrown1985.psi x q l : ℝ) : ℂ) -
        (x : ℂ) * (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤
      |KSW| * x * Real.exp (-cSW * Real.sqrt (Real.log x)) := by
  have h := hSW x hx2 q l hq hl hxmod
  have hcast : (x : ℂ) * (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ) =
      ((x / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
  rw [hcast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hx0 : 0 ≤ x := by linarith
  have hexp : 0 ≤ Real.exp (-cSW * Real.sqrt (Real.log x)) := Real.exp_pos _ |>.le
  calc |HeathBrown1985.psi x q l - x / (Nat.totient q : ℝ)|
      ≤ KSW * x * Real.exp (-cSW * Real.sqrt (Real.log x)) := h
    _ ≤ |KSW| * x * Real.exp (-cSW * Real.sqrt (Real.log x)) := by
        have hK : KSW ≤ |KSW| := le_abs_self KSW
        have h1 : KSW * x ≤ |KSW| * x := mul_le_mul_of_nonneg_right hK hx0
        exact mul_le_mul_of_nonneg_right h1 hexp

private lemma psi_error_norm_le_lin_v7n4b (q l n : ℕ) (hq : 1 ≤ q) :
    ‖((HeathBrown1985.psi (n : ℝ) q l : ℝ) : ℂ) -
        ((n : ℝ) : ℂ) * (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤
      (Real.log 4 + 5) * (n : ℝ) := by
  have hcast : ((n : ℝ) : ℂ) * (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ) =
      (((n : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
  rw [hcast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact heath_psi_abs_sub_lin_v7n4b (n : ℝ) q l hq (Nat.cast_nonneg n)

private lemma phase_diff_bound_v7n4b (lam : ℝ) (n : ℕ) :
    ‖ee (((n + 1 : ℕ) : ℝ) * lam) - ee ((n : ℝ) * lam)‖ ≤ 2 * Real.pi * |lam| := by
  have harg : (((n + 1 : ℕ) : ℝ) * lam) = (n : ℝ) * lam + lam := by push_cast; ring
  rw [harg, ee_add_v7n4b]
  have hfac : ee ((n : ℝ) * lam) * ee lam - ee ((n : ℝ) * lam) =
      ee ((n : ℝ) * lam) * (ee lam - 1) := by ring
  rw [hfac, norm_mul, ee_norm_v7n4b, one_mul]
  have heq : ee lam - 1 =
      Complex.exp (Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ)) - 1 := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [heq]
  have hbound := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * lam)
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, mul_assoc, mul_comm, mul_left_comm] using hbound

private lemma fiber_sum_bound_v7n4b
    (q l M N : ℕ) (lam : ℝ) (hq : 1 ≤ q) (hMN : M < N)
    (cφ : ℂ) (E : ℕ → ℂ) (geo : ℂ) (bN bM bS cphi : ℝ)
    (hprefix : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
        (if i % q = l % q then (ArithmeticFunction.vonMangoldt i : ℂ) else 0)) =
      (n : ℂ) * cφ + E n)
    (hcφ : cφ = (((cphi : ℝ)⁻¹ : ℝ) : ℂ)) (hphi : 0 < cphi)
    (hgeo : geo = ∑ n ∈ Finset.Ioc M N, ee ((n : ℝ) * lam))
    (hEN : ‖E N‖ ≤ bN) (hEM : ‖E M‖ ≤ bM)
    (hEsum : ∑ i ∈ Finset.Ioc M (N - 1), ‖E i‖ ≤ bS) :
    ‖∑ n ∈ (Finset.Ioc M N).filter (fun n => n % q = l % q),
        ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * lam))‖ ≤
      (1 / cphi) * ‖geo‖ + bN + bM + 2 * Real.pi * |lam| * bS := by
  let f : ℕ → ℂ := fun n => ee ((n : ℝ) * lam)
  let g : ℕ → ℂ := fun n => if n % q = l % q then
    (ArithmeticFunction.vonMangoldt n : ℂ) else 0
  have hfilter : ∑ n ∈ (Finset.Ioc M N).filter (fun n => n % q = l % q),
        ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * lam)) =
      ∑ n ∈ Finset.Ioc M N, g n * f n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n % q = l % q <;> simp [g, f, h]
  rw [hfilter]
  have habel := abel_prefix_decomp_v7n4b f g cφ E M N hMN hprefix
  have hgeo' : ∑ n ∈ Finset.Ioc M N, f n = geo := by
    dsimp [f]
    exact hgeo.symm
  rw [habel, hgeo']
  have hcφnorm : ‖cφ‖ = 1 / cphi := by
    rw [hcφ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hphi), one_div]
  have htri : ‖cφ * geo + (E N * f N - E M * f (M + 1) -
        ∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i))‖ ≤
      ‖cφ‖ * ‖geo‖ + (‖E N * f N‖ + ‖E M * f (M + 1)‖ +
        ‖∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖) := by
    calc ‖cφ * geo + (E N * f N - E M * f (M + 1) -
          ∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i))‖
        ≤ ‖cφ * geo‖ + ‖E N * f N - E M * f (M + 1) -
          ∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖ := norm_add_le _ _
      _ ≤ ‖cφ * geo‖ + (‖E N * f N - E M * f (M + 1)‖ +
          ‖∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖cφ‖ * ‖geo‖ + ((‖E N * f N‖ + ‖E M * f (M + 1)‖) +
          ‖∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖) := by
          rw [norm_mul]
          gcongr
          exact norm_sub_le _ _
      _ = _ := by ring
  have hfN : ‖f N‖ = 1 := by dsimp [f]; exact ee_norm_v7n4b _
  have hfM : ‖f (M + 1)‖ = 1 := by dsimp [f]; exact ee_norm_v7n4b _
  have hENf : ‖E N * f N‖ ≤ bN := by
    rw [norm_mul, hfN, mul_one]; exact hEN
  have hEMf : ‖E M * f (M + 1)‖ ≤ bM := by
    rw [norm_mul, hfM, mul_one]; exact hEM
  have hsumdiff : ‖∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖ ≤
      2 * Real.pi * |lam| * bS := by
    have hC0 : 0 ≤ 2 * Real.pi * |lam| := by positivity
    calc ‖∑ i ∈ Finset.Ioc M (N - 1), E i * (f (i + 1) - f i)‖
        ≤ ∑ i ∈ Finset.Ioc M (N - 1), ‖E i * (f (i + 1) - f i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ioc M (N - 1), ‖E i‖ * (2 * Real.pi * |lam|) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          dsimp [f]
          exact phase_diff_bound_v7n4b lam i
      _ = (∑ i ∈ Finset.Ioc M (N - 1), ‖E i‖) * (2 * Real.pi * |lam|) := by
          rw [Finset.sum_mul]
      _ ≤ bS * (2 * Real.pi * |lam|) := mul_le_mul_of_nonneg_right hEsum hC0
      _ = 2 * Real.pi * |lam| * bS := by ring
  rw [hcφnorm] at htri
  linarith


set_option maxHeartbeats 1600000 in
private theorem large_range_core_F9289_v7n4b :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨cSW, hcSW, KSW, hSW⟩ :=
    LeanLab.PNTPort.PsiChi.siegelWalfisz (c2 + 1) (by linarith)
  let eta : ℝ := c2 / (c2 + 1)
  have heta0 : 0 < eta := by dsimp [eta]; positivity
  have heta1 : eta < 1 := by
    dsimp [eta]
    rw [div_lt_one (by linarith)]
    linarith
  let Kbig : ℝ := c1 + c2 + B + 100
  have hKB_c1 : c1 + 2 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_c2 : c2 + 1 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_c2' : c2 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_B : B + 1 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_sum : c1 + c2 + 2 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_dec : c1 + c2 + B + 3 ≤ Kbig := by dsimp [Kbig]; linarith
  have hKB_1 : (1 : ℝ) ≤ Kbig := by dsimp [Kbig]; linarith
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      4 ≤ x ∧ Real.exp 1 ≤ x ∧ 2 * (Real.log x) ^ (c1 + 2) ≤ x ∧
      4 * (Real.log x) ^ eta ≤ Real.log x ∧
      (Real.log x) ^ Kbig ≤ x ^ ((1 : ℝ) / 4) ∧
      Real.exp (-cSW * Real.sqrt ((Real.log x) ^ eta)) * (Real.log x) ^ Kbig ≤ 1 := by
    have hge : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ∧ Real.exp 1 ≤ x :=
      (Filter.eventually_ge_atTop (4 : ℝ)).and (Filter.eventually_ge_atTop (Real.exp 1))
    have hdec := eventually_exp_neg_log_rpow_mul_log_rpow_le_one_v7n4b hcSW
      (show 0 < eta / 2 by positivity) Kbig
    filter_upwards [hge, eventually_log_rpow_two_le_v7n4b (c1 + 2),
      eventually_log_rpow_le_log_div_v7n4b heta0 heta1,
      eventually_log_rpow_le_rpow_v7n4b (r := Kbig) (s := ((1 : ℝ) / 4)) (by norm_num),
      hdec] with x hx4 hxpow2 hxeta hxK hdecx
    have hx4' : 4 ≤ x := hx4.1
    have hxexp : Real.exp 1 ≤ x := hx4.2
    have hlogpos : 0 < Real.log x := by
      have h1 : (1 : ℝ) ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 1) hxexp
        simpa using this
      linarith
    have hlogeta' : 4 * (Real.log x) ^ eta ≤ Real.log x := by linarith
    have hsq : Real.sqrt ((Real.log x) ^ eta) = (Real.log x) ^ (eta / 2) :=
      sqrt_log_rpow_v7n4b hlogpos.le
    refine ⟨hx4', hxexp, hxpow2, hlogeta', hxK, ?_⟩
    simpa [hsq] using hdecx
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let Kfinal : ℝ := 1000 * (|KSW| + (Real.log 4 + 5) + Real.pi + 1)
  have hKfinal_nonneg : 0 ≤ Kfinal := by
    dsimp [Kfinal]
    have h1 := abs_nonneg KSW
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨1, by norm_num, Kfinal, N0, ?_⟩
  intro N A α lam a q hN hAlo hAhi hAle hcond hq hlam
  classical
  rcases hN0 (N : ℝ) hN with ⟨hN4, hNexp1, hNpow2, hNeta, hNK, hNdec⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have := Real.log_le_log (Real.exp_pos 1) hNexp1
    simpa using this
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hqL : (q : ℝ) ≤ L ^ c2 := hq
  have hcondL : Cond12 α (A ^ 2 / (N : ℝ) * L ^ (-c1)) a q lam := hcond
  have hAhiL : (N : ℝ) / L ≤ A := hAhi
  have hlamL : L ^ (B + 1) / A ≤ |lam| := hlam
  let M : ℕ := ⌊(N : ℝ) - A⌋₊
  have hApos : 0 < A := by
    have h1 : 0 < (N : ℝ) / L := div_pos hNpos hLpos
    linarith
  have hA0sub : 0 ≤ (N : ℝ) - A := by linarith [hAle]
  have hM_N : M < N := by
    dsimp [M]
    exact (Nat.floor_lt hA0sub).mpr (by linarith [hApos])
  have hW : shortWin N A = Finset.Ioc M N := by
    dsimp [M]
    exact shortWin_eq_Ioc_v7n4b N A hA0sub
  rcases hcondL with ⟨hαeq, hgcd, hlam_upper, hq1, hqτ⟩
  have hqpos : 0 < q := hq1
  have hqRpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hτlower : (N : ℝ) * L ^ (-(c1 + 2)) ≤ A ^ 2 / (N : ℝ) * L ^ (-c1) :=
    tau_lower_v7n4b hNpos hLpos hApos hAhiL
  have hτpos : 0 < A ^ 2 / (N : ℝ) * L ^ (-c1) :=
    lt_of_lt_of_le (mul_pos hNpos (Real.rpow_pos_of_pos hLpos _)) hτlower
  have hprod_ge : (N : ℝ) * L ^ (-(c1 + 2)) ≤
      (q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) := by
    have h1 := mul_le_mul_of_nonneg_right hq1R hτpos.le
    have h2 : (1 : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) =
        A ^ 2 / (N : ℝ) * L ^ (-c1) := one_mul _
    linarith
  have hprodpos : 0 < (N : ℝ) * L ^ (-(c1 + 2)) :=
    mul_pos hNpos (Real.rpow_pos_of_pos hLpos _)
  have hinv_le : 1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1))) ≤
      1 / ((N : ℝ) * L ^ (-(c1 + 2))) :=
    one_div_le_one_div_of_le hprodpos hprod_ge
  have hRHS : 1 / ((N : ℝ) * L ^ (-(c1 + 2))) = L ^ (c1 + 2) / (N : ℝ) := by
    have hpowpos : 0 < L ^ (c1 + 2) := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hLpos.le (c1 + 2)]
    field_simp [hNpos.ne', hpowpos.ne']
  have hlam_le : |lam| ≤ L ^ (c1 + 2) / (N : ℝ) := by
    refine le_trans hlam_upper ?_
    rw [← hRHS]
    exact hinv_le
  have hdivle : L ^ (B + 1) / (N : ℝ) ≤ L ^ (B + 1) / A := by
    rw [div_le_div_iff₀ hNpos hApos]
    have hnum : 0 ≤ L ^ (B + 1) := Real.rpow_nonneg hLpos.le _
    nlinarith
  have hlam_ge : L ^ (B + 1) / (N : ℝ) ≤ |lam| := le_trans hdivle hlamL
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le
    (div_pos (Real.rpow_pos_of_pos hLpos _) hNpos) hlam_ge
  have hlam_small : |lam| ≤ 1 / 2 := by
    have hhalf : L ^ (c1 + 2) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hNpos]
      linarith [hNpow2]
    exact le_trans hlam_le hhalf
  have hq_le_Nq : (q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : L ^ c2 ≤ L ^ Kbig := Real.rpow_le_rpow_of_exponent_le hL1 hKB_c2'
    exact le_trans hqL (le_trans h1 hNK)
  have hL_le_Nq : L ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h2 : L ^ (1 : ℝ) ≤ L ^ Kbig := Real.rpow_le_rpow_of_exponent_le hL1 hKB_1
    have h3 : L ≤ L ^ Kbig := by simpa using h2
    exact le_trans h3 hNK
  have hLpowB_le_Nq : L ^ (B + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hKB_B) hNK
  have hLpow_c1_le_Nq : L ^ (c1 + 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hKB_c1) hNK
  let X : ℝ := (N : ℝ) / L ^ (B + 1)
  have hXpos : 0 < X := div_pos hNpos (Real.rpow_pos_of_pos hLpos _)
  have hNquarter_mul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) =
      (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hNhalf_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
  have hX_ge_N34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ X := by
    have h1 : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ X := by
      dsimp [X]
      exact div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hLpos (B + 1))
        hLpowB_le_Nq
    have h2 : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)
          = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 4) := by rw [Real.rpow_sub hNpos]
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by congr 1; norm_num
    rwa [h2] at h1
  have hNhalf_le_X : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ X := le_trans hNhalf_le hX_ge_N34
  have hLpow_split : L ^ (B + 1) = L * L ^ B := by
    rw [show B + 1 = (1 : ℝ) + B by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hLinv : L ^ (-B) = 1 / L ^ B := by rw [Real.rpow_neg hLpos.le, one_div]
  have hXeq : X = ((N : ℝ) / L) * L ^ (-B) := by
    dsimp [X]
    rw [hLpow_split, hLinv]
    field_simp [hLpos.ne']
  have hX_le_A : X ≤ A * L ^ (-B) := by
    rw [hXeq]
    exact mul_le_mul_of_nonneg_right hAhiL (Real.rpow_nonneg hLpos.le (-B))
  let n0 : ℝ := Real.exp (L ^ eta)
  let Edec : ℝ := Real.exp (-cSW * Real.sqrt (L ^ eta))
  have hLeta_ge1 : 1 ≤ L ^ eta := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL1 heta0.le
    simpa using h
  have hn0pos : 0 < n0 := Real.exp_pos _
  have h2n0 : (2 : ℝ) < n0 := by
    have h1 : Real.exp 1 ≤ n0 := Real.exp_le_exp.mpr (by simpa using hLeta_ge1)
    have h2 := Real.exp_one_gt_d9
    linarith
  have hn0_eq : n0 = Real.exp (L ^ eta) := rfl
  have hn0_le_Nq : n0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : L ^ eta ≤ L / 4 := by linarith [hNeta]
    have h2 : n0 ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (L / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      rw [← hLdef]
      ring
    rwa [h3] at h2
  have hdecay : Edec * L ^ Kbig ≤ 1 := by
    simpa only [Edec, hLdef] using hNdec
  have hEdec_pos : 0 < Edec := Real.exp_pos _
  have hdec_inv : Edec * L ^ (c1 + c2 + 2) ≤ 1 / L ^ (B + 1) := by
    have hpowpos : 0 < L ^ (B + 1) := Real.rpow_pos_of_pos hLpos _
    rw [le_div_iff₀ hpowpos]
    have heq : L ^ (c1 + c2 + 2) * L ^ (B + 1) = L ^ (c1 + c2 + B + 3) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    have hle : L ^ (c1 + c2 + B + 3) ≤ L ^ Kbig :=
      Real.rpow_le_rpow_of_exponent_le hL1 hKB_dec
    calc Edec * L ^ (c1 + c2 + 2) * L ^ (B + 1)
        = Edec * (L ^ (c1 + c2 + 2) * L ^ (B + 1)) := by ring
      _ = Edec * L ^ (c1 + c2 + B + 3) := by rw [heq]
      _ ≤ Edec * L ^ Kbig := mul_le_mul_of_nonneg_left hle hEdec_pos.le
      _ ≤ 1 := hdecay
  have h_q_n0 : (q : ℝ) * n0 ≤ X := by
    have h1 : (q : ℝ) * n0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul hq_le_Nq hn0_le_Nq hn0pos.le (Real.rpow_nonneg hNpos.le _)
    rw [hNquarter_mul] at h1
    exact le_trans h1 hNhalf_le_X
  have h_q_Lc1_le : (q : ℝ) * L ^ (c1 + 2) ≤ L ^ (c1 + c2 + 2) := by
    have h1 := mul_le_mul_of_nonneg_right hqL (Real.rpow_nonneg hLpos.le (c1 + 2))
    have h2 : L ^ c2 * L ^ (c1 + 2) = L ^ (c1 + c2 + 2) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    linarith
  have h_q_Lc1_n0 : (q : ℝ) * L ^ (c1 + 2) * n0 ≤ X := by
    have h1 : (q : ℝ) * L ^ (c1 + 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      refine le_trans (le_trans h_q_Lc1_le ?_) hNK
      have hle : L ^ (c1 + c2 + 2) ≤ L ^ Kbig :=
        Real.rpow_le_rpow_of_exponent_le hL1 hKB_sum
      exact hle
    have h2 : (q : ℝ) * L ^ (c1 + 2) * n0 ≤
        (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul h1 hn0_le_Nq hn0pos.le (Real.rpow_nonneg hNpos.le _)
    rw [hNquarter_mul] at h2
    exact le_trans h2 hNhalf_le_X
  have h_q_Lc1_N_Edec : (q : ℝ) * L ^ (c1 + 2) * (N : ℝ) * Edec ≤ X := by
    have hcoef : (q : ℝ) * L ^ (c1 + 2) * Edec ≤ 1 / L ^ (B + 1) := by
      have h1 := mul_le_mul_of_nonneg_right h_q_Lc1_le hEdec_pos.le
      calc (q : ℝ) * L ^ (c1 + 2) * Edec
          ≤ L ^ (c1 + c2 + 2) * Edec := by simpa [mul_assoc] using h1
        _ = Edec * L ^ (c1 + c2 + 2) := by ring
        _ ≤ 1 / L ^ (B + 1) := hdec_inv
    have h2 := mul_le_mul_of_nonneg_left hcoef hNpos.le
    have heq : (q : ℝ) * L ^ (c1 + 2) * (N : ℝ) * Edec =
        (N : ℝ) * ((q : ℝ) * L ^ (c1 + 2) * Edec) := by ring
    rw [heq]
    have hXeq2 : (N : ℝ) * (1 / L ^ (B + 1)) = X := by
      dsimp [X]
      rw [mul_one_div]
    linarith
  have h_q_Edec : (q : ℝ) * Edec ≤ 1 / L ^ (B + 1) := by
    have hle_exp : L ^ c2 ≤ L ^ (c1 + c2 + 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : c2 ≤ c1 + c2 + 2)
    calc (q : ℝ) * Edec ≤ L ^ c2 * Edec :=
          mul_le_mul_of_nonneg_right hqL hEdec_pos.le
      _ ≤ L ^ (c1 + c2 + 2) * Edec := mul_le_mul_of_nonneg_right hle_exp hEdec_pos.le
      _ = Edec * L ^ (c1 + c2 + 2) := by ring
      _ ≤ 1 / L ^ (B + 1) := hdec_inv
  have h_q_N_Edec : (q : ℝ) * (N : ℝ) * Edec ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left h_q_Edec hNpos.le
    have heq : (q : ℝ) * (N : ℝ) * Edec = (N : ℝ) * ((q : ℝ) * Edec) := by ring
    rw [heq]
    have hXeq2 : (N : ℝ) * (1 / L ^ (B + 1)) = X := by dsimp [X]; rw [mul_one_div]
    linarith
  let W : Finset ℕ := shortWin N A
  let F : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α))
  have hSexp : Sexp α N A = ∑ n ∈ W, F n := rfl
  let C : Finset ℕ := W.filter (fun n => Nat.Coprime n q)
  let D : Finset ℕ := W.filter (fun n => ¬ Nat.Coprime n q)
  have hS_split : Sexp α N A = (∑ n ∈ C, F n) + (∑ n ∈ D, F n) := by
    rw [hSexp]
    exact (Finset.sum_filter_add_sum_filter_not W (fun n => Nat.Coprime n q) F).symm
  have hWmem : W = Finset.Ioc M N := by dsimp [W]; exact hW
  have hW_imp : ∀ {n : ℕ}, n ∈ W → M < n ∧ n ≤ N := by
    intro n hn
    have h1 : n ∈ Finset.Ioc M N := by rwa [hWmem] at hn
    exact Finset.mem_Ioc.mp h1
  -- non-coprime part
  have hFnorm : ∀ n : ℕ, ‖F n‖ = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro n
    dsimp [F]
    rw [norm_mul, ee_norm_v7n4b, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hD_mass : ‖∑ n ∈ D, F n‖ ≤
      ∑ n ∈ D.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
    calc ‖∑ n ∈ D, F n‖ ≤ ∑ n ∈ D, ‖F n‖ := norm_sum_le _ _
      _ = ∑ n ∈ D, (ArithmeticFunction.vonMangoldt n : ℝ) :=
            Finset.sum_congr rfl (fun n _ => hFnorm n)
      _ = ∑ n ∈ D.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
            (ArithmeticFunction.vonMangoldt n : ℝ) := by
          conv_rhs => rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n hn
          by_cases h : ArithmeticFunction.vonMangoldt n ≠ 0
          · simp [h]
          · have h0 : ArithmeticFunction.vonMangoldt n = 0 := by simpa using h
            simp [h0]
  let D0 : Finset ℕ := D.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hD0_log : ∀ n ∈ D0, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ L := by
    intro n hn
    have hnD : n ∈ D := Finset.filter_subset _ _ hn
    have hnW : n ∈ W := (Finset.mem_filter.mp hnD).1
    have hnIoc := hW_imp hnW
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le M) hnIoc.1)
    have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hnpos (by exact_mod_cast hnIoc.2)
    rw [← hLdef] at hlog
    exact (ArithmeticFunction.vonMangoldt_le_log).trans hlog
  have hD0_card : (D0.card : ℝ) ≤ (q : ℝ) + 2 * Real.sqrt (N : ℝ) := by
    let S1 : Finset ℕ := D0.filter (fun n => n.Prime)
    let S2 : Finset ℕ := (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hsub : D0 ⊆ S1 ∪ S2 := by
      intro n hn
      have hnD : n ∈ D := Finset.filter_subset _ _ hn
      have hnW : n ∈ W := (Finset.mem_filter.mp hnD).1
      have hnIoc := hW_imp hnW
      have hnΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hpp : IsPrimePow n := by
        by_contra hcontra
        exact hnΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hcontra)
      rw [Finset.mem_union]
      by_cases hp : n.Prime
      · left
        exact Finset.mem_filter.mpr ⟨hn, hp⟩
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hp⟩
    have hcard_le : D0.card ≤ S1.card + S2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hS1 : S1.card ≤ q := by
      have hsub1 : S1 ⊆ Finset.Icc 1 q := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnD0, hp⟩
        have hnD : n ∈ D := Finset.filter_subset _ _ hnD0
        have hnW : n ∈ W := (Finset.mem_filter.mp hnD).1
        have hnnotcop : ¬ Nat.Coprime n q := (Finset.mem_filter.mp hnD).2
        have hnIoc := hW_imp hnW
        have hdvd : n ∣ q := (Nat.Prime.dvd_iff_not_coprime hp).mpr hnnotcop
        have hnq : n ≤ q := Nat.le_of_dvd hqpos hdvd
        have hn1 : 1 ≤ n := by omega
        exact Finset.mem_Icc.mpr ⟨hn1, hnq⟩
      calc S1.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub1
        _ = q := by simp
    have hS2 : S2.card ≤ 2 * Nat.sqrt N :=
      LeanLab.Song2020.RouteS1Abel.card_properPrimePow_le N
    have hcardR : (D0.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast hcard_le
    have hS1R : (S1.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hS1
    have hS2R : (S2.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) := by
      have h : (S2.card : ℝ) ≤ ((2 * Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast hS2
      simpa using h
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
    linarith only [hcardR, hS1R, hS2R, hsqrt_le]
  have hD_mass_le : ∑ n ∈ D0, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      ((q : ℝ) + 2 * Real.sqrt (N : ℝ)) * L := by
    have h1 : ∑ n ∈ D0, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ ∑ _n ∈ D0, L :=
      Finset.sum_le_sum hD0_log
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (D0.card : ℝ) * L ≤ ((q : ℝ) + 2 * Real.sqrt (N : ℝ)) * L :=
      mul_le_mul_of_nonneg_right hD0_card hLpos.le
    linarith only [h1, h2]
  have h_qL_le_X : (q : ℝ) * L ≤ X := by
    have h1 : (q : ℝ) * L ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul hq_le_Nq hL_le_Nq hLpos.le (Real.rpow_nonneg hNpos.le _)
    rw [hNquarter_mul] at h1
    exact le_trans h1 hNhalf_le_X
  have h_sqrtL_le_X : Real.sqrt (N : ℝ) * L ≤ X := by
    have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
    have h1 : Real.sqrt (N : ℝ) * L ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hsqrt_eq]
      exact mul_le_mul_of_nonneg_left hL_le_Nq (Real.rpow_nonneg hNpos.le _)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) =
        (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    rw [h2] at h1
    exact le_trans h1 hX_ge_N34
  have hnoncop : ‖∑ n ∈ D, F n‖ ≤ 3 * X := by
    have h1 : ((q : ℝ) + 2 * Real.sqrt (N : ℝ)) * L ≤ 3 * X := by
      have h2 : 2 * (Real.sqrt (N : ℝ) * L) ≤ 2 * X := by linarith only [h_sqrtL_le_X]
      have h3 : ((q : ℝ) + 2 * Real.sqrt (N : ℝ)) * L =
          (q : ℝ) * L + 2 * (Real.sqrt (N : ℝ) * L) := by ring
      rw [h3]
      linarith only [h_qL_le_X, h2]
    calc ‖∑ n ∈ D, F n‖
        ≤ ((q : ℝ) + 2 * Real.sqrt (N : ℝ)) * L := by
          refine le_trans hD_mass ?_
          simpa [D0]
      _ ≤ 3 * X := h1
  -- coprime part setup
  let cφ : ℂ := (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ)
  let Eψ : ℕ → ℕ → ℂ := fun l n =>
    ((HeathBrown1985.psi (n : ℝ) q l : ℝ) : ℂ) - ((n : ℝ) : ℂ) * cφ
  let f_lam : ℕ → ℂ := fun n => ee ((n : ℝ) * lam)
  let g_l : ℕ → ℕ → ℂ := fun l n =>
    if n % q = l % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0
  let res : Finset ℕ := C.image (fun n => n % q)
  let geo : ℂ := ∑ n ∈ Finset.Ioc M N, ee ((n : ℝ) * lam)
  have hφposR : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hcφ_norm : ‖cφ‖ = 1 / (Nat.totient q : ℝ) := by
    dsimp [cφ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hφposR), one_div]
  have hres_props : ∀ l ∈ res, l < q ∧ Nat.Coprime l q := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨n, hnC, rfl⟩
    have hnco : Nat.Coprime n q := (Finset.mem_filter.mp hnC).2
    exact ⟨Nat.mod_lt n hqpos, (coprime_mod_v7n4b n q).mpr hnco⟩
  have hres_card : (res.card : ℝ) ≤ (Nat.totient q : ℝ) := by
    have hsub : res ⊆ (Finset.range q).filter (fun l => Nat.Coprime l q) := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨n, hnC, rfl⟩
      have hnco : Nat.Coprime n q := (Finset.mem_filter.mp hnC).2
      have hlt : n % q < q := Nat.mod_lt n hqpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (coprime_mod_v7n4b n q).mpr hnco⟩
    have h1 : res.card ≤ Nat.totient q := by
      calc res.card ≤ ((Finset.range q).filter (fun l => Nat.Coprime l q)).card :=
            Finset.card_le_card hsub
        _ = Nat.totient q := card_reducedResidues_v7n4b q
    exact_mod_cast h1
  have hq_mod_N : (q : ℝ) ≤ Real.log (N : ℝ) ^ (c2 + 1) := by
    have hpow : L ^ c2 ≤ L ^ (c2 + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hc2])
    have h1 : (q : ℝ) ≤ L ^ (c2 + 1) := le_trans hqL hpow
    simpa only [hLdef] using h1
  have hpsi_decay : ∀ l ∈ res, ∀ i : ℕ, n0 ≤ (i : ℝ) → (i : ℝ) ≤ (N : ℝ) →
      ‖Eψ l i‖ ≤ |KSW| * (N : ℝ) * Edec := by
    intro l hl i hi0 hiN
    obtain ⟨hlq, hlco⟩ := hres_props l hl
    have hi2 : 2 ≤ (i : ℝ) := by linarith only [h2n0, hi0]
    have hi_pos : 0 < (i : ℝ) := by linarith only [h2n0, hi0]
    have hlog_i_ge : L ^ eta ≤ Real.log (i : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos (L ^ eta)) hi0
      simp only [n0, Real.log_exp] at hlog
      exact hlog
    have hmod_i : (q : ℝ) ≤ Real.log (i : ℝ) ^ (c2 + 1) := by
      have hbase : L ^ eta ≤ Real.log (i : ℝ) := hlog_i_ge
      have h1 : (L ^ eta) ^ (c2 + 1) ≤ (Real.log (i : ℝ)) ^ (c2 + 1) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hLpos.le eta) hbase (by linarith only [hc2])
      have h2 : (L ^ eta) ^ (c2 + 1) = L ^ c2 := by
        have heta_eq : eta * (c2 + 1) = c2 := by
          dsimp [eta]
          field_simp [show c2 + 1 ≠ 0 by linarith only [hc2]]
        calc (L ^ eta) ^ (c2 + 1) = L ^ (eta * (c2 + 1)) :=
              (Real.rpow_mul hLpos.le eta (c2 + 1)).symm
          _ = L ^ c2 := by rw [heta_eq]
      calc (q : ℝ) ≤ L ^ c2 := hqL
        _ = (L ^ eta) ^ (c2 + 1) := h2.symm
        _ ≤ (Real.log (i : ℝ)) ^ (c2 + 1) := h1
    have hSWi := psi_sw_bound_v7n4b q l hq1 hlco (c2 + 1) cSW KSW hSW (i : ℝ) hi2 hmod_i
    have hSWi' : ‖Eψ l i‖ ≤ |KSW| * (i : ℝ) *
        Real.exp (-cSW * Real.sqrt (Real.log (i : ℝ))) := by
      simpa only [Eψ, cφ] using hSWi
    have hsqrt_i : Real.sqrt (L ^ eta) ≤ Real.sqrt (Real.log (i : ℝ)) :=
      Real.sqrt_le_sqrt hlog_i_ge
    have hexp_le : Real.exp (-cSW * Real.sqrt (Real.log (i : ℝ))) ≤ Edec := by
      dsimp [Edec]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hsqrt_i hcSW.le
      linarith only [hm]
    have hiN0 : 0 ≤ (i : ℝ) := by linarith only [hi2]
    have h1 : |KSW| * (i : ℝ) *
        Real.exp (-cSW * Real.sqrt (Real.log (i : ℝ))) ≤
        |KSW| * (i : ℝ) * Edec :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg KSW) hiN0)
    have h2 : |KSW| * (i : ℝ) * Edec ≤ |KSW| * (N : ℝ) * Edec := by
      have hcoef : |KSW| * (i : ℝ) ≤ |KSW| * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hiN (abs_nonneg KSW)
      exact mul_le_mul_of_nonneg_right hcoef hEdec_pos.le
    exact le_trans hSWi' (le_trans h1 h2)
  have hE_N_bound : ∀ l ∈ res, ‖Eψ l N‖ ≤ |KSW| * (N : ℝ) * Edec := by
    intro l hl
    have hNge_n0 : n0 ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa using (Real.rpow_le_rpow_of_exponent_le hNge1
          (show (1 : ℝ) / 4 ≤ 1 by norm_num))
      exact le_trans hn0_le_Nq h1
    exact hpsi_decay l hl N hNge_n0 (le_refl _)
  have hE_M_bound : ∀ l ∈ res, ‖Eψ l M‖ ≤
      |KSW| * (N : ℝ) * Edec + (Real.log 4 + 5) * n0 := by
    intro l hl
    by_cases hsmall : (M : ℝ) < n0
    · have hcrude := psi_error_norm_le_lin_v7n4b q l M hq1
      have hcrude' : ‖Eψ l M‖ ≤ (Real.log 4 + 5) * (M : ℝ) := by
        simpa only [Eψ, cφ] using hcrude
      have hC0 : 0 ≤ Real.log 4 + 5 := by
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith only [hlog4]
      have h1 : (Real.log 4 + 5) * (M : ℝ) ≤ (Real.log 4 + 5) * n0 :=
        mul_le_mul_of_nonneg_left hsmall.le hC0
      have h2 : 0 ≤ |KSW| * (N : ℝ) * Edec := by
        have hK0 := abs_nonneg KSW
        positivity
      linarith only [hcrude', h1, h2]
    · have hMge : n0 ≤ (M : ℝ) := le_of_not_gt hsmall
      have hMleN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hM_N)
      have h1 := hpsi_decay l hl M hMge hMleN
      have h2 : 0 ≤ (Real.log 4 + 5) * n0 := by
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      linarith only [h1, h2]
  have hE_sum_bound : ∀ l ∈ res, ∑ i ∈ Finset.Ioc M (N - 1), ‖Eψ l i‖ ≤
      (Real.log 4 + 5) * (N : ℝ) * n0 + |KSW| * (N : ℝ) ^ 2 * Edec := by
    intro l hl
    let S : Finset ℕ := Finset.Ioc M (N - 1)
    let Ss : Finset ℕ := S.filter (fun i : ℕ => (i : ℝ) < n0)
    let Sl : Finset ℕ := S.filter (fun i : ℕ => ¬ (i : ℝ) < n0)
    have hsplitS : ∑ i ∈ S, ‖Eψ l i‖ = ∑ i ∈ Ss, ‖Eψ l i‖ + ∑ i ∈ Sl, ‖Eψ l i‖ := by
      exact (Finset.sum_filter_add_sum_filter_not S (fun i : ℕ => (i : ℝ) < n0)
        (fun i => ‖Eψ l i‖)).symm
    have hSs_sub : Ss ⊆ Finset.Ioc 0 N := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiS, _⟩
      rcases Finset.mem_Ioc.mp hiS with ⟨hMi, hiNm1⟩
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le M) hMi, by omega⟩
    have hSs_card : Ss.card ≤ N := by
      calc Ss.card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card hSs_sub
        _ = N := by simp
    have hSl_sub : Sl ⊆ Finset.Ioc 0 N := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiS, _⟩
      rcases Finset.mem_Ioc.mp hiS with ⟨hMi, hiNm1⟩
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le M) hMi, by omega⟩
    have hSl_card : Sl.card ≤ N := by
      calc Sl.card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card hSl_sub
        _ = N := by simp
    have hSs_bound : ∑ i ∈ Ss, ‖Eψ l i‖ ≤ (Real.log 4 + 5) * (N : ℝ) * n0 := by
      have hterm : ∀ i ∈ Ss, ‖Eψ l i‖ ≤ (Real.log 4 + 5) * n0 := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiS, his⟩
        have hcrude := psi_error_norm_le_lin_v7n4b q l i hq1
        have hcrude' : ‖Eψ l i‖ ≤ (Real.log 4 + 5) * (i : ℝ) := by
          simpa only [Eψ, cφ] using hcrude
        have hC0 : 0 ≤ Real.log 4 + 5 := by
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          linarith only [hlog4]
        have h1 : (Real.log 4 + 5) * (i : ℝ) ≤ (Real.log 4 + 5) * n0 :=
          mul_le_mul_of_nonneg_left his.le hC0
        exact le_trans hcrude' h1
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcardR : (Ss.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSs_card
      have hval0 : 0 ≤ (Real.log 4 + 5) * n0 := by
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hCpsi0 : 0 ≤ Real.log 4 + 5 := by linarith only [hlog4]
        exact mul_nonneg hCpsi0 hn0pos.le
      have h1 : (Ss.card : ℝ) * ((Real.log 4 + 5) * n0) ≤
          (N : ℝ) * ((Real.log 4 + 5) * n0) := mul_le_mul_of_nonneg_right hcardR hval0
      linarith only [hsum, h1]
    have hSl_bound : ∑ i ∈ Sl, ‖Eψ l i‖ ≤ |KSW| * (N : ℝ) ^ 2 * Edec := by
      have hterm : ∀ i ∈ Sl, ‖Eψ l i‖ ≤ |KSW| * (N : ℝ) * Edec := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiS, hinot⟩
        rcases Finset.mem_Ioc.mp hiS with ⟨hMi, hiNm1⟩
        have hge : n0 ≤ (i : ℝ) := le_of_not_gt hinot
        have hileN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : i ≤ N)
        exact hpsi_decay l hl i hge hileN
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcardR : (Sl.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSl_card
      have hval0 : 0 ≤ |KSW| * (N : ℝ) * Edec := by
        have hK0 := abs_nonneg KSW
        positivity
      have h1 : (Sl.card : ℝ) * (|KSW| * (N : ℝ) * Edec) ≤
          (N : ℝ) * (|KSW| * (N : ℝ) * Edec) := mul_le_mul_of_nonneg_right hcardR hval0
      have h2 : (N : ℝ) * (|KSW| * (N : ℝ) * Edec) = |KSW| * (N : ℝ) ^ 2 * Edec := by ring
      linarith only [hsum, h1, h2]
    rw [hsplitS]
    linarith only [hSs_bound, hSl_bound]
  -- prefix and fibers
  have hprefix_all : ∀ l n : ℕ,
      (∑ i ∈ Finset.range (n + 1),
        (if i % q = l % q then (ArithmeticFunction.vonMangoldt i : ℂ) else 0)) =
        (n : ℂ) * cφ + Eψ l n := by
    intro l n
    rw [prefix_psi_v7n4b]
    dsimp [Eψ, cφ]
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    ring
  have hfiber_sum : ∑ n ∈ C, F n =
      ∑ l ∈ res, ∑ n ∈ C.filter (fun n => n % q = l), F n := by
    dsimp [res]
    exact (Finset.sum_fiberwise_of_maps_to (s := C)
      (t := C.image (fun n => n % q)) (g := fun n => n % q) (f := F)
      (fun n hn => Finset.mem_image_of_mem _ hn)).symm
  let Err : ℝ := |KSW| * (N : ℝ) * Edec +
    (|KSW| * (N : ℝ) * Edec + (Real.log 4 + 5) * n0) +
    (2 * Real.pi * |lam|) *
      ((Real.log 4 + 5) * (N : ℝ) * n0 + |KSW| * (N : ℝ) ^ 2 * Edec)
  have hErr_nonneg : 0 ≤ Err := by
    dsimp [Err]
    have hK0 := abs_nonneg KSW
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hCpsi0 : 0 ≤ Real.log 4 + 5 := by linarith only [hlog4]
    have hp0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hN0 : 0 ≤ (N : ℝ) := hNpos.le
    have hn00 : 0 ≤ n0 := hn0pos.le
    have hE0 : 0 ≤ Edec := hEdec_pos.le
    positivity
  have hfiber_bound : ∀ l ∈ res,
      ‖∑ n ∈ C.filter (fun n => n % q = l), F n‖ ≤
        (1 / (Nat.totient q : ℝ)) * ‖geo‖ + Err := by
    intro l hl
    obtain ⟨hlq, hlco⟩ := hres_props l hl
    have hlmod : l % q = l := Nat.mod_eq_of_lt hlq
    have hCfiber_eq : C.filter (fun n => n % q = l) =
        (Finset.Ioc M N).filter (fun n => n % q = l % q) := by
      have hCeq : C = W.filter (fun n => Nat.Coprime n q) := rfl
      rw [hCeq, hWmem]
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hnIoc, _hco⟩, hmod⟩
        exact ⟨hnIoc, by rw [hlmod, hmod]⟩
      · rintro ⟨hnIoc, hmod⟩
        have hmodl : n % q = l := by
          rw [hlmod] at hmod
          exact hmod
        refine ⟨⟨hnIoc, ?_⟩, ?_⟩
        · exact (coprime_mod_v7n4b n q).mp (by rw [hmodl]; exact hlco)
        · exact hmodl
    have hphase : ∑ n ∈ (Finset.Ioc M N).filter (fun n => n % q = l % q), F n =
        ee ((l : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ∑ n ∈ (Finset.Ioc M N).filter (fun n => n % q = l % q),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * f_lam n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hnmod : n % q = l % q := (Finset.mem_filter.mp hn).2
      have hnmod' : n % q = l := by rwa [hlmod] at hnmod
      dsimp [F]
      rw [hαeq]
      have hee := ee_phase_factor_v7n4b a q hqpos n l hlq hnmod' lam
      rw [hee]
      dsimp [f_lam]
      ring
    have hnorm_fiber : ‖∑ n ∈ C.filter (fun n => n % q = l), F n‖ =
        ‖∑ n ∈ (Finset.Ioc M N).filter (fun n => n % q = l % q),
          ((ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * lam))‖ := by
      rw [hCfiber_eq, hphase, norm_mul, ee_norm_v7n4b, one_mul]
    have hfiber := fiber_sum_bound_v7n4b q l M N lam hq1 hM_N cφ (Eψ l) geo
      (|KSW| * (N : ℝ) * Edec)
      (|KSW| * (N : ℝ) * Edec + (Real.log 4 + 5) * n0)
      ((Real.log 4 + 5) * (N : ℝ) * n0 + |KSW| * (N : ℝ) ^ 2 * Edec)
      (Nat.totient q : ℝ)
      (hprefix_all l) rfl hφposR rfl
      (hE_N_bound l hl) (hE_M_bound l hl) (hE_sum_bound l hl)
    rw [hnorm_fiber]
    dsimp [Err]
    linarith only [hfiber]
  have hgeo_bound : ‖geo‖ ≤ X / 2 := by
    have hXinv : 1 / X = L ^ (B + 1) / (N : ℝ) := by
      dsimp [X]
      rw [one_div_div]
    have hinv_lam : 1 / |lam| ≤ X := by
      rw [div_le_iff₀ hlam_pos]
      have h1 : 1 / X ≤ |lam| := by rwa [hXinv]
      have h2 := mul_le_mul_of_nonneg_left h1 hXpos.le
      have h3 : X * (1 / X) = 1 := by field_simp [hXpos.ne']
      linarith only [h2, h3]
    have h1 : ‖geo‖ ≤ 1 / (2 * |lam|) := by
      dsimp [geo]
      exact geom_sum_bound_v7n4b lam hlam_pos hlam_small M N
    have h2 : 1 / (2 * |lam|) ≤ X / 2 := by
      have h3 : 1 / (2 * |lam|) = (1 / |lam|) / 2 := by
        field_simp [hlam_pos.ne']
      rw [h3]
      linarith only [hinv_lam]
    linarith only [h1, h2]
  have hlamN_le : |lam| * (N : ℝ) ≤ L ^ (c1 + 2) := by
    have h1 := mul_le_mul_of_nonneg_right hlam_le hNpos.le
    have h2 : L ^ (c1 + 2) / (N : ℝ) * (N : ℝ) = L ^ (c1 + 2) := by
      field_simp [hNpos.ne']
    linarith only [h1, h2]
  let C0 : ℝ := |KSW| + (Real.log 4 + 5) + Real.pi + 1
  have hC00 : 0 ≤ C0 := by
    dsimp [C0]
    have hK0 := abs_nonneg KSW
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hp0 := Real.pi_pos.le
    positivity
  have h_qErr_bound : (Nat.totient q : ℝ) * Err ≤ 200 * C0 * X := by
    have hφ_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.totient_le q
    have hErr_le_q : (Nat.totient q : ℝ) * Err ≤ (q : ℝ) * Err :=
      mul_le_mul_of_nonneg_right hφ_le_q hErr_nonneg
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hCpsi0 : 0 ≤ Real.log 4 + 5 := by linarith only [hlog4]
    have hK0 : 0 ≤ |KSW| := abs_nonneg KSW
    have hpiconst : 0 ≤ Real.pi := Real.pi_pos.le
    have hb1 : (q : ℝ) * (|KSW| * (N : ℝ) * Edec) ≤ |KSW| * X := by
      have h1 := mul_le_mul_of_nonneg_left h_q_N_Edec hK0
      have h2 : (q : ℝ) * (|KSW| * (N : ℝ) * Edec) =
          |KSW| * ((q : ℝ) * (N : ℝ) * Edec) := by ring
      rw [h2]
      exact h1
    have hb2 : (q : ℝ) * ((Real.log 4 + 5) * n0) ≤ (Real.log 4 + 5) * X := by
      have h1 := mul_le_mul_of_nonneg_left h_q_n0 hCpsi0
      have h2 : (q : ℝ) * ((Real.log 4 + 5) * n0) =
          (Real.log 4 + 5) * ((q : ℝ) * n0) := by ring
      rw [h2]
      exact h1
    have hb3 : (q : ℝ) * (2 * Real.pi * |lam| *
        ((Real.log 4 + 5) * (N : ℝ) * n0)) ≤
        2 * Real.pi * (Real.log 4 + 5) * X := by
      have h1 : (q : ℝ) * (N : ℝ) * |lam| * n0 ≤ X := by
        have hq_n0_nonneg : 0 ≤ (q : ℝ) * n0 := mul_nonneg hqRpos.le hn0pos.le
        have h2 : (q : ℝ) * (N : ℝ) * |lam| * n0 =
            (|lam| * (N : ℝ)) * ((q : ℝ) * n0) := by ring
        rw [h2]
        have h3 : (|lam| * (N : ℝ)) * ((q : ℝ) * n0) ≤
            L ^ (c1 + 2) * ((q : ℝ) * n0) :=
          mul_le_mul_of_nonneg_right hlamN_le hq_n0_nonneg
        have h4 : L ^ (c1 + 2) * ((q : ℝ) * n0) = (q : ℝ) * L ^ (c1 + 2) * n0 := by ring
        rw [h4] at h3
        exact le_trans h3 h_q_Lc1_n0
      have h5 : (q : ℝ) * (2 * Real.pi * |lam| *
          ((Real.log 4 + 5) * (N : ℝ) * n0)) =
          2 * Real.pi * (Real.log 4 + 5) * ((q : ℝ) * (N : ℝ) * |lam| * n0) := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hb4 : (q : ℝ) * (2 * Real.pi * |lam| *
        (|KSW| * (N : ℝ) ^ 2 * Edec)) ≤ 2 * Real.pi * |KSW| * X := by
      have h1 : (q : ℝ) * |lam| * (N : ℝ) ^ 2 * Edec ≤ X := by
        have h3 : |lam| * (N : ℝ) ^ 2 ≤ L ^ (c1 + 2) * (N : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hlamN_le hNpos.le
          have heq : |lam| * (N : ℝ) * (N : ℝ) = |lam| * (N : ℝ) ^ 2 := by ring
          rw [heq] at h
          exact h
        have hcoef_nonneg : 0 ≤ (q : ℝ) * Edec := mul_nonneg hqRpos.le hEdec_pos.le
        have h4 : (q : ℝ) * |lam| * (N : ℝ) ^ 2 * Edec =
            ((q : ℝ) * Edec) * (|lam| * (N : ℝ) ^ 2) := by ring
        rw [h4]
        have h5 := mul_le_mul_of_nonneg_left h3 hcoef_nonneg
        have h6 : (q : ℝ) * Edec * (L ^ (c1 + 2) * (N : ℝ)) =
            (q : ℝ) * L ^ (c1 + 2) * (N : ℝ) * Edec := by ring
        rw [h6] at h5
        exact le_trans h5 h_q_Lc1_N_Edec
      have h5 : (q : ℝ) * (2 * Real.pi * |lam| *
          (|KSW| * (N : ℝ) ^ 2 * Edec)) =
          2 * Real.pi * |KSW| * ((q : ℝ) * |lam| * (N : ℝ) ^ 2 * Edec) := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsumErr : (q : ℝ) * Err ≤
        (2 * |KSW| + (Real.log 4 + 5) + 2 * Real.pi * (Real.log 4 + 5) +
          2 * Real.pi * |KSW|) * X := by
      dsimp [Err]
      have h1 : (q : ℝ) * (|KSW| * (N : ℝ) * Edec +
          (|KSW| * (N : ℝ) * Edec + (Real.log 4 + 5) * n0) +
          (2 * Real.pi * |lam|) *
            ((Real.log 4 + 5) * (N : ℝ) * n0 + |KSW| * (N : ℝ) ^ 2 * Edec)) =
          (q : ℝ) * (|KSW| * (N : ℝ) * Edec) +
          (q : ℝ) * (|KSW| * (N : ℝ) * Edec) +
          (q : ℝ) * ((Real.log 4 + 5) * n0) +
          (q : ℝ) * (2 * Real.pi * |lam| * ((Real.log 4 + 5) * (N : ℝ) * n0)) +
          (q : ℝ) * (2 * Real.pi * |lam| * (|KSW| * (N : ℝ) ^ 2 * Edec)) := by ring
      rw [h1]
      linarith only [hb1, hb2, hb3, hb4]
    have hcoef_le : 2 * |KSW| + (Real.log 4 + 5) +
        2 * Real.pi * (Real.log 4 + 5) + 2 * Real.pi * |KSW| ≤ 200 * C0 := by
      have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
      have hmul1 : Real.pi * (Real.log 4 + 5) ≤ 4 * (Real.log 4 + 5) :=
        mul_le_mul_of_nonneg_right hpi_le hCpsi0
      have hmul2 : Real.pi * |KSW| ≤ 4 * |KSW| :=
        mul_le_mul_of_nonneg_right hpi_le hK0
      have hmul1' : 2 * Real.pi * (Real.log 4 + 5) ≤ 8 * (Real.log 4 + 5) := by
        calc 2 * Real.pi * (Real.log 4 + 5) =
            2 * (Real.pi * (Real.log 4 + 5)) := by ring
          _ ≤ 2 * (4 * (Real.log 4 + 5)) := by linarith only [hmul1]
          _ = 8 * (Real.log 4 + 5) := by ring
      have hmul2' : 2 * Real.pi * |KSW| ≤ 8 * |KSW| := by
        calc 2 * Real.pi * |KSW| = 2 * (Real.pi * |KSW|) := by ring
          _ ≤ 2 * (4 * |KSW|) := by linarith only [hmul2]
          _ = 8 * |KSW| := by ring
      dsimp [C0]
      linarith only [hmul1', hmul2', hK0, hCpsi0, hpiconst]
    have hXnonneg : 0 ≤ X := hXpos.le
    have hc0X : 0 ≤ 200 * C0 * X := by positivity
    calc (Nat.totient q : ℝ) * Err ≤ (q : ℝ) * Err := hErr_le_q
      _ ≤ (2 * |KSW| + (Real.log 4 + 5) + 2 * Real.pi * (Real.log 4 + 5) +
            2 * Real.pi * |KSW|) * X := hsumErr
      _ ≤ (200 * C0) * X := by
          apply mul_le_mul_of_nonneg_right hcoef_le hXnonneg
      _ = 200 * C0 * X := by ring
  have hcop : ‖∑ n ∈ C, F n‖ ≤ 201 * C0 * X := by
    have hsum_bound : ‖∑ n ∈ C, F n‖ ≤
        ‖geo‖ + (Nat.totient q : ℝ) * Err := by
      rw [hfiber_sum]
      calc ‖∑ l ∈ res, ∑ n ∈ C.filter (fun n => n % q = l), F n‖
          ≤ ∑ l ∈ res, ‖∑ n ∈ C.filter (fun n => n % q = l), F n‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ res, ((1 / (Nat.totient q : ℝ)) * ‖geo‖ + Err) :=
              Finset.sum_le_sum hfiber_bound
        _ = (res.card : ℝ) * ((1 / (Nat.totient q : ℝ)) * ‖geo‖ + Err) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.totient q : ℝ) * ((1 / (Nat.totient q : ℝ)) * ‖geo‖ + Err) := by
              apply mul_le_mul_of_nonneg_right hres_card
              have h1 : 0 ≤ (1 / (Nat.totient q : ℝ)) * ‖geo‖ :=
                mul_nonneg (div_nonneg zero_le_one hφposR.le) (norm_nonneg _)
              linarith only [h1, hErr_nonneg]
        _ = ‖geo‖ + (Nat.totient q : ℝ) * Err := by
              rw [mul_add, ← mul_assoc, mul_one_div_cancel hφposR.ne', one_mul]
    have h1 : ‖geo‖ + (Nat.totient q : ℝ) * Err ≤ X / 2 + 200 * C0 * X := by
      linarith only [hgeo_bound, h_qErr_bound]
    have h2 : X / 2 + 200 * C0 * X ≤ 201 * C0 * X := by
      have hC01 : 1 ≤ C0 := by
        dsimp [C0]
        have hK0 := abs_nonneg KSW
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hp0 := Real.pi_pos.le
        linarith only [hK0, hlog4, hp0]
      have hXnonneg : 0 ≤ X := hXpos.le
      nlinarith only [hC01, hXpos]
    linarith only [hsum_bound, h1, h2]
  have htotal : ‖Sexp α N A‖ ≤ Kfinal * X := by
    have hsplit_norm : ‖Sexp α N A‖ ≤ ‖∑ n ∈ C, F n‖ + ‖∑ n ∈ D, F n‖ := by
      rw [hS_split]
      exact norm_add_le _ _
    have hKfinal_eq : Kfinal = 1000 * C0 := by dsimp [Kfinal, C0]
    have hC01 : 1 ≤ C0 := by
      dsimp [C0]
      have hK0 := abs_nonneg KSW
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hp0 := Real.pi_pos.le
      linarith only [hK0, hlog4, hp0]
    have hXnonneg : 0 ≤ X := hXpos.le
    have htot_le : ‖∑ n ∈ C, F n‖ + ‖∑ n ∈ D, F n‖ ≤ 204 * C0 * X := by
      have hcopX : ‖∑ n ∈ C, F n‖ ≤ 201 * C0 * X := hcop
      have hnonX : ‖∑ n ∈ D, F n‖ ≤ 3 * X := hnoncop
      have h3X : 3 * X ≤ 3 * C0 * X := by
        apply mul_le_mul_of_nonneg_right _ hXnonneg
        linarith only [hC01]
      linarith only [hcopX, hnonX, h3X]
    have h204 : 204 * C0 * X ≤ Kfinal * X := by
      rw [hKfinal_eq]
      apply mul_le_mul_of_nonneg_right _ hXnonneg
      linarith only [hC00]
    linarith only [hsplit_norm, htot_le, h204]
  have hfin : Kfinal * X ≤ Kfinal * A * L ^ (-B) := by
    have h1 := mul_le_mul_of_nonneg_left hX_le_A hKfinal_nonneg
    rwa [← mul_assoc] at h1
  linarith only [htotal, hfin]

/-- LEAF: Lower part of the large subrange.  This is the first case-split step
of the large-range estimate: the short interval length satisfies
`N / log N ≤ A ≤ N / (log N)^{1/2}` in addition to the other hypotheses of the
large-range estimate.  Under the small-modulus condition (1.2) and the large
additive offset `(log N)^{B+1} / A ≤ |lam|`, the von Mangoldt exponential sum
over `(N - A, N]` saves an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_low_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        A ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ) →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3, hc3, K, N₀, h⟩ := large_range_core_F9289_v7n4b c1 c2 B hc1 hc2 hB
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAmlo hAhi _hlow hcond hq hlam
  exact h N A α lam a q hN hAlo hAmlo hAhi hcond hq hlam

/-- LEAF: Middle part of the large subrange.  This is the second case-split
step of the large-range estimate: the short interval length satisfies
`N / (log N)^{1/2} ≤ A ≤ N / (log N)^{1/4}` in addition to the other
hypotheses of the large-range estimate.  Under the small-modulus condition
(1.2) and the large additive offset `(log N)^{B+1} / A ≤ |lam|`, the von
Mangoldt exponential sum over `(N - A, N]` saves an arbitrary positive power
`B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_middle_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        (N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ) ≤ A →
        A ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ) →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3, hc3, K, N₀, h⟩ := large_range_core_F9289_v7n4b c1 c2 B hc1 hc2 hB
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAmlo hAhi _hmid1 _hmid2 hcond hq hlam
  exact h N A α lam a q hN hAlo hAmlo hAhi hcond hq hlam

/-- LEAF: Upper part of the large subrange.  This is the third case-split
step of the large-range estimate: the short interval length satisfies
`N / (log N)^{1/4} ≤ A ≤ N` in addition to the other hypotheses of the
large-range estimate.  Under the small-modulus condition (1.2) and the large
additive offset `(log N)^{B+1} / A ≤ |lam|`, the von Mangoldt exponential sum
over `(N - A, N]` saves an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_high_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        (N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ) ≤ A →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3, hc3, K, N₀, h⟩ := large_range_core_F9289_v7n4b c1 c2 B hc1 hc2 hB
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAmlo hAhi _hhigh hcond hq hlam
  exact h N A α lam a q hN hAlo hAmlo hAhi hcond hq hlam

/-- Assembly of the exact target from the three subrange estimates.  The
statement after the name is the text of the target copied character for
character.  The proof uses only the three leaves above and contains no
sorry. -/
theorem short_interval_small_modulus_large_range_F9289_split :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3l, hc3l, Kl, Nl, hl⟩ :=
    short_interval_small_modulus_large_range_low_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3m, hc3m, Km, Nm, hm⟩ :=
    short_interval_small_modulus_large_range_middle_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3h, hc3h, Kh, Nh, hh⟩ :=
    short_interval_small_modulus_large_range_high_F9289 c1 c2 B hc1 hc2 hB
  let c3 : ℝ := max (max c3l c3m) c3h
  have hc3 : 0 < c3 := by
    dsimp [c3]
    exact lt_of_lt_of_le hc3l (le_trans (le_max_left _ _) (le_max_left _ _))
  have hc3l_le : c3l ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hc3m_le : c3m ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3h_le : c3h ≤ c3 := by
    dsimp [c3]
    exact le_max_right _ _
  let K : ℝ := max (max Kl Km) Kh
  have hKl_le : Kl ≤ K := by
    dsimp [K]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKm_le : Km ≤ K := by
    dsimp [K]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKh_le : Kh ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  let N₀ : ℝ := max (max (max Nl Nm) Nh) 3
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAmlo hAhi hcond hq hlam
  have hNl : Nl ≤ N := by
    have h : Nl ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNm : Nm ≤ N := by
    have h : Nm ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNh : Nh ≤ N := by
    have h : Nh ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans h hN
  have hN3 : 3 ≤ N := by
    have h : (3 : ℝ) ≤ N₀ := by
      dsimp [N₀]
      exact le_max_right _ _
    have hRN : (3 : ℝ) ≤ (N : ℝ) := le_trans h hN
    exact_mod_cast hRN
  have hn0 : (0 : ℝ) < (N : ℝ) := by
    have hRN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have hRN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) hRN
    linarith [Real.log_three_gt_d9]
  have hL0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le one_pos hL1
  have hApos : 0 < A := by
    have hpow : 0 < (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hlc : 0 < Real.log (N : ℝ) ^ c3 := Real.rpow_pos_of_pos hL0 _
    have hmul : 0 < (N : ℝ) ^ (5 / 8 : ℝ) * Real.log (N : ℝ) ^ c3 :=
      mul_pos hpow hlc
    linarith
  have hX0 : 0 ≤ A * Real.log (N : ℝ) ^ (-B) :=
    mul_nonneg hApos.le (Real.rpow_nonneg hL0.le _)
  have key : ∀ K' : ℝ, K' ≤ K →
      K' * A * Real.log (N : ℝ) ^ (-B) ≤
        K * A * Real.log (N : ℝ) ^ (-B) := by
    intro K' hK'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hX0
  have hlo_of : ∀ c : ℝ, c ≤ c3 →
      (N : ℝ) ^ (5 / 8 : ℝ) * Real.log (N : ℝ) ^ c ≤ A := by
    intro c hc
    have hpow : 0 ≤ (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_nonneg hn0.le _
    have hmono : Real.log (N : ℝ) ^ c ≤ Real.log (N : ℝ) ^ c3 :=
      Real.rpow_le_rpow_of_exponent_le hL1 hc
    exact le_trans (mul_le_mul_of_nonneg_left hmono hpow) hAlo
  rcases le_total A ((N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ)) with hlow | hlow
  · exact le_trans
      (hl N A α lam a q hNl (hlo_of c3l hc3l_le) hAmlo hAhi hlow hcond hq hlam)
      (key Kl hKl_le)
  · rcases le_total A ((N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ)) with hmid | hmid
    · exact le_trans
        (hm N A α lam a q hNm (hlo_of c3m hc3m_le) hAmlo hAhi hlow hmid hcond hq hlam)
        (key Km hKm_le)
    · exact le_trans
        (hh N A α lam a q hNh (hlo_of c3h hc3h_le) hAmlo hAhi hmid hcond hq hlam)
        (key Kh hKh_le)

end

end LeanLab.Song2020.DecompF9289
