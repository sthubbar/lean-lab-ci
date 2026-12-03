import LeanLab.LPZ2007.Decomp407a
import LeanLab.PNTPort.BVMax.CoprimeHarm
import LeanLab.ChenExplicit.Bridge

/-!
Jutila 1977 pages 50 to 52, the constant term in the zero detector.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007
open Finset Real Filter
open Classical in
/-- Jutila 1977 pages 50 to 52, displays 2.11 and 3.2.
The coprime squarefree reciprocal mass is at least half the coprime
harmonic lower bound, uniformly in the modulus and cutoff. -/
theorem jutila_squarefree_harmonic780 (q Q : ℕ) (hq : 1 ≤ q) :
    (q.totient : ℝ) / q * Real.log (Q + 1) ≤
      2 * ∑ r ∈ (Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime r q), (1 : ℝ) / r := by
  classical
  let U := (Icc 1 Q).filter (fun n => Nat.Coprime n q)
  let S := (Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  choose b a hba hsq using fun n : ℕ => exists_sq_mul_squarefree n
  let f (n : ℕ) := (b n, a n)
  have hmap (n) (hn : n ∈ U) : f n ∈ (Icc 1 Q) ×ˢ S := by
    obtain ⟨hI, hc⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hI
    have ha : a n ∣ n := ⟨b n ^ 2, (hba n).symm.trans (mul_comm _ _)⟩
    have hb : b n ∣ n := ⟨b n * a n, (hba n).symm.trans (by ring)⟩
    have hap : 0 < a n := Nat.pos_of_dvd_of_pos ha hn1
    have hbp : 0 < b n := Nat.pos_of_dvd_of_pos hb hn1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hbp, (Nat.le_of_dvd hn1 hb).trans hnQ⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hap, (Nat.le_of_dvd hn1 ha).trans hnQ⟩, hsq n,
        Nat.Coprime.of_dvd_left ha hc⟩⟩
  have hinj : Set.InjOn f U := by
    intro n _ m _ he
    have hb := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    exact (hba n).symm.trans ((congrArg₂ (fun i j : ℕ => i ^ 2 * j) hb ha).trans (hba m))
  let g (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) * z.1)) * (1 / (z.2 : ℝ))
  have hs : 0 ≤ ∑ r ∈ S, (1 : ℝ) / r := by positivity
  have htwo : (∑ i ∈ Icc 1 Q, 1 / ((i : ℝ) * i)) ≤ 2 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    · have hp : 1 ≤ Q := by omega
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hh := LeanLab.ChenExplicit.sum_inv_sq_le 2 (Q + 1) (by decide)
      norm_num at hh ⊢
      linarith
  calc _ ≤ ∑ n ∈ U, (1 : ℝ) / n := LeanLab.PNTPort.BVMax.coprime_harm_ge q Q hq
       _ = ∑ z ∈ U.image f, g z := by
         rw [sum_image hinj]
         apply sum_congr rfl
         intro n _
         have he : (b n : ℝ) ^ 2 * a n = n := by exact_mod_cast hba n
         change 1 / (n : ℝ) = 1 / ((b n : ℝ) * b n) * (1 / (a n : ℝ))
         calc _ = 1 / ((b n : ℝ) ^ 2 * a n) := congrArg (fun v : ℝ => 1 / v) he.symm
              _ = _ := by rw [sq, one_div, mul_inv]; ring
       _ ≤ ∑ z ∈ (Icc 1 Q) ×ˢ S, g z := by
         apply sum_le_sum_of_subset_of_nonneg
         · exact image_subset_iff.mpr hmap
         · intro z _ _
           dsimp [g]
           positivity
       _ = (∑ i ∈ Icc 1 Q, 1 / ((i : ℝ) * i)) * ∑ r ∈ S, (1 : ℝ) / r := by
         rw [sum_product, sum_mul]
         exact sum_congr rfl fun i _ => by simp only [g, mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_right htwo hs

/-- Jutila 1977 pages 50 and 52, displays 2.11 and 3.2.
After the factor q over phi q the constant pseudocharacter coefficient
is at least log D over 200. No lower bound on phi q over q is needed. -/
theorem jutila_pseudo_one_lower780 {D : ℝ} (hD : 1 < D) (q : ℕ) (hq : 1 ≤ q) :
    Real.log D / 200 ≤ ((q : ℝ) / q.totient) * Density637.pseudo D q 1 := by
  rw [Density637.pseudo_one]
  let R := D ^ (1 / 100 : ℝ)
  have hRp : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hlog : (1 / 100 : ℝ) * Real.log D ≤ Real.log ((⌊R⌋₊ : ℝ) + 1) := by
    rw [← Real.log_rpow (by linarith : 0 < D)]
    exact Real.log_le_log hRp (Nat.lt_floor_add_one R).le
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := jutila_squarefree_harmonic780 q ⌊R⌋₊ hq
  have hprod := mul_le_mul_of_nonneg_left hlog (div_nonneg hφ.le hqR.le)
  have htotal := mul_le_mul_of_nonneg_left (hprod.trans hh) (div_nonneg hqR.le hφ.le)
  have hc : ((q : ℝ) / q.totient) * ((q.totient : ℝ) / q * (1 / 100 * Real.log D)) =
      1 / 100 * Real.log D := by field_simp
  rw [hc] at htotal
  dsimp [R] at htotal
  linarith only [htotal]

/-- Jutila 1977 pages 50 to 52, displays 2.9 and 3.2.
The common horizontal shift cancels in each nonzero Fourier index. -/
theorem jutila_detector_term780 (X H D : ℝ)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) {n : ℕ} (hn : 0 < n) :
    Density637.coefficient X H D n * Density637.vector X H D z n =
      (Detector407.sieveCoefficient (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) n : ℂ) *
        (Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) : ℂ) *
        ((z.1 : ℝ) / z.1.totient : ℂ) * (Density637.pseudo D z.1 n : ℂ) * z.2.1 n *
        (n : ℂ) ^ (-z.2.2) / (Real.log D : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℂ) ^ (-(1 - H / Real.log X) : ℂ) *
      (n : ℂ) ^ (-(z.2.2 - (1 - H / Real.log X : ℂ))) = (n : ℂ) ^ (-z.2.2) := by
    rw [← Complex.cpow_add _ _ hn0]
    congr 1
    ring
  unfold Density637.coefficient Density637.vector
  rw [← he]
  ring

/-- Jutila 1977 pages 50 to 52, displays 2.11 and 3.2.
The normalized constant term of the smoothed polynomial is bounded
below by exp of minus one over 200 uniformly in the character. -/
theorem jutila_detector_one780 (X H : ℝ) {D : ℝ} (hD : 1 < D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) :
    Real.exp (-1) / 200 ≤ ‖Density637.coefficient X H D 1 * Density637.vector X H D z 1‖ := by
  have hDp : 0 < D := by linarith
  have hlog := Real.log_pos hD
  have hY : 1 ≤ D ^ (28 / 25 : ℝ) := Real.one_le_rpow hD.le (by norm_num)
  have hsm : Real.exp (-1) ≤ Real.exp (-(1 : ℝ) / D ^ (28 / 25 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm := jutila_pseudo_one_lower780 hD z.1 hq
  have he := Detector407.sieveCoefficient_small (z1 := D ^ (57 / 100 : ℝ)) (z2 := D ^ (29 / 50 : ℝ)) (n := 1)
    (by simpa only [Nat.cast_one] using (Real.one_le_rpow hD.le (by norm_num : (0 : ℝ) ≤ 57 / 100)))
  rw [jutila_detector_term780 _ _ _ _ (by decide), he]
  have hp : 0 ≤ Density637.pseudo D z.1 1 := by rw [Density637.pseudo_one]; positivity
  simp only [ite_true, Nat.cast_one, Complex.ofReal_one, one_mul, Complex.one_cpow, mul_one,
    map_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_pos hlog, abs_of_pos (Real.exp_pos _)]
  have hφ : (0 : ℝ) < z.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < z.1 := by exact_mod_cast hq
  rw [abs_of_nonneg (Nat.cast_nonneg z.1), Complex.norm_natCast]
  rw [le_div_iff₀ hlog]
  have hprod := mul_le_mul hsm hm (by positivity) (Real.exp_pos _).le
  linarith only [hprod]

/-- Jutila 1977 page 49, displays 2.5 and 2.6.
The logarithmic sieve weight has absolute value at most one. -/
theorem jutila_weight_abs780 {z1 z2 : ℝ} (h1 : 0 < z1) (hz : z1 < z2) (d : ℕ) :
    |Detector407.sieveWeight z1 z2 d| ≤ 1 := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  unfold Detector407.sieveWeight
  split_ifs with ha hb
  · exact hμ
  · have hdp : (0 : ℝ) < d := lt_trans h1 (lt_of_not_ge ha)
    have hlog := Real.log_pos ((one_lt_div h1).mpr hz)
    have hratio : Real.log (z2 / d) ≤ Real.log (z2 / z1) :=
      Real.log_le_log (div_pos (h1.trans hz) hdp) (div_le_div_of_nonneg_left (h1.trans hz).le h1 (le_of_not_ge ha))
    have hpos := Real.log_nonneg ((one_le_div hdp).mpr hb)
    rw [abs_div, abs_mul, abs_of_pos hlog, abs_of_nonneg hpos, div_le_one hlog]
    exact (mul_le_of_le_one_left hpos hμ).trans hratio
  · simp

/-- Jutila 1977 pages 49 and 50. The absolute divisor coefficient is at
most the upper sieve cutoff for every integer, uniformly in that integer. -/
theorem jutila_sieve_abs780 {z1 z2 : ℝ} (h1 : 0 < z1) (hz : z1 < z2) (n : ℕ) :
    |Detector407.sieveCoefficient z1 z2 n| ≤ z2 := by
  classical
  let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2)
  have hsub : S ⊆ Icc 1 ⌊z2⌋₊ := by
    intro d hd
    obtain ⟨hn, hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, Nat.le_floor hb⟩
  have heq : Detector407.sieveCoefficient z1 z2 n =
      ∑ d ∈ S, Detector407.sieveWeight z1 z2 d := by
    unfold Detector407.sieveCoefficient
    symm
    apply sum_subset (filter_subset _ _)
    intro d hn hd
    apply Detector407.sieveWeight_large hz.le
    exact lt_of_not_ge fun h => hd (mem_filter.mpr ⟨hn, h⟩)
  rw [heq]
  calc _ ≤ ∑ d ∈ S, |Detector407.sieveWeight z1 z2 d| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun d _ => jutila_weight_abs780 h1 hz d
       _ = S.card := by simp
       _ ≤ (⌊z2⌋₊ : ℝ) := by exact_mod_cast (show S.card ≤ ⌊z2⌋₊ by simpa using card_le_card hsub)
       _ ≤ z2 := Nat.floor_le (h1.trans hz).le

/-- Jutila 1977 pages 50 and 54. Each pseudocharacter summand has absolute
value at most one. The whole coefficient costs at most the r cutoff. -/
theorem jutila_pseudo_abs780 {D : ℝ} (hD : 0 ≤ D) (q n : ℕ) :
    |Density637.pseudo D q n| ≤ D ^ (1 / 100 : ℝ) := by
  classical
  let R := D ^ (1 / 100 : ℝ)
  let S := (Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  have hterm (r : ℕ) (hr : r ∈ S) :
      |(∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))) / r| ≤ 1 := by
    have hrp := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hgp := Nat.gcd_pos_of_pos_right n hrp
    have hprod := Nat.le_of_dvd hgp (Nat.prod_primeFactors_dvd (Nat.gcd n r))
    rw [abs_div, show |(r : ℝ)| = r from abs_of_nonneg (Nat.cast_nonneg r), div_le_one (by exact_mod_cast hrp : (0 : ℝ) < r),
      abs_prod]
    calc _ ≤ ∏ p ∈ (Nat.gcd n r).primeFactors, (p : ℝ) := by
             apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
             intro p hp
             have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
             exact abs_le.mpr ⟨by linarith, by linarith⟩
         _ ≤ r := by
             rw [← Nat.cast_prod]
             exact_mod_cast hprod.trans (Nat.le_of_dvd hrp (Nat.gcd_dvd_right _ _))
  unfold Density637.pseudo
  calc _ ≤ ∑ r ∈ S, |(∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))) / r| :=
          abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum hterm
       _ = S.card := by simp
       _ ≤ (⌊R⌋₊ : ℝ) := by
         have hh : S.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card (filter_subset _ _)
         simp at hh
         exact_mod_cast hh
       _ ≤ _ := Nat.floor_le (Real.rpow_nonneg hD _)

/-- Jutila 1977 pages 50 to 52. The normalized smoothed terms have a
uniform exponential majorant whenever the zero is in the right half plane. -/
theorem jutila_detector_majorant780 (X H : ℝ) {D : ℝ} (hD : Real.exp 1 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) {n : ℕ} (hn : 0 < n) :
    ‖Density637.coefficient X H D n * Density637.vector X H D z n‖ ≤
      D ^ 3 * Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) := by
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hDp : 0 < D := by linarith
  have hL : 1 ≤ Real.log D := (Real.le_log_iff_exp_le hDp).mpr hD
  have hp : (D ^ (57 / 100 : ℝ)) < D ^ (29 / 50 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
  have hw := (jutila_sieve_abs780 (Real.rpow_pos_of_pos hDp _) hp n).trans
    (show D ^ (29 / 50 : ℝ) ≤ D by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num : (29 / 50 : ℝ) ≤ 1))
  have hpseudo := (jutila_pseudo_abs780 hDp.le z.1 n).trans
    (show D ^ (1 / 100 : ℝ) ≤ D by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num : (1 / 100 : ℝ) ≤ 1))
  have hφ : (1 : ℝ) ≤ z.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (z.1 : ℝ) / z.1.totient ≤ D := (div_le_self (Nat.cast_nonneg _) hφ).trans hqD
  have hpow : ‖(n : ℂ) ^ (-z.2.2)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hqabs : |(z.1 : ℝ)| = (z.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [jutila_detector_term780 _ _ _ _ hn]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    hqabs, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < Real.log D)]
  apply (div_le_self (by positivity) hL).trans
  calc _ ≤ D * Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) * D * D * 1 * 1 := by
             gcongr
             exact z.2.1.norm_le_one _
       _ = _ := by ring

/-- Jutila 1977 page 52, before display 3.2. The exponential tail above
the floor of Y times A is at most Y plus one times exp of minus A. -/
theorem jutila_exponential_tail780 {Y : ℝ} (hY : 0 < Y) (A : ℝ) :
    Summable (fun k : ℕ => Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y)) ∧
    (∑' k : ℕ, Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y)) ≤
      (Y + 1) * Real.exp (-A) := by
  let t := Real.exp (-(1 / Y))
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hY))
  have hg := summable_geometric_of_lt_one ht.le ht1
  have hdom (k : ℕ) : Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y) ≤ Real.exp (-A) * t ^ k := by
    dsimp [t]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    rw [div_le_iff₀ hY]
    have hfloor := Nat.lt_floor_add_one (Y * A)
    field_simp
    linarith
  have hs := (hg.mul_left (Real.exp (-A))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hdom
  refine ⟨hs, ?_⟩
  apply (hs.tsum_le_tsum hdom (hg.mul_left _)).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht.le ht1, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hexp := Real.add_one_le_exp (1 / Y)
  have hratio : t ≤ Y / (Y + 1) := by
    dsimp [t]
    rw [Real.exp_neg]
    have h := inv_anti₀ (by positivity : 0 < 1 / Y + 1) hexp
    exact h.trans_eq (by field_simp; ring)
  rw [inv_le_comm₀ (by linarith : 0 < 1 - t) (by positivity : 0 < Y + 1)]
  have hh := (le_div_iff₀ (by positivity : 0 < Y + 1)).mp hratio
  rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < Y + 1)]
  linarith

/-- Jutila 1977 page 52, the upper truncation before display 3.2.
The entire omitted tail of the smoothed detector has norm at most two
over D, uniformly in the right half plane and the permitted conductors. -/
theorem jutila_detector_tail780 (X H : ℝ) {D : ℝ} (hD : Real.exp 6 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) :
    let K := ⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊
    let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
    Summable (fun k : ℕ => f (K + 1 + k)) ∧
      ‖∑' k : ℕ, f (K + 1 + k)‖ ≤ 2 / D := by
  intro K f
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have hD1 : Real.exp 1 ≤ D := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 6)).trans hD
  have hone : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hD
  have hL := (Real.le_log_iff_exp_le hD0).mpr hD
  let Y := D ^ (28 / 25 : ℝ)
  have hY : 0 < Y := Real.rpow_pos_of_pos hD0 _
  obtain ⟨hg, htail⟩ := jutila_exponential_tail780 hY (Real.log D ^ 2)
  have hdom (k : ℕ) : ‖f (K + 1 + k)‖ ≤ D ^ 3 * Real.exp (-((K + 1 + k : ℕ) : ℝ) / Y) :=
    jutila_detector_majorant780 X H hD1 z hq hqD hρ (by omega)
  have hs := Summable.of_norm_bounded (hg.mul_left (D ^ 3)) hdom
  refine ⟨hs, ?_⟩
  have hex : Real.exp (-(Real.log D ^ 2)) ≤ (D ^ 6)⁻¹ := by
    rw [← Real.exp_log hD0] at ⊢
    rw [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    norm_num
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log D) (by linarith : 0 ≤ Real.log D - 6)]
  have hY2 : Y ≤ D ^ 2 := by
    rw [show D ^ 2 = D ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hy' : Y + 1 ≤ 2 * D ^ 2 := by nlinarith [sq_nonneg (D - 1)]
  calc _ ≤ ∑' k : ℕ, ‖f (K + 1 + k)‖ := norm_tsum_le_tsum_norm hs.norm
       _ ≤ ∑' k : ℕ, D ^ 3 * Real.exp (-((K + 1 + k : ℕ) : ℝ) / Y) :=
         hs.norm.tsum_le_tsum hdom (hg.mul_left _)
       _ ≤ D ^ 3 * ((Y + 1) * Real.exp (-(Real.log D ^ 2))) := by
         rw [tsum_mul_left]
         exact mul_le_mul_of_nonneg_left htail (by positivity)
       _ ≤ D ^ 3 * ((2 * D ^ 2) * (D ^ 6)⁻¹) := by
         gcongr
       _ = 2 / D := by field_simp

/-- Jutila 1977 pages 50 and 52, displays 2.9 and 3.2. The full smoothed
series is the sum of its constant term, the finite detector and the
exponential tail. This identity uses the native support and coefficients. -/
theorem jutila_detector_decomposition780 (X H : ℝ) {D : ℝ} (hD : Real.exp 6 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) :
    let K := ⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊
    let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
    Summable f ∧ (∑' n, f n) = f 1 + (∑ n ∈ Density637.support D, f n) +
      ∑' k : ℕ, f (K + 1 + k) := by
  classical
  intro K f
  obtain ⟨hs, _⟩ := jutila_detector_tail780 X H hD z hq hqD hρ
  have hs' : Summable (fun k => f (k + (K + 1))) := by simpa only [Nat.add_comm] using hs
  have hf := (summable_nat_add_iff (K + 1)).mp hs'
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have hL : 6 ≤ Real.log D := (Real.le_log_iff_exp_le hD0).mpr hD
  have hD1 : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hD
  have hY := Real.one_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ 28 / 25)
  have hZ := Real.one_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ 57 / 100)
  have hK : 1 ≤ K := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hY (by nlinarith))
  have hin : 1 ∈ range (K + 1) := by simp; omega
  have hsub : Density637.support D ⊆ (range (K + 1)).erase 1 := by
    intro n hn
    obtain ⟨hm, hz⟩ := mem_filter.mp hn
    obtain ⟨_, hhi⟩ := mem_Icc.mp hm
    apply mem_erase.mpr
    refine ⟨?_, mem_range.mpr (Nat.lt_succ_of_le hhi)⟩
    rintro rfl
    norm_num at hz
    linarith
  have hlow : ∑ n ∈ Density637.support D, f n = ∑ n ∈ (range (K + 1)).erase 1, f n := by
    apply sum_subset hsub
    intro n hn hnot
    have hz : (n : ℝ) ≤ D ^ (57 / 100 : ℝ) := by
      by_contra hh
      have hgt := lt_of_not_ge hh
      have hn1 : 1 ≤ n := by exact_mod_cast (le_trans hZ hgt.le)
      have hh' := mem_range.mp (mem_erase.mp hn).2
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, Nat.lt_succ_iff.mp hh'⟩, hgt⟩)
    have he := Detector407.sieveCoefficient_small (z2 := D ^ (29 / 50 : ℝ)) hz
    simp [f, Density637.coefficient, he, (mem_erase.mp hn).1]
  refine ⟨hf, ?_⟩
  rw [hlow, add_sum_erase _ _ hin]
  simpa only [Nat.add_comm] using (Summable.sum_add_tsum_nat_add (K + 1) hf).symm

/-- Jutila 1977 pages 50 to 52, Lemma 6 and display 3.2.
Smallness of the full smoothed series at the zero implies the exact
finite detector bound. The contour estimate is the analytic hypothesis. -/
theorem jutila_zero_detector_of_smooth780
    (hsmooth : ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ, ∀ X P : ℝ,
      X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
        ∀ z ∈ EZero X H T P,
          ‖∑' n, Density637.coefficient X H (P ^ 2 * T) n *
            Density637.vector X H (P ^ 2 * T) z n‖ ≤ Real.exp (-1) / 800) :
    ∃ c : ℝ, 0 < c ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
          c ≤ ‖∑ n ∈ Density637.support (P ^ 2 * T), Density637.coefficient X H (P ^ 2 * T) n *
            Density637.vector X H (P ^ 2 * T) z n‖ := by
  refine ⟨Real.exp (-1) / 400, by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Xc, D0, hc⟩ := hsmooth H T hH hT
  let M := max D0 (max (Real.exp 6) (1600 / Real.exp (-1)))
  obtain ⟨Xb, hb⟩ := Decomp407a.bounded_moduli_empty H T M
  refine ⟨max Xc (max Xb (Real.exp H)), ?_⟩
  intro X P hX hP hTP hPX z hz
  have hmax := (le_max_right Xc (max Xb (Real.exp H))).trans hX
  have hPM : M ≤ P := by
    by_contra hh
    rw [hb X P ((le_max_left _ _).trans hmax) (le_of_not_ge hh)] at hz
    exact hz.elim
  let D := P ^ 2 * T
  have hPD : P ≤ D := by
    dsimp [D]
    have hh := mul_le_mul_of_nonneg_left hT (sq_nonneg P)
    nlinarith
  have hMD := hPM.trans hPD
  have hbase := (le_max_right D0 (max (Real.exp 6) (1600 / Real.exp (-1)))).trans hMD
  have hlarge := (le_max_left (Real.exp 6) (1600 / Real.exp (-1))).trans hbase
  have hpoint := hc X P ((le_max_left _ _).trans hX) hP hTP hPX ((le_max_left _ _).trans hMD) z hz
  have hqx := hz.2.1.trans hPD
  have hXp : 0 < X := (Real.exp_pos H).trans_le ((le_max_right _ _).trans hmax)
  have hL := (Real.le_log_iff_exp_le hXp).mpr ((le_max_right _ _).trans hmax)
  have hρ : 0 ≤ z.2.2.re := by
    have hh := (div_le_one (by linarith : 0 < Real.log X)).mpr hL
    linarith [hz.2.2.2.2.1]
  obtain ⟨_, hdec⟩ := jutila_detector_decomposition780 X H hlarge z hz.1 hqx hρ
  obtain ⟨_, htail⟩ := jutila_detector_tail780 X H hlarge z hz.1 hqx hρ
  have hconst := jutila_detector_one780 X H
    ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 6)).trans_le hlarge) z hz.1
  have ht : 2 / D ≤ Real.exp (-1) / 800 := by
    rw [div_le_iff₀ ((Real.exp_pos _).trans_le hlarge)]
    have hh := (div_le_iff₀ (Real.exp_pos _)).mp ((le_max_right _ _).trans hbase)
    linarith
  let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
  let S := ∑ n ∈ Density637.support D, f n
  let E := ∑' k : ℕ, f (⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊ + 1 + k)
  have heq : f 1 = (∑' n, f n) - S - E := by
    change (∑' n, f n) = f 1 + S + E at hdec
    rw [hdec]
    abel
  have htri : ‖f 1‖ ≤ ‖∑' n, f n‖ + ‖S‖ + ‖E‖ := by
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  change Real.exp (-1) / 200 ≤ ‖f 1‖ at hconst
  change ‖∑' n, f n‖ ≤ _ at hpoint
  change ‖E‖ ≤ _ at htail
  change _ ≤ ‖S‖
  linarith only [hconst, hpoint, htri, htail.trans ht]

end LeanLab.LPZ2007
