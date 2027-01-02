/-
Split of theorem l30s_G2_odd_piece in LeanLab.BHP1997.SPLIT_l30s_G2_block into two
leaves by the residue-class cut of the odd divisor filter modulo four: the terms with
n congruent to one modulo four and the remaining odd terms n not congruent to one
modulo four. Each leaf is the display 5.1 weighted integral estimate with the
exceptional set cardinality bound for one smaller part of the odd one dyadic block G2
coefficient sum, and the assembly theorem l30s_G2_odd_piece_split has the exact target
statement and is proved from the two leaves through the available summation theorem
l30s_sumU, without using the target theorem. The leaves end in sorry. New file, no new
definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l30s_G2_block

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
/-! ### Private helpers for the two leaves, tag r8x3v -/
private theorem divisors_mul_card_le_r8x3v (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le
private theorem divisor_pow_succ_le_r8x3v (r n : ℕ) : (n.divisors.card : ℝ) ^ (r + 1) ≤ ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
      simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := divisors_mul_card_le_r8x3v d (n / d)
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hτ
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r
private theorem divisor_harmonic_recurrence_r8x3v (r M : ℕ) : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors)
  let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by
    intro p hp
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    have hd : p.2 = q.2 := congrArg Prod.fst he
    have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he
    have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hd := (Finset.mem_sigma.mp hp).2
    have hqpos : 1 ≤ p.1 / p.2 := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro he
      have hh := hmul p hp
      rw [he, mul_zero] at hh
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩,
      Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤ ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp
      dsimp only [e]
      rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn
      positivity
  calc
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤ ∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
      apply Finset.sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_right (divisor_pow_succ_le_r8x3v r n) (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by
      simp_rw [Finset.sum_div]
      exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
private theorem divisor_harmonic_moment_r8x3v (r M : ℕ) : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ≤ (1 + Real.log M) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero, pow_one, one_div,
      harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  | succ r ih =>
    apply (divisor_harmonic_recurrence_r8x3v r M).trans
    calc
      (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 ≤ ((1 + Real.log M) ^ (2 ^ r)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]
private theorem integral_shift_pow_r8x3v (s : ℝ) (hs : 1 < s) : ∫ x : ℝ in Set.Ioi (0 : ℝ), (x + 1) ^ (-s) = 1 / (s - 1) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) ((x + 1) ^ (-s)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hx1 : 0 < x + 1 := by linarith
    have h := (((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := 1 - s) (Or.inl hx1.ne')).div_const (1 - s)
    have hder : (1 * (1 - s) * (x + 1) ^ (1 - s - 1) / (1 - s)) = (x + 1) ^ (-s) := by
      rw [show (1 - s - 1 : ℝ) = -s by ring]
      have h1s : 1 - s ≠ 0 := by linarith
      field_simp
    have h'' : HasDerivAt (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) ((x + 1) ^ (-s)) x := by
      simpa only [id_eq, hder] using h
    exact h''
  have hint : IntegrableOn (fun x : ℝ => (x + 1) ^ (-s)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hlim : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) Filter.atTop (nhds 0) := by
    have hPa : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s)) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (y := -(1 - s)) (by linarith)).comp (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
      have hfun : (fun t : ℝ => (t + 1) ^ (1 - s)) =
          fun t : ℝ => (t + 1) ^ (-( -(1 - s))) := by
        funext t; congr 1; ring
      rw [hfun]; exact h
    simpa using hPa.div_const (1 - s)
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) (f' := fun x : ℝ => (x + 1) ^ (-s)) hderiv hint hlim
  rw [hmain]
  have hf0 : ((0 : ℝ) + 1) ^ (1 - s) / (1 - s) = 1 / (1 - s) := by simp
  rw [hf0, zero_sub]
  have hne : s - 1 ≠ 0 := by linarith
  have hneg : (1 : ℝ) - s = -(s - 1) := by ring
  rw [hneg]
  field_simp
private theorem tsum_nat_rpow_le_r8x3v (s : ℝ) (hs : 1 < s) : (∑' n : ℕ, ((n : ℝ) ^ (-s))) ≤ 1 + 1 / (s - 1) := by
  let g : ℝ → ℝ := fun t => (t + 1) ^ (-s)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -s) (by linarith)
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hle : x + 1 ≤ y + 1 := by linarith
    simpa only [g] using h (show (0:ℝ) < x + 1 by linarith) (show (0:ℝ) < y + 1 by linarith) hle
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _
  have hmain := hanti.tsum_le_integral hint hnonneg
  have hg0 : g 0 = 1 := by simp [g]
  have hintval : (∫ x : ℝ in Set.Ioi (0 : ℝ), g x) = 1 / (s - 1) :=
    integral_shift_pow_r8x3v s hs
  rw [hg0, hintval] at hmain
  have hf : Summable (fun n : ℕ => ((n : ℝ) ^ (-s))) := by
    simpa using (Real.summable_nat_rpow (p := -s)).mpr (by linarith : -s < -1)
  have hsum : (∑' n : ℕ, g n) = (∑' n : ℕ, ((n : ℝ) ^ (-s))) := by
    have hf0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
      rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
    have hnext : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) = ∑' n : ℕ, g n := by
      apply tsum_congr; intro n; simp [g]
    rw [← hnext]
    symm
    rw [hf.tsum_eq_zero_add, hf0, zero_add]
  rw [← hsum]
  exact hmain
private theorem rpow_sum_geometric_eq_r8x3v (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 0 < s) : (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s)) = (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hterm : ∀ e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ e := by
    intro e
    have hcast : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by push_cast; ring
    rw [hcast]
    rw [← Real.rpow_natCast (p : ℝ) e]
    rw [← Real.rpow_mul hpR.le (e : ℝ) (-s)]
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) e]
    rw [← Real.rpow_mul hpR.le (-s) (e : ℝ)]
    congr 1
    ring
  have hsum : (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s)) = ∑' e : ℕ, ((p : ℝ) ^ (-s)) ^ e := by
    apply tsum_congr; intro e; exact hterm e
  rw [hsum]
  have hq0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hpR.le _
  have hq1 : (p : ℝ) ^ (-s) < 1 := by
    have hneg : -s < 0 := by linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hp2 hneg
  exact tsum_geometric_of_lt_one hq0 hq1
private theorem euler_product_le_r8x3v (z s : ℝ) (hz : 1 < z) (hs : 1 < s) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹) ≤ 1 + 1 / (s - 1) := by
  classical
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-s)
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    by_cases hm : m = 0
    · subst hm
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hmn
      subst hn; simp [f]
    by_cases hn : n = 0
    · subst hn
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hmn
      subst hm1; simp [f]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [f, if_neg hm, if_neg hn, if_neg hmn0]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  have hsumm : Summable (fun n : ℕ => ‖f n‖) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (-s))) := by
      simpa using (Real.summable_nat_rpow (p := -s)).mpr (by linarith : -s < -1)
    have hfun : (fun n : ℕ => ‖f n‖) = fun n : ℕ => ((n : ℝ) ^ (-s)) := by
      funext n
      by_cases hn : n = 0
      · subst hn
        have he : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
          rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
        simp only [f, if_pos rfl, norm_zero]; exact he.symm
      · have hpos : 0 ≤ ((n : ℝ) ^ (-s)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        simp [f, hn, abs_of_nonneg hpos]
    rw [hfun]; exact hbase
  have he := EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers (R := ℝ) hf1 hmul hsumm S
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hfilter : (∏ p ∈ S with Nat.Prime p, ∑' e : ℕ, f (p ^ e)) = ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    rw [Finset.filter_true_of_mem hSprime]
    apply Finset.prod_congr rfl
    intro p hp
    have htermf : (∑' e : ℕ, f (p ^ e)) = ∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s) := by
      apply tsum_congr; intro e
      simp only [f, if_neg (pow_ne_zero e (hSprime p hp).ne_zero)]
    rw [htermf]
    exact rpow_sum_geometric_eq_r8x3v p (hSprime p hp) s (by linarith)
  rw [hfilter] at he -- he : ∏ p ∈ S, ... = ∑' m : factoredNumbers S, f m
  have hf_eq : (fun n : ℕ => f n) = fun n : ℕ => ((n : ℝ) ^ (-s)) := by
    funext n
    by_cases hn : n = 0
    · subst hn
      have he0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
      simp only [f, if_pos rfl]; exact he0.symm
    · simp [f, hn]
  have hnonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [f, if_neg hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hfsum : Summable f := by
    change Summable (fun n : ℕ => f n)
    rw [hf_eq]
    simpa using (Real.summable_nat_rpow (p := -s)).mpr (by linarith : -s < -1)
  have hle : (∑' m : ↑(Nat.factoredNumbers S), f ↑m) ≤ ∑' n : ℕ, f n :=
    Summable.tsum_subtype_le f (Nat.factoredNumbers S) hnonneg hfsum
  have htot : (∑' n : ℕ, f n) ≤ 1 + 1 / (s - 1) := by
    rw [hf_eq]
    exact tsum_nat_rpow_le_r8x3v s hs
  calc
    (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹) = ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := rfl
    _ = ∑' m : ↑(Nat.factoredNumbers S), f ↑m := he
    _ ≤ ∑' n : ℕ, f n := hle
    _ ≤ 1 + 1 / (s - 1) := htot
private theorem rpow_one_add_le_inv_rpow_r8x3v {x u C : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hCu : 0 ≤ C) (hu0 : 0 ≤ u) (hu : u ≤ C * x) :
    1 + u ≤ (1 - x) ^ (-(C + 1)) := by
  have h1x0 : 0 < 1 - x := by linarith
  have hlog : Real.log (1 + u) ≤ (C + 1) * (-Real.log (1 - x)) := by
    have h1 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
      linarith
    have h2 : u ≤ (C + 1) * x := by nlinarith -- for x in [0,1): x ≤ -log(1-x)
    have h3 : x ≤ -Real.log (1 - x) := by
      have := Real.log_le_sub_one_of_pos h1x0 -- log(1-x) ≤ (1-x)-1 = -x
      linarith
    have h4 : (C + 1) * x ≤ (C + 1) * (-Real.log (1 - x)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hexp : (1 - x) ^ (-(C + 1)) = Real.exp ((C + 1) * (-Real.log (1 - x))) := by
    rw [Real.rpow_def_of_pos h1x0]
    congr 1; ring
  rw [hexp]
  have hpos : 0 < 1 + u := by linarith
  have hlogeq : Real.log (1 + u) = Real.log (1 + u) := rfl
  calc
    1 + u = Real.exp (Real.log (1 + u)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp ((C + 1) * (-Real.log (1 - x))) := Real.exp_le_exp.mpr hlog
private theorem prod_le_prod_nonneg_r8x3v {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hle_a
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hle' : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have ih' := ih hf0' hle'
    have hgp : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg (fun i hi => le_trans (hf0' i hi) (hle' i hi))
    have hfp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0'
    exact mul_le_mul hle_a ih' hfp hga
private theorem prime_product_one_add_rpow_le_r8x3v (z : ℝ) (hz : 1 < z) {C0 : ℝ} (hC0 : 0 ≤ C0) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 + C0 * (p : ℝ) ^ (-1 + 1 / Real.log z))) ≤ (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := by
  classical
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let δ : ℝ := 1 / Real.log z
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  let D : ℝ := C0 * Real.exp 2 + 1
  have hD0 : 0 ≤ D := by
    have h0 : 0 ≤ C0 * Real.exp 2 := mul_nonneg hC0 (Real.exp_pos 2).le
    dsimp [D]; linarith
  have hδpos : 0 < δ := div_pos zero_lt_one hlogz
  have hpoint : ∀ p ∈ S, 1 + C0 * (p : ℝ) ^ (-1 + δ) ≤ (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := by
    intro p hp
    have hpS := Finset.mem_filter.mp hp
    have hpP : p.Prime := hpS.2.1
    have hpz : (p : ℝ) < z := hpS.2.2
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hpP.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.one_lt
    have hx0 : 0 ≤ (p : ℝ) ^ (-(1 + δ)) := Real.rpow_nonneg hpR.le _
    have hx1 : (p : ℝ) ^ (-(1 + δ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -(1 + δ) < 0)
    have hpδ : (p : ℝ) ^ δ ≤ Real.exp 1 := by
      have hlogp : Real.log (p : ℝ) < Real.log z := Real.log_lt_log hpR hpz
      have hbd : (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hpR]; ring_nf
      have hone : (1 : ℝ) = δ * Real.log z := by
        dsimp [δ]
        rw [one_div, inv_mul_cancel₀ hlogz.ne']
      calc (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := hbd
        _ ≤ Real.exp (δ * Real.log z) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogp.le hδpos.le)
        _ = Real.exp 1 := by rw [hone]
    have hpδ2 : (p : ℝ) ^ (2 * δ) ≤ Real.exp 2 := by
      have h2 := mul_le_mul hpδ hpδ (Real.rpow_nonneg hpR.le δ) (Real.exp_pos 1).le
      calc (p : ℝ) ^ (2 * δ) = (p : ℝ) ^ δ * (p : ℝ) ^ δ := by
            rw [← Real.rpow_add hpR]; congr 1; ring
        _ ≤ Real.exp 1 * Real.exp 1 := h2
        _ = Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    have hrel : (p : ℝ) ^ (-1 + δ) = (p : ℝ) ^ (2 * δ) * (p : ℝ) ^ (-(1 + δ)) := by
      rw [← Real.rpow_add hpR]; congr 1; ring
    have hu : C0 * (p : ℝ) ^ (-1 + δ) ≤ (C0 * Real.exp 2) * (p : ℝ) ^ (-(1 + δ)) := by
      rw [hrel, mul_assoc]
      have htmp := mul_le_mul_of_nonneg_right hpδ2 hx0
      exact mul_le_mul_of_nonneg_left htmp hC0
    exact rpow_one_add_le_inv_rpow_r8x3v hx0 hx1 (by positivity : 0 ≤ C0 * Real.exp 2) (mul_nonneg hC0 (Real.rpow_nonneg hpR.le _)) hu
  have hprod_le : (∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ))) ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := by
    apply prod_le_prod_nonneg_r8x3v
    · intro p hp
      have hpS := Finset.mem_filter.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hpS.2.1.pos
      positivity
    · intro p hp
      exact hpoint p hp
  have hnonneg_inv : ∀ p ∈ S, 0 ≤ (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ := by
    intro p hp
    have hpS := Finset.mem_filter.mp hp
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hpS.2.1.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpS.2.1.one_lt
    have hx1 : (p : ℝ) ^ (-(1 + δ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -(1 + δ) < 0)
    exact inv_nonneg.mpr (by linarith)
  have hrewrite : (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D)) = (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := by
    have h1 : ∀ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) = ((1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := by
      intro p hp
      exact Real.rpow_neg_eq_inv_rpow _ _
    rw [Finset.prod_congr rfl h1]
    exact Real.finsetProd_rpow S _ hnonneg_inv D
  have hbase_le : (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ≤ 1 + Real.log z := by
    have hE := euler_product_le_r8x3v z (1 + δ) hz (by linarith)
    have h1δ : 1 / (1 + δ - 1) = Real.log z := by
      have : (1 + δ - 1 : ℝ) = δ := by ring
      rw [this]
      dsimp [δ]
      field_simp
    have hE' := hE
    rw [h1δ] at hE'
    exact hE' 
  have hbase0 : 0 ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ :=
    Finset.prod_nonneg hnonneg_inv
  have hpow := Real.rpow_le_rpow hbase0 hbase_le hD0
  calc
    (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 + C0 * (p : ℝ) ^ (-1 + 1 / Real.log z))) = ∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ)) := by
          dsimp [S, δ]
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := hprod_le
    _ = (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := hrewrite
    _ ≤ (1 + Real.log z) ^ D := hpow
    _ = (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := rfl
private theorem primorialBelow_pos_r8x3v (z : ℝ) : 0 < Thm2.primorialBelow z := by
  unfold Thm2.primorialBelow
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos
private theorem primeFactors_primorialBelow_r8x3v (z : ℝ) : (Thm2.primorialBelow z).primeFactors = (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) := by
  classical
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  have hP0 : Thm2.primorialBelow z ≠ 0 := (primorialBelow_pos_r8x3v z).ne'
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hpP, hpdvd, _⟩
    have hmem : p ∈ S := by
      obtain ⟨q, hqS, hpq⟩ := (hpP.prime.dvd_finsetProd_iff id).mp hpdvd
      have hqP : q.Prime := (Finset.mem_filter.mp hqS).2.1
      have heq : p = q := ((Nat.dvd_prime hqP).mp hpq).resolve_left hpP.ne_one
      simpa [S, heq] using hqS
    exact hmem
  · intro hpS
    have hpP : p.Prime := (Finset.mem_filter.mp hpS).2.1
    have hpdvd : p ∣ Thm2.primorialBelow z := by
      unfold Thm2.primorialBelow
      exact Finset.dvd_prod_of_mem id hpS
    exact ⟨hpP, hpdvd, hP0⟩
private theorem card_divisors_prod_primes_r8x3v (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ((∏ p ∈ S, p).divisors.card) = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ih' := ih hsP
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [haP.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hq, haq⟩ := (haP.prime.dvd_finsetProd_iff id).mp hdvd
      have hqP : q.Prime := hsP q hq
      have heq : a = q := ((Nat.dvd_prime hqP).mp haq).resolve_left haP.ne_one
      have haq' : a ∈ s := by rwa [← heq] at hq
      exact ha haq'
    rw [Nat.Coprime.card_divisors_mul hcop, ih']
    have ha_card : a.divisors.card = 2 := by
      have h := Nat.divisors_prime_pow haP 1
      simp only [pow_one] at h
      rw [h]
      simp
    rw [ha_card]
    ring
private theorem sum_witness_divisors_le_r8x3v (z D : ℝ) (hz : 1 < z) (hD : 1 < D) (K : ℕ) : (∑ d ∈ ((Thm2.primorialBelow z).divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), ((d.divisors.card : ℕ) : ℝ) ^ (2 * K) / (d : ℝ)) ≤ D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
  classical
  let P : ℕ := Thm2.primorialBelow z
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  let C0 : ℝ := (2 : ℝ) ^ (2 * K)
  let δ : ℝ := 1 / Real.log z
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hδ0 : 0 < δ := div_pos zero_lt_one hlogz
  have hC0 : 0 ≤ C0 := by positivity
  have hPsq : Squarefree P := Decomp312c.primorial_squarefree z
  have hPne : P ≠ 0 := (primorialBelow_pos_r8x3v z).ne'
  have hPpf : P.primeFactors = S := primeFactors_primorialBelow_r8x3v z
  let term : ℕ → ℝ := fun d => ((d.divisors.card : ℕ) : ℝ) ^ (2 * K) / (d : ℝ)
  let g : ℕ → ℝ := fun d => if D ≤ (d : ℝ) then term d else 0
  have hLHS : (∑ d ∈ (P.divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), term d) = ∑ d ∈ P.divisors, g d := by
    rw [Finset.sum_filter]
  have hsq : (∑ d ∈ P.divisors, g d) = ∑ d ∈ P.divisors.filter (fun d => Squarefree d), g d := by
    rw [Finset.filter_true_of_mem]
    intro d hd
    exact hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hQ : (UniqueFactorizationMonoid.normalizedFactors P).toFinset = S := by
    rw [Nat.factors_eq]
    exact hPpf
  have hsum := Nat.sum_divisors_filter_squarefree hPne (f := g)
  rw [hQ] at hsum
  have hstep : (∑ d ∈ P.divisors.filter (fun d => Squarefree d), g d) = ∑ t ∈ S.powerset, g t.val.prod := hsum -- pointwise bound for each subset
  have hpt : ∀ t ∈ S.powerset,
      g t.val.prod ≤ D ^ (-δ) * ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) := by
    intro t ht
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    have hallprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      exact (Finset.mem_filter.mp (htS hp)).2.1
    have hallpos : ∀ p ∈ t, 0 < (p : ℝ) := by
      intro p hp
      exact_mod_cast (hallprime p hp).pos
    have hd_eq : (∏ p ∈ t, p) = t.val.prod := by
      simpa using (Finset.prod_eq_multiset_prod t id)
    have hcast : ((t.val.prod : ℕ) : ℝ) = ∏ p ∈ t, (p : ℝ) := by
      rw [← hd_eq]
      push_cast
      rfl
    have hd_pos : 0 < (t.val.prod : ℝ) := by
      rw [hcast]
      exact Finset.prod_pos hallpos
    have hcard : (t.val.prod).divisors.card = 2 ^ t.card := by
      rw [← hd_eq]
      exact card_divisors_prod_primes_r8x3v t hallprime
    have hcardpow : (((t.val.prod).divisors.card : ℕ) : ℝ) ^ (2 * K) = ∏ p ∈ t, C0 := by
      rw [hcard, Nat.cast_pow, ← pow_mul]
      calc ((2 : ℝ) ^ (t.card * (2 * K))) = C0 ^ t.card := by
            dsimp [C0]
            rw [mul_comm t.card (2 * K), pow_mul]
        _ = ∏ p ∈ t, C0 := by rw [Finset.prod_const]
    have hterm_eq : term t.val.prod = (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ)) := by
      dsimp [term]
      rw [hcardpow, hcast]
    have hCprod_nonneg : 0 ≤ ∏ p ∈ t, C0 :=
      Finset.prod_nonneg (fun _ _ => hC0)
    have hden_pos : 0 < (∏ p ∈ t, (p : ℝ)) := Finset.prod_pos hallpos
    have hprod_rpow : (∏ p ∈ t, (p : ℝ) ^ (-1 + δ)) = ((t.val.prod : ℝ)) ^ (-1 + δ) := by
      rw [Real.finsetProd_rpow t (fun p => (p : ℝ)) (fun p hp => (hallpos p hp).le) (-1 + δ)]
      rw [← hcast]
    have hprod_dist : (∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ))) = (∏ p ∈ t, C0) * ∏ p ∈ t, (p : ℝ) ^ (-1 + δ) := by
      rw [Finset.prod_mul_distrib]
    have hDinv_pos : 0 < D ^ (-δ) := Real.rpow_pos_of_pos (by linarith) _
    have hmul_one : D ^ (-δ) * (D ^ δ) = 1 := by
      rw [← Real.rpow_add (by linarith : 0 < D)]
      have : -δ + δ = 0 := by ring
      rw [this, Real.rpow_zero]
    by_cases hDle : D ≤ (t.val.prod : ℝ)
    · have hDδle : D ^ δ ≤ (t.val.prod : ℝ) ^ δ :=
        Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ D) hDle hδ0.le
      have hone : 1 ≤ D ^ (-δ) * (t.val.prod : ℝ) ^ δ := by
        calc (1 : ℝ) = D ^ (-δ) * D ^ δ := hmul_one.symm
          _ ≤ D ^ (-δ) * (t.val.prod : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hDδle hDinv_pos.le
      have hratio : (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ)) ≤
          D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) := by
        rw [div_le_iff₀ hden_pos]
        have hdeltamul : (t.val.prod : ℝ) ^ (-1 + δ) * (∏ p ∈ t, (p : ℝ)) = (t.val.prod : ℝ) ^ δ := by
          rw [hcast.symm]
          calc (t.val.prod : ℝ) ^ (-1 + δ) * (t.val.prod : ℝ) = (t.val.prod : ℝ) ^ (-1 + δ) * (t.val.prod : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
            _ = (t.val.prod : ℝ) ^ ((-1 + δ) + 1) := (Real.rpow_add hd_pos (-1 + δ) 1).symm
            _ = (t.val.prod : ℝ) ^ δ := by congr 1; ring
        have heq : D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) * (∏ p ∈ t, (p : ℝ)) = (∏ p ∈ t, C0) * (D ^ (-δ) * (t.val.prod : ℝ) ^ δ) := by
          rw [← hdeltamul]; ring
        rw [heq]
        calc (∏ p ∈ t, C0) = (∏ p ∈ t, C0) * 1 := by ring
          _ ≤ (∏ p ∈ t, C0) * (D ^ (-δ) * (t.val.prod : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hone hCprod_nonneg
      have hgval : g t.val.prod = term t.val.prod := by
        dsimp [g]; rw [if_pos hDle]
      rw [hgval, hterm_eq]
      calc (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ)) ≤ D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) := hratio
        _ = D ^ (-δ) * ((∏ p ∈ t, C0) * ∏ p ∈ t, (p : ℝ) ^ (-1 + δ)) := by
            rw [hprod_rpow]
        _ = D ^ (-δ) * ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) := by
            rw [hprod_dist]
    · have hgval : g t.val.prod = 0 := by
        dsimp [g]; rw [if_neg hDle]
      rw [hgval]
      apply mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ D) _)
      apply Finset.prod_nonneg
      intro p hp
      exact mul_nonneg hC0 (Real.rpow_nonneg (hallpos p hp).le _)
  calc
    (∑ d ∈ (P.divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), term d) = ∑ t ∈ S.powerset, g t.val.prod := by
          rw [hLHS, hsq]; exact hstep
    _ ≤ ∑ t ∈ S.powerset, D ^ (-δ) * ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) :=
        Finset.sum_le_sum hpt
    _ = D ^ (-δ) * ∑ t ∈ S.powerset, ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) := by
        rw [Finset.mul_sum]
    _ = D ^ (-δ) * ∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ)) := by
        rw [Finset.prod_one_add]
    _ ≤ D ^ (-δ) * (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := by
        apply mul_le_mul_of_nonneg_left (prime_product_one_add_rpow_le_r8x3v z hz hC0) (Real.rpow_nonneg (by linarith : 0 ≤ D) _)
    _ = D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
        dsimp [δ, C0]
private theorem phase_norm_r8x3v (a t : ℝ) : ‖Complex.exp (((a * t : ℝ) : ℂ) * I)‖ = 1 := by
  have h : ((a * t : ℝ) : ℂ) * I = ((a * t : ℝ) * I) := by simp
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (a * t)
private theorem phase_star_r8x3v (a t : ℝ) : (starRingEnd ℂ) (Complex.exp (((a * t : ℝ) : ℂ) * I)) =
      Complex.exp (((-a * t : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
private theorem phase_mul_r8x3v (a b t : ℝ) :
    Complex.exp (((a * t : ℝ) : ℂ) * I) * Complex.exp (((b * t : ℝ) : ℂ) * I) =
      Complex.exp ((((a + b) * t : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private theorem cpow_neg_I_eq_phase_r8x3v (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : (m : ℂ) ^ (-((t : ℂ) * I)) =
      Complex.exp ((((-(Real.log (m : ℝ))) * t : ℝ) : ℂ) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hm0]
  have hmlog : Complex.log (m : ℂ) = ((Real.log (m : ℝ)) : ℂ) := (Complex.ofReal_log (Nat.cast_nonneg m)).symm
  rw [hmlog]
  congr 1
  push_cast
  ring
private theorem integral_kernel_le_r8x3v (T2 Y : ℝ) (hT2 : 0 < T2) : ∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2) ≤ Real.pi / T2 := by
  have hrew : (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2)) = ∫ t in (-Y)..Y, (T2 ^ 2 + t ^ 2)⁻¹ := by
    simp only [one_div]
  rw [hrew]
  have hcalc := integral_inv_sq_add_sq (a := -Y) (b := Y) (c := T2) hT2.ne'
  rw [hcalc]
  have h1 : Real.arctan (Y / T2) - Real.arctan ((-Y) / T2) ≤ Real.pi := by
    have hup := (Real.arctan_lt_pi_div_two (Y / T2)).le
    have hlo := (Real.neg_pi_div_two_lt_arctan ((-Y) / T2)).le
    linarith
  have hinv : 0 ≤ T2⁻¹ := inv_nonneg.mpr hT2.le
  calc T2⁻¹ * (Real.arctan (Y / T2) - Real.arctan ((-Y) / T2)) ≤ T2⁻¹ * Real.pi := mul_le_mul_of_nonneg_left h1 hinv
    _ = Real.pi / T2 := by field_simp
private theorem abs_log_sub_log_ge_core_r8x3v {m n Y : ℝ} (hY : 0 < Y) (hm1 : Y < m) (hm2 : m ≤ 2 * Y) (hn1 : Y < n) (hn2 : n ≤ 2 * Y) (hmn : n ≤ m) :
    |m - n| / (2 * Y) ≤ |Real.log m - Real.log n| := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  have hlogdiv : Real.log (m / n) = Real.log m - Real.log n :=
    Real.log_div hm0.ne' hn0.ne'
  have h1 : 1 - n / m ≤ Real.log (m / n) := by
    have hinvpos : 0 < (m / n)⁻¹ := inv_pos.mpr (by positivity)
    have h := Real.log_le_sub_one_of_pos hinvpos
    have hinveq : (m / n)⁻¹ = n / m := by field_simp
    have hlog : Real.log (n / m) = -Real.log (m / n) := by
      rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']
      ring
    rw [hinveq, hlog] at h
    linarith
  have h2 : (m - n) / m = 1 - n / m := by field_simp
  have h3 : (m - n) / (2 * Y) ≤ (m - n) / m := by
    rw [div_le_div_iff₀ (by linarith : 0 < 2 * Y) hm0]
    nlinarith
  have hge : (m - n) / (2 * Y) ≤ Real.log (m / n) := by linarith [h1, h2, h3]
  have hnonneg_num : 0 ≤ m - n := by linarith
  have hnonneg_log : 0 ≤ Real.log m - Real.log n := by
    rw [← hlogdiv]
    have h0 : 0 ≤ (m - n) / (2 * Y) := div_nonneg hnonneg_num (by linarith)
    linarith
  rw [abs_of_nonneg hnonneg_num, abs_of_nonneg hnonneg_log, ← hlogdiv]
  exact hge
private theorem abs_log_sub_log_ge_r8x3v {m n Y : ℝ} (hY : 0 < Y) (hm1 : Y < m) (hm2 : m ≤ 2 * Y) (hn1 : Y < n) (hn2 : n ≤ 2 * Y) :
    |m - n| / (2 * Y) ≤ |Real.log m - Real.log n| := by
  rcases le_total n m with h | h
  · exact abs_log_sub_log_ge_core_r8x3v hY hm1 hm2 hn1 hn2 h
  · have hcore := abs_log_sub_log_ge_core_r8x3v (m := n) (n := m) hY hn1 hn2 hm1 hm2 h
    have h1 : |n - m| = |m - n| := abs_sub_comm n m
    have h2 : |Real.log n - Real.log m| = |Real.log m - Real.log n| :=
      abs_sub_comm (Real.log n) (Real.log m)
    simpa [h1, h2] using hcore
private theorem kernel_integral_phase_bound_r8x3v (T2 Y a : ℝ) (hT2 : 0 < T2) (hY : 0 ≤ Y) (ha : a ≠ 0) : ‖∫ t in (-Y)..Y, Complex.exp (((a * t : ℝ) : ℂ) * I) / ((T2 ^ 2 + t ^ 2 : ℝ) : ℂ)‖ ≤ 6 / (|a| * T2 ^ 2) := by
  have ha0 : 0 < |a| := abs_pos.mpr ha
  let w : ℝ → ℝ := fun t => 1 / (T2 ^ 2 + t ^ 2)
  let dw : ℝ → ℝ := fun t => -(2 * t) / (T2 ^ 2 + t ^ 2) ^ 2
  let U : ℝ → ℂ := fun t => ((w t : ℝ) : ℂ)
  let dU : ℝ → ℂ := fun t => ((dw t : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (((a * t : ℝ) : ℂ) * I)
  let V : ℝ → ℂ := fun t => E t / (I * (a : ℂ))
  let dV : ℝ → ℂ := fun t => E t
  have hden_ne : ∀ t : ℝ, T2 ^ 2 + t ^ 2 ≠ 0 := by
    intro t; positivity
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (dw t) t := by
    intro t
    have hden : (T2 ^ 2 + t ^ 2) ≠ 0 := hden_ne t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h : HasDerivAt (fun x : ℝ => T2 ^ 2 + x ^ 2) (0 + 2 * t) t := (hasDerivAt_const t (T2 ^ 2)).add h2
    have h' : HasDerivAt (fun x : ℝ => T2 ^ 2 + x ^ 2) (2 * t) t := by
      simpa using h
    have hinv := (hasDerivAt_const t (1 : ℝ)).div h' hden
    convert hinv using 1
    dsimp [dw]
    field_simp [hden]
    ring
  have hU_deriv : ∀ t : ℝ, HasDerivAt U (dU t) t := by
    intro t
    exact (hw_deriv t).ofReal_comp
  have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ((a * x : ℝ) : ℂ) * I) (((a : ℝ) : ℂ) * I) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => a * x) a t := by
      simpa using ((hasDerivAt_id t).const_mul a)
    have h2 := h1.ofReal_comp
    have h3 : HasDerivAt (fun x : ℝ => ((a * x : ℝ) : ℂ) * I) (((a : ℝ) : ℂ) * I) t := by
      convert h2.mul_const I using 1
    exact h3
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * (((a : ℝ) : ℂ) * I)) t := by
    intro t
    have hcomp := (Complex.hasDerivAt_exp (((a * t : ℝ) : ℂ) * I)).comp t (hlin t)
    simpa [E, Function.comp_def, mul_assoc] using hcomp
  have hIa_ne : I * (a : ℂ) ≠ 0 := by
    simp [ha]
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (dV t) t := by
    intro t
    have h := (hE_deriv t).div_const (I * (a : ℂ))
    convert h using 1
    dsimp [dV]
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    field_simp [hIa_ne, haC]
  have hcont_dU : Continuous dU := by
    have hcont_dw : Continuous dw := by
      unfold dw
      have hden : Continuous (fun t : ℝ => (T2 ^ 2 + t ^ 2) ^ 2) := by fun_prop
      exact (continuous_const.mul continuous_id |>.neg).div hden (fun t => by positivity)
    exact Complex.continuous_ofReal.comp hcont_dw
  have hcont_dV : Continuous dV := by
    dsimp [dV, E]
    fun_prop
  have hInt_dU : IntervalIntegrable dU MeasureTheory.volume (-Y) Y :=
    hcont_dU.intervalIntegrable _ _
  have hInt_dV : IntervalIntegrable dV MeasureTheory.volume (-Y) Y :=
    hcont_dV.intervalIntegrable _ _
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Y) (b := Y) (u := U) (v := V) (u' := dU) (v' := dV) (fun x _ => hU_deriv x) (fun x _ => hV_deriv x) hInt_dU hInt_dV
  have hLHS_eq : (∫ t in (-Y)..Y, Complex.exp (((a * t : ℝ) : ℂ) * I) / ((T2 ^ 2 + t ^ 2 : ℝ) : ℂ)) = ∫ t in (-Y)..Y, U t * dV t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [U, dV, E, w]
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Complex.ofReal_inv]
    congr 1
    field_simp [hden_ne t]
  have hnorm_split : ‖∫ t in (-Y)..Y, U t * dV t‖ ≤ ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := by
    rw [hip]
    calc ‖U Y * V Y - U (-Y) * V (-Y) - ∫ t in (-Y)..Y, dU t * V t‖ ≤ ‖U Y * V Y - U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ :=
          norm_sub_le _ _
      _ ≤ ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := by
          linarith [norm_sub_le (U Y * V Y) (U (-Y) * V (-Y))]
  have hVnorm : ∀ t : ℝ, ‖V t‖ = 1 / |a| := by
    intro t
    dsimp [V, E]
    rw [norm_div, phase_norm_r8x3v]
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hUnorm : ∀ t : ℝ, ‖U t‖ = w t := by
    intro t
    have hw0 : 0 ≤ w t := by
      dsimp [w]; positivity
    dsimp [U, w]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hboundary : ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ ≤ 2 / (|a| * T2 ^ 2) := by
    have h1 : ‖U Y * V Y‖ = (1 / (T2 ^ 2 + Y ^ 2)) * (1 / |a|) := by
      rw [norm_mul, hUnorm Y, hVnorm Y]
    have h2 : ‖U (-Y) * V (-Y)‖ = (1 / (T2 ^ 2 + (-Y) ^ 2)) * (1 / |a|) := by
      rw [norm_mul, hUnorm (-Y), hVnorm (-Y)]
    have hle1 : 1 / (T2 ^ 2 + Y ^ 2) ≤ 1 / T2 ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [sq_nonneg Y]
    have hle2 : 1 / (T2 ^ 2 + (-Y) ^ 2) ≤ 1 / T2 ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [sq_nonneg (-Y)]
    rw [h1, h2]
    have hinv : 0 ≤ 1 / |a| := by positivity
    calc (1 / (T2 ^ 2 + Y ^ 2)) * (1 / |a|) + (1 / (T2 ^ 2 + (-Y) ^ 2)) * (1 / |a|) = (1 / (T2 ^ 2 + Y ^ 2) + 1 / (T2 ^ 2 + (-Y) ^ 2)) * (1 / |a|) := by ring
      _ ≤ (1 / T2 ^ 2 + 1 / T2 ^ 2) * (1 / |a|) :=
          mul_le_mul_of_nonneg_right (add_le_add hle1 hle2) hinv
      _ = 2 / (|a| * T2 ^ 2) := by field_simp; ring
  have hintegralterm : ‖∫ t in (-Y)..Y, dU t * V t‖ ≤ Real.pi / (|a| * T2 ^ 2) := by
    have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (a := -Y) (b := Y) (f := fun t : ℝ => dU t * V t) (by linarith : -Y ≤ Y)
    have hpt : ∀ t ∈ Set.Icc (-Y) Y, ‖dU t * V t‖ ≤ (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) := by
      intro t ht
      rw [norm_mul]
      have hdU : ‖dU t‖ = |2 * t| / (T2 ^ 2 + t ^ 2) ^ 2 := by
        have hpos : 0 < (T2 ^ 2 + t ^ 2) ^ 2 := by positivity
        dsimp [dU, dw]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
      rw [hdU, hVnorm t]
      have hden : 0 < T2 ^ 2 + t ^ 2 := by positivity
      have hamm : 2 * |t| * T2 ≤ T2 ^ 2 + t ^ 2 := by
        nlinarith [sq_abs t, sq_nonneg (|t| - T2)]
      have hc : 2 * |t| / (T2 ^ 2 + t ^ 2) ^ 2 ≤ (1 / T2) * (1 / (T2 ^ 2 + t ^ 2)) := by
        rw [div_le_iff₀ (pow_pos hden 2)]
        have h1 : (1 / T2) * (1 / (T2 ^ 2 + t ^ 2)) = 1 / (T2 * (T2 ^ 2 + t ^ 2)) := by
          field_simp
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < T2 * (T2 ^ 2 + t ^ 2))]
        nlinarith [sq_abs t, sq_nonneg (|t| - T2), hden]
      calc |2 * t| / (T2 ^ 2 + t ^ 2) ^ 2 * (1 / |a|) = (1 / |a|) * (2 * |t| / (T2 ^ 2 + t ^ 2) ^ 2) := by
            rw [show |2 * t| = 2 * |t| by rw [abs_mul]; norm_num]; ring
        _ ≤ (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
    have hcont_rhs : Continuous (fun t : ℝ => (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2)))) := by
      have hden : Continuous (fun t : ℝ => (T2 ^ 2 + t ^ 2)) := by fun_prop
      exact continuous_const.mul (continuous_const.mul (continuous_const.div hden (fun t => hden_ne t)))
    have hcont_V : Continuous V := by
      dsimp [V, E]
      fun_prop
    have hcont_lhs : Continuous (fun t : ℝ => ‖dU t * V t‖) := (hcont_dU.mul hcont_V).norm
    have hint1 := intervalIntegral.integral_mono_on (a := -Y) (b := Y) (by linarith : -Y ≤ Y) (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) (-Y) Y) (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) (-Y) Y) hpt
    have hfac : (∫ t in (-Y)..Y, (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2)))) = (1 / |a|) * ((1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hkernel := integral_kernel_le_r8x3v T2 Y hT2
    have hcastk : (∫ t in (-Y)..Y, (1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) = (1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
    calc ‖∫ t in (-Y)..Y, dU t * V t‖ ≤ ∫ t in (-Y)..Y, ‖dU t * V t‖ := hnorm_int
      _ ≤ (1 / |a|) * ((1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2))) := by
          rw [← hfac]; exact hint1
      _ ≤ (1 / |a|) * ((1 / T2) * (Real.pi / T2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ = Real.pi / (|a| * T2 ^ 2) := by field_simp
  rw [hLHS_eq]
  calc ‖∫ t in (-Y)..Y, U t * dV t‖ ≤ ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := hnorm_split
    _ ≤ 2 / (|a| * T2 ^ 2) + Real.pi / (|a| * T2 ^ 2) := by
        linarith [hboundary, hintegralterm]
    _ = (2 + Real.pi) / (|a| * T2 ^ 2) := by ring
    _ ≤ 6 / (|a| * T2 ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.pi_lt_four]
private theorem sum_inv_dist_class_le_r8x3v {q : ℕ} (hq : 1 ≤ q) {T : Finset ℕ} {m : ℕ} (hm : m ∈ T) (hm1 : 1 ≤ m) (hclass : ∀ n ∈ T, (n : ZMod q) = (m : ZMod q)) : ∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹ ≤ (2 / (q : ℝ)) * (harmonic (T.sup id) : ℝ) := by
  classical
  let N : ℕ := T.sup id
  have hmN : m ≤ N := Finset.le_sup (f := id) hm
  have hN1 : 1 ≤ N := le_trans hm1 hmN
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  let S : Finset ℕ := T.erase m
  let A : Finset ℕ := S.filter (fun n => n < m)
  let B : Finset ℕ := S.filter (fun n => ¬ n < m)
  have hsplit : (∑ n ∈ S, (|(n : ℝ) - (m : ℝ)|)⁻¹) = ∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹ + ∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹ := by
    dsimp [A, B]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hmod_of {n : ℕ} (hnT : n ∈ T) : n ≡ m [MOD q] := by
    have := (ZMod.natCast_eq_natCast_iff n m q).mp ((hclass n hnT).trans (hclass m hm).symm)
    exact this
  have hmod_of' {n : ℕ} (hnT : n ∈ T) : m ≡ n [MOD q] := by
    have := (ZMod.natCast_eq_natCast_iff m n q).mp ((hclass m hm).trans (hclass n hnT).symm)
    exact this
  have hgupper : ∀ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹ = (1 / (q : ℝ)) * ((j : ℝ)⁻¹) := by
    intro j hj
    rw [mul_inv, one_div]
  have hsum_g : (∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹) = (1 / (q : ℝ)) * (harmonic N : ℝ) := by
    calc (∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹) = ∑ j ∈ Finset.Icc 1 N, (1 / (q : ℝ)) * ((j : ℝ)⁻¹) :=
            Finset.sum_congr rfl hgupper
      _ = (1 / (q : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
      _ = (1 / (q : ℝ)) * (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hA_le : (∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤ (1 / (q : ℝ)) * (harmonic N : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ => (m - n) / q) ↑A := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, A, S, Finset.mem_filter] at ha hb
      have ham : a < m := ha.2
      have hbm : b < m := hb.2
      have hda : q ∣ (m - a) := (hmod_of (Finset.mem_of_mem_erase ha.1)).dvd'
      have hdb : q ∣ (m - b) := (hmod_of (Finset.mem_of_mem_erase hb.1)).dvd'
      have hqa : (m - a) / q * q = m - a := Nat.div_mul_cancel hda
      have hqb : (m - b) / q * q = m - b := Nat.div_mul_cancel hdb
      have : (m - a) / q = (m - b) / q := hab
      have hma : m - a = m - b := by rw [← hqa, ← hqb, this]
      omega
    have hmap : Finset.image (fun n : ℕ => (m - n) / q) A ⊆ Finset.Icc 1 N := by
      intro j hj
      obtain ⟨n, hnA, rfl⟩ := Finset.mem_image.mp hj
      have hnm : n < m := (Finset.mem_filter.mp hnA).2
      have hnT : n ∈ T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hnA).1
      have hnv : q ∣ (m - n) := (hmod_of hnT).dvd'
      simp only [Finset.mem_Icc]
      constructor
      · have hpos : 0 < m - n := Nat.sub_pos_of_lt hnm
        exact Nat.div_pos (Nat.le_of_dvd hpos hnv) (by omega)
      · have h1 : (m - n) / q ≤ m - n := Nat.div_le_self _ _
        have hnt : n ≤ N := Finset.le_sup (f := id) hnT
        omega
    have hmain := Finset.sum_le_sum_of_injOn (f := fun n : ℕ => (|(n : ℝ) - (m : ℝ)|)⁻¹) (g := fun j : ℕ => ((q : ℝ) * (j : ℝ))⁻¹) (fun n : ℕ => (m - n) / q) hinj hmap ?_ ?_
    · calc ∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹ := hmain
        _ = (1 / (q : ℝ)) * (harmonic N : ℝ) := hsum_g
    · intro n hnA
      have hnm : n < m := (Finset.mem_filter.mp hnA).2
      have hnT : n ∈ T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hnA).1
      have hnv : q ∣ (m - n) := (hmod_of hnT).dvd'
      have hmul : ((m - n) / q : ℕ) * q = m - n := Nat.div_mul_cancel hnv
      have habs : |(n : ℝ) - (m : ℝ)| = ((m - n : ℕ) : ℝ) := by
        rw [abs_of_nonpos (by
          have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt hnm)
          linarith)]
        rw [Nat.cast_sub (le_of_lt hnm)]
        ring
      rw [habs]
      have hreal : ((m - n : ℕ) : ℝ) = (q : ℝ) * (((m - n) / q : ℕ) : ℝ) := by
        have hnat : (m - n) = q * ((m - n) / q) := (Nat.mul_div_cancel' hnv).symm
        have h1 : ((m - n : ℕ) : ℝ) = ((q * ((m - n) / q) : ℕ) : ℝ) := by exact_mod_cast hnat
        have h2 : ((q * ((m - n) / q) : ℕ) : ℝ) = (q : ℝ) * (((m - n) / q : ℕ) : ℝ) := by
          push_cast; ring
        exact h1.trans h2
      rw [hreal]
    · intro n hnA hng
      positivity
  have hB_le : (∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤ (1 / (q : ℝ)) * (harmonic N : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ => (n - m) / q) ↑B := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, B, S, Finset.mem_filter] at ha hb
      have ham : ¬ a < m := ha.2
      have hbm : ¬ b < m := hb.2
      have haS : a ∈ S := ha.1
      have hbS : b ∈ S := hb.1
      have hda : q ∣ (a - m) := (hmod_of' (Finset.mem_of_mem_erase haS)).dvd'
      have hdb : q ∣ (b - m) := (hmod_of' (Finset.mem_of_mem_erase hbS)).dvd'
      have hqa : (a - m) / q * q = a - m := Nat.div_mul_cancel hda
      have hqb : (b - m) / q * q = b - m := Nat.div_mul_cancel hdb
      have : (a - m) / q = (b - m) / q := hab
      have hma : a - m = b - m := by rw [← hqa, ← hqb, this]
      omega
    have hmap : Finset.image (fun n : ℕ => (n - m) / q) B ⊆ Finset.Icc 1 N := by
      intro j hj
      obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hj
      have hnm : ¬ n < m := (Finset.mem_filter.mp hnB).2
      have hnS : n ∈ S := (Finset.mem_filter.mp hnB).1
      have hnT : n ∈ T := Finset.mem_of_mem_erase hnS
      have hnme : n ≠ m := Finset.ne_of_mem_erase hnS
      have hnm' : m < n := lt_of_le_of_ne (Nat.le_of_not_lt hnm) (Ne.symm hnme)
      have hnv : q ∣ (n - m) := (hmod_of' hnT).dvd'
      simp only [Finset.mem_Icc]
      constructor
      · have hpos : 0 < n - m := Nat.sub_pos_of_lt hnm'
        exact Nat.div_pos (Nat.le_of_dvd hpos hnv) (by omega)
      · have h1 : (n - m) / q ≤ n - m := Nat.div_le_self _ _
        have hnt : n ≤ N := Finset.le_sup (f := id) hnT
        omega
    have hmain := Finset.sum_le_sum_of_injOn (f := fun n : ℕ => (|(n : ℝ) - (m : ℝ)|)⁻¹) (g := fun j : ℕ => ((q : ℝ) * (j : ℝ))⁻¹) (fun n : ℕ => (n - m) / q) hinj hmap ?_ ?_
    · calc ∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹ := hmain
        _ = (1 / (q : ℝ)) * (harmonic N : ℝ) := hsum_g
    · intro n hnB
      have hnm : ¬ n < m := (Finset.mem_filter.mp hnB).2
      have hnS : n ∈ S := (Finset.mem_filter.mp hnB).1
      have hnT : n ∈ T := Finset.mem_of_mem_erase hnS
      have hnme : n ≠ m := Finset.ne_of_mem_erase hnS
      have hnm' : m < n := lt_of_le_of_ne (Nat.le_of_not_lt hnm) (Ne.symm hnme)
      have hnv : q ∣ (n - m) := (hmod_of' hnT).dvd'
      have hmul : ((n - m) / q : ℕ) * q = n - m := Nat.div_mul_cancel hnv
      have habs : |(n : ℝ) - (m : ℝ)| = ((n - m : ℕ) : ℝ) := by
        rw [abs_of_nonneg (by
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hnm')
          linarith)]
        rw [Nat.cast_sub (le_of_lt hnm')]
      rw [habs]
      have hreal : ((n - m : ℕ) : ℝ) = (q : ℝ) * (((n - m) / q : ℕ) : ℝ) := by
        have hnat : (n - m) = q * ((n - m) / q) := (Nat.mul_div_cancel' hnv).symm
        have h1 : ((n - m : ℕ) : ℝ) = ((q * ((n - m) / q) : ℕ) : ℝ) := by exact_mod_cast hnat
        have h2 : ((q * ((n - m) / q) : ℕ) : ℝ) = (q : ℝ) * (((n - m) / q : ℕ) : ℝ) := by
          push_cast; ring
        exact h1.trans h2
      rw [hreal]
    · intro n hnB hng
      positivity
  calc ∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹ ≤ (1 / (q : ℝ)) * (harmonic N : ℝ) + (1 / (q : ℝ)) * (harmonic N : ℝ) := by
        rw [hsplit]; exact add_le_add hA_le hB_le
    _ = (2 / (q : ℝ)) * (harmonic (T.sup id) : ℝ) := by ring
private theorem pair_factor_eq_phase_r8x3v {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (c : ℕ → ℂ) (t : ℝ) : (c m * (m : ℂ) ^ (-((t : ℂ) * I))) * (starRingEnd ℂ) (c n * (n : ℂ) ^ (-((t : ℂ) * I))) = c m * (starRingEnd ℂ) (c n) *
          Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) := by
  rw [map_mul, cpow_neg_I_eq_phase_r8x3v m hm t, cpow_neg_I_eq_phase_r8x3v n hn t]
  rw [phase_star_r8x3v (-(Real.log (n : ℝ))) t]
  simp only [neg_neg]
  have hmul := phase_mul_r8x3v (-(Real.log (m : ℝ))) (Real.log (n : ℝ)) t
  calc (c m * Complex.exp (((-(Real.log (m : ℝ)) * t : ℝ) : ℂ) * I)) * ((starRingEnd ℂ) (c n) * Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * I)) = c m * (starRingEnd ℂ) (c n) * (Complex.exp (((-(Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) *
            Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * I)) := by ring
    _ = c m * (starRingEnd ℂ) (c n) *
          Complex.exp ((((-(Real.log (m : ℝ)) + Real.log (n : ℝ)) * t : ℝ) : ℂ) * I) := by
        rw [hmul]
    _ = c m * (starRingEnd ℂ) (c n) *
          Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) := by
        congr 2
        push_cast
        ring
private theorem continuous_phase_r8x3v (α : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (((α * t : ℝ) : ℂ) * I)) := by
  have h1 : Continuous (fun t : ℝ => (((α * t : ℝ) : ℂ) * I)) := by fun_prop
  exact Complex.continuous_exp.comp h1
private theorem continuous_weight_r8x3v {T2 : ℝ} (hT2 : 0 < T2) :
    Continuous (fun t : ℝ => (1 : ℝ) / (T2 ^ 2 + t ^ 2)) := by
  have hden : Continuous (fun t : ℝ => T2 ^ 2 + t ^ 2) := by fun_prop
  exact continuous_const.div hden (fun t => by positivity)
private theorem weighted_poly_bound_r8x3v (Y T2 : ℝ) (hY : 0 < Y) (hT2 : 0 < T2) (hY1 : 1 ≤ Y) {q : ℕ} (hq : 1 ≤ q) (hQT : (q : ℝ) * T2 ≤ Y) (T : Finset ℕ) (c : ℕ → ℂ) (hmem : ∀ m ∈ T, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) (hclass : ∀ m ∈ T, ∀ n ∈ T, (m : ZMod q) = (n : ZMod q)) : ∫ t in (-Y)..Y, ‖∑ m ∈ T, c m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 / (T2 ^ 2 + t ^ 2) ≤ (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T, ‖c m‖ ^ 2 := by
  classical
  by_cases hTempty : T = ∅
  · subst hTempty
    have hR : 0 ≤ (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ (∅ : Finset ℕ), ‖c m‖ ^ 2 := by positivity
    have hint0 : (∫ t in (-Y)..Y, ‖∑ m ∈ (∅ : Finset ℕ),
        c m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = 0 := by
      simp
    rw [hint0]; exact hR
  have hTnonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTempty
  let w : ℝ → ℝ := fun t => 1 / (T2 ^ 2 + t ^ 2)
  let F : ℝ → ℂ := fun t => ∑ m ∈ T, c m * (m : ℂ) ^ (-((t : ℂ) * I))
  let H : ℝ → ℂ := fun t => F t * (starRingEnd ℂ) (F t)
  have hm_ge1 : ∀ m ∈ T, 1 ≤ m := by
    intro m hm
    have hYm : 0 < (m : ℝ) := by linarith [(hmem m hm).1]
    have hm0 : 0 < m := by exact_mod_cast hYm
    omega
  have hH_real : ∀ t : ℝ, H t = ((‖F t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    dsimp [H]
    rw [Complex.mul_conj]
    have := Complex.normSq_eq_norm_sq (F t)
    rw [this]
  have hw_nonneg : ∀ t : ℝ, 0 ≤ w t := by
    intro t; dsimp [w]; positivity
  have hcont_F : Continuous F := by
    dsimp [F]
    apply continuous_finset_sum
    intro m hm
    have hm1 := hm_ge1 m hm
    have hmp : 0 < m := by omega
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hmp)
    have hterm : Continuous (fun t : ℝ => (m : ℂ) ^ (-((t : ℂ) * I))) := by
      have hlin : Continuous (fun t : ℝ => -((t : ℂ) * I)) := by fun_prop
      exact hlin.const_cpow (Or.inl hm0)
    exact continuous_const.mul hterm
  -- complex integral J
  let J : ℂ := ∫ t in (-Y)..Y, H t * ((w t : ℝ) : ℂ)
  have hJ_real : J = ((∫ t in (-Y)..Y, ‖F t‖ ^ 2 * w t : ℝ) : ℂ) := by
    dsimp [J]
    have hcongr : (∫ t in (-Y)..Y, H t * ((w t : ℝ) : ℂ)) = ∫ t in (-Y)..Y, ((‖F t‖ ^ 2 * w t : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hH_real t]
      push_cast
      ring
    rw [hcongr]
    exact intervalIntegral.integral_ofReal
  have htarget_eq_normJ : (∫ t in (-Y)..Y, ‖F t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = ‖J‖ := by
    have hcongr : (∫ t in (-Y)..Y, ‖F t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = ∫ t in (-Y)..Y, ‖F t‖ ^ 2 * w t := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      dsimp [w]
      rw [div_eq_mul_inv, one_div]
    rw [hcongr, hJ_real]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ ∫ t in (-Y)..Y, ‖F t‖ ^ 2 * w t := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact mul_nonneg (sq_nonneg _) (hw_nonneg t)
    exact (abs_of_nonneg hnn).symm
  -- expansion of H
  let gfun : ℕ → ℕ → ℝ → ℂ := fun m n t =>
    c m * (starRingEnd ℂ) (c n) *
      Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I)
  have hH_exp : ∀ t : ℝ, H t = ∑ m ∈ T, ∑ n ∈ T, gfun m n t := by
    intro t
    dsimp [H, F, gfun]
    rw [map_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hmT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnT
    exact pair_factor_eq_phase_r8x3v (hm_ge1 m hmT) (hm_ge1 n hnT) c t
  -- expansion of J
  let Iexp : ℕ → ℕ → ℂ := fun m n => ∫ t in (-Y)..Y, Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) * ((w t : ℝ) : ℂ)
  have hJ_exp : J = ∑ m ∈ T, ∑ n ∈ T, c m * (starRingEnd ℂ) (c n) * Iexp m n := by
    dsimp [J]
    have hcongr : (∫ t in (-Y)..Y, H t * ((w t : ℝ) : ℂ)) = ∫ t in (-Y)..Y, ∑ m ∈ T, ∑ n ∈ T,
          c m * (starRingEnd ℂ) (c n) * (Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) * ((w t : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hH_exp t]
      dsimp [gfun]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hmT
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hnT
      ring
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hmT
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro n hnT
        rw [intervalIntegral.integral_const_mul]
      · intro n hnT
        have hcont : Continuous (fun t : ℝ => c m * (starRingEnd ℂ) (c n) * (Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) * ((w t : ℝ) : ℂ))) := by
          have hp := continuous_phase_r8x3v (Real.log (n : ℝ) - Real.log (m : ℝ))
          have hw := (Complex.continuous_ofReal.comp (continuous_weight_r8x3v hT2))
          have hc : Continuous (fun _ : ℝ => c m * (starRingEnd ℂ) (c n)) := continuous_const
          exact hc.mul (hp.mul hw)
        exact hcont.intervalIntegrable _ _
    · intro m hmT
      have hcont : Continuous (fun t : ℝ => ∑ n ∈ T,
            c m * (starRingEnd ℂ) (c n) * (Complex.exp ((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) * ((w t : ℝ) : ℂ))) := by
        apply continuous_finset_sum
        intro n hnT
        have hp := continuous_phase_r8x3v (Real.log (n : ℝ) - Real.log (m : ℝ))
        have hw := (Complex.continuous_ofReal.comp (continuous_weight_r8x3v hT2))
        have hc : Continuous (fun _ : ℝ => c m * (starRingEnd ℂ) (c n)) := continuous_const
        exact hc.mul (hp.mul hw)
      exact hcont.intervalIntegrable _ _
  -- diagonal and off-diagonal bounds for Iexp
  have hdiag : ∀ m ∈ T, ‖Iexp m m‖ ≤ Real.pi / T2 := by
    intro m hmT
    have hIeq : Iexp m m = ((∫ t in (-Y)..Y, w t : ℝ) : ℂ) := by
      dsimp [Iexp]
      have hcongr : (∫ t in (-Y)..Y,
            Complex.exp ((((Real.log (m : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * I) * ((w t : ℝ) : ℂ)) =
          ∫ t in (-Y)..Y, ((w t : ℝ) : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [show (Real.log (m : ℝ) - Real.log (m : ℝ)) = 0 by ring]
        simp
      rw [hcongr]
      exact intervalIntegral.integral_ofReal
    rw [hIeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have hker := integral_kernel_le_r8x3v T2 Y hT2
      have hw_eq : (∫ t in (-Y)..Y, w t) = ∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2) := rfl
      rw [hw_eq]; exact hker
    · apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht; exact hw_nonneg t
  have hoffdiag : ∀ m ∈ T, ∀ n ∈ T, m ≠ n → ‖Iexp m n‖ ≤ 12 * Y / (|(m : ℝ) - (n : ℝ)| * T2 ^ 2) := by
    intro m hmT n hnT hne
    have hmyn : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := hmem m hmT
    have hnyn : Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y := hmem n hnT
    set α : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
    have hαne : α ≠ 0 := by
      intro hzero
      have hlog : Real.log (n : ℝ) = Real.log (m : ℝ) := by linarith
      have hposm : 0 < (m : ℝ) := by linarith [hmyn.1]
      have hposn : 0 < (n : ℝ) := by linarith [hnyn.1]
      have heq : (n : ℝ) = (m : ℝ) := Real.log_injOn_pos hposn hposm hlog
      have hnat : m = n := by exact_mod_cast heq.symm
      exact hne hnat
    have hkg := kernel_integral_phase_bound_r8x3v T2 Y α hT2 (le_of_lt hY) hαne
    have hIeq : Iexp m n = ∫ t in (-Y)..Y,
        Complex.exp (((α * t : ℝ) : ℂ) * I) / ((T2 ^ 2 + t ^ 2 : ℝ) : ℂ) := by
      dsimp [Iexp, α]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      dsimp [α, w]
      rw [div_eq_mul_inv]
      congr 1
      rw [← Complex.ofReal_inv]
      congr 1
      field_simp [show T2 ^ 2 + t ^ 2 ≠ 0 by positivity]
    rw [hIeq]
    apply le_trans hkg
    have hlogge := abs_log_sub_log_ge_r8x3v hY hmyn.1 hmyn.2 hnyn.1 hnyn.2
    have hden_pos : 0 < |α| * T2 ^ 2 := by
      have : α ≠ 0 := hαne
      positivity
    have hlogpos : 0 < |(m : ℝ) - (n : ℝ)| := by
      have hmn : (m : ℝ) ≠ (n : ℝ) := by
        intro heq; apply hne; exact_mod_cast heq
      exact abs_pos.mpr (sub_ne_zero.mpr hmn)
    have hαlower : |(m : ℝ) - (n : ℝ)| / (2 * Y) ≤ |α| := by
      have hh := hlogge
      rw [abs_sub_comm (Real.log (m : ℝ)) (Real.log (n : ℝ))] at hh
      dsimp [α]; exact hh
    have h6 : 6 / (|α| * T2 ^ 2) ≤ 6 / ((|(m : ℝ) - (n : ℝ)| / (2 * Y)) * T2 ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right hαlower (by positivity)
    refine le_trans h6 ?_
    have hEQ : 6 / ((|(m : ℝ) - (n : ℝ)| / (2 * Y)) * T2 ^ 2) =
        12 * Y / (|(m : ℝ) - (n : ℝ)| * T2 ^ 2) := by
      have hd : |(m : ℝ) - (n : ℝ)| ≠ 0 := ne_of_gt hlogpos
      field_simp [hY.ne', hd]
      ring
    rw [hEQ]
  -- sum bound
  have hnormJ_le : ‖J‖ ≤ ∑ m ∈ T, ∑ n ∈ T, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖ := by
    rw [hJ_exp]
    calc ‖∑ m ∈ T, ∑ n ∈ T, c m * (starRingEnd ℂ) (c n) * Iexp m n‖ ≤ ∑ m ∈ T, ‖∑ n ∈ T, c m * (starRingEnd ℂ) (c n) * Iexp m n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ T, ∑ n ∈ T, ‖c m * (starRingEnd ℂ) (c n) * Iexp m n‖ := by
          apply Finset.sum_le_sum; intro m hmT; exact norm_sum_le _ _
      _ = ∑ m ∈ T, ∑ n ∈ T, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖ := by
          apply Finset.sum_congr rfl; intro m hmT
          apply Finset.sum_congr rfl; intro n hnT
          rw [norm_mul, norm_mul, Complex.norm_conj]
  have hsplit : (∑ m ∈ T, ∑ n ∈ T, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) = (∑ m ∈ T, ‖c m‖ * ‖c m‖ * ‖Iexp m m‖) + (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) := by
    have h1 : ∀ m ∈ T, (∑ n ∈ T, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) = ‖c m‖ * ‖c m‖ * ‖Iexp m m‖ + ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖ := by
      intro m hmT
      rw [← Finset.add_sum_erase _ _ hmT]
    rw [Finset.sum_congr rfl (fun m hmT => h1 m hmT)]
    rw [Finset.sum_add_distrib]
  have hdiag_sum : (∑ m ∈ T, ‖c m‖ * ‖c m‖ * ‖Iexp m m‖) ≤ (4 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by
    have hlog2Y_raw : 0 ≤ Real.log (2 * Y) := by
      apply Real.log_nonneg
      linarith
    have hqT : 1 / T2 ≤ Y / ((q : ℝ) * T2 ^ 2) := by
      rw [div_le_div_iff₀ hT2 (by positivity)] -- q*T2² ≤ Y*T2^? Wait 1/T2 ≤ Y/(qT2²) iff qT2² ≤ Y T2 iff qT2 ≤ Y
      have h := hQT
      nlinarith [mul_pos hT2 hT2, mul_le_mul_of_nonneg_right hQT hT2.le]
    have hpi : Real.pi / T2 ≤ 4 * Y / ((q : ℝ) * T2 ^ 2) := by
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have h1 : Real.pi / T2 ≤ 4 / T2 := by
        exact div_le_div_of_nonneg_right hpi4 hT2.le
      have h2 : 4 / T2 ≤ 4 * Y / ((q : ℝ) * T2 ^ 2) := by
        have := mul_le_mul_of_nonneg_left hqT (by norm_num : (0:ℝ) ≤ 4)
        calc 4 / T2 = 4 * (1 / T2) := by ring
          _ ≤ 4 * (Y / ((q : ℝ) * T2 ^ 2)) := this
          _ = 4 * Y / ((q : ℝ) * T2 ^ 2) := by ring
      exact le_trans h1 h2
    have hlogge1 : (1 : ℝ) ≤ 1 + Real.log (2 * Y) := by linarith [hlog2Y_raw]
    calc (∑ m ∈ T, ‖c m‖ * ‖c m‖ * ‖Iexp m m‖) ≤ ∑ m ∈ T, ‖c m‖ ^ 2 * (Real.pi / T2) := by
          apply Finset.sum_le_sum; intro m hmT
          have := hdiag m hmT
          have hsq : ‖c m‖ * ‖c m‖ = ‖c m‖ ^ 2 := by ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (Real.pi / T2) * ∑ m ∈ T, ‖c m‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm; ring
      _ ≤ (4 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by
          have hfac : (Real.pi / T2) ≤ (4 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) := by
            have := mul_le_mul_of_nonneg_left hlogge1 (by positivity : 0 ≤ 4 * Y / ((q : ℝ) * T2 ^ 2))
            calc Real.pi / T2 ≤ 4 * Y / ((q : ℝ) * T2 ^ 2) := hpi
              _ = (4 * Y / ((q : ℝ) * T2 ^ 2)) * 1 := by ring
              _ ≤ (4 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) := by
                  exact mul_le_mul_of_nonneg_left hlogge1 (by positivity)
          exact mul_le_mul_of_nonneg_right hfac (Finset.sum_nonneg (fun m hm => sq_nonneg _))
  have hsup_le : ((T.sup id : ℕ) : ℝ) ≤ 2 * Y := by
    have hNfloor : T.sup id ≤ Nat.floor (2 * Y) := by
      apply Finset.sup_le
      intro n hn
      exact Nat.le_floor (by exact_mod_cast (hmem n hn).2)
    have hfloor : ((Nat.floor (2 * Y) : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hcast : ((T.sup id : ℕ) : ℝ) ≤ ((Nat.floor (2 * Y) : ℕ) : ℝ) := by exact_mod_cast hNfloor
    exact le_trans hcast hfloor
  have hharm_le : ∀ m ∈ T, (harmonic (T.sup id) : ℝ) ≤ 1 + Real.log (2 * Y) := by
    intro m hmT
    have hN1 : 1 ≤ T.sup id := le_trans (hm_ge1 m hmT) (Finset.le_sup (f := id) hmT)
    have hnatpos : (0 : ℝ) < (T.sup id : ℕ) := by exact_mod_cast (by omega : 0 < T.sup id)
    have hlog := Real.log_le_log hnatpos hsup_le
    have hharm := harmonic_le_one_add_log (T.sup id)
    linarith
  have hS_le : ∀ m ∈ T, (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ (2 / (q : ℝ)) * (1 + Real.log (2 * Y)) := by
    intro m hmT
    have h1 := sum_inv_dist_class_le_r8x3v hq hmT (hm_ge1 m hmT) (fun n hn => (hclass m hmT n hn).symm)
    have hsym : (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) = ∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹ := by
      apply Finset.sum_congr rfl; intro n hn; rw [abs_sub_comm]
    rw [hsym]
    have h2 : (harmonic (T.sup id) : ℝ) ≤ 1 + Real.log (2 * Y) := hharm_le m hmT
    have hnonneg : 0 ≤ 2 / (q : ℝ) := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hnonneg)
  have hAM : ∀ m ∈ T, (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) ≤ (1 / 2) * (‖c m‖ ^ 2 * (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
    intro m hmT
    have hpt : ∀ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)| ≤ ((1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2)) * (|(m : ℝ) - (n : ℝ)|)⁻¹ := by
      intro n hnE
      rw [div_eq_mul_inv]
      have hamgm : ‖c m‖ * ‖c n‖ ≤ (1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) := by
        nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
      exact mul_le_mul_of_nonneg_right hamgm (by positivity)
    calc (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) ≤ ∑ n ∈ T.erase m, ((1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2)) * (|(m : ℝ) - (n : ℝ)|)⁻¹ := Finset.sum_le_sum hpt
      _ = (1 / 2) * (‖c m‖ ^ 2 * (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.mul_sum, Finset.mul_sum]
          rw [Finset.mul_sum]
          have h1 : (∑ n ∈ T.erase m, (1 / 2) * (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) = ∑ n ∈ T.erase m, ((1 / 2) * (‖c m‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) +
                1 / 2 * (‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹)) := by
            apply Finset.sum_congr rfl; intro n hn; ring
          rw [h1, Finset.sum_add_distrib]
  have hswap : (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) = ∑ n ∈ T, ‖c n‖ ^ 2 * (∑ m ∈ T.erase n, (|(n : ℝ) - (m : ℝ)|)⁻¹) := by
    have hto : ∀ m ∈ T, (∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) = ∑ n ∈ T, if n = m then 0 else ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹ := by
      intro m hmT
      let f : ℕ → ℝ := fun n => if n = m then 0 else ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹
      have hsub := Finset.sum_subset (Finset.erase_subset m T) (f := f) (by
        intro n hnT hnErase
        have hnm : n = m := by
          by_contra hne
          exact hnErase (Finset.mem_erase.mpr ⟨hne, hnT⟩)
        simp [f, hnm])
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro n hnE
      have hnm : n ≠ m := Finset.ne_of_mem_erase hnE
      simp [f, hnm]
    rw [Finset.sum_congr rfl (fun m hmT => hto m hmT)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hnT
    let g : ℕ → ℝ := fun m => if n = m then 0 else ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹
    have hsub2 := Finset.sum_subset (Finset.erase_subset n T) (f := g) (by
      intro m hmT hmErase
      have hmn : n = m := by
        by_contra hne
        exact hmErase (Finset.mem_erase.mpr ⟨Ne.symm hne, hmT⟩)
      simp [g, hmn])
    rw [← hsub2]
    have hcongr2 : (∑ m ∈ T.erase n, g m) = ∑ m ∈ T.erase n, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹ := by
      apply Finset.sum_congr rfl
      intro m hmE
      have hmn : n ≠ m := by
        have := Finset.ne_of_mem_erase hmE
        exact Ne.symm this
      simp [g, hmn]
    rw [hcongr2]
    have hcongr3 : (∑ m ∈ T.erase n, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) = ∑ m ∈ T.erase n, ‖c n‖ ^ 2 * (|(n : ℝ) - (m : ℝ)|)⁻¹ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [abs_sub_comm]
    rw [hcongr3]
    rw [← Finset.mul_sum]
  have hoff_sum : (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) ≤ (24 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by
    have hinner1 : ∀ m ∈ T, (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) ≤ (12 * Y / T2 ^ 2) * (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by
      intro m hmT
      have hb : ∀ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖ ≤ (12 * Y / T2 ^ 2) * (‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by
        intro n hnE
        have hnT : n ∈ T := Finset.mem_of_mem_erase hnE
        have hne : m ≠ n := (Finset.ne_of_mem_erase hnE).symm
        have hib := hoffdiag m hmT n hnT hne
        have hmnpos : 0 < |(m : ℝ) - (n : ℝ)| := by
          have hmnn : (m : ℝ) ≠ (n : ℝ) := by
            intro heq; exact hne (by exact_mod_cast heq)
          exact abs_pos.mpr (sub_ne_zero.mpr hmnn)
        calc ‖c m‖ * ‖c n‖ * ‖Iexp m n‖ ≤ ‖c m‖ * ‖c n‖ * (12 * Y / (|(m : ℝ) - (n : ℝ)| * T2 ^ 2)) :=
              mul_le_mul_of_nonneg_left hib (by positivity)
          _ = (12 * Y / T2 ^ 2) * (‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by
              field_simp
      calc (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) ≤ ∑ n ∈ T.erase m, (12 * Y / T2 ^ 2) * (‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) :=
            Finset.sum_le_sum hb
        _ = (12 * Y / T2 ^ 2) * (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by rw [Finset.mul_sum]
    have hsum_bound : (∑ m ∈ T, (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|)) ≤ (2 / (q : ℝ)) * (1 + Real.log (2 * Y)) * (∑ m ∈ T, ‖c m‖ ^ 2) := by
      let K : ℝ := (2 / (q : ℝ)) * (1 + Real.log (2 * Y))
      let S : ℝ := ∑ m ∈ T, ‖c m‖ ^ 2
      have hstep1 : ∀ m ∈ T, (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) ≤ (1 / 2) * (‖c m‖ ^ 2 * K + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
        intro m hmT
        refine le_trans (hAM m hmT) ?_
        have hS := hS_le m hmT
        have hle1 : ‖c m‖ ^ 2 * (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ ‖c m‖ ^ 2 * K := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
        have hle2 : ‖c m‖ ^ 2 * (∑ n ∈ T.erase m, (|(m : ℝ) - (n : ℝ)|)⁻¹) + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹ ≤ ‖c m‖ ^ 2 * K + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹ := by
          simpa only [add_comm] using add_le_add_left hle1 (∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹)
        exact mul_le_mul_of_nonneg_left hle2 (by norm_num : (0:ℝ) ≤ 1/2)
      have hAle : (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ K * S := by
        rw [hswap]
        calc (∑ n ∈ T, ‖c n‖ ^ 2 * (∑ m ∈ T.erase n, (|(n : ℝ) - (m : ℝ)|)⁻¹)) ≤ ∑ n ∈ T, ‖c n‖ ^ 2 * K :=
              Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hS_le n hn) (sq_nonneg _))
          _ = K * S := by
              rw [← Finset.sum_mul]; dsimp [S]; ring
      calc (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) ≤ ∑ m ∈ T, (1 / 2) * (‖c m‖ ^ 2 * K + ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) :=
            Finset.sum_le_sum hstep1
        _ = (1 / 2) * (K * S + ∑ m ∈ T, ∑ n ∈ T.erase m, ‖c n‖ ^ 2 * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_add_distrib]
            congr 1
            have hsum_const : (∑ m ∈ T, ‖c m‖ ^ 2 * K) = K * S := by
              rw [← Finset.sum_mul]; dsimp [S]; ring
            exact hsum_const
        _ ≤ (1 / 2) * (K * S + K * S) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
            simpa only [add_comm] using add_le_add_left hAle (K * S)
        _ = K * S := by ring
    calc (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ * ‖Iexp m n‖) ≤ ∑ m ∈ T, (12 * Y / T2 ^ 2) * (∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := Finset.sum_le_sum hinner1
      _ = (12 * Y / T2 ^ 2) * (∑ m ∈ T, ∑ n ∈ T.erase m, ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by rw [Finset.mul_sum]
      _ ≤ (12 * Y / T2 ^ 2) * ((2 / (q : ℝ)) * (1 + Real.log (2 * Y)) * (∑ m ∈ T, ‖c m‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = (24 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by ring
  -- final assembly
  have hnorm_le_total : ‖J‖ ≤ (28 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by
    rw [hsplit] at hnormJ_le
    calc ‖J‖ ≤ (4 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 + (24 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 :=
          le_trans hnormJ_le (add_le_add hdiag_sum hoff_sum)
      _ = (28 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := by ring
  have hlog2Y : 0 ≤ Real.log (2 * Y) := by
    have : (1 : ℝ) ≤ 2 * Y := by linarith
    exact Real.log_nonneg this
  calc (∫ t in (-Y)..Y, ‖∑ m ∈ T, c m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = ‖J‖ := htarget_eq_normJ
    _ ≤ (28 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 := hnorm_le_total
    _ ≤ (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T, ‖c m‖ ^ 2 := by
        have hlog1 : (1 : ℝ) ≤ 1 + Real.log (2 * Y) := by linarith
        have hS0 : 0 ≤ ∑ m ∈ T, ‖c m‖ ^ 2 := Finset.sum_nonneg (fun m hm => sq_nonneg _)
        have hcoef : 28 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y)) ≤
            32 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y)) ^ 2 := by
          have hpos : 0 ≤ Y / ((q : ℝ) * T2 ^ 2) := by positivity
          have h1 : 28 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y)) =
              28 * (Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) := by ring
          have h2 : 32 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y)) ^ 2 =
              32 * (Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) ^ 2 := by ring
          rw [h1, h2]
          have hle : 28 * (1 + Real.log (2 * Y)) ≤ 32 * (1 + Real.log (2 * Y)) ^ 2 := by
            have := hlog1
            nlinarith
          calc 28 * (Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) = (Y / ((q : ℝ) * T2 ^ 2)) * (28 * (1 + Real.log (2 * Y))) := by ring
            _ ≤ (Y / ((q : ℝ) * T2 ^ 2)) * (32 * (1 + Real.log (2 * Y)) ^ 2) :=
                mul_le_mul_of_nonneg_left hle hpos
            _ = 32 * (Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) ^ 2 := by ring
        calc (28 * Y / ((q : ℝ) * T2 ^ 2)) * (1 + Real.log (2 * Y)) * ∑ m ∈ T, ‖c m‖ ^ 2 = (28 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y))) * ∑ m ∈ T, ‖c m‖ ^ 2 := by ring
          _ ≤ (32 * Y / ((q : ℝ) * T2 ^ 2) * (1 + Real.log (2 * Y)) ^ 2) * ∑ m ∈ T, ‖c m‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef hS0
          _ = (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T, ‖c m‖ ^ 2 := by ring
private theorem tgamma_abs_le_card_r8x3v (l : ℕ) (hl : 1 ≤ l) (w γ : ℝ) (hγ : 1 ≤ γ) :
    |upperRough l w - ∑ d ∈ (Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ)| ≤ ((l.divisors.card : ℕ) : ℝ) := by
  have hband := l30s_tgamma_band l hl w γ hγ
  have hcard_le : (((Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℝ) ≤ ((l.divisors.card : ℕ) : ℝ) := by
    have hcard : ((Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card ≤ l.divisors.card := by
      apply Finset.card_le_card
      intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mem_divisors.mpr ⟨hd.2.1, by omega⟩
    exact_mod_cast hcard
  exact le_trans hband hcard_le
private theorem tgamma_support_r8x3v (l : ℕ) (hl : 1 ≤ l) (w γ : ℝ) (hγ : 1 ≤ γ) (hne : upperRough l w - ∑ d ∈ (Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ) ≠ 0) : ∃ d ∈ (Thm2.primorialBelow w).divisors, d ∣ l ∧ γ ≤ (d : ℝ) := by
  have hband := l30s_tgamma_band l hl w γ hγ
  have hpos : 0 < (((Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℝ) := by
    have hneabs : 0 < |upperRough l w - ∑ d ∈ (Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ)| :=
      abs_pos.mpr hne
    linarith
  have hcardpos : 0 < ((Thm2.primorialBelow w).divisors.filter (fun d : ℕ => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card := by
    exact_mod_cast hpos
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hcardpos
  simp only [Finset.mem_filter] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2.1⟩
private theorem one_le_card_divisors_r8x3v {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ n.divisors.card := by
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  exact Finset.one_le_card.mpr ⟨1, hmem⟩
private theorem card_divisors_le_of_dvd_r8x3v {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hlm : l ∣ m) :
    l.divisors.card ≤ m.divisors.card := by
  apply Finset.card_le_card
  intro d hd
  have hdl : d ∣ l := Nat.dvd_of_mem_divisors hd
  have hmne : m ≠ 0 := by omega
  exact Nat.mem_divisors.mpr ⟨dvd_trans hdl hlm, hmne⟩
private theorem rpow_le_nat_pow_r8x3v {t B : ℝ} (ht : 1 ≤ t) (R : ℕ) (hB : B ≤ (R : ℝ)) :
    t ^ B ≤ t ^ R := by
  have := Real.rpow_le_rpow_of_exponent_le ht hB
  simpa only [Real.rpow_natCast] using this
private theorem nat_pow_le_of_le_r8x3v {a b : ℕ} (hab : a ≤ b) (k : ℕ) : (a : ℝ) ^ k ≤ (b : ℝ) ^ k := by
  exact pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab) k
private theorem sum_filter_dvd_le_Icc_r8x3v (J : Finset ℕ) (d N : ℕ) (hd : 0 < d) (hJpos : ∀ m ∈ J, 0 < m) (hJ : ∀ m ∈ J, d ∣ m → m / d ≤ N) (f : ℕ → ℝ) (hf : ∀ j ∈ Finset.Icc 1 N, 0 ≤ f j) : (∑ m ∈ J.filter (fun m => d ∣ m), f (m / d)) ≤ ∑ j ∈ Finset.Icc 1 N, f j := by
  classical
  let Jd : Finset ℕ := J.filter (fun m => d ∣ m)
  have hinj : Set.InjOn (fun m : ℕ => m / d) ↑Jd := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Jd, Finset.mem_filter] at ha hb
    have hda : d ∣ a := ha.2
    have hdb : d ∣ b := hb.2
    have hqa : a / d * d = a := Nat.div_mul_cancel hda
    have hqb : b / d * d = b := Nat.div_mul_cancel hdb
    change a / d = b / d at hab
    calc a = a / d * d := hqa.symm
      _ = b / d * d := by rw [hab]
      _ = b := hqb
  have hmap : Finset.image (fun m : ℕ => m / d) Jd ⊆ Finset.Icc 1 N := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_Icc]
    have hmJ : m ∈ J := (Finset.mem_filter.mp hm).1
    have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
    exact ⟨Nat.div_pos (Nat.le_of_dvd (hJpos m hmJ) hdm) hd, hJ m hmJ hdm⟩
  have hmain := Finset.sum_le_sum_of_injOn (f := fun m : ℕ => f (m / d)) (g := f) (fun m : ℕ => m / d) hinj hmap (fun m hm => le_rfl) (fun j hj hji => hf j hj)
  simpa only [Jd] using hmain
private theorem sum_le_double_sum_of_forall_exists_r8x3v {ι : Type*} [DecidableEq ι] (J D : Finset ι) (f : ι → ℝ) (rel : ι → ι → Prop) [DecidableRel rel] (hf : ∀ m ∈ J, 0 ≤ f m) (hex : ∀ m ∈ J, f m ≠ 0 → ∃ d ∈ D, rel d m) : (∑ m ∈ J, f m) ≤ ∑ d ∈ D, ∑ m ∈ J, if rel d m then f m else 0 := by
  classical
  have hpt : ∀ m ∈ J, f m ≤ f m * ((D.filter (fun d => rel d m)).card : ℝ) := by
    intro m hm
    by_cases hf0 : f m = 0
    · simp [hf0]
    · have hpos : 0 < f m := lt_of_le_of_ne (hf m hm) (Ne.symm hf0)
      obtain ⟨d, hdD, hrel⟩ := hex m hm hf0
      have hcard : (1 : ℝ) ≤ ((D.filter (fun d => rel d m)).card : ℝ) := by
        have hpos' : 0 < (D.filter (fun d => rel d m)).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hdD, hrel⟩⟩
        exact_mod_cast hpos'
      have := mul_le_mul_of_nonneg_left hcard hpos.le
      simpa using this
  calc (∑ m ∈ J, f m) ≤ ∑ m ∈ J, f m * ((D.filter (fun d => rel d m)).card : ℝ) :=
        Finset.sum_le_sum hpt
    _ = ∑ m ∈ J, ∑ d ∈ D, if rel d m then f m else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        calc f m * ((D.filter (fun d => rel d m)).card : ℝ) = ∑ d ∈ D.filter (fun d => rel d m), f m := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ = ∑ d ∈ D, if rel d m then f m else 0 := by
              rw [Finset.sum_filter]
    _ = ∑ d ∈ D, ∑ m ∈ J, if rel d m then f m else 0 :=
        Finset.sum_comm
set_option maxHeartbeats 2000000 in
private theorem coefficient_energy_fixed_r8x3v {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B C0 : ℝ} (hC0 : 0 ≤ C0) (ha : ∀ x n, |a x n| ≤ C0 * ((n.divisors.card : ℕ) : ℝ) ^ B) (P : ℕ → Prop) [DecidablePred P] (M : ℕ) (hM : ⌈max B 0⌉₊ + 2 ≤ M) (x : ℝ) (hxpos : 0 < x) (hxlog : 1 ≤ Real.log x) (hD1 : 1 < x ^ (ε / 2)) (j : ℕ) : (∑ m ∈ rightInterval ε x, ( (∑ n ∈ ((((m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter P,
        a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)) : ℝ) ) ^ 2 / (m : ℝ))
      ≤ C0 ^ 2 * 2 * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ (2 ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by
  classical
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set D : ℝ := x ^ (ε / 2) with hDdef
  set z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ)) with hzdef
  have hlogx0 : 0 < Real.log x := by linarith
  have hxexp : Real.exp 1 ≤ x := (Real.le_log_iff_exp_le hxpos).mp hxlog
  have hxgt1 : (1 : ℝ) < x := by
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1)
      simpa using this
    linarith
  have hθpos : 0 < 11 / 20 + ε := by linarith
  have hYpos : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hxpos _
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact Real.one_le_rpow hxgt1.le hθpos.le
  have hDpos : 0 < D := by rw [hDdef]; exact Real.rpow_pos_of_pos hxpos _
  have hDle : 1 ≤ D := hD1.le
  have hz_gt1 : 1 < z := by
    rw [hzdef]
    have hlogrp : 1 ≤ Real.log x ^ (9 / 10 : ℝ) :=
      Real.one_le_rpow hxlog (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1)
      simpa using this
    exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr hlogrp)
  have hlogz : Real.log z = Real.log x ^ (9 / 10 : ℝ) := by rw [hzdef, Real.log_exp]
  let Pdiv : Finset ℕ := (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => D ≤ (d : ℝ))
  let Ftr : ℕ → ℝ := fun l => upperRough l z - ∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ l ∧ (d : ℝ) ≤ D), (ArithmeticFunction.moebius d : ℝ)
  let Dset : ℕ → Finset ℕ := fun m => ((((m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter P
  let b : ℕ → ℝ := fun m => ∑ n ∈ Dset m, a x n * Ftr (m / n)
  have hDsub : ∀ m : ℕ, Dset m ⊆ m.divisors := by
    intro m n hn
    dsimp only [Dset] at hn
    have h1 := (Finset.mem_filter.mp hn).1
    have h2 := (Finset.mem_filter.mp h1).1
    have h3 := (Finset.mem_filter.mp h2).1
    exact (Finset.mem_filter.mp h3).1
  have hmemY : ∀ m ∈ rightInterval ε x, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    intro m hm
    have hm' : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
      simpa only [rightInterval, hYdef] using hm
    have hmI := Finset.mem_Ioc.mp hm'
    have hltflo : Y < (⌊Y⌋₊ : ℝ) + 1 := by simpa using Nat.lt_floor_add_one Y
    have hflo2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    constructor
    · have : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
        have hnat : ⌊Y⌋₊ + 1 ≤ m := by omega
        exact_mod_cast hnat
      linarith
    · have : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hmI.2
      linarith
  let J : Finset ℕ := rightInterval ε x
  have hJpos : ∀ m ∈ J, 0 < m := by
    intro m hm
    have hYm : 0 < (m : ℝ) := by linarith [(hmemY m hm).1]
    exact_mod_cast hYm
  let R0 : ℕ := ⌈max B 0⌉₊
  have hBR0 : B ≤ (R0 : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 ≤ ((⌈max B 0⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    exact le_trans h1 h2
  have hterm_bound : ∀ m ∈ J, ∀ n ∈ Dset m,
      |a x n * Ftr (m / n)| ≤ C0 * ((m.divisors.card : ℕ) : ℝ) ^ (R0 + 1) := by
    intro m hm n hn
    have hnm : n ∈ m.divisors := hDsub m hn
    have hnm_dvd : n ∣ m := Nat.dvd_of_mem_divisors hnm
    have hnpos : 0 < n := Nat.pos_of_mem_divisors hnm
    have hmpos : 0 < m := hJpos m hm
    have hl1 : 1 ≤ m / n := by
      have hle : n ≤ m := Nat.divisor_le hnm
      exact (Nat.one_le_div_iff hnpos).mpr hle
    have hl_dvd : m / n ∣ m := by
      refine ⟨n, ?_⟩
      rw [mul_comm]
      exact (Nat.mul_div_cancel' hnm_dvd).symm
    have hm1 : 1 ≤ m := by omega
    let tm : ℝ := ((m.divisors.card : ℕ) : ℝ)
    have htm1 : 1 ≤ tm := by
      dsimp [tm]
      exact_mod_cast one_le_card_divisors_r8x3v hm1
    have hnτ_le : n.divisors.card ≤ m.divisors.card :=
      card_divisors_le_of_dvd_r8x3v (by omega : 1 ≤ n) hm1 hnm_dvd
    have hnτ1 : 1 ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast one_le_card_divisors_r8x3v (by omega : 1 ≤ n)
    have hpowB : ((n.divisors.card : ℕ) : ℝ) ^ B ≤ tm ^ R0 := by
      have h1 : ((n.divisors.card : ℕ) : ℝ) ^ B ≤ ((n.divisors.card : ℕ) : ℝ) ^ R0 :=
        rpow_le_nat_pow_r8x3v hnτ1 R0 hBR0
      have h2 : ((n.divisors.card : ℕ) : ℝ) ^ R0 ≤ tm ^ R0 :=
        nat_pow_le_of_le_r8x3v hnτ_le R0
      exact le_trans h1 h2
    have ha_bound : |a x n| ≤ C0 * tm ^ R0 := by
      calc |a x n| ≤ C0 * ((n.divisors.card : ℕ) : ℝ) ^ B := ha x n
        _ ≤ C0 * tm ^ R0 := mul_le_mul_of_nonneg_left hpowB hC0
    have hF_bound : |Ftr (m / n)| ≤ tm := by
      have hFabs := tgamma_abs_le_card_r8x3v (m / n) hl1 z D hDle
      dsimp [Ftr]
      have hcardle : ((m / n).divisors.card : ℝ) ≤ tm := by
        dsimp [tm]
        exact_mod_cast card_divisors_le_of_dvd_r8x3v hl1 hm1 hl_dvd
      exact le_trans hFabs hcardle
    have hprod_bound : |a x n| * |Ftr (m / n)| ≤ C0 * tm ^ (R0 + 1) := by
      have h1 : |a x n| * |Ftr (m / n)| ≤ (C0 * tm ^ R0) * tm :=
        mul_le_mul ha_bound hF_bound (abs_nonneg _) (mul_nonneg hC0 (by positivity))
      have h2 : (C0 * tm ^ R0) * tm = C0 * tm ^ (R0 + 1) := by
        calc (C0 * tm ^ R0) * tm = C0 * (tm ^ R0 * tm) := by ring
          _ = C0 * tm ^ (R0 + 1) := by rw [pow_succ]
      exact le_trans h1 (le_of_eq h2)
    calc |a x n * Ftr (m / n)| = |a x n| * |Ftr (m / n)| := abs_mul _ _
      _ ≤ C0 * tm ^ (R0 + 1) := hprod_bound
      _ = C0 * ((m.divisors.card : ℕ) : ℝ) ^ (R0 + 1) := by rfl
  have hb_sq : ∀ m ∈ J,
      b m ^ 2 ≤ C0 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * M) := by
    intro m hm
    let tm : ℝ := ((m.divisors.card : ℕ) : ℝ)
    have hm1 : 1 ≤ m := by
      have := hJpos m hm
      omega
    have htm1 : 1 ≤ tm := by
      dsimp [tm]
      exact_mod_cast one_le_card_divisors_r8x3v hm1
    have hcardD : ((Dset m).card : ℝ) ≤ tm := by
      have hc : (Dset m).card ≤ m.divisors.card := Finset.card_le_card (hDsub m)
      dsimp [tm]
      exact_mod_cast hc
    have hb_abs : |b m| ≤ C0 * tm ^ M := by
      have hcard : ((Dset m).card : ℝ) * (C0 * tm ^ (R0 + 1)) ≤
          tm * (C0 * tm ^ (R0 + 1)) :=
        mul_le_mul_of_nonneg_right hcardD (mul_nonneg hC0 (by positivity))
      have hsum' : ∑ n ∈ Dset m, |a x n * Ftr (m / n)| ≤
          tm * (C0 * tm ^ (R0 + 1)) := by
        calc ∑ n ∈ Dset m, |a x n * Ftr (m / n)| ≤ ∑ n ∈ Dset m, (C0 * tm ^ (R0 + 1)) :=
              Finset.sum_le_sum (s := Dset m) (fun n hn => hterm_bound m hm n hn)
          _ = ((Dset m).card : ℝ) * (C0 * tm ^ (R0 + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ tm * (C0 * tm ^ (R0 + 1)) := hcard
      have hR0M : R0 + 2 ≤ M := by
        dsimp [R0]
        exact hM
      have hpoweq : tm * (C0 * tm ^ (R0 + 1)) = C0 * tm ^ (R0 + 2) := by
        have hpow1 : tm * tm ^ (R0 + 1) = tm ^ (R0 + 2) := (mul_comm tm (tm ^ (R0 + 1))).trans (pow_succ tm (R0 + 1)).symm
        calc tm * (C0 * tm ^ (R0 + 1)) = C0 * (tm * tm ^ (R0 + 1)) := by ring
          _ = C0 * tm ^ (R0 + 2) := by rw [hpow1]
      have hleM : C0 * tm ^ (R0 + 2) ≤ C0 * tm ^ M := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact pow_le_pow_right₀ htm1 hR0M
      have hsumabs : |b m| ≤ ∑ n ∈ Dset m, |a x n * Ftr (m / n)| := by
        dsimp [b]
        exact Finset.abs_sum_le_sum_abs _ _
      exact le_trans hsumabs (le_trans hsum' (le_trans (le_of_eq hpoweq) hleM))
    calc b m ^ 2 = |b m| ^ 2 := (sq_abs (b m)).symm
      _ ≤ (C0 * tm ^ M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
      _ = C0 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * M) := by
        rw [mul_pow]
        congr 1
        dsimp [tm]
        rw [← pow_mul]
        congr 1
        omega
  have hmemJ : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    intro m hm
    exact hmemY m hm
  have henergy_bound : (∑ m ∈ J, b m ^ 2 / (m : ℝ)) ≤
        C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
          D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by
    have hterm_d : ∀ (d : ℕ), 0 < d → ∀ m ∈ J, d ∣ m →
          b m ^ 2 / (m : ℝ) ≤ (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := by
      intro d hd m hm hdm
      have hmpos : 0 < m := hJpos m hm
      have hdmpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hmpos hdm) hd
      have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdm]
      have hτ_le : ((m.divisors.card : ℕ) : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) * (((m / d).divisors.card : ℕ) : ℝ) := by
        have h := divisors_mul_card_le_r8x3v d (m / d)
        rw [Nat.mul_div_cancel' hdm] at h
        exact_mod_cast h
      have hpow_le : ((m.divisors.card : ℕ) : ℝ) ^ (2 * M) ≤ (((d.divisors.card : ℕ) : ℝ) * (((m / d).divisors.card : ℕ) : ℝ)) ^ (2 * M) :=
        pow_le_pow_left₀ (by positivity) hτ_le _
      have hb2 := hb_sq m hm
      calc b m ^ 2 / (m : ℝ) ≤ (C0 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * M)) / (m : ℝ) :=
            div_le_div_of_nonneg_right hb2 (Nat.cast_nonneg _)
        _ ≤ (C0 ^ 2 * (((d.divisors.card : ℕ) : ℝ) * (((m / d).divisors.card : ℕ) : ℝ)) ^ (2 * M)) / (m : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (Nat.cast_nonneg _)
        _ = (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := by
            rw [hm_eq, mul_pow]
            have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
            have hq0 : ((m / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdmpos)
            field_simp [hd0, hq0]
    have hinner : ∀ d ∈ Pdiv, ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) ≤ (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) := by
      intro d hd
      have hdmem := Finset.mem_filter.mp hd
      have hdP : d ∈ (Thm2.primorialBelow z).divisors := hdmem.1
      have hdD : D ≤ (d : ℝ) := hdmem.2
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdP
      have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
      have hDpos : 0 < D := hDpos
      let N : ℕ := ⌊2 * Y / D⌋₊
      have hNle : ∀ m ∈ J, d ∣ m → m / d ≤ N := by
        intro m hm hdm
        have hmle : (m : ℝ) ≤ 2 * Y := (hmemJ m hm).2
        have hqeq : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdm]
        have ha : (0 : ℝ) ≤ 2 * Y / D := by positivity
        apply (Nat.le_floor_iff ha).mpr
        rw [le_div_iff₀ hDpos]
        calc ((m / d : ℕ) : ℝ) * D ≤ ((m / d : ℕ) : ℝ) * (d : ℝ) :=
              mul_le_mul_of_nonneg_left hdD (by positivity)
          _ = (m : ℝ) := hqeq
          _ ≤ 2 * Y := hmle
      have hsum1 : ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) ≤ ∑ m ∈ J.filter (fun m => d ∣ m), (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        exact hterm_d d hdpos m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
      have hsum2 : ∑ m ∈ J.filter (fun m => d ∣ m), (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) = (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ∑ m ∈ J.filter (fun m => d ∣ m), ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
      have hharm := sum_filter_dvd_le_Icc_r8x3v J d N hdpos hJpos (fun m hm hdm => hNle m hm hdm) (fun j : ℕ => (((j.divisors.card : ℕ) : ℝ) ^ (2 * M)) / (j : ℝ)) (fun j hj => by positivity)
      have hharm2 : ∑ m ∈ J.filter (fun m => d ∣ m), ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) ≤ (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) := by
        have hmom := divisor_harmonic_moment_r8x3v (2 * M) N
        have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hNfloor : (N : ℝ) ≤ 2 * Y / D := Nat.floor_le (by positivity)
        have hN2Y : (N : ℝ) ≤ 2 * Y := by
          have hDge : 1 ≤ D := hDle
          calc (N : ℝ) ≤ 2 * Y / D := hNfloor
            _ ≤ 2 * Y := by
              rw [div_le_iff₀ hDpos]
              have := mul_le_mul_of_nonneg_left hDge (by positivity : (0 : ℝ) ≤ 2 * Y)
              simpa using this
        have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * Y) := by
          rcases Nat.eq_zero_or_pos N with h0 | hp
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by linarith)
          · exact Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ)) hN2Y
        have hbaseN : 0 ≤ 1 + Real.log (N : ℝ) := by
          rcases Nat.eq_zero_or_pos N with h0 | hp
          · rw [h0, Nat.cast_zero, Real.log_zero]; norm_num
          · have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
            linarith
        have hbase2Y : (1 : ℝ) ≤ 1 + Real.log (2 * Y) := by
          have : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
          linarith
        have hpow := pow_le_pow_left₀ hbaseN (by linarith : 1 + Real.log (N : ℝ) ≤ 1 + Real.log (2 * Y)) (2 ^ (2 * M))
        exact le_trans hharm (le_trans hmom hpow)
      calc ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) ≤ ∑ m ∈ J.filter (fun m => d ∣ m), (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := hsum1
        _ = (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * ∑ m ∈ J.filter (fun m => d ∣ m), ((((m / d).divisors.card : ℕ) : ℝ) ^ (2 * M) / ((m / d : ℕ) : ℝ)) := hsum2
        _ ≤ (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) :=
            mul_le_mul_of_nonneg_left hharm2 (by positivity)
    have houter : ∑ m ∈ J, b m ^ 2 / (m : ℝ) ≤ ∑ d ∈ Pdiv, ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) := by
      have hfnn : ∀ m ∈ J, (0 : ℝ) ≤ b m ^ 2 / (m : ℝ) := by
        intro m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by
          have := hJpos m hm
          exact_mod_cast this
        positivity
      have hex : ∀ m ∈ J, b m ^ 2 / (m : ℝ) ≠ 0 → ∃ d ∈ Pdiv, d ∣ m := by
        intro m hm hne
        have hbne : b m ≠ 0 := by
          intro h0
          apply hne
          simp [h0]
        have hexn : ∃ n ∈ Dset m, a x n * Ftr (m / n) ≠ 0 := by
          by_contra h
          push_neg at h
          apply hbne
          dsimp [b]
          apply Finset.sum_eq_zero
          intro n hn
          exact h n hn
        obtain ⟨n, hn, htermne⟩ := hexn
        have hnD := hDsub m hn
        have hndvd : n ∣ m := Nat.dvd_of_mem_divisors hnD
        have hnpos : 0 < n := Nat.pos_of_mem_divisors hnD
        have hl1 : 1 ≤ m / n := by
          exact (Nat.one_le_div_iff hnpos).mpr (Nat.divisor_le hnD)
        have hFne : Ftr (m / n) ≠ 0 := by
          intro hF0
          apply htermne
          simp [hF0]
        obtain ⟨d, hdmem, hdl, hdD⟩ := tgamma_support_r8x3v (m / n) hl1 z D hDle hFne
        refine ⟨d, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hdmem, hdD⟩
        · have hln : (m / n) * n = m := Nat.div_mul_cancel hndvd
          rw [← hln]
          exact dvd_mul_of_dvd_left hdl n
      have h := sum_le_double_sum_of_forall_exists_r8x3v J Pdiv (fun m : ℕ => b m ^ 2 / (m : ℝ)) (fun d m => d ∣ m) hfnn hex
      calc ∑ m ∈ J, b m ^ 2 / (m : ℝ) ≤ ∑ d ∈ Pdiv, ∑ m ∈ J, if d ∣ m then b m ^ 2 / (m : ℝ) else 0 := h
        _ = ∑ d ∈ Pdiv, ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.sum_filter]
    have hsumP : (∑ d ∈ Pdiv, (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ))) ≤
          C0 ^ 2 * (D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)) := by
      have hw := sum_witness_divisors_le_r8x3v z D hz_gt1 hD1 M
      calc ∑ d ∈ Pdiv, (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) = C0 ^ 2 * ∑ d ∈ Pdiv, (((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            ring
        _ ≤ C0 ^ 2 * (D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)) :=
            mul_le_mul_of_nonneg_left hw (sq_nonneg C0)
    calc ∑ m ∈ J, b m ^ 2 / (m : ℝ) ≤ ∑ d ∈ Pdiv, ∑ m ∈ J.filter (fun m => d ∣ m), b m ^ 2 / (m : ℝ) := houter
      _ ≤ ∑ d ∈ Pdiv, (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) :=
          Finset.sum_le_sum hinner
      _ = (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * ∑ d ∈ Pdiv, (C0 ^ 2 * ((d.divisors.card : ℕ) : ℝ) ^ (2 * M) / (d : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
      _ ≤ (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * (C0 ^ 2 * (D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1))) := by
          have hb0 : 0 ≤ 1 + Real.log (2 * Y) := by
            have h0 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
            linarith
          exact mul_le_mul_of_nonneg_left hsumP (pow_nonneg hb0 _)
      _ = C0 ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
            D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by ring
      _ ≤ C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
            D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by
          have hbaseY : 0 ≤ 1 + Real.log (2 * Y) := by
            have h0 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
            linarith
          have hA : 0 ≤ (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) := pow_nonneg hbaseY _
          have hDp : 0 ≤ D ^ (-(1 / Real.log z)) := Real.rpow_nonneg hDpos.le _
          have hbasez : 0 ≤ 1 + Real.log z := by
            have h0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
            linarith
          have hBp : 0 ≤ (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) :=
            Real.rpow_nonneg hbasez _
          have hmain : C0 ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
                D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)
              ≤ C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
                D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by
            have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg C0) hA) (mul_nonneg hDp hBp))
            calc C0 ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
                  D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)
                = 1 * (C0 ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * (D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1))) := by ring
              _ ≤ 2 * (C0 ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * (D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1))) := this
              _ = C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) *
                  D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by ring
          exact hmain
  simpa only [hYdef, hDdef, hzdef] using henergy_bound
private theorem summand_eq_r8x3v {m : ℕ} (hm : 1 ≤ m) (χr : ℂ) (b : ℝ) (t : ℝ) : (b : ℂ) * χr / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = χr * ((b : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hlog : Complex.log (m : ℂ) = ((Real.log (m : ℝ)) : ℂ) := (Complex.ofReal_log hmpos.le).symm
  have hhalf : (m : ℂ) ^ (1 / 2 : ℂ) = (((m : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hmC, hlog]
    rw [Real.rpow_def_of_pos hmpos (1 / 2 : ℝ)]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hsplit : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = (m : ℂ) ^ (1 / 2 : ℂ) * (m : ℂ) ^ ((t : ℂ) * I) :=
    Complex.cpow_add _ _ hmC
  rw [div_eq_mul_inv, hsplit, mul_inv, hhalf]
  rw [← Complex.cpow_neg (m : ℂ) ((t : ℂ) * I)]
  have hinv : ((((m : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ = (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
    congr 1
    rw [Real.rpow_neg hmpos.le (1 / 2 : ℝ)]
  rw [hinv]
  ring
private theorem norm_cprime_sq_r8x3v (m : ℕ) (hm : 1 ≤ m) (b : ℝ) : ‖(b : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 = b ^ 2 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnorm1 : ‖(b : ℂ)‖ = |b| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖(((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg hmpos.le _)
  rw [norm_mul, hnorm1, hnorm2, mul_pow, sq_abs]
  have hsquare : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hmpos.le (-(1 / 2 : ℝ)) ((2 : ℕ) : ℝ)]
    rw [show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hsquare, div_eq_mul_inv]
set_option maxHeartbeats 2000000 in
private theorem char_sum_integral_le_r8x3v (Y T2 : ℝ) (hY : 0 < Y) (hT2 : 0 < T2) (hY1 : 1 ≤ Y) {q : ℕ} (hq : 1 ≤ q) (hQT : (q : ℝ) * T2 ≤ Y) (J : Finset ℕ) (hmem : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) (b : ℕ → ℝ) : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ∫ t in (-Y)..Y, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤ 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ J, (b m) ^ 2 / (m : ℝ) := by
  classical
  let E : Finset (DirichletCharacter ℂ q) := @Finset.filter (DirichletCharacter ℂ q) (fun χ => χ ≠ 1) (fun χ => @instDecidableNot (χ = 1) (Classical.propDecidable (χ = 1))) (Finset.univ : Finset (DirichletCharacter ℂ q))
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hm1 : ∀ m ∈ J, 1 ≤ m := by
    intro m hm
    have h := (hmem m hm).1
    have hpos : 0 < (m : ℝ) := by linarith
    have : 0 < m := by exact_mod_cast hpos
    omega
  let c : ℕ → ℂ := fun m => (b m : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hc_norm : ∀ m ∈ J, ‖c m‖ ^ 2 = (b m) ^ 2 / (m : ℝ) :=
    fun m hm => norm_cprime_sq_r8x3v m (hm1 m hm) (b m)
  let T : ZMod q → Finset ℕ := fun x => J.filter (fun m : ℕ => (m : ZMod q) = x)
  let S : ZMod q → ℝ → ℂ := fun x t => ∑ m ∈ T x, c m * (m : ℂ) ^ (-((t : ℂ) * I))
  have hsummand : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), (∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = ∑ x : ZMod q, χ x * S x t := by
    intro χ t
    rw [← Finset.sum_fiberwise J (fun m : ℕ => (m : ZMod q)) (fun m => (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmJ : m ∈ J := (Finset.mem_filter.mp hm).1
    have hmx : (m : ZMod q) = x := (Finset.mem_filter.mp hm).2
    rw [hmx, summand_eq_r8x3v (hm1 m hmJ) (χ x) (b m) t]
  have htransc : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ => ∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro χ
    apply continuous_finset_sum
    intro m hm
    have hmge := hm1 m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
    have heq : (fun t : ℝ => (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => χ (m : ZMod q) * (c m * (m : ℂ) ^ (-((t : ℂ) * I))) := by
      funext t
      rw [summand_eq_r8x3v hmge (χ (m : ZMod q)) (b m) t]
    rw [heq]
    have hlin : Continuous (fun t : ℝ => -((t : ℂ) * I)) := by
      apply Continuous.neg
      exact Complex.continuous_ofReal.mul continuous_const
    have hcp : Continuous (fun t : ℝ => (m : ℂ) ^ (-((t : ℂ) * I))) :=
      hlin.const_cpow (Or.inl hm0)
    exact continuous_const.mul (continuous_const.mul hcp)
  have hcont_S : ∀ x : ZMod q, Continuous (fun t : ℝ => S x t) := by
    intro x
    dsimp [S]
    apply continuous_finset_sum
    intro m hm
    have hmJ : m ∈ J := (Finset.mem_filter.mp hm).1
    have hmge := hm1 m hmJ
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
    have hlin : Continuous (fun t : ℝ => -((t : ℂ) * I)) := by
      apply Continuous.neg
      exact Complex.continuous_ofReal.mul continuous_const
    have hcp : Continuous (fun t : ℝ => (m : ℂ) ^ (-((t : ℂ) * I))) :=
      hlin.const_cpow (Or.inl hm0)
    exact continuous_const.mul hcp
  have hcont_F : ∀ x : ZMod q, Continuous (fun t : ℝ => ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) := by
    intro x
    have hnum : Continuous (fun t : ℝ => ‖S x t‖ ^ 2) := (hcont_S x).norm.pow 2
    have hden : Continuous (fun t : ℝ => T2 ^ 2 + t ^ 2) := by fun_prop
    exact hnum.div hden (fun t => by positivity)
  have hcont_fχ : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ => ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) := by
    intro χ
    have hnum : Continuous (fun t : ℝ => ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := (htransc χ).norm.pow 2
    have hden : Continuous (fun t : ℝ => T2 ^ 2 + t ^ 2) := by fun_prop
    exact hnum.div hden (fun t => by positivity)
  have hpoint : ∀ t : ℝ, (∑ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤ (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    intro t
    let w : ℝ := 1 / (T2 ^ 2 + t ^ 2)
    have hw : 0 ≤ w := by positivity
    have hwpos : 0 < w := by dsimp [w]; positivity
    have horth := LeanLab.PNTPort.LargeSieve.sum_chars_normSq (q := q) (fun x => S x t)
    have hrewrite : ∀ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2) = ‖∑ x : ZMod q, χ x * S x t‖ ^ 2 * w := by
      intro χ
      rw [hsummand χ t]
      dsimp [w]
      rw [div_eq_mul_inv, one_div]
    calc (∑ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * S x t‖ ^ 2 * w := by
            apply Finset.sum_congr rfl; intro χ _; exact hrewrite χ
      _ = (∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * S x t‖ ^ 2) * w := by
            rw [Finset.sum_mul]
      _ = ((q.totient : ℕ) : ℝ) * (∑ x : ZMod q, if IsUnit x then ‖S x t‖ ^ 2 else 0) * w := by
            rw [horth]
      _ ≤ (q : ℝ) * (∑ x : ZMod q, ‖S x t‖ ^ 2) * w := by
            apply mul_le_mul_of_nonneg_right _ hw
            apply mul_le_mul
            · exact_mod_cast Nat.totient_le q
            · apply Finset.sum_le_sum
              intro x hx
              by_cases hu : IsUnit x
              · simp [hu]
              · simp [hu]
            · apply Finset.sum_nonneg; intro x hx; positivity
            · positivity
      _ = (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
            have h1 : (∑ x : ZMod q, ‖S x t‖ ^ 2) * w = ∑ x : ZMod q, ‖S x t‖ ^ 2 * w := by rw [Finset.sum_mul]
            calc (q : ℝ) * (∑ x : ZMod q, ‖S x t‖ ^ 2) * w = (q : ℝ) * ((∑ x : ZMod q, ‖S x t‖ ^ 2) * w) := by ring
              _ = (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 * w := by rw [h1]
              _ = (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro x hx
                  dsimp [w]
                  rw [one_div, div_eq_mul_inv]
  have hint_fχ : ∀ χ : DirichletCharacter ℂ q,
      IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2))
        MeasureTheory.volume (-Y) Y :=
    fun χ => (hcont_fχ χ).intervalIntegrable (-Y) Y
  have hint_F : ∀ x : ZMod q, IntervalIntegrable (fun t : ℝ => ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) MeasureTheory.volume (-Y) Y :=
    fun x => (hcont_F x).intervalIntegrable (-Y) Y
  have h1 : (∑ χ ∈ E, ∫ t in (-Y)..Y, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro χ hχ
      exact Finset.mem_univ χ
    · intro χ _ _
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      positivity
  have h2 : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = ∫ t in (-Y)..Y, ∑ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_finset_sum (fun χ _ => hint_fχ χ)]
  have hint_sum : IntervalIntegrable (fun t : ℝ => ∑ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2))
      MeasureTheory.volume (-Y) Y := by
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro χ hχ
    exact hcont_fχ χ
  have hint_q : IntervalIntegrable (fun t : ℝ => (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) MeasureTheory.volume (-Y) Y := by
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply continuous_finset_sum
    intro x hx
    exact hcont_F x
  have h3 : (∫ t in (-Y)..Y, ∑ χ : DirichletCharacter ℂ q, ‖∑ m ∈ J, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤ ∫ t in (-Y)..Y, (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint_sum hint_q
    intro t ht
    exact hpoint t
  have h4 : (∫ t in (-Y)..Y, (q : ℝ) * ∑ x : ZMod q, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) = (q : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finset_sum (fun x _ => hint_F x)]
  have h5 : ∀ x : ZMod q, ∫ t in (-Y)..Y, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) ≤ (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T x, ‖c m‖ ^ 2 := by
    intro x
    exact weighted_poly_bound_r8x3v Y T2 hY hT2 hY1 hq hQT (T x) c (fun m hm => hmem m (Finset.mem_filter.mp hm).1) (fun m hm n hn => by
        have hm2 := (Finset.mem_filter.mp hm).2
        have hn2 := (Finset.mem_filter.mp hn).2
        rw [hm2, hn2])
  have hfib : (∑ x : ZMod q, ∑ m ∈ T x, ‖c m‖ ^ 2) = ∑ m ∈ J, ‖c m‖ ^ 2 := by
    dsimp [T]
    exact Finset.sum_fiberwise J (fun m : ℕ => (m : ZMod q)) (fun m => ‖c m‖ ^ 2)
  have h5all : (q : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, ‖S x t‖ ^ 2 / (T2 ^ 2 + t ^ 2) ≤ (q : ℝ) * ∑ x : ZMod q, (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T x, ‖c m‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro x hx
    exact h5 x
  have hlast : (q : ℝ) * ∑ x : ZMod q, (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T x, ‖c m‖ ^ 2 = 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ J, (b m) ^ 2 / (m : ℝ) := by
    have hK : ∀ x : ZMod q, ∑ m ∈ T x, ‖c m‖ ^ 2 = ∑ m ∈ T x, (b m) ^ 2 / (m : ℝ) := by
      intro x
      apply Finset.sum_congr rfl
      intro m hm
      exact hc_norm m (Finset.mem_filter.mp hm).1
    simp_rw [hK]
    have hsumx : (∑ x : ZMod q, (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ m ∈ T x, (b m) ^ 2 / (m : ℝ)) = (32 / (q : ℝ)) * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * ∑ x : ZMod q, ∑ m ∈ T x, (b m) ^ 2 / (m : ℝ) := by
      rw [Finset.mul_sum]
    have hfib' : (∑ x : ZMod q, ∑ m ∈ T x, (b m) ^ 2 / (m : ℝ)) = ∑ m ∈ J, (b m) ^ 2 / (m : ℝ) := by
      dsimp [T]
      exact Finset.sum_fiberwise J (fun m : ℕ => (m : ZMod q)) (fun m => (b m) ^ 2 / (m : ℝ))
    rw [hsumx, hfib']
    field_simp [hqpos.ne']
  have hmain := le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 (le_trans (le_of_eq h4) (le_trans h5all (le_of_eq hlast)))))
  exact hmain
set_option maxHeartbeats 2000000 in
private theorem log_pow_exp_decay_le_r8x3v {K c A' : ℝ} (hc : 0 < c) (hA' : 0 < A') : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, C ≤ x → (Real.log x) ^ K * Real.exp (-c * Real.log x ^ (1 / 10 : ℝ)) ≤ (Real.log x) ^ (-A') := by
  let N : ℕ := ⌈10 * max (K + A') 0⌉₊
  have hNge : 10 * (K + A') ≤ (N : ℝ) := by
    have h0 : K + A' ≤ max (K + A') 0 := le_max_left _ _
    have h1 : 10 * (K + A') ≤ 10 * max (K + A') 0 :=
      mul_le_mul_of_nonneg_left h0 (by norm_num)
    have h2 : 10 * max (K + A') 0 ≤ (N : ℝ) := by
      dsimp [N]
      exact Nat.le_ceil _
    exact le_trans h1 h2
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).eventually (Metric.ball_mem_nhds (0 : ℝ) (pow_pos hc N)))
  let S0 : ℝ := max S 0
  have hs_bound : ∀ s : ℝ, S0 ≤ s → s ^ N * Real.exp (-s) ≤ c ^ N := by
    intro s hs
    have h := hS s (le_trans (le_max_left S 0) hs)
    rw [Real.dist_eq, sub_zero] at h
    have hs0 : 0 ≤ s := le_trans (le_max_right S 0) hs
    have hnn : 0 ≤ s ^ N * Real.exp (-s) :=
      mul_nonneg (pow_nonneg hs0 N) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn] at h
    exact h.le
  let U : ℝ := max 1 ((S0 / c) ^ (10 : ℝ))
  have hU1 : 1 ≤ U := le_max_left _ _
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU1
  let C : ℝ := Real.exp U
  have hC1 : 1 ≤ C := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨C, hC1, fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogU : U ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx
  have hlog1 : 1 ≤ Real.log x := le_trans hU1 hlogU
  let u : ℝ := Real.log x
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hlog1
  have hu1 : 1 ≤ u := hlog1
  let t : ℝ := u ^ (1 / 10 : ℝ)
  have htpos : 0 ≤ t := Real.rpow_nonneg hu0.le _
  have hct_ge : S0 ≤ c * t := by
    have hUle : (S0 / c) ^ (10 : ℝ) ≤ U := le_max_right _ _
    have hbase : 0 ≤ S0 / c := by
      apply div_nonneg
      · exact le_trans (le_max_right S 0) (by linarith)
      · exact hc.le
    have hpowle : ((S0 / c) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) ≤ U ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase 10) hUle (by norm_num)
    have hleft : ((S0 / c) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) = S0 / c := by
      rw [← Real.rpow_mul hbase (10 : ℝ) (1 / 10 : ℝ)]
      rw [show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
    have ht_ge : U ^ (1 / 10 : ℝ) ≤ t := by
      dsimp [t, u]
      exact Real.rpow_le_rpow (by positivity) hlogU (by norm_num)
    have h1 : S0 / c ≤ t := le_trans (le_of_eq hleft.symm) (le_trans hpowle ht_ge)
    rw [div_le_iff₀ hc] at h1
    linarith
  have ht10 : t ^ 10 = u := by
    dsimp [t]
    rw [← Real.rpow_natCast (u ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul hu0.le (1 / 10 : ℝ) ((10 : ℕ) : ℝ)]
    rw [show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have ht_exp_le : t ^ N * Real.exp (-(c * t)) ≤ 1 := by
    have h := hs_bound (c * t) hct_ge
    have hmulN : (c * t) ^ N = c ^ N * t ^ N := by rw [mul_pow]
    have hcNpos : 0 < c ^ N := pow_pos hc N
    have h1 : c ^ N * (t ^ N * Real.exp (-(c * t))) ≤ c ^ N * 1 := by
      calc c ^ N * (t ^ N * Real.exp (-(c * t))) = (c * t) ^ N * Real.exp (-(c * t)) := by rw [hmulN]; ring
        _ ≤ c ^ N := h
        _ = c ^ N * 1 := by ring
    exact (mul_le_mul_iff_of_pos_left hcNpos).mp h1
  have hu_pow_le : u ^ (K + A') ≤ u ^ ((N : ℝ) / 10) := by
    apply Real.rpow_le_rpow_of_exponent_le hu1
    have h := hNge
    nlinarith
  have htN_eq : t ^ N = u ^ ((N : ℝ) / 10) := by
    rw [← Real.rpow_natCast t N]
    dsimp [t]
    rw [← Real.rpow_mul hu0.le (1 / 10 : ℝ) (N : ℝ)]
    congr 1
    ring
  have hprod_le1 : u ^ (K + A') * Real.exp (-(c * t)) ≤ 1 := by
    calc u ^ (K + A') * Real.exp (-(c * t)) ≤ t ^ N * Real.exp (-(c * t)) :=
          mul_le_mul_of_nonneg_right (le_trans hu_pow_le (le_of_eq htN_eq.symm)) (Real.exp_pos _).le
      _ ≤ 1 := ht_exp_le
  have hgoal : u ^ K * Real.exp (-(c * t)) ≤ u ^ (-A') := by
    have huApos : 0 < u ^ A' := Real.rpow_pos_of_pos hu0 _
    have huAinv : u ^ (-A') = (u ^ A')⁻¹ := Real.rpow_neg hu0.le A'
    rw [huAinv, ← one_div, le_div_iff₀ huApos]
    calc u ^ K * Real.exp (-(c * t)) * u ^ A' = (u ^ K * u ^ A') * Real.exp (-(c * t)) := by ring
      _ = u ^ (K + A') * Real.exp (-(c * t)) := by rw [← Real.rpow_add hu0]
      _ ≤ 1 := hprod_le1
  simpa only [u, t, neg_mul] using hgoal
private theorem D_rpow_eq_exp_r8x3v {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (hlog : 1 ≤ Real.log x) : (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) =
      Real.exp (-(ε / 2) * Real.log x ^ (1 / 10 : ℝ)) := by
  have hl0 : 0 < Real.log x := by linarith
  have hlogz : Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))) = Real.log x ^ (9 / 10 : ℝ) :=
    Real.log_exp _
  have hzpos : 0 < Real.log x ^ (9 / 10 : ℝ) :=
    Real.rpow_pos_of_pos hl0 (9 / 10)
  have hxpowpos : 0 < x ^ (ε / 2) := Real.rpow_pos_of_pos hx (ε / 2)
  rw [Real.rpow_def_of_pos hxpowpos]
  congr 1
  rw [hlogz, Real.log_rpow hx]
  have hsplit : Real.log x = Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) := by
    have hsum : (9 / 10 : ℝ) + 1 / 10 = 1 := by norm_num
    rw [← Real.rpow_add hl0 (9 / 10 : ℝ) (1 / 10 : ℝ), hsum, Real.rpow_one]
  have hdiv : Real.log x / Real.log x ^ (9 / 10 : ℝ) = Real.log x ^ (1 / 10 : ℝ) := by
    rw [div_eq_iff hzpos.ne', mul_comm, ← hsplit]
  calc (ε / 2 * Real.log x) * (-(1 / Real.log x ^ (9 / 10 : ℝ))) = -(ε / 2) * (Real.log x / Real.log x ^ (9 / 10 : ℝ)) := by ring
    _ = -(ε / 2) * Real.log x ^ (1 / 10 : ℝ) := by rw [hdiv]
set_option maxHeartbeats 2000000 in
private theorem polylog_decay_bound_r8x3v {ε C0 A' : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA' : 0 < A') (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, C ≤ x → (32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ (2 + (2 : ℝ) ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) ≤ C * Real.log x ^ (-A') := by
  let K1 : ℝ := 2 + (2 : ℝ) ^ (2 * M)
  let C2 : ℝ := (2 : ℝ) ^ (2 * M) * Real.exp 2 + 1
  let K2 : ℝ := (9 / 10 : ℝ) * C2
  let Ktot : ℝ := K1 + K2
  let Pconst : ℝ := 32 * C0 ^ 2 * 2 * (3 : ℝ) ^ K1 * (2 : ℝ) ^ C2
  have hK1_nonneg : 0 ≤ K1 := by dsimp [K1]; positivity
  have hC2_nonneg : 0 ≤ C2 := by dsimp [C2]; positivity
  have hK2_nonneg : 0 ≤ K2 := by dsimp [K2]; positivity
  obtain ⟨Cd, hCd1, hCd⟩ := log_pow_exp_decay_le_r8x3v (K := Ktot) (c := ε / 2) (A' := A' + 1) (by linarith) (by linarith)
  let C : ℝ := max (max (Real.exp 1000) Cd) (Real.exp (max Pconst 1))
  refine ⟨C, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.exp 1000 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      exact Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 1000 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans h1 h2
  intro x hx
  have hCgeexp1000 : Real.exp 1000 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCgeexpP : Real.exp (max Pconst 1) ≤ C := le_max_right _ _
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (le_trans hCgeexp1000 hx)
  have hlog1000 : 1000 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans hCgeexp1000 hx
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hlogP : Pconst ≤ Real.log x := by
    have hmax1 : Pconst ≤ max Pconst 1 := le_max_left _ _
    have hxexpP : Real.exp (max Pconst 1) ≤ x := le_trans hCgeexpP hx
    have hle : max Pconst 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      exact hxexpP
    exact le_trans hmax1 hle
  have hCd_ge : Cd ≤ x := by
    have hCd_le_C : Cd ≤ C := by
      apply le_trans _ (le_max_left _ _)
      exact le_max_right _ _
    exact le_trans hCd_le_C hx
  have hdec := hCd x hCd_ge
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hθle1 : 11 / 20 + ε ≤ 1 := by linarith
  have hlogY_le : Real.log (x ^ (11 / 20 + ε)) ≤ Real.log x := by
    rw [Real.log_rpow hxpos]
    have hθpos : 0 ≤ 11 / 20 + ε := by linarith
    nlinarith [hlog1000, hθle1]
  have hlog2Y : Real.log (2 * (x ^ (11 / 20 + ε))) =
      Real.log 2 + Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_mul (by norm_num) hYpos.ne']
  have hlog2lt1 : Real.log 2 ≤ 1 := by
    have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hbaseY : 1 + Real.log (2 * (x ^ (11 / 20 + ε))) ≤ 3 * Real.log x := by
    rw [hlog2Y]; nlinarith [hlog2lt1, hlogY_le, hlog1000]
  have hbaseY_nonneg : 0 ≤ 1 + Real.log (2 * (x ^ (11 / 20 + ε))) := by
    rw [hlog2Y]
    have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hYlog0 : 0 ≤ Real.log (x ^ (11 / 20 + ε)) :=
      Real.log_nonneg (by
        apply Real.one_le_rpow (by nlinarith : (1 : ℝ) ≤ x)
        linarith)
    linarith
  have hlogx_nonneg : 0 ≤ Real.log x := hlog0.le
  have hpowY_le : (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1 ≤ (3 * Real.log x) ^ K1 :=
    Real.rpow_le_rpow hbaseY_nonneg hbaseY hK1_nonneg
  have hpowY_eq : (3 * Real.log x) ^ K1 = (3 : ℝ) ^ K1 * (Real.log x) ^ K1 := by
    rw [Real.mul_rpow (by norm_num) hlogx_nonneg]
  have hlogz_eq : Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))) = Real.log x ^ (9 / 10 : ℝ) :=
    Real.log_exp _
  have hlogrp_ge1 : 1 ≤ Real.log x ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
  have hbaseZ_le : 1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ≤
      2 * Real.log x ^ (9 / 10 : ℝ) := by
    rw [hlogz_eq]; linarith
  have hbaseZ_nonneg : 0 ≤ 1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))) := by
    rw [hlogz_eq]; linarith
  have hpowZ_le : (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (2 * Real.log x ^ (9 / 10 : ℝ)) ^ C2 :=
    Real.rpow_le_rpow hbaseZ_nonneg hbaseZ_le hC2_nonneg
  have hlogrp0 : 0 ≤ Real.log x ^ (9 / 10 : ℝ) := by linarith
  have hpowZ_eq : (2 * Real.log x ^ (9 / 10 : ℝ)) ^ C2 = (2 : ℝ) ^ C2 * (Real.log x) ^ K2 := by
    rw [Real.mul_rpow (by norm_num) hlogrp0]
    congr 1
    dsimp [K2]
    rw [← Real.rpow_mul hlogx_nonneg (9 / 10 : ℝ) C2]
  have hDexp := D_rpow_eq_exp_r8x3v hxpos hε hlog1
  have hexp_eq : -(ε / 2) * Real.log x ^ (1 / 10 : ℝ) = -(ε / 2 * Real.log x ^ (1 / 10 : ℝ)) := by ring
  rw [hDexp, hexp_eq]
  have hE : Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) = Real.exp (-(ε / 2) * Real.log x ^ (1 / 10 : ℝ)) := by
    congr 1; ring
  have hpowY_bound : (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1 ≤ (3 : ℝ) ^ K1 * (Real.log x) ^ K1 := le_trans hpowY_le hpowY_eq.le
  have hpowZ_bound : (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (2 : ℝ) ^ C2 * (Real.log x) ^ K2 := le_trans hpowZ_le hpowZ_eq.le
  have hB_nonneg : 0 ≤ (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 :=
    Real.rpow_nonneg hbaseZ_nonneg C2
  have hstepA : ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) ≤ (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1))) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowY_bound (by positivity : (0 : ℝ) ≤ 32 * C0 ^ 2 * 2)) (Real.exp_pos _).le
  have hmulB : (((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 :=
    mul_le_mul_of_nonneg_right hstepA hB_nonneg
  have hstepB : (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * ((2 : ℝ) ^ C2 * (Real.log x) ^ K2) := by
    have hleftnn : 0 ≤ ((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
        Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) := by
      apply mul_nonneg
      · apply mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * C0 ^ 2 * 2)
        exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) K1).le (Real.rpow_nonneg hlogx_nonneg K1)
      · exact (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hpowZ_bound hleftnn
  have hfinal_le : ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * ((2 : ℝ) ^ C2 * (Real.log x) ^ K2) :=
    le_trans hmulB hstepB
  have heq : (((32 * C0 ^ 2 * 2) * ((3 : ℝ) ^ K1 * (Real.log x) ^ K1)) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) * ((2 : ℝ) ^ C2 * (Real.log x) ^ K2) =
      Pconst * ((Real.log x) ^ Ktot * Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) := by
    have hKtot : (Real.log x) ^ Ktot = (Real.log x) ^ K1 * (Real.log x) ^ K2 := by
      dsimp [Ktot]; exact Real.rpow_add hlog0 K1 K2
    rw [hKtot]
    dsimp [Pconst]
    ring
  have hPconst_nonneg : 0 ≤ Pconst := by
    have h32 : 0 ≤ 32 * C0 ^ 2 * 2 := by positivity
    dsimp [Pconst]
    exact mul_nonneg (mul_nonneg h32 (Real.rpow_nonneg (by norm_num) K1)) (Real.rpow_nonneg (by norm_num) C2)
  have hdec' : (Real.log x) ^ Ktot * Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) ≤ (Real.log x) ^ (-(A' + 1)) := by
    have h := hCd x hCd_ge
    rw [hE]
    exact h
  have hcomb : ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
      Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ (Real.log x) ^ (-A') := by
    calc ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
        Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 ≤ Pconst * ((Real.log x) ^ Ktot * Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ)))) :=
          le_trans hfinal_le (le_of_eq heq)
      _ ≤ Pconst * (Real.log x) ^ (-(A' + 1)) :=
          mul_le_mul_of_nonneg_left hdec' hPconst_nonneg
      _ ≤ Real.log x * (Real.log x) ^ (-(A' + 1)) :=
          mul_le_mul_of_nonneg_right hlogP (Real.rpow_nonneg hlog0.le _)
      _ = (Real.log x) ^ (-A') := by
          calc Real.log x * (Real.log x) ^ (-(A' + 1)) = (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-(A' + 1)) := by rw [Real.rpow_one]
            _ = (Real.log x) ^ ((1 : ℝ) + -(A' + 1)) := (Real.rpow_add hlog0 _ _).symm
            _ = (Real.log x) ^ (-A') := by congr 1; ring
  have hCge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ Real.exp 1000 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      exact Real.exp_le_exp.mpr (by norm_num)
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hCge1 (Real.rpow_nonneg hlog0.le _))
  rw [one_mul]
  have h6432 : (32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ (2 + (2 : ℝ) ^ (2 * M)) *
        Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) =
      ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * (x ^ (11 / 20 + ε)))) ^ K1) *
        Real.exp (-(ε / 2 * Real.log x ^ (1 / 10 : ℝ))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ C2 := by
    dsimp [K1, C2]
  rw [h6432]
  exact hcomb
private theorem sieveQ_ge_one_r8x3v {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 1000 ≤ x) :
    1 ≤ sieveQ ε x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hexp_gt1 : (1 : ℝ) < Real.exp 1000 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hx1lt : (1 : ℝ) < x := lt_of_lt_of_le hexp_gt1 hx
  have hx1 : (1 : ℝ) ≤ x := hx1lt.le
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hYge : (2 : ℝ) ^ 20 ≤ Y := by
    have hxge : Real.exp 550 ≤ x ^ (11 / 20 : ℝ) := by
      have h1 : (Real.exp 1000) ^ (11 / 20 : ℝ) = Real.exp 550 := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        norm_num
      have h2 : (Real.exp 1000) ^ (11 / 20 : ℝ) ≤ x ^ (11 / 20 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num)
      exact le_trans (le_of_eq h1.symm) h2
    have hθ : (11 / 20 : ℝ) ≤ 11 / 20 + ε := by linarith
    have hYge0 : x ^ (11 / 20 : ℝ) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le hx1 hθ
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      norm_num at this
      exact this
    have hexp20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := by gcongr
        _ = Real.exp (20 * 1) := (Real.exp_nat_mul 1 20).symm
        _ = Real.exp 20 := by norm_num
    have hexp_le : Real.exp 20 ≤ Real.exp 550 := Real.exp_le_exp.mpr (by norm_num)
    exact le_trans hexp20 (le_trans hexp_le (le_trans hxge hYge0))
  have hH : (2 : ℝ) ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) := by
    have hstep : ((Y) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) =
        Y ^ ((1 : ℝ) / 16 - 1 / 10 ^ 5) := by
      rw [← Real.rpow_mul hY0.le ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) (1 / 2 : ℝ)]
      congr 1
      ring
    have hd1 : (1 : ℝ) / 20 ≤ (1 : ℝ) / 16 - 1 / 10 ^ 5 := by norm_num
    have hmain1 : Y ^ ((1 : ℝ) / 20) ≤ Y ^ ((1 : ℝ) / 16 - 1 / 10 ^ 5) :=
      Real.rpow_le_rpow_of_exponent_le hY1 hd1
    have hcalc : ((2 : ℝ) ^ 20) ^ ((1 : ℝ) / 20) = 2 := by
      have h20 : ((2 : ℝ) ^ 20) = (2 : ℝ) ^ (20 : ℝ) := (Real.rpow_natCast (2 : ℝ) 20).symm
      rw [h20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (20 : ℝ) ((1 : ℝ) / 20)]
      rw [show (20 : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one]
    have hmain2 : (2 : ℝ) ≤ Y ^ ((1 : ℝ) / 20) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ 20) ^ ((1 : ℝ) / 20) := hcalc.symm
        _ ≤ Y ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hYge (by norm_num)
    have := le_trans hmain2 hmain1
    change (2 : ℝ) ≤ ((Y) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)
    rw [hstep]
    exact this
  unfold sieveQ
  rw [Nat.one_le_floor_iff]
  have h2 : (1 : ℝ) ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 := by
    linarith
  exact h2
set_option maxHeartbeats 2000000 in
private theorem odd_piece_aux_r8x3v {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) (P : ℕ → Prop) [DecidablePred P] : ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter P,
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨C0raw, hC0raw⟩ := ha
  let C0 : ℝ := max C0raw 0
  have hC0nonneg : 0 ≤ C0 := le_max_right _ _
  have ha' : ∀ x n, |a x n| ≤ C0 * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    intro x n
    exact le_trans (hC0raw x n) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) B))
  refine ⟨fun _ _ _ _ => ∅, ?_⟩
  intro A hA A' hA'
  let M : ℕ := ⌈max B 0⌉₊ + 2
  have hM : ⌈max B 0⌉₊ + 2 ≤ M := le_refl _
  obtain ⟨Cpl, hCpl1, hCpl⟩ :=
    polylog_decay_bound_r8x3v (ε := ε) (C0 := C0) (A' := A') hε hε8 hA' M
  let X0 : ℝ := Real.exp 1000
  let C : ℝ := max (max X0 Cpl) 1
  have hCX0 : X0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCCpl : Cpl ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro x hx j q hq hqQ
  have hxX0 : X0 ≤ x := le_trans hCX0 hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxX0
  have hlog1000 : 1000 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxX0
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hexp_gt1 : (1 : ℝ) < Real.exp 1000 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hx1lt : (1 : ℝ) < x := lt_of_lt_of_le hexp_gt1 hxX0
  have hD1 : 1 < x ^ (ε / 2) := Real.one_lt_rpow hx1lt (by linarith)
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1lt.le (by linarith)
  have hQ1 : 1 ≤ sieveQ ε x := sieveQ_ge_one_r8x3v hε hxX0
  have hQge1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  let T2 : ℝ := Y / ((q : ℝ) * (sieveQ ε x : ℝ))
  have hT2pos : 0 < T2 := div_pos hYpos (mul_pos hqpos hQpos)
  have hQT : (q : ℝ) * T2 ≤ Y := by
    have hmul : (q : ℝ) * T2 = Y / (sieveQ ε x : ℝ) := by
      dsimp [T2]; field_simp
    rw [hmul, div_le_iff₀ hQpos]
    have := mul_le_mul_of_nonneg_left hQge1 hYpos.le
    simpa using this
  have hmem : ∀ m ∈ rightInterval ε x, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    intro m hm
    simp only [rightInterval, Finset.mem_Ioc] at hm
    have hm1' : ⌊Y⌋₊ < m := by simpa only [Y] using hm.1
    have hm2' : m ≤ ⌊2 * Y⌋₊ := by simpa only [Y] using hm.2
    constructor
    · have h1 : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
        have : ⌊Y⌋₊ + 1 ≤ m := by omega
        exact_mod_cast this
      have h2 : Y < (⌊Y⌋₊ : ℝ) + 1 := by simpa using Nat.lt_floor_add_one Y
      linarith
    · have h1 : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hm2'
      have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
      linarith
  let b : ℕ → ℝ := fun m => ∑ n ∈ ((((m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter P,
      a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))
  have hE := coefficient_energy_fixed_r8x3v (ε := ε) hε hε8 a hC0nonneg ha' P M hM
    x hxpos hlog1 hD1 j
  have hE' : (∑ m ∈ rightInterval ε x, b m ^ 2 / (m : ℝ)) ≤
      C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) := by
    simpa only [b, Y] using hE
  have hCpl_x := hCpl x (le_trans hCCpl hx)
  have hpoly : (32 * C0 ^ 2 * 2) * (1 + Real.log (2 * Y)) ^ (2 + (2 : ℝ) ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1) ≤ Cpl * Real.log x ^ (-A') := by
    simpa only [Y] using hCpl_x
  have hchar := char_sum_integral_le_r8x3v (Y := Y) (T2 := T2) hYpos hT2pos hY1 hq hQT (rightInterval ε x) hmem b
  have hpowcomb : (1 + Real.log (2 * Y)) ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) = (1 + Real.log (2 * Y)) ^ (2 + (2 : ℝ) ^ (2 * M)) := by
    have hbase : 0 < 1 + Real.log (2 * Y) := by
      have : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
      linarith
    rw [← Real.rpow_natCast (1 + Real.log (2 * Y)) 2, ← Real.rpow_natCast (1 + Real.log (2 * Y)) (2 ^ (2 * M)), ← Real.rpow_add hbase]
    congr 1
    push_cast
    ring
  have hpref : 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 = (Y / T2 ^ 2) * (32 * (1 + Real.log (2 * Y)) ^ 2) := by
    field_simp
  have hstep : 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * (∑ m ∈ rightInterval ε x, b m ^ 2 / (m : ℝ)) ≤ (Y / T2 ^ 2) * (Cpl * Real.log x ^ (-A')) := by
    have hprefnn : 0 ≤ 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 := by positivity
    calc 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * (∑ m ∈ rightInterval ε x, b m ^ 2 / (m : ℝ)) ≤ 32 * Y * (1 + Real.log (2 * Y)) ^ 2 / T2 ^ 2 * (C0 ^ 2 * 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)) :=
          mul_le_mul_of_nonneg_left hE' hprefnn
      _ = (Y / T2 ^ 2) * ((32 * C0 ^ 2 * 2) * ((1 + Real.log (2 * Y)) ^ 2 * (1 + Real.log (2 * Y)) ^ (2 ^ (2 * M))) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)) := by
          rw [hpref]
          ring
      _ = (Y / T2 ^ 2) * ((32 * C0 ^ 2 * 2) * (1 + Real.log (2 * Y)) ^ (2 + (2 : ℝ) ^ (2 * M)) * (x ^ (ε / 2)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ))))) * (1 + Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) ^ ((2 : ℝ) ^ (2 * M) * Real.exp 2 + 1)) := by
          rw [hpowcomb]
      _ ≤ (Y / T2 ^ 2) * (Cpl * Real.log x ^ (-A')) := by
          apply mul_le_mul_of_nonneg_left hpoly
          positivity
  have hfin0 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ∫ t in (-Y)..Y, ‖∑ m ∈ rightInterval ε x, (b m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / ((q : ℝ) * (sieveQ ε x : ℝ))) ^ 2 + t ^ 2)) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
    have h1 := le_trans hchar hstep
    have hCplle : Cpl * Real.log x ^ (-A') ≤ C * Real.log x ^ (-A') :=
      mul_le_mul_of_nonneg_right hCCpl (Real.rpow_nonneg hlog0.le _)
    have h2 : (Y / T2 ^ 2) * (Cpl * Real.log x ^ (-A')) ≤
        C * (Y / T2 ^ 2) * Real.log x ^ (-A') := by
      calc (Y / T2 ^ 2) * (Cpl * Real.log x ^ (-A')) = Cpl * (Y / T2 ^ 2) * Real.log x ^ (-A') := by ring
        _ ≤ C * (Y / T2 ^ 2) * Real.log x ^ (-A') := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlog0.le _)
            apply mul_le_mul_of_nonneg_right hCCpl (by positivity)
    have h3 := le_trans h1 h2
    have hwrap : Y / T2 ^ 2 =
        x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by
      dsimp [T2, Y]
    rw [← hwrap] at h3
    simpa only [T2, Y] using h3
  have hcard : ((∅ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤
      C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    rw [Finset.card_empty, Nat.cast_zero]
    have hq0 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have hlogA : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog0.le _
    exact mul_nonneg (mul_nonneg (by linarith) hq0) hlogA
  have h2conj : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ ∅).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter P,
              a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') := by
    simpa only [Finset.sdiff_empty, b] using hfin0
  exact ⟨hcard, h2conj⟩

/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the part of the odd one dyadic block G2 coefficient sum whose divisor n is congruent to one modulo four, obtained from the odd piece by the residue-class cut n % 4 = 1. -/
theorem l30s_G2_odd_piece_modfour_one (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter
                    (fun n : ℕ => n % 4 = 1),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact odd_piece_aux_r8x3v hε hε8 a ha (fun n : ℕ => n % 4 = 1)

/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the part of the odd one dyadic block G2 coefficient sum whose divisor n is not congruent to one modulo four, obtained from the odd piece by the residue-class cut not n % 4 = 1. -/
theorem l30s_G2_odd_piece_modfour_one_ne (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter
                    (fun n : ℕ => ¬ (n % 4 = 1)),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact odd_piece_aux_r8x3v hε hε8 a ha (fun n : ℕ => ¬ (n % 4 = 1))

/-- Assemble the two residue-class pieces of the odd block estimate with the uniform
summation helper. The coefficient identity is the filter partition of the odd terms at
n % 4 = 1, and the two exceptional sets are combined by that helper. -/
theorem l30s_G2_odd_piece_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0)),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E0, hE0⟩ := l30s_G2_odd_piece_modfour_one h4 h9 hε hε8 a ha
  obtain ⟨E1, hE1⟩ := l30s_G2_odd_piece_modfour_one_ne h4 h9 hε hε8 a ha
  refine l30s_sumU (ε := ε) (κ := ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun j i x m => ∑ n ∈ ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))).filter (fun n : ℕ =>
          if i = 0 then n % 4 = 1 else ¬ (n % 4 = 1)), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)))
    (fun j x m => ∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0)), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ))) ?_ ?_ ?_
  · exact ⟨Real.exp 2, fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
      have h : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
      simp only [Finset.card_univ, Fintype.card_fin, pow_one]
      push_cast
      exact h⟩
  · refine ⟨0, fun x _ j m _ => ?_⟩
    simp only [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      show ((0 : Fin 2) = 0) = True by decide,
      show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
    exact (Finset.sum_filter_add_sum_filter_not ((((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => ¬ (n % 2 = 0))) (fun n : ℕ => n % 4 = 1) (fun n => a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)))).symm
  · refine ⟨fun j i A x q => if i = 0 then E0 j A x q else E1 j A x q, fun A hA A' hA' => ?_⟩
    obtain ⟨C0, hC0⟩ := hE0 A hA A' hA'
    obtain ⟨C1, hC1⟩ := hE1 A hA A' hA'
    refine ⟨max (max C0 C1) (Real.exp 1), fun x hx j i _ q hq1 hq2 => ?_⟩
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hL1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hL0 : 0 < Real.log x := by linarith
    have hC0le : C0 ≤ max (max C0 C1) (Real.exp 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hC1le : C1 ≤ max (max C0 C1) (Real.exp 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hx0' : C0 ≤ x := le_trans hC0le hx
    have hx1' : C1 ≤ x := le_trans hC1le hx
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hKq : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
    have hKX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') :=
      mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg hL0.le _)
    fin_cases i
    · have h := hC0 x hx0' j q hq1 hq2
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · calc C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
            = C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) *
              ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
              mul_le_mul_of_nonneg_right hC0le hKq
          _ = max (max C0 C1) (Real.exp 1) * (q : ℝ) ^ (1 / 2 : ℝ) *
              Real.log x ^ (-2 * A) := by ring
      · calc C0 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
            = C0 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right hC0le hKX
          _ = max (max C0 C1) (Real.exp 1) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by ring
    · have h := hC1 x hx1' j q hq1 hq2
      simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      refine ⟨h.1.trans ?_, h.2.trans ?_⟩
      · calc C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
            = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) *
              ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
              mul_le_mul_of_nonneg_right hC1le hKq
          _ = max (max C0 C1) (Real.exp 1) * (q : ℝ) ^ (1 / 2 : ℝ) *
              Real.log x ^ (-2 * A) := by ring
      · calc C1 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
            = C1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
          _ ≤ max (max C0 C1) (Real.exp 1) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) :=
              mul_le_mul_of_nonneg_right hC1le hKX
          _ = max (max C0 C1) (Real.exp 1) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d
