/-
Split of the one-block estimate of Lemma 30 for the principal character, conclusion 5.2
of page 43 for one dyadic block n ~ N. The coefficient is decomposed pointwise into two
contributions: the truncated Moebius divisor sum of the sifted indicator, and the residual.
Each contribution is bounded on each of the two t ranges as a separate LEAF, four in all.
The assembly adds the two components by the elementary square bound |u + v|^2 <=
2 |u|^2 + 2 |v|^2 and combines the two ranges. No new definition, and no existing statement
is changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51
import LeanLab.BHP1997.UpD52IntegralGlue
import LeanLab.BHP1997.UpD52PrincipalReflection
import LeanLab.BHP1997.Task795HilbertMVT

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

private theorem primorial_squarefree_z8r3k (z : ℝ) : Squarefree (Thm2.primorialBelow z) := by
  unfold Thm2.primorialBelow
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (Finset.mem_filter.mp hp).2.1.squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
    (Finset.mem_filter.mp hq).2.1).mpr hpq

private theorem prime_lt_primorial_z8r3k {p : ℕ} {z : ℝ} (hp : p.Prime)
    (hd : p ∣ Thm2.primorialBelow z) : (p : ℝ) < z := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
  obtain ⟨hqprime, hqz⟩ := (Finset.mem_filter.mp hq).2
  have he : p = q := ((Nat.dvd_prime hqprime).mp hpq).resolve_left hp.ne_one
  simpa only [he] using hqz

private theorem integral_shift_pow_z8r3k (s : ℝ) (hs : 1 < s) : ∫ x : ℝ in Set.Ioi (0 : ℝ), (x + 1) ^ (-s) = 1 / (s - 1) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) ((x + 1) ^ (-s)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hx1 : 0 < x + 1 := by linarith
    have h := (((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := 1 - s) (Or.inl hx1.ne')).div_const (1 - s)
    have hder : (1 * (1 - s) * (x + 1) ^ (1 - s - 1) / (1 - s)) = (x + 1) ^ (-s) := by
      rw [show (1 - s - 1 : ℝ) = -s by ring]
      have h1s : 1 - s ≠ 0 := by linarith
      field_simp
    have h'' : HasDerivAt (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) ((x + 1) ^ (-s)) x := by simpa only [id_eq, hder] using h
    exact h''
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => (x + 1) ^ (-s)) (Set.Ioi (0 : ℝ)) := integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hlim : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) Filter.atTop (nhds 0) := by
    have hPa : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s)) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (y := -(1 - s)) (by linarith)).comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
      have hfun : (fun t : ℝ => (t + 1) ^ (1 - s)) = fun t : ℝ => (t + 1) ^ (-( -(1 - s))) := by
        funext t; congr 1; ring
      rw [hfun]; exact h
    simpa using hPa.div_const (1 - s)
  have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s))
    (f' := fun x : ℝ => (x + 1) ^ (-s)) hderiv hint hlim
  rw [hmain]
  have hf0 : ((0 : ℝ) + 1) ^ (1 - s) / (1 - s) = 1 / (1 - s) := by simp
  rw [hf0, zero_sub]
  have hne : s - 1 ≠ 0 := by linarith
  have hneg : (1 : ℝ) - s = -(s - 1) := by ring
  rw [hneg]
  field_simp
private theorem tsum_nat_rpow_le_z8r3k (s : ℝ) (hs : 1 < s) : (∑' n : ℕ, ((n : ℝ) ^ (-s))) ≤ 1 + 1 / (s - 1) := by
  let g : ℝ → ℝ := fun t => (t + 1) ^ (-s)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -s) (by linarith)
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hle : x + 1 ≤ y + 1 := by linarith
    simpa only [g] using h (show (0:ℝ) < x + 1 by linarith)
      (show (0:ℝ) < y + 1 by linarith) hle
  have hint : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _
  have hmain := hanti.tsum_le_integral hint hnonneg
  have hg0 : g 0 = 1 := by simp [g]
  have hintval : (∫ x : ℝ in Set.Ioi (0 : ℝ), g x) = 1 / (s - 1) := integral_shift_pow_z8r3k s hs
  rw [hg0, hintval] at hmain
  have hf : Summable (fun n : ℕ => ((n : ℝ) ^ (-s))) := by simpa using (Real.summable_nat_rpow (p := -s)).mpr (by linarith : -s < -1)
  have hsum : (∑' n : ℕ, g n) = (∑' n : ℕ, ((n : ℝ) ^ (-s))) := by
    have hf0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
      rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
    have hnext : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) = ∑' n : ℕ, g n := by apply tsum_congr; intro n; simp [g]
    rw [← hnext]
    symm
    rw [hf.tsum_eq_zero_add, hf0, zero_add]
  rw [← hsum]
  exact hmain
private theorem rpow_sum_geometric_eq_z8r3k (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 0 < s) : (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s)) = (1 - (p : ℝ) ^ (-s))⁻¹ := by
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
private theorem euler_product_le_z8r3k (z s : ℝ) (hz : 1 < z) (hs : 1 < s) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹) ≤ 1 + 1 / (s - 1) := by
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
        have he : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
        simp only [f, if_pos rfl, norm_zero]; exact he.symm
      · have hpos : 0 ≤ ((n : ℝ) ^ (-s)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        simp [f, hn, abs_of_nonneg hpos]
    rw [hfun]; exact hbase
  have he := EulerProduct.prod_filter_prime_tsum_eq_tsum_factoredNumbers
    (R := ℝ) hf1 hmul hsumm S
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
    exact rpow_sum_geometric_eq_z8r3k p (hSprime p hp) s (by linarith)
  rw [hfilter] at he
  -- he : ∏ p ∈ S, ... = ∑' m : factoredNumbers S, f m
  have hf_eq : (fun n : ℕ => f n) = fun n : ℕ => ((n : ℝ) ^ (-s)) := by
    funext n
    by_cases hn : n = 0
    · subst hn
      have he0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -s ≠ 0)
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
  have hle : (∑' m : ↑(Nat.factoredNumbers S), f ↑m) ≤ ∑' n : ℕ, f n := Summable.tsum_subtype_le f (Nat.factoredNumbers S) hnonneg hfsum
  have htot : (∑' n : ℕ, f n) ≤ 1 + 1 / (s - 1) := by
    rw [hf_eq]
    exact tsum_nat_rpow_le_z8r3k s hs
  calc
    (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹)
        = ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := rfl
    _ = ∑' m : ↑(Nat.factoredNumbers S), f ↑m := he
    _ ≤ ∑' n : ℕ, f n := hle
    _ ≤ 1 + 1 / (s - 1) := htot
private theorem rpow_one_add_le_inv_rpow_z8r3k {x u C : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hCu : 0 ≤ C) (hu0 : 0 ≤ u) (hu : u ≤ C * x) : 1 + u ≤ (1 - x) ^ (-(C + 1)) := by
  have h1x0 : 0 < 1 - x := by linarith
  have hlog : Real.log (1 + u) ≤ (C + 1) * (-Real.log (1 - x)) := by
    have h1 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
      linarith
    have h2 : u ≤ (C + 1) * x := by nlinarith
    -- for x in [0,1): x ≤ -log(1-x)
    have h3 : x ≤ -Real.log (1 - x) := by
      have := Real.log_le_sub_one_of_pos h1x0
      -- log(1-x) ≤ (1-x)-1 = -x
      linarith
    have h4 : (C + 1) * x ≤ (C + 1) * (-Real.log (1 - x)) := mul_le_mul_of_nonneg_left h3 (by linarith)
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
private theorem prod_le_prod_nonneg_z8r3k {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ (∏ i ∈ s, g i) := by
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
private theorem prime_product_one_add_rpow_le_z8r3k (z : ℝ) (hz : 1 < z) {C0 : ℝ} (hC0 : 0 ≤ C0) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 + C0 * (p : ℝ) ^ (-1 + 1 / Real.log z)))
      ≤ (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := by classical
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
    have hx1 : (p : ℝ) ^ (-(1 + δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -(1 + δ) < 0)
    have hpδ : (p : ℝ) ^ δ ≤ Real.exp 1 := by
      have hlogp : Real.log (p : ℝ) < Real.log z := Real.log_lt_log hpR hpz
      have hbd : (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hpR]; ring_nf
      have hone : (1 : ℝ) = δ * Real.log z := by
        dsimp [δ]
        rw [one_div, inv_mul_cancel₀ hlogz.ne']
      calc (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := hbd
        _ ≤ Real.exp (δ * Real.log z) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogp.le hδpos.le)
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
    exact rpow_one_add_le_inv_rpow_z8r3k hx0 hx1 (by positivity : 0 ≤ C0 * Real.exp 2)
      (mul_nonneg hC0 (Real.rpow_nonneg hpR.le _)) hu
  have hprod_le : (∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ))) ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := by
    apply prod_le_prod_nonneg_z8r3k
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
    have hx1 : (p : ℝ) ^ (-(1 + δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -(1 + δ) < 0)
    exact inv_nonneg.mpr (by linarith)
  have hrewrite : (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D)) = (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := by
    have h1 : ∀ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) = ((1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := by
      intro p hp
      exact Real.rpow_neg_eq_inv_rpow _ _
    rw [Finset.prod_congr rfl h1]
    exact Real.finsetProd_rpow S _ hnonneg_inv D
  have hbase_le : (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ≤ 1 + Real.log z := by
    have hE := euler_product_le_z8r3k z (1 + δ) hz (by linarith)
    have h1δ : 1 / (1 + δ - 1) = Real.log z := by
      have : (1 + δ - 1 : ℝ) = δ := by ring
      rw [this]
      dsimp [δ]
      field_simp
    have hE' := hE
    rw [h1δ] at hE'
    exact hE' 
  have hbase0 : 0 ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ := Finset.prod_nonneg hnonneg_inv
  have hpow := Real.rpow_le_rpow hbase0 hbase_le hD0
  calc
    (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 + C0 * (p : ℝ) ^ (-1 + 1 / Real.log z)))
        = ∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ)) := by
          dsimp [S, δ]
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := hprod_le
    _ = (∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹) ^ D := hrewrite
    _ ≤ (1 + Real.log z) ^ D := hpow
    _ = (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := rfl
private theorem primorialBelow_pos_z8r3k (z : ℝ) : 0 < Thm2.primorialBelow z := by
  unfold Thm2.primorialBelow
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos
private theorem primeFactors_primorialBelow_z8r3k (z : ℝ) : (Thm2.primorialBelow z).primeFactors = (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) := by
  classical
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  have hP0 : Thm2.primorialBelow z ≠ 0 := (primorialBelow_pos_z8r3k z).ne'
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
private theorem card_divisors_prod_primes_z8r3k (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ((∏ p ∈ S, p).divisors.card) = 2 ^ S.card := by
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
private theorem sum_witness_divisors_le_z8r3k (z D : ℝ) (hz : 1 < z) (hD : 1 < D) (K : ℕ) : (∑ d ∈ ((Thm2.primorialBelow z).divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), ((d.divisors.card : ℕ) : ℝ) ^ (2 * K) / (d : ℝ))
      ≤ D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
  classical
  let P : ℕ := Thm2.primorialBelow z
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  let C0 : ℝ := (2 : ℝ) ^ (2 * K)
  let δ : ℝ := 1 / Real.log z
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hδ0 : 0 < δ := div_pos zero_lt_one hlogz
  have hC0 : 0 ≤ C0 := by positivity
  have hPsq : Squarefree P := primorial_squarefree_z8r3k z
  have hPne : P ≠ 0 := (primorialBelow_pos_z8r3k z).ne'
  have hPpf : P.primeFactors = S := primeFactors_primorialBelow_z8r3k z
  let term : ℕ → ℝ := fun d => ((d.divisors.card : ℕ) : ℝ) ^ (2 * K) / (d : ℝ)
  let g : ℕ → ℝ := fun d => if D ≤ (d : ℝ) then term d else 0
  have hLHS : (∑ d ∈ (P.divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), term d)
      = ∑ d ∈ P.divisors, g d := by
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
  have hstep : (∑ d ∈ P.divisors.filter (fun d => Squarefree d), g d)
      = ∑ t ∈ S.powerset, g t.val.prod := hsum
  -- pointwise bound for each subset
  have hpt : ∀ t ∈ S.powerset, g t.val.prod ≤ D ^ (-δ) * ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) := by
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
      exact card_divisors_prod_primes_z8r3k t hallprime
    have hcardpow : (((t.val.prod).divisors.card : ℕ) : ℝ) ^ (2 * K) = ∏ p ∈ t, C0 := by
      rw [hcard, Nat.cast_pow, ← pow_mul]
      calc ((2 : ℝ) ^ (t.card * (2 * K))) = C0 ^ t.card := by
            dsimp [C0]
            rw [mul_comm t.card (2 * K), pow_mul]
        _ = ∏ p ∈ t, C0 := by rw [Finset.prod_const]
    have hterm_eq : term t.val.prod = (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ)) := by
      dsimp [term]
      rw [hcardpow, hcast]
    have hCprod_nonneg : 0 ≤ ∏ p ∈ t, C0 := Finset.prod_nonneg (fun _ _ => hC0)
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
    · have hDδle : D ^ δ ≤ (t.val.prod : ℝ) ^ δ := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ D) hDle hδ0.le
      have hone : 1 ≤ D ^ (-δ) * (t.val.prod : ℝ) ^ δ := by
        calc (1 : ℝ) = D ^ (-δ) * D ^ δ := hmul_one.symm
          _ ≤ D ^ (-δ) * (t.val.prod : ℝ) ^ δ := mul_le_mul_of_nonneg_left hDδle hDinv_pos.le
      have hratio : (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ)) ≤ D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) := by
        rw [div_le_iff₀ hden_pos]
        have hdeltamul : (t.val.prod : ℝ) ^ (-1 + δ) * (∏ p ∈ t, (p : ℝ)) = (t.val.prod : ℝ) ^ δ := by
          rw [hcast.symm]
          calc (t.val.prod : ℝ) ^ (-1 + δ) * (t.val.prod : ℝ)
              = (t.val.prod : ℝ) ^ (-1 + δ) * (t.val.prod : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
            _ = (t.val.prod : ℝ) ^ ((-1 + δ) + 1) :=
                  (Real.rpow_add hd_pos (-1 + δ) 1).symm
            _ = (t.val.prod : ℝ) ^ δ := by congr 1; ring
        have heq : D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) *
              (∏ p ∈ t, (p : ℝ)) =
            (∏ p ∈ t, C0) * (D ^ (-δ) * (t.val.prod : ℝ) ^ δ) := by
          rw [← hdeltamul]; ring
        rw [heq]
        calc (∏ p ∈ t, C0) = (∏ p ∈ t, C0) * 1 := by
              ring
          _ ≤ (∏ p ∈ t, C0) * (D ^ (-δ) * (t.val.prod : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hone hCprod_nonneg
      have hgval : g t.val.prod = term t.val.prod := by
        dsimp [g]; rw [if_pos hDle]
      rw [hgval, hterm_eq]
      calc (∏ p ∈ t, C0) / (∏ p ∈ t, (p : ℝ))
          ≤ D ^ (-δ) * ((∏ p ∈ t, C0) * (t.val.prod : ℝ) ^ (-1 + δ)) := hratio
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
    (∑ d ∈ (P.divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), term d)
        = ∑ t ∈ S.powerset, g t.val.prod := by
          rw [hLHS, hsq]; exact hstep
    _ ≤ ∑ t ∈ S.powerset, D ^ (-δ) * ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) :=
        Finset.sum_le_sum hpt
    _ = D ^ (-δ) * ∑ t ∈ S.powerset, ∏ p ∈ t, (C0 * (p : ℝ) ^ (-1 + δ)) := by
        rw [Finset.mul_sum]
    _ = D ^ (-δ) * ∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ)) := by
        rw [Finset.prod_one_add]
    _ ≤ D ^ (-δ) * (1 + Real.log z) ^ (C0 * Real.exp 2 + 1) := by
        apply mul_le_mul_of_nonneg_left (prime_product_one_add_rpow_le_z8r3k z hz hC0)
          (Real.rpow_nonneg (by linarith : 0 ≤ D) _)
    _ = D ^ (-(1 / Real.log z)) *
          (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
        dsimp [δ, C0]

private theorem log_one_add_le_rpow_z8r3k {L : ℝ} (hL : 1 ≤ L) :
    Real.log (1 + L) ≤ 40 * L ^ (1 / 20 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h := Real.log_le_rpow_div (x := 1 + L) (by linarith) (by norm_num : (0 : ℝ) < 1 / 20)
  have h20 : (1 + L) ^ (1 / 20 : ℝ) / (1 / 20) = 20 * (1 + L) ^ (1 / 20 : ℝ) := by
    rw [div_eq_mul_inv, show (1 / 20 : ℝ)⁻¹ = 20 by norm_num]
    ring
  rw [h20] at h
  have hposL : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0.le _
  have hbase : (1 + L) ^ (1 / 20 : ℝ) ≤ 2 * L ^ (1 / 20 : ℝ) := by
    have hle : 1 + L ≤ 2 * L := by linarith
    have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + L) hle (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have h2 : (2 * L) ^ (1 / 20 : ℝ) = (2 : ℝ) ^ (1 / 20 : ℝ) * L ^ (1 / 20 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hL0.le]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 20 : ℝ) ≤ 1)
      simpa using hr
    have h4 : (2 : ℝ) ^ (1 / 20 : ℝ) * L ^ (1 / 20 : ℝ) ≤ 2 * L ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_right h3 hposL
    exact h1.trans h4
  have hmain := h.trans (mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 20))
  linarith
private theorem exp_decay_ge_power_z8r3k {P A' c : ℝ} (hP : 0 ≤ P) (hA : 0 < A') (hc : 0 < c) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      (1 + L) ^ P * Real.exp (-c * L ^ (1 / 10 : ℝ)) ≤ L ^ (-A') := by
  let M : ℝ := 40 * (P + A') / c
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨max 1 (M ^ (20 : ℕ)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have hMlepow : M ^ (20 : ℕ) ≤ L := le_trans (le_max_right _ _) hL
  have hL20 : M ≤ L ^ (1 / 20 : ℝ) := by
    have hMlepowR : M ^ (20 : ℝ) ≤ L := by simpa [Real.rpow_natCast] using hMlepow
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hM (20 : ℝ)) hMlepowR
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    calc M = (M ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_mul hM]
          norm_num
      _ ≤ L ^ (1 / 20 : ℝ) := h
  have hlog1 := log_one_add_le_rpow_z8r3k hL1
  have hlogL : Real.log L ≤ 40 * L ^ (1 / 20 : ℝ) := by
    have hmono : Real.log L ≤ Real.log (1 + L) := Real.log_le_log hL0 (by linarith)
    exact hmono.trans hlog1
  have hLpow_nonneg : 0 ≤ L ^ (1 / 20 : ℝ) := Real.rpow_nonneg hL0.le _
  have hcbig : 40 * (P + A') * L ^ (1 / 20 : ℝ) ≤ c * L ^ (1 / 10 : ℝ) := by
    have h20 : L ^ (1 / 10 : ℝ) = (L ^ (1 / 20 : ℝ)) * (L ^ (1 / 20 : ℝ)) := by
      rw [show (1 / 10 : ℝ) = (1 / 20 : ℝ) + (1 / 20 : ℝ) by norm_num,
        Real.rpow_add hL0]
    rw [h20]
    calc 40 * (P + A') * L ^ (1 / 20 : ℝ)
        = (c * L ^ (1 / 20 : ℝ)) * (40 * (P + A') / c) := by
          field_simp [hc.ne']
      _ ≤ (c * L ^ (1 / 20 : ℝ)) * L ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hL20 (by positivity)
      _ = c * (L ^ (1 / 20 : ℝ) * L ^ (1 / 20 : ℝ)) := by ring
  have hstep : P * Real.log (1 + L) - c * L ^ (1 / 10 : ℝ) ≤ -A' * Real.log L := by
    have h1 : P * Real.log (1 + L) ≤ P * (40 * L ^ (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog1 hP
    have h2 : A' * Real.log L ≤ A' * (40 * L ^ (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogL hA.le
    nlinarith [h1, h2, hcbig]
  have hpos1L : 0 < 1 + L := by linarith
  have hpoweq : (1 + L) ^ P = Real.exp (P * Real.log (1 + L)) := by
    rw [Real.rpow_def_of_pos hpos1L]
    congr 1
    ring
  have hrpoweq : L ^ (-A') = Real.exp (-A' * Real.log L) := by
    rw [Real.rpow_def_of_pos hL0]
    congr 1
    ring
  rw [hpoweq, hrpoweq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
private theorem rightInterval_mem_bounds_z8r3k {ε x : ℝ}
    (hT : 0 < x ^ (11 / 20 + ε)) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    (0 : ℝ) < (m : ℝ) ∧ x ^ (11 / 20 + ε) < (m : ℝ) ∧
      (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
  unfold rightInterval at hm
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hlo, hhi⟩ := hm
  have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have h1 : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) < (m : ℝ) := by exact_mod_cast hlo
  have h2 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hhi
  have hfloorle : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Nat.floor_le hT.le
  have hltfloor : x ^ (11 / 20 + ε) < (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hsucc : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
    have : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ≤ m := Nat.succ_le_of_lt hlo
    exact_mod_cast this
  have hfloor2 : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    apply Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hmpos
  · linarith
  · linarith

private theorem sum_inv_multiples_le_z8r3k {Y : ℝ} (hY1 : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS : ∀ m ∈ S, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) :
    (∑ m ∈ S.filter (fun m => d ∣ m), (1 : ℝ) / (m : ℝ))
      ≤ (1 / (d : ℝ)) * (1 + Real.log (2 * Y)) := by
  classical
  let N : ℕ := ⌊2 * Y⌋₊
  have hYpos : 0 < Y := by linarith
  have hNge : 2 ≤ N := by
    have h2 : (2 : ℝ) ≤ 2 * Y := by linarith
    exact Nat.le_floor (by simpa [N] using h2)
  have hdpos : 0 < d := by omega
  let Sd := S.filter (fun m => d ∣ m)
  let f : ℕ → ℕ := fun m => m / d
  have hinj : Set.InjOn f (Sd : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Sd, Finset.mem_filter] at ha hb
    dsimp [f] at hab
    have hda : (a / d) * d = a := Nat.div_mul_cancel ha.2
    have hdb : (b / d) * d = b := Nat.div_mul_cancel hb.2
    calc a = (a / d) * d := hda.symm
      _ = (b / d) * d := by rw [hab]
      _ = b := hdb
  have hmap : Finset.image f Sd ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    simp only [Sd, Finset.mem_filter] at hm
    have hmS := hS m hm.1
    have hmpos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_trans (by linarith : (0 : ℝ) < Y) hmS.1
      exact_mod_cast this
    have hmN : m ≤ N := Nat.le_floor (by simpa [N] using hmS.2)
    have hd_le_m : d ≤ m := Nat.le_of_dvd hmpos hm.2
    have hk1 : 1 ≤ m / d := Nat.div_pos hd_le_m hdpos
    have hkN : m / d ≤ N := le_trans (Nat.div_le_self _ _) hmN
    exact Finset.mem_Icc.mpr ⟨hk1, hkN⟩
  have hsum : (∑ m ∈ Sd, (1 : ℝ) / (m : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
    Finset.sum_le_sum_of_injOn
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (g := fun k : ℕ => (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)))
      f hinj hmap (fun m hm => by
        simp only [Sd, Finset.mem_filter] at hm
        have hmul : (m / d) * d = m := Nat.div_mul_cancel hm.2
        have hkd : (((m / d : ℕ) : ℝ) * (d : ℝ)) = (m : ℝ) := by exact_mod_cast hmul
        have hm0 : (m : ℝ) ≠ 0 := by
          have hmpos : 0 < m := by
            have hmS := hS m hm.1
            have : (0 : ℝ) < (m : ℝ) := lt_trans (by linarith : (0 : ℝ) < Y) hmS.1
            exact_mod_cast this
          exact_mod_cast hmpos.ne'
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
        have hk0 : ((m / d : ℕ) : ℝ) ≠ 0 := by
          have hmS := hS m hm.1
          have hmpos : 0 < m := by
            have : (0 : ℝ) < (m : ℝ) := lt_trans (by linarith : (0 : ℝ) < Y) hmS.1
            exact_mod_cast this
          have hkd' : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hmpos hm.2) hdpos
          exact_mod_cast hkd'.ne'
        rw [← hkd]
        have heq : (1 : ℝ) / (((m / d : ℕ) : ℝ) * (d : ℝ)) =
            (1 / (d : ℝ)) * ((1 : ℝ) / (((m / d : ℕ) : ℝ))) := by
          field_simp [hd0, hk0]
        exact le_of_eq heq)
      (fun k hk hng => by positivity)
  have hsumIcc : (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro k hk
    norm_num [one_div]
  have hharm_eq : (∑ k ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)))
      = (1 / (d : ℝ)) * (harmonic N : ℝ) := by
    rw [← Finset.mul_sum, hsumIcc]
  have hbd : (harmonic N : ℝ) ≤ 1 + Real.log (2 * Y) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hfloor : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hNpos hfloor
    have h := harmonic_le_one_add_log N
    have h' : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := by simpa using h
    linarith
  have hdR : 0 ≤ 1 / (d : ℝ) := by positivity
  calc (∑ m ∈ S.filter (fun m => d ∣ m), (1 : ℝ) / (m : ℝ))
      = ∑ m ∈ Sd, (1 : ℝ) / (m : ℝ) := rfl
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) := hsum
    _ = (1 / (d : ℝ)) * (harmonic N : ℝ) := hharm_eq
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log (2 * Y)) := mul_le_mul_of_nonneg_left hbd hdR
private theorem coeff_bound_z8r3k {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hSsub : S ⊆ m.divisors) {a : ℝ → ℕ → ℝ} {B K x z y : ℝ} (hK : 0 ≤ K)
    (ha : ∀ n, |a x n| ≤ K * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hΔ : ∀ n ∈ S, |upperRough (m / n) z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ))|
      ≤ ((m / n).divisors.card : ℝ)) :
    |∑ n ∈ S, a x n * (upperRough (m / n) z -
      (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)))| ≤
      K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 2) := by
  classical
  have hτm_ge : (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
    have hpos : 0 < m.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
    exact_mod_cast hpos
  have hτm_pos : (0 : ℝ) < ((m.divisors.card : ℕ) : ℝ) := by linarith
  have hterm : ∀ n ∈ S,
      |a x n * (upperRough (m / n) z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)))|
        ≤ K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) := by
    intro n hn
    have hnm : n ∈ m.divisors := hSsub hn
    have hndvd : n ∣ m := (Nat.mem_divisors.mp hnm).1
    have hnne : n ≠ 0 := by
      intro h0
      have : m = 0 := zero_dvd_iff.mp (h0 ▸ hndvd)
      exact hm.ne' this
    have hτn_ge : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      have hpos : 0 < n.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hnne⟩
      exact_mod_cast hpos
    have hτle_nm : n.divisors.card ≤ m.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (m := n) (n := m) hm.ne' hndvd)
    have hτn_le : ((n.divisors.card : ℕ) : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast hτle_nm
    have hτpow : ((n.divisors.card : ℕ) : ℝ) ^ B ≤
        ((m.divisors.card : ℕ) : ℝ) ^ (max B 0) := by
      by_cases hB : 0 ≤ B
      · have hmax : max B 0 = B := max_eq_left hB
        rw [hmax]
        exact Real.rpow_le_rpow (by positivity) hτn_le hB
      · have hBneg : B < 0 := lt_of_not_ge hB
        have hmax : max B 0 = 0 := max_eq_right hBneg.le
        rw [hmax, Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos hτn_ge hBneg.le
    have hτq_le : ((m / n).divisors.card : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      have hq_dvd_m : m / n ∣ m := by
        refine ⟨n, ?_⟩
        rw [mul_comm, Nat.mul_div_cancel' hndvd]
      have hq_ne : m / n ≠ 0 := by
        have hndvdpos : 0 < n := Nat.pos_of_ne_zero hnne
        have hle : n ≤ m := Nat.le_of_dvd hm hndvd
        exact (Nat.div_pos hle hndvdpos).ne'
      have hle : (m / n).divisors.card ≤ m.divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd (m := m / n) (n := m) hm.ne' hq_dvd_m)
      exact_mod_cast hle
    have ha_n : |a x n| ≤ K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0) := by
      refine (ha n).trans ?_
      exact mul_le_mul_of_nonneg_left hτpow hK
    rw [abs_mul]
    have hΔn := hΔ n hn
    have h1 : |a x n| * |upperRough (m / n) z -
        (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ))|
        ≤ (K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0)) * ((m.divisors.card : ℕ) : ℝ) :=
      mul_le_mul ha_n (hΔn.trans hτq_le) (abs_nonneg _) (by positivity)
    have h2 : (K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0)) *
        ((m.divisors.card : ℕ) : ℝ) =
        K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) := by
      calc (K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0)) *
          ((m.divisors.card : ℕ) : ℝ)
          = K * (((m.divisors.card : ℕ) : ℝ) ^ (max B 0) * ((m.divisors.card : ℕ) : ℝ)) := by ring
        _ = K * (((m.divisors.card : ℕ) : ℝ) ^ (max B 0) *
              ((m.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
        _ = K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) := by
            congr 1
            rw [← Real.rpow_add hτm_pos (max B 0) (1 : ℝ)]
    exact h1.trans h2.le
  calc |∑ n ∈ S, a x n * (upperRough (m / n) z -
        (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)))|
      ≤ ∑ n ∈ S, |a x n * (upperRough (m / n) z -
        (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m.divisors.card : ℕ) : ℝ) * (K *
        ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcardle : S.card ≤ m.divisors.card := Finset.card_le_card hSsub
        exact_mod_cast hcardle
    _ = K * (((m.divisors.card : ℕ) : ℝ) * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1)) := by
        ring
    _ = K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 2) := by
        congr 1
        calc ((m.divisors.card : ℕ) : ℝ) * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1)
            = ((m.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) *
                ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) := by rw [Real.rpow_one]
          _ = ((m.divisors.card : ℕ) : ℝ) ^ (1 + (max B 0 + 1)) := by
              exact (Real.rpow_add hτm_pos (1 : ℝ) (max B 0 + 1)).symm
          _ = ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 2) := by
              congr 1; ring

private theorem cpow_half_add_I_inv_eq_z8r3k (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))⁻¹ =
      ((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Complex.cpow_neg]
  rw [Complex.cpow_def_of_ne_zero hm0]
  have hmlog : Complex.log (m : ℂ) = ((Real.log (m : ℝ)) : ℂ) :=
    (Complex.ofReal_log hmR.le).symm
  rw [hmlog]
  have hsplit : ((Real.log (m : ℝ) : ℝ) : ℂ) * (-((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ((-(Real.log (m : ℝ) / 2) : ℝ) : ℂ) +
        ((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_inv]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmR, ← Real.exp_neg]
  congr 1
  ring

private theorem y_rpow_neg_inv_log_z_z8r3k {x ε : ℝ} (hx : 1 < x) :
    (x ^ (ε / 2 : ℝ)) ^ (-(1 / Real.log (Real.exp (Real.log x ^ (9 / 10 : ℝ)))))
      = Real.exp (-(ε / 2) * Real.log x ^ (1 / 10 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  have hL : 0 < L := Real.log_pos hx
  have hzlog : Real.log (Real.exp (L ^ (9 / 10 : ℝ))) = L ^ (9 / 10 : ℝ) := Real.log_exp _
  have hy : x ^ (ε / 2 : ℝ) = Real.exp ((ε / 2) * L) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    dsimp [L]
    ring
  rw [hy, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, hzlog]
  congr 1
  have hL9pos : 0 < L ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hL _
  have hratio : L / L ^ (9 / 10 : ℝ) = L ^ (1 / 10 : ℝ) := by
    rw [div_eq_iff hL9pos.ne', mul_comm, ← Real.rpow_add hL]
    norm_num
  have hprod : (ε / 2) * L * (-(1 / L ^ (9 / 10 : ℝ))) =
      -(ε / 2) * L ^ (1 / 10 : ℝ) := by
    have h1 : (ε / 2) * L * (-(1 / L ^ (9 / 10 : ℝ))) =
        -((ε / 2) * (L / L ^ (9 / 10 : ℝ))) := by
      field_simp [hL9pos.ne']
    rw [h1, hratio]
    ring
  exact hprod
private theorem sum_inv_support_le_z8r3k {Y : ℝ} (hY1 : 1 ≤ Y) {J D : Finset ℕ}
    (hJ : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y)
    (hD1 : ∀ d ∈ D, 1 ≤ d) :
    (∑ m ∈ J.filter (fun m => ∃ d ∈ D, d ∣ m), (1 : ℝ) / (m : ℝ))
    ≤ (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y)) := by
  classical
  let W := J.filter (fun m => ∃ d ∈ D, d ∣ m)
  have hstep1 : (∑ m ∈ W, (1 : ℝ) / (m : ℝ)) ≤
      ∑ m ∈ W, ∑ d ∈ D, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) := by
    apply Finset.sum_le_sum; intro m hm
    obtain ⟨d, hdD, hdm⟩ := (Finset.mem_filter.mp hm).2
    have hnonneg : ∀ d' ∈ D, 0 ≤ (if d' ∣ m then (1 : ℝ) / (m : ℝ) else 0) := by
      intro d' hd'
      split_ifs <;> positivity
    calc (1 : ℝ) / (m : ℝ) = (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) := by
          rw [if_pos hdm]
      _ ≤ ∑ d' ∈ D, (if d' ∣ m then (1 : ℝ) / (m : ℝ) else 0) :=
          Finset.single_le_sum hnonneg hdD
  have hstep2 : (∑ m ∈ W, ∑ d ∈ D, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0)) ≤
      ∑ m ∈ J, ∑ d ∈ D, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m hm _ => Finset.sum_nonneg (fun d hd => by split_ifs <;> positivity))
  have hstep3 : (∑ m ∈ J, ∑ d ∈ D, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0)) =
      ∑ d ∈ D, ∑ m ∈ J.filter (fun m => d ∣ m), (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d hd
    rw [Finset.sum_filter]
  have hstep4 : (∑ d ∈ D, ∑ m ∈ J.filter (fun m => d ∣ m), (1 : ℝ) / (m : ℝ)) ≤
      ∑ d ∈ D, (1 / (d : ℝ)) * (1 + Real.log (2 * Y)) := by
    apply Finset.sum_le_sum; intro d hd
    exact sum_inv_multiples_le_z8r3k hY1 (hD1 d hd) hJ
  have hstep5 : (∑ d ∈ D, (1 / (d : ℝ)) * (1 + Real.log (2 * Y))) =
      (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y)) := by
    rw [← Finset.sum_mul]
  exact hstep1.trans (hstep2.trans (hstep3.le.trans (hstep4.trans hstep5.le)))
private theorem support_card_le_z8r3k {Y : ℝ} (hY1 : 1 ≤ Y) {J D : Finset ℕ}
    (hJ : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y)
    (hD1 : ∀ d ∈ D, 1 ≤ d) :
    (((J.filter (fun m => ∃ d ∈ D, d ∣ m)).card : ℕ) : ℝ)
    ≤ 2 * Y * ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y))) := by
  classical
  let W := J.filter (fun m => ∃ d ∈ D, d ∣ m)
  have hsum := sum_inv_support_le_z8r3k hY1 hJ hD1
  have hcard : ((W.card : ℕ) : ℝ) = ∑ m ∈ W, (1 : ℝ) := by simp
  rw [show J.filter (fun m => ∃ d ∈ D, d ∣ m) = W from rfl, hcard]
  calc (∑ m ∈ W, (1 : ℝ))
      ≤ ∑ m ∈ W, (2 * Y) * ((1 : ℝ) / (m : ℝ)) := by
        apply Finset.sum_le_sum; intro m hm
        have hJm := hJ m (Finset.mem_filter.mp hm).1
        have hmpos : 0 < (m : ℝ) := lt_trans (by linarith : (0 : ℝ) < Y) hJm.1
        have hle : (1 : ℝ) ≤ (2 * Y) / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          linarith [hJm.2]
        calc (1 : ℝ) ≤ (2 * Y) / (m : ℝ) := hle
          _ = (2 * Y) * ((1 : ℝ) / (m : ℝ)) := by field_simp
    _ = (2 * Y) * ∑ m ∈ W, (1 : ℝ) / (m : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (2 * Y) * ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y))) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = 2 * Y * ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y))) := by ring
set_option maxHeartbeats 1600000 in
private theorem card_divisors_mul_le_z8r3k (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private theorem upperRough_sum_z8r3k (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    upperRough n z =
      ∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d => d ∣ n),
        (ArithmeticFunction.moebius d : ℝ) := by
  classical
  let P := Thm2.primorialBelow z
  have hP : P ≠ 0 := (primorialBelow_pos_z8r3k z).ne'
  have hg : Nat.gcd n P ≠ 0 := by
    intro h
    have hd : Nat.gcd n P ∣ P := Nat.gcd_dvd_right n P
    rw [h] at hd
    exact hP (zero_dvd_iff.mp hd)
  have he : P.divisors.filter (fun d => d ∣ n) = (Nat.gcd n P).divisors := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hdn⟩
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn (Nat.mem_divisors.mp hd).1, hg⟩
    · intro hd
      have h := (Nat.mem_divisors.mp hd).1
      exact ⟨Nat.mem_divisors.mpr ⟨h.trans (Nat.gcd_dvd_right _ _), hP⟩,
        h.trans (Nat.gcd_dvd_left _ _)⟩
  have hiff : (∀ p ∈ n.primeFactors, z ≤ (p : ℝ)) ↔ Nat.gcd n P = 1 := by
    constructor
    · intro hgood
      by_contra hne
      have hpos : 0 < Nat.gcd n P := Nat.pos_of_ne_zero hg
      have hgt : 1 < Nat.gcd n P := by omega
      let p := (Nat.gcd n P).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega : Nat.gcd n P ≠ 1)
      have hpdvd : p ∣ Nat.gcd n P := Nat.minFac_dvd _
      have hpn : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hpP : p ∣ P := hpdvd.trans (Nat.gcd_dvd_right _ _)
      have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      have hle : z ≤ (p : ℝ) := hgood p hpmem
      have hlt : (p : ℝ) < z := prime_lt_primorial_z8r3k hp hpP
      linarith
    · intro hg1 p hp
      by_contra hplt
      have hple : (p : ℝ) < z := lt_of_not_ge hplt
      have hp' := Nat.mem_primeFactors.mp hp
      have hpz : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hple
      have hpin : p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpz, ⟨hp'.1, hple⟩⟩
      have hmemPf : p ∈ P.primeFactors := by
        rw [primeFactors_primorialBelow_z8r3k z]
        exact hpin
      have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors hmemPf
      have hpgcd : p ∣ Nat.gcd n P := Nat.dvd_gcd hp'.2.1 hpP
      have : p ∣ 1 := hg1 ▸ hpgcd
      exact hp'.1.not_dvd_one this
  have hup : upperRough n z = if Nat.gcd n P = 1 then (1 : ℝ) else 0 := by
    unfold upperRough
    by_cases h : (∀ p ∈ n.primeFactors, z ≤ (p : ℝ))
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun hB => h (hiff.mpr hB))]
  rw [hup, he]
  symm
  have hmul := congrArg (fun f : ArithmeticFunction ℝ => f (Nat.gcd n P))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using hmul

private theorem upperRough_partition_z8r3k (n : ℕ) (hn : 1 ≤ n) (z γ : ℝ) :
    upperRough n z =
      (∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ γ),
        (ArithmeticFunction.moebius d : ℝ)) +
      ∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ γ < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) := by
  rw [upperRough_sum_z8r3k n hn z]
  have h := Finset.sum_filter_add_sum_filter_not
    ((Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ n))
    (fun d : ℕ => (d : ℝ) ≤ γ) (fun d => (ArithmeticFunction.moebius d : ℝ))
  simpa only [Finset.filter_filter, and_assoc, not_le] using h.symm

private theorem upperRough_tail_bound_z8r3k (n : ℕ) (hn : 1 ≤ n) (z γ : ℝ) :
    |upperRough n z -
      (∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ γ),
        (ArithmeticFunction.moebius d : ℝ))| ≤
      (((Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ γ < (d : ℝ))).card : ℝ) := by
  have he : upperRough n z -
      (∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ (d : ℝ) ≤ γ),
        (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ γ < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) := by
    linarith only [upperRough_partition_z8r3k n hn z γ]
  rw [he]
  calc
    _ ≤ ∑ d ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ γ < (d : ℝ)),
        |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ (Thm2.primorialBelow z).divisors.filter
        (fun d : ℕ => d ∣ n ∧ γ < (d : ℝ)), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = _ := by simp

private theorem delta_support_z8r3k {k : ℕ} (hk : 1 ≤ k) {z γ : ℝ} (hγ : 1 ≤ γ)
    (hΔ : upperRough k z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => d ∣ k ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ)) ≠ 0) :
    ∃ d ∈ ((Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => γ < (d : ℝ) ∧ (d : ℝ) ≤ γ * z)), d ∣ k := by
  classical
  let P := Thm2.primorialBelow z
  have hPpos : 0 < P := primorialBelow_pos_z8r3k z
  have hpart := upperRough_partition_z8r3k k hk z γ
  have htail : (∑ d ∈ P.divisors.filter (fun d : ℕ => d ∣ k ∧ γ < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℝ)) ≠ 0 := by
    intro h0
    apply hΔ
    rw [hpart, h0, add_zero, sub_self]
  obtain ⟨d, hdmem, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero htail
  have hdinfo := Finset.mem_filter.mp hdmem
  have hdPmem : d ∈ P.divisors := hdinfo.1
  have hdk : d ∣ k := hdinfo.2.1
  have hγd : γ < (d : ℝ) := hdinfo.2.2
  have hdP : d ∣ P := (Nat.mem_divisors.mp hdPmem).1
  have hdne : d ≠ 0 := by
    intro hd0
    have : P = 0 := by
      have h := zero_dvd_iff.mp (hd0 ▸ hdP)
      exact h
    exact hPpos.ne' this
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
  have hμZ : ArithmeticFunction.moebius d ≠ 0 := by
    intro h; apply hμ; simp [h]
  have hsqd : Squarefree d := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμZ
  let S : Finset ℕ := d.divisors.filter (fun e => γ < (e : ℝ))
  have hSne : S.Nonempty := by
    refine ⟨d, ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors_self d hdne, hγd⟩
  let e := S.min' hSne
  have heS : e ∈ S := S.min'_mem hSne
  have heS' := Finset.mem_filter.mp heS
  have hde : e ∣ d := Nat.dvd_of_mem_divisors heS'.1
  have hγe : γ < (e : ℝ) := heS'.2
  have he_gt1R : (1 : ℝ) < (e : ℝ) := lt_of_le_of_lt hγ hγe
  have he_gt1 : 1 < e := by exact_mod_cast he_gt1R
  have hepos : 0 < e := by omega
  have hp : e.minFac.Prime := Nat.minFac_prime (by omega : e ≠ 1)
  have hpdvd : e.minFac ∣ e := Nat.minFac_dvd e
  let e' := e / e.minFac
  have hpe : e.minFac * e' = e := Nat.mul_div_cancel' hpdvd
  have he'_dvd_e : e' ∣ e := ⟨e.minFac, by rw [mul_comm e' e.minFac, hpe]⟩
  have he'_dvd_d : e' ∣ d := he'_dvd_e.trans hde
  have he'_mem : e' ∈ d.divisors := Nat.mem_divisors.mpr ⟨he'_dvd_d, hdne⟩
  have hnotS : e' ∉ S := by
    intro he'S
    have he'γ : γ < (e' : ℝ) := (Finset.mem_filter.mp he'S).2
    have hle : e ≤ e' := Finset.min'_le S e' he'S
    have hlt : e' < e := by
      have hp2 : 1 < e.minFac := hp.one_lt
      have h' : e / e.minFac < e := Nat.div_lt_self hepos hp2
      simpa [e'] using h'
    omega
  have he'_leγ : (e' : ℝ) ≤ γ := by
    have : ¬ γ < (e' : ℝ) := by
      intro h; exact hnotS (Finset.mem_filter.mpr ⟨he'_mem, h⟩)
    linarith
  have hp_lt_z : (e.minFac : ℝ) < z :=
    prime_lt_primorial_z8r3k hp (hpdvd.trans (hde.trans hdP))
  have he_le : (e : ℝ) ≤ γ * z := by
    have hcast : (e : ℝ) = (e.minFac : ℝ) * (e' : ℝ) := by
      rw [← Nat.cast_mul, hpe]
    rw [hcast]
    have hp_pos : (0 : ℝ) ≤ (e.minFac : ℝ) := by positivity
    have h1 : (e.minFac : ℝ) * (e' : ℝ) ≤ (e.minFac : ℝ) * γ :=
      mul_le_mul_of_nonneg_left he'_leγ hp_pos
    have h2 : (e.minFac : ℝ) * γ ≤ z * γ :=
      mul_le_mul_of_nonneg_right hp_lt_z.le (by linarith [hγ])
    nlinarith [h1, h2]
  refine ⟨e, ?_, hde.trans hdk⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hde.trans hdP, hPpos.ne'⟩,
    hγe, he_le⟩

private theorem delta_abs_le_tau_z8r3k (k : ℕ) (hk : 1 ≤ k) (z γ : ℝ) :
    |upperRough k z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => d ∣ k ∧ (d : ℝ) ≤ γ), (ArithmeticFunction.moebius d : ℝ))| ≤
      (k.divisors.card : ℝ) := by
  have htail := upperRough_tail_bound_z8r3k k hk z γ
  refine htail.trans ?_
  have hsub : ((Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => d ∣ k ∧ γ < (d : ℝ))) ⊆ k.divisors := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hdmem := Finset.mem_filter.mp hd'.1
    exact Nat.mem_divisors.mpr ⟨hd'.2.1, by omega⟩
  exact_mod_cast Finset.card_le_card hsub

private theorem sum_inv_D_le_z8r3k {y z : ℝ} (hy : 1 < y) (hz : 1 < z) :
    (∑ d ∈ ((Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => y < (d : ℝ) ∧ (d : ℝ) ≤ y * z)), (1 : ℝ) / (d : ℝ))
    ≤ y ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ (Real.exp 2 + 1) := by
  classical
  let P := Thm2.primorialBelow z
  let D := P.divisors.filter (fun d : ℕ => y < (d : ℝ) ∧ (d : ℝ) ≤ y * z)
  let E := P.divisors.filter (fun d : ℕ => y ≤ (d : ℝ))
  have hsub : D ⊆ E := by
    intro d hd
    simp only [D, E, Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, le_of_lt hd.2.1⟩
  have h1 : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ ∑ d ∈ E, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
  have hw := sum_witness_divisors_le_z8r3k z y hz hy 0
  have hw' : (∑ d ∈ E, (1 : ℝ) / (d : ℝ)) ≤ y ^ (-(1 / Real.log z)) *
      (1 + Real.log z) ^ (Real.exp 2 + 1) := by
    have hEq : (∑ d ∈ E, (1 : ℝ) / (d : ℝ)) =
        (∑ d ∈ P.divisors.filter (fun d : ℕ => y ≤ (d : ℝ)),
          (((d.divisors.card : ℕ) : ℝ) ^ (2 * 0)) / (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp
    rw [hEq]
    simpa using hw
  exact h1.trans hw'

private theorem harmonicDivisorMoment_sum_z8r3k (k N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) ≤
      (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
  classical
  -- induction with the same argument as EnergyLogC165
  have hrec : ∀ r M : ℕ, (∑ n ∈ Finset.Icc 1 M,
      ((n.divisors.card : ℕ) : ℝ) ^ (r + 1) / (n : ℝ)) ≤
      (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ r / (n : ℝ)) ^ 2 := by
    intro r M
    set f : ℕ → ℝ := fun n => ((n.divisors.card : ℕ) : ℝ) ^ r / (n : ℝ) with hf
    have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
    have hdiv_eq_filter : ∀ {n : ℕ}, n ∈ Finset.Icc 1 M →
        n.divisors = (Finset.Icc 1 M).filter (· ∣ n) := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans h2⟩, hd⟩
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
    have step1 : (∑ n ∈ Finset.Icc 1 M,
          ((n.divisors.card : ℕ) : ℝ) ^ (r + 1) / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 M).filter (· ∣ n), f n := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← hdiv_eq_filter hn, hf]
      simp only
      rw [pow_succ]
      ring
    have step2 : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ (Finset.Icc 1 M).filter (· ∣ n), f n =
        ∑ d ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 M).filter (d ∣ ·), f n := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    have step3 : ∀ d ∈ Finset.Icc 1 M,
        ∑ n ∈ (Finset.Icc 1 M).filter (d ∣ ·), f n ≤
          ∑ m ∈ Finset.Icc 1 M, f d * f m := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hinj : Set.InjOn (fun m => d * m) (Finset.Icc 1 M : Set ℕ) := by
        intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_left hd1 hxy
      have hsub : (Finset.Icc 1 M).filter (d ∣ ·) ⊆ (Finset.Icc 1 M).image (fun m => d * m) := by
        intro n hn
        obtain ⟨hnI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hnI
        refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm; simp at h1
          · exact hm
        · exact (Nat.le_mul_of_pos_left m hd1).trans h2
      calc ∑ n ∈ (Finset.Icc 1 M).filter (d ∣ ·), f n
          ≤ ∑ n ∈ (Finset.Icc 1 M).image (fun m => d * m), f n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf0 n)
        _ = ∑ m ∈ Finset.Icc 1 M, f (d * m) := Finset.sum_image (fun x hx y hy h => hinj hx hy h)
        _ ≤ ∑ m ∈ Finset.Icc 1 M, f d * f m := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            rw [hf]
            simp only
            have hc : (((d * m).divisors.card : ℕ) : ℝ) ≤
                ((d.divisors.card : ℕ) : ℝ) * ((m.divisors.card : ℕ) : ℝ) := by
              exact_mod_cast card_divisors_mul_le_z8r3k d m
            have hpow : (((d * m).divisors.card : ℕ) : ℝ) ^ r ≤
                ((d.divisors.card : ℕ) : ℝ) ^ r * ((m.divisors.card : ℕ) : ℝ) ^ r := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) hc r
            rw [Nat.cast_mul, div_mul_div_comm]
            exact div_le_div_of_nonneg_right hpow (by positivity)
    calc (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ (r + 1) / (n : ℝ))
        = ∑ d ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 M).filter (d ∣ ·), f n := by rw [step1, step2]
      _ ≤ ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M, f d * f m := Finset.sum_le_sum step3
      _ = (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ r / (n : ℝ)) ^ 2 := by
          rw [sq, hf, Finset.sum_mul_sum]
  have hzero : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) ^ (0 : ℕ) / (n : ℝ))
      ≤ 1 + Real.log (N : ℝ) := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    simpa [one_div] using h
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    calc (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) ^ (k + 1) / (n : ℝ))
        ≤ (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) ^ 2 := hrec k N
      _ ≤ ((1 + Real.log (N : ℝ)) ^ (2 ^ k)) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) ih 2
      _ = (1 + Real.log (N : ℝ)) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

private theorem cpow_neg_I_eq_exp_z8r3k {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (m : ℂ) ^ (-((t : ℂ) * I)) =
      Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hm0]
  have hmlog : Complex.log (m : ℂ) = ((Real.log (m : ℝ)) : ℂ) :=
    (Complex.ofReal_log hmpos.le).symm
  rw [hmlog]
  congr 1
  push_cast
  ring

private theorem weighted_mv_bound_z8r3k :
    ∃ Cmv : ℝ, 0 ≤ Cmv ∧
      ∀ (S : Finset ℕ) (b : ℕ → ℂ) {Y U a d : ℝ},
        0 ≤ Y → 0 < U → a ≤ d → -Y ≤ a → d ≤ Y →
        (∀ m ∈ S, 1 ≤ m) → (∀ m ∈ S, Y < (m : ℝ)) →
        (∫ t in a..d, ‖∑ m ∈ S, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            (U ^ 2 + t ^ 2)) ≤
          Cmv * (∑ m ∈ S, ‖b m‖ ^ 2) / U ^ 2 := by
  obtain ⟨K, hK⟩ := LeanLab.BHP1997.Task795.leaf521_dirichlet_mvt
  refine ⟨max (2 + |K|) 1, by positivity, ?_⟩
  intro S b Y U a d hY hU had hlo hhi hS hSY
  let aa : ℕ → ℂ := fun m => b m * ((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹
  have hpoly : ∀ t : ℝ,
      (∑ m ∈ S, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∑ m ∈ S, aa m * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    intro t
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := hS m hm
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    calc b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        = b m * ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))⁻¹ := by rw [div_eq_mul_inv]
      _ = b m * (((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I)) := by
          rw [cpow_half_add_I_inv_eq_z8r3k m hm1 t]
      _ = (b m * ((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹) *
            (m : ℂ) ^ (-((t : ℂ) * I)) := by
          rw [cpow_neg_I_eq_exp_z8r3k hm1 t]
          ring
  let F : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2)
  let G : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S, aa m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2
  have hF_eq_G : ∀ t : ℝ, F t = G t / (U ^ 2 + t ^ 2) := by
    intro t
    dsimp [F, G]
    rw [hpoly t]
  have hcont : Continuous (fun t : ℝ => G t / (U ^ 2 + t ^ 2)) := by
    have hnum : Continuous (fun t : ℝ => ∑ m ∈ S, aa m * (m : ℂ) ^ (-((t : ℂ) * I))) := by
      refine continuous_finsetSum _ (fun m hm => ?_)
      have hm1 : 1 ≤ m := hS m hm
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hcp : Continuous (fun t : ℝ => (m : ℂ) ^ (-((t : ℂ) * I))) := by
        refine Continuous.const_cpow ?_ (Or.inl hm0)
        fun_prop
      exact continuous_const.mul hcp
    refine ((hnum.norm.pow 2)).div (by fun_prop) (fun t => ?_)
    have : 0 < U ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)
    positivity
  have hcontF : Continuous F := by
    have : F = fun t => G t / (U ^ 2 + t ^ 2) := funext hF_eq_G
    rw [this]; exact hcont
  have hint_F : IntervalIntegrable F MeasureTheory.volume (-Y) Y :=
    (hcontF.continuousOn).intervalIntegrable
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-Y) Y)] (fun t => F t) := by
    filter_upwards with t
    dsimp [F]
    exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmono : (∫ t in a..d, F t) ≤ ∫ t in (-Y)..Y, F t :=
    intervalIntegral.integral_mono_interval (c := -Y) (d := Y) (a := a) (b := d)
      hlo had hhi hnonneg hint_F
  have hrewrite : (∫ t in (-Y)..Y, F t) = ∫ t in (-Y)..Y, G t / (U ^ 2 + t ^ 2) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact hF_eq_G t
  have hweight : (∫ t in (-Y)..Y, G t / (U ^ 2 + t ^ 2)) ≤
      (∫ t in (-Y)..Y, G t) / U ^ 2 := by
    have hGcont : Continuous G := by
      have hnum : Continuous (fun t : ℝ => ∑ m ∈ S, aa m * (m : ℂ) ^ (-((t : ℂ) * I))) := by
        refine continuous_finsetSum _ (fun m hm => ?_)
        have hm1 : 1 ≤ m := hS m hm
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      exact hnum.norm.pow 2
    have hGWcont : Continuous (fun t : ℝ => G t / (U ^ 2 + t ^ 2)) := by
      refine (hGcont.div (by fun_prop) (fun t => ?_))
      have : 0 < U ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)
      positivity
    have hGWint : IntervalIntegrable (fun t : ℝ => G t / (U ^ 2 + t ^ 2))
        MeasureTheory.volume (-Y) Y := (hGWcont.continuousOn).intervalIntegrable
    have hGint : IntervalIntegrable G MeasureTheory.volume (-Y) Y :=
      (hGcont.continuousOn).intervalIntegrable
    have hconstint : IntervalIntegrable (fun t : ℝ => G t * (1 / U ^ 2))
        MeasureTheory.volume (-Y) Y := hGint.mul_const _
    have hle : (∫ t in (-Y)..Y, G t / (U ^ 2 + t ^ 2)) ≤
        ∫ t in (-Y)..Y, G t * (1 / U ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hGWint hconstint (fun t _ => ?_)
      have hden : 0 < U ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hU 2) (sq_nonneg t)
      have hGnn : 0 ≤ G t := sq_nonneg _
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hGnn
      rw [one_div]
      exact inv_anti₀ (pow_pos hU 2) (by nlinarith [sq_nonneg t])
    calc (∫ t in (-Y)..Y, G t / (U ^ 2 + t ^ 2))
        ≤ ∫ t in (-Y)..Y, G t * (1 / U ^ 2) := hle
      _ = (∫ t in (-Y)..Y, G t) * (1 / U ^ 2) := by
          rw [intervalIntegral.integral_mul_const]
      _ = (∫ t in (-Y)..Y, G t) / U ^ 2 := by ring
  have hmvt : (∫ t in (-Y)..Y, G t) ≤
      ∑ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2 := by
    have hK' := hK S aa Y hY hS
    calc (∫ t in (-Y)..Y, G t)
        = ∫ t in (-Y)..Y, ‖∑ m ∈ S, aa m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 := rfl
      _ ≤ ∑ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2 := hK'
  have hterm : ∀ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2 ≤
      (2 + |K|) * ‖b m‖ ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := hS m hm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmY : Y < (m : ℝ) := hSY m hm
    have haa : ‖aa m‖ ^ 2 = ‖b m‖ ^ 2 / (m : ℝ) := by
      dsimp [aa]
      have hsqrtn : ‖((Real.sqrt (m : ℝ) : ℝ) : ℂ)‖ = Real.sqrt (m : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
      calc ‖b m * ((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹‖ ^ 2
          = ‖b m‖ ^ 2 * ‖((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹‖ ^ 2 := by
              rw [norm_mul, mul_pow]
        _ = ‖b m‖ ^ 2 * (Real.sqrt (m : ℝ))⁻¹ ^ 2 := by rw [norm_inv, hsqrtn]
        _ = ‖b m‖ ^ 2 / (m : ℝ) := by
              rw [inv_pow, hsq, div_eq_mul_inv]
    rw [haa]
    have hYle : 2 * Y ≤ 2 * (m : ℝ) := by linarith
    have hKle : K * (m : ℝ) ≤ |K| * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hmR.le
    have hnum : 2 * Y + K * (m : ℝ) ≤ (2 + |K|) * (m : ℝ) := by
      have : (2 + |K|) * (m : ℝ) = 2 * (m : ℝ) + |K| * (m : ℝ) := by ring
      linarith
    have hb0 : 0 ≤ ‖b m‖ ^ 2 := sq_nonneg _
    calc (2 * Y + K * (m : ℝ)) * (‖b m‖ ^ 2 / (m : ℝ))
        = ((2 * Y + K * (m : ℝ)) / (m : ℝ)) * ‖b m‖ ^ 2 := by
            field_simp [hmR.ne']
      _ ≤ (2 + |K|) * ‖b m‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ hb0
            rw [div_le_iff₀ hmR]
            exact hnum
  have hsumterm : (∑ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2) ≤
      (2 + |K|) * ∑ m ∈ S, ‖b m‖ ^ 2 := by
    calc (∑ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2)
        ≤ ∑ m ∈ S, (2 + |K|) * ‖b m‖ ^ 2 := Finset.sum_le_sum hterm
      _ = (2 + |K|) * ∑ m ∈ S, ‖b m‖ ^ 2 := by rw [Finset.mul_sum]
  have hmain : (∫ t in (-Y)..Y, F t) ≤ (2 + |K|) * (∑ m ∈ S, ‖b m‖ ^ 2) / U ^ 2 := by
    calc (∫ t in (-Y)..Y, F t)
        = ∫ t in (-Y)..Y, G t / (U ^ 2 + t ^ 2) := hrewrite
      _ ≤ (∫ t in (-Y)..Y, G t) / U ^ 2 := hweight
      _ ≤ (∑ m ∈ S, (2 * Y + K * (m : ℝ)) * ‖aa m‖ ^ 2) / U ^ 2 := by
            exact div_le_div_of_nonneg_right hmvt (pow_pos hU 2).le
      _ ≤ ((2 + |K|) * ∑ m ∈ S, ‖b m‖ ^ 2) / U ^ 2 := by
            exact div_le_div_of_nonneg_right hsumterm (pow_pos hU 2).le
  have hCm : (2 + |K|) ≤ max (2 + |K|) 1 := le_max_left _ _
  have hsum_nonneg : 0 ≤ ∑ m ∈ S, ‖b m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc (∫ t in a..d, ‖∑ m ∈ S, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (U ^ 2 + t ^ 2))
      = ∫ t in a..d, F t := rfl
    _ ≤ ∫ t in (-Y)..Y, F t := hmono
    _ ≤ (2 + |K|) * (∑ m ∈ S, ‖b m‖ ^ 2) / U ^ 2 := hmain
    _ ≤ max (2 + |K|) 1 * (∑ m ∈ S, ‖b m‖ ^ 2) / U ^ 2 := by
          apply div_le_div_of_nonneg_right _ (pow_pos hU 2).le
          exact mul_le_mul_of_nonneg_right hCm hsum_nonneg


/-- Splitting a sum with coefficient b = b1 + b2 into two weighted Dirichlet polynomials:
on any t range away from zero, the weighted square integral is at most twice each part. -/
private theorem upD52_split_sum_sq_le (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0)
    (χ : ℕ → ℂ) (b b1 b2 : ℕ → ℝ) (hb : ∀ m ∈ S, b m = b1 m + b2 m)
    (T a d : ℝ) (had : a ≤ d) (h0 : ∀ t ∈ Set.uIcc a d, t ≠ 0) :
    (∫ t in a..d, ‖∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤
      2 * (∫ t in a..d, ‖∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      2 * (∫ t in a..d, ‖∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) := by
  have Ib := upD52_intble S hS χ b T a d h0
  have I1 := upD52_intble S hS χ b1 T a d h0
  have I2 := upD52_intble S hS χ b2 T a d h0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (I1.const_mul 2) (I2.const_mul 2)]
  refine intervalIntegral.integral_mono_on had Ib ((I1.const_mul 2).add (I2.const_mul 2))
    (fun t ht => ?_)
  have hsum : (∑ m ∈ S, (b m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hb m hm]
    push_cast
    ring
  rw [hsum]
  set u := ∑ m ∈ S, (b1 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  set v := ∑ m ∈ S, (b2 m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hsq : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]
    linarith
  have htne : t ≠ 0 := by
    have ht' : t ∈ Set.uIcc a d := by rwa [Set.uIcc_of_le had]
    exact h0 t ht'
  have hd : 0 < T ^ 2 + t ^ 2 := by
    have : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    nlinarith [sq_nonneg T]
  calc ‖u + v‖ ^ 2 / (T ^ 2 + t ^ 2)
      ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) / (T ^ 2 + t ^ 2) :=
        div_le_div_of_nonneg_right hsq hd.le
    _ = 2 * (‖u‖ ^ 2 / (T ^ 2 + t ^ 2)) + 2 * (‖v‖ ^ 2 / (T ^ 2 + t ^ 2)) := by ring

/-- LEAF: the first part of the coefficient split of Lemma 30, the truncated divisor sum contribution G1, on the positive t range, bounded by the window kernel -/
theorem upD52_split_block_G1_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  sorry

/-- CONDITIONAL on Theorem 4, Lemma 9 and upD52_split_block_G1_pos.
The negative principal Mellin tail equals the positive tail by reflection.
P0069 pages 43 and 44. -/
theorem upD52_split_block_G1_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_split_block_G1_pos h4 h9 hε hε8 a ha A hA
  refine ⟨C, fun x hx N hxN hN q hq1 hqQ => ?_⟩
  rw [upD52_principal_integral_reflect]
  exact hC x hx N hxN hN q hq1 hqQ

set_option maxHeartbeats 1600000

/-- LEAF: the second part of the coefficient split of Lemma 30, the residual contribution G2, on the positive t range, bounded by the window kernel -/
theorem upD52_split_block_G2_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  classical
  intro A hA
  obtain ⟨C0, hC0⟩ := ha
  obtain ⟨Cmv, hCmv_nonneg, hCmv⟩ := weighted_mv_bound_z8r3k
  let K : ℝ := max C0 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKnonneg : 0 ≤ K := by linarith
  have haK : ∀ x n, |a x n| ≤ K * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    intro x n
    refine (hC0 x n).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  let bplus : ℝ := max B 0
  have hbplus : 0 ≤ bplus := le_max_right _ _
  let ccoef : ℝ := bplus + 2
  have hccoef : 0 ≤ ccoef := by dsimp [ccoef]; linarith
  let k : ℕ := ⌈4 * ccoef⌉₊
  have hk4 : 4 * ccoef ≤ (k : ℝ) := Nat.le_ceil (4 * ccoef)
  let Kd : ℝ := ((2 ^ k : ℕ) : ℝ)
  let Cd : ℝ := 1
  have hKd : 0 ≤ Kd := by dsimp [Kd]; positivity
  have hCd : 0 < Cd := by dsimp [Cd]; norm_num
  let P0 : ℝ := Kd + Real.exp 2 + 3
  have hP0nn : 0 ≤ P0 := by
    dsimp [P0]
    have h := (Real.exp_pos 2).le
    linarith
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨L00, hL00_ge1, hL00_decay⟩ :=
    exp_decay_ge_power_z8r3k (P := P0) (A' := A) (c := ε / 4)
      (by linarith) hA hε4
  let L0 : ℝ := max L00 4
  have hL0_ge1 : 1 ≤ L0 := by dsimp [L0]; exact le_trans (by norm_num) (le_max_right _ _)
  have hL0_ge4 : 4 ≤ L0 := by dsimp [L0]; exact le_max_right _ _
  have hL0_decay : ∀ L : ℝ, L0 ≤ L →
      (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) ≤ L ^ (-A) := by
    intro L hL
    exact hL00_decay L (le_trans (le_max_left _ _) hL)
  have h3pow_pos : 0 < (3 : ℝ) ^ (2 * Kd) := Real.rpow_pos_of_pos (by norm_num) _
  let Csb : ℝ := K ^ 2 * Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd))
  have hCsb_nonneg : 0 ≤ Csb := by
    dsimp [Csb]
    have hKsq : 0 ≤ K ^ 2 := sq_nonneg K
    have hrad : 0 ≤ 12 * Cd * (3 : ℝ) ^ (2 * Kd) := by positivity
    exact mul_nonneg hKsq (Real.sqrt_nonneg _)
  let Cfin : ℝ := Csb * Cmv
  have hCfin_nonneg : 0 ≤ Cfin := by
    dsimp [Cfin]
    exact mul_nonneg hCsb_nonneg hCmv_nonneg
  refine ⟨max Cfin (Real.exp L0), fun x hx N hN hNcut q hq1 hqQ => ?_⟩
  have hx_exp : Real.exp L0 ≤ x := le_trans (le_max_right _ _) hx
  have hCfin_le : Cfin ≤ max Cfin (Real.exp L0) := le_max_left _ _
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L0) hx_exp
  have hL_ge_L0 : L0 ≤ Real.log x := by
    have hlog := Real.log_le_log (Real.exp_pos L0) hx_exp
    simpa [Real.log_exp] using hlog
  have hL_ge4 : 4 ≤ Real.log x := le_trans hL0_ge4 hL_ge_L0
  have hL_ge1 : 1 ≤ Real.log x := le_trans hL0_ge1 hL_ge_L0
  have hLpos : 0 < Real.log x := by linarith
  have hx_gt1 : 1 < x := by
    have h1 : Real.exp 1 ≤ Real.exp L0 := Real.exp_le_exp.mpr hL0_ge1
    have h2 : Real.exp 1 ≤ x := le_trans h1 hx_exp
    have h3 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  let L : ℝ := Real.log x
  have hLge1 : 1 ≤ L := hL_ge1
  have hLpos' : 0 < L := hLpos
  let Y : ℝ := x ^ (11 / 20 + ε)
  let y : ℝ := x ^ (ε / 2)
  let z : ℝ := Real.exp (L ^ (9 / 10 : ℝ))
  let Q : ℕ := sieveQ ε x
  let Pz := Thm2.primorialBelow z
  let D : Finset ℕ := Pz.divisors.filter (fun d : ℕ => y < (d : ℝ) ∧ (d : ℝ) ≤ y * z)
  let U : ℝ := Y / ((q : ℝ) * (Q : ℝ))
  have hY_gt1 : 1 < Y := Real.one_lt_rpow hx_gt1 (by linarith : (0 : ℝ) < 11 / 20 + ε)
  have hY1 : 1 ≤ Y := hY_gt1.le
  have hYpos : 0 < Y := by linarith
  have hy_gt1 : 1 < y := Real.one_lt_rpow hx_gt1 (by linarith : (0 : ℝ) < ε / 2)
  have hypos : 0 < y := by linarith
  have hz_gt1 : 1 < z := by
    dsimp [z]
    exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hLpos' _)
  have hQ1 : 1 ≤ Q := le_trans hq1 hqQ
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hQposR : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ1R : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hUpos : 0 < U := by
    dsimp [U]
    exact div_pos hYpos (mul_pos hqposR hQposR)
  have hT0Y : Real.exp (L ^ (1 / 3 : ℝ)) ≤ Y := by
    have h13 : L ^ (1 / 3 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
    have hhalf : L ^ (1 / 2 : ℝ) ≤ L / 2 := by
      rw [← Real.sqrt_eq_rpow]
      set s := Real.sqrt L
      have hs0 : 0 ≤ s := Real.sqrt_nonneg L
      have hsq : s ^ 2 = L := Real.sq_sqrt hLpos'.le
      have hs2 : 2 ≤ s := by
        rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) hLpos'.le]
        norm_num
        exact hL_ge4
      have h2s : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right hs2 hs0
      nlinarith [h2s, hsq]
    have hbeta : L / 2 ≤ (11 / 20 + ε) * L := by
      have : (1 / 2 : ℝ) ≤ 11 / 20 + ε := by linarith
      nlinarith [hLpos'.le]
    calc Real.exp (L ^ (1 / 3 : ℝ)) ≤ Real.exp ((11 / 20 + ε) * L) :=
          Real.exp_le_exp.mpr (h13.trans (hhalf.trans hbeta))
      _ = Y := by
          dsimp [Y]
          rw [Real.rpow_def_of_pos hx_pos]
          congr 1
          ring
  let J : Finset ℕ := rightInterval ε x
  let sel : ℕ → Finset ℕ := fun m => m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N)
  let w : ℕ → ℝ := fun m => ∑ n ∈ sel m,
    a x n * (upperRough (m / n) z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)))
  let b : ℕ → ℂ := fun m => (w m : ℂ) * ((1 : DirichletCharacter ℂ q) (m : ZMod q))
  have hJb : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    intro m hm
    have h := rightInterval_mem_bounds_z8r3k hYpos hm
    exact ⟨h.2.1, h.2.2⟩
  have hSpos : ∀ m ∈ J, 1 ≤ m := by
    intro m hm
    have h := (hJb m hm).1
    have hmR : (0 : ℝ) < (m : ℝ) := lt_trans hYpos h
    exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
  have hSY : ∀ m ∈ J, Y < (m : ℝ) := fun m hm => (hJb m hm).1
  have hqU : (q : ℝ) * U ≤ Y := by
    dsimp [U]
    have hqR : (q : ℝ) ≠ 0 := hqposR.ne'
    have hQR : (Q : ℝ) ≠ 0 := hQposR.ne'
    have hrew : (q : ℝ) * (Y / ((q : ℝ) * (Q : ℝ))) = Y / (Q : ℝ) := by
      field_simp [hqR, hQR]
    rw [hrew]
    exact div_le_self hYpos.le hQ1R
  -- bound the coefficient l2 norm
  have hbm_bound : ∀ m ∈ J, |w m| ≤ K * ((m.divisors.card : ℕ) : ℝ) ^ ccoef := by
    intro m hm
    have hmposR : (0 : ℝ) < (m : ℝ) := lt_trans hYpos (hJb m hm).1
    have hmposNat : 0 < m := by exact_mod_cast hmposR
    have hSsub : sel m ⊆ m.divisors := by
      intro n hn
      exact (Finset.mem_filter.mp hn).1
    have hΔ : ∀ n ∈ sel m,
        |upperRough (m / n) z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ))|
          ≤ ((m / n).divisors.card : ℝ) := by
      intro n hn
      have hndiv : n ∈ m.divisors := hSsub hn
      have hndvd : n ∣ m := (Nat.mem_divisors.mp hndiv).1
      have hnpos : 0 < n := Nat.pos_of_mem_divisors hndiv
      have hle_nm : n ≤ m := Nat.le_of_dvd hmposNat hndvd
      have hmn_ge1 : 1 ≤ m / n := by
        have := Nat.div_pos hle_nm hnpos
        omega
      exact delta_abs_le_tau_z8r3k (m / n) hmn_ge1 z y
    have hb := coeff_bound_z8r3k (a := a) (B := B) (K := K) (x := x) (z := z) (y := y)
      hmposNat hSsub hKnonneg (haK x) hΔ
    simpa [ccoef, bplus] using hb
  let W : Finset ℕ := J.filter (fun m => ∃ d ∈ D, d ∣ m)
  have hWsub : W ⊆ J := Finset.filter_subset _ _
  have hzeroW : ∀ m ∈ J, m ∉ W → w m = 0 := by
    intro m hmJ hmnotW
    dsimp [w]
    apply Finset.sum_eq_zero
    intro n hn
    have hSsub : sel m ⊆ m.divisors := by
      intro k hk; exact (Finset.mem_filter.mp hk).1
    have hndiv : n ∈ m.divisors := hSsub hn
    have hndvd : n ∣ m := (Nat.mem_divisors.mp hndiv).1
    have hnpos : 0 < n := Nat.pos_of_mem_divisors hndiv
    have hmposNat : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_trans hYpos (hJb m hmJ).1
      exact_mod_cast this
    have hle_nm : n ≤ m := Nat.le_of_dvd hmposNat hndvd
    have hmn_ge1 : 1 ≤ m / n := by
      have := Nat.div_pos hle_nm hnpos
      omega
    have hΔ0 : upperRough (m / n) z - (∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ y), (ArithmeticFunction.moebius d : ℝ)) = 0 := by
      by_contra hne
      obtain ⟨d, hdmem, hdk⟩ := delta_support_z8r3k hmn_ge1 hy_gt1.le hne
      have hdD : d ∈ D := by simpa [D, Pz] using hdmem
      have hdvdm : d ∣ m := by
        have hq_dvd_m : m / n ∣ m := by
          refine ⟨n, ?_⟩
          rw [mul_comm, Nat.mul_div_cancel' hndvd]
        exact hdk.trans hq_dvd_m
      apply hmnotW
      exact Finset.mem_filter.mpr ⟨hmJ, d, hdD, hdvdm⟩
    rw [hΔ0, mul_zero]
  have hD1 : ∀ d ∈ D, 1 ≤ d := by
    intro d hd
    have hdmem := (Finset.mem_filter.mp hd).1
    have hdvd : d ∣ Pz := (Nat.mem_divisors.mp hdmem).1
    have hPzpos : 0 < Pz := primorialBelow_pos_z8r3k z
    exact Nat.pos_of_dvd_of_pos hdvd hPzpos
  -- divisor moment on J
  have hTauJ : (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) ≤
      Cd * (2 * Y) * (3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd := by
    let M := ⌊2 * Y⌋₊
    have hMge2 : 2 ≤ M := by
      have h2 : (2 : ℝ) ≤ 2 * Y := by linarith
      exact Nat.le_floor (by simpa [M] using h2)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hfloorle : (M : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hsubJM : J ⊆ Finset.Ioc 0 M := by
      intro m hm
      have hb := hJb m hm
      have hmpos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := lt_trans hYpos hb.1
        exact_mod_cast this
      have hmM : m ≤ M := Nat.le_floor (by simpa [M] using hb.2)
      exact Finset.mem_Ioc.mpr ⟨hmpos, hmM⟩
    have hsum1 : (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) ≤
        ∑ n ∈ Finset.Ioc 0 M, ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ) := by
      have hterm : ∀ n : ℕ, ((n.divisors.card : ℕ) : ℝ) ^ k =
          ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ) := by
        intro n; rw [Real.rpow_natCast]
      calc (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)
          = ∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ (k : ℝ) :=
            Finset.sum_congr rfl (fun m hm => hterm m)
        _ ≤ ∑ n ∈ Finset.Ioc 0 M, ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubJM (fun n hn _ => by positivity)
    have hsumM : (∑ n ∈ Finset.Ioc 0 M, ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ)) ≤
        Cd * (M : ℝ) * (1 + Real.log (M : ℝ)) ^ Kd := by
      have hEq : Finset.Ioc 0 M = Finset.Icc 1 M := by
        ext n; simp [Nat.succ_le_iff]
      rw [hEq]
      have hterm : ∀ n ∈ Finset.Icc 1 M,
          ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ) ≤
            (M : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) := by
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        rw [Real.rpow_natCast]
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
        have hτnonneg : 0 ≤ ((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ) := by positivity
        have hcastM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
        calc ((n.divisors.card : ℕ) : ℝ) ^ k
            = (n : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) := by
              field_simp [hnpos.ne']
          _ ≤ (M : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcastM hτnonneg
      calc (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ))
          ≤ ∑ n ∈ Finset.Icc 1 M,
              (M : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = (M : ℝ) * (∑ i ∈ Finset.Icc 1 M, ((i.divisors.card : ℕ) : ℝ) ^ k / (i : ℝ)) := by
              rw [Finset.mul_sum]
        _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left (harmonicDivisorMoment_sum_z8r3k k M)
                (Nat.cast_nonneg M)
        _ = Cd * (M : ℝ) * (1 + Real.log (M : ℝ)) ^ Kd := by
              dsimp [Cd, Kd]
              rw [Real.rpow_natCast]
              ring
    have hlogM : Real.log (M : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hMpos hfloorle
    have hlogMnn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMge1
    have hlogYnn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have h1log : 1 + Real.log (M : ℝ) ≤ 3 * (1 + Real.log (2 * Y)) := by linarith
    have hbase_nn : 0 ≤ 1 + Real.log (M : ℝ) := by linarith
    have hpowle : (1 + Real.log (M : ℝ)) ^ Kd ≤
        (3 * (1 + Real.log (2 * Y))) ^ Kd :=
      Real.rpow_le_rpow hbase_nn h1log hKd
    have hmulr : (3 * (1 + Real.log (2 * Y))) ^ Kd =
        (3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
    have hMbound : (M : ℝ) * (1 + Real.log (M : ℝ)) ^ Kd ≤
        (2 * Y) * ((3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd) := by
      have hpow2 : (1 + Real.log (M : ℝ)) ^ Kd ≤
          (3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd := hpowle.trans hmulr.le
      exact mul_le_mul hfloorle hpow2 (by positivity) (by positivity)
    calc (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)
        ≤ ∑ n ∈ Finset.Ioc 0 M, ((n.divisors.card : ℕ) : ℝ) ^ (k : ℝ) := hsum1
      _ ≤ Cd * (M : ℝ) * (1 + Real.log (M : ℝ)) ^ Kd := hsumM
      _ = Cd * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ Kd) := by ring
      _ ≤ Cd * ((2 * Y) * ((3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd)) :=
          mul_le_mul_of_nonneg_left hMbound hCd.le
      _ = Cd * (2 * Y) * (3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd := by ring
  have hbeta_le1 : 11 / 20 + ε ≤ 1 := by nlinarith [hε, hε8]
  have hlogY_eq : Real.log Y = (11 / 20 + ε) * L := by
    dsimp [Y, L]
    rw [Real.log_rpow hx_pos]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2Y_le : 1 + Real.log (2 * Y) ≤ 3 * (1 + L) := by
    have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y := by
      rw [Real.log_mul (by norm_num) hYpos.ne']
    rw [hlog2Y, hlogY_eq]
    have hβL : (11 / 20 + ε) * L ≤ L := mul_le_of_le_one_left hLpos'.le hbeta_le1
    nlinarith [hlog2_le1, hβL, hLge1]
  have hsumD_le : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤
      Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) * (1 + L) ^ (Real.exp 2 + 1) := by
    have h := sum_inv_D_le_z8r3k hy_gt1 hz_gt1
    have hlogz : Real.log z = L ^ (9 / 10 : ℝ) := by
      dsimp [z]; exact Real.log_exp _
    have hyr := y_rpow_neg_inv_log_z_z8r3k (x := x) (ε := ε) hx_gt1
    rw [hlogz] at h
    have hydef : x ^ (ε / 2 : ℝ) = y := rfl
    have h' : (∑ d ∈ Pz.divisors.filter (fun d : ℕ => y < (d : ℝ) ∧ (d : ℝ) ≤ y * z),
        (1 : ℝ) / (d : ℝ)) ≤
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
          (1 + L ^ (9 / 10 : ℝ)) ^ (Real.exp 2 + 1) := by
      rw [hlogz] at hyr
      have hyr' : y ^ (-(1 / (Real.log x ^ (9 / 10 : ℝ)))) =
          Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
        dsimp [y]; exact hyr
      rw [hyr'] at h
      simpa [Pz, D, L] using h
    have hL9leL : L ^ (9 / 10 : ℝ) ≤ L :=
      Real.rpow_le_self_of_one_le hLge1 (by norm_num)
    have hbase_le : 1 + L ^ (9 / 10 : ℝ) ≤ 1 + L := by linarith
    have hpowele : (1 + L ^ (9 / 10 : ℝ)) ^ (Real.exp 2 + 1) ≤
        (1 + L) ^ (Real.exp 2 + 1) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    exact h'.trans (mul_le_mul_of_nonneg_left hpowele (Real.exp_pos _).le)
  have hWle : ((W.card : ℕ) : ℝ) ≤
      6 * Y * (1 + L) ^ (Real.exp 2 + 2) *
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
    have hcardW := support_card_le_z8r3k hY1 hJb hD1
    have hprod : ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y)))
        ≤ (Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) * (1 + L) ^ (Real.exp 2 + 1)) *
          (3 * (1 + L)) := by
      have hlog2Ynn : 0 ≤ 1 + Real.log (2 * Y) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
        linarith
      have hrhsnn : 0 ≤ Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
          (1 + L) ^ (Real.exp 2 + 1) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
      exact mul_le_mul hsumD_le hlog2Y_le hlog2Ynn hrhsnn
    calc ((W.card : ℕ) : ℝ)
        ≤ 2 * Y * ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y))) := hcardW
      _ ≤ 2 * Y * ((Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
            (1 + L) ^ (Real.exp 2 + 1)) * (3 * (1 + L))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 6 * Y * (1 + L) ^ (Real.exp 2 + 2) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
          have h1Lpos : (0 : ℝ) < 1 + L := add_pos_of_pos_of_nonneg zero_lt_one hLpos'.le
          have hpow : (1 + L) ^ (Real.exp 2 + 1) * (1 + L) =
              (1 + L) ^ (Real.exp 2 + 2) := by
            calc (1 + L) ^ (Real.exp 2 + 1) * (1 + L)
                = (1 + L) ^ (Real.exp 2 + 1) * (1 + L) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (1 + L) ^ ((Real.exp 2 + 1) + 1) :=
                  (Real.rpow_add h1Lpos (Real.exp 2 + 1) (1 : ℝ)).symm
              _ = (1 + L) ^ (Real.exp 2 + 2) := by congr 1; ring
          calc 2 * Y * (Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
                (1 + L) ^ (Real.exp 2 + 1) * (3 * (1 + L)))
              = 6 * Y * ((1 + L) ^ (Real.exp 2 + 1) * (1 + L)) *
                  Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by ring
            _ = 6 * Y * (1 + L) ^ (Real.exp 2 + 2) *
                  Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by rw [hpow]
  have hS_chi : (∑ m ∈ J, ‖b m‖ ^ 2) ≤ ∑ m ∈ W, (w m) ^ 2 := by
    have h1 : (∑ m ∈ J, ‖b m‖ ^ 2) ≤ ∑ m ∈ J, (w m) ^ 2 := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      dsimp [b]
      rw [norm_mul, mul_pow]
      have hw : ‖(w m : ℂ)‖ ^ 2 = (w m) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hw]
      have hχ : ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ^ 2 ≤ 1 := by
        have h := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (m : ZMod q)
        have h0 : 0 ≤ ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ := norm_nonneg _
        nlinarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hχ (sq_nonneg (w m))
    have hzero_sq : (∑ m ∈ J, (w m) ^ 2) = ∑ m ∈ W, (w m) ^ 2 := by
      refine (Finset.sum_subset hWsub (fun m hmJ hmnot => ?_)).symm
      simp [hzeroW m hmJ hmnot]
    exact h1.trans (le_of_eq hzero_sq)
  have hsumW_w : (∑ m ∈ W, (w m) ^ 2) ≤ K ^ 2 *
      ∑ m ∈ W, ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by
    have hterm : ∀ m ∈ W,
        (w m) ^ 2 ≤ K ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by
      intro m hm
      have hmJ : m ∈ J := hWsub hm
      have hb := hbm_bound m hmJ
      have hmpos : 0 < (m : ℝ) := lt_trans hYpos (hJb m hmJ).1
      have hmposNat : 0 < m := by exact_mod_cast hmpos
      have hτ1 : (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
        have hpos : 0 < m.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmposNat.ne'⟩
        exact_mod_cast hpos
      have hτpos : 0 < ((m.divisors.card : ℕ) : ℝ) := by linarith
      have hτc_nonneg : 0 ≤ ((m.divisors.card : ℕ) : ℝ) ^ ccoef :=
        Real.rpow_nonneg hτpos.le _
      have hpoweq : (((m.divisors.card : ℕ) : ℝ) ^ ccoef) ^ 2 =
          ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by
        calc (((m.divisors.card : ℕ) : ℝ) ^ ccoef) ^ 2
            = ((m.divisors.card : ℕ) : ℝ) ^ ccoef * ((m.divisors.card : ℕ) : ℝ) ^ ccoef := by ring
          _ = ((m.divisors.card : ℕ) : ℝ) ^ (ccoef + ccoef) := (Real.rpow_add hτpos ccoef ccoef).symm
          _ = ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by congr 1; ring
      calc (w m) ^ 2 = |w m| ^ 2 := by
            rw [sq_abs]
        _ ≤ (K * ((m.divisors.card : ℕ) : ℝ) ^ ccoef) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = K ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by
            rw [mul_pow, hpoweq]
    calc (∑ m ∈ W, (w m) ^ 2)
        ≤ ∑ m ∈ W, K ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) :=
          Finset.sum_le_sum hterm
      _ = K ^ 2 * ∑ m ∈ W, ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by
          rw [Finset.mul_sum]
  have hcauchy : (∑ m ∈ W, ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef)) ≤
      Real.sqrt (((W.card : ℕ) : ℝ) *
        (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)) := by
    let f : ℕ → ℝ := fun m => ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W f (fun _ : ℕ => (1 : ℝ))
    have hleft : (∑ m ∈ W, f m * (1 : ℝ)) = ∑ m ∈ W, f m := by simp
    have hright1 : (∑ m ∈ W, (1 : ℝ) ^ 2) = ((W.card : ℕ) : ℝ) := by simp
    have hf2bound : (∑ m ∈ W, (f m) ^ 2) ≤
        ∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k := by
      have hf2 : ∀ m ∈ W, (f m) ^ 2 ≤ ((m.divisors.card : ℕ) : ℝ) ^ k := by
        intro m hm
        have hmJ : m ∈ J := hWsub hm
        have hmpos : 0 < (m : ℝ) := lt_trans hYpos (hJb m hmJ).1
        have hmposNat : 0 < m := by exact_mod_cast hmpos
        have hτ1 : (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
          have hpos : 0 < m.divisors.card :=
            Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmposNat.ne'⟩
          exact_mod_cast hpos
        have hτpos : 0 < ((m.divisors.card : ℕ) : ℝ) := by linarith
        have hfeq : (f m) ^ 2 = ((m.divisors.card : ℕ) : ℝ) ^ (4 * ccoef) := by
          dsimp [f]
          calc (((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef)) ^ 2
              = ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) * ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := by ring
            _ = ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef + 2 * ccoef) := (Real.rpow_add hτpos (2 * ccoef) (2 * ccoef)).symm
            _ = ((m.divisors.card : ℕ) : ℝ) ^ (4 * ccoef) := by congr 1; ring
        rw [hfeq]
        calc ((m.divisors.card : ℕ) : ℝ) ^ (4 * ccoef)
            ≤ ((m.divisors.card : ℕ) : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1 hk4
          _ = ((m.divisors.card : ℕ) : ℝ) ^ k := Real.rpow_natCast _ k
      calc (∑ m ∈ W, (f m) ^ 2)
          ≤ ∑ m ∈ W, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_le_sum hf2
        _ ≤ ∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hWsub (fun m hmJ _ => by positivity)
    have hsquare : (∑ m ∈ W, f m) ^ 2 ≤
        ((W.card : ℕ) : ℝ) * (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) := by
      calc (∑ m ∈ W, f m) ^ 2
          ≤ (∑ m ∈ W, (f m) ^ 2) * ((W.card : ℕ) : ℝ) := by
            rw [← hleft, ← hright1]; exact hcs
        _ ≤ (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) * ((W.card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hf2bound (Nat.cast_nonneg _)
        _ = ((W.card : ℕ) : ℝ) * (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) := by ring
    exact Real.le_sqrt_of_sq_le hsquare
  have hTauJ2 : (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) ≤
      Cd * (2 * Y) * (3 ^ Kd) * ((3 ^ Kd) * (1 + L) ^ Kd) := by
    refine hTauJ.trans ?_
    have hbase1 : 0 ≤ 1 + Real.log (2 * Y) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
      linarith
    have hpow1 : (1 + Real.log (2 * Y)) ^ Kd ≤ (3 * (1 + L)) ^ Kd :=
      Real.rpow_le_rpow hbase1 hlog2Y_le hKd
    have hmul : (3 * (1 + L)) ^ Kd = (3 ^ Kd) * (1 + L) ^ Kd := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hcoeffnn : 0 ≤ Cd * (2 * Y) * (3 ^ Kd) := by
      have h3p : 0 < (3 : ℝ) ^ Kd := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    calc Cd * (2 * Y) * (3 ^ Kd) * (1 + Real.log (2 * Y)) ^ Kd
        = (Cd * (2 * Y) * (3 ^ Kd)) * (1 + Real.log (2 * Y)) ^ Kd := by ring
      _ ≤ (Cd * (2 * Y) * (3 ^ Kd)) * ((3 ^ Kd) * (1 + L) ^ Kd) :=
          mul_le_mul_of_nonneg_left (hpow1.trans hmul.le) hcoeffnn
      _ = Cd * (2 * Y) * (3 ^ Kd) * ((3 ^ Kd) * (1 + L) ^ Kd) := by ring
  have hWtau : ((W.card : ℕ) : ℝ) *
      (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k) ≤
      12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 * (1 + L) ^ (Real.exp 2 + 2 + Kd) *
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
    have hsumJ_nonneg : 0 ≤ ∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_nonneg (fun m _ => by positivity)
    have hWle_nonneg : 0 ≤ 6 * Y * (1 + L) ^ (Real.exp 2 + 2) * Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hYpos.le) (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
    have h1 := mul_le_mul hWle hTauJ2 hsumJ_nonneg hWle_nonneg
    have hprod_eq : 6 * Y * (1 + L) ^ (Real.exp 2 + 2) *
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
        (Cd * (2 * Y) * (3 ^ Kd) * ((3 ^ Kd) * (1 + L) ^ Kd)) =
        12 * Cd * ((3 ^ Kd) * (3 ^ Kd)) * Y ^ 2 *
          ((1 + L) ^ (Real.exp 2 + 2) * (1 + L) ^ Kd) *
          Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by ring
    have h3comb : ((3 : ℝ) ^ Kd) * ((3 : ℝ) ^ Kd) = (3 : ℝ) ^ (2 * Kd) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3) Kd Kd]
      congr 1
      ring
    have hpowcomb : (1 + L) ^ (Real.exp 2 + 2) * (1 + L) ^ Kd =
        (1 + L) ^ (Real.exp 2 + 2 + Kd) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + L)]
    calc ((W.card : ℕ) : ℝ) * (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)
        ≤ 6 * Y * (1 + L) ^ (Real.exp 2 + 2) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) *
            (Cd * (2 * Y) * (3 ^ Kd) * ((3 ^ Kd) * (1 + L) ^ Kd)) := h1
      _ = 12 * Cd * ((3 ^ Kd) * (3 ^ Kd)) * Y ^ 2 *
            ((1 + L) ^ (Real.exp 2 + 2) * (1 + L) ^ Kd) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := hprod_eq
      _ = 12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 *
            (1 + L) ^ (Real.exp 2 + 2 + Kd) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
          rw [h3comb, hpowcomb]
  have hP0_ge : Real.exp 2 + 2 + Kd ≤ 2 * P0 := by
    dsimp [P0]
    linarith
  have hLbase1 : 1 ≤ 1 + L := by linarith
  have hD_nonneg : 0 ≤ Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
      (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := by
    have hs : 0 ≤ Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) := Real.sqrt_nonneg _
    have hp : 0 ≤ (1 + L) ^ P0 := Real.rpow_nonneg (by linarith) _
    have he : 0 ≤ Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hs hYpos.le) hp) he
  have hD_sq : (Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
      (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2 =
      12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 * (1 + L) ^ (2 * P0) *
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
    have hs : 0 ≤ 12 * Cd * (3 : ℝ) ^ (2 * Kd) := by
      have h3p : 0 < (3 : ℝ) ^ (2 * Kd) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hp : (0 : ℝ) ≤ (1 + L) ^ P0 := Real.rpow_nonneg (by linarith) P0
    have he : (0 : ℝ) ≤ Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := (Real.exp_pos _).le
    calc (Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
          (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2
        = (Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd))) ^ 2 * Y ^ 2 *
            ((1 + L) ^ P0) ^ 2 *
            (Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2 := by ring
      _ = (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y ^ 2 *
            ((1 + L) ^ P0) ^ 2 *
            (Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt hs]
      _ = (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y ^ 2 *
            (1 + L) ^ (2 * P0) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
          have hpow2 : ((1 + L) ^ P0) ^ 2 = (1 + L) ^ (2 * P0) := by
            calc ((1 + L) ^ P0) ^ 2 = (1 + L) ^ P0 * (1 + L) ^ P0 := by ring
              _ = (1 + L) ^ (P0 + P0) := (Real.rpow_add (by linarith : (0 : ℝ) < 1 + L) P0 P0).symm
              _ = (1 + L) ^ (2 * P0) := by congr 1; ring
          have hexp2 : (Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2 =
              Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [hpow2, hexp2]
  have hWtau_D2 : ((W.card : ℕ) : ℝ) * (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)
      ≤ (Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
          (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2 := by
    refine hWtau.trans ?_
    rw [hD_sq]
    have hbase1L : 0 ≤ 12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 *
        Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by
      have h3p : 0 < (3 : ℝ) ^ (2 * Kd) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hpowle : (1 + L) ^ (Real.exp 2 + 2 + Kd) ≤ (1 + L) ^ (2 * P0) :=
      Real.rpow_le_rpow_of_exponent_le hLbase1 hP0_ge
    have h := mul_le_mul_of_nonneg_left hpowle hbase1L
    calc 12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 *
          (1 + L) ^ (Real.exp 2 + 2 + Kd) *
          Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ))
        = (12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ))) *
            (1 + L) ^ (Real.exp 2 + 2 + Kd) := by ring
      _ ≤ (12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ))) *
            (1 + L) ^ (2 * P0) := h
      _ = 12 * Cd * (3 : ℝ) ^ (2 * Kd) * Y ^ 2 * (1 + L) ^ (2 * P0) *
            Real.exp (-(ε / 2) * L ^ (1 / 10 : ℝ)) := by ring
  have hS_le : (∑ m ∈ J, ‖b m‖ ^ 2) ≤
      Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := by
    have hstep : ∑ m ∈ J, ‖b m‖ ^ 2 ≤
        K ^ 2 * Real.sqrt (((W.card : ℕ) : ℝ) *
          (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)) := by
      calc ∑ m ∈ J, ‖b m‖ ^ 2
          ≤ ∑ m ∈ W, (w m) ^ 2 := hS_chi
        _ ≤ K ^ 2 * ∑ m ∈ W, ((m.divisors.card : ℕ) : ℝ) ^ (2 * ccoef) := hsumW_w
        _ ≤ K ^ 2 * Real.sqrt (((W.card : ℕ) : ℝ) *
              (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left hcauchy (sq_nonneg K)
    have hsqrt_le := Real.sqrt_le_sqrt hWtau_D2
    have hsqrt_sq : Real.sqrt
        ((Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
          (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2) =
        Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
          (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) :=
      Real.sqrt_sq hD_nonneg
    calc ∑ m ∈ J, ‖b m‖ ^ 2
        ≤ K ^ 2 * Real.sqrt (((W.card : ℕ) : ℝ) *
            (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k)) := hstep
      _ ≤ K ^ 2 * (Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
            (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
          calc Real.sqrt (((W.card : ℕ) : ℝ) *
                (∑ m ∈ J, ((m.divisors.card : ℕ) : ℝ) ^ k))
              ≤ Real.sqrt ((Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
                  (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) ^ 2) :=
                hsqrt_le
            _ = Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd)) * Y *
                  (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := hsqrt_sq
      _ = Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) := by
          dsimp [Csb]
          ring
  have hweighted := hCmv (Y := Y) (U := U) (a := Real.exp (Real.log x ^ (1 / 3 : ℝ))) (d := Y)
    J b hYpos.le hUpos hT0Y
      (by have := Real.exp_pos (Real.log x ^ (1 / 3 : ℝ)); linarith) le_rfl hSpos hSY
  have hlogden : ∀ t : ℝ, ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) =
      U ^ 2 + t ^ 2 := by
    intro t
    dsimp [U, Y, Q]
  have hleaf_eq : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            ((((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
              (∑ d ∈ Pz.divisors.filter
                (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
      ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..Y,
        ‖∑ m ∈ J, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (U ^ 2 + t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hinner : ∀ m : ℕ,
        ((((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
          (∑ d ∈ Pz.divisors.filter
            (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
            (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) =
        (w m : ℂ) := by
      intro m
      dsimp [w, Pz, y]
    have hsum : (∑ m ∈ rightInterval ε x,
        ((((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
          (∑ d ∈ Pz.divisors.filter
            (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
            (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∑ m ∈ J, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      change (∑ m ∈ J, _) = _
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hinner m]
    dsimp only
  have hweighted_le : (∫ t in (Real.exp (L ^ (1 / 3 : ℝ)))..Y,
        ‖∑ m ∈ J, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (U ^ 2 + t ^ 2)) ≤
      Cmv * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 := by
    have h := hCmv (Y := Y) (U := U) (a := Real.exp (L ^ (1 / 3 : ℝ))) (d := Y)
      J b hYpos.le hUpos hT0Y
        (by have := Real.exp_pos (L ^ (1 / 3 : ℝ)); linarith) le_rfl hSpos hSY
    exact h
  have hdecay := hL0_decay L hL_ge_L0
  have hsum_nonneg : 0 ≤ ∑ m ∈ J, ‖b m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hstep1 : Cmv * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 ≤
      Cmv * (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by
    apply div_le_div_of_nonneg_right _ (pow_pos hUpos 2).le
    exact mul_le_mul_of_nonneg_left hS_le hCmv_nonneg
  have hstep2 : Cmv * (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 =
      Cfin * Y * ((1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by
    dsimp [Cfin]
    ring
  have hstep3 : Cfin * Y * ((1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 ≤
      Cfin * Y * L ^ (-A) / U ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdecay (mul_nonneg hCfin_nonneg hYpos.le)
    exact div_le_div_of_nonneg_right h (pow_pos hUpos 2).le
  have hstep4 : Cfin * Y * L ^ (-A) / U ^ 2 ≤
      max Cfin (Real.exp L0) * (Y / U ^ 2) * L ^ (-A) := by
    have hLneg : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos'.le _
    calc Cfin * Y * L ^ (-A) / U ^ 2 = Cfin * (Y / U ^ 2) * L ^ (-A) := by
          field_simp [hUpos.ne']
      _ ≤ max Cfin (Real.exp L0) * (Y / U ^ 2) * L ^ (-A) := by
          apply mul_le_mul_of_nonneg_right _ hLneg
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            ((((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
              (∑ d ∈ Pz.divisors.filter
                (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
      = ∫ t in (Real.exp (L ^ (1 / 3 : ℝ)))..Y,
          ‖∑ m ∈ J, b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            (U ^ 2 + t ^ 2) := by
          simpa only [L] using hleaf_eq
    _ ≤ Cmv * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 := hweighted_le
    _ ≤ Cmv * (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := hstep1
    _ = Cfin * Y * ((1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := hstep2
    _ ≤ Cfin * Y * L ^ (-A) / U ^ 2 := hstep3
    _ ≤ max Cfin (Real.exp L0) * (Y / U ^ 2) * L ^ (-A) := hstep4
    _ = max Cfin (Real.exp L0) * (x ^ (11 / 20 + ε) /
          (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
          dsimp [Y, U, Q, L]

/-- CONDITIONAL on Theorem 4, Lemma 9 and upD52_split_block_G2_pos.
The negative principal Mellin tail equals the positive tail by reflection.
P0069 pages 43 and 44. -/
theorem upD52_split_block_G2_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_split_block_G2_pos h4 h9 hε hε8 a ha A hA
  refine ⟨C, fun x hx N hxN hN q hq1 hqQ => ?_⟩
  rw [upD52_principal_integral_reflect]
  exact hC x hx N hxN hN q hq1 hqQ

theorem upD52_leaf_lemma30_block_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x N k, c x N k = ∑ n ∈ k.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N),
        a x n * upperRough (k / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)  := by
  intro A hA
  obtain ⟨C1n, h1n⟩ := upD52_split_block_G1_neg h4 h9 hε hε8 a ha A hA
  obtain ⟨C1p, h1p⟩ := upD52_split_block_G1_pos h4 h9 hε hε8 a ha A hA
  obtain ⟨C2n, h2n⟩ := upD52_split_block_G2_neg h4 h9 hε hε8 a ha A hA
  obtain ⟨C2p, h2p⟩ := upD52_split_block_G2_pos h4 h9 hε hε8 a ha A hA
  let Mterm : ℝ := 2 * (|C1n| + |C1p| + |C2n| + |C2p|)
  let B0 : ℝ := max C1n C1p
  let B1 : ℝ := max C2n C2p
  let A0 : ℝ := max B0 B1
  let X := max A0 Mterm
  let Cf : ℝ := max X 1
  refine ⟨Cf, fun x hx N hN hNb q hq1 hqQ => ?_⟩
  have hX_le : X ≤ Cf := le_max_left _ _
  have hCf1 : 1 ≤ Cf := le_max_right _ _
  have hxC1n : C1n ≤ x := by
    have h1 : C1n ≤ B0 := le_max_left _ _
    have h2 : B0 ≤ A0 := le_max_left _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC1p : C1p ≤ x := by
    have h1 : C1p ≤ B0 := le_max_right _ _
    have h2 : B0 ≤ A0 := le_max_left _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC2n : C2n ≤ x := by
    have h1 : C2n ≤ B1 := le_max_left _ _
    have h2 : B1 ≤ A0 := le_max_right _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hxC2p : C2p ≤ x := by
    have h1 : C2p ≤ B1 := le_max_right _ _
    have h2 : B1 ≤ A0 := le_max_right _ _
    have h3 : A0 ≤ X := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans h1 h2) h3) hX_le) hx
  have hx1 : 1 ≤ x := le_trans hCf1 hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hD_nonneg : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hL_nonneg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hS : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    unfold rightInterval at hm
    rw [Finset.mem_Ioc] at hm
    omega
  have hcd : ∀ m ∈ rightInterval ε x, c x N m = ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) + ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) := by
    intro m hm
    rw [hc x N m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    ring
  have hI1n := h1n x hxC1n N hN hNb q hq1 hqQ
  have hI1p := h1p x hxC1p N hN hNb q hq1 hqQ
  have hI2n := h2n x hxC2n N hN hNb q hq1 hqQ
  have hI2p := h2p x hxC2p N hN hNb q hq1 hqQ
  by_cases hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have had_neg : (-x ^ (11 / 20 + ε) : ℝ) ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
    have h0neg : ∀ t ∈ Set.uIcc (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))), t ≠ 0 := by
      intro t ht h0
      rw [Set.uIcc_of_le had_neg] at ht
      have hle : t ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := ht.2
      rw [h0] at hle
      have hT0pos : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
      linarith
    have h0pos : ∀ t ∈ Set.uIcc (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)), t ≠ 0 := by
      intro t ht h0
      rw [Set.uIcc_of_le hTY] at ht
      have hge : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t := ht.1
      rw [h0] at hge
      have hT0pos : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
      linarith
    have hneg_split := upD52_split_sum_sq_le (rightInterval ε x) hS
      (fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q)) (fun m => c x N m)
      (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ)) (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ))
      hcd (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (-(x ^ (11 / 20 + ε))) (-(Real.exp (Real.log x ^ (1 / 3 : ℝ)))) had_neg h0neg
    have hpos_split := upD52_split_sum_sq_le (rightInterval ε x) hS
      (fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q)) (fun m => c x N m)
      (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ)) (fun m => ((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ))
      hcd (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY h0pos
    have hneg_c : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have h1 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI1n (by norm_num)
      have h2 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI2n (by norm_num)
      have habs1 : C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1n) hD_nonneg) hL_nonneg
      have habs2 : C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2n) hD_nonneg) hL_nonneg
      have hsplit' : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := hneg_split
      have h12 : 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add h1 h2
      have h34 : 2 * (C1n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2n * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) ≤
          2 * (|C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left habs1 (by norm_num))
          (mul_le_mul_of_nonneg_left habs2 (by norm_num))
      have h5 : 2 * (|C1n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2n| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) =
          2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      exact le_trans (le_trans (le_trans hsplit' h12) h34) (le_of_eq h5)
    have hpos_c : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have h1 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI1p (by norm_num)
      have h2 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hI2p (by norm_num)
      have habs1 : C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1p) hD_nonneg) hL_nonneg
      have habs2 : C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤ |C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2p) hD_nonneg) hL_nonneg
      have hsplit' : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := hpos_split
      have h12 : 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + 2 * (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, ((((∑ n ∈ m.divisors.filter (fun n : ℕ => N ≤ n ∧ n < 2 * N), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) - (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)), (ArithmeticFunction.moebius d : ℝ)))) : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add h1 h2
      have h34 : 2 * (C1p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (C2p * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) ≤
          2 * (|C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left habs1 (by norm_num))
          (mul_le_mul_of_nonneg_left habs2 (by norm_num))
      have h5 : 2 * (|C1p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) + 2 * (|C2p| * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) =
          2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      exact le_trans (le_trans (le_trans hsplit' h12) h34) (le_of_eq h5)
    have hcoef_le : 2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|) ≤ Cf := by
      have hMe : Mterm ≤ Cf := le_trans (le_max_right _ _) hX_le
      have heq : 2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|) = Mterm := by
        dsimp only [Mterm]; ring
      rw [heq]; exact hMe
    have hsum_le : 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) + 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) ≤
        Cf * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
      have heq : 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) + 2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) =
          (2 * (|C1n| + |C2n|) + 2 * (|C1p| + |C2p|)) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hD_nonneg) hL_nonneg
    have hadd : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 2 * (|C1n| + |C2n|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) +
        2 * (|C1p| + |C2p|) * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := add_le_add hneg_c hpos_c
    exact le_trans hadd hsum_le
  · have hYT : x ^ (11 / 20 + ε) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := le_of_not_ge hTY
    have hrev_neg := upD52_reversed
      (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
      (fun t => by positivity) (-(x ^ (11 / 20 + ε))) (-(Real.exp (Real.log x ^ (1 / 3 : ℝ)))) (by linarith)
    have hrev_pos := upD52_reversed
      (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c x N m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
      (fun t => by positivity) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) (by linarith)
    have hleft : (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) + (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (((c x N m : ℝ) : ℂ)) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 0 := by
      exact le_trans (add_le_add hrev_neg hrev_pos) (by norm_num)
    have hright : 0 ≤ Cf * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) :=
      mul_nonneg (mul_nonneg (by linarith) hD_nonneg) hL_nonneg
    exact le_trans hleft hright

end LeanLab.BHP1997.DecompC165d
