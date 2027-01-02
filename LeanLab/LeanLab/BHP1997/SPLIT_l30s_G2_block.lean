/-/
Split of theorem l30s_G2_block in LeanLab.BHP1997.S130Lemma30Block into two leaves, the display 5.1 weighted integral estimate with exceptional set cardinality bound for the
even half and for the odd half of the coefficient sum. The assembly theorem l30s_G2_block_split
has the exact target statement and is proved from the two leaves through l30s_sumU.
New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma30BlockTools988
namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
/-! ### Private helpers for the two leaves, tag v7m2q -/
private theorem integral_shift_pow_v7m2q (s : ℝ) (hs : 1 < s) : ∫ x : ℝ in Set.Ioi (0 : ℝ), (x + 1) ^ (-s) = 1 / (s - 1) := by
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
  have hint : IntegrableOn (fun x : ℝ => (x + 1) ^ (-s)) (Set.Ioi (0 : ℝ)) := integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hlim : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s)) Filter.atTop (nhds 0) := by
    have hPa : Filter.Tendsto (fun t : ℝ => (t + 1) ^ (1 - s)) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (y := -(1 - s)) (by linarith)).comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
      have hfun : (fun t : ℝ => (t + 1) ^ (1 - s)) = fun t : ℝ => (t + 1) ^ (-( -(1 - s))) := by
        funext t; congr 1; ring
      rw [hfun]; exact h
    simpa using hPa.div_const (1 - s)
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun t : ℝ => (t + 1) ^ (1 - s) / (1 - s))
    (f' := fun x : ℝ => (x + 1) ^ (-s)) hderiv hint hlim
  rw [hmain]
  have hf0 : ((0 : ℝ) + 1) ^ (1 - s) / (1 - s) = 1 / (1 - s) := by simp
  rw [hf0, zero_sub]
  have hne : s - 1 ≠ 0 := by linarith
  have hneg : (1 : ℝ) - s = -(s - 1) := by ring
  rw [hneg]
  field_simp
private theorem tsum_nat_rpow_le_v7m2q (s : ℝ) (hs : 1 < s) : (∑' n : ℕ, ((n : ℝ) ^ (-s))) ≤ 1 + 1 / (s - 1) := by
  let g : ℝ → ℝ := fun t => (t + 1) ^ (-s)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -s) (by linarith)
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hle : x + 1 ≤ y + 1 := by linarith
    simpa only [g] using h (show (0:ℝ) < x + 1 by linarith)
      (show (0:ℝ) < y + 1 by linarith) hle
  have hint : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_add_rpow_Ioi_of_lt (a := -s) (c := 0) (m := 1) (by linarith) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _
  have hmain := hanti.tsum_le_integral hint hnonneg
  have hg0 : g 0 = 1 := by simp [g]
  have hintval : (∫ x : ℝ in Set.Ioi (0 : ℝ), g x) = 1 / (s - 1) := integral_shift_pow_v7m2q s hs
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
private theorem rpow_sum_geometric_eq_v7m2q (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 0 < s) : (∑' e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-s)) = (1 - (p : ℝ) ^ (-s))⁻¹ := by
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
private theorem euler_product_le_v7m2q (z s : ℝ) (hz : 1 < z) (hs : 1 < s) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹) ≤ 1 + 1 / (s - 1) := by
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
    exact rpow_sum_geometric_eq_v7m2q p (hSprime p hp) s (by linarith)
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
    exact tsum_nat_rpow_le_v7m2q s hs
  calc
    (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 - (p : ℝ) ^ (-s))⁻¹)
        = ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := rfl
    _ = ∑' m : ↑(Nat.factoredNumbers S), f ↑m := he
    _ ≤ ∑' n : ℕ, f n := hle
    _ ≤ 1 + 1 / (s - 1) := htot
private theorem rpow_one_add_le_inv_rpow_v7m2q {x u C : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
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
private theorem prod_le_prod_nonneg_v7m2q {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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
private theorem prime_product_one_add_rpow_le_v7m2q (z : ℝ) (hz : 1 < z) {C0 : ℝ} (hC0 : 0 ≤ C0) : (∏ p ∈ ((Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)), (1 + C0 * (p : ℝ) ^ (-1 + 1 / Real.log z)))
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
    exact rpow_one_add_le_inv_rpow_v7m2q hx0 hx1 (by positivity : 0 ≤ C0 * Real.exp 2)
      (mul_nonneg hC0 (Real.rpow_nonneg hpR.le _)) hu
  have hprod_le : (∏ p ∈ S, (1 + C0 * (p : ℝ) ^ (-1 + δ))) ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ))) ^ (-D) := by
    apply prod_le_prod_nonneg_v7m2q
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
    have hE := euler_product_le_v7m2q z (1 + δ) hz (by linarith)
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
private theorem primorialBelow_pos_v7m2q (z : ℝ) : 0 < Thm2.primorialBelow z := by
  unfold Thm2.primorialBelow
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos
private theorem primeFactors_primorialBelow_v7m2q (z : ℝ) : (Thm2.primorialBelow z).primeFactors = (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) := by
  classical
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  have hP0 : Thm2.primorialBelow z ≠ 0 := (primorialBelow_pos_v7m2q z).ne'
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
private theorem card_divisors_prod_primes_v7m2q (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ((∏ p ∈ S, p).divisors.card) = 2 ^ S.card := by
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
private theorem sum_witness_divisors_le_v7m2q (z D : ℝ) (hz : 1 < z) (hD : 1 < D) (K : ℕ) : (∑ d ∈ ((Thm2.primorialBelow z).divisors.filter (fun d : ℕ => D ≤ (d : ℝ))), ((d.divisors.card : ℕ) : ℝ) ^ (2 * K) / (d : ℝ))
      ≤ D ^ (-(1 / Real.log z)) * (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
  classical
  let P : ℕ := Thm2.primorialBelow z
  let S : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)
  let C0 : ℝ := (2 : ℝ) ^ (2 * K)
  let δ : ℝ := 1 / Real.log z
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hδ0 : 0 < δ := div_pos zero_lt_one hlogz
  have hC0 : 0 ≤ C0 := by positivity
  have hPsq : Squarefree P := Decomp312c.primorial_squarefree z
  have hPne : P ≠ 0 := (primorialBelow_pos_v7m2q z).ne'
  have hPpf : P.primeFactors = S := primeFactors_primorialBelow_v7m2q z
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
      exact card_divisors_prod_primes_v7m2q t hallprime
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
        apply mul_le_mul_of_nonneg_left (prime_product_one_add_rpow_le_v7m2q z hz hC0)
          (Real.rpow_nonneg (by linarith : 0 ≤ D) _)
    _ = D ^ (-(1 / Real.log z)) *
          (1 + Real.log z) ^ ((2 : ℝ) ^ (2 * K) * Real.exp 2 + 1) := by
        dsimp [δ, C0]
private theorem phase_norm_v7m2q (a t : ℝ) :
    ‖Complex.exp (((a * t : ℝ) : ℂ) * I)‖ = 1 := by
  have h : ((a * t : ℝ) : ℂ) * I = ((a * t : ℝ) * I) := by simp
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (a * t)
private theorem integral_kernel_le_v7m2q (T2 Y : ℝ) (hT2 : 0 < T2) :
    ∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2) ≤ Real.pi / T2 := by
  have hrew : (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2)) =
      ∫ t in (-Y)..Y, (T2 ^ 2 + t ^ 2)⁻¹ := by
    simp only [one_div]
  rw [hrew]
  have hcalc := integral_inv_sq_add_sq (a := -Y) (b := Y) (c := T2) hT2.ne'
  rw [hcalc]
  have h1 : Real.arctan (Y / T2) - Real.arctan ((-Y) / T2) ≤ Real.pi := by
    have hup := (Real.arctan_lt_pi_div_two (Y / T2)).le
    have hlo := (Real.neg_pi_div_two_lt_arctan ((-Y) / T2)).le
    linarith
  have hinv : 0 ≤ T2⁻¹ := inv_nonneg.mpr hT2.le
  calc T2⁻¹ * (Real.arctan (Y / T2) - Real.arctan ((-Y) / T2))
      ≤ T2⁻¹ * Real.pi := mul_le_mul_of_nonneg_left h1 hinv
    _ = Real.pi / T2 := by field_simp
private theorem abs_log_sub_log_ge_core_v7m2q {m n Y : ℝ} (hY : 0 < Y)
    (hm1 : Y < m) (hm2 : m ≤ 2 * Y) (hn1 : Y < n) (hn2 : n ≤ 2 * Y) (hmn : n ≤ m) :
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
private theorem abs_log_sub_log_ge_v7m2q {m n Y : ℝ} (hY : 0 < Y)
    (hm1 : Y < m) (hm2 : m ≤ 2 * Y) (hn1 : Y < n) (hn2 : n ≤ 2 * Y) :
    |m - n| / (2 * Y) ≤ |Real.log m - Real.log n| := by
  rcases le_total n m with h | h
  · exact abs_log_sub_log_ge_core_v7m2q hY hm1 hm2 hn1 hn2 h
  · have hcore := abs_log_sub_log_ge_core_v7m2q (m := n) (n := m) hY hn1 hn2 hm1 hm2 h
    have h1 : |n - m| = |m - n| := abs_sub_comm n m
    have h2 : |Real.log n - Real.log m| = |Real.log m - Real.log n| :=
      abs_sub_comm (Real.log n) (Real.log m)
    simpa [h1, h2] using hcore
/-- The pairs in a normalized short frequency window on the Section 5
right interval have ordinary distance less than twice the modulus times Q. -/
theorem lemma34_short_window_pair_distance {m n Y q Q : ℝ}
    (hY : 0 < Y) (hq : 0 < q) (hQ : 0 < Q)
    (hm : m ∈ Set.Ioc Y (2 * Y)) (hn : n ∈ Set.Ioc Y (2 * Y))
    (hfreq : |Y / (q * Q) * Real.log m - Y / (q * Q) * Real.log n| < 1) :
    |m - n| < 2 * q * Q := by
  have hT : 0 < Y / (q * Q) := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hT] at hfreq
  have hgap := mul_le_mul_of_nonneg_left
    (abs_log_sub_log_ge_v7m2q hY hm.1 hm.2 hn.1 hn.2) hT.le
  have hscale : Y / (q * Q) * (|m - n| / (2 * Y)) = |m - n| / (2 * q * Q) := by
    field_simp
  rw [hscale] at hgap
  simpa only [one_mul] using
    (div_lt_iff₀ (show 0 < 2 * q * Q by positivity)).mp (hgap.trans_lt hfreq)

private theorem kernel_integral_phase_bound_v7m2q (T2 Y a : ℝ) (hT2 : 0 < T2)
    (hY : 0 ≤ Y) (ha : a ≠ 0) :
    ‖∫ t in (-Y)..Y, Complex.exp (((a * t : ℝ) : ℂ) * I) / ((T2 ^ 2 + t ^ 2 : ℝ) : ℂ)‖
      ≤ 6 / (|a| * T2 ^ 2) := by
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
    have h : HasDerivAt (fun x : ℝ => T2 ^ 2 + x ^ 2) (0 + 2 * t) t :=
      (hasDerivAt_const t (T2 ^ 2)).add h2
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
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -Y) (b := Y) (u := U) (v := V) (u' := dU) (v' := dV)
    (fun x _ => hU_deriv x) (fun x _ => hV_deriv x) hInt_dU hInt_dV
  have hLHS_eq : (∫ t in (-Y)..Y, Complex.exp (((a * t : ℝ) : ℂ) * I) /
        ((T2 ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      ∫ t in (-Y)..Y, U t * dV t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [U, dV, E, w]
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Complex.ofReal_inv]
    congr 1
    field_simp [hden_ne t]
  have hnorm_split : ‖∫ t in (-Y)..Y, U t * dV t‖ ≤
      ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := by
    rw [hip]
    calc ‖U Y * V Y - U (-Y) * V (-Y) - ∫ t in (-Y)..Y, dU t * V t‖
        ≤ ‖U Y * V Y - U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ :=
          norm_sub_le _ _
      _ ≤ ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := by
          linarith [norm_sub_le (U Y * V Y) (U (-Y) * V (-Y))]
  have hVnorm : ∀ t : ℝ, ‖V t‖ = 1 / |a| := by
    intro t
    dsimp [V, E]
    rw [norm_div, phase_norm_v7m2q]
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
    calc (1 / (T2 ^ 2 + Y ^ 2)) * (1 / |a|) +
          (1 / (T2 ^ 2 + (-Y) ^ 2)) * (1 / |a|)
        = (1 / (T2 ^ 2 + Y ^ 2) + 1 / (T2 ^ 2 + (-Y) ^ 2)) * (1 / |a|) := by ring
      _ ≤ (1 / T2 ^ 2 + 1 / T2 ^ 2) * (1 / |a|) :=
          mul_le_mul_of_nonneg_right (add_le_add hle1 hle2) hinv
      _ = 2 / (|a| * T2 ^ 2) := by field_simp; ring
  have hintegralterm : ‖∫ t in (-Y)..Y, dU t * V t‖ ≤ Real.pi / (|a| * T2 ^ 2) := by
    have hnorm_int := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (a := -Y) (b := Y) (f := fun t : ℝ => dU t * V t)
      (by linarith : -Y ≤ Y)
    have hpt : ∀ t ∈ Set.Icc (-Y) Y, ‖dU t * V t‖ ≤
        (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) := by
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
      have hc : 2 * |t| / (T2 ^ 2 + t ^ 2) ^ 2 ≤
          (1 / T2) * (1 / (T2 ^ 2 + t ^ 2)) := by
        rw [div_le_iff₀ (pow_pos hden 2)]
        have h1 : (1 / T2) * (1 / (T2 ^ 2 + t ^ 2)) = 1 / (T2 * (T2 ^ 2 + t ^ 2)) := by
          field_simp
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < T2 * (T2 ^ 2 + t ^ 2))]
        nlinarith [sq_abs t, sq_nonneg (|t| - T2), hden]
      calc |2 * t| / (T2 ^ 2 + t ^ 2) ^ 2 * (1 / |a|)
          = (1 / |a|) * (2 * |t| / (T2 ^ 2 + t ^ 2) ^ 2) := by
            rw [show |2 * t| = 2 * |t| by rw [abs_mul]; norm_num]; ring
        _ ≤ (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
    have hcont_rhs : Continuous (fun t : ℝ => (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2)))) := by
      have hden : Continuous (fun t : ℝ => (T2 ^ 2 + t ^ 2)) := by fun_prop
      exact continuous_const.mul (continuous_const.mul (continuous_const.div hden (fun t => hden_ne t)))
    have hcont_V : Continuous V := by
      dsimp [V, E]
      fun_prop
    have hcont_lhs : Continuous (fun t : ℝ => ‖dU t * V t‖) :=
      (hcont_dU.mul hcont_V).norm
    have hint1 := intervalIntegral.integral_mono_on (a := -Y) (b := Y)
      (by linarith : -Y ≤ Y)
      (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) (-Y) Y)
      (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) (-Y) Y) hpt
    have hfac : (∫ t in (-Y)..Y, (1 / |a|) * ((1 / T2) * (1 / (T2 ^ 2 + t ^ 2)))) =
        (1 / |a|) * ((1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hkernel := integral_kernel_le_v7m2q T2 Y hT2
    have hcastk : (∫ t in (-Y)..Y, (1 / T2) * (1 / (T2 ^ 2 + t ^ 2))) =
        (1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
    calc ‖∫ t in (-Y)..Y, dU t * V t‖
        ≤ ∫ t in (-Y)..Y, ‖dU t * V t‖ := hnorm_int
      _ ≤ (1 / |a|) * ((1 / T2) * (∫ t in (-Y)..Y, (1 : ℝ) / (T2 ^ 2 + t ^ 2))) := by
          rw [← hfac]; exact hint1
      _ ≤ (1 / |a|) * ((1 / T2) * (Real.pi / T2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ = Real.pi / (|a| * T2 ^ 2) := by field_simp
  rw [hLHS_eq]
  calc ‖∫ t in (-Y)..Y, U t * dV t‖
      ≤ ‖U Y * V Y‖ + ‖U (-Y) * V (-Y)‖ + ‖∫ t in (-Y)..Y, dU t * V t‖ := hnorm_split
    _ ≤ 2 / (|a| * T2 ^ 2) + Real.pi / (|a| * T2 ^ 2) := by
        linarith [hboundary, hintegralterm]
    _ = (2 + Real.pi) / (|a| * T2 ^ 2) := by ring
    _ ≤ 6 / (|a| * T2 ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.pi_lt_four]
private theorem sum_inv_dist_class_le_v7m2q {q : ℕ} (hq : 1 ≤ q) {T : Finset ℕ} {m : ℕ}
    (hm : m ∈ T) (hm1 : 1 ≤ m)
    (hclass : ∀ n ∈ T, (n : ZMod q) = (m : ZMod q)) :
    ∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹
      ≤ (2 / (q : ℝ)) * (harmonic (T.sup id) : ℝ) := by
  classical
  let N : ℕ := T.sup id
  have hmN : m ≤ N := Finset.le_sup (f := id) hm
  have hN1 : 1 ≤ N := le_trans hm1 hmN
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  let S : Finset ℕ := T.erase m
  let A : Finset ℕ := S.filter (fun n => n < m)
  let B : Finset ℕ := S.filter (fun n => ¬ n < m)
  have hsplit : (∑ n ∈ S, (|(n : ℝ) - (m : ℝ)|)⁻¹) =
      ∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹ + ∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹ := by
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
  have hsum_g : (∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹) =
      (1 / (q : ℝ)) * (harmonic N : ℝ) := by
    calc (∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹)
        = ∑ j ∈ Finset.Icc 1 N, (1 / (q : ℝ)) * ((j : ℝ)⁻¹) :=
            Finset.sum_congr rfl hgupper
      _ = (1 / (q : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
      _ = (1 / (q : ℝ)) * (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hA_le : (∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤
      (1 / (q : ℝ)) * (harmonic N : ℝ) := by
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
    have hmain := Finset.sum_le_sum_of_injOn
      (f := fun n : ℕ => (|(n : ℝ) - (m : ℝ)|)⁻¹)
      (g := fun j : ℕ => ((q : ℝ) * (j : ℝ))⁻¹) (fun n : ℕ => (m - n) / q) hinj hmap ?_ ?_
    · calc ∑ n ∈ A, (|(n : ℝ) - (m : ℝ)|)⁻¹
          ≤ ∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹ := hmain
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
        conv_lhs => rw [← hmul]
        push_cast <;> ring
      rw [hreal]
    · intro n hnA hng
      positivity
  have hB_le : (∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤
      (1 / (q : ℝ)) * (harmonic N : ℝ) := by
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
    have hmain := Finset.sum_le_sum_of_injOn
      (f := fun n : ℕ => (|(n : ℝ) - (m : ℝ)|)⁻¹)
      (g := fun j : ℕ => ((q : ℝ) * (j : ℝ))⁻¹) (fun n : ℕ => (n - m) / q) hinj hmap ?_ ?_
    · calc ∑ n ∈ B, (|(n : ℝ) - (m : ℝ)|)⁻¹
          ≤ ∑ j ∈ Finset.Icc 1 N, ((q : ℝ) * (j : ℝ))⁻¹ := hmain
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
        conv_lhs => rw [← hmul]
        push_cast <;> ring
      rw [hreal]
    · intro n hnB hng
      positivity
  calc ∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹
      ≤ (1 / (q : ℝ)) * (harmonic N : ℝ) + (1 / (q : ℝ)) * (harmonic N : ℝ) := by
        rw [hsplit]; exact add_le_add hA_le hB_le
    _ = (2 / (q : ℝ)) * (harmonic (T.sup id) : ℝ) := by ring
private theorem log_one_add_le_rpow_v7m2q {L : ℝ} (hL : 1 ≤ L) :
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
private theorem exp_decay_ge_power_v7m2q {P A' c : ℝ} (hP : 0 ≤ P) (hA : 0 < A') (hc : 0 < c) :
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
  have hlog1 := log_one_add_le_rpow_v7m2q hL1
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
private theorem rightInterval_mem_bounds_v7m2q {ε x : ℝ}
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
private theorem delta_support_v7m2q {k : ℕ} (hk : 1 ≤ k) {z γ : ℝ} (hγ : 1 ≤ γ)
    (hΔ : upperRough k z - Decomp312a.truncatedMobiusWeight k z γ ≠ 0) :
    ∃ d ∈ ((Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => γ < (d : ℝ) ∧ (d : ℝ) ≤ γ * z)), d ∣ k := by
  classical
  let P := Thm2.primorialBelow z
  have hPpos : 0 < P := primorialBelow_pos_v7m2q z
  have hup := l30s_upperRough_sifted k hk z
  have hpart := Decomp312a.truncated_mobius_partition k z γ
  have htail : (∑ d ∈ P.divisors.filter (fun d : ℕ => d ∣ k ∧ γ < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℝ)) ≠ 0 := by
    intro h0
    exact hΔ (by rw [hup, hpart, h0, add_zero, sub_self])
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
    Decomp312c.prime_lt_of_dvd_primorial hp (hpdvd.trans (hde.trans hdP))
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
private theorem delta_abs_le_tau_v7m2q (k : ℕ) (hk : 1 ≤ k) (z γ : ℝ) :
    |upperRough k z - Decomp312a.truncatedMobiusWeight k z γ| ≤
      (k.divisors.card : ℝ) := by
  have hup := l30s_upperRough_sifted k hk z
  have htail := Decomp312a.truncated_mobius_tail_bound k z γ
  rw [← hup] at htail
  refine htail.trans ?_
  have hsub : ((Thm2.primorialBelow z).divisors.filter
      (fun d : ℕ => d ∣ k ∧ γ < (d : ℝ))) ⊆ k.divisors := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hdmem := Finset.mem_filter.mp hd'.1
    exact Nat.mem_divisors.mpr ⟨hd'.2.1, by omega⟩
  exact_mod_cast Finset.card_le_card hsub
private theorem sum_inv_D_le_v7m2q {y z : ℝ} (hy : 1 < y) (hz : 1 < z) :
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
  have hw := sum_witness_divisors_le_v7m2q z y hz hy 0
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
private theorem sum_inv_multiples_le_v7m2q {Y : ℝ} (hY1 : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d)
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
private theorem coeff_bound_v7m2q {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hSsub : S ⊆ m.divisors) {a : ℝ → ℕ → ℝ} {B K x z y : ℝ} (hK : 0 ≤ K)
    (ha : ∀ n, |a x n| ≤ K * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hΔ : ∀ n ∈ S, |upperRough (m / n) z - Decomp312a.truncatedMobiusWeight (m / n) z y|
      ≤ ((m / n).divisors.card : ℝ)) :
    |∑ n ∈ S, a x n * (upperRough (m / n) z -
      Decomp312a.truncatedMobiusWeight (m / n) z y)| ≤
      K * ((m.divisors.card : ℕ) : ℝ) ^ (max B 0 + 2) := by
  classical
  have hτm_ge : (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
    have hpos : 0 < m.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
    exact_mod_cast hpos
  have hτm_pos : (0 : ℝ) < ((m.divisors.card : ℕ) : ℝ) := by linarith
  have hterm : ∀ n ∈ S,
      |a x n * (upperRough (m / n) z - Decomp312a.truncatedMobiusWeight (m / n) z y)|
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
        Decomp312a.truncatedMobiusWeight (m / n) z y|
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
        Decomp312a.truncatedMobiusWeight (m / n) z y)|
      ≤ ∑ n ∈ S, |a x n * (upperRough (m / n) z -
        Decomp312a.truncatedMobiusWeight (m / n) z y)| := Finset.abs_sum_le_sum_abs _ _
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
private theorem cpow_half_add_I_inv_eq_v7m2q (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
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
private theorem phase_conj_mul_v7m2q (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I) *
      (starRingEnd ℂ)
        (Complex.exp (((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I)) =
      Complex.exp (((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have hc : (starRingEnd ℂ) (((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I) =
      (((Real.log (n : ℝ) * t) : ℝ) : ℂ) * I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hc]
  push_cast
  ring
private theorem offdiag_pair_le_v7m2q {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 1 ≤ Y)
    {T : Finset ℕ} (hT1 : ∀ m ∈ T, 1 ≤ m)
    (hT2 : ∀ m ∈ T, (m : ℝ) ≤ 2 * Y)
    (hclass : ∀ m ∈ T, ∀ n ∈ T, (m : ZMod q) = (n : ZMod q))
    (b : ℕ → ℂ) :
    (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
      ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)|)
    ≤ (2 / (q : ℝ)) * (1 + Real.log (2 * Y)) * (∑ m ∈ T, ‖b m‖ ^ 2) := by
  classical
  let K : ℝ := (2 / (q : ℝ)) * (1 + Real.log (2 * Y))
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hK_nonneg : 0 ≤ K := by
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    dsimp [K]
    positivity
  have hHraw : ∀ m ∈ T,
      (∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤ K := by
    intro m hm
    have h1 := sum_inv_dist_class_le_v7m2q (q := q) hq (T := T) (m := m) hm
      (hT1 m hm) (fun n hn => (hclass m hm n hn).symm)
    have hsup_le : ((T.sup id : ℕ) : ℝ) ≤ 2 * Y := by
      have hle : T.sup id ≤ ⌊2 * Y⌋₊ := by
        apply Finset.sup_le
        intro n hn
        exact Nat.le_floor (by simpa using hT2 n hn)
      have hcast : ((T.sup id : ℕ) : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hle
      exact hcast.trans (Nat.floor_le (by positivity))
    have hm_le : m ≤ T.sup id := Finset.le_sup (f := id) hm
    have hmposT : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 1) (hT1 m hm)
    have hsup_posNN : 0 < T.sup id := lt_of_lt_of_le hmposT hm_le
    have hsup_pos : (0 : ℝ) < ((T.sup id : ℕ) : ℝ) := by exact_mod_cast hsup_posNN
    have hlogsup : Real.log ((T.sup id : ℕ) : ℝ) ≤ Real.log (2 * Y) :=
      Real.log_le_log hsup_pos hsup_le
    have hharm : (harmonic (T.sup id) : ℝ) ≤ 1 + Real.log (2 * Y) := by
      have h := harmonic_le_one_add_log (T.sup id)
      have h' : (harmonic (T.sup id) : ℝ) ≤ 1 + Real.log ((T.sup id : ℕ) : ℝ) := by
        simpa using h
      linarith
    calc (∑ n ∈ T.erase m, (|(n : ℝ) - (m : ℝ)|)⁻¹)
        ≤ (2 / (q : ℝ)) * (harmonic (T.sup id) : ℝ) := h1
      _ ≤ (2 / (q : ℝ)) * (1 + Real.log (2 * Y)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = K := rfl
  have hH : ∀ m ∈ T, (∑ n ∈ T.filter (fun n => n ≠ m),
        (|(n : ℝ) - (m : ℝ)|)⁻¹) ≤ K := by
    intro m hm
    rw [Finset.filter_ne']
    exact hHraw m hm
  have hH' : ∀ n ∈ T, (∑ m ∈ T.filter (fun m => n ≠ m),
        (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ K := by
    intro n hn
    have hfilt : T.filter (fun m => n ≠ m) = T.erase n := by
      have hf : T.filter (fun m => n ≠ m) = T.filter (fun m => m ≠ n) :=
        Finset.filter_congr (fun m _ => by rw [ne_comm])
      rw [hf, Finset.filter_ne']
    rw [hfilt]
    have hsw : (∑ m ∈ T.erase n, (|(m : ℝ) - (n : ℝ)|)⁻¹) =
        (∑ m ∈ T.erase n, (|(m : ℝ) - (n : ℝ)|)⁻¹) := rfl
    have habs : (∑ m ∈ T.erase n, (|(m : ℝ) - (n : ℝ)|)⁻¹) =
        (∑ k ∈ T.erase n, (|(k : ℝ) - (n : ℝ)|)⁻¹) := rfl
    exact hHraw n hn
  have hpair : ∀ m ∈ T, ∀ n ∈ T, n ≠ m →
      ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)| ≤
        (1 / 2) * ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
          (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
    intro m hm n hn hmn
    have hmnR : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast (Ne.symm hmn)
    have hd : 0 < |(m : ℝ) - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hmnR)
    have hbin : 2 * ‖b m‖ * ‖b n‖ ≤ ‖b m‖ ^ 2 + ‖b n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖b m‖ - ‖b n‖)]
    have hb := mul_le_mul_of_nonneg_right hbin hd.le
    have hA : ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)| ≤
        (‖b m‖ ^ 2 + ‖b n‖ ^ 2) / (2 * |(m : ℝ) - (n : ℝ)|) := by
      rw [div_le_div_iff₀ hd (by positivity)]
      nlinarith [hb]
    have hB : (‖b m‖ ^ 2 + ‖b n‖ ^ 2) / (2 * |(m : ℝ) - (n : ℝ)|) =
        (1 / 2) * ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
          (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
      field_simp [hd.ne']
    exact hA.trans hB.le
  have hstep1 : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)|)
      ≤ (1 / 2) * (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
          ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
            (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹)) := by
    calc (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)|)
        ≤ ∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
            (1 / 2) * ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
              (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
          apply Finset.sum_le_sum; intro m hm
          apply Finset.sum_le_sum; intro n hn
          have hnm : n ≠ m := (Finset.mem_filter.mp hn).2
          exact hpair m hm n (Finset.mem_filter.mp hn).1 hnm
      _ = (1 / 2) * (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
            ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
              (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.mul_sum]
  have hHswap : ∀ m ∈ T, (∑ n ∈ T.filter (fun n => n ≠ m),
        (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ K := by
    intro m hm
    have h' := hH m hm
    have hsum_eq : (∑ n ∈ T.filter (fun n => n ≠ m), (|(m : ℝ) - (n : ℝ)|)⁻¹) =
        (∑ n ∈ T.filter (fun n => n ≠ m), (|(n : ℝ) - (m : ℝ)|)⁻¹) :=
      Finset.sum_congr rfl (fun n hn => by rw [abs_sub_comm])
    rw [hsum_eq]
    exact h'
  have hA : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ K * (∑ m ∈ T, ‖b m‖ ^ 2) := by
    calc (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹)
        = ∑ m ∈ T, (‖b m‖ ^ 2) * (∑ n ∈ T.filter (fun n => n ≠ m),
            (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ T, (‖b m‖ ^ 2) * K := by
          apply Finset.sum_le_sum; intro m hm
          exact mul_le_mul_of_nonneg_left (hHswap m hm) (sq_nonneg _)
      _ = K * (∑ m ∈ T, ‖b m‖ ^ 2) := by rw [← Finset.sum_mul]; ring
  have hB : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) ≤ K * (∑ m ∈ T, ‖b m‖ ^ 2) := by
    have hrew1 : ∀ m ∈ T, (∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) =
        ∑ n ∈ T, (if n ≠ m then (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ else 0) := by
      intro m hm
      rw [Finset.sum_filter]
    have h1 : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) =
        ∑ m ∈ T, ∑ n ∈ T,
          (if n ≠ m then (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ else 0) :=
      Finset.sum_congr rfl hrew1
    rw [h1, Finset.sum_comm]
    have h2 : ∀ n ∈ T, (∑ m ∈ T,
          (if n ≠ m then (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ else 0)) =
        (‖b n‖ ^ 2) * (∑ m ∈ T.filter (fun m => n ≠ m),
          (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
      intro n hn
      rw [Finset.mul_sum, ← Finset.sum_filter]
    have h3 : (∑ n ∈ T, ∑ m ∈ T,
          (if n ≠ m then (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ else 0)) =
        ∑ n ∈ T, (‖b n‖ ^ 2) * (∑ m ∈ T.filter (fun m => n ≠ m),
          (|(m : ℝ) - (n : ℝ)|)⁻¹) :=
      Finset.sum_congr rfl h2
    rw [h3]
    calc (∑ n ∈ T, (‖b n‖ ^ 2) * (∑ m ∈ T.filter (fun m => n ≠ m),
        (|(m : ℝ) - (n : ℝ)|)⁻¹))
        ≤ ∑ n ∈ T, (‖b n‖ ^ 2) * K := by
          apply Finset.sum_le_sum; intro n hn
          exact mul_le_mul_of_nonneg_left (hH' n hn) (sq_nonneg _)
      _ = K * (∑ n ∈ T, ‖b n‖ ^ 2) := by rw [← Finset.sum_mul]; ring
  have hsplit : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ((‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹ +
          (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹)) =
      (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) +
      (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m hm
    rw [← Finset.sum_add_distrib]
  calc (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
      ‖b m‖ * ‖b n‖ / |(m : ℝ) - (n : ℝ)|)
      ≤ (1 / 2) * ((∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
          (‖b m‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹) +
        (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
          (‖b n‖ ^ 2) * (|(m : ℝ) - (n : ℝ)|)⁻¹)) := by
        rw [← hsplit]; exact hstep1
    _ ≤ (1 / 2) * (K * (∑ m ∈ T, ‖b m‖ ^ 2) + K * (∑ m ∈ T, ‖b m‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add hA hB
    _ = (2 / (q : ℝ)) * (1 + Real.log (2 * Y)) * (∑ m ∈ T, ‖b m‖ ^ 2) := by
        dsimp [K]; ring
private theorem sum_over_residue_eq_v7m2q {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    (J : Finset ℕ) (g : ℕ → M) :
    (∑ m ∈ J, g m) =
      ∑ x : ZMod q, ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), g m := by
  classical
  symm
  calc (∑ x : ZMod q, ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), g m)
      = ∑ x : ZMod q, ∑ m ∈ J, (if (m : ZMod q) = x then g m else 0) := by
          apply Finset.sum_congr rfl; intro x hx
          rw [Finset.sum_filter]
    _ = ∑ m ∈ J, ∑ x : ZMod q, (if (m : ZMod q) = x then g m else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ m ∈ J, g m := by
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.sum_ite_eq_of_mem (s := Finset.univ) (a := (m : ZMod q))
            (b := fun _ => g m) (Finset.mem_univ _)]
private theorem char_sum_residue_pointwise_v7m2q {q : ℕ} [NeZero q]
    (J : Finset ℕ) (b : ℕ → ℂ) (t : ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ J, b m * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
    = (q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
          b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 else 0) := by
  classical
  let s : ℂ := ((1 / 2 : ℂ) + (t : ℂ) * I)
  let S : ZMod q → ℂ := fun x => ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
      b m / (m : ℂ) ^ s
  have hsum_eq (χ : DirichletCharacter ℂ q) :
      (∑ m ∈ J, b m * χ (m : ZMod q) / (m : ℂ) ^ s)
        = ∑ x : ZMod q, χ x * S x := by
    rw [sum_over_residue_eq_v7m2q (q := q) J
      (fun m => b m * χ (m : ZMod q) / (m : ℂ) ^ s)]
    apply Finset.sum_congr rfl; intro x hx
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have hcast : (m : ZMod q) = x := (Finset.mem_filter.mp hm).2
    rw [hcast]
    ring
  calc (∑ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ J, b m * χ (m : ZMod q) / (m : ℂ) ^ s‖ ^ 2)
      = ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * S x‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro χ hχ; rw [hsum_eq χ]
    _ = (q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then ‖S x‖ ^ 2 else 0) :=
          LeanLab.PNTPort.LargeSieve.sum_chars_normSq S
    _ = (q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
          b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 else 0) := rfl
private theorem kernel_integral_norm_le_zero_v7m2q {Y U : ℝ} (hY : 0 ≤ Y) (hU : 0 < U) :
    ‖∫ t in (-Y)..Y, (((1 : ℝ) / (U ^ 2 + t ^ 2)) : ℂ)‖ ≤ Real.pi / U := by
  calc ‖∫ t in (-Y)..Y, (((1 : ℝ) / (U ^ 2 + t ^ 2)) : ℂ)‖
      ≤ ∫ t in (-Y)..Y, ‖(((1 : ℝ) / (U ^ 2 + t ^ 2)) : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ t in (-Y)..Y, (1 : ℝ) / (U ^ 2 + t ^ 2) := by
        apply intervalIntegral.integral_congr; intro t ht
        dsimp only
        have hrow : ((U : ℂ) ^ 2 + (t : ℂ) ^ 2) = ((U ^ 2 + t ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hrow, norm_div]
        rw [show ‖(↑(1 : ℝ) : ℂ)‖ = 1 by norm_num, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < U ^ 2 + t ^ 2)]
    _ ≤ Real.pi / U := integral_kernel_le_v7m2q U Y hU

private theorem weighted_class_integral_le_v7m2q {q : ℕ} (hq : 1 ≤ q)
    {Y U : ℝ} (hY : 1 ≤ Y) (hU : 0 < U)
    {T : Finset ℕ} (hT : ∀ m ∈ T, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y)
    (hclass : ∀ m ∈ T, ∀ n ∈ T, (m : ZMod q) = (n : ZMod q))
    (c : ℕ → ℂ) :
    (∫ t in (-Y)..Y,
      ‖∑ m ∈ T, c m * Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I)‖ ^ 2 /
        (U ^ 2 + t ^ 2))
    ≤ (Real.pi / U + (12 * Y / U ^ 2) * ((2 / (q : ℝ)) * (1 + Real.log (2 * Y)))) *
      ∑ m ∈ T, ‖c m‖ ^ 2 := by
  classical
  have hYpos : 0 < Y := by linarith
  have hm1 : ∀ m ∈ T, 1 ≤ m := by
    intro m hm
    have h : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hY (hT m hm).1
    exact_mod_cast (le_of_lt h)
  let ph : ℕ → ℝ → ℂ := fun m t =>
    Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I)
  let A : ℝ → ℂ := fun t => ∑ m ∈ T, c m * ph m t
  let Cmat : ℕ → ℕ → ℂ := fun m n => c m * (starRingEnd ℂ) (c n)
  let pairphase : ℕ → ℕ → ℝ → ℂ := fun m n t =>
    Complex.exp (((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) : ℝ) : ℂ) * I)
  let term : ℕ → ℕ → ℝ → ℂ := fun m n t =>
    Cmat m n * (pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ))
  have hden_ne : ∀ t : ℝ, (((U ^ 2 + t ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    intro t
    exact_mod_cast (by positivity : U ^ 2 + t ^ 2 ≠ 0)
  have hcont_term : ∀ m n, Continuous (term m n) := by
    intro m n
    dsimp [term, pairphase, Cmat]
    have hnum : Continuous (fun t : ℝ =>
        Complex.exp (((((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) : ℝ) : ℂ) * I)) := by
      fun_prop
    have hden : Continuous (fun t : ℝ => (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)) := by
      fun_prop
    exact continuous_const.mul (hnum.div hden (fun t => hden_ne t))
  have hpt : ∀ t : ℝ,
      ((‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ) =
        ∑ m ∈ T, ∑ n ∈ T, term m n t := by
    intro t
    have hnorm : ((‖A t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ T, ∑ n ∈ T, (c m * ph m t) *
          (starRingEnd ℂ) (c n * ph n t) := by
      dsimp only [A]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    calc ((‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ)
        = ((‖A t‖ ^ 2 : ℝ) : ℂ) / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ) := by
            rw [Complex.ofReal_div]
      _ = (∑ m ∈ T, ∑ n ∈ T, (c m * ph m t) *
            (starRingEnd ℂ) (c n * ph n t)) / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ) := by
            rw [hnorm]
      _ = ∑ m ∈ T, ∑ n ∈ T, ((c m * ph m t) *
            (starRingEnd ℂ) (c n * ph n t)) / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro m hm
            rw [Finset.sum_div]
      _ = ∑ m ∈ T, ∑ n ∈ T, term m n t := by
            apply Finset.sum_congr rfl; intro m hm
            apply Finset.sum_congr rfl; intro n hn
            dsimp [term, Cmat, pairphase, ph]
            rw [map_mul]
            rw [show (c m * Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I)) *
                ((starRingEnd ℂ) (c n) *
                  (starRingEnd ℂ) (Complex.exp (((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I))) =
                (c m * (starRingEnd ℂ) (c n)) *
                  (Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I) *
                    (starRingEnd ℂ)
                      (Complex.exp (((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * I))) by ring]
            rw [phase_conj_mul_v7m2q m n (hm1 m hm) (hm1 n hn) t, mul_div_assoc]
  have hIntC : ((∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ) =
      ∑ m ∈ T, ∑ n ∈ T, ∫ t in (-Y)..Y, term m n t := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : (∫ t in (-Y)..Y, ((‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ)) =
        ∫ t in (-Y)..Y, ∑ m ∈ T, ∑ n ∈ T, term m n t := by
      apply intervalIntegral.integral_congr; intro t ht
      exact hpt t
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum
      (fun m hm => (by
        have hcont_inner : Continuous (fun t : ℝ => ∑ n ∈ T, term m n t) :=
          continuous_finsetSum _ (fun n hn => hcont_term m n)
        exact hcont_inner.intervalIntegrable _ _))]
    apply Finset.sum_congr rfl; intro m hm
    rw [intervalIntegral.integral_finsetSum
      (fun n hn => (hcont_term m n).intervalIntegrable _ _)]
  have hpair_norm : ∀ m ∈ T, ∀ n ∈ T,
      ‖∫ t in (-Y)..Y, term m n t‖ ≤
        (if m = n then (Real.pi / U) * ‖c m‖ * ‖c n‖
          else (12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2)) * ‖c m‖ * ‖c n‖) := by
    intro m hm n hn
    have hint : (∫ t in (-Y)..Y, term m n t) =
        Cmat m n * (∫ t in (-Y)..Y,
          pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)) := by
      dsimp [term]
      rw [intervalIntegral.integral_const_mul]
    rw [hint, norm_mul]
    have hCnorm : ‖Cmat m n‖ = ‖c m‖ * ‖c n‖ := by
      dsimp [Cmat]
      rw [norm_mul]
      have hstar : ‖(starRingEnd ℂ) (c n)‖ = ‖c n‖ := Complex.norm_conj (c n)
      rw [hstar]
    rw [hCnorm]
    by_cases hmn : m = n
    · rw [if_pos hmn]
      have hbase : ‖∫ t in (-Y)..Y,
          pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)‖ ≤ Real.pi / U := by
        have hfun : (fun t : ℝ => pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)) =
            (fun t : ℝ => (((1 : ℝ) / (U ^ 2 + t ^ 2)) : ℂ)) := by
          funext t
          dsimp [pairphase]
          have hzero : Real.log (n : ℝ) - Real.log (m : ℝ) = 0 := by
            subst hmn; ring
          rw [hzero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
          simp [one_div]
        rw [hfun]
        exact kernel_integral_norm_le_zero_v7m2q (by linarith) hU
      have hprod : (‖c m‖ * ‖c n‖) *
          ‖∫ t in (-Y)..Y, pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)‖
          ≤ (‖c m‖ * ‖c n‖) * (Real.pi / U) :=
        mul_le_mul_of_nonneg_left hbase (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc (‖c m‖ * ‖c n‖) *
          ‖∫ t in (-Y)..Y, pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)‖
          ≤ (‖c m‖ * ‖c n‖) * (Real.pi / U) := hprod
        _ = (Real.pi / U) * ‖c m‖ * ‖c n‖ := by ring
    · rw [if_neg hmn]
      have hmRpos : 0 < (m : ℝ) := by
        have h1 : (0 : ℝ) < (m : ℝ) := lt_trans hYpos (hT m hm).1
        exact h1
      have hnRpos : 0 < (n : ℝ) := lt_trans hYpos (hT n hn).1
      have hmnR : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hmn
      have ha : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
        intro h
        have : Real.log (n : ℝ) = Real.log (m : ℝ) := by linarith
        exact hmnR (by
          have hnmR : (n : ℝ) = (m : ℝ) :=
            Real.log_injOn_pos (Set.mem_Ioi.mpr hnRpos) (Set.mem_Ioi.mpr hmRpos) this
          have hnm_nat : n = m := by exact_mod_cast hnmR
          exact_mod_cast hnm_nat.symm)
      have hkern := kernel_integral_phase_bound_v7m2q U Y
        (Real.log (n : ℝ) - Real.log (m : ℝ)) hU hYpos.le ha
      have hbase : ‖∫ t in (-Y)..Y,
          pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)‖ ≤
          12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2) := by
        refine hkern.trans ?_
        have hdpos : 0 < |(m : ℝ) - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hmnR)
        have hge := abs_log_sub_log_ge_v7m2q (m := (m : ℝ)) (n := (n : ℝ)) hYpos
          (hT m hm).1 (hT m hm).2 (hT n hn).1 (hT n hn).2
        have hge' : |(m : ℝ) - (n : ℝ)| / (2 * Y) ≤
            |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
          have h1 := hge
          have habs : |Real.log (n : ℝ) - Real.log (m : ℝ)| =
              |Real.log (m : ℝ) - Real.log (n : ℝ)| := abs_sub_comm _ _
          rwa [habs]
        have his := abs_pos.mpr ha
        have hinv : (1 : ℝ) / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
            2 * Y / |(m : ℝ) - (n : ℝ)| := by
          rw [div_le_div_iff₀ his hdpos]
          have hmul := mul_le_mul_of_nonneg_right hge' (by positivity : 0 ≤ 2 * Y)
          have h2 : |(m : ℝ) - (n : ℝ)| ≤
              (2 * Y) * |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
            calc |(m : ℝ) - (n : ℝ)|
                = (|(m : ℝ) - (n : ℝ)| / (2 * Y)) * (2 * Y) := by field_simp
              _ ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| * (2 * Y) := hmul
              _ = (2 * Y) * |Real.log (n : ℝ) - Real.log (m : ℝ)| := by ring
          nlinarith [h2]
        have hU2pos : 0 < U ^ 2 := pow_pos hU 2
        calc 6 / (|Real.log (n : ℝ) - Real.log (m : ℝ)| * U ^ 2)
            = (6 / U ^ 2) * ((1 : ℝ) / |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by
                field_simp [his.ne', hU.ne']
            _ ≤ (6 / U ^ 2) * (2 * Y / |(m : ℝ) - (n : ℝ)|) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2) := by
                field_simp [hdpos.ne', hU.ne']
                ring
      have hprod := mul_le_mul_of_nonneg_left hbase
        (mul_nonneg (norm_nonneg (c m)) (norm_nonneg (c n)))
      calc (‖c m‖ * ‖c n‖) *
          ‖∫ t in (-Y)..Y, pairphase m n t / (((U ^ 2 + t ^ 2 : ℝ)) : ℂ)‖
          ≤ (‖c m‖ * ‖c n‖) * (12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2)) := hprod
        _ = (12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2)) * ‖c m‖ * ‖c n‖ := by ring
  have hbound : (∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      ∑ m ∈ T, ∑ n ∈ T, ‖∫ t in (-Y)..Y, term m n t‖ := by
    have hnn : 0 ≤ ∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
    have hncast : ‖((∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ)‖ =
        ∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2))
        = ‖((∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2) : ℝ) : ℂ)‖ := hncast.symm
      _ = ‖∑ m ∈ T, ∑ n ∈ T, ∫ t in (-Y)..Y, term m n t‖ := by rw [hIntC]
      _ ≤ ∑ m ∈ T, ‖∑ n ∈ T, ∫ t in (-Y)..Y, term m n t‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ T, ∑ n ∈ T, ‖∫ t in (-Y)..Y, term m n t‖ := by
          apply Finset.sum_le_sum; intro m hm
          exact norm_sum_le _ _
  let Kq : ℝ := (2 / (q : ℝ)) * (1 + Real.log (2 * Y))
  have hdiag : (∑ m ∈ T, ‖∫ t in (-Y)..Y, term m m t‖) ≤
      (Real.pi / U) * (∑ m ∈ T, ‖c m‖ ^ 2) := by
    calc (∑ m ∈ T, ‖∫ t in (-Y)..Y, term m m t‖)
        ≤ ∑ m ∈ T, (Real.pi / U) * ‖c m‖ * ‖c m‖ := by
          apply Finset.sum_le_sum; intro m hm
          have h := hpair_norm m hm m hm
          rw [if_pos rfl] at h
          exact h
      _ = (Real.pi / U) * (∑ m ∈ T, ‖c m‖ ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm
          ring
  have hoff : (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ‖∫ t in (-Y)..Y, term m n t‖) ≤
      (12 * Y / U ^ 2) * Kq * (∑ m ∈ T, ‖c m‖ ^ 2) := by
    calc (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ‖∫ t in (-Y)..Y, term m n t‖)
        ≤ ∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
            (12 * Y / (|(m : ℝ) - (n : ℝ)| * U ^ 2)) * ‖c m‖ * ‖c n‖ := by
          apply Finset.sum_le_sum; intro m hm
          apply Finset.sum_le_sum; intro n hn
          have hnm : n ≠ m := (Finset.mem_filter.mp hn).2
          have h := hpair_norm m hm n (Finset.mem_filter.mp hn).1
          rw [if_neg (Ne.symm hnm)] at h
          exact h
      _ = (12 * Y / U ^ 2) * (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
            ‖c m‖ * ‖c n‖ / |(m : ℝ) - (n : ℝ)|) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n hn
          have hdpos : 0 < |(m : ℝ) - (n : ℝ)| := by
            have hnm : n ≠ m := (Finset.mem_filter.mp hn).2
            have hmnR : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast (Ne.symm hnm)
            exact abs_pos.mpr (sub_ne_zero.mpr hmnR)
          field_simp [hdpos.ne', hU.ne']
      _ ≤ (12 * Y / U ^ 2) * (Kq * (∑ m ∈ T, ‖c m‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact offdiag_pair_le_v7m2q hq hY (hm1) (fun m hm => (hT m hm).2) hclass c
      _ = (12 * Y / U ^ 2) * Kq * (∑ m ∈ T, ‖c m‖ ^ 2) := by ring
  have hsplit : (∑ m ∈ T, ∑ n ∈ T, ‖∫ t in (-Y)..Y, term m n t‖) =
      (∑ m ∈ T, ‖∫ t in (-Y)..Y, term m m t‖) +
      (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
        ‖∫ t in (-Y)..Y, term m n t‖) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m hm
    have hpartition := Finset.sum_filter_add_sum_filter_not T (fun n => n = m)
      (fun n => ‖∫ t in (-Y)..Y, term m n t‖)
    rw [← hpartition]
    congr 1
    · have hf : T.filter (fun n => n = m) = {m} := by
        rw [Finset.filter_eq' T m]
        simp [hm]
      rw [hf, Finset.sum_singleton]
  calc (∫ t in (-Y)..Y, ‖A t‖ ^ 2 / (U ^ 2 + t ^ 2))
      ≤ ∑ m ∈ T, ∑ n ∈ T, ‖∫ t in (-Y)..Y, term m n t‖ := hbound
    _ = (∑ m ∈ T, ‖∫ t in (-Y)..Y, term m m t‖) +
        (∑ m ∈ T, ∑ n ∈ T.filter (fun n => n ≠ m),
          ‖∫ t in (-Y)..Y, term m n t‖) := hsplit
    _ ≤ (Real.pi / U) * (∑ m ∈ T, ‖c m‖ ^ 2) +
        (12 * Y / U ^ 2) * Kq * (∑ m ∈ T, ‖c m‖ ^ 2) := add_le_add hdiag hoff
    _ = (Real.pi / U + (12 * Y / U ^ 2) * Kq) * (∑ m ∈ T, ‖c m‖ ^ 2) := by ring
private theorem char_weighted_integral_bound_v7m2q {q : ℕ} (hq : 1 ≤ q)
    {Y U : ℝ} (hY : 1 ≤ Y) (hU : 0 < U) (hqU : (q : ℝ) * U ≤ Y)
    {J : Finset ℕ} (hJ : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y)
    (b : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-Y)..Y,
        ‖∑ m ∈ J, b m * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (U ^ 2 + t ^ 2))
    ≤ (Real.pi + 24 * (1 + Real.log (2 * Y))) * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hYpos : 0 < Y := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm1J : ∀ m ∈ J, 1 ≤ m := by
    intro m hm
    have h : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hY (hJ m hm).1
    exact_mod_cast (le_of_lt h)
  let ph : ℕ → ℝ → ℂ := fun m t =>
    Complex.exp (((-(Real.log (m : ℝ) * t) : ℝ) : ℂ) * I)
  let c : ℕ → ℂ := fun m => b m * (((Real.sqrt (m : ℝ) : ℝ)) : ℂ)⁻¹
  have hden_ne : ∀ t : ℝ, U ^ 2 + t ^ 2 ≠ 0 := by intro t; positivity
  have hcont_ph : ∀ m, Continuous (fun t : ℝ => ph m t) := by
    intro m; dsimp [ph]; fun_prop
  have hdiv_eq : ∀ m ∈ J, ∀ t : ℝ,
      b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = c m * ph m t := by
    intro m hm t
    rw [div_eq_mul_inv, cpow_half_add_I_inv_eq_v7m2q m (hm1J m hm) t]
    dsimp [c, ph]; ring
  let fχ : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
    ‖∑ m ∈ J, b m * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2)
  have hfχ_eq : ∀ χ t, fχ χ t =
      ‖∑ m ∈ J, c m * ph m t * χ (m : ZMod q)‖ ^ 2 / (U ^ 2 + t ^ 2) := by
    intro χ t
    dsimp [fχ]
    have hsum : (∑ m ∈ J, b m * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∑ m ∈ J, c m * ph m t * χ (m : ZMod q) := by
      apply Finset.sum_congr rfl; intro m hm
      calc b m * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
          = (b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) * χ (m : ZMod q) := by
            rw [mul_div_assoc]; ring
        _ = (c m * ph m t) * χ (m : ZMod q) := by rw [hdiv_eq m hm t]
    rw [hsum]
  have hcont_fχ : ∀ χ, Continuous (fχ χ) := by
    intro χ
    have heq : fχ χ = fun t : ℝ =>
        ‖∑ m ∈ J, c m * ph m t * χ (m : ZMod q)‖ ^ 2 / (U ^ 2 + t ^ 2) := by
      funext t; exact hfχ_eq χ t
    rw [heq]
    have hnum : Continuous (fun t : ℝ =>
        ∑ m ∈ J, c m * ph m t * χ (m : ZMod q)) :=
      continuous_finsetSum _ (fun m hm =>
        (continuous_const.mul (hcont_ph m)).mul continuous_const)
    have hden : Continuous (fun t : ℝ => U ^ 2 + t ^ 2) := by fun_prop
    exact (hnum.norm.pow 2).div hden hden_ne
  have hleft_eq : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, fχ χ t) =
      ∫ t in (-Y)..Y, ∑ χ : DirichletCharacter ℂ q, fχ χ t := by
    symm
    rw [intervalIntegral.integral_finsetSum]
    intro χ hχ; exact (hcont_fχ χ).intervalIntegrable _ _
  let G : ZMod q → ℝ → ℝ := fun x t => if IsUnit x then
      ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), c m * ph m t‖ ^ 2 /
        (U ^ 2 + t ^ 2) else 0
  have hpoint : ∀ t : ℝ, (∑ χ : DirichletCharacter ℂ q, fχ χ t) =
      (q.totient : ℝ) * ∑ x : ZMod q, G x t := by
    intro t
    dsimp [fχ, G]
    calc (∑ χ : DirichletCharacter ℂ q,
        ‖∑ m ∈ J, b m * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2))
        = (∑ χ : DirichletCharacter ℂ q,
            ‖∑ m ∈ J, b m * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) / (U ^ 2 + t ^ 2) := by
            rw [Finset.sum_div]
      _ = ((q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then
            ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
              b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 else 0)) /
            (U ^ 2 + t ^ 2) := by
            rw [char_sum_residue_pointwise_v7m2q J b t]
      _ = (q.totient : ℝ) * (∑ x : ZMod q, (if IsUnit x then
            ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
              b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 else 0) /
            (U ^ 2 + t ^ 2)) := by
            rw [mul_div_assoc, Finset.sum_div]
      _ = (q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then
            ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
              c m * ph m t‖ ^ 2 / (U ^ 2 + t ^ 2) else 0) := by
            congr 1
            apply Finset.sum_congr rfl; intro x hx
            by_cases hu : IsUnit x
            · rw [if_pos hu, if_pos hu]
              have hsum_eq : (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x),
                  b m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
                  ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), c m * ph m t := by
                apply Finset.sum_congr rfl; intro m hm
                exact hdiv_eq m (Finset.mem_filter.mp hm).1 t
              rw [hsum_eq]
            · rw [if_neg hu, if_neg hu]; simp
  have hcont_G : ∀ x : ZMod q, Continuous (G x) := by
    intro x
    by_cases hx : IsUnit x
    · have heq : G x = fun t : ℝ =>
          ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), c m * ph m t‖ ^ 2 /
            (U ^ 2 + t ^ 2) := by
        funext t; dsimp [G]; rw [if_pos hx]
      rw [heq]
      have hnum : Continuous (fun t : ℝ =>
          ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), c m * ph m t) :=
        continuous_finsetSum _ (fun m hm => continuous_const.mul (hcont_ph m))
      have hden : Continuous (fun t : ℝ => U ^ 2 + t ^ 2) := by fun_prop
      exact (hnum.norm.pow 2).div hden hden_ne
    · have heq : G x = fun _ => (0 : ℝ) := by
        funext t; dsimp [G]; rw [if_neg hx]
      rw [heq]; exact continuous_const
  have hInt_eq : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, fχ χ t) =
      (q.totient : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t := by
    have h1 : ∫ t in (-Y)..Y, ∑ χ : DirichletCharacter ℂ q, fχ χ t =
        ∫ t in (-Y)..Y, (q.totient : ℝ) * ∑ x : ZMod q, G x t := by
      apply intervalIntegral.integral_congr; intro t ht; exact hpoint t
    have h2 : ∫ t in (-Y)..Y, (q.totient : ℝ) * ∑ x : ZMod q, G x t =
        (q.totient : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      symm
      rw [intervalIntegral.integral_finsetSum]
      intro x hx; exact (hcont_G x).intervalIntegrable _ _
    rw [hleft_eq, h1, h2]
  let Kq : ℝ := (2 / (q : ℝ)) * (1 + Real.log (2 * Y))
  let C : ℝ := Real.pi / U + (12 * Y / U ^ 2) * Kq
  have hKq_nonneg : 0 ≤ Kq := by
    dsimp [Kq]
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    positivity
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hG_le : ∀ x : ZMod q, (∫ t in (-Y)..Y, G x t) ≤
      C * ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), ‖c m‖ ^ 2 := by
    intro x
    by_cases hx : IsUnit x
    · have heq : G x = fun t : ℝ =>
          ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), c m * ph m t‖ ^ 2 /
            (U ^ 2 + t ^ 2) := by
        funext t; dsimp [G]; rw [if_pos hx]
      rw [heq]
      let Tx := J.filter (fun m : ℕ => (m : ZMod q) = x)
      have hT : ∀ m ∈ Tx, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
        intro m hm; exact hJ m (Finset.mem_filter.mp hm).1
      have hclass : ∀ m ∈ Tx, ∀ n ∈ Tx, (m : ZMod q) = (n : ZMod q) := by
        intro m hm n hn
        rw [(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hn).2]
      exact weighted_class_integral_le_v7m2q hq hY hU hT hclass c
    · have heq : G x = fun _ => (0 : ℝ) := by
        funext t; dsimp [G]; rw [if_neg hx]
      rw [heq, intervalIntegral.integral_zero]
      apply mul_nonneg hC_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_le : (∑ x : ZMod q, ∫ t in (-Y)..Y, G x t) ≤
      C * ∑ m ∈ J, ‖c m‖ ^ 2 := by
    calc ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t
        ≤ ∑ x : ZMod q, C *
            ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), ‖c m‖ ^ 2 :=
          Finset.sum_le_sum (fun x hx => hG_le x)
      _ = C * ∑ x : ZMod q,
            ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) = x), ‖c m‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = C * ∑ m ∈ J, ‖c m‖ ^ 2 := by
          congr 1
          rw [← sum_over_residue_eq_v7m2q (q := q) J (fun m => ‖c m‖ ^ 2)]
  have hc_bound : (∑ m ∈ J, ‖c m‖ ^ 2) ≤ (1 / Y) * (∑ m ∈ J, ‖b m‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hmpos : 0 < (m : ℝ) := lt_trans hYpos (hJ m hm).1
    have hmY : Y ≤ (m : ℝ) := le_of_lt (hJ m hm).1
    have hbnonneg : 0 ≤ ‖b m‖ ^ 2 := sq_nonneg _
    have hsq : ‖c m‖ ^ 2 = ‖b m‖ ^ 2 / (m : ℝ) := by
      dsimp [c]
      have hsqrt : Real.sqrt (m : ℝ) > 0 := Real.sqrt_pos.mpr hmpos
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqrt, mul_pow, inv_pow, Real.sq_sqrt hmpos.le, div_eq_mul_inv]
    calc ‖c m‖ ^ 2 = ‖b m‖ ^ 2 / (m : ℝ) := hsq
      _ ≤ ‖b m‖ ^ 2 / Y := div_le_div_of_nonneg_left hbnonneg hYpos hmY
      _ = (1 / Y) * ‖b m‖ ^ 2 := by ring
  have hqC : (q : ℝ) * (C * (1 / Y)) ≤
      (Real.pi + 24 * (1 + Real.log (2 * Y))) / U ^ 2 := by
    have hterm1 : (q : ℝ) * (Real.pi / (Y * U)) ≤ Real.pi / U ^ 2 := by
      have hdiv : (q : ℝ) / (Y * U) ≤ 1 / U ^ 2 := by
        rw [div_le_div_iff₀ (by positivity : 0 < Y * U) (by positivity : 0 < U ^ 2)]
        nlinarith [hqU, hYpos, hU, hqpos]
      calc (q : ℝ) * (Real.pi / (Y * U)) = Real.pi * ((q : ℝ) / (Y * U)) := by
            ring
        _ ≤ Real.pi * (1 / U ^ 2) := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
        _ = Real.pi / U ^ 2 := by ring
    have hqCeq : (q : ℝ) * (C * (1 / Y)) =
        (q : ℝ) * (Real.pi / (Y * U)) +
          24 * (1 + Real.log (2 * Y)) / U ^ 2 := by
      dsimp [C, Kq]
      field_simp [hqpos.ne', hU.ne', hYpos.ne']
      ring
    rw [hqCeq]
    have hrhs : (Real.pi + 24 * (1 + Real.log (2 * Y))) / U ^ 2 =
        Real.pi / U ^ 2 + 24 * (1 + Real.log (2 * Y)) / U ^ 2 := by ring
    rw [hrhs]
    linarith
  have hsumG_nonneg : 0 ≤ ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t := by
    apply Finset.sum_nonneg; intro x hx
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    dsimp [G]
    split_ifs with hu
    · positivity
    · exact le_rfl
  have hphi_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  calc (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-Y)..Y,
        ‖∑ m ∈ J, b m * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (U ^ 2 + t ^ 2))
      = (q.totient : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t := hInt_eq
    _ ≤ (q : ℝ) * (C * ∑ m ∈ J, ‖c m‖ ^ 2) := by
        calc (q.totient : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t
            ≤ (q : ℝ) * ∑ x : ZMod q, ∫ t in (-Y)..Y, G x t :=
              mul_le_mul_of_nonneg_right hphi_le hsumG_nonneg
          _ ≤ (q : ℝ) * (C * ∑ m ∈ J, ‖c m‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le hqpos.le
    _ ≤ (q : ℝ) * (C * ((1 / Y) * (∑ m ∈ J, ‖b m‖ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hqpos.le
        exact mul_le_mul_of_nonneg_left hc_bound hC_nonneg
    _ = ((q : ℝ) * (C * (1 / Y))) * (∑ m ∈ J, ‖b m‖ ^ 2) := by ring
    _ ≤ ((Real.pi + 24 * (1 + Real.log (2 * Y))) / U ^ 2) *
          (∑ m ∈ J, ‖b m‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right hqC
        exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    _ = (Real.pi + 24 * (1 + Real.log (2 * Y))) * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 := by
        ring
private theorem y_rpow_neg_inv_log_z_v7m2q {x ε : ℝ} (hx : 1 < x) :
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
private theorem sum_inv_support_le_v7m2q {Y : ℝ} (hY1 : 1 ≤ Y) {J D : Finset ℕ}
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
    exact sum_inv_multiples_le_v7m2q hY1 (hD1 d hd) hJ
  have hstep5 : (∑ d ∈ D, (1 / (d : ℝ)) * (1 + Real.log (2 * Y))) =
      (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y)) := by
    rw [← Finset.sum_mul]
  exact hstep1.trans (hstep2.trans (hstep3.le.trans (hstep4.trans hstep5.le)))
private theorem support_card_le_v7m2q {Y : ℝ} (hY1 : 1 ≤ Y) {J D : Finset ℕ}
    (hJ : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y)
    (hD1 : ∀ d ∈ D, 1 ≤ d) :
    (((J.filter (fun m => ∃ d ∈ D, d ∣ m)).card : ℕ) : ℝ)
    ≤ 2 * Y * ((∑ d ∈ D, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (2 * Y))) := by
  classical
  let W := J.filter (fun m => ∃ d ∈ D, d ∣ m)
  have hsum := sum_inv_support_le_v7m2q hY1 hJ hD1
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
/-- P0069 pages 43 to 45 and 49. The Möbius remainder after the logarithmic sieve cutoff
satisfies display 5.1 over all nonprincipal characters. The constant is uniform over masks
on the divisors retained below the Lemma 34 cutoff. -/
theorem l30s_G2_nonprincipal_mask
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (keep : ℕ → Prop) [DecidablePred keep],
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter keep,
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  intro A' hA'
  obtain ⟨C0, hC0⟩ := ha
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
  obtain ⟨L0, hL0_ge1, hL0_decay⟩ :=
    exp_decay_ge_power_v7m2q (P := P0 + 1) (A' := A') (c := ε / 4)
      (by linarith) hA' hε4
  have h3pow_pos : 0 < (3 : ℝ) ^ (2 * Kd) := Real.rpow_pos_of_pos (by norm_num) _
  let Csb : ℝ := K ^ 2 * Real.sqrt (12 * Cd * (3 : ℝ) ^ (2 * Kd))
  have hCsb_nonneg : 0 ≤ Csb := by
    dsimp [Csb]
    have hKsq : 0 ≤ K ^ 2 := sq_nonneg K
    have hrad : 0 ≤ 12 * Cd * (3 : ℝ) ^ (2 * Kd) := by positivity
    exact mul_nonneg hKsq (Real.sqrt_nonneg _)
  let Cfin : ℝ := Csb * (Real.pi + 72)
  have hCfin_nonneg : 0 ≤ Cfin := by
    dsimp [Cfin]
    have hpi : 0 ≤ Real.pi + 72 := by linarith [Real.pi_pos]
    exact mul_nonneg hCsb_nonneg hpi
  refine ⟨max Cfin (Real.exp L0), (Real.one_le_exp_iff.mpr (show 0 ≤ L0 by linarith)).trans (le_max_right _ _),
    fun x hx q hq1 hqQ keep _ => ?_⟩
  have hx_exp : Real.exp L0 ≤ x := le_trans (le_max_right _ _) hx
  have hCfin_le : Cfin ≤ max Cfin (Real.exp L0) := le_max_left _ _
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L0) hx_exp
  have hL_ge_L0 : L0 ≤ Real.log x := by
    have hlog := Real.log_le_log (Real.exp_pos L0) hx_exp
    simpa [Real.log_exp] using hlog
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
  · let J : Finset ℕ := rightInterval ε x
    let cut : ℝ := (x ^ (11 / 20 + ε)) ^
      (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
    let sel : ℕ → Finset ℕ := fun m =>
      (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ cut)).filter keep
    let w : ℕ → ℝ := fun m => ∑ n ∈ sel m,
      a x n * (upperRough (m / n) z - Decomp312a.truncatedMobiusWeight (m / n) z y)
    let b : ℕ → ℂ := fun m => (w m : ℂ)
    have hJb : ∀ m ∈ J, Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
      intro m hm
      have h := rightInterval_mem_bounds_v7m2q hYpos hm
      exact ⟨h.2.1, h.2.2⟩
    have hqU : (q : ℝ) * U ≤ Y := by
      dsimp [U]
      have hqR : (q : ℝ) ≠ 0 := hqposR.ne'
      have hQR : (Q : ℝ) ≠ 0 := hQposR.ne'
      have hrew : (q : ℝ) * (Y / ((q : ℝ) * (Q : ℝ))) = Y / (Q : ℝ) := by
        field_simp [hqR, hQR]
      rw [hrew]
      exact div_le_self hYpos.le hQ1R
    have hchar := char_weighted_integral_bound_v7m2q hq1 hY1 hUpos hqU hJb b
    -- bound the coefficient l2 norm
    have hbm_bound : ∀ m ∈ J, |w m| ≤ K * ((m.divisors.card : ℕ) : ℝ) ^ ccoef := by
      intro m hm
      have hmposR : (0 : ℝ) < (m : ℝ) := lt_trans hYpos (hJb m hm).1
      have hmposNat : 0 < m := by exact_mod_cast hmposR
      have hSsub : sel m ⊆ m.divisors := by
        intro n hn
        dsimp [sel] at hn
        simp only [Finset.mem_filter] at hn
        exact hn.1.1
      have hΔ : ∀ n ∈ sel m,
          |upperRough (m / n) z - Decomp312a.truncatedMobiusWeight (m / n) z y|
            ≤ ((m / n).divisors.card : ℝ) := by
        intro n hn
        have hndiv : n ∈ m.divisors := hSsub hn
        have hndvd : n ∣ m := (Nat.mem_divisors.mp hndiv).1
        have hnpos : 0 < n := Nat.pos_of_mem_divisors hndiv
        have hle_nm : n ≤ m := Nat.le_of_dvd hmposNat hndvd
        have hmn_ge1 : 1 ≤ m / n := by
          have := Nat.div_pos hle_nm hnpos
          omega
        exact delta_abs_le_tau_v7m2q (m / n) hmn_ge1 z y
      have hb := coeff_bound_v7m2q (a := a) (B := B) (K := K) (x := x) (z := z) (y := y)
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
        intro k hk; dsimp [sel] at hk; simp only [Finset.mem_filter] at hk; exact hk.1.1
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
      have hΔ0 : upperRough (m / n) z - Decomp312a.truncatedMobiusWeight (m / n) z y = 0 := by
        by_contra hne
        obtain ⟨d, hdmem, hdk⟩ := delta_support_v7m2q hmn_ge1 hy_gt1.le hne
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
      have hPzpos : 0 < Pz := primorialBelow_pos_v7m2q z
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
          _ = (M : ℝ) * EnergyLogC165.harmonicDivisorMoment k M := by
                rw [EnergyLogC165.harmonicDivisorMoment, Finset.mul_sum]
          _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ k) :=
                mul_le_mul_of_nonneg_left (EnergyLogC165.harmonicDivisorMoment_le k M)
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
      have h := sum_inv_D_le_v7m2q hy_gt1 hz_gt1
      have hlogz : Real.log z = L ^ (9 / 10 : ℝ) := by
        dsimp [z]; exact Real.log_exp _
      have hyr := y_rpow_neg_inv_log_z_v7m2q (x := x) (ε := ε) hx_gt1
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
      have hcardW := support_card_le_v7m2q hY1 hJb hD1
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
    have hS_eq : (∑ m ∈ J, ‖b m‖ ^ 2) = ∑ m ∈ W, (w m) ^ 2 := by
      calc (∑ m ∈ J, ‖b m‖ ^ 2) = ∑ m ∈ J, (w m) ^ 2 := by
            apply Finset.sum_congr rfl; intro m hm
            dsimp [b]
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ = ∑ m ∈ W, (w m) ^ 2 :=
            (Finset.sum_subset hWsub (fun m hmJ hmnot => by rw [hzeroW m hmJ hmnot]; ring)).symm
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
            = ∑ m ∈ W, (w m) ^ 2 := hS_eq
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
    have hchar_le := char_weighted_integral_bound_v7m2q hq1 hY1 hUpos hqU hJb b
    have hconst_le : Real.pi + 24 * (1 + Real.log (2 * Y)) ≤ (Real.pi + 72) * (1 + L) := by
      have hpi : Real.pi ≤ Real.pi * (1 + L) := by
        have := Real.pi_pos
        nlinarith [hLge1]
      have h24 : 24 * (1 + Real.log (2 * Y)) ≤ 72 * (1 + L) := by
        have := hlog2Y_le
        nlinarith [hLge1]
      nlinarith [hpi, h24]
    have hlogden : ∀ t : ℝ, ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) =
        U ^ 2 + t ^ 2 := by
      intro t
      dsimp [U, Y, Q]
    have hleaf_rewrite : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        (‖∑ m ∈ rightInterval ε x,
            (((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
              ∑ d ∈ Pz.divisors.filter
                (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
              χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
        = (‖∑ m ∈ J, b m * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2)) := by
      intro χ t
      have hsum_w : ∀ m : ℕ,
          (∑ n ∈ sel m, a x n * (upperRough (m / n) z -
            ∑ d ∈ Pz.divisors.filter
              (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
              (ArithmeticFunction.moebius d : ℝ))) = w m := by
        intro m
        dsimp [w, sel, Pz, Decomp312a.truncatedMobiusWeight, y]
      have hinner : ∑ m ∈ rightInterval ε x,
            (((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
              ∑ d ∈ Pz.divisors.filter
                (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
              χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ m ∈ J, b m * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
        change (∑ m ∈ J, _) = _
        apply Finset.sum_congr rfl; intro m hm
        rw [hsum_w m]
      rw [hinner, hlogden t]
    have hsum_eq_leaf : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
                ∑ d ∈ Pz.divisors.filter
                  (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                  (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ∫ t in (-Y)..Y,
              ‖∑ m ∈ J, b m * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2) := by
      apply Finset.sum_congr rfl; intro χ hχ
      apply intervalIntegral.integral_congr; intro t ht
      exact hleaf_rewrite χ t
    have hsum_le_all : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ∫ t in (-Y)..Y,
              ‖∑ m ∈ J, b m * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2))
        ≤ ∑ χ : DirichletCharacter ℂ q,
            ∫ t in (-Y)..Y,
              ‖∑ m ∈ J, b m * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        exact Finset.mem_univ χ
      · intro χ hχ _
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        exact div_nonneg (sq_nonneg _) (by positivity)
    have hdecay := hL0_decay L hL_ge_L0
    calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (((∑ n ∈ sel m, a x n * (upperRough (m / n) z -
                ∑ d ∈ Pz.divisors.filter
                  (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                  (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ∫ t in (-Y)..Y,
              ‖∑ m ∈ J, b m * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2) := hsum_eq_leaf
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ∫ t in (-Y)..Y,
              ‖∑ m ∈ J, b m * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (U ^ 2 + t ^ 2) := hsum_le_all
      _ ≤ (Real.pi + 24 * (1 + Real.log (2 * Y))) *
            (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2 := hchar_le
      _ ≤ (Real.pi + 72) * (1 + L) *
            (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by
          have hnum_nonneg : 0 ≤ Real.pi + 24 * (1 + Real.log (2 * Y)) := by
            have : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
            linarith [Real.pi_pos]
          have h := mul_le_mul hconst_le hS_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            (by
              have hL1 : 0 ≤ 1 + L := by linarith
              have h1 : 0 ≤ (Real.pi + 72) * (1 + L) := by positivity
              exact h1)
          have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / U ^ 2 by positivity)
          calc (Real.pi + 24 * (1 + Real.log (2 * Y))) * (∑ m ∈ J, ‖b m‖ ^ 2) / U ^ 2
              = (Real.pi + 24 * (1 + Real.log (2 * Y))) * (∑ m ∈ J, ‖b m‖ ^ 2) * (1 / U ^ 2) := by ring
            _ ≤ ((Real.pi + 72) * (1 + L)) *
                  (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) * (1 / U ^ 2) := h'
            _ = (Real.pi + 72) * (1 + L) *
                  (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by ring
      _ = Cfin * Y * ((1 + L) ^ (P0 + 1) * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by
          have hpow : (1 + L) * (1 + L) ^ P0 = (1 + L) ^ (P0 + 1) := by
            calc (1 + L) * (1 + L) ^ P0 = (1 + L) ^ (1 : ℝ) * (1 + L) ^ P0 := by rw [Real.rpow_one]
              _ = (1 + L) ^ (1 + P0) := (Real.rpow_add (by linarith : (0 : ℝ) < 1 + L) 1 P0).symm
              _ = (1 + L) ^ (P0 + 1) := by congr 1; ring
          dsimp [Cfin]
          calc (Real.pi + 72) * (1 + L) * (Csb * Y * (1 + L) ^ P0 * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2
              = (Real.pi + 72) * Csb * Y * ((1 + L) * (1 + L) ^ P0) * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) / U ^ 2 := by ring
            _ = (Real.pi + 72) * Csb * Y * ((1 + L) ^ (P0 + 1)) * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) / U ^ 2 := by rw [hpow]
            _ = Csb * (Real.pi + 72) * Y * ((1 + L) ^ (P0 + 1) * Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by ring
      _ ≤ Cfin * Y * L ^ (-A') / U ^ 2 := by
          have hYnn : 0 ≤ Y := hYpos.le
          have hCnn : 0 ≤ Cfin := hCfin_nonneg
          have hU2 : 0 < U ^ 2 := pow_pos hUpos 2
          have hdecay' : (1 + L) ^ (P0 + 1) *
              Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ)) ≤ L ^ (-A') := hdecay
          have h := mul_le_mul_of_nonneg_left hdecay'
            (mul_nonneg hCnn hYnn)
          calc Cfin * Y * ((1 + L) ^ (P0 + 1) *
                Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2
              = (Cfin * Y) * ((1 + L) ^ (P0 + 1) *
                  Real.exp (-(ε / 4) * L ^ (1 / 10 : ℝ))) / U ^ 2 := by ring
            _ ≤ (Cfin * Y) * L ^ (-A') / U ^ 2 :=
                div_le_div_of_nonneg_right h hU2.le
      _ ≤ max Cfin (Real.exp L0) * (x ^ (11 / 20 + ε) /
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
          have hden : (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) = U := by
            dsimp [U, Y, Q]
          rw [hden]
          have hLneg : 0 ≤ L ^ (-A') := Real.rpow_nonneg hLpos'.le _
          calc Cfin * Y * L ^ (-A') / U ^ 2
              = Cfin * (Y / U ^ 2) * L ^ (-A') := by
                field_simp [hUpos.ne']
            _ ≤ max Cfin (Real.exp L0) * (Y / U ^ 2) * L ^ (-A') := by
                apply mul_le_mul_of_nonneg_right _ hLneg
                exact mul_le_mul_of_nonneg_right hCfin_le (by positivity)

set_option maxHeartbeats 1600000 in
/-- P0069 pages 43 to 45. The Möbius remainder of a dyadic divisor block
satisfies display 5.1 after any fixed decidable filter on the divisors. -/
theorem l30s_G2_filtered_block
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (P : ℕ → Prop) [DecidablePred P] :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter P,
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  refine ⟨fun _ _ _ _ => ∅, fun A _ A' hA' => ?_⟩
  obtain ⟨C, hC1, hC⟩ := l30s_G2_nonprincipal_mask hε hε8 a ha A' hA'
  refine ⟨C, fun x hx j q hq1 hqQ => ?_⟩
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hC1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Real.log_nonneg (hC1.trans hx)) _)
  · simpa only [Finset.sdiff_empty, Finset.filter_filter, and_assoc] using
      hC x hx q hq1 hqQ (fun n => Nat.log 2 n = j ∧ P n)

set_option maxHeartbeats 1600000 in
private theorem g2_piece_general_v7m2q
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (P : ℕ → Prop) [DecidablePred P] :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter P,
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  refine ⟨fun _ _ _ _ => ∅, fun A _ A' hA' => ?_⟩
  obtain ⟨C, hC1, hC⟩ := l30s_G2_nonprincipal_mask hε hε8 a ha A' hA'
  refine ⟨C, fun x hx j q hq1 hqQ => ?_⟩
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hC1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Real.log_nonneg (hC1.trans hx)) _)
  · simpa only [Finset.sdiff_empty, Finset.filter_filter, and_assoc] using
      hC x hx q hq1 hqQ (fun n => Nat.log 2 n = j ∧ P n)

/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the even half of the one dyadic block G2 coefficient sum, meaning only the divisor terms with n even are kept. -/
theorem l30s_G2_even_piece (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ => n % 2 = 0),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact g2_piece_general_v7m2q h4 h9 hε hε8 a ha (fun n : ℕ => n % 2 = 0)
/-- LEAF: the display 5.1 weighted integral estimate with the exceptional set cardinality bound for the odd half of the one dyadic block G2 coefficient sum, meaning only the divisor terms with n odd are kept. -/
theorem l30s_G2_odd_piece (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  exact g2_piece_general_v7m2q h4 h9 hε hε8 a ha (fun n : ℕ => ¬ (n % 2 = 0))
theorem l30s_G2_block_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j),
                  a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'):= by
  obtain ⟨E0, hE0⟩ := l30s_G2_even_piece h4 h9 hε hε8 a ha
  obtain ⟨E1, hE1⟩ := l30s_G2_odd_piece h4 h9 hε hε8 a ha
  refine l30s_sumU (ε := ε) (κ := ℕ) (ι := Fin 2) 1 (fun _ => Finset.univ)
    (fun j i x m => ∑ n ∈ (((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j))).filter (fun n : ℕ =>
          if i = 0 then n % 2 = 0 else ¬ (n % 2 = 0)), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
                  ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                      (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ x ^ (ε / 2)),
                    (ArithmeticFunction.moebius d : ℝ)))
    (fun j x m => ∑ n ∈ ((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j)), a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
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
    exact (Finset.sum_filter_add_sum_filter_not ((m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j)) (fun n : ℕ => n % 2 = 0) (fun n => a x n * (upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) -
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
