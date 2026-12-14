import LeanLab.Teravainen2016.GT42SmallSet1122d
import LeanLab.Teravainen2016.RestrictionFareyKernel

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016

private theorem small_squarefree_dvd_W {J w q : ℕ} (hJ : 1 ≤ J) (hq : Squarefree q) (hqw : q ≤ w) :
    (q : ℤ) ∣ WW J w := by
  have hprod : (∏ p ∈ q.primeFactors, (p:ℤ)) = q := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  rw [← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
      (fun hd => hab (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hb)).mp hd).resolve_left (Nat.prime_of_mem_primeFactors ha).ne_one)))
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      obtain ⟨c,hc⟩ := two_pow_dvd_Wmod (Sw w) hJ
      exact ⟨c,by simpa [WW] using hc⟩
    by_cases h3 : p = 3
    · subst p
      obtain ⟨c,hc⟩ := dvd27_Wmod J (Sw w)
      exact ⟨9*c,by change Wmod J (Sw w) = _; rw [hc]; ring⟩
    apply dvd_Wmod_of_mem
    simp only [Sw,mem_filter,mem_Icc]
    exact ⟨⟨by have := hpp.two_le; have h4 : p ≠ 4 := by rintro rfl; norm_num at hpp
               omega, (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hqw⟩,hpp⟩

/-- The Fourier coefficients of the uncapped majorant approximate those of the
constant function. Green and Tao, Lemma 6.1, pages 165 to 166. -/
theorem enveloping_fourier_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ M : ℕ, 1 ≤ M → ∀ ξ < M,
        ‖fhat M (envelopingBeta w (WW J w) b M) ξ - (if ξ = 0 then 1 else 0)‖ ≤
          K*((w:ℝ)^(-(1:ℝ)/2) + (M:ℝ)^(-(1:ℝ)/5)) := by
  obtain ⟨D,hD,H⟩ := paper_enveloping_fourier_decay_input
  let s : ℝ := 1/2
  have hs : 0 < s := by norm_num [s]
  refine ⟨3*D s,by linarith [hD s hs],?_⟩
  intro J w hJ hw b hb hbW ham M hM ξ hξ
  have hw1 : 1 ≤ w := by have := hw.trans' (show (1:ℝ) ≤ wBig by unfold wBig; exact Real.one_le_rpow (by norm_num) (by positivity)); exact_mod_cast this
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  let Q := ⌊(M:ℝ)^((1:ℝ)/5)⌋₊
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM1 (by norm_num : 0 ≤ (1:ℝ)/5))
  let F (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
  let U (q a : ℕ) := (M:ℂ)⁻¹ * ∑ n ∈ range M,
    eC (-((a:ℝ)*(if n=0 then M else n)/q)) * eC ((-(ξ:ℝ))*n/M)
  obtain ⟨v,hv1,hvzero,hv,hex⟩ := H J w hJ hw b hb hbW ham M hM
  let S (q : ℕ) := ∑ a ∈ F q, v q a * U q a
  have heq : fhat M (envelopingBeta w (WW J w) b M) ξ = ∑ q ∈ Icc 1 Q, S q := by
    unfold fhat
    rw [mul_sum]
    calc _ = ∑ n ∈ range M, ∑ q ∈ Icc 1 Q, ∑ a ∈ F q,
        (M:ℂ)⁻¹ * (v q a*eC (-((a:ℝ)*(if n=0 then M else n)/q))*eC ((-(ξ:ℝ))*n/M)) := by
          apply sum_congr rfl; intro n hn
          rw [hex n (mem_range.mp hn)]
          simp only [Q,F,sum_mul,mul_sum,neg_mul,neg_div]
         _ = ∑ q ∈ Icc 1 Q, ∑ n ∈ range M, ∑ a ∈ F q, _ := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro q hq
           rw [sum_comm]
           apply sum_congr rfl; intro a ha
           simp only [U,mul_sum]
           apply sum_congr rfl; intro n hn
           ring
  have hOne : S 1 = if ξ=0 then 1 else 0 := by
    have he (n:ℕ) : (-(ξ:ℝ))*n/M = (n:ℝ)*((-(ξ:ℤ):ℤ):ℝ)/M := by push_cast; ring
    have he0 : eC 0 = 1 := by simp [eC]
    have hF : F 1 = {0} := by decide
    simp only [S,hF,sum_singleton,hv1,one_mul,U,Nat.cast_zero,zero_mul,zero_div,neg_zero,he0]
    simp_rw [he]
    rw [lss_orth M (by omega)]
    simp only [dvd_neg,Int.natCast_dvd_natCast]
    by_cases hz : ξ = 0
    · simp [hz,show (M:ℂ) ≠ 0 by exact_mod_cast (show M ≠ 0 by omega)]
    · have hnd : ¬ M ∣ ξ := fun h => hξ.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      simp [hz,hnd]
  have hdis : Disjoint (Icc 1 (min w Q)) (Ioc w Q) := disjoint_left.mpr fun q h1 h2 =>
    (not_lt_of_ge ((mem_Icc.mp h1).2.trans (min_le_left _ _))) (mem_Ioc.mp h2).1
  have hsplit : Icc 1 Q = Icc 1 (min w Q) ∪ Ioc w Q := by ext q; simp; omega
  have hone : ∑ q ∈ Icc 1 (min w Q), S q = S 1 := by
    apply sum_eq_single 1
    · intro q hq hn
      apply sum_eq_zero; intro a _
      have hqw := (mem_Icc.mp hq).2.trans (min_le_left _ _)
      rw [hvzero q a (by by_cases h : Squarefree q; exact Or.inr (small_squarefree_dvd_W (by omega) h hqw); exact Or.inl h) hn,zero_mul]
    · intro hn; exact (hn (mem_Icc.mpr ⟨le_rfl,le_min hw1 hQ⟩)).elim
  rw [heq,hsplit,sum_union hdis,hone,hOne,add_sub_cancel_left]
  let T (q a : ℕ) := 1/max 1 (2*M*LeanLab.PNTPort.LargeSieve.dist0 ((-(ξ:ℝ))/M-a/q))
  have hterms q (hq : q ∈ Ioc w Q) a (ha : a ∈ F q) :
      ‖v q a*U q a‖ ≤ D s*((q:ℝ)^(s-1)*T q a + 2/M) := by
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hwq := hv s hs q hq1 a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
    have hU := GT42SmallSet1122d.kernel_pointwise M q a hM hq1 (-(ξ:ℝ))
    change ‖U q a‖ ≤ T q a+2/M at hU
    have hqw : (q:ℝ)^(s-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1) (by norm_num [s])
    rw [norm_mul]
    calc _ ≤ _ := mul_le_mul hwq hU (norm_nonneg _) (mul_nonneg (hD s hs).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hqw (show 0 ≤ D s*(2/M) by have := hD s hs; positivity)]
  have hfrac := large_denominator_kernel M Q w hM hQ hw1 s ((-(ξ:ℝ))/M) (by norm_num [s])
  have hcount : ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, (2/(M:ℝ)) ≤ (Q:ℝ)^2*(2/M) := by
    calc _ ≤ ∑ _q ∈ Ioc w Q, (Q:ℝ)*(2/M) := by
              apply sum_le_sum; intro q hq
              simp only [sum_const,nsmul_eq_mul]
              gcongr
              exact_mod_cast ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Ioc.mp hq).2
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
           have h : ((Q-w:ℕ):ℝ) ≤ Q := by exact_mod_cast Nat.sub_le Q w
           nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (Q:ℝ)*(2/M) by positivity)]
  have hQf : (Q:ℝ) ≤ (M:ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
  have hQt (k : ℕ) (hk : k ≤ 4) : (Q:ℝ)^k/M ≤ (M:ℝ)^(-(1:ℝ)/5) := by
    rw [div_le_iff₀ hM0] 
    calc (Q:ℝ)^k ≤ ((M:ℝ)^((1:ℝ)/5))^k := pow_le_pow_left₀ (by positivity) hQf _
         _ = (M:ℝ)^((1:ℝ)/5*k) := by rw [Real.rpow_mul hM0.le,Real.rpow_natCast]
         _ ≤ (M:ℝ)^(-(1:ℝ)/5)*(M:ℝ) := by
           rw [← Real.rpow_add_one hM0.ne']
           apply Real.rpow_le_rpow_of_exponent_le hM1
           have : (k:ℝ) ≤ 4 := by exact_mod_cast hk
           linarith
  have hD0 := (hD s hs).le
  calc _ ≤ _ := norm_sum_le _ _
       _ ≤ ∑ q ∈ Ioc w Q, ∑ a ∈ F q, ‖v q a*U q a‖ := sum_le_sum fun q _ => norm_sum_le _ _
       _ ≤ _ := sum_le_sum fun q hq => sum_le_sum fun a ha => hterms q hq a ha
       _ = D s*((∑ q ∈ Ioc w Q, ∑ a ∈ F q, (q:ℝ)^(s-1)*T q a)+ ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, 2/(M:ℝ)) := by
           simp only [← mul_sum,sum_add_distrib]
       _ ≤ D s*((w:ℝ)^(s-1)+(Q:ℝ)^4/M+(Q:ℝ)^2*(2/M)) :=
         mul_le_mul_of_nonneg_left (add_le_add hfrac hcount) hD0
       _ ≤ _ := by
         have hws : s-1 = -(1:ℝ)/2 := by norm_num [s]
         rw [hws]
         have h4 := hQt 4 le_rfl
         have h2 := hQt 2 (by decide)
         have hwpos := Real.rpow_nonneg (Nat.cast_nonneg w) (-(1:ℝ)/2)
         have he : (Q:ℝ)^2*(2/M) = 2*((Q:ℝ)^2/M) := by ring
         rw [he]
         calc _ ≤ D s*((w:ℝ)^(-(1:ℝ)/2)+(M:ℝ)^(-(1:ℝ)/5)+2*(M:ℝ)^(-(1:ℝ)/5)) := by gcongr
              _ ≤ _ := by nlinarith [mul_nonneg hD0 hwpos]

#print axioms enveloping_fourier_uniform
end LeanLab.Teravainen2016
