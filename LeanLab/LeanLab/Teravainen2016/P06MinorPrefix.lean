/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, page 41, reduction to display 10.11.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06SemilinearMinor
import Mathlib.NumberTheory.Chebyshev

open Finset
open scoped ArithmeticFunction Chebyshev
open ArithmeticFunction

namespace LeanLab.Teravainen2016.P06

private theorem p06_proper_power_mass_le (T : ℕ) (hT : 2 ≤ T) :
    ∑ t ∈ (Ioc 1 T).filter (fun t : ℕ => ¬ t.Prime), Λ t / Real.log t
      ≤ 2 * Real.sqrt T * Real.log T / Real.log 2 := by
  classical
  calc
    _ ≤ ∑ t ∈ (Ioc 1 T).filter (fun t : ℕ => ¬ t.Prime), Λ t / Real.log 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht₂ : 2 ≤ t := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by exact_mod_cast ht₂))
    _ ≤ ∑ t ∈ (Ioc 0 T).filter (fun t : ℕ => ¬ t.Prime), Λ t / Real.log 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => by positivity)
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ht ⊢
      exact ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    _ = (ψ T - θ T) / Real.log 2 := by
      rw [← sum_div, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      simp
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (Chebyshev.psi_sub_theta_le (by exact_mod_cast
        (show 1 ≤ T by omega))) (Real.log_pos (by norm_num)).le

/-- Chebyshev's proper prime power bound controls replacement of the prime indicator. -/
theorem prime_sum_sub_vonMangoldt_norm_le (S : Finset ℕ) (t : ℕ → ℕ) (u : ℕ → ℂ)
    (T : ℕ) (hT : 2 ≤ T) (hinj : Set.InjOn t (S : Set ℕ))
    (ht : ∀ n ∈ S, 2 ≤ t n ∧ t n ≤ T) (hu : ∀ n ∈ S, ‖u n‖ ≤ 1) :
    ‖(∑ n ∈ S.filter (fun n => (t n).Prime), u n) -
        ∑ n ∈ S, (↑(Λ (t n) / Real.log (t n)) : ℂ) * u n‖
      ≤ 2 * Real.sqrt T * Real.log T / Real.log 2 := by
  classical
  let w : ℕ → ℝ := fun j => Λ j / Real.log j
  let P := S.filter fun n => ¬ (t n).Prime
  have hsplit :
      (∑ n ∈ S.filter (fun n => (t n).Prime), u n) -
        ∑ n ∈ S, (↑(w (t n)) : ℂ) * u n =
        -(∑ n ∈ P, (↑(w (t n)) : ℂ) * u n) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => (t n).Prime)
      (fun n => (↑(w (t n)) : ℂ) * u n)]
    have heq :
        ∑ n ∈ S.filter (fun n => (t n).Prime), (↑(w (t n)) : ℂ) * u n =
          ∑ n ∈ S.filter (fun n => (t n).Prime), u n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp := (Finset.mem_filter.mp hn).2
      have hlog : Real.log (t n) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp [w, vonMangoldt_apply_prime hp, hlog]
    rw [heq]
    abel
  change ‖(∑ n ∈ _ , u n) - ∑ n ∈ S, (↑(w (t n)) : ℂ) * u n‖ ≤ _
  rw [hsplit, norm_neg]
  have hnonneg (n : ℕ) (hn : n ∈ P) : 0 ≤ w (t n) := by
    have htwo := (ht n (Finset.mem_filter.mp hn).1).1
    exact div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ t n by omega)))
  calc
    _ ≤ ∑ n ∈ P, ‖(↑(w (t n)) : ℂ) * u n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ P, w (t n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg n hn)]
      exact mul_le_of_le_one_right (hnonneg n hn) (hu n (Finset.mem_filter.mp hn).1)
    _ = ∑ j ∈ P.image t, w j := by
      rw [Finset.sum_image]
      exact hinj.mono (by exact_mod_cast Finset.filter_subset _ _)
    _ ≤ ∑ j ∈ (Ioc 1 T).filter (fun j : ℕ => ¬ j.Prime), w j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => ?_)
      · intro j hj
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        have hmem := Finset.mem_filter.mp hn
        obtain ⟨htwo, hle⟩ := ht n hmem.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htwo, hle⟩, hmem.2⟩
      · have hj₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).1
        exact div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast
          (show 1 ≤ j by omega)))
    _ ≤ _ := p06_proper_power_mass_le T hT

/-- Common prefixes suffice for partial summation before taking the modulus average. -/
theorem sum_norm_weighted_range_le (D : Finset ℕ) (N : ℕ)
    (g : ℕ → ℝ) (f : ℕ → ℕ → ℂ) (A : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hmono : Antitone g)
    (hprefix : ∀ j ≤ N, ∑ d ∈ D, ‖∑ i ∈ range j, f d i‖ ≤ A) :
    ∑ d ∈ D, ‖∑ i ∈ range N, (↑(g i) : ℂ) * f d i‖ ≤ g 0 * A := by
  let P (d j : ℕ) := ∑ i ∈ range j, f d i
  let B (i : ℕ) := g i - g (i + 1)
  have hB : ∀ i : ℕ, 0 ≤ B i := fun i => sub_nonneg.mpr (hmono (Nat.le_succ i))
  have hpoint (d : ℕ) :
      ‖∑ i ∈ range N, (↑(g i) : ℂ) * f d i‖
        ≤ g (N - 1) * ‖P d N‖ + ∑ i ∈ range (N - 1), B i * ‖P d (i + 1)‖ := by
    have hparts := Finset.sum_range_by_parts (fun i => (↑(g i) : ℂ)) (f d) N
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    change ‖(↑(g (N - 1)) : ℂ) * P d N -
        ∑ i ∈ range (N - 1), ((↑(g (i + 1)) : ℂ) - ↑(g i)) * P d (i + 1)‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg _)]
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hmono (Nat.le_succ i))), neg_sub]
  calc
    _ ≤ ∑ d ∈ D, (g (N - 1) * ‖P d N‖ + ∑ i ∈ range (N - 1), B i * ‖P d (i + 1)‖) :=
      Finset.sum_le_sum fun d _ => hpoint d
    _ = g (N - 1) * (∑ d ∈ D, ‖P d N‖) +
        ∑ i ∈ range (N - 1), B i * (∑ d ∈ D, ‖P d (i + 1)‖) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ g (N - 1) * A + ∑ i ∈ range (N - 1), B i * A := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hg _)) ?_
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hprefix _ ?_) (hB _)
      have := Finset.mem_range.mp hi
      omega
    _ = _ := by
      rw [← Finset.sum_mul, show (∑ i ∈ range (N - 1), B i) = g 0 - g (N - 1)
        from Finset.sum_range_sub' g (N - 1)]
      ring

/-- An increasing nonnegative weight, such as the logarithm in the
first Vaughan term, is controlled by the same common prefix bound. -/
theorem sum_norm_monotone_weighted_range_le (D : Finset ℕ) (N : ℕ)
    (g : ℕ → ℝ) (f : ℕ → ℕ → ℂ) (A : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hmono : Monotone g)
    (hprefix : ∀ j ≤ N, ∑ d ∈ D, ‖∑ i ∈ range j, f d i‖ ≤ A) :
    ∑ d ∈ D, ‖∑ i ∈ range N, (↑(g i) : ℂ) * f d i‖ ≤ (2 * g (N - 1) - g 0) * A := by
  let c := g (N - 1)
  let w (i : ℕ) := c - g (min i (N - 1))
  have hc : 0 ≤ c := hg _
  have hw (i : ℕ) : 0 ≤ w i := sub_nonneg.mpr (hmono (min_le_right _ _))
  have hwm : Antitone w := fun i j hij => sub_le_sub_left (hmono (min_le_min_right _ hij)) _
  have he (d : ℕ) : (∑ i ∈ range N, (↑(g i) : ℂ) * f d i) =
      (↑c : ℂ) * (∑ i ∈ range N, f d i) - ∑ i ∈ range N, (↑(w i) : ℂ) * f d i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N - 1 := by have := mem_range.mp hi; omega
    simp only [w, min_eq_left hiN, Complex.ofReal_sub]
    ring
  calc
    _ ≤ ∑ d ∈ D, (c * ‖∑ i ∈ range N, f d i‖ + ‖∑ i ∈ range N, (↑(w i) : ℂ) * f d i‖) := by
      refine sum_le_sum fun d _ => ?_
      rw [he]
      have h := norm_sub_le ((↑c : ℂ) * (∑ i ∈ range N, f d i))
        (∑ i ∈ range N, (↑(w i) : ℂ) * f d i)
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc] using h
    _ = c * (∑ d ∈ D, ‖∑ i ∈ range N, f d i‖) +
        ∑ d ∈ D, ‖∑ i ∈ range N, (↑(w i) : ℂ) * f d i‖ := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ c * A + w 0 * A := add_le_add (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hg _))
      (sum_norm_weighted_range_le D N w f A hw hwm hprefix)
    _ = _ := by simp only [w, zero_min, c]; ring

/-- A common endpoint prefix of the prime term with the von Mangoldt weight. -/
noncomputable def semArcMangoldtPrefix (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (d j : ℕ) : ℂ :=
  ∑ n ∈ (Ico X (X + j)).filter (fun n : ℕ => (d : ℤ) ∣ K * (n : ℤ) + b - 1),
    (↑(Λ (K * (n : ℤ) + b).toNat) : ℂ) * u n

/-- CONDITIONAL on the supplied common endpoint bound. The remaining error comes from proper prime powers. -/
theorem semArcPrime_le_of_prefixes (D : Finset ℕ) {K b : ℤ} {X T : ℕ}
    (hK : 0 < K) (hb : 0 ≤ b) (hX : 2 ≤ X) (hT : 2 ≤ T)
    (ht : ∀ n ∈ win X, (K * (n : ℤ) + b).toNat ≤ T) (u : ℕ → ℂ)
    (hu : ∀ n ∈ win X, ‖u n‖ ≤ 1) (A : ℝ)
    (hprefix : ∀ j ≤ X, ∑ d ∈ D, ‖semArcMangoldtPrefix K b X u d j‖ ≤ A) :
    ∑ d ∈ D, ‖semArcPrime K b X u d‖ ≤
      A / Real.log (K * (X : ℤ) + b).toNat +
        (D.card : ℝ) * (2 * Real.sqrt T * Real.log T / Real.log 2) := by
  let t (n : ℕ) := (K * (n : ℤ) + b).toNat
  let eligible (d n : ℕ) : Prop := (d : ℤ) ∣ K * (n : ℤ) + b - 1
  let G (d : ℕ) : ℂ :=
    ∑ n ∈ (win X).filter (eligible d), (↑(Λ (t n) / Real.log (t n)) : ℂ) * u n
  let E := 2 * Real.sqrt T * Real.log T / Real.log 2
  have hnonneg (n : ℕ) : 0 ≤ K * (n : ℤ) + b := by positivity
  have ht_int (n : ℕ) : (t n : ℤ) = K * (n : ℤ) + b := Int.toNat_of_nonneg (hnonneg n)
  have htn (n : ℕ) : n ≤ t n := by
    have hK1 : 1 ≤ K := by omega
    have hm := mul_le_mul_of_nonneg_right hK1 (Int.natCast_nonneg n)
    exact_mod_cast (show (n : ℤ) ≤ (t n : ℤ) by rw [ht_int]; omega)
  have htmono : StrictMono t := by
    intro m n hmn
    have hmnZ : (m : ℤ) < n := by exact_mod_cast hmn
    exact_mod_cast (show (t m : ℤ) < (t n : ℤ) by
      rw [ht_int, ht_int]
      exact add_lt_add_left (mul_lt_mul_of_pos_left hmnZ hK) b)
  let g (i : ℕ) := 1 / Real.log (t (X + i))
  let f (d i : ℕ) : ℂ :=
    if eligible d (X + i) then (↑(Λ (t (X + i))) : ℂ) * u (X + i) else 0
  have hlog (i : ℕ) : 0 < Real.log (t (X + i)) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < t (X + i) by have := htn (X + i); omega)
  have hweight_nonneg (i : ℕ) : 0 ≤ g i := (one_div_pos.mpr (hlog i)).le
  have hweight_anti : Antitone g := by
    intro i j hij
    refine one_div_le_one_div_of_le (hlog i) (Real.log_le_log ?_ ?_)
    · exact_mod_cast (show 0 < t (X + i) by have := htn (X + i); omega)
    · exact_mod_cast htmono.monotone (Nat.add_le_add_left hij X)
  have hpref (d j : ℕ) : ∑ i ∈ range j, f d i = semArcMangoldtPrefix K b X u d j := by
    unfold semArcMangoldtPrefix
    rw [Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hG (d : ℕ) : (∑ i ∈ range X, (↑(g i) : ℂ) * f d i) = G d := by
    unfold G win
    rw [Finset.sum_filter, Finset.sum_Ico_eq_sum_range, show 2 * X - X = X by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (↑(g i) : ℂ) * f d i =
      if eligible d (X + i) then (↑(Λ (t (X + i)) / Real.log (t (X + i))) : ℂ) * u (X + i)
      else 0
    by_cases hi : eligible d (X + i)
    · simp only [g, f, ite_eq_left hi, div_eq_mul_inv, one_mul, Complex.ofReal_mul]
      ring
    · simp only [f, ite_eq_right hi, mul_zero]
  have hmass : ∑ d ∈ D, ‖G d‖ ≤ A / Real.log (t X) := by
    have h := sum_norm_weighted_range_le D X g f A hweight_nonneg hweight_anti
      (fun j hj => by simpa only [hpref] using hprefix j hj)
    rw [show (∑ d ∈ D, ‖∑ i ∈ range X, (↑(g i) : ℂ) * f d i‖) =
      ∑ d ∈ D, ‖G d‖ from Finset.sum_congr rfl fun d _ => congrArg norm (hG d)] at h
    simpa only [g, Nat.add_zero, one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have herror (d : ℕ) : ‖semArcPrime K b X u d - G d‖ ≤ E := by
    have h := prime_sum_sub_vonMangoldt_norm_le ((win X).filter (eligible d)) t u T hT
      htmono.injective.injOn
      (fun n hn => by
        have hm := (Finset.mem_filter.mp hn).1
        have hlow := (Finset.mem_Ico.mp hm).1
        exact ⟨hX.trans (hlow.trans (htn n)), ht n hm⟩)
      (fun n hn => hu n (Finset.mem_filter.mp hn).1)
    simpa only [semArcPrime, G, t, eligible, Finset.filter_filter, and_comm] using h
  calc
    _ ≤ ∑ d ∈ D, (‖G d‖ + E) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have h := norm_add_le (G d) (semArcPrime K b X u d - G d)
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add le_rfl (herror d))
    _ = (∑ d ∈ D, ‖G d‖) + (D.card : ℝ) * E := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add hmass le_rfl

end LeanLab.Teravainen2016.P06
