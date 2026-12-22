import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree

/-!
Montgomery and Vaughan 1975, Lemma 5.5, page 360.
The finite squarefree sum in display 5.5 and the Euler product below it.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset

/-- The finite sum of the squarefree weights in Montgomery and Vaughan Lemma 5.5.
This is the statement of the lab's lem55_ksum. -/
theorem lem55_ksum_exact : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ m : ℤ, m ≠ 0 → ∀ N : ℕ,
    ∑ q ∈ Icc 1 N, (if r ∣ q then
        (if Nat.Coprime (q / r) r ∧ Squarefree (q / r) then
          1 / (((q / r).totient : ℝ) * (((q / r) / Nat.gcd (q / r) m.natAbs).totient : ℝ))
        else 0) else 0) ≤
      C * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  let u : ℕ → ℝ := fun p => (((p : ℝ) - 1) ^ 2)⁻¹
  have hu : Summable u := by
    simpa only [u, ← sub_eq_add_neg, Real.rpow_two, sq_abs, one_div] using
      (Real.summable_one_div_nat_add_rpow (-1) 2).mpr (by norm_num)
  refine ⟨Real.exp (∑' p, u p), Real.exp_pos _, fun r hr m hm N => ?_⟩
  have hm₀ : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  let s := (Icc 1 N).filter (fun q => r ∣ q ∧ Nat.Coprime (q / r) r ∧ Squarefree (q / r))
  let t := (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r)
  let w : ℕ → ℝ := fun p => if p ∣ m.natAbs then ((p : ℝ) - 1)⁻¹ else u p
  let f : ℕ → ℝ := fun q =>
    1 / (((q / r).totient : ℝ) * (((q / r) / Nat.gcd (q / r) m.natAbs).totient : ℝ))
  have hw (p : ℕ) (hp : p ∈ t) : 0 ≤ w p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    dsimp [w, u]
    split
    · exact inv_nonneg.mpr (by linarith)
    · positivity
  have hfilter : (∑ q ∈ s, f q) =
      ∑ q ∈ Icc 1 N, (if r ∣ q then
        (if Nat.Coprime (q / r) r ∧ Squarefree (q / r) then f q else 0) else 0) := by
    rw [show s = (_ : Finset ℕ).filter _ from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases h₁ : r ∣ q <;> by_cases h₂ : Nat.Coprime (q / r) r ∧ Squarefree (q / r) <;>
      simp [h₁, h₂]
  have hφ (n : ℕ) (hn : Squarefree n) :
      (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h := Nat.totient_eq_div_primeFactors_mul n
    rw [Nat.prod_primeFactors_of_squarefree hn, Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul] at h
    rw [h]
    push_cast
    exact Finset.prod_congr (M := ℝ) rfl (fun p hp => by
      simpa using (Nat.cast_sub (R := ℝ) (Nat.pos_of_mem_primeFactors hp)))
  have hweight (q : ℕ) (hq : q ∈ s) : f q = ∏ p ∈ (q / r).primeFactors, w p := by
    let k := q / r
    have hk : Squarefree k := (mem_filter.mp hq).2.2.2
    have hdvd : k / k.gcd m.natAbs ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hk' : Squarefree (k / k.gcd m.natAbs) := hk.squarefree_of_dvd hdvd
    have hsf : (k / k.gcd m.natAbs).primeFactors =
        k.primeFactors.filter (fun p => ¬ p ∣ m.natAbs) := by
      rw [Nat.primeFactors_div_gcd hk hm₀]
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hm⟩
        exact ⟨hp, fun hdiv => hm (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, hdiv, hm₀⟩)⟩
      · rintro ⟨hp, hm⟩
        exact ⟨hp, fun hmem => hm (Nat.dvd_of_mem_primeFactors hmem)⟩
    change 1 / ((k.totient : ℝ) * ((k / k.gcd m.natAbs).totient : ℝ)) = _
    rw [hφ k hk, hφ _ hk', hsf, one_div, mul_inv]
    calc
      _ = (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹) *
          ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ m.natAbs), ((p : ℝ) - 1)⁻¹ :=
        congrArg₂ (· * ·)
          (Finset.prod_inv_distrib (s := k.primeFactors) (fun p => (p : ℝ) - 1)).symm
          (Finset.prod_inv_distrib (s := k.primeFactors.filter _) (fun p => (p : ℝ) - 1)).symm
      _ = _ := by
        rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        by_cases h : p ∣ m.natAbs <;> simp [w, u, h, pow_two]
  have himg : s.image (fun q => (q / r).primeFactors) ⊆ t.powerset := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    rw [mem_powerset]
    intro p hp
    obtain ⟨hqR, hqr, hcop, _⟩ := mem_filter.mp hq
    have hqN := (mem_Icc.mp hqR).2
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hqdiv : 0 < q / r := Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hp).2.2)
    have hpN : p ≤ N := ((Nat.le_of_dvd hqdiv hpd).trans (Nat.div_le_self _ _)).trans hqN
    have hnpr : ¬ p ∣ r := by
      intro hpr
      have hdiv := Nat.dvd_gcd hpd hpr
      rw [hcop.gcd_eq_one] at hdiv
      exact hprime.not_dvd_one hdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le, hpN⟩, hprime, hnpr⟩
  have hinj : Set.InjOn (fun q : ℕ => (q / r).primeFactors) (↑s : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨_, hdiv₁, _, hs₁⟩ := mem_filter.mp hq₁
    obtain ⟨_, hdiv₂, _, hs₂⟩ := mem_filter.mp hq₂
    change (q₁ / r).primeFactors = (q₂ / r).primeFactors at heq
    have hk : q₁ / r = q₂ / r := by
      rw [← Nat.prod_primeFactors_of_squarefree hs₁, ← Nat.prod_primeFactors_of_squarefree hs₂, heq]
    calc
      q₁ = r * (q₁ / r) := (Nat.mul_div_cancel' hdiv₁).symm
      _ = r * (q₂ / r) := congrArg (r * ·) hk
      _ = q₂ := Nat.mul_div_cancel' hdiv₂
  have hsum : (∑ q ∈ s, f q) ≤ ∏ p ∈ t, (1 + w p) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_le_sum_of_injOn (fun q => (q / r).primeFactors) hinj himg
      (fun q hq => (hweight q hq).le) ?_
    intro z hz _
    exact Finset.prod_nonneg (fun p hp => hw p ((mem_powerset.mp hz) hp))
  have hgood : (∏ p ∈ t.filter (fun p => p ∣ m.natAbs), (1 + w p)) ≤
      ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r), (1 - 1 / (p : ℝ))⁻¹ := by
    have hsub : t.filter (fun p => p ∣ m.natAbs) ⊆ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r) := by
      intro p hp
      obtain ⟨ht, hpd⟩ := mem_filter.mp hp
      obtain ⟨_, hprime, hnpr⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpd, hm₀⟩, hnpr⟩
    have he (p : ℕ) (hp : p ∈ m.natAbs.primeFactors) :
        1 + w p = (1 - 1 / (p : ℝ))⁻¹ := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpos : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one hp0]; linarith
      rw [show w p = ((p : ℝ) - 1)⁻¹ by simp [w, Nat.dvd_of_mem_primeFactors hp]]
      field_simp [hp0.ne', hp1.ne', hpos.ne']
      ring
    calc
      _ = ∏ p ∈ t.filter (fun p => p ∣ m.natAbs), (1 - 1 / (p : ℝ))⁻¹ :=
        Finset.prod_congr rfl (fun p hp => he p (mem_filter.mp (hsub hp)).1)
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        · intro p hp
          have hp' := (mem_filter.mp (hsub hp)).1
          rw [← he p hp']
          exact add_nonneg zero_le_one (hw p (mem_filter.mp hp).1)
        · intro p hp _
          rw [← he p (mem_filter.mp hp).1]
          apply le_add_of_nonneg_right
          have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
          simp only [w, ite_eq_left (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)]
          exact inv_nonneg.mpr (by linarith)
  have hbad : (∏ p ∈ t.filter (fun p => ¬ p ∣ m.natAbs), (1 + w p)) ≤ Real.exp (∑' p, u p) := by
    calc
      _ = ∏ p ∈ t.filter (fun p => ¬ p ∣ m.natAbs), (1 + u p) :=
        Finset.prod_congr rfl (fun p hp => by simp [w, (mem_filter.mp hp).2])
      _ ≤ Real.exp (∑ p ∈ t.filter (fun p => ¬ p ∣ m.natAbs), u p) :=
        Real.prod_one_add_le_exp_sum _ (fun _ => by dsimp [u]; positivity)
      _ ≤ _ := Real.exp_le_exp.mpr (hu.sum_le_tsum _ (fun _ _ => by dsimp [u]; positivity))
  rw [← hfilter]
  refine hsum.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not t (fun p => p ∣ m.natAbs)]
  calc
    _ ≤ _ * Real.exp (∑' p, u p) := mul_le_mul hgood hbad
      (Finset.prod_nonneg (fun p hp => by have := hw p (mem_filter.mp hp).1; linarith))
      ((Finset.prod_nonneg (fun p hp => by
        have := hw p (mem_filter.mp hp).1
        linarith)).trans hgood)
    _ = _ := mul_comm _ _

end LeanLab.ExceptionalSet.Task736
