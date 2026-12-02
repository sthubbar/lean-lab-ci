import LeanLab.ChenExplicit.TwinCNumeric

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 5 displays 1.21 and 1.22
and page 21 displays 7.16 to 7.18. The arithmetic of the conductor
quotients and the comparison of local factors.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open LeanLab.ChenExplicit
open scoped Classical

/-- Every finite product of the odd twin prime factors is at least one half.
This bounds the part of the local factor comparison in Pintz display 7.16. -/
theorem twin_factor_product_ge_half758 (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  let f (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2
  let t := s.subtype (fun p => p.Prime ∧ 2 < p)
  have hprod : (∏ p ∈ t, f p) = ∏ p ∈ s, f p := Finset.prod_subtype_of_mem f hs
  have hle : twinC ≤ ∏ p ∈ t, f p := by
    change (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, f p) ≤ _
    have hp := twinC_multipliable.hasProd
    refine le_of_tendsto hp ((Filter.eventually_ge_atTop t).mono fun v hv => ?_)
    apply prod_le_prod_of_subset_of_le_one₀ hv
    · intro p _
      have hp₃ : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
      apply sub_nonneg.mpr
      rw [div_le_one (pow_pos (by linarith) 2)]
      nlinarith
    · intro p _ _
      exact sub_le_self _ (by positivity)
  exact (show (1 / 2 : ℝ) ≤ twinC by linarith [twinC_ge_065]).trans (hprod ▸ hle)

/-- The local product in the comparison of Pintz displays 7.16 to 7.18
is bounded below by one half times q over its totient times the totient
ratio of the reduced modulus. The index is even. -/
theorem pintz_local_product_lower758 {q n : ℕ} (hq : 0 < q) (hn : Even n) :
    let Q := q / Nat.gcd q n
    (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤
      ∏ p ∈ q.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  dsimp only
  let Q := q / Nat.gcd q n
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  let u (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  let a (p : ℕ) : ℝ :=
    if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let s := q.primeFactors.filter (fun p => ¬ p ∣ n)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 2 < p := by
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpq
    refine ⟨hprime, lt_of_le_of_ne hprime.two_le ?_⟩
    intro hp
    exact hpn (hp ▸ even_iff_two_dvd.mp hn)
  have hsubset : s ⊆ Q.primeFactors := by
    intro p hp
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hp' := (hs p hp).1
    have he : Q * Nat.gcd q n = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q n)
    have hdiv : p ∣ Q * Nat.gcd q n := he.symm ▸ Nat.dvd_of_mem_primeFactors hpq
    exact hp'.mem_primeFactors
      ((hp'.dvd_mul.mp hdiv).resolve_right (fun h => hpn (h.trans (Nat.gcd_dvd_right _ _)))) hQ.ne'
  have hφ (m : ℕ) (hm : 0 < m) :
      (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, u p := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    change (m.totient : ℝ) = (m : ℝ) * _ at h
    rw [h, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')]
  have hbase : (Q.totient : ℝ) / Q ≤ ∏ p ∈ s, u p := by
    rw [hφ Q hQ]
    apply prod_le_prod_of_subset_of_le_one₀ hsubset
    · intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp [u]
      apply sub_nonneg.mpr
      exact inv_le_one_of_one_le₀ (by linarith)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hident :
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) =
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * ∏ p ∈ s, u p := by
    rw [hφ q hq, ← prod_mul_distrib, ← prod_mul_distrib]
    dsimp only [s]
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    dsimp only [a, u]
    by_cases h : p ∣ n
    · simp only [ite_eq_left h, ite_eq_right (not_not_intro h)]
      have hp₀ : (p : ℝ) ≠ 0 := by linarith
      have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · simp [h]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) / q := div_pos
    (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast hq)
  have hmul : (1 / 2 : ℝ) * ((Q.totient : ℝ) / Q) ≤
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) := by
    rw [hident]
    exact mul_le_mul (twin_factor_product_ge_half758 s hs) hbase (by positivity)
      ((show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (twin_factor_product_ge_half758 s hs))
  change (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ _
  apply (le_of_mul_le_mul_right _ hφpos)
  convert hmul using 1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  field_simp

/-- Canceling the gcd isolates the divisor in a product divisibility. -/
theorem div_gcd_dvd_right758 {a b x : ℕ} (ha : 0 < a) (h : a ∣ x * b) :
    a / Nat.gcd a b ∣ x := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [mul_comm (Nat.gcd a b) (a / Nat.gcd a b), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    mul_left_comm, mul_comm (Nat.gcd a b) (b / Nat.gcd a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  exact h

/-- The first three comparisons of conductors used for Pintz page 5,
display 1.22. The reduced lcm is bounded by the product of the two reduced
levels, and each reduced level divides it. -/
theorem pintz_reduced_lcm_bounds758 {r₁ r₂ n : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let d₁ := r₁ / Nat.gcd r₁ n
    let d₂ := r₂ / Nat.gcd r₂ n
    d₁ ∣ Q ∧ d₂ ∣ Q ∧ Q ∣ d₁ * d₂ := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  have hqpos : 0 < q := Nat.lcm_pos hr₁ hr₂
  have exact_mul {a : ℕ} : (a / Nat.gcd a n) * Nat.gcd a n = a :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd₁ : r₁ ∣ d₁ * n := by
    rw [← exact_mul (a := r₁)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hd₂ : r₂ ∣ d₂ * n := by
    rw [← exact_mul (a := r₂)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hQ : q ∣ Q * n := by
    rw [← exact_mul (a := q)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  refine ⟨div_gcd_dvd_right758 hr₁ ((Nat.dvd_lcm_left _ _).trans hQ),
    div_gcd_dvd_right758 hr₂ ((Nat.dvd_lcm_right _ _).trans hQ), ?_⟩
  apply div_gcd_dvd_right758 hqpos
  apply Nat.lcm_dvd
  · exact hd₁.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₁ * n) d₂)
  · exact hd₂.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₂ * n) d₁)

/-- The two conductor quotients in display 1.22 divide the product conductor
by the conductor of a product bound and cancellation of the common gcd. -/
theorem pintz_conductor_quotients_dvd758 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) :
    let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
    let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    r₁ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor ∧ r₂ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor := by
  let q := Nat.lcm r₁ r₂
  have : NeZero q := ⟨(Nat.lcm_pos hr₁ hr₂).ne'⟩
  let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
  let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hc : χ.conductor = r₁ := (DirichletCharacter.conductor_changeLevel χ₁ _).trans h₁
  have hp : ψ.conductor = r₂ := (DirichletCharacter.conductor_changeLevel χ₂ _).trans h₂
  have hχ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  have hψ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) χ⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hc, hp] at hχ
  rw [mul_comm χ ψ, mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hp, hc] at hψ
  refine ⟨div_gcd_dvd_right758 hr₁ (hχ.trans (Nat.lcm_dvd_mul _ _)), ?_⟩
  rw [mul_comm ψ χ] at hψ
  rw [Nat.gcd_comm r₁ r₂]
  exact div_gcd_dvd_right758 hr₂ (hψ.trans (Nat.lcm_dvd_mul _ _))

end LeanLab.LPZ2007
