import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Remainder66Split

/-!
# Split of the leaf `rem66_lemma55`, P0015 Lemma 5.5, display (5.4), pages 360 and 361

Source P0015, Montgomery and Vaughan, The exceptional set in Goldbach's problem,
Acta Arith. 27, 1975, read from the page image of `papers/P0015.pdf`, pages 360 and 361.

Notation of the proof on page 360: `r₄ = [r₁, r₂]`, `r₅ = (r₄, m)`, `q = r₄ k`.
* LEAF `lem55_termwise`, HARD: display (5.5) termwise. From Lemmas 5.1, 5.2, 5.4, the
  term of `q = r₄ k` vanishes unless `(k, r₄) = 1` and `μ(k)² = 1`, and is at most
  `(r₁r₂r₄/r₅)^{1/2} φ(r₄)⁻¹ φ(r₄/r₅)⁻¹ μ(k)² φ(k)⁻¹ φ(k/(k,m))⁻¹`, up to an absolute constant.
* LEAF `lem55_ksum`, MEDIUM: the Euler product bound of page 360, the `k` sum is
  `≪ ∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹`.
* LEAF `lem55_pi12`, MEDIUM: the other factor of (5.5) is `Π₁ Π₂` with `Π₁ ≪ 1` and
  `Π₂ ≤ ∏_{p | r₅} (1 - 1/p)⁻¹`, pages 360 and 361.
* `lem55_prod_combine`, PROVED: the two Euler products combine to `|m|/φ(|m|)`,
  "we combine these three estimates", page 361.
* `lemma55_of_leaves`, PROVED sorry free from the four steps: the exact statement of
  `rem66_lemma55`, checked by a twin typed `type_of% @rem66_lemma55`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset

open DirichletCharacter in
/-- LEAF: P0015 Lemma 5.5 proof, display (5.5), page 360, termwise, via Lemmas 5.1, 5.2, 5.4,
class HARD. With `r₄ = [r₁, r₂]`, `r₅ = (r₄, |m|)` and `q = r₄ k`, the term of `q` in (5.4) is
at most an absolute constant times
`(r₁r₂r₄/r₅)^{1/2} φ(r₄)⁻¹ φ(r₄/r₅)⁻¹ · μ(k)² [(k, r₄) = 1] φ(k)⁻¹ φ(k/(k,m))⁻¹`. -/
theorem lem55_termwise : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖rem66_cchi (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂) m *
          rem66_cchi (changeLevel h.1 ψ₁)⁻¹ 1 * rem66_cchi (changeLevel h.2 ψ₂)⁻¹ 1‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0) := by
  sorry

/-- LEAF: P0015 Lemma 5.5 proof, the Euler product bound after display (5.5), page 360, class
MEDIUM. The sum over `k = q/r₄` with `(k, r₄) = 1` of `μ(k)² φ(k)⁻¹ φ(k/(k,m))⁻¹` equals
`∏_{p ∤ r₄m} (1 + (p-1)⁻²) ∏_{p | m, p ∤ r₄} (1 + (p-1)⁻¹) ≪ ∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹`;
here truncated to `q ≤ N` and written over `q = r₄ k`. -/
theorem lem55_ksum : ∃ C : ℝ, 0 < C ∧ ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 → ∀ N : ℕ,
    ∑ q ∈ Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0) ≤
      C * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  sorry

/-- LEAF: P0015 Lemma 5.5 proof, the bound `Π₁ Π₂` of the other factor of display (5.5),
pages 360 and 361, class MEDIUM. With `r₄ = [r₁, r₂]` and `r₅ = (r₄, |m|)`,
`(r₁r₂r₄/r₅)^{1/2} φ(r₄)⁻¹ φ(r₄/r₅)⁻¹ = Π₁ Π₂` with `Π₁ ≪ 1` and
`Π₂ ≤ ∏_{p | r₅} (1 - 1/p)⁻¹`. -/
theorem lem55_pi12 : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ), 1 ≤ r₁ → 1 ≤ r₂ → ∀ m : ℤ, m ≠ 0 →
    Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
        (((Nat.lcm r₁ r₂).totient : ℝ) *
          ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ)) ≤
      C * ∏ p ∈ (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
      (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
        (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
    classical
    intro r₄ hr₄ m hm
    set n := m.natAbs with hn'
    have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hr : r₄ ≠ 0 := by omega
    have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
      rw [Nat.primeFactors_gcd hr hn]
      ext p
      simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact ⟨⟨h4, h5, h6⟩, h2⟩
      · rintro ⟨⟨h4, h5, h6⟩, h2⟩
        exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
    rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
    have hq := Nat.totient_eq_mul_prod_factors n
    have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hq
      push_cast at this
      exact this
    have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      refine prod_ne_zero_iff.mpr (fun p hp => ?_)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact ne_of_gt (by linarith)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hR]
    simp only [one_div]
    rw [prod_inv_distrib]
    field_simp

  have pi12_coprime6 : ∀ n : ℕ, Nat.Coprime n 6 → n ^ 3 ≤ n.totient ^ 4 := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro hc
      have hp' : p.Prime := hp
      have h2 : ¬ p ∣ 6 := by
        intro hd
        have : p ∣ Nat.gcd (p ^ k) 6 := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
        rw [hc] at this
        exact hp'.one_lt.ne' (Nat.dvd_one.mp this)
      have h5 : 5 ≤ p := by
        have := hp'.two_le
        by_contra hlt
        interval_cases p <;> first | (simp_all; done) | exact absurd hp' (by decide)
      rw [Nat.totient_prime_pow hp' hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hb : (q + 4) ^ 3 ≤ (q + 3) ^ 4 := by nlinarith [sq_nonneg (q : ℕ), sq_nonneg (q * q)]
      have hj : (q + 4) ^ (3 * j) ≤ (q + 4) ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      calc ((q + 4) ^ (j + 1)) ^ 3 = (q + 4) ^ 3 * (q + 4) ^ (3 * j) := by ring
        _ ≤ (q + 3) ^ 4 * (q + 4) ^ (4 * j) := Nat.mul_le_mul hb hj
        _ = ((q + 4) ^ j * (q + 4 - 1)) ^ 4 := by
          rw [show q + 4 - 1 = q + 3 by omega]; ring
    | zero => intro _; simp
    | one => intro _; simp
    | coprime a b _ _ hab ha hb =>
      intro hc
      have hca : Nat.Coprime a 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc
      have hcb : Nat.Coprime b 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hc
      rw [Nat.totient_mul hab, mul_pow, mul_pow]
      exact Nat.mul_le_mul (ha hca) (hb hcb)

  have pi12_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * (2 ^ a).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rw [Nat.totient_prime_pow Nat.prime_two ha]
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 2 ^ (3 * j) ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ (j + 1)) ^ 3 = 8 * 2 ^ (3 * j) := by ring
      _ ≤ 8 * 2 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 8 * (2 ^ j * (2 - 1)) ^ 4 := by norm_num; ring

  have pi12_three_pow (b : ℕ) : 16 * (3 ^ b) ^ 3 ≤ 27 * (3 ^ b).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    rw [Nat.totient_prime_pow Nat.prime_three hb]
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 3 ^ (3 * j) ≤ 3 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 16 * (3 ^ (j + 1)) ^ 3 = 16 * 27 * 3 ^ (3 * j) := by ring
      _ ≤ 16 * 27 * 3 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 27 * (3 ^ j * (3 - 1)) ^ 4 := by norm_num; ring

  have pi12_combine (x y z u v w : ℕ)
      (h : x ^ 3 * (16 * y ^ 3) * z ^ 3 ≤ 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4) :
      2 * (x * (y * z)) ^ 3 ≤ 27 * (u * (v * w)) ^ 4 := by
    have e1 : 2 * (x * (y * z)) ^ 3 * 8 = x ^ 3 * (16 * y ^ 3) * z ^ 3 := by ring
    have e2 : 27 * (u * (v * w)) ^ 4 * 8 = 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4 := by ring
    refine Nat.le_of_mul_le_mul_right (c := 8) ?_ (by norm_num)
    rw [e1, e2]; exact h

  have pi12_totient_pow4 (n : ℕ) : 2 * n ^ 3 ≤ 27 * n.totient ^ 4 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨a, k, hk2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk2
    obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 3 (by norm_num)
    have hm2 : ¬ 2 ∣ m := fun h => hk2 (dvd_mul_of_dvd_right h _)
    have hm6 : Nat.Coprime m 6 := by
      have e6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [e6, Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)),
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3))⟩
    have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk2)
    have hc2 : Nat.Coprime (3 ^ b) m :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3)
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
    have h1 := pi12_two_pow a
    have h2 := pi12_three_pow b
    have h3 := pi12_coprime6 m hm6
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact pi12_combine _ _ _ _ _ _ this

  have pi12_euler (r : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) / (r.totient : ℝ) = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    have h := lem55_prod_combine r hr (r : ℤ) (by exact_mod_cast (by omega : r ≠ 0))
    simp only [Int.natAbs_natCast, Nat.gcd_self] at h
    have he : r.primeFactors.filter (fun p => ¬ p ∣ r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p hp hnd => hnd (Nat.dvd_of_mem_primeFactors hp))
    rw [he, prod_empty, one_mul] at h
    exact h.symm

  refine ⟨4, by norm_num, ?_⟩
  intro r₁ r₂ hr₁ hr₂ m hm
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set r₅ := Nat.gcd r₄ m.natAbs with hr₅def
  set s := r₄ / r₅ with hsdef
  have hr₄ : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hr₅ : 1 ≤ r₅ := Nat.gcd_pos_of_pos_left _ hr₄
  have hdiv : r₅ ∣ r₄ := Nat.gcd_dvd_left _ _
  have hr₄eq : r₄ = r₅ * s := (Nat.mul_div_cancel' hdiv).symm
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hr₄eq; omega
    · exact h
  have hgl : Nat.gcd r₁ r₂ ≤ r₄ :=
    Nat.le_of_dvd hr₄ (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
  have hprodN : r₁ * r₂ ≤ r₄ * r₄ := by
    rw [← Nat.gcd_mul_lcm r₁ r₂]; exact Nat.mul_le_mul_right _ hgl
  have hsup : r₅.totient * s.totient ≤ r₄.totient := by
    rw [hr₄eq]; exact Nat.totient_super_multiplicative _ _
  have hφ5 : 0 < r₅.totient := Nat.totient_pos.mpr hr₅
  have hφs : 0 < s.totient := Nat.totient_pos.mpr hs
  have hkey := pi12_totient_pow4 s
  -- real casts
  have R4 : (r₄ : ℝ) = r₅ * s := by exact_mod_cast hr₄eq
  have R5 : (0 : ℝ) < r₅ := by exact_mod_cast hr₅
  have RS : (0 : ℝ) < s := by exact_mod_cast hs
  have F5 : (0 : ℝ) < r₅.totient := by exact_mod_cast hφ5
  have FS : (0 : ℝ) < s.totient := by exact_mod_cast hφs
  have F4 : (r₅.totient : ℝ) * s.totient ≤ r₄.totient := by exact_mod_cast hsup
  have P12 : (r₁ : ℝ) * r₂ ≤ r₄ * r₄ := by exact_mod_cast hprodN
  have KEY : (2 : ℝ) * s ^ 3 ≤ 27 * (s.totient : ℝ) ^ 4 := by exact_mod_cast hkey
  rw [← pi12_euler r₅ hr₅]
  -- the numerator
  have hnum : Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) ≤ r₄ * Real.sqrt s := by
    rw [show (r₄ : ℝ) * Real.sqrt s = Real.sqrt ((r₄ : ℝ) ^ 2 * s) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ R5]
    calc (r₁ : ℝ) * r₂ * r₄ ≤ r₄ * r₄ * r₄ := by
          exact mul_le_mul_of_nonneg_right P12 (by positivity)
      _ = (r₄ : ℝ) ^ 2 * s * r₅ := by rw [R4]; ring
  -- the factor s^{3/2}/φ(s)² ≤ 4
  have hsq : Real.sqrt s * s ≤ 4 * (s.totient : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt s * s := by positivity
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (s.totient : ℝ) ^ 2)]
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt RS.le]
    nlinarith [KEY, pow_pos FS 4]
  have hden : (r₅.totient : ℝ) * s.totient * s.totient ≤ r₄.totient * s.totient :=
    mul_le_mul_of_nonneg_right F4 FS.le
  have hdpos : (0 : ℝ) < r₅.totient * s.totient * s.totient := by positivity
  calc Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) / ((r₄.totient : ℝ) * s.totient)
      ≤ (r₄ * Real.sqrt s) / ((r₅.totient : ℝ) * s.totient * s.totient) :=
        div_le_div₀ (by positivity) hnum hdpos hden
    _ = (r₅ : ℝ) / r₅.totient * ((Real.sqrt s * s) / (s.totient : ℝ) ^ 2) := by
        rw [R4]; field_simp
    _ ≤ (r₅ : ℝ) / r₅.totient * 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]; exact hsq
    _ = 4 * ((r₅ : ℝ) / r₅.totient) := by ring

/-- P0015 Lemma 5.5 proof, page 361, "we combine these three estimates", PROVED.
With `r₅ = (r₄, |m|)`, `∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹ ∏_{p | r₅} (1 - 1/p)⁻¹ = |m|/φ(|m|)`. -/
theorem lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
    (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
      (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
  classical
  intro r₄ hr₄ m hm
  set n := m.natAbs with hn'
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hr : r₄ ≠ 0 := by omega
  have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
    rw [Nat.primeFactors_gcd hr hn]
    ext p
    simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨⟨h4, h5, h6⟩, h2⟩
    · rintro ⟨⟨h4, h5, h6⟩, h2⟩
      exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
  rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
  have hq := Nat.totient_eq_mul_prod_factors n
  have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at this
    exact this
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    refine prod_ne_zero_iff.mpr (fun p hp => ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ne_of_gt (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hR]
  simp only [one_div]
  rw [prod_inv_distrib]
  field_simp

lemma lem55_euler_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  refine prod_nonneg (fun p hp => inv_nonneg.mpr ?_)
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]
  exact h1

open DirichletCharacter in
/-- P0015 Lemma 5.5, display (5.4), page 360: the exact statement of `rem66_lemma55`, PROVED
sorry free from the four leaves of its proof on pages 360 and 361. -/
theorem lemma55_of_leaves (H1 : type_of% @lem55_termwise) (H2 : type_of% @lem55_ksum)
    (H3 : type_of% @lem55_pi12) (H4 : type_of% @lem55_prod_combine) :
    type_of% @rem66_lemma55 := by
  classical
  obtain ⟨C1, hC1, h1⟩ := H1
  obtain ⟨C2, hC2, h2⟩ := H2
  obtain ⟨C3, hC3, h3⟩ := H3
  refine ⟨C1 * C2 * C3, by positivity, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hp₁ hp₂ m hm N
  have hρ : 0 ≤ C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨h, -⟩
    have := (mem_Icc.mp hq).1
    rw [hr₁, zero_dvd_iff] at h
    omega
  rcases Nat.eq_zero_or_pos r₂ with hr₂ | hr₂
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨-, h⟩
    have := (mem_Icc.mp hq).1
    rw [hr₂, zero_dvd_iff] at h
    omega
  set r₄ := Nat.lcm r₁ r₂ with hr₄
  have hr₄1 : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  set A := Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ m.natAbs)) /
    ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ m.natAbs).totient : ℝ)) with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℕ → ℝ := fun q => if r₄ ∣ q then
      (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
        1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
      else 0) else 0 with hg
  set P1 := ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹
  set P2 := ∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹
  have hP1 : 0 ≤ P1 := lem55_euler_nonneg _ (fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  have hP2 : 0 ≤ P2 := lem55_euler_nonneg _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  calc ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖rem66_cchi (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂) m *
          rem66_cchi (changeLevel h.1 ψ₁)⁻¹ 1 * rem66_cchi (changeLevel h.2 ψ₂)⁻¹ 1‖ /
          (q.totient : ℝ) ^ 2
      else 0)
        ≤ ∑ q ∈ Icc 1 N, C1 * A * g q := by
          refine sum_le_sum (fun q hq => ?_)
          have hq1 := (mem_Icc.mp hq).1
          by_cases h : r₁ ∣ q ∧ r₂ ∣ q
          · rw [dif_pos h]
            have hd : r₄ ∣ q := Nat.lcm_dvd h.1 h.2
            have := h1 r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq1 h
            simp only [hg, if_pos hd]
            exact this
          · rw [dif_neg h]
            have : 0 ≤ g q := by
              simp only [hg]
              split_ifs <;> positivity
            positivity
    _ = C1 * A * ∑ q ∈ Icc 1 N, g q := by rw [mul_sum]
    _ ≤ C1 * A * (C2 * P1) := mul_le_mul_of_nonneg_left (h2 r₄ hr₄1 m hm N) (by positivity)
    _ ≤ C1 * (C3 * P2) * (C2 * P1) := by
          gcongr
          exact h3 r₁ r₂ hr₁ hr₂ m hm
    _ = C1 * C2 * C3 * (P1 * P2) := by ring
    _ = C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by
          rw [H4 r₄ hr₄1 m hm]

/-- The exact statement of `rem66_lemma55`, CONDITIONAL ON the four leaves above. -/
theorem lemma55_split : type_of% @rem66_lemma55 :=
  lemma55_of_leaves lem55_termwise lem55_ksum lem55_pi12 lem55_prod_combine

/-- Twin check: `lemma55_split` has exactly the type of `rem66_lemma55`. -/
theorem lemma55_split_twin : type_of% @rem66_lemma55 := lemma55_split

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.lemma55_of_leaves
#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.lemma55_split
