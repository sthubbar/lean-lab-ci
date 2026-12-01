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

/-- Euler's product formula gives `∏_{p ∣ k} (p - 1) ≤ φ(k)` for `k ≥ 1`. -/
private theorem prod_primeFactors_sub_one_le_totient (k : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)) ≤ (k.totient : ℝ) := by
  have hprod_dvd : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
  have hprod_pos : 0 < ∏ p ∈ k.primeFactors, p := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hle : (∏ p ∈ k.primeFactors, p) ≤ k := Nat.le_of_dvd (by omega) hprod_dvd
  have hdiv : (1 : ℕ) ≤ k / ∏ p ∈ k.primeFactors, p :=
    (Nat.le_div_iff_mul_le hprod_pos).mpr (by simpa [mul_comm] using hle)
  have h := Nat.totient_eq_div_primeFactors_mul k
  have hcast : ((k.totient : ℕ) : ℝ) =
      ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) * ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [h]; push_cast; ring
  rw [hcast]
  have hsub : ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) =
      ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)]
    norm_num
  rw [hsub]
  have : (1 : ℝ) ≤ ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hnn : (0 : ℝ) ≤ ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have := Nat.pos_of_mem_primeFactors hp
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
  nlinarith [this, hnn]

/-- The primes of `k` that do not divide `M` contribute `∏ (p - 1) ≤ φ(k / (k, M))`. -/
private theorem prod_filter_le_totient_div_gcd (k M : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1))
      ≤ ((k / Nat.gcd k M).totient : ℝ) := by
  classical
  set g := Nat.gcd k M with hg
  set n := k / g with hn
  have hkey : g * n = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.mul_zero] at hkey; omega
    · exact hpos
  have hsub : k.primeFactors.filter (fun p => ¬ p ∣ M) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpm, hnot⟩ := Finset.mem_filter.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hpm
    have hpn : p ∣ n := by
      have h1 : p ∣ g * n := by rw [hkey]; exact hpk
      rcases hpprime.dvd_mul.mp h1 with h | h
      · exfalso
        exact hnot (dvd_trans h (Nat.gcd_dvd_right k M))
      · exact h
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpn, by omega⟩
  set sf := k.primeFactors.filter (fun p => ¬ p ∣ M) with hsf
  set t : Finset ℕ := n.primeFactors \ sf with ht
  have hone_nat : 1 ≤ ∏ p ∈ t, (p - 1) := by
    refine Finset.one_le_prod fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    have := hpprime.two_le
    omega
  have hcast : ((∏ p ∈ t, (p - 1) : ℕ) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    rw [Nat.cast_sub (by have := hpprime.two_le; omega)]
    norm_num
  have hone : (1 : ℝ) ≤ ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [← hcast]
    exact_mod_cast hone_nat
  have h0 : (0 : ℝ) ≤ ∏ p ∈ sf, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      linarith
  have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1)
      = (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
    rw [ht]
    exact (Finset.prod_sdiff hsub).symm
  calc ∏ p ∈ sf, ((p : ℝ) - 1)
      ≤ (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
        nlinarith [hone, h0]
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := hsplit.symm
    _ ≤ (n.totient : ℝ) := prod_primeFactors_sub_one_le_totient n hn1
/-- The leaf's term is at most the weight product. -/
private theorem term_le_prod_weight (k M : ℕ) (hk : 1 ≤ k) :
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ ∏ p ∈ k.primeFactors,
          (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) := by
  classical
  set A := ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) with hAeq
  set B := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1) with hBeq
  have hApos : 0 < A := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hBpos : 0 < B := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    linarith
  have hAle := prod_primeFactors_sub_one_le_totient k hk
  have hBle := prod_filter_le_totient_div_gcd k M hk
  have hphi : (0 : ℝ) < (k.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphin : (0 : ℝ) < ((k / Nat.gcd k M).totient : ℝ) := by
    have hpos : 0 < k / Nat.gcd k M := by
      rcases Nat.eq_zero_or_pos (k / Nat.gcd k M) with h0 | hpos
      · have hk' : k = Nat.gcd k M * (k / Nat.gcd k M) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)).symm
        rw [h0, Nat.mul_zero] at hk'; omega
      · exact hpos
    exact_mod_cast Nat.totient_pos.mpr hpos
  have hsplitprod :
      ∏ p ∈ k.primeFactors, (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ := by
    have h1 : ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M), (1 : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
    have h2 : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ :=
      Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.mem_filter.mp hp).2]
    have h3 := Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => p ∣ M)
      (fun p => if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
    rw [h1, h2, Finset.prod_const_one, one_mul] at h3
    exact h3.symm
  have hkey : ∏ p ∈ k.primeFactors,
      (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) = A⁻¹ * B⁻¹ := by
    rw [Finset.prod_mul_distrib, hsplitprod, hAeq, hBeq, Finset.prod_inv_distrib,
      Finset.prod_inv_distrib]
  rw [hkey]
  have hAB : A * B ≤ (k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ) :=
    mul_le_mul hAle hBle hBpos.le (le_of_lt hphi)
  have hpos : (0 : ℝ) < A * B := mul_pos hApos hBpos
  calc 1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ 1 / (A * B) := one_div_le_one_div_of_le hpos hAB
    _ = A⁻¹ * B⁻¹ := by rw [one_div, mul_inv]
/-- The subset expansion: a sum over squarefree `k` of a multiplicative weight is at most
the Euler product over the primes at most `N` that do not divide `r₄`. -/
private theorem sum_prod_le_prod (N r₄ : ℕ) (c : ℕ → ℝ)
    (hc : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ c p) :
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k),
        ∏ p ∈ k.primeFactors, c p)
      ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + c p) := by
  classical
  set s := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  have hsub : ∀ k ∈ s, k.primeFactors ⊆ P := by
    intro k hk p hp
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hcop, -⟩ := hk
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpk_le : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hnot : ¬ p ∣ r₄ := by
      intro hpr
      have hgcd : p ∣ Nat.gcd k r₄ := Nat.dvd_gcd hpk hpr
      rw [hcop] at hgcd
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
      have := hpprime.two_le
      omega
    rw [hP, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpprime.two_le, le_trans hpk_le hkN⟩, hpprime, hnot⟩
  have hinj : ∀ k ∈ s, ∀ l ∈ s, k.primeFactors = l.primeFactors → k = l := by
    intro k hk l hl heq
    rw [hs, Finset.mem_filter] at hk hl
    rw [← Nat.prod_primeFactors_of_squarefree hk.2.2,
      ← Nat.prod_primeFactors_of_squarefree hl.2.2, heq]
  calc ∑ k ∈ s, ∏ p ∈ k.primeFactors, c p
      = ∑ T ∈ s.image (fun k => k.primeFactors), ∏ p ∈ T, c p := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, c p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro T hT
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hT
          exact Finset.mem_powerset.mpr (hsub k hk)
        · intro T hT _
          exact Finset.prod_nonneg fun p hp =>
            hc p (by rw [hP]; exact Finset.mem_powerset.mp hT hp)
    _ = ∏ p ∈ P, (1 + c p) := by rw [Finset.prod_one_add]

/-- `1 ≤ ∏ f` over a finset on which every value is at least `1`. -/
private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    nlinarith [h1, h2]

/-- On the primes dividing `M`, the weight is exactly the target's Euler factor. -/
private theorem one_add_inv_eq (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) + ((p : ℝ) - 1)⁻¹ = (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ne_of_gt this
  field_simp
  ring

/-- Every target Euler factor is at least `1`. -/
private theorem one_le_euler_factor (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hle : 1 - 1 / (p : ℝ) ≤ 1 := by
    have h : (0 : ℝ) < 1 / (p : ℝ) := by positivity
    linarith
  calc (1 : ℝ) = (1 : ℝ)⁻¹ := (inv_one).symm
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ := (inv_le_inv₀ one_pos hpos).mpr hle

/-- The product over the primes at most `N` is at most a constant times the target's
Euler product. -/
private theorem prod_weight_le (N r₄ M : ℕ) (hM : M ≠ 0) :
    (∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄),
        (1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))))
      ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  set g : ℕ → ℝ := fun p => 1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))
    with hg
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hnot : ∀ p ∈ P, ¬ p ∣ r₄ := fun p hp => (Finset.mem_filter.mp hp).2.2
  have hleN : ∀ p ∈ P, p ≤ N := by
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set P1 : Finset ℕ := P.filter (fun p => p ∣ M) with hP1def
  set P2 : Finset ℕ := P.filter (fun p => ¬ p ∣ M) with hP2def
  have hsplit : ∏ p ∈ P, g p = (∏ p ∈ P1, g p) * (∏ p ∈ P2, g p) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ M) g).symm
  have hP1 : ∏ p ∈ P1, g p = ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_pos hdvd, mul_one]
    exact one_add_inv_eq p (hprime p hpP)
  have hP2eq : ∏ p ∈ P2, g p = ∏ p ∈ P2, (1 + ((p : ℝ) - 1)⁻¹ ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnd : ¬ p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_neg hnd]
    ring
  have hsum42 : ∀ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hpP).two_le
    have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h1' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ h1 h1']
    nlinarith
  have hsub2 : P2 ⊆ Finset.range (N + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := hleN p (Finset.mem_filter.mp hp).1
    omega
  have hsum12 : ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 12 := by
    have key : ∀ Mi : ℕ, 1 ≤ Mi →
        ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 - 2 / (Mi : ℝ) := by
      intro Mi hMi
      induction Mi with
      | zero => omega
      | succ Mi ih =>
        rcases Nat.eq_zero_or_pos Mi with h0 | h1
        · subst h0; norm_num
        · have ih' : ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2
              ≤ 3 - 2 / (Mi : ℝ) := ih (by omega)
          rw [Finset.sum_range_succ]
          have hstep2 : (1 : ℝ) / (Mi : ℝ) ^ 2 ≤ 2 / (Mi : ℝ) - 2 / ((Mi : ℝ) + 1) := by
            have h1' : (0 : ℝ) < (Mi : ℝ) := by positivity
            have h2' : (0 : ℝ) < (Mi : ℝ) + 1 := by positivity
            rw [div_sub_div _ _ h1'.ne' h2'.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hMi1 : (1 : ℝ) ≤ (Mi : ℝ) := by exact_mod_cast h1
            nlinarith
          have hcast : ((Mi + 1 : ℕ) : ℝ) = (Mi : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    have hbound : ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 := by
      refine le_trans (key (N + 1) (by omega)) ?_
      have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
      push_cast
      linarith
    have h4 : ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2
        = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    calc ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2
        ≤ ∑ p ∈ P2, (4 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hsum42
      _ ≤ ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x _ _ => by positivity)
      _ = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := h4
      _ ≤ 4 * 3 := by
          exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ 12 := by norm_num
  have hP2 : ∏ p ∈ P2, g p ≤ Real.exp 12 := by
    rw [hP2eq]
    refine le_trans (Real.prod_one_add_le_exp_sum P2 fun i => by positivity) ?_
    refine Real.exp_le_exp.mpr ?_
    exact hsum12
  have hsubP1 : P1 ⊆ M.primeFactors.filter (fun p => ¬ p ∣ r₄) := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime p hpP, hdvd, hM⟩, hnot p hpP⟩
  have hsubprod : ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    have hone2' : (1 : ℝ) ≤
        ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄) \ P1, (1 - 1 / (p : ℝ))⁻¹ := by
      refine one_le_prod_of_one_le _ fun p hp => ?_
      exact one_le_euler_factor p
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
    have hsp := Finset.prod_sdiff (s₁ := P1)
      (s₂ := M.primeFactors.filter (fun p => ¬ p ∣ r₄)) hsubP1
      (f := fun p => (1 - 1 / (p : ℝ))⁻¹)
    have h0 : (0 : ℝ) ≤ ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ :=
      prod_nonneg fun p hp => by
        exact le_trans zero_le_one (one_le_euler_factor p (hprime p (Finset.mem_filter.mp hp).1))
    nlinarith [hsp, hone2', h0]
  have hnonnegP2 : (0 : ℝ) ≤ ∏ p ∈ P2, g p := by
    rw [hP2eq]
    exact prod_nonneg fun p _ => by positivity
  have hnonnegR : (0 : ℝ) ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄),
      (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one
      (one_le_euler_factor p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  rw [hsplit, hP1]
  calc (∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ P2, g p)
      ≤ (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) * Real.exp 12 :=
        mul_le_mul hsubprod hP2 hnonnegP2 hnonnegR
    _ = Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
        ring
/-- P0015 display (5.5): the `k`-sum is at most a constant times the Euler product over
the primes dividing `m` but not `r₄`. -/
private theorem ksum_master (r₄ : ℕ) (hr₄ : 1 ≤ r₄) (m : ℤ) (hm : m ≠ 0) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0)) ≤
      Real.exp 12 * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set M := m.natAbs with hMdef
  have hM : M ≠ 0 := by
    rw [hMdef]
    exact Int.natAbs_ne_zero.mpr hm
  set w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) with hw
  have hw0 : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ w p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have h2' : (0 : ℝ) ≤ (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) := by
      by_cases hd : p ∣ M
      · rw [if_pos hd]; norm_num
      · rw [if_neg hd]; positivity
    exact mul_nonneg h1 h2'
  set f : ℕ → ℝ := fun k =>
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ)) with hf
  set h : ℕ → ℝ := fun k => if Nat.Coprime k r₄ ∧ Squarefree k then f k else 0 with hh
  set s1 : Finset ℕ := (Finset.Icc 1 N).filter (fun q => r₄ ∣ q) with hs1
  set s : Finset ℕ := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  have hLHS : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) M).totient : ℝ))
        else 0) else 0))
      = ∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hd : r₄ ∣ q
    · simp [hh, hf, hd]
    · simp [hd]
  have hLHS2 : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0))
      = ∑ q ∈ s1, h (q / r₄) := by
    rw [hs1, Finset.sum_filter]
  have hinj : ∀ q ∈ s1, ∀ q' ∈ s1, q / r₄ = q' / r₄ → q = q' := by
    intro q hq q' hq' he
    have hd : r₄ ∣ q := (Finset.mem_filter.mp hq).2
    have hd' : r₄ ∣ q' := (Finset.mem_filter.mp hq').2
    calc q = q / r₄ * r₄ := (Nat.div_mul_cancel hd).symm
      _ = q' / r₄ * r₄ := by rw [he]
      _ = q' := Nat.div_mul_cancel hd'
  have himage : ∀ k ∈ s1.image (fun q => q / r₄), k ∈ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqI, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hqI
    have hqd : r₄ * (q / r₄) = q := Nat.mul_div_cancel' hd
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos (q / r₄) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hqd; omega
      · exact hpos
    · have hmul : r₄ * (q / r₄) ≤ r₄ * N := by
        rw [hqd]
        calc q ≤ N := hqN
          _ = 1 * N := (one_mul N).symm
          _ ≤ r₄ * N := Nat.mul_le_mul_right N hr₄
      exact Nat.le_of_mul_le_mul_left hmul (lt_of_lt_of_le Nat.zero_lt_one hr₄)
  have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ s → h k = 0 := by
    intro k hk hks
    rw [hh]
    by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
    · exact absurd (by rw [hs]; exact Finset.mem_filter.mpr ⟨hk, hc⟩) hks
    · simp [hc]
  have hsubst : s ⊆ Finset.Icc 1 N := fun k hk => (Finset.mem_filter.mp hk).1
  have hEq : ∑ k ∈ Finset.Icc 1 N, h k = ∑ k ∈ s, h k :=
    (Finset.sum_subset hsubst hzero).symm
  have hfs : ∀ k ∈ s, h k = f k := by
    intro k hk
    have hc := (Finset.mem_filter.mp hk).2
    simp only [hh]
    rw [if_pos hc]
  have hterm : ∀ k ∈ s, f k ≤ ∏ p ∈ k.primeFactors, w p := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    exact term_le_prod_weight k M hk1
  have hmain : ∑ k ∈ s, f k ≤ Real.exp 12 *
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    calc ∑ k ∈ s, f k
        ≤ ∑ k ∈ s, ∏ p ∈ k.primeFactors, w p := Finset.sum_le_sum hterm
      _ ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + w p) :=
          sum_prod_le_prod N r₄ w hw0
      _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ :=
          prod_weight_le N r₄ M hM
  rw [hLHS, hLHS2]
  calc ∑ q ∈ s1, h (q / r₄)
      = ∑ k ∈ s1.image (fun q => q / r₄), h k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun k _ _ => by
          simp only [hh]
          by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
          · rw [if_pos hc]; positivity
          · rw [if_neg hc])
    _ = ∑ k ∈ s, h k := hEq
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl hfs
    _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := hmain

/-- PROVED: P0015 Lemma 5.5 proof, the Euler product bound after display (5.5), page 360, class
MEDIUM. The sum over `k = q/r₄` with `(k, r₄) = 1` of `μ(k)² φ(k)⁻¹ φ(k/(k,m))⁻¹` equals
`∏_{p ∤ r₄m} (1 + (p-1)⁻²) ∏_{p | m, p ∤ r₄} (1 + (p-1)⁻¹) ≪ ∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹`;
here truncated to `q ≤ N` and written over `q = r₄ k`. -/
theorem lem55_ksum : ∃ C : ℝ, 0 < C ∧ ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 → ∀ N : ℕ,
    ∑ q ∈ Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0) ≤
      C * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  refine ⟨Real.exp 12, Real.exp_pos 12, ?_⟩
  intro r₄ hr₄ m hm N
  exact ksum_master r₄ hr₄ m hm N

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
