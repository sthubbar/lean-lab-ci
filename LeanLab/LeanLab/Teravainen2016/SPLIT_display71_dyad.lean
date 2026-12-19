/-
Split of the sealed statement `display71_dyad : Display71On dyad` of
`Prop51Split1122b.lean` into three open leaves and a closed assembly.

The three leaves are the three inputs that the sealed leaf keeps inside it:

- `sieve65_lower_of_hyp64`: the weighted lower bound sieve for the good values on a dyadic
  window, from the weighted distribution input on the sieve weights (the source's
  Hypothesis 6.4, inlined in both leaves) and the integral margin (the source's display
  (6.1), inlined below). This is the source's Theorem 6.5.
- `hyp64_of_fourier_weight`: the weighted distribution input for the weight
  `m ↦ χ (t - (Q m + c₀))` and the linear form `L m = Q W m + (W c₀ + b)`, for every level
  triple `ρ₁, ρ₂, σ` in range; on the major arcs from partial summation and the averaged
  type I and II bounds, on the minor arcs from the bilinear bounds behind them, through
  the Fourier expansion of `χ` and the choice of `Q` (the source's Sections 8 to 10).
- `sieveH_small`: the integral margin at `ρ₁ = 1/2 - ε`, `ρ₂ = 3/7 - ε`, `σ = 3 + ε` for
  one small `ε` (the numerical input on page 22 of the source; `SieveMargin.lean` holds
  closed bounds toward it).

The assembly `display71_dyad_split` runs the second leaf to get the inlined input on the
rescaled window `Icc lo hi`, runs the first leaf on it, reindexes the two sums back to the
`dyad N` residue class, and absorbs the square-root error of the sieve and the `ε N / Q`
bracket term into the choice of `N₀` and the factor `1 / 8` on `δ₀`.

Reading choices, for the reviewer:
- In the inlined input the source's `L(n) ∈ ℙ` is a prime, so the second sieve sum counts
  `L m` prime with `L m ≡ 1 (mod d)`; the first leaf's conclusion counts the conjunction
  with `L m - 1 ∈ SSet`, which is the `Good` of the sealed statement.
- The sieve weights are the Möbius function restricted to the two sets displayed in the
  source's Theorem 1.5, with the sifting parameters `z₁ = hi ^ (1/5)` and `z₂ = hi ^
  (1/σ)` of the hypothesis; the source's remark on the β-parameter of the linear family is
  read as the same displayed shape with the square on the odd-indexed prime for the upper
  (linear) family and on the even-indexed prime for the lower (semilinear) family.
- The window `Icc lo hi` stands for the source's `n ∼ N` with `N` read as `hi`; the
  constraint `hi ≤ 2 * lo + 2` says the window is dyadic.
- The main term `∑ ω m / (ℓ * log (K m / ℓ))` of the first sieve sum and
  `∑ ω m / log (K m)` of the second are read from the displayed hypothesis.
- The error `≪ ∑ ω / (log N) ^ 100` is stated as an upper bound on the absolute value.
- The scale `x` of the source's Section 7 is `N / (3 Q)` here, so `hi ≍ x` and the ratio
  of the logarithms is bounded in the assembly.

AI wrote the Lean code. The binary Goldbach conjecture is OPEN.
-/
import LeanLab.Teravainen2016.Prop51Split1122b

open Finset
open MeasureTheory intervalIntegral
open scoped Classical

namespace LeanLab.Teravainen2016

/-! ### Private helpers -/

/-- The singular product is at least one whenever no local condition is obstructed: at
`p ∣ K` the residue `n ↦ K n + c` is constant, so the local factor is `(1 - 2/p)⁻¹` or
`(1 - 1/p)⁻¹` when the coprimality conditions hold, and `1` at `p = 3`. -/
private theorem split71_singularS_ge_one' {K : ℤ} (hK : 1 ≤ K) {c : ℤ}
    (hc : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ K →
      (c : ℤ) % (p : ℤ) ≠ 0 ∧ (p % 4 = 3 → (c : ℤ) % (p : ℤ) ≠ 1)) :
    1 ≤ singularS K c := by
  have hKnat : ((K.natAbs : ℕ) : ℤ) = K := Int.natAbs_of_nonneg (by omega)
  unfold singularS
  apply Finset.one_le_prod
  intro p hp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpK : (p : ℤ) ∣ K := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hc2 : (p : ℤ) ∣ ((K.natAbs : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
    rwa [hKnat] at hc2
  by_cases hp3 : p = 3
  · simp only [singularLocal, if_pos (show p % 4 = 3 by omega), if_pos hp3]
  · obtain ⟨h0, h1⟩ := hc p hpP hp3 hpK
    have hp2 : 2 ≤ p := hpP.two_le
    have hKc : ∀ n : ℕ, (K * (n : ℤ) + c) % (p : ℤ) = c % (p : ℤ) := by
      intro n
      obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right hpK (n : ℤ)
      have he : K * (n : ℤ) + c = c + (p : ℤ) * k := by rw [hk]; ring
      rw [he, Int.add_mul_mod_self_right]
    by_cases hp4 : p % 4 = 3
    · simp only [singularLocal, if_pos hp4, if_neg hp3]
      have hempty : ((range p).filter (fun n : ℕ => (K * (n : ℤ) + c) % (p : ℤ) = 0 ∨
          (K * (n : ℤ) + c) % (p : ℤ) = 1)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
        simp only [mem_filter, mem_range] at hn
        obtain ⟨-, hcond⟩ := hn
        simp only [hKc n] at hcond
        rcases hcond with hcond | hcond
        · exact absurd hcond h0
        · exact h1 hp4 hcond
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_mul]
      have hp7 : 7 ≤ p := by
        by_contra hcon
        push_neg at hcon
        interval_cases p <;> simp at hp4 hp3
      have h2p : (2 : ℝ) / p ≤ 2 / 7 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp7)
      have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
      have hle : (1 - 2 / (p : ℝ)) ≤ 1 := by
        have hz : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
        linarith
      rw [inv_eq_one_div, one_le_div hpos]
      exact hle
    · simp only [singularLocal, if_neg hp4]
      have hempty : ((range p).filter (fun n : ℕ => (K * (n : ℤ) + c) % (p : ℤ) = 0)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
        simp only [mem_filter, mem_range] at hn
        obtain ⟨-, hcond⟩ := hn
        simp only [hKc n] at hcond
        exact absurd hcond h0
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_mul]
      have h1p : (1 : ℝ) / p ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp2)
      have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
      have hle : (1 - 1 / (p : ℝ)) ≤ 1 := by
        have hz : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      rw [inv_eq_one_div, one_le_div hpos]
      exact hle

/-- The shifted composed linear form `Q W m + (W c₀ + b)` is amenable: the coprimality at
`p ∣ Q` is the second clause of `QRes`, at `p ∣ W` it is the amenability of `W n + b`, and
condition (iii) keeps `j` and `t` since `W c₀` is divisible by `2 ^ (j + 2) * 3 ^ (2t + 1)`. -/
private theorem split71_amenable_QW {J w : ℕ} (_hJ : 5 ≤ J) {b : ℤ} (hb : Amenable (WW J w) b)
    {Q : ℕ} (hQ : 1 ≤ Q) {c₀ : ℕ} (hc : c₀ ∈ QRes Q (WW J w) b) :
    Amenable ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  simp only [QRes, Finset.mem_filter, Finset.mem_range] at hc
  obtain ⟨_hc₀lt, hcQ, hcs⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
    nlinarith [hb.1, h1]
  · exact dvd_mul_of_dvd_left hb.2.1 (Q : ℤ)
  · have hcW : IsCoprime (WW J w * c₀ + b) (WW J w) := by
      obtain ⟨u, v, huv⟩ := hb.2.2.1
      exact ⟨u, v - u * c₀, by linarith⟩
    exact hcQ.mul_right hcW
  · intro p hpP hp4 hp3 hpd
    rcases (Nat.prime_iff_prime_int.mp hpP).dvd_mul.mp hpd with hQd | hWd
    · exact hcs p hpP hp4 hp3 (Int.natCast_dvd_natCast.mp hQd)
    · refine hb.2.2.2.1 p hpP hp4 hp3 hWd (fun hd => ?_)
      have h1d : (p : ℤ) ∣ WW J w * c₀ := dvd_mul_of_dvd_right hWd _
      have h2d := dvd_sub hd h1d
      rwa [show WW J w * c₀ + b - 1 - WW J w * c₀ = b - 1 by ring] at h2d
  · obtain ⟨j, t, h, hj1, hj2, hj3⟩ := hb.2.2.2.2
    obtain ⟨W₁, hW₁⟩ := hj3
    refine ⟨j, t, 3 * W₁ * c₀ + h, ?_, ?_, dvd_mul_of_dvd_left hj3 (Q : ℤ)⟩
    · rw [show WW J w * c₀ + b - 1 = WW J w * c₀ + (b - 1) by ring, hj1, hW₁,
        pow_add (2 : ℤ) j 2, pow_succ (3 : ℤ) (2 * t)]
      ring
    · intro hd
      apply hj2
      have h12 : (3 : ℤ) ∣ 12 * W₁ * c₀ := ⟨4 * W₁ * c₀, by ring⟩
      have h2d := dvd_sub hd h12
      rwa [show 4 * (3 * W₁ * c₀ + h) + 1 - 12 * W₁ * c₀ = 4 * h + 1 by ring] at h2d

private theorem split71_singularS_ge_one {J w : ℕ} (hJ : 5 ≤ J) {b : ℤ}
    (hb : Amenable (WW J w) b) {Q : ℕ} (hQ : 1 ≤ Q) {c₀ : ℕ}
    (hc : c₀ ∈ QRes Q (WW J w) b) :
    1 ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  have ha := split71_amenable_QW hJ hb hQ hc
  refine split71_singularS_ge_one' ha.1 fun p hpP hp3 hpK => ⟨?_, ?_⟩
  · intro h0
    have hd : (p : ℤ) ∣ WW J w * c₀ + b := Int.dvd_of_emod_eq_zero h0
    obtain ⟨u, v, huv⟩ := ha.2.2.1
    have h1 : (p : ℤ) ∣ u * (WW J w * c₀ + b) + v * ((Q : ℤ) * WW J w) :=
      dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_right hpK v)
    rw [huv] at h1
    exact (Nat.prime_iff_prime_int.mp hpP).not_dvd_one h1
  · intro hp4 h1
    have hd : (p : ℤ) ∣ (WW J w * c₀ + b) - 1 := by
      rw [Int.dvd_iff_emod_eq_zero]
      have hp_pos : (1 : ℤ) < p := by exact_mod_cast hpP.one_lt
      have hsub : ((WW J w * c₀ + b) - 1) % (p : ℤ) =
          ((WW J w * c₀ + b) % (p : ℤ) - 1 % (p : ℤ)) % (p : ℤ) := Int.sub_emod _ _ _
      rw [hsub, h1, Int.emod_eq_of_lt (by norm_num) hp_pos, sub_self, Int.zero_emod]
    exact ha.2.2.2.1 p hpP hp4 hp3 hpK hd

/-- A fixed integer of at least one is eventually below any positive power of the
logarithm. -/
private theorem split71_eventually_le_log_rpow (W : ℤ) (hW : 1 ≤ W) (D : ℝ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (W : ℝ) ≤ Real.log N ^ D := by
  have hWa : (1 : ℝ) ≤ (W : ℝ) ^ (1 / D) :=
    Real.one_le_rpow (by exact_mod_cast hW) (by positivity)
  have ha0 : 0 < (W : ℝ) ^ (1 / D) := lt_of_lt_of_le zero_lt_one hWa
  have hceil1 : (1 : ℤ) ≤ ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ := by
    have h1 : (1 : ℝ) ≤ Real.exp ((W : ℝ) ^ (1 / D)) :=
      le_trans (by norm_num) (Real.exp_le_exp.mpr hWa)
    have h2 : Real.exp ((W : ℝ) ^ (1 / D)) ≤ (⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ : ℝ) :=
      Int.le_ceil _
    exact_mod_cast le_trans h1 h2
  refine ⟨Int.toNat ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ + 1, fun N hN => ?_⟩
  have hcast : ((⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ : ℤ) : ℝ) ≤ (N : ℝ) := by
    have h1 : ((Int.toNat ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ : ℕ) : ℤ)
        = ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ ≤ (N : ℤ) := by
      rw [← h1]; exact_mod_cast (by omega : Int.toNat ⌈Real.exp ((W : ℝ) ^ (1 / D))⌉ ≤ N)
    exact_mod_cast h2
  have hNge : Real.exp ((W : ℝ) ^ (1 / D)) ≤ (N : ℝ) :=
    le_trans (Int.le_ceil _) hcast
  have hlog : (W : ℝ) ^ (1 / D) ≤ Real.log N := by
    have h1 : (W : ℝ) ^ (1 / D) ≤ Real.log (Real.exp ((W : ℝ) ^ (1 / D))) :=
      (Real.log_exp _).ge
    exact h1.trans (Real.log_le_log (Real.exp_pos _) hNge)
  have hstep : ((W : ℝ) ^ (1 / D)) ^ D ≤ Real.log N ^ D :=
    Real.rpow_le_rpow (le_of_lt ha0) hlog hD.le
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ W)
  have hEq : ((W : ℝ) ^ (1 / D)) ^ D = (W : ℝ) := by
    rw [← Real.rpow_mul hW0 (1 / D) D, show (1 / D) * D = 1 by field_simp, Real.rpow_one]
  rw [← hEq]
  exact hstep

/-- The residue class `n ≡ c₀ (mod Q)` of a set `S` is the image of the rescaled window:
with `c₀ < Q`, `n ↦ (n - c₀) / Q` reindexes the sums. -/
private theorem split71_reindex {S : Finset ℕ} {Q : ℕ} (hQ : 1 ≤ Q) {c₀ : ℕ} (hc₀ : c₀ < Q)
    {lo hi : ℕ} (hM : ∀ m : ℕ, m ∈ Finset.Icc lo hi ↔ (Q * m + c₀ : ℕ) ∈ S)
    (f : ℕ → ℝ) :
    (∑ n ∈ S.filter (fun n => n % Q = c₀), f n)
      = ∑ m ∈ Finset.Icc lo hi, f (Q * m + c₀) := by
  have hinj : ∀ m ∈ Finset.Icc lo hi, ∀ m' ∈ Finset.Icc lo hi,
      (Q * m + c₀ : ℕ) = (Q * m' + c₀ : ℕ) → m = m' := by
    intro m _ m' _ h
    have hmul : Q * m = Q * m' := by omega
    exact Nat.mul_left_cancel (by omega : 0 < Q) hmul
  have himg : (Finset.Icc lo hi).image (fun m => Q * m + c₀)
      = S.filter (fun n => n % Q = c₀) := by
    apply Finset.ext
    intro n
    constructor
    · intro hmem
      obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hmem
      subst hmn
      refine Finset.mem_filter.mpr ⟨(hM m).mp hm, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀]
    · intro hn
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have hQm : Q * (n / Q) + c₀ = n := by
        have hdm := Nat.div_add_mod n Q
        rw [h2] at hdm
        exact hdm
      exact Finset.mem_image.mpr ⟨n / Q, (hM (n / Q)).mpr (by rw [hQm]; exact h1), hQm⟩
  rw [← himg, Finset.sum_image (by
    intro x hx y hy hxy
    exact hinj x hx y hy hxy)]

/-! ### The leaves -/

/-- LEAF: Theorem 6.5, page 22 of Teravainen 2016: the weighted lower bound sieve for good
values of `K m + b` on a dyadic window `Icc lo hi` from Hypothesis 6.4 and display 6.1.
Class HARD. -/
theorem sieve65_lower_of_hyp64 :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ lo hi : ℕ, 2 ≤ lo → hi ≤ 2 * lo + 2 →
      ∀ κ : ℕ, ∀ K : ℤ, 1 ≤ K → (K : ℝ) ≤ Real.log hi ^ κ → ∀ b : ℤ, Amenable K b →
      ∀ ρ₁ ρ₂ σ : ℝ, 1 / 3 < ρ₂ → ρ₂ < ρ₁ → ρ₁ < 1 / 2 → 3 < σ → σ < 4 →
      (1 / (2 * Real.sqrt ρ₂)) * (∫ t in (1 : ℝ)..(ρ₂ * σ), 1 / Real.sqrt (t * (t - 1))) >
        1 / (2 * ρ₁) * (∫ t in (2 : ℝ)..σ,
          Real.log (t - 1) / (t * Real.sqrt (1 - t / σ))) + 1 / (10 : ℝ) ^ 10 →
      ∀ ω : ℕ → ℝ, (∀ m, 0 ≤ ω m) →
(∀ g : ℕ → ℂ,
      (∃ β γ : ℕ → ℂ,
          (∀ k : ℕ, 1 ≤ k → ‖β k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
          (∀ m : ℕ, 1 ≤ m → ‖γ m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m) ∧
          ∀ ℓ : ℕ, 1 ≤ ℓ → g ℓ = ∑ a ∈ (range ℓ).filter
              (fun (a : ℕ) => ((hi : ℝ) ^ (1 / σ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (hi : ℝ) ^ (1 - 1 / σ) ∧ a ∣ ℓ)),
            β a * γ (ℓ / a)) →
      ‖∑ d ∈ (range hi).filter
            (fun (d : ℕ) => 1 ≤ d ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₁ ∧ Nat.Coprime d K.natAbs),
            (if ∃ r : ℕ, ∃ p : Fin r → ℕ,
                (∀ i : Fin r, (p i).Prime) ∧
                (∀ i j : Fin r, i.val < j.val → p j < p i) ∧
                (∀ i : Fin r, (p i : ℝ) ≤ (hi : ℝ) ^ ((1 : ℝ) / 5)) ∧
                d = ∏ i, p i ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₁ ∧
                (∀ j : ℕ, ∀ hj : 2 * j < r,
                  ((∏ i ∈ (range (2 * j)).attach,
                      p ⟨i.val, Nat.lt_trans (mem_range.mp i.2) hj⟩ : ℝ) *
                    (p ⟨2 * j, hj⟩ : ℝ) ^ 2 ≤ (hi : ℝ) ^ ρ₁))
              then (-1 : ℝ) ^ (Nat.primeFactors d).card else 0) *
            ∑ ℓ ∈ (range hi).filter
              (fun (ℓ : ℕ) => 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (hi : ℝ) ^ ((9 : ℝ) / 10) ∧
                Nat.gcd ℓ K.natAbs = Nat.gcd (b - 1).natAbs K.natAbs ∧ Nat.Coprime ℓ d),
              g ℓ *
                (((∑ m ∈ Icc lo hi,
                    ω m * if ∃ p : ℕ, p.Prime ∧ (K * (m : ℤ) + b) = (ℓ : ℤ) * p + 1 ∧
                      (K * (m : ℤ) + b) % (d : ℤ) = 0 then 1 else 0 : ℝ) -
                  (1 / (Nat.totient d : ℝ)) *
                    (((K : ℝ) /
                        (Nat.totient (K.natAbs / Nat.gcd (b - 1).natAbs K.natAbs) : ℝ)) *
                      (∑ m ∈ Icc lo hi,
                        ω m / ((ℓ : ℝ) * Real.log ((K : ℝ) * m / (ℓ : ℝ)))))) : ℂ)‖ ≤
        (∑ m ∈ Icc lo hi, ω m) / Real.log hi ^ 100 ∧
      |(∑ d ∈ (range hi).filter
            (fun (d : ℕ) => 1 ≤ d ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₂ ∧ Nat.Coprime d K.natAbs),
            (if ∃ r : ℕ, ∃ p : Fin r → ℕ,
                (∀ i : Fin r, (p i).Prime) ∧
                (∀ i j : Fin r, i.val < j.val → p j < p i) ∧
                (∀ i : Fin r, (p i : ℝ) ≤ (hi : ℝ) ^ (1 / σ)) ∧
                d = ∏ i, p i ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₂ ∧
                (∀ j : ℕ, ∀ hj : 2 * j + 1 < r,
                  (∏ i ∈ (range (2 * j + 1)).attach,
                      p ⟨i.val, Nat.lt_trans (mem_range.mp i.2) hj⟩ : ℝ) *
                    (p ⟨2 * j + 1, hj⟩ : ℝ) ^ 2 ≤ (hi : ℝ) ^ ρ₂)
              then (-1 : ℝ) ^ (Nat.primeFactors d).card else 0) *
          ((∑ m ∈ Icc lo hi,
                ω m * if 0 < K * (m : ℤ) + b ∧ (K * (m : ℤ) + b).toNat.Prime ∧
                  (K * (m : ℤ) + b - 1) % (d : ℤ) = 0 then 1 else 0 : ℝ) -
            (1 / (Nat.totient d : ℝ)) *
              (((K : ℝ) / (Nat.totient K.natAbs : ℝ)) *
                (∑ m ∈ Icc lo hi, ω m / Real.log ((K : ℝ) * m)))))| ≤
        (∑ m ∈ Icc lo hi, ω m) / Real.log hi ^ 100) →
      δ₀ * singularS K b * ((∑ m ∈ Icc lo hi, ω m) / Real.log hi ^ ((3 : ℝ) / 2)) ≤
        (∑ m ∈ Icc lo hi, if Good (K * (m : ℤ) + b) then ω m else 0) + C₁ * Real.sqrt hi := by
  sorry

/-- LEAF: Sections 8 to 10 of Teravainen 2016: Hypothesis 6.4 for the Fourier weight
`m ↦ χ (t - (Q m + c₀))` on the rescaled window `Icc lo hi` of the `dyad N` residue class
`c₀ (mod Q)`, with the linear form `Q W m + (W c₀ + b)`. Class HARD. -/
theorem hyp64_of_fourier_weight :
    ∀ Cc : ℕ, ∃ A : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
    ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
      (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
    ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
    ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ ρ₁ ρ₂ σ : ℝ, 1 / 3 < ρ₂ → ρ₂ < ρ₁ → ρ₁ < 1 / 2 → 3 < σ → σ < 4 →
      ∃ lo hi : ℕ, 2 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 2 * lo + 2 ∧
        (∀ m : ℕ, m ∈ Finset.Icc lo hi ↔ (Q * m + c₀ : ℕ) ∈ dyad N) ∧
(∀ g : ℕ → ℂ,
      (∃ β γ : ℕ → ℂ,
          (∀ k : ℕ, 1 ≤ k → ‖β k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
          (∀ m : ℕ, 1 ≤ m → ‖γ m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m) ∧
          ∀ ℓ : ℕ, 1 ≤ ℓ → g ℓ = ∑ a ∈ (range ℓ).filter
              (fun (a : ℕ) => ((hi : ℝ) ^ (1 / σ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (hi : ℝ) ^ (1 - 1 / σ) ∧ a ∣ ℓ)),
            β a * γ (ℓ / a)) →
      ‖∑ d ∈ (range hi).filter
            (fun (d : ℕ) => 1 ≤ d ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₁ ∧ Nat.Coprime d ((Q : ℤ) * WW J w).natAbs),
            (if ∃ r : ℕ, ∃ p : Fin r → ℕ,
                (∀ i : Fin r, (p i).Prime) ∧
                (∀ i j : Fin r, i.val < j.val → p j < p i) ∧
                (∀ i : Fin r, (p i : ℝ) ≤ (hi : ℝ) ^ ((1 : ℝ) / 5)) ∧
                d = ∏ i, p i ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₁ ∧
                (∀ j : ℕ, ∀ hj : 2 * j < r,
                  ((∏ i ∈ (range (2 * j)).attach,
                      p ⟨i.val, Nat.lt_trans (mem_range.mp i.2) hj⟩ : ℝ) *
                    (p ⟨2 * j, hj⟩ : ℝ) ^ 2 ≤ (hi : ℝ) ^ ρ₁))
              then (-1 : ℝ) ^ (Nat.primeFactors d).card else 0) *
            ∑ ℓ ∈ (range hi).filter
              (fun (ℓ : ℕ) => 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (hi : ℝ) ^ ((9 : ℝ) / 10) ∧
                Nat.gcd ℓ ((Q : ℤ) * WW J w).natAbs = Nat.gcd ((WW J w * c₀ + b) - 1).natAbs ((Q : ℤ) * WW J w).natAbs ∧ Nat.Coprime ℓ d),
              g ℓ *
                (((∑ m ∈ Icc lo hi,
                    χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) * if ∃ p : ℕ, p.Prime ∧ ((Q : ℤ) * WW J w * m + (WW J w * c₀ + b)) = (ℓ : ℤ) * p + 1 ∧
                      ((Q : ℤ) * WW J w * m + (WW J w * c₀ + b)) % (d : ℤ) = 0 then 1 else 0 : ℝ) -
                  (1 / (Nat.totient d : ℝ)) *
                    ((((Q : ℤ) * WW J w : ℝ) /
                        (Nat.totient (((Q : ℤ) * WW J w).natAbs / Nat.gcd ((WW J w * c₀ + b) - 1).natAbs ((Q : ℤ) * WW J w).natAbs) : ℝ)) *
                      (∑ m ∈ Icc lo hi,
                        χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) / ((ℓ : ℝ) * Real.log (((Q : ℤ) * WW J w : ℝ) * m / (ℓ : ℝ)))))) : ℂ)‖ ≤
        (∑ m ∈ Icc lo hi, χ (t - ((Q : ℤ) * m + (c₀ : ℤ)))) / Real.log hi ^ 100 ∧
      |(∑ d ∈ (range hi).filter
            (fun (d : ℕ) => 1 ≤ d ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₂ ∧ Nat.Coprime d ((Q : ℤ) * WW J w).natAbs),
            (if ∃ r : ℕ, ∃ p : Fin r → ℕ,
                (∀ i : Fin r, (p i).Prime) ∧
                (∀ i j : Fin r, i.val < j.val → p j < p i) ∧
                (∀ i : Fin r, (p i : ℝ) ≤ (hi : ℝ) ^ (1 / σ)) ∧
                d = ∏ i, p i ∧ (d : ℝ) ≤ (hi : ℝ) ^ ρ₂ ∧
                (∀ j : ℕ, ∀ hj : 2 * j + 1 < r,
                  (∏ i ∈ (range (2 * j + 1)).attach,
                      p ⟨i.val, Nat.lt_trans (mem_range.mp i.2) hj⟩ : ℝ) *
                    (p ⟨2 * j + 1, hj⟩ : ℝ) ^ 2 ≤ (hi : ℝ) ^ ρ₂)
              then (-1 : ℝ) ^ (Nat.primeFactors d).card else 0) *
          ((∑ m ∈ Icc lo hi,
                χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) * if 0 < (Q : ℤ) * WW J w * m + (WW J w * c₀ + b) ∧ ((Q : ℤ) * WW J w * m + (WW J w * c₀ + b)).toNat.Prime ∧
                  ((Q : ℤ) * WW J w * m + (WW J w * c₀ + b) - 1) % (d : ℤ) = 0 then 1 else 0 : ℝ) -
            (1 / (Nat.totient d : ℝ)) *
              ((((Q : ℤ) * WW J w : ℝ) / (Nat.totient ((Q : ℤ) * WW J w).natAbs : ℝ)) *
                (∑ m ∈ Icc lo hi, χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) / Real.log (((Q : ℤ) * WW J w : ℝ) * m)))))| ≤
        (∑ m ∈ Icc lo hi, χ (t - ((Q : ℤ) * m + (c₀ : ℤ)))) / Real.log hi ^ 100) := by
  sorry

/-- LEAF: display 6.1, page 22 of Teravainen 2016: the numerical integral margin at
`ρ₁ = 1/2 - ε`, `ρ₂ = 3/7 - ε`, `σ = 3 + ε` for one small `ε` with `0 < ε ≤ 1 / 100`.
Class MEDIUM. -/
theorem sieveH_small :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧
      (1 / (2 * Real.sqrt (3 / 7 - ε))) * (∫ t in (1 : ℝ)..((3 / 7 - ε) * (3 + ε)), 1 / Real.sqrt (t * (t - 1))) >
        1 / (2 * (1 / 2 - ε)) * (∫ t in (2 : ℝ)..(3 + ε),
          Real.log (t - 1) / (t * Real.sqrt (1 - t / (3 + ε)))) + 1 / (10 : ℝ) ^ 10 := by
  sorry

/-! ### The assembly -/

/-- The sealed statement, from the three leaves: the sieve lower bound on the rescaled
window, the reindexing back to the `dyad N` residue class, and the absorption of the
square-root error and of the `ε N / Q` bracket term into the choice of `N₀` and the
factor `1 / 8` on `δ₀`. -/
set_option maxHeartbeats 1000000 in
theorem display71_dyad_split : Display71On dyad := by
  obtain ⟨δs, hδs, C₁, hC₁, H65⟩ := sieve65_lower_of_hyp64
  obtain ⟨ε, hε0, hε100, hH⟩ := sieveH_small
  have hρ2 : (1:ℝ) / 3 < 3 / 7 - ε := by linarith
  have hρ21 : 3 / 7 - ε < 1 / 2 - ε := by norm_num
  have hρ1 : 1 / 2 - ε < 1 / 2 := by linarith
  have hσ3 : (3:ℝ) < 3 + ε := by linarith
  have hσ4 : 3 + ε < 4 := by linarith
  refine ⟨δs / 8, by linarith, ?_⟩
  intro Cc
  obtain ⟨A, HA⟩ := hyp64_of_fourier_weight Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw eps hε'
  have hW1 : (1 : ℤ) ≤ WW J w := WW_pos' J w
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 96
    (((A * (3 * Cc) ^ Cc : ℕ) : ℝ))
  obtain ⟨N₂, hN₂⟩ := eventually_log_rpow_le_sqrt (2 * C₁ / (δs * eps))
    (3 / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)
  have hW2 : (1 : ℤ) ≤ ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero))
  have hWW2 : (1 : ℤ) ≤ ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) : ℤ) * WW J w := by
    nlinarith [hW2, hW1]
  obtain ⟨N₃, hN₃⟩ := split71_eventually_le_log_rpow
    ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) * (WW J w)) hWW2 1001 (by norm_num)
  obtain ⟨N₄, HAp⟩ := HA J w hJ hw hCw eps hε'
  refine ⟨max (max (max N₁ N₂) (max (max N₃ N₄) (N₃ * N₃))) 1000000, ?_⟩
  intro χ hχ0 c α hcα hrep N hN Q hQ1 hQB hAd b hb0 hbW hamen t ht c₀ hc₀
  have hNmax : (max (max (max N₁ N₂) (max (max N₃ N₄) (N₃ * N₃))) 1000000 : ℕ) ≤ N := hN
  have hN₁le : (N₁ : ℕ) ≤ N := by
    refine le_trans (le_trans (le_max_left N₁ N₂)
      (le_max_left (max N₁ N₂) (max (max N₃ N₄) (N₃ * N₃)))) hNmax
  have hN₂le : (N₂ : ℕ) ≤ N := by
    refine le_trans (le_trans (le_max_right N₁ N₂)
      (le_max_left (max N₁ N₂) (max (max N₃ N₄) (N₃ * N₃)))) hNmax
  have hN₄le : (N₄ : ℕ) ≤ N := by
    refine le_trans (le_trans (le_max_right N₃ N₄)
      (le_max_right (max N₃ N₄) (N₃ * N₃))) hNmax
  have hN₃sq : (N₃ : ℕ) * N₃ ≤ N := by
    refine le_trans (le_max_right (max N₃ N₄) (N₃ * N₃)) hNmax
  have hN₆ : (1000000 : ℕ) ≤ N := le_trans (le_max_right _ _) hNmax
  have hQc : c₀ < Q := mem_range.mp (mem_filter.mp hc₀).1
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogNpos : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast hN₆)
  -- Q ≤ √N / 96 and the window-size bounds
  have hQ96 : (Q : ℝ) ≤ Real.sqrt N / 96 := by
    have h1 : (96 : ℝ) * Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) ≤ Real.sqrt N :=
      hN₁ N hN₁le
    have h2 : (Q : ℝ) ≤ Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := hQB
    have h3 : (96 : ℝ) * (Q : ℝ) ≤ Real.sqrt N :=
      le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 96)]
    linarith
  have h3Q : ((3 * Q : ℕ) : ℝ) ≤ (N : ℝ) / 32 := by
    rw [le_div_iff₀ (by norm_num)]
    have h4 : ((96 * Q : ℕ) : ℝ) = 96 * (Q : ℝ) := by push_cast; ring
    calc ((3 * Q : ℕ) : ℝ) * 32 = ((96 * Q : ℕ) : ℝ) := by push_cast; ring
      _ = 96 * (Q : ℝ) := h4
      _ ≤ Real.sqrt N := by linarith [hQ96]
      _ ≤ (N : ℝ) := Real.sqrt_le_self hN1
  have h32 : (32 : ℝ) ≤ (N : ℝ) / (3 * Q) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 3 * Q))]
    have h3Q' : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) / 32 := by
      have : ((3 * Q : ℕ) : ℝ) = 3 * (Q : ℝ) := by push_cast; ring
      linarith
    linarith
  have h32sqrt : (32 : ℝ) * Real.sqrt N ≤ (N : ℝ) / (3 * Q) := by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 3 * Q))]
    have h1 : 96 * (Q : ℝ) ≤ Real.sqrt N := by linarith [hQ96]
    have h3 : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith [h1, h3]
  -- the leaf-2 instance
  obtain ⟨lo, hi, hlo2, hlohi, hhi2, hM, hHyp⟩ :=
    HAp χ hχ0 c α hcα hrep N hN₄le Q hQ1 hQB hAd b hb0 hbW hamen t ht c₀ hc₀
      (1 / 2 - ε) (3 / 7 - ε) (3 + ε) hρ2 hρ21 hρ1 hσ3 hσ4
  have hMlo : (Q * lo + c₀ : ℕ) ∈ dyad N :=
    (hM lo).mp (Finset.mem_Icc.mpr ⟨le_refl lo, hlohi⟩)
  have hMhi : (Q * hi + c₀ : ℕ) ∈ dyad N :=
    (hM hi).mp (Finset.mem_Icc.mpr ⟨hlohi, le_refl hi⟩)
  simp only [dyad, mem_filter, mem_range] at hMlo hMhi
  have hloBound : (N : ℝ) / (3 * Q) - 1 ≤ ((lo : ℕ) : ℝ) := by
    have h2 : (N : ℝ) / 3 ≤ ((Q * lo + c₀ : ℕ) : ℝ) := hMlo.2.1
    have h3 : ((Q * lo + c₀ : ℕ) : ℝ) = (Q : ℝ) * lo + c₀ := by push_cast; ring
    rw [h3] at h2
    have h4 : (N : ℝ) / (3 * Q) ≤ ((lo : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [h2, hQr, (by exact_mod_cast hQc : ((c₀ : ℕ) : ℝ) < (Q : ℝ))]
    linarith
  have hhiBound : ((hi : ℕ) : ℝ) ≤ (N : ℝ) * 2 / (3 * Q) := by
    have h2 : ((Q * hi + c₀ : ℕ) : ℝ) < (N : ℝ) * 2 / 3 := hMhi.2.2
    have h3 : ((Q * hi + c₀ : ℕ) : ℝ) = (Q : ℝ) * hi + c₀ := by push_cast; ring
    rw [h3] at h2
    have h4 : (Q : ℝ) * hi < (N : ℝ) * 2 / 3 := by linarith [(by positivity : (0 : ℝ) ≤ c₀)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h4, hQr]
  have hhiN : ((hi : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h2 : ((Q * hi + c₀ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hMhi.1
    have h3 : ((Q * hi + c₀ : ℕ) : ℝ) = (Q : ℝ) * hi + c₀ := by push_cast; ring
    rw [h3] at h2
    nlinarith [h2, hQr, (by positivity : (0 : ℝ) ≤ c₀)]
  have hi300 : 300 ≤ hi := by
    have h1 : ((lo : ℕ) : ℝ) ≤ ((hi : ℕ) : ℝ) := by exact_mod_cast hlohi
    have h2 : (1000 : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hN₆
    have h3 : (300 : ℝ) ≤ ((hi : ℕ) : ℝ) := by nlinarith [h32sqrt, hloBound, h1, h2]
    exact_mod_cast h3
  have hhi30 : (30 : ℝ) * Real.sqrt N ≤ ((hi : ℕ) : ℝ) := by
    have h1 : ((lo : ℕ) : ℝ) ≤ ((hi : ℕ) : ℝ) := by exact_mod_cast hlohi
    have h2 : (2 : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by omega : 4 ≤ N)
    nlinarith [h32sqrt, hloBound, h1, h2]
  have hloghi : (0 : ℝ) < Real.log ((hi : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < hi))
  have hlogN3Q : (0 : ℝ) < Real.log ((N : ℝ) / (3 * Q)) :=
    Real.log_pos (by linarith [h32])
  have hlogNhi : Real.log N ≤ 2 * Real.log ((hi : ℕ) : ℝ) := by
    have h2 : Real.log (30 * Real.sqrt N) ≤ Real.log ((hi : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hhi30
    have h3 : Real.log (30 * Real.sqrt N)
        = Real.log 30 + (1 / 2) * Real.log N := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity)]
      ring
    have hlog30 : (0 : ℝ) ≤ Real.log 30 := Real.log_nonneg (by norm_num)
    linarith [h2, h3, hlog30]
  -- the sieve instance
  have hK1 : (1 : ℤ) ≤ (Q : ℤ) * WW J w := by
    have hQ1z : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ1
    nlinarith [hW1, hQ1z]
  have hWlog : ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) : ℝ) * (WW J w : ℝ)
      ≤ Real.log ((hi : ℕ) : ℝ) ^ (1001 : ℝ) := by
    have hN3hi : N₃ ≤ hi := by
      have h4 : ((N₃ : ℕ) : ℝ) ≤ Real.sqrt N := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : ((N₃ : ℕ) : ℝ) ^ 2 = ((N₃ * N₃ : ℕ) : ℝ) := by push_cast; ring
        rw [this]
        exact_mod_cast hN₃sq
      have h5 : ((N₃ : ℕ) : ℝ) ≤ ((hi : ℕ) : ℝ) := by nlinarith [h4, hhi30]
      exact_mod_cast h5
    have hstep := hN₃ hi hN3hi
    simpa [Int.cast_mul, Int.cast_natCast] using hstep
  have hKbound' : ((Q : ℝ) * (WW J w : ℝ))
      ≤ Real.log ((hi : ℕ) : ℝ) ^ (((1001 + A * (3 * Cc) ^ Cc : ℕ) : ℕ) : ℝ) := by
    have hQ2 : (Q : ℝ) ≤ ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) : ℝ) *
        Real.log ((hi : ℕ) : ℝ) ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := by
      have hq1 : (Q : ℝ) ≤ (2 * Real.log ((hi : ℕ) : ℝ)) ^
          (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := by
        calc (Q : ℝ) ≤ Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := by
                simpa [Real.rpow_natCast] using hQB
          _ ≤ (2 * Real.log ((hi : ℕ) : ℝ)) ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow (le_of_lt hlogNpos) hlogNhi (by positivity)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hloghi), Real.rpow_natCast] at hq1
      simpa using hq1
    calc (Q : ℝ) * (WW J w : ℝ)
        ≤ ((2 ^ (A * (3 * Cc) ^ Cc) : ℕ) : ℝ) * (WW J w : ℝ) *
            Real.log ((hi : ℕ) : ℝ) ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hQ2 (by exact_mod_cast (by omega : (0 : ℤ) ≤ WW J w))
          linarith
      _ ≤ Real.log ((hi : ℕ) : ℝ) ^ (1001 : ℝ) * Real.log ((hi : ℕ) : ℝ) ^
            (((A * (3 * Cc) ^ Cc : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hWlog (by positivity)
      _ = Real.log ((hi : ℕ) : ℝ) ^ (((1001 + A * (3 * Cc) ^ Cc : ℕ) : ℕ) : ℝ) := by
          rw [← Real.rpow_add hloghi 1001 (((A * (3 * Cc) ^ Cc : ℕ) : ℝ))]
          congr 1
          push_cast
          ring
  have hKbound : (((Q : ℤ) * WW J w : ℤ) : ℝ)
      ≤ Real.log ((hi : ℕ) : ℝ) ^ (1001 + A * (3 * Cc) ^ Cc) := by
    rw [Int.cast_mul, Int.cast_natCast, ← Real.rpow_natCast]
    exact hKbound'
  have hS1 : 1 ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) :=
    split71_singularS_ge_one hJ hamen hQ1 hc₀
  set S : ℝ := singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) with hSdef
  set X : ℝ := ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) with hXdef
  set G : ℝ := ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) with hGdef
  set Lx : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) with hLxdef
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun n _ => hχ0 _
  have hLx0 : 0 ≤ Lx := by
    refine Real.rpow_nonneg (Real.log_nonneg ?_) _
    linarith [h32]
  -- reindexing
  have hcast : ∀ m : ℕ, (((Q * m + c₀ : ℕ) : ℤ)) = (Q : ℤ) * m + (c₀ : ℤ) := by
    intro m; push_cast; ring
  have hXeq : X = ∑ m ∈ Finset.Icc lo hi, χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) := by
    rw [hXdef, split71_reindex hQ1 hQc hM (fun n => χ (t - (n : ℤ)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcast m]
  have hGeq : G = ∑ m ∈ Finset.Icc lo hi,
      (if Good (WW J w * (((Q * m + c₀ : ℕ) : ℤ)) + b)
        then χ (t - ((Q : ℤ) * m + (c₀ : ℤ))) else 0) := by
    rw [hGdef, Finset.filter_comm, Finset.sum_filter,
      split71_reindex hQ1 hQc hM
        (fun n => if Good (WW J w * (n : ℤ) + b) then χ (t - (n : ℤ)) else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcast m]
  -- the sieve bound in terms of X and G
  have hs := H65 lo hi hlo2 hhi2 (1001 + A * (3 * Cc) ^ Cc) ((Q : ℤ) * WW J w) hK1 hKbound
    (WW J w * c₀ + b) (split71_amenable_QW hJ hamen hQ1 hc₀)
    (1 / 2 - ε) (3 / 7 - ε) (3 + ε) hρ2 hρ21 hρ1 hσ3 hσ4 hH
    (fun m => χ (t - ((Q : ℤ) * m + (c₀ : ℤ)))) (fun m => hχ0 _) hHyp
  simp only [] at hs
  rw [← hSdef] at hs
  rw [← hXeq] at hs
  have hgood : ∀ m : ℕ, ((Q : ℤ) * WW J w * m + (WW J w * c₀ + b))
      = (WW J w * (((Q * m + c₀ : ℕ) : ℤ)) + b) := by
    intro m; push_cast; ring
  rw [Finset.sum_congr rfl (fun m (_ : m ∈ Finset.Icc lo hi) => by rw [hgood m])] at hs
  rw [← hGeq] at hs
  -- absorb
  set A₁ : ℝ := Real.log ((hi : ℕ) : ℝ) ^ ((3 : ℝ) / 2) with hA₁def
  have hA₁0 : 0 < A₁ := Real.rpow_pos_of_pos hloghi _
  have hs3 : δs * S * X ≤ A₁ * G + C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) := by
    have e1 : δs * S * X = A₁ * (δs * S * (X / A₁)) := by
      field_simp
    calc δs * S * X = A₁ * (δs * S * (X / A₁)) := e1
      _ ≤ A₁ * (G + C₁ * Real.sqrt ((hi : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (le_of_lt hA₁0)
      _ = A₁ * G + C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) := by ring
  have hA₁Lx : A₁ ≤ 8 * Lx := by
    have h1 : Real.log ((hi : ℕ) : ℝ) ≤ 4 * Real.log ((N : ℝ) / (3 * Q)) := by
      have h2 : Real.log ((hi : ℕ) : ℝ) ≤ Real.log ((N : ℝ) * 2 / (3 * Q)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) hhiBound
      have h3 : (N : ℝ) * 2 / (3 * Q) = 2 * ((N : ℝ) / (3 * Q)) := by ring
      have h4 : Real.log ((N : ℝ) * 2 / (3 * Q))
          = Real.log ((N : ℝ) / (3 * Q)) + Real.log 2 := by
        rw [h3, Real.log_mul (by norm_num) (by positivity), add_comm]
      have h5 : Real.log 2 ≤ 3 * Real.log ((N : ℝ) / (3 * Q)) := by
        have h6 : Real.log 32 ≤ Real.log ((N : ℝ) / (3 * Q)) :=
          Real.log_le_log (by norm_num) h32
        have h7 : Real.log 32 = 5 * Real.log 2 := by
          have h8 : Real.log 32 = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by norm_num
          rw [h8, Real.log_pow]
          norm_num
        have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      rw [h4] at h2
      linarith
    have h2 : A₁ ≤ (4 * Real.log ((N : ℝ) / (3 * Q))) ^ ((3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow (le_of_lt hloghi) h1 (by norm_num)
    have h3 : (4 * Real.log ((N : ℝ) / (3 * Q))) ^ ((3 : ℝ) / 2) = 8 * Lx := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hlogN3Q)]
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 2)) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      rfl
    rw [h3] at h2
    exact h2
  have hAbs : C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) ≤ δs * eps * (N : ℝ) / Q := by
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
    have hQsqrt : Real.sqrt Q ≤ Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) := by
      have h1 : (Q : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ))) ^ ((1 : ℝ) / 2) := by
        refine Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hQB) (by norm_num)
      rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (le_of_lt hlogNpos) ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) ((1 : ℝ) / 2)] at h1
      rw [show ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) * (1 / 2)
          = ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2 by ring] at h1
      exact h1
    have hlogle : A₁ ≤ Real.log N ^ ((3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow (le_of_lt hloghi) ?_ (by norm_num)
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) hhiN
    have hhi_le : Real.sqrt ((hi : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / Q) := by
      refine Real.sqrt_le_sqrt ?_
      have : (N : ℝ) * 2 / (3 * (Q : ℝ)) ≤ (N : ℝ) / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQ0]
        nlinarith [hQr, hN1]
      linarith [hhiBound]
    have hsplit : Real.sqrt ((N : ℝ) / Q) * Q = Real.sqrt N * Real.sqrt Q := by
      have h1 : Real.sqrt ((N : ℝ) / Q) = Real.sqrt N / Real.sqrt Q :=
        Real.sqrt_div (by positivity) Q
      have hQs : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr hQ0
      rw [h1, div_mul_eq_mul_div, div_eq_iff hQs.ne']
      rw [mul_assoc, Real.mul_self_sqrt hQ0.le]
    have hN₂chain : C₁ * Real.log N ^ ((3 : ℝ) / 2) * Real.sqrt N *
        Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) ≤ δs * eps * (N : ℝ) / 2 := by
      have hsplit2 : Real.log N ^ ((3 : ℝ) / 2) *
          Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)
          = Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hlogNpos ((3 : ℝ) / 2)
          (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)]
      have hN₂' : ((2 * C₁ / (δs * eps)) : ℝ) *
          Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)
          ≤ Real.sqrt N := hN₂ N hN₂le
      have hstep : C₁ * Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) *
          Real.sqrt N ≤ δs * eps * (N : ℝ) / 2 := by
        have e1 : C₁ * Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)
            = (δs * eps / 2) * (((2 * C₁ / (δs * eps)) : ℝ) *
              Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)) := by
          field_simp
        calc C₁ * Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) * Real.sqrt N
            = (δs * eps / 2) * (((2 * C₁ / (δs * eps)) : ℝ) *
                Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)) *
                Real.sqrt N := by rw [e1]
          _ ≤ (δs * eps / 2) * Real.sqrt N * Real.sqrt N := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hN₂' (by positivity)) (Real.sqrt_nonneg _)
          _ = δs * eps * (N : ℝ) / 2 := by
                rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
      calc C₁ * Real.log N ^ ((3 : ℝ) / 2) * Real.sqrt N *
            Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)
          = C₁ * (Real.log N ^ ((3 : ℝ) / 2) *
              Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)) * Real.sqrt N := by ring
        _ = C₁ * Real.log N ^ ((3 : ℝ) / 2 + ((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) *
              Real.sqrt N := by rw [hsplit2]
        _ ≤ δs * eps * (N : ℝ) / 2 := hstep
    have hstep2 : C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) * Q ≤ δs * eps * (N : ℝ) := by
      calc C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) * Q
          ≤ C₁ * Real.log N ^ ((3 : ℝ) / 2) * Real.sqrt ((N : ℝ) / Q) * Q := by
            have h1 : C₁ * A₁ ≤ C₁ * Real.log N ^ ((3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hlogle hC₁
            have h2 : C₁ * A₁ * Real.sqrt ((hi : ℕ) : ℝ) ≤
                C₁ * Real.log N ^ ((3 : ℝ) / 2) * Real.sqrt ((N : ℝ) / Q) :=
              mul_le_mul h1 hhi_le (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 hQ0.le
        _ = C₁ * Real.log N ^ ((3 : ℝ) / 2) * (Real.sqrt N * Real.sqrt Q) := by
            rw [mul_assoc, hsplit]
        _ ≤ C₁ * Real.log N ^ ((3 : ℝ) / 2) *
              (Real.sqrt N * Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQsqrt (Real.sqrt_nonneg _)) (by positivity)
        _ = C₁ * Real.log N ^ ((3 : ℝ) / 2) * Real.sqrt N *
              Real.log N ^ (((A * (3 * Cc) ^ Cc : ℕ) : ℝ) / 2) := by ring
        _ ≤ δs * eps * (N : ℝ) := by linarith [hN₂chain, (by positivity : (0 : ℝ) ≤ δs * eps * (N : ℝ))]
    rw [le_div_iff₀ hQ0]
    exact hstep2
  -- the two cases
  rcases le_or_lt X (eps * (N : ℝ) / Q) with hXs | hXs
  · have hS0 : 0 ≤ S := by linarith [hS1]
    have ha0 : 0 ≤ (δs / 8) * S := mul_nonneg (by linarith) hS0
    have h1 : (δs / 8) * S * (X - eps * (N : ℝ) / Q) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos ha0
      linarith
    have h2 : 0 ≤ Lx * G := mul_nonneg hLx0 hG0
    linarith
  · have key : (δs / 8) * S * X ≤ (A₁ / 8) * G + (δs / 8) * eps * (N : ℝ) / Q := by
      have e1 : (δs / 8) * S * X = (δs * S * X) / 8 := by ring
      have e2 : (8 : ℝ) * ((A₁ / 8) * G + (δs / 8) * eps * (N : ℝ) / Q)
          = A₁ * G + δs * eps * (N : ℝ) / Q := by ring
      rw [e1, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith [hs3, hAbs, e2]
    have key2 : (A₁ / 8) * G ≤ Lx * G := by
      refine mul_le_mul_of_nonneg_right ?_ hG0
      linarith [hA₁Lx]
    have hexpand : (δs / 8) * S * (X - eps * (N : ℝ) / Q)
        = (δs / 8) * S * X - (δs / 8) * S * eps * (N : ℝ) / Q := by ring
    rw [hexpand]
    have hSge : (δs / 8) * eps * (N : ℝ) / Q
        ≤ (δs / 8) * S * eps * (N : ℝ) / Q := by
      have ha1 : 0 ≤ (δs / 8) * eps * (N : ℝ) / Q := by positivity
      have ha2 : ((δs / 8) * eps * (N : ℝ) / Q) * 1
          ≤ ((δs / 8) * eps * (N : ℝ) / Q) * S :=
        mul_le_mul_of_nonneg_left hS1 ha1
      linarith
    linarith [key, key2, hSge]

end LeanLab.Teravainen2016
