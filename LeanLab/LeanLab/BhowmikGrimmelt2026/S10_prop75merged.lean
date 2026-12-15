/-
S10, burst-20261124, step prop75merged. P0029 Bhowmik and Grimmelt 2026, Section 7, proof of
Proposition 7.5, pages 27 and 28.

Target: the merged estimate, the mean square over `N ≤ X` of `I - N 𝔖(N) - 𝓜 - 𝒵`, with `I`
the smoothed major arc integral at `R = X ^ ϑ`, `η = R ^ (-1/4)`, `T_q = η X q / R`. This is the
hypothesis `hmerged` of `leaf_main_iff_zero_pair_S10` and the conclusion of
`merged_of_prop75_S10` on branch claude/BhowmikGrimmelt2026-prop75main.

The paper's route from `I` to `N 𝔖(N) + 𝓜 + 𝒵`, which we split into four leaves:
* `leaf_char_expansion_S10`, display 7.10 page 27: `I` against the character expansion
  `Σ A_q(N; χ₁, χ₂) Σ_q^φ(N; χ₁, χ₂)` of display 7.11.
* `leaf_inner_lemma74_S10`, display 7.13 page 28: the first use of Lemma 7.4, on the inner
  sum over `n₂`, turning the character expansion into `innerExpS10`.
* `leaf_outer_lemma74_S10`, the pole pole, pole zero and zero zero display page 28: the second
  use of Lemma 7.4, on the outer sum over `n₁`, turning `innerExpS10` into the pole pole sum
  plus `𝓜` of display 7.15 plus `𝒵` of display 7.16.
* `leaf_pole_pole_S10`, the term `N 𝔖(N)` of display 7.17 page 28 with display 7.20 page 29 at
  `ρ₁ = ρ₂ = 1`: the pole pole sum against `N 𝔖(N)`.

Each leaf is a mean square estimate with the right hand side shape of display 7.17. The paper
states 7.10 and the two uses of 7.12 as identities up to `O_A(N ^ (-A))`; the mean square form
is what the assembly needs, and it is implied by the pointwise forms. `merged_split_S10` is
the assembly, without sorry, from the four leaves.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.Eq74
import LeanLab.BhowmikGrimmelt2026.Decomp107

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## Definitions, each the display it names -/

/-- `Σ_q^φ(N; χ₁, χ₂)`, display 7.11 page 27, at `T = T_q`:
`Σ_{n₁, n₂ ≥ 1} Λ(n₁) Λ(n₂) φ(n₁/N) φ(n₂/N) χ₁(n₁) χ₂(n₂) G_T(N - n₁ - n₂)`. The sum is
finite since `φ(n/N) = 0` for `n ≥ N`; `n = 0` has `Λ(0) = 0`. -/
noncomputable def SigPhiS10 (ϕ G : ℝ → ℝ) (N : ℕ) (T : ℝ) {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂) : ℂ :=
  ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
    ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
      GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂

/-- The right hand side of display 7.10 page 27: the sum over primitive `χ₁ mod r₁`,
`χ₂ mod r₂`, `r₁, r₂ ≤ R`, and `q ≤ R` of `A_q(N; χ₁, χ₂) Σ_q^φ(N; χ₁, χ₂)`; `Aq` vanishes
unless `[r₁, r₂] | q`. Indexed as in `EM`, with `r + 1` and `q + 1` for `r, q < ⌊R⌋`. -/
noncomputable def charExpS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ r₁ ∈ Finset.range ⌊R⌋₊, ∑ r₂ ∈ Finset.range ⌊R⌋₊,
    ∑ χ₁ : DirichletCharacter ℂ (r₁ + 1), ∑ χ₂ : DirichletCharacter ℂ (r₂ + 1),
      if χ₁.IsPrimitive ∧ χ₂.IsPrimitive then
        ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ₁ χ₂ N (q + 1) * SigPhiS10 ϕ G N (T (q + 1)) χ₁ χ₂
      else 0

/-- `Ψ_{n₁}(t) = φ(n₁/N) φ(t/N) G_T(N - n₁ - t)`, page 28, first line of Section 7.4. -/
noncomputable def PsiS10 (ϕ G : ℝ → ℝ) (N n₁ : ℕ) (T : ℝ) (t : ℝ) : ℝ :=
  ϕ (n₁ / N) * ϕ (t / N) * GT G T ((N : ℝ) - n₁ - t)

/-- The character expansion after the first use of Lemma 7.4, display 7.13 page 28: in each
`Σ_q^φ = Σ_{n₁} Λ(n₁) χ₁(n₁) Σ_{n₂} Λ(n₂) χ₂(n₂) Ψ_{n₁}(n₂)` the inner sum is replaced by
`1_{χ₂ = χ₀^{(1)}} ∫₀^∞ Ψ_{n₁} - Σ_{ρ₂} ∫₀^∞ Ψ_{n₁}(t) t^{ρ₂ - 1} dt`, zeros of `L(s, χ₂)`
with multiplicity, as in `Lemma74`. -/
noncomputable def innerExpS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ r₁ ∈ Finset.range ⌊R⌋₊, ∑ r₂ ∈ Finset.range ⌊R⌋₊,
    ∑ χ₁ : DirichletCharacter ℂ (r₁ + 1), ∑ χ₂ : DirichletCharacter ℂ (r₂ + 1),
      if χ₁.IsPrimitive ∧ χ₂.IsPrimitive then
        ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ₁ χ₂ N (q + 1) *
          ∑ n₁ ∈ Finset.range (N + 1), (vonMangoldt n₁ : ℂ) * χ₁ n₁ *
            ((if χ₂ = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n₁ (T (q + 1)) t : ℂ)
              else 0) -
             ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ₂ ρ = 0},
               (mult χ₂ ρ : ℂ) * mellinR (PsiS10 ϕ G N n₁ (T (q + 1))) ρ)
      else 0

/-- The pole pole sum, line (pole–pole) of the display on page 28 summed against `A_q`: only
`χ₁ = χ₂ = χ₀^{(1)}` contributes, giving `Σ_{q ≤ R} A_q(N; χ₀, χ₀) I_q^φ(N; 1, 1)`. -/
noncomputable def polePoleS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ q ∈ Finset.range ⌊R⌋₊, Aq chi1 chi1 N (q + 1) * Iphi ϕ G N (T (q + 1)) 1 1

/-! ## Leaves. Scales throughout: `R = X ^ ϑ`, `T_q = R ^ (-1/4) X q / R`. -/

/-- LEAF: display 7.10, page 27, the character expansion of the smoothed integral. Class
MEDIUM. The paper writes 7.10 as an identity "by the same computation as in (5.1)"; read in
mean square with the shape of 7.17, since the induced versus primitive characters differ at
prime powers dividing `q`, see the note. -/
theorem leaf_char_expansion_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) -
          charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by
    exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ X := by
    exact_mod_cast (show 1 ≤ X by omega)
  have hR : 1 ≤ (X : ℝ) ^ ϑ := Real.one_le_rpow hX1 hϑ0.le
  have hT : ∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
      0 < ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hRp : 0 < (X : ℝ) ^ ϑ := Real.rpow_pos_of_pos hX0 ϑ
    have hRp4 : 0 < ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_pos_of_pos hRp _
    exact div_pos (mul_pos (mul_pos hRp4 hX0) hqR) hRp
  have hFourier (α : ℝ) :=
    bRhat_eq hG.supp hG.even ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) hT α
  sorry

/-- LEAF: display 7.13, page 28, the first use of Lemma 7.4, display 7.12 page 27, on the inner
sum over `n₂` with `S = N/5`. Class MEDIUM. The `O_A(N ^ (-A))` errors, summed over `n₁ ≤ N`,
`q ≤ R` and the characters against `A_q`, are small in mean square. -/
theorem leaf_inner_lemma74_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  sorry

/-- LEAF: the display with lines (pole–pole), (pole–zero), (zero–zero), page 28, the second use
of Lemma 7.4 on the outer sum over `n₁`, summed against `A_q` and regrouped by the definitions
7.15 of `𝓜` and 7.16 of `𝒵`. Class HARD: the outer weight
`u ↦ φ(u/N) ∫₀^∞ φ(t/N) G_T(N - u - t) t^{ρ₂ - 1} dt` is complex valued and the zero sums must
be interchanged with the sums over `q` and the characters. -/
theorem leaf_outer_lemma74_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  sorry

/-! ## Private helpers: Ramanujan sums as divisor sums, and totient bounds -/

private lemma ee_add' (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ee_nat_mul (k : ℕ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  induction k with
  | zero => simp [ee]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add', ih, pow_succ]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  exact mul_ne_zero h1 Complex.I_ne_zero

private lemma ee_one : ee (1 : ℝ) = 1 := by unfold ee; norm_num

private lemma ee_int_mul (k : ℤ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  unfold ee
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ))
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_int_mul]

private lemma ee_int_cast (k : ℤ) : ee ((k : ℝ)) = 1 := by
  have h := ee_int_mul k 1
  rw [mul_one] at h
  rw [h, ee_one, one_zpow]

private lemma ee_eq_one_iff {x : ℝ} : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    have h' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 := h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨n, ?_⟩
    have hx : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero hx)
  · rintro ⟨k, rfl⟩
    exact ee_int_cast k

/-- The orthogonality relation `Σ_{b<m} e(bN/m) = m` if `m ∣ N`, else `0`. -/
private lemma sum_ee_orth {m : ℕ} (hm : 0 < m) (N : ℤ) :
    ∑ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) =
      if (m : ℤ) ∣ N then (m : ℝ) else 0 := by
  have hmR : ((m : ℝ)) ≠ 0 := by positivity
  set c : ℂ := ee ((N : ℝ) / m) with hc
  have hterm : ∀ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) = c ^ b := by
    intro b _
    have harg : ((b : ℝ) * (N : ℝ)) / m = (b : ℝ) * ((N : ℝ) / m) := by field_simp
    rw [harg, ee_nat_mul]
  rw [Finset.sum_congr rfl hterm]
  have hcm : c ^ m = 1 := by
    have h1 : c ^ m = ee ((m : ℝ) * ((N : ℝ) / m)) := by
      rw [hc]; exact (ee_nat_mul m ((N : ℝ) / m)).symm
    rw [h1, mul_div_cancel₀ (N : ℝ) hmR, ee_int_cast]
  have hiff : c = 1 ↔ (m : ℤ) ∣ N := by
    rw [hc, ee_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (N : ℝ) = (k : ℝ) * (m : ℝ) := by
        rw [div_eq_iff hmR] at hk
        linarith [hk]
      have h3 : N = k * (m : ℤ) := by exact_mod_cast h2
      exact ⟨k, by rw [h3]; ring⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp
  by_cases h1 : c = 1
  · rw [ite_eq_left (hiff.mp h1)]
    simp [h1]
  · rw [ite_eq_right (fun h => h1 (hiff.mpr h))]
    rw [geom_sum_eq h1 m, hcm]
    simp

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := moebius) (x := n)
  rw [moebius_mul_coe_zeta] at h
  rw [← h]
  exact ArithmeticFunction.one_apply

private lemma divisors_filter_dvd_eq_gcd {q a : ℕ} (hq : q ≠ 0) :
    q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
  have hg : a.gcd q ∣ q := Nat.gcd_dvd_right a q
  have hg0 : a.gcd q ≠ 0 := by
    rcases Nat.eq_zero_or_pos (a.gcd q) with h | h
    · rw [h] at hg; exact absurd (Nat.eq_zero_of_zero_dvd hg) hq
    · exact h.ne'
  rw [← Nat.divisors_filter_dvd_of_dvd hq hg]
  refine Finset.filter_congr (fun d hd => ?_)
  simp only [Nat.mem_divisors] at hd
  exact ⟨fun h => Nat.dvd_gcd h hd.1, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left a q)⟩

private lemma indicator_coprime {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.gcd q = 1 then (1:ℂ) else 0)
      = ∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0) := by
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_gcd hq]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (sum_moebius_divisors (a.gcd q))
  push_cast at h
  exact h.symm

private lemma sum_range_filter_dvd {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), g a
      = ∑ b ∈ Finset.range (q / d), g (d * b) := by
  have hdq' : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hset : (Finset.range q).filter (fun a => d ∣ a)
      = (Finset.range (q / d)).image (fun b => d * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨haq, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [← hdq'] at haq
      exact Nat.lt_of_mul_lt_mul_left haq
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      rw [← hdq']
      exact Nat.mul_lt_mul_of_pos_left hb hd
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hd hxy

/-- The Ramanujan sum as a divisor sum: `c_q(N) = Σ_{d ∣ q, (q/d) ∣ N} μ(d)·(q/d)`. -/
private lemma ramanujan_eq_complex (q : ℕ) (N : ℤ) :
    ramanujan q N = ∑ d ∈ q.divisors,
      (moebius d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else 0) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [ramanujan]
  have hq0 : q ≠ 0 := hq.ne'
  have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => a.gcd q = 1) :=
    Finset.filter_congr (fun a _ => Nat.coprime_iff_gcd_eq_one)
  rw [ramanujan, hfilter, Finset.sum_filter]
  have hstep1 : ∑ a ∈ Finset.range q, (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0)
      = ∑ a ∈ Finset.range q,
          (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
            * ee (((a : ℝ) * (N : ℝ)) / q) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (if a.gcd q = 1 then (1:ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
        = (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
      by_cases h : a.gcd q = 1 <;> simp [h]
    rw [← h1, indicator_coprime hq0 a]
  rw [hstep1]
  have hstep2 : ∀ a ∈ Finset.range q,
      (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
        * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ d ∈ q.divisors,
          (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q) := by
    intro a _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd0
  have hfac : ∑ a ∈ Finset.range q,
        (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ a ∈ Finset.range q,
          (if d ∣ a then (moebius d : ℂ) * ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : d ∣ a <;> simp [h]
  rw [hfac, ← Finset.sum_filter, sum_range_filter_dvd hd0 hdvd, ← Finset.mul_sum]
  congr 1
  have hqd : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  have hqd0 : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ∀ b : ℕ, ee (((d * b : ℕ) : ℝ) * (N : ℝ) / q)
      = ee (((b : ℝ) * (N : ℝ)) / (((q / d : ℕ)) : ℝ)) := by
    intro b
    congr 1
    rw [Nat.cast_div hdvd (by positivity : ((d : ℕ) : ℝ) ≠ 0), ← hqd]
    push_cast
    have hdR : ((d : ℕ) : ℝ) ≠ 0 := by positivity
    have hmR : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun b _ => harg b), sum_ee_orth hm0 N]
  have hcd : ((q : ℤ) / (d : ℤ)) = (((q / d : ℕ)) : ℤ) := (Int.natCast_div q d).symm
  by_cases h : (((q / d : ℕ)) : ℤ) ∣ N
  · rw [ite_eq_left h, ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- The Ramanujan sum, with the real divisor sum written out. -/
private lemma ramanujan_eq_real (N q : ℕ) :
    ramanujan q (N : ℤ) = ∑ d ∈ q.divisors,
      ((((moebius d : ℤ)) : ℝ) : ℂ) *
        ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
  rw [ramanujan_eq_complex]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hiff : ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) ↔ (q / d : ℕ) ∣ N := Int.natCast_dvd_natCast
  have hmc : (moebius d : ℂ) = ((((moebius d : ℤ)) : ℝ) : ℂ) := by push_cast; ring
  have hif : (if ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) then (((q / d : ℕ)) : ℂ) else 0)
      = ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
    by_cases hd : (q / d : ℕ) ∣ N
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
      norm_num
    · rw [ite_eq_right (fun hh => hd (hiff.mp hh)), ite_eq_right hd]
  rw [hmc, hif]

private lemma cN_eq (N q : ℕ) :
    (ramanujan q (N : ℤ)).re = ∑ d ∈ q.divisors,
      ((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
  rw [ramanujan_eq_real, Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : (q / d : ℕ) ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_right hd, ite_eq_right hd]
    simp

/-! ### New in this pass: the tail bound -/

/-- `|c_q(N)| ≤ Σ_{e ∣ N, e ∣ q} e`. -/
private lemma cN_abs_le_dvd (N q : ℕ) (hN : 1 ≤ N) :
    |(ramanujan q (N : ℤ)).re| ≤ ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := by
  rw [cN_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hmu1 : ∀ d : ℕ, |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    intro d
    have h := abs_moebius_le_one (n := d)
    rw [abs_le] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hstep1 : ∑ d ∈ q.divisors,
      |((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
      ≤ ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    have hmu := hmu1 d
    have hnn : (0 : ℝ) ≤ (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
      split_ifs <;> positivity
    calc |((moebius d : ℤ) : ℝ)| * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
        ≤ 1 * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| :=
          mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| := one_mul _
      _ = (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := abs_of_nonneg hnn
  refine le_trans hstep1 ?_
  have himg : (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d) ⊆
      N.divisors.filter (fun e => e ∣ q) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hdN : (q / d : ℕ) ∣ N := (Finset.mem_filter.mp hd).2
    have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_of_mem_filter d hd)).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdN, by omega⟩, Nat.div_dvd_of_dvd hdq⟩
  have hinj : Set.InjOn (fun d => q / d) ↑(q.divisors.filter (fun d => (q / d : ℕ) ∣ N)) := by
    intro d hd d' hd' heq
    have hd1 : d ∈ q.divisors := Finset.mem_of_mem_filter d hd
    have hd1' : d' ∈ q.divisors := Finset.mem_of_mem_filter d' hd'
    obtain ⟨hdq, hq0⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨hdq', -⟩ := Nat.mem_divisors.mp hd1'
    have h1 : q / (q / d) = d := Nat.div_div_self hdq hq0
    have h2 : q / (q / d') = d' := Nat.div_div_self hdq' hq0
    have heq' : q / d = q / d' := heq
    rw [heq'] at h1
    rw [h1] at h2
    exact h2
  calc ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)
      = ∑ d ∈ q.divisors.filter (fun d => (q / d : ℕ) ∣ N), ((q / d : ℕ) : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d), (e : ℝ) :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ N.divisors.filter (fun e => e ∣ q), (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => by positivity)
    _ = ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := Finset.sum_filter _ _

/-- `n ≤ φ(n) d(n)`, since `n / φ(n) = Π_{p ∣ n} p/(p-1) ≤ 2 ^ ω(n) ≤ d(n)`. -/
private lemma le_totient_mul_card_divisors (n : ℕ) :
    n ≤ Nat.totient n * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hid := Nat.totient_mul_prod_primeFactors n
  have h2 : ∏ p ∈ n.primeFactors, p ≤
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Nat.totient n * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ


/-- `n ^ a / φ(n)² ≤ K n ^ (a - 2 + 2t)`, from the elementary `n / φ(n) ≤ e (1 + ω(n))`,
`ω(n) log 2 ≤ log n` and `log n ≤ n ^ t / t`. -/
private lemma totient_rpow_bound {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ,
      (n : ℝ) ^ a / (Nat.totient n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (a - 2 + 2 * t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨(Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2, by positivity, ?_⟩
  set K : ℝ := (Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2 with hK
  intro n hn a
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by linarith
  have hφ : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hω : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le n hn
  have hlog : Real.log n ≤ (n : ℝ) ^ t / t := Real.log_le_rpow_div hnR.le ht
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht.le
  have hinv : (1 : ℝ) ≤ (Real.log 2)⁻¹ := by
    rw [← one_div, one_le_div hl2]
    exact hl2le
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) ≤
      Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by
    have h1 := LeanLab.HeathBrown1985.div_totient_le n hn
    have h2 : 1 + (n.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * (1 + Real.log n) := by
      have h3 : Real.log n / Real.log 2 = (Real.log 2)⁻¹ * Real.log n := div_eq_inv_mul ..
      rw [h3] at hω
      nlinarith [hinv, hω]
    have h4 : 1 + Real.log n ≤ (1 + t⁻¹) * (n : ℝ) ^ t := by
      have h5 : Real.log n ≤ t⁻¹ * (n : ℝ) ^ t := by
        rw [← div_eq_inv_mul]; exact hlog
      nlinarith [hnt1, h5]
    calc (n : ℝ) / (Nat.totient n : ℝ) ≤ Real.exp 1 * (1 + (n.primeFactors.card : ℝ)) := h1
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * ((1 + t⁻¹) * (n : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hl2.le)
      _ = Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by ring
  have hsq : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / (Nat.totient n : ℝ)) hratio 2
    rw [mul_pow] at h
    have e : ((n : ℝ) ^ t) ^ 2 = (n : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      push_cast
      ring
    rwa [e] at h
  have hφsq : (0 : ℝ) < (Nat.totient n : ℝ) ^ 2 := by positivity
  have hsq' : (n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2 := by
    rw [div_pow] at hsq
    exact (div_le_iff₀ hφsq).mp hsq
  rw [div_le_iff₀ hφsq]
  calc (n : ℝ) ^ a = (n : ℝ) ^ (a - 2) * (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnR]
        congr 1
        ring
    _ ≤ (n : ℝ) ^ (a - 2) * (K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq' (Real.rpow_pos_of_pos hnR _).le
    _ = K * (n : ℝ) ^ (a - 2 + 2 * t) * (Nat.totient n : ℝ) ^ 2 := by
        rw [Real.rpow_add hnR]
        ring

/-- Summing `if IsUnit` over `ZMod Q` is summing over the coprime residues below `Q`. -/
private lemma zmod_sum_ite_isUnit (Q : ℕ) [NeZero Q] (f : ℕ → ℂ) :
    (∑ a : ZMod Q, if IsUnit a then f a.val else 0)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), f a := by
  have hA : Finset.univ.image (fun u : (ZMod Q)ˣ => (u : ZMod Q))
      = Finset.univ.filter (fun a : ZMod Q => IsUnit a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun ha => ⟨ha.unit, ha.unit_spec⟩⟩
  have hB : Finset.univ.image (fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val)
      = (Finset.range Q).filter (fun a => Nat.Coprime a Q) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
      fun ⟨hbQ, hbc⟩ => ⟨ZMod.unitOfCoprime b hbc,
        by rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hbQ]⟩⟩
  rw [← Finset.sum_filter, ← hA, ← hB]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val) (f := fun b : ℕ => f b)
      (fun x _ y _ h => Units.ext (ZMod.val_injective Q h))]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => (u : ZMod Q)) (f := fun a : ZMod Q => f a.val)
      (fun x _ y _ h => Units.ext h)]

/-- `c_Q(1) = μ(Q)`: the twisted Ramanujan sum at `N = 1` is the Möbius function. -/
private lemma ramanujan_one_eq_moebius (Q : ℕ) (hQ : 0 < Q) :
    (∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q))
      = (moebius Q : ℂ) := by
  have h := ramanujan_eq_complex Q (1 : ℤ)
  have hL : ramanujan Q (1 : ℤ)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q) := by
    rw [ramanujan]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    norm_num
  rw [hL] at h
  have hdiv : (∑ d ∈ Q.divisors, (moebius d : ℂ) *
      (if (((Q / d : ℕ) : ℤ) ∣ (1 : ℤ)) then (((Q / d : ℕ)) : ℂ) else 0))
      = (moebius Q : ℂ) := by
    refine (Finset.sum_eq_single Q ?_ ?_).trans ?_
    · intro d hd hdne
      have hdvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
      have h1 : (Q / d : ℕ) ≠ 1 := by
        intro h1
        exact hdne (by rw [← Nat.mul_div_cancel' hdvd, h1, mul_one])
      have hnd : ¬ ((Q / d : ℕ) : ℤ) ∣ (1 : ℤ) := by
        intro hh
        exact h1 (Nat.dvd_one.mp (by exact_mod_cast hh))
      rw [if_neg hnd, mul_zero]
    · intro hmem
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl Q, hQ.ne'⟩) hmem
    · rw [Nat.div_self hQ]
      simp
  rw [hdiv] at h
  exact h

/-- The Gauss sum of the trivial character is `μ(Q)`. -/
private lemma tauConj_one (Q : ℕ) [NeZero Q] :
    tauConj (1 : DirichletCharacter ℂ Q) = (moebius Q : ℂ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hpt : ∀ a : ZMod Q,
      starRingEnd ℂ ((1 : DirichletCharacter ℂ Q) a) * ee ((a.val : ℝ) / Q)
        = (if IsUnit a then ee ((a.val : ℝ) / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, map_one, one_mul]
    · rw [if_neg ha]
      have hz : ((1 : DirichletCharacter ℂ Q) a) = 0 := MulChar.map_nonunit _ ha
      rw [hz]
      simp
  rw [tauConj, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) / Q))]
  exact ramanujan_one_eq_moebius Q hQ

/-- The twisted Ramanujan sum of the trivial character is `c_Q(N)`. -/
private lemma cChi_one (Q : ℕ) [NeZero Q] (N : ℤ) :
    cChi (1 : DirichletCharacter ℂ Q) N = ramanujan Q N := by
  have hpt : ∀ a : ZMod Q,
      (1 : DirichletCharacter ℂ Q) a * ee ((a.val : ℝ) * N / Q)
        = (if IsUnit a then ee ((a.val : ℝ) * N / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, one_mul]
    · rw [if_neg ha, MulChar.map_nonunit _ ha, zero_mul]
  rw [cChi, ramanujan, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) * N / Q))]

/-- The modulus-`Q` term at the pair of trivial characters is `μ(Q)^2 c_Q(N) / φ(Q)^2`. -/
private lemma Aq_chi1_chi1 (N : ℤ) (Q : ℕ) [NeZero Q] :
    Aq chi1 chi1 N Q = (moebius Q : ℂ) ^ 2 * ramanujan Q N / (Nat.totient Q : ℂ) ^ 2 := by
  rw [Aq]
  split_ifs with h
  · simp only [chi1, DirichletCharacter.changeLevel_one, one_mul]
    rw [tauConj_one, cChi_one]
    ring
  · exact absurd ⟨one_dvd Q, one_dvd Q⟩ h

/-- The Ramanujan sum is real. -/
private lemma ramanujan_im_zero (N q : ℕ) : (ramanujan q (N : ℤ)).im = 0 := by
  rw [ramanujan_eq_real, Complex.im_sum]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  by_cases h : (q / d : ℕ) ∣ N
  · rw [if_pos h, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [if_neg h]
    simp

/-- Hence it is the image of its real part. -/
private lemma ramanujan_eq_re (N q : ℕ) :
    ramanujan q (N : ℤ) = ((ramanujan q (N : ℤ)).re : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp
  · simp [ramanujan_im_zero]


/-! ## Private helpers: the two leaves -/

/-- The tail of the singular series beyond `⌊X ^ ϑ⌋`: `≤ K X ^ (-(3/4) ϑ) d(N)`, uniformly in
`X ≥ 2`, `1 ≤ N`.  From `|c_q(N)| ≤ Σ_{e ∣ (q, N)} e`, the Rankin factor `(q/R) ^ (3/4)` on
`q > R`, `φ(em) ≥ φ(e) φ(m)` and `n / φ(n) ≤ K n ^ (1/16)`. -/
private lemma singular_tail_cut (ϑ : ℝ) (hϑ0 : 0 < ϑ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 / (Nat.totient k : ℝ) ^ 2 *
            (ramanujan k (N : ℤ)).re - singular N| ≤
        K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound (t := 1 / 16) (by norm_num)
  set G : ℕ → ℝ := fun k => (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by rw [hG]; positivity
  have hGsum : Summable G := by
    have hbase : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (9 / 8 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le hG0 (fun m => ?_) (hbase.mul_left K1)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [hG]
    · have hKm := hK1 m h (3 / 4)
      rw [show G m = (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2 from rfl]
      calc (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2
          ≤ K1 * (m : ℝ) ^ ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) := hKm
        _ = K1 * (1 / (m : ℝ) ^ (9 / 8 : ℝ)) := by
            rw [show ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(9 / 8) by norm_num,
              Real.rpow_neg (Nat.cast_nonneg m), one_div]
  set S : ℝ := ∑' m : ℕ, G m with hS
  have hS1 : 1 ≤ S := by
    have h := hGsum.sum_le_tsum (Finset.range 2) (fun m _ => hG0 m)
    have e : ∑ m ∈ Finset.range 2, G m = 1 := by
      simp [Finset.sum_range_succ, hG]
    rw [hS, ← e]
    exact h
  refine ⟨S * K1 * (K1 + 1) + 1, by positivity, ?_⟩
  intro X hX N hN
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hX0 ϑ
  set M : ℕ := ⌊R⌋₊ with hM
  have hRlt : ∀ k : ℕ, M < k → R < (k : ℝ) := by
    intro k hk
    have h1 : ((M : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have h2 : M + 1 ≤ k := hk
      exact_mod_cast h2
    have h3 : R < (M : ℝ) + 1 := by
      have := Nat.lt_floor_add_one R
      simpa [hM, Nat.cast_add, Nat.cast_one] using this
    linarith
  set f : ℕ → ℝ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
      (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re with hf
  set g : ℕ → ℝ := fun k => if k ≤ M then f k else 0 with hgg
  set hh : ℕ → ℝ := fun k => if k ≤ M then 0 else f k with hhh
  have hgs : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (M + 1))
    intro k hk
    have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
    simp only [hgg, ite_eq_right hk']
  have hgt : ∑' k, g k = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hg0 : g 0 = 0 := by simp [hgg, hf]
      rw [hg0, zero_add]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2
      simp only [hgg, ite_eq_left hk']
    · intro k hk
      have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
      simp only [hgg, ite_eq_right hk']
  -- pointwise majorant
  have hpt : ∀ k : ℕ, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
    intro k
    have hscr : (0 : ℝ) ≤ ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0) :=
      Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
    by_cases hk : k ≤ M
    · simp only [hhh, ite_eq_left hk, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hR0.le _) (mul_nonneg (hG0 k) hscr)
    · simp only [hhh, ite_eq_right hk]
      have hkM : M < k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
      have hφ2 : (0 : ℝ) < (Nat.totient k : ℝ) ^ 2 := by positivity
      have hmu : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 ≤ 1 := by
        refine (sq_le_one_iff_abs_le_one _).mpr ?_
        have h := abs_moebius_le_one (n := k)
        rw [abs_le] at h
        rw [abs_le]
        constructor
        · exact_mod_cast h.1
        · exact_mod_cast h.2
      have hc := cN_abs_le_dvd N k hN
      have hfabs : |f k| ≤
          (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) / (Nat.totient k : ℝ) ^ 2 := by
        have e1 : |f k| = ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 *
            |(ramanujan k (N : ℤ)).re| / (Nat.totient k : ℝ) ^ 2 := by
          rw [hf, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ2.le]
          ring
        rw [e1]
        calc ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 * |(ramanujan k (N : ℤ)).re| /
              (Nat.totient k : ℝ) ^ 2
            ≤ 1 * (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hφ2.le
              exact mul_le_mul hmu hc (abs_nonneg _) (by norm_num)
          _ = (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by rw [one_mul]
      have hkey : 1 ≤ R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.rpow_neg hR0.le, inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR0.le (le_of_lt (hRlt k hkM)) (by norm_num)
      calc |f k| ≤ (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2 := hfabs
        _ = 1 * ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4)) *
            ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right hkey
              positivity
        _ = R ^ (-(3 / 4) : ℝ) * (G k *
            ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
              rw [show G k = (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 from rfl]
              field_simp
              try ring
  -- per-divisor sums
  have hdiv : ∀ e ∈ N.divisors, ∀ M₀ : ℕ,
      ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k ≤
        (e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S := by
    intro e he M₀
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hφe : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
    have hGe : ∀ m : ℕ, G (e * m) ≤
        ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m := by
      intro m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp [hG]
      · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hφm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
        have hsup : (Nat.totient e : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (e * m) : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative e m
        have hsup2 : ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 ≤
            (Nat.totient (e * m) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsup 2
        have hnum : ((e : ℝ) ^ ((3 : ℝ) / 4)) * ((m : ℝ) ^ ((3 : ℝ) / 4)) =
            ((e * m : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Nat.cast_mul, ← Real.mul_rpow heR.le hmR.le]
        have hstep : G (e * m) ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 := by
          rw [hG, hnum]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsup2
        have hsplit : ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 =
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) *
              ((m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2) := by
          field_simp
          try ring
        rw [hsplit] at hstep
        exact hstep
    have hsub : (Finset.range M₀).filter (fun k => e ∣ k) ⊆
        (Finset.range M₀).image (fun m => e * m) := by
      intro k hk
      obtain ⟨hkM, hdk⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkM
      refine Finset.mem_image.mpr ⟨k / e, ?_, Nat.mul_div_cancel' hdk⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Nat.div_le_self k e) hkM
    have hinj : Set.InjOn (fun m => e * m) ↑(Finset.range M₀) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left he1 hxy
    calc ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k
        ≤ ∑ k ∈ (Finset.range M₀).image (fun m => e * m), G k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hG0 k)
      _ = ∑ m ∈ Finset.range M₀, G (e * m) := Finset.sum_image hinj
      _ ≤ ∑ m ∈ Finset.range M₀, ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m :=
          Finset.sum_le_sum (fun m _ => hGe m)
      _ = ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * ∑ m ∈ Finset.range M₀, G m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * S :=
          mul_le_mul_of_nonneg_left (hGsum.sum_le_tsum _ (fun m _ => hG0 m)) (by positivity)
  have hswap : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀,
      (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) =
      ∑ e ∈ N.divisors, (e : ℝ) *
        ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0))
        = ∑ k ∈ Finset.range M₀,
            ∑ e ∈ N.divisors, (G k * (if e ∣ k then (e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ e ∈ N.divisors,
            ∑ k ∈ Finset.range M₀, (G k * (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_comm
      _ = ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases h : e ∣ k
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h, mul_zero]
  have hEbound : ∀ e ∈ N.divisors,
      (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) ≤ K1 * 1 := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have h := hK1 e he1 (7 / 4)
    have hpow : (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) ≤ 1 := by
      rw [show ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(1 / 8) by norm_num, Real.rpow_neg
        (Nat.cast_nonneg e)]
      rw [inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by exact_mod_cast he1) (by norm_num)
    have e1 : (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) =
        (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 := by
      have heR : (0 : ℝ) < e := by exact_mod_cast he1
      rw [show ((7 : ℝ) / 4) = 1 + (3 : ℝ) / 4 by norm_num, Real.rpow_add heR,
        Real.rpow_one]
      ring
    rw [e1]
    calc (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 ≤ K1 * (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) := h
      _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hpow hK1pos.le
  have hpartial : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, |hh k|
        ≤ ∑ k ∈ Finset.range M₀,
            R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ = R ^ (-(3 / 4) : ℝ) * ∑ k ∈ Finset.range M₀,
            (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
          rw [Finset.mul_sum]
      _ = R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          rw [hswap M₀]
      _ ≤ R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          refine Finset.sum_le_sum (fun e he => ?_)
          exact mul_le_mul_of_nonneg_left (hdiv e he M₀) (by positivity)
      _ = R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors,
            (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          ring
      _ ≤ R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors, K1 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_sum (fun e he => hEbound e he)
      _ = R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsabs : Summable (fun k => |hh k|) :=
    summable_of_sum_range_le (fun k => abs_nonneg _) hpartial
  have hhs : Summable hh := hsabs.of_abs
  have htail : |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    have h1 := norm_tsum_le_tsum_norm (f := hh) (by simpa [Real.norm_eq_abs] using hsabs)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) hpartial)
  have hfgh : ∀ k, f k = g k + hh k := by
    intro k
    by_cases hk : k ≤ M
    · simp only [hgg, hhh, ite_eq_left hk, add_zero]
    · simp only [hgg, hhh, ite_eq_right hk, zero_add]
  have hsum : ∑' k, f k = ∑ k ∈ Finset.Icc 1 M, f k + ∑' k, hh k := by
    rw [show (∑' k, f k) = ∑' k, (g k + hh k) from congrArg tsum (funext hfgh),
      hgs.tsum_add hhs, hgt]
  have hAsing : singular N = ∑' k, f k := rfl
  have hkey : ∑ k ∈ Finset.Icc 1 M, f k - singular N = -(∑' k, hh k) := by
    rw [hAsing, hsum]; ring
  rw [hkey, abs_neg]
  have hRpow : R ^ (-(3 / 4) : ℝ) = (X : ℝ) ^ (-(3 / 4) * ϑ) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  calc |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := htail
    _ = (S * K1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        rw [hRpow]; ring
    _ ≤ (S * K1 * (K1 + 1) + 1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Nat.cast_nonneg _))
        have hSK : 0 ≤ S * K1 := mul_nonneg (tsum_nonneg hG0) hK1pos.le
        calc S * K1 = S * K1 * 1 := by ring
          _ ≤ S * K1 * (K1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hSK
          _ ≤ S * K1 * (K1 + 1) + 1 := by linarith
    _ = (S * K1 * (K1 + 1) + 1) * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
        ring

/-! ## Private helpers for `leaf_pole_integral_S10`: totient bounds

Route A (see `results/BhowmikGrimmelt2026-S10_prop75poles-NOTES-20261205T0830Z.md`) needs
`n / phi(n)^2 <= 2` and `1 / phi(m)^2 <= 2 / m`. -/

/-- `n ≤ 2 φ(n)²`, the elementary `n / φ(n)² ≤ 2`, in `ℕ`. -/
private theorem totient_sq_two (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * Nat.totient n ^ 2 := by
  have hpt : ∀ p ∈ n.primeFactors.erase 2, p ≤ (p - 1) ^ 2 := by
    intro p hp
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hmem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hprod : ∏ p ∈ n.primeFactors.erase 2, p
      ≤ ∏ p ∈ n.primeFactors.erase 2, (p - 1) ^ 2 :=
    Finset.prod_le_prod' (fun p hp => hpt p hp)
  have hmain : ∏ p ∈ n.primeFactors, p ≤ 2 * ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · conv_lhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      conv_rhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      rw [Finset.prod_insert (Finset.notMem_erase 2 _),
        Finset.prod_insert (Finset.notMem_erase 2 _)]
      simp only [Nat.reduceSub, one_pow, one_mul]
      linarith [hprod]
    · rw [Finset.erase_eq_of_notMem h2] at hprod
      have h0 : (0:ℕ) ≤ ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := Nat.zero_le _
      linarith
  rw [Finset.prod_pow] at hmain
  have hid := Nat.totient_mul_prod_primeFactors n
  set A := ∏ p ∈ n.primeFactors, p with hA
  set B := ∏ p ∈ n.primeFactors, (p - 1) with hB
  have hBpos : 0 < B := by
    rw [hB]
    refine Finset.prod_pos (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hAle : A ≤ n := by
    rw [hA]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hsq : (Nat.totient n * A) ^ 2 = (n * B) ^ 2 := by rw [hid]
  have hA2 : A ^ 2 ≤ 2 * n * B ^ 2 := by
    have h1 : A ^ 2 = A * A := by ring
    rw [h1]
    calc A * A ≤ (2 * B ^ 2) * n := Nat.mul_le_mul hmain hAle
      _ = 2 * n * B ^ 2 := by ring
  have key : n ^ 2 * B ^ 2 ≤ (2 * n * Nat.totient n ^ 2) * B ^ 2 := by
    calc n ^ 2 * B ^ 2 = (n * B) ^ 2 := by ring
      _ = (Nat.totient n * A) ^ 2 := by rw [hsq]
      _ = Nat.totient n ^ 2 * A ^ 2 := by ring
      _ ≤ Nat.totient n ^ 2 * (2 * n * B ^ 2) := Nat.mul_le_mul_left _ hA2
      _ = (2 * n * Nat.totient n ^ 2) * B ^ 2 := by ring
  have hB2 : 0 < B ^ 2 := pow_pos hBpos 2
  have h1 : n ^ 2 ≤ 2 * n * Nat.totient n ^ 2 := Nat.le_of_mul_le_mul_right key hB2
  have hnpos : 0 < n := by omega
  have h2 : n * n ≤ n * (2 * Nat.totient n ^ 2) := by
    calc n * n = n ^ 2 := by ring
      _ ≤ 2 * n * Nat.totient n ^ 2 := h1
      _ = n * (2 * Nat.totient n ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hnpos

/-- `n ≤ 2 φ(n)²` in `ℝ`. -/
private theorem totient_sq_two_real (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
  have h := totient_sq_two n hn
  have h1 : ((n : ℝ)) ≤ ((2 * Nat.totient n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  linarith

/-- `n / φ(n)² ≤ 2`. -/
private theorem mul_div_totient_sq_le (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ 2 := by
  have h := totient_sq_two_real m hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos hφ 2)]
  linarith

/-- `1 / φ(m)² ≤ 2 / m`. -/
private theorem inv_totient_sq_le (m : ℕ) (hm : 1 ≤ m) :
    1 / (Nat.totient m : ℝ) ^ 2 ≤ 2 / m := by
  have h := totient_sq_two_real m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_div_iff₀ (pow_pos hφ 2) hm0, one_mul]
  exact h

/-! ## Private helpers for `leaf_pole_integral_S10`

Pointwise, `I_q^φ(N; 1, 1) = B_φ(1,1)·N + O(T_q)` with a constant uniform in `N` and `T ≥ 1`:
Lemma 7.6 at `ρ₁ = ρ₂ = 1` for `T ≤ N`, and an `L¹·L^∞` bound on the support box of `φ` for
`T ≥ N`.  Then the divisor-sum bound
`Σ_{q < M} (q+1)·‖A_q(N; χ₀, χ₀)‖ ≤ C·M^{1/8}·(1 + log M)·d(N)`. -/

/-- `φ` vanishes off `[1/5, 4/5]`. -/
private lemma phi_eq_zero_of_le {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) {x : ℝ}
    (hx : x ≤ 1 / 5 ∨ 4 / 5 ≤ x) : ϕ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmem
  have h := hϕ.supp hmem
  rw [Set.mem_Ioo] at h
  rcases hx with hx | hx <;> linarith [h.1, h.2]

/-- A uniform bound for `φ`. -/
private lemma exists_abs_phi_bound {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ϕ x| ≤ C := by
  obtain ⟨C, hC⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  simp only [Real.norm_eq_abs] at hC
  exact (hC x).trans (le_max_left _ _)

/-- A uniform bound for `G`. -/
private lemma exists_abs_G_bound {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |G x| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G)
    hG.smooth.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · simp only [Real.norm_eq_abs] at hB
    exact (hB x hx).trans (le_max_left _ _)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx (hG.supp (Function.mem_support.mpr h))
    rw [h0, abs_zero]
    exact le_max_right _ _

/-- `I_q^φ(N; ρ₁, ρ₂)` at `ρ₁ = ρ₂ = 1` is the plain double integral. -/
private lemma iphi_one_one_eq (ϕ G : ℝ → ℝ) (N T : ℝ) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  unfold Iphi
  simp only [sub_self, Complex.cpow_zero, mul_one]

/-- On `Ioi 0`, an integral of a function vanishing off `(p, q)` is an interval integral. -/
private lemma setIntegral_Ioi_eq_interval {f : ℝ → ℂ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ∀ x, (x ≤ p ∨ q ≤ x) → f x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in p..q, f x := by
  have h1 : (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in Set.Ioc p q, f x :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => by
        rw [Set.mem_Ioc] at hx
        exact Set.mem_Ioi.mpr (lt_trans hp hx.1))
      (fun x hx => by
        rw [Set.mem_sdiff, Set.mem_Ioc, not_and_or] at hx
        obtain ⟨-, hx⟩ := hx
        exact h x (hx.elim (fun h' => Or.inl (le_of_not_gt h'))
          (fun h' => Or.inr (le_of_not_ge h'))))
  exact h1.trans (intervalIntegral.integral_of_le hpq).symm

/-- `Iphi` at `1, 1` as a double interval integral over the support box of `φ`. -/
private lemma iphi_double_interval (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) {N T : ℝ} (hN : 0 < N) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  rw [iphi_one_one_eq]
  have h5 : (0 : ℝ) < N / 5 := by positivity
  have h54 : N / 5 ≤ 4 * N / 5 := by linarith
  have hq : ∀ x : ℝ, (x ≤ N / 5 ∨ 4 * N / 5 ≤ x) → x / N ≤ 1 / 5 ∨ 4 / 5 ≤ x / N := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by rw [div_le_iff₀ hN]; linarith)
    · exact Or.inr (by rw [le_div_iff₀ hN]; linarith)
  have hz₂ : ∀ u₁ u₂ : ℝ, (u₂ ≤ N / 5 ∨ 4 * N / 5 ≤ u₂) →
      ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
    intro u₁ u₂ hu
    rw [phi_eq_zero_of_le hϕ (hq u₂ hu)]
    simp
  have hinner : ∀ u₁ : ℝ, (∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ))
      = ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
    fun u₁ => setIntegral_Ioi_eq_interval h5 h54 (fun u₂ hu => hz₂ u₁ u₂ hu)
  calc ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ)
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u₁ _ => hinner u₁)
    _ = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
        refine setIntegral_Ioi_eq_interval h5 h54 (fun u₁ hu => ?_)
        have hz : ∀ u₂ : ℝ,
            ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
          intro u₂
          rw [phi_eq_zero_of_le hϕ (hq u₁ hu)]
          simp
        simp only [hz, intervalIntegral.integral_zero]

/-- A double interval integral of a uniformly bounded integrand. -/
private lemma norm_double_interval_le {F : ℝ → ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b)
    (h : ∀ u₁ u₂, ‖F u₁ u₂‖ ≤ C) :
    ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ C * (b - a) ^ 2 := by
  have hb0 : (0 : ℝ) ≤ b - a := by linarith
  have h1 : ∀ x ∈ Set.uIoc a b, ‖∫ u₂ in a..b, F x u₂‖ ≤ C * (b - a) := by
    intro x _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => F x y) (C := C) (a := a) (b := b) (fun y _ => h x y)
    rwa [abs_of_nonneg hb0] at h2
  calc ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ (C * (b - a)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => ∫ u₂ in a..b, F x u₂)
          (C := C * (b - a)) (a := a) (b := b) h1
    _ = C * (b - a) ^ 2 := by rw [abs_of_nonneg hb0]; ring

/-- Lemma 7.6 at `ρ₁ = ρ₂ = 1`, `T ≤ N`: `I_q^φ(N; 1, 1) = N + O(T)`. -/
private lemma iphi_taylor (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T → T ≤ N →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C, hC⟩ := (lemma76 ϕ G hϕ hG).2
  refine ⟨|C|, abs_nonneg C, fun N T hN hT hTN => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h := hC (N : ℝ) T hT hTN 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  rw [show ((1 : ℂ) + 1 - 1) = 1 by norm_num, Complex.cpow_one, Bphi_one_one hϕ, one_mul,
    show (((1 : ℂ) + 1).re - 1) = 1 by norm_num, Real.rpow_one,
    show ((1 : ℂ) + 1).im = 0 by norm_num, abs_zero, add_zero, mul_one] at h
  rw [show C * (N : ℝ) * T / (N : ℝ) = C * T by field_simp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))

/-- The crude bound `|I_q^φ(N; 1, 1)| ≤ C N²/T`, from `|G| ≤ C_G` and `φ` supported in
`(N/5, 4N/5)`. -/
private lemma iphi_crude (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 0 < T →
      ‖Iphi ϕ G (N : ℝ) T 1 1‖ ≤ C * (N : ℝ) ^ 2 / T := by
  obtain ⟨Cϕ, hCϕ0, hCϕ⟩ := exists_abs_phi_bound hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound hG
  refine ⟨Cϕ ^ 2 * CG * 9 / 25, by positivity, fun N T hN hT => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCG0' : (0 : ℝ) ≤ CG / T := by positivity
  have hGTb : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    have h1 : |G (x / T)| ≤ CG := hCG _
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CG / T := by field_simp
  have hb : ∀ u₁ u₂ : ℝ,
      ‖((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
        ≤ Cϕ ^ 2 * CG / T := by
    intro u₁ u₂
    have h1 := hCϕ (u₁ / (N : ℝ))
    have h2 := hCϕ (u₂ / (N : ℝ))
    have h3 := hGTb ((N : ℝ) - u₁ - u₂)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |ϕ (u₁ / (N : ℝ))| * |ϕ (u₂ / (N : ℝ))| * |GT G T ((N : ℝ) - u₁ - u₂)|
        ≤ (Cϕ * Cϕ) * (CG / T) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCϕ0) h3 (abs_nonneg _) (by positivity)
      _ = Cϕ ^ 2 * CG / T := by ring
  have hmain := norm_double_interval_le (F := fun u₁ u₂ =>
      ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ))
    (C := Cϕ ^ 2 * CG / T) (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5)
    (by linarith) hb
  rw [iphi_double_interval ϕ G hϕ hN0]
  have hb'a : 4 * (N : ℝ) / 5 - (N : ℝ) / 5 = 3 * (N : ℝ) / 5 := by ring
  calc ‖∫ u₁ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
        ∫ u₂ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
          ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
      ≤ (Cϕ ^ 2 * CG / T) * (4 * (N : ℝ) / 5 - (N : ℝ) / 5) ^ 2 := hmain
    _ = Cϕ ^ 2 * CG * 9 / 25 * (N : ℝ) ^ 2 / T := by rw [hb'a]; ring

/-- The pointwise law with constant uniform in `N` and `T ≥ 1`. -/
private lemma iphi_err (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := iphi_taylor ϕ G hϕ hG
  obtain ⟨C₂, hC₂0, hC₂⟩ := iphi_crude ϕ G hϕ hG
  refine ⟨max C₁ (C₂ + 1), by positivity, fun N T hN hT => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases h : T ≤ (N : ℝ)
  · exact (hC₁ N T hN hT h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push_neg at h
    have h1 : ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by
      have hA := hC₂ N T hN (by linarith)
      have hB : ‖(N : ℂ)‖ = (N : ℝ) := by simp
      calc ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖
          ≤ ‖Iphi ϕ G (N : ℝ) T 1 1‖ + ‖(N : ℂ)‖ := norm_sub_le _ _
        _ = ‖Iphi ϕ G (N : ℝ) T 1 1‖ + (N : ℝ) := by rw [hB]
        _ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by linarith [hA]
    have h2 : C₂ * (N : ℝ) ^ 2 / T ≤ C₂ * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (0 : ℝ) ≤ C₂ * (N : ℝ) := mul_nonneg hC₂0 hN0.le
      have h3 : C₂ * (N : ℝ) * (N : ℝ) ≤ C₂ * (N : ℝ) * T :=
        mul_le_mul_of_nonneg_left (le_of_lt h) h1
      nlinarith [h3]
    have h3 : C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) ≤ (C₂ + 1) * (N : ℝ) := by linarith
    refine h1.trans (h3.trans ?_)
    exact mul_le_mul (le_max_right _ _) (le_of_lt h) hN0.le
      (le_trans (by linarith : (0 : ℝ) ≤ C₂ + 1) (le_max_right _ _))

/-- The factors `e ∣ q+1` survive the shift `q ↦ q+1`. -/
private lemma sum_range_filter_succ_dvd (M e : ℕ) (G : ℕ → ℝ) :
    ∑ q ∈ (Finset.range M).filter (fun q => e ∣ q + 1), G (q + 1)
      = ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), G k := by
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = ((Finset.range M).filter (fun q => e ∣ q + 1)).image (fun q => q + 1) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      rw [Finset.mem_image]
      exact ⟨e * m - 1, by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show e * m - 1 + 1 = e * m by omega]
        exact ⟨m, rfl⟩,
        by omega⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨q, hq, hqk⟩ := hk
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hqk ▸ hq.2⟩
  rw [hset, Finset.sum_image (f := G) (g := fun q : ℕ => q + 1) (fun x _ y _ hxy => by
    have h' : x + 1 = y + 1 := hxy
    omega)]

/-- The multiples of `e` in `Icc 1 M` are `e·m` for `m ∈ Icc 1 (M/e)`. -/
private lemma sum_filter_dvd_Icc (M e : ℕ) (he : 1 ≤ e) (g : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), g k
      = ∑ m ∈ Finset.Icc 1 (M / e), g (e * m) := by
  have he0 : 0 < e := he
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = (Finset.Icc 1 (M / e)).image (fun m => e * m) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      rw [Finset.mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨hm1, by rw [Nat.le_div_iff_mul_le he0, Nat.mul_comm]; exact h2⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
        (Nat.mul_le_mul_left e hm.2).trans (Nat.mul_div_le M e)⟩, ⟨m, rfl⟩⟩
  rw [hset, Finset.sum_image (f := g) (g := fun m : ℕ => e * m) (fun x _ y _ hxy => by
    have h' : e * x = e * y := hxy
    exact Nat.eq_of_mul_eq_mul_left he0 h')]

/-- `Σ_{m ∈ Icc 1 L} m^{-7/8} ≤ (1 + log L) L^{1/8}`. -/
private lemma sum_rpow_inv_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (-(7 / 8) : ℝ)
      ≤ (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hL0.le _
  have hterm : ∀ m ∈ Finset.Icc 1 L,
      (m : ℝ) ^ (-(7 / 8) : ℝ) = (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    rw [show (-(7 / 8) : ℝ) = (1 / 8 : ℝ) - 1 by norm_num, Real.rpow_sub hm0, Real.rpow_one,
      div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 L, (L : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm0 : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Icc.mp hm).1
          exact_mod_cast this
        have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le hmL (by norm_num))
          (by positivity)
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * LeanLab.HeathBrown1985.Hn L := by
        rw [LeanLab.HeathBrown1985.Hn]
    _ ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_left (LeanLab.HeathBrown1985.Hn_le L) hLp
    _ = (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by ring
/-- The `q`-sum against `A_q(N; χ₀, χ₀)`, bounded by `M^{1/8}(1 + log M) d(N)`. -/
private lemma sum_norm_Aq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M : ℕ), 1 ≤ N →
      ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ C * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound (t := 1 / 16) (by norm_num)
  refine ⟨K1, hK1pos.le, fun N M hN => ?_⟩
  have hcoef : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / (Nat.totient k : ℝ) ^ 2 ≤ K1 * (k : ℝ) ^ (-(7 / 8) : ℝ) := by
    intro k hk
    have h := hK1 k hk 1
    rwa [Real.rpow_one, show (1 : ℝ) - 2 + 2 * (1 / 16) = -(7 / 8) by norm_num] at h
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    have hz : (0 : ℝ) ^ (1 / 8 : ℝ) = 0 := Real.zero_rpow (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    simp [hz]
  have hterm : ∀ q ∈ Finset.range M,
      ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ ∑ e ∈ N.divisors,
            (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
              else 0) := by
    intro q _
    haveI : NeZero (q + 1) := ⟨by omega⟩
    have hAq : ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
            / (Nat.totient (q + 1) : ℝ) ^ 2 := by
      rw [Aq_chi1_chi1]
      have hk0 : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) := by
        have h := Nat.totient_pos.mpr (by omega : 0 < q + 1)
        exact_mod_cast h
      have hcast : ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ)
          = ((((ArithmeticFunction.moebius (q + 1) : ℤ)) : ℝ) : ℂ) := by push_cast; ring
      have hmu : ‖((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, hcast, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ≤ 1 := by
          have h2 := abs_moebius_le_one (n := q + 1)
          rw [← Int.cast_abs]
          exact_mod_cast h2
        have h3 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa using h3
      have hram : ‖ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [ramanujan_eq_re, Complex.norm_real, Real.norm_eq_abs]
        exact cN_abs_le_dvd N (q + 1) hN
      have hden : ‖(Nat.totient (q + 1) : ℂ) ^ 2‖ = (Nat.totient (q + 1) : ℝ) ^ 2 := by
        rw [norm_pow]
        congr 1
        rw [show ((Nat.totient (q + 1) : ℕ) : ℂ)
            = (((Nat.totient (q + 1) : ℕ) : ℝ) : ℂ) from by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, hden]
      have hnum : ‖(ArithmeticFunction.moebius (q + 1) : ℂ) ^ 2 * ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [norm_mul]
        simpa using mul_le_mul hmu hram (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hk0sq : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right hnum hk0sq.le
    have hk0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hAq hk0).trans (le_of_eq ?_)
    rw [show ((q + 1 : ℕ) : ℝ) * ((∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          / (Nat.totient (q + 1) : ℝ) ^ 2)
        = (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2) from by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e ∣ q + 1 <;> simp only [h, if_true, if_false] <;> ring
  have hswap : ∑ q ∈ Finset.range M,
        ∑ e ∈ N.divisors,
          (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
            else 0)
      = ∑ e ∈ N.divisors, (e : ℝ) *
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k),
            (k : ℝ) / (Nat.totient k : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.mul_sum,
      ← sum_range_filter_succ_dvd M e (fun k => (e : ℝ) * ((k : ℝ) / (Nat.totient k : ℝ) ^ 2))]
  have hper : ∀ e ∈ N.divisors, (e : ℝ) *
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), (k : ℝ) / (Nat.totient k : ℝ) ^ 2
      ≤ (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have he0 : 0 < e := he1
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have hMm : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hMp : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hMm _
    have hlogM : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hRhspos : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
      have h2 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
      positivity
    refine mul_le_mul_of_nonneg_left ?_ heR.le
    by_cases hMe : e ≤ M
    · have hL1 : 1 ≤ M / e := by
        rw [Nat.le_div_iff_mul_le he0]; simpa using hMe
      have hL0 : (0 : ℝ) < ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
      have hMeR : ((M / e : ℕ) : ℝ) ≤ (M : ℝ) / (e : ℝ) := Nat.cast_div_le
      rw [sum_filter_dvd_Icc M e he1]
      calc ∑ m ∈ Finset.Icc 1 (M / e), ((e * m : ℕ) : ℝ) / (Nat.totient (e * m) : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Icc 1 (M / e),
              K1 * (((e * m : ℕ)) : ℝ) ^ (-(7 / 8) : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have h1 : 1 ≤ e * m :=
              Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
            exact hcoef (e * m) h1
        _ = K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ∑ i ∈ Finset.Icc 1 (M / e), (i : ℝ) ^ (-(7 / 8) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg e) (Nat.cast_nonneg m)]
            ring
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M / e : ℕ) : ℝ) ^ (1 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_rpow_inv_le (M / e) hL1) ?_
            positivity
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)) := by
            have hlogMe : (0 : ℝ) ≤ 1 + Real.log ((M / e : ℕ) : ℝ) := by
              have h5 : (1 : ℝ) ≤ ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
              have h6 : (0 : ℝ) ≤ Real.log ((M / e : ℕ) : ℝ) := Real.log_nonneg h5
              linarith
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hlogMe
            exact Real.rpow_le_rpow (by positivity) hMeR (by norm_num)
        _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log ((M / e : ℕ) : ℝ)) := by
            have hdiv : ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)
                = (M : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) ^ (1 / 8 : ℝ) :=
              Real.div_rpow hMm heR.le (1 / 8)
            have hcomb : (e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹ = (e : ℝ)⁻¹ := by
              rw [← Real.rpow_neg heR.le, ← Real.rpow_add heR,
                show (-(7 / 8) : ℝ) + (-(1 / 8)) = -1 by norm_num, Real.rpow_neg heR.le,
                Real.rpow_one]
            rw [hdiv, div_eq_mul_inv]
            calc K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
                  ((1 + Real.log ((M / e : ℕ) : ℝ)) *
                    ((M : ℝ) ^ (1 / 8 : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹))
                = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    ((e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹) := by ring
              _ = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    (e : ℝ)⁻¹ := by rw [hcomb]
              _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ)
                    * (1 + Real.log ((M / e : ℕ) : ℝ)) := by ring
        _ ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
            have h1 : Real.log ((M / e : ℕ) : ℝ) ≤ Real.log M := by
              refine Real.log_le_log hL0 ?_
              exact_mod_cast (Nat.div_le_self M e)
            have h2 : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) := by
              have h3 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
              positivity
            exact mul_le_mul_of_nonneg_left (by linarith) h2
    · have hempty : (Finset.Icc 1 M).filter (fun k => e ∣ k) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨⟨hk1, hk2⟩, m, rfl⟩ := hk
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hk1
        · have h4 : e ≤ e * m := by
            have h5 : e * 1 ≤ e * m := Nat.mul_le_mul_left e h
            simpa using h5
          omega
      rw [hempty, Finset.sum_empty]
      exact hRhspos
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [hswap]
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  calc ∑ e ∈ N.divisors,
        (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
      = ∑ _e ∈ N.divisors, (K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ)) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have heR : (e : ℝ) ≠ 0 := by positivity
        rw [show (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
            = ((e : ℝ) * (e : ℝ)⁻¹) * (K1 * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) by ring,
          mul_inv_cancel₀ heR, one_mul]
        ring
    _ = K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        try ring

/-- LEAF: display 7.20 page 29, Lemma 7.6, at `ρ₁ = ρ₂ = 1`, with `B_φ(1, 1) = 1` from
display 7.1 page 26, inserted into the pole pole sum of page 28. Class MEDIUM. Pointwise
`I_q^φ(N; 1, 1) = N B_φ(1, 1) + O_A(N ^ (-A))` for `1 ≤ T_q ≤ N`; the error times
`Σ_{q ≤ R} |A_q(N; χ₀, χ₀)|` is small in mean square. -/
private theorem leaf_pole_integral_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨CE, hCE0, hCE⟩ := iphi_err ϕ G hϕ hG
  obtain ⟨CA, hCA0, hCA⟩ := sum_norm_Aq_le
  refine ⟨(CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  set Tf : ℕ → ℝ := fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / (X : ℝ) ^ ϑ with hTf
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hX1 hϑ0.le
  have hRX : R ≤ (X : ℝ) := by
    have h : R ≤ (X : ℝ) ^ (1 : ℝ) := by
      rw [hR]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rwa [Real.rpow_one] at h
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.le_floor (by simpa using hR1)
  have hMR : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hMRX : (M : ℝ) ≤ (X : ℝ) := le_trans hMR hRX
  have hTfk : ∀ q : ℕ, Tf q = R ^ (-(1 / 4) : ℝ) * (X : ℝ) * (q : ℝ) / R := by
    intro q; rw [hTf]
  have hTfmul : ∀ q : ℕ, Tf (q + 1) = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by
    intro q; rw [hTfk]; push_cast; ring
  have hcval : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R := by
    rw [hcval]; exact Real.one_le_rpow hX1 (by linarith)
  have hT1 : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    rw [hTfmul]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) (le_trans (by norm_num) hbase)
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)
        = ∑ q ∈ Finset.range M,
            Aq chi1 chi1 (N : ℤ) (q + 1) * (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ)) := by
    intro N _
    rw [hM]
    unfold polePoleS10
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hNbound : ∀ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖
        ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    rw [hpoint N hN]
    calc ‖∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) *
          (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖
        ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1) *
            (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ * (CE * Tf (q + 1)) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hCE N (Tf (q + 1)) hN1 (hT1 q)) (norm_nonneg _)
      _ = (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [hTfmul]; ring
      _ ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCA N M hN1) (by positivity)
  have hsum : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun N hN => ?_)
    have h1 := hNbound N hN
    have h2 : (0 : ℝ) ≤ ‖polePoleS10 ϕ G N R Tf -
        (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ := norm_nonneg _
    calc ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
        ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
            ((N.divisors.card : ℝ)) ^ 2 := by ring
  have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2
      ≤ (X : ℝ) * (1 + Real.log X) ^ 3 := by
    have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
    have hH : LeanLab.HeathBrown1985.Hn X ≤ 1 + Real.log X := LeanLab.HeathBrown1985.Hn_le X
    have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity))
  have hstep1 : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3) :=
    hsum.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hlogM : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    exact Real.log_le_log hM0 hMRX
  have hM18 : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  have hR14 : R ^ (1 / 4 : ℝ) = (X : ℝ) ^ (ϑ / 4) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hc2 : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 = (X : ℝ) ^ (2 - 5 * ϑ / 2) := by
    rw [hcval, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have hcomb : (X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)
      = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
    rw [hR14]
    calc (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4) * (X : ℝ)
        = (X : ℝ) ^ (2 - 5 * ϑ / 2) * ((X : ℝ) ^ (ϑ / 4) * (X : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
      _ = (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4 + 1) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ ((2 - 5 * ϑ / 2) + (ϑ / 4 + 1)) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
            congr 1
            ring
  have hlogb : (1 + Real.log X) ^ 5 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
    have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
      have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
        rw [← div_eq_inv_mul, le_div_iff₀ hl2]; linarith
      nlinarith
    calc (1 + Real.log X) ^ 5 ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 :=
          pow_le_pow_left₀ (by linarith) h1 5
      _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
  have hstep2 : ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
      ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have hA : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 ≤ (X : ℝ) ^ (2 - 5 * ϑ / 2) := le_of_eq hc2
    have hlogM1 : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hB : (1 + Real.log M) ^ 2 ≤ (1 + Real.log X) ^ 2 :=
      pow_le_pow_left₀ hlogM1 (by linarith) 2
    have hC : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤ R ^ (1 / 4 : ℝ) := by
      rw [hM18]
      exact Real.rpow_le_rpow (Nat.cast_nonneg M) hMR (by norm_num)
    have h1 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) := mul_le_mul_of_nonneg_left hA h0
    have h2 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 :=
      mul_le_mul h1 hB (by positivity) (by positivity)
    have h3 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ) :=
      mul_le_mul h2 hC (by positivity) (by positivity)
    have h4 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3)
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) :=
      mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
    calc ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
        = (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by ring
      _ ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := h4
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := rfl
      _ = (CE * CA) ^ 2 * ((X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)) *
            ((1 + Real.log X) ^ 2 * (1 + Real.log X) ^ 3) := by ring
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
          rw [hcomb, ← pow_add]
  have hstep3 : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have h1 : (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have ha : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
      mul_le_mul_of_nonneg_left h1 h0
    have hb : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
      mul_le_mul ha hlogb (by positivity) (by positivity)
    calc (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := hb
      _ = (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
          ring
  have hstep4 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 := by positivity
    have h1 : (X : ℝ) ^ (3 - ϑ) ≤ (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hX0.le _)
    have h3 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ)
        ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 h0
    exact mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))


/-- LEAF: the tail `q > R` of the singular series in the main term `N 𝔖(N)` of display 7.17
page 28, with `A_q(N; χ₀, χ₀) = μ(q)² c_q(N) / φ(q)²` from display 6.4 page 23 and the
singular series 2.9 page 6. Class MEDIUM. -/
private theorem leaf_singular_tail_S10 (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨K, hKpos, hK⟩ := singular_tail_cut ϑ hϑ0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hpX : ∀ a : ℝ, (0 : ℝ) ≤ (X : ℝ) ^ a := fun a => Real.rpow_nonneg (by positivity) a
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log X := by linarith
  set M : ℕ := ⌊(X : ℝ) ^ ϑ⌋₊ with hM
  set D : ℝ := K * (X : ℝ) ^ (-(3 / 4) * ϑ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- the `A_q` sum is the cast of the real truncation of the singular series
  have hsumEq : ∀ N : ℕ, (∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1)) =
      (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) := by
    intro N
    have hterm : ∀ q : ℕ, Aq chi1 chi1 (N : ℤ) (q + 1) =
        ((((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 / (Nat.totient (q + 1) : ℝ) ^ 2 *
          (ramanujan (q + 1) (N : ℤ)).re : ℝ) : ℂ) := by
      intro q
      rw [Aq_chi1_chi1, ramanujan_eq_re]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Complex.ofReal_sum]
    congr 1
    have step : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) =
        ∑ q ∈ Finset.range M, ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 /
          (Nat.totient (q + 1) : ℝ) ^ 2 * (ramanujan (q + 1) (N : ℤ)).re := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun q _ => by rw [add_comm])
    rw [step]
  -- pointwise bound
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ≤ (N : ℝ) * D * (N.divisors.card : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hb := hK X hX N hN1
    rw [hsumEq N]
    have hcast : ((N : ℂ) * (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) -
          (N : ℂ) * ((singular N : ℝ) : ℂ)) =
        (((N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      show |(N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N| =
        (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N| from by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]]
    rw [hD]
    calc (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N|
        ≤ (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) * (N.divisors.card : ℝ) := by ring
  -- summation
  have hsum_le : ∑ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
      (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
        ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 ≤
        (X : ℝ) * (1 + Real.log X) ^ 3 := by
      have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
      have hH : (LeanLab.HeathBrown1985.Hn X) ≤ 1 + Real.log X :=
        LeanLab.HeathBrown1985.Hn_le X
      have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    have hstep1 : ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
        ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun N hN => ?_)
      have h1 := hpoint N hN
      have h2 : (0 : ℝ) ≤ ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ := norm_nonneg _
      have hNle : (N : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hN).2
      have hd0 : (0 : ℝ) ≤ (N.divisors.card : ℝ) := by positivity
      have h3 : (N : ℝ) * D * (N.divisors.card : ℝ) ≤ ((X : ℝ) * D) * (N.divisors.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hd0
        exact mul_le_mul_of_nonneg_right hNle hD0
      calc ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
            (N : ℂ) * (singular N : ℂ)‖ ^ 2
          ≤ ((N : ℝ) * D * (N.divisors.card : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ h2 h1 2
        _ ≤ (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
    have hstep2 : ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 =
        (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      ring
    -- the powers
    have hXD : (X : ℝ) ^ 2 * D ^ 2 = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
      rw [hD]
      have h1 : ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2 = (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        push_cast
        ring
      have h2 : (X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) =
          (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
        congr 1
        push_cast
        ring
      calc (X : ℝ) ^ 2 * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2
          = (X : ℝ) ^ 2 * (K ^ 2 * ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2) := by ring
        _ = (X : ℝ) ^ 2 * (K ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by rw [h1]
        _ = K ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by ring
        _ = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by rw [h2]
    have hlogb : (1 + Real.log X) ^ 3 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
      have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
        have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
          rw [← div_eq_inv_mul, le_div_iff₀ hl2]
          linarith
        nlinarith
      have h3 : (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := by
        have : (1 + Real.log X) ^ 5 = (1 + Real.log X) ^ 3 * (1 + Real.log X) ^ 2 := by ring
        rw [this]
        have h4 : (1 : ℝ) ≤ (1 + Real.log X) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by positivity) h4
      calc (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := h3
        _ ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
        _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
    have hXpow : (X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ) = (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by
      rw [show (3 : ℝ) - 3 / 2 * ϑ = (2 - 3 / 2 * ϑ) + 1 by ring, Real.rpow_add hX0,
        Real.rpow_one]
    have hXpow2 : (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXpow0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by positivity
    calc ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2
        ≤ ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := hstep1
      _ = (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := hstep2
      _ ≤ (X : ℝ) ^ 2 * D ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hd2
          exact mul_nonneg (by positivity) (by positivity)
      _ = K ^ 2 * ((X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ)) * (1 + Real.log X) ^ 3 := by
          rw [hXD]; ring
      _ = K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3 := by rw [hXpow]
      _ ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) * ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := by
          have h1 : K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_le_mul_of_nonneg_left hXpow2 (by positivity)
          have h2 : (0 : ℝ) ≤ (1 + Real.log X) ^ 3 := by positivity
          have h3 : (0 : ℝ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_nonneg (by positivity) (hpX _)
          calc K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3
              ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) * (1 + Real.log X) ^ 3 :=
                mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) *
                  ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
                mul_le_mul_of_nonneg_left hlogb h3
      _ = (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by ring
      _ ≤ (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (hpX _)
  exact hsum_le

/-- Assembly of `leaf_pole_pole_S10` from the two pole lemmas, by
`P - N 𝔖 = (P - N Σ_q A_q) + (N Σ_q A_q - N 𝔖)`. -/
private theorem pole_pole_assembly_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₁, h₁⟩ := leaf_pole_integral_S10 ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₂, h₂⟩ := leaf_singular_tail_S10 ϑ hϑ0 hϑ
  refine ⟨2 * (C₁ + C₂), fun X hX => ?_⟩
  set A : ℕ → ℂ := fun N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
        (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) with hA
  set B : ℕ → ℂ := fun N => (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
        (((N : ℝ) * singular N : ℝ) : ℂ) with hB
  have hAs : ∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 ≤
      C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hA] using h₁ X hX
  have hBs : ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2 ≤
      C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hB] using h₂ X hX
  have hkey : ∀ N : ℕ,
      polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N =
        A N + B N := by
    intro N
    rw [hA, hB]
    push_cast
    ring
  calc ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N‖ ^ 2
      = ∑ N ∈ Finset.Icc 1 X, ‖A N + B N‖ ^ 2 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [hkey N]
    _ ≤ ∑ N ∈ Finset.Icc 1 X, 2 * (‖A N‖ ^ 2 + ‖B N‖ ^ 2) := by
        refine Finset.sum_le_sum fun N _ => ?_
        nlinarith [norm_add_le (A N) (B N), norm_nonneg (A N), norm_nonneg (B N),
          norm_nonneg (A N + B N), sq_nonneg (‖A N‖ - ‖B N‖)]
    _ = 2 * (∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 +
          C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) := by
        nlinarith [hAs, hBs]
    _ = 2 * (C₁ + C₂) * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
        ring

/-- LEAF: the main term `N 𝔖(N)` of display 7.17, page 28, from the pole pole sum by display
7.20 page 29 at `ρ₁ = ρ₂ = 1` with `B_φ(1, 1) = 1` by 7.1, and the tail `q > R` of the
singular series. Class MEDIUM. -/
theorem leaf_pole_pole_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  exact pole_pole_assembly_S10 ϕ G hϕ hG ϑ hϑ0 hϑ

/-! ## Mechanical steps, PROVED -/

/-- `‖a + b + c + d‖ ^ 2 ≤ 4 (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2)`. PROVED. -/
theorem norm_add4_sq_le_S10 (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖a + b + c + d‖ := norm_nonneg _
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Abstract four term mean square addition: if each of `f₁, f₂, f₃, f₄` has mean square at
most `Cᵢ B X`, so does their sum with constant `4 (C₁ + C₂ + C₃ + C₄)`. PROVED. -/
theorem ms_add4_S10 (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℂ) (B : ℕ → ℝ)
    (h₁ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 ≤ C * B X)
    (h₂ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 ≤ C * B X)
    (h₃ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 ≤ C * B X)
    (h₄ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2 ≤ C * B X) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2 ≤ C * B X := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  refine ⟨4 * (C₁ + C₂ + C₃ + C₄), fun X hX => ?_⟩
  calc ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2
      ≤ ∑ N ∈ Finset.Icc 1 X,
          4 * (‖f₁ X N‖ ^ 2 + ‖f₂ X N‖ ^ 2 + ‖f₃ X N‖ ^ 2 + ‖f₄ X N‖ ^ 2) :=
        Finset.sum_le_sum fun N _ => norm_add4_sq_le_S10 _ _ _ _
    _ = 4 * (∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 +
          ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ ≤ 4 * (C₁ * B X + C₂ * B X + C₃ * B X + C₄ * B X) := by
        linarith [h₁ X hX, h₂ X hX, h₃ X hX, h₄ X hX]
    _ = 4 * (C₁ + C₂ + C₃ + C₄) * B X := by ring

/-- Assembly, without sorry: the four leaves give the merged estimate, exactly the statement
of the hypothesis `hmerged` of `leaf_main_iff_zero_pair_S10` and of the conclusion of
`merged_of_prop75_S10`. The pointwise identity is
`I - N 𝔖 - 𝓜 - 𝒵 = (I - E) + (E - E') + (E' - P - 𝓜 - 𝒵) + (P - N 𝔖)`. -/
theorem merged_split_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  set Tf : ℕ → ℕ → ℝ := fun X q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ
    with hTf
  set I : ℕ → ℕ → ℂ := fun X N => ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
      bRhat G ((X : ℝ) ^ ϑ) (Tf X) α * ee (-(N * α)) with hI
  set B : ℕ → ℝ := fun X => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5
    with hB
  have fix : ∀ (f : ℕ → ℕ → ℂ),
      (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) →
      ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤ C * B X := by
    rintro f ⟨C, hC⟩
    exact ⟨C, fun X hX => by simp only [hB]; rw [← mul_assoc]; exact hC X hX⟩
  have key := ms_add4_S10
    (fun X N => I X N - charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - N * singular N) B
    (fix _ (leaf_char_expansion_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_inner_lemma74_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_outer_lemma74_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_pole_pole_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun X hX => ?_⟩
  have h := hC X hX
  rw [mul_assoc]
  calc _ = ∑ N ∈ Finset.Icc 1 X,
          ‖(I X N - charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
              polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
              Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - N * singular N)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        congr 2; ring
    _ ≤ C * B X := h

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.norm_add4_sq_le_S10
#print axioms LeanLab.BhowmikGrimmelt2026.ms_add4_S10
#print axioms LeanLab.BhowmikGrimmelt2026.merged_split_S10
