import LeanLab.ExceptionalSet.PointwiseDivisorBounds739
import LeanLab.ExceptionalSet.PointwiseModuli739
import LeanLab.ExceptionalSet.SPLIT_leaf_pointwise
import LeanLab.ExceptionalSet.GammaRanges465

/-!
The universal conductor tests in the split of P0082 Lemma 7 each force a
lower bound at every tested frequency. AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.Supply465

open Finset Real Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)

/-- The complete positive error in displays 14 and 15 has the same gcd
loss as the finite sum. This supplies the coprime case with no conductor loss. -/
theorem divisorError_gcd_power_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (P : ℝ) (m : ℤ), 1 ≤ r → 1 ≤ P → m ≠ 0 →
      divisorError r P m ≤ C * Int.gcd m r * m.natAbs.divisors.card * P ^ (ε - 1) := by
  obtain ⟨C, hC, h⟩ := divisor_envelopes_power_bound ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro r P m hr hP hm
  obtain ⟨hf, ht⟩ := h r P m hr hP hm
  have hp : 0 < P := by linarith
  have hh := div_le_div_of_nonneg_right hf hp.le
  unfold divisorError
  rw [Real.rpow_sub_one hp.ne'] at ht ⊢
  convert add_le_add hh ht using 1 <;> ring

/-- For every frequency in the upper half window there are admissible small
and large moduli with errors below any prescribed multiple of inverse E.
In fact the conclusion holds at every positive frequency up to X. -/
theorem pointwise_small_and_large_error_witnesses
    (γ δ κ η : ℝ) (hγ : 1 < γ) (hγ' : γ < 3 / 2)
    (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ F γ N →
      1 ≤ calE γ κ N ∧
      divisorError 1 (F γ N ^ (6 * δ)) m ≤ η / calE γ κ N ∧
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ F γ N ^ (6 * δ) ∧
        calE γ κ N ^ (1 / 7 : ℝ) < (r : ℝ) ∧
        (Int.gcd m r : ℝ) < (r : ℝ) / 24 ∧
        divisorError r (F γ N ^ (6 * δ)) m ≤ η / calE γ κ N := by
  obtain ⟨C, hC, hD⟩ := divisorError_gcd_power_bound (1 / 4) (by norm_num)
  obtain ⟨B, hB, hτ⟩ := gammaTwo_divisor_envelope (δ / 8) (by positivity)
  obtain ⟨N₁, hN₁⟩ := P_inverse_sqrt_le_inv_E γ (δ / 4) κ hγ hγ' (by positivity) hκ
  have hXtop : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hutop := (tendsto_rpow_atTop (by positivity : 0 < 6 * δ / 16)).comp hXtop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hutop.eventually_ge_atTop (max 26 (max B (26 * C / η))))
  refine ⟨max 2 (max N₁ N₂), ?_⟩
  intro N hN m hm hmX
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  let X := F γ N
  let P := X ^ (6 * δ)
  let E := calE γ κ N
  let u := X ^ (6 * δ / 16)
  let t := P ^ (1 / 8 : ℝ)
  have hlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hX : 1 ≤ X := Real.one_le_exp (Real.rpow_nonneg hlog _)
  have hP : 1 ≤ P := Real.one_le_rpow hX (by positivity)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ.le (Real.rpow_nonneg hlog _))
  have hx0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hp0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have ht0 : 0 < t := Real.rpow_pos_of_pos hp0 _
  have hu : max 26 (max B (26 * C / η)) ≤ u :=
    hN₂ N (by omega)
  have hu26 : 26 ≤ u := (le_max_left _ _).trans hu
  have huB : B ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hut : u ^ 2 = t := by
    dsimp only [u, t, P]
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have ht8 : t ^ 8 = P := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hutle : u ≤ t := by rw [← hut]; nlinarith
  have hCt : 26 * C ≤ η * t := by
    have hk := ((le_max_right _ _).trans ((le_max_right _ _).trans hu)).trans hutle
    exact (div_le_iff₀ hη).mp hk |>.trans_eq (mul_comm _ _)
  have hEt : E ≤ t := by
    have hh := hN₁ N (by omega)
    have hid : (F γ N ^ (6 * (δ/4))) ^ (-(1/2:ℝ)) = t⁻¹ := by
      dsimp only [t, P, X]
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hid, one_div] at hh
    exact (inv_le_inv₀ ht0 (lt_of_lt_of_le zero_lt_one hE)).mp hh
  have hmpos : 0 < m := by omega
  have hM : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hmpos.ne'
  have hMX : (m.natAbs : ℝ) ≤ X := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hmpos.le)]
    exact hmX
  have hT : (m.natAbs.divisors.card : ℝ) ≤ t := by
    have hh := hτ X hX m.natAbs hM hMX
    have hid : (X ^ (6 * (δ/8))) ^ (1/2:ℝ) = u := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    rw [hid] at hh
    exact hh.trans (by rw [← hut, pow_two]; gcongr)
  let b := ⌊E ^ (1/7:ℝ)⌋₊
  let s := Ioc b (b + 24 * m.natAbs.divisors.card + 1)
  have hs : ∀ r ∈ s, 0 < r := fun r hr => (Nat.zero_le b).trans_lt (mem_Ioc.mp hr).1
  have hscard : 24 * m.natAbs.divisors.card < s.card := by dsimp [s]; rw [Nat.card_Ioc]; omega
  obtain ⟨r, hrs, hrg⟩ := exists_modulus_small_gcd m.natAbs (Nat.ne_of_gt hM) s hs hscard
  obtain ⟨hrlo, hrhi⟩ := mem_Ioc.mp hrs
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hcap : E ^ (1/7:ℝ) ≤ t :=
    (le_trans (Real.rpow_le_rpow_of_exponent_le hE (by norm_num : (1/7:ℝ) ≤ 1)) (by simpa using hEt))
  have hb : (b : ℝ) ≤ t := (Nat.floor_le (Real.rpow_nonneg hE0.le _)).trans hcap
  have hr : (r : ℝ) ≤ 26 * t := by
    have hh : (r : ℝ) ≤ b + 24 * (m.natAbs.divisors.card : ℝ) + 1 := by exact_mod_cast hrhi
    linarith
  have ht26 : 26 ≤ t := hu26.trans hutle
  have ht1 : 1 ≤ t := by linarith
  have hrP : (r : ℝ) ≤ P := by
    rw [← ht8]
    calc
      _ ≤ 26 * t := hr
      _ ≤ t ^ 2 := by rw [pow_two]; gcongr
      _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
  have herr (k : ℕ) (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ 26*t) : divisorError k P m ≤ η/E := by
    have hh := hD k P m hk hP hmpos.ne'
    have hg : (Int.gcd m k : ℝ) ≤ 26*t := (Nat.cast_le.mpr (Nat.gcd_le_right _ hk)).trans hk'
    have hpow : P ^ ((1/4:ℝ)-1) = (t^6)⁻¹ := by
      dsimp only [t]
      rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_neg hp0.le]
      norm_num
    rw [hpow] at hh
    apply hh.trans
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos ht0 _) hE0]
    calc
      _ ≤ C * (26*t) * t * t := by gcongr
      _ = (26*C) * t ^ 3 := by ring
      _ ≤ (η*t) * t ^ 3 := mul_le_mul_of_nonneg_right hCt (by positivity)
      _ = η * t ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide)) hη.le
  refine ⟨hE, herr 1 (by decide) (by norm_num; linarith), r, hs r hrs, hrP,
    (Nat.floor_lt (Real.rpow_nonneg hE0.le _)).mp hrlo, ?_, herr r (hs r hrs) hr⟩
  have hgr : 24 * (Int.gcd m r : ℝ) < r := by exact_mod_cast hrg
  linarith

/-- Either universal conductor test gives the lower bound with half the
constant at each positive frequency where the test holds. There is no
exceptional set in this implication. -/
theorem universal_conductor_test_forces_pointwise
    (γ δ κ c A : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) (hδ : 0 < δ)
    (hκ : 0 < κ) (hc : 0 < c) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ F γ N → ∀ y : ℝ,
      let X := F γ N
      let P := X ^ (6 * δ)
      let E := calE γ κ N
      let lower := c * X * E ^ (-(1/10 : ℝ))
      let rhs := fun r : ℕ => y + A * X * divisorError r P m
      ((∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → (r : ℝ) ≤ E ^ (1/7 : ℝ) → lower ≤ rhs r) ∨
       (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → E ^ (1/7 : ℝ) < (r : ℝ) →
          (Int.gcd m r : ℝ) < (r : ℝ)/24 → lower ≤ rhs r)) →
        c/2 * X * E ^ (-(1/10 : ℝ)) ≤ y := by
  let η := c / (2 * A)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₁, hN₁⟩ := pointwise_small_and_large_error_witnesses γ δ κ η hγ hγ' hδ hκ hη
  refine ⟨max 1 N₁, ?_⟩
  intro N hN m hm hmX y
  obtain ⟨hE, hunit, r, hr, hrP, hrE, hrg, herr⟩ :=
    hN₁ N ((le_max_right _ _).trans hN) m hm hmX
  dsimp only
  intro h
  let E := calE γ κ N
  let X := F γ N
  let P := X ^ (6 * δ)
  have he0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hx : 0 ≤ X := (Real.exp_pos _).le
  have h1P : 1 ≤ P := (by exact_mod_cast hr : (1:ℝ) ≤ r).trans hrP
  have h1E : 1 ≤ E ^ (1/7 : ℝ) := Real.one_le_rpow hE (by norm_num)
  have hweak : E⁻¹ ≤ E ^ (-(1/10:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hE (by norm_num)
  have habs (k : ℕ) (hk : divisorError k P m ≤ η / E) :
      A * X * divisorError k P m ≤ c/2 * X * E ^ (-(1/10:ℝ)) := by
    calc
      _ ≤ A * X * (η / E) := mul_le_mul_of_nonneg_left hk (mul_nonneg hA.le hx)
      _ = c/2 * X * E⁻¹ := by dsimp [η]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hweak (by positivity)
  rcases h with hs | hl
  · have hmain := hs 1 (by decide) (by simpa using h1P) (by simpa using h1E)
    have hslack := habs 1 hunit
    change c * X * E ^ (-(1/10:ℝ)) ≤ y + A * X * divisorError 1 P m at hmain
    change c/2 * X * E ^ (-(1/10:ℝ)) ≤ y
    linarith only [hmain, hslack]
  · have hmain := hl r hr hrP hrE hrg
    have hslack := habs r herr
    change c * X * E ^ (-(1/10:ℝ)) ≤ y + A * X * divisorError r P m at hmain
    change c/2 * X * E ^ (-(1/10:ℝ)) ≤ y
    linarith only [hmain, hslack]

/-- The two sealed tests have the same strength at each allowed gamma.
The implication in either direction first eliminates the divisor error. -/
theorem pointwise_conductor_cases_equivalent (γ : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) :
    (type_of% (leaf_pointwise_small_conductor γ hγ hγ')) ↔
    (type_of% (leaf_pointwise_large_conductor γ hγ hγ')) := by
  constructor
  all_goals
    rintro ⟨δ₀, hδ₀, h⟩
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδ'
    obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδ'
    refine ⟨κ₀, hκ₀, ?_⟩
    intro κ hκ hκ'
    obtain ⟨c, A, hc, hA, N₀, h⟩ := h κ hκ hκ'
    obtain ⟨N₁, hforce⟩ := universal_conductor_test_forces_pointwise γ δ κ c A hγ hγ' hδ hκ hc hA
    refine ⟨c/2, A, by positivity, hA, max N₀ N₁, ?_⟩
    intro N hN r hr hrP hrE j hj n hn heven hmX
  case' mp => intro _
  all_goals
    have hmpos : 1 ≤ nu γ n + j := by
      have hx : 0 < F γ N := Real.exp_pos _
      have hlo := (mem_filter.mp hn).2.1
      have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
      have hpos : (0 : ℝ) < ((nu γ n + j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hpos
    have hP0 : 0 ≤ F γ N ^ (6 * δ) := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
    have hD := divisorError_nonneg r _ (nu γ n + j) hP0
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg hA.le (Real.exp_pos _).le) hD))
    apply hforce N ((le_max_right _ _).trans hN) (nu γ n + j) hmpos hmX
      (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re
  · exact Or.inl fun q hq hp he =>
      h N ((le_max_left _ _).trans hN) q hq hp he j hj n hn heven hmX
  · exact Or.inr fun q hq hp he hg =>
      h N ((le_max_left _ _).trans hN) q hq hp he j hj n hn heven hmX hg

/-- At each positive frequency up to X the divisor error alone fails both universal tests. -/
theorem divisor_error_alone_fails_both_tests
    (γ δ κ c A : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) (hδ : 0 < δ)
    (hκ : 0 < κ) (hc : 0 < c) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ F γ N →
      let X := F γ N
      let P := X ^ (6 * δ)
      let E := calE γ κ N
      let lower := c * X * E ^ (-(1/10 : ℝ))
      let rhs := fun r : ℕ => A * X * divisorError r P m
      ¬ ((∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → (r : ℝ) ≤ E ^ (1/7 : ℝ) → lower ≤ rhs r) ∨
         (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → E ^ (1/7 : ℝ) < (r : ℝ) →
           (Int.gcd m r : ℝ) < (r : ℝ)/24 → lower ≤ rhs r)) := by
  obtain ⟨N₀, hN₀⟩ := universal_conductor_test_forces_pointwise γ δ κ c A hγ hγ' hδ hκ hc hA
  refine ⟨N₀, ?_⟩
  intro N hN m hm hmX
  dsimp only
  intro htest
  have hlower := hN₀ N hN m hm hmX 0 (by simpa only [zero_add] using htest)
  have hF : 0 < F γ N := Real.exp_pos _
  have hE : 0 < calE γ κ N := Real.exp_pos _
  exact (not_le_of_gt (mul_pos (mul_pos (by positivity : 0 < c/2) hF)
    (Real.rpow_pos_of_pos hE _))) hlower

/-- The small conductor statement is exactly the integral lower bound at every tested index. -/
theorem small_conductor_iff_integral_lower (γ : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) :
    (type_of% (leaf_pointwise_small_conductor γ hγ hγ')) ↔
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
          ∀ n ∈ LeanLab.ExceptionalSet.DecompJ200.window γ N,
            Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
            c * F γ N * calE γ κ N ^ (-(1/10 : ℝ)) ≤
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re := by
  constructor
  · rintro ⟨δ₀, hδ₀, h⟩
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδ'
    obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδ'
    refine ⟨κ₀, hκ₀, ?_⟩
    intro κ hκ hκ'
    obtain ⟨c, A, hc, hA, N₀, h⟩ := h κ hκ hκ'
    obtain ⟨N₁, hforce⟩ := universal_conductor_test_forces_pointwise γ δ κ c A hγ hγ' hδ hκ hc hA
    refine ⟨c/2, by positivity, max N₀ N₁, ?_⟩
    intro N hN j hj n hn heven hX
    have hm : 1 ≤ nu γ n + j := by
      have hx : 0 < F γ N := Real.exp_pos _
      have hlo := (mem_filter.mp hn).2.1
      have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
      have hp : (0 : ℝ) < ((nu γ n + j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hp
    apply hforce N ((le_max_right _ _).trans hN) (nu γ n + j) hm hX _
    exact Or.inl fun q hq hp he =>
      h N ((le_max_left _ _).trans hN) q hq hp he j hj n hn heven hX
  · rintro ⟨δ₀, hδ₀, h⟩
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδ'
    obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδ'
    refine ⟨κ₀, hκ₀, ?_⟩
    intro κ hκ hκ'
    obtain ⟨c, hc, N₀, h⟩ := h κ hκ hκ'
    refine ⟨c, 1, hc, zero_lt_one, N₀, ?_⟩
    intro N hN r _ _ _ j hj n hn heven hX
    apply (h N hN j hj n hn heven hX).trans
    apply le_add_of_nonneg_right
    rw [one_mul]
    have hx : 0 < F γ N := Real.exp_pos _
    exact mul_nonneg hx.le (divisorError_nonneg _ _ _ (Real.rpow_nonneg hx.le _))

end LeanLab.ExceptionalSet.Supply465
