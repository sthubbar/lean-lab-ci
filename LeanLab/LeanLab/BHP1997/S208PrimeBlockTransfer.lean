import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.S208PrimeBlockCoprime
import LeanLab.BHP1997.S208LowHeightPrime

namespace LeanLab.BHP1997.DecompC165d

open Complex Filter DecompC165b

/-- P0069 page 20 and page 11 display 3.2. The prime-block estimate for every
principal character follows from the estimate for the bare prime sum on the same
range. The discarded primes have at most logarithmic cardinality. -/
theorem s208_prime_block_32_of_unweighted {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (upperHeight : ℝ → ℝ)
    (hplain : ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, C, hplain⟩ := hplain A hA
  have hθ : 0 < (11 / 20 + ε : ℝ) := by linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (s208_prime_block_principal_difference_eventually (mul_pos hθ hε) A)
  refine ⟨K + 1, max 1 (max C X), ?_⟩
  intro x hx q hq hqQ P u v hP hPcap hPu huv hv t ht₀ htY
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxCX : max C X ≤ x := (le_max_right _ _).trans hx
  have hqX : (q : ℝ) ≤ x := by
    let Y : ℝ := x ^ (11 / 20 + ε)
    have hqreal : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    refine hqreal.trans ?_
    unfold sieveQ
    change (⌊(Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2⌋₊ : ℝ) ≤ x
    calc
      _ ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
        Nat.floor_le (by positivity)
      _ ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
        div_le_self (by positivity) (by norm_num)
      _ = x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg hx0 _)]
        rw [← Real.rpow_mul hx0]
        congr 1
        ring
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at hε8 ⊢; linarith)
      _ = x := Real.rpow_one _
  classical
  let S := (Finset.range (⌊v⌋₊ + 1)).filter
    (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  have hS : ∀ p ∈ S, p.Prime ∧ u ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hprime, hu, _⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨hprime, hu.le⟩
  have hP' : x ^ ((11 / 20 + ε) * ε) / 2 ≤ P := by
    rw [Real.rpow_mul hx0]
    exact hP
  have hdiff := hX x ((le_max_right _ _).trans hxCX) q (Nat.succ_le_iff.mp hq)
    hqX P u hP' hPu S hS t
  have hbare := hplain x ((le_max_left _ _).trans hxCX) P u v hP hPcap hPu huv hv t ht₀ htY
  calc
    _ ≤ _ := norm_le_norm_add_norm_sub' _ _
    _ ≤ K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) + P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
      add_le_add hbare hdiff
    _ = _ := by ring

/-- P0069 page 11 display 3.2 and page 20 Lemma 5. A bare prime estimate
above the endpoint x to the power ε over four supplies the block bound on
the full stated modulus and endpoint ranges. -/
theorem s208_prime_block_32_of_local_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (upperHeight : ℝ → ℝ)
    (hlocal : ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ^ (ε / 4) ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  apply s208_prime_block_32_of_unweighted hε hε8 upperHeight
  intro A hA
  let a : ℝ := ε / 4
  let δ : ℝ := (11 / 20 + ε) * ε
  have hδa : 0 < δ - a := by
    dsimp [δ, a]
    nlinarith [sq_nonneg ε]
  obtain ⟨K, X, hK, hX⟩ := hlocal A hA
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hδa).eventually_ge_atTop 2)
  refine ⟨2 * K, max 1 (max X Z), ?_⟩
  intro x hx P u v hP _hPcap hPu huv hv t ht₀ ht₁
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxXZ : max X Z ≤ x := (le_max_right _ _).trans hx
  have htwo := hZ x ((le_max_right _ _).trans hxXZ)
  have hPa : x ^ a ≤ P := by
    refine le_trans ?_ hP
    rw [← Real.rpow_mul hx0.le, le_div_iff₀ two_pos]
    calc
      _ ≤ x ^ a * x ^ (δ - a) := mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, add_sub_cancel]
  have hP0 : 0 < P := (Real.rpow_pos_of_pos hx0 a).trans_le hPa
  have hu0 : 0 ≤ u := (hP0.trans_le hPu).le
  have hv0 : 0 ≤ v := hu0.trans huv
  have hset : (Finset.range (⌊v⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v) =
      (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, hp, hnu, hnv⟩
      exact ⟨⟨(Nat.floor_lt hu0).2 hnu, Nat.le_floor hnv⟩, hp⟩
    · rintro ⟨⟨hnu, hnv⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hnv, hp, (Nat.floor_lt hu0).1 hnu,
        (Nat.cast_le.mpr hnv).trans (Nat.floor_le hv0)⟩
  have hbound := hX x ((le_max_left _ _).trans hxXZ) u v (hPa.trans hPu) huv
    (hv.trans (mul_le_mul_of_nonneg_left hPu zero_le_two)) t ht₀ ht₁
  have hroot : u ^ (1 / 2 : ℝ) ≤ 2 * P ^ (1 / 2 : ℝ) := calc
    _ ≤ (2 * P) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0 (huv.trans hv) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hP0.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).mpr (by norm_num)
  rw [hset]
  refine hbound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hK)
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)).trans_eq ?_)
  ring

/-- P0069 page 20 and page 11 display 3.2. The exact principal character prime
block bound holds from the paper's lower height cutoff to any fixed stretched
exponential multiple in the exponent. -/
theorem s208_prime_block_32_low_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {B : ℝ} (hB : 1 ≤ B) :
    ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (B * Real.log x ^ (1 / 3 : ℝ)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine s208_prime_block_32_of_local_bound hε hε8 (fun x => Real.exp (B * Real.log x ^ (1 / 3 : ℝ)))
    (fun A _ => s208_prime_twist_low_height (by positivity : 0 < ε / 4) hB A)

end LeanLab.BHP1997.DecompC165d
