/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, pages 43 to 44.
The convolution prime sum and the reciprocal-logarithm model are estimated separately.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.P06LinearMinorLeaves_t352

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- The prime convolution part of display 10.2. -/
noncomputable def linArcPrime (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * ∑ n ∈ linArcPrimeIndices K b X ℓ d, u n

/-- The reciprocal-logarithm part of display 10.2. -/
noncomputable def linArcModel (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * (linArcModelCoeff K b d *
    ∑ n ∈ win X, u n / linArcDenominator K ℓ n)

/-- Separate the prime and model contributions in the linear discrepancy of Hypothesis 6.4. -/
theorem discLin_eq_prime_sub_model (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) :
    discLin K b X u g d = linArcPrime K b X u g d - linArcModel K b X u g d := by
  unfold discLin linArcPrime linArcModel linArcScales linArcPrimeIndices linArcModelCoeff
    linArcDenominator brLin
  simp_rw [mul_sub, sum_sub_distrib]

private theorem eventually_log_pow_le_rpow_t352 (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℝ in Filter.atTop, (Real.log N) ^ k ≤ N ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN1) _), one_mul,
    Real.rpow_natCast] at hN
  exact hN

private theorem amenable_refined_residue_t352 {W b : ℤ} {D r : ℕ}
    (hA : Amenable W b) (hb₀ : 0 ≤ b) (hbW : b < W) (hr : r ∈ QRes D W b) :
    0 ≤ W * r + b ∧ W * r + b < W * D ∧ Amenable (W * D) (W * r + b) := by
  obtain ⟨hrD, hcopD, hlocalD⟩ := mem_filter.mp hr
  have hrD' : r < D := mem_range.mp hrD
  have hrD'' : (r : ℤ) + 1 ≤ D := by exact_mod_cast Nat.succ_le_of_lt hrD'
  have hW : 0 < W := by have := hA.1; omega
  have hD : (0 : ℤ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hrD')
  have hnonneg : (0 : ℤ) ≤ W * r := mul_nonneg hW.le (Int.natCast_nonneg r)
  have hlt := mul_le_mul_of_nonneg_left hrD'' hW.le
  have hshift : Amenable W (W * r + b) := by
    simpa only [add_comm] using amenable_add_mul hA (r : ℤ)
  obtain ⟨_, h6, hcopW, hlocalW, j, t, a, he, h3, hdiv⟩ := hshift
  refine ⟨by linarith, by linarith, ?_, dvd_mul_of_dvd_left h6 _,
    hcopW.mul_right hcopD, ?_, j, t, a, he, h3, dvd_mul_of_dvd_left hdiv _⟩
  · have : 0 < W * (D : ℤ) := mul_pos hW hD
    omega
  · intro p hp hp4 hp3 hpWD
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hpWD with hpW | hpD
    · exact hlocalW p hp hp4 hp3 hpW
    · exact hlocalD p hp hp4 hp3 (Int.natCast_dvd_natCast.mp hpD)

private theorem reduced_denominator_lower_t352 {q Q W : ℕ} (hq : 0 < q) (hW : 0 < W) :
    ((q : ℝ) / (q.gcd (Q ^ 2) : ℕ)) / (W : ℝ) ^ 2 ≤
      (q : ℝ) / (q.gcd ((Q * W) ^ 2) : ℕ) := by
  have hGcd {n : ℕ} : 0 < q.gcd n := Nat.gcd_pos_of_pos_left _ hq
  have hBound : q.gcd ((Q * W) ^ 2) ≤ q.gcd (Q ^ 2) * W ^ 2 := by
    rw [mul_pow]
    calc
      _ ≤ q.gcd (Q ^ 2) * q.gcd (W ^ 2) :=
        Nat.le_of_dvd (Nat.mul_pos hGcd hGcd) (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.gcd_le_right q (pow_pos hW _))
  rw [div_div]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by exact_mod_cast hGcd)
  exact_mod_cast hBound

/-- LEAF. CONDITIONAL on `leaf_P06_minor_phase_approx_t352`,
`leaf_P06_linArcPrime_perturb_le_t352`, and `leaf_P06_linear_minor_prime_typeII_t352`.
Published estimate from Section 10.5, pages 43 to 44.
Use the convolution representation and the linear support factorization, then the Type II estimate. -/
theorem leaf_P06_linear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  obtain ⟨ε₁, hε₁, hTypeII⟩ := leaf_P06_linear_minor_prime_typeII_t352
  obtain ⟨Cpert, hCpert, hPert⟩ := leaf_P06_linArcPrime_perturb_le_t352
  refine ⟨min ε₁ (1 / 100), lt_min hε₁ (by norm_num), ?_⟩
  intro ε hε hεmax Cc
  have hεle1 : ε ≤ ε₁ := hεmax.trans (min_le_left _ _)
  have hεsmall : ε ≤ 1 / 100 := hεmax.trans (min_le_right _ _)
  obtain ⟨A_II, C_II, hC_II, X_II, hII⟩ := hTypeII ε hε hεle1 200
  refine ⟨A_II + 2, ?_⟩
  intro A hA J w hJ hw
  let B : ℕ := A * (3 * Cc) ^ Cc
  let W : ℤ := WW J w
  have hW : 0 < W := WW_pos' J w
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hCcPos : 1 ≤ (3 * Cc) ^ Cc := by
    cases Cc with
    | zero => simp
    | succ m => exact one_le_pow₀ (by omega)
  have hAB : A ≤ B := by
    dsimp [B]
    exact Nat.le_mul_of_pos_right A (by omega)
  have hB2 : 2 ≤ B := by omega
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_le_rpow_t352 (B + 1) (by positivity : (0 : ℝ) < ε / 100))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_le_rpow_t352 (204 * B + 206) (by norm_num : (0 : ℝ) < 1 / 4))
  let L₁ : ℕ := max (max X_II 12) (max ⌈Real.exp (max (max 1 ((W : ℝ) ^ 2)) (6 * (3 : ℝ) ^ B))⌉₊
    (max ⌈R₁⌉₊ (max ⌈R₂⌉₊ ⌈(4 * Real.pi * Cpert) ^ 4⌉₊)))
  obtain ⟨N₀, hScale⟩ := phase_scale_bounds B L₁ W hW
  refine ⟨C_II + 1, N₀, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  obtain ⟨hXL₁, hX12, h3QN, hlogNle, hKlog, hElog⟩ := hScale N Q X hN hQ hQlog hXlo hXhi
  let K : ℤ := (Q : ℤ) * W
  let c : ℤ := W * c₀ + b
  let ρ : ℝ := 1 / 2 - 10 * ε
  let u : ℕ → ℂ := fun m => eC (-((Q : ℝ) * α) * m)
  have hX_II : X_II ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hXL₁
  have hX2 : 2 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXleN : X ≤ N := by
    have h1 : 3 * Q * X ≤ 2 * N := by omega
    have h2 : 3 * X ≤ 3 * Q * X := by
      simpa [mul_assoc] using Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left X (by omega : 0 < Q))
    omega
  have hXexp : Real.exp (max (max 1 ((W : ℝ) ^ 2)) (6 * (3 : ℝ) ^ B)) ≤ (X : ℝ) := by
    have hceil : ⌈Real.exp (max (max 1 ((W : ℝ) ^ 2)) (6 * (3 : ℝ) ^ B))⌉₊ ≤ X :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hXL₁
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hLogBig : max (max 1 ((W : ℝ) ^ 2)) (6 * (3 : ℝ) ^ B) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp (max (max 1 ((W : ℝ) ^ 2)) (6 * (3 : ℝ) ^ B))]
    exact Real.log_le_log (Real.exp_pos _) hXexp
  have hLog1 : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hLogBig)
  have hLog0 : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog1
  have hW2Log : (W : ℝ) ^ 2 ≤ Real.log (X : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hLogBig)
  have h63Log : 6 * (3 : ℝ) ^ B ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hLogBig
  have hLogXleN : Real.log (X : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast hXleN)
  have hLogN0 : 0 < Real.log (N : ℝ) := hLog0.trans_le hLogXleN
  have hK1 : 1 ≤ K := by
    dsimp [K]
    nlinarith
  have hKr : (K : ℝ) = (Q : ℝ) * (W : ℝ) := by dsimp [K]; push_cast; ring
  have hKlog' : (K : ℝ) ≤ Real.log (X : ℝ) ^ (B + 1) := by rwa [hKr]
  have hKpow : (K : ℝ) ≤ (X : ℝ) ^ (ε / 100) := by
    have hXR₁ : R₁ ≤ (X : ℝ) := by
      have hceil : ⌈R₁⌉₊ ≤ X :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hXL₁
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    exact hKlog'.trans (hR₁ (X : ℝ) hXR₁)
  obtain ⟨hc0, hcK, hAc⟩ := amenable_refined_residue_t352 hAmen hb hbW hc₀
  have hcLtK : c < K := by
    change W * (c₀ : ℤ) + b < (Q : ℤ) * W
    rw [mul_comm (Q : ℤ) W]
    exact hcK
  have hAmenK : Amenable K c := by
    change Amenable ((Q : ℤ) * W) (W * (c₀ : ℤ) + b)
    rw [mul_comm (Q : ℤ) W]
    exact hAc
  obtain ⟨a, q, θ, haq, hq1, hqle, hqmin, hθapprox, hPhaseDiff⟩ :=
    leaf_P06_minor_phase_approx_t352 hW hQ hX2 h3QN hXhi hα
  let v : ℕ → ℂ := fun m => eC (θ * m)
  let δ : ℝ := 4 * Real.pi * ((W : ℝ) * Real.log N ^ (100 * B)) ^ 2 * ((Q : ℝ) * W) ^ 2 / X
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hqRed : Real.log (X : ℝ) ^ A_II ≤ (q : ℝ) / (Nat.gcd q (K.natAbs ^ 2) : ℝ) := by
    have hKabs : K.natAbs = Q * W.natAbs := by
      dsimp [K]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hWabsPos : 0 < W.natAbs := Int.natAbs_pos.mpr hW.ne'
    have hWabsCast : ((W.natAbs : ℕ) : ℝ) = (W : ℝ) := by
      exact_mod_cast Int.natAbs_of_nonneg hW.le
    have hLow := reduced_denominator_lower_t352 (q := q) (Q := Q) (W := W.natAbs)
      (by omega) hWabsPos
    rw [hWabsCast] at hLow
    have hStep1 : Real.log (X : ℝ) ^ A / (W : ℝ) ^ 2 ≤
        ((q : ℝ) / (q.gcd (Q ^ 2) : ℕ)) / (W : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_pow_left₀ hLog0.le hLogXleN A).trans hqmin
    have hStep2 : Real.log (X : ℝ) ^ A_II ≤ Real.log (X : ℝ) ^ A / (W : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hWr)]
      calc
        Real.log (X : ℝ) ^ A_II * (W : ℝ) ^ 2
            ≤ Real.log (X : ℝ) ^ A_II * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hW2Log (pow_nonneg hLog0.le _)
        _ = Real.log (X : ℝ) ^ (A_II + 1) := by rw [pow_succ]
        _ ≤ Real.log (X : ℝ) ^ A := pow_le_pow_right₀ hLog1 (by omega)
    rw [hKabs]
    exact hStep2.trans (hStep1.trans hLow)
  have hK4q : (K : ℝ) ^ 4 * (q : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) ^ A_II := by
    have hNle6QX : (N : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) := by
      have hXloR : (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hXlo
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      nlinarith
    have hQ3 : (Q : ℝ) ≤ (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B := by
      calc
        (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQlog
        _ ≤ (3 * Real.log (X : ℝ)) ^ B := pow_le_pow_left₀ hLogN0.le hlogNle B
        _ = (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B := by rw [mul_pow]
    have hqBound : (q : ℝ) ≤ 6 * (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B * (X : ℝ) /
        Real.log (X : ℝ) ^ (100 * B) := by
      calc
        (q : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (100 * B) := hqle
        _ ≤ (6 * (Q : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ (100 * B) :=
          div_le_div₀ (by positivity) hNle6QX (pow_pos hLog0 _)
            (pow_le_pow_left₀ hLog0.le hLogXleN _)
        _ ≤ (6 * ((3 : ℝ) ^ B * Real.log (X : ℝ) ^ B) * (X : ℝ)) /
            Real.log (X : ℝ) ^ (100 * B) := by gcongr
        _ = _ := by ring
    have hK4 : (K : ℝ) ^ 4 ≤ Real.log (X : ℝ) ^ (4 * B + 4) := by
      calc
        (K : ℝ) ^ 4 ≤ (Real.log (X : ℝ) ^ (B + 1)) ^ 4 :=
          pow_le_pow_left₀ (by exact_mod_cast (show (0 : ℤ) ≤ K by omega)) hKlog' 4
        _ = Real.log (X : ℝ) ^ (4 * B + 4) := by rw [← pow_mul]; congr 1; ring
    have hExpLe : A_II + 5 * B + 5 ≤ 100 * B := by omega
    rw [le_div_iff₀ (pow_pos hLog0 _)]
    calc
      (K : ℝ) ^ 4 * (q : ℝ) * Real.log (X : ℝ) ^ A_II
          ≤ Real.log (X : ℝ) ^ (4 * B + 4) *
            (6 * (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B)) *
            Real.log (X : ℝ) ^ A_II := by gcongr
      _ = (6 * (3 : ℝ) ^ B) * Real.log (X : ℝ) ^ (A_II + 5 * B + 4) * (X : ℝ) /
            Real.log (X : ℝ) ^ (100 * B) := by
          have hpow : Real.log (X : ℝ) ^ (4 * B + 4) * Real.log (X : ℝ) ^ B *
              Real.log (X : ℝ) ^ A_II = Real.log (X : ℝ) ^ (A_II + 5 * B + 4) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          calc
            _ = 6 * (3 : ℝ) ^ B * (Real.log (X : ℝ) ^ (4 * B + 4) * Real.log (X : ℝ) ^ B *
                  Real.log (X : ℝ) ^ A_II) * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B) := by ring
            _ = _ := by rw [hpow]
      _ ≤ Real.log (X : ℝ) * Real.log (X : ℝ) ^ (A_II + 5 * B + 4) * (X : ℝ) /
            Real.log (X : ℝ) ^ (100 * B) := by gcongr
      _ = Real.log (X : ℝ) ^ (A_II + 5 * B + 5) * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B) := by
          rw [show Real.log (X : ℝ) * Real.log (X : ℝ) ^ (A_II + 5 * B + 4) =
            Real.log (X : ℝ) ^ (A_II + 5 * B + 5) by rw [← pow_succ']; congr 1]
      _ ≤ Real.log (X : ℝ) ^ (100 * B) * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B) := by
          gcongr
          exact pow_le_pow_right₀ hLog1 hExpLe
      _ = (X : ℝ) := by field_simp [(pow_pos hLog0 _).ne']
  have hθapprox' : |θ - (K : ℝ) * a / q| ≤ 1 / ((K : ℝ) * q) ^ 2 := by
    simpa only [hKr] using hθapprox
  have hMain := hII X hX_II K c hK1 hKpow hc0 hcLtK hAmenK a q θ haq hq1 hqRed hK4q hθapprox' g hg
  have hPertBound := hPert X hX2 K c hK1 hc0 hcLtK ρ (3 + ε) (by dsimp [ρ]; linarith)
    (by dsimp [ρ]; linarith) (by linarith) (by linarith) g hg u v δ hδ0 hPhaseDiff
  have hPertSmall : Cpert * δ * ((K : ℝ) * (X : ℝ)) ^ ((3 : ℝ) / 2) ≤
      1 * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by
    have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ K by omega)
    have hK32 : (K : ℝ) ^ ((3 : ℝ) / 2) ≤ (K : ℝ) ^ 2 := by
      have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      calc
        (K : ℝ) ^ ((3 : ℝ) / 2) ≤ (K : ℝ) ^ ((2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hKge1 (by norm_num)
        _ = (K : ℝ) ^ 2 := Real.rpow_two _
    have hX32 : (X : ℝ) ^ ((3 : ℝ) / 2) / (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one (X : ℝ), ← Real.rpow_sub hXpos]
      norm_num
    have hKX : ((K : ℝ) * (X : ℝ)) ^ ((3 : ℝ) / 2) =
        (K : ℝ) ^ ((3 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.mul_rpow hKnonneg hXpos.le
    have hδle : δ ≤ 4 * Real.pi * Real.log (X : ℝ) ^ (202 * B + 4) / (X : ℝ) := by
      dsimp [δ]
      rw [← hKr]
      have h1 : ((W : ℝ) * Real.log N ^ (100 * B)) ^ 2 ≤
          (Real.log (X : ℝ) ^ (100 * B + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hElog 2
      have h2 : (K : ℝ) ^ 2 ≤ (Real.log (X : ℝ) ^ (B + 1)) ^ 2 :=
        pow_le_pow_left₀ hKnonneg hKlog' 2
      calc
        _ ≤ 4 * Real.pi * (Real.log (X : ℝ) ^ (100 * B + 1)) ^ 2 *
            (Real.log (X : ℝ) ^ (B + 1)) ^ 2 / (X : ℝ) := by gcongr
        _ = 4 * Real.pi * Real.log (X : ℝ) ^ (202 * B + 4) / (X : ℝ) := by
            rw [← pow_mul, ← pow_mul, mul_assoc (4 * Real.pi), ← pow_add]
            congr 3; ring
    have hXR₂ : R₂ ≤ (X : ℝ) := by
      have hceil : ⌈R₂⌉₊ ≤ X :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hXL₁
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hLogR₂ : Real.log (X : ℝ) ^ (204 * B + 206) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hR₂ (X : ℝ) hXR₂
    have hC4 : 4 * Real.pi * Cpert ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hceil : ⌈(4 * Real.pi * Cpert) ^ 4⌉₊ ≤ X :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hXL₁
      have h4 : (4 * Real.pi * Cpert) ^ 4 ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h4' : ((4 * Real.pi * Cpert) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        simpa [Real.rpow_natCast] using h4
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at h4'
    have hProdQuarter : 4 * Real.pi * Cpert * Real.log (X : ℝ) ^ (204 * B + 206) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc
        4 * Real.pi * Cpert * Real.log (X : ℝ) ^ (204 * B + 206)
            ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul hC4 hLogR₂ (pow_nonneg hLog0.le _) (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ (pow_pos hLog0 _), one_mul]
    calc
      Cpert * δ * ((K : ℝ) * (X : ℝ)) ^ ((3 : ℝ) / 2) * Real.log (X : ℝ) ^ 200
          ≤ Cpert * (4 * Real.pi * Real.log (X : ℝ) ^ (202 * B + 4) / (X : ℝ)) *
              ((K : ℝ) ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 2)) * Real.log (X : ℝ) ^ 200 := by
            rw [hKX]
            gcongr
      _ ≤ Cpert * (4 * Real.pi * Real.log (X : ℝ) ^ (202 * B + 4) / (X : ℝ)) *
            ((Real.log (X : ℝ) ^ (B + 1)) ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.log (X : ℝ) ^ 200 := by gcongr
      _ = (4 * Real.pi * Cpert * Real.log (X : ℝ) ^ (204 * B + 206)) *
            ((X : ℝ) ^ ((3 : ℝ) / 2) / (X : ℝ)) := by
            rw [← pow_mul]
            have hpow : Real.log (X : ℝ) ^ (202 * B + 4) *
                Real.log (X : ℝ) ^ ((B + 1) * 2) * Real.log (X : ℝ) ^ 200 =
                Real.log (X : ℝ) ^ (204 * B + 206) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
            calc
              _ = 4 * Real.pi * Cpert * (Real.log (X : ℝ) ^ (202 * B + 4) *
                    Real.log (X : ℝ) ^ ((B + 1) * 2) * Real.log (X : ℝ) ^ 200) *
                    ((X : ℝ) ^ ((3 : ℝ) / 2) / (X : ℝ)) := by ring
              _ = _ := by rw [hpow]
      _ = (4 * Real.pi * Cpert * Real.log (X : ℝ) ^ (204 * B + 206)) *
            (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hX32]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hProdQuarter (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  let S := linArcModuli K X ρ
  change ∑ d ∈ S, ‖linArcPrime K c X u g d‖ ≤ _
  calc
    ∑ d ∈ S, ‖linArcPrime K c X u g d‖
        ≤ ∑ d ∈ S, (‖linArcPrime K c X u g d - linArcPrime K c X v g d‖ +
            ‖linArcPrime K c X v g d‖) := by
          refine sum_le_sum fun d _ => ?_
          simpa [sub_add_cancel] using norm_add_le
            (linArcPrime K c X u g d - linArcPrime K c X v g d) (linArcPrime K c X v g d)
    _ = (∑ d ∈ S, ‖linArcPrime K c X u g d - linArcPrime K c X v g d‖) +
        (∑ d ∈ S, ‖linArcPrime K c X v g d‖) := sum_add_distrib
    _ ≤ 1 * (X : ℝ) / Real.log (X : ℝ) ^ 200 + C_II * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by
          apply add_le_add
          · exact hPertBound.trans hPertSmall
          · exact hMain
    _ = (C_II + 1) * (X : ℝ) / Real.log (X : ℝ) ^ 200 := by ring

/-- LEAF. MEDIUM. CONDITIONAL on `leaf_P06_minor_dist_lower_t352`,
`leaf_P06_linArcDenominator_sum_le_t352`, `leaf_P06_convType_weighted_sum_le_t352`,
and `leaf_P06_linArcModelCoeff_sum_le_t352`.
Model part of Section 10.5, page 43, before the prime convolution.
Use `antitone_weighted_additive_sum_le` from MajorArcSummation for the reciprocal logarithm.
The coefficient estimate `convType_support_and_bound` is in P06LinearMajor.
Sum the coefficient bound with weight one over the convolution index. -/
theorem leaf_P06_linear_minor_model :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcModel ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  obtain ⟨Ccoeff, hCcoeff, hCoeffSum⟩ := leaf_P06_linArcModelCoeff_sum_le_t352
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hεmax Cc
  refine ⟨10, ?_⟩
  intro A hA J w hJ hw
  let B : ℕ := A * (3 * Cc) ^ Cc
  let W : ℤ := WW J w
  have hW : 0 < W := WW_pos' J w
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hCcPos : 1 ≤ (3 * Cc) ^ Cc := by
    cases Cc with
    | zero => simp
    | succ m => exact one_le_pow₀ (by omega)
  have hB10 : 10 ≤ B := by
    have hAB : A ≤ B := Nat.le_mul_of_pos_right A (by omega)
    omega
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_le_rpow_t352 (101 * B) (by norm_num : (0 : ℝ) < 1 / 2))
  let L₁ : ℕ := max 1024 ⌈Real.exp 1⌉₊
  obtain ⟨N₁, hScale⟩ := phase_scale_bounds B L₁ W hW
  let N₀ : ℕ := max (max N₁ 2) (max ⌈Real.exp ((W : ℝ) + 1)⌉₊ (max ⌈R₁⌉₊ ⌈(2 * (W : ℝ)) ^ 2⌉₊))
  refine ⟨Ccoeff * 6 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ B / Real.log 2, N₀, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have hNN₁ : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2 : 2 ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  obtain ⟨hXL₁, _, h3QN, hlogNle, hKlog, _⟩ := hScale N Q X hNN₁ hQ hQlog hXlo hXhi
  let K : ℤ := (Q : ℤ) * W
  let c : ℤ := W * c₀ + b
  let ρ : ℝ := 1 / 2 - 10 * ε
  let ξ : ℝ := -((Q : ℝ) * α)
  have hX1024 : 1024 ≤ X := (le_max_left _ _).trans hXL₁
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXleN : X ≤ N := by
    have h1 : 3 * Q * X ≤ 2 * N := by omega
    have h2 : 3 * X ≤ 3 * Q * X := by
      simpa [mul_assoc] using Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left X (by omega : 0 < Q))
    omega
  have hLog1 : 1 ≤ Real.log (X : ℝ) := by
    have hceil : ⌈Real.exp 1⌉₊ ≤ X := (le_max_right _ _).trans hXL₁
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hceil))
  have hLog0 : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog1
  have hLogXleN : Real.log (X : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast hXleN)
  have hLogN1 : 1 ≤ Real.log (N : ℝ) := hLog1.trans hLogXleN
  have hLogN0 : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLogN1
  have hWA : (W : ℝ) < Real.log (N : ℝ) ^ A := by
    have hceil : ⌈Real.exp ((W : ℝ) + 1)⌉₊ ≤ N :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN
    have hlt : (W : ℝ) + 1 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((W : ℝ) + 1)]
      exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hceil))
    have hpow : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ A := by
      simpa [pow_one] using pow_le_pow_right₀ hLogN1 (show 1 ≤ A by omega)
    linarith
  have hNbig : 2 * (W : ℝ) * Real.log (N : ℝ) ^ (101 * B) ≤ (N : ℝ) := by
    have hNR₁ : R₁ ≤ (N : ℝ) := by
      have hceil : ⌈R₁⌉₊ ≤ N :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hN2W : 2 * (W : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hceil : ⌈(2 * (W : ℝ)) ^ 2⌉₊ ≤ N :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hN
      have hsq : (2 * (W : ℝ)) ^ 2 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hsq' := Real.rpow_le_rpow (by positivity)
        (show ((2 * (W : ℝ)) ^ (2 : ℝ)) ≤ (N : ℝ) by simpa [Real.rpow_two] using hsq)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at hsq'
    calc
      2 * (W : ℝ) * Real.log (N : ℝ) ^ (101 * B)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hN2W (hR₁ (N : ℝ) hNR₁) (pow_nonneg hLogN0.le _) (by positivity)
      _ = (N : ℝ) := by
            rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]; norm_num
  obtain ⟨hξpos, hDistLe⟩ :=
    leaf_P06_minor_dist_lower_t352 hW hN2 hQ hQlog hWA hNbig hα
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith
  have hKr : (K : ℝ) = (Q : ℝ) * (W : ℝ) := by dsimp [K]; push_cast; ring
  have hKlog' : (K : ℝ) ≤ Real.log (X : ℝ) ^ (B + 1) := by rwa [hKr]
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2leX10 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1024 : (2 : ℝ) ^ (10 : ℝ) ≤ (X : ℝ) := by
      have : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1024
      norm_num
      exact this
    have h := Real.rpow_le_rpow (by positivity) h1024 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at h
  have hInner (d : ℕ) :
      ‖linArcModel K c X (fun m => eC (ξ * m)) g d‖ ≤
        ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
          (1 + Real.log (X : ℝ)) ^ 34 := by
    unfold linArcModel
    calc
      ‖∑ ℓ ∈ linArcScales K c X d, g ℓ * (linArcModelCoeff K c d *
          ∑ n ∈ win X, eC (ξ * n) / linArcDenominator K ℓ n)‖
          ≤ ∑ ℓ ∈ linArcScales K c X d, ‖g ℓ * (linArcModelCoeff K c d *
              ∑ n ∈ win X, eC (ξ * n) / linArcDenominator K ℓ n)‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ linArcScales K c X d,
            ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
              (‖g ℓ‖ / (ℓ : ℝ)) := by
            refine sum_le_sum fun ℓ hℓ => ?_
            have hℓIcc : ℓ ∈ Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ := (mem_filter.mp hℓ).1
            obtain ⟨hℓ1, hℓhi⟩ := mem_Icc.mp hℓIcc
            have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
            have hℓr : (ℓ : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
              (Nat.le_floor_iff (by positivity)).mp hℓhi
            have h2ℓleX : 2 * (ℓ : ℝ) ≤ (X : ℝ) := by
              calc
                2 * (ℓ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((9 : ℝ) / 10) :=
                  mul_le_mul h2leX10 hℓr hℓpos.le (by positivity)
                _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
            have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            have hRatioR : 2 * (ℓ : ℝ) ≤ (K : ℝ) * (X : ℝ) :=
              h2ℓleX.trans (by nlinarith)
            have hRatio : 2 * (ℓ : ℤ) ≤ K * (X : ℤ) := by exact_mod_cast hRatioR
            have hLogRatio : Real.log 2 ≤ Real.log ((K : ℝ) * (X : ℝ) / (ℓ : ℝ)) := by
              apply Real.log_le_log (by norm_num)
              rw [le_div_iff₀ hℓpos]
              exact hRatioR
            have hDen := leaf_P06_linArcDenominator_sum_le_t352 hK1 hX1 hℓ1 hRatio hξpos
            have hDen2 : ‖∑ n ∈ win X, eC (ξ * n) / linArcDenominator K ℓ n‖ ≤
                1 / ((ℓ : ℝ) * Real.log 2 * (2 * distInt ξ)) := by
              refine hDen.trans ?_
              apply one_div_le_one_div_of_le (by positivity)
              gcongr
            rw [norm_mul, norm_mul]
            calc
              ‖g ℓ‖ * (‖linArcModelCoeff K c d‖ *
                  ‖∑ n ∈ win X, eC (ξ * n) / linArcDenominator K ℓ n‖)
                  ≤ ‖g ℓ‖ * (‖linArcModelCoeff K c d‖ *
                      (1 / ((ℓ : ℝ) * Real.log 2 * (2 * distInt ξ)))) := by gcongr
              _ = ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
                    (‖g ℓ‖ / (ℓ : ℝ)) := by field_simp [hℓpos.ne', hLog2Pos.ne', hξpos.ne']
      _ = ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
            ∑ ℓ ∈ linArcScales K c X d, ‖g ℓ‖ / (ℓ : ℝ) := by rw [← mul_sum]
      _ ≤ ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
            ∑ ℓ ∈ Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊, ‖g ℓ‖ / (ℓ : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
            (1 + Real.log (X : ℝ)) ^ 34 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact leaf_P06_convType_weighted_sum_le_t352 hX2 (by linarith) hg
  have hMod := hCoeffSum K c hK1 X hX1 ρ (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith)
  have hNle6QX : (N : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) := by
    have hXloR : (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hXlo
    have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    nlinarith
  have hQ3 : (Q : ℝ) ≤ (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B := by
    calc
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQlog
      _ ≤ (3 * Real.log (X : ℝ)) ^ B := pow_le_pow_left₀ hLogN0.le hlogNle B
      _ = (3 : ℝ) ^ B * Real.log (X : ℝ) ^ B := by rw [mul_pow]
  have h1Log : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  have hExpLe : (2 * B + 36) + 200 ≤ 100 * B := by omega
  let S := linArcModuli K X ρ
  change ∑ d ∈ S, ‖linArcModel K c X (fun m => eC (ξ * m)) g d‖ ≤ _
  calc
    ∑ d ∈ S, ‖linArcModel K c X (fun m => eC (ξ * m)) g d‖
        ≤ ∑ d ∈ S, ‖linArcModelCoeff K c d‖ * (1 / (Real.log 2 * (2 * distInt ξ))) *
            (1 + Real.log (X : ℝ)) ^ 34 := sum_le_sum fun d _ => hInner d
    _ = (∑ d ∈ S, ‖linArcModelCoeff K c d‖) * (1 / Real.log 2) *
          (1 / (2 * distInt ξ)) * (1 + Real.log (X : ℝ)) ^ 34 := by
          rw [sum_mul, sum_mul, sum_mul]
          refine sum_congr rfl fun d _ => ?_
          field_simp [hLog2Pos.ne', hξpos.ne']
    _ ≤ (Ccoeff * (K : ℝ) * (1 + Real.log (X : ℝ))) * (1 / Real.log 2) *
          ((N : ℝ) / Real.log (N : ℝ) ^ (100 * B)) * (1 + Real.log (X : ℝ)) ^ 34 := by
          gcongr
    _ ≤ (Ccoeff * Real.log (X : ℝ) ^ (B + 1) * (1 + Real.log (X : ℝ))) * (1 / Real.log 2) *
          ((6 * ((3 : ℝ) ^ B * Real.log (X : ℝ) ^ B) * (X : ℝ)) / Real.log (X : ℝ) ^ (100 * B)) *
          (1 + Real.log (X : ℝ)) ^ 34 := by
          have hNdiv : (N : ℝ) / Real.log (N : ℝ) ^ (100 * B) ≤
              (6 * ((3 : ℝ) ^ B * Real.log (X : ℝ) ^ B) * (X : ℝ)) /
                Real.log (X : ℝ) ^ (100 * B) := by
            calc
              (N : ℝ) / Real.log (N : ℝ) ^ (100 * B)
                  ≤ (6 * (Q : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ (100 * B) :=
                    div_le_div₀ (by positivity) hNle6QX (pow_pos hLog0 _)
                      (pow_le_pow_left₀ hLog0.le hLogXleN _)
              _ ≤ _ := by gcongr
          gcongr
    _ = (Ccoeff * 6 * (3 : ℝ) ^ B / Real.log 2) * (1 + Real.log (X : ℝ)) ^ 35 *
          Real.log (X : ℝ) ^ (2 * B + 1) * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B) := by
          have hpow1 : (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 34 =
              (1 + Real.log (X : ℝ)) ^ 35 := by rw [← pow_succ']
          have hpow2 : Real.log (X : ℝ) ^ (B + 1) * Real.log (X : ℝ) ^ B =
              Real.log (X : ℝ) ^ (2 * B + 1) := by rw [← pow_add]; congr 1; ring
          calc
            _ = (Ccoeff * 6 * (3 : ℝ) ^ B / Real.log 2) *
                  ((1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 34) *
                  (Real.log (X : ℝ) ^ (B + 1) * Real.log (X : ℝ) ^ B) * (X : ℝ) /
                  Real.log (X : ℝ) ^ (100 * B) := by ring
            _ = _ := by rw [hpow1, hpow2]
    _ ≤ (Ccoeff * 6 * (3 : ℝ) ^ B / Real.log 2) * (2 * Real.log (X : ℝ)) ^ 35 *
          Real.log (X : ℝ) ^ (2 * B + 1) * (X : ℝ) / Real.log (X : ℝ) ^ (100 * B) := by
          gcongr
    _ = (Ccoeff * 6 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ B / Real.log 2) *
          (Real.log (X : ℝ) ^ (2 * B + 36) / Real.log (X : ℝ) ^ (100 * B)) * (X : ℝ) := by
          rw [mul_pow]
          have hpow : Real.log (X : ℝ) ^ 35 * Real.log (X : ℝ) ^ (2 * B + 1) =
              Real.log (X : ℝ) ^ (2 * B + 36) := by rw [← pow_add]; congr 1; ring
          calc
            _ = (Ccoeff * 6 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ B / Real.log 2) *
                  ((Real.log (X : ℝ) ^ 35 * Real.log (X : ℝ) ^ (2 * B + 1)) /
                    Real.log (X : ℝ) ^ (100 * B)) * (X : ℝ) := by ring
            _ = _ := by rw [hpow]
    _ ≤ (Ccoeff * 6 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ B / Real.log 2) *
          (1 / Real.log (X : ℝ) ^ 200) * (X : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hXpos.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (pow_pos hLog0 _) (pow_pos hLog0 _), one_mul, ← pow_add]
          exact pow_le_pow_right₀ hLog1 hExpLe
    _ = (Ccoeff * 6 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ B / Real.log 2) * (X : ℝ) /
          Real.log (X : ℝ) ^ 200 := by ring

/-- CONDITIONAL on the prime convolution and model estimates of Section 10.5. -/
theorem phaseLinMinor_of_parts
    (hPrime : type_of% @leaf_P06_linear_minor_prime)
    (hModel : type_of% @leaf_P06_linear_minor_model) : PhaseLin false := by
  obtain ⟨εP, hεP, hPrime⟩ := hPrime
  obtain ⟨εM, hεM, hModel⟩ := hModel
  refine ⟨min εP εM, lt_min hεP hεM, ?_⟩
  intro ε hε hεmax Cc
  obtain ⟨AP, hPrime⟩ := hPrime ε hε (hεmax.trans (min_le_left _ _)) Cc
  obtain ⟨AM, hModel⟩ := hModel ε hε (hεmax.trans (min_le_right _ _)) Cc
  refine ⟨max AP AM, ?_⟩
  intro A hA J w hJ hw
  obtain ⟨CP, NP, hPrime⟩ := hPrime A ((le_max_left _ _).trans hA) J w hJ hw
  obtain ⟨CM, NM, hModel⟩ := hModel A ((le_max_right _ _).trans hA) J w hJ hw
  refine ⟨CP + CM, max NP NM, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have hp := hPrime N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hm := hModel N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  let K := (Q : ℤ) * WW J w
  let c := WW J w * c₀ + b
  let u := fun m : ℕ => eC (-((Q : ℝ) * α) * m)
  let S := linArcModuli K X (1 / 2 - 10 * ε)
  change ∑ d ∈ S, ‖discLin K c X u g d‖ ≤ _
  simp_rw [discLin_eq_prime_sub_model]
  calc
    _ ≤ ∑ d ∈ S, (‖linArcPrime K c X u g d‖ + ‖linArcModel K c X u g d‖) :=
      sum_le_sum fun d _ => norm_sub_le _ _
    _ ≤ CP * X / Real.log X ^ 200 + CM * X / Real.log X ^ 200 := by
      rw [sum_add_distrib]
      exact add_le_add hp hm
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016
