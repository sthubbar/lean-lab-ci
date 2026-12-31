/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 41 to 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorPrefix
import LeanLab.Teravainen2016.SemilinearFactorization
import LeanLab.Teravainen2016.TypeIISelection

open Finset Filter
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- The dyadic affine values have a power bound uniform in the polylogarithmic modulus. -/
theorem phase_affine_minor_scale (B : ℕ) {W : ℤ} (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      ∀ b : ℤ, 0 ≤ b → b < W → ∀ c ∈ QRes Q W b,
        2 ≤ X ∧ 0 ≤ W * (c : ℤ) + b ∧
          ∀ n ∈ win X,
            (((Q : ℤ) * W * (n : ℤ) + (W * (c : ℤ) + b)).toNat : ℝ) ≤
              (X : ℝ) ^ ((15 : ℝ) / 14) := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (eventually_log_pow_le_rpow (B + 2) (by norm_num : (0 : ℝ) < 1 / 14))
  let L := ⌈max Y (Real.exp 2)⌉₊
  obtain ⟨N₀, hN₀⟩ := phase_scale_bounds B L W hW
  refine ⟨N₀, fun N Q X hN hQ hQlog hNX hXN b hb hbW c hc => ?_⟩
  obtain ⟨hLX, hX12, _, _, hKlog, _⟩ := hN₀ N Q X hN hQ hQlog hNX hXN
  have hL : max Y (Real.exp 2) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hLX)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : 2 ≤ Real.log X := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL)
  let K := (Q : ℤ) * W
  let s := W * (c : ℤ) + b
  have hK : 0 < K := mul_pos (by exact_mod_cast hQ) hW
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsK : s < K := by
    have hcQ : c < Q := Finset.mem_range.mp (Finset.mem_filter.mp (by simpa only [QRes] using hc)).1
    have hc1 : (c : ℤ) + 1 ≤ Q := by exact_mod_cast hcQ
    have h := mul_le_mul_of_nonneg_left hc1 hW.le
    dsimp [s, K]
    nlinarith only [h, hbW]
  have hKbound : 2 * (K : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 14) := by
    calc
      _ ≤ 2 * Real.log X ^ (B + 1) := by
        push_cast [K]
        gcongr
      _ ≤ Real.log X ^ (B + 2) := by
        rw [show B + 2 = (B + 1) + 1 by omega, pow_succ, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := hY X ((le_max_left _ _).trans hL)
  refine ⟨by omega, hs, fun n hn => ?_⟩
  have hn' : (n : ℤ) + 1 ≤ 2 * (X : ℤ) := by
    have h := (Finset.mem_Ico.mp hn).2
    exact_mod_cast h
  have ht : 0 ≤ K * (n : ℤ) + s := by positivity
  have hnK : K * ((n : ℤ) + 1) ≤ K * (2 * (X : ℤ)) :=
    mul_le_mul_of_nonneg_left hn' hK.le
  have hprod : K * (n : ℤ) + s ≤ 2 * K * (X : ℤ) := by nlinarith only [hnK, hsK]
  change ((K * (n : ℤ) + s).toNat : ℝ) ≤ _
  calc
    _ ≤ 2 * (K : ℝ) * X := by
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg ht]
      exact_mod_cast hprod
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 14) * X :=
      mul_le_mul_of_nonneg_right hKbound (Nat.cast_nonneg X)
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX0]
      norm_num

/-- The total proper prime power error in display 10.11 fits the target logarithmic loss. -/
theorem semArc_prime_power_error :
    ∃ X₀ : ℕ, ∀ X T : ℕ, X₀ ≤ X → 2 ≤ T → (T : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 14) →
      ∀ K : ℤ, ∀ ρ σ : ℝ, ρ ≤ 3 / 7 →
        ((semArcModuli K X ρ σ).card : ℝ) *
          (2 * Real.sqrt T * Real.log T / Real.log 2) ≤
        (30 / (7 * Real.log 2)) * X / Real.log X ^ 200 := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (eventually_log_pow_le_rpow 201 (by norm_num : (0 : ℝ) < 1 / 28))
  refine ⟨max 2 ⌈Y⌉₊, fun X T hX hT hTX K ρ σ hρ => ?_⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X from (le_max_left _ _).trans hX)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : ((semArcModuli K X ρ σ).card : ℝ) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 7) := by
    calc
      _ ≤ ((⌊(X : ℝ) ^ ρ⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
      _ ≤ (X : ℝ) ^ ρ + 1 := by
        push_cast
        gcongr
        exact Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7) + (X : ℝ) ^ ((3 : ℝ) / 7) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le hX1 hρ)
          (Real.one_le_rpow hX1 (by norm_num))
      _ = _ := by ring
  have hsqrt : Real.sqrt T ≤ (X : ℝ) ^ ((15 : ℝ) / 28) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ ((X : ℝ) ^ ((15 : ℝ) / 14)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hT0.le hTX (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hX0.le]; norm_num
  have hlogT : Real.log T ≤ (15 / 14 : ℝ) * Real.log X := by
    rw [← Real.log_rpow hX0]
    exact Real.log_le_log hT0 hTX
  have hlogPow : Real.log (X : ℝ) ^ (201 : ℕ) ≤ (X : ℝ) ^ ((1 : ℝ) / 28) :=
    hY X ((Nat.le_ceil Y).trans (by exact_mod_cast
      (show ⌈Y⌉₊ ≤ X from (le_max_right _ _).trans hX)))
  have hsaving : (X : ℝ) ^ ((27 : ℝ) / 28) * Real.log X ≤ X / Real.log X ^ 200 := by
    apply (le_div_iff₀ (pow_pos hlogX _)).mpr
    rw [mul_assoc, ← pow_succ', show (200 : ℕ) + 1 = 201 by decide]
    calc
      _ ≤ (X : ℝ) ^ ((27 : ℝ) / 28) * (X : ℝ) ^ ((1 : ℝ) / 28) :=
        mul_le_mul_of_nonneg_left hlogPow (Real.rpow_nonneg hX0.le _)
      _ = _ := by rw [← Real.rpow_add hX0]; norm_num
  calc
    _ ≤ (2 * (X : ℝ) ^ ((3 : ℝ) / 7)) *
        (2 * (X : ℝ) ^ ((15 : ℝ) / 28) * ((15 / 14 : ℝ) * Real.log X) / Real.log 2) := by
      have : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
      gcongr
    _ = (30 / (7 * Real.log 2)) * ((X : ℝ) ^ ((27 : ℝ) / 28) * Real.log X) := by
      rw [show (X : ℝ) ^ ((27 : ℝ) / 28) =
          (X : ℝ) ^ ((3 : ℝ) / 7) * (X : ℝ) ^ ((15 : ℝ) / 28) by
        rw [← Real.rpow_add hX0]; norm_num]
      ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsaving (by positivity)

/-- The lower semilinear support gives the two Type II size bounds in all three cases. -/
theorem semArcModuli_typeII_sizes {K : ℤ} {X d : ℕ} {ε M : ℝ}
    (hX : 1 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hMlo : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ M)
    (hMhi : M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2))
    (hd : d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a * b ∧ Nat.Coprime a b ∧
      IsCoprime (a : ℤ) K ∧ IsCoprime (b : ℤ) K ∧
      (a : ℝ) ≤ (X : ℝ) ^ (1 - ε ^ 2) / M ∧
      (a : ℝ) * b ^ 2 ≤ M * (X : ℝ) ^ (-ε ^ 2) ∧
      ((X : ℝ) ^ ((1 : ℝ) / 10) ≤ a ∨ b = 1) := by
  let x : ℝ := X
  let ρ : ℝ := 3 / 7 - 10 * ε
  let z := x ^ (1 / (3 + ε))
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (X : ℝ)
    exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hM := (Real.rpow_pos_of_pos hx0 _).trans_le hMlo
  have hθ : (0 : ℝ) ≤ 1 / 80 - ε := by linarith
  unfold semArcModuli at hd
  obtain ⟨_, (hs : SemilinearSupport false (x ^ ρ) z d), hdK⟩ := Finset.mem_filter.mp hd
  obtain ⟨hlevel, ps, hprod, hord, hprime, hprefix⟩ := hs
  have hdsq : Squarefree d := by
    have hsf : Squarefree (∏ p ∈ ps.toFinset, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
          (hprime p (List.mem_toFinset.mp hp)).1 (hprime q (List.mem_toFinset.mp hq)).1).mpr hpq)
      · intro p hp
        exact (hprime p (List.mem_toFinset.mp hp)).1.squarefree
    have hnodup : ps.Nodup := hord.imp (fun h => Ne.symm (ne_of_lt h))
    have hprod' : (∏ p ∈ ps.toFinset, p) = ps.prod := by
      change ps.toFinset.prod id = ps.prod
      rw [List.prod_toFinset id hnodup, List.map_id]
    rwa [hprod', hprod] at hsf
  have hfactor : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a * b ∧
      (a : ℝ) ≤ x ^ (1 - ε ^ 2) / M ∧ (a : ℝ) * b ^ 2 ≤ M * x ^ (-ε ^ 2) ∧
      (x ^ ((1 : ℝ) / 10) ≤ a ∨ b = 1) := by
    by_cases hcut : x ^ (1 - ρ - ε ^ 2) ≤ M
    · obtain ⟨hDhi, _, hDlo⟩ := typeII_case_one_cutoff_bounds
        (θ := 0) (ρ := ρ) hx hM hθ hε.le (by linarith) (by simpa using hcut)
      have hDlo' : x ^ (1 / 3 - 2 * ε ^ 2) ≤ x ^ (1 - ε ^ 2) / M := by
        simpa using hDlo hMhi
      have hDhi' : x ^ (1 - ε ^ 2) / M ≤ x ^ ρ := by simpa using hDhi
      have hrelax : x ^ ρ ≤ x ^ (3 / 7 - ε) :=
        Real.rpow_le_rpow_of_exponent_le hx (by dsimp [ρ]; linarith)
      have hz : z ≤ x ^ (1 / 3 - 2 * ε ^ 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hx
        apply (div_le_iff₀ (by linarith : 0 < 3 + ε)).mpr
        have hεsq : ε ^ 2 ≤ ε / 100 := by
          nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε')]
        have hsmall : 6 * ε * (3 + ε) ≤ 1 := by nlinarith only [hε', hεsq]
        nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hsmall)]
      have hs' : SemilinearSupport false (x ^ (3 / 7 - ε)) z d :=
        ⟨hlevel.trans hrelax, ps, hprod, hord, hprime,
          fun k hk hlen => (hprefix k hk hlen).trans hrelax⟩
      obtain ⟨a, b, ha, hb, hab, hA, hB, hlarge⟩ :=
        lower_semilinear_factorization x 0 ε (x ^ (1 - ε ^ 2) / M) z hx
          (by norm_num) (by norm_num) hε (by linarith)
          (by simpa using hz) (by simpa using hDlo') (by simpa using hDhi'.trans hrelax)
          d (by simpa using hs')
      have hconv : x ^ (1 - 2 * ε ^ 2) / (x ^ (1 - ε ^ 2) / M) = M * x ^ (-ε ^ 2) := by
        rw [div_div_eq_mul_div, mul_comm _ M, mul_div_assoc, ← Real.rpow_sub hx0]
        congr 2
        ring
      have hB' : (a : ℝ) * b ^ 2 ≤ x ^ (1 - 2 * ε ^ 2) / (x ^ (1 - ε ^ 2) / M) := by
        simpa using hB
      exact ⟨a, b, ha, hb, hab, hA, hB'.trans_eq hconv, hlarge⟩
    · have hdpos : 0 < d := by
        rw [← hprod]
        exact List.prod_pos (fun p hp => (hprime p hp).1.pos)
      have hρhi : ρ ≤ (1 : ℝ) / 2 - 2 * 0 - ε ^ 2 := by
        dsimp [ρ]
        nlinarith only [hε.le, mul_nonneg hε.le (show 0 ≤ 10 - ε by linarith)]
      have hcase := typeII_case_three_conditions (θ := 0) (ρ := ρ)
        hx hθ (by dsimp [ρ]; linarith) hρhi hMlo (by simpa using (le_of_lt (lt_of_not_ge hcut)))
      have hA : x ^ ρ ≤ x ^ (1 - ε ^ 2) / M := by simpa using hcase.1
      have hB : x ^ ρ ≤ M * x ^ (-ε ^ 2) := by simpa using hcase.2.1
      exact ⟨d, 1, hdpos, by decide, by simp, hlevel.trans hA,
        by simpa using hlevel.trans hB, Or.inr rfl⟩
  obtain ⟨a, b, ha, hb, hab, hA, hB, hlarge⟩ := hfactor
  have hcop : IsCoprime ((a : ℤ) * (b : ℤ)) K := by
    rw [← Int.natCast_mul, ← hab]
    exact hdK
  exact ⟨a, b, ha, hb, hab, Nat.coprime_of_squarefree_mul (hab ▸ hdsq),
    hcop.of_mul_left_left, hcop.of_mul_left_right, hA, hB, hlarge⟩

/-- Display 10.3 before the dyadic partition. Every term on the support
has an admissible pair above it, so a nonnegative sum increases on passing to pairs. -/
theorem semArc_sum_le_factor_pairs {K : ℤ} {X : ℕ} {ε M : ℝ}
    (hX : 1 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hMlo : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ M)
    (hMhi : M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2))
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    let L := ⌊(X : ℝ) ^ (3 / 7 - 10 * ε)⌋₊
    let P := ((Icc 1 L) ×ˢ (Icc 1 L)).filter (fun p : ℕ × ℕ =>
      p.1 * p.2 ≤ L ∧ Nat.Coprime p.1 p.2 ∧ IsCoprime (p.1 : ℤ) K ∧ IsCoprime (p.2 : ℤ) K ∧
      (p.1 : ℝ) ≤ (X : ℝ) ^ (1 - ε ^ 2) / M ∧
      (p.1 : ℝ) * p.2 ^ 2 ≤ M * (X : ℝ) ^ (-ε ^ 2) ∧
      ((X : ℝ) ^ ((1 : ℝ) / 10) ≤ p.1 ∨ p.2 = 1))
    ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), f d ≤ ∑ p ∈ P, f (p.1 * p.2) := by
  intro L P
  let product := fun p : ℕ × ℕ => p.1 * p.2
  have hcover : semArcModuli K X (3 / 7 - 10 * ε) (3 + ε) ⊆ P.image product := by
    intro d hd
    obtain ⟨a, b, ha, hb, hab, hcop, haK, hbK, hAsize, hBsize, hlarge⟩ :=
      semArcModuli_typeII_sizes hX hε hε' hMlo hMhi hd
    have hbound : d ≤ L := by
      unfold semArcModuli at hd
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
    have hp : a * b ≤ L := hab ▸ hbound
    have haL := (Nat.le_mul_of_pos_right a hb).trans hp
    have hbL := (Nat.le_mul_of_pos_left b ha).trans hp
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨?_, ?_⟩, hab.symm⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, haL⟩, Finset.mem_Icc.mpr ⟨hb, hbL⟩⟩
    · exact ⟨hp, hcop, haK, hbK, hAsize, hBsize, hlarge⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun d _ _ => hf d)).trans
    (Finset.sum_image_le_of_nonneg (fun d _ => hf d))

/-- CONDITIONAL on the common endpoint bound from display 10.11.
The threshold is uniform over the progression and phase in the sealed prime leaf. -/
theorem semArcPrime_minor_le_of_prefix_bound (B : ℕ) {W : ℤ} (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      ∀ b : ℤ, 0 ≤ b → b < W → ∀ c ∈ QRes Q W b, ∀ α ε C : ℝ, 0 ≤ ε → 0 ≤ C →
      let K := (Q : ℤ) * W
      let s := W * (c : ℤ) + b
      let D := semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)
      let u := fun n : ℕ => eC (-((Q : ℝ) * α) * n)
      (∀ j ≤ X, ∑ d ∈ D, ‖semArcMangoldtPrefix K s X u d j‖ ≤ C * X / Real.log X ^ 200) →
      ∑ d ∈ D, ‖semArcPrime K s X u d‖ ≤
        (C / Real.log 2 + 30 / (7 * Real.log 2)) * X / Real.log X ^ 200 := by
  obtain ⟨X₀, hErr⟩ := semArc_prime_power_error
  obtain ⟨N₁, hN₁⟩ := phase_affine_minor_scale B hW
  obtain ⟨N₂, hN₂⟩ := phase_scale_bounds B X₀ W hW
  refine ⟨max N₁ N₂, fun N Q X hN hQ hQlog hNX hXN b hb hbW c hc α ε C hε hC => ?_⟩
  intro K s D u hprefix
  obtain ⟨hX, hs, ht⟩ := hN₁ N Q X ((le_max_left _ _).trans hN) hQ hQlog hNX hXN b hb hbW c hc
  have hX₀ := (hN₂ N Q X ((le_max_right _ _).trans hN) hQ hQlog hNX hXN).1
  have hK : 0 < K := mul_pos (by exact_mod_cast hQ) hW
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  let T := ⌊(X : ℝ) ^ ((15 : ℝ) / 14)⌋₊
  have hT : 2 ≤ T := Nat.le_floor (by
    calc
      (2 : ℝ) ≤ X := hX2
      _ = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have ht' (n : ℕ) (hn : n ∈ win X) : (K * (n : ℤ) + s).toNat ≤ T := Nat.le_floor (ht n hn)
  have hTX : (T : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 14) := Nat.floor_le (by positivity)
  let A := C * (X : ℝ) / Real.log X ^ 200
  have hA : 0 ≤ A := by positivity
  have hsX : 2 ≤ (K * (X : ℤ) + s).toNat := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (Int.natCast_nonneg X)
    have hcast : ((2 : ℕ) : ℤ) ≤ K * (X : ℤ) + s := by omega
    exact_mod_cast (show ((2 : ℕ) : ℤ) ≤ ((K * (X : ℤ) + s).toNat : ℤ) by
      rw [Int.toNat_of_nonneg (by positivity)]
      exact hcast)
  have hlog : Real.log 2 ≤ Real.log (K * (X : ℤ) + s).toNat :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hsX)
  have hMain := semArcPrime_le_of_prefixes D hK hs hX hT ht' u
    (fun n _ => (eC_norm _).le) A hprefix
  have hError := hErr X T hX₀ hT hTX K (3 / 7 - 10 * ε) (3 + ε) (by linarith)
  refine hMain.trans ?_
  calc
    _ ≤ A / Real.log 2 + (30 / (7 * Real.log 2)) * X / Real.log X ^ 200 :=
      add_le_add (div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num)) hlog) hError
    _ = _ := by dsimp [A]; ring

/-- CONDITIONAL on the uniform Mangoldt estimate of display 10.11.
The scale and residue quantifiers match the sealed prime term. -/
theorem semilinear_minor_prime_of_mangoldt_prefix
    (hPrefix : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ,
      ∀ A : ℕ, A₀ ≤ A → ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
        ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c ∈ QRes Q (WW J w) b,
        ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
        ∀ j ≤ X,
          ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
            ‖semArcMangoldtPrefix ((Q : ℤ) * WW J w) (WW J w * c + b) X
              (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d j‖ ≤ Cst * X / Real.log X ^ 200) :
    type_of% @leaf_P06_semilinear_minor_prime := by
  obtain ⟨ε₁, hε₁, h⟩ := hPrefix
  refine ⟨ε₁, hε₁, fun ε hε hε' Cc => ?_⟩
  obtain ⟨A₀, hA₀⟩ := h ε hε hε' Cc
  refine ⟨A₀, fun A hA J w hJ hw => ?_⟩
  obtain ⟨C, N₁, hN₁⟩ := hA₀ A hA J w hJ hw
  obtain ⟨N₂, hN₂⟩ := semArcPrime_minor_le_of_prefix_bound (A * (3 * Cc) ^ Cc) (WW_pos' J w)
  refine ⟨max C 0 / Real.log 2 + 30 / (7 * Real.log 2), max N₁ N₂, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c hc α hα
  refine hN₂ N Q X ((le_max_right _ _).trans hN) hQ hQlog hXlo hXhi b hb hbW c hc α ε
    (max C 0) hε.le (le_max_right _ _) fun j hj => ?_
  refine (hN₁ N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW hAmen c hc α hα j hj).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg X))
    (pow_nonneg (Real.log_natCast_nonneg X) _)

/-- Split the support into dyadic boxes for the three Type II cases.
When the primary dyadic scale is below the threshold, every secondary
factor in that box is one. -/
theorem typeII_dyadic_factor_pair_bound (L : ℕ) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ Icc 1 L ×ˢ Icc 1 L) {T S U V C : ℝ} (hTS : 2 * T ≤ S) (hC : 0 ≤ C)
    (hsize : ∀ p ∈ P, (p.1 : ℝ) ≤ U ∧ (p.1 : ℝ) * p.2 ^ 2 ≤ V ∧
      (S ≤ (p.1 : ℝ) ∨ p.2 = 1)) (g : ℕ → ℕ → ℝ) (hg : ∀ d r, 0 ≤ g d r)
    (hLarge : ∀ D R : ℕ, 0 < D → 0 < R → T ≤ D → (D : ℝ) ≤ U →
      (D : ℝ) * R ^ 2 ≤ V →
      (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r) ≤ C)
    (hSmall : ∀ D : ℕ, 0 < D → (D : ℝ) < T → (D : ℝ) ≤ U →
      (D : ℝ) ≤ V → (∑ d ∈ Ico D (2 * D), g d 1) ≤ C) :
    (∑ p ∈ P, g p.1 p.2) ≤ ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 * C := by
  let W := range (Nat.log 2 L + 1)
  let f (p : ℕ × ℕ) := (Nat.log 2 p.1, Nat.log 2 p.2)
  have hbox {n : ℕ} (hn : n ∈ Icc 1 L) :
      n ∈ Ico (2 ^ Nat.log 2 n) (2 * 2 ^ Nat.log 2 n) := by
    have hn₀ := (mem_Icc.mp hn).1
    refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
    simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmaps (p : ℕ × ℕ) (hp : p ∈ P) : f p ∈ W ×ˢ W := by
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp (hP hp)
    change (Nat.log 2 p.1, Nat.log 2 p.2) ∈ W ×ˢ W
    have h₁ : Nat.log 2 p.1 ≤ Nat.log 2 L := Nat.log_mono_right (mem_Icc.mp hp₁).2
    have h₂ : Nat.log 2 p.2 ≤ Nat.log 2 L := Nat.log_mono_right (mem_Icc.mp hp₂).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁), mem_range.mpr (Nat.lt_succ_of_le h₂)⟩
  have hcell (k : ℕ × ℕ) :
      (∑ p ∈ P.filter (fun p => f p = k), g p.1 p.2) ≤ C := by
    let D : ℕ := 2 ^ k.1
    let R : ℕ := 2 ^ k.2
    let Q := P.filter (fun p => f p = k)
    have hD : 0 < D := by positivity
    have hR : 0 < R := by positivity
    have hsub : Q ⊆ (Ico D (2 * D)) ×ˢ (Ico R (2 * R)) := by
      intro p hp
      obtain ⟨hpP, hpF⟩ := mem_filter.mp hp
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp (hP hpP)
      have h₁ := congrArg Prod.fst hpF
      have h₂ := congrArg Prod.snd hpF
      change Nat.log 2 p.1 = k.1 at h₁
      change Nat.log 2 p.2 = k.2 at h₂
      exact mem_product.mpr ⟨by simpa only [D, h₁] using hbox hp₁,
        by simpa only [R, h₂] using hbox hp₂⟩
    change (∑ p ∈ Q, g p.1 p.2) ≤ C
    by_cases hne : Q.Nonempty
    rotate_left
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact hC
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hU, hV, -⟩ := hsize p (mem_filter.mp hp).1
    obtain ⟨hD₁, hR₂⟩ := mem_product.mp (hsub hp)
    have hda : (D : ℝ) ≤ p.1 := by exact_mod_cast (mem_Ico.mp hD₁).1
    have hrb : (R : ℝ) ≤ p.2 := by exact_mod_cast (mem_Ico.mp hR₂).1
    have hDU := hda.trans hU
    have hDRV : (D : ℝ) * R ^ 2 ≤ V := by
      refine (mul_le_mul hda ?_ (by positivity) (Nat.cast_nonneg _)).trans hV
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrb 2
    by_cases hT : T ≤ (D : ℝ)
    · refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p.1 p.2)).trans ?_
      rw [sum_product]
      exact hLarge D R hD hR hT hDU hDRV
    have hsmallp (p : ℕ × ℕ) (hp : p ∈ Q) : p.2 = 1 := by
      obtain ⟨_, _, hAlt⟩ := hsize p (mem_filter.mp hp).1
      refine hAlt.resolve_left ?_
      have hpa : (p.1 : ℝ) < 2 * D := by exact_mod_cast (mem_Ico.mp (mem_product.mp (hsub hp)).1).2
      linarith only [hpa, hTS, lt_of_not_ge hT]
    have hD' : (D : ℝ) ≤ V := by
      have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hR₁)).trans hDRV
    refine (sum_le_sum_of_injOn (f := fun p : ℕ × ℕ => g p.1 p.2)
      (g := fun d => g d 1) Prod.fst ?_ ?_ ?_ (fun d _ _ => hg d 1)).trans
      (hSmall D hD (lt_of_not_ge hT) hDU hD')
    · intro p hp r hr he
      exact Prod.ext he ((hsmallp p hp).trans (hsmallp r hr).symm)
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      exact (mem_product.mp (hsub hp)).1
    · intro p hp
      rw [hsmallp p hp]
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ W ×ˢ W, C := sum_le_sum fun k _ => hcell k
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, ← pow_two]
      simp only [W, card_range, Nat.cast_pow]

/-- Uniformly at the Section 7 scale, a polylogarithmic progression
modulus leaves the power margins used to apply the three Type II cases. -/
theorem phase_minor_typeII_scale_bounds (B E : ℕ) {W : ℤ} (hW : 0 < W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      let v := (Q : ℝ) * (W : ℝ)
      2 ≤ X ∧ 16 * v ≤ (X : ℝ) ^ (ε ^ 2) ∧
        4 * (v * X) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) ∧
        2 * Real.log X ^ E ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (eventually_log_pow_le_rpow (B + 3) (by positivity : 0 < ε ^ 2))
  obtain ⟨F, hF⟩ := eventually_atTop.mp
    (eventually_log_pow_le_rpow (E + 1) (by norm_num : (0 : ℝ) < 1 / 10))
  let L := ⌈max (max A F) (Real.exp 4)⌉₊
  obtain ⟨N₀, hN₀⟩ := phase_scale_bounds B L W hW
  refine ⟨N₀, fun N Q X hN hQ hQlog hNX hXN => ?_⟩
  obtain ⟨hLX, hX12, _, _, hK, _⟩ := hN₀ N Q X hN hQ hQlog hNX hXN
  let v := (Q : ℝ) * (W : ℝ)
  change 2 ≤ X ∧ 16 * v ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  have hL : max (max A F) (Real.exp 4) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hLX)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL)
  have hlog₀ : 0 ≤ Real.log X := by linarith
  have hv : 1 ≤ v := by
    dsimp [v]
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
    exact (show (1 : ℝ) = 1 * 1 by norm_num).le.trans (mul_le_mul hQr hWr (by norm_num) (by positivity))
  have hvK : v ≤ Real.log X ^ (B + 1) := by simpa only [v, Int.cast_mul, Int.cast_natCast] using hK
  have hvpow : 16 * v ≤ (X : ℝ) ^ (ε ^ 2) := by
    calc
      _ ≤ 16 * Real.log X ^ (B + 1) := mul_le_mul_of_nonneg_left hvK (by norm_num)
      _ ≤ Real.log X ^ (B + 3) := by
        rw [show B + 3 = (B + 1) + 2 by omega, pow_add (Real.log (X : ℝ)) (B + 1) 2, mul_comm 16]
        have hs : (16 : ℝ) ≤ Real.log X ^ 2 := by
          have hs' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hlog 2
          rwa [show (4 : ℝ) ^ 2 = 16 by norm_num] at hs'
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := hA _ ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  refine ⟨by omega, hvpow, ?_, ?_⟩
  · have hv23 : v ^ (2 / 3 : ℝ) ≤ v :=
      (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one v)
    have hv₀ : 0 ≤ v := zero_le_one.trans hv
    calc
      _ = (4 * v ^ (2 / 3 : ℝ)) * (X : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.mul_rpow hv₀ hXp.le, mul_assoc]
      _ ≤ (X : ℝ) ^ (ε ^ 2) * (X : ℝ) ^ (2 / 3 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXp.le _)
        linarith only [hv23, hvpow, hv₀]
      _ = _ := by rw [← Real.rpow_add hXp, add_comm]
  · calc
      _ ≤ Real.log X ^ (E + 1) := by
        rw [pow_succ, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity)
      _ ≤ _ := hF _ ((le_max_right _ _).trans ((le_max_left _ _).trans hL))

end LeanLab.Teravainen2016.P06
