/-
Teräväinen, Section 10.2, page 38 and display 10.8.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.BohrFourier
import LeanLab.Teravainen2016.EnvelopingFourierSplit
import LeanLab.Teravainen2016.GT42SmallSet1122d

open Finset

namespace LeanLab.Teravainen2016

/-- Section 10.2, display 10.8. A uniform bound on prefix discrepancies
passes to an additive twist with an explicit loss. -/
theorem additive_twist_of_prefix_bound (N : ℕ) (g : ℕ → ℂ) (α Δ : ℝ)
    (H : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ Δ) :
    ‖∑ i ∈ range N, eC (-(α * i)) * g i‖ ≤
      (1 + 2 * Real.pi * distInt α * N) * Δ := by
  let a (i : ℕ) := eC (-(α * i))
  let G (i : ℕ) := ∑ j ∈ range i, g j
  let K := 2 * Real.pi * distInt α
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans (H N le_rfl)
  have hK : 0 ≤ K := by dsimp [K, distInt]; positivity
  have hadd (i : ℕ) : a (i + 1) = a i * eC (-α) := by
    simp only [a, eC, ← Complex.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    push_cast
    ring
  have hdiff (i : ℕ) : ‖a (i + 1) - a i‖ ≤ K := by
    rw [hadd i, ← mul_sub_one, norm_mul, show ‖a i‖ = 1 from eC_norm _, one_mul, norm_sub_rev]
    exact eC_neg_error α
  have hs : (∑ i ∈ range N, a i * g i) =
      a (N - 1) * G N - ∑ i ∈ range (N - 1), (a (i + 1) - a i) * G (i + 1) := by
    simpa only [smul_eq_mul, G] using Finset.sum_range_by_parts a g N
  change ‖∑ i ∈ range N, a i * g i‖ ≤ (1 + K * N) * Δ
  rw [hs]
  calc
    _ ≤ ‖a (N - 1) * G N‖ + ∑ i ∈ range (N - 1), ‖(a (i + 1) - a i) * G (i + 1)‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ Δ + ∑ _i ∈ range (N - 1), K * Δ := by
      apply add_le_add
      · rw [norm_mul, show ‖a (N - 1)‖ = 1 from eC_norm _, one_mul]
        exact H N le_rfl
      · refine sum_le_sum (fun i hi => ?_)
        rw [norm_mul]
        have hiN : i + 1 ≤ N := by have := mem_range.mp hi; omega
        exact mul_le_mul (hdiff i) (H (i + 1) hiN) (norm_nonneg _) hK
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have h₁ : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hK hΔ)
      nlinarith only [h₂]

/-- Section 10.2. The prime prefix in the semilinear sieve is one residue
class modulo the product when the two progression moduli are coprime. -/
theorem semilinear_prime_prefix_crt {K b D L U a : ℕ} (hK : 0 < K)
    (hKD : K.Coprime D) (haK : a ≡ b [MOD K]) (haD : a ≡ 1 [MOD D]) :
    ((Ico L U).filter (fun n => (K * n + b).Prime ∧ K * n + b ≡ 1 [MOD D])).card =
      ((Ico (K * L + b) (K * U + b)).filter
        (fun p => p.Prime ∧ p ≡ a [MOD K * D])).card := by
  let S := (Ico L U).filter (fun n => (K * n + b).Prime ∧ K * n + b ≡ 1 [MOD D])
  let T := (Ico (K * L + b) (K * U + b)).filter
    (fun p => p.Prime ∧ p ≡ a [MOD K * D])
  let f n := K * n + b
  have hf : Function.Injective f := by
    intro n m h
    exact Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h)
  have hres (n : ℕ) : f n ≡ b [MOD K] := by
    simp [f, Nat.ModEq]
  have hEq : S.image f = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
      obtain ⟨hnI, hnprime, hnD⟩ := mem_filter.mp hn
      obtain ⟨hL, hU⟩ := mem_Ico.mp hnI
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hnprime, ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left K hL) b
      · exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hU hK) b
      · exact (Nat.modEq_and_modEq_iff_modEq_mul hKD).mp
          ⟨(hres n).trans haK.symm, hnD.trans haD.symm⟩
    · intro hp
      obtain ⟨hpI, hpprime, hpKD⟩ := mem_filter.mp hp
      obtain ⟨hpL, hpU⟩ := mem_Ico.mp hpI
      obtain ⟨hpK, hpD⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hKD).mpr hpKD
      have hbp : b ≤ p := by omega
      have hpK' : p ≡ b [MOD K] := hpK.trans haK
      have hsub : p - b ≡ 0 [MOD K] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
        simpa only [Nat.sub_add_cancel hbp, zero_add] using hpK'
      obtain ⟨n, hn⟩ := Nat.modEq_zero_iff_dvd.mp hsub
      have hfp : f n = p := by dsimp [f]; omega
      have hnL : L ≤ n := by
        apply Nat.le_of_mul_le_mul_left _ hK
        change K * L + b ≤ p at hpL
        rw [← hfp] at hpL
        exact Nat.le_of_add_le_add_right hpL
      have hnU : n < U := by
        apply Nat.lt_of_mul_lt_mul_left
        rw [← hfp] at hpU
        exact Nat.lt_of_add_lt_add_right hpU
      refine mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Ico.mpr ⟨hnL, hnU⟩, ?_, ?_⟩, hfp⟩
      · change (f n).Prime
        rwa [hfp]
      · change f n ≡ 1 [MOD D]
        rw [hfp]
        exact hpD.trans haD
  change S.card = T.card
  rw [← hEq, card_image_of_injective _ hf]


/-- Section 10.2. An interval prefix bound for prime discrepancies
in the product residue classes gives a bound for the weighted major arc
sum. The expected contributions can be given as any sequence. -/
theorem semilinear_twist_le_of_prefix_discrepancies {K b L N : ℕ} (hK : 0 < K)
    (S : Finset ℕ) (a : ℕ → ℕ)
    (ha : ∀ d ∈ S, K.Coprime d ∧ a d ≡ b [MOD K] ∧ a d ≡ 1 [MOD d])
    (sieveWeight : ℕ → ℝ) (hsieve : ∀ d ∈ S, |sieveWeight d| ≤ 1) (μ : ℕ → ℕ → ℝ) (α Δ : ℝ)
    (hBV : ∀ k ≤ N, ∑ d ∈ S,
      |(((Ico (K * L + b) (K * (L + k) + b)).filter
        (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) -
        ∑ j ∈ range k, μ d j| ≤ Δ) :
    ‖∑ j ∈ range N, eC (-(α * j)) *
      ((∑ d ∈ S, sieveWeight d * ((if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
        then 1 else 0) - μ d j)) : ℝ)‖ ≤ (1 + 2 * Real.pi * distInt α * N) * Δ := by
  classical
  let w (d j : ℕ) : ℝ :=
    (if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d] then 1 else 0) - μ d j
  let g (j : ℕ) := ∑ d ∈ S, sieveWeight d * w d j
  show ‖∑ j ∈ range N, eC (-(α * j)) * (g j : ℂ)‖ ≤ _
  apply additive_twist_of_prefix_bound
  intro k hk
  have hprefix (d : ℕ) (hd : d ∈ S) :
      ∑ j ∈ range k, w d j =
        (((Ico (K * L + b) (K * (L + k) + b)).filter
          (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) -
          ∑ j ∈ range k, μ d j := by
    obtain ⟨hKd, hbK, hbD⟩ := ha d hd
    dsimp only [w]
    rw [sum_sub_distrib]
    congr 1
    rw [← show (∑ n ∈ Ico L (L + k),
        if (K * n + b).Prime ∧ K * n + b ≡ 1 [MOD d] then (1 : ℝ) else 0) =
        ∑ j ∈ range k, if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0 by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]]
    rw [sum_boole, semilinear_prime_prefix_crt hK hKd hbK hbD]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  change |∑ j ∈ range k, ∑ d ∈ S, sieveWeight d * w d j| ≤ Δ
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun d hd => ?_)).trans (hBV k hk)
  rw [hprefix d hd, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hsieve d hd)


/-- Section 10.2. The discrete logarithmic mass in the transformed
interval differs from the progression model by an endpoint error. -/
theorem reciprocal_log_progression_sum_error {K b L U : ℕ} (hLU : L ≤ U)
    (hStart : 2 ≤ K * L + b) :
    let E := (K : ℝ) * (∑ n ∈ Ico L U, 1 / Real.log (K * n + b : ℕ)) -
      ∑ m ∈ Ico (K * L + b) (K * U + b), 1 / Real.log m
    0 ≤ E ∧ E ≤ K * (1 / Real.log (K * L + b : ℕ) - 1 / Real.log (K * U + b : ℕ)) := by
  let N := U - L
  let f (m : ℕ) := 1 / Real.log m
  let F (j : ℕ) := f (K * (L + j) + b)
  have hn : L + N = U := Nat.add_sub_of_le hLU
  have hf {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : f n ≤ f m := by
    have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact one_div_le_one_div_of_le (Real.log_pos hmR) (Real.log_le_log (by linarith)
      (by exact_mod_cast hmn))
  have hlen : K * U + b - (K * L + b) = K * N := by
    rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]
  have hsplit : (∑ m ∈ Ico (K * L + b) (K * U + b), f m) =
      ∑ j ∈ range N, ∑ r ∈ range K, f (K * (L + j) + b + r) := by
    rw [sum_Ico_eq_sum_range, hlen, efs_sum_range_mul]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun r _ => ?_))
    congr 1
    ring
  have hmono (j : ℕ) : 2 ≤ K * (L + j) + b := by
    exact hStart.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.le_add_right L j)) b)
  have hlow (j : ℕ) : (K : ℝ) * F (j + 1) ≤
      ∑ r ∈ range K, f (K * (L + j) + b + r) := by
    rw [← show (∑ _r ∈ range K, F (j + 1)) = (K : ℝ) * F (j + 1)
      by rw [sum_const, card_range, nsmul_eq_mul]]
    refine sum_le_sum (fun r hr => hf ((hmono j).trans (Nat.le_add_right _ _)) ?_)
    rw [show K * (L + (j + 1)) + b = (K * (L + j) + b) + K by ring]
    exact Nat.add_le_add_left (mem_range.mp hr).le _
  have hhigh (j : ℕ) :
      (∑ r ∈ range K, f (K * (L + j) + b + r)) ≤ (K : ℝ) * F j := by
    rw [← show (∑ _r ∈ range K, F j) = (K : ℝ) * F j
      by rw [sum_const, card_range, nsmul_eq_mul]]
    exact sum_le_sum (fun r _ => hf (hmono j) (Nat.le_add_right _ r))
  have hl := sum_le_sum (s := range N) (fun j _ => hlow j)
  have hu := sum_le_sum (s := range N) (fun j _ => hhigh j)
  rw [← mul_sum, ← hsplit] at hl
  rw [← mul_sum, ← hsplit] at hu
  have htel (M : ℕ) : (∑ j ∈ range M, (F j - F (j + 1))) = F 0 - F M := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; ring
  have hm : (K : ℝ) * (∑ j ∈ range N, (F j - F (j + 1))) =
      K * (F 0 - F N) := congrArg (fun x : ℝ => K * x) (htel N)
  rw [sum_sub_distrib, mul_sub] at hm
  have hIco : ∑ n ∈ Ico L U, f (K * n + b) = ∑ j ∈ range N, F j := by
    rw [sum_Ico_eq_sum_range]
  have hstart : F 0 = f (K * L + b) := by simp [F]
  have hend : F N = f (K * U + b) := by simp [F, hn]
  change 0 ≤ K * (∑ n ∈ Ico L U, f (K * n + b)) -
      ∑ m ∈ Ico (K * L + b) (K * U + b), f m ∧
    K * (∑ n ∈ Ico L U, f (K * n + b)) -
      (∑ m ∈ Ico (K * L + b) (K * U + b), f m) ≤
      K * (f (K * L + b) - f (K * U + b))
  rw [hIco, ← hstart, ← hend]
  exact ⟨sub_nonneg.mpr hu, by linarith only [hl, hm]⟩


/-- Section 10.4. A nonnegative decreasing weight costs only its first
value in the geometric sum bound. -/
theorem antitone_weighted_additive_sum_le (α : ℝ) (hα : 0 < distInt α)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hmono : Antitone g) (N : ℕ) :
    ‖∑ n ∈ range N, (g n : ℂ) * eC (α * n)‖ ≤ g 0 / (2 * distInt α) := by
  let z := eC α
  let A (k : ℕ) := ∑ n ∈ range k, z ^ n
  let B := 1 / (2 * distInt α)
  have hB : 0 ≤ B := by positivity
  have hgeom (k : ℕ) : ‖A k‖ ≤ B := by
    by_cases hk : k = 0
    · simpa [A, hk] using hB
    have hkpos : 1 ≤ k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hz : 4 * distInt α ≤ ‖z - 1‖ := by
      change _ ≤ ‖eC α - 1‖
      rw [← eC_sub_int α (round α)]
      exact GT42SmallSet1122d.gt42d_four_le_norm_eC_sub_one (abs_sub_round α)
    have hb := GT42SmallSet1122d.gt42d_geom_norm_le k hkpos z (eC_norm α)
      (distInt α) hα.le hz
    refine hb.trans ?_
    have hd : 0 < 2 * (k : ℝ) * distInt α := by positivity
    have he : (k : ℝ) / (2 * (k : ℝ) * distInt α) = B := by dsimp [B]; field_simp
    rw [← he]
    exact div_le_div_of_nonneg_left hkR.le hd (le_max_right _ _)
  have he (n : ℕ) : eC (α * n) = z ^ n := by
    rw [mul_comm]
    exact efs_eC_nat_mul n α
  have hparts := Finset.sum_range_by_parts (fun i => (g i : ℂ)) (fun i => z ^ i) N
  simp only [smul_eq_mul] at hparts
  simp_rw [he]
  rw [hparts]
  change ‖(g (N - 1) : ℂ) * A N -
    ∑ i ∈ range (N - 1), ((g (i + 1) : ℂ) - g i) * A (i + 1)‖ ≤ _
  have htel (k : ℕ) : (∑ i ∈ range k, (g i - g (i + 1))) = g 0 - g k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc
    _ ≤ ‖(g (N - 1) : ℂ) * A N‖ +
        ∑ i ∈ range (N - 1), ‖((g (i + 1) : ℂ) - g i) * A (i + 1)‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ g (N - 1) * B + ∑ i ∈ range (N - 1), (g i - g (i + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg _)]
        exact mul_le_mul_of_nonneg_left (hgeom _) (hg _)
      · refine sum_le_sum (fun i _ => ?_)
        have hgi : g (i + 1) ≤ g i := hmono (Nat.le_succ i)
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hgi), neg_sub]
        exact mul_le_mul_of_nonneg_left (hgeom _) (sub_nonneg.mpr hgi)
    _ = _ := by
      rw [← sum_mul, htel]
      dsimp [B]
      ring

/-- The reciprocal logarithm main term on a translated progression has
the minor arc bound from Section 10.4. -/
theorem reciprocal_log_additive_sum_le {K b L U : ℕ} (hStart : 2 ≤ K * L + b)
    (α : ℝ) (hα : 0 < distInt α) :
    ‖∑ n ∈ Ico L U, ((1 / Real.log (K * n + b : ℕ) : ℝ) : ℂ) * eC (α * n)‖ ≤
      (1 / Real.log (K * L + b : ℕ)) / (2 * distInt α) := by
  let g (j : ℕ) := 1 / Real.log (K * (L + j) + b : ℕ)
  have hstart (j : ℕ) : (1 : ℝ) < (K * (L + j) + b : ℕ) := by
    exact_mod_cast (show 1 < K * (L + j) + b from lt_of_lt_of_le (by decide)
      (hStart.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.le_add_right L j)) b)))
  have hg0 (j : ℕ) : 0 ≤ g j := one_div_nonneg.mpr (Real.log_pos (hstart j)).le
  have hgM : Antitone g := by
    intro i j hij
    apply one_div_le_one_div_of_le (Real.log_pos (hstart i))
    have hnat := Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add_left hij L)) b
    exact Real.log_le_log (by linarith [hstart i]) (by exact_mod_cast hnat)
  rw [sum_Ico_eq_sum_range]
  have hshift : (∑ j ∈ range (U - L),
      ((1 / Real.log (K * (L + j) + b : ℕ) : ℝ) : ℂ) * eC (α * (L + j : ℕ))) =
      eC (α * L) * ∑ j ∈ range (U - L), (g j : ℂ) * eC (α * j) := by
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [show α * ((L + j : ℕ) : ℝ) = α * (L : ℝ) + α * (j : ℝ) by push_cast; ring,
      efs_eC_add]
    dsimp only [g]
    ring
  rw [hshift, norm_mul, eC_norm, one_mul]
  simpa [g] using antitone_weighted_additive_sum_le α hα g hg0 hgM (U - L)

#print axioms semilinear_twist_le_of_prefix_discrepancies
#print axioms reciprocal_log_progression_sum_error
#print axioms antitone_weighted_additive_sum_le
#print axioms reciprocal_log_additive_sum_le

end LeanLab.Teravainen2016
