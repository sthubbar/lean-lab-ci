/-
P0088 page 4 display 12 and page 16 display 53. The translated
prime-pair sieve gives a second moment of the rough count. The sieve
for any fixed number of shifts gives the binomial moments. These
supply the low H estimate for saving exponents below two in the
lab extension of the paper range.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajor
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.EndpointThreshold768
import LeanLab.KumchevLiu2007.Kernel634Base
import LeanLab.PNTPort.LargeSieve.MontgomeryGoldbach
import LeanLab.PNTSieve.MertensUpper
import LeanLab.PNTSieve.SelbergBounds
import LeanLab.KumchevLiu2007.Decomp129s

namespace LeanLab.KumchevLiu2007.Task791

open Finset Filter
open scoped Topology
open LeanLab.PNTPort.LargeSieve


/-- LEAF Class MEDIUM. P0088 page 4 display 12 and page 16 display 53.
Two distinct square shifts give two forbidden classes at each prime
not dividing twice the difference. Montgomery's sieve bounds the number
of simultaneous primes in a translated interval. -/
theorem translated_prime_pair_upper {M N u v Q : ℕ} (huv : u < v) (hvM : v ≤ M)
    (hQ : 3 ≤ Q) :
    let k := 2 * (v - u)
    ((((Ioc M (M + N)).filter fun n => (n - u).Prime ∧ (n - v).Prime).card : ℕ) : ℝ) ≤
      Q + ((k : ℝ) / k.totient) ^ 2 * (N + 2 * (Q : ℝ) ^ 2) /
        (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) := by
  let k := 2 * (v - u)
  let S := (Ioc M (M + N)).filter fun n => (n - u).Prime ∧ (n - v).Prime
  let T := S.filter (fun n => Q < n - v)
  let U := S.filter (fun n => ¬ Q < n - v)
  let B : ℕ → Finset ℕ := fun p => if p ∣ k then ∅ else {u % p, v % p}
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hsplit : S.card = T.card + U.card := (card_filter_add_card_filter_not _).symm
  have hU : U.card ≤ Q := by
    have hu : U.card ≤ (Icc 1 Q).card := by
      apply card_le_card_of_injOn (fun n => n - v)
      · intro n hn
        have hm := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        have hq := (mem_filter.mp hn).2
        change n - v ∈ Icc 1 Q
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq
        have haM := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        have hbM := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
        change a - v = b - v at heq
        omega
    rw [Nat.card_Icc] at hu
    omega
  have hp3 {p : ℕ} (hp : p.Prime) (hpk : ¬p ∣ k) : 3 ≤ p := by
    have hne : p ≠ 2 := by
      rintro rfl
      exact hpk (dvd_mul_right 2 (v - u))
    have := hp.two_le
    omega
  have hclasses {p : ℕ} (hp : p.Prime) (hpk : ¬p ∣ k) : (B p).card = 2 := by
    have hne : u % p ≠ v % p := by
      intro h
      have hdiv : p ∣ v - u := (Nat.modEq_iff_dvd' huv.le).mp h
      exact hpk (dvd_mul_of_dvd_right hdiv 2)
    simp [B, hpk, hne]
  have hB (p : ℕ) (hp : p.Prime) : B p ⊆ range p ∧ (B p).card < p := by
    by_cases hpk : p ∣ k
    · simp [B, hpk, hp.pos]
    · refine ⟨?_, by rw [hclasses hp hpk]; exact hp3 hp hpk⟩
      intro a ha
      simp only [B, ite_eq_right hpk, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      all_goals exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  let A : Finset ℤ := T.image (fun n : ℕ => (n : ℤ))
  have hAcard : A.card = T.card := card_image_of_injective _ Nat.cast_injective
  have hA : A ⊆ Ioc (M : ℤ) (M + N) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have h := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_Ioc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hAB (p : ℕ) (hp : p.Prime) (hpQ : p ≤ Q) (n : ℤ) (hn : n ∈ A) :
      (n % (p : ℤ)).toNat ∉ B p := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hmS, hmQ⟩ := mem_filter.mp hm
    obtain ⟨hmI, hmu, hmv⟩ := mem_filter.mp hmS
    have hM := (mem_Ioc.mp hmI).1
    by_cases hpk : p ∣ k
    · simp [B, hpk]
    rw [← Int.natCast_mod, Int.toNat_natCast]
    simp only [B, ite_eq_right hpk, mem_insert, mem_singleton]
    rintro (heq | heq)
    · have hmod : u ≡ m [MOD p] := heq.symm
      have hd := (Nat.modEq_iff_dvd' (by omega : u ≤ m)).mp hmod
      have he := (Nat.prime_dvd_prime_iff_eq hp hmu).mp hd
      omega
    · have hmod : v ≡ m [MOD p] := heq.symm
      have hd := (Nat.modEq_iff_dvd' (by omega : v ≤ m)).mp hmod
      have he := (Nat.prime_dvd_prime_iff_eq hp hmv).mp hd
      omega
  have hmont := montgomery_sieve (by omega : 1 ≤ Q) M N A hA B hB hAB
  rw [hAcard] at hmont
  have hweight :
      ∑ q ∈ (Icc 1 Q).filter (fun q => Squarefree q ∧ q.Coprime k), fC q ≤
        ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q := by
    refine (sum_le_sum (g := hW B) ?_).trans ?_
    · intro q hq
      unfold hW fC
      apply prod_le_prod₀ (fun p hp => cW_nonneg (Nat.prime_of_mem_primeFactors hp))
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hn : ¬ p ∣ k := by
        intro h
        have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
        rw [(mem_filter.mp hq).2.2.gcd_eq_one] at hd
        exact hpp.not_dvd_one hd
      rw [hclasses hpp hn]
      push_cast
      exact cW_le_two_div (hp3 hpp hn)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
      · intro q _ _
        unfold hW
        apply prod_nonneg
        intro p hp
        have hc : ((B p).card : ℝ) < p := by
          exact_mod_cast (hB p (Nat.prime_of_mem_primeFactors hp)).2
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  let D := Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4
  have hD : 0 < D := by
    have h4 : Real.log 4 ≤ Real.log ((Q : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
      linarith
    have he : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl := Real.log_two_gt_d9
    dsimp [D]
    nlinarith
  have hlower : D ≤ ((k : ℝ) / k.totient) ^ 2 *
      ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q :=
    ((sum_tau_ge Q hQ).trans (sum_tau_le_sum_sqf Q)).trans
      ((sum_sqf_c_le_coprime hk Q).trans (mul_le_mul_of_nonneg_left hweight (sq_nonneg _)))
  have hT : (T.card : ℝ) ≤ ((k : ℝ) / k.totient) ^ 2 *
        (N + 2 * (Q : ℝ) ^ 2) / D := by
    apply (le_div_iff₀ hD).mpr
    calc
      _ ≤ (T.card : ℝ) * (((k : ℝ) / k.totient) ^ 2 *
          ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q) :=
        mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg _)
      _ = ((k : ℝ) / k.totient) ^ 2 *
          ((T.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmont (sq_nonneg _)
  change (S.card : ℝ) ≤ _
  rw [hsplit, Nat.cast_add]
  have hU' : (U.card : ℝ) ≤ Q := by exact_mod_cast hU
  linarith

/-- LEAF Class MEDIUM. P0088 page 16 display 53, for the translated pair sieve in the
second moment of the rough count. The squared totient ratio for moduli
up to twice X costs at most any prescribed positive logarithmic power. -/
theorem squared_totient_ratio_log_slack {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ 2 * X →
      ((k : ℝ) / k.totient) ^ 2 ≤ C * Real.log X ^ δ := by
  obtain ⟨C, _, hC⟩ := LeanLab.Hathi2021.Decomp570aLeavesMajor.primeFactors_product_le_loglog
  let K := max C 2
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
  refine ⟨(2 * K) ^ 2, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with X hsmall hloglog hX
  let L := Real.log X
  have hXpos : 0 < X := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlogL : 1 ≤ Real.log L := hloglog
  have hsmall' : Real.log L ^ (2 : ℕ) ≤ L ^ δ := by
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log L)),
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), one_mul] at hsmall
    exact hsmall
  intro k hk hkX
  have hr : (k : ℝ) / k.totient ≤ 2 * K * Real.log L := by
    by_cases h3 : 3 ≤ k
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
      have hkpos : (0 : ℝ) < k := by linarith
      have hlogk : 1 ≤ Real.log k := (Real.le_log_iff_exp_le hkpos).mpr
        (Real.exp_one_lt_three.le.trans hk3)
      have hlogk' : Real.log k ≤ 2 * L := by
        have h := Real.log_le_log hkpos hkX
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne'] at h
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX]
      have hlog : Real.log (Real.log k) ≤ 2 * Real.log L := by
        have h := Real.log_le_log (by linarith : 0 < Real.log k) hlogk'
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL.ne'] at h
        linarith [Real.log_two_lt_d9]
      calc
        _ = ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
          have heuler := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors k)
          push_cast at heuler
          have hproduct : 0 < ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
            apply prod_pos
            intro p hp
            have hp1 : (1 : ℝ) < p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
            exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
          calc
            _ = (∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
              rw [heuler]
              field_simp [hkpos.ne', hproduct.ne']
            _ = ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := (prod_inv_distrib _).symm
            _ = _ := by
              apply prod_congr rfl
              intro p hp
              have hp0 : (0 : ℝ) < p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
              rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp [hp0.ne'], inv_div]
        _ ≤ C * Real.log (Real.log k) := hC k h3
        _ ≤ K * Real.log (Real.log k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hlogk)
        _ ≤ K * (2 * Real.log L) := mul_le_mul_of_nonneg_left hlog hK.le
        _ = _ := by ring
    · have : k = 2 := by omega
      subst k
      rw [Nat.totient_prime Nat.prime_two]
      norm_num
      have hk2 : 2 ≤ K := le_max_right _ _
      have hl : 1 ≤ Real.log L := hloglog
      nlinarith [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ Real.log L - 1 by linarith)]
  calc
    _ ≤ (2 * K * Real.log L) ^ 2 := by
      exact (sq_le_sq₀ (by positivity) (mul_nonneg (by positivity) (by linarith))).mpr hr
    _ = (2 * K) ^ 2 * (Real.log L) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall' (sq_nonneg _)

/-- LEAF Class MEDIUM. P0088 page 16 display 53, for the second moment.
In intervals of length H at least X to the one eighth, two prime shifts
separated by at most X cost two logarithmic factors up to any positive
logarithmic loss. -/
theorem translated_prime_pair_log_upper {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1/8 : ℝ) ≤ H →
      ∀ M N u v : ℕ, u < v → v ≤ M → (v - u : ℕ) ≤ X → (N : ℝ) ≤ 2 * H →
        ((((Ioc M (M + N)).filter fun n => (n - u).Prime ∧ (n - v).Prime).card : ℕ) : ℝ) ≤
          C * H / Real.log X ^ (2 - δ) := by
  obtain ⟨C, hC, hratio⟩ := squared_totient_ratio_log_slack hδ
  refine ⟨1 + 16384 * C, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 3/32)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hratio, hsmall,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually
      (eventually_ge_atTop (3 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with X hratio hsmall hroot hlog hX
  let L := Real.log X
  let Q := ⌊X ^ (1/32 : ℝ)⌋₊
  let D := Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < L := Real.log_pos hX
  have hL64 : 64 ≤ L := hlog
  have hQ3 : 3 ≤ Q := Nat.le_floor hroot
  have hQle : (Q : ℝ) ≤ X ^ (1/32 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  have hQlog : L / 32 ≤ Real.log ((Q : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 (1/32))
      (Nat.lt_floor_add_one (X ^ (1/32 : ℝ))).le
    rw [Real.log_rpow hX0] at h
    change (1/32 : ℝ) * L ≤ _ at h
    linarith
  have hD : L ^ 2 / 4096 ≤ D := by
    have hqlog0 : 0 ≤ Real.log ((Q : ℝ) + 1) := by linarith
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ L / 32) hqlog0).mpr hQlog
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ L - 64 by linarith) (show 0 ≤ L + 64 by linarith)]
  have hsqL : 0 < L ^ 2 := sq_pos_of_pos hL
  have hDpos : 0 < D := (by positivity : 0 < L ^ 2 / 4096).trans_le hD
  have hsmall' : L ^ (2 : ℕ) ≤ X ^ (3/32 : ℝ) := by
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg L),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hsmall
    exact hsmall
  intro H hH M N u v huv hvM hvu hN
  let W := L ^ δ
  have hW1 : 1 ≤ W := Real.one_le_rpow (by linarith) hδ.le
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hX0.le _).trans hH
  have hQsmall : (Q : ℝ) ≤ H / L ^ 2 := by
    apply (le_div_iff₀ hsqL).mpr
    calc
      _ ≤ X ^ (1/32 : ℝ) * X ^ (3/32 : ℝ) :=
        mul_le_mul hQle hsmall' hsqL.le (Real.rpow_nonneg hX0.le _)
      _ = X ^ (1/8 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ H := hH
  have hQ2 : (Q : ℝ) ^ 2 ≤ H := by
    calc
      _ ≤ (X ^ (1/32 : ℝ)) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hQle
      _ = X ^ (1/16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      _ ≤ X ^ (1/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
      _ ≤ H := hH
  let k := 2 * (v - u)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkX : (k : ℝ) ≤ 2 * X := by simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using
    (mul_le_mul_of_nonneg_left hvu (by norm_num : (0 : ℝ) ≤ 2))
  have hrat := hratio k hk hkX
  have hp := translated_prime_pair_upper (N := N) huv hvM hQ3
  change (_ : ℝ) ≤ Q + ((k : ℝ) / (k.totient : ℝ)) ^ 2 * (N + 2 * (Q : ℝ) ^ 2) / D at hp
  refine hp.trans ?_
  have hpowers : L ^ (2 - δ) * W = L ^ 2 := by
    dsimp [W]
    rw [← Real.rpow_add hL, show (2 : ℝ) - δ + δ = 2 by ring, Real.rpow_two]
  calc
    _ ≤ H * W / L ^ 2 + (C * W) * (4 * H) / (L ^ 2 / 4096) := by
      apply add_le_add
      · apply hQsmall.trans
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hH0 hW1) hsqL.le
      · apply (div_le_div_of_nonneg_right
            (mul_le_mul hrat (show (N : ℝ) + 2 * (Q : ℝ) ^ 2 ≤ 4 * H by linarith)
              (by positivity) (by positivity)) hDpos.le).trans
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = (1 + 16384 * C) * H / L ^ (2 - δ) := by
      rw [← hpowers]
      field_simp [(Real.rpow_pos_of_pos hL δ).ne']
      ring

open Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF Class EASY. P0088 page 2 display 5 and page 8 display 34. For every fixed positive
B and epsilon, the rough square roots in the window number at most
257 times square root Y divided by log X, for all sufficiently large X. -/
theorem rough_square_support_card {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      (((squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) ≤
          257 * Real.sqrt Y / Real.log X := by
  filter_upwards [Task768.uniform_sifted_interval, Task506b.prime_window_parameters B ε hB hε,
    eventually_gt_atTop (1 : ℝ)] with X hs hparams hX
  let Y := windowY X ε
  let T := Real.sqrt Y
  let P := Real.log X ^ B
  let z := Task506b.z0 X B ε
  let Z := X ^ (1 / 128 : ℝ)
  have hX0 := zero_lt_one.trans hX
  have hL := Real.log_pos hX
  have hT0 : 0 < T := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hX0 _)
  have he : T = X ^ (7 / 24 + ε / 4) := by
    dsimp [T, Y, windowY]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hT : X ^ (1 / 8 : ℝ) ≤ T := by
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  obtain ⟨_, _, hf, _, hfLog, _⟩ := hparams
  change 2 ≤ ⌊z / 2⌋₊ at hf
  have hf' : (2 : ℝ) ≤ ⌊z / 2⌋₊ := by exact_mod_cast hf
  have hz0 : 0 < z := by dsimp [z, Task506b.z0, Task506b.Y]; positivity
  have hfloor := Nat.floor_le (show 0 ≤ z / 2 by positivity)
  have hlog : Real.log X / 32 ≤ Real.log z :=
    hfLog.trans (Real.log_le_log (by linarith : 0 < (⌊z / 2⌋₊ : ℝ)) (by linarith))
  have hz : Z < z := by
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hX0 _) hz0).mp
    rw [Real.log_rpow hX0]
    linarith
  have hcard := (hs (T / 2) T (half_pos hT0) hT).1
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hcard
  intro m hm
  obtain ⟨hwin, hrough⟩ := mem_filter.mp hm
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hwin
  change T / 2 ≤ (m : ℝ) at hlo
  change (m : ℝ) < T at hhi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩, ?_⟩
  intro p hprime hpZ hd
  exact (hz.trans_le (hrough p hprime hd)).not_ge hpZ

/-- LEAF Class EASY. P0088 page 4 display 12 and page 16 display 53. The square of the
rough representation count is bounded by the number of ordered pairs
of admissible roots whose complementary integers are both prime.
The interval second moment is bounded by the number of roots times
the interval cardinality plus the number of root pairs times the
uniform bound for two distinct shifts. -/
theorem rough_second_moment_of_pairs (X Y P H : ℝ) (R : Finset ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hR : ∀ v ∈ roughPairs X Y P, v.2 ∈ R)
    (hpair : ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
      (((intervalNumbers X H).filter (fun n => (n - u ^ 2).Prime ∧ (n - v ^ 2).Prime)).card : ℝ) ≤ K) :
    (∑ n ∈ intervalNumbers X H, (roughCount X Y P n : ℝ) ^ 2) ≤
      (R.card : ℝ) * (intervalNumbers X H).card + (R.card : ℝ) ^ 2 * K := by
  let J := intervalNumbers X H
  let F := fun n => R.filter (fun m => (n - m ^ 2).Prime)
  let f := fun (n u v : ℕ) => if (n - u ^ 2).Prime ∧ (n - v ^ 2).Prime then (1 : ℝ) else 0
  have hc (n : ℕ) : roughCount X Y P n ≤ (F n).card := by
    rw [roughCount_eq_fiber_card]
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨hv, he⟩ := mem_filter.mp hv
      have hp := (mem_filter.mp hv).2.2.2.2.2.1
      exact mem_filter.mpr ⟨hR v hv, by simpa [← he] using hp⟩
    · intro v hv w hw he
      have h1 := (mem_filter.mp hv).2
      have h2 := (mem_filter.mp hw).2
      apply Prod.ext _ he
      rw [he] at h1
      omega
  have hsq (n : ℕ) : ((F n).card : ℝ) ^ 2 = ∑ u ∈ R, ∑ v ∈ R, f n u v := by
    have hcard : ((F n).card : ℝ) = ∑ u ∈ R, if (n - u ^ 2).Prime then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [F]
    rw [hcard, pow_two, sum_mul_sum]
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
    by_cases h₁ : (n - u ^ 2).Prime <;> by_cases h₂ : (n - v ^ 2).Prime <;> simp [f, h₁, h₂]
  have hf (u v : ℕ) :
      ∑ n ∈ J, f n u v = ((J.filter (fun n => (n - u ^ 2).Prime ∧ (n - v ^ 2).Prime)).card : ℝ) := by
    dsimp [f]
    rw [← sum_filter]
    simp
  calc
    _ ≤ ∑ n ∈ J, ∑ u ∈ R, ∑ v ∈ R, f n u v := by
      apply sum_le_sum
      intro n _
      rw [← hsq]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (Nat.cast_le.mpr (hc n))
    _ = ∑ u ∈ R, ∑ v ∈ R, ∑ n ∈ J, f n u v := by
      rw [sum_comm]
      exact sum_congr rfl (fun u _ => sum_comm)
    _ ≤ ∑ u ∈ R, ∑ v ∈ R, (K + if u = v then (J.card : ℝ) else 0) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      rw [hf]
      by_cases he : u = v
      · rw [ite_eq_left he]
        have hsub := Nat.cast_le (α := ℝ) |>.mpr
          (card_filter_le J (fun n => (n - u ^ 2).Prime ∧ (n - v ^ 2).Prime))
        linarith
      · simpa [he] using hpair u hu v hv he
    _ = ∑ u ∈ R, ((R.card : ℝ) * K + (J.card : ℝ)) := by
      refine sum_congr rfl fun u hu => ?_
      rw [sum_add_distrib]
      simp [hu]
    _ = _ := by simp [J]; ring

/-- LEAF Class MEDIUM. P0088 page 4 display 12 and page 16 display 53.
The uncentered rough-count second moment gains four logarithms up to any
positive logarithmic loss, uniformly for lengths at least X to one eighth.
The diagonal has one fewer square root and is absorbed by a power of X. -/
theorem rough_count_second_moment {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hεhi : ε ≤ 5 / 6) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1 / 8 : ℝ) ≤ H →
      (∑ n ∈ intervalNumbers X H,
        (roughCount X (windowY X ε) (Real.log X ^ B) n : ℝ) ^ 2) ≤
          C * H * windowY X ε / Real.log X ^ (4 - δ) := by
  obtain ⟨C, hC, hpairs⟩ := translated_prime_pair_log_upper hδ
  refine ⟨514 + 66049 * C, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 - δ)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hpairs, rough_square_support_card hB hε, hsmall,
    eventually_gt_atTop (1 : ℝ)] with X hpairs hcard hsmall hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let L := Real.log X
  let T := Real.sqrt Y
  let R := (squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
    Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))
  let M := ⌊X⌋₊
  have hX0 := zero_lt_one.trans hX
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hTY : T ^ 2 = Y := Real.sq_sqrt hY.le
  have hYX : Y ≤ X := by
    change X ^ (7/12 + ε/2) ≤ X
    calc X ^ (7/12 + ε/2) ≤ X ^ (1 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
      _ = X := Real.rpow_one X
  have ht : L ^ (3 - δ) ≤ T := by
    have hh : L ^ (3 - δ) ≤ X ^ (1 / 4 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le (3 - δ)),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le (1 / 4 : ℝ)), one_mul] at hsmall
      exact hsmall
    refine hh.trans ?_
    dsimp [T, Y, windowY]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  have hR (m : ℕ) (hm : m ∈ R) : m ^ 2 ≤ M := by
    have hmem := (mem_filter.mp (mem_filter.mp hm).1).2.2
    change (m : ℝ) < T at hmem
    apply Nat.le_floor
    calc ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ T ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hmem.le
      _ = Y := hTY
      _ ≤ X := hYX
  intro H hH
  let J := intervalNumbers X H
  let N := ⌊X + H⌋₊ - M
  let K := C * H / L ^ (2 - δ)
  have hH1 : 1 ≤ H := (Real.one_le_rpow hX.le (by norm_num)).trans hH
  have hH0 : 0 ≤ H := by linarith
  have hK : 0 ≤ K := by positivity
  have hJ : J = Ioc M (M + N) := by
    dsimp [J, N, M]
    rw [Task556b.intervalNumbers_eq_Ioc hX0.le, Nat.add_sub_of_le (Nat.floor_le_floor (by linarith))]
  have hJcard : (J.card : ℝ) ≤ 2 * H := by
    change ((intervalNumbers X H).card : ℝ) ≤ 2 * H
    rw [Task556b.intervalNumbers_eq_Ioc hX0.le]
    exact Task506aTask271a.interval_card_le hX0.le hH1
  have hN : (N : ℝ) ≤ 2 * H := by
    rw [hJ, Nat.card_Ioc, Nat.add_sub_cancel_left] at hJcard
    exact hJcard
  have hdiff (u v : ℕ) (hv : v ∈ R) : ((v ^ 2 - u ^ 2 : ℕ) : ℝ) ≤ X :=
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (hR v hv))).trans (Nat.floor_le hX0.le)
  have hpair (u : ℕ) (hu : u ∈ R) (v : ℕ) (hv : v ∈ R) (huv : u ≠ v) :
      ((J.filter (fun n => (n - u ^ 2).Prime ∧ (n - v ^ 2).Prime)).card : ℝ) ≤ K := by
    rw [hJ]
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · exact hpairs H hH M N (u ^ 2) (v ^ 2)
        (Nat.pow_lt_pow_left hlt (by norm_num)) (hR v hv) (hdiff u v hv) hN
    · simpa only [and_comm] using hpairs H hH M N (v ^ 2) (u ^ 2)
        (Nat.pow_lt_pow_left hlt (by norm_num)) (hR u hu) (hdiff v u hu) hN
  have hs := rough_second_moment_of_pairs X Y P H R K hK
    (by
      intro v hv
      simp only [Task556d.roughPairs_eq_product, Finset.product_eq_sprod, mem_product] at hv
      exact hv.2) hpair
  have hcard' : (R.card : ℝ) ≤ 257 * T / L := hcard
  have hpos : 0 < L ^ (4 - δ) := Real.rpow_pos_of_pos hL _
  have hpowdiag : L ^ (4 - δ) = L * L ^ (3 - δ) := by
    calc L ^ (4 - δ) = L ^ (1 + (3 - δ)) := by
          congr 1
          ring
      _ = L ^ (1 : ℝ) * L ^ (3 - δ) := Real.rpow_add hL _ _
      _ = _ := by rw [Real.rpow_one]
  have hpowoff : L ^ (4 - δ) = L ^ (2 : ℕ) * L ^ (2 - δ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hL]
    congr 1
    ring
  refine hs.trans ?_
  calc
    _ ≤ (257 * T / L) * (2 * H) + (257 * T / L) ^ 2 * K := by
      apply add_le_add
      · exact mul_le_mul hcard' hJcard (Nat.cast_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (by positivity) (by positivity)).mpr hcard') hK
    _ ≤ 514 * H * Y / L ^ (4 - δ) + (66049 * C) * H * Y / L ^ (4 - δ) := by
      apply add_le_add
      · apply (le_div_iff₀ hpos).mpr
        rw [hpowdiag, ← hTY]
        calc
          _ = (514 * H * T) * L ^ (3 - δ) := by field_simp; ring
          _ ≤ (514 * H * T) * T := mul_le_mul_of_nonneg_left ht (by positivity)
          _ = _ := by ring
      · apply le_of_eq
        dsimp [K]
        rw [hpowoff, ← hTY]
        field_simp
        ring
    _ = _ := by ring

/-- LEAF Class MEDIUM. P0088 page 16 display 53, for the lab's unwritten
short interval range. For positive saving exponent A below four thirds,
the rough-count second moment and the pointwise smooth main-term bound
give the full exceptional count with the same exponent A. -/
theorem low_H_exception_count_sub_four_thirds {A B ε : ℝ}
    (_hA : 0 < A) (hAhi : A < 4 / 3) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1 / 8 : ℝ) ≤ H →
      (cntIoc (fun n => InH2 n ∧
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨C, hC, hms⟩ := rough_count_second_moment hB hε hεhi
    (show 0 < 4 - 3 * A by linarith)
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [hms, Task768.subquadratic_exception_sandwich (show A < 2 by linarith) hB hε,
    eventually_gt_atTop (1 : ℝ)] with X hms hsand hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let F := fun n => (roughCount X Y P n : ℝ)
  let T := Real.sqrt Y * L ^ (-A)
  let J := fun H => intervalNumbers X H
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hT : 0 < T / 2 := by positivity
  have hpowers : L ^ (3 * A) = L ^ A * (L ^ A) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  have hTsq : (T / 2) ^ 2 = Y / (4 * (L ^ A) ^ 2) := by
    dsimp [T]
    rw [Real.rpow_neg hL.le, div_pow, mul_pow, Real.sq_sqrt hY.le, inv_pow]
    ring
  intro H hH
  let S := fun n => InH2 n ∧ T / 2 < F n
  have hcard : (cntIoc S X H : ℝ) ≤ (((J H).filter (fun n => T / 2 ≤ |F n|)).card : ℝ) := by
    unfold cntIoc
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [mem_filter] at hn ⊢
    obtain ⟨hr, hx, _, hf⟩ := hn
    exact ⟨mem_filter.mpr ⟨hr, hx⟩, hf.le.trans (le_abs_self _)⟩
  have hcheb := U1534.chebyshev_count (J H) F hT
  have hbound := (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans hcheb
  have hm : (∑ n ∈ J H, F n ^ 2) ≤ C * H * Y / L ^ (3 * A) := by
    simpa only [show (4 : ℝ) - (4 - 3 * A) = 3 * A by ring] using hms H hH
  have he : C * H * Y / L ^ (3 * A) = (4 * C * H / L ^ A) * (T / 2) ^ 2 := by
    rw [hpowers, hTsq]
    field_simp
  have hh : (cntIoc S X H : ℝ) ≤ 4 * C * H / L ^ A :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp ((hbound.trans hm).trans_eq he)
  exact (Nat.cast_le.mpr (hsand H).2).trans hh

/-- LEAF Class EASY. P0088 page 16 display 53 and the finite Chebyshev step from display 33.
For A at least four thirds and any positive loss δ in a four-logarithm
second moment, its resulting factor log X to the power −4 + δ + 2A
eventually exceeds every constant times the requested factor
log X to the power −A. -/
theorem second_moment_log_loss_exceeds_target {A δ : ℝ} (hA : 4 / 3 ≤ A)
    (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ (-A) <
      Real.log X ^ (-(4 - δ - 2 * A)) := by
  have hgap : 0 < 3 * A - 4 + δ := by linarith
  have hlarge := (tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop
  filter_upwards [hlarge.eventually (eventually_gt_atTop C), eventually_gt_atTop (1 : ℝ)]
    with X hC hX
  have hL : 0 < Real.log X := Real.log_pos hX
  change C < Real.log X ^ (3 * A - 4 + δ) at hC
  have h := mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hL (-A))
  rw [← Real.rpow_add hL] at h
  simpa only [show 3 * A - 4 + δ + (-A) = -(4 - δ - 2 * A) by ring] using h

/-- LEAF Class EASY. P0088 page 4 display 12.
Summing the sum of L on each subset of a finite set times its weight product gives the total
weight times the sum of L at each member multiplied by w divided by 1+w. The weights are
nonnegative. -/
theorem weighted_powerset_sum {ι : Type*} (P : Finset ι) (w L : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ s ∈ P.powerset, (∑ p ∈ s, L p) * ∏ p ∈ s, w p) =
      (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P, L p * w p / (1 + w p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha hP =>
    have hinj : Set.InjOn (insert a) (P.powerset : Set (Finset ι)) := by
      intro t ht u hu h
      have ht' := notMem_of_mem_powerset_of_notMem ht ha
      have hu' := notMem_of_mem_powerset_of_notMem hu ha
      simpa [erase_insert ht', erase_insert hu'] using congrArg (fun s : Finset ι => s.erase a) h
    have hd : Disjoint P.powerset (P.powerset.image (insert a)) := by
      apply disjoint_left.mpr
      intro s hs hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact notMem_of_mem_powerset_of_notMem hs ha (mem_insert_self _ _)
    let J := ∑ s ∈ P.powerset, (∑ p ∈ s, L p) * ∏ p ∈ s, w p
    let G := ∏ p ∈ P, (1 + w p)
    let E := ∑ p ∈ P, L p * w p / (1 + w p)
    have himage :
        (∑ s ∈ P.powerset.image (insert a), (∑ p ∈ s, L p) * ∏ p ∈ s, w p) =
          L a * w a * G + w a * J := by
      rw [sum_image hinj]
      calc
        _ = ∑ s ∈ P.powerset,
            ((L a * w a) * (∏ p ∈ s, w p) + w a * ((∑ p ∈ s, L p) * ∏ p ∈ s, w p)) := by
          refine sum_congr rfl (fun s hs => ?_)
          have hna := notMem_of_mem_powerset_of_notMem hs ha
          rw [sum_insert hna, prod_insert hna]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add]
    rw [powerset_insert, sum_union hd, himage]
    change J + (L a * w a * G + w a * J) = _
    rw [prod_insert ha, sum_insert ha]
    change J + (L a * w a * G + w a * J) =
      (1 + w a) * G * (L a * w a / (1 + w a) + E)
    have hGE : J = G * E := hP
    rw [hGE]
    field_simp [show 1 + w a ≠ 0 by linarith [hw a]]
    ring

/-- LEAF Class EASY. P0088 page 4 display 12.
At least half the mass of the weighted subsets has prime product at most Q if the weighted mean
log of that product is at most half log Q. Only the positivity of the indexing naturals and
nonnegative weights enter. -/
theorem weighted_powerset_short_mass (P : Finset ℕ) (w : ℕ → ℝ) (Q : ℝ)
    (hQ : 1 < Q) (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p)
    (hbudget : (∑ p ∈ P, Real.log p * w p / (1 + w p)) ≤ Real.log Q / 2) :
    (∏ p ∈ P, (1 + w p)) / 2 ≤
      ∑ s ∈ P.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Q), ∏ p ∈ s, w p := by
  classical
  let V := fun s : Finset ℕ => ∏ p ∈ s, w p
  let good := P.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Q)
  let bad := P.powerset.filter (fun s => ¬ ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Q)
  let G := ∏ p ∈ P, (1 + w p)
  have hsplit : (∑ s ∈ good, V s) + ∑ s ∈ bad, V s = G := by
    dsimp only [good, bad, V, G]
    rw [sum_filter_add_sum_filter_not, prod_one_add]
  have htail :
      (∑ s ∈ bad, V s) * Real.log Q ≤
        ∑ s ∈ P.powerset, (∑ p ∈ s, Real.log p) * V s := by
    rw [sum_mul]
    refine (sum_le_sum (g := fun s : Finset ℕ => (∑ p ∈ s, Real.log p) * V s) ?_).trans ?_
    · intro s hs
      have hprod := (mem_filter.mp hs).2
      have hsub := mem_powerset.mp (mem_filter.mp hs).1
      have hlog : Real.log Q ≤ ∑ p ∈ s, Real.log p := by
        have h := Real.log_le_log (by linarith : 0 < Q) (le_of_lt (not_le.mp hprod))
        rw [Nat.cast_prod, Real.log_prod (fun p hp' => by
          exact_mod_cast (hp p (hsub hp')).ne')] at h
        exact h
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hlog (prod_nonneg (fun p _ => hw p))
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs _
      have hsub := mem_powerset.mp hs
      exact mul_nonneg (sum_nonneg fun p hp' =>
        Real.log_nonneg (by exact_mod_cast hp p (hsub hp'))) (prod_nonneg fun p _ => hw p)
  have hG : 0 ≤ G := prod_nonneg fun p _ => by linarith [hw p]
  have hh : (∑ s ∈ bad, V s) * Real.log Q ≤ G * (Real.log Q / 2) := by
    calc
      _ ≤ _ := htail
      _ = G * ∑ p ∈ P, Real.log p * w p / (1 + w p) := weighted_powerset_sum P w _ hw
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hG
  have hsmall : ∑ s ∈ bad, V s ≤ G / 2 := by
    apply (mul_le_mul_iff_left₀ (Real.log_pos hQ)).mp
    linarith
  linarith

/-- LEAF Class MEDIUM. P0088 page 4 display 12.
Montgomery's squarefree divisor sum through Q contains at least half the product of the local
factors over P when the average log cost is at most half log Q. -/
theorem montgomery_weight_ge_truncated_product (B : ℕ → Finset ℕ) (P : Finset ℕ)
    {Q : ℕ} (hQ : 1 < Q) (hprime : ∀ p ∈ P, p.Prime)
    (hB : ∀ p, p.Prime → (B p).card < p)
    (hbudget :
      (∑ p ∈ P, Real.log p * (B p).card / p) ≤ Real.log Q / 2) :
    (∏ p ∈ P, (1 + ((B p).card : ℝ) / (p - (B p).card))) / 2 ≤
      ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q := by
  classical
  let w := fun p : ℕ => if hp : (B p).card < p then ((B p).card : ℝ) / (p - (B p).card) else 0
  have hw : ∀ p, 0 ≤ w p := by
    intro p
    dsimp [w]
    split_ifs with hp
    · exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hp.le))
    · exact le_rfl
  have hw_eq {p : ℕ} (hp : p ∈ P) :
      w p = ((B p).card : ℝ) / (p - (B p).card) := by
    simp [w, hB p (hprime p hp)]
  have hbudget' :
      (∑ p ∈ P, Real.log p * w p / (1 + w p)) ≤ Real.log Q / 2 := by
    refine le_trans (le_of_eq (sum_congr rfl (fun p hp => ?_))) hbudget
    rw [hw_eq hp]
    have hpp : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    have hpb : (0 : ℝ) < p - (B p).card := sub_pos.mpr (by exact_mod_cast hB p (hprime p hp))
    have hsum : 1 + ((B p).card : ℝ) / (p - (B p).card) =
        (p : ℝ) / (p - (B p).card) := by field_simp; ring
    rw [hsum]
    field_simp
  have hsmall := weighted_powerset_short_mass P w Q (by exact_mod_cast hQ)
    (fun p hp => (hprime p hp).pos) hw hbudget'
  refine (le_of_eq ?_).trans (hsmall.trans ?_)
  · congr 1
    exact prod_congr rfl fun p hp => by rw [hw_eq hp]
  · let good := P.powerset.filter (fun s => ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Q)
    let prodNat := fun s : Finset ℕ => ∏ p ∈ s, p
    change (∑ s ∈ good, ∏ p ∈ s, w p) ≤ _
    have hsub {s : Finset ℕ} (hs : s ∈ good) : s ⊆ P :=
      mem_powerset.mp (mem_filter.mp hs).1
    have hfactors {s : Finset ℕ} (hs : s ∈ good) : (prodNat s).primeFactors = s :=
      Nat.primeFactors_prod (fun p hp => hprime p (hsub hs hp))
    have himage : good.image prodNat ⊆ (Icc 1 Q).filter Squarefree := by
      intro n hn
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
      have hpos : 0 < prodNat s := prod_pos fun p hp => (hprime p (hsub hs hp)).pos
      have hle : prodNat s ≤ Q := by exact_mod_cast (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩,
        LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree s
          (fun p hp => hprime p (hsub hs hp))⟩
    calc
      _ = ∑ s ∈ good, hW B (prodNat s) := by
        refine sum_congr rfl (fun s hs => ?_)
        rw [hW, hfactors hs]
        exact prod_congr rfl fun p hp => hw_eq (hsub hs hp)
      _ = ∑ q ∈ good.image prodNat, hW B q := by
        symm
        apply sum_image
        intro s hs t ht heq
        rw [← hfactors hs, heq, hfactors ht]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg himage ?_
        intro n _ _
        exact prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast (hB p (Nat.prime_of_mem_primeFactors hp)).le))

/-- LEAF Class MEDIUM. P0088 page 4 display 12.
The Montgomery divisor sum is at least half the k-th power of log z divided by D over φ of D.
The sieve has k forbidden residues at primes outside D and at most k at the others. The cutoff
satisfies k times log z plus seven at most half log Q, with the seven inside the factor
multiplied by k. -/
theorem montgomery_weight_ge_log_power (B : ℕ → Finset ℕ) {Q k D : ℕ}
    (hQ : 1 < Q) (hD : 0 < D)
    (hB : ∀ p, p.Prime → (B p).card < p)
    (hcard : ∀ p, p.Prime → (B p).card ≤ k)
    (hgood : ∀ p, p.Prime → ¬p ∣ D → (B p).card = k)
    {z : ℝ} (hz : 2 ≤ z) (hlog : (k : ℝ) * (Real.log z + 7) ≤ Real.log Q / 2) :
    (Real.log z / ((D : ℝ) / D.totient)) ^ k / 2 ≤
      ∑ q ∈ (Icc 1 Q).filter Squarefree, hW B q := by
  classical
  let T := Nat.primesLE ⌊z⌋₊
  let P := T.filter (fun p => ¬p ∣ D)
  let f := fun p : ℕ => (1 - (1 : ℝ) / p)⁻¹
  have hTprime {p : ℕ} (hp : p ∈ T) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hPprime {p : ℕ} (hp : p ∈ P) : p.Prime := hTprime (mem_filter.mp hp).1
  have hlocal {p : ℕ} (hp : p.Prime) : 0 < 1 - (1 : ℝ) / p := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp' |>.trans_eq (by norm_num))
  have hf1 {p : ℕ} (hp : p.Prime) : 1 ≤ f p := by
    dsimp [f]
    rw [le_inv_comm₀ one_pos (hlocal hp), inv_one]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    linarith [one_div_pos.mpr hp']
  have hbudget :
      (∑ p ∈ P, Real.log p * (B p).card / p) ≤ Real.log Q / 2 := by
    calc
      _ ≤ ∑ p ∈ P, (k : ℝ) * (Real.log p / p) := by
        refine sum_le_sum (fun p hp => ?_)
        rw [mul_comm (Real.log (p : ℝ)), mul_div_assoc]
        have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hPprime hp).one_lt.le
        have hc : ((B p).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard p (hPprime hp)
        exact mul_le_mul_of_nonneg_right hc
          (div_nonneg (Real.log_nonneg hp') (zero_le_one.trans hp'))
      _ ≤ ∑ p ∈ T, (k : ℝ) * (Real.log p / p) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
        have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hTprime hp).one_lt.le
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg hp') (zero_le_one.trans hp'))
      _ = (k : ℝ) * LeanLab.PNTSieve.Mertens.C ⌊z⌋₊ := by
        rw [LeanLab.PNTSieve.Mertens.C_eq, mul_sum]
      _ ≤ (k : ℝ) * (Real.log z + 7) := by
        have hN : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hN' : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (show 0 < ⌊z⌋₊ by omega)
        have h := LeanLab.PNTSieve.Mertens.C_le _ hN
        have hlogN := Real.log_le_log hN' (Nat.floor_le (by linarith : 0 ≤ z))
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := hlog
  have hweight := montgomery_weight_ge_truncated_product B P hQ (fun _ => hPprime) hB hbudget
  refine (div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2)).trans hweight
  have hlogT : Real.log z ≤ ∏ p ∈ T, f p := by
    have h := Task129s.mertens_prod_upper hz
    have hprod : 0 < ∏ p ∈ T, (1 - (1 : ℝ) / p) := prod_pos fun p hp => hlocal (hTprime hp)
    rw [show (∏ p ∈ T, f p) = (∏ p ∈ T, (1 - (1 : ℝ) / p))⁻¹ from prod_inv_distrib _]
    exact (le_inv_comm₀ (Real.log_pos (by linarith)) hprod).mpr (by simpa [one_div] using h)
  have hbad :
      (∏ p ∈ T.filter (fun p => ¬¬p ∣ D), f p) ≤ (D : ℝ) / D.totient := by
    have hsubset : T.filter (fun p => ¬¬p ∣ D) ⊆ D.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hTprime (mem_filter.mp hp).1,
        not_not.mp (mem_filter.mp hp).2, hD.ne'⟩
    refine (prod_le_prod_of_subset_of_one_le₀ hsubset
      (fun p hp => zero_le_one.trans (hf1 (hTprime (mem_filter.mp hp).1)))
      (fun p hp _ => hf1 (Nat.prime_of_mem_primeFactors hp))).trans (le_of_eq ?_)
    have heuler := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors D)
    push_cast at heuler
    have hprod : 0 < ∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / p) :=
      prod_pos fun p hp => hlocal (Nat.prime_of_mem_primeFactors hp)
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [show (∏ p ∈ D.primeFactors, f p) = (∏ p ∈ D.primeFactors, (1 - (1 : ℝ) / p))⁻¹
      from prod_inv_distrib _]
    simp only [one_div] at hprod ⊢
    rw [heuler]
    field_simp [hD', hprod.ne']
  have hratio : Real.log z / ((D : ℝ) / D.totient) ≤ ∏ p ∈ P, f p := by
    have hr : 0 < (D : ℝ) / D.totient :=
      div_pos (by exact_mod_cast hD) (by exact_mod_cast Nat.totient_pos.mpr hD)
    apply (div_le_iff₀ hr).mpr
    have hsplit := prod_filter_mul_prod_filter_not T (fun p => ¬p ∣ D) f
    exact hlogT.trans (hsplit ▸ mul_le_mul_of_nonneg_left hbad
      (prod_nonneg fun p hp => (zero_le_one.trans (hf1 (hPprime hp)))))
  calc
    _ ≤ (∏ p ∈ P, f p) ^ k := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)) hratio _
    _ = ∏ p ∈ P, (f p) ^ k := prod_pow _ _ _ |>.symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun p hp => pow_nonneg (zero_le_one.trans (hf1 (hPprime hp))) _) ?_
      intro p hp
      have hp' := hPprime hp
      have hh : (B p).card = k := hgood p hp' (mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
      have hkp : (k : ℝ) < p := by exact_mod_cast (hh ▸ hB p hp')
      have hpositive : 0 < 1 - (k : ℝ) / p := by
        exact sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by simpa only [one_mul] using hkp))
      have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - (1 : ℝ) / p
          from (by linarith [hlocal hp'])) k
      have hbern' : 1 - (k : ℝ) / p ≤ (1 - (1 : ℝ) / p) ^ k := by
        convert hbern using 1; ring
      rw [hh, show 1 + (k : ℝ) / (p - k) = (1 - (k : ℝ) / p)⁻¹ by
        field_simp [(sub_pos.mpr hkp).ne', hp0.ne']; ring]
      dsimp [f]
      rw [inv_pow]
      exact inv_anti₀ hpositive hbern'

/-- LEAF Class MEDIUM. P0088 page 4 display 12 and page 16 display 53.
A tuple of prime shifts in an interval of length N has count at most Q plus 2 times the k-th
power of D over φ of D times N+2Q² divided by log z to the k-th power. The modulus D is
divisible by every positive difference and every prime at most the number k of shifts. -/
theorem translated_prime_tuple_upper {M N Q D : ℕ} (hQ : 1 < Q) (hD : 0 < D)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≤ M)
    (hsmall : ∀ p, p.Prime → p ≤ U.card → p ∣ D)
    (hdiff : ∀ u ∈ U, ∀ v ∈ U, u < v → v - u ∣ D)
    {z : ℝ} (hz : 2 ≤ z)
    (hlog : (U.card : ℝ) * (Real.log z + 7) ≤ Real.log Q / 2) :
    (((Ioc M (M + N)).filter (fun n => ∀ u ∈ U, (n - u).Prime)).card : ℝ) ≤
      Q + 2 * ((D : ℝ) / D.totient) ^ U.card *
        (N + 2 * (Q : ℝ) ^ 2) / Real.log z ^ U.card := by
  classical
  let S := (Ioc M (M + N)).filter (fun n => ∀ u ∈ U, (n - u).Prime)
  let T := S.filter (fun n => M + Q < n)
  let E := S.filter (fun n => ¬M + Q < n)
  let B := fun p : ℕ => if p ∣ D then ∅ else U.image fun u => u % p
  have hsum : S.card = T.card + E.card := (card_filter_add_card_filter_not _).symm
  have hE : E.card ≤ Q := by
    calc
      _ ≤ (Ioc M (M + Q)).card := by
        apply card_le_card
        intro n hn
        obtain ⟨hn, hq⟩ := mem_filter.mp hn
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1, not_lt.mp hq⟩
      _ = _ := by rw [Nat.card_Ioc]; omega
  have hBg (p : ℕ) (hp : p.Prime) (hpd : ¬p ∣ D) : (B p).card = U.card := by
    rw [show B p = U.image (fun u => u % p) by simp [B, hpd]]
    apply card_image_of_injOn
    intro u hu v hv he
    rcases lt_trichotomy u v with h | rfl | h
    · exact (hpd (dvd_trans ((Nat.modEq_iff_dvd' h.le).mp he) (hdiff u hu v hv h))).elim
    · rfl
    · exact (hpd (dvd_trans ((Nat.modEq_iff_dvd' h.le).mp he.symm) (hdiff v hv u hu h))).elim
  have hBc (p : ℕ) (hp : p.Prime) : (B p).card < p := by
    by_cases hpd : p ∣ D
    · simpa [B, hpd] using hp.pos
    · rw [hBg p hp hpd]
      exact lt_of_not_ge fun h => hpd (hsmall p hp h)
  have hBk (p : ℕ) (hp : p.Prime) : (B p).card ≤ U.card := by
    by_cases hpd : p ∣ D
    · simp [B, hpd]
    · exact (hBg p hp hpd).le
  have hBr (p : ℕ) (hp : p.Prime) : B p ⊆ range p := by
    by_cases hpd : p ∣ D
    · simp [B, hpd]
    · intro b hb
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (by simpa only [B, ite_eq_right hpd] using hb)
      exact mem_range.mpr (Nat.mod_lt u hp.pos)
  let A := T.image (fun n : ℕ => (n : ℤ))
  have hAcard : A.card = T.card := card_image_of_injective _ Nat.cast_injective
  have hA : A ⊆ Ioc (M : ℤ) (M + N) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_Ioc.mpr ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  have hAB (p : ℕ) (hp : p.Prime) (hpQ : p ≤ Q) (n : ℤ) (hn : n ∈ A) :
      (n % (p : ℤ)).toNat ∉ B p := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hmS, hmQ⟩ := mem_filter.mp hm
    have hmpr := (mem_filter.mp hmS).2
    by_cases hpd : p ∣ D
    · simp [B, hpd]
    rw [← Int.natCast_mod, Int.toNat_natCast]
    simp only [B, ite_eq_right hpd]
    intro he
    obtain ⟨u, hu, he⟩ := mem_image.mp he
    have hM := hU u hu
    have hd := (Nat.modEq_iff_dvd' (by omega : u ≤ m)).mp he
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hmpr u hu)).mp hd
    omega
  have hbound := montgomery_sieve (by omega : 1 ≤ Q) M N A hA B
    (fun p hp => ⟨hBr p hp, hBc p hp⟩) hAB
  rw [hAcard] at hbound
  have hmain := montgomery_weight_ge_log_power B hQ hD hBc hBk hBg hz hlog
  have hD' : 0 < (D : ℝ) / D.totient :=
    div_pos (by exact_mod_cast hD) (by exact_mod_cast Nat.totient_pos.mpr hD)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hT : (T.card : ℝ) ≤ 2 * ((D : ℝ) / D.totient) ^ U.card *
      (N + 2 * (Q : ℝ) ^ 2) / Real.log z ^ U.card := by
    have h := (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg T.card)).trans hbound
    rw [div_pow] at h
    apply (le_div_iff₀ (pow_pos hlogz _)).mpr
    have hrew : (T.card : ℝ) * (Real.log z ^ U.card / ((D : ℝ) / D.totient) ^ U.card / 2) =
        (T.card : ℝ) * Real.log z ^ U.card / (2 * ((D : ℝ) / D.totient) ^ U.card) := by ring
    rw [hrew] at h
    have hfinal := (div_le_iff₀ (show 0 < 2 * ((D : ℝ) / D.totient) ^ U.card by positivity)).mp h
    linarith
  change (S.card : ℝ) ≤ _
  rw [hsum, Nat.cast_add]
  have hE' : (E.card : ℝ) ≤ Q := by exact_mod_cast hE
  linarith

/-- LEAF Class EASY. P0088 page 4 display 12.
The positive shift modulus formed from k factorial and all positive pair differences is at most
k factorial times X to the k squared power when the k shifts lie below X. It is divisible by
each positive difference and each prime at most k. -/
theorem prime_tuple_modulus {k : ℕ} (U : Finset ℕ) (hU : U.card = k)
    {X : ℝ} (hX : 1 ≤ X) (hUX : ∀ u ∈ U, (u : ℝ) ≤ X) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ k.factorial * X ^ (k * k) ∧
      (∀ p, p.Prime → p ≤ k → p ∣ D) ∧
      (∀ u ∈ U, ∀ v ∈ U, u < v → v - u ∣ D) := by
  let e := fun u v : ℕ => if u < v then v - u else 1
  let D := k.factorial * ∏ u ∈ U, ∏ v ∈ U, e u v
  have hepos (u v : ℕ) : 0 < e u v := by dsimp [e]; split_ifs <;> omega
  refine ⟨D, mul_pos (Nat.factorial_pos _) (prod_pos fun u _ => prod_pos fun v _ => hepos u v),
    ?_, ?_, ?_⟩
  · dsimp only [D]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∏ _u ∈ U, ∏ _v ∈ U, X := by
        refine prod_le_prod₀ (fun u _ => prod_nonneg fun v _ => Nat.cast_nonneg _) ?_
        intro u _
        refine prod_le_prod₀ (fun v _ => Nat.cast_nonneg _) ?_
        intro v hv
        dsimp [e]
        split_ifs
        · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hUX v hv)
        · simpa using hX
      _ = _ := by simp only [prod_const, hU, ← pow_mul]
  · intro p hp hpk
    exact dvd_trans (Nat.dvd_factorial hp.pos hpk) (dvd_mul_right _ _)
  · intro u hu v hv huv
    have he := dvd_prod_of_mem (e u) hv
    simp only [e, ite_eq_left huv] at he
    exact dvd_trans he (dvd_trans (dvd_prod_of_mem (fun t => ∏ s ∈ U, e t s) hu) (dvd_mul_left _ _))

/-- LEAF Class MEDIUM. P0088 page 16 display 53.
For any fixed natural k and a and positive K and δ, the k-th power of D over φ of D is bounded
by C times log X to the power δ uniformly for positive D at most K X to the power a. -/
theorem totient_ratio_power_log_slack {k a : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, 0 < D → (D : ℝ) ≤ K * X ^ a →
      ((D : ℝ) / D.totient) ^ k ≤ C * Real.log X ^ δ := by
  let n := k + 1
  let η := δ / (n : ℝ)
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hη : 0 < η := div_pos hδ hn
  obtain ⟨C, hC, hratio⟩ := squared_totient_ratio_log_slack hη
  let b := (a : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let L0 := max (C * b ^ η) 1
  have hL0 : 1 ≤ L0 := le_max_right _ _
  have hratio' := (tendsto_rpow_atTop hb).eventually hratio
  have hC0 : 0 < L0 ^ n := pow_pos (zero_lt_one.trans_le hL0) _
  refine ⟨L0 ^ n, hC0, ?_⟩
  filter_upwards [hratio', eventually_ge_atTop (max K (Real.exp 1))] with X hratioX hX D hD hDX
  have hXK : K ≤ X := (le_max_left _ _).trans hX
  have hXL : 1 ≤ Real.log X := by
    have hE := (le_max_right K (Real.exp 1)).trans hX
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hE)).mpr hE
  have hXpos : 0 < X := hK.trans_le hXK
  have hL : 0 < Real.log X := zero_lt_one.trans_le hXL
  have hW : 1 ≤ Real.log X ^ η := Real.one_le_rpow hXL hη.le
  have hDcap : (D : ℝ) ≤ 2 * X ^ b := by
    calc
      _ ≤ K * X ^ a := hDX
      _ ≤ X * X ^ a := mul_le_mul_of_nonneg_right hXK (by positivity)
      _ = X ^ b := by
        dsimp [b]
        rw [Real.rpow_add hXpos, Real.rpow_natCast, Real.rpow_one, mul_comm]
      _ ≤ _ := by nlinarith [Real.rpow_nonneg hXpos.le b]
  have hD2 : ((D : ℝ) / D.totient) ^ 2 ≤ L0 * Real.log X ^ η := by
    by_cases hD1 : D = 1
    · subst D
      simpa using (one_le_mul_of_one_le_of_one_le hL0 hW)
    · have hDn : 2 ≤ D := by omega
      calc
        _ ≤ C * Real.log (X ^ b) ^ η := hratioX D hDn hDcap
        _ = (C * b ^ η) * Real.log X ^ η := by
          rw [Real.log_rpow hXpos, Real.mul_rpow hb.le hL.le, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL.le _)
  have hr0 : 0 ≤ (D : ℝ) / D.totient := by positivity
  have hmax : max ((D : ℝ) / D.totient) 1 ≤ L0 * Real.log X ^ η := by
    have hR : 1 ≤ L0 * Real.log X ^ η := one_le_mul_of_one_le_of_one_le hL0 hW
    refine max_le ?_ hR
    by_cases hr1 : (D : ℝ) / D.totient ≤ 1
    · exact hr1.trans hR
    · have hr1' := (le_of_not_ge hr1)
      exact (le_self_pow₀ hr1' (by norm_num : 2 ≠ 0)).trans hD2
  calc
    _ ≤ (max ((D : ℝ) / D.totient) 1) ^ k := pow_le_pow_left₀ hr0 (le_max_left _ _) _
    _ ≤ (max ((D : ℝ) / D.totient) 1) ^ n :=
      pow_le_pow_right₀ (le_max_right _ _) (by dsimp [n]; omega)
    _ ≤ (L0 * Real.log X ^ η) ^ n := pow_le_pow_left₀ (by positivity) hmax _
    _ = L0 ^ n * Real.log X ^ δ := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      have : η * (n : ℝ) = δ := by dsimp [η]; field_simp [hn.ne']
      rw [this]

/-- LEAF Class MEDIUM. P0088 page 4 display 12 and page 16 display 53.
Any fixed positive number k of distinct shifts bounded by X and by the left endpoint M has
simultaneous prime count at most C H divided by log X to the power k−δ in an interval of length
at most 2H. It holds for H at least X to the one eighth and any fixed positive δ. -/
theorem translated_prime_tuple_log_upper {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1/8 : ℝ) ≤ H →
      ∀ M N : ℕ, (N : ℝ) ≤ 2 * H → ∀ U : Finset ℕ, U.card = k →
        (∀ u ∈ U, u ≤ M) → (∀ u ∈ U, (u : ℝ) ≤ X) →
        (((Ioc M (M + N)).filter (fun n => ∀ u ∈ U, (n - u).Prime)).card : ℝ) ≤
          C * H / Real.log X ^ ((k : ℝ) - δ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let c := (256 : ℝ) * k
  have hc : 0 < c := by positivity
  let ρ := c⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hc
  have hkr : (k : ℝ) * ρ = 1 / 256 := by dsimp [c, ρ]; field_simp
  obtain ⟨C, hC, hratio⟩ := totient_ratio_power_log_slack (k := k) (a := k*k)
    hδ (show (0 : ℝ) < k.factorial by exact_mod_cast Nat.factorial_pos k)
  refine ⟨1 + 8 * C * c ^ k, by positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 3/32)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hratio, hsmall,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually (eventually_ge_atTop (4 : ℝ)),
    (tendsto_rpow_atTop hρ).eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1792 * (k : ℝ))),
    eventually_gt_atTop (1 : ℝ)] with X hratio hsmall hroot hz hlarge hX
  let L := Real.log X
  let Q := ⌊X ^ (1/32 : ℝ)⌋₊
  let z := X ^ ρ
  have hX0 := zero_lt_one.trans hX
  have hL := Real.log_pos hX
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL1 : 1 ≤ L := by change 1792 * (k : ℝ) ≤ L at hlarge; linarith
  have hQ4 : 4 ≤ Q := Nat.le_floor hroot
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ4
  have hQle : (Q : ℝ) ≤ X ^ (1/32 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  have hQlog : L / 64 ≤ Real.log Q := by
    have hpow : X ^ (1/32 : ℝ) ≤ 2 * (Q : ℝ) := by
      have h := Nat.lt_floor_add_one (X ^ (1/32 : ℝ))
      change _ < (Q : ℝ) + 1 at h
      linarith
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hpow
    rw [Real.log_rpow hX0, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by linarith : (Q : ℝ) ≠ 0)] at h
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ Q)
    change (1/32 : ℝ) * L ≤ _ at h
    linarith
  have hzlog : Real.log z = ρ * L := Real.log_rpow hX0 ρ
  have hbudget : (k : ℝ) * (Real.log z + 7) ≤ Real.log Q / 2 := by
    change 1792 * (k : ℝ) ≤ L at hlarge
    rw [hzlog, mul_add, ← mul_assoc, hkr]
    linarith
  have hsmall' : L ^ k ≤ X ^ (3/32 : ℝ) := by
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL.le k),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hsmall
    exact hsmall
  intro H hH M N hN U hU hUM hUX
  let W := L ^ δ
  have hW : 1 ≤ W := Real.one_le_rpow hL1 hδ.le
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hX0.le _).trans hH
  have hQsmall : (Q : ℝ) ≤ H / L ^ k := by
    apply (le_div_iff₀ (pow_pos hL _)).mpr
    calc
      _ ≤ X ^ (1/32 : ℝ) * X ^ (3/32 : ℝ) :=
        mul_le_mul hQle hsmall' (pow_nonneg hL.le _) (by positivity)
      _ = X ^ (1/8 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ H := hH
  have hQ2 : (Q : ℝ) ^ 2 ≤ H := by
    calc
      _ ≤ (X ^ (1/32 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQle 2
      _ = X ^ (1/16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      _ ≤ X ^ (1/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
      _ ≤ H := hH
  obtain ⟨D, hD, hDC, hDp, hDd⟩ := prime_tuple_modulus U hU hX.le hUX
  have hraw := translated_prime_tuple_upper (M := M) (N := N) (D := D) (Q := Q)
    (by omega) hD U hUM (by simpa [hU] using hDp) hDd hz (by simpa [hU] using hbudget)
  rw [hU] at hraw
  refine hraw.trans ?_
  have hpow : L ^ ((k : ℝ) - δ) * W = L ^ k := by
    dsimp only [W]
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_natCast]
  have hreplace : Real.log z ^ k = L ^ k / c ^ k := by
    rw [hzlog, mul_pow]
    simp only [ρ, inv_pow, div_eq_mul_inv]
    ring
  have hW0 : 0 < W := Real.rpow_pos_of_pos hL _
  rw [hreplace]
  calc
    _ ≤ H * W / L ^ k + 2 * (C * W) * (4 * H) / (L ^ k / c ^ k) := by
      apply add_le_add
      · exact hQsmall.trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hH0 hW) (pow_nonneg hL.le _))
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hratio D hD hDC) (by norm_num)
        · linarith
        · positivity
        · positivity
    _ = (1 + 8 * C * c ^ k) * H / L ^ ((k : ℝ) - δ) := by
      rw [← hpow]
      field_simp [(pow_pos hc k).ne', hW0.ne']
      ring

/-- LEAF Class EASY. P0088 page 4 display 12 and page 16 display 53.
If the count of common prime complements for each k-subset of rough roots is at most K, then the
sum of the binomial coefficients of the rough representation counts is at most the root count to
power k times K. -/
theorem rough_choose_moment_of_prime_tuples {k : ℕ} (X Y P H : ℝ) (R : Finset ℕ)
    (K : ℝ) (hK : 0 ≤ K) (hR : ∀ v ∈ roughPairs X Y P, v.2 ∈ R)
    (htuple : ∀ S ∈ R.powersetCard k,
      (((intervalNumbers X H).filter (fun n => ∀ m ∈ S, (n - m ^ 2).Prime)).card : ℝ) ≤ K) :
    (∑ n ∈ intervalNumbers X H, ((roughCount X Y P n).choose k : ℝ)) ≤
      (R.card : ℝ) ^ k * K := by
  let J := intervalNumbers X H
  let F := fun n : ℕ => R.filter (fun m => (n - m ^ 2).Prime)
  have hc (n : ℕ) : roughCount X Y P n ≤ (F n).card := by
    rw [roughCount_eq_fiber_card]
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨hv, he⟩ := mem_filter.mp hv
      have hp := (mem_filter.mp hv).2.2.2.2.2.1
      exact mem_filter.mpr ⟨hR v hv, by simpa [← he] using hp⟩
    · intro v hv w hw he
      have h1 := (mem_filter.mp hv).2
      have h2 := (mem_filter.mp hw).2
      apply Prod.ext _ he
      rw [he] at h1
      omega
  have hf (n : ℕ) : (F n).powersetCard k =
      (R.powersetCard k).filter (fun S => ∀ m ∈ S, (n - m ^ 2).Prime) := by
    ext S
    simp only [mem_powersetCard, mem_filter, F]
    constructor
    · rintro ⟨h, hk⟩
      exact ⟨⟨fun m hm => (mem_filter.mp (h hm)).1, hk⟩, fun m hm => (mem_filter.mp (h hm)).2⟩
    · rintro ⟨⟨h, hk⟩, hp⟩
      exact ⟨fun m hm => mem_filter.mpr ⟨h hm, hp m hm⟩, hk⟩
  let f := fun (n : ℕ) (S : Finset ℕ) => if ∀ m ∈ S, (n - m ^ 2).Prime then (1 : ℝ) else 0
  calc
    _ ≤ ∑ n ∈ J, (((F n).card.choose k : ℕ) : ℝ) :=
      sum_le_sum fun n _ => Nat.cast_le.mpr (Nat.choose_le_choose _ (hc n))
    _ = ∑ n ∈ J, ∑ S ∈ R.powersetCard k, f n S := by
      refine sum_congr rfl (fun n _ => ?_)
      rw [← card_powersetCard, hf, ← sum_filter]
      simp
    _ = ∑ S ∈ R.powersetCard k, ∑ n ∈ J, f n S := sum_comm
    _ ≤ ∑ S ∈ R.powersetCard k, K := by
      refine sum_le_sum (fun S hS => ?_)
      dsimp [f]
      rw [← sum_filter]
      simpa using htuple S hS
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      apply mul_le_mul_of_nonneg_right _ hK
      exact_mod_cast Nat.choose_le_pow R.card k

/-- LEAF Class MEDIUM. P0088 page 4 display 12 and page 16 display 53.
The k-th binomial moment of the rough count is at most C H times the k-th power of square root Y
divided by log X to the power 2k−δ. The parameters satisfy k positive, B positive, 0 < ε ≤ 5/6,
δ positive and H at least X to the one eighth. -/
theorem rough_count_choose_moment {k : ℕ} (hk : 0 < k) {B ε δ : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1 / 8 : ℝ) ≤ H →
      (∑ n ∈ intervalNumbers X H,
        ((roughCount X (windowY X ε) (Real.log X ^ B) n).choose k : ℝ)) ≤
          C * H * (Real.sqrt (windowY X ε)) ^ k / Real.log X ^ (2 * (k : ℝ) - δ) := by
  obtain ⟨C, hC, htuples⟩ := translated_prime_tuple_log_upper hk hδ
  refine ⟨257 ^ k * C, by positivity, ?_⟩
  filter_upwards [htuples, rough_square_support_card hB hε,
    eventually_gt_atTop (1 : ℝ)] with X htuples hcard hX
  let Y := windowY X ε
  let L := Real.log X
  let T := Real.sqrt Y
  let P := L ^ B
  let R := (squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
    Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))
  let M := ⌊X⌋₊
  have hX0 := zero_lt_one.trans hX
  have hL := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hYX : Y ≤ X := by
    change X ^ (7/12 + ε/2) ≤ X
    calc X ^ (7/12 + ε/2) ≤ X ^ (1 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
      _ = X := Real.rpow_one X
  have hR (m : ℕ) (hm : m ∈ R) : m ^ 2 ≤ M := by
    have hmem := (mem_filter.mp (mem_filter.mp hm).1).2.2
    change (m : ℝ) < T at hmem
    apply Nat.le_floor
    calc ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmem.le _
      _ = Y := Real.sq_sqrt hY.le
      _ ≤ X := hYX
  intro H hH
  let N := ⌊X + H⌋₊ - M
  let K := C * H / L ^ ((k : ℝ) - δ)
  have hH1 : 1 ≤ H := (Real.one_le_rpow hX.le (by norm_num)).trans hH
  have hH0 : 0 ≤ H := by linarith
  have hK : 0 ≤ K := by positivity
  have hJ : intervalNumbers X H = Ioc M (M + N) := by
    dsimp [N, M]
    rw [Task556b.intervalNumbers_eq_Ioc hX0.le, Nat.add_sub_of_le (Nat.floor_le_floor (by linarith))]
  have hJcard : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hX0.le]
    exact Task506aTask271a.interval_card_le hX0.le hH1
  have hN : (N : ℝ) ≤ 2 * H := by
    rw [hJ, Nat.card_Ioc, Nat.add_sub_cancel_left] at hJcard
    exact hJcard
  have htuple (S : Finset ℕ) (hS : S ∈ R.powersetCard k) :
      (((intervalNumbers X H).filter (fun n => ∀ m ∈ S, (n - m ^ 2).Prime)).card : ℝ) ≤ K := by
    obtain ⟨hSR, hSk⟩ := mem_powersetCard.mp hS
    let U := S.image (fun m => m ^ 2)
    have hUk : U.card = k := by
      rw [card_image_of_injective _ (Nat.pow_left_injective (by norm_num : 2 ≠ 0))]
      exact hSk
    have hUM (u : ℕ) (hu : u ∈ U) : u ≤ M := by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hu
      exact hR m (hSR hm)
    have hU (n : ℕ) : (∀ m ∈ S, (n - m ^ 2).Prime) ↔ ∀ u ∈ U, (n - u).Prime := by
      constructor
      · intro h u hu
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hu
        exact h m hm
      · exact fun h m hm => h _ (mem_image_of_mem _ hm)
    simp_rw [hJ, hU]
    exact htuples H hH M N hN U hUk hUM fun u hu =>
      (Nat.cast_le.mpr (hUM u hu)).trans (Nat.floor_le hX0.le)
  have hm := rough_choose_moment_of_prime_tuples X Y P H R K hK
    (fun v hv => by
      simp only [Task556d.roughPairs_eq_product, Finset.product_eq_sprod, mem_product] at hv
      exact hv.2) htuple
  refine hm.trans ?_
  have hpow : L ^ k * L ^ ((k : ℝ) - δ) = L ^ (2 * (k : ℝ) - δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL]
    congr 1
    ring
  calc
    _ ≤ (257 * T / L) ^ k * K := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) hK
    _ = _ := by
      dsimp only [K, T, L] at hpow ⊢
      rw [div_pow, mul_pow, ← hpow]
      ring

/-- LEAF Class EASY. P0088 page 16 display 53.
For natural k and n and real T, n at least T/2 and T at least 4k give T/4 to the k-th power at
most k factorial times n choose k. -/
theorem choose_bound_of_large_count {k n : ℕ} {T : ℝ}
    (hT : 4 * (k : ℝ) ≤ T) (hn : T / 2 ≤ (n : ℝ)) :
    (T / 4) ^ k ≤ (k.factorial : ℝ) * n.choose k := by
  have hn' : (k : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnk : k ≤ n + 1 := by
    exact (Nat.cast_le.mp hn').trans (Nat.le_succ _)
  have hcast : (T / 4) ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnk, Nat.cast_add, Nat.cast_one]
    linarith
  have hlow : 0 ≤ T / 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ (((n + 1 - k : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ hlow hcast _
    _ ≤ (n.descFactorial k : ℝ) := by exact_mod_cast Nat.pow_sub_le_descFactorial n k
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- LEAF Class MEDIUM. P0088 page 16 display 53.
For fixed 0 < A < 2, B positive and 0 < ε ≤ 5/6, at most C H divided by log X to the power A
integers in H2 have error above square root Y divided by log X to the power A. The estimate
holds for H at least X to the one eighth and sufficiently large X. -/
theorem low_H_exception_count_sub_two {A B ε : ℝ}
    (hA : 0 < A) (hAhi : A < 2) (hB : 0 < B) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1 / 8 : ℝ) ≤ H →
      (cntIoc (fun n => InH2 n ∧
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨k, hk⟩ := exists_nat_gt (A / (2 - A))
  have hgap : 0 < 2 - A := by linarith
  have hkA : A < (k : ℝ) * (2 - A) := (div_lt_iff₀ hgap).mp hk
  have hkpos : (0 : ℝ) < k := pos_of_mul_pos_left (hA.trans hkA) hgap.le
  have hk0 : 0 < k := by exact_mod_cast hkpos
  let δ := (k : ℝ) * (2 - A) - A
  have hδ : 0 < δ := sub_pos.mpr hkA
  obtain ⟨C, hC, hms⟩ := rough_count_choose_moment hk0 hB hε hεhi hδ
  let C' := (k.factorial : ℝ) * C * 4 ^ k
  have hC' : 0 < C' := by
    have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    positivity
  refine ⟨C', hC', ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop A
    (by norm_num : (0 : ℝ) < 1/4)).bound (show 0 < 1 / (4 * (k : ℝ)) by positivity)
  filter_upwards [hms, Task768.subquadratic_exception_sandwich hAhi hB hε, hsmall,
    eventually_gt_atTop (1 : ℝ)] with X hms hsand hsmall hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let T := Real.sqrt Y * L ^ (-A)
  let F := fun n => (roughCount X Y P n : ℝ)
  have hL := Real.log_pos hX
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL _
  have hA0 : 0 ≤ L ^ A := hLA.le
  have hXpos := zero_lt_one.trans hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hT : 0 < T / 4 := by positivity
  have hTlarge : 4 * (k : ℝ) ≤ T := by
    have hS : X ^ (1 / 4 : ℝ) ≤ Real.sqrt Y := by
      dsimp [Y, windowY]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
    have hsmall' : L ^ A ≤ Real.sqrt Y / (4 * (k : ℝ)) := by
      rw [Real.norm_of_nonneg hA0, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _),
        one_div_mul_eq_div] at hsmall
      exact hsmall.trans (div_le_div_of_nonneg_right hS (by positivity))
    dsimp [T]
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ hLA).mpr
    have h := (le_div_iff₀ (show 0 < 4 * (k : ℝ) by positivity)).mp hsmall'
    simpa only [mul_comm (L ^ A)] using h
  have hexp : (2 * (k : ℝ) - δ) = A + A * (k : ℝ) := by dsimp [δ]; ring
  have hpow : L ^ (2 * (k : ℝ) - δ) = L ^ A * (L ^ A) ^ k := by
    rw [hexp, Real.rpow_add hL, Real.rpow_mul hL.le, Real.rpow_natCast]
  intro H hH
  let J := intervalNumbers X H
  let S := fun n => InH2 n ∧ T / 2 < F n
  have hMarkov : (cntIoc S X H : ℝ) * (T / 4) ^ k ≤
      (k.factorial : ℝ) * ∑ n ∈ J, ((roughCount X Y P n).choose k : ℝ) := by
    have hcard : cntIoc S X H = (J.filter S).card := by
      unfold cntIoc J intervalNumbers
      rw [filter_filter]
      congr 1
      ext n
      simp
    rw [hcard, mul_sum]
    calc
      _ = ∑ _n ∈ J.filter S, (T / 4) ^ k := by simp
      _ ≤ ∑ n ∈ J.filter S, (k.factorial : ℝ) * ((roughCount X Y P n).choose k : ℝ) := by
        refine sum_le_sum (fun n hn => ?_)
        exact choose_bound_of_large_count hTlarge ((mem_filter.mp hn).2.2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by positivity
  have hm := hms H hH
  have he : (k.factorial : ℝ) * (C * H * (Real.sqrt Y) ^ k / L ^ (2 * (k : ℝ) - δ)) =
      (C' * H / L ^ A) * (T / 4) ^ k := by
    rw [hpow]
    dsimp only [C', T]
    have hT' : (Real.sqrt Y * L ^ (-A) / 4) ^ k =
        (Real.sqrt Y) ^ k / (4 ^ k * (L ^ A) ^ k) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_div, div_pow, mul_pow, mul_comm ((L ^ A) ^ k) ((4 : ℝ) ^ k)]
    rw [hT']
    field_simp [hLA.ne', (pow_pos hLA k).ne', (pow_pos (by norm_num : (0 : ℝ) < 4) k).ne']
  have hh : (cntIoc S X H : ℝ) ≤ C' * H / L ^ A :=
    (mul_le_mul_iff_left₀ (pow_pos hT k)).mp
      ((hMarkov.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))).trans_eq he)
  exact (Nat.cast_le.mpr (hsand H).2).trans hh

/-- LEAF Class EASY. P0088 page 16 display 53.
For A at least two, any positive log loss δ and every fixed natural order k, the factor left by
an uncentered binomial moment eventually exceeds every constant times the requested log loss
factor. -/
theorem choose_moment_log_loss_exceeds_target {A δ : ℝ} (hA : 2 ≤ A)
    (hδ : 0 < δ) (k : ℕ) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ (-A) <
      Real.log X ^ (-(2 * (k : ℝ) - δ - A * (k : ℝ))) := by
  have hgap : 0 < A + δ + (A - 2) * (k : ℝ) := by
    linarith [mul_nonneg (sub_nonneg.mpr hA) (Nat.cast_nonneg (α := ℝ) k)]
  have hlarge := (tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop
  filter_upwards [hlarge.eventually (eventually_gt_atTop C), eventually_gt_atTop (1 : ℝ)]
    with X hC hX
  have hL : 0 < Real.log X := Real.log_pos hX
  change C < Real.log X ^ (A + δ + (A - 2) * (k : ℝ)) at hC
  have h := mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hL (-A))
  rw [← Real.rpow_add hL] at h
  convert h using 2
  ring

end LeanLab.KumchevLiu2007.Task791
