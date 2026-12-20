import LeanLab.AlmostPrimeSums.Decomp1544a
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunBounds875
import LeanLab.AlmostPrimeSums.TogashiUchiyamaScale

/-!
AI wrote this Lean code. Goldbach is open.
Elementary inputs for the Brun sieve estimates of Togashi and Uchiyama.
-/

open Filter Real Finset
open scoped ArithmeticFunction.omega
namespace LeanLab.AlmostPrimeSums
attribute [local instance] Classical.propDecidable
open TogashiUchiyamaScale

/-- The elementary progression errors from pp. 61 and 63 remain
power-saving after summing against bounded sieve weights at any
fixed power level below N. -/
theorem brun_seed_remainders875 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ d ∈ S, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - ε) ∧
        d.Coprime N ∧ |w d| ≤ 1) →
      (∑ d ∈ S, |w d| *
        |(((TogashiUchiyamaSection5.Aset N).filter (fun n => d ∣ n * (N - n))).card : ℝ) -
          2 ^ ω d * (N.totient : ℝ) / d|) ≤ C * (N : ℝ) ^ (1 - ε / 2) := by
  classical
  let δ := ε / 4
  obtain ⟨B, hB, hbound⟩ := Decomp1544a.two_pow_omega_le (show 0 < δ by dsimp [δ]; linarith)
  refine ⟨B ^ 2, by positivity, ?_⟩
  intro N hN S w hS
  let X := (N : ℝ) ^ (1 - ε)
  let Y := (N : ℝ) ^ δ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hX0 : 0 ≤ X := rpow_nonneg hN0 _
  have hY0 : 0 ≤ Y := rpow_nonneg hN0 _
  have hXN : X ≤ N := by
    simpa using (rpow_le_rpow_of_exponent_le hN1 (show 1 - ε ≤ 1 by linarith))
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro d hd
    obtain ⟨hd1, hdX, _, _⟩ := hS d hd
    exact mem_Icc.mpr ⟨hd1, (Nat.le_floor_iff' (by omega : d ≠ 0)).mpr hdX⟩
  have hcard : (S.card : ℝ) ≤ X := calc
    _ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast (show S.card ≤ ⌊X⌋₊ by
      simpa using Finset.card_le_card hsub)
    _ ≤ X := Nat.floor_le hX0
  have hK : 0 ≤ B ^ 2 * Y ^ 2 := by positivity
  calc
    _ ≤ ∑ _ ∈ S, B ^ 2 * Y ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd1, hdX, hdN, hw⟩ := hS d hd
      have hD := (hbound d hd1).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (Nat.cast_nonneg d) (hdX.trans hXN) (by dsimp [δ]; linarith)) hB.le)
      have hR := Decomp1544a.lemma1_coprime hN (by omega : 0 < d) hdN
      calc
        _ ≤ 2 ^ ω d * 2 ^ ω N := (mul_le_of_le_one_left (abs_nonneg _) hw).trans hR
        _ ≤ (B * Y) * (B * Y) := mul_le_mul hD (hbound N hN) (by positivity) (mul_nonneg hB.le hY0)
        _ = _ := by ring
    _ = S.card * (B ^ 2 * Y ^ 2) := by simp
    _ ≤ X * (B ^ 2 * Y ^ 2) := mul_le_mul_of_nonneg_right hcard hK
    _ = B ^ 2 * (N : ℝ) ^ (1 - ε / 2) := by
      have hY2 : Y ^ (2 : ℕ) = (N : ℝ) ^ (ε / 2) := by
        dsimp [Y, δ]
        rw [← rpow_mul_natCast hN0]
        congr 1
        push_cast
        ring
      rw [hY2]
      calc
        _ = B ^ 2 * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε / 2)) := by dsimp only [X]; ring
        _ = _ := by
          rw [← rpow_add (by linarith : 0 < (N : ℝ))]
          congr 2
          ring

/-- Every fixed power-saving progression error is negligible on the
main scale in the Brun estimate of Togashi and Uchiyama p. 63. -/
theorem brun_power_error_eventually_le875 {T δ η C : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (1 - δ) ≤ η * M T N := by
  let K := exp 1 * (1 + 1 / log 2)
  have hK : 0 < K := by
    dsimp [K]
    have : 0 < log (2 : ℝ) := log_pos (by norm_num)
    positivity
  have hηa : 0 < η * a T := mul_pos hη (a_pos hT)
  have ht := ((isLittleO_log_rpow_rpow_atTop 3 hδ).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (div_pos hηa (mul_pos hC hK))
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [ht, hlog, eventually_ge_atTop (1 : ℕ)] with N ht hL hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  change 1 ≤ log (N : ℝ) at hL
  have hL0 : 0 < log (N : ℝ) := by linarith
  have hs : (log (N : ℝ)) ^ 3 ≤ (η * a T) / (C * K) * (N : ℝ) ^ δ := by
    simpa only [Function.comp_apply, rpow_ofNat, norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ log (N : ℝ) ^ 3),
      abs_of_nonneg (rpow_nonneg hN0.le _)] using ht
  have hp : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = N := by rw [← rpow_add hN0, sub_add_cancel, rpow_one]
  have hm : C * K * (N : ℝ) ^ (1 - δ) * log N ^ 3 ≤ (η * a T) * N := calc
    _ ≤ C * K * (N : ℝ) ^ (1 - δ) * ((η * a T) / (C * K) * (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (η * a T) * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by
      field_simp [hC.ne', hK.ne']
    _ = _ := by rw [hp]
  have hphi : (N : ℝ) ≤ K * N.totient * log N := S3Small.le_totient_mul_log hN hL
  have hmain : C * (N : ℝ) ^ (1 - δ) * log N ^ 2 ≤ (η * a T) * N.totient := by
    apply (mul_le_mul_iff_left₀ (mul_pos hK hL0)).mp
    calc
      _ = C * K * (N : ℝ) ^ (1 - δ) * log N ^ 3 := by ring
      _ ≤ (η * a T) * N := hm
      _ ≤ (η * a T) * (K * N.totient * log N) := mul_le_mul_of_nonneg_left hphi hηa.le
      _ = _ := by ring
  have he := (le_div_iff₀ (sq_pos_of_pos hL0)).mpr hmain
  calc
    _ ≤ (η * a T) * N.totient / log N ^ 2 := he
    _ ≤ _ := by
      simpa only [← mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (M_lower hT N) hη.le

/-- The progression error for the signed Brun sum over subsets of
sifting primes. Products are distinct even if the original indexed
sequence has repeated values. -/
theorem brun_indexed_remainder875 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p.Coprime N) →
      ∀ U : Finset (Finset ℕ), (∀ S ∈ U, S ⊆ P ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1 - δ)) →
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card *
          (#{n ∈ TogashiUchiyamaSection5.Aset N | (∏ p ∈ S, p) ∣ n * (N - n)} : ℝ)) -
        (N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ))| ≤
        C * (N : ℝ) ^ (1 - δ / 2) := by
  classical
  obtain ⟨C, hC, herror⟩ := brun_seed_remainders875 δ hδ
  refine ⟨C, hC, ?_⟩
  intro N hN P hP U hU
  let e (S : Finset ℕ) := ∏ p ∈ S, p
  let R (d : ℕ) : ℝ :=
    (#{n ∈ TogashiUchiyamaSection5.Aset N | d ∣ n * (N - n)} : ℝ) -
      2 ^ ω d * (N.totient : ℝ) / d
  have hprime (S : Finset ℕ) (hS : S ∈ U) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (hP p ((hU S hS).1 hp)).1
  have hinj : Set.InjOn e U := by
    intro S hS T hT he
    have hS' : (e S).primeFactors = S := Nat.primeFactors_prod (hprime S hS)
    have hT' : (e T).primeFactors = T := Nat.primeFactors_prod (hprime T hT)
    rw [← hS', ← hT', he]
  have hbound := herror N hN (U.image e) (fun _ => 1) (by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    refine ⟨?_, (hU S hS).2, ?_,
      by norm_num⟩
    · exact prod_pos (fun p hp => (hprime S hS p hp).pos)
    · exact Nat.coprime_prod_left_iff.mpr (fun p hp => (hP p ((hU S hS).1 hp)).2))
  have hsum : (∑ S ∈ U, |R (e S)|) ≤ C * (N : ℝ) ^ (1 - δ / 2) := by
    rw [← sum_image (f := fun d : ℕ => |R d|) hinj]
    simpa only [R, abs_one, one_mul] using hbound
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S hS => ?_).trans hsum)
  have hmain : (∏ p ∈ S, (2 : ℝ) / p) = 2 ^ ω (e S) / (e S : ℝ) := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
    change _ / (e S : ℝ) = 2 ^ (e S).primeFactors.card / (e S : ℝ)
    rw [show (e S).primeFactors = S from Nat.primeFactors_prod (hprime S hS)]
  rw [hmain]
  change |(-1 : ℝ) ^ S.card * _ - (N.totient : ℝ) * ((-1 : ℝ) ^ S.card * _)| ≤ |R (e S)|
  rw [show (N.totient : ℝ) * ((-1 : ℝ) ^ S.card * (2 ^ ω (e S) / (e S : ℝ))) =
      (-1 : ℝ) ^ S.card * (2 ^ ω (e S) * (N.totient : ℝ) / (e S : ℝ)) by ring,
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The truncated divisor sums give a lower bound with odd caps and
an upper bound with even caps for the actual indexed P0072 sequence.
The progression remainder is uniform as soon as the divisors have a
fixed power saving in their support. -/
theorem brun_indexed_count875 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (P J : Finset ℕ) (c : ℕ → ℕ) (r : ℕ),
      (∀ p ∈ P, p.Prime ∧ p.Coprime N) →
      (∀ S ⊆ P, (∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j) →
        ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) →
      let A := TogashiUchiyamaSection5.Aset N
      let F (i : ℕ) := i * (N - i)
      let U := P.powerset.filter (fun S => ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j);
      -(C * (N : ℝ) ^ (1 - δ / 2)) ≤ (-1 : ℝ) ^ r *
        ((N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) -
          (#{i ∈ A | ∀ p ∈ P, ¬ p ∣ F i} : ℝ)) := by
  obtain ⟨C, hC, herr⟩ := brun_indexed_remainder875 δ hδ
  refine ⟨C, hC, ?_⟩
  intro N hN P J c r hP hlevel
  dsimp only
  let A := TogashiUchiyamaSection5.Aset N
  let F (i : ℕ) := i * (N - i)
  let U := P.powerset.filter (fun S => ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j)
  let X : ℝ := (N.totient : ℝ) * (∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ))
  let W : ℝ := ∑ S ∈ U, (-1 : ℝ) ^ S.card * (#{i ∈ A | (∏ p ∈ S, p) ∣ F i} : ℝ)
  let Y : ℝ := (#{i ∈ A | ∀ p ∈ P, ¬ p ∣ F i} : ℝ)
  have hU (S : Finset ℕ) (hS : S ∈ U) :
      S ⊆ P ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    have hp := mem_powerset.mp (mem_filter.mp hS).1
    exact ⟨hp, hlevel S hp (mem_filter.mp hS).2⟩
  have hb : |W - X| ≤ C * (N : ℝ) ^ (1 - δ / 2) := herr N hN P hP U hU
  have hs : 0 ≤ (-1 : ℝ) ^ r * (W - Y) :=
    brun_nested_count875 A P J F c (fun p hp => (hP p hp).1) r
  have hr : |(-1 : ℝ) ^ r * (X - W)| ≤ C * (N : ℝ) ^ (1 - δ / 2) := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm X W] using hb
  change _ ≤ (-1 : ℝ) ^ r * (X - Y)
  rw [show X - Y = (X - W) + (W - Y) by ring, mul_add]
  exact (abs_le.mp hr).1.trans (le_add_of_nonneg_right hs)

end LeanLab.AlmostPrimeSums
