/-
MMS https://arxiv.org/abs/1610.02017v2, page 12 last paragraph.
Helpers for major_arc_reduction in Feed1122Decomp420d, copied from the S144 P2
split under a private namespace so the P2 file keeps its own copies.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp420d

namespace LeanLab.Ternary.MMS.Task420
open Finset

namespace Task5496
/-- Euler product for the totient over the reals. From Mathlib Nat.totient_eq_mul_prod_factors. -/
theorem totient_real_eq (n : ℕ) :
    ((n.totient : ℕ) : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h2 := congrArg (fun r : ℚ => (r : ℝ)) h
  simpa using h2

/-- Prime factors of [a,b] split as those of a and the primes of b not dividing a. Derived. -/
theorem primeFactors_lcm_eq (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors =
      a.primeFactors ∪ b.primeFactors.filter (fun p => ¬ p ∣ a) := by
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  ext p
  simp only [mem_union, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, -⟩
    have : p ∣ a * b := hpd.trans (Nat.lcm_dvd_mul a b)
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · by_cases hpa : p ∣ a
      · exact Or.inl ⟨hp, hpa, ha⟩
      · exact Or.inr ⟨⟨hp, h, hb⟩, hpa⟩
  · rintro (⟨hp, h, -⟩ | ⟨⟨hp, h, -⟩, -⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b), hl⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b), hl⟩

/-- MMS page 12 last paragraph, [W,q] over phi of [W,q] equals W over phi W divided by the
product of 1 minus 1 over p over the primes p of q not dividing W. Derived from totient_real_eq. -/
theorem lcm_ratio_eq (W q : ℕ) (hW : 0 < W) (hq : 0 < q) :
    (Nat.lcm W q : ℝ) / (Nat.lcm W q).totient =
      ((W : ℝ) / W.totient) /
        ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ W), (1 - (p : ℝ)⁻¹) := by
  have hl : Nat.lcm W q ≠ 0 := Nat.lcm_ne_zero hW.ne' hq.ne'
  have hdisj : Disjoint W.primeFactors (q.primeFactors.filter (fun p => ¬ p ∣ W)) := by
    rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.mp hp').2 (Nat.dvd_of_mem_primeFactors hp)
  rw [totient_real_eq, totient_real_eq, primeFactors_lcm_eq W q hW.ne' hq.ne',
    prod_union hdisj]
  have hpos : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 0 < ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    intro s hs
    apply prod_pos
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have h1 := hpos W.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h2 := hpos (q.primeFactors.filter (fun p => ¬ p ∣ W))
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hL0 : (0 : ℝ) < Nat.lcm W q := by exact_mod_cast Nat.pos_of_ne_zero hl
  field_simp

/-- A prime not dividing W exceeds the wheel cutoff, MMS page 12 definition of W.
Derived from the definition of primorial. -/
theorem prime_not_dvd_wheel_ge (x : ℝ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ wheel x) :
    ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ + 1 ≤ p := by
  by_contra h
  apply hpW
  rw [wheel_eq_primorial]
  unfold primorial
  apply dvd_prod_of_mem
  rw [mem_filter, mem_range]
  exact ⟨by omega, hp⟩

/-- The product of 1 minus a i is at least 1 minus the sum of a i for a i in zero to one. Derived. -/
theorem prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have hih := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have ha0 := h0 j (mem_insert_self j s)
    have ha1 := h1 j (mem_insert_self j s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
    have := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - a j)
    nlinarith

/-- Proved step, MMS page 12 last paragraph, the count behind the o of 1 terms for q below
log to the 5A: the primes of q not dividing W all exceed the wheel cutoff
w equal to 0.1 log log x, so their number is at most 5A log log x over log w, which is
o of w. Proved: the product of these primes divides q, so w plus one to their number is
below log to the 5A, and log log x is below 10 w plus 10. -/
theorem big_prime_count (A : ℝ) (hA : 1 ≤ A) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
      (q : ℝ) < Real.log x ^ (5 * A) →
      ((q.primeFactors.filter (fun p => ¬ p ∣ wheel x)).card : ℝ) ≤
        δ * (⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ + 1) := by
  intro δ hδ
  set B := 50 * A / δ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨Real.exp (Real.exp (10 * Real.exp B)), fun x hx q hq hqs => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : Real.exp (10 * Real.exp B) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  set L := Real.log x with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlL : 10 * Real.exp B ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at this
  set P := q.primeFactors.filter (fun p => ¬ p ∣ wheel x) with hP
  set w : ℝ := (⌊(0.1 : ℝ) * Real.log L⌋₊ : ℝ) + 1 with hw
  have hwgt : 0.1 * Real.log L < w := Nat.lt_floor_add_one _
  have hwB : Real.exp B ≤ w := by linarith
  have hw1 : 1 < w := by linarith [Real.add_one_le_exp B]
  have hlogw : B ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos _) hwB
    rwa [Real.log_exp] at this
  have hpge : ∀ p ∈ P, w ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpq, hpW⟩ := mem_filter.mp hp
    have := prime_not_dvd_wheel_ge x (Nat.prime_of_mem_primeFactors hpq) hpW
    rw [hw]; exact_mod_cast this
  have hprod_dvd : ∏ p ∈ P, p ∣ q :=
    (prod_dvd_prod_of_subset P q.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd q)
  have hprod_le : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq hprod_dvd
  have hpow : w ^ P.card ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
    push_cast
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) hpge
  have hlt : w ^ P.card < L ^ (5 * A) := lt_of_le_of_lt (hpow.trans hprod_le) hqs
  have hlog : (P.card : ℝ) * Real.log w < 5 * A * Real.log L := by
    have := Real.log_lt_log (pow_pos (by linarith) _) hlt
    rwa [Real.log_pow, Real.log_rpow hLpos] at this
  have hlogL : Real.log L < 10 * w := by linarith
  have hcw : (P.card : ℝ) * B < 50 * A * w := by
    have h1 : (P.card : ℝ) * B ≤ (P.card : ℝ) * Real.log w :=
      mul_le_mul_of_nonneg_left hlogw (by positivity)
    nlinarith
  have : (P.card : ℝ) * B = (P.card : ℝ) * (50 * A) / δ := by rw [hB]; ring
  rw [this, div_lt_iff₀ hδ] at hcw
  have hA0 : 0 < 50 * A := by linarith
  have : (P.card : ℝ) * (50 * A) ≤ δ * w * (50 * A) := by nlinarith
  have := le_of_mul_le_mul_right this hA0
  exact this

/-- Proved step, MMS page 12 last paragraph, the o of 1 step in [W,q] over phi of [W,q] equal to
1 plus o of 1 times W over phi W. Every prime p of q not dividing W exceeds the wheel cutoff
0.1 log log x, and as q is below log to the 5A there are at most 5A log log x over log of
that cutoff of them, so the product of p over p minus 1 over them tends to one.
Originally class MEDIUM, now proved from big_prime_count. -/
theorem wheel_prime_product_close (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
      (q : ℝ) < Real.log x ^ (5 * A) →
      |(∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ wheel x), (1 - (p : ℝ)⁻¹))⁻¹ - 1| ≤ η := by
  intro η hη
  set δ := min (1 / 2) (η / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ η / 2 := min_le_right _ _
  obtain ⟨X, hX⟩ := big_prime_count A hA δ hδ0
  refine ⟨X, fun x hx q hq hqs => ?_⟩
  have hc := hX x hx q hq hqs
  set P := q.primeFactors.filter (fun p => ¬ p ∣ wheel x) with hP
  set w : ℝ := (⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℝ) + 1 with hw
  have hw1 : 1 ≤ w := by rw [hw]; have := Nat.cast_nonneg (α := ℝ) ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊; linarith
  have hpge : ∀ p ∈ P, w ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpq, hpW⟩ := mem_filter.mp hp
    have := prime_not_dvd_wheel_ge x (Nat.prime_of_mem_primeFactors hpq) hpW
    rw [hw]; exact_mod_cast this
  have hinv0 : ∀ p ∈ P, 0 ≤ (p : ℝ)⁻¹ := fun p _ => by positivity
  have hinv1 : ∀ p ∈ P, (p : ℝ)⁻¹ ≤ w⁻¹ := fun p hp =>
    inv_anti₀ (by linarith) (hpge p hp)
  have hinvle1 : ∀ p ∈ P, (p : ℝ)⁻¹ ≤ 1 := fun p hp =>
    (hinv1 p hp).trans (inv_le_one_of_one_le₀ hw1)
  have hsum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ δ := by
    calc ∑ p ∈ P, (p : ℝ)⁻¹ ≤ ∑ p ∈ P, w⁻¹ := sum_le_sum hinv1
      _ = (P.card : ℝ) * w⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (δ * w) * w⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = δ := by field_simp
  have hlow := prod_one_sub_ge P (fun p => (p : ℝ)⁻¹) hinv0 hinvle1
  have hup : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ 1 :=
    prod_le_one₀ (fun p hp => by linarith [hinvle1 p hp]) (fun p hp => by linarith [hinv0 p hp])
  set Pr := ∏ p ∈ P, (1 - (p : ℝ)⁻¹) with hPr
  have hPr0 : 1 / 2 ≤ Pr := by linarith
  have hpos : 0 < Pr := by linarith
  rw [abs_le]
  constructor
  · have : 1 ≤ Pr⁻¹ := one_le_inv₀ hpos |>.mpr hup
    linarith
  · rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith

/-- Proved step, MMS page 12 last paragraph, for q below log to the 5A the ratio
[W,q] over phi of [W,q] is 1 plus o of 1 times W over phi W, because every prime
factor of q not dividing W exceeds the wheel cutoff 0.1 log log x and q has
O of log log x over log log log x such factors. Originally class MEDIUM, now
proved from wheel_prime_product_close through lcm_ratio_eq. -/
theorem lcm_ratio_close (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
      (q : ℝ) < Real.log x ^ (5 * A) →
      |(Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient -
          (wheel x : ℝ) / (wheel x).totient| ≤
        η * ((wheel x : ℝ) / (wheel x).totient) := by
  intro η hη
  obtain ⟨X, hX⟩ := wheel_prime_product_close A hA η hη
  refine ⟨X, fun x hx q hq hqs => ?_⟩
  have h := hX x hx q hq hqs
  rw [lcm_ratio_eq (wheel x) q (wheel_pos x) hq]
  have hb : 0 < (wheel x : ℝ) / (wheel x).totient := by
    apply div_pos
    · exact_mod_cast wheel_pos x
    · exact_mod_cast Nat.totient_pos.mpr (wheel_pos x)
  rw [div_eq_mul_inv, show (wheel x : ℝ) / (wheel x).totient *
      (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ wheel x), (1 - (p : ℝ)⁻¹))⁻¹ -
      (wheel x : ℝ) / (wheel x).totient = (wheel x : ℝ) / (wheel x).totient *
      ((∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ wheel x), (1 - (p : ℝ)⁻¹))⁻¹ - 1) by ring,
    abs_mul, abs_of_pos hb, mul_comm η]
  exact mul_le_mul_of_nonneg_left h hb.le


/-- Proved step, MMS page 12 last paragraph, the o of 1 step for the terms with n not
coprime to q. Every prime p of q not dividing W exceeds the wheel cutoff
0.1 log log x, there are at most 5A log log x over log of that cutoff of them as q is
below log to the 5A, so the sum of 2 x to the theta over p plus W over them is
o of x to the theta. Originally class MEDIUM, now proved from big_prime_count. -/
theorem prime_factor_sum_small (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 0 < q →
      (q : ℝ) < Real.log x ^ (5 * A) →
      ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ wheel x),
          (2 * x ^ θ / p + wheel x) ≤ η * x ^ θ := by
  intro η hη
  have hθ0 : 0 < θ := by linarith
  obtain ⟨X₁, h₁⟩ := big_prime_count A hA (η / 3) (by linarith)
  obtain ⟨X₂, h₂⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hθ0).bound (by norm_num : (0 : ℝ) < 1)).and
      (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨max X₁ X₂, fun x hx q hq hqs => ?_⟩
  have hc := h₁ x (le_trans (le_max_left _ _) hx) q hq hqs
  obtain ⟨hL2, hxe⟩ := h₂ x (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hlx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    simpa only [Real.log_exp] using h
  have hLpos : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
    abs_of_pos hxθ, one_mul] at hL2
  have hL2' : Real.log x * Real.log x ≤ x ^ θ := by
    rw [Real.rpow_two] at hL2
    nlinarith
  have hW := wheel_le_log hxe
  set P := q.primeFactors.filter (fun p => ¬ p ∣ wheel x) with hP
  set w : ℝ := (⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℝ) + 1 with hw
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlx1
  have hwL : w ≤ Real.log x := by
    have hf := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.1) hll)
    have := Real.log_le_sub_one_of_pos hLpos
    rw [hw]; nlinarith
  have hw1 : 1 ≤ w := by rw [hw]; have := Nat.cast_nonneg (α := ℝ) ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊; linarith
  have hpge : ∀ p ∈ P, w ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpq, hpW⟩ := mem_filter.mp hp
    have := prime_not_dvd_wheel_ge x (Nat.prime_of_mem_primeFactors hpq) hpW
    rw [hw]; exact_mod_cast this
  calc ∑ p ∈ P, (2 * x ^ θ / p + wheel x)
      ≤ ∑ p ∈ P, (2 * x ^ θ / w + Real.log x) := by
        apply sum_le_sum; intro p hp
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * x ^ θ) (by linarith) (hpge p hp)
        linarith
    _ = (P.card : ℝ) * (2 * x ^ θ / w + Real.log x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (η / 3 * w) * (2 * x ^ θ / w + Real.log x) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 * (η / 3) * x ^ θ + η / 3 * (w * Real.log x) := by field_simp
    _ ≤ 2 * (η / 3) * x ^ θ + η / 3 * x ^ θ := by
        have : w * Real.log x ≤ x ^ θ :=
          (mul_le_mul_of_nonneg_right hwL hLpos.le).trans hL2'
        nlinarith
    _ = η * x ^ θ := by ring

/-- Proved step, MMS page 12 last paragraph: for a prime p not dividing W, the n in one
class modulo W that are divisible by p lie in one class modulo W p, so W times their
number is at most 2 x to the theta over p plus W. From Halupczok2012.card_cong_le and
Mathlib Nat.modEq_and_modEq_iff_modEq_mul. -/
theorem per_prime_count (θ : ℝ) (hθ : 0 < θ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ c p : ℕ, p.Prime → ¬ p ∣ wheel x →
      (wheel x : ℝ) *
        ((((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
            (fun n => n ≡ c [MOD wheel x])).filter (fun n => p ∣ n)).card : ℝ) ≤
        2 * x ^ θ / p + wheel x := by
  have hsmall := (isLittleO_log_rpow_atTop hθ).bound (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hsmall.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨X₀, fun x hx c p hp hpW => ?_⟩
  obtain ⟨hlog, hxe⟩ := hX₀ x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hlx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    simpa only [Real.log_exp] using h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_pos hxθ] at hlog
  have hW0 : (0 : ℝ) < wheel x := by exact_mod_cast wheel_pos x
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set S := ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
      (fun n => n ≡ c [MOD wheel x])).filter (fun n => p ∣ n) with hS
  have hcop : Nat.Coprime (wheel x) p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpW).symm
  have hmem : ∀ n ∈ S, x - x ^ θ / 3 ≤ n ∧ (n : ℝ) ≤ x + x ^ θ ∧
      n ≡ c [MOD wheel x] ∧ p ∣ n := by
    intro n hn
    obtain ⟨hn1, hpn⟩ := mem_filter.mp hn
    obtain ⟨hn2, hc⟩ := mem_filter.mp hn1
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn2
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlo),
      (show (n : ℝ) ≤ (⌊x + x ^ θ⌋₊ : ℝ) by exact_mod_cast hhi).trans
        (Nat.floor_le (by linarith)), hc, hpn⟩
  have hc : (S.card : ℝ) ≤ (4 / 3 * x ^ θ + 1) / ((wheel x * p : ℕ) : ℝ) + 1 := by
    apply LeanLab.Halupczok2012.card_cong_le (x := x - x ^ θ / 3 - 1)
      (Nat.mul_pos (wheel_pos x) hp.pos) (by linarith)
    · intro m hm
      have := hmem m hm
      constructor <;> linarith [this.1, this.2.1]
    · intro m hm m' hm'
      obtain ⟨-, -, h1, h1p⟩ := hmem m hm
      obtain ⟨-, -, h2, h2p⟩ := hmem m' hm'
      have hW : m ≡ m' [MOD wheel x] := h1.trans h2.symm
      have hP : m ≡ m' [MOD p] :=
        ((Nat.modEq_zero_iff_dvd.mpr h1p).trans (Nat.modEq_zero_iff_dvd.mpr h2p).symm)
      exact Int.natCast_modEq_iff.mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hW, hP⟩)
  push_cast at hc
  have h43 : 4 / 3 * x ^ θ + 1 ≤ 2 * x ^ θ := by nlinarith
  calc (wheel x : ℝ) * S.card
      ≤ (wheel x : ℝ) * ((4 / 3 * x ^ θ + 1) / ((wheel x : ℝ) * p) + 1) :=
        mul_le_mul_of_nonneg_left hc hW0.le
    _ = (4 / 3 * x ^ θ + 1) / p + wheel x := by field_simp
    _ ≤ 2 * x ^ θ / p + wheel x := by
        gcongr

/-- Proved step, MMS page 12 last paragraph, the terms with n not coprime to q
contribute o of x to the theta over phi W log x. Such n in one class modulo W
coprime to W are divisible by a prime p of q above the wheel cutoff, so their
number is at most the sum over those p of x to the theta over W p plus one.
Originally class MEDIUM, now proved from prime_factor_sum_small and per_prime_count. -/
theorem noncoprime_count (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ q : ℕ, 0 < q →
        (q : ℝ) < Real.log x ^ (5 * A) →
        (wheel x : ℝ) *
          ((((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter
              (fun n => ¬ Nat.Coprime n q)).card : ℝ) ≤ η * x ^ θ := by
  intro η hη
  obtain ⟨X₁, h₁⟩ := prime_factor_sum_small θ hθ hθ1 A hA η hη
  obtain ⟨X₂, h₂⟩ := per_prime_count θ (by linarith)
  refine ⟨max X₁ X₂, fun x hx c hc q hq hqs => ?_⟩
  have hs := h₁ x (le_trans (le_max_left _ _) hx) q hq hqs
  have hpp := h₂ x (le_trans (le_max_right _ _) hx) c
  set S := (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]) with hS
  set P := q.primeFactors.filter (fun p => ¬ p ∣ wheel x) with hP
  have hsub : S.filter (fun n => ¬ Nat.Coprime n q) ⊆ P.biUnion (fun p => S.filter (fun n => p ∣ n)) := by
    intro n hn
    obtain ⟨hnS, hnc⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩, ?_⟩,
      mem_filter.mpr ⟨hnS, hpn⟩⟩
    intro hpW
    have hmod : n ≡ c [MOD wheel x] := (mem_filter.mp hnS).2
    have hpc : p ∣ c := (Nat.ModEq.dvd_iff hmod hpW).mp hpn
    have h1 : p ∣ Nat.gcd c (wheel x) := Nat.dvd_gcd hpc hpW
    rw [Nat.Coprime.gcd_eq_one hc] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hcard : ((S.filter (fun n => ¬ Nat.Coprime n q)).card : ℝ) ≤
      ∑ p ∈ P, ((S.filter (fun n => p ∣ n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hW0 : (0 : ℝ) ≤ wheel x := by positivity
  calc (wheel x : ℝ) * ((S.filter (fun n => ¬ Nat.Coprime n q)).card : ℝ)
      ≤ (wheel x : ℝ) * ∑ p ∈ P, ((S.filter (fun n => p ∣ n)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard hW0
    _ = ∑ p ∈ P, (wheel x : ℝ) * ((S.filter (fun n => p ∣ n)).card : ℝ) := mul_sum _ _ _
    _ ≤ ∑ p ∈ P, (2 * x ^ θ / p + wheel x) := by
        apply sum_le_sum
        intro p hpP
        obtain ⟨hpq, hpW⟩ := mem_filter.mp hpP
        exact hpp p (Nat.prime_of_mem_primeFactors hpq) hpW
    _ ≤ η * x ^ θ := hs

/-- Proved step, MMS page 12, the interval x minus x to the theta over three to x plus
x to the theta has length four thirds x to the theta, so one class modulo W meets it
in at most four thirds x to the theta over W plus one integers. Proved from
Halupczok2012.card_cong_le and wheel_le_log. -/
theorem progression_count (θ : ℝ) (hθ : 0 < θ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ c : ℕ,
      (wheel x : ℝ) *
        (((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
            (fun n => n ≡ c [MOD wheel x])).card : ℝ) ≤ 2 * x ^ θ := by
  have hsmall := (isLittleO_log_rpow_atTop hθ).bound (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hsmall.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨X₀, fun x hx c => ?_⟩
  obtain ⟨hlog, hxe⟩ := hX₀ x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hlx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    simpa only [Real.log_exp] using h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_pos hxθ] at hlog
  have hWlog := wheel_le_log hxe
  have hW0 : (0 : ℝ) < wheel x := by exact_mod_cast wheel_pos x
  set S := (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]) with hS
  have hmem : ∀ n ∈ S, x - x ^ θ / 3 ≤ n ∧ (n : ℝ) ≤ x + x ^ θ := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlo),
      (show (n : ℝ) ≤ (⌊x + x ^ θ⌋₊ : ℝ) by exact_mod_cast hhi).trans
        (Nat.floor_le (by linarith))⟩
  have hc : (S.card : ℝ) ≤ (4 / 3 * x ^ θ + 1) / wheel x + 1 := by
    apply LeanLab.Halupczok2012.card_cong_le (x := x - x ^ θ / 3 - 1) (wheel_pos x)
      (by linarith)
    · intro m hm
      have := hmem m hm
      constructor <;> linarith
    · intro m hm m' hm'
      have h1 := (mem_filter.mp hm).2
      have h2 := (mem_filter.mp hm').2
      exact Int.natCast_modEq_iff.mpr (h1.trans h2.symm)
  calc (wheel x : ℝ) * S.card ≤ (wheel x : ℝ) * ((4 / 3 * x ^ θ + 1) / wheel x + 1) :=
        mul_le_mul_of_nonneg_left hc hW0.le
    _ = 4 / 3 * x ^ θ + 1 + wheel x := by field_simp
    _ ≤ 2 * x ^ θ := by nlinarith
end Task5496

end LeanLab.Ternary.MMS.Task420
