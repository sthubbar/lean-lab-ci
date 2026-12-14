/-
Second level split of the MEDIUM LEAF `leaf_split118_wu_prime_power_negligible`,
Split118WuPsi.lean: the prime powers p^k with k at least 2 counted by psi and not by the prime
count, in the passage from J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, display 1.5 to
display 1.7, page 111. ROUTE BURST burst-20261209, session S4, KEEP GOING on target Cai2002,
part p4 of claude/Cai2002-S4-01.

The falsifier review of the S4 split showed that the count per q and l of 2^(omega(q) + 2)
times (interval length / q + 1) suffices only up to theta = 4/5 + 2 epsilon / 5, and that for all
theta up to 1 the bound needs a hyperbola split at l = x^(1/3). The split is made here:

* LEAF `leaf_split118_wu_pp_square_small_l`, class MEDIUM: prime squares p^2, l at most x^(1/3):
  per q and l at most 2^(omega(q) + 2) (Delta_l / q + 1) values of p, total O(x^(theta - 1/6) log^3 x).
* LEAF `leaf_split118_wu_pp_square_large_l`, class MEDIUM: prime squares p^2, l above x^(1/3):
  count by p at least sqrt(x / (2 L)), at most h / (p^2 q) + 1 values of l for each p and q,
  total O(x^(theta - min(epsilon / 2, 1/6)) log^2 x).
* LEAF `leaf_split118_wu_pp_higher`, class MEDIUM: prime powers p^k with k at least 3, every l:
  O(x^(1/3) log x) pairs (p, k), total O(x^(theta - 1/6) log x) plus a tail.
* PROVED `wuPP_negligible_of_split`: the exact statement of
  `leaf_split118_wu_prime_power_negligible` from the three LEAFs, by splitting the weight
  Lambda on non primes into prime squares and the rest, and the l sum at x^(1/3).

Definitions added: `wuWDiff`, `wuPPw2`, `wuPPw3`. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPsi

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The weighted difference of `wuWSum`, the weight w over n with z < l n at most z + h and
l n = a mod q, as in the von Mangoldt sums of Wu 1993 page 111. -/
def wuWDiff (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) : ℝ :=
  wuWSum w (z + h) q a l - wuWSum w z q a l

open Classical in
/-- The von Mangoldt weight on prime squares p^2, zero elsewhere. -/
def wuPPw2 (n : ℕ) : ℝ :=
  if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0

open Classical in
/-- The von Mangoldt weight on non primes that are not prime squares, that is p^k with k at
least 3, zero elsewhere. -/
def wuPPw3 (n : ℕ) : ℝ :=
  if n.Prime then 0 else if ∃ p, p.Prime ∧ n = p ^ 2 then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)

theorem wuPPDiff_eq_split (z h : ℝ) (q a l : ℕ) :
    wuPPDiff z h q a l = wuWDiff wuPPw2 z h q a l + wuWDiff wuPPw3 z h q a l := by
  have hw : ∀ z'' : ℝ, wuWSum (fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))
      z'' q a l = wuWSum wuPPw2 z'' q a l + wuWSum wuPPw3 z'' q a l := by
    intro z''
    unfold wuWSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold wuPPw2 wuPPw3
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hs : ∃ p, p.Prime ∧ n = p ^ 2 <;> simp [hp, hs]
  unfold wuPPDiff wuWDiff
  rw [hw (z + h), hw z]
  ring

/-! ## Helpers for the three LEAFs

Counting lemmas and the polylog-absorption step shared by the three splits. -/

/-- `wuWSum` as an indicator sum over a range. -/
private lemma wuWSum_eq_sum_range (w : ℕ → ℝ) (z : ℝ) (q a l : ℕ) :
    wuWSum w z q a l = ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) := by
  unfold wuWSum
  rw [sum_filter]

/-- `wuWDiff` is the sum of the weight over the window `z < l n ≤ z + h`. -/
private lemma wuWDiff_eq_sum (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    wuWDiff w z h q a l = ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then w n else 0) := by
  have hle : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_mono (by linarith)
  have hdef : wuWDiff w z h q a l = wuWSum w (z + h) q a l - wuWSum w z q a l := rfl
  rw [hdef, wuWSum_eq_sum_range, wuWSum_eq_sum_range]
  have hS2 : ∑ n ∈ range (⌊z⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) =
      ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) := by
    refine sum_subset (range_mono (Nat.succ_le_succ hle)) (fun n _ hn2 => ?_)
    have hge : ⌊z⌋₊ + 1 ≤ n := by
      by_contra hcon
      exact hn2 (mem_range.mpr (by omega))
    have hz : z < (n : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      linarith
    have hln : z < ((l * n : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
        push_cast
        exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < l)
      linarith
    simp only [not_le.mpr hln, false_and, ite_false]
  rw [hS2, ← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  set m : ℝ := ((l * n : ℕ) : ℝ) with hm
  by_cases hmod : l * n ≡ a [MOD q]
  · by_cases h1 : m ≤ z
    · have h2 : m ≤ z + h := by linarith
      simp [hmod, h1, h2]
    · have h3 : z < m := not_le.mp h1
      by_cases h2 : m ≤ z + h
      · simp [hmod, h1, h2]
      · simp [hmod, h1, h2]
  · simp [hmod]

/-- The absolute value of `wuWDiff` is at most the indicator sum of `|w|` over the window. -/
private lemma abs_wuWDiff_le (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |wuWDiff w z h q a l| ≤ ∑ n ∈ range (⌊z + h⌋₊ + 1),
      (if z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]
        then |w n| else 0) := by
  rw [wuWDiff_eq_sum w z h q a l hh hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs <;> simp_all

/-- `wuPPw2` vanishes away from the prime squares. -/
private lemma wuPPw2_apply_of_not_prime_sq (n : ℕ)
    (hn : ¬ ∃ p, p.Prime ∧ n = p ^ 2) : wuPPw2 n = 0 := by
  unfold wuPPw2
  simp [hn]

/-- `wuPPw2 (p ^ 2) = log p` for a prime `p`. -/
private lemma wuPPw2_sq (p : ℕ) (hp : p.Prime) : wuPPw2 (p ^ 2) = Real.log p := by
  have hnp : ¬ (p ^ 2).Prime := by
    intro h
    have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd h p hdvd with h1 | h1
    · exact hp.ne_one h1
    · have hpp : p * p = p := by rw [← pow_two]; exact h1.symm
      have h2 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.two_le
      rw [hpp] at h2
      have hp2 := hp.two_le
      omega
  have hex : ∃ r, r.Prime ∧ p ^ 2 = r ^ 2 := ⟨p, hp, rfl⟩
  have hval : wuPPw2 (p ^ 2) = (ArithmeticFunction.vonMangoldt (p ^ 2) : ℝ) := by
    unfold wuPPw2
    rw [if_neg hnp, if_pos hex]
  rw [hval, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2:ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The prime square part of `wuWDiff` as a sum over primes. -/
private lemma abs_wuWDiff_wuPPw2_le (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |wuWDiff wuPPw2 z h q a l| ≤
      ∑ p ∈ (range (⌊z + h⌋₊ + 1)).filter
        (fun p => p.Prime ∧ z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]), Real.log p := by
  classical
  refine (abs_wuWDiff_le wuPPw2 z h q a l hh hl).trans ?_
  rw [← sum_filter]
  set Ns := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hNs
  set Ns' := Ns.filter (fun n => ∃ p, p.Prime ∧ n = p ^ 2) with hNs'
  set Ps := (range (⌊z + h⌋₊ + 1)).filter
    (fun p => p.Prime ∧ z < ((l * p ^ 2 : ℕ) : ℝ) ∧
      ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]) with hPs
  have h2 : ∑ n ∈ Ns', |wuPPw2 n| = ∑ n ∈ Ns, |wuPPw2 n| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hn' => ?_)
    have hn2 : ¬ (∃ p, p.Prime ∧ n = p ^ 2) := by
      intro h
      exact hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [wuPPw2_apply_of_not_prime_sq n hn2, abs_zero]
  have h3 : Ns' = Ps.image (fun p => p ^ 2) := by
    ext n
    simp only [hNs', hNs, hPs, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hnM, hc1, hc2, hc3⟩, p, hp, rfl⟩
      have hpin : p < ⌊z + h⌋₊ + 1 := by
        have hle1 : p ≤ p ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left p hp.pos
        have hle : ((p : ℝ)) ≤ z + h := by
          have h1 : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle1
          have h2 : ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h := hc2
          have h3 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
            have h4 : p ^ 2 ≤ l * p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
            exact_mod_cast h4
          linarith
        have := Nat.le_floor hle
        omega
      exact ⟨p, ⟨hpin, hp, hc1, hc2, hc3⟩, rfl⟩
    · rintro ⟨p, ⟨hpin, hp, hc1, hc2, hc3⟩, rfl⟩
      refine ⟨⟨?_, hc1, hc2, hc3⟩, p, hp, rfl⟩
      have hle : ((p ^ 2 : ℕ) : ℝ) ≤ z + h := by
        have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
          have h4 : p ^ 2 ≤ l * p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
          exact_mod_cast h4
        linarith
      have hfl := Nat.le_floor hle
      omega
  rw [← h2, h3, Finset.sum_image (f := fun n => |wuPPw2 n|) (g := fun p => p ^ 2)
    (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) hxy)]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
  rw [wuPPw2_sq p hpp]
  exact le_of_eq (abs_of_pos (Real.log_pos (by exact_mod_cast hpp.one_lt)))

/-- `∑_{q=1}^{N} 1/q ≤ 1 + log N`. -/
private lemma sum_inv_Icc_le (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have key : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -1 / ((k : ℝ) + 1) := by
        have h := Real.log_le_sub_one_of_pos (x := (k : ℝ) / ((k : ℝ) + 1)) (by positivity)
        have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -1 / ((k : ℝ) + 1) := by
          field_simp
          ring
        linarith [h, heq]
      have hsplit : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
          -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
        rw [← Real.log_div hk1.ne' hk0.ne', ← Real.log_inv]
        congr 1
        field_simp
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        calc (1 : ℝ) / ((k : ℝ) + 1) = -(-1 / ((k : ℝ) + 1)) := by ring
          _ ≤ -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := neg_le_neg key
          _ = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := hsplit.symm
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [ih, hlog]

/-- The number of natural numbers in a finite set of pairwise congruent integers all lying in an
interval `(A, A + L]` of length `L` is at most `L / q + 1`: the count of one residue class
modulo `q` in an interval. -/
private lemma card_le_div_of_modEq (S : Finset ℕ) (q : ℕ) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L)
    (hq : 1 ≤ q)
    (hmem : ∀ n ∈ S, A < (n : ℝ) ∧ (n : ℝ) ≤ A + L)
    (hmod : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD q]) :
    (S.card : ℝ) ≤ L / q + 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := ⌊A⌋₊ + 1 with hK
  have hAK : A < (K : ℝ) := by have h := Nat.lt_floor_add_one A; rw [hK]; push_cast; exact h
  have hKS : ∀ n ∈ S, K ≤ n := by
    intro n hn
    have hn1 : A < (n : ℝ) := (hmem n hn).1
    have hfloor : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (le_of_lt hA)
    have h1 : (⌊A⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor hn1
    have h2 : ⌊A⌋₊ < n := by exact_mod_cast h1
    omega
  have hinj : Set.InjOn (fun n : ℕ => (n - K) / q) (↑S : Set ℕ) := by
    intro n hn m hm heq
    simp only [Finset.mem_coe] at hn hm
    have hnK : K ≤ n := hKS n hn
    have hmK : K ≤ m := hKS m hm
    have heq2 : (n - K) / q = (m - K) / q := heq
    rcases lt_trichotomy n m with hlt | heq' | hgt
    · have hle : n ≤ m := le_of_lt hlt
      have hdvd : q ∣ m - n := (Nat.modEq_iff_dvd' hle).mp (hmod n hn m hm)
      have hpos : 0 < m - n := by omega
      have hqm : q ≤ m - n := Nat.le_of_dvd hpos hdvd
      have hnm : (n - K) + q ≤ m - K := by omega
      have hdiv : (n - K) / q + 1 ≤ (m - K) / q := by
        rw [← Nat.add_div_right (n - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (n - K) / q < (m - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
    · exact heq'
    · have hle : m ≤ n := le_of_lt hgt
      have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hle).mp (hmod m hm n hn)
      have hpos : 0 < n - m := by omega
      have hqm : q ≤ n - m := Nat.le_of_dvd hpos hdvd
      have hnm : (m - K) + q ≤ n - K := by omega
      have hdiv : (m - K) / q + 1 ≤ (n - K) / q := by
        rw [← Nat.add_div_right (m - K) (by omega : 0 < q)]
        exact Nat.div_le_div_right hnm
      have hlt2 : (m - K) / q < (n - K) / q := lt_of_lt_of_le (Nat.lt_succ_self _) hdiv
      rw [← heq2] at hlt2
      exact absurd hlt2 (lt_irrefl _)
  have hrange : S.image (fun n : ℕ => (n - K) / q) ⊆ range (⌊L / q⌋₊ + 1) := by
    intro mm hmm
    simp only [mem_image] at hmm
    obtain ⟨n, hn, rfl⟩ := hmm
    rw [mem_range]
    have hn2 : (n : ℝ) ≤ A + L := (hmem n hn).2
    have hnK : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKS n hn
    have hlt : ((n - K : ℕ) : ℝ) < L := by
      rw [Nat.cast_sub (hKS n hn)]
      linarith
    have hle : (((n - K) / q : ℕ) : ℝ) ≤ L / q := by
      refine le_of_lt (lt_of_le_of_lt (Nat.cast_div_le (m := n - K) (n := q)) ?_)
      exact div_lt_div_of_pos_right hlt hqpos
    have := Nat.le_floor hle
    omega
  have h1 : (S.image (fun n : ℕ => (n - K) / q)).card = S.card :=
    card_image_of_injOn hinj
  have h2 : (S.image (fun n : ℕ => (n - K) / q)).card ≤ ⌊L / q⌋₊ + 1 := by
    simpa using card_le_card hrange
  have h3 : ((⌊L / q⌋₊ : ℝ)) ≤ L / q := Nat.floor_le (div_nonneg hL hqpos.le)
  have h4 : (S.card : ℝ) ≤ (⌊L / q⌋₊ : ℝ) + 1 := by
    rw [← h1]; exact_mod_cast h2
  linarith

/-- A power saving and a fixed power of `log` beat any power of `log`. -/
private lemma pow_saving_log_le (m : ℕ) {θ δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      x ^ (θ - δ) * (Real.log x) ^ m ≤ C * (x ^ θ / Real.log x ^ A) := by
  have hlit : (fun x : ℝ => Real.log x ^ ((m : ℝ) + A)) =o[atTop] (fun x : ℝ => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop ((m : ℝ) + A) hδ
  have hb := hlit.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hb
  obtain ⟨x0, hx0⟩ := hb
  refine ⟨1, one_pos, max x0 2, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hnorm : Real.log x ^ ((m : ℝ) + A) ≤ x ^ δ := by
    have h := hx0 x (le_trans (le_max_left _ _) hx)
    have h1 : Real.log x ^ ((m : ℝ) + A) = ‖Real.log x ^ ((m : ℝ) + A)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlogpos _)]
    have h2 : ‖x ^ δ‖ = x ^ δ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos _)]
    rw [← h1, h2] at h
    simpa using h
  have hkey : (Real.log x) ^ m * Real.log x ^ A ≤ x ^ δ := by
    rw [← Real.rpow_natCast (Real.log x) m, ← Real.rpow_add hlogpos]
    exact hnorm
  have hxd : 0 < x ^ δ := Real.rpow_pos_of_pos hxpos δ
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hA' : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlogpos A
  have hstep : x ^ θ * ((Real.log x) ^ m * Real.log x ^ A) ≤ x ^ θ * x ^ δ :=
    mul_le_mul_of_nonneg_left hkey hxθ.le
  have hmain : x ^ (θ - δ) * (Real.log x) ^ m ≤ x ^ θ / Real.log x ^ A := by
    rw [Real.rpow_sub hxpos, div_mul_eq_mul_div, div_le_div_iff₀ hxd hA']
    rw [mul_assoc]
    exact hstep
  calc x ^ (θ - δ) * (Real.log x) ^ m ≤ 1 * (x ^ θ / Real.log x ^ A) := by
        rw [one_mul]; exact hmain

/-! ## The prime-square count for `l` above `x^(1/3)` -/

/-- `∑_{p ∈ range (N+1)} 1/p ≤ 1 + log N`. -/
private lemma sum_inv_range_succ_le (N : ℕ) :
    ∑ p ∈ Finset.range (N + 1), (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hr : Finset.range (N + 1) = Finset.Icc 0 N := by
    ext p; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hi : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext p; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, hi, Finset.sum_insert (by simp), Nat.cast_zero, div_zero, zero_add]
  exact sum_inv_Icc_le N

/-- Per-`q` counting bound for the prime squares with `l` above `x^(1/3)`, counted by `p`. -/
private lemma large_l_per_q {θ ε x Pp : ℝ} {q Np : ℕ} {g : ℕ → ℝ} {a : ℕ → ℕ} {h z : ℕ → ℝ}
    (hPp : Pp = x ^ ((5 - 5 * θ) / 4 + ε / 2) / Real.sqrt 2)
    (hNp : Np = ⌊2 * x ^ (1 / 3 : ℝ)⌋₊)
    (hPp2 : 2 ≤ Pp)
    (hθ1 : θ ≤ 1) (hε : 0 < ε) (hx2 : 2 ≤ x)
    (hq1 : 1 ≤ q) (hac : (a q).Coprime q)
    (hg : ∀ n, |g n| ≤ 1)
    (hh0 : 0 ≤ h q) (hhx : h q ≤ x ^ θ)
    (hz1 : x / 2 < z q) (hz2 : z q ≤ x) :
    |∑ l ∈ ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
        (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
      g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤
    Real.log (2 * x) * ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
  classical
  set Lq := ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
    (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) with hLq
  set Pall := Finset.range (Np + 1) with hPall
  set PsFun : ℕ → Finset ℕ := fun l => (Finset.range (⌊z q + h q⌋₊ + 1)).filter
    (fun p => p.Prime ∧ z q < ((l * p ^ 2 : ℕ) : ℝ) ∧ ((l * p ^ 2 : ℕ) : ℝ) ≤ z q + h q ∧
      l * p ^ 2 ≡ a q [MOD q]) with hPsFun
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx13 : (0 : ℝ) < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hθx : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    rwa [Real.rpow_one] at h
  have hzh : z q + h q ≤ 2 * x := by linarith
  have hPp_pos : 0 < Pp := by linarith
  have hlog2x : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hIcc : ∀ l ∈ Lq, l ∈ Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ := fun l hl =>
    Finset.filter_subset _ _ (Finset.filter_subset _ _ hl)
  have hge1 : ∀ l ∈ Lq, 1 ≤ l := fun l hl => (Finset.mem_Icc.mp (hIcc l hl)).1
  have hleL : ∀ l ∈ Lq, (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
    intro l hl
    have h1 : ((l : ℕ) : ℝ) ≤ ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (hIcc l hl)).2
    have h2 : ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      Nat.floor_le (Real.rpow_pos_of_pos hxpos _).le
    linarith
  have hgt : ∀ l ∈ Lq, x ^ (1 / 3 : ℝ) < (l : ℝ) := fun l hl => (Finset.mem_filter.mp hl).2
  -- `p` stays below `2 x^(1/3)`, hence in `Pall`
  have hPs_sub : ∀ l ∈ Lq, PsFun l ⊆ Pall := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨-, hpp, h1, h2, -⟩ := hp
    have hlgt : x ^ (1 / 3 : ℝ) < (l : ℝ) := hgt l hl
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (hge1 l hl)
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hlp : (l : ℝ) * (p : ℝ) ^ 2 ≤ 2 * x := by rw [← hcast]; linarith
    have hp2x : (p : ℝ) ^ 2 = ((p ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have hlt : (p : ℝ) ^ 2 * x ^ (1 / 3 : ℝ) < 2 * x := by nlinarith [hp2x, hlp, hlgt, hlpos]
    have hdiv : 2 * x / x ^ (1 / 3 : ℝ) = 2 * x ^ ((2 : ℝ) / 3) := by
      have h1 : x / x ^ (1 / 3 : ℝ) = x ^ ((2 : ℝ) / 3) := by
        nth_rewrite 1 [show x = x ^ (1 : ℝ) from (Real.rpow_one x).symm]
        rw [← Real.rpow_sub hxpos,
          show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
      rw [mul_div_assoc, h1]
    have hp2 : (p : ℝ) ^ 2 < 2 * x ^ ((2 : ℝ) / 3) := by
      rw [← hdiv]; exact (lt_div_iff₀ hx13).mpr hlt
    have hsq : (2 * x ^ (1 / 3 : ℝ)) ^ 2 = 4 * x ^ ((2 : ℝ) / 3) := by
      have h2 : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
        norm_num
      rw [mul_pow, h2]; norm_num
    have hplt : (p : ℝ) < 2 * x ^ (1 / 3 : ℝ) := by
      nlinarith [hp2, hsq, hx13, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    rw [hPall, hNp]
    simp only [Finset.mem_range]
    have hle : p ≤ ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor hplt.le
    omega
  -- `p` stays above `Pp`
  have hPp_lt : ∀ l ∈ Lq, ∀ p ∈ PsFun l, Pp < (p : ℝ) := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpp, h1, h2, -⟩ := hp
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (hge1 l hl)
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hle : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := hleL l hl
    have hLpos : (0 : ℝ) < x ^ ((5 * θ - 3) / 2 - ε) := Real.rpow_pos_of_pos hxpos _
    have hp2 : (p : ℝ) ^ 2 > x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
      have h1' : z q < (l : ℝ) * (p : ℝ) ^ 2 := by rw [← hcast]; exact h1
      have hlt1 : x / 2 < (l : ℝ) * (p : ℝ) ^ 2 := lt_trans hz1 h1'
      have h3 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε) = x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
        have hxpow : x / x ^ ((5 * θ - 3) / 2 - ε) = x ^ ((5 - 5 * θ) / 2 + ε) := by
          nth_rewrite 1 [show x = x ^ (1 : ℝ) from (Real.rpow_one x).symm]
          rw [← Real.rpow_sub hxpos,
            show (1 : ℝ) - ((5 * θ - 3) / 2 - ε) = (5 - 5 * θ) / 2 + ε by ring]
        have e1 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε)
            = 1 / 2 * (x / x ^ ((5 * θ - 3) / 2 - ε)) := by
          rw [div_div, div_mul_div_comm, one_mul]
        rw [e1, hxpow]; ring
      have h4 : (x / 2) / x ^ ((5 * θ - 3) / 2 - ε) ≤ (x / 2) / (l : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hlpos hle
      have h5 : (x / 2) / (l : ℝ) < (p : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hlpos]; linarith
      linarith [h3, h4, h5]
    have hPpsq : Pp ^ 2 = x ^ ((5 - 5 * θ) / 2 + ε) / 2 := by
      rw [hPp, div_pow]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : (x ^ ((5 - 5 * θ) / 4 + ε / 2)) ^ 2 = x ^ ((5 - 5 * θ) / 2 + ε) := by
        rw [sq, ← Real.rpow_add hxpos,
          show (5 - 5 * θ) / 4 + ε / 2 + ((5 - 5 * θ) / 4 + ε / 2)
            = (5 - 5 * θ) / 2 + ε by ring]
      rw [hs2, h2]
    have hpn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hPpnn : (0 : ℝ) ≤ Pp := hPp_pos.le
    nlinarith [hp2, hPpsq, hpn, hPpnn, hPp_pos]
  have stepA : |∑ l ∈ Lq, g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|
      ≤ ∑ l ∈ Lq, |wuWDiff wuPPw2 (z q) (h q) q (a q) l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [abs_mul]
    nlinarith [hg l, abs_nonneg (wuWDiff wuPPw2 (z q) (h q) q (a q) l)]
  have stepB : ∑ l ∈ Lq, |wuWDiff wuPPw2 (z q) (h q) q (a q) l|
      ≤ ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hl1 : 1 ≤ l := hge1 l hl
    have h := abs_wuWDiff_wuPPw2_le (z q) (h q) q (a q) l hh0 hl1
    rw [hPsFun]; exact h
  have hix : ∀ l ∈ Lq, ∀ p ∈ PsFun l, Real.log p ≤ Real.log (2 * x) := by
    intro l hl p hp
    rw [hPsFun] at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpp, hb1, hb2, -⟩ := hp
    refine Real.log_le_log (by exact_mod_cast hpp.pos) ?_
    have hlpos : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hge1 l hl
    have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h3 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      nlinarith
    nlinarith [hb2, hcast, hlpos, hp2]
  have hthree : ∀ l ∈ Lq, ∑ p ∈ PsFun l, Real.log (2 * x)
      = Real.log (2 * x) * ∑ p ∈ Pall, (if p ∈ PsFun l then (1 : ℝ) else 0) := by
    intro l hl
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hPs_sub l hl)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have stepC : ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p
      ≤ Real.log (2 * x) * ∑ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ) := by
    have h1 : ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p
        ≤ ∑ l ∈ Lq, Real.log (2 * x) * ∑ p ∈ Pall, (if p ∈ PsFun l then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      refine (Finset.sum_le_sum (hix l hl)).trans (le_of_eq (hthree l hl))
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum]
    push_cast
    rfl
  -- the per-`p` count
  have stepE : ∀ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ)
      ≤ (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0) := by
    intro p _
    by_cases hPp' : Pp < (p : ℝ)
    · rw [if_pos hPp']
      by_cases hpp : p.Prime
      · by_cases hpdvd : p ∣ q
        · have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro l hl
            rw [Finset.mem_filter] at hl
            obtain ⟨hlq, hpPs⟩ := hl
            rw [hPsFun] at hpPs
            simp only [Finset.mem_filter, Finset.mem_range] at hpPs
            obtain ⟨-, -, -, -, hmod⟩ := hpPs
            have hmodp : l * p ^ 2 ≡ a q [MOD p] := hmod.of_dvd hpdvd
            have hzero : l * p ^ 2 ≡ 0 [MOD p] :=
              Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self p (by norm_num)) l)
            have haq : a q ≡ 0 [MOD p] := hmodp.symm.trans hzero
            have hpa : p ∣ a q := Nat.modEq_zero_iff_dvd.mp haq
            have hcop : (a q).Coprime p := Nat.Coprime.coprime_dvd_right hpdvd hac
            exact (hpp.coprime_iff_not_dvd.mp hcop.symm) hpa
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          have hden : (0 : ℝ) ≤ (p : ℝ) ^ 2 * (q : ℝ) := by positivity
          have h2 := div_nonneg hh0 hden
          linarith
        · have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
            have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
            nlinarith
          have hmem : ∀ l ∈ Lq.filter (fun l => p ∈ PsFun l), z q / (p : ℝ) ^ 2 < (l : ℝ) ∧
              (l : ℝ) ≤ z q / (p : ℝ) ^ 2 + h q / (p : ℝ) ^ 2 := by
            intro l hl
            rw [Finset.mem_filter] at hl
            obtain ⟨hlq, hpPs⟩ := hl
            rw [hPsFun] at hpPs
            simp only [Finset.mem_filter, Finset.mem_range] at hpPs
            obtain ⟨-, -, h1, h2, -⟩ := hpPs
            have hcast : ((l * p ^ 2 : ℕ) : ℝ) = (l : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
            rw [hcast] at h1 h2
            refine ⟨?_, ?_⟩
            · rw [div_lt_iff₀ hp2pos]; linarith
            · rw [show z q / (p : ℝ) ^ 2 + h q / (p : ℝ) ^ 2 = (z q + h q) / (p : ℝ) ^ 2 by ring]
              rw [le_div_iff₀ hp2pos]; linarith
          have hmodq : ∀ l ∈ Lq.filter (fun l => p ∈ PsFun l),
              ∀ l' ∈ Lq.filter (fun l => p ∈ PsFun l), l ≡ l' [MOD q] := by
            intro l hl l' hl'
            have h1 : l * p ^ 2 ≡ a q [MOD q] := by
              have hpPs := (Finset.mem_filter.mp hl).2
              rw [hPsFun] at hpPs
              exact (Finset.mem_filter.mp hpPs).2.2.2.2
            have h2 : l' * p ^ 2 ≡ a q [MOD q] := by
              have hpPs := (Finset.mem_filter.mp hl').2
              rw [hPsFun] at hpPs
              exact (Finset.mem_filter.mp hpPs).2.2.2.2
            have h3 : p ^ 2 * l ≡ p ^ 2 * l' [MOD q] := by
              have h4 : l * p ^ 2 ≡ l' * p ^ 2 [MOD q] := h1.trans h2.symm
              rwa [mul_comm l (p ^ 2), mul_comm l' (p ^ 2)] at h4
            have hcop : q.gcd (p ^ 2) = 1 := (hpp.coprime_iff_not_dvd.mpr hpdvd).pow_left 2 |>.symm
            exact Nat.ModEq.cancel_left_of_coprime hcop h3
          have hkey := card_le_div_of_modEq (Lq.filter (fun l => p ∈ PsFun l)) q
            (z q / (p : ℝ) ^ 2) (h q / (p : ℝ) ^ 2)
            (div_pos (by linarith) hp2pos) (by positivity) hq1 hmem hmodq
          have hrw : h q / (p : ℝ) ^ 2 / (q : ℝ) = h q / ((p : ℝ) ^ 2 * (q : ℝ)) := by
            rw [div_div, mul_comm]
          rw [hrw] at hkey
          exact hkey
      · have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          have hpPs := (Finset.mem_filter.mp hl).2
          rw [hPsFun] at hpPs
          exact hpp (Finset.mem_filter.mp hpPs).2.1
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        have hden : (0 : ℝ) ≤ (p : ℝ) ^ 2 * (q : ℝ) := by positivity
        have h2 := div_nonneg hh0 hden
        linarith
    · rw [if_neg hPp']
      have hempty : Lq.filter (fun l => p ∈ PsFun l) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        have hl' := Finset.mem_filter.mp hl
        exact hPp' (hPp_lt l hl'.1 p hl'.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  have stepF : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0)
      = (h q / (q : ℝ)) * (∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0))
        + ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hsplit : h q / (q : ℝ) * (1 / ((p : ℝ) ^ 2)) = h q / ((p : ℝ) ^ 2 * (q : ℝ)) := by
      rw [div_mul_div_comm, mul_one, mul_comm (q : ℝ) ((p : ℝ) ^ 2)]
    by_cases h : Pp < (p : ℝ)
    · simp only [h, if_true]; rw [hsplit]
    · simp only [h, if_false, mul_zero, add_zero]
  have S1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
      ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by
    have hstep : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
        ≤ (1 / Pp) * ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases hp : Pp < (p : ℝ)
      · have e1 : (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0) = 1 / ((p : ℝ) ^ 2) :=
          if_pos hp
        have e2 : (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) = 1 / (p : ℝ) := if_pos hp
        rw [e1, e2]
        have hppos : (0 : ℝ) < (p : ℝ) := by linarith
        have h2 : (1 : ℝ) / (p : ℝ) ≤ 1 / Pp := by
          rw [div_le_div_iff₀ hppos hPp_pos]; linarith
        have h3 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        calc (1 : ℝ) / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
          _ ≤ (1 / Pp) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h2 h3
      · have e1 : (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0) = 0 := if_neg hp
        have e2 : (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) = 0 := if_neg hp
        rw [e1, e2, mul_zero]
    have htail : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0)
        ≤ 1 + Real.log (Np : ℝ) := by
      have h1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0)
          ≤ ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum (fun p _ => by
          by_cases hp : Pp < (p : ℝ)
          · rw [if_pos hp]
          · rw [if_neg hp]; exact div_nonneg zero_le_one (Nat.cast_nonneg p))
      refine h1.trans ?_
      rw [hPall]; exact sum_inv_range_succ_le Np
    have h1Pp : (1 : ℝ) / Pp ≤ 2 / Pp := by
      rw [div_le_div_iff₀ hPp_pos hPp_pos]; linarith
    have hnonneg : (0 : ℝ) ≤ 1 + Real.log (Np : ℝ) := by
      have : (0 : ℝ) ≤ Real.log (Np : ℝ) := by
        rcases Nat.eq_zero_or_pos Np with h | h
        · simp [h]
        · exact Real.log_nonneg (by exact_mod_cast h)
      linarith
    calc ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0)
        ≤ (1 / Pp) * ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) := hstep
      _ ≤ (1 / Pp) * (1 + Real.log (Np : ℝ)) := by
          exact mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by
          exact mul_le_mul_of_nonneg_right h1Pp hnonneg
  have S0 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) ≤ (Np : ℝ) + 1 := by
    have h1 : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) else 0) ≤ ∑ p ∈ Pall, (1 : ℝ) :=
      Finset.sum_le_sum (fun p _ => by
        by_cases hp : Pp < (p : ℝ)
        · rw [if_pos hp]
        · rw [if_neg hp]; exact zero_le_one)
    have h2 : ∑ p ∈ Pall, (1 : ℝ) = ((Np : ℝ) + 1) := by
      rw [hPall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [h2] at h1
    exact h1
  have hsum : ∑ p ∈ Pall, (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0)
      ≤ (h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1) := by
    rw [stepF]
    have h1 : (h q / (q : ℝ)) * (∑ p ∈ Pall, (if Pp < (p : ℝ) then (1 : ℝ) / ((p : ℝ) ^ 2) else 0))
        ≤ (h q / (q : ℝ)) * ((2 / Pp) * (1 + Real.log (Np : ℝ))) :=
      mul_le_mul_of_nonneg_left S1 (by positivity)
    linarith [h1, S0]
  calc |∑ l ∈ Lq, g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|
      ≤ ∑ l ∈ Lq, |wuWDiff wuPPw2 (z q) (h q) q (a q) l| := stepA
    _ ≤ ∑ l ∈ Lq, ∑ p ∈ PsFun l, Real.log p := stepB
    _ ≤ Real.log (2 * x) * ∑ p ∈ Pall, ((Lq.filter (fun l => p ∈ PsFun l)).card : ℝ) := stepC
    _ ≤ Real.log (2 * x) * ∑ p ∈ Pall,
          (if Pp < (p : ℝ) then (h q / ((p : ℝ) ^ 2 * (q : ℝ)) + 1) else 0) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum stepE) hlog2x
    _ ≤ Real.log (2 * x) *
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum hlog2x

/-- LEAF: the prime squares in the prime power part of display 1.5 against display 1.7, Wu 1993
page 111, for l at most x^(1/3). For p^2 = c mod q there are at most 2^(omega(q) + 2) residue
classes of p, so the count per q and l is at most that times (Delta_l / q + 1), Delta_l the length
of the p interval, at most h / (2 sqrt (l z)); summed, O(x^(theta - 1/6) log^3 x). Every B. Class MEDIUM. -/
theorem leaf_split118_wu_pp_square_small_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry




section LargeLHeartbeat
set_option maxHeartbeats 900000

/-- LEAF: the prime squares in the same passage for l above x^(1/3). Count by p, which is at
least sqrt (x / (2 L)) = x^(epsilon / 2) up to constants and at most sqrt (2 x / x^(1/3)): for each
p and q at most h / (p^2 q) + 1 values of l in the class l = a p^(-2) mod q. Summed over p and q,
O(x^(theta - min(epsilon / 2, 1/6)) log^2 x). Every B. Class MEDIUM. -/

theorem leaf_split118_wu_pp_square_large_l :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  set δ1 : ℝ := (5 - 5 * θ) / 4 + ε / 2 with hδ1def
  have hδ1pos : 0 < δ1 := by
    have h1 : 0 ≤ (5 - 5 * θ) / 4 := by nlinarith
    rw [hδ1def]; linarith
  set δ : ℝ := min δ1 (1 / 6) with hδdef
  have hδpos : 0 < δ := lt_min hδ1pos (by norm_num)
  have hδle : δ ≤ δ1 := min_le_left _ _
  have hδ6 : δ ≤ 1 / 6 := min_le_right _ _
  obtain ⟨C₀, hC₀pos, xC, hxC⟩ := pow_saving_log_le 3 (θ := θ) (δ := δ) (A := A) hδpos hA
  refine ⟨40 * Real.sqrt 2 * C₀, by positivity,
    max xC (max 2 (max (Real.exp 1) ((2 * Real.sqrt 2) ^ (2 / ε)))), ?_⟩
  intro x hx g hg a h z ha hh hz
  -- shrink the two big terms of the statement
  set Lset : ℕ → Finset ℕ := fun q =>
    ((Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
      (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) with hLset
  set Qf : ℕ := ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ with hQfdef
  have hxC' : xC ≤ x := le_trans (le_max_left _ _) hx
  have hxbig : max 2 (max (Real.exp 1) ((2 * Real.sqrt 2) ^ (2 / ε))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hxbig
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hxbig)
  have hxbig2 : (2 * Real.sqrt 2) ^ (2 / ε) ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hxbig)
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  have hlog2x_nn : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  set Pp : ℝ := x ^ ((5 - 5 * θ) / 4 + ε / 2) / Real.sqrt 2 with hPpdef
  set Np : ℕ := ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ with hNpdef
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hPp2 : 2 ≤ Pp := by
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have hpow : 2 * Real.sqrt 2 ≤ x ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 * Real.sqrt 2) ^ (2 / ε)) hxbig2 hε2.le
      have h2 : ((2 * Real.sqrt 2) ^ (2 / ε)) ^ (ε / 2) = 2 * Real.sqrt 2 := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
        have h3 : 2 / ε * (ε / 2) = 1 := by field_simp
        rw [h3, Real.rpow_one]
      linarith [h1, h2]
    have hδ1ge : ε / 2 ≤ δ1 := by
      have h3 : 0 ≤ (5 - 5 * θ) / 4 := by nlinarith
      rw [hδ1def]; linarith
    have hxpow : x ^ (ε / 2) ≤ x ^ δ1 := Real.rpow_le_rpow_of_exponent_le hx1 hδ1ge
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hPpdef, le_div_iff₀ hsqrt2]
    nlinarith [hpow, hxpow, hsq]
  have hper : ∀ q ∈ Finset.Icc 1 Qf,
      |∑ l ∈ Lset q, g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|
        ≤ Real.log (2 * x) *
            ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact large_l_per_q hPpdef hNpdef hPp2 hθ1 hε hx2 hq1 (ha q) hg (hh q).1 (hh q).2 (hz q).1 (hz q).2
  have hQfnn : (0 : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := by positivity
  have hQfle : (Qf : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := Nat.floor_le hQfnn
  have hlogB : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hlogBpos : (0 : ℝ) < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
  have hSQ : ∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log x := by
    refine (sum_inv_Icc_le Qf).trans ?_
    rcases Nat.eq_zero_or_pos Qf with h0 | hpos
    · rw [h0]; push_cast; rw [Real.log_zero]; linarith
    · have hQx : (Qf : ℝ) ≤ x := by
        have h1 : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (θ - 1 / 2) := by
          rw [div_le_iff₀ hlogBpos]
          have h3 := Real.rpow_pos_of_pos hxpos (θ - 1 / 2)
          nlinarith
        have h2 : x ^ (θ - 1 / 2) ≤ x := by
          have h3 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
          rwa [Real.rpow_one] at h3
        linarith
      have h1 : Real.log (Qf : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hpos) hQx
      linarith
  have hQf_x : (Qf : ℝ) ≤ x ^ (θ - 1 / 2) := by
    have h1 : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (θ - 1 / 2) := by
      rw [div_le_iff₀ hlogBpos]
      have h3 := Real.rpow_pos_of_pos hxpos (θ - 1 / 2)
      nlinarith
    exact hQfle.trans h1
  have hNp_le : (Np : ℝ) + 1 ≤ 3 * x ^ (1 / 3 : ℝ) := by
    have h1 : (Np : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
      rw [hNpdef]; exact Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hND : 1 + Real.log (Np : ℝ) ≤ 4 * Real.log x := by
    rcases Nat.eq_zero_or_pos Np with h0 | hpos
    · rw [h0]; push_cast; rw [Real.log_zero]; linarith
    · have hNpos : (0 : ℝ) < (Np : ℝ) := by exact_mod_cast hpos
      have hNx : (Np : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
        rw [hNpdef]; exact Nat.floor_le (by positivity)
      have hx13 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have h1 : Real.log (Np : ℝ) ≤ Real.log (2 * x ^ (1 / 3 : ℝ)) := by
        refine Real.log_le_log hNpos ?_
        linarith
      have h2 : Real.log (2 * x ^ (1 / 3 : ℝ)) = Real.log 2 + (1 / 3) * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hxpos]
      have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      linarith
  have h2Pp : 2 / Pp ≤ 2 * Real.sqrt 2 * x ^ (-δ1) := by
    rw [hPpdef, div_eq_mul_inv, inv_div, hδ1def, Real.rpow_neg hxpos.le]
    have hh : 2 * (Real.sqrt 2 / x ^ ((5 - 5 * θ) / 4 + ε / 2))
        = 2 * Real.sqrt 2 * (x ^ ((5 - 5 * θ) / 4 + ε / 2))⁻¹ := by ring
    rw [hh]
  have hscale : x ^ θ * (2 / Pp) ≤ 2 * Real.sqrt 2 * x ^ (θ - δ) := by
    have h1 := mul_le_mul_of_nonneg_left h2Pp (Real.rpow_pos_of_pos hxpos θ).le
    have h2 : x ^ θ * x ^ (-δ1) = x ^ (θ - δ1) := by
      rw [← Real.rpow_add hxpos]; ring_nf
    have h3 : x ^ (θ - δ1) ≤ x ^ (θ - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc x ^ θ * (2 / Pp) ≤ x ^ θ * (2 * Real.sqrt 2 * x ^ (-δ1)) := h1
      _ = 2 * Real.sqrt 2 * (x ^ θ * x ^ (-δ1)) := by ring
      _ = 2 * Real.sqrt 2 * x ^ (θ - δ1) := by rw [h2]
      _ ≤ 2 * Real.sqrt 2 * x ^ (θ - δ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hQN : (Qf : ℝ) * ((Np : ℝ) + 1) ≤ 3 * x ^ (θ - δ) := by
    have hQnn : (0 : ℝ) ≤ (Qf : ℝ) := Nat.cast_nonneg Qf
    have hx13nn : (0 : ℝ) ≤ x ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hxpos _).le
    have hNnn : (0 : ℝ) ≤ (Np : ℝ) + 1 := by positivity
    have hxr : (0 : ℝ) ≤ x ^ (θ - 1 / 2) := (Real.rpow_pos_of_pos hxpos _).le
    have h1 : (Qf : ℝ) * ((Np : ℝ) + 1) ≤ x ^ (θ - 1 / 2) * (3 * x ^ (1 / 3 : ℝ)) :=
      mul_le_mul hQf_x hNp_le hNnn hxr
    have h2 : x ^ (θ - 1 / 2) * (3 * x ^ (1 / 3 : ℝ)) = 3 * x ^ (θ - 1 / 6) := by
      rw [mul_comm (x ^ (θ - 1 / 2)) (3 * x ^ (1 / 3 : ℝ)), mul_assoc, ← Real.rpow_add hxpos,
        show (1 / 3 : ℝ) + (θ - 1 / 2) = θ - 1 / 6 by ring]
    have h3 : x ^ (θ - 1 / 6) ≤ x ^ (θ - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hT1 : x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x)
      ≤ 16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 := by
    have hB' : (0 : ℝ) ≤ 1 + Real.log (Np : ℝ) := by
      rcases Nat.eq_zero_or_pos Np with h0 | hpos
      · rw [h0]; push_cast; rw [Real.log_zero]; norm_num
      · have := Real.log_nonneg (show (1 : ℝ) ≤ (Np : ℝ) by exact_mod_cast hpos); linarith
    have h1 : x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) ≤
        (2 * Real.sqrt 2 * x ^ (θ - δ)) * (4 * Real.log x) :=
      mul_le_mul hscale hND hB' (by positivity)
    have hR : (0 : ℝ) < x ^ (θ - δ) := Real.rpow_pos_of_pos hxpos (θ - δ)
    have hL : (0 : ℝ) < Real.log x := hlogpos
    nlinarith [h1, hR, hL]
  have hLAST : Real.log (2 * x) *
      (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
        (Qf : ℝ) * ((Np : ℝ) + 1)) ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := by
    have hSnn : (0 : ℝ) ≤ x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
        (Qf : ℝ) * ((Np : ℝ) + 1) := by positivity
    have s1 := mul_le_mul_of_nonneg_right hlog2x_le hSnn
    have s2 : (2 * Real.log x) *
        (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
          (Qf : ℝ) * ((Np : ℝ) + 1))
        ≤ (2 * Real.log x) *
          (16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 + 3 * x ^ (θ - δ)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hT1 hQN) ?_
      have := hlogpos; linarith
    have s3 : (2 * Real.log x) *
        (16 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 2 + 3 * x ^ (θ - δ))
        ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := by
      set R := x ^ (θ - δ) with hRdef
      set L := Real.log x with hLdef
      have hL1 : (1 : ℝ) ≤ L := hlog1
      have hR : (0 : ℝ) ≤ R := (Real.rpow_pos_of_pos hxpos _).le
      have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have h34 : (3 : ℝ) ≤ 4 * Real.sqrt 2 := by nlinarith
      have hmid : (3 : ℝ) * R ≤ 4 * Real.sqrt 2 * R * L ^ 2 := by
        have h1 : (3 : ℝ) * R ≤ (4 * Real.sqrt 2) * R := mul_le_mul_of_nonneg_right h34 hR
        have h8 : (0 : ℝ) ≤ 4 * Real.sqrt 2 * R := by positivity
        have h2 : (4 * Real.sqrt 2) * R ≤ (4 * Real.sqrt 2) * R * L ^ 2 := by
          calc (4 * Real.sqrt 2) * R = (4 * Real.sqrt 2 * R) * 1 := by ring
            _ ≤ (4 * Real.sqrt 2 * R) * L ^ 2 := mul_le_mul_of_nonneg_left hL2 h8
        linarith [h1, h2]
      have hsum : 16 * Real.sqrt 2 * R * L ^ 2 + 3 * R ≤ 20 * Real.sqrt 2 * R * L ^ 2 := by
        linarith [hmid]
      have hLnn : (0 : ℝ) ≤ 2 * L := by linarith
      calc (2 * L) * (16 * Real.sqrt 2 * R * L ^ 2 + 3 * R)
          ≤ (2 * L) * (20 * Real.sqrt 2 * R * L ^ 2) := mul_le_mul_of_nonneg_left hsum hLnn
        _ = 40 * Real.sqrt 2 * R * L ^ 3 := by ring
    exact le_trans s1 (le_trans s2 s3)
  calc ∑ q ∈ Finset.Icc 1 Qf, |∑ l ∈ Lset q, g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Finset.Icc 1 Qf, Real.log (2 * x) *
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) :=
        Finset.sum_le_sum hper
    _ = Real.log (2 * x) * ∑ q ∈ Finset.Icc 1 Qf,
          ((h q / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (2 * x) * ∑ q ∈ Finset.Icc 1 Qf,
          ((x ^ θ / (q : ℝ)) * (2 / Pp) * (1 + Real.log (Np : ℝ)) + ((Np : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q hq => ?_)) hlog2x_nn
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hle : h q / (q : ℝ) ≤ x ^ θ / (q : ℝ) := by
          rw [div_le_div_iff₀ hqpos hqpos]
          nlinarith [(hh q).2]
        have hC : (0 : ℝ) ≤ (2 / Pp) * (1 + Real.log (Np : ℝ)) := by positivity
        nlinarith [hle, hC]
    _ = Real.log (2 * x) *
          (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) *
              (∑ q ∈ Finset.Icc 1 Qf, (1 : ℝ) / (q : ℝ)) + (Qf : ℝ) * ((Np : ℝ) + 1)) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [div_eq_mul_inv]; ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.Icc 1 Qf).card = Qf := by
            rw [show Finset.Icc 1 Qf = (Finset.range Qf).image (fun i => i + 1) from ?_]
            · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
            · ext q
              simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨ha, hb⟩; exact ⟨q - 1, by omega, by omega⟩
              · rintro ⟨i, _, rfl⟩; omega
          rw [hc]
    _ ≤ Real.log (2 * x) *
          (x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) * (2 * Real.log x) +
            (Qf : ℝ) * ((Np : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hlog2x_nn
        have hC : (0 : ℝ) ≤ x ^ θ * (2 / Pp) * (1 + Real.log (Np : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hSQ hC]
    _ ≤ 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3 := hLAST
    _ ≤ 40 * Real.sqrt 2 * C₀ * x ^ θ / Real.log x ^ A := by
        have h1 := hxC x hxC'
        have hK : (0 : ℝ) < 40 * Real.sqrt 2 := by positivity
        calc 40 * Real.sqrt 2 * x ^ (θ - δ) * (Real.log x) ^ 3
            = 40 * Real.sqrt 2 * (x ^ (θ - δ) * (Real.log x) ^ 3) := by ring
          _ ≤ 40 * Real.sqrt 2 * (C₀ * (x ^ θ / Real.log x ^ A)) :=
              mul_le_mul_of_nonneg_left h1 hK.le
          _ = 40 * Real.sqrt 2 * C₀ * x ^ θ / Real.log x ^ A := by ring

end LargeLHeartbeat

#print axioms leaf_split118_wu_pp_square_large_l

/-- LEAF: the prime powers p^k with k at least 3 in the same passage, for every l. There are
O(x^(1/3) log x) pairs (p, k) with p^k at most 2 x, the count per pair and q is at most
h / (p^k q) + 1, and p^k at least z / L is at least x^epsilon / 2, so the sum over q at most
x^(theta - 1/2) and the tail over p is O(x^(theta - 1/6) log x) plus a power saving.
Every B. Class MEDIUM. -/
theorem leaf_split118_wu_pp_higher :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- The exact statement of `leaf_split118_wu_prime_power_negligible` from the three LEAFs of
this file. -/
theorem wuPP_negligible_of_split : type_of% leaf_split118_wu_prime_power_negligible := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_pp_square_small_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_split118_wu_pp_square_large_l θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K3, hK3, x3, H3⟩ := leaf_split118_wu_pp_higher θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2 + K3, by positivity, max x1 (max x2 x3), fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x (((le_max_left _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  have e3 := H3 x (((le_max_right _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  calc _ ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        ((|∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| +
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|) +
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        set T := (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hT
        have hsplit : ∑ l ∈ T, g l * wuPPDiff (z q) (h q) q (a q) l =
            (∑ l ∈ T.filter (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l +
              ∑ l ∈ T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l) +
            ∑ l ∈ T, g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l := by
          rw [Finset.sum_filter_add_sum_filter_not T (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))
            (fun l => g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [wuPPDiff_eq_split]; ring
        have hfil : T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)) =
            T.filter (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) :=
          Finset.filter_congr (fun l _ => not_le)
        rw [hsplit, hfil]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A + K3 * x ^ θ / log x ^ A := by
        linarith
    _ = (K1 + K2 + K3) * x ^ θ / log x ^ A := by ring

#print axioms wuPPDiff_eq_split
#print axioms wuPP_negligible_of_split

end LeanLab.Cai2002
