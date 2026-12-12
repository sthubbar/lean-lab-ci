/-
Kumchev and Liu 2007, arXiv 0801.0130, page 10 Lemma 3.3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma33Perron1122
import LeanLab.KumchevLiu2007.SPLIT_upper_half_order_cut

namespace LeanLab.KumchevLiu2007.Lemma33Perron1122

open Finset BlockSplit628
open scoped BigOperators

/-- Page 10 Lemma 3.3. Round each row's product cutoff down to the end
of its last full group of k values. The boundary in each row contains at
most two K divided by Q entries. -/
theorem product_prefix_rank_error (M K U Q : ℕ) (hM : 0 < M)
    (a b F : ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X) (hF : ∀ n, ‖F n‖ ≤ X)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) :
    let W := 2 * K / Q + 1
    let p (m : ℕ) := min (2 * K) ⌈(U : ℝ) / m⌉₊
    ‖(∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
        if m * k < U then a m * b k * F (m * k) else 0) -
      (∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
        if k / W < p m / W then a m * b k * F (m * k) else 0)‖ ≤
      (M : ℝ) * ((2 * K / Q : ℕ) : ℝ) * X := by
  dsimp only
  let W := 2 * K / Q + 1
  let p (m : ℕ) := min (2 * K) ⌈(U : ℝ) / m⌉₊
  let term (m k : ℕ) := a m * b k * F (m * k)
  have hW : 0 < W := Nat.succ_pos _
  have hterm (m k : ℕ) : ‖term m k‖ ≤ X := by
    dsimp only [term]
    rw [norm_mul, norm_mul]
    have hab := (mul_le_of_le_one_left (norm_nonneg (b k)) (ha m)).trans (hb k)
    exact (mul_le_mul_of_nonneg_left (hF _) (by positivity)).trans (mul_le_of_le_one_left hX hab)
  have hrow (m : ℕ) (hm : m ∈ Ico M (2 * M)) :
      ‖(∑ k ∈ Ico K (2 * K), if m * k < U then term m k else 0) -
        ∑ k ∈ Ico K (2 * K), if k / W < p m / W then term m k else 0‖ ≤
      ((2 * K / Q : ℕ) : ℝ) * X := by
    let l := p m / W * W
    have hl : l ≤ p m := Nat.div_mul_le_self _ _
    have hmp : (0 : ℝ) < m := by exact_mod_cast hM.trans_le (mem_Ico.1 hm).1
    have hlt (k : ℕ) (hk : k ∈ Ico K (2 * K)) : m * k < U ↔ k < p m := by
      change _ ↔ k < min _ _
      rw [lt_min_iff, and_iff_right (mem_Ico.1 hk).2, Nat.lt_ceil, lt_div_iff₀ hmp, mul_comm (k : ℝ)]
      exact_mod_cast Iff.rfl
    have hcut (k : ℕ) : k / W < p m / W ↔ k < l := Nat.div_lt_iff_lt_mul hW
    have heq (k : ℕ) (hk : k ∈ Ico K (2 * K)) :
        (if m * k < U then term m k else 0) - (if k / W < p m / W then term m k else 0) =
          if l ≤ k ∧ k < p m then term m k else 0 := by
      simp only [hlt k hk, hcut k]
      by_cases h₁ : k < l
      · simp [h₁, h₁.trans_le hl, not_le_of_gt h₁]
      · by_cases h₂ : k < p m <;> simp [h₁, h₂, le_of_not_gt h₁]
    have hcard : ((Ico K (2 * K)).filter (fun k => l ≤ k ∧ k < p m)).card ≤ 2 * K / Q := by
      have hsub : (Ico K (2 * K)).filter (fun k => l ≤ k ∧ k < p m) ⊆ Ico l (p m) :=
        fun k hk => mem_Ico.2 (mem_filter.1 hk).2
      have hmod := Nat.mod_add_div (p m) W
      rw [mul_comm W] at hmod
      have hmodlt := Nat.mod_lt (p m) hW
      refine (card_le_card hsub).trans ?_
      rw [Nat.card_Ico]
      change p m % W + l = p m at hmod
      calc
        p m - l = p m % W := by omega
        _ ≤ 2 * K / Q := Nat.le_of_lt_succ hmodlt
    rw [← sum_sub_distrib, sum_congr rfl heq, ← sum_filter]
    calc
      _ ≤ ∑ k ∈ (Ico K (2 * K)).filter (fun k => l ≤ k ∧ k < p m), ‖term m k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ (Ico K (2 * K)).filter (fun k => l ≤ k ∧ k < p m), X :=
        sum_le_sum fun k _ => hterm m k
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hX
  change ‖_ - ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
    if k / W < p m / W then term m k else 0‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hrow).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * M - M = M by omega, mul_assoc]

/-- Page 10 Lemma 3.3 with the product interval in its final sentence.
Approximate each product cutoff by a comparison of bounded integer ranks.
Remove both comparisons using the finite separation theorem. -/
theorem lemma33_product_window : Lemma33UStatement := by
  refine ⟨8 / Real.log 2, ?_⟩
  intro X F M K U U' a b hX hF hM hK ha hb
  let P := (M : ℝ) * K * X
  let S := Ico M (2 * M)
  let T := Ico K (2 * K)
  let term (m k : ℕ) := a m * b k * F (m * k)
  have hP : 0 < P := by dsimp [P]; positivity
  have hinv : P⁻¹ = (X * M * K)⁻¹ := by
    congr 1
    dsimp [P]
    ring
  have hlogEq : 2 * P = 2 * (M : ℝ) * K * X := by dsimp [P]; ring
  have hterm (m k : ℕ) : ‖term m k‖ ≤ X := by
    dsimp only [term]
    rw [norm_mul, norm_mul]
    have hab := (mul_le_of_le_one_left (norm_nonneg (b k)) (ha m)).trans (hb k)
    exact (mul_le_mul_of_nonneg_left (hF _) (by positivity)).trans (mul_le_of_le_one_left hX.le hab)
  by_cases hsmall : P ≤ 1
  · refine ⟨fun _ => 0, fun _ => 0, by simp, by simp, ?_⟩
    simp only [bilinFull, zero_mul, sum_const_zero, norm_zero, mul_zero, zero_add, ← hinv]
    have htriv : ‖bilinBU a b F M K U U'‖ ≤ P := by
      unfold bilinBU
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (K : ℝ) * X)
        fun m _ => ?_).trans_eq ?_)
      · refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hterm m k).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        have hcard := card_filter_le (Ico K (2 * K)) (fun k => U ≤ m * k ∧ m * k < U')
        rw [Nat.card_Ico, show 2 * K - K = K by omega] at hcard
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hX.le
      · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * M - M = M by omega]
        dsimp [P]
        ring
    refine htriv.trans ?_
    rw [inv_eq_one_div, le_div_iff₀ hP]
    exact (mul_le_mul_of_nonneg_right hsmall hP.le).trans (by simpa using hsmall)
  let L := Real.log (2 * P)
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [lt_of_not_ge hsmall])
  let j := ⌈L / Real.log 2⌉₊
  let J := 2 * j
  let Q := 2 ^ J
  let W := 2 * K / Q + 1
  let p (u m : ℕ) := min (2 * K) ⌈(u : ℝ) / m⌉₊
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hW : 0 < W := Nat.succ_pos _
  have hceil : L / Real.log 2 ≤ (j : ℝ) := Nat.le_ceil _
  have hj : (J : ℝ) ≤ 4 / Real.log 2 * L := by
    have hj' := Nat.ceil_lt_add_one (show 0 ≤ L / Real.log 2 from div_nonneg (h2.le.trans hL) h2.le)
    have hL' : 1 ≤ L / Real.log 2 := (le_div_iff₀ h2).2 (by simpa using hL)
    change (j : ℝ) < L / Real.log 2 + 1 at hj'
    push_cast [J]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have hpow : 2 * P ≤ (2 : ℝ) ^ j := by
    rw [← Real.rpow_natCast]
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show Real.log 2 * (L / Real.log 2) = L by field_simp]
    exact (Real.exp_log (by positivity : 0 < 2 * P)).symm
  have hQbig : (2 * P) ^ 2 ≤ (Q : ℝ) := (pow_le_pow_left₀ (by positivity) hpow 2).trans_eq (by
    dsimp [Q, J]
    push_cast
    rw [mul_comm 2 j, pow_mul])
  have hr (n : ℕ) (hn : n ≤ 2 * K) : n / W < 2 ^ J := by
    change n / W < Q
    rw [Nat.div_lt_iff_lt_mul hW]
    have hmod := Nat.mod_add_div (2 * K) Q
    have hlt := Nat.mod_lt (2 * K) hQ
    have hQW : Q * W = Q * (2 * K / Q) + Q := by rw [show W = 2 * K / Q + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega
  let exactPrefix (u : ℕ) := ∑ m ∈ S, ∑ k ∈ T, if m * k < u then term m k else 0
  let rankPrefix (u : ℕ) := ∑ m ∈ S, ∑ k ∈ T, if k / W < p u m / W then term m k else 0
  have herr (u : ℕ) : ‖exactPrefix u - rankPrefix u‖ ≤ P⁻¹ / 2 := by
    refine (product_prefix_rank_error M K u Q (by omega) a b F X hX.le hF ha hb).trans ?_
    have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
    calc
      _ ≤ (M : ℝ) * ((2 * K : ℕ) / (Q : ℝ)) * X := by
        gcongr
        exact Nat.cast_div_le
      _ = 2 * P / (Q : ℝ) := by push_cast; dsimp only [P]; ring
      _ ≤ 2 * P / (2 * P) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hQbig
      _ = _ := by field_simp
  have hsep (u : ℕ) : ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ‖rankPrefix u‖ ≤ (J : ℝ) * ‖bilinFull a' b' F M K‖ := by
    obtain ⟨b', a', hb', ha', hsep⟩ := upper_half_order_cut_bound T S (fun k m => F (m * k)) J
      (fun k => k / W) (fun m => p u m / W)
      (fun k hk => hr k (mem_Ico.1 hk).2.le) (fun m _ => hr (p u m) (min_le_left _ _)) b a
    refine ⟨a', b', ha', hb', ?_⟩
    rw [sum_comm (s := T) (t := S), sum_comm (s := T) (t := S)] at hsep
    simpa only [rankPrefix, term, bilinFull, S, T, smul_eq_mul, mul_comm (b _) (a _),
      mul_comm (b' _) (a' _)] using hsep
  by_cases hUU : U ≤ U'
  · obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := hsep U'
    obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ := hsep U
    have hsplit : bilinBU a b F M K U U' = exactPrefix U' - exactPrefix U := by
      simp only [bilinBU, exactPrefix, S, T, ← sum_sub_distrib, sum_filter, term]
      refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
      by_cases h₁ : m * k < U
      · simp [h₁, h₁.trans_le hUU, not_le_of_gt h₁]
      · by_cases h₂ : m * k < U' <;> simp [h₁, h₂, le_of_not_gt h₁]
    have hbound (a' b' : ℕ → ℂ)
        (h₁' : ‖rankPrefix U'‖ ≤ (J : ℝ) * ‖bilinFull a' b' F M K‖)
        (h₂' : ‖rankPrefix U‖ ≤ (J : ℝ) * ‖bilinFull a' b' F M K‖) :
        ‖bilinBU a b F M K U U'‖ ≤
          (8 / Real.log 2) * Real.log (2 * M * K * X) * ‖bilinFull a' b' F M K‖ +
            (X * M * K)⁻¹ := by
      rw [hsplit, ← hinv, ← hlogEq]
      calc
        _ = ‖(exactPrefix U' - rankPrefix U') -
            (exactPrefix U - rankPrefix U) + (rankPrefix U' - rankPrefix U)‖ := by
          congr 1
          ring
        _ ≤ (‖exactPrefix U' - rankPrefix U'‖ + ‖exactPrefix U - rankPrefix U‖) +
            (‖rankPrefix U'‖ + ‖rankPrefix U‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        _ ≤ (P⁻¹ / 2 + P⁻¹ / 2) +
            ((J : ℝ) * ‖bilinFull a' b' F M K‖ + (J : ℝ) * ‖bilinFull a' b' F M K‖) :=
          add_le_add (add_le_add (herr U') (herr U)) (add_le_add h₁' h₂')
        _ ≤ (P⁻¹ / 2 + P⁻¹ / 2) +
            ((4 / Real.log 2 * L) * ‖bilinFull a' b' F M K‖ +
              (4 / Real.log 2 * L) * ‖bilinFull a' b' F M K‖) := by
          have h := mul_le_mul_of_nonneg_right hj (norm_nonneg (bilinFull a' b' F M K))
          exact add_le_add le_rfl (add_le_add h h)
        _ = _ := by
          change _ = (8 / Real.log 2) * L * _ + _
          ring
    rcases le_total ‖bilinFull a₂ b₂ F M K‖ ‖bilinFull a₁ b₁ F M K‖ with h | h
    · exact ⟨a₁, b₁, ha₁, hb₁, hbound a₁ b₁ h₁ (h₂.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))⟩
    · exact ⟨a₂, b₂, ha₂, hb₂, hbound a₂ b₂ (h₁.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) h₂⟩
  · have hz : bilinBU a b F M K U U' = 0 := by
      unfold bilinBU
      refine sum_eq_zero fun m _ => sum_eq_zero fun k hk => ?_
      obtain ⟨h₁, h₂⟩ := (mem_filter.1 hk).2
      omega
    refine ⟨fun _ => 0, fun _ => 0, by simp, by simp, ?_⟩
    simp only [hz, norm_zero, bilinFull, zero_mul, sum_const_zero, mul_zero, zero_add, ← hinv]
    positivity

end LeanLab.KumchevLiu2007.Lemma33Perron1122
