/-
Teräväinen, Section 10.2, pages 38 to 39.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.BVMax.PrimesUncond
import LeanLab.Teravainen2016.MajorArcSummation

open Finset
open LeanLab.PNTPort.BVMax

namespace LeanLab.Teravainen2016

/-- Subtracting two closed prefixes gives the half-open interval between them. -/
private theorem sum_closed_prefix_sub (f : ℕ → ℝ) {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    (∑ p ∈ Icc 1 (U - 1), f p) - (∑ p ∈ Icc 1 (L - 1), f p) = ∑ p ∈ Ico L U, f p := by
  have hI (n : ℕ) (hn : 1 ≤ n) : Icc 1 (n - 1) = Ico 1 n := by
    ext p
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI U (hL.trans hLU), hI L hL, ← sum_Ico_consecutive f hL hLU]
  ring

/-- The affine prime interval and the unshifted reciprocal-logarithm model
differ in discrete logarithmic mass by at most twice the initial block mass. -/
theorem semilinear_log_prefix_error {K b L U : ℕ} (hb : b ≤ K) (hL : 2 ≤ K * L)
    (hLU : L ≤ U) :
    |(∑ m ∈ Ico (K * L + b) (K * U + b), 1 / Real.log (m : ℝ)) -
      K * ∑ n ∈ Ico L U, 1 / Real.log (K * n : ℕ)| ≤
        2 * (K : ℝ) / Real.log (K * L : ℕ) := by
  let f (m : ℕ) := 1 / Real.log (m : ℝ)
  have hf {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : f n ≤ f m := by
    have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact one_div_le_one_div_of_le (Real.log_pos hmR)
      (Real.log_le_log (by linarith) (by exact_mod_cast hmn))
  have hf0 {m : ℕ} (hm : 2 ≤ m) : 0 ≤ f m := by
    have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact one_div_nonneg.mpr (Real.log_pos hmR).le
  have hKL (n : ℕ) (hn : L ≤ n) : 2 ≤ K * n := hL.trans (Nat.mul_le_mul_left K hn)
  have hshiftLower : 0 ≤ ∑ n ∈ Ico L U, (f (K * n) - f (K * n + b)) := by
    refine sum_nonneg (fun n hn => sub_nonneg.mpr ?_)
    exact hf (hKL n (mem_Ico.mp hn).1) (Nat.le_add_right _ _)
  have hshiftUpper :
      (∑ n ∈ Ico L U, (f (K * n) - f (K * n + b))) ≤ f (K * L) - f (K * U) := by
    calc
      _ ≤ ∑ n ∈ Ico L U, (f (K * n) - f (K * (n + 1))) := by
        refine sum_le_sum (fun n hn => sub_le_sub_left (hf ?_ ?_) _)
        · exact (hKL n (mem_Ico.mp hn).1).trans (Nat.le_add_right _ _)
        · rw [Nat.mul_succ]
          exact Nat.add_le_add_left hb _
      _ = _ := by
        calc
          _ = -(∑ n ∈ Ico L U, (f (K * (n + 1)) - f (K * n))) := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl (fun n _ => by ring)
          _ = _ := by
            rw [sum_Ico_sub (fun n => f (K * n)) hLU]
            ring
  have hbL : 2 ≤ K * L + b := hL.trans (Nat.le_add_right _ _)
  obtain ⟨he0, he⟩ := reciprocal_log_progression_sum_error (K := K) (b := b) hLU hbL
  change 0 ≤ K * (∑ n ∈ Ico L U, f (K * n + b)) -
    (∑ m ∈ Ico (K * L + b) (K * U + b), f m) at he0
  change K * (∑ n ∈ Ico L U, f (K * n + b)) -
    (∑ m ∈ Ico (K * L + b) (K * U + b), f m) ≤
      K * (f (K * L + b) - f (K * U + b)) at he
  rw [sum_sub_distrib] at hshiftLower hshiftUpper
  have hs0 := mul_nonneg (Nat.cast_nonneg K) hshiftLower
  have hs := mul_le_mul_of_nonneg_left hshiftUpper (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have hfU := hf0 (hKL U hLU)
  have hfUb := hf0 ((hKL U hLU).trans (Nat.le_add_right _ b))
  have hfLb := hf hL (Nat.le_add_right _ b)
  have hfK := mul_le_mul_of_nonneg_left hfLb (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have hfUK := mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hfU
  have hfUbK := mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hfUb
  change |(∑ m ∈ Ico (K * L + b) (K * U + b), f m) -
      K * ∑ n ∈ Ico L U, f (K * n)| ≤ 2 * K / Real.log (K * L : ℕ)
  rw [show (2 : ℝ) * K / Real.log (K * L : ℕ) = 2 * (K * f (K * L)) by dsimp [f]; ring]
  have hsign : (∑ m ∈ Ico (K * L + b) (K * U + b), f m) -
      K * (∑ n ∈ Ico L U, f (K * n)) ≤ 0 := by
    linarith only [he0, hs0]
  rw [abs_of_nonpos hsign]
  linarith only [he, hs, hfK, hfUK, hfUbK]

/-- The theorem of Bombieri and Vinogradov on the product moduli controls all affine prefixes
in the semilinear prime discrepancy. -/
theorem semilinear_prefix_of_bvPi (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X K b L U : ℕ), 2 ≤ X → 0 < K → b ≤ K → 2 ≤ K * L →
        L ≤ U → K * U + b ≤ X + 1 →
      ∀ (S : Finset ℕ) (a : ℕ → ℕ),
        (∀ d ∈ S, 1 ≤ d ∧ (a d).Coprime (K * d) ∧
          (K * d : ℝ) ≤ Real.sqrt X / Real.log X ^ B) →
      (∑ d ∈ S,
        |(((Ico (K * L + b) (K * U + b)).filter
          (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) -
          K / ((K * d).totient : ℝ) * ∑ n ∈ Ico L U, 1 / Real.log (K * n : ℕ)|) ≤
        2 * C * X / Real.log X ^ A + 2 * K * S.card / Real.log (K * L : ℕ) := by
  classical
  obtain ⟨B, hB, C, hC⟩ := bvPi A hA
  refine ⟨B, hB, max C 0, le_max_right _ _, ?_⟩
  intro X K b L U hX hK hb hL hLU hUX S a hS
  let lo := K * L + b
  let hi := K * U + b
  let e (y q r : ℕ) := piN y q r - liN y / q.totient
  let r (q : ℕ) := if (a (q / K)).Coprime q then a (q / K) else 1
  have hr (q : ℕ) : (r q).Coprime q := by
    unfold r
    split
    · assumption
    · exact Nat.coprime_one_left q
  have hrK (d : ℕ) (hd : d ∈ S) : r (K * d) = a d := by
    simp only [r, Nat.mul_div_cancel_left d hK]
    split
    · rfl
    · rename_i h
      exact (h (hS d hd).2.1).elim
  have hmul : Function.Injective (fun d : ℕ => K * d) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  have hImage : S.image (fun d : ℕ => K * d) ⊆
      Icc 1 ⌊Real.sqrt (X : ℝ) / Real.log X ^ B⌋₊ := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨Nat.mul_pos hK (hS d hd).1, Nat.le_floor (by simpa only [Nat.cast_mul] using (hS d hd).2.2)⟩
  have hlogX : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hBV (y : ℕ) (hy : y ≤ X) :
      ∑ d ∈ S, |e y (K * d) (a d)| ≤ max C 0 * X / Real.log X ^ A := by
    have hBound := hC X (by exact_mod_cast hX) r hr (fun _ => (y : ℝ))
      (fun _ => ⟨Nat.cast_nonneg y, by exact_mod_cast hy⟩)
    simp only [piAP, liD, Nat.floor_natCast] at hBound
    calc
      _ = ∑ q ∈ S.image (fun d : ℕ => K * d), |e y q (r q)| := by
        rw [sum_image (fun _ _ _ _ heq => hmul heq)]
        exact sum_congr rfl (fun d hd => by rw [hrK d hd])
      _ ≤ ∑ q ∈ Icc 1 ⌊Real.sqrt (X : ℝ) / Real.log X ^ B⌋₊, |e y q (r q)| :=
        sum_le_sum_of_subset_of_nonneg hImage (fun q _ _ => abs_nonneg _)
      _ ≤ C * X / Real.log X ^ A := hBound
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
          (Real.rpow_nonneg hlogX.le _)
  have hlo : 1 ≤ lo := by dsimp [lo]; omega
  have hlohi : lo ≤ hi := Nat.add_le_add_right (Nat.mul_le_mul_left K hLU) b
  have hhi : hi - 1 ≤ X := by
    change K * U + b ≤ X + 1 at hUX
    dsimp [hi]
    omega
  have hLi : liN (hi - 1) - liN (lo - 1) =
      ∑ p ∈ Ico lo hi, 1 / Real.log (p : ℝ) :=
    sum_closed_prefix_sub _ hlo hlohi
  have hLiError := semilinear_log_prefix_error hb hL hLU
  change |(∑ p ∈ Ico lo hi, 1 / Real.log (p : ℝ)) -
    K * ∑ n ∈ Ico L U, 1 / Real.log (K * n : ℕ)| ≤ _ at hLiError
  have hIndividual (d : ℕ) (hd : d ∈ S) :
      |(((Ico lo hi).filter (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) -
        K / ((K * d).totient : ℝ) * ∑ n ∈ Ico L U, 1 / Real.log (K * n : ℕ)| ≤
      |e (hi - 1) (K * d) (a d)| + |e (lo - 1) (K * d) (a d)| +
        2 * K / Real.log (K * L : ℕ) := by
    have hPi : piN (hi - 1) (K * d) (a d) - piN (lo - 1) (K * d) (a d) =
        (((Ico lo hi).filter (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) := by
      simpa only [piN, Nat.ModEq, and_comm, sum_boole] using
        (sum_closed_prefix_sub
          (fun p => if p.Prime ∧ p ≡ a d [MOD K * d] then (1 : ℝ) else 0) hlo hlohi)
    have hphi : (1 : ℝ) ≤ ((K * d).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hK (hS d hd).1)
    let M := ∑ n ∈ Ico L U, 1 / Real.log (K * n : ℕ)
    have hdecomp :
        piN (hi - 1) (K * d) (a d) - piN (lo - 1) (K * d) (a d) -
          K / ((K * d).totient : ℝ) * M =
        (e (hi - 1) (K * d) (a d) - e (lo - 1) (K * d) (a d)) +
          (liN (hi - 1) - liN (lo - 1) - K * M) / ((K * d).totient : ℝ) := by
      dsimp [e]
      ring
    change |(((Ico lo hi).filter (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) -
      K / ((K * d).totient : ℝ) * M| ≤ _
    rw [← hPi, hdecomp]
    refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hphi), hLi]
    exact (div_le_self (abs_nonneg _) hphi).trans hLiError
  have hlow : lo - 1 ≤ X := (Nat.sub_le_sub_right hlohi 1).trans hhi
  calc
    _ ≤ ∑ d ∈ S,
        (|e (hi - 1) (K * d) (a d)| + |e (lo - 1) (K * d) (a d)| +
          2 * K / Real.log (K * L : ℕ)) := sum_le_sum hIndividual
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hUp := hBV (hi - 1) hhi
      have hDown := hBV (lo - 1) hlow
      linear_combination hUp + hDown

/-- The weighted semilinear major arc estimate before substituting the
frequency and modulus cutoffs in display 7.3. -/
theorem semilinear_major_arc_finite (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X K b L N : ℕ), 2 ≤ X → 0 < K → b ≤ K → 2 ≤ K * L →
        K * (L + N) + b ≤ X + 1 → b.Coprime K →
      ∀ (S : Finset ℕ),
        (∀ d ∈ S, 1 ≤ d ∧ K.Coprime d ∧
          (K * d : ℝ) ≤ Real.sqrt X / Real.log X ^ B) →
      ∀ (w : ℕ → ℝ), (∀ d ∈ S, |w d| ≤ 1) → ∀ α : ℝ,
      ‖∑ j ∈ range N, eC (-(α * j)) *
        ((∑ d ∈ S, w d * ((if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0) -
          K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ))) : ℝ)‖ ≤
        (1 + 2 * Real.pi * distInt α * N) *
          (2 * C * X / Real.log X ^ A + 2 * K * S.card / Real.log (K * L : ℕ)) := by
  classical
  obtain ⟨B, hB, C, hC, hPrefix⟩ := semilinear_prefix_of_bvPi A hA
  refine ⟨B, hB, C, hC, ?_⟩
  intro X K b L N hX hK hb hL hXright hCoprime S hS w hw α
  let a (d : ℕ) := if h : K.Coprime d then (Nat.chineseRemainder h b 1 : ℕ) else 1
  have ha (d : ℕ) (hd : d ∈ S) : K.Coprime d ∧ a d ≡ b [MOD K] ∧ a d ≡ 1 [MOD d] := by
    have h := (hS d hd).2.1
    exact ⟨h, by simpa only [a, dite_eq_left h] using (Nat.chineseRemainder h b 1).property⟩
  have hProduct (d : ℕ) (hd : d ∈ S) : (a d).Coprime (K * d) := by
    obtain ⟨_, hModK, hModD⟩ := ha d hd
    rw [Nat.coprime_mul_iff_right]
    constructor
    · simpa only [Nat.Coprime, hModK.gcd_eq] using hCoprime
    · simp only [Nat.Coprime, hModD.gcd_eq, Nat.gcd_one_left]
  apply semilinear_twist_le_of_prefix_discrepancies hK S a ha w hw
    (fun d j => K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ)) α
  intro k hk
  have hXk := (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add_left hk L)) b).trans hXright
  have h := hPrefix X K b L (L + k) hX hK hb hL (Nat.le_add_right L k) hXk S a
    (fun d hd => ⟨(hS d hd).1, hProduct d hd, (hS d hd).2.2⟩)
  have hMain (d : ℕ) :
      K / ((K * d).totient : ℝ) * (∑ n ∈ Ico L (L + k), 1 / Real.log (K * n : ℕ)) =
        ∑ j ∈ range k, K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  simpa only [hMain] using h

/-- A fixed logarithmic power with a constant factor is eventually bounded
by any strictly positive real power. -/
private theorem eventually_mul_log_rpow_le_rpow (D r s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, D * Real.log x ^ r ≤ x ^ s := by
  have h := ((isLittleO_log_rpow_rpow_atTop r hs).const_mul_left D).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] at hx
  exact (le_abs_self _).trans hx

/-- Section 10.2, display 10.1 on the major arcs. The index interval starts
at L and has length at most L, including every prefix of that interval. -/
theorem semilinear_major_arc {ρ : ℝ} (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (B E A : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ L₀ : ℕ,
      ∀ L K b N D : ℕ, L₀ ≤ L → 0 < K → b < K → b.Coprime K → N ≤ L →
        (K : ℝ) ≤ Real.log L ^ B → (D : ℝ) ≤ (L : ℝ) ^ ρ →
      ∀ (S : Finset ℕ), (∀ d ∈ S, d ∈ Icc 1 D ∧ K.Coprime d) →
      ∀ (w : ℕ → ℝ), (∀ d ∈ S, |w d| ≤ 1) →
      ∀ α : ℝ, distInt α * L ≤ Real.log L ^ E →
      ‖∑ j ∈ range N, eC (-(α * j)) *
        ((∑ d ∈ S, w d * ((if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0) -
          K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ))) : ℝ)‖ ≤
        M * L / Real.log L ^ A := by
  let P := A + E
  let H := P + B + 1
  obtain ⟨V, hV, C, hC, hBV⟩ :=
    semilinear_major_arc_finite (H : ℝ) (by dsimp [H]; positivity)
  have hCut := eventually_mul_log_rpow_le_rpow (3 ^ V) ((B : ℝ) + V) (1 / 2 - ρ)
    (by linarith)
  have hEdge := eventually_mul_log_rpow_le_rpow 1 (↑(B + P)) (1 - ρ) (by linarith)
  have hNat := tendsto_natCast_atTop_atTop.eventually (hCut.and hEdge)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp hNat
  refine ⟨(1 + 2 * Real.pi) * (6 * C + 2), by positivity, max L₁ 4, ?_⟩
  intro L K b N D hL₀ hK hb hbK hN hKlog hD S hS w hw α hα
  obtain ⟨hCutL, hEdgeL⟩ := hL₁ L ((le_max_left _ _).trans hL₀)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L from (le_max_right _ _).trans hL₀)
  have hLpos : (0 : ℝ) < L := by linarith
  have hLogL : 1 ≤ Real.log (L : ℝ) := by
    apply ((Real.lt_log_iff_exp_lt hLpos).mpr ?_).le
    linarith [Real.exp_one_lt_d9]
  have hLogLpos : 0 < Real.log (L : ℝ) := by linarith
  rw [one_mul, Real.rpow_natCast] at hEdgeL
  have hKleL : (K : ℝ) ≤ L := by
    calc
      _ ≤ Real.log L ^ B := hKlog
      _ ≤ Real.log L ^ (B + P) := pow_le_pow_right₀ hLogL (by omega)
      _ ≤ (L : ℝ) ^ (1 - ρ) := hEdgeL
      _ ≤ (L : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  let X := 3 * K * L
  have hKLle : L ≤ K * L := by
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ K by omega)
  have hLleX : L ≤ X := by
    dsimp [X]
    calc
      L ≤ K * L := hKLle
      _ ≤ (3 * K) * L := by
        exact Nat.mul_le_mul_right L (by omega)
  have hLX : (L : ℝ) ≤ X := by exact_mod_cast hLleX
  have hXpos : (0 : ℝ) < X := hLpos.trans_le hLX
  have hXeq : (X : ℝ) = 3 * K * L := by simp [X]
  have hX3 : (X : ℝ) ≤ (L : ℝ) ^ (3 : ℕ) := by
    rw [hXeq]
    calc
      _ ≤ 3 * (L : ℝ) * L := by gcongr
      _ ≤ _ := by
        have h : (0 : ℝ) ≤ L - 3 := by linarith
        nlinarith only [mul_nonneg (sq_nonneg (L : ℝ)) h]
  have hLogXlower := Real.log_le_log hLpos hLX
  have hLogX : 0 < Real.log (X : ℝ) := hLogLpos.trans_le hLogXlower
  have hLogXupper : Real.log (X : ℝ) ≤ 3 * Real.log (L : ℝ) := by
    have h := Real.log_le_log hXpos hX3
    rwa [Real.log_pow] at h
  have hProdCut : (K : ℝ) * D ≤ Real.sqrt X / Real.log X ^ V := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLogX _)).mpr
    calc
      _ ≤ (Real.log L ^ B) * ((L : ℝ) ^ ρ) * (3 * Real.log L) ^ V := by
        exact mul_le_mul (mul_le_mul hKlog hD (Nat.cast_nonneg D) (by positivity))
          (Real.rpow_le_rpow hLogX.le hLogXupper hV.le) (by positivity) (by positivity)
      _ = 3 ^ V * Real.log L ^ ((B : ℝ) + V) * (L : ℝ) ^ ρ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hLogLpos.le,
          Real.rpow_add hLogLpos, Real.rpow_natCast]
        ring
      _ ≤ (L : ℝ) ^ (1 / 2 - ρ) * (L : ℝ) ^ ρ :=
        mul_le_mul_of_nonneg_right hCutL (by positivity)
      _ = Real.sqrt L := by
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hLX
  have hSrange (d : ℕ) (hd : d ∈ S) : 1 ≤ d ∧ K.Coprime d ∧
      (K * d : ℝ) ≤ Real.sqrt X / Real.log X ^ V := by
    obtain ⟨hDmem, hCop⟩ := hS d hd
    exact ⟨(mem_Icc.mp hDmem).1, hCop, (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (mem_Icc.mp hDmem).2) (Nat.cast_nonneg K)).trans hProdCut⟩
  have hX2 : 2 ≤ X := by
    exact_mod_cast (show (2 : ℝ) ≤ (X : ℝ) by linarith)
  have hKL2 : 2 ≤ K * L := by
    have hL2 : (2 : ℝ) ≤ (K * L : ℕ) := by
      have hcast : (L : ℝ) ≤ (K * L : ℕ) := by exact_mod_cast hKLle
      linarith
    exact_mod_cast hL2
  have hEnds : K * (L + N) + b ≤ X + 1 := by
    have h := Nat.mul_le_mul_left K (Nat.add_le_add_left hN L)
    have hbL : b ≤ K * L := hb.le.trans (by
      have hL : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
      simpa only [mul_one] using Nat.mul_le_mul_left K hL)
    simp only [Nat.mul_add] at h ⊢
    have hXnat : X = 3 * (K * L) := by dsimp [X]; ring
    omega
  have hSCard : (S.card : ℝ) ≤ D := by
    have hsub : S ⊆ Icc 1 D := fun d hd => (hS d hd).1
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show S.card ≤ D by omega)
  have hFirst : 2 * C * X / Real.log X ^ (H : ℝ) ≤ 6 * C * L / Real.log L ^ P := by
    have hnumer : 2 * C * (X : ℝ) ≤ 6 * C * (Real.log L ^ B) * L := by
      rw [hXeq]
      calc
        _ = 6 * C * (K : ℝ) * L := by ring
        _ ≤ _ := by gcongr
    have hDenom : Real.log L ^ (P + B) ≤ Real.log X ^ (H : ℝ) := by
      rw [Real.rpow_natCast]
      exact (pow_le_pow_left₀ hLogLpos.le hLogXlower _).trans
        (pow_le_pow_right₀ (hLogL.trans hLogXlower) (Nat.le_succ _))
    calc
      _ ≤ (6 * C * (Real.log L ^ B) * L) / Real.log L ^ (P + B) :=
        div_le_div₀ (by positivity) hnumer (by positivity) hDenom
      _ = _ := by rw [pow_add]; field_simp
  have hSecond : 2 * K * S.card / Real.log (K * L : ℕ) ≤ 2 * L / Real.log L ^ P := by
    have hlogKL : 1 ≤ Real.log (K * L : ℕ) :=
      hLogL.trans (Real.log_le_log hLpos (by exact_mod_cast hKLle))
    calc
      _ ≤ 2 * (K : ℝ) * S.card := div_le_self (by positivity) hlogKL
      _ ≤ 2 * (Real.log L ^ B) * (L : ℝ) ^ ρ := by gcongr; exact hSCard.trans hD
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hLogLpos _)).mpr
        calc
          _ = 2 * Real.log L ^ (B + P) * (L : ℝ) ^ ρ := by rw [pow_add]; ring
          _ ≤ 2 * (L : ℝ) ^ (1 - ρ) * (L : ℝ) ^ ρ := by gcongr
          _ = 2 * L := by
            rw [mul_assoc, ← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one]
  have hPhase : 1 + 2 * Real.pi * distInt α * N ≤ (1 + 2 * Real.pi) * Real.log L ^ E := by
    have hdist : 0 ≤ distInt α := abs_nonneg _
    have hαN : distInt α * N ≤ Real.log L ^ E :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hdist).trans hα
    have hpow : 1 ≤ Real.log (L : ℝ) ^ E := one_le_pow₀ hLogL
    nlinarith only [mul_le_mul_of_nonneg_left hαN (show (0 : ℝ) ≤ 2 * Real.pi by positivity), hpow]
  have hFin := hBV X K b L N hX2 hK hb.le hKL2 hEnds hbK S hSrange w hw α
  refine hFin.trans ?_
  calc
    _ ≤ ((1 + 2 * Real.pi) * Real.log L ^ E) *
        (6 * C * L / Real.log L ^ P + 2 * L / Real.log L ^ P) :=
      mul_le_mul hPhase (add_le_add hFirst hSecond) (by positivity) (by positivity)
    _ = _ := by
      dsimp [P]
      rw [pow_add]
      field_simp

#print axioms sum_closed_prefix_sub
#print axioms semilinear_log_prefix_error
#print axioms semilinear_prefix_of_bvPi
#print axioms semilinear_major_arc_finite
#print axioms eventually_mul_log_rpow_le_rpow
#print axioms semilinear_major_arc

end LeanLab.Teravainen2016
