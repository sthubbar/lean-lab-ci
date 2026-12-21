/-
Kumchev and Liu 2007, P0088 page 15, the prime input to hypothesis A1.2.
At the equal-window endpoint the maximal prime-counting estimate suffices.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp557b
import LeanLab.KumchevLiu2007.Prep1121KLMajorModels711
import LeanLab.KumchevLiu2007.Eq33RouteF
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_prefix

namespace LeanLab.KumchevLiu2007.Task889

open Filter Finset Task556a Task768e LeanLab.PNTPort.BVMax
open scoped BigOperators

/-- Prime counting on subintervals of the equal-window endpoint on page 15.
Use the maximal prime-counting theorem and the finite prefix identities. -/
theorem siegel_walfisz_subinterval_equal_window (A B : ℝ) (hA : 0 < A) (_hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ u ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C * X * Real.log X ^ (-A) := by
  classical
  obtain ⟨D, _, K, hBV⟩ := bvPi_of (bvTheta_of Task557b.maximal_psi_bv) A hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteF.log_rpow_le_eventually (B + D) (1 / 2) 1 (by norm_num) one_pos)
  let C := max K 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2 * C, max T 2, by positivity, le_max_right _ _, ?_⟩
  intro X hX q hq hqB b hb u v hu huv hv
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hqD : (q : ℝ) ≤ Real.sqrt X / Real.log X ^ D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ ≤ Real.log X ^ B * Real.log X ^ D :=
        mul_le_mul_of_nonneg_right hqB (Real.rpow_nonneg hL.le _)
      _ = Real.log X ^ (B + D) := (Real.rpow_add hL _ _).symm
      _ ≤ Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
  have hmem : q ∈ Finset.Icc 1 ⌊Real.sqrt X / Real.log X ^ D⌋₊ :=
    Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqD⟩
  let a (r : ℕ) := if r = q then b else 1
  have ha (r : ℕ) : (a r).Coprime r := by
    by_cases hr : r = q
    · subst r
      simpa [a] using hb
    · simp [a, hr]
  let E (w : ℝ) := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
    - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ range ⌈w⌉₊, 1 / Real.log (n : ℝ)
  have hprefix (w : ℝ) (hw0 : 0 ≤ w) (hwX : w ≤ X) : |E w| ≤ C * X * Real.log X ^ (-A) := by
    let M := ⌈w⌉₊ - 1
    have hMw : (M : ℝ) ≤ w := by
      by_cases hw : ⌈w⌉₊ = 0
      · simpa [M, hw] using hw0
      · have hw1 : 1 ≤ ⌈w⌉₊ := by omega
        dsimp only [M]
        rw [Nat.cast_sub hw1, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hw0]
    have hπ : piAP (M : ℝ) q b =
        (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ) := by
      rw [piAP, Nat.floor_natCast, piN]
      congr 1
      symm
      apply Nat.subtype_card
      intro n
      simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq, Int.natCast_modEq_iff, Nat.ModEq,
        ← Nat.lt_ceil]
      constructor
      · rintro ⟨⟨_, hnM⟩, hmod, hp⟩
        have hn : n < ⌈w⌉₊ := by dsimp [M] at hnM; omega
        exact ⟨hp, hn, hmod⟩
      · rintro ⟨hp, hn, hmod⟩
        refine ⟨⟨hp.one_lt.le, ?_⟩, hmod, hp⟩
        dsimp [M]
        omega
    have hli : liD (M : ℝ) = ∑ n ∈ range ⌈w⌉₊, 1 / Real.log (n : ℝ) := by
      rw [liD, Nat.floor_natCast, liN]
      apply sum_subset
      · intro n hn
        obtain ⟨_, hnM⟩ := mem_Icc.mp hn
        apply mem_range.mpr
        dsimp [M] at hnM
        omega
      · intro n hn hn'
        have hnlt := mem_range.mp hn
        have hn0 : n = 0 := by
          by_contra hne
          apply hn'
          refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, ?_⟩
          dsimp [M]
          omega
        simp [hn0]
    have hsum := hBV X hX2 a ha (fun _ => (M : ℝ))
      (fun _ => ⟨Nat.cast_nonneg _, hMw.trans hwX⟩)
    have hsingle := Finset.single_le_sum
      (f := fun r => |piAP (M : ℝ) r (a r) - liD (M : ℝ) / r.totient|)
      (fun _ _ => abs_nonneg _) hmem
    have habs := hsingle.trans hsum
    have haeq : a q = b := by simp [a]
    rw [haeq, hπ, hli] at habs
    calc
      |E w| ≤ K * X / Real.log X ^ A := by
        simpa only [E, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using habs
      _ ≤ C * X / Real.log X ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [Real.rpow_neg hL.le, div_eq_mul_inv]
  rw [LEAF_prime_count_prefix_identity q b u v huv, LEAF_log_sum_prefix_identity u v huv]
  have heq :
      (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ) -
        (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) -
        (1 / (Nat.totient q : ℝ)) *
          ((∑ n ∈ range ⌈v⌉₊, 1 / Real.log (n : ℝ)) -
            (∑ n ∈ range ⌈u⌉₊, 1 / Real.log (n : ℝ))) = E v - E u := by
    dsimp [E]
    ring
  rw [heq]
  calc
    _ ≤ |E v| + |E u| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E v) (-(E u))
    _ ≤ C * X * Real.log X ^ (-A) + C * X * Real.log X ^ (-A) :=
      add_le_add (hprefix v (hu.trans huv) hv) (hprefix u hu (huv.trans hv))
    _ = _ := by ring

private theorem character_of_residue_counts {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (M E : ℝ) (hE : 0 ≤ E)
    (hcounts : ∀ b : ZMod q, IsUnit b →
      |((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℝ) - M / q.totient| ≤ E) :
    ‖(∑ n ∈ S, χ n) - (if χ = 1 then (M : ℂ) else 0)‖ ≤ q * E := by
  classical
  let N := fun b : ZMod q => (S.filter (fun n : ℕ => (n : ZMod q) = b)).card
  have hgroup : (∑ n ∈ S, χ n) = ∑ b : ZMod q, χ b * (N b : ℂ) := by
    rw [← Finset.sum_fiberwise' S (fun n : ℕ => (n : ZMod q)) χ]
    simp [N, mul_comm]
  have hχsum : (∑ b : ZMod q, χ b) = if χ = 1 then (q.totient : ℂ) else 0 := by
    split_ifs with hχ
    · subst χ
      rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · exact MulChar.sum_eq_zero_of_ne_one hχ
  have htotient : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hmain : (∑ b : ZMod q, χ b * ((M / (q.totient : ℝ) : ℝ) : ℂ)) =
      if χ = 1 then (M : ℂ) else 0 := by
    rw [← Finset.sum_mul, hχsum]
    split_ifs
    · push_cast
      field_simp
    · exact zero_mul _
  rw [hgroup, ← hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, E := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : IsUnit b
      · rw [← mul_sub, norm_mul]
        calc
          _ ≤ 1 * ‖(N b : ℂ) - ((M / (q.totient : ℝ) : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one b) (norm_nonneg _)
          _ ≤ E := by
            simpa only [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs] using hcounts b hb
      · simpa [MulChar.map_nonunit χ hb] using hE
    _ = q * E := by simp

/-- The corrected prime-character discrepancy at the endpoint where the prime window
is the full interval from zero to X. The smooth main term is unweighted. -/
theorem prime_defect_equal_window (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ X →
        ‖Prep1121KLMajor.primeDefect χ X X u v‖ ≤ C * X * Real.log X ^ (-A) := by
  classical
  obtain ⟨C, X0, hC, hX0, hSW⟩ :=
    siegel_walfisz_subinterval_equal_window (A + B) B (by linarith) hB
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  let _ : NeZero q := ⟨by omega⟩
  let J := Ico ⌈u⌉₊ ⌈v⌉₊
  let S := J.filter Nat.Prime
  let M := ∑ n ∈ J, 1 / Real.log (n : ℝ)
  let E := C * X * Real.log X ^ (-(A + B))
  have hX2 := hX0.trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hwindow : (primeWindow X X).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) = J := by
    ext n
    simp only [primeWindow, mem_filter, mem_range, J, mem_Ico]
    constructor
    · rintro ⟨_, hnu, hnv⟩
      exact ⟨Nat.ceil_le.mpr hnu, Nat.lt_ceil.mpr hnv⟩
    · rintro ⟨hnu, hnv⟩
      have hnu' := Nat.ceil_le.mp hnu
      have hnv' := Nat.lt_ceil.mp hnv
      have hnX : (n : ℝ) < X := hnv'.trans_le hv
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hnX.le), by simp, hnX⟩, hnu', hnv'⟩
  have hM : M = ∑ n ∈ Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ) := by
    rw [LEAF_log_sum_prefix_identity u v huv]
    exact Finset.sum_Ico_eq_sub _ (Nat.ceil_mono huv)
  have hc (b : ZMod q) (hb : IsUnit b) :
      |((S.filter (fun n : ℕ => (n : ZMod q) = b)).card : ℝ) - M / q.totient| ≤ E := by
    have hb' : b.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hb)
    have hcard : (S.filter (fun n : ℕ => (n : ZMod q) = b)).card =
        Nat.card {p : ℕ | p.Prime ∧ u ≤ p ∧ p < v ∧ p ≡ b.val [ZMOD q]} := by
      symm
      apply Nat.subtype_card
      intro n
      simp only [S, J, mem_filter, mem_Ico, Set.mem_ofPred_eq, Nat.ceil_le, Nat.lt_ceil]
      rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      tauto
    rw [hcard, hM]
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hSW X hX q hq hqB b.val hb' u v hu huv hv
  have hdef : Prep1121KLMajor.primeDefect χ X X u v = (∑ n ∈ S, χ n) -
      (if χ = 1 then (M : ℂ) else 0) := by
    rw [Prep1121KLMajor.primeDefect, hwindow, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1
    split_ifs <;> simp [M, Complex.ofReal_sum]
  have hbound : ‖Prep1121KLMajor.primeDefect χ X X u v‖ ≤ (q : ℝ) * E := by
    have h := character_of_residue_counts χ S M E hE hc
    by_cases hχ : χ = 1
    · rw [hdef]
      simpa only [hχ, ite_true] using h
    · rw [hdef]
      simpa only [hχ, ite_false] using h
  calc
    _ ≤ (q : ℝ) * E := hbound
    _ ≤ Real.log X ^ B * E := mul_le_mul_of_nonneg_right hqB hE
    _ = _ := by
      unfold E
      calc
        _ = C * X * (Real.log X ^ B * Real.log X ^ (-(A + B))) := by ring
        _ = _ := by rw [← Real.rpow_add hL, show B + -(A + B) = -A by ring]

/-- The reciprocal-logarithm prefix count at the full-window endpoint.
This covers all positive moduli in the logarithmic range. -/
theorem prefix_count_sum_equal_window (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ w : ℝ, 0 ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)| ≤
          C * X * (Real.log X) ^ (-A) := by
  obtain ⟨C, X0, hC, hX0, h⟩ := siegel_walfisz_subinterval_equal_window A B hA hB
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X hX q hq hqB b hb w hw hwX
  have hcount :
      {p : ℕ | p.Prime ∧ (0 : ℝ) ≤ p ∧ p < w ∧ p ≡ b [ZMOD q]} =
        {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} := by
    ext p
    simp
  have hbnd := h X hX q hq hqB b hb 0 w le_rfl hw hwX
  rw [hcount, LEAF_log_sum_prefix_identity 0 w hw] at hbnd
  simpa using hbnd

/-- The integral-main-term prefix leaf at epsilon equal to five sixths.
The finite sum differs from the integral by at most four. -/
theorem siegel_walfisz_prefix_equal_window (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    type_of% (LEAF_siegel_walfisz_prefix A hA B hB (5 / 6) (by norm_num) le_rfl) := by
  obtain ⟨C, X0, hC, _, h⟩ := prefix_count_sum_equal_window A B hA hB
  obtain ⟨T, hT⟩ := LEAF_prefix_log_sum_li_envelope A hA (5 / 6) (by norm_num)
  have hwindow (X : ℝ) : windowY X (5 / 6) = X := by unfold windowY; norm_num
  refine ⟨C + 1, max X0 T, by linarith, ?_⟩
  intro X hX q hq hqB b hb w hw hwX
  rw [hwindow] at hw ⊢
  have hw0 : 0 ≤ w := by simpa using hw
  have hi := LEAF_prefix_log_sum_li_uniform w
  have ha := h X ((le_max_left _ _).trans hX) q hq hqB b hb w hw0 hwX
  have h4 : 4 ≤ X * (Real.log X) ^ (-A) := by
    simpa only [hwindow] using hT X ((le_max_right _ _).trans hX)
  have hφ : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr (by omega : 0 < q))
  let F := 1 / (Nat.totient q : ℝ)
  let S := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)
  let I := ∫ t in Set.Ioc 2 w, 1 / Real.log t
  let N := (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hF1 : F ≤ 1 := by dsimp [F]; rwa [div_le_one (by linarith)]
  change |N - F * I| ≤ (C + 1) * X * (Real.log X) ^ (-A)
  calc
    _ = |(N - F * S) + F * (S - I)| := by congr 1; ring
    _ ≤ |N - F * S| + F * |S - I| := by
      simpa [abs_mul, abs_of_nonneg hF] using abs_add_le (N - F * S) (F * (S - I))
    _ ≤ C * X * (Real.log X) ^ (-A) + 4 := by
      exact add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) hF1).trans hi)
    _ ≤ _ := by linarith only [h4]

end LeanLab.KumchevLiu2007.Task889
