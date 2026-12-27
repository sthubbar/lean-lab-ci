/-
Job BHPS, Opus wave. Refutation of the leaf `upper_self_scaled_moment_many_characters`
of LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution, stated in
namespace LeanLab.BHP1997.Upper312Route.

VERBATIM COPY: the target module has an import closure of 186 modules, too long to build
here. Every name in the statement is defined in a module that
Refute_upper_self_scaled_mean_square_210 imports, so this file imports that module and
states the exact negation of the leaf, with the leaf's binders and body copied character
for character inside the negation.

The leaf is false as stated, for the same reason as the modulus one leaf: the prefix
distribution hypothesis does not control windows of length about sieveQ. The balanced
block family of Refute_upper_self_scaled_mean_square_210, set to zero at k = 0, meets both
hypotheses at density zero. At modulus 2 the character sum contains the principal
character, which keeps the odd terms of each window; on a window inside one block the
odd terms all carry the same sign, so the principal term alone has mean square at least
sieveQ^2 Y / 512 at z = sieveQ / Y, which beats C (2 sieveQ)^2 Y / log x for large x.
The odd window lower bound and its integral are new here; the block positions, the
disjointness of the safe intervals and the integral comparison are reused from that file.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210

namespace LeanLab.BHP1997.OpusBHPS
open Classical Complex LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.DecompC165d LeanLab.BHP1997.Upper312Route
open scoped BigOperators

set_option maxHeartbeats 1000000

/-- Among consecutive integers from a to b, the odd ones are at least half of all of
them, less one half. -/
theorem odd_count_lower_BHPS (a b : ℕ) :
    ((Finset.Icc a b).card : ℝ) ≤ 2 * (((Finset.Icc a b).filter Odd).card : ℝ) + 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc a b) (p := Odd)
  have hev : ((Finset.Icc a b).filter (fun m => ¬ Odd m)).card ≤
      ((Finset.Icc a b).filter Odd).card + 1 := by
    have h1 : ((Finset.Icc a b).filter (fun m => ¬ Odd m)).card ≤
        (((Finset.Icc a b).filter (fun m => ¬ Odd m)).erase b).card + 1 := by
      by_cases hb : b ∈ (Finset.Icc a b).filter (fun m => ¬ Odd m)
      · rw [Finset.card_erase_add_one hb]
      · rw [Finset.erase_eq_of_notMem hb]; omega
    have h2 : (((Finset.Icc a b).filter (fun m => ¬ Odd m)).erase b).card ≤
        ((Finset.Icc a b).filter Odd).card := by
      apply Finset.card_le_card_of_injOn (fun m => m + 1)
      · intro m hm
        simp only [Finset.coe_erase, Finset.coe_filter, Set.mem_diff, Set.mem_setOf_eq,
          Finset.mem_Icc, Set.mem_singleton_iff] at hm
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc]
        obtain ⟨⟨⟨hma, hmb⟩, hodd⟩, hne⟩ := hm
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.not_odd_iff_even] at hodd
        exact hodd.add_one
      · intro m _ n _ h
        simpa using h
    omega
  have : ((Finset.Icc a b).card : ℝ) =
      (((Finset.Icc a b).filter Odd).card : ℝ) +
        (((Finset.Icc a b).filter (fun m => ¬ Odd m)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  have hev' : (((Finset.Icc a b).filter (fun m => ¬ Odd m)).card : ℝ) ≤
      (((Finset.Icc a b).filter Odd).card : ℝ) + 1 := by exact_mod_cast hev
  linarith

theorem sieveQ_eventually_four_BHPS {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ sieveQ ε x := by
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hp : ∀ᶠ x : ℝ in Filter.atTop, 8 ≤ x ^ ((11 / 20 + ε) * γ) :=
    (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 8)
  filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
  unfold sieveQ
  apply Nat.le_floor
  have he : (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) =
      x ^ ((11 / 20 + ε) * γ) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    congr 1
    ring
  change ((4 : ℕ) : ℝ) ≤ (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) / 2
  rw [he]
  push_cast
  linarith

theorem safe_block_window_lower_odd_BHPS {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 4 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Q / 4 ≤ ‖Task387.windowSum ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd)
      (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) y‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ Q / Y := by positivity
  have hyhi : y ≤ 3 * Y / 2 := hy.2.trans hjhi
  have hlenlo : Q ≤ y * (Q / Y) := by
    rw [← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le (show 0 ≤ Q by linarith)]
  have hlenhi : y * (Q / Y) ≤ 2 * Q := by
    rw [← mul_div_assoc, div_le_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyhi (show 0 ≤ Q by linarith)]
  have hu0 : 0 ≤ y + y * (Q / Y) := by positivity
  have huY : y + y * (Q / Y) ≤ 2 * Y := by linarith
  have hblock : y + y * (Q / Y) < ((j + 1 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith [hy.2]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  rw [BlockRefute210.block_window_norm _ hL (show (j : ℝ) * L ≤ y by linarith [hy.1]) hblock]
  -- the odd integers of the full integer window lie in the odd window
  set I := Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ with hI
  have hsubI : I.filter Odd ⊆
      Task387.window ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd) y (Q / Y) := by
    intro m hm
    obtain ⟨hmI, hodd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
    unfold Task387.window
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsupport hmI, hodd⟩, ?_, ?_⟩
    · exact Nat.ceil_le.mp hmlo
    · exact (Nat.le_floor_iff hu0).mp hmhi
  have hcard1 : ((I.filter Odd).card : ℝ) ≤
      ((Task387.window ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd) y (Q / Y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubI
  have hwI : ((Task387.window I y (Q / Y)).card : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have herr := Task387.window_card_length_error hy0 hz0 (subset_refl I)
  have hIlen : y * (Q / Y) - 1 ≤ (I.card : ℝ) := by
    linarith [(abs_le.mp herr).1]
  have hodd := odd_count_lower_BHPS ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊
  rw [← hI] at hodd
  linarith

theorem block_moment_lower_odd_BHPS {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ : 4 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    Q ^ 2 * Y / 512 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd)
          (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) y‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd
  let F : ℝ → ℝ := fun y =>
    ‖Task387.windowSum S (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) y‖ ^ 2
  have hL : 0 < L := by omega
  have hi (c d : ℝ) : IntervalIntegrable F MeasureTheory.volume c d :=
    Task308.window_sum_sq_intervalIntegrable S
      (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) c d
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 :=
    BlockRefute210.safe_block_positions hY hL hLY i (Finset.mem_range.mp hit)
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) ≤ ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := Q ^ 2 / 16)) (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), Q ^ 2 / 16 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hn := safe_block_window_lower_odd_BHPS hY hL hQ hQL hLY hh.1 hh.2 hy
      have hq0 : 0 ≤ Q / 4 := by linarith
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S]
      nlinarith
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i hi j hj hij
    exact BlockRefute210.safe_block_intervals_disjoint A hL hij
  have hupper := BlockRefute210.disjoint_interval_integrals_le (Finset.range k) a b
    (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _) (fun y hy => by dsimp [F]; positivity)
      hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right (BlockRefute210.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Q ^ 2 / 16 by positivity)
  calc
    _ = (Y / 32) * (Q ^ 2 / 16) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := hm
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ _ := hupper

theorem principal_two_apply_BHPS (m : ℕ) :
    (1 : DirichletCharacter ℂ 2) (m : ZMod 2) = if Odd m then 1 else 0 := by
  split_ifs with h
  · apply MulChar.one_apply
    exact (ZMod.isUnit_iff_coprime m 2).mpr (Nat.coprime_two_right.mpr h)
  · apply MulChar.map_nonunit
    intro hu
    exact h (Nat.coprime_two_right.mp ((ZMod.isUnit_iff_coprime m 2).mp hu))

theorem not_upper_self_scaled_moment_many_characters_BHPS :
    ¬ (∀ {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A),
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro hleaf
  let ε : ℝ := 1 / 200000000
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  let b1 : ℝ → ℕ → ℝ := fun x k =>
    if k = 0 then 0 else BlockRefute210.blockFamily ε x k
  have hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
    obtain ⟨C0, hC0⟩ := BlockRefute210.blockFamily_divisor_bound ε
    have hC0nn : 0 ≤ C0 := by
      have h := hC0 0 1
      simp only [Real.rpow_zero, mul_one] at h
      exact (abs_nonneg _).trans h
    refine ⟨C0, fun x k => ?_⟩
    dsimp [b1]
    split_ifs with hk
    · rw [abs_zero]
      exact mul_nonneg hC0nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have h1 := hC0 x k
      rw [Real.rpow_zero, mul_one] at h1
      have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        have : 1 ≤ k.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩⟩
        exact_mod_cast this
      have hd2 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
        Real.one_le_rpow hd1 (by norm_num)
      calc |BlockRefute210.blockFamily ε x k| ≤ C0 := h1
        _ = C0 * 1 := (mul_one C0).symm
        _ ≤ C0 * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hd2 hC0nn
  have hdist0 : Task308.ShortDistribution ε 0 b1 :=
    shortDistribution_of_eq_pos
      (fun x k hk => (by dsimp [b1]; rw [if_neg (by omega)] : b1 x k = _).symm)
      (BlockRefute210.blockFamily_distribution hθ)
  obtain ⟨C, hC⟩ := hleaf hdiv hdist0 (A := 1) one_pos
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 2048 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hQ4n, hlogbig⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((BlockRefute210.block_scales_eventually hθ).and
        ((sieveQ_eventually_four_BHPS hθ).and ht))).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (4 : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hQ4n
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hl := block_moment_lower_odd_BHPS hY hL4 hQ hQL hLY
  have hQ0 : (0 : ℝ) ≤ sieveQ ε x := Nat.cast_nonneg _
  have hY' : 0 < x ^ (11 / 20 + ε) := hY
  have hzl : ((2 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
      (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    apply (div_le_div_iff₀ (by positivity) hY').mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left
      (show x ^ (11 / 20 + ε) ≤ 3 * x ^ (11 / 20 + ε) by linarith) hQ0]
  have hzu : (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤
      6 * ((2 : ℕ) : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) := by
    apply div_le_div_of_nonneg_right _ hY'.le
    push_cast
    nlinarith
  have hu := hC x hxC 2 le_rfl (by omega) _ hzl hzu
  have hnn : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 2)),
      0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * ((sieveQ ε x : ℝ) / x ^ (11 / 20 + ε))),
            ((b1 x m : ℂ) * χ (m : ZMod 2) -
              Thm2.delta χ * 0 / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := by
    intro χ _
    apply intervalIntegral.integral_nonneg (by linarith)
    intro y _
    positivity
  have hsingle := Finset.single_le_sum hnn (Finset.mem_univ (1 : DirichletCharacter ℂ 2))
  have hcongr : ∀ y : ℝ,
      (∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * ((sieveQ ε x : ℝ) / x ^ (11 / 20 + ε))),
        ((b1 x m : ℂ) * (1 : DirichletCharacter ℂ 2) (m : ZMod 2) -
          Thm2.delta (1 : DirichletCharacter ℂ 2) * 0 / Real.log (x ^ (11 / 20 + ε)))) =
      Task387.windowSum ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Odd)
        (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) y := by
    intro y
    unfold Task387.windowSum Task387.window
    rw [Finset.filter_comm, Finset.sum_filter (p := Odd)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    have hm0 : 0 < m := by
      have h1 := (Finset.mem_Ioc.mp (by simpa [rightInterval] using hmI)).1
      omega
    rw [principal_two_apply_BHPS]
    dsimp [b1]
    rw [if_neg (by omega)]
    split_ifs <;> simp [BlockRefute210.blockFamily, L]
  simp only [hcongr] at hsingle
  have hh : (Q ^ 2 * Y) * (1 / 512 : ℝ) ≤
      (Q ^ 2 * Y) * (4 * C * Real.log x ^ (-1 : ℝ)) := by
    have := (hl.trans hsingle).trans hu
    convert this using 1
    · ring
    · push_cast; ring
  have hc : (1 / 512 : ℝ) ≤ 4 * C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  linarith [le_abs_self C]

end LeanLab.BHP1997.OpusBHPS

#print axioms LeanLab.BHP1997.OpusBHPS.not_upper_self_scaled_moment_many_characters_BHPS
