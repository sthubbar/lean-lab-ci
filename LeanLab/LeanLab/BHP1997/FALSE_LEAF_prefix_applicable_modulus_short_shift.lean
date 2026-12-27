/-
FALSE. LEAF_prefix_applicable_modulus_short_shift is refuted, with the proof copied from the WIP
results/BHP1997-DecompF8562-wip.lean and helper names tagged _c4v9m.

The principal-character block family with empty exceptional set refutes the bound for large x.

The statement of the leaf is not changed and this file does not use the leaf's proof.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF8562

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma nat_div_three_gt_c4v9m (n : ℕ) : (n : ℝ) / 3 - 1 < ((n / 3 : ℕ) : ℝ) := by
  have he : n = 3 * (n / 3) + n % 3 := by omega
  have hm := Nat.mod_lt n (by norm_num : 0 < 3)
  have hreal : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) := by
    exact_mod_cast he
  have hmR : ((n % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hm
  linarith

private lemma card_multiples_three_Icc_le_c4v9m {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (((Finset.Icc A B).filter (fun m => 3 ∣ m)).card : ℝ) ≤
      ((B - A + 1 : ℕ) : ℝ) / 3 + 1 := by
  have hI : Finset.Icc A B = Finset.Ioc (A - 1) B := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, LeanLab.BHP1997.Decomp528f.multiples_Ioc_card (by omega) 3]
  have hsub : (A - 1) / 3 ≤ B / 3 := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hsub]
  have hB := Nat.cast_div_le (α := ℝ) (m := B) (n := 3)
  have hAgt := nat_div_three_gt_c4v9m (A - 1)
  have hcast : ((B - A + 1 : ℕ) : ℝ) = (B : ℝ) - ((A - 1 : ℕ) : ℝ) := by
    have heq : B - A + 1 = B - (A - 1) := by omega
    rw [heq, Nat.cast_sub (by omega : A - 1 ≤ B)]
  rw [hcast]
  have heq2 : (B : ℝ) / 3 - (((A - 1 : ℕ) : ℝ) / 3 - 1) =
      ((B : ℝ) - ((A - 1 : ℕ) : ℝ)) / 3 + 1 := by ring
  linarith

private lemma window_char_one_lower_c4v9m
    (S : Finset ℕ) {L j : ℕ} (hL : 0 < L) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz6 : 6 ≤ y * z)
    (hs : Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ ⊆ S)
    (hlo : (j : ℝ) * L ≤ y)
    (hup : y + y * z < ((j + 1 : ℕ) : ℝ) * L) :
    (y * z) / 4 ≤
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ 3) (m : ZMod 3))‖ := by
  have hyz0 : 0 ≤ y + y * z := by nlinarith [mul_nonneg hy hz]
  have hypos : 0 < y := by
    by_contra h
    push_neg at h
    have : y * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hz
    linarith
  have hup' : y + y * z < ((j : ℝ) + 1) * L := by
    have := hup
    push_cast at this
    exact this
  let W : Finset ℕ := Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊
  have hW : S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) = W := by
    have h := LeanLab.BHP1997.Task387.window_eq_integer_interval (S := S) (y := y) (z := z)
      hyz0 hs
    simpa [W, LeanLab.BHP1997.Task387.window] using h
  rw [hW]
  have hbs : ∀ m ∈ W,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m = (-1 : ℝ) ^ j := by
    intro m hm
    change m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ at hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have h1 : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have h2 : (m : ℝ) ≤ y + y * z := (Nat.le_floor_iff hyz0).mp hmhi
    have hnlo : j * L ≤ m := by
      have : ((j * L : ℕ) : ℝ) ≤ y := by push_cast; exact hlo
      exact_mod_cast (this.trans h1)
    have hnhi : m < (j + 1) * L := by
      have : (m : ℝ) < ((j + 1 : ℕ) : ℝ) * L := by
        push_cast
        exact lt_of_le_of_lt h2 hup'
      exact_mod_cast this
    simp only [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign,
      Nat.div_eq_of_lt_le hnlo hnhi]
  have hsum : (∑ m ∈ W,
        ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ 3) (m : ZMod 3))) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) *
        ∑ m ∈ W, (1 : DirichletCharacter ℂ 3) (m : ZMod 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hbs m hm]
  have hone : ∀ m : ℕ, (1 : DirichletCharacter ℂ 3) (m : ZMod 3) =
      if IsUnit (m : ZMod 3) then (1 : ℂ) else 0 := by
    intro m
    by_cases h : IsUnit (m : ZMod 3)
    · rw [if_pos h]
      exact MulChar.one_apply h
    · rw [if_neg h]
      exact MulChar.map_nonunit (1 : DirichletCharacter ℂ 3) h
  let U : Finset ℕ := W.filter (fun m : ℕ => IsUnit (m : ZMod 3))
  have hsum1 : (∑ m ∈ W, (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) = (U.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun m _ => hone m)]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, hsum1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  change (y * z) / 4 ≤ (U.card : ℝ)
  have hcarderr := LeanLab.BHP1997.Task387.window_card_length_error (S := S) (y := y) (z := z)
    hy hz hs
  have hcardW : (y * z) - 1 ≤ (W.card : ℝ) := by
    have hw : W = LeanLab.BHP1997.Task387.window S y z := by
      simpa [LeanLab.BHP1997.Task387.window] using hW.symm
    rw [hw]
    have := (abs_le.mp hcarderr).1
    linarith
  have hA : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hypos
  have hAB : ⌈y⌉₊ ≤ ⌊y + y * z⌋₊ := by
    apply Nat.ceil_le.mpr
    have hgt : y + y * z - 1 < (⌊y + y * z⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (y + y * z)
      linarith
    linarith
  have hunit : ∀ m : ℕ, (¬ IsUnit (m : ZMod 3)) ↔ 3 ∣ m := by
    intro m
    rw [ZMod.isUnit_iff_coprime m 3, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    tauto
  let N : Finset ℕ := W.filter (fun m : ℕ => ¬ IsUnit (m : ZMod 3))
  have hN : N = W.filter (fun m => 3 ∣ m) := by
    ext m
    simp only [N, Finset.mem_filter]
    exact and_congr_right (fun _ => hunit m)
  have hsplit : (W.card : ℝ) = (U.card : ℝ) + (N.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := W) (p := fun m => IsUnit (m : ZMod 3))
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    have hU : (Finset.filter (fun m : ℕ => IsUnit (m : ZMod 3)) W) = U := by
      ext m
      simp [U]
    have hN' : (Finset.filter (fun m : ℕ => ¬ IsUnit (m : ZMod 3)) W) = N := by
      ext m
      simp [N]
    rw [hU, hN'] at h'
    rw [Nat.cast_add] at h'
    linarith
  have hNle : (N.card : ℝ) ≤ (W.card : ℝ) / 3 + 1 := by
    have hWcard : (W.card : ℝ) = ((⌊y + y * z⌋₊ - ⌈y⌉₊ + 1 : ℕ) : ℝ) := by
      rw [show W = Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ from rfl, Nat.card_Icc]
      congr 1
      omega
    have hmul := card_multiples_three_Icc_le_c4v9m (A := ⌈y⌉₊) (B := ⌊y + y * z⌋₊) hA hAB
    have hfilt : (W.filter (fun m => 3 ∣ m)) =
        (Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊).filter (fun m => 3 ∣ m) := rfl
    rw [hN, hfilt]
    have heq : ((⌊y + y * z⌋₊ - ⌈y⌉₊ + 1 : ℕ) : ℝ) = (W.card : ℝ) := hWcard.symm
    rw [heq] at hmul
    exact hmul
  have hUge : 2 / 3 * (y * z) - 5 / 3 ≤ (U.card : ℝ) := by
    nlinarith [hsplit, hcardW, hNle]
  nlinarith [hUge, hyz6]


private lemma safe_block_units_lower_c4v9m {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Q / 4 ≤ ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
      ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
        (1 : DirichletCharacter ℂ 3) (m : ZMod 3))‖ := by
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
  have h6 : 6 ≤ y * (Q / Y) := by
    have hQ6 : (6 : ℝ) ≤ Q := by linarith
    exact le_trans hQ6 hlenlo
  have hlo' : (j : ℝ) * L ≤ y := by linarith [hy.1]
  have h := window_char_one_lower_c4v9m (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) hL hy0 hz0 h6 hsupport hlo' hblock
  linarith

private lemma char_one_block_moment_lower_c4v9m {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ8 : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    Q ^ 2 * Y / 512 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
          ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ 3) (m : ZMod 3))‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let c : ℕ → ℂ := fun m =>
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
      (1 : DirichletCharacter ℂ 3) (m : ZMod 3)
  let F : ℝ → ℝ := fun y =>
    ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)), c m‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  have hi (d e : ℝ) : IntervalIntegrable F MeasureTheory.volume d e :=
    Task308.window_sum_sq_intervalIntegrable S c (Q / Y) d e
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have h := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_positions
      hY hL hLY i (by simpa [k] using hit)
    simpa [A, b] using h
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) : Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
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
    · have hyI : y ∈ Set.Icc (((A + i : ℕ) : ℝ) * (L : ℝ) + 1) (((A + i : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) / 2) := by
        dsimp [a, b] at hy
        push_cast at hy
        push_cast
        exact hy
      have hn := safe_block_units_lower_c4v9m (Y := Y) (Q := Q) (L := L) (j := A + i)
        hY hL (by linarith) hQL hLY hh.1 hh.2 hyI
      have hq0 : 0 ≤ Q / 4 := by positivity
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S, c]
      have he : (Q / 4) ^ 2 = Q ^ 2 / 16 := by ring
      linarith [hs, he]
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i _ j _ hij
    exact LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.disjoint_interval_integrals_le
    (Finset.range k) a b (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _)
    (fun y _ => by dsimp [F]; positivity) hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Q ^ 2 / 16 by positivity)
  have hfin : Q ^ 2 * Y / 512 ≤ ∫ y in (Y / 2)..(3 * Y), F y := by
    calc
      Q ^ 2 * Y / 512 = (Y / 32) * (Q ^ 2 / 16) := by ring
      _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := hm
      _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
      _ ≤ _ := hupper
  simpa [F, S, c] using hfin


theorem not_LEAF_prefix_applicable_modulus_short_shift :
    ¬ (type_of% @LEAF_prefix_applicable_modulus_short_shift) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.DecompC165d.leaf_buchstab_model_exists
  let ε : ℝ := 1 / 200000000
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := by norm_num [ε]
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  have hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (((fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    intro A _
    exact ⟨0, fun x _ q _ _ => by simp⟩
  obtain ⟨C, hC⟩ := hleaf h4 h9 (ω := ω) hω hz (B := 0) (ε := ε) (v0 := 0) hε hε8
    (b0 := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily ε)
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily_divisor_bound ε)
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily_distribution hθ)
    (E := fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) hcard 1 one_pos
  have hsieve8 : ∀ᶠ x : ℝ in Filter.atTop, 8 ≤ sieveQ ε x := by
    let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
    have hγ : 0 < γ := by dsimp [γ]; norm_num
    have hp : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x ^ ((11 / 20 + ε) * γ) :=
      (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 16)
    filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
    unfold sieveQ
    apply Nat.le_floor
    have he : (((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)) =
        x ^ ((11 / 20 + ε) * γ) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      congr 1
      dsimp [γ]; ring
    change (8 : ℝ) ≤
      (((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)) / 2
    rw [he]
    linarith
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 4608 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig, hQ8⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.block_scales_eventually hθ).and
        (ht.and hsieve8))).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := (sieveQ ε x : ℝ)
  let L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL4' : 4 ≤ L := by simpa [L] using hL4
  have hQ8' : (8 : ℝ) ≤ Q := by
    have h := (Nat.cast_le (α := ℝ)).mpr hQ8
    simpa [Q] using h
  have hQL' : 8 * Q ≤ (L : ℝ) := by simpa [Q, L] using hQL
  have hLY' : 16 * (L : ℝ) ≤ Y := by simpa [Y, L] using hLY
  have hqA : (3 : ℝ) ≤ Real.log x ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hAbs : (0 : ℝ) ≤ |C| := abs_nonneg C
    linarith
  have hzlo : ((3 : ℝ) * (sieveQ ε x : ℝ)) / (6 * x ^ (11 / 20 + ε)) ≤ Q / Y := by
    have hQ0 : 0 ≤ Q := by linarith
    have hQeq : (sieveQ ε x : ℝ) = Q := rfl
    have hYeq : x ^ (11 / 20 + ε) = Y := rfl
    rw [hQeq, hYeq, div_le_div_iff₀ (by positivity) hY]
    nlinarith [mul_nonneg hQ0 hY.le]
  have hzhi : Q / Y ≤ 6 * ((3 : ℕ) : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    have hQ0 : 0 ≤ Q := by linarith
    have hQeq : (sieveQ ε x : ℝ) = Q := rfl
    have hYeq : x ^ (11 / 20 + ε) = Y := rfl
    rw [hQeq, hYeq]
    have hrhs : 6 * ((3 : ℕ) : ℝ) * Q / Y = 18 * Q / Y := by
      push_cast
      ring
    rw [hrhs, div_le_div_iff₀ hY hY]
    nlinarith [mul_nonneg hQ0 hY.le]
  have hzhalf : Q / Y ≤ 1 / 2 := by
    have hQle : Q ≤ Y / 128 := by
      have h1 : 8 * Q ≤ (L : ℝ) := by simpa [Q] using hQL
      have h2 : 16 * (L : ℝ) ≤ Y := by simpa [Y] using hLY
      linarith
    rw [div_le_iff₀ hY]
    linarith
  have hu := hC x hxC 3 (by norm_num) (by omega) hqA (by norm_num) (Q / Y) hzlo hzhi hzhalf
  let f : DirichletCharacter ℂ 3 → ℝ := fun χ =>
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily ε x m : ℂ) *
            χ (m : ZMod 3) -
          Thm2.delta χ * (0 : ℝ) / Real.log Y))‖ ^ 2
  have hu' : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)) \
        (fun (_ : ℝ) (_ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) 1 x 3, f χ) ≤
      C * ((3 : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) := by
    simpa [f, Q, Y] using hu
  have hsum_eq : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)) \
        (fun (_ : ℝ) (_ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) 1 x 3, f χ) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)), f χ := by
    simp
  have hnonneg : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)), 0 ≤ f χ := by
    intro χ _
    apply intervalIntegral.integral_nonneg (by linarith [hY])
    intro y hy
    positivity
  have hsingle : f 1 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)), f χ :=
    Finset.single_le_sum hnonneg (Finset.mem_univ 1)
  have hf1 : Q ^ 2 * Y / 512 ≤ f 1 := by
    have hint := char_one_block_moment_lower_c4v9m (Y := Y) (Q := Q) (L := L)
      hY hL4' hQ8' hQL' hLY'
    have hf_eq : f 1 =
        ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
            ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
              (1 : DirichletCharacter ℂ 3) (m : ZMod 3))‖ ^ 2 := by
      dsimp [f]
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      have hS : (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)) =
          (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)) := by
        simp [rightInterval, Y]
      rw [hS]
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      apply Finset.sum_congr rfl
      intro m hm
      simp [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily, L, Thm2.delta]
    rw [hf_eq]
    exact hint
  have h_lower : Q ^ 2 * Y / 512 ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)), f χ := le_trans hf1 hsingle
  have h_upper : Q ^ 2 * Y / 512 ≤
      C * ((3 : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) := by
    refine le_trans h_lower ?_
    rwa [hsum_eq] at hu'
  have hscale_pos : 0 < Q ^ 2 * Y := by positivity
  have hlogx : 0 < Real.log x := by
    have hAbs : (0 : ℝ) ≤ |C| := abs_nonneg C
    linarith
  have h9 : C * ((3 : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ)
      = 9 * C * (Q ^ 2 * Y) * (Real.log x)⁻¹ := by
    simp only [Q, Y]
    rw [Real.rpow_neg hlogx.le, Real.rpow_one]
    ring
  have hbound : Real.log x ≤ 4608 * C := by
    have h' : (Q ^ 2 * Y) * (1 / 512 : ℝ) ≤ (Q ^ 2 * Y) * (9 * C / Real.log x) := by
      have heq1 : (Q ^ 2 * Y) * (1 / 512 : ℝ) = Q ^ 2 * Y / 512 := by ring
      have heq2 : (Q ^ 2 * Y) * (9 * C / Real.log x) =
          9 * C * (Q ^ 2 * Y) * (Real.log x)⁻¹ := by
        field_simp [hlogx.ne']
      rw [heq1, heq2]
      rw [h9] at h_upper
      exact h_upper
    have hc : (1 / 512 : ℝ) ≤ 9 * C / Real.log x :=
      (mul_le_mul_iff_right₀ hscale_pos).mp h'
    have := (le_div_iff₀ hlogx).mp hc
    linarith
  have hAbs : C ≤ |C| := le_abs_self C
  nlinarith [hlogbig, hbound, abs_nonneg C]

end LeanLab.BHP1997.DecompF8562
