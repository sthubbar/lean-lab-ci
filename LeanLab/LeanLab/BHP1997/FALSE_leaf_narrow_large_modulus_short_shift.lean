import LeanLab.BHP1997.SPLIT_leaf_exceptional_set_moment_narrow

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma principal3_apply_z9v4k (m : ℕ) :
    (1 : DirichletCharacter ℂ 3) (m : ZMod 3) = if 3 ∣ m then 0 else 1 := by
  by_cases h : 3 ∣ m
  · rw [if_pos h]
    have hz : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr h
    rw [hz]
    exact MulChar.map_zero _
  · rw [if_neg h]
    have hcop : Nat.Coprime m 3 := by
      have h' : Nat.Coprime 3 m := (Nat.prime_three.coprime_iff_not_dvd).mpr h
      exact h'.symm
    have hu : IsUnit (m : ZMod 3) := (ZMod.isUnit_iff_coprime m 3).mpr hcop
    exact MulChar.one_apply hu

private lemma block_nonmult3_sum_z9v4k (a : ℕ) :
    ∑ i ∈ Finset.range 3, (if 3 ∣ a + i then (0 : ℝ) else 1) = 2 := by
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hsum : (∑ i ∈ Finset.range 3, (if 3 ∣ a + i then (0 : ℝ) else 1))
      = (if 3 ∣ a then 0 else 1) + (if 3 ∣ a + 1 then 0 else 1) +
          (if 3 ∣ a + 2 then 0 else 1) := by
    simp [Finset.sum_range_succ]
  rw [hsum]
  rcases hcases with h | h | h
  · have hda : 3 ∣ a := Nat.dvd_of_mod_eq_zero h
    have hd1 : ¬ 3 ∣ a + 1 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    have hd2 : ¬ 3 ∣ a + 2 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    simp [hda, hd1, hd2] <;> norm_num
  · have hda : ¬ 3 ∣ a := by
      norm_num [Nat.dvd_iff_mod_eq_zero, h]
    have hd1 : ¬ 3 ∣ a + 1 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    have hd2 : 3 ∣ a + 2 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    simp [hda, hd1, hd2] <;> norm_num
  · have hda : ¬ 3 ∣ a := by
      norm_num [Nat.dvd_iff_mod_eq_zero, h]
    have hd1 : 3 ∣ a + 1 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    have hd2 : ¬ 3 ∣ a + 2 := by
      norm_num [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    simp [hda, hd1, hd2] <;> norm_num

private lemma sum_Icc_eq_sum_range_add_z9v4k (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, f m = ∑ i ∈ Finset.range (b + 1 - a), f (a + i) := by
  refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range]
    have hmb : m ≤ b := (Finset.mem_Icc.mp hm).2
    omega
  · intro m1 hm1 m2 hm2 heq
    have h1 := (Finset.mem_Icc.mp hm1).1
    have h2 := (Finset.mem_Icc.mp hm2).1
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨a + i, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.le_add_right a i, by omega⟩
    · omega
  · intro m hm
    have h1 := (Finset.mem_Icc.mp hm).1
    congr 1
    omega

private lemma range_sum_nonmult3_ge_z9v4k (a N : ℕ) (hN : 7 ≤ N) :
    (N : ℝ) / 2 ≤ ∑ i ∈ Finset.range N,
      (if 3 ∣ a + i then (0 : ℝ) else 1) := by
  let f : ℕ → ℝ := fun n => if 3 ∣ n then 0 else 1
  have hblock : ∀ q : ℕ, ∑ i ∈ Finset.range (3 * q), f (a + i) = (2 : ℝ) * (q : ℝ) := by
    intro q
    induction q with
    | zero => simp [f]
    | succ q ih =>
      rw [show 3 * (q + 1) = 3 * q + 3 by ring]
      rw [Finset.sum_range_add]
      rw [ih]
      have ht : ∑ i ∈ Finset.range 3, f (a + (3 * q + i)) = 2 := by
        have hb := block_nonmult3_sum_z9v4k (a + 3 * q)
        simpa [f, Nat.add_assoc] using hb
      rw [ht]
      push_cast
      ring
  have hN' : N = 3 * (N / 3) + N % 3 := (Nat.div_add_mod N 3).symm
  rw [hN']
  rw [Finset.sum_range_add]
  have htail : 0 ≤ ∑ i ∈ Finset.range (N % 3), f (a + (3 * (N / 3) + i)) := by
    apply Finset.sum_nonneg
    intro i hi
    dsimp [f]
    split_ifs <;> norm_num
  have hmain : ∑ i ∈ Finset.range (3 * (N / 3)), f (a + i) =
      (2 : ℝ) * ((N / 3 : ℕ) : ℝ) := hblock (N / 3)
  have hq2 : 2 ≤ N / 3 := by omega
  have hr2 : N % 3 ≤ 2 := by have := Nat.mod_lt N (by norm_num : 0 < 3); omega
  have hle : N ≤ 4 * (N / 3) := by omega
  have hcast : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hle
  have hNcast : ((3 * (N / 3) + N % 3 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hN'.symm
  rw [hmain]
  rw [hNcast]
  linarith

private lemma sum_nonmult3_Icc_ge_z9v4k {a b : ℕ} (hN : 7 ≤ b + 1 - a) :
    ((b + 1 - a : ℕ) : ℝ) / 2 ≤
      ∑ m ∈ Finset.Icc a b, (if 3 ∣ m then (0 : ℝ) else 1) := by
  have hab : a ≤ b := by omega
  rw [sum_Icc_eq_sum_range_add_z9v4k (fun n => if 3 ∣ n then (0:ℝ) else 1) hab]
  exact range_sum_nonmult3_ge_z9v4k a (b + 1 - a) hN

private lemma principal3_window_lower_z9v4k {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    (Q / 4) ^ 2 ≤ ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
      (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
        (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y‖ ^ 2 := by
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
    nlinarith [hy.2, hQL]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hwin : Task387.window (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) y (Q / Y) =
      Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ :=
    Task387.window_eq_integer_interval hu0 hsupport
  have hcl := Task387.window_card_length_error (S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
    (y := y) (z := Q / Y) hy0 hz0 hsupport
  let N : ℕ := ⌊y + y * (Q / Y)⌋₊ + 1 - ⌈y⌉₊
  have hcardN : (Task387.window (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) y (Q / Y)).card = N := by
    rw [hwin, Nat.card_Icc]
  have hNge : y * (Q / Y) - 1 ≤ (N : ℝ) := by
    have h := (abs_le.mp hcl).1
    rw [hcardN] at h
    linarith
  have hQ8' : (8 : ℝ) ≤ Q := hQ
  have hN7real : (7 : ℝ) ≤ (N : ℝ) := by linarith
  have hN7 : 7 ≤ N := by exact_mod_cast hN7real
  have hNquarter : Q / 4 ≤ (N : ℝ) / 2 := by linarith
  have hsign : ∀ m ∈ Task387.window (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) y (Q / Y),
      BlockDiagnostic479.blockSign L m = (-1 : ℝ) ^ j := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmloR : (j : ℝ) * L ≤ (m : ℝ) := by linarith [hm'.2.1, hy.1]
    have hmhiR : (m : ℝ) < ((j + 1 : ℕ) : ℝ) * L := by
      have h1 : (m : ℝ) ≤ y + y * (Q / Y) := hm'.2.2
      push_cast at hblock ⊢
      linarith [h1, hblock]
    have hnlo : j * L ≤ m := by exact_mod_cast hmloR
    have hnhi : m < (j + 1) * L := by exact_mod_cast hmhiR
    simp only [BlockDiagnostic479.blockSign, Nat.div_eq_of_lt_le hnlo hnhi]
  have hrewrite : Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y =
      ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (((-1 : ℝ) ^ j : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 3) (m : ZMod 3) := by
    unfold Task387.windowSum
    rw [hwin]
    apply Finset.sum_congr rfl
    intro m hm
    have hmemwin : m ∈ Task387.window (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) y (Q / Y) := by
      rw [hwin]; exact hm
    change (BlockDiagnostic479.blockSign L m : ℂ) * (1 : DirichletCharacter ℂ 3) (m : ZMod 3) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 3) (m : ZMod 3)
    rw [hsign m hmemwin]
  have hsumreal : (∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) =
      ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        ((if 3 ∣ m then (0 : ℝ) else 1) : ℂ) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [principal3_apply_z9v4k m]
    by_cases h : 3 ∣ m <;> simp [h]
  have hsum_norm : ‖∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (1 : DirichletCharacter ℂ 3) (m : ZMod 3)‖ =
      ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (if 3 ∣ m then (0 : ℝ) else 1) := by
    rw [hsumreal]
    have hcast : ((∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (if 3 ∣ m then (0 : ℝ) else 1) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
          ((if 3 ∣ m then (0 : ℝ) else 1) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m hm
      split_ifs <;> simp
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (if 3 ∣ m then (0 : ℝ) else 1) := by
      apply Finset.sum_nonneg
      intro m hm
      split_ifs <;> norm_num
    rw [abs_of_nonneg hnn]
  have hwinnorm : ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y‖ =
      ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
        (if 3 ∣ m then (0 : ℝ) else 1) := by
    rw [hrewrite, ← Finset.mul_sum]
    have hsign_norm : ‖(((-1 : ℝ) ^ j : ℝ) : ℂ)‖ = 1 := by simp
    rw [norm_mul, hsign_norm, one_mul, hsum_norm]
  have hcnt := sum_nonmult3_Icc_ge_z9v4k (a := ⌈y⌉₊) (b := ⌊y + y * (Q / Y)⌋₊)
    (by simpa [N] using hN7)
  have hsum_ge : Q / 4 ≤ ∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
      (if 3 ∣ m then (0 : ℝ) else 1) := by
    have hNdef : ((⌊y + y * (Q / Y)⌋₊ + 1 - ⌈y⌉₊ : ℕ) : ℝ) = (N : ℝ) := by
      simp [N]
    rw [hNdef] at hcnt
    linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ Q / 4 by positivity) hsum_ge 2
  calc (Q / 4) ^ 2 ≤ (∑ m ∈ Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊,
      (if 3 ∣ m then (0 : ℝ) else 1)) ^ 2 := hpow
    _ = ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y‖ ^ 2 := by
      rw [hwinnorm]

private lemma principal3_block_moment_lower_z9v4k {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    (Q / 4) ^ 2 * (Y / 32) ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let coeff : ℕ → ℂ := fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
        (1 : DirichletCharacter ℂ 3) (m : ZMod 3)
  let F : ℝ → ℝ := fun y => ‖Task387.windowSum S coeff (Q / Y) y‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hi (u v : ℝ) : IntervalIntegrable F MeasureTheory.volume u v :=
    Task308.window_sum_sq_intervalIntegrable S coeff (Q / Y) u v
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have hh := BlockDiagnostic479.safe_block_positions hY hL hLY i (Finset.mem_range.mp hit)
    exact hh
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) : Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * ((Q / 4) ^ 2) ≤ ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := (Q / 4) ^ 2)) (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), (Q / 4) ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hn := principal3_window_lower_z9v4k (Y := Y) (Q := Q) (L := L) (j := A + i)
        hY hL hQ hQL hLY hh.1 hh.2 hy
      dsimp [F, S, coeff]
      exact hn
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i hi j hj hij
    exact BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := BlockDiagnostic479.disjoint_interval_integrals_le (Finset.range k) a b
    (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _) (fun y hy => by dsimp [F]; positivity)
      hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * ((Q / 4) ^ 2) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * ((Q / 4) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right (BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ (Q / 4) ^ 2 by positivity)
  calc (Q / 4) ^ 2 * (Y / 32) = (Y / 32) * ((Q / 4) ^ 2) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * ((Q / 4) ^ 2) := hm
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ _ := hupper

private lemma sieveQ_eventually_eight_z9v4k {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop, 8 ≤ sieveQ ε x := by
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hp : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x ^ ((11 / 20 + ε) * γ) :=
    (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 16)
  filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
  unfold sieveQ
  apply Nat.le_floor
  have he : (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) =
      x ^ ((11 / 20 + ε) * γ) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    congr 1
    ring
  change (8 : ℝ) ≤ (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) / 2
  rw [he]
  linarith

theorem not_leaf_narrow_large_modulus_short_shift :
    ¬ (type_of% @leaf_narrow_large_modulus_short_shift) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  obtain ⟨ω, hω, hz⟩ := leaf_buchstab_model_exists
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
    (b0 := BlockDiagnostic479.blockFamily ε) (BlockDiagnostic479.blockFamily_divisor_bound ε)
    (BlockDiagnostic479.blockFamily_distribution hθ)
    (E := fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) hcard 1 one_pos
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 512 * 9 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig, hQ8x⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((BlockDiagnostic479.block_scales_eventually hθ).and
        (ht.and (sieveQ_eventually_eight_z9v4k hθ)))).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set Q : ℝ := (sieveQ ε x : ℝ) with hQdef
  set L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ with hLdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (8 : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hQ8x
  have hqQ : 3 ≤ sieveQ ε x := by omega
  have hzlo : ((3 : ℕ) * sieveQ ε x : ℝ) / (6 * Y) ≤ Q / Y := by
    rw [← hQdef]
    have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    have hnum : ((3 : ℕ) * sieveQ ε x : ℝ) = 3 * Q := by
      rw [hQdef]; push_cast; ring
    rw [hnum]
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    nlinarith [hQ0, hY.le]
  have hzhi : Q / Y ≤ 6 * ((3 : ℕ) : ℝ) * (sieveQ ε x : ℝ) / Y := by
    rw [← hQdef]
    apply div_le_div_of_nonneg_right _ hY.le
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]
    nlinarith [hQ]
  have hzhalf : Q / Y ≤ 1 / 2 := by
    rw [div_le_iff₀ hY]
    nlinarith [hQL, hLY, show (0 : ℝ) ≤ L from Nat.cast_nonneg _]
  have hu := hC x hxC 3 (by norm_num) hqQ le_rfl (Q / Y) hzlo hzhi hzhalf
  simp only [Finset.sdiff_empty, Complex.ofReal_zero, mul_zero, zero_div, sub_zero] at hu
  have hu' : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)),
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ) * χ (m : ZMod 3)) (Q / Y) y‖ ^ 2 ≤
        C * ((3 : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-1 : ℝ) := by
    change (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)),
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)),
          ((BlockDiagnostic479.blockFamily ε x m : ℂ) * χ (m : ZMod 3))‖ ^ 2) ≤
        C * ((3 : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ)
    exact hu
  have hsingle : (∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ 3) (m : ZMod 3)) (Q / Y) y‖ ^ 2) ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)),
        ∫ y in (Y / 2)..(3 * Y),
          ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
            (fun m => (BlockDiagnostic479.blockSign L m : ℂ) * χ (m : ZMod 3)) (Q / Y) y‖ ^ 2 := by
    refine Finset.single_le_sum (f := fun χ => ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ) * χ (m : ZMod 3)) (Q / Y) y‖ ^ 2)
      ?_ (Finset.mem_univ (1 : DirichletCharacter ℂ 3))
    intro χ hχ
    exact intervalIntegral.integral_nonneg (show Y / 2 ≤ 3 * Y by linarith)
      (fun y hy => by positivity)
  have hlow := principal3_block_moment_lower_z9v4k (Y := Y) (Q := Q) (L := L)
    hY hL4 hQ hQL hLY
  have hle : (Q / 4) ^ 2 * (Y / 32) ≤
      C * ((3 : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-1 : ℝ) :=
    le_trans hlow (le_trans hsingle hu')
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hh : (Q ^ 2 * Y) * (1 / 512 : ℝ) ≤
      (Q ^ 2 * Y) * (9 * C * Real.log x ^ (-1 : ℝ)) := by
    convert hle using 1 <;> ring
  have hc : (1 / 512 : ℝ) ≤ 9 * C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  nlinarith [hc', hlogbig, abs_nonneg C, le_abs_self C]
