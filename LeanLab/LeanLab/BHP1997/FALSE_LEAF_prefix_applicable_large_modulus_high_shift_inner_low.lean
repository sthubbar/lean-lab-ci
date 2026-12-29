/-
Refutation of LEAF_prefix_applicable_large_modulus_high_shift_inner_low.
Counterexample: the block family of SPLIT_lower_short_weight_analytic, at a prime
modulus q in (sqrt(log x), (log x)^(3/4)) and shift z = q sieveQ / Y, with the
principal character mod q. Helper names tagged _h7v2.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_applicable_large_modulus_high_shift

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma principal_prime_apply_h7v2 {q : ℕ} (hq : Nat.Prime q) (m : ℕ) :
    (1 : DirichletCharacter ℂ q) (m : ZMod q) = if q ∣ m then 0 else 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  by_cases h : q ∣ m
  · rw [if_pos h]
    have hz : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr h
    rw [hz]
    exact MulChar.map_zero _
  · rw [if_neg h]
    have hcop : Nat.Coprime m q := by
      have h' : Nat.Coprime q m := (hq.coprime_iff_not_dvd).mpr h
      exact h'.symm
    have hu : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
    exact MulChar.one_apply hu

private lemma nat_div_gt_h7v2 (n q : ℕ) (hq : 0 < q) :
    (n : ℝ) / (q : ℝ) - 1 < ((n / q : ℕ) : ℝ) := by
  have he : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hm := Nat.mod_lt n hq
  have hreal : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
    exact_mod_cast he
  have hmR : ((n % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hm
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlt : (n : ℝ) / (q : ℝ) < ((n / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR]
    push_cast
    nlinarith [hreal, hmR]
  linarith

private lemma card_multiples_Icc_le_h7v2 {A B q : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hq : 0 < q) :
    (((Finset.Icc A B).filter (fun m : ℕ => q ∣ m)).card : ℝ) ≤
      ((B - A + 1 : ℕ) : ℝ) / (q : ℝ) + 1 := by
  have hI : Finset.Icc A B = Finset.Ioc (A - 1) B := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, LeanLab.BHP1997.Decomp528f.multiples_Ioc_card (by omega) q]
  have hsub : (A - 1) / q ≤ B / q := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hsub]
  have hB := Nat.cast_div_le (α := ℝ) (m := B) (n := q)
  have hAgt := nat_div_gt_h7v2 (A - 1) q hq
  have hcast : ((B - A + 1 : ℕ) : ℝ) = (B : ℝ) - ((A - 1 : ℕ) : ℝ) := by
    have heq : B - A + 1 = B - (A - 1) := by omega
    rw [heq, Nat.cast_sub (by omega : A - 1 ≤ B)]
  rw [hcast]
  have heq2 : (B : ℝ) / (q : ℝ) - (((A - 1 : ℕ) : ℝ) / (q : ℝ) - 1) =
      ((B : ℝ) - ((A - 1 : ℕ) : ℝ)) / (q : ℝ) + 1 := by ring
  linarith

private lemma window_prime_char_lower_h7v2
    (S : Finset ℕ) {L j q : ℕ} (hL : 0 < L) (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz10 : 10 ≤ y * z)
    (hs : Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ ⊆ S)
    (hlo : (j : ℝ) * L ≤ y)
    (hup : y + y * z < ((j + 1 : ℕ) : ℝ) * L) :
    (y * z) / 2 ≤
      ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ := by
  have hyz0 : 0 ≤ y + y * z := by nlinarith [mul_nonneg hy hz, hyz10]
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
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) =
      if q ∣ m then (0 : ℂ) else 1 := by
    intro m
    rw [principal_prime_apply_h7v2 hq m]
  have hterm : ∀ m ∈ W,
      ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q)) =
        if q ∣ m then 0 else (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    intro m hm
    rw [hbs m hm, hχ m]
    split_ifs <;> simp
  let N : Finset ℕ := W.filter (fun m : ℕ => ¬ q ∣ m)
  have hsum : (∑ m ∈ W,
        ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q))) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) * (N.card : ℂ) := by
    calc (∑ m ∈ W,
          ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)))
        = ∑ m ∈ W, (if q ∣ m then (0 : ℂ) else (((-1 : ℝ) ^ j : ℝ) : ℂ)) :=
          Finset.sum_congr rfl hterm
      _ = ∑ m ∈ N, (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
          rw [show N = W.filter (fun m : ℕ => ¬ q ∣ m) from rfl, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hd : q ∣ m <;> simp [hd]
      _ = (((-1 : ℝ) ^ j : ℝ) : ℂ) * (N.card : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  change (y * z) / 2 ≤ (N.card : ℝ)
  have hcarderr := LeanLab.BHP1997.Task387.window_card_length_error (S := S) (y := y) (z := z)
    hy hz hs
  have hcardW : (y * z) - 1 ≤ (W.card : ℝ) := by
    have hw : W = LeanLab.BHP1997.Task387.window S y z := by
      simpa [W, LeanLab.BHP1997.Task387.window] using hW.symm
    rw [hw]
    have := (abs_le.mp hcarderr).1
    linarith
  have hA : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hypos
  have hAB : ⌈y⌉₊ ≤ ⌊y + y * z⌋₊ := by
    apply Nat.ceil_le.mpr
    have hgt : y + y * z - 1 < (⌊y + y * z⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (y + y * z)
      linarith
    linarith [hgt, hyz10]
  let M : Finset ℕ := W.filter (fun m : ℕ => q ∣ m)
  have hsplit : (W.card : ℝ) = (N.card : ℝ) + (M.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := W) (p := fun m : ℕ => q ∣ m)
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    have hM : (Finset.filter (fun m : ℕ => q ∣ m) W) = M := rfl
    have hN : (Finset.filter (fun m : ℕ => ¬ q ∣ m) W) = N := rfl
    rw [hM, hN, Nat.cast_add] at h'
    linarith
  have hMle : (M.card : ℝ) ≤ (W.card : ℝ) / (q : ℝ) + 1 := by
    have h := card_multiples_Icc_le_h7v2 (A := ⌈y⌉₊) (B := ⌊y + y * z⌋₊) (q := q)
      hA hAB hq.pos
    have heq : ((⌊y + y * z⌋₊ - ⌈y⌉₊ + 1 : ℕ) : ℝ) = (W.card : ℝ) := by
      rw [show W = Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ from rfl, Nat.card_Icc]
      congr 1
      omega
    have hfilt : M = (Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊).filter (fun m : ℕ => q ∣ m) := rfl
    rw [heq] at h
    rw [hfilt]
    exact h
  have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hdiv : (W.card : ℝ) / (q : ℝ) ≤ (W.card : ℝ) / 3 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hqR3
  nlinarith [hsplit, hcardW, hMle, hdiv, hyz10]

private lemma prime_char_block_moment_lower_h7v2
    {Y Q : ℝ} {q L : ℕ} (hY : 0 < Y) (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (hL4 : 4 ≤ L) (hQ100 : 100 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hfit : 12 * (q : ℝ) * Q ≤ (L : ℝ))
    (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (q : ℝ) ^ 2 * Q ^ 2 * Y / 512 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (c * ((q : ℝ) * Q / Y))),
          ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ ^ 2 := by
  let z : ℝ := c * ((q : ℝ) * Q / Y)
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S : Finset ℕ := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let cf : ℕ → ℂ := fun m =>
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let F : ℝ → ℝ := fun y =>
    ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), cf m‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hQ0 : 0 ≤ Q := by linarith [hQ100]
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hqQ0 : 0 ≤ (q : ℝ) * Q := mul_nonneg (Nat.cast_nonneg q) hQ0
  have hqposR : (0 : ℝ) < (q : ℝ) := by linarith [hq3R]
  have hQposR : (0 : ℝ) < Q := by linarith [hQ100]
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact mul_nonneg (by linarith [hc1])
      (div_nonneg hqQ0 (by linarith [hY]))
  have hYz : Y * z = c * ((q : ℝ) * Q) := by
    dsimp [z]
    field_simp
  have hYzpos : 0 < Y * z := by
    rw [hYz]
    have hc0 : 0 < c := by linarith [hc1]
    exact mul_pos hc0 (mul_pos hqposR hQposR)
  have hi (d e : ℝ) : IntervalIntegrable F MeasureTheory.volume d e :=
    Task308.window_sum_sq_intervalIntegrable S cf z d e
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have h := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_positions
      hY hL hLY i (by simpa [k] using hit)
    simpa [A, b] using h
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hwindow_point (i : ℕ) (hit : i ∈ Finset.range k) {y : ℝ}
      (hy : y ∈ Set.Icc (a i) (b i)) :
      (q : ℝ) ^ 2 * Q ^ 2 / 16 ≤ F y := by
    have hh := hpos i hit
    have hyI : y ∈ Set.Icc (((A + i : ℕ) : ℝ) * (L : ℝ) + 1)
        (((A + i : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) / 2) := by
      dsimp [a, b] at hy
      push_cast at hy
      push_cast
      exact hy
    have hyY : Y < y := by
      have h1 : Y ≤ ((A + i : ℕ) : ℝ) * L := hh.1
      linarith [hyI.1]
    have hy0 : 0 ≤ y := by linarith
    have hlo : (((A + i : ℕ) : ℝ)) * L ≤ y := by linarith [hyI.1]
    have hyz10 : 10 ≤ y * z := by
      have hle : Y * z ≤ y * z := mul_le_mul_of_nonneg_right hyY.le hz0
      have hqQ300 : 300 ≤ (q : ℝ) * Q := by nlinarith [hq3R, hQ100, hqQ0]
      have hYz300 : 300 ≤ Y * z := by
        rw [hYz]
        nlinarith [hc1, hqQ300]
      linarith
    have hyz_le : y * z ≤ (L : ℝ) / 4 := by
      have hyb : y ≤ 3 * Y / 2 := le_trans hyI.2 hh.2
      have h1 : y * z ≤ (3 * Y / 2) * z := mul_le_mul_of_nonneg_right hyb hz0
      have h2 : (3 * Y / 2) * z = (3 / 2) * c * ((q : ℝ) * Q) := by
        dsimp [z]
        field_simp
      have h3 : (3 / 2) * c * ((q : ℝ) * Q) ≤ (L : ℝ) / 4 := by
        nlinarith [hc2, hfit, hqQ0]
      linarith
    have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ ⊆ S := by
      intro m hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
      have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
      have hmu : (m : ℝ) ≤ y + y * z :=
        (Nat.le_floor_iff (by nlinarith [mul_nonneg hy0 hz0, hyz10])).mp hmhi
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
      · apply (Nat.le_floor_iff (by linarith [hY] : 0 ≤ 2 * Y)).mpr
        have hLy : (L : ℝ) / 4 ≤ Y / 64 := by linarith [hLY]
        have : y * z ≤ Y / 64 := le_trans hyz_le hLy
        have hyb : y ≤ 3 * Y / 2 := le_trans hyI.2 hh.2
        nlinarith [hY, hyb, this]
    have hup : y + y * z < ((A + i + 1 : ℕ) : ℝ) * L := by
      have hcast : ((A + i + 1 : ℕ) : ℝ) = ((A + i : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hyb : y ≤ ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2 := hyI.2
      nlinarith [hL, hyb, hyz_le]
    have hn := window_prime_char_lower_h7v2 S hL hq hq3 hy0 hz0 hyz10 hsupport hlo hup
    have hyz_ge : (q : ℝ) * Q / 4 ≤ y * z / 2 := by
      have hle : Y * z ≤ y * z := mul_le_mul_of_nonneg_right hyY.le hz0
      have h1 : (q : ℝ) * Q ≤ Y * z := by
        rw [hYz]
        nlinarith [hc1, hqQ0]
      linarith
    have hbound : (q : ℝ) * Q / 4 ≤
        ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), cf m‖ := by
      have hcf : cf = fun m =>
          (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) := rfl
      rw [hcf]
      linarith
    have hq0 : 0 ≤ (q : ℝ) * Q / 4 := by
      exact div_nonneg hqQ0 (by norm_num)
    have hs := pow_le_pow_left₀ hq0 hbound 2
    have he : ((q : ℝ) * Q / 4) ^ 2 = (q : ℝ) ^ 2 * Q ^ 2 / 16 := by ring
    dsimp [F]
    exact le_trans (le_of_eq he.symm) hs
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16) ≤
        ∫ y in (a i)..(b i), F y := by
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := (q : ℝ) ^ 2 * Q ^ 2 / 16)) (hi (a i) (b i))
      (fun y hy => hwindow_point i hit hy)
    calc
      ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16)
          = ∫ _y in (a i)..(b i), ((q : ℝ) ^ 2 * Q ^ 2 / 16) := by
            rw [intervalIntegral.integral_const]
            simp only [smul_eq_mul]
            dsimp [a, b]
            ring
      _ ≤ ∫ y in (a i)..(b i), F y := hmono
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i _ j _ hij
    exact LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.disjoint_interval_integrals_le
    (Finset.range k) a b (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _)
    (fun y _ => by dsimp [F]; positivity) hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      (k : ℝ) * ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16)
          = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
      _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y :=
          Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ (q : ℝ) ^ 2 * Q ^ 2 / 16 by
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  calc
    (q : ℝ) ^ 2 * Q ^ 2 * Y / 512
        = (Y / 32) * ((q : ℝ) ^ 2 * Q ^ 2 / 16) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * ((q : ℝ) ^ 2 * Q ^ 2 / 16) := hm
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ ∫ y in (Y / 2)..(3 * Y), F y := hupper
    _ = ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (c * ((q : ℝ) * Q / Y))),
          ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ ^ 2 := rfl

private lemma n_sqrt_bounds_h7v2 {u : ℝ} (hu : 1000 ≤ u) :
    2 * ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) + 1) ≤ u ∧
    2 * ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) + 1) ≤ u ^ (3 / 4 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hceil_lt : (⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) < u ^ (1 / 2 : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u ^ (1 / 2 : ℝ) from Real.rpow_nonneg hu0.le _)
    exact this
  have hsqrt10 : u ^ (1 / 2 : ℝ) ≤ u / 10 := by
    have hsq : u ≤ (u / 10) ^ 2 := by nlinarith
    have hle : Real.sqrt u ≤ Real.sqrt ((u / 10) ^ 2) := Real.sqrt_le_sqrt hsq
    have h10 : Real.sqrt ((u / 10) ^ 2) = u / 10 := by
      rw [Real.sqrt_sq (by linarith [hu0])]
    rw [← Real.sqrt_eq_rpow, ← h10]
    exact hle
  have h1 : 2 * ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) + 1) ≤ u := by
    nlinarith
  have h256 : (256 : ℝ) ≤ u := by norm_num; linarith
  have hbase : ((256 : ℝ) ^ (1 / 4 : ℝ)) = 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ 4 by norm_num]
    rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hq4 : (4 : ℝ) ≤ u ^ (1 / 4 : ℝ) :=
    le_trans (le_of_eq hbase.symm)
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) h256
        (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ)))
  have hsplit : u ^ (3 / 4 : ℝ) = u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hu0]
    congr 1
    norm_num
  have hsqrt16 : (16 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
    have h : ((16 : ℝ)) ^ 2 ≤ u := by norm_num; linarith
    have := Real.le_sqrt_of_sq_le h
    rwa [Real.sqrt_eq_rpow] at this
  have h2 : 2 * ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) + 1) ≤ u ^ (3 / 4 : ℝ) := by
    have h3 : 2 * ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℝ) + 1) ≤ 4 * u ^ (1 / 2 : ℝ) := by
      linarith [hceil_lt, hsqrt16]
    have h4 : 4 * u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) := by
      nlinarith [Real.rpow_nonneg hu0.le (1 / 2 : ℝ), hq4]
    rw [hsplit]
    linarith
  exact ⟨h1, h2⟩

private lemma sieveQ_ge_quarter_h7v2 {ε x : ℝ} (hθ : 0 < 11 / 20 + ε) (hx : 0 < x)
    (hbig : 4 ≤ x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5))) :
    x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) / 4 ≤ (sieveQ ε x : ℝ) := by
  unfold sieveQ
  have he : (((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)) =
      x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [he]
  have hfl : x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) / 2 - 1 ≤
      ((⌊x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) / 2⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) / 2)
    linarith
  linarith


private lemma three_quarter_le_quarter_h7v2 {u : ℝ} (hu : 1000 ≤ u) :
    u ^ (3 / 4 : ℝ) ≤ u / 4 := by
  have hu0 : 0 < u := by linarith
  have h256 : (256 : ℝ) ≤ u := by norm_num; linarith
  have hbase : ((256 : ℝ) ^ (1 / 4 : ℝ)) = 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ 4 by norm_num]
    rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hq4 : (4 : ℝ) ≤ u ^ (1 / 4 : ℝ) :=
    le_trans (le_of_eq hbase.symm)
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) h256
        (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ)))
  have hdecomp : u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) = u := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hnonneg : 0 ≤ u ^ (3 / 4 : ℝ) := Real.rpow_nonneg hu0.le _
  have h4b : 4 * u ^ (3 / 4 : ℝ) ≤ u := by
    calc 4 * u ^ (3 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hq4 hnonneg
      _ = u := hdecomp
  linarith

private lemma exists_qsel_low_h7v2 :
    ∃ qs : ℝ → ℕ, ∀ x : ℝ, 0 < x → 1000 ≤ Real.log x →
      (qs x).Prime ∧ 3 ≤ qs x ∧
      Real.log x ^ (1 / 2 : ℝ) < (qs x : ℝ) ∧
      (qs x : ℝ) ≤ Real.log x ∧
      (qs x : ℝ) ≤ Real.log x ^ (3 * (1 : ℝ) / 4) := by
  classical
  let n : ℝ → ℕ := fun x => ⌈Real.log x ^ (1 / 2 : ℝ)⌉₊
  have hex : ∀ x : ℝ, 0 < x → 1000 ≤ Real.log x →
      ∃ p : ℕ, p.Prime ∧ n x < p ∧ p ≤ 2 * n x := by
    intro x hx hu
    have hpos : 0 < Real.log x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hn0 : n x ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
    exact Nat.exists_prime_lt_and_le_two_mul (n x) hn0
  let qs : ℝ → ℕ := fun x =>
    if h : 0 < x ∧ 1000 ≤ Real.log x then Classical.choose (hex x h.1 h.2) else 3
  refine ⟨qs, fun x hx hu => ?_⟩
  have hqspec := Classical.choose_spec (hex x hx hu)
  have hqsdef : qs x = Classical.choose (hex x hx hu) := by
    dsimp [qs]
    rw [dif_pos ⟨hx, hu⟩]
  obtain ⟨hqprime, hqn, hq2n⟩ := hqspec
  rw [hqsdef]
  set u : ℝ := Real.log x with hu_def
  have hnb := n_sqrt_bounds_h7v2 (u := u) (by simpa [u] using hu)
  have h31 : 31 ≤ n x := by
    dsimp [n]
    have hsq : ((31 : ℝ)) ^ 2 ≤ u := by
      norm_num
      linarith
    have h31u : (31 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
      have := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_eq_rpow] at this
    have hceil : u ^ (1 / 2 : ℝ) ≤ ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have : (31 : ℝ) ≤ ((⌈u ^ (1 / 2 : ℝ)⌉₊ : ℕ) : ℝ) := le_trans h31u hceil
    exact_mod_cast this
  have hq3 : 3 ≤ Classical.choose (hex x hx hu) := by
    have : n x < Classical.choose (hex x hx hu) := hqn
    omega
  refine ⟨hqprime, hq3, ?_, ?_, ?_⟩
  · have hqR : (n x : ℝ) < ((Classical.choose (hex x hx hu) : ℕ) : ℝ) := by exact_mod_cast hqn
    have hceil : u ^ (1 / 2 : ℝ) ≤ (n x : ℝ) := by dsimp [n]; exact Nat.le_ceil _
    linarith
  · have hq2nR : ((Classical.choose (hex x hx hu) : ℕ) : ℝ) ≤ 2 * (n x : ℝ) := by
      exact_mod_cast hq2n
    have h2n : 2 * (n x : ℝ) ≤ u := by
      have hceil_lt : (n x : ℝ) < u ^ (1 / 2 : ℝ) + 1 := by
        dsimp [n]
        exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
      dsimp [n] at hceil_lt
      linarith [hnb.1]
    linarith
  · have hq2nR : ((Classical.choose (hex x hx hu) : ℕ) : ℝ) ≤ 2 * (n x : ℝ) := by
      exact_mod_cast hq2n
    have h34 : (3 * (1 : ℝ) / 4) = (3 / 4 : ℝ) := by norm_num
    rw [h34]
    have h2n : 2 * (n x : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      have hceil_lt : (n x : ℝ) < u ^ (1 / 2 : ℝ) + 1 := by
        dsimp [n]
        exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
      linarith [hnb.2]
    linarith

private lemma exists_qsel_high_h7v2 :
    ∃ qs : ℝ → ℕ, ∀ x : ℝ, 0 < x → 1000 ≤ Real.log x →
      (qs x).Prime ∧ 3 ≤ qs x ∧
      Real.log x ^ (1 / 2 : ℝ) < (qs x : ℝ) ∧
      (qs x : ℝ) ≤ Real.log x ∧
      Real.log x ^ (3 * (1 : ℝ) / 4) < (qs x : ℝ) := by
  classical
  let n : ℝ → ℕ := fun x => ⌈Real.log x ^ (3 / 4 : ℝ)⌉₊
  have hex : ∀ x : ℝ, 0 < x → 1000 ≤ Real.log x →
      ∃ p : ℕ, p.Prime ∧ n x < p ∧ p ≤ 2 * n x := by
    intro x hx hu
    have hpos : 0 < Real.log x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hn0 : n x ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
    exact Nat.exists_prime_lt_and_le_two_mul (n x) hn0
  let qs : ℝ → ℕ := fun x =>
    if h : 0 < x ∧ 1000 ≤ Real.log x then Classical.choose (hex x h.1 h.2) else 3
  refine ⟨qs, fun x hx hu => ?_⟩
  have hqspec := Classical.choose_spec (hex x hx hu)
  have hqsdef : qs x = Classical.choose (hex x hx hu) := by
    dsimp [qs]
    rw [dif_pos ⟨hx, hu⟩]
  obtain ⟨hqprime, hqn, hq2n⟩ := hqspec
  rw [hqsdef]
  set u : ℝ := Real.log x with hu_def
  have h34 : (3 * (1 : ℝ) / 4) = (3 / 4 : ℝ) := by norm_num
  have hq3 : 3 ≤ Classical.choose (hex x hx hu) := by
    have hceil_ge : u ^ (3 / 4 : ℝ) ≤ (n x : ℝ) := by dsimp [n]; exact Nat.le_ceil _
    have h16 : ((16 : ℝ) ^ (3 / 4 : ℝ)) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
      rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h8 : (8 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      rw [← h16]
      exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) (by norm_num; linarith)
        (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ))
    have h2 : (2 : ℝ) ≤ (n x : ℝ) := le_trans (by norm_num : (2 : ℝ) ≤ 8) (le_trans h8 hceil_ge)
    have h2n : 2 ≤ n x := by exact_mod_cast h2
    have : n x < Classical.choose (hex x hx hu) := hqn
    omega
  refine ⟨hqprime, hq3, ?_, ?_, ?_⟩
  · have hqnR : (n x : ℝ) < ((Classical.choose (hex x hx hu) : ℕ) : ℝ) := by exact_mod_cast hqn
    have hceil : u ^ (3 / 4 : ℝ) ≤ (n x : ℝ) := by dsimp [n]; exact Nat.le_ceil _
    have hle : u ^ (1 / 2 : ℝ) ≤ u ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  · have hq2nR : ((Classical.choose (hex x hx hu) : ℕ) : ℝ) ≤ 2 * (n x : ℝ) := by
      exact_mod_cast hq2n
    have hceil_lt : (n x : ℝ) < u ^ (3 / 4 : ℝ) + 1 := by
      dsimp [n]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
    have h34le : u ^ (3 / 4 : ℝ) ≤ u / 4 := three_quarter_le_quarter_h7v2 (by simpa [u] using hu)
    linarith
  · have hqnR : (n x : ℝ) < ((Classical.choose (hex x hx hu) : ℕ) : ℝ) := by exact_mod_cast hqn
    have hceil : u ^ (3 / 4 : ℝ) ≤ (n x : ℝ) := by dsimp [n]; exact Nat.le_ceil _
    rw [h34]
    linarith

private theorem refutation_core_h7v2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (P : ℝ → ℕ → ℝ → Prop)
    (Qcond : ℝ → ℕ → Prop)
    (hPcell : ∀ (x : ℝ), 0 < x → ∀ (q : ℕ), 3 ≤ q →
        P x q (c * ((q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε))))
    (hqsel : ∃ qs : ℝ → ℕ, ∀ x : ℝ, 0 < x → 1000 ≤ Real.log x →
        (qs x).Prime ∧ 3 ≤ qs x ∧
        Real.log x ^ (1 / 2 : ℝ) < (qs x : ℝ) ∧
        (qs x : ℝ) ≤ Real.log x ∧ Qcond x (qs x))
    (hleaf : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (1 : ℝ) →
        Qcond x q → 3 ≤ q →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → z ≤ 1 / 2 →
          ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z →
          P x q z →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \
              (∅ : Finset (DirichletCharacter ℂ q)),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily ε x m : ℂ) *
                    χ (m : ZMod q) -
                  Thm2.delta χ * (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-(1 : ℝ))) : False := by
  have hθ : (0 : ℝ) < 11 / 20 + ε := by linarith
  obtain ⟨C, hC⟩ := hleaf
  obtain ⟨qs, hqs⟩ := hqsel
  -- eventual lower bound of sieveQ
  have hsieve100 : ∀ᶠ x : ℝ in Filter.atTop, 100 ≤ sieveQ ε x := by
    let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
    have hγ : 0 < γ := by dsimp [γ]; norm_num
    have hp : ∀ᶠ x : ℝ in Filter.atTop, 400 ≤ x ^ ((11 / 20 + ε) * γ) :=
      (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 400)
    filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
    unfold sieveQ
    apply Nat.le_floor
    have he : (((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^
        (1 / 2 : ℝ)) = x ^ ((11 / 20 + ε) * γ) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      congr 1
      dsimp [γ]
      ring
    change (100 : ℝ) ≤
      (((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)) / 2
    rw [he]
    linarith
  -- eventual growth of sieveQ against log x
  have hQgrowth : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ≤ (1 / 400) * x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by
    have hsγ : 0 < (11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5) := by
      apply mul_pos hθ
      norm_num
    obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) hsγ).def (by norm_num : (0 : ℝ) < 1 / 400))
    filter_upwards [Filter.eventually_ge_atTop (max Xs (Real.exp 1))] with x hx
    have hxX : Xs ≤ x := le_trans (le_max_left _ _) hx
    have hxexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (le_trans hexp1 hxexp)
    have hh := hXs x hxX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 1)] at hh
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hh
    rwa [Real.rpow_one] at hh
  have hsieve2pow : ∀ᶠ x : ℝ in Filter.atTop,
      4 ≤ x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by
    have hsγ : 0 < (11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5) := by
      apply mul_pos hθ
      norm_num
    exact (tendsto_rpow_atTop hsγ).eventually (Filter.eventually_ge_atTop 4)
  have hqfit : ∀ᶠ x : ℝ in Filter.atTop,
      64 * Real.log x * (sieveQ ε x : ℝ) ≤ (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) := by
    have hs7 : (0 : ℝ) < 7 * (11 / 20 + ε) / 16 := by linarith [hε]
    obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) hs7).def (by norm_num : (0 : ℝ) < 1 / 256))
    have hR2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ ((11 / 20 + ε) / 2) :=
      (tendsto_rpow_atTop (by linarith [hε] : (0 : ℝ) < (11 / 20 + ε) / 2)).eventually
        (Filter.eventually_ge_atTop 2)
    filter_upwards [hR2, Filter.eventually_ge_atTop (max Xs (Real.exp 1))]
      with x hR2x hx
    have hxX : Xs ≤ x := le_trans (le_max_left _ _) hx
    have hxexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : (1 : ℝ) ≤ x := by
      have hexp : (1 : ℝ) ≤ Real.exp 1 := by
        simpa only [Real.exp_zero] using
          Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
      linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hh := hXs x hxX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 1)] at hh
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hh
    have hlogx : Real.log x ≤ (1 / 256) * x ^ (7 * (11 / 20 + ε) / 16) := by
      rwa [Real.rpow_one] at hh
    let Y : ℝ := x ^ (11 / 20 + ε)
    let R : ℝ := x ^ ((11 / 20 + ε) / 2)
    have hY1 : 1 ≤ Y := by
      dsimp [Y]
      exact Real.one_le_rpow hx1 hθ.le
    have hQup := DecompC165b.sieveQ_le_sixteenth_power (ε := ε) (x := x) hY1
    have hpow : Y ^ (1 / 16 : ℝ) = x ^ ((11 / 20 + ε) / 16) := by
      dsimp [Y]
      rw [← Real.rpow_mul hxpos.le]
      congr 1
      ring
    rw [hpow] at hQup
    have hLfloor : R / 4 ≤ (⌊R⌋₊ : ℝ) := by
      have hfl : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
      linarith
    have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    have h4log : 64 * Real.log x ≤ (1 / 4) * x ^ (7 * (11 / 20 + ε) / 16) := by
      have h := mul_le_mul_of_nonneg_left hlogx (by norm_num : (0 : ℝ) ≤ 64)
      calc 64 * Real.log x = 64 * Real.log x := rfl
        _ ≤ 64 * ((1 / 256) * x ^ (7 * (11 / 20 + ε) / 16)) := h
        _ = (1 / 4) * x ^ (7 * (11 / 20 + ε) / 16) := by ring
    have hm1 : 64 * Real.log x * (sieveQ ε x : ℝ) ≤
        (1 / 4) * x ^ (7 * (11 / 20 + ε) / 16) * x ^ ((11 / 20 + ε) / 16) := by
      exact mul_le_mul h4log hQup hQ0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _))
    have hpowadd : x ^ (7 * (11 / 20 + ε) / 16) * x ^ ((11 / 20 + ε) / 16) =
        x ^ ((11 / 20 + ε) / 2) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    have hm2 : (1 / 4) * x ^ (7 * (11 / 20 + ε) / 16) * x ^ ((11 / 20 + ε) / 16) =
        R / 4 := by
      rw [mul_assoc, hpowadd]
      dsimp [R]
      ring
    have hm3 : 64 * Real.log x * (sieveQ ε x : ℝ) ≤ R / 4 := by
      linarith
    dsimp [R] at hm3 hLfloor ⊢
    linarith
  obtain ⟨x, hxC, hlogbig, hx1, hlog1000, hsieve100x, hQgrowthx, hsieve2x, hqfitx, hsc⟩ :=
    (show ∀ᶠ x : ℝ in Filter.atTop,
        C ≤ x ∧ 512 * (|C| + 1) < Real.log x ∧ 1 ≤ x ∧
        1000 ≤ Real.log x ∧ 100 ≤ sieveQ ε x ∧
        Real.log x ≤ (1 / 400) * x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) ∧
        4 ≤ x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) ∧
        64 * Real.log x * (sieveQ ε x : ℝ) ≤ (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) ∧
        (0 < x ∧ 4 ≤ ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ ∧ 2 ≤ sieveQ ε x ∧
          8 * (sieveQ ε x : ℝ) ≤ (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) ∧
          16 * (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) ≤ x ^ (11 / 20 + ε)) from by
      filter_upwards [Filter.eventually_ge_atTop C,
        Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (512 * (|C| + 1))),
        Filter.eventually_ge_atTop (1 : ℝ),
        Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1000),
        hsieve100, hQgrowth, hsieve2pow, hqfit,
        LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.block_scales_eventually hθ]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  let u : ℝ := Real.log x
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := (sieveQ ε x : ℝ)
  let L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hu0 : 0 < u := by dsimp [u]; linarith
  let q : ℕ := qs x
  have hqselx := hqs x hx0 hlog1000
  obtain ⟨hqprime, hq3, hq_gt_sqrt, hq_le_u, hqcond⟩ := hqselx
  have hqpos : 0 < q := by omega
  have hQquarter := sieveQ_ge_quarter_h7v2 hθ hx0 hsieve2x
  have hQbig : 100 * u ≤ Q := by
    have h1 : u ≤ (1 / 400) * x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by
      simpa [u] using hQgrowthx
    have h2 : x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) / 4 =
        (1 / 4) * x ^ ((11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)) := by ring
    dsimp [Q]
    linarith [hQquarter, h1, h2]
  have hQ100 : 100 ≤ Q := by
    have hu1000 : (1000 : ℝ) ≤ u := by simpa [u] using hlog1000
    linarith [hQbig]
  have hQpos : 0 < Q := by linarith
  have hq_le_Q : (q : ℝ) ≤ Q := by
    have huQ : u ≤ Q := by linarith [hQbig]
    have hqu : (q : ℝ) ≤ u := by simpa [u] using hq_le_u
    linarith
  have hqQ_le_L64 : (q : ℝ) * Q ≤ (L : ℝ) / 64 := by
    have hQ0 : 0 ≤ Q := hQpos.le
    have hmul : (q : ℝ) * Q ≤ u * Q := mul_le_mul_of_nonneg_right hq_le_u hQ0
    have huQ : u * Q ≤ (L : ℝ) / 64 := by
      have h64 : 64 * (u * Q) ≤ (L : ℝ) := by
        dsimp [u, Q, L]
        convert hqfitx using 1 <;> ring
      linarith
    linarith
  have hfit : 12 * (q : ℝ) * Q ≤ (L : ℝ) := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith [hqQ_le_L64, hL0]
  let z : ℝ := c * ((q : ℝ) * Q / Y)
  have hq1 : 1 ≤ q := by omega
  have hqQnat : q ≤ sieveQ ε x := by
    have : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by simpa [Q] using hq_le_Q
    exact_mod_cast this
  have hqA : (q : ℝ) ≤ Real.log x ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    simpa [u] using hq_le_u
  have hqQ0 : 0 ≤ (q : ℝ) * Q := mul_nonneg (Nat.cast_nonneg q) hQpos.le
  have hqQY0 : 0 ≤ (q : ℝ) * Q / Y := div_nonneg hqQ0 hY0.le
  have hznonneg : 0 ≤ z := mul_nonneg (by linarith [hc1]) hqQY0
  have hzlo : (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z := by
    have h1 : (q * sieveQ ε x : ℝ) = (q : ℝ) * Q := by dsimp [Q]
    rw [h1]
    rw [show x ^ (11 / 20 + ε) = Y by dsimp [Y]]
    dsimp [z]
    have heq : ((q : ℝ) * Q) / (6 * Y) = ((q : ℝ) * Q / Y) / 6 := by field_simp
    rw [heq]
    nlinarith [hqQY0, hc1]
  have hzup : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) := by
    rw [show x ^ (11 / 20 + ε) = Y by dsimp [Y]]
    dsimp [z]
    have h6 : 6 * (q : ℝ) * (sieveQ ε x : ℝ) / Y = 6 * ((q : ℝ) * Q / Y) := by
      dsimp [Q]
      field_simp
    rw [h6]
    nlinarith [hqQY0, hc2]
  have hqQleY : (q : ℝ) * Q ≤ Y / 1024 := by
    have h1 : (q : ℝ) * Q ≤ (L : ℝ) / 64 := hqQ_le_L64
    have h2 : (L : ℝ) / 64 ≤ Y / 1024 := by linarith [hLY]
    linarith
  have hzhalf : z ≤ 1 / 2 := by
    have hqQYle : (q : ℝ) * Q / Y ≤ 1 / 1024 := by
      rw [div_le_iff₀ hY0]
      linarith [hqQleY]
    have hzle : z ≤ 2 * ((q : ℝ) * Q / Y) := by
      dsimp [z]
      nlinarith [hc2, hqQY0]
    linarith
  have hzlow : ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) ≤ z := by
    have h1 : (q : ℝ) * (sieveQ ε x : ℝ) = (q : ℝ) * Q := by dsimp [Q]
    rw [h1]
    rw [show x ^ (11 / 20 + ε) = Y by dsimp [Y]]
    dsimp [z]
    nlinarith [hqQY0, hc1]
  have hP : P x q z := by
    have hp := hPcell x hx0 q hq3
    simpa [z, Q, Y] using hp
  have hbound := hC x hxC q hq1 hqQnat hqA hqcond hq3 z hzlo hzup hzhalf hzlow hP
  let f : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily ε x m : ℂ) *
            χ (m : ZMod q) -
          Thm2.delta χ * (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have hbound' : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ) ≤
      C * ((q : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-(1 : ℝ)) := by
    simpa [f, Q, Y, Finset.sdiff_empty] using hbound
  have hnonneg : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), 0 ≤ f χ := by
    intro χ _
    apply intervalIntegral.integral_nonneg (by linarith [hY0])
    intro y hy
    positivity
  have hsingle : f 1 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ :=
    Finset.single_le_sum hnonneg (Finset.mem_univ 1)
  have hf1 : (q : ℝ) ^ 2 * Q ^ 2 * Y / 512 ≤ f 1 := by
    have hmod := prime_char_block_moment_lower_h7v2 (Y := Y) (Q := Q) (q := q) (L := L)
      hY0 hqprime hq3 hL4 hQ100 (by simpa [Q, L] using hQL)
      (by simpa [Y, L] using hLY) (by simpa [q, Q, L] using hfit) c hc1 hc2
    have hf_eq : f 1 =
        ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q))‖ ^ 2 := by
      dsimp [f]
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      have hS : (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) =
          (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) := by
        simp [rightInterval, Y]
      rw [hS]
      refine congrArg (fun w : ℂ => ‖w‖ ^ 2) ?_
      apply Finset.sum_congr rfl
      intro m hm
      simp [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily, L, Thm2.delta]
    rw [hf_eq]
    exact hmod
  have hlow_sum : (q : ℝ) ^ 2 * Q ^ 2 * Y / 512 ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ :=
    le_trans hf1 hsingle
  have hcombine : (q : ℝ) ^ 2 * Q ^ 2 * Y / 512 ≤
      C * ((q : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-(1 : ℝ)) :=
    le_trans hlow_sum hbound'
  have hlogpos : 0 < Real.log x := by
    have hu1000 : (1000 : ℝ) ≤ u := by simpa [u] using hlog1000
    linarith
  have hrewrite : C * ((q : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-(1 : ℝ)) =
      ((q : ℝ) ^ 2 * Q ^ 2 * Y) * (C / Real.log x) := by
    rw [Real.rpow_neg hlogpos.le (1 : ℝ), Real.rpow_one]
    field_simp [hlogpos.ne']
  rw [hrewrite] at hcombine
  have hqRpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hscale_pos : 0 < (q : ℝ) ^ 2 * Q ^ 2 * Y :=
    mul_pos (mul_pos (pow_pos hqRpos 2) (pow_pos hQpos 2)) hY0
  have h' : ((q : ℝ) ^ 2 * Q ^ 2 * Y) * (1 / 512 : ℝ) ≤
      ((q : ℝ) ^ 2 * Q ^ 2 * Y) * (C / Real.log x) := by
    have e1 : ((q : ℝ) ^ 2 * Q ^ 2 * Y) * (1 / 512 : ℝ) =
        (q : ℝ) ^ 2 * Q ^ 2 * Y / 512 := by ring
    rw [e1]
    exact hcombine
  have hc : (1 / 512 : ℝ) ≤ C / Real.log x :=
    (mul_le_mul_iff_right₀ hscale_pos).mp h'
  have hCbound : Real.log x ≤ 512 * C := by
    have h2 : (1 / 512 : ℝ) * Real.log x ≤ C := (le_div_iff₀ hlogpos).mp hc
    linarith
  have hAbs : C ≤ |C| := le_abs_self C
  nlinarith [hlogbig, hCbound, abs_nonneg C]

theorem not_LEAF_prefix_applicable_large_modulus_high_shift_inner_low :
    ¬ (type_of% @LEAF_prefix_applicable_large_modulus_high_shift_inner_low) := by
  intro H
  have h4 : Thm4.Theorem4Paper := DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := DecompC165a.lemma9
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
  refine refutation_core_h7v2 hε hε8 hω hz
    (c := 1) (by norm_num) (by norm_num)
    (P := fun x q z => z ≤ 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε))
    (Qcond := fun x q => (q : ℝ) ≤ Real.log x ^ (3 * (1 : ℝ) / 4) ∧
      Real.log x ^ (1 / 2 : ℝ) < (q : ℝ))
    ?_ ?_ ?_
  · intro x hx q hq3
    rw [one_mul]
    have hrhs : 2 * ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) =
        2 * ((q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε)) := by ring
    rw [hrhs]
    have hnn : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _))
        (Real.rpow_nonneg hx.le _)
    nlinarith [hnn]
  · obtain ⟨qs, hqs⟩ := exists_qsel_low_h7v2
    refine ⟨qs, fun x hx hu => ?_⟩
    obtain ⟨hp, h3, hgt, hle, hq34⟩ := hqs x hx hu
    exact ⟨hp, h3, hgt, hle, ⟨hq34, hgt⟩⟩
  · obtain ⟨C, hC⟩ := H h4 h9 (ω := ω) hω hz (B := 0) (ε := ε) (v0 := 0) hε hε8
      (b0 := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily ε)
      (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily_divisor_bound ε)
      (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockFamily_distribution hθ)
      (E := fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) hcard 1 one_pos
    refine ⟨C, fun x hx q hq1 hqQ hqA hqcond hq3 => ?_⟩
    exact hC x hx q hq1 hqQ hqA hqcond.1 hqcond.2 hq3

end LeanLab.BHP1997.DecompF8562
