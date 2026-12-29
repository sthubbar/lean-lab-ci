/-
Baker, Harman and Pintz 1997, Theorem 2 item i, display 1.7.
Join the short intervals from Section 4 at integer endpoints.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.MMSTransference

namespace LeanLab.Ternary.MMS.Task379.CharacterBlocks

open Classical Finset

private noncomputable def glue (cut : ℕ → ℕ) (weight : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  if _hc : cut m < m then
    if n ≤ cut m then glue cut weight (cut m) n else weight m n
  else 0
termination_by m

/-- LEAF: BHP page 4, proof of Theorem 3 part I. Joining minorants on disjoint
consecutive blocks preserves the pointwise upper bound. -/
private theorem glue_le (cut : ℕ → ℕ) (weight : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) (m n : ℕ) (hn : n ≤ m)
    (hweight : ∀ k ≤ m, ∀ a ∈ Ioc (cut k) k, weight k a ≤ ρ a) :
    glue cut weight m n ≤ ρ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [glue]
    split
    · rename_i hc
      split
      · rename_i hnc
        exact ih (cut m) hc hnc (fun k hk => hweight k (hk.trans hc.le))
      · rename_i hnc
        exact hweight m le_rfl n (mem_Ioc.mpr ⟨lt_of_not_ge hnc, hn⟩)
    · exact hρ n

/-- LEAF: BHP page 3, display 1.7. A bound proportional to the length of each
full block adds across consecutive blocks. The final partial block contributes
at most one extra block length to the bound. -/
private theorem glue_sum_bound (cut : ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (q : ℕ → ℝ → ℂ) (l m : ℕ) (D S : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hcut : ∀ k, l < k → k ≤ m → cut k < k ∧ (k : ℝ) - cut k ≤ S)
    (herror : ∀ k, l < k → k ≤ m → ∀ j, cut k ≤ j → j ≤ k →
      ‖∑ n ∈ Ioc j k, q n (weight k n)‖ ≤ D * ((k : ℝ) - cut k))
    (hlm : l ≤ m) :
    ‖∑ n ∈ Ioc l m, q n (glue cut weight m n)‖ ≤ D * ((m : ℝ) - l + S) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases hlm.eq_or_lt with rfl | hlm
    · simp [mul_nonneg, hD, hS]
    obtain ⟨hc, hcS⟩ := hcut m hlm le_rfl
    have top (j : ℕ) (hj : cut m ≤ j) :
        (∑ n ∈ Ioc j m, q n (glue cut weight m n)) =
          ∑ n ∈ Ioc j m, q n (weight m n) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hcn : cut m < n := hj.trans_lt (mem_Ioc.mp hn).1
      rw [glue, dite_eq_left hc, ite_eq_right hcn.not_ge]
    by_cases hcl : cut m ≤ l
    · rw [top l hcl]
      apply (herror m hlm le_rfl l hcl hlm.le).trans
      have hm : (l : ℝ) ≤ m := by exact_mod_cast hlm.le
      exact mul_le_mul_of_nonneg_left (by linarith) hD
    · have hlc : l < cut m := lt_of_not_ge hcl
      have hbot : (∑ n ∈ Ioc l (cut m), q n (glue cut weight m n)) =
          ∑ n ∈ Ioc l (cut m), q n (glue cut weight (cut m) n) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [glue, dite_eq_left hc, ite_eq_left (mem_Ioc.mp hn).2]
      rw [← Ioc_union_Ioc_eq_Ioc hlc.le hc.le, sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
        hbot, top (cut m) le_rfl]
      have hlow := ih (cut m) hc (fun k hk hkm => hcut k hk (hkm.trans hc.le))
        (fun k hk hkm => herror k hk (hkm.trans hc.le)) hlc.le
      have htop := herror m hlm le_rfl (cut m) le_rfl hc.le
      exact (norm_add_le _ _).trans <| (add_le_add hlow htop).trans_eq (by ring)

/-- LEAF: BHP page 3, display 1.7. Subtract two prefix sums to bound
the sum on an upper subinterval of a single block. -/
private theorem tail_bound_of_prefix (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (K : ℝ) (hprefix : ∀ t ≤ c,
      ‖∑ n ∈ (Ioc a c).filter (fun n : ℕ => (n : ℝ) ≤ (t : ℝ)), f n‖ ≤ K) :
    ‖∑ n ∈ Ioc b c, f n‖ ≤ 2 * K := by
  have hp (t : ℕ) (ht : t ≤ c) :
      (Ioc a c).filter (fun n : ℕ => (n : ℝ) ≤ (t : ℝ)) = Ioc a t := by
    ext n
    simp only [mem_filter, mem_Ioc, Nat.cast_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht⟩, h.2⟩⟩
  have hfull := hprefix c le_rfl
  have hleft := hprefix b hbc
  rw [hp c le_rfl] at hfull
  rw [hp b hbc] at hleft
  have hadd : (∑ n ∈ Ioc a b, f n) + ∑ n ∈ Ioc b c, f n = ∑ n ∈ Ioc a c, f n := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hab hbc]
  have hdiff : (∑ n ∈ Ioc b c, f n) = (∑ n ∈ Ioc a c, f n) - ∑ n ∈ Ioc a b, f n := by
    linear_combination hadd
  rw [hdiff]
  exact (norm_sub_le _ _).trans (by linarith)

private noncomputable def lowerCut (θ : ℝ) (m : ℕ) : ℕ :=
  ⌊(m : ℝ) - 2 * (m : ℝ) ^ θ⌋₊

/-- LEAF: BHP page 3, display 1.7, and page 4, proof of Theorem 3 part I.
At an endpoint y use the Section 4 blocks that end at consecutive integer cuts.
Multiplying a block at m by log m over log y gives one common density.
CONDITIONAL on the pointwise block minorant and its prefix estimates. -/
theorem character_sums_of_blocks (ρ : ℕ → ℝ) (θ σ u C X : ℝ)
    (a : ℝ → ℕ → ℝ) (hθ : 0 < θ) (hθσ : θ ≤ σ) (hσ1 : σ < 1)
    (hρ : ∀ n, 0 ≤ ρ n)
    (ha : ∀ m : ℕ, X ≤ m → ∀ n ∈ Ioc (lowerCut θ m) m, a m n ≤ ρ n)
    (hp : ∀ m : ℕ, X ≤ m → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log m ^ (4 : ℕ) →
      ∀ χ : DirichletCharacter ℂ d, ∀ t : ℕ, t ≤ m →
      ‖∑ n ∈ (Ioc (lowerCut θ m) m).filter (fun n : ℕ => (n : ℝ) ≤ (t : ℝ)),
        ((a m n : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((u / Real.log m : ℝ) : ℂ) else 0))‖ ≤
        C * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ)) :
    ∃ a0 : ℝ → ℕ → ℝ, (∀ y n, a0 y n ≤ ρ n) ∧
      ∃ K Y : ℝ, 1 < Y ∧ ∀ y : ℝ, Y ≤ y →
        ∀ h : ℝ, y ^ σ ≤ h → h ≤ y / Real.log y → ∀ d : ℕ, 1 ≤ d →
        (d : ℝ) ≤ Real.log y ^ (2 : ℕ) → ∀ χ : DirichletCharacter ℂ d,
        let S := Icc ⌈y - h⌉₊ ⌊y⌋₊
        ‖∑ n ∈ S, (a0 y n : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((u * S.card / Real.log y : ℝ) : ℂ) else 0)‖ ≤
          K * h / Real.log y ^ (4 : ℕ) := by
  have hθ1 : θ < 1 := hθσ.trans_lt hσ1
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually_ge_atTop 4).and
      ((tendsto_rpow_atTop (sub_pos.mpr hθ1)).eventually_ge_atTop 4))
  let Y := max (max 8 (2 * X)) Y₁
  let cut := lowerCut θ
  let w (y : ℝ) (m n : ℕ) : ℝ :=
    if y / 2 ≤ (m : ℝ) then (Real.log m / Real.log y) * a m n else 0
  let a0 (y : ℝ) (n : ℕ) : ℝ :=
    if Y ≤ y ∧ n ≤ ⌊y⌋₊ then glue cut (w y) ⌊y⌋₊ n else 0
  have hY8 : 8 ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hYX : 2 * X ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨a0, ?_, 160 * |C|, Y, by linarith, ?_⟩
  · intro y n
    dsimp only [a0]
    split
    · rename_i hy
      have hy8 := hY8.trans hy.1
      have hyX := hYX.trans hy.1
      have hy0 : 0 ≤ y := by linarith
      have hLy : 0 < Real.log y := Real.log_pos (by linarith)
      apply glue_le cut (w y) ρ hρ ⌊y⌋₊ n hy.2
      intro m hm k hk
      have hmy : (m : ℝ) ≤ y := (Nat.cast_le.mpr hm).trans (Nat.floor_le hy0)
      dsimp only [w]
      split
      · rename_i hmlo
        have hm1 : 1 < (m : ℝ) := by linarith
        have hscale0 : 0 ≤ Real.log m / Real.log y :=
          div_nonneg (Real.log_pos hm1).le hLy.le
        have hscale1 : Real.log m / Real.log y ≤ 1 :=
          (div_le_one hLy).mpr (Real.log_le_log (by positivity) hmy)
        rcases le_total 0 (a m k) with h | h
        · exact (mul_le_of_le_one_left h hscale1).trans (ha m (by linarith) k hk)
        · exact (mul_nonpos_of_nonneg_of_nonpos hscale0 h).trans (hρ k)
      · exact hρ k
    · exact hρ n
  intro y hy h hlow hupp d hd hdlog χ
  have hy8 := hY8.trans hy
  have hyX := hYX.trans hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hLy := (hY₁ y ((le_max_right _ _).trans hy)).1
  have hyPow := (hY₁ y ((le_max_right _ _).trans hy)).2
  have hLy0 : 0 < Real.log y := by linarith
  have hpow : y ^ θ ≤ h := (Real.rpow_le_rpow_of_exponent_le hy1 hθσ).trans hlow
  have hpow1 : 1 ≤ y ^ θ := Real.one_le_rpow hy1 hθ.le
  have hsmall : 4 * y ^ θ ≤ y := by
    calc
      4 * y ^ θ ≤ y ^ (1 - θ) * y ^ θ := mul_le_mul_of_nonneg_right hyPow (by positivity)
      _ = y := by rw [← Real.rpow_add hy0]; ring_nf; simp
  have hh : h ≤ y / 4 :=
    hupp.trans (div_le_div_of_nonneg_left hy0.le (by norm_num) hLy)
  have hyh : 1 ≤ y - h := by linarith
  let M := ⌊y⌋₊
  let l := ⌈y - h⌉₊ - 1
  let μ : ℂ := if χ = 1 then ((u / Real.log y : ℝ) : ℂ) else 0
  let q (n : ℕ) (r : ℝ) : ℂ := (r : ℂ) * χ (n : ZMod d) - μ
  let D := 32 * |C| / Real.log y ^ (4 : ℕ)
  have hceil : 1 ≤ ⌈y - h⌉₊ := by
    have hc := Nat.le_ceil (y - h)
    exact_mod_cast hyh.trans hc
  have hl : l + 1 = ⌈y - h⌉₊ := Nat.sub_add_cancel hceil
  have hS : Ioc l M = Icc ⌈y - h⌉₊ M := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmrange (m : ℕ) (hlm : l < m) (hmM : m ≤ M) :
      y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y := by
    have hmlo : y - h ≤ (m : ℝ) := Nat.ceil_le.mp (by omega)
    exact ⟨by linarith, (Nat.cast_le.mpr hmM).trans (Nat.floor_le hy0.le)⟩
  have hcutdata (m : ℕ) (hlm : l < m) (hmM : m ≤ M) :
      cut m < m ∧ 2 * (m : ℝ) ^ θ ≤ (m : ℝ) - cut m ∧
        (m : ℝ) - cut m ≤ 3 * y ^ θ := by
    obtain ⟨hmlo, hmhi⟩ := hmrange m hlm hmM
    have hm0 : 0 < (m : ℝ) := by linarith
    have hmθ := Real.rpow_le_rpow hm0.le hmhi hθ.le
    have hcut0 : 0 ≤ (m : ℝ) - 2 * (m : ℝ) ^ θ := by linarith
    have hdlo := Nat.floor_le hcut0
    have hdhi := Nat.lt_floor_add_one ((m : ℝ) - 2 * (m : ℝ) ^ θ)
    change (cut m : ℝ) ≤ (m : ℝ) - 2 * (m : ℝ) ^ θ at hdlo
    change (m : ℝ) - 2 * (m : ℝ) ^ θ < (cut m : ℝ) + 1 at hdhi
    have hmθ0 := Real.rpow_pos_of_pos hm0 θ
    have hcutm : (cut m : ℝ) < m := by linarith
    exact ⟨by exact_mod_cast hcutm, by linarith, by linarith⟩
  have herr (m : ℕ) (hlm : l < m) (hmM : m ≤ M) (j : ℕ) (hcj : cut m ≤ j)
      (hjm : j ≤ m) :
      ‖∑ n ∈ Ioc j m, q n (w y m n)‖ ≤ D * ((m : ℝ) - cut m) := by
    obtain ⟨hmlo, hmhi⟩ := hmrange m hlm hmM
    have hm1 : 1 < (m : ℝ) := by linarith
    have hmX : X ≤ (m : ℝ) := by linarith
    have hLm0 := Real.log_pos hm1
    have hlog := Real.log_le_log (by linarith : 0 < y / 2) hmlo
    rw [Real.log_div hy0.ne' (by norm_num)] at hlog
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hL2 : Real.log y ≤ 2 * Real.log m := by linarith
    have hlogm2 : 2 ≤ Real.log m := by linarith
    have hLmSq : Real.log y ≤ Real.log m ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlogm2) hLm0.le]
    have hmod : (d : ℝ) ≤ Real.log m ^ (4 : ℕ) := hdlog.trans <| by
      convert pow_le_pow_left₀ hLy0.le hLmSq 2 using 1
      ring
    have h4 : Real.log y ^ (4 : ℕ) ≤ 16 * Real.log m ^ (4 : ℕ) := by
      calc
        _ ≤ (2 * Real.log m) ^ (4 : ℕ) := pow_le_pow_left₀ hLy0.le hL2 _
        _ = _ := by ring
    set scale := Real.log m / Real.log y with hscale_def
    have hscale0 : 0 ≤ scale := div_nonneg hLm0.le hLy0.le
    have hscale1 : scale ≤ 1 :=
      (div_le_one hLy0).mpr (Real.log_le_log (by positivity) hmhi)
    let f (n : ℕ) : ℂ := (a m n : ℂ) * χ (n : ZMod d) -
      (if χ = 1 then ((u / Real.log m : ℝ) : ℂ) else 0)
    have hscale (n : ℕ) : q n (w y m n) = (scale : ℂ) * f n := by
      dsimp only [q, w, f, μ]
      rw [ite_eq_left hmlo, ← hscale_def, Complex.ofReal_mul]
      by_cases hχ : χ = 1
      · rw [ite_eq_left hχ, ite_eq_left hχ, mul_sub]
        have hμ : scale * (u / Real.log m) = u / Real.log y := by
          rw [hscale_def]
          field_simp
        have hμc : (scale : ℂ) * (↑(u / Real.log m) : ℂ) = ↑(u / Real.log y) := by
          exact_mod_cast hμ
        rw [hμc]
        ring
      · simp only [ite_eq_right hχ, sub_zero]
        ring
    have htail := tail_bound_of_prefix f hcj hjm
      (C * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ)) (hp m hmX d hd hmod χ)
    have hlocal : ‖∑ n ∈ Ioc j m, f n‖ ≤
        2 * |C| * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ) := by
      calc
        _ ≤ 2 * (C * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ)) := htail
        _ ≤ 2 * (|C| * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity))
            (by norm_num)
        _ = _ := by ring
    simp_rw [hscale]
    rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale0]
    calc
      _ ≤ ‖∑ n ∈ Ioc j m, f n‖ := mul_le_of_le_one_left (norm_nonneg _) hscale1
      _ ≤ 2 * |C| * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ) := hlocal
      _ ≤ 32 * |C| * (m : ℝ) ^ θ / Real.log y ^ (4 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        convert mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * |C| * (m : ℝ) ^ θ by positivity) using 1; ring
      _ = D * (m : ℝ) ^ θ := by dsimp [D]; ring
      _ ≤ D * ((m : ℝ) - cut m) := by
        have hstep := (hcutdata m hlm hmM).2.1
        have hpow0 : 0 ≤ (m : ℝ) ^ θ := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hD
  dsimp only
  change ‖∑ n ∈ Icc ⌈y - h⌉₊ M, (a0 y n : ℂ) * χ (n : ZMod d) -
    (if χ = 1 then ((u * (Icc ⌈y - h⌉₊ M).card / Real.log y : ℝ) : ℂ) else 0)‖ ≤ _
  rw [← hS]
  have hmconstant :
      (∑ _n ∈ Ioc l M, μ) =
        (if χ = 1 then ((u * (Ioc l M).card / Real.log y : ℝ) : ℂ) else 0) := by
    rw [sum_const, nsmul_eq_mul]
    by_cases hχ : χ = 1
    · dsimp only [μ]
      rw [ite_eq_left hχ, ite_eq_left hχ, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      ring
    · simp [μ, hχ]
  rw [← hmconstant, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ n ∈ Ioc l M, ((a0 y n : ℂ) * χ (n : ZMod d) - μ)) =
        ∑ n ∈ Ioc l M, q n (glue cut (w y) M n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnM := (mem_Ioc.mp hn).2
    exact congrArg (q n) (by dsimp only [a0, M] at *; rw [ite_eq_left ⟨hy, hnM⟩])
  rw [hsum]
  by_cases hlM : l ≤ M
  · have hbound := glue_sum_bound cut (w y) q l M D (3 * y ^ θ) hD (by positivity)
      (fun m hlm hmM => ⟨(hcutdata m hlm hmM).1, (hcutdata m hlm hmM).2.2⟩) herr hlM
    have hM := Nat.floor_le hy0.le
    have hll := Nat.le_ceil (y - h)
    have hll' : (l : ℝ) + 1 = ⌈y - h⌉₊ := by exact_mod_cast hl
    have hlen : (M : ℝ) - l + 3 * y ^ θ ≤ 5 * h := by dsimp only [M]; linarith
    exact hbound.trans <| (mul_le_mul_of_nonneg_left hlen hD).trans_eq (by dsimp [D]; ring)
  · have he : Ioc l M = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    rw [he, sum_empty, norm_zero]
    have hh0 : 0 ≤ h := by linarith
    positivity

/-- LEAF: BHP pages 1 to 4 and 24 to 41, display 1.7 for the Section 4
lower weight at power four. Integer scales and integer prefix cutoffs suffice.
The density margin is on page 41. CONDITIONAL on the published Section 4 lower
sieve, represented in the lab by BHP1997.DecompC165b.section4_lower. -/
theorem section4_character_blocks (σ : ℝ) (hσ : 11 / 20 < σ) :
    ∃ θ : ℝ, 11 / 20 < θ ∧ θ < σ ∧
      ∃ (u C X : ℝ) (a : ℝ → ℕ → ℝ), 0.9953 < u ∧
        (∀ m : ℕ, X ≤ m → ∀ n ∈ Ioc (lowerCut θ m) m, a m n ≤ ρ n) ∧
        (∀ m : ℕ, X ≤ m → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log m ^ (4 : ℕ) →
          ∀ χ : DirichletCharacter ℂ d, ∀ t : ℕ, t ≤ m →
          ‖∑ n ∈ (Ioc (lowerCut θ m) m).filter (fun n : ℕ => (n : ℝ) ≤ (t : ℝ)),
            ((a m n : ℂ) * χ (n : ZMod d) -
              (if χ = 1 then ((u / Real.log m : ℝ) : ℂ) else 0))‖ ≤
            C * (m : ℝ) ^ θ / Real.log m ^ (4 : ℕ)) := by
  sorry

end LeanLab.Ternary.MMS.Task379.CharacterBlocks
