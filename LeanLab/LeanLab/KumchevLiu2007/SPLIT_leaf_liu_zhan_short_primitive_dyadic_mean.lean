import LeanLab.KumchevLiu2007.Recut880_SPLIT_block_square_prime_vonMangoldt_ene
import LeanLab.KumchevLiu2007.SquareZeroIncrements870

/-!
Split of the short primitive dyadic square mean estimate. Each leaf is one
inequality or one analytic input. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut880

open Task556a
open scoped Classical

private theorem weighted_zero_density_sum_xv7q4 {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    {g L D η : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, g ≤ x i ∧ x i ≤ L)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (∑ i ∈ S.filter (fun i => x i ≤ t), w i) ≤ D * Real.exp ((1-η)*t)) :
    ∑ i ∈ S, w i * Real.exp (-x i) ≤ (L+1) * D * Real.exp (1-η*g) := by
  classical
  let b := fun i => ⌊x i⌋₊
  let R := Finset.range (⌊L⌋₊ + 1)
  have hmap (i : ι) (hi : i ∈ S) : b i ∈ R :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hx i hi).2))
  have hstrip (k : ℕ) : ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) ≤
      D * Real.exp (1-η*g) := by
    let F := S.filter (fun i => b i = k)
    have info (i : ι) (hi : i ∈ F) : i ∈ S ∧ (k : ℝ) ≤ x i ∧ x i < (k : ℝ) + 1 := by
      obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
      rw [← hik]
      exact ⟨his, Nat.floor_le (hg.trans (hx i his).1), Nat.lt_floor_add_one _⟩
    rcases F.eq_empty_or_nonempty with hempty | ⟨j, hj⟩
    · change ∑ i ∈ F, _ ≤ _
      rw [hempty, Finset.sum_empty]
      positivity
    have hsub : F ⊆ S.filter (fun i => x i ≤ (k : ℝ)+1) := fun i hi =>
      Finset.mem_filter.mpr ⟨(info i hi).1, (info i hi).2.2.le⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
    have hkg := (hx j (info j hj).1).1.trans (info j hj).2.2.le
    calc
      _ ≤ ∑ i ∈ F, w i * Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (info i hi).2.1))
          (hw i (info i hi).1)
      _ = (∑ i ∈ F, w i) * Real.exp (-(k : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ (D * Real.exp ((1-η)*((k : ℝ)+1))) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsum.trans (hcount _ (by positivity))) (Real.exp_pos _).le
      _ = D * Real.exp ((1-η)*((k : ℝ)+1)-(k : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; rfl
      _ ≤ D * Real.exp (1-η*g) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
        nlinarith [mul_le_mul_of_nonneg_left hkg hη]
  calc
    _ = ∑ k ∈ R, ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _k ∈ R, D * Real.exp (1-η*g) := Finset.sum_le_sum fun k _ => hstrip k
    _ = ((⌊L⌋₊ : ℝ)+1) * (D * Real.exp (1-η*g)) := by simp [R]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact Nat.floor_le hL

private theorem huxley_height_margin_xv7q4 (B ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7/18) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ u T : ℝ, X-windowY X ε-1 ≤ u → 0 ≤ T →
      T ≤ X/windowY X ε * Real.log X ^ B →
      T ^ (12/5 : ℝ) ≤ u ^ (1-ε/2) := by
  let a := 7/12 + ε/2
  have ha : 0 < 1-a := by dsimp [a]; linarith
  have hp := (isLittleO_log_rpow_rpow_atTop B (show 0 < ε/12 by positivity)).bound one_pos
  filter_upwards [hp, (tendsto_rpow_atTop ha).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually_ge_atTop 2,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hlog hdouble hsave hX
  intro u T hu hT ht
  have hx : 0 < X := by linarith
  let Y := windowY X ε
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hXY : X ^ (1-a) * Y = X := by
    change X ^ (1-a) * X ^ a = X
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX.le (by positivity)
  have h4Y : 4*Y ≤ X := (mul_le_mul_of_nonneg_right hdouble hY.le).trans_eq hXY
  change X-Y-1 ≤ u at hu
  have hu0 : 0 < u := by linarith
  have hL := Real.log_pos hX
  change ‖Real.log X ^ B‖ ≤ 1*‖X ^ (ε/12)‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hlog
  have hT' : T ≤ X ^ (5/12-5*ε/12) := by
    change T ≤ X/Y * _ at ht
    rw [← (eq_div_iff hY.ne').mpr hXY] at ht
    apply ht.trans
    calc _ ≤ X ^ (1-a) * X ^ (ε/12) :=
             mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le _)
         _ = _ := by rw [← Real.rpow_add hx]; congr 1; dsimp [a]; ring
  have he : 0 ≤ 1-ε/2 := by linarith
  have hcmp : X ^ (1-ε/2) ≤ 2*u ^ (1-ε/2) := by
    calc X ^ (1-ε/2) ≤ (2*u) ^ (1-ε/2) := Real.rpow_le_rpow hx.le (by linarith) he
         _ = (2 : ℝ) ^ (1-ε/2) * u ^ (1-ε/2) := Real.mul_rpow (by norm_num) hu0.le
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le _)
           calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = _ := Real.rpow_one _
  have hsave' := mul_le_mul_of_nonneg_left hsave (Real.rpow_nonneg hx.le (1-ε))
  rw [← Real.rpow_add hx, show 1-ε+ε/2 = 1-ε/2 by ring] at hsave'
  calc
    _ ≤ (X ^ (5/12-5*ε/12)) ^ (12/5 : ℝ) := Real.rpow_le_rpow hT hT' (by norm_num)
    _ = X ^ (1-ε) := by rw [← Real.rpow_mul hx.le]; congr 1; ring
    _ ≤ _ := by linarith

private theorem hybrid_height_xv7q4 (B A : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ((q : ℝ) ^ 2 * (y / u * Real.log y ^ A)) ^ (12 / 5 : ℝ) ≤
        y ^ (119 / 120 : ℝ) := by
  have hmargin := huxley_height_margin_xv7q4 (A + 2 * (B + 1)) (1 / 60)
    (by norm_num) (by norm_num)
  filter_upwards [hmargin, Filter.eventually_gt_atTop (1 : ℝ)] with y hm hy
  intro u q hu hq
  have hy0 : 0 < y := by linarith
  have hlog := Real.log_pos hy
  let Y := windowY y (1 / 60)
  have hY : Y = y ^ (71 / 120 : ℝ) := by
    dsimp [Y, windowY]
    congr 1
    norm_num
  have hY0 : 0 < Y := hY.symm ▸ Real.rpow_pos_of_pos hy0 _
  have hYu : Y ≤ u := hY.symm ▸ hu.le
  have hu0 : 0 < u := hY0.trans_le hYu
  have hwidth := div_le_div_of_nonneg_left hy0.le hY0 hYu
  have hpow : (Real.log y ^ (B + 1)) ^ 2 * Real.log y ^ A =
      Real.log y ^ (A + 2 * (B + 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1
    ring
  let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ A)
  have hQ : Q ≤ y / Y * Real.log y ^ (A + 2 * (B + 1)) := calc
    Q = y / u * ((q : ℝ) ^ 2 * Real.log y ^ A) := by dsimp [Q]; ring
    _ ≤ y / Y * ((Real.log y ^ (B + 1)) ^ 2 * Real.log y ^ A) := by gcongr
    _ = _ := by rw [hpow]
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have he : 1 - (1 / 60 : ℝ) / 2 = 119 / 120 := by norm_num
  rw [← he]
  exact hm y Q (by change y - Y - 1 ≤ y; linarith) hQ0 hQ

private theorem remainder_scale_xv7q4 (B : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u →
      Real.log y + Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
        2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B + 1)
    (by norm_num : (0 : ℝ) < 11 / 120)).bound one_pos
  filter_upwards [hsmall, Filter.eventually_gt_atTop (1 : ℝ)] with y hsmall hy
  intro u hu
  have hy0 : 0 < y := by linarith
  have hu0 := (Real.rpow_pos_of_pos hy0 _).trans hu
  let L := Real.log y
  let s := Real.sqrt y
  have hL : 0 < L := Real.log_pos hy
  have hs : 0 < s := Real.sqrt_pos.mpr hy0
  have hp : 0 < L ^ (2 * B) := Real.rpow_pos_of_pos hL _
  have hsquare : s ^ 2 = y := Real.sq_sqrt hy0.le
  have hpower : s * y ^ (11 / 120 : ℝ) = y ^ (71 / 120 : ℝ) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
    congr 1
    norm_num
  have hlog : L ^ (2 * B + 1) ≤ y ^ (11 / 120 : ℝ) := by
    simpa only [L, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] using hsmall
  have hLfirst : L ≤ u / (s * L ^ (2 * B)) := by
    apply (le_div_iff₀ (mul_pos hs hp)).2
    calc
      L * (s * L ^ (2 * B)) = s * (L ^ (2 * B) * L) := by ring
      _ = s * L ^ (2 * B + 1) := by
        rw [← Real.rpow_add_one hL.ne']
      _ ≤ s * y ^ (11 / 120 : ℝ) := mul_le_mul_of_nonneg_left hlog hs.le
      _ ≤ u := hpower.trans_le hu.le
  have hLsecond : s / (y / u * L ^ (2 * B + 2)) * L ^ 2 =
      u / (s * L ^ (2 * B)) := by
    rw [Real.rpow_add hL, Real.rpow_two]
    calc
      _ = s * u / (y * L ^ (2 * B)) := by
        field_simp [hy0.ne', hu0.ne', hL.ne', hp.ne']
      _ = u / (s * L ^ (2 * B)) := by
        rw [← hsquare]
        field_simp [hs.ne', hp.ne']
  change L + s / (y / u * L ^ (2 * B + 2)) * L ^ 2 ≤ _
  rw [hLsecond]
  linarith

private theorem density_envelope_xv7q4 {y Q D : ℝ} (N : ℝ → ℝ)
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hbudget : Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ))
    (hD : 0 ≤ D)
    (hlow : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
      N σ ≤ D * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ)))
    (hhigh : ∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
      N σ ≤ D * Q ^ (2 * (1 - σ) / σ)) :
    ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      N σ ≤ D * Real.exp ((249 / 250 : ℝ) * ((1 - σ) * Real.log y)) := by
  intro σ hσ
  have hQ0 : 0 ≤ Q := by linarith
  have hy0 : 0 < y := by linarith
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hN : N σ ≤ D * Q ^ ((241 / 100 : ℝ) * (1 - σ)) := by
    by_cases hs : σ ≤ 5 / 6
    · refine (hlow σ ⟨hσ.1, hs⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ hD
      exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    · have hs' : 5 / 6 ≤ σ := (lt_of_not_ge hs).le
      refine (hhigh σ ⟨hs', hσ.2⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ hD
      apply Real.rpow_le_rpow_of_exponent_le hQ
      have hratio : (2 : ℝ) / σ ≤ 241 / 100 :=
        (div_le_iff₀ hσ0).2 (by linarith)
      calc
        2 * (1 - σ) / σ = (2 / σ) * (1 - σ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio hgap
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ hD)
  calc
    Q ^ ((241 / 100 : ℝ) * (1 - σ)) =
        (Q ^ (12 / 5 : ℝ)) ^ ((241 / 240 : ℝ) * (1 - σ)) := by
      rw [← Real.rpow_mul hQ0]
      congr 1
      ring
    _ ≤ (y ^ (119 / 120 : ℝ)) ^ ((241 / 240 : ℝ) * (1 - σ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hQ0 _) hbudget (by positivity)
    _ = Real.exp (((119 / 120 : ℝ) * (241 / 240)) * ((1 - σ) * Real.log y)) := by
      rw [← Real.rpow_mul hy0.le, Real.rpow_def_of_pos hy0]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hgap (Real.log_nonneg hy))

private theorem total_count_budget_xv7q4 (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ Q : ℝ, 1 ≤ Q →
      Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) →
      Q ≤ y ∧ C * Q * Real.log Q ≤ y ^ (5 / 12 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1 / 288)).bound (one_div_pos.mpr hC)
  filter_upwards [hsmall, Filter.eventually_gt_atTop (1 : ℝ)] with y hsmall hy
  intro Q hQ hb
  have hy0 : 0 < y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hb' := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) hb
    (by norm_num : (0 : ℝ) ≤ 5 / 12)
  rw [← Real.rpow_mul hQ0.le, ← Real.rpow_mul hy0.le,
    show (12 / 5 : ℝ) * (5 / 12) = 1 by norm_num, Real.rpow_one,
    show (119 / 120 : ℝ) * (5 / 12) = 119 / 288 by norm_num] at hb'
  have hQy : Q ≤ y := hb'.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (119 / 288 : ℝ) ≤ 1))
  refine ⟨hQy, ?_⟩
  have hlog : Real.log y ≤ 1 / C * y ^ (1 / 288 : ℝ) := by
    simpa only [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hy.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] using hsmall
  have hClog : C * Real.log Q ≤ y ^ (1 / 288 : ℝ) := calc
    _ ≤ C * (1 / C * y ^ (1 / 288 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_log hQ0 hQy).trans hlog) hC.le
    _ = _ := by field_simp
  calc
    C * Q * Real.log Q = Q * (C * Real.log Q) := by ring
    _ ≤ y ^ (119 / 288 : ℝ) * y ^ (1 / 288 : ℝ) :=
      mul_le_mul hb' hClog (mul_nonneg hC.le (Real.log_nonneg hQ))
        (Real.rpow_nonneg hy0.le _)
    _ = _ := by
      rw [← Real.rpow_add hy0]
      congr 1
      norm_num

private theorem normalized_gap_count_xv7q4 {y D : ℝ} (hy : 1 < y) (hD : 1 ≤ D)
    (Z : Finset ℂ) (m : ℂ → ℕ)
    (htotal : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ))
    (hcount : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        D * Real.exp ((249 / 250 : ℝ) * ((1 - σ) * Real.log y))) :
    ∀ v : ℝ, 0 ≤ v →
      (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log y ≤ v), (m ρ : ℝ)) ≤
        D * Real.exp ((249 / 250 : ℝ) * v) := by
  intro v hv
  let L := Real.log y
  have hL : 0 < L := Real.log_pos hy
  by_cases hvL : v ≤ L / 2
  · let σ := 1 - v / L
    have hs : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, sub_le_self _ (div_nonneg hv hL.le)⟩
      have h : v / L ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith)
      dsimp only [σ]
      linarith
    have hf : Z.filter (fun ρ => (1 - ρ.re) * L ≤ v) =
        Z.filter (fun ρ => σ ≤ ρ.re) := by
      ext ρ
      simp only [Finset.mem_filter, σ]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨hz, by linarith [(le_div_iff₀ hL).2 h]⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, (le_div_iff₀ hL).1 (by linarith)⟩
    have he : (1 - σ) * L = v := by
      dsimp only [σ]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hL.ne']
    change (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * L ≤ v), (m ρ : ℝ)) ≤ _
    rw [hf, ← he]
    exact hcount σ hs
  · calc
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ y ^ (5 / 12 : ℝ) := htotal
      _ ≤ Real.exp ((249 / 250 : ℝ) * v) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
        apply Real.exp_le_exp.mpr
        change L * (5 / 12 : ℝ) ≤ 249 / 250 * v
        linarith
      _ ≤ D * Real.exp ((249 / 250 : ℝ) * v) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hD

private theorem zero_weight_saving_xv7q4 (A d η c γ : ℝ)
    (hη : 0 < η) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log y ≤ v), (m ρ : ℝ)) ≤
          Real.log y ^ d * Real.exp ((1 - η) * v)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  have hp := sub_pos.mpr hγ
  have hsmall :=
    (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hη hc) (-(A + d + 1) / (1 - γ))).bound
      (show 0 < 1 / (2 * Real.exp 1) by positivity)
  have hlim := (tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (1 : ℝ)] with y hs hlog hy
  intro Z m hstrip hcount
  let L := Real.log y
  let t := L ^ (1 - γ)
  let x (ρ : ℂ) := (1 - ρ.re) * L
  have hL : 0 < L := Real.log_pos hy
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hprod : L ^ γ * t = L := by
    dsimp only [t]
    rw [← Real.rpow_add hL, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  have hfree : c / L ^ γ * L = c * t := calc
    _ = c / L ^ γ * (L ^ γ * t) := congrArg _ hprod.symm
    _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hL γ)]
  have hx (ρ : ℂ) (hρ : ρ ∈ Z) : c * t ≤ x ρ ∧ x ρ ≤ L := by
    rw [← hfree]
    obtain ⟨hlo, hhi⟩ := hstrip ρ hρ
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hL.le,
      mul_le_of_le_one_left hL.le (by linarith)⟩
  have hraw := weighted_zero_density_sum_xv7q4 Z x (fun ρ => (m ρ : ℝ))
    (mul_nonneg hc.le ht.le) hL.le (Real.rpow_nonneg hL.le d) hη.le
    (fun _ _ => Nat.cast_nonneg _) hx hcount
  have hpow (ρ : ℂ) : y ^ (ρ.re - 1) = Real.exp (-x ρ) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
    congr 1
    dsimp only [x, L]
    ring
  simp only [hpow]
  apply hraw.trans
  change ‖Real.exp (-(η * c) * t)‖ ≤ 1 / (2 * Real.exp 1) *
    ‖t ^ (-(A + d + 1) / (1 - γ))‖ at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hs
  have htPow : t ^ (-(A + d + 1) / (1 - γ)) = L ^ (-(A + d + 1)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hL.le]
    congr 1
    field_simp [hp.ne']
  rw [htPow] at hs
  rw [show 1 - η * (c * t) = 1 + (-(η * c) * t) by ring, Real.exp_add]
  change 1 ≤ L at hlog
  calc
    _ ≤ (2 * L) * L ^ d * (Real.exp 1 * (1 / (2 * Real.exp 1) * L ^ (-(A + d + 1)))) := by
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL.le d)
    _ = L * L ^ d * L ^ (-(A + d + 1)) := by field_simp
    _ = L ^ (-A) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring

private theorem weighted_zero_mass_xv7q4 (A B d c γ : ℝ)
    (hd : 0 ≤ d) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))
      ∀ (Z : Finset ℂ) (m : ℂ → ℕ), 1 ≤ Q →
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) →
      (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  filter_upwards [hybrid_height_xv7q4 B (2 * B + 2),
    zero_weight_saving_xv7q4 A d (1 / 250) c γ (by norm_num) hc hγ,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, Filter.eventually_gt_atTop (1 : ℝ)] with
      y hheight hweight hlog hy
  intro u q hu hq Q Z m hQ hstrip htotal hlow hhigh
  have hD : 1 ≤ Real.log y ^ d := Real.one_le_rpow hlog hd
  have hdensity := density_envelope_xv7q4
    (fun σ => ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) hy.le hQ
    (hheight u q hu hq) (zero_le_one.trans hD) hlow hhigh
  refine hweight Z m hstrip fun v hv => ?_
  rw [show (1 : ℝ) - 1 / 250 = 249 / 250 by norm_num]
  exact normalized_gap_count_xv7q4 hy hD Z m htotal hdensity v hv


/-- LEAF: the height margin step. In the short range, the square of the
modulus times the explicit formula cutoff height has twelfth power at most
y to the 119 over 120 power. -/
theorem leaf_liu_zhan_hybrid_height (B A : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ((q : ℝ) ^ 2 * (y / u * Real.log y ^ A)) ^ (12 / 5 : ℝ) ≤
        y ^ (119 / 120 : ℝ) := by
  exact hybrid_height_xv7q4 B A

/-- LEAF: the total count budget step. Under the height margin, the square of
the modulus times the cutoff height is at most y, and the global zero count
majorant is at most y to the 5 over 12 power. -/
theorem leaf_liu_zhan_total_count_budget (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ Q : ℝ, 1 ≤ Q →
      Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) →
      Q ≤ y ∧ C * Q * Real.log Q ≤ y ^ (5 / 12 : ℝ) := by
  exact total_count_budget_xv7q4 C hC

/-- LEAF: the remainder scale step. In the short range the explicit formula
remainder bound fits the short dyadic scale. -/
theorem leaf_liu_zhan_remainder_scale (B : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u →
      Real.log y + Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
        2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := by
  exact remainder_scale_xv7q4 B

/-- LEAF: the weighted zero mass step. A logarithmic zero-free power below
one, a total count below y to the 5 over 12 power, and the two density bounds
give every fixed logarithmic saving for the weighted zero sum. -/
theorem leaf_liu_zhan_weighted_zero_mass (A B d c γ : ℝ)
    (hd : 0 ≤ d) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))
      ∀ (Z : Finset ℂ) (m : ℂ → ℕ), 1 ≤ Q →
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) →
      (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  exact weighted_zero_mass_xv7q4 A B d c γ hd hc hγ

private theorem weighted_zero_pair_schur_xv7q4 {ι : Type*} (Z : Finset ι) (m w : ι → ℝ) (t : ι → ℝ) (B : ℝ)
    (hm : ∀ i ∈ Z, 0 ≤ m i)
    (hrow : ∀ i ∈ Z, ∑ j ∈ Z, m j / max 1 |t i - t j| ≤ B) :
    (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i * w j / max 1 |t i - t j|) ≤ B * ∑ i ∈ Z, m i * w i ^ 2 := by
  have hpt (i : ι) (hi : i ∈ Z) (j : ι) (hj : j ∈ Z) : 2 * (m i * m j * w i * w j / max 1 |t i - t j|) ≤
      (m i * m j * w i ^ 2 + m i * m j * w j ^ 2) / max 1 |t i - t j| := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (sq_nonneg (w i - w j))]) (by positivity)
  have heq : (∑ i ∈ Z, ∑ j ∈ Z, (m i * m j * w i ^ 2 + m i * m j * w j ^ 2) / max 1 |t i - t j|) =
      2 * ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
    simp_rw [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => m i * m j * w j ^ 2 / max 1 |t i - t j|)]
    have hh : (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i ^ 2 / max 1 |t i - t j|) =
        ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hh' : (∑ j ∈ Z, ∑ i ∈ Z, m i * m j * w j ^ 2 / max 1 |t i - t j|) =
        ∑ j ∈ Z, (m j * w j ^ 2) * (∑ i ∈ Z, m i / max 1 |t j - t i|) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_sub_comm]
      ring
    rw [hh, hh']
    ring
  have hp : 2 * (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i * w j / max 1 |t i - t j|) ≤
      2 * ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
    rw [← heq]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  have hr : (∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|)) ≤
      B * ∑ i ∈ Z, m i * w i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hm i hi) (sq_nonneg (w i)))
  linarith

private theorem unit_bin_mass_bound_xv7q4 {ι : Type*} [DecidableEq ι] (Z : Finset ι) (m t : ι → ℝ) (ξ B : ℝ) (k : ℕ)
    (hm : ∀ j ∈ Z, 0 ≤ m j)
    (hunit : ∀ τ : ℝ, ∑ j ∈ Z.filter (fun j => |t j - τ| ≤ 1 / 2), m j ≤ B) :
    (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j) ≤ 2 * B := by
  let P := Z.filter (fun j => |t j - (ξ + (k : ℝ) + 1 / 2)| ≤ 1 / 2)
  let M := Z.filter (fun j => |t j - (ξ - (k : ℝ) - 1 / 2)| ≤ 1 / 2)
  have hsub : Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k) ⊆ P ∪ M := by
    intro j hj
    obtain ⟨hjZ, hjk⟩ := Finset.mem_filter.mp hj
    have hl := Nat.floor_le (abs_nonneg (t j - ξ))
    have hu := Nat.lt_floor_add_one |t j - ξ|
    rw [hjk] at hl hu
    rcases le_total ξ (t j) with hp | hp
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨hjZ, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hl hu
      rw [abs_le]
      constructor <;> linarith
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hjZ, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hl hu
      rw [abs_le]
      constructor <;> linarith
  have hnonneg : ∀ j ∈ P ∪ M, 0 ≤ m j := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hm j (Finset.mem_filter.mp hj).1
    · exact hm j (Finset.mem_filter.mp hj).1
  calc
    _ ≤ ∑ j ∈ P ∪ M, m j := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnonneg j hj)
    _ ≤ (∑ j ∈ P, m j) + ∑ j ∈ M, m j := by
      have hh := Finset.sum_union_inter (s₁ := P) (s₂ := M) (f := m)
      have hn : 0 ≤ ∑ j ∈ P ∩ M, m j := Finset.sum_nonneg (fun j hj =>
        hm j (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1)
      linarith
    _ ≤ 2 * B := by linarith [hunit (ξ + (k : ℝ) + 1 / 2), hunit (ξ - (k : ℝ) - 1 / 2)]

private theorem zero_kernel_row_bound_xv7q4 {ι : Type*} [DecidableEq ι] (Z : Finset ι) (m t : ι → ℝ) (ξ B : ℝ) (K : ℕ)
    (hm : ∀ j ∈ Z, 0 ≤ m j) (hB : 0 ≤ B)
    (hheight : ∀ j ∈ Z, |t j - ξ| ≤ K)
    (hunit : ∀ τ : ℝ, ∑ j ∈ Z.filter (fun j => |t j - τ| ≤ 1 / 2), m j ≤ B) :
    (∑ j ∈ Z, m j / max 1 |t j - ξ|) ≤ 4 * B * (1 + Real.log (K + 1)) := by
  let J := Finset.range (K + 1)
  have hmap : ∀ j ∈ Z, ⌊|t j - ξ|⌋₊ ∈ J := by
    intro j hj
    apply Finset.mem_range.mpr
    have hf := Nat.floor_mono (hheight j hj)
    rw [Nat.floor_natCast] at hf
    omega
  have hgroup : (∑ j ∈ Z, m j / max 1 |t j - ξ|) =
      ∑ k ∈ J, ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k),
        m j / max 1 |t j - ξ| := by
    exact (Finset.sum_fiberwise_of_maps_to hmap (fun j => m j / max 1 |t j - ξ|)).symm
  have hbin (k : ℕ) : (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k),
      m j / max 1 |t j - ξ|) ≤ (2 * B) / max 1 (k : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j / max 1 (k : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjZ, hjk⟩ := Finset.mem_filter.mp hj
        have hl := Nat.floor_le (abs_nonneg (t j - ξ))
        rw [hjk] at hl
        exact div_le_div_of_nonneg_left (hm j hjZ) (by positivity) (max_le_max_left 1 hl)
      _ = (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j) / max 1 (k : ℝ) := by
        rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (unit_bin_mass_bound_xv7q4 Z m t ξ B k hm hunit) (by positivity)
  have hrecip (k : ℕ) : 1 / max 1 (k : ℝ) ≤ 2 / (k + 1 : ℝ) := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases k with _ | k
    · norm_num
    · have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      rw [max_eq_right h1]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ = ∑ k ∈ J, ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j / max 1 |t j - ξ| := hgroup
    _ ≤ ∑ k ∈ J, (2 * B) / max 1 (k : ℝ) := Finset.sum_le_sum (fun k hk => hbin k)
    _ ≤ ∑ k ∈ J, (2 * B) * (2 / (k + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hrecip k) (by positivity : 0 ≤ 2 * B)
    _ = 4 * B * (harmonic (K + 1) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
      dsimp only [J]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    _ ≤ _ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (K + 1)) (by positivity : 0 ≤ 4 * B)

private theorem increment_energy_of_unit_count_xv7q4 {Y u T B : ℝ} (hY : 0 < Y)
    (hu : 0 ≤ u) (huY : u ≤ Y) (hB : 0 ≤ B) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∫ t in Y / 4..Y,
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ^ 2) ≤
      128 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) := by
  let K := ⌈2 * T⌉₊
  let C := 4 * B * (1 + Real.log ((K : ℝ) + 1))
  let w (ρ : ℂ) := Y ^ ((ρ.re - 1) / 2)
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) : (∑ z ∈ Z, (m z : ℝ) / max 1 |ρ.im - z.im|) ≤ C := by
    simp_rw [abs_sub_comm ρ.im]
    refine zero_kernel_row_bound_xv7q4 Z (fun z => (m z : ℝ)) Complex.im ρ.im B K
      (fun _ _ => Nat.cast_nonneg _) hB ?_ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ hρ).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hSchur := weighted_zero_pair_schur_xv7q4 Z (fun z => (m z : ℝ)) w Complex.im C
    (fun _ _ => Nat.cast_nonneg _) hrow
  have hpower (ρ z : ℂ) : Y ^ ((ρ.re + z.re) / 2 - 1) = w ρ * w z := by
    dsimp only [w]
    rw [← Real.rpow_add hY]
    congr 1
    ring
  have hweight (ρ : ℂ) : w ρ ^ 2 = Y ^ (ρ.re - 1) := by
    dsimp only [w]
    rw [← Real.rpow_two, ← Real.rpow_mul hY.le]
    congr 1
    ring
  have hE := square_zero_increment_sum_energy_le hY hu huY Z id (fun ρ => (m ρ : ℂ))
    (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2.1⟩) (fun ρ hρ h => by
      change ρ = 0 at h
      simpa [h] using (hZ ρ hρ).1)
  simp only [id_eq, Complex.norm_natCast, hpower] at hE
  refine hE.trans ?_
  have hPair (ρ z : ℂ) : (m ρ : ℝ) * (m z : ℝ) *
      (128 * (w ρ * w z) / (1 + |ρ.im - z.im|)) ≤
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z / max 1 |ρ.im - z.im|) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    have hden : max 1 |ρ.im - z.im| ≤ 1 + |ρ.im - z.im| :=
      max_le (by linarith [abs_nonneg (ρ.im - z.im)]) (by linarith)
    have hnum : (m ρ : ℝ) * (m z : ℝ) * (128 * (w ρ * w z)) =
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z) := by ring
    rw [hnum]
    apply div_le_div_of_nonneg_left _ (lt_of_lt_of_le one_pos (le_max_left _ _)) hden
    dsimp only [w]
    positivity
  calc
    _ ≤ u ^ 2 / 4 * ∑ ρ ∈ Z, ∑ z ∈ Z,
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z / max 1 |ρ.im - z.im|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ =>
        Finset.sum_le_sum fun z _ => hPair ρ z) (by positivity)
    _ ≤ u ^ 2 / 4 * (128 * (C * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2)) := by
      simp_rw [← Finset.mul_sum]
      gcongr
    _ = _ := by simp only [hweight, C, K]; ring

private theorem dyadic_energy_core_xv7q4 {y u T B R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hB : 0 ≤ B)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  let A (t : ℝ) := ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n
  let D (t : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) *
    ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)
  let C := 128 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
    ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
  have hyy : y ≤ 2 * y := by linarith
  have hlo : (2 * y) / 4 ≤ y := by linarith
  have haa : IntervalIntegrable (fun t => ‖A t‖ ^ 2) MeasureTheory.volume y (2 * y) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable _ c u y (2 * y)
  have hD : ContinuousOn (fun t => ‖D t‖ ^ 2) (Set.uIcc ((2 * y) / 4) (2 * y)) := by
    rw [Set.uIcc_of_le (hlo.trans hyy)]
    have hpow (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.Ioi 0) :=
      fun t ht => (Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')).continuousWithinAt
    have hpos : Set.Icc ((2 * y) / 4) (2 * y) ⊆ Set.Ioi 0 :=
      fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have hshift : Set.MapsTo (fun t => t + u) (Set.Icc ((2 * y) / 4) (2 * y)) (Set.Ioi 0) :=
      fun t ht => add_pos_of_pos_of_nonneg (hpos ht) hu
    refine (continuousOn_finsetSum Z fun ρ _ => ?_).norm.pow 2
    exact continuousOn_const.mul
      ((((hpow _).comp (continuousOn_id.add continuousOn_const) hshift).sub
        ((hpow _).mono hpos)).div_const _)
  have hdi : IntervalIntegrable (fun t => ‖D t‖ ^ 2) MeasureTheory.volume ((2 * y) / 4) (2 * y) :=
    hD.intervalIntegrable
  have hshort : IntervalIntegrable (fun t => ‖D t‖ ^ 2) MeasureTheory.volume y (2 * y) :=
    hdi.mono_set (by
      rw [Set.uIcc_of_le hyy, Set.uIcc_of_le (hlo.trans hyy)]
      exact Set.Icc_subset_Icc_left hlo)
  have hz : (∫ t in y..2 * y, ‖D t‖ ^ 2) ≤ C := by
    refine (intervalIntegral.integral_mono_interval hlo hyy le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdi).trans ?_
    exact increment_energy_of_unit_count_xv7q4 (by positivity) hu (by linarith)
      hB Z m hZ hunit
  have hpt (t : ℝ) (ht : t ∈ Set.Icc y (2 * y)) : ‖A t‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 := by
    have h := (norm_sub_le (A t + D t) (D t)).trans (add_le_add (happrox t ht) le_rfl)
    rw [add_sub_cancel_right] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (R - ‖D t‖)])
  change (∫ t in y..2 * y, ‖A t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in y..2 * y, 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hyy haa (intervalIntegrable_const.add (hshort.const_mul 2)) hpt
    _ = 2 * y * R ^ 2 + 2 * (∫ t in y..2 * y, ‖D t‖ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hshort.const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    _ ≤ 2 * y * R ^ 2 + 2 * C := by gcongr
    _ = _ := by dsimp [C]; ring

/-- LEAF: the mean square step. A uniform pointwise bound on the centered
prefix plus its zero increments, together with a local count bound for the
zero ordinates, bounds the dyadic square energy by the remainder square plus
the weighted zero moment. -/
theorem leaf_liu_zhan_dyadic_energy_le_zero_moment {y u T K R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hK : 0 ≤ K)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ K)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  exact dyadic_energy_core_xv7q4 hy hu huy hK c Z m hZ hunit happrox

/-- LEAF: the zero data step for primitive characters. For the centered
von Mangoldt coefficient twisted by a primitive character in the short range,
there is a finite zero list with strip gap, local and total counts, the two
density bounds, and a uniform pointwise explicit formula approximation. -/
theorem leaf_liu_zhan_primitive_zero_data (B : ℝ) (hB : 0 < B) :
    ∃ d r c γ C y0 : ℝ,
      0 ≤ d ∧ 0 ≤ r ∧ 0 < c ∧ γ < 1 ∧ 0 < C ∧
      ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        u < y / Real.log y ^ (4 * B + 1) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        let T : ℝ := y / u * Real.log y ^ (2 * B + 2)
        let Q : ℝ := (q : ℝ) ^ 2 * T
        ∃ (K : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ),
          1 ≤ Q ∧ 0 ≤ K ∧
          (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ ∧ |ρ.im| ≤ T) ∧
          (∀ τ : ℝ,
            ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤
              Real.log y ^ d) ∧
          (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ C * Q * Real.log Q ∧
          (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
            ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
              Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) ∧
          (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
            ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
              Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) ∧
          (∀ t ∈ Set.Icc y (2 * y),
            ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
                (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u),
                (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
                  (if χ = 1 then 1 else 0)) * χ n) +
              ∑ ρ ∈ Z, (m ρ : ℂ) *
                ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
              r * (Real.log y + Real.sqrt y / T * Real.log y ^ 2)) := by
  sorry

theorem leaf_liu_zhan_short_primitive_dyadic_mean_split (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        u < y / Real.log y ^ (4 * B + 1) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        dyadicSquareEnergy y u
          (fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
            (if χ = 1 then 1 else 0)) * χ m) ≤ K * u ^ 2 / Real.log y ^ (4 * B) := by
  obtain ⟨d, r, c, γ, C, y0d, hd, hr, hc, hγ, hC, hdata⟩ :=
    leaf_liu_zhan_primitive_zero_data B hB
  have hev_hyb := leaf_liu_zhan_hybrid_height B (2 * B + 2)
  have hev_bud := leaf_liu_zhan_total_count_budget C hC
  have hev_rem := leaf_liu_zhan_remainder_scale B
  have hev_mass := leaf_liu_zhan_weighted_zero_mass (4 * B + d + 1) B d c γ hd hc hγ
  have hev_log := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hev := hev_hyb.and (hev_bud.and (hev_rem.and (hev_mass.and hev_log)))
  obtain ⟨y0a, hy0a⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8 * r ^ 2 + 768, max (max y0d y0a) 4, by positivity, ?_⟩
  intro y hy hy2 u hu huy hwidth q hq hqL χ hχ
  have hyd : y0d ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hya : y0a ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy4 : (4 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  obtain ⟨hhyb, hbud, hrem, hmass, hlog1⟩ := hy0a y hya
  have hypos : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log y := hlog1
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hypos.le _).trans hu.le
  have hu_pos : 0 < u := (Real.rpow_pos_of_pos hypos _).trans hu
  let T : ℝ := y / u * Real.log y ^ (2 * B + 2)
  let Q : ℝ := (q : ℝ) ^ 2 * T
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg (div_nonneg hypos.le hu_pos.le) (Real.rpow_nonneg hL.le _)
  have hQdef : Q = (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2)) := by
    dsimp only [Q, T]
  have hdata_y := hdata y hyd hy2 u hu huy hwidth q hq hqL χ hχ
  dsimp only at hdata_y
  obtain ⟨K0, Z, m, hQ1, hK0, hstrip, hunit, htotal, hlow, hhigh, happrox⟩ := hdata_y
  have hmargin : ((q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))) ^ (12 / 5 : ℝ) ≤
      y ^ (119 / 120 : ℝ) := hhyb u q hu hqL
  have hmargin' : Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) := by
    rwa [hQdef]
  obtain ⟨hQle, hcount⟩ := hbud Q (by simpa [hQdef] using hQ1) hmargin'
  have hstrip' : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ :=
    fun ρ hρ => ⟨(hstrip ρ hρ).1.le, (hstrip ρ hρ).2.1⟩
  have htotal' : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) := htotal.trans hcount
  have hlow' := hlow
  have hhigh' := hhigh
  have hmass_y : (∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1)) ≤
      Real.log y ^ (-(4 * B + d + 1)) :=
    hmass u q hu hqL Z m (by simpa [hQdef] using hQ1) hstrip' htotal' hlow' hhigh'
  have hRe1 : ∀ ρ ∈ Z, ρ.re ≤ 1 := by
    intro ρ hρ
    have hcpos : 0 ≤ c / Real.log y ^ γ := by positivity
    linarith [(hstrip ρ hρ).2.1]
  have hsum2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤
      Real.log y ^ (-(4 * B + d + 1)) := by
    refine (Finset.sum_le_sum (fun ρ hρ => ?_)).trans hmass_y
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (sub_nonpos.mpr (hRe1 ρ hρ)))
      (Nat.cast_nonneg _)
  have hscale : Real.log y +
      Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
      2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := hrem u hu
  let R : ℝ := 2 * r * (u / (Real.sqrt y * Real.log y ^ (2 * B)))
  have happrox' : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u),
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
            (if χ = 1 then 1 else 0)) * χ n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) *
          ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R := by
    intro t ht
    have h := (happrox t ht).trans (mul_le_mul_of_nonneg_left hscale hr)
    dsimp only [R]
    linarith only [h]
  have hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T :=
    fun ρ hρ => ⟨(hstrip ρ hρ).1, hRe1 ρ hρ, (hstrip ρ hρ).2.2⟩
  have hunit' : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ Real.log y ^ d :=
    hunit
  have henergy := leaf_liu_zhan_dyadic_energy_le_zero_moment hypos hu0 huy
    (Real.rpow_nonneg hL.le d)
    (fun n => (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
      (if χ = 1 then 1 else 0)) * χ n) Z m hZ hunit' happrox'
  have hTy : T ≤ y := by
    have hqpow : 1 ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    have hTQ : T ≤ Q := by
      dsimp only [Q]
      exact le_mul_of_one_le_left hT0 hqpow
    exact hTQ.trans hQle
  have hceil : (⌈2 * T⌉₊ + 1 : ℝ) ≤ y ^ 2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)
    have hT := hTy
    nlinarith [sq_nonneg (y - 4)]
  have hlogT : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * Real.log y := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ⌈2 * T⌉₊ + 1) hceil
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hL1]
  have hR : 2 * y * R ^ 2 = 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) := by
    have hpow : (Real.log y ^ (2 * B)) ^ 2 = Real.log y ^ (4 * B) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
      congr 1
      ring
    simp only [R, div_pow, mul_pow, Real.sq_sqrt hypos.le, hpow]
    field_simp [hypos.ne']
    ring
  have hfactor : Real.log y ^ d * Real.log y * Real.log y ^ (-(4 * B + d + 1)) =
      (Real.log y ^ (4 * B))⁻¹ := calc
    _ = Real.log y ^ d * Real.log y ^ (1 : ℝ) * Real.log y ^ (-(4 * B + d + 1)) := by
      rw [Real.rpow_one]
    _ = Real.log y ^ (-(4 * B)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ = _ := Real.rpow_neg hL.le _
  refine henergy.trans ?_
  rw [hR]
  calc
    8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
        256 * u ^ 2 * Real.log y ^ d * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
          ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
        ≤ 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
          256 * u ^ 2 * Real.log y ^ d * (3 * Real.log y) *
            Real.log y ^ (-(4 * B + d + 1)) := by
      gcongr
    _ = 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
          768 * u ^ 2 * (Real.log y ^ d * Real.log y *
            Real.log y ^ (-(4 * B + d + 1))) := by ring
    _ = (8 * r ^ 2 + 768) * u ^ 2 / Real.log y ^ (4 * B) := by
      rw [hfactor, div_eq_mul_inv, div_eq_mul_inv]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628.Recut880
