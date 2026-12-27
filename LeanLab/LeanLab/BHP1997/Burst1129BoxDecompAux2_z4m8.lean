/-
Helper module for BHP1997 Burst1129BoxReduceSplit, tag _z4m8.
-/
import LeanLab.BHP1997.Burst1129BoxDecompAux1_z4m8

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
open scoped BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem plane_bad_card_aux_z4m8 {N : ℕ} {ε : ℝ}
    (S : Finset ((ℕ × ℕ) × ℕ))
    (forms : Finset ((ℤ × ℤ) × ℤ))
    (hforms_card : forms.card ≤ 3375)
    (hforms_cov : ∀ c : (ℤ × ℤ) × ℤ,
      |c.1.1| ≤ 7 → |c.1.2| ≤ 7 → |c.2| ≤ 7 → c ≠ ((0, 0), 0) → c ∈ forms)
    (hforms_sub : ∀ c ∈ forms,
      |c.1.1| ≤ 7 ∧ |c.1.2| ≤ 7 ∧ |c.2| ≤ 7 ∧ c ≠ ((0, 0), 0))
    (hS : ∀ p ∈ S, p.1.1 < N ∧ p.1.2 < N ∧ p.2 < N ∧
      ∃ c : (ℤ × ℤ) × ℤ,
        (|c.1.1| ≤ 7 ∧ |c.1.2| ≤ 7 ∧ |c.2| ≤ 7 ∧ c ≠ ((0, 0), 0)) ∧
        ∃ k : ℝ,
          (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
            k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
            k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
            k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
            k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ∧
          |(c.1.1 : ℝ) * (p.1.1 : ℝ) + (c.1.2 : ℝ) * (p.1.2 : ℝ) +
              (c.2 : ℝ) * (p.2 : ℝ) - k * (N : ℝ)| ≤ 21) :
    (S.card : ℝ) ≤ 1500000 * (N : ℝ) ^ 2 := by
  classical
  let constVal : Fin 7 → ℝ :=
    ![0, 1 / 2, upperC1 ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε,
      2 * (1 / 16 - 1 / 10 ^ 5) - ε,
      2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε),
      2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)]
  have hex : ∀ p ∈ S, ∃ l : ((ℤ × ℤ) × ℤ) × Fin 7,
      l.1 ∈ forms ∧
      |(l.1.1.1 : ℝ) * (p.1.1 : ℝ) + (l.1.1.2 : ℝ) * (p.1.2 : ℝ) +
          (l.1.2 : ℝ) * (p.2 : ℝ) - constVal l.2 * (N : ℝ)| ≤ 21 := by
    intro p hp
    obtain ⟨_, _, _, c, hc, k, hk, hclose⟩ := hS p hp
    obtain ⟨hc1, hc2, hc3, hcne⟩ := hc
    have hcform := hforms_cov c hc1 hc2 hc3 hcne
    rcases hk with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6
    · refine ⟨(c, 0), hcform, ?_⟩; simpa [constVal, hk0] using hclose
    · refine ⟨(c, 1), hcform, ?_⟩; simpa [constVal, hk1] using hclose
    · refine ⟨(c, 2), hcform, ?_⟩; simpa [constVal, hk2] using hclose
    · refine ⟨(c, 3), hcform, ?_⟩; simpa [constVal, hk3] using hclose
    · refine ⟨(c, 4), hcform, ?_⟩; simpa [constVal, hk4] using hclose
    · refine ⟨(c, 5), hcform, ?_⟩; simpa [constVal, hk5] using hclose
    · refine ⟨(c, 6), hcform, ?_⟩; simpa [constVal, hk6] using hclose
  let labels : Finset (((ℤ × ℤ) × ℤ) × Fin 7) := forms ×ˢ Finset.univ
  let lab : ((ℕ × ℕ) × ℕ) → ((ℤ × ℤ) × ℤ) × Fin 7 :=
    fun p => if hp : p ∈ S then Classical.choose (hex p hp) else (((1, 0), 0), 0)
  have hlab : ∀ p ∈ S, lab p ∈ labels ∧
      |((lab p).1.1.1 : ℝ) * (p.1.1 : ℝ) + ((lab p).1.1.2 : ℝ) * (p.1.2 : ℝ) +
          ((lab p).1.2 : ℝ) * (p.2 : ℝ) - constVal (lab p).2 * (N : ℝ)| ≤ 21 := by
    intro p hp
    have hspec := Classical.choose_spec (hex p hp)
    simp only [lab, hp, dif_pos]
    exact ⟨Finset.mem_product.mpr ⟨hspec.1, Finset.mem_univ _⟩, hspec.2⟩
  have hlabels_card : labels.card ≤ 28000 := by
    have h1 : labels.card = forms.card * 7 := by
      simp [labels, Finset.card_product]
    rw [h1]
    omega
  set R : Finset ℕ := Finset.range N with hR
  set T : Finset ((ℕ × ℕ) × ℕ) := (R ×ˢ R) ×ˢ R with hT
  have hfiber : ∀ l ∈ labels,
      (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ) ≤ 44 * (N : ℝ) ^ 2 := by
    intro l hl
    have hlform : l.1 ∈ forms := (Finset.mem_product.mp hl).1
    obtain ⟨hl1, hl2, hl3, hlne⟩ := hforms_sub l.1 hlform
    have hsub : S.filter (fun p => lab p = l) ⊆
        T.filter (fun p : (ℕ × ℕ) × ℕ =>
          |(l.1.1.1 : ℝ) * (p.1.1 : ℝ) + (l.1.1.2 : ℝ) * (p.1.2 : ℝ) +
              (l.1.2 : ℝ) * (p.2 : ℝ) - constVal l.2 * (N : ℝ)| ≤ 21) := by
      intro p hp
      obtain ⟨hpS, hpl⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, h3, -⟩ := hS p hpS
      have hcl := (hlab p hpS).2
      rw [hpl] at hcl
      have hpT : p ∈ T := by
        rw [hT, Finset.mem_product, Finset.mem_product]
        exact ⟨⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩,
          Finset.mem_range.mpr h3⟩
      exact Finset.mem_filter.mpr ⟨hpT, hcl⟩
    have hlin := linear_form_triple_card_le_z4m8 (N := N) l.1.1.1 l.1.1.2 l.1.2
      (by
        intro hcon
        apply hlne
        have h11 : l.1.1.1 = 0 := congrArg Prod.fst hcon
        have h12 : l.1.1.2 = 0 := congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) hcon
        have h13 : l.1.2 = 0 := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) hcon
        exact Prod.ext (Prod.ext h11 h12) h13) (constVal l.2)
    have hcardle : (S.filter (fun p => lab p = l)).card ≤
        (T.filter (fun p : (ℕ × ℕ) × ℕ =>
          |(l.1.1.1 : ℝ) * (p.1.1 : ℝ) + (l.1.1.2 : ℝ) * (p.1.2 : ℝ) +
              (l.1.2 : ℝ) * (p.2 : ℝ) - constVal l.2 * (N : ℝ)| ≤ 21)).card :=
      Finset.card_le_card hsub
    have hconv : (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ) ≤
        (((T.filter (fun p : (ℕ × ℕ) × ℕ =>
          |(l.1.1.1 : ℝ) * (p.1.1 : ℝ) + (l.1.1.2 : ℝ) * (p.1.2 : ℝ) +
              (l.1.2 : ℝ) * (p.2 : ℝ) - constVal l.2 * (N : ℝ)| ≤ 21)).card : ℕ) : ℝ) := by
      exact_mod_cast hcardle
    refine le_trans hconv ?_
    simpa only [T, R] using hlin
  have himage_sub : S.image lab ⊆ labels := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    exact (hlab p hp).1
  have himage_le : (S.image lab).card ≤ labels.card :=
    Finset.card_le_card himage_sub
  have hfiber' : ∀ l ∈ S.image lab,
      (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ) ≤ 44 * (N : ℝ) ^ 2 :=
    fun l hl => hfiber l (himage_sub hl)
  have hcard := Finset.card_eq_sum_card_image lab S
  have hsumle : (∑ l ∈ S.image lab, (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ)) ≤
      (labels.card : ℝ) * (44 * (N : ℝ) ^ 2) := by
    calc (∑ l ∈ S.image lab, (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ))
        ≤ ∑ _l ∈ S.image lab, (44 * (N : ℝ) ^ 2) := Finset.sum_le_sum hfiber'
      _ = ((S.image lab).card : ℝ) * (44 * (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (labels.card : ℝ) * (44 * (N : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast himage_le) (by positivity)
  have hSconv : (S.card : ℝ) = (∑ l ∈ S.image lab,
      (((S.filter (fun p => lab p = l)).card : ℕ) : ℝ)) := by
    rw [hcard]
    push_cast
    rfl
  have hN2 : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  calc (S.card : ℝ) = _ := hSconv
    _ ≤ (labels.card : ℝ) * (44 * (N : ℝ) ^ 2) := hsumle
    _ ≤ 28000 * (44 * (N : ℝ) ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlabels_card) (by positivity)
    _ = 1232000 * (N : ℝ) ^ 2 := by ring
    _ ≤ 1500000 * (N : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by norm_num) hN2

theorem bounded_forms_exists_z4m8 :
    ∃ forms : Finset ((ℤ × ℤ) × ℤ),
      forms.card ≤ 3375 ∧
      (∀ c ∈ forms, |c.1.1| ≤ 7 ∧ |c.1.2| ≤ 7 ∧ |c.2| ≤ 7 ∧ c ≠ ((0, 0), 0)) ∧
      (∀ c : (ℤ × ℤ) × ℤ, |c.1.1| ≤ 7 → |c.1.2| ≤ 7 → |c.2| ≤ 7 →
        c ≠ ((0, 0), 0) → c ∈ forms) := by
  classical
  let I : Finset ℤ := Finset.Icc (-7 : ℤ) 7
  let forms : Finset ((ℤ × ℤ) × ℤ) :=
    (((I ×ˢ I) ×ˢ I).filter (fun c => c ≠ ((0, 0), 0)))
  refine ⟨forms, ?_, ?_, ?_⟩
  · have hsub : forms ⊆ ((I ×ˢ I) ×ˢ I) := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    have hI : I.card = 15 := by
      rw [Int.card_Icc]
      norm_num
    calc forms.card ≤ ((I ×ˢ I) ×ˢ I).card := hcard
      _ = 3375 := by rw [Finset.card_product, Finset.card_product, hI]
  · intro c hc
    obtain ⟨hcI, hcne⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_product, Finset.mem_product] at hcI
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcI
    have h1' := Finset.mem_Icc.mp h1
    have h2' := Finset.mem_Icc.mp h2
    have h3' := Finset.mem_Icc.mp h3
    exact ⟨abs_le.mpr h1', abs_le.mpr h2', abs_le.mpr h3', hcne⟩
  · intro c h1 h2 h3 hne
    refine Finset.mem_filter.mpr ⟨?_, hne⟩
    rw [Finset.mem_product, Finset.mem_product]
    exact ⟨⟨Finset.mem_Icc.mpr (abs_le.mp h1), Finset.mem_Icc.mpr (abs_le.mp h2)⟩,
      Finset.mem_Icc.mpr (abs_le.mp h3)⟩

theorem log_div_lt_rpow_iff_z4m8 {Y x lo : ℝ} (hY : 1 < Y) (hx : 0 < x) :
    lo < Real.log x / Real.log Y ↔ Y ^ lo < x := by
  have hY0 : 0 < Y := by linarith
  have hLY : 0 < Real.log Y := Real.log_pos hY
  rw [lt_div_iff₀ hLY]
  have hrpow : Y ^ lo = Real.exp (lo * Real.log Y) := by
    rw [Real.rpow_def_of_pos hY0, mul_comm]
  rw [hrpow]
  exact Real.lt_log_iff_exp_lt hx

theorem log_div_le_rpow_iff_z4m8 {Y x lo : ℝ} (hY : 1 < Y) (hx : 0 < x) :
    Real.log x / Real.log Y ≤ lo ↔ x ≤ Y ^ lo := by
  have hY0 : 0 < Y := by linarith
  have hLY : 0 < Real.log Y := Real.log_pos hY
  rw [div_le_iff₀ hLY]
  have hrpow : Y ^ lo = Real.exp (lo * Real.log Y) := by
    rw [Real.rpow_def_of_pos hY0, mul_comm]
  rw [hrpow]
  exact Real.log_le_iff_le_exp hx

theorem coeffBound_conv_sum_z4m8 (A B : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    Thm4.CoeffBound (fun n => ∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0) 1 := by
  intro n
  classical
  change ‖∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0‖ ≤
    ((n.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)
  have hinner : ∀ a ∈ A, (∑ b ∈ B, if a * b = n then (1 : ℂ) else 0) =
      if ∃ b ∈ B, a * b = n then (1 : ℂ) else 0 := by
    intro a ha
    have hapos : 0 < a := hA a ha
    by_cases hex : ∃ b ∈ B, a * b = n
    · rcases hex with ⟨b0, hb0, hbEq⟩
      rw [if_pos ⟨b0, hb0, hbEq⟩]
      have hsingle : ∀ b ∈ B, (if a * b = n then (1 : ℂ) else 0) =
          if b = b0 then (1 : ℂ) else 0 := by
        intro b hb
        by_cases hbb : b = b0
        · subst hbb; simp [hbEq]
        · have hne : a * b ≠ n := by
            intro h
            have heq : a * b = a * b0 := by rw [h, hbEq]
            exact hbb (Nat.eq_of_mul_eq_mul_left hapos heq)
          simp [hbb, hne]
      rw [Finset.sum_congr rfl hsingle]
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b hb hne; simp [hne]
      · intro hbnot; exact absurd hb0 hbnot
    · rw [if_neg hex]
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg]
      intro hab
      exact hex ⟨b, hb, hab⟩
  have hsum_eq : (∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0) =
      ((A.filter (fun a => ∃ b ∈ B, a * b = n)).card : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hinner a ha]
    by_cases h : ∃ b ∈ B, a * b = n <;> simp [h]
  rw [hsum_eq, Complex.norm_natCast]
  by_cases hn : n = 0
  · subst hn
    have hcard0 : (A.filter (fun a => ∃ b ∈ B, a * b = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hex
      rcases hex with ⟨b, hb, hab⟩
      have ha0 : 0 < a := hA a ha
      have hb0 : 0 < b := hB b hb
      have hpos : 0 < a * b := mul_pos ha0 hb0
      omega
    rw [hcard0]
    simp [Nat.divisors_zero]
  · have hsub : A.filter (fun a => ∃ b ∈ B, a * b = n) ⊆ n.divisors := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA, b, hbB, hab⟩
      have hapos : 0 < a := hA a haA
      have hdvd : a ∣ n := ⟨b, hab.symm⟩
      exact Nat.mem_divisors.mpr ⟨hdvd, hn⟩
    have hcard_nat := Finset.card_le_card hsub
    have hcast : (((A.filter (fun a => ∃ b ∈ B, a * b = n)).card : ℕ) : ℝ) ≤
        ((n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    calc (((A.filter (fun a => ∃ b ∈ B, a * b = n)).card : ℕ) : ℝ)
        ≤ ((n.divisors.card : ℕ) : ℝ) := hcast
      _ = ((n.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]

theorem dirPoly_conv_eq_mul_sums_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (A B : Finset ℕ) {F : ℝ} (hF : 0 < F)
    (hApos : ∀ a ∈ A, 0 < a) (hBpos : ∀ b ∈ B, 0 < b)
    (hwin : ∀ a ∈ A, ∀ b ∈ B,
      (1 / 2 : ℝ) * F < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 3 * F) :
    Thm4.dirPoly (fun n => ∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F χ s =
      (∑ a ∈ A, χ (a : ZMod q) / (a : ℂ) ^ s) *
        (∑ b ∈ B, χ (b : ZMod q) / (b : ℂ) ^ s) := by
  rw [dirPoly_product_pair_z4m8 χ s A B hF hApos hBpos hwin]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hm := charTerm_mul_z4m8 χ s (hApos a ha) (hBpos b hb)
  rw [← hm]

theorem dirPoly_primeCell_le_h5_z4m8 {ε : ℝ} (hε : 0 < ε) {K : ℝ → ℝ}
    (hK : ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    {A' : ℝ} (hA' : 0 < A') {x : ℝ} (hx : 3 ≤ x)
    {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {low step : ℝ} (hstep : 0 < step)
    (hstepY : (x ^ (11 / 20 + ε)) ^ step ≤ 3 / 2)
    (hlowC1 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (x ^ (11 / 20 + ε)) ^ low)
    (hlow1 : low ≤ 1)
    {t : ℝ} (ht0 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t|)
    (htY : |t| ≤ x ^ (11 / 20 + ε)) :
    ‖Thm4.dirPoly
        (fun n : ℕ =>
          ∑ a ∈ (Finset.range (⌊(x ^ (11 / 20 + ε)) ^ (low + step)⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ (x ^ (11 / 20 + ε)) ^ low < (n : ℝ) ∧
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (low + step)),
            ∑ b ∈ ({1} : Finset ℕ), if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 ((x ^ (11 / 20 + ε)) ^ low)
        (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
      K A' * ((x ^ (11 / 20 + ε)) ^ low) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  classical
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set Plo : ℝ := Y ^ low with hPlodef
  set Phi : ℝ := Y ^ (low + step) with hPhidef
  set Pcell : Finset ℕ :=
    (Finset.range (⌊Phi⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ Plo < (n : ℝ) ∧ (n : ℝ) ≤ Phi) with hPcelldef
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hYgt : 1 < Y := by
    rw [hYdef]
    exact Real.one_lt_rpow (by linarith) (by norm_num; linarith [hε])
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hPlopos : 0 < Plo := Real.rpow_pos_of_pos hYpos _
  have hPhige : Plo ≤ Phi := by
    apply Real.rpow_le_rpow_of_exponent_le hYgt.le
    linarith
  have hPhi_2 : Phi ≤ 2 * Plo := by
    have hadd : Phi = Plo * Y ^ step := by
      rw [hPhidef, hPlodef, hYdef, Real.rpow_add (Real.rpow_pos_of_pos hx0 _)]
    have hstepY' : Y ^ step ≤ 3 / 2 := by simpa [← hYdef] using hstepY
    rw [hadd]
    nlinarith [hPlopos]
  have hconv := dirPoly_conv_eq_mul_sums_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
    Pcell ({1} : Finset ℕ) hPlopos
    (by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨-, hprime, -, -⟩
      exact hprime.pos)
    (by intro b hb; simp only [Finset.mem_singleton] at hb; subst hb; norm_num)
    (by
      intro a ha b hb
      simp only [Finset.mem_singleton] at hb
      subst hb
      rcases Finset.mem_filter.mp ha with ⟨-, hprime, hlo, hhi⟩
      simp only [mul_one]
      have ha0 : 0 < (a : ℝ) := by exact_mod_cast hprime.pos
      constructor
      · nlinarith
      · nlinarith)
  have hsum1 : (∑ b ∈ ({1} : Finset ℕ),
      (1 : DirichletCharacter ℂ q) (b : ZMod q) / (b : ℂ) ^ Thm4.half t) = 1 := by
    rw [Finset.sum_singleton]
    have h1 : ((1 : ℕ) : ZMod q) = 1 := by norm_num
    rw [h1]
    have hχ1 : (1 : DirichletCharacter ℂ q) 1 = 1 := map_one _
    rw [hχ1]
    have hone : ((1 : ℕ) : ℂ) ^ Thm4.half t = 1 := by norm_num
    rw [hone]
    norm_num
  have hH5 := hK A' hA' x hx q hq hqQ Plo Plo Phi hlowC1
    (by
      calc Plo = Y ^ low := rfl
        _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt.le hlow1
        _ = Y := Real.rpow_one Y
        _ = x ^ (11 / 20 + ε) := by rw [hYdef])
    le_rfl hPhige hPhi_2 t ht0 (by simpa [← hYdef] using htY)
  have hH5' : ‖∑ p ∈ Pcell,
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
      K A' * Plo ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [Pcell, Plo, Phi, hPcelldef, hPlodef, hPhidef] using hH5
  calc ‖Thm4.dirPoly
        (fun n : ℕ =>
          ∑ a ∈ Pcell, ∑ b ∈ ({1} : Finset ℕ),
            if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 Plo (1 : DirichletCharacter ℂ q) (Thm4.half t)‖
      = ‖(∑ a ∈ Pcell, (1 : DirichletCharacter ℂ q) (a : ZMod q) /
            (a : ℂ) ^ Thm4.half t) *
          (∑ b ∈ ({1} : Finset ℕ),
            (1 : DirichletCharacter ℂ q) (b : ZMod q) / (b : ℂ) ^ Thm4.half t)‖ := by
        rw [hconv]
    _ = ‖∑ a ∈ Pcell, (1 : DirichletCharacter ℂ q) (a : ZMod q) /
            (a : ℂ) ^ Thm4.half t‖ := by rw [hsum1, mul_one]
    _ ≤ K A' * Plo ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hH5'
    _ = K A' * (Y ^ low) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by rw [hPlodef]

theorem dirPoly_pairCell_le_h5_z4m8 {ε : ℝ} (hε : 0 < ε) {K : ℝ → ℝ}
    (hK : ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P₁ u₁ v₁ P₂ u₂ v₂ : ℝ,
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₁ → P₁ ≤ x ^ (11 / 20 + ε) →
        P₁ ≤ u₁ → u₁ ≤ v₁ → v₁ ≤ 2 * P₁ →
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₂ → P₂ ≤ x ^ (11 / 20 + ε) →
        P₂ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ 2 * P₂ →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
          (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖ ≤
          K A' * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    {A' : ℝ} (hA' : 0 < A') {x : ℝ} (hx : 3 ≤ x)
    {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {low1 step1 low2 step2 : ℝ} (hstep1 : 0 < step1) (hstep2 : 0 < step2)
    (hstepY1 : (x ^ (11 / 20 + ε)) ^ step1 ≤ 3 / 2)
    (hstepY2 : (x ^ (11 / 20 + ε)) ^ step2 ≤ 3 / 2)
    (hlowC1_1 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (x ^ (11 / 20 + ε)) ^ low1)
    (hlowC1_2 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (x ^ (11 / 20 + ε)) ^ low2)
    (hlow1 : low1 ≤ 1) (hlow2 : low2 ≤ 1)
    {t : ℝ} (ht0 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t|)
    (htY : |t| ≤ x ^ (11 / 20 + ε)) :
    ‖Thm4.dirPoly
        (fun n : ℕ =>
          ∑ a ∈ (Finset.range (⌊(x ^ (11 / 20 + ε)) ^ (low1 + step1)⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ (x ^ (11 / 20 + ε)) ^ low1 < (n : ℝ) ∧
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (low1 + step1)),
            ∑ b ∈ (Finset.range (⌊(x ^ (11 / 20 + ε)) ^ (low2 + step2)⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ (x ^ (11 / 20 + ε)) ^ low2 < (n : ℝ) ∧
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (low2 + step2)),
              if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 ((x ^ (11 / 20 + ε)) ^ (low1 + low2))
        (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
      K A' * ((x ^ (11 / 20 + ε)) ^ (low1 + low2)) ^ (1 / 2 : ℝ) *
        Real.log x ^ (-A') := by
  classical
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hYgt : 1 < Y := by
    rw [hYdef]
    exact Real.one_lt_rpow (by linarith) (by norm_num; linarith [hε])
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set F : ℝ := Y ^ (low1 + low2) with hFdef
  have hFpos : 0 < F := Real.rpow_pos_of_pos hYpos _
  have hFmul : F = Y ^ low1 * Y ^ low2 := by
    rw [hFdef, Real.rpow_add hYpos]
  set P1 : Finset ℕ :=
    (Finset.range (⌊Y ^ (low1 + step1)⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ Y ^ low1 < (n : ℝ) ∧ (n : ℝ) ≤ Y ^ (low1 + step1)) with hP1def
  set P2 : Finset ℕ :=
    (Finset.range (⌊Y ^ (low2 + step2)⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ Y ^ low2 < (n : ℝ) ∧ (n : ℝ) ≤ Y ^ (low2 + step2)) with hP2def
  have hP1pos : ∀ a ∈ P1, 0 < a := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨-, hprime, -, -⟩
    exact hprime.pos
  have hP2pos : ∀ b ∈ P2, 0 < b := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨-, hprime, -, -⟩
    exact hprime.pos
  have hstepY1' : Y ^ step1 ≤ 3 / 2 := by simpa [← hYdef] using hstepY1
  have hstepY2' : Y ^ step2 ≤ 3 / 2 := by simpa [← hYdef] using hstepY2
  have hP1hi : ∀ a ∈ P1, (a : ℝ) ≤ (3 / 2) * Y ^ low1 := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨-, -, -, hhi⟩
    have hp : Y ^ (low1 + step1) = Y ^ low1 * Y ^ step1 := Real.rpow_add hYpos _ _
    have hle : Y ^ (low1 + step1) ≤ Y ^ low1 * (3 / 2) := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left hstepY1' (Real.rpow_pos_of_pos hYpos _).le
    nlinarith [Real.rpow_pos_of_pos hYpos low1]
  have hP2hi : ∀ b ∈ P2, (b : ℝ) ≤ (3 / 2) * Y ^ low2 := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨-, -, -, hhi⟩
    have hp : Y ^ (low2 + step2) = Y ^ low2 * Y ^ step2 := Real.rpow_add hYpos _ _
    have hle : Y ^ (low2 + step2) ≤ Y ^ low2 * (3 / 2) := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left hstepY2' (Real.rpow_pos_of_pos hYpos _).le
    nlinarith [Real.rpow_pos_of_pos hYpos low2]
  have hconv := dirPoly_conv_eq_mul_sums_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
    P1 P2 hFpos hP1pos hP2pos
    (by
      intro a ha b hb
      have ha0 : 0 < (a : ℝ) := by exact_mod_cast hP1pos a ha
      have hb0 : 0 < (b : ℝ) := by exact_mod_cast hP2pos b hb
      have hlo1 : Y ^ low1 < (a : ℝ) := (Finset.mem_filter.mp ha).2.2.1
      have hlo2 : Y ^ low2 < (b : ℝ) := (Finset.mem_filter.mp hb).2.2.1
      have hhi1 := hP1hi a ha
      have hhi2 := hP2hi b hb
      have hY1pos : 0 < Y ^ low1 := Real.rpow_pos_of_pos hYpos _
      have hY2pos : 0 < Y ^ low2 := Real.rpow_pos_of_pos hYpos _
      have hlow : (1 / 2 : ℝ) * F < ((a * b : ℕ) : ℝ) := by
        have hmul1 : Y ^ low1 * Y ^ low2 < Y ^ low1 * (b : ℝ) :=
          mul_lt_mul_of_pos_left hlo2 hY1pos
        have hmul2 : Y ^ low1 * (b : ℝ) < (a : ℝ) * (b : ℝ) :=
          mul_lt_mul_of_pos_right hlo1 hb0
        have hmul : Y ^ low1 * Y ^ low2 < (a : ℝ) * (b : ℝ) := lt_trans hmul1 hmul2
        rw [hFmul, Nat.cast_mul]
        nlinarith [hmul, mul_pos hY1pos hY2pos]
      have hhigh : ((a * b : ℕ) : ℝ) < 3 * F := by
        have hle1 : (a : ℝ) * (b : ℝ) ≤ ((3 / 2) * Y ^ low1) * (b : ℝ) :=
          mul_le_mul_of_nonneg_right hhi1 hb0.le
        have hle2 : ((3 / 2) * Y ^ low1) * (b : ℝ) ≤
            ((3 / 2) * Y ^ low1) * ((3 / 2) * Y ^ low2) :=
          mul_le_mul_of_nonneg_left hhi2 (by positivity)
        have hmul : (a : ℝ) * (b : ℝ) ≤ (9 / 4) * (Y ^ low1 * Y ^ low2) := by
          have hbox : ((3 / 2) * Y ^ low1) * ((3 / 2) * Y ^ low2) =
              (9 / 4) * (Y ^ low1 * Y ^ low2) := by ring
          linarith
        rw [Nat.cast_mul, hFmul]
        nlinarith [hmul, mul_pos hY1pos hY2pos]
      exact ⟨hlow, hhigh⟩)
  have hH5 := hK A' hA' x hx q hq hqQ (Y ^ low1) (Y ^ low1) (Y ^ (low1 + step1))
    (Y ^ low2) (Y ^ low2) (Y ^ (low2 + step2))
    (by simpa [← hYdef] using hlowC1_1)
    (by
      rw [← hYdef]
      calc Y ^ low1 ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt.le hlow1
        _ = Y := Real.rpow_one Y)
    le_rfl
    (Real.rpow_le_rpow_of_exponent_le hYgt.le (by linarith))
    (by
      have h : Y ^ (low1 + step1) = Y ^ low1 * Y ^ step1 := Real.rpow_add hYpos _ _
      rw [h]
      nlinarith [Real.rpow_pos_of_pos hYpos low1, hstepY1'])
    (by simpa [← hYdef] using hlowC1_2)
    (by
      rw [← hYdef]
      calc Y ^ low2 ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt.le hlow2
        _ = Y := Real.rpow_one Y)
    le_rfl
    (Real.rpow_le_rpow_of_exponent_le hYgt.le (by linarith))
    (by
      have h : Y ^ (low2 + step2) = Y ^ low2 * Y ^ step2 := Real.rpow_add hYpos _ _
      rw [h]
      nlinarith [Real.rpow_pos_of_pos hYpos low2, hstepY2'])
    t ht0 (by simpa [← hYdef] using htY)
  have hH5' : ‖(∑ p ∈ P1, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t) *
      (∑ p ∈ P2, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t)‖ ≤
      K A' * (Y ^ low1 * Y ^ low2) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [P1, P2, hP1def, hP2def] using hH5
  calc ‖Thm4.dirPoly
        (fun n : ℕ => ∑ a ∈ P1, ∑ b ∈ P2, if a * b = n then (1 : ℂ) else 0)
        (1 / 2) 3 F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖
      = ‖(∑ a ∈ P1, (1 : DirichletCharacter ℂ q) (a : ZMod q) /
            (a : ℂ) ^ Thm4.half t) *
          (∑ b ∈ P2, (1 : DirichletCharacter ℂ q) (b : ZMod q) /
            (b : ℂ) ^ Thm4.half t)‖ := by rw [hconv]
    _ ≤ K A' * (Y ^ low1 * Y ^ low2) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hH5'
    _ = K A' * F ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by rw [← hFmul]

theorem h5_uniform_both_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∃ K : ℝ → ℝ, (∀ A' : ℝ, 0 < A' → 0 ≤ K A') ∧
      (∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
          P ≤ u → u ≤ v → v ≤ 2 * P →
        ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
          ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
              (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
            K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
      (∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ∀ P₁ u₁ v₁ P₂ u₂ v₂ : ℝ,
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₁ → P₁ ≤ x ^ (11 / 20 + ε) →
          P₁ ≤ u₁ → u₁ ≤ v₁ → v₁ ≤ 2 * P₁ →
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₂ → P₂ ≤ x ^ (11 / 20 + ε) →
          P₂ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ 2 * P₂ →
        ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
          ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
              (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
            (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
                (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
              (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖ ≤
            K A' * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by
  obtain ⟨Ks, hKs⟩ := h5_uniform_single_z4m8 hε hε8 H5
  obtain ⟨Kp, hKp⟩ := h5_uniform_product_z4m8 hε hε8 H5
  refine ⟨fun A' => max (max (Ks A') (Kp A')) 0, ?_, ?_, ?_⟩
  · intro A' hA'; exact le_max_right _ _
  · intro A' hA' x hx q hq hqQ P u v hPlo hPhi hPu hPv hP2 t ht0 htY
    have hX : 0 ≤ P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
      have hP0 : 0 ≤ P := by
        have hx0 : 0 < x := by linarith
        have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
        have hY1 : 1 ≤ x ^ (11 / 20 + ε) := by
          have h1 : 1 ≤ x := by linarith
          exact Real.one_le_rpow h1 (by norm_num; linarith)
        have hC1 : 0 < upperC1 ε := upperC1_pos_z4m8 hε hε8
        have hPmin1 : 1 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε :=
          Real.one_le_rpow hY1 hC1.le
        exact le_trans zero_le_one (le_trans hPmin1 hPlo)
      have hPp : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hP0 _
      have hLp : 0 ≤ Real.log x ^ (-A') := by
        have hx0 : 0 < x := by linarith
        exact Real.rpow_nonneg (Real.log_pos (by linarith : 1 < x)).le _
      exact mul_nonneg hPp hLp
    have hle := hKs A' hA' x hx q hq hqQ P u v hPlo hPhi hPu hPv hP2 t ht0 htY
    have hfac : 0 ≤ P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hX
    have hKle : Ks A' ≤ max (max (Ks A') (Kp A')) 0 :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    calc ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
        ≤ Ks A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hle
      _ = Ks A' * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by ring
      _ ≤ max (max (Ks A') (Kp A')) 0 * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right hKle hfac
      _ = max (max (Ks A') (Kp A')) 0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring
  · intro A' hA' x hx q hq hqQ P₁ u₁ v₁ P₂ u₂ v₂ hPlo1 hPhi1 hPu1 hPv1 hP2a
      hPlo2 hPhi2 hPu2 hPv2 hP2b t ht0 htY
    have hX : 0 ≤ (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
      have hx0 : 0 < x := by linarith
      have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
      have hY1 : 1 ≤ x ^ (11 / 20 + ε) :=
        Real.one_le_rpow (by linarith) (by norm_num; linarith)
      have hC1 : 0 < upperC1 ε := upperC1_pos_z4m8 hε hε8
      have hPmin : 1 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.one_le_rpow hY1 hC1.le
      have hP1p : 0 ≤ P₁ := le_trans zero_le_one (le_trans hPmin hPlo1)
      have hP2p : 0 ≤ P₂ := le_trans zero_le_one (le_trans hPmin hPlo2)
      have hPp : 0 ≤ (P₁ * P₂) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (mul_nonneg hP1p hP2p) _
      have hLp : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg (Real.log_pos (by linarith : 1 < x)).le _
      exact mul_nonneg hPp hLp
    have hle := hKp A' hA' x hx q hq hqQ P₁ u₁ v₁ P₂ u₂ v₂ hPlo1 hPhi1 hPu1 hPv1 hP2a
      hPlo2 hPhi2 hPu2 hPv2 hP2b t ht0 htY
    have hKle : Kp A' ≤ max (max (Ks A') (Kp A')) 0 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    calc ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
          (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖
        ≤ Kp A' * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := hle
      _ = Kp A' * ((P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by ring
      _ ≤ max (max (Ks A') (Kp A')) 0 * ((P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right hKle hX
      _ = max (max (Ks A') (Kp A')) 0 * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

theorem rpow_one_sub_mul_z4m8 {Y a b : ℝ} (hY : 0 < Y) :
    Y ^ (1 - a - b) * (Y ^ a * Y ^ b) = Y := by
  have h1 : Y ^ a * Y ^ b = Y ^ (a + b) := (Real.rpow_add hY a b).symm
  rw [h1, ← Real.rpow_add hY]
  have h2 : 1 - a - b + (a + b) = 1 := by ring
  rw [h2, Real.rpow_one]

theorem rho_pos_gt_one_z4m8 {Y : ℝ} {N : ℕ} (hY : 1 < Y) (hN : 0 < N) :
    0 < Y ^ ((1 : ℝ) / (N : ℝ)) ∧ 1 < Y ^ ((1 : ℝ) / (N : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hpos : 0 < Y ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hY0 _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hgt : 1 < Y ^ ((1 : ℝ) / (N : ℝ)) :=
    Real.one_lt_rpow hY (by positivity)
  exact ⟨hpos, hgt⟩

theorem rpow_one_sub3_mul_z4m8 {Y a b c : ℝ} (hY : 0 < Y) :
    Y ^ (1 - a - b - c) * ((Y ^ a * Y ^ b) * Y ^ c) = Y := by
  have h1 : (Y ^ a * Y ^ b) * Y ^ c = Y ^ (a + b + c) := by
    rw [Real.rpow_add hY, Real.rpow_add hY]
  rw [h1, ← Real.rpow_add hY]
  have h2 : 1 - a - b - c + (a + b + c) = 1 := by ring
  rw [h2, Real.rpow_one]

theorem L_prod_window_z4m8 {Y ρ PloM PloN PloL FL : ℝ} {p n : ℕ}
    (hY0 : 0 < Y) (hρpos : 0 < ρ) (hρcube : ρ ^ 3 < 2) (hρle : ρ ≤ 103 / 100)
    (hPloM : 0 < PloM) (hPloN : 0 < PloN) (hPloL : 0 < PloL)
    (hFL : FL * (PloM * PloN) = Y)
    (hp : PloL < (p : ℝ) ∧ (p : ℝ) ≤ ρ * PloL)
    (hn : Y / (ρ ^ 3 * ((PloM * PloN) * PloL)) < (n : ℝ) ∧
      (n : ℝ) ≤ 2 * Y / ((PloM * PloN) * PloL)) :
    (1 / 2 : ℝ) * FL < ((p * n : ℕ) : ℝ) ∧ ((p * n : ℕ) : ℝ) < 3 * FL := by
  have hApos : 0 < PloM * PloN := mul_pos hPloM hPloN
  have hFLpos : 0 < FL := by
    have : FL * (PloM * PloN) > 0 := by rw [hFL]; exact hY0
    nlinarith
  have hnpos : 0 < (n : ℝ) := by
    have hLpos : 0 < Y / (ρ ^ 3 * ((PloM * PloN) * PloL)) := by positivity
    linarith [hn.1]
  have hppos : 0 < (p : ℝ) := lt_trans hPloL hp.1
  have hden : 0 < ρ ^ 3 * ((PloM * PloN) * PloL) := by positivity
  have hLpos : 0 < Y / (ρ ^ 3 * ((PloM * PloN) * PloL)) := by positivity
  have hFLdiv : FL / ρ ^ 3 = Y / (ρ ^ 3 * (PloM * PloN)) := by
    have hYeq : Y = FL * (PloM * PloN) := hFL.symm
    rw [hYeq]
    field_simp [hPloM.ne', hPloN.ne', hρpos.ne']
    try ring
  have hhalf : (1 / 2 : ℝ) * FL < FL / ρ ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hρpos 3)]
    have hmul : (1 / 2 : ℝ) * FL * ρ ^ 3 < (1 / 2 : ℝ) * FL * 2 := by
      exact mul_lt_mul_of_pos_left hρcube (by positivity)
    nlinarith
  constructor
  · rw [Nat.cast_mul]
    have hchain1 : PloL * (Y / (ρ ^ 3 * ((PloM * PloN) * PloL))) <
        (p : ℝ) * (Y / (ρ ^ 3 * ((PloM * PloN) * PloL))) :=
      mul_lt_mul_of_pos_right hp.1 hLpos
    have hchain2 : (p : ℝ) * (Y / (ρ ^ 3 * ((PloM * PloN) * PloL))) <
        (p : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hn.1 hppos
    have hlow_eq : PloL * (Y / (ρ ^ 3 * ((PloM * PloN) * PloL))) =
        FL / ρ ^ 3 := by
      rw [hFLdiv]
      field_simp [hPloL.ne', hPloM.ne', hPloN.ne', hρpos.ne']
    rw [hlow_eq] at hchain1
    linarith
  · rw [Nat.cast_mul]
    have hle1 : (p : ℝ) * (n : ℝ) ≤ (ρ * PloL) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hp.2 hnpos.le
    have hle2 : (ρ * PloL) * (n : ℝ) ≤
        (ρ * PloL) * (2 * Y / ((PloM * PloN) * PloL)) :=
      mul_le_mul_of_nonneg_left hn.2 (by positivity)
    have hup_eq : (ρ * PloL) * (2 * Y / ((PloM * PloN) * PloL)) = 2 * ρ * FL := by
      have hYeq : Y = FL * (PloM * PloN) := hFL.symm
      rw [hYeq]
      field_simp [hPloL.ne', hPloM.ne', hPloN.ne', hρpos.ne']
      try ring
    nlinarith [hle1, hle2, hup_eq, hρle, hFLpos, hρpos]

theorem L_Q_window_z4m8 {Y ρ P123 FL : ℝ} {n : ℕ}
    (hY0 : 0 < Y) (hρpos : 0 < ρ) (hρcube : ρ ^ 3 < 2)
    (hP123 : 0 < P123) (hFL : FL * P123 = Y)
    (hn : Y / (ρ ^ 3 * P123) < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / P123) :
    (1 / 2 : ℝ) * FL < (n : ℝ) ∧ (n : ℝ) < 3 * FL := by
  have hFLpos : 0 < FL := by
    have : FL * P123 > 0 := by rw [hFL]; exact hY0
    nlinarith
  have hFLdiv : FL / ρ ^ 3 = Y / (ρ ^ 3 * P123) := by
    have hYeq : Y = FL * P123 := hFL.symm
    rw [hYeq]
    field_simp [hP123.ne', hρpos.ne']
    try ring
  have hhalf : (1 / 2 : ℝ) * FL < FL / ρ ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hρpos 3)]
    have hmul : (1 / 2 : ℝ) * FL * ρ ^ 3 < (1 / 2 : ℝ) * FL * 2 := by
      exact mul_lt_mul_of_pos_left hρcube (by positivity)
    nlinarith
  have hupper : (n : ℝ) ≤ 2 * FL := by
    have hYeq : Y = FL * P123 := hFL.symm
    calc (n : ℝ) ≤ 2 * (FL * P123) / P123 := by simpa [hYeq] using hn.2
      _ = 2 * FL := by field_simp [hP123.ne']
  have hlow : FL / ρ ^ 3 < (n : ℝ) := by
    rw [hFLdiv]
    exact hn.1
  constructor
  · linarith [hlow, hhalf]
  · linarith [hupper, hFLpos]

theorem active_box_data_exists_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 3 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {N : ℕ} (hN : 0 < N) {Y ρ : ℝ} (hYdef : Y = x ^ (11 / 20 + ε))
    (hYgt : 1 < Y) (hρdef : ρ = Y ^ ((1 : ℝ) / (N : ℝ)))
    (hρpos : 0 < ρ) (hρle : ρ ≤ 103 / 100)
    {K : ℝ → ℝ}
    (hKs : ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (hKp : ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P₁ u₁ v₁ P₂ u₂ v₂ : ℝ,
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₁ → P₁ ≤ x ^ (11 / 20 + ε) →
        P₁ ≤ u₁ → u₁ ≤ v₁ → v₁ ≤ 2 * P₁ →
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P₂ → P₂ ≤ x ^ (11 / 20 + ε) →
        P₂ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ 2 * P₂ →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖(∑ p ∈ (Finset.range (⌊v₁⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₁ < (n : ℝ) ∧ (n : ℝ) ≤ v₁),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t) *
          (∑ p ∈ (Finset.range (⌊v₂⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u₂ < (n : ℝ) ∧ (n : ℝ) ≤ v₂),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t)‖ ≤
          K A' * (P₁ * P₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    {j1 j2 j3 : ℕ}
    (hj1N : j1 < N) (hj2N : j2 < N) (hj3N : j3 < N)
    (hgood1 : upperC1 ε ≤ (j1 : ℝ) / (N : ℝ) ∧
      ((j1 : ℝ) + 1) / (N : ℝ) ≤ upperC4 ε)
    (hgood2 : upperC1 ε ≤ (j2 : ℝ) / (N : ℝ) ∧
      ((j2 : ℝ) + 1) / (N : ℝ) ≤ upperC4 ε)
    (hgood3 : upperC1 ε ≤ (j3 : ℝ) / (N : ℝ) ∧
      ((j3 : ℝ) + 1) / (N : ℝ) ≤ upperC4 ε)
    (h32 : j3 < j2) (h21 : j2 < j1)
    (hsafe : ∀ c1 c2 c3 : ℤ,
      (|c1| ≤ 7 ∧ |c2| ≤ 7 ∧ |c3| ≤ 7 ∧ (c1, c2, c3) ≠ (0, 0, 0)) →
      ∀ k : ℝ,
        (k = 0 ∨ k = 1 / 2 ∨ k = upperC1 ε ∨
          k = (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∨
          k = 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
          k = 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∨
          k = 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) →
        21 / (N : ℝ) <
          |(c1 : ℝ) * ((j1 : ℝ) / (N : ℝ)) + (c2 : ℝ) * ((j2 : ℝ) / (N : ℝ)) +
              (c3 : ℝ) * ((j3 : ℝ) / (N : ℝ)) - k|)
    (hcov : upperPrimeCovered ε ((j1 : ℝ) / (N : ℝ)) ((j2 : ℝ) / (N : ℝ))
      ((j3 : ℝ) / (N : ℝ))) :
    let C1 : Finset ℕ :=
      (Finset.range (⌊Y ^ (((j1 : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((j1 : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j1 : ℝ) + 1) / (N : ℝ)));
    let C2 : Finset ℕ :=
      (Finset.range (⌊Y ^ (((j2 : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((j2 : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j2 : ℝ) + 1) / (N : ℝ)));
    let C3 : Finset ℕ :=
      (Finset.range (⌊Y ^ (((j3 : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((j3 : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j3 : ℝ) + 1) / (N : ℝ)));
    let P123 : ℝ :=
      Y ^ ((j1 : ℝ) / (N : ℝ)) * Y ^ ((j2 : ℝ) / (N : ℝ)) *
        Y ^ ((j3 : ℝ) / (N : ℝ));
    let Qr : Finset ℕ :=
      (Finset.Icc 1 (⌊2 * Y / P123⌋₊)).filter
        (fun n : ℕ => Y / (ρ ^ 3 * P123) < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / P123 ∧
          ∀ p ∈ n.primeFactors, Y ^ ((j3 : ℝ) / (N : ℝ)) ≤ (p : ℝ));
    ∃ (β₁ β₂ : ℝ) (eL eM eN : ℕ → ℂ),
      upperPairRegion ε β₁ β₂ ∧
      Thm4.CoeffBound eL 1 ∧ Thm4.CoeffBound eM 1 ∧ Thm4.CoeffBound eN 1 ∧
      (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖Thm4.dirPoly eM (1 / 2) 3 (Y ^ β₁) (1 : DirichletCharacter ℂ q)
            (Thm4.half t)‖ ≤
          K A' * (Y ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
      (∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖Thm4.dirPoly eN (1 / 2) 3 (Y ^ β₂) (1 : DirichletCharacter ℂ q)
            (Thm4.half t)‖ ≤
          K A' * (Y ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
      (∀ t : ℝ,
        Thm4.dirPoly eL (1 / 2) 3 (Y ^ (1 - β₁ - β₂)) (1 : DirichletCharacter ℂ q)
            (Thm4.half t) *
          Thm4.dirPoly eM (1 / 2) 3 (Y ^ β₁) (1 : DirichletCharacter ℂ q)
            (Thm4.half t) *
          Thm4.dirPoly eN (1 / 2) 3 (Y ^ β₂) (1 : DirichletCharacter ℂ q)
            (Thm4.half t) =
        ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
          (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
            ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t) := by
  classical
  dsimp only
  set lo1 : ℝ := (j1 : ℝ) / (N : ℝ) with hlo1def
  set lo2 : ℝ := (j2 : ℝ) / (N : ℝ) with hlo2def
  set lo3 : ℝ := (j3 : ℝ) / (N : ℝ) with hlo3def
  set Plo1 : ℝ := Y ^ lo1 with hPlo1def
  set Plo2 : ℝ := Y ^ lo2 with hPlo2def
  set Plo3 : ℝ := Y ^ lo3 with hPlo3def
  set Phi1 : ℝ := Y ^ (((j1 : ℝ) + 1) / (N : ℝ)) with hPhi1def
  set Phi2 : ℝ := Y ^ (((j2 : ℝ) + 1) / (N : ℝ)) with hPhi2def
  set Phi3 : ℝ := Y ^ (((j3 : ℝ) + 1) / (N : ℝ)) with hPhi3def
  set P123 : ℝ := Plo1 * Plo2 * Plo3 with hP123def
  set C1 : Finset ℕ :=
    (Finset.range (⌊Phi1⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Plo1 < (p : ℝ) ∧ (p : ℝ) ≤ Phi1) with hC1def
  set C2 : Finset ℕ :=
    (Finset.range (⌊Phi2⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Plo2 < (p : ℝ) ∧ (p : ℝ) ≤ Phi2) with hC2def
  set C3 : Finset ℕ :=
    (Finset.range (⌊Phi3⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Plo3 < (p : ℝ) ∧ (p : ℝ) ≤ Phi3) with hC3def
  set Qr : Finset ℕ :=
    (Finset.Icc 1 (⌊2 * Y / P123⌋₊)).filter
      (fun n : ℕ => Y / (ρ ^ 3 * P123) < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / P123 ∧
        ∀ p ∈ n.primeFactors, Plo3 ≤ (p : ℝ)) with hQrdef
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith : 1 < x)
  have hρgt : 1 < ρ := by
    rw [hρdef]
    exact (rho_pos_gt_one_z4m8 hYgt hN).2
  have hρcube : ρ ^ 3 < 2 := by
    have hpow : ρ ^ (3 : ℕ) ≤ (103 / 100) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hρpos.le hρle 3
    norm_num at hpow ⊢
    linarith
  have hρsq : ρ ^ 2 < 3 := by
    have hpow : ρ ^ (2 : ℕ) ≤ (103 / 100) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hρpos.le hρle 2
    norm_num at hpow ⊢
    linarith
  have hstep : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hstepY : Y ^ ((1 : ℝ) / (N : ℝ)) ≤ 3 / 2 := by
    have h1 : ρ ≤ 3 / 2 := by linarith
    rw [hρdef] at h1
    exact h1
  have hPlopos1 : 0 < Plo1 := by
    rw [hPlo1def]; exact Real.rpow_pos_of_pos hY0 _
  have hPlopos2 : 0 < Plo2 := by
    rw [hPlo2def]; exact Real.rpow_pos_of_pos hY0 _
  have hPlopos3 : 0 < Plo3 := by
    rw [hPlo3def]; exact Real.rpow_pos_of_pos hY0 _
  have hP123pos : 0 < P123 := by
    rw [hP123def]; positivity
  have hPhi1_eq : Phi1 = Plo1 * ρ := by
    rw [hPhi1def, hPlo1def, hlo1def, hρdef]
    have heq : ((j1 : ℝ) + 1) / (N : ℝ) = (j1 : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by
      rw [add_div]
    rw [heq, Real.rpow_add hY0]
  have hPhi2_eq : Phi2 = Plo2 * ρ := by
    rw [hPhi2def, hPlo2def, hlo2def, hρdef]
    have heq : ((j2 : ℝ) + 1) / (N : ℝ) = (j2 : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by
      rw [add_div]
    rw [heq, Real.rpow_add hY0]
  have hPhi3_eq : Phi3 = Plo3 * ρ := by
    rw [hPhi3def, hPlo3def, hlo3def, hρdef]
    have heq : ((j3 : ℝ) + 1) / (N : ℝ) = (j3 : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by
      rw [add_div]
    rw [heq, Real.rpow_add hY0]
  have hC1mem : ∀ p ∈ C1, p.Prime ∧ Plo1 < (p : ℝ) ∧ (p : ℝ) ≤ Phi1 := by
    intro p hp
    rw [hC1def] at hp
    exact (Finset.mem_filter.mp hp).2
  have hC2mem : ∀ p ∈ C2, p.Prime ∧ Plo2 < (p : ℝ) ∧ (p : ℝ) ≤ Phi2 := by
    intro p hp
    rw [hC2def] at hp
    exact (Finset.mem_filter.mp hp).2
  have hC3mem : ∀ p ∈ C3, p.Prime ∧ Plo3 < (p : ℝ) ∧ (p : ℝ) ≤ Phi3 := by
    intro p hp
    rw [hC3def] at hp
    exact (Finset.mem_filter.mp hp).2
  have hC1pos : ∀ p ∈ C1, 0 < p := by
    intro p hp; exact (hC1mem p hp).1.pos
  have hC2pos : ∀ p ∈ C2, 0 < p := by
    intro p hp; exact (hC2mem p hp).1.pos
  have hC3pos : ∀ p ∈ C3, 0 < p := by
    intro p hp; exact (hC3mem p hp).1.pos
  have hQrmem : ∀ n ∈ Qr, Y / (ρ ^ 3 * P123) < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / P123 ∧
      ∀ p ∈ n.primeFactors, Plo3 ≤ (p : ℝ) := by
    intro n hn
    rw [hQrdef] at hn
    exact (Finset.mem_filter.mp hn).2
  have hQpos : ∀ n ∈ Qr, 0 < n := by
    intro n hn
    rw [hQrdef] at hn
    rcases Finset.mem_filter.mp hn with ⟨hI, -⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1, -⟩
    omega
  have hC1win : ∀ p ∈ C1, (1 / 2 : ℝ) * Plo1 < (p : ℝ) ∧ (p : ℝ) < 3 * Plo1 := by
    intro p hp
    have hm := hC1mem p hp
    have hhi : (p : ℝ) ≤ Plo1 * ρ := by rw [← hPhi1_eq]; exact hm.2.2
    constructor
    · linarith [hm.2.1, hPlopos1]
    · have h1 : Plo1 * ρ ≤ Plo1 * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos1.le
      have h2 : Plo1 * (3 / 2) < 3 * Plo1 := by linarith
      linarith
  have hC2win : ∀ p ∈ C2, (1 / 2 : ℝ) * Plo2 < (p : ℝ) ∧ (p : ℝ) < 3 * Plo2 := by
    intro p hp
    have hm := hC2mem p hp
    have hhi : (p : ℝ) ≤ Plo2 * ρ := by rw [← hPhi2_eq]; exact hm.2.2
    constructor
    · linarith [hm.2.1, hPlopos2]
    · have h1 : Plo2 * ρ ≤ Plo2 * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos2.le
      have h2 : Plo2 * (3 / 2) < 3 * Plo2 := by linarith
      linarith
  have hC3win : ∀ p ∈ C3, (1 / 2 : ℝ) * Plo3 < (p : ℝ) ∧ (p : ℝ) < 3 * Plo3 := by
    intro p hp
    have hm := hC3mem p hp
    have hhi : (p : ℝ) ≤ Plo3 * ρ := by rw [← hPhi3_eq]; exact hm.2.2
    constructor
    · linarith [hm.2.1, hPlopos3]
    · have h1 : Plo3 * ρ ≤ Plo3 * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos3.le
      have h2 : Plo3 * (3 / 2) < 3 * Plo3 := by linarith
      linarith
  have hCt1 : ∀ p ∈ C1, Plo1 < (p : ℝ) ∧ (p : ℝ) ≤ (3 / 2) * Plo1 := by
    intro p hp
    have hm := hC1mem p hp
    have hhi : (p : ℝ) ≤ Plo1 * ρ := by rw [← hPhi1_eq]; exact hm.2.2
    have hle : Plo1 * ρ ≤ Plo1 * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos1.le
    exact ⟨hm.2.1, by linarith⟩
  have hCt2 : ∀ p ∈ C2, Plo2 < (p : ℝ) ∧ (p : ℝ) ≤ (3 / 2) * Plo2 := by
    intro p hp
    have hm := hC2mem p hp
    have hhi : (p : ℝ) ≤ Plo2 * ρ := by rw [← hPhi2_eq]; exact hm.2.2
    have hle : Plo2 * ρ ≤ Plo2 * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos2.le
    exact ⟨hm.2.1, by linarith⟩
  have hCt3 : ∀ p ∈ C3, Plo3 < (p : ℝ) ∧ (p : ℝ) ≤ (3 / 2) * Plo3 := by
    intro p hp
    have hm := hC3mem p hp
    have hhi : (p : ℝ) ≤ Plo3 * ρ := by rw [← hPhi3_eq]; exact hm.2.2
    have hle : Plo3 * ρ ≤ Plo3 * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith : ρ ≤ 3 / 2) hPlopos3.le
    exact ⟨hm.2.1, by linarith⟩
  have hpair_win : ∀ (A B : Finset ℕ) (PA PB : ℝ),
      (0 < PA) → (0 < PB) →
      (∀ p ∈ A, PA < (p : ℝ) ∧ (p : ℝ) ≤ (3 / 2) * PA) →
      (∀ q ∈ B, PB < (q : ℝ) ∧ (q : ℝ) ≤ (3 / 2) * PB) →
      ∀ a ∈ A, ∀ b ∈ B,
        (1 / 2 : ℝ) * (PA * PB) < ((a * b : ℕ) : ℝ) ∧
          ((a * b : ℕ) : ℝ) < 3 * (PA * PB) := by
    intro A B PA PB hPA0 hPB0 hA hB a ha b hb
    have ha0 : 0 < (a : ℝ) := lt_trans hPA0 (hA a ha).1
    have hb0 : 0 < (b : ℝ) := lt_trans hPB0 (hB b hb).1
    have hAlo := (hA a ha).1
    have hAhi := (hA a ha).2
    have hBlo := (hB b hb).1
    have hBhi := (hB b hb).2
    have hpos : 0 < PA * PB := mul_pos hPA0 hPB0
    constructor
    · rw [Nat.cast_mul]
      have h1 : PA * PB < PA * (b : ℝ) := mul_lt_mul_of_pos_left hBlo hPA0
      have h2 : PA * (b : ℝ) < (a : ℝ) * (b : ℝ) := mul_lt_mul_of_pos_right hAlo hb0
      have h3 : PA * PB < (a : ℝ) * (b : ℝ) := lt_trans h1 h2
      linarith [h3, hpos]
    · rw [Nat.cast_mul]
      have h1 : (a : ℝ) * (b : ℝ) ≤ ((3 / 2) * PA) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right hAhi hb0.le
      have h2 : ((3 / 2) * PA) * (b : ℝ) ≤ ((3 / 2) * PA) * ((3 / 2) * PB) :=
        mul_le_mul_of_nonneg_left hBhi (by positivity)
      have h3 : (a : ℝ) * (b : ℝ) ≤ (9 / 4) * (PA * PB) := by
        have hbox : ((3 / 2) * PA) * ((3 / 2) * PB) = (9 / 4) * (PA * PB) := by ring
        linarith
      nlinarith [h3, hpos]
  -- symmetric pair windows in the Plo products
  have hwin12 : ∀ a ∈ C1, ∀ b ∈ C2,
      (1 / 2 : ℝ) * (Plo1 * Plo2) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * (Plo1 * Plo2) :=
    hpair_win C1 C2 Plo1 Plo2 hPlopos1 hPlopos2 hCt1 hCt2
  have hwin13 : ∀ a ∈ C1, ∀ b ∈ C3,
      (1 / 2 : ℝ) * (Plo1 * Plo3) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * (Plo1 * Plo3) :=
    hpair_win C1 C3 Plo1 Plo3 hPlopos1 hPlopos3 hCt1 hCt3
  have hwin23 : ∀ a ∈ C2, ∀ b ∈ C3,
      (1 / 2 : ℝ) * (Plo2 * Plo3) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * (Plo2 * Plo3) :=
    hpair_win C2 C3 Plo2 Plo3 hPlopos2 hPlopos3 hCt2 hCt3
  -- L windows
  have hFL12 : Y ^ (1 - lo1 - lo2) * (Plo1 * Plo2) = Y := by
    rw [hPlo1def, hPlo2def, hlo1def, hlo2def]
    exact rpow_one_sub_mul_z4m8 hY0
  have hFL13 : Y ^ (1 - lo1 - lo3) * (Plo1 * Plo3) = Y := by
    rw [hPlo1def, hPlo3def, hlo1def, hlo3def]
    exact rpow_one_sub_mul_z4m8 hY0
  have hFL23 : Y ^ (1 - lo2 - lo3) * (Plo2 * Plo3) = Y := by
    rw [hPlo2def, hPlo3def, hlo2def, hlo3def]
    exact rpow_one_sub_mul_z4m8 hY0
  have hFL123 : Y ^ (1 - lo1 - lo2 - lo3) * P123 = Y := by
    rw [hP123def, hPlo1def, hPlo2def, hPlo3def, hlo1def, hlo2def, hlo3def]
    exact rpow_one_sub3_mul_z4m8 hY0
  have hLwin3 : ∀ p ∈ C3, ∀ n ∈ Qr,
      (1 / 2 : ℝ) * Y ^ (1 - lo1 - lo2) < ((p * n : ℕ) : ℝ) ∧
        ((p * n : ℕ) : ℝ) < 3 * Y ^ (1 - lo1 - lo2) := by
    intro p hp n hn
    have hm := hC3mem p hp
    have hq := hQrmem n hn
    have hP123eq : (Plo1 * Plo2) * Plo3 = P123 := by rw [hP123def]; try ring
    have hn' : Y / (ρ ^ 3 * ((Plo1 * Plo2) * Plo3)) < (n : ℝ) ∧
        (n : ℝ) ≤ 2 * Y / ((Plo1 * Plo2) * Plo3) := by
      rw [hP123eq]; exact ⟨hq.1, hq.2.1⟩
    have hpc : Plo3 < (p : ℝ) ∧ (p : ℝ) ≤ ρ * Plo3 := by
      refine ⟨hm.2.1, ?_⟩
      rw [mul_comm ρ Plo3, ← hPhi3_eq]
      exact hm.2.2
    exact L_prod_window_z4m8 hY0 hρpos hρcube hρle hPlopos1 hPlopos2 hPlopos3
      hFL12 hpc hn'
  have hLwin2 : ∀ p ∈ C2, ∀ n ∈ Qr,
      (1 / 2 : ℝ) * Y ^ (1 - lo1 - lo3) < ((p * n : ℕ) : ℝ) ∧
        ((p * n : ℕ) : ℝ) < 3 * Y ^ (1 - lo1 - lo3) := by
    intro p hp n hn
    have hm := hC2mem p hp
    have hq := hQrmem n hn
    have hP123eq : (Plo1 * Plo3) * Plo2 = P123 := by rw [hP123def]; try ring
    have hn' : Y / (ρ ^ 3 * ((Plo1 * Plo3) * Plo2)) < (n : ℝ) ∧
        (n : ℝ) ≤ 2 * Y / ((Plo1 * Plo3) * Plo2) := by
      rw [hP123eq]; exact ⟨hq.1, hq.2.1⟩
    have hpc : Plo2 < (p : ℝ) ∧ (p : ℝ) ≤ ρ * Plo2 := by
      refine ⟨hm.2.1, ?_⟩
      rw [mul_comm ρ Plo2, ← hPhi2_eq]
      exact hm.2.2
    exact L_prod_window_z4m8 hY0 hρpos hρcube hρle hPlopos1 hPlopos3 hPlopos2
      hFL13 hpc hn'
  have hLwin1 : ∀ p ∈ C1, ∀ n ∈ Qr,
      (1 / 2 : ℝ) * Y ^ (1 - lo2 - lo3) < ((p * n : ℕ) : ℝ) ∧
        ((p * n : ℕ) : ℝ) < 3 * Y ^ (1 - lo2 - lo3) := by
    intro p hp n hn
    have hm := hC1mem p hp
    have hq := hQrmem n hn
    have hP123eq : (Plo2 * Plo3) * Plo1 = P123 := by rw [hP123def]; try ring
    have hn' : Y / (ρ ^ 3 * ((Plo2 * Plo3) * Plo1)) < (n : ℝ) ∧
        (n : ℝ) ≤ 2 * Y / ((Plo2 * Plo3) * Plo1) := by
      rw [hP123eq]; exact ⟨hq.1, hq.2.1⟩
    have hpc : Plo1 < (p : ℝ) ∧ (p : ℝ) ≤ ρ * Plo1 := by
      refine ⟨hm.2.1, ?_⟩
      rw [mul_comm ρ Plo1, ← hPhi1_eq]
      exact hm.2.2
    exact L_prod_window_z4m8 hY0 hρpos hρcube hρle hPlopos2 hPlopos3 hPlopos1
      hFL23 hpc hn'
  have hLwinQ : ∀ n ∈ Qr,
      (1 / 2 : ℝ) * Y ^ (1 - lo1 - lo2 - lo3) < (n : ℝ) ∧
        (n : ℝ) < 3 * Y ^ (1 - lo1 - lo2 - lo3) := by
    intro n hn
    have hq := hQrmem n hn
    exact L_Q_window_z4m8 hY0 hρpos hρcube hP123pos hFL123 ⟨hq.1, hq.2.1⟩
  -- coefficient functions
  let conv : Finset ℕ → Finset ℕ → ℕ → ℂ := fun A B n =>
    ∑ a ∈ A, ∑ b ∈ B, if a * b = n then (1 : ℂ) else 0
  have hsingpos : ∀ b ∈ ({1} : Finset ℕ), 0 < b := by
    intro b hb; simp only [Finset.mem_singleton] at hb; subst hb; norm_num
  have hCB1 : ∀ A B : Finset ℕ, (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) →
      Thm4.CoeffBound (conv A B) 1 := by
    intro A B hA hB
    exact coeffBound_conv_sum_z4m8 A B hA hB
  -- H5 bounds for cells and pairs
  have hlowC1_1 : Y ^ upperC1 ε ≤ Y ^ lo1 :=
    Real.rpow_le_rpow_of_exponent_le hYgt.le hgood1.1
  have hlowC1_2 : Y ^ upperC1 ε ≤ Y ^ lo2 :=
    Real.rpow_le_rpow_of_exponent_le hYgt.le hgood2.1
  have hlowC1_3 : Y ^ upperC1 ε ≤ Y ^ lo3 :=
    Real.rpow_le_rpow_of_exponent_le hYgt.le hgood3.1
  have hc4le : upperC4 ε ≤ 1 := by
    have h := upperC4_le_half_z4m8 hε hε8
    linarith
  have hlo1le1 : lo1 ≤ 1 := by
    rw [hlo1def]
    have h1 : (j1 : ℝ) / (N : ℝ) ≤ ((j1 : ℝ) + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      linarith
    linarith [hgood1.2, hc4le]
  have hlo2le1 : lo2 ≤ 1 := by
    rw [hlo2def]
    have h1 : (j2 : ℝ) / (N : ℝ) ≤ ((j2 : ℝ) + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      linarith
    linarith [hgood2.2, hc4le]
  have hlo3le1 : lo3 ≤ 1 := by
    rw [hlo3def]
    have h1 : (j3 : ℝ) / (N : ℝ) ≤ ((j3 : ℝ) + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      linarith
    linarith [hgood3.2, hc4le]
  have hexp1 : lo1 + (1 : ℝ) / (N : ℝ) = ((j1 : ℝ) + 1) / (N : ℝ) := by
    rw [hlo1def, add_div]
  have hexp2 : lo2 + (1 : ℝ) / (N : ℝ) = ((j2 : ℝ) + 1) / (N : ℝ) := by
    rw [hlo2def, add_div]
  have hexp3 : lo3 + (1 : ℝ) / (N : ℝ) = ((j3 : ℝ) + 1) / (N : ℝ) := by
    rw [hlo3def, add_div]
  have hH5C1 : ∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
      ‖Thm4.dirPoly (conv C1 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo1)
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (Y ^ lo1) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A' hA' t ht0 htY
    have h := dirPoly_primeCell_le_h5_z4m8 hε hKs hA' hx hq hqQ (low := lo1)
      (step := (1 : ℝ) / (N : ℝ)) hstep
      (by simpa [← hYdef] using hstepY)
      (by simpa [← hYdef] using hlowC1_1) hlo1le1 ht0 htY
    rw [← hYdef] at h
    rw [hexp1] at h
    simpa [conv, hC1def, hPhi1def, hPlo1def] using h
  have hH5C2 : ∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
      ‖Thm4.dirPoly (conv C2 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo2)
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (Y ^ lo2) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A' hA' t ht0 htY
    have h := dirPoly_primeCell_le_h5_z4m8 hε hKs hA' hx hq hqQ (low := lo2)
      (step := (1 : ℝ) / (N : ℝ)) hstep
      (by simpa [← hYdef] using hstepY)
      (by simpa [← hYdef] using hlowC1_2) hlo2le1 ht0 htY
    rw [← hYdef] at h
    rw [hexp2] at h
    simpa [conv, hC2def, hPhi2def, hPlo2def] using h
  have hH5C3 : ∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
      ‖Thm4.dirPoly (conv C3 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo3)
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (Y ^ lo3) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A' hA' t ht0 htY
    have h := dirPoly_primeCell_le_h5_z4m8 hε hKs hA' hx hq hqQ (low := lo3)
      (step := (1 : ℝ) / (N : ℝ)) hstep
      (by simpa [← hYdef] using hstepY)
      (by simpa [← hYdef] using hlowC1_3) hlo3le1 ht0 htY
    rw [← hYdef] at h
    rw [hexp3] at h
    simpa [conv, hC3def, hPhi3def, hPlo3def] using h
  have hH5pair : ∀ (A B : Finset ℕ) (jA jB : ℕ) (lA lB : ℝ),
      lA = (jA : ℝ) / (N : ℝ) → lB = (jB : ℝ) / (N : ℝ) →
      A = (Finset.range (⌊Y ^ (((jA : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((jA : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((jA : ℝ) + 1) / (N : ℝ))) →
      B = (Finset.range (⌊Y ^ (((jB : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((jB : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((jB : ℝ) + 1) / (N : ℝ))) →
      upperC1 ε ≤ lA ∧ ((jA : ℝ) + 1) / (N : ℝ) ≤ upperC4 ε →
      upperC1 ε ≤ lB ∧ ((jB : ℝ) + 1) / (N : ℝ) ≤ upperC4 ε →
      ∀ A' : ℝ, 0 < A' → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
      ‖Thm4.dirPoly (conv A B) (1 / 2) 3 (Y ^ (lA + lB))
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (Y ^ (lA + lB)) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro A B jA jB lA lB hlA hlB hAeq hBeq hgA hgB A' hA' t ht0 htY
    have h := dirPoly_pairCell_le_h5_z4m8 hε hKp hA' hx hq hqQ
      (low1 := lA) (step1 := (1 : ℝ) / (N : ℝ))
      (low2 := lB) (step2 := (1 : ℝ) / (N : ℝ)) hstep hstep
      (by simpa [← hYdef] using hstepY) (by simpa [← hYdef] using hstepY)
      (by
        have := Real.rpow_le_rpow_of_exponent_le hYgt.le hgA.1
        simpa [← hYdef] using this)
      (by
        have := Real.rpow_le_rpow_of_exponent_le hYgt.le hgB.1
        simpa [← hYdef] using this)
      (by
        have h1 : lA ≤ ((jA : ℝ) + 1) / (N : ℝ) := by
          rw [hlA]; apply div_le_div_of_nonneg_right _ hNpos.le; linarith
        have := upperC4_le_half_z4m8 hε hε8
        linarith [hgA.2])
      (by
        have h1 : lB ≤ ((jB : ℝ) + 1) / (N : ℝ) := by
          rw [hlB]; apply div_le_div_of_nonneg_right _ hNpos.le; linarith
        have := upperC4_le_half_z4m8 hε hε8
        linarith [hgB.2])
      ht0 htY
    rw [← hYdef] at h
    have he1 : lA + (1 : ℝ) / (N : ℝ) = ((jA : ℝ) + 1) / (N : ℝ) := by
      rw [hlA, add_div]
    have he2 : lB + (1 : ℝ) / (N : ℝ) = ((jB : ℝ) + 1) / (N : ℝ) := by
      rw [hlB, add_div]
    rw [he1, he2] at h
    rw [hlA, hlB] at h
    rw [← hAeq, ← hBeq] at h
    rw [← hlA, ← hlB] at h
    simpa [conv] using h
  have hH5pair12 := hH5pair C1 C2 j1 j2 lo1 lo2 rfl rfl hC1def hC2def hgood1 hgood2
  have hH5pair13 := hH5pair C1 C3 j1 j3 lo1 lo3 rfl rfl hC1def hC3def hgood1 hgood3
  have hH5pair23 := hH5pair C2 C3 j2 j3 lo2 lo3 rfl rfl hC2def hC3def hgood2 hgood3
  have hP12 : Y ^ (lo1 + lo2) = Plo1 * Plo2 := by
    rw [Real.rpow_add hY0, hPlo1def, hPlo2def]
  have hP13 : Y ^ (lo1 + lo3) = Plo1 * Plo3 := by
    rw [Real.rpow_add hY0, hPlo1def, hPlo3def]
  have hP23 : Y ^ (lo2 + lo3) = Plo2 * Plo3 := by
    rw [Real.rpow_add hY0, hPlo2def, hPlo3def]
  have hwin1' : ∀ p ∈ C1, (1 / 2 : ℝ) * Y ^ lo1 < (p : ℝ) ∧ (p : ℝ) < 3 * Y ^ lo1 := by
    simpa [hPlo1def] using hC1win
  have hwin2' : ∀ p ∈ C2, (1 / 2 : ℝ) * Y ^ lo2 < (p : ℝ) ∧ (p : ℝ) < 3 * Y ^ lo2 := by
    simpa [hPlo2def] using hC2win
  have hwin3' : ∀ p ∈ C3, (1 / 2 : ℝ) * Y ^ lo3 < (p : ℝ) ∧ (p : ℝ) < 3 * Y ^ lo3 := by
    simpa [hPlo3def] using hC3win
  have hwin12' : ∀ a ∈ C1, ∀ b ∈ C2,
      (1 / 2 : ℝ) * Y ^ (lo1 + lo2) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * Y ^ (lo1 + lo2) := by
    simpa [hP12] using hwin12
  have hwin13' : ∀ a ∈ C1, ∀ b ∈ C3,
      (1 / 2 : ℝ) * Y ^ (lo1 + lo3) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * Y ^ (lo1 + lo3) := by
    simpa [hP13] using hwin13
  have hwin23' : ∀ a ∈ C2, ∀ b ∈ C3,
      (1 / 2 : ℝ) * Y ^ (lo2 + lo3) < ((a * b : ℕ) : ℝ) ∧
        ((a * b : ℕ) : ℝ) < 3 * Y ^ (lo2 + lo3) := by
    simpa [hP23] using hwin23
  have hposL12 : 0 < Y ^ (1 - lo1 - lo2) := Real.rpow_pos_of_pos hY0 _
  have hposL13 : 0 < Y ^ (1 - lo1 - lo3) := Real.rpow_pos_of_pos hY0 _
  have hposL23 : 0 < Y ^ (1 - lo2 - lo3) := Real.rpow_pos_of_pos hY0 _
  have hposL123 : 0 < Y ^ (1 - lo1 - lo2 - lo3) := Real.rpow_pos_of_pos hY0 _
  have hprod0 : ∀ t : ℝ,
      Thm4.dirPoly (conv C3 Qr) (1 / 2) 3 (Y ^ (1 - lo1 - lo2))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C1 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo1)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C2 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo2)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g01_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (FL := Y ^ (1 - lo1 - lo2))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL12
      hC1pos hC2pos hC3pos hQpos hwin1' hwin2' hLwin3
    rw [← h]
    ring
  have hprod1 : ∀ t : ℝ,
      Thm4.dirPoly (conv C2 Qr) (1 / 2) 3 (Y ^ (1 - lo1 - lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C1 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo1)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C3 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo3)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g23_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (F3 := Y ^ lo3)
      (F12 := Y ^ (lo1 + lo2)) (F13 := Y ^ (lo1 + lo3)) (F23 := Y ^ (lo2 + lo3))
      (FL := Y ^ (1 - lo1 - lo3))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL13
      hC1pos hC2pos hC3pos hQpos
      hwin1' hwin2' hwin3' hwin12' hwin13' hwin23' hLwin2
    rw [← h]
    ring
  have hprod2 : ∀ t : ℝ,
      Thm4.dirPoly (conv C1 Qr) (1 / 2) 3 (Y ^ (1 - lo2 - lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C2 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo2)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C3 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo3)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g45_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (F3 := Y ^ lo3)
      (F12 := Y ^ (lo1 + lo2)) (F13 := Y ^ (lo1 + lo3)) (F23 := Y ^ (lo2 + lo3))
      (FL := Y ^ (1 - lo2 - lo3))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL23
      hC1pos hC2pos hC3pos hQpos
      hwin1' hwin2' hwin3' hwin12' hwin13' hwin23' hLwin1
    rw [← h]
    ring
  have hprod3 : ∀ t : ℝ,
      Thm4.dirPoly (conv Qr ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ (1 - lo1 - lo2 - lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C1 C2) (1 / 2) 3 (Y ^ (lo1 + lo2))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C3 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo3)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g67_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (F3 := Y ^ lo3)
      (F12 := Y ^ (lo1 + lo2)) (F13 := Y ^ (lo1 + lo3)) (F23 := Y ^ (lo2 + lo3))
      (FL := Y ^ (1 - lo1 - lo2 - lo3))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL123
      hC1pos hC2pos hC3pos hQpos
      hwin1' hwin2' hwin3' hwin12' hwin13' hwin23' hLwinQ
    rw [← h]
    ring
  have hprod4 : ∀ t : ℝ,
      Thm4.dirPoly (conv Qr ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ (1 - lo1 - lo2 - lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C1 C3) (1 / 2) 3 (Y ^ (lo1 + lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C2 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo2)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g89_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (F3 := Y ^ lo3)
      (F12 := Y ^ (lo1 + lo2)) (F13 := Y ^ (lo1 + lo3)) (F23 := Y ^ (lo2 + lo3))
      (FL := Y ^ (1 - lo1 - lo2 - lo3))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL123
      hC1pos hC2pos hC3pos hQpos
      hwin1' hwin2' hwin3' hwin12' hwin13' hwin23' hLwinQ
    rw [← h]
    ring
  have hprod5 : ∀ t : ℝ,
      Thm4.dirPoly (conv Qr ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ (1 - lo1 - lo2 - lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C2 C3) (1 / 2) 3 (Y ^ (lo2 + lo3))
          (1 : DirichletCharacter ℂ q) (Thm4.half t) *
        Thm4.dirPoly (conv C1 ({1} : Finset ℕ)) (1 / 2) 3 (Y ^ lo1)
          (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ p1 ∈ C1, ∑ p2 ∈ C2, ∑ p3 ∈ C3, ∑ n4 ∈ Qr,
        (1 : DirichletCharacter ℂ q) ((((p1 * p2 * p3 * n4 : ℕ))) : ZMod q) /
          ((((p1 * p2 * p3 * n4 : ℕ))) : ℂ) ^ Thm4.half t := by
    intro t
    have h := product_g1011_z4m8 (1 : DirichletCharacter ℂ q) (Thm4.half t)
      C1 C2 C3 Qr (F1 := Y ^ lo1) (F2 := Y ^ lo2) (F3 := Y ^ lo3)
      (F12 := Y ^ (lo1 + lo2)) (F13 := Y ^ (lo1 + lo3)) (F23 := Y ^ (lo2 + lo3))
      (FL := Y ^ (1 - lo1 - lo2 - lo3))
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)
      (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _) hposL123
      hC1pos hC2pos hC3pos hQpos
      hwin1' hwin2' hwin3' hwin12' hwin13' hwin23' hLwinQ
    rw [← h]
    ring
  rcases hcov with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR
  · refine ⟨lo1, lo2, conv C3 Qr, conv C1 ({1} : Finset ℕ),
      conv C2 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C1, hH5C2, hprod0⟩
    · exact hCB1 C3 Qr hC3pos hQpos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
  · refine ⟨lo2, lo1, conv C3 Qr, conv C2 ({1} : Finset ℕ),
      conv C1 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C2, hH5C1, ?_⟩
    · exact hCB1 C3 Qr hC3pos hQpos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · intro t
      have h := hprod0 t
      rw [show (1 : ℝ) - lo2 - lo1 = 1 - lo1 - lo2 by ring]
      rw [← h]
      ring
  · refine ⟨lo1, lo3, conv C2 Qr, conv C1 ({1} : Finset ℕ),
      conv C3 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C1, hH5C3, hprod1⟩
    · exact hCB1 C2 Qr hC2pos hQpos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
  · refine ⟨lo3, lo1, conv C2 Qr, conv C3 ({1} : Finset ℕ),
      conv C1 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C3, hH5C1, ?_⟩
    · exact hCB1 C2 Qr hC2pos hQpos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · intro t
      have h := hprod1 t
      rw [show (1 : ℝ) - lo3 - lo1 = 1 - lo1 - lo3 by ring]
      rw [← h]
      ring
  · refine ⟨lo2, lo3, conv C1 Qr, conv C2 ({1} : Finset ℕ),
      conv C3 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C2, hH5C3, hprod2⟩
    · exact hCB1 C1 Qr hC1pos hQpos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
  · refine ⟨lo3, lo2, conv C1 Qr, conv C3 ({1} : Finset ℕ),
      conv C2 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5C3, hH5C2, ?_⟩
    · exact hCB1 C1 Qr hC1pos hQpos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
    · intro t
      have h := hprod2 t
      rw [show (1 : ℝ) - lo3 - lo2 = 1 - lo2 - lo3 by ring]
      rw [← h]
      ring
  · refine ⟨lo1 + lo2, lo3, conv Qr ({1} : Finset ℕ), conv C1 C2,
      conv C3 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5pair12, hH5C3, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C1 C2 hC1pos hC2pos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
    · intro t
      rw [show (1 : ℝ) - (lo1 + lo2) - lo3 = 1 - lo1 - lo2 - lo3 by ring]
      exact hprod3 t
  · refine ⟨lo3, lo1 + lo2, conv Qr ({1} : Finset ℕ), conv C3 ({1} : Finset ℕ),
      conv C1 C2, hR, ?_, ?_, ?_, hH5C3, hH5pair12, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C3 ({1} : Finset ℕ) hC3pos hsingpos
    · exact hCB1 C1 C2 hC1pos hC2pos
    · intro t
      have h := hprod3 t
      rw [show (1 : ℝ) - lo3 - (lo1 + lo2) = 1 - lo1 - lo2 - lo3 by ring]
      rw [← h]
      ring
  · refine ⟨lo1 + lo3, lo2, conv Qr ({1} : Finset ℕ), conv C1 C3,
      conv C2 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5pair13, hH5C2, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C1 C3 hC1pos hC3pos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
    · intro t
      rw [show (1 : ℝ) - (lo1 + lo3) - lo2 = 1 - lo1 - lo2 - lo3 by ring]
      exact hprod4 t
  · refine ⟨lo2, lo1 + lo3, conv Qr ({1} : Finset ℕ), conv C2 ({1} : Finset ℕ),
      conv C1 C3, hR, ?_, ?_, ?_, hH5C2, hH5pair13, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C2 ({1} : Finset ℕ) hC2pos hsingpos
    · exact hCB1 C1 C3 hC1pos hC3pos
    · intro t
      have h := hprod4 t
      rw [show (1 : ℝ) - lo2 - (lo1 + lo3) = 1 - lo1 - lo2 - lo3 by ring]
      rw [← h]
      ring
  · refine ⟨lo2 + lo3, lo1, conv Qr ({1} : Finset ℕ), conv C2 C3,
      conv C1 ({1} : Finset ℕ), hR, ?_, ?_, ?_, hH5pair23, hH5C1, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C2 C3 hC2pos hC3pos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · intro t
      rw [show (1 : ℝ) - (lo2 + lo3) - lo1 = 1 - lo1 - lo2 - lo3 by ring]
      exact hprod5 t
  · refine ⟨lo1, lo2 + lo3, conv Qr ({1} : Finset ℕ), conv C1 ({1} : Finset ℕ),
      conv C2 C3, hR, ?_, ?_, ?_, hH5C1, hH5pair23, ?_⟩
    · exact hCB1 Qr ({1} : Finset ℕ) hQpos hsingpos
    · exact hCB1 C1 ({1} : Finset ℕ) hC1pos hsingpos
    · exact hCB1 C2 C3 hC2pos hC3pos
    · intro t
      have h := hprod5 t
      rw [show (1 : ℝ) - lo1 - (lo2 + lo3) = 1 - lo1 - lo2 - lo3 by ring]
      rw [← h]
      ring

theorem pow_card_le_prod_real2_z4m8 {c : ℝ} (hc : 0 ≤ c) {s : Finset ℕ}
    (h : ∀ p ∈ s, c ≤ (p : ℝ)) : c ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
  have hprod : (∏ _p ∈ s, c) ≤ ∏ p ∈ s, (p : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p hp; exact hc
    · intro p hp; exact h p hp
  simpa [Finset.prod_const] using hprod

theorem upperC1_ge_1249_z4m8 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (1249 : ℝ) / 10000 ≤ upperC1 ε := by
  unfold upperC1
  norm_num at hε8 ⊢
  try linarith

theorem primeFactors_filter_card_le_three_z4m8 {ε Y : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hY243 : (3 : ℝ) ^ (5 : ℕ) ≤ Y) {m : ℕ}
    (hm : (m : ℝ) ≤ 3 * Y) :
    (m.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ))).card ≤ 9 := by
  classical
  set S := m.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ)) with hS
  have hYpos : (0 : ℝ) < Y := by
    have : (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ) := by norm_num
    linarith
  have hYone : (1 : ℝ) ≤ Y := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ (5 : ℕ) := by norm_num
    linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm0
  · subst h0
    have hS0 : S = ∅ := by
      rw [hS, Nat.primeFactors_zero]
      simp
    rw [hS0]
    simp
  · by_contra hbig
    push_neg at hbig
    have hdvd : (∏ p ∈ S, p) ∣ m := by
      refine (Finset.prod_dvd_prod_of_subset S m.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd m)
      intro p hp
      exact (Finset.mem_filter.mp hp).1
    have hle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm0 hdvd
    have hcast : (∏ p ∈ S, (p : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; simp
    have hge : (Y ^ upperC1 ε) ^ S.card ≤ (∏ p ∈ S, (p : ℝ)) :=
      pow_card_le_prod_real2_z4m8 (Real.rpow_pos_of_pos hYpos _).le
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hc1 : (1249 : ℝ) / 10000 ≤ upperC1 ε := upperC1_ge_1249_z4m8 hε hε8
    have h10c1 : (1249 : ℝ) / 1000 ≤ 10 * upperC1 ε := by linarith
    have hc1pos : 0 < upperC1 ε := by linarith
    have hpow10 : (Y ^ upperC1 ε) ^ 10 ≤ (Y ^ upperC1 ε) ^ S.card :=
      pow_le_pow_right₀ (Real.one_le_rpow hYone hc1pos.le) hbig
    have h2 : ((Y ^ upperC1 ε) ^ S.card : ℝ) ≤ 3 * Y := by
      rw [hcast] at hge
      linarith only [hge, hle, hm]
    have hYpow10 : Y ^ (10 * upperC1 ε) = (Y ^ upperC1 ε) ^ 10 := by
      rw [← Real.rpow_natCast (Y ^ upperC1 ε) 10, ← Real.rpow_mul hYpos.le]
      ring_nf
    have hmono : Y ^ ((1249 : ℝ) / 1000) ≤ Y ^ (10 * upperC1 ε) :=
      Real.rpow_le_rpow_of_exponent_le hYone h10c1
    have hsplit : Y ^ ((1249 : ℝ) / 1000) = Y * Y ^ ((249 : ℝ) / 1000) := by
      have hsum : (1249 : ℝ) / 1000 = 1 + (249 : ℝ) / 1000 := by norm_num
      rw [hsum, Real.rpow_add hYpos, Real.rpow_one]
    have hpow243 : ((3 : ℝ) ^ (5 : ℕ)) ^ ((249 : ℝ) / 1000) ≤
        Y ^ ((249 : ℝ) / 1000) :=
      Real.rpow_le_rpow (by positivity) hY243 (by norm_num)
    have hpow243eq : ((3 : ℝ) ^ (5 : ℕ)) ^ ((249 : ℝ) / 1000) =
        (3 : ℝ) ^ ((1245 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast (3 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h3gt : (3 : ℝ) < (3 : ℝ) ^ ((1245 : ℝ) / 1000) := by
      have h3 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3)
        (by norm_num : (1 : ℝ) < (1245 : ℝ) / 1000)
      simpa using h3
    have h3pow : (3 : ℝ) < Y ^ ((249 : ℝ) / 1000) := by
      rw [← hpow243eq] at h3gt
      exact lt_of_lt_of_le h3gt hpow243
    have hbigger : Y * 3 < Y * Y ^ ((249 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_left h3pow hYpos
    have h3Y : 3 * Y < Y ^ ((1249 : ℝ) / 1000) := by
      rw [hsplit]; linarith
    linarith only [hpow10, h2, hYpow10, hmono, h3Y]

theorem cellIdx_props_z4m8 {Y : ℝ} {N : ℕ} (hY : 1 < Y) (hN : 0 < N) {p : ℕ}
    (hpp : p.Prime) (hpY : (p : ℝ) ≤ Y) :
    let j : ℕ := ⌈(Real.log (p : ℝ) / Real.log Y) * (N : ℝ)⌉₊ - 1
    j < N ∧ (j : ℝ) / (N : ℝ) < Real.log (p : ℝ) / Real.log Y ∧
      Real.log (p : ℝ) / Real.log Y ≤ ((j : ℝ) + 1) / (N : ℝ) ∧
      p ∈ (Finset.range (⌊Y ^ (((j : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) ∧
          (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hLY : 0 < Real.log Y := Real.log_pos hY
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp2 : 2 ≤ p := hpp.two_le
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set x : ℝ := (Real.log (p : ℝ) / Real.log Y) * (N : ℝ) with hxdef
  set s : ℕ := ⌈x⌉₊ with hsdef
  have hxpos : 0 < x := by
    rw [hxdef]
    exact mul_pos (div_pos hlogp hLY) hNpos
  have hs_pos : 0 < s := by
    rw [hsdef]
    exact (Nat.ceil_pos (α := ℝ)).mpr hxpos
  set j : ℕ := s - 1 with hjdef
  have hsj : j + 1 = s := by omega
  have hj_lt_x : (j : ℝ) < x := by
    have h1 : j < s := by omega
    have h2 : j < ⌈x⌉₊ := by simpa [hsdef] using h1
    exact (Nat.lt_ceil (α := ℝ)).mp h2
  have hx_le_j1 : x ≤ (j : ℝ) + 1 := by
    have hsle : ⌈x⌉₊ ≤ s := by rw [hsdef]
    have hxle : x ≤ (s : ℝ) := (Nat.ceil_le (a := x) (n := s)).mp hsle
    have hscast : (s : ℝ) = (j : ℝ) + 1 := by rw [← hsj]; push_cast; ring
    linarith
  have hxle_N : x ≤ (N : ℝ) := by
    rw [hxdef]
    have hratio : Real.log (p : ℝ) / Real.log Y ≤ 1 := by
      rw [div_le_iff₀ hLY]
      have := Real.log_le_log hp0 hpY
      linarith
    calc (Real.log (p : ℝ) / Real.log Y) * (N : ℝ) ≤ 1 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hratio hNpos.le
      _ = (N : ℝ) := one_mul _
  have hs_le_N : s ≤ N := (Nat.ceil_le (α := ℝ)).mpr hxle_N
  have hj_lt_N : j < N := by omega
  have hxdiv : x / (N : ℝ) = Real.log (p : ℝ) / Real.log Y := by
    rw [hxdef]; field_simp [hNpos.ne']
  have hlt : (j : ℝ) / (N : ℝ) < Real.log (p : ℝ) / Real.log Y := by
    have h := div_lt_div_of_pos_right hj_lt_x hNpos
    rwa [hxdiv] at h
  have hle : Real.log (p : ℝ) / Real.log Y ≤ ((j : ℝ) + 1) / (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hx_le_j1 hNpos.le
    rw [hxdiv] at h
    exact h
  have hrpow_lo : Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) :=
    (log_div_lt_rpow_iff_z4m8 hY hp0).mp hlt
  have hrpow_hi : (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ)) :=
    (log_div_le_rpow_iff_z4m8 hY hp0).mp hle
  refine ⟨hj_lt_N, hlt, hle, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, hrpow_lo, hrpow_hi⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hrpow_hi))
  · exact hpp

theorem fiber_card_le_729_z4m8 {ε Y : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY243 : (3 : ℝ) ^ (5 : ℕ) ≤ Y) {n : ℕ} (hn0 : n ≠ 0)
    (hn : (n : ℝ) ≤ 3 * Y) (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T,
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.1.Prime ∧
        Y ^ upperC1 ε ≤ (t.1 : ℝ) ∧ Y ^ upperC1 ε ≤ (t.2.1 : ℝ) ∧
        Y ^ upperC1 ε ≤ (t.2.2.1 : ℝ) ∧
        t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n) :
    T.card ≤ 729 := by
  classical
  set S : Finset ℕ := n.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ)) with hS
  have hScard : S.card ≤ 9 := by
    rw [hS]
    exact primeFactors_filter_card_le_three_z4m8 hε hε8 hY243 hn
  have hmemS : ∀ t ∈ T, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2.1 ∈ S := by
    intro t ht
    rcases hT t ht with ⟨hp1, hp2, hp3, hge1, hge2, hge3, hprod⟩
    have hdvd1 : t.1 ∣ n := by
      refine ⟨t.2.1 * t.2.2.1 * t.2.2.2, ?_⟩
      rw [← hprod]
      ring
    have hdvd2 : t.2.1 ∣ n := by
      refine ⟨t.1 * t.2.2.1 * t.2.2.2, ?_⟩
      rw [← hprod]
      ring
    have hdvd3 : t.2.2.1 ∣ n := by
      refine ⟨t.1 * t.2.1 * t.2.2.2, ?_⟩
      rw [← hprod]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp1, hdvd1, hn0⟩, hge1⟩
    · rw [hS]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp2, hdvd2, hn0⟩, hge2⟩
    · rw [hS]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp3, hdvd3, hn0⟩, hge3⟩
  let f : (ℕ × ℕ × ℕ × ℕ) → ℕ × (ℕ × ℕ) :=
    fun t => (t.1, (t.2.1, t.2.2.1))
  have hmaps : Set.MapsTo f ↑T ↑(S.product (S.product S)) := by
    intro t ht
    rcases hmemS t ht with ⟨h1, h2, h3⟩
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
  have hinj : (↑T : Set (ℕ × ℕ × ℕ × ℕ)).InjOn f := by
    intro a ha b hb hf
    have h1 : a.1 = b.1 := by
      simpa [f] using congrArg (fun x : ℕ × (ℕ × ℕ) => x.1) hf
    have h2 : a.2.1 = b.2.1 := by
      simpa [f] using congrArg (fun x : ℕ × (ℕ × ℕ) => x.2.1) hf
    have h3 : a.2.2.1 = b.2.2.1 := by
      simpa [f] using congrArg (fun x : ℕ × (ℕ × ℕ) => x.2.2) hf
    have hpa : a.1 * a.2.1 * a.2.2.1 * a.2.2.2 = n := (hT a ha).2.2.2.2.2.2
    have hpb : b.1 * b.2.1 * b.2.2.1 * b.2.2.2 = n := (hT b hb).2.2.2.2.2.2
    have ha1pos : 0 < a.1 := (hT a ha).1.pos
    have ha2pos : 0 < a.2.1 := (hT a ha).2.1.pos
    have ha3pos : 0 < a.2.2.1 := (hT a ha).2.2.1.pos
    have hPpos : 0 < a.1 * a.2.1 * a.2.2.1 := by positivity
    have h4eq : a.1 * a.2.1 * a.2.2.1 * a.2.2.2 =
        a.1 * a.2.1 * a.2.2.1 * b.2.2.2 := by
      calc a.1 * a.2.1 * a.2.2.1 * a.2.2.2 = n := hpa
        _ = b.1 * b.2.1 * b.2.2.1 * b.2.2.2 := hpb.symm
        _ = a.1 * a.2.1 * a.2.2.1 * b.2.2.2 := by rw [← h1, ← h2, ← h3]
    have h4 : a.2.2.2 = b.2.2.2 :=
      Nat.eq_of_mul_eq_mul_left hPpos (by simpa [mul_assoc] using h4eq)
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  have htarget : (S.product (S.product S)).card = S.card * (S.card * S.card) := by
    simp [Finset.card_product]
  calc T.card ≤ (S.product (S.product S)).card := hcard
    _ = S.card * (S.card * S.card) := htarget
    _ ≤ 9 * (9 * 9) := by
        exact Nat.mul_le_mul hScard (Nat.mul_le_mul hScard hScard)
    _ = 729 := by norm_num

theorem dirPoly_fiber_sum_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (A B C Q : Finset ℕ) {F : ℝ} (hF : 0 < F)
    (hwin : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ Q,
      (1 / 2 : ℝ) * F < ((a * b * c * d : ℕ) : ℝ) ∧
        ((a * b * c * d : ℕ) : ℝ) < 3 * F) :
    Thm4.dirPoly
        (fun n : ℕ => ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
          if a * b * c * d = n then (1 : ℂ) else 0)
        (1 / 2) 3 F χ s =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
        χ ((((a * b * c * d : ℕ))) : ZMod q) /
          ((((a * b * c * d : ℕ))) : ℂ) ^ s := by
  classical
  set W : Finset ℕ :=
    (Finset.range (⌊3 * F⌋₊ + 1)).filter
      (fun n : ℕ => (1 / 2 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 3 * F) with hWdef
  unfold Thm4.dirPoly
  have hW : (Finset.range (⌊3 * F⌋₊ + 1)).filter
      (fun n : ℕ => (1 / 2 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 3 * F) = W := rfl
  rw [hW]
  have hstep : (∑ n ∈ W,
      (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
          if a * b * c * d = n then (1 : ℂ) else 0) *
        χ (n : ZMod q) / (n : ℂ) ^ s) =
      ∑ n ∈ W, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
        if a * b * c * d = n then
          χ (n : ZMod q) / (n : ℂ) ^ s else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hcoef : (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
          if a * b * c * d = n then (1 : ℂ) else 0) *
        χ (n : ZMod q) / (n : ℂ) ^ s =
        ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
          (if a * b * c * d = n then (1 : ℂ) else 0) *
            χ (n : ZMod q) / (n : ℂ) ^ s := by
      simp only [Finset.sum_mul, div_eq_mul_inv]
    rw [hcoef]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    apply Finset.sum_congr rfl; intro c hc
    apply Finset.sum_congr rfl; intro d hd
    by_cases h : a * b * c * d = n <;> simp [h]
  rw [hstep]
  have hcomm : (∑ n ∈ W, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
        if a * b * c * d = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q, ∑ n ∈ W,
        if a * b * c * d = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c hc
    rw [Finset.sum_comm]
  rw [hcomm]
  apply Finset.sum_congr rfl; intro a ha
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro c hc
  apply Finset.sum_congr rfl; intro d hd
  have hw := hwin a ha b hb c hc d hd
  set m : ℕ := a * b * c * d with hmdef
  have hmW : m ∈ W := by
    rw [hWdef]
    refine Finset.mem_filter.mpr ⟨?_, hw⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hw.2)))
  have hsum : (∑ n ∈ W, if m = n then χ (n : ZMod q) / (n : ℂ) ^ s else 0) =
      χ (m : ZMod q) / (m : ℂ) ^ s := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hne
      have hne' : ¬ (m = n) := fun h => hne h.symm
      rw [if_neg hne']
    · intro hnot; exact absurd hmW hnot
  simpa [m] using hsum

theorem fiber_card_eq_fold_z4m8 (A B C Q : Finset ℕ) (n : ℕ) :
    ((((A ×ˢ (B ×ˢ (C ×ˢ Q))).filter
        (fun t : ℕ × ℕ × ℕ × ℕ =>
          t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n)).card : ℕ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ Q,
        if a * b * c * d = n then (1 : ℂ) else 0 := by
  classical
  have h1 : ((((A ×ˢ (B ×ˢ (C ×ˢ Q))).filter
        (fun t : ℕ × ℕ × ℕ × ℕ =>
          t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n)).card : ℕ) : ℂ) =
      ∑ t ∈ A ×ˢ (B ×ˢ (C ×ˢ Q)),
        if t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n then (1 : ℂ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n <;> simp [h]
  rw [h1, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a ha
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl; intro b hb
  rw [Finset.sum_product]

theorem dirPoly_sub_z4m8 {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (c1 c2 F : ℝ) (f g : ℕ → ℂ) :
    Thm4.dirPoly (fun n => f n - g n) c1 c2 F χ s =
      Thm4.dirPoly f c1 c2 F χ s - Thm4.dirPoly g c1 c2 F χ s := by
  unfold Thm4.dirPoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem dirPoly_finset_sum_z4m8 {ι : Type*} (T : Finset ι) (f : ι → ℕ → ℂ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (c1 c2 F : ℝ) :
    Thm4.dirPoly (fun n => ∑ i ∈ T, f i n) c1 c2 F χ s =
      ∑ i ∈ T, Thm4.dirPoly (f i) c1 c2 F χ s := by
  classical
  unfold Thm4.dirPoly
  have hterm : ∀ n : ℕ,
      (∑ i ∈ T, f i n) * χ (n : ZMod q) / (n : ℂ) ^ s =
        ∑ i ∈ T, f i n * χ (n : ZMod q) / (n : ℂ) ^ s := by
    intro n
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]


theorem inner_n4_sum_le_z4m8 {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) :
    ∑ n ∈ Finset.Ioc ⌊Y / P⌋₊ ⌊2 * Y / P⌋₊, (1 : ℝ) / (n : ℝ) ≤ 3 := by
  by_cases hPle : P ≤ 2 * Y
  · have hU0 : 0 < Y / P := div_pos hY hP
    have hUV : Y / P ≤ 2 * Y / P := by
      apply div_le_div_of_nonneg_right _ hP.le
      linarith
    have h := harmonic_short_interval_le_z4m8 hU0 hUV
    have hVU : (2 * Y / P) / (Y / P) = 2 := by
      field_simp [hY.ne', hP.ne']
    have h1 : 1 / (Y / P) = P / Y := by
      field_simp [hY.ne', hP.ne']
    rw [hVU, h1] at h
    have hPY : P / Y ≤ 2 := by rwa [div_le_iff₀ hY]
    linarith
  · have hlt : 2 * Y / P < 1 := by
      rw [div_lt_one hP]
      linarith [lt_of_not_ge hPle]
    have hUP : Y / P < 1 := by
      have : Y / P < (2 * Y) / P := by
        apply div_lt_div_of_pos_right _ hP
        linarith
      linarith
    have h0 : ⌊Y / P⌋₊ = 0 := Nat.floor_eq_zero.mpr hUP
    have h0' : ⌊2 * Y / P⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
    rw [h0, h0']
    simp

theorem inner_n4_range_le_z4m8 {ε x : ℝ} (hx : 0 < x) {M : ℕ}
    (hM : M = ⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊)
    {P : ℕ} (hP : 0 < P) :
    (∑ n ∈ Finset.range (M + 1),
       if P * n ∈ rightInterval ε x then (1 : ℝ) / (((P * n : ℕ)) : ℝ) else 0)
      ≤ 3 / (P : ℝ) := by
  classical
  set Y : ℝ := x ^ ((11 : ℝ) / 20 + ε) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx _
  have hPRpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  set S : Finset ℕ := (Finset.range (M + 1)).filter (fun n => P * n ∈ rightInterval ε x) with hSdef
  set Tset : Finset ℕ := Finset.Ioc ⌊Y / (P : ℝ)⌋₊ ⌊2 * Y / (P : ℝ)⌋₊ with hTdef
  have hsub : ∀ n ∈ S, n ∈ Tset ∧
      (1 : ℝ) / (((P * n : ℕ)) : ℝ) = (1 / (P : ℝ)) * (1 / (n : ℝ)) := by
    intro n hn
    rw [hSdef, Finset.mem_filter] at hn
    obtain ⟨hnR, hmem⟩ := hn
    have hb := rightInterval_bounds_z4m8 hx hmem
    have hcast : ((P * n : ℕ) : ℝ) = (P : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hcast] at hb
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst n; simp only [Nat.cast_zero, mul_zero] at hb; linarith [hb.1]
      · exact h0
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    constructor
    · rw [hTdef, Finset.mem_Ioc]
      constructor
      · have hgt : Y / (P : ℝ) < (n : ℝ) := by
          rw [div_lt_iff₀ hPRpos]
          linarith [hb.1]
        have hfloor : (⌊Y / (P : ℝ)⌋₊ : ℝ) ≤ Y / (P : ℝ) := Nat.floor_le (by positivity)
        have : (⌊Y / (P : ℝ)⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor hgt
        exact_mod_cast this
      · have hle : (n : ℝ) ≤ 2 * Y / (P : ℝ) := by
          rw [le_div_iff₀ hPRpos]
          linarith [hb.2.1]
        exact Nat.le_floor hle
    · have hcast2 : ((P * n : ℕ) : ℝ) = (P : ℝ) * (n : ℝ) := by push_cast; ring
      rw [hcast2]
      field_simp [hPRpos.ne', hnRpos.ne']
  have hrew : (∑ n ∈ Finset.range (M + 1),
       if P * n ∈ rightInterval ε x then (1 : ℝ) / (((P * n : ℕ)) : ℝ) else 0)
      = ∑ n ∈ S, (1 : ℝ) / (((P * n : ℕ)) : ℝ) := by
    rw [hSdef, Finset.sum_filter]
  rw [hrew]
  have hrew2 : ∑ n ∈ S, (1 : ℝ) / (((P * n : ℕ)) : ℝ)
      = ∑ n ∈ S, (1 / (P : ℝ)) * (1 / (n : ℝ)) :=
    Finset.sum_congr rfl fun n hn => (hsub n hn).2
  rw [hrew2]
  have hle : ∑ n ∈ S, (1 / (P : ℝ)) * (1 / (n : ℝ))
      ≤ ∑ n ∈ Tset, (1 / (P : ℝ)) * (1 / (n : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hsub n hn).1) ?_
    intro n hn _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      rw [hTdef, Finset.mem_Ioc] at hn
      have hnat : 1 ≤ n := by
        have : ⌊Y / (P : ℝ)⌋₊ < n := hn.1
        omega
      exact_mod_cast hnat
    have : 0 < (n : ℝ) := by linarith
    positivity
  refine le_trans hle ?_
  have hTsum : ∑ n ∈ Tset, (1 / (P : ℝ)) * (1 / (n : ℝ))
      = (1 / (P : ℝ)) * ∑ n ∈ Tset, (1 : ℝ) / (n : ℝ) := by
    rw [Finset.mul_sum]
  rw [hTsum]
  have hinner := inner_n4_sum_le_z4m8 hY0 hPRpos
  have htb : ∑ n ∈ Tset, (1 : ℝ) / (n : ℝ) ≤ 3 := by simpa [hTdef, hYdef] using hinner
  calc (1 / (P : ℝ)) * ∑ n ∈ Tset, (1 : ℝ) / (n : ℝ)
      ≤ (1 / (P : ℝ)) * 3 := mul_le_mul_of_nonneg_left htb (by positivity)
    _ = 3 / (P : ℝ) := by ring

theorem tupleMass_cell3_le_z4m8 {ε x : ℝ} (hx : 0 < x) {M : ℕ}
    (hM : M = ⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊)
    {S1 S2 S3 : Finset ℕ}
    (hS1 : ∀ p ∈ S1, 0 < p) (hS2 : ∀ p ∈ S2, 0 < p) (hS3 : ∀ p ∈ S3, 0 < p)
    {H1 H2 H3 : ℝ}
    (hH1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ H1)
    (hH2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ H2)
    (hH3 : ∑ p ∈ S3, (1 : ℝ) / (p : ℝ) ≤ H3)
    (hH1n : 0 ≤ H1) (hH2n : 0 ≤ H2) (hH3n : 0 ≤ H3) :
    (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, ∑ n4 ∈ Finset.range (M + 1),
      if p1 * p2 * p3 * n4 ∈ rightInterval ε x
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ 3 * H1 * H2 * H3 := by
  classical
  have hinner : ∀ p1 ∈ S1, ∀ p2 ∈ S2, ∀ p3 ∈ S3,
      (∑ n4 ∈ Finset.range (M + 1),
        if p1 * p2 * p3 * n4 ∈ rightInterval ε x
        then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ 3 / (((p1 * p2 * p3 : ℕ)) : ℝ) := by
    intro p1 hp1 p2 hp2 p3 hp3
    have hp1p : 0 < p1 := hS1 p1 hp1
    have hp2p : 0 < p2 := hS2 p2 hp2
    have hp3p : 0 < p3 := hS3 p3 hp3
    have hP : 0 < p1 * p2 * p3 := by positivity
    exact inner_n4_range_le_z4m8 hx hM hP
  have hsum1 : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, ∑ n4 ∈ Finset.range (M + 1),
      if p1 * p2 * p3 * n4 ∈ rightInterval ε x
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ ∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, 3 / (((p1 * p2 * p3 : ℕ)) : ℝ) := by
    refine Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 =>
      Finset.sum_le_sum fun p3 hp3 => hinner p1 hp1 p2 hp2 p3 hp3
  have hfac : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, 3 / (((p1 * p2 * p3 : ℕ)) : ℝ))
      = 3 * ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
          (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) := by
    have hmul : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
          (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))
        = ∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
            ((1 : ℝ) / (p1 : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) * ((1 : ℝ) / (p3 : ℝ)) := by
      have hAB : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ))
          = ∑ p1 ∈ S1, ∑ p2 ∈ S2, ((1 : ℝ) / (p1 : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) :=
        Finset.sum_mul_sum S1 S2 (fun p1 => (1 : ℝ) / (p1 : ℝ)) (fun p2 => (1 : ℝ) / (p2 : ℝ))
      rw [hAB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [Finset.sum_mul_sum]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 hp1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 hp2 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p3 hp3 => ?_
    have hp1r : (0 : ℝ) < p1 := by exact_mod_cast hS1 p1 hp1
    have hp2r : (0 : ℝ) < p2 := by exact_mod_cast hS2 p2 hp2
    have hp3r : (0 : ℝ) < p3 := by exact_mod_cast hS3 p3 hp3
    have hcast : (((p1 * p2 * p3 : ℕ)) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
      push_cast; ring
    rw [hcast]
    field_simp [hp1r.ne', hp2r.ne', hp3r.ne']
  refine le_trans hsum1 ?_
  rw [hfac]
  have hA0 : 0 ≤ ∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have hB0 : 0 ≤ ∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have hC0 : 0 ≤ ∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have h1 : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) ≤ H1 * H2 :=
    mul_le_mul hH1 hH2 hB0 hH1n
  have h2 : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
      (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ)) ≤ H1 * H2 * H3 :=
    mul_le_mul h1 hH3 hC0 (mul_nonneg hH1n hH2n)
  have h3 : 3 * ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
      (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) ≤ 3 * (H1 * H2 * H3) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)
  simpa [mul_assoc] using h3

theorem sum_filter_dvd_reindex_z4m8 {M q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ n ∈ (Finset.range (M + 1)).filter (fun n => q ∣ n), f n)
      = ∑ m ∈ Finset.range (M + 1), if q * m ≤ M then f (q * m) else 0 := by
  classical
  set A : Finset ℕ := (Finset.range (M + 1)).filter (fun m => q * m ≤ M) with hAdef
  have himg : (Finset.range (M + 1)).filter (fun n => q ∣ n) = A.image (fun m => q * m) := by
    ext n
    constructor
    · intro hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnR, hdvd⟩ := hn
      rw [Finset.mem_image]
      refine ⟨n / q, ?_, Nat.mul_div_cancel' hdvd⟩
      rw [hAdef, Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hnR
      refine ⟨by have := Nat.div_le_self n q; omega, ?_⟩
      rw [Nat.mul_div_cancel' hdvd]
      omega
    · intro hn
      rw [Finset.mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [Finset.mem_filter]
      rw [hAdef, Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨Finset.mem_range.mpr (by omega), dvd_mul_right q m⟩
  rw [himg, Finset.sum_image]
  · rw [hAdef, Finset.sum_filter]
  · intro x _ y _ hxy
    exact Nat.mul_left_cancel hq hxy

theorem tupleMass_psi4_le_z4m8 {ε x : ℝ} (hx : 0 < x) {M : ℕ}
    (hM : M = ⌊2 * x ^ ((11 : ℝ) / 20 + ε)⌋₊)
    {S1 S2 S3 Q : Finset ℕ}
    (hS1 : ∀ p ∈ S1, 0 < p) (hS2 : ∀ p ∈ S2, 0 < p) (hS3 : ∀ p ∈ S3, 0 < p)
    (hQ : ∀ q ∈ Q, 0 < q)
    {H1 H2 H3 HQ : ℝ}
    (hH1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ H1)
    (hH2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ H2)
    (hH3 : ∑ p ∈ S3, (1 : ℝ) / (p : ℝ) ≤ H3)
    (hHQ : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ HQ)
    (hH1n : 0 ≤ H1) (hH2n : 0 ≤ H2) (hH3n : 0 ≤ H3) (hHQn : 0 ≤ HQ) :
    (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, ∑ n4 ∈ Finset.range (M + 1),
      if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Q, q ∣ n4
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ 3 * H1 * H2 * H3 * HQ := by
  classical
  -- inner bound for one q and one triple
  have hinnerq : ∀ (P q : ℕ), 0 < P → 0 < q →
      (∑ n4 ∈ Finset.range (M + 1),
        if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
        then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0)
      ≤ (3 / (P : ℝ)) * (1 / (q : ℝ)) := by
    intro P q hP hq
    have hrew : (∑ n4 ∈ Finset.range (M + 1),
        if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
        then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0)
        = ∑ n4 ∈ (Finset.range (M + 1)).filter (fun n => q ∣ n),
            (if P * n4 ∈ rightInterval ε x
             then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n4 _ => ?_
      by_cases hqdiv : q ∣ n4 <;> by_cases hR : P * n4 ∈ rightInterval ε x <;> simp [hqdiv, hR]
    rw [hrew]
    rw [sum_filter_dvd_reindex_z4m8 hq]
    have hpt : ∀ m ∈ Finset.range (M + 1),
        (if q * m ≤ M then
            (if P * (q * m) ∈ rightInterval ε x
             then (1 : ℝ) / (((P * (q * m) : ℕ)) : ℝ) else 0)
          else 0)
        ≤ (if P * (q * m) ∈ rightInterval ε x
             then (1 : ℝ) / (((P * (q * m) : ℕ)) : ℝ) else 0) := by
      intro m _
      by_cases hR : P * (q * m) ∈ rightInterval ε x
      · have hYpos : 0 < x ^ ((11 : ℝ) / 20 + ε) := Real.rpow_pos_of_pos hx _
        have hb := rightInterval_bounds_z4m8 hx hR
        have hcast : ((P * (q * m) : ℕ) : ℝ) = (P : ℝ) * ((q * m : ℕ) : ℝ) := by push_cast; ring
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        have hqm : (q * m : ℕ) ≤ M := by
          have hle : ((q * m : ℕ) : ℝ) ≤ 2 * x ^ ((11 : ℝ) / 20 + ε) := by
            rw [hcast] at hb
            have : (P : ℝ) * ((q * m : ℕ) : ℝ) ≤ 2 * x ^ ((11 : ℝ) / 20 + ε) := hb.2.1
            nlinarith [hb.1]
          rw [hM]
          exact Nat.le_floor hle
        rw [if_pos hR]
        have hle : q * m ≤ M := hqm
        rw [if_pos hle]
      · rw [if_neg hR]
        split_ifs <;> norm_num
    have hle1 := Finset.sum_le_sum hpt
    refine le_trans hle1 ?_
    have hPq : 0 < P * q := Nat.mul_pos hP hq
    have hbound := inner_n4_range_le_z4m8 hx hM hPq
    have hrew2 : (∑ m ∈ Finset.range (M + 1),
        if P * (q * m) ∈ rightInterval ε x
        then (1 : ℝ) / (((P * (q * m) : ℕ)) : ℝ) else 0)
        = ∑ m ∈ Finset.range (M + 1),
          if (P * q) * m ∈ rightInterval ε x
          then (1 : ℝ) / ((((P * q) * m : ℕ)) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have heq : P * (q * m) = (P * q) * m := by ring
      rw [heq]
    rw [hrew2]
    refine le_trans hbound ?_
    have hPqcast : (((P * q : ℕ)) : ℝ) = (P : ℝ) * (q : ℝ) := by push_cast; ring
    rw [hPqcast]
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have heq3 : 3 / ((P : ℝ) * (q : ℝ)) = (3 / (P : ℝ)) * (1 / (q : ℝ)) := by
      field_simp [hPr.ne', hqr.ne']
    exact le_of_eq heq3
  -- main chain
  have hstep : ∀ p1 ∈ S1, ∀ p2 ∈ S2, ∀ p3 ∈ S3,
      (∑ n4 ∈ Finset.range (M + 1),
        if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Q, q ∣ n4
        then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ (3 / (((p1 * p2 * p3 : ℕ)) : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    intro p1 hp1 p2 hp2 p3 hp3
    set P : ℕ := p1 * p2 * p3 with hPdef
    have hP : 0 < P := by
      have := hS1 p1 hp1; have := hS2 p2 hp2; have := hS3 p3 hp3
      rw [hPdef]; positivity
    -- pointwise indicator sum
    have hpt1 : ∀ n4 ∈ Finset.range (M + 1),
        (if P * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Q, q ∣ n4
         then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0)
        ≤ ∑ q ∈ Q, (if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
            then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0) := by
      intro n4 _
      by_cases hcond : P * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Q, q ∣ n4
      · rw [if_pos hcond]
        obtain ⟨hR, q0, hq0Q, hq0dvd⟩ := hcond
        have hmem : (if P * n4 ∈ rightInterval ε x ∧ q0 ∣ n4
            then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0) = (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) := by
          rw [if_pos ⟨hR, hq0dvd⟩]
        have hnonneg : ∀ q ∈ Q, 0 ≤ (if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
            then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0) := by
          intro q _
          split_ifs <;> positivity
        have hge : (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) ≤
            ∑ q ∈ Q, (if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
              then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0) := by
          have := Finset.single_le_sum hnonneg hq0Q
          rwa [hmem] at this
        exact hge
      · rw [if_neg hcond]
        refine Finset.sum_nonneg fun q _ => ?_
        split_ifs <;> positivity
    have hsum1 := Finset.sum_le_sum hpt1
    rw [Finset.sum_comm] at hsum1
    have hsum2 : (∑ q ∈ Q, ∑ n4 ∈ Finset.range (M + 1),
          if P * n4 ∈ rightInterval ε x ∧ q ∣ n4
          then (1 : ℝ) / (((P * n4 : ℕ)) : ℝ) else 0)
        ≤ ∑ q ∈ Q, (3 / (P : ℝ)) * (1 / (q : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => hinnerq P q hP (hQ q hq)
    have hsum3 : (∑ q ∈ Q, (3 / (P : ℝ)) * (1 / (q : ℝ)))
        = (3 / (P : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
      rw [Finset.mul_sum]
    have hmain := le_trans (le_trans hsum1 hsum2) (le_of_eq hsum3)
    have hPeq : ((P : ℕ) : ℝ) = ((p1 * p2 * p3 : ℕ) : ℝ) := by rw [hPdef]
    simpa [hPeq] using hmain
  have hsumA : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, ∑ n4 ∈ Finset.range (M + 1),
      if p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧ ∃ q ∈ Q, q ∣ n4
      then (1 : ℝ) / (((p1 * p2 * p3 * n4 : ℕ)) : ℝ) else 0)
      ≤ ∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
          (3 / (((p1 * p2 * p3 : ℕ)) : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    refine Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 =>
      Finset.sum_le_sum fun p3 hp3 => hstep p1 hp1 p2 hp2 p3 hp3
  have hfac : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
          (3 / (((p1 * p2 * p3 : ℕ)) : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)))
      = 3 * ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
          (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    have hfac3 : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
          3 / (((p1 * p2 * p3 : ℕ)) : ℝ))
        = 3 * ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
            (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) := by
      have hmul : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
            (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))
          = ∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
              ((1 : ℝ) / (p1 : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) * ((1 : ℝ) / (p3 : ℝ)) := by
        have hAB : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ))
            = ∑ p1 ∈ S1, ∑ p2 ∈ S2, ((1 : ℝ) / (p1 : ℝ)) * ((1 : ℝ) / (p2 : ℝ)) :=
          Finset.sum_mul_sum S1 S2 (fun p1 => (1 : ℝ) / (p1 : ℝ)) (fun p2 => (1 : ℝ) / (p2 : ℝ))
        rw [hAB, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        rw [Finset.sum_mul_sum]
      rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p3 hp3 => ?_
      have hp1r : (0 : ℝ) < p1 := by exact_mod_cast hS1 p1 hp1
      have hp2r : (0 : ℝ) < p2 := by exact_mod_cast hS2 p2 hp2
      have hp3r : (0 : ℝ) < p3 := by exact_mod_cast hS3 p3 hp3
      have hcast : (((p1 * p2 * p3 : ℕ)) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
        push_cast; ring
      rw [hcast]
      field_simp [hp1r.ne', hp2r.ne', hp3r.ne']
    have hpull : (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3,
          (3 / (((p1 * p2 * p3 : ℕ)) : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)))
        = (∑ p1 ∈ S1, ∑ p2 ∈ S2, ∑ p3 ∈ S3, 3 / (((p1 * p2 * p3 : ℕ)) : ℝ)) *
            (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
      simp_rw [← Finset.sum_mul]
    rw [hpull, hfac3]
  refine le_trans hsumA ?_
  rw [hfac]
  have hA0 : 0 ≤ ∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have hB0 : 0 ≤ ∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have hC0 : 0 ≤ ∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  have h1 : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) ≤ H1 * H2 :=
    mul_le_mul hH1 hH2 hB0 hH1n
  have h2 : (∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
      (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ)) ≤ H1 * H2 * H3 :=
    mul_le_mul h1 hH3 hC0 (mul_nonneg hH1n hH2n)
  have h3 : ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
        (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ≤
      (H1 * H2 * H3) * HQ :=
    mul_le_mul h2 hHQ (Finset.sum_nonneg fun q _ => by positivity)
      (mul_nonneg (mul_nonneg hH1n hH2n) hH3n)
  calc 3 * ((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
        (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ))
      = 3 * (((∑ p1 ∈ S1, (1 : ℝ) / (p1 : ℝ)) * (∑ p2 ∈ S2, (1 : ℝ) / (p2 : ℝ)) *
        (∑ p3 ∈ S3, (1 : ℝ) / (p3 : ℝ))) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) := by ring
    _ ≤ 3 * ((H1 * H2 * H3) * HQ) := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 3)
    _ = 3 * H1 * H2 * H3 * HQ := by ring

theorem strip_low_harm_le_z4m8 {Y ρ δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ) (hρ1 : 1 < ρ)
    (hρ3 : ρ ^ 3 ≤ 1 + 10 * δ) (hδ1 : δ ≤ 1 / 10) (hYbig : 1 / δ ≤ Y)
    (S : Finset ℕ) (hS : ∀ n ∈ S, Y / ρ ^ 3 < (n : ℝ) ∧ (n : ℝ) ≤ Y) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 12 * δ := by
  have hρ3pos : 0 < ρ ^ 3 := by positivity
  have hU0 : 0 < Y / ρ ^ 3 := by positivity
  have hρ3ge1 : (1 : ℝ) ≤ ρ ^ 3 := by
    have h := pow_le_pow_right₀ hρ1.le (show (1 : ℕ) ≤ 3 by norm_num)
    exact le_trans hρ1.le (by simpa using h)
  have hUV : Y / ρ ^ 3 ≤ Y := by
    rw [div_le_iff₀ hρ3pos]
    nlinarith
  have h := harmonic_short_interval_le_z4m8 hU0 hUV
  have hsub : S ⊆ Finset.Ioc ⌊Y / ρ ^ 3⌋₊ ⌊Y⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    rw [Finset.mem_Ioc]
    constructor
    · have hfloor : (⌊Y / ρ ^ 3⌋₊ : ℝ) ≤ Y / ρ ^ 3 := Nat.floor_le (by positivity)
      have : (⌊Y / ρ ^ 3⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor h1
      exact_mod_cast this
    · exact Nat.le_floor h2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  refine le_trans hle (le_trans h ?_)
  have hVU : Y / (Y / ρ ^ 3) = ρ ^ 3 := by
    field_simp [hY.ne']
  rw [hVU] at h
  have h1 : 1 / (Y / ρ ^ 3) ≤ 2 * δ := by
    have hEq : 1 / (Y / ρ ^ 3) = ρ ^ 3 / Y := by
      field_simp [hY.ne', hρ3pos.ne']
    rw [hEq]
    have hYinv : 1 / Y ≤ δ := by
      rw [div_le_iff₀ hY]
      rw [div_le_iff₀ hδ] at hYbig
      linarith
    have hpos : 0 ≤ ρ ^ 3 := le_of_lt hρ3pos
    have h2 : ρ ^ 3 * (1 / Y) ≤ (1 + 10 * δ) * δ := by
      have hA : ρ ^ 3 * (1 / Y) ≤ ρ ^ 3 * δ := mul_le_mul_of_nonneg_left hYinv hpos
      have hB : ρ ^ 3 * δ ≤ (1 + 10 * δ) * δ := by
        have := mul_le_mul_of_nonneg_right hρ3 hδ.le
        linarith
      linarith
    have h3 : (1 + 10 * δ) * δ ≤ 2 * δ := by nlinarith
    have hEq2 : ρ ^ 3 / Y = ρ ^ 3 * (1 / Y) := by field_simp [hY.ne']
    rw [hEq2]
    linarith
  linarith

theorem strip_high_harm_le_z4m8 {Y ρ δ : ℝ} (hY1 : 1 ≤ Y) (hδ : 0 < δ) (hρ1 : 1 < ρ)
    (hρ3 : ρ ^ 3 ≤ 1 + 10 * δ) (hYbig : 1 / δ ≤ Y)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 2 * Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ρ ^ 3 * Y) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 11 * δ := by
  have hY0 : 0 < Y := by linarith
  have hρ3pos : 0 < ρ ^ 3 := by positivity
  have hU0 : 0 < 2 * Y := by linarith
  have hρ3ge1 : (1 : ℝ) ≤ ρ ^ 3 := by
    have h := pow_le_pow_right₀ hρ1.le (show (1 : ℕ) ≤ 3 by norm_num)
    exact le_trans hρ1.le (by simpa using h)
  have hUV : 2 * Y ≤ 2 * ρ ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_left hρ3ge1 (by linarith : (0 : ℝ) ≤ 2 * Y)
    linarith
  have h := harmonic_short_interval_le_z4m8 hU0 hUV
  have hsub : S ⊆ Finset.Ioc ⌊2 * Y⌋₊ ⌊2 * ρ ^ 3 * Y⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    rw [Finset.mem_Ioc]
    constructor
    · have hfloor : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
      have : (⌊2 * Y⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfloor h1
      exact_mod_cast this
    · exact Nat.le_floor h2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  refine le_trans hle (le_trans h ?_)
  have hVU : (2 * ρ ^ 3 * Y) / (2 * Y) = ρ ^ 3 := by
    field_simp [hY0.ne']
  have h1U : 1 / (2 * Y) ≤ δ := by
    have hYpos : 0 < Y := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Y)]
    rw [div_le_iff₀ hδ] at hYbig
    nlinarith [hδ]
  rw [hVU] at h
  nlinarith [h, hρ3, h1U]


theorem sum_subset_ite_real_z4m8 {S U : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℝ) :
    ∑ x ∈ S, f x = ∑ x ∈ U, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨h hx, hx⟩, fun hx => hx.2⟩

theorem sum_subset_ite_complex_z4m8 {S U : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℂ) :
    ∑ x ∈ S, f x = ∑ x ∈ U, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨h hx, hx⟩, fun hx => hx.2⟩

theorem Qset_harm_le_12_z4m8 {P ρ δ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hρ1 : 1 < ρ) (hρle : ρ ≤ 1 + 3 * δ) (hδ1 : δ ≤ 1 / 10)
    (hPbig : 1 / δ ≤ P) :
    ∑ q ∈ Finset.Icc ⌊P⌋₊ ⌊P * ρ⌋₊, (1 : ℝ) / (q : ℝ) ≤ 12 * δ := by
  have hPge10 : (10 : ℝ) ≤ P := by
    have hinv10 : (10 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith [hδ1]
    linarith
  have hinvP : 1 / P ≤ δ := by
    rw [div_le_iff₀ hP]
    rw [div_le_iff₀ hδ] at hPbig
    linarith
  set a : ℕ := ⌊P⌋₊ with hadef
  have ha_ge : 10 ≤ a := by
    rw [hadef]
    exact Nat.le_floor (by exact_mod_cast hPge10)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ha_le : (a : ℝ) ≤ P := by
    rw [hadef]; exact Nat.floor_le hP.le
  have ha_gt : P - 1 < (a : ℝ) := by
    rw [hadef]; exact Nat.sub_one_lt_floor P
  set b : ℕ := ⌊P * ρ⌋₊ with hbdef
  have hle_PPρ : P ≤ P * ρ := by nlinarith [hP, hρ1]
  have hab : a ≤ b := by
    have h1 : (a : ℝ) ≤ P * ρ := le_trans ha_le hle_PPρ
    have h2 : a ≤ ⌊P * ρ⌋₊ := Nat.le_floor h1
    simpa [hbdef] using h2
  have hfloor_a : ⌊(a : ℝ)⌋₊ = a := Nat.floor_natCast a
  have hsum := harmonic_short_interval_le_z4m8 (U := (a : ℝ)) (V := P * ρ) ha_pos
    (le_trans ha_le hle_PPρ)
  rw [hfloor_a] at hsum
  have hIcc : (∑ q ∈ Finset.Icc a b, (1 : ℝ) / (q : ℝ)) =
      (∑ q ∈ Finset.Ioc a b, (1 : ℝ) / (q : ℝ)) + 1 / (a : ℝ) := by
    rw [hbdef]
    exact (Finset.sum_Ioc_add_eq_sum_Icc hab).symm
  have hIocb : (∑ q ∈ Finset.Ioc a ⌊P * ρ⌋₊, (1 : ℝ) / (q : ℝ)) =
      ∑ q ∈ Finset.Ioc a b, (1 : ℝ) / (q : ℝ) := by rw [hbdef]
  rw [hIocb] at hsum
  rw [hIcc]
  -- bound the Ioc sum
  have hratio : P * ρ / (a : ℝ) ≤ 1 + 6 * δ := by
    have h1 : P * ρ / (a : ℝ) = ρ * (P / (a : ℝ)) := by
      field_simp [ha_pos.ne']
    rw [h1]
    have ha2 : (a : ℝ) - 1 < P := by linarith [ha_gt]
    have h2 : P / (a : ℝ) ≤ 1 + 2 * δ := by
      have hden : (0 : ℝ) < (a : ℝ) := ha_pos
      rw [div_le_iff₀ hden]
      have hlinv : (a : ℝ) ≥ P / 2 := by
        have : P ≥ 10 := hPge10
        linarith [ha_gt]
      -- 1/(a) <= 2/P <=2δ; P/a <= 1 + 2/P <= 1+2δ
      have h3 : 1 / (a : ℝ) ≤ 2 * δ := by
        have h4 : 1 / (a : ℝ) ≤ 1 / (P / 2) :=
          one_div_le_one_div_of_le (by positivity) hlinv
        have hEq : 1 / (P / 2) = 2 / P := by field_simp
        have h5 : 2 / P = 2 * (1 / P) := by ring
        linarith
      have : (a : ℝ) * (1 / (a : ℝ)) = 1 := by field_simp [hden.ne']
      nlinarith [h3, hden]
    have hρnon : 0 ≤ ρ := by linarith [hρ1]
    calc ρ * (P / (a : ℝ)) ≤ ρ * (1 + 2 * δ) :=
          mul_le_mul_of_nonneg_left h2 hρnon
      _ ≤ (1 + 3 * δ) * (1 + 2 * δ) :=
          mul_le_mul_of_nonneg_right hρle (by positivity)
      _ ≤ 1 + 6 * δ := by nlinarith [hδ, hδ1]
  have hinva : 1 / (a : ℝ) ≤ 2 * δ := by
    have hlinv : (a : ℝ) ≥ P / 2 := by linarith [ha_gt, hPge10]
    have h4 : 1 / (a : ℝ) ≤ 1 / (P / 2) :=
      one_div_le_one_div_of_le (by positivity) hlinv
    have hEq : 1 / (P / 2) = 2 / P := by field_simp
    have h5 : 2 / P = 2 * (1 / P) := by ring
    linarith
  have hinvU : 1 / (a : ℝ) ≤ 2 * δ := hinva
  have hfinal : P * ρ / (a : ℝ) - 1 + 1 / (a : ℝ) ≤ 12 * δ := by linarith [hratio, hinva]
  have hsum' : (∑ q ∈ Finset.Ioc a ⌊P * ρ⌋₊, (1 : ℝ) / (q : ℝ)) + 1 / (a : ℝ)
      ≤ (P * ρ / (a : ℝ) - 1 + 1 / (a : ℝ)) + 1 / (a : ℝ) := by
    linarith [hsum, hinva]
  linarith

theorem sum_cell4_extend_z4m8 {R S1 S2 S3 S4 : Finset ℕ}
    (h1 : S1 ⊆ R) (h2 : S2 ⊆ R) (h3 : S3 ⊆ R) (h4 : S4 ⊆ R)
    (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ S1, ∑ b ∈ S2, ∑ c ∈ S3, ∑ d ∈ S4, f a b c d)
      = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, ∑ d ∈ R,
          if a ∈ S1 ∧ b ∈ S2 ∧ c ∈ S3 ∧ d ∈ S4 then f a b c d else 0 := by
  rw [sum_subset_ite_complex_z4m8 h1
    (fun a => ∑ b ∈ S2, ∑ c ∈ S3, ∑ d ∈ S4, f a b c d)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S1
  · rw [if_pos ha]
    rw [sum_subset_ite_complex_z4m8 h2 (fun b => ∑ c ∈ S3, ∑ d ∈ S4, f a b c d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S2
    · rw [if_pos hb]
      rw [sum_subset_ite_complex_z4m8 h3 (fun c => ∑ d ∈ S4, f a b c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ S3
      · rw [if_pos hc]
        rw [sum_subset_ite_complex_z4m8 h4 (fun d => f a b c d)]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d ∈ S4 <;> simp [ha, hb, hc, hd]
      · rw [if_neg hc]
        simp [ha, hb, hc]
    · rw [if_neg hb]
      simp [ha, hb]
  · rw [if_neg ha]
    simp [ha]

theorem sum_cell3_extend_real_z4m8 {R S1 S2 S3 : Finset ℕ}
    (h1 : S1 ⊆ R) (h2 : S2 ⊆ R) (h3 : S3 ⊆ R)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ S1, ∑ b ∈ S2, ∑ c ∈ S3, ∑ d ∈ R, f a b c d)
      = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, ∑ d ∈ R,
          if a ∈ S1 ∧ b ∈ S2 ∧ c ∈ S3 then f a b c d else 0 := by
  rw [sum_subset_ite_real_z4m8 h1 (fun a => ∑ b ∈ S2, ∑ c ∈ S3, ∑ d ∈ R, f a b c d)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S1
  · rw [if_pos ha]
    rw [sum_subset_ite_real_z4m8 h2 (fun b => ∑ c ∈ S3, ∑ d ∈ R, f a b c d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S2
    · rw [if_pos hb]
      rw [sum_subset_ite_real_z4m8 h3 (fun c => ∑ d ∈ R, f a b c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ S3
      · rw [if_pos hc]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [ha, hb, hc]
      · rw [if_neg hc]
        simp [ha, hb, hc]
    · rw [if_neg hb]
      simp [ha, hb]
  · rw [if_neg ha]
    simp [ha]
/-- Frequency-shifted application of H1: a Dirichlet polynomial evaluated on a well-spaced set
inside a short block `[a,b]` is bounded by the mean value input with height parameter
`max 2 ((b-a)/2)` and the coefficient energy. PROVED. -/
theorem h1_shift_bound_half3_z4m8
    (CH : ℝ)
    (hCH : ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a (1 / 2) 3 F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          CH * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊3 * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2) * F < n ∧ (n : ℝ) < 3 * F), ‖a n‖ ^ 2 / n)
    {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    {x a b F M : ℝ} {q : ℕ} {S : Finset ℝ}
    (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x)
    (hF1 : 1 ≤ F) (hFx : F ≤ x)
    (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ b) (hab : a ≤ b)
    (hsp : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|)
    (hba : b - a ≤ x ^ ((11 : ℝ) / 20 + ε) / (q * sieveQ ε x))
    (hQ1 : 1 ≤ sieveQ ε x)
    (hcoef : ℕ → ℂ) (hM : 0 ≤ M)
    (hE : ∑ n ∈ (Finset.range (⌊3 * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2) * F < n ∧ (n : ℝ) < 3 * F),
          ‖hcoef n‖ ^ 2 / n ≤ M) :
    ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2) 3 F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
        max CH 0 * Real.log x * ((q : ℝ) * max 2 ((b - a) / 2) + F) * M := by
  classical
  set C : ℝ := CH with hCdef
  have hc₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hc₁₂ : (1 / 2 : ℝ) < 3 := by norm_num
  have hC : ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a (1 / 2) 3 F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊3 * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2) * F < n ∧ (n : ℝ) < 3 * F), ‖a n‖ ^ 2 / n := by
    rw [hCdef]; exact hCH
  set T0 : ℝ := (a + b) / 2 with hT0def
  set T : ℝ := max 2 ((b - a) / 2) with hTdef
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < x ^ ((11 : ℝ) / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hYx : x ^ ((11 : ℝ) / 20 + ε) ≤ x := by
    calc x ^ ((11 : ℝ) / 20 + ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num at hε8 ⊢; linarith)
      _ = x := Real.rpow_one x
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQR : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hQ1
  have hqQ : (1 : ℝ) ≤ (q : ℝ) * sieveQ ε x := by
    have h1 : (0 : ℝ) ≤ (q : ℝ) := by linarith
    nlinarith [hqR, hQR]
  have hlen : b - a ≤ x := by
    calc b - a ≤ x ^ ((11 : ℝ) / 20 + ε) / ((q : ℝ) * sieveQ ε x) := hba
      _ ≤ x ^ ((11 : ℝ) / 20 + ε) := div_le_self hY0.le hqQ
      _ ≤ x := hYx
  have hT2 : 2 ≤ T := le_max_left _ _
  have hTx : T ≤ x := max_le hx (by linarith)
  have hSabs : ∀ s ∈ S.image (fun t => t - T0), |s| ≤ T := by
    intro s hs
    have h := shift_image_abs_target_z4m8 hS hT0def s hs
    exact le_trans h (le_max_right _ _)
  have hsp' := shift_image_spaced_target_z4m8 T0 hsp
  set aS : ℕ → ℂ := fun n => hcoef n * (n : ℂ) ^ (-((T0 : ℂ) * I)) with haS
  have hwin : ∀ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F),
      ‖aS n‖ ^ 2 / n = ‖hcoef n‖ ^ 2 / n := by
    intro n hn
    have hnlo : (1 / 2 : ℝ) * F < (n : ℝ) := (Finset.mem_filter.mp hn).2.1
    have hpos : 0 < (n : ℝ) := lt_trans (mul_pos hc₁ (by linarith)) hnlo
    have hnpos : 0 < n := by exact_mod_cast hpos
    have h1 : ‖(n : ℂ) ^ (-((T0 : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hnpos]
      simp
    simp only [aS, norm_mul, h1, mul_one]
  have hEeq : ∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖aS n‖ ^ 2 / n =
      ∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n :=
    Finset.sum_congr rfl hwin
  have hkey := hC x T F q hx hq hqx hT2 hTx hF1 hFx
    (S.image (fun t => t - T0)) hSabs hsp' aS
  rw [hEeq] at hkey
  rw [blk_sum_shift_target_z4m8 S T0 hcoef (1 / 2 : ℝ) (3 : ℝ) F (1 : DirichletCharacter ℂ q)] at hkey
  have hnonneg : 0 ≤ ∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n :=
    Finset.sum_nonneg fun n _ => by positivity
  have hfactor_pos : 0 < Real.log x * ((q : ℝ) * T + F) := by
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqT : 0 < (q : ℝ) * T := mul_pos hqpos (by linarith)
    have hsumpos : 0 < (q : ℝ) * T + F := by linarith
    exact mul_pos hlx hsumpos
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbound : ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F (1 : DirichletCharacter ℂ q)
        (Thm4.half t)‖ ^ 2 ≤
      max C 0 * (Real.log x * ((q : ℝ) * T + F)) * M := by
    have hsum_nonneg : 0 ≤ ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F
        (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 :=
      Finset.sum_nonneg fun t _ => by positivity
    by_cases hCpos : 0 ≤ C
    · have hmul : C * (Real.log x * ((q : ℝ) * T + F)) *
            (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) ≤
          C * (Real.log x * ((q : ℝ) * T + F)) * M :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hCpos hfactor_pos.le)
      have hkey' : ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * (Real.log x * ((q : ℝ) * T + F)) *
            (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
              (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) := by
        rw [show C * (Real.log x * ((q : ℝ) * T + F)) *
              (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) =
            C * Real.log x * ((q : ℝ) * T + F) *
              (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) by ring]
        exact hkey
      calc ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2
          ≤ C * (Real.log x * ((q : ℝ) * T + F)) *
              (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) := hkey'
        _ ≤ C * (Real.log x * ((q : ℝ) * T + F)) * M := hmul
        _ = max C 0 * (Real.log x * ((q : ℝ) * T + F)) * M := by rw [max_eq_left hCpos]
    · have hCneg : C < 0 := lt_of_not_ge hCpos
      have henergy0 : (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) = 0 := by
        by_contra hne
        have hposE : 0 < ∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n :=
          lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hprodneg : C * (Real.log x * ((q : ℝ) * T + F)) *
            (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCneg hfactor_pos) hposE
        linarith
      have hkey' : ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * (Real.log x * ((q : ℝ) * T + F)) *
            (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
              (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) := by
        rw [show C * (Real.log x * ((q : ℝ) * T + F)) *
              (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) =
            C * Real.log x * ((q : ℝ) * T + F) *
              (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) by ring]
        exact hkey
      have hsum0 : ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F (1 : DirichletCharacter ℂ q)
            (Thm4.half t)‖ ^ 2 ≤ 0 := by
        calc ∑ t ∈ S, ‖Thm4.dirPoly hcoef (1 / 2 : ℝ) (3 : ℝ) F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2
            ≤ C * (Real.log x * ((q : ℝ) * T + F)) *
                (∑ n ∈ (Finset.range (⌊(3 : ℝ) * F⌋₊ + 1)).filter
                  (fun n : ℕ => (1 / 2 : ℝ) * F < n ∧ (n : ℝ) < (3 : ℝ) * F), ‖hcoef n‖ ^ 2 / n) := hkey'
          _ = 0 := by rw [henergy0]; ring
      have hzeroR : max C 0 * (Real.log x * ((q : ℝ) * T + F)) * M = 0 := by
        rw [max_eq_right hCneg.le]; ring
      linarith

  rw [hCdef] at hbound
  simpa [mul_assoc] using hbound



theorem sum_nested4_eq_product_complex_z4m8 {M : ℕ}
    (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
       ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1), f p1 p2 p3 n4)
      = ∑ T ∈ (Finset.range (M + 1)) ×ˢ ((Finset.range (M + 1)) ×ˢ
          ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1)))),
          f T.1 T.2.1 T.2.2.1 T.2.2.2 := by
  let F : ℕ × ℕ × ℕ × ℕ → ℂ := fun T => f T.1 T.2.1 T.2.2.1 T.2.2.2
  change (∑ p1 ∈ Finset.range (M + 1), ∑ p2 ∈ Finset.range (M + 1),
       ∑ p3 ∈ Finset.range (M + 1), ∑ n4 ∈ Finset.range (M + 1), f p1 p2 p3 n4)
      = ∑ T ∈ (Finset.range (M + 1)) ×ˢ ((Finset.range (M + 1)) ×ˢ
          ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1)))), F T
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.sum_product]



/-- `δ = L^-(A+20) ≤ 1/100` for `L ≥ 1000` and `A > 0`. PROVED. -/

theorem delta_le_hundredth_z4m8 {L A δ : ℝ} (hL : 1000 ≤ L) (hA : 0 < A)
    (hδdef : δ = L ^ (-(A + 20))) : δ ≤ 1 / 100 := by
  have hLpos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have h20 : (100 : ℝ) ≤ L ^ (20 : ℝ) := by
    have h1 : (100 : ℝ) ≤ L := by linarith
    have h2 : L ^ (1 : ℝ) ≤ L ^ (20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2' : L ≤ L ^ (20 : ℝ) := by simpa using h2
    exact le_trans h1 h2'
  have hge : (100 : ℝ) ≤ L ^ (A + 20) := by
    have h2 : L ^ (20 : ℝ) ≤ L ^ (A + 20) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
    linarith
  rw [hδdef, Real.rpow_neg hLpos.le, one_div]
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hge

/-- If `log x ≥ 3`, `0 < ε ≤ 1/10^8`, then `2 * x^(11/20+ε) ≤ x`. PROVED. -/
theorem two_mul_rpow_le_self_z4m8 {ε x : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx3 : 3 ≤ x) (hlogx3 : 3 ≤ Real.log x) :
    2 * x ^ (11 / 20 + ε) ≤ x := by
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  rw [← Real.log_le_log_iff (by positivity) hx0]
  rw [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow hx0]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have heps : ε ≤ 1 / 10 := by linarith
  nlinarith

/-- `log Y = (11/20+ε) log x ≥ log x / 2`. PROVED. -/
theorem log_rpow_ge_half_z4m8 {ε x : ℝ} (hε0 : 0 < ε) (hx1 : 1 < x) :
    Real.log x / 2 ≤ Real.log (x ^ (11 / 20 + ε)) := by
  rw [Real.log_rpow (by linarith : 0 < x)]
  have hx := Real.log_pos hx1
  nlinarith

/-- `4 ≤ Y^(upperC1 ε / 2)` for large `x`. PROVED. -/
theorem four_le_rpow_c1_half_z4m8 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx0 : 0 < x) (hlogx1000 : 1000 ≤ Real.log x) :
    (4 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (upperC1 ε / 2) := by
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hc1 : (1 / 10 : ℝ) ≤ upperC1 ε := upperC1_ge_tenth_z4m8 hε hε8
  have hlogY := log_rpow_ge_half_z4m8 hε (by
    have : 0 < Real.log x := by linarith
    calc (1 : ℝ) = Real.exp 0 := by simp
      _ < Real.exp (Real.log x) := Real.exp_lt_exp.mpr (by linarith)
      _ = x := Real.exp_log hx0)
  have hlog_exp : Real.log (Y ^ (upperC1 ε / 2)) = (upperC1 ε / 2) * Real.log Y :=
    Real.log_rpow hYpos _
  have hlogxpos : 0 < Real.log x := by linarith
  have hge25 : (25 : ℝ) ≤ (upperC1 ε / 2) * Real.log Y := by
    have h1a : (1 / 20 : ℝ) * (Real.log x / 2) ≤
        (upperC1 ε / 2) * (Real.log x / 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h1b : (upperC1 ε / 2) * (Real.log x / 2) ≤ (upperC1 ε / 2) * Real.log Y := by
      exact mul_le_mul_of_nonneg_left (by simpa [hYdef] using hlogY) (by linarith)
    have h2 : (25 : ℝ) ≤ (1 / 20 : ℝ) * (Real.log x / 2) := by linarith
    linarith
  have hexp : (4 : ℝ) ≤ Real.exp ((upperC1 ε / 2) * Real.log Y) := by
    calc (4 : ℝ) ≤ 1 + 25 := by norm_num
      _ ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
      _ ≤ Real.exp ((upperC1 ε / 2) * Real.log Y) := Real.exp_le_exp.mpr hge25
  have hYpowpos : 0 < Y ^ (upperC1 ε / 2) := Real.rpow_pos_of_pos hYpos _
  rw [← hlog_exp, Real.exp_log hYpowpos] at hexp
  exact hexp

/-- `1/δ ≤ Y^(upperC1 ε)/4` for large `x`. PROVED. -/
theorem inv_delta_le_Pmin_quarter_z4m8 {ε x A L δ Y : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 < x) (hL : L = Real.log x)
    (hYdef : Y = x ^ ((11 : ℝ) / 20 + ε)) (hA : 0 < A)
    (hδdef : δ = L ^ (-(A + 20))) (hL1000 : 1000 ≤ L)
    (hLbig : (400 * (A + 20)) ^ 2 ≤ L) :
    1 / δ ≤ Y ^ upperC1 ε / 4 := by
  have hx0 : 0 < x := by linarith
  have hinv := inv_delta_le_Y_pow_c1_half_z4m8 hε hε8 hx hL hYdef hA hδdef hL1000 hLbig
  have h4 := four_le_rpow_c1_half_z4m8 hε hε8 hx0 (by linarith)
  set t : ℝ := Y ^ (upperC1 ε / 2) with htdef
  have hYpos : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have htpos : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos hYpos _
  have ht2 : t ^ 2 = Y ^ upperC1 ε := by
    rw [htdef, sq, ← Real.rpow_add hYpos]
    congr 1
    ring
  have h4t : (4 : ℝ) ≤ t := by rw [htdef]; simpa [hYdef] using h4
  have hquad : t ≤ t ^ 2 / 4 := by nlinarith [h4t, htpos]
  rw [← ht2]
  exact le_trans hinv hquad

/-- A subset of positive integers at most `X ≤ x` has reciprocal sum at most `2 log x`. PROVED. -/
theorem harmonic_subset_le_two_log_z4m8 {S : Finset ℕ} {x X : ℝ}
    (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x) (hX : 0 ≤ X) (hXx : X ≤ x)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ X) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log x := by
  by_cases hSempty : S = ∅
  · subst hSempty
    simp
    linarith
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
    rcases hne with ⟨n0, hn0⟩
    have hX1 : 1 ≤ X := le_trans (by exact_mod_cast (hS n0 hn0).1) (hS n0 hn0).2
    have hsub : S ⊆ Finset.Icc 1 ⌊X⌋₊ := by
      intro n hn
      rcases hS n hn with ⟨hn1, hnX⟩
      exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hnX⟩
    have hle1 : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro n hn hns; positivity
    have hfloorX_nat : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1)
    have hfloorX : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfloorX_nat
    have hfloor_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by linarith
    have hlogX : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log x := by
      apply Real.log_le_log hfloor_pos
      exact le_trans (Nat.floor_le hX) hXx
    have hbound := harmonic_floor_le_log_add_one_z4m8 (x := X) (by linarith)
    have hcast : Real.log X ≤ Real.log x := by
      apply Real.log_le_log (by linarith)
      exact hXx
    linarith


/-- The grid cells of a fixed `Y,N` are disjoint: a prime is in at most one cell. PROVED. -/
theorem cell_mem_unique_z4m8 {Y : ℝ} {N : ℕ} (hY : 1 < Y) (hN : 0 < N)
    {p j j' : ℕ}
    (hp : p ∈ (Finset.range (⌊Y ^ (((j : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Y ^ ((j : ℝ) / (N : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (N : ℝ))))
    (hp' : p ∈ (Finset.range (⌊Y ^ (((j' : ℝ) + 1) / (N : ℝ))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Y ^ ((j' : ℝ) / (N : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ Y ^ (((j' : ℝ) + 1) / (N : ℝ)))) :
    j = j' := by
  have hY0 : 0 < Y := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 := (Finset.mem_filter.mp hp).2
  have h2 := (Finset.mem_filter.mp hp').2
  have hlt1 := h1.2.1
  have hle1 := h1.2.2
  have hlt2 := h2.2.1
  have hle2 := h2.2.2
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have hexp : ((j : ℝ) + 1) / (N : ℝ) ≤ (j' : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      have : j + 1 ≤ j' := by omega
      exact_mod_cast this
    have hpow : Y ^ (((j : ℝ) + 1) / (N : ℝ)) ≤ Y ^ ((j' : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY.le hexp
    linarith
  · exact heq
  · have hexp : ((j' : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      have : j' + 1 ≤ j := by omega
      exact_mod_cast this
    have hpow : Y ^ (((j' : ℝ) + 1) / (N : ℝ)) ≤ Y ^ ((j : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY.le hexp
    linarith

/-- The difference of two complex cardinalities is bounded by the cardinalities of the two
set differences. PROVED. -/
theorem card_sub_complex_le_z4m8 {α : Type*} [DecidableEq α] (X Y : Finset α) :
    ‖(((X.card : ℕ) : ℂ) - ((Y.card : ℕ) : ℂ))‖ ≤
      ((((X \ Y).card : ℕ) : ℝ) + (((Y \ X).card : ℕ) : ℝ)) := by
  have hX : (X.card : ℕ) = (X \ Y).card + (X ∩ Y).card := by
    have := Finset.card_sdiff_add_card_inter X Y
    omega
  have hY : (Y.card : ℕ) = (Y \ X).card + (X ∩ Y).card := by
    have := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at this
    omega
  have heq : (((X.card : ℕ) : ℂ) - ((Y.card : ℕ) : ℂ)) =
      ((((X \ Y).card : ℕ) : ℂ) - (((Y \ X).card : ℕ) : ℂ)) := by
    rw [hX, hY]
    push_cast
    ring
  rw [heq]
  have htri := norm_sub_le ((((X \ Y).card : ℕ) : ℂ)) ((((Y \ X).card : ℕ) : ℂ))
  rw [Complex.norm_natCast, Complex.norm_natCast] at htri
  exact htri


end LeanLab.BHP1997.DecompC165d
