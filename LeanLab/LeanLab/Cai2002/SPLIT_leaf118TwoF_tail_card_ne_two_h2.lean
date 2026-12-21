import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two_h1

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

section ApproxPrelude

lemma l118tnA_filter_d_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p) = {d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩ <;> omega
  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), le_rfl⟩

lemma l118tnA_filter_d_lt (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => d < p) = ∅ := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hp | hp | hp | hp, hlt⟩ <;> omega

lemma l118tnA_filter_c_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => c ≤ p) = {c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩
    · omega
    · omega
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), le_rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

lemma l118tnA_filter_b_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p) = {b, c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩
    · omega
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), le_rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

lemma l118tnA_filter_b_lt (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => b < p) = {c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hlt⟩
    · omega
    · omega
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

lemma l118tnA_filter_a_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => a ≤ p) = {a, b, c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle⟩
    exact hp
  · intro hp
    refine ⟨hp, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl <;> omega

lemma l118tnA_card_four_card (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  rw [Finset.card_eq_four]
  exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

lemma l118tnA_card_three_card (b c d : ℕ) (hbc : b < c) (hcd : c < d) :
    ({b, c, d} : Finset ℕ).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨b, c, d, by omega, by omega, by omega, rfl⟩

lemma l118tnA_card_two_card (c d : ℕ) (hcd : c < d) :
    ({c, d} : Finset ℕ).card = 2 := by
  rw [Finset.card_eq_two]
  exact ⟨c, d, by omega, rfl⟩

lemma l118tnA_rosserUpper118TwoI_card_four (D : ℝ) (a b c d : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ↔
      (d : ℝ) ^ 3 < D ∧ (b : ℝ) ^ 3 * (c : ℝ) * (d : ℝ) < D := by
  have f1 := l118tnA_filter_d_le a b c d hab hbc hcd
  have f2 := l118tnA_filter_d_lt a b c d hab hbc hcd
  have f3 := l118tnA_filter_c_le a b c d hab hbc hcd
  have f4 := l118tnA_filter_b_le a b c d hab hbc hcd
  have f5 := l118tnA_filter_b_lt a b c d hab hbc hcd
  have f6 := l118tnA_filter_a_le a b c d hab hbc hcd
  have hcard4 := l118tnA_card_four_card a b c d hab hbc hcd
  unfold rosserUpper118TwoI
  constructor
  · intro h
    constructor
    · have hmem : d ∈ ({a, b, c, d} : Finset ℕ) := by simp
      have hcard : (({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p)).card = 1 := by
        rw [f1]; simp
      have hodd : Odd (({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p)).card := by
        rw [hcard]; exact odd_one
      have hc := h d hmem hodd
      rw [f2] at hc
      simpa using hc
    · have hmem : b ∈ ({a, b, c, d} : Finset ℕ) := by simp
      have hcard : (({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p)).card = 3 := by
        rw [f4, l118tnA_card_three_card b c d hbc hcd]
      have hodd : Odd (({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p)).card := by
        rw [hcard]; decide
      have hc := h b hmem hodd
      rw [f5] at hc
      have hprod : ((∏ p ∈ ({c, d} : Finset ℕ), p : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := by
        rw [Finset.prod_pair hcd.ne]
        push_cast
        ring
      rw [hprod] at hc
      linarith
  · rintro ⟨hd3, hb3⟩ r hr hodd
    rcases (by simpa using hr : r = a ∨ r = b ∨ r = c ∨ r = d) with h1 | h1 | h1 | h1
    · subst r
      rw [f6, hcard4] at hodd
      exact absurd hodd (by decide)
    · subst r
      rw [f5]
      have hprod : ((∏ p ∈ ({c, d} : Finset ℕ), p : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := by
        rw [Finset.prod_pair hcd.ne]
        push_cast
        ring
      rw [hprod]
      linarith
    · subst r
      rw [f3] at hodd
      rw [l118tnA_card_two_card c d hcd] at hodd
      exact absurd hodd (by decide)
    · subst r
      rw [f2]
      simpa using hd3

lemma l118tnA_prod_card_four_cast (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp; omega
  have hc : c ∉ ({d} : Finset ℕ) := by simp; omega
  have hT : ({a, b, c, d} : Finset ℕ) = insert a (insert b (insert c {d})) := rfl
  rw [hT]
  push_cast
  rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_insert hc, Finset.prod_singleton]
  ring

lemma l118tnA_window_sum_le {K : ℝ} (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz' : z' ≤ Real.sqrt D) :
    ∑ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), g p
      ≤ Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w) := by
  set S := PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') with hS
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : 0 < Real.log z' := Real.log_pos (by linarith)
  have hrat : 0 < Real.log z' / Real.log w := div_pos hzlog hwlog
  have h1K : 0 < 1 + K / Real.log w := by positivity
  have hpos : ∀ p ∈ S, 0 < 1 - g p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have := hg p hp'.1
    linarith
  have hpoint : ∀ p ∈ S, g p ≤ -Real.log (1 - g p) := by
    intro p hp
    have h := Real.log_le_sub_one_of_pos (hpos p hp)
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - g p) := Finset.prod_pos hpos
  calc ∑ p ∈ S, g p
      ≤ ∑ p ∈ S, (-Real.log (1 - g p)) := Finset.sum_le_sum hpoint
    _ = -∑ p ∈ S, Real.log (1 - g p) := by rw [Finset.sum_neg_distrib]
    _ = -Real.log (∏ p ∈ S, (1 - g p)) := by rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    _ = Real.log ((∏ p ∈ S, (1 - g p))⁻¹) := by rw [Real.log_inv]
    _ = Real.log (∏ p ∈ S, (1 - g p)⁻¹) := by rw [Finset.prod_inv_distrib]
    _ ≤ Real.log (Real.log z' / Real.log w * (1 + K / Real.log w)) :=
        Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp)))
          (hA w z' hw hwz hz')
    _ = Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w) := by
        rw [Real.log_mul hrat.ne' h1K.ne']

lemma l118tnA_one_sub_g_inv_le_two_mul {K D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {p : ℕ} (hp : p ∈ PP) (hp2 : 2 ≤ p) (hpD : 2 * (p : ℝ) ≤ Real.sqrt D) :
    (1 - g p)⁻¹ ≤ (Real.log (2 * (p : ℝ)) / Real.log p) * (1 + K / Real.log p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hw : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
  have hlt : (p:ℝ) < 2 * (p:ℝ) := by linarith
  have h := hA (p:ℝ) (2*(p:ℝ)) hw hlt hpD
  have hpS : p ∈ PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)) := by
    simp only [Finset.mem_filter]
    exact ⟨hp, le_rfl, hlt⟩
  have hprod_ge : (1 - g p)⁻¹ ≤
      ∏ x ∈ PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)), (1 - g x)⁻¹ := by
    rw [← Finset.mul_prod_erase (PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)))
      (fun x => (1 - g x)⁻¹) hpS]
    have h1 : 1 ≤ ∏ x ∈ (PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ))).erase p,
        (1 - g x)⁻¹ := by
      apply Finset.one_le_prod₀
      intro x hx
      have hxS := Finset.mem_of_mem_erase hx
      have hgx := hg x (Finset.mem_filter.mp hxS).1
      have hxpos : 0 < 1 - g x := by linarith
      exact (one_le_inv₀ hxpos).mpr (by linarith)
    calc (1 - g p)⁻¹ = (1 - g p)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by have h := hg p hp; linarith))
  exact hprod_ge.trans h

lemma l118tnA_g_div_one_sub_g_le {K D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {p : ℕ} (hp : p ∈ PP) (hp2 : 2 ≤ p) (hpD : 2 * (p : ℝ) ≤ Real.sqrt D) :
    g p / (1 - g p) ≤ Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
  have h := l118tnA_one_sub_g_inv_le_two_mul hg hA hp hp2 hpD
  have hg' := hg p hp
  have hpos : 0 < 1 - g p := by linarith
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have heq : g p / (1 - g p) = (1 - g p)⁻¹ - 1 := by
    field_simp
    ring
  have hlog2p : Real.log (2 * (p:ℝ)) = Real.log 2 + Real.log p :=
    Real.log_mul (by norm_num) (by positivity)
  rw [heq]
  calc (1 - g p)⁻¹ - 1
      ≤ (Real.log (2 * (p:ℝ)) / Real.log p) * (1 + K / Real.log p) - 1 := by linarith
    _ = Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
        rw [hlog2p]
        field_simp [hlogp.ne']
        ring

lemma l118tnA_x_window_sum_le {K D : ℝ} (hK : 0 < K) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz' : 2 * z' ≤ Real.sqrt D) :
    ∑ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), g p / (1 - g p)
      ≤ (Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w)) *
          (1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2)) := by
  set S := PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') with hS
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  set B : ℝ := (Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2 with hB
  have hxle : ∀ p ∈ S, g p / (1 - g p) ≤ B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hg' := hg p hp'.1
    have hwle : w ≤ (p : ℝ) := hp'.2.1
    have hp2 : 2 ≤ p := by exact_mod_cast (le_trans hw hwle)
    have hpD : 2 * (p : ℝ) ≤ Real.sqrt D := by linarith [hp'.2.2]
    have hx := l118tnA_g_div_one_sub_g_le hg hA hp'.1 hp2 hpD
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlogw_le : Real.log w ≤ Real.log p := Real.log_le_log (by linarith) hwle
    have hx' : Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2
        = (Real.log 2 + K) / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
      field_simp [hlogp.ne']
    rw [hx'] at hx
    have h1 : (Real.log 2 + K) / Real.log p ≤ (Real.log 2 + K) / Real.log w :=
      div_le_div_of_nonneg_left (by positivity) hwlog hlogw_le
    have h2 : (Real.log 2 * K) / (Real.log p) ^ 2 ≤ (Real.log 2 * K) / (Real.log w) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rw [hB]
    linarith
  have hxb : ∀ p ∈ S, g p / (1 - g p) ≤ g p * (1 + B) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hg' := hg p hp'.1
    have hpos : 0 < 1 - g p := by linarith
    have hxg : g p / (1 - g p) = g p + g p * (g p / (1 - g p)) := by
      field_simp; ring
    have h := mul_le_mul_of_nonneg_left (hxle p hp) hg'.1
    nlinarith [hxg, h]
  calc ∑ p ∈ S, g p / (1 - g p)
      ≤ ∑ p ∈ S, g p * (1 + B) := Finset.sum_le_sum hxb
    _ = (1 + B) * ∑ p ∈ S, g p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
    _ ≤ (1 + B) * (Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w)) := by
        apply mul_le_mul_of_nonneg_left (l118tnA_window_sum_le hK hg hA hw hwz (by linarith)) (by positivity)
    _ = _ := by rw [hB]; ring


lemma l118tnA_inv_V_rpow_window_le {K D t : ℝ} (hK : 0 < K) (hD : 1 < D) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (ht0 : 0 < t) (ht2 : 2 ≤ D ^ t) (ht : t < 1 / 2) :
    (∏ p ∈ PP.filter (fun p : ℕ => D ^ t ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D), (1 - g p))⁻¹
      ≤ (1 / (2 * t)) * (1 + K / (t * Real.log D)) := by
  have hD0 : (0:ℝ) < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hD
  have hlogDt : Real.log (D ^ t) = t * Real.log D := Real.log_rpow hD0 t
  have hlt : D ^ t < Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_lt_rpow_left_iff hD).mpr (by linarith)
  have h := hA (D ^ t) (Real.sqrt D) ht2 hlt le_rfl
  have hsqrt : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD0.le
  rw [hlogDt, hsqrt] at h
  rw [← Finset.prod_inv_distrib]
  refine h.trans (le_of_eq ?_)
  have htpos : 0 < t * Real.log D := by positivity
  field_simp [htpos.ne', ht0.ne']


open MeasureTheory

lemma l118tnA_card_four_sorted (T : Finset ℕ) (hT : T.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ T = {a, b, c, d} := by
  let e := T.orderEmbOfFin hT
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono h01, e.strictMono h12, e.strictMono h23, ?_⟩
  ext x
  constructor
  · intro hx
    have hxr : x ∈ Set.range e := by
      change x ∈ Set.range (T.orderEmbOfFin hT)
      rw [T.range_orderEmbOfFin hT]
      exact hx
    obtain ⟨i, rfl⟩ := hxr
    fin_cases i <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact T.orderEmbOfFin_mem hT _
lemma l118tnA_prod_card_four_weights (g : ℕ → ℝ) (a b c d : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) = g a * g b * g c * g d := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp; omega
  have hc : c ∉ ({d} : Finset ℕ) := by simp [hcd.ne]
  rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_insert hc,
    Finset.prod_singleton]
  ring
lemma l118tnA_sorted_four_set_inj {a b c d a' b' c' d' : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (hset : ({a, b, c, d} : Finset ℕ) = {a', b', c', d'}) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have ha1 : a ∈ ({a', b', c', d'} : Finset ℕ) := by rw [← hset]; simp
  have ha2 : a' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
  have ha : a = a' := by
    omega
  subst a'
  have hb1 : b ∈ ({a, b', c', d'} : Finset ℕ) := by rw [← hset]; simp
  have hb2 : b' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 hb2
  have hb : b = b' := by
    omega
  subst b'
  have hc1 : c ∈ ({a, b, c', d'} : Finset ℕ) := by rw [← hset]; simp
  have hc2 : c' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
  have hc : c = c' := by
    omega
  subst c'
  have hd1 : d ∈ ({a, b, c, d'} : Finset ℕ) := by rw [← hset]; simp
  have hd2 : d' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
  have hd : d = d' := by
    omega
  subst d'
  exact ⟨rfl, rfl, rfl, rfl⟩
open Classical in
lemma l118tnA_card_four_chain_sum (D : ℝ) (q : ℕ) (PP : Finset ℕ) (g : ℕ → ℝ)
    (Q : Finset ℕ → Prop) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
        ∏ p ∈ T, g p =
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
          ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0 := by
  classical
  let Qbox := (PP.filter (fun p => q < p)) ×ˢ (PP ×ˢ (PP ×ˢ PP))
  have hbij :
      (∑ x ∈ Qbox.filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
          rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
            (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2}),
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p) =
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
        ∏ p ∈ T, g p := by
    apply Finset.sum_bij
      (fun x _ => ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ))
    · intro x hx
      have hxQ := (Finset.mem_filter.mp hx).1
      have hxR := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_product.mp hxQ with ⟨ha, hrest⟩
      rcases Finset.mem_product.mp hrest with ⟨hb, hrest⟩
      rcases Finset.mem_product.mp hrest with ⟨hc, hd⟩
      rcases hxR with ⟨hab, hbc, hcd, hross, hle, hQ⟩
      have hbS : x.2.1 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hb, lt_trans (Finset.mem_filter.mp ha).2 hab⟩
      have hcS : x.2.2.1 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hc, lt_trans (lt_trans (Finset.mem_filter.mp ha).2 hab) hbc⟩
      have hdS : x.2.2.2 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hd, lt_trans (lt_trans (lt_trans (Finset.mem_filter.mp ha).2 hab) hbc) hcd⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ⟨hross, ?_, hle⟩, ?_, l118tnA_card_four_card _ _ _ _ hab hbc hcd, hQ⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ha
        · exact hbS
        · exact hcS
        · exact hdS
      · rw [l118tnA_card_four_card _ _ _ _ hab hbc hcd]
        decide
      · simp
    · intro x hx y hy heq
      rcases x with ⟨a, b, c, d⟩
      rcases y with ⟨a', b', c', d'⟩
      have hxR := (Finset.mem_filter.mp hx).2
      have hyR := (Finset.mem_filter.mp hy).2
      rcases hxR with ⟨hab, hbc, hcd, _, _, _⟩
      rcases hyR with ⟨hab', hbc', hcd', _, _, _⟩
      have h := l118tnA_sorted_four_set_inj hab hbc hcd hab' hbc' hcd' heq
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hsub, hconds⟩
      have hsub' := Finset.mem_powerset.mp hsub
      have hross := hconds.1.1
      have hle := hconds.1.2.2
      have hQ := hconds.2.2.2
      have hcard4 := hconds.2.2.1
      obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := l118tnA_card_four_sorted T hcard4
      have ha : a ∈ PP.filter (fun p => q < p) := hsub' (by simp)
      have hb : b ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      have hc : c ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      have hd : d ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      refine ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · apply Finset.mem_product.mpr
        refine ⟨ha, Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨hc, hd⟩⟩⟩
      · exact ⟨hab, hbc, hcd, hross, hle, hQ⟩
    · intro x hx
      rfl
  change _ = ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP, _
  calc
    _ = ∑ x ∈ Qbox.filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
        rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
          (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2}),
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p := hbij.symm
    _ = ∑ x ∈ Qbox, if x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
        rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
          (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2} then
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p else 0 := by
      rw [Finset.sum_filter]
    _ = _ := by simp only [Qbox, Finset.sum_product]
open Classical in
lemma l118tnA_chain_sum_le_normalized (D : ℝ) (PP : Finset ℕ)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (g : ℕ → ℝ) (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (Q : Finset ℕ → Prop) :
    let x : ℕ → ℝ := fun p => g p / (1 - g p)
    let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
    ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
          ∏ p ∈ T, g p ≤
      (∏ p ∈ PP, (1 - g p)) *
        ∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
              x a * x b * x c * x d else 0 := by
  dsimp only
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let V : ℝ := ∏ p ∈ PP, (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  change _ ≤ V * ∑ q ∈ PP, x q * (W q)⁻¹ *
    ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP, _
  have hx : ∀ p ∈ PP, 0 ≤ x p ∧ g p ≤ x p := by
    intro p hp
    have hgp := hg p hp
    have hpos : 0 < 1 - g p := by linarith
    have hx0 : 0 ≤ x p := div_nonneg hgp.1 hpos.le
    have hid : x p = g p + g p * x p := by dsimp [x]; field_simp; ring
    refine ⟨hx0, ?_⟩
    nlinarith [mul_nonneg hgp.1 hx0]
  have hWpos : ∀ q : ℕ, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := (hg p (Finset.mem_filter.mp hp).1).2
      linarith)
  have hsplit : ∀ q : ℕ, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * W q = V := by
    intro q
    have h := Finset.prod_filter_mul_prod_filter_not PP (fun p => p < q) (fun p => 1 - g p)
    simpa only [W, V, not_lt] using h
  have hrewrite :
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
          ∏ p ∈ T, g p) =
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
              D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
            ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [l118tnA_card_four_chain_sum D q PP g Q]
  rw [hrewrite]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let G := ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
    if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
      ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0
  let X := ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
    if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
      x a * x b * x c * x d else 0
  have hsub : ∀ {a b c d : ℕ}, a ∈ PP.filter (fun p => q < p) → b ∈ PP → c ∈ PP → d ∈ PP →
      ({a, b, c, d} : Finset ℕ) ⊆ PP := by
    intro a b c d ha hb hc hd p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Finset.mem_filter.mp ha).1
    · exact hb
    · exact hc
    · exact hd
  have hterm : ∀ {a b c d : ℕ}, a < b → b < c → c < d →
      a ∈ PP.filter (fun p => q < p) → b ∈ PP → c ∈ PP → d ∈ PP →
      0 ≤ (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) ∧
        (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) ≤ x a * x b * x c * x d ∧
        0 ≤ x a * x b * x c * x d := by
    intro a b c d hab hbc hcd ha hb hc hd
    have hT := hsub ha hb hc hd
    have hx4 : x a * x b * x c * x d = (∏ p ∈ ({a, b, c, d} : Finset ℕ), x p) :=
      (l118tnA_prod_card_four_weights x a b c d hab hbc hcd).symm
    refine ⟨Finset.prod_nonneg (fun p hp => (hg p (hT hp)).1), ?_, ?_⟩
    · rw [hx4]
      apply Finset.prod_le_prod₀
      · intro p hp
        exact (hg p (hT hp)).1
      · intro p hp
        exact (hx p (hT hp)).2
    · rw [hx4]
      exact Finset.prod_nonneg (fun p hp => (hx p (hT hp)).1)
  have hGX : G ≤ X ∧ 0 ≤ G ∧ 0 ≤ X := by
    have hle : G ≤ X := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro c hc
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).2.1
      · exact le_rfl
    have hG : 0 ≤ G := by
      apply Finset.sum_nonneg
      intro a ha
      apply Finset.sum_nonneg
      intro b hb
      apply Finset.sum_nonneg
      intro c hc
      apply Finset.sum_nonneg
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).1
      · exact le_rfl
    have hX : 0 ≤ X := by
      apply Finset.sum_nonneg
      intro a ha
      apply Finset.sum_nonneg
      intro b hb
      apply Finset.sum_nonneg
      intro c hc
      apply Finset.sum_nonneg
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).2.2
      · exact le_rfl
    exact ⟨hle, hG, hX⟩
  have hVq0 : 0 ≤ ∏ p ∈ PP.filter (fun p => p < q), (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith)
  calc
    _ ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q * G := by
      have h1 : (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q :=
        mul_le_mul_of_nonneg_left (hx q hq).2 hVq0
      exact mul_le_mul h1 le_rfl hGX.2.1 (mul_nonneg hVq0 (hx q hq).1)
    _ ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q * X :=
      mul_le_mul_of_nonneg_left hGX.1 (mul_nonneg hVq0 (hx q hq).1)
    _ = V * (x q * (W q)⁻¹ * X) := by
      rw [← hsplit q]
      field_simp [(hWpos q).ne']
lemma l118tnA_inv_window_log_div_le {K D : ℝ} (hK : 0 < K) (hD : 1 < D)
    {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {q : ℕ} (hq : q ∈ PP) :
    (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p))⁻¹ ≤
      (1 / (2 * (Real.log q / Real.log D))) *
        (1 + K / ((Real.log q / Real.log D) * Real.log D)) := by
  have hpq := hPP q hq
  have hq2 : 2 ≤ q := hpq.1.two_le
  have hq0 : (0 : ℝ) < q := by positivity
  have hD0 : (0 : ℝ) < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set t : ℝ := Real.log q / Real.log D with htdef
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hDt : D ^ t = (q : ℝ) := by
    rw [htdef, Real.rpow_def_of_pos hD0]
    have hc : Real.log D * (Real.log q / Real.log D) = Real.log q := by field_simp
    rw [hc, Real.exp_log hq0]
  have ht2 : 2 ≤ D ^ t := by
    rw [hDt]
    exact_mod_cast hq2
  have ht : t < 1 / 2 := by
    have hlt : Real.log q < Real.log (Real.sqrt D) := Real.log_lt_log hq0 hpq.2
    rw [Real.log_sqrt hD0.le] at hlt
    have hdiv := (div_lt_div_of_pos_right hlt hlogD)
    calc t = Real.log q / Real.log D := htdef
      _ < (Real.log D / 2) / Real.log D := hdiv
      _ = 1 / 2 := by field_simp
  have h := l118tnA_inv_V_rpow_window_le hK hD hg hA ht0 ht2 ht
  have hfilter : PP.filter (fun p : ℕ => D ^ t ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) =
      PP.filter (fun p => q ≤ p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      refine ⟨hp, ?_⟩
      rw [hDt] at hlo
      exact_mod_cast hlo
    · rintro ⟨hp, hqp⟩
      refine ⟨hp, ?_, (hPP p hp).2⟩
      rw [hDt]
      exact_mod_cast hqp
  rw [hfilter] at h
  exact h
section ApproxBin
lemma l118tnA_two_mul_rpow_third_le_sqrt {D : ℝ} (hD : 64 ≤ D) :
    2 * D ^ (1 / 3 : ℝ) ≤ Real.sqrt D := by
  have hD0 : 0 < D := by linarith
  have h4 : (4 : ℝ) ≤ D ^ (1 / 3 : ℝ) := by
    have h64 : ((64 : ℝ)) ^ (1 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hD (by norm_num)
    have heq : ((64 : ℝ)) ^ (1 / 3 : ℝ) = 4 := by
      have h1 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hpow : (D ^ (1 / 3 : ℝ)) ^ 2 = D ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h16 : (16 : ℝ) ≤ (D ^ (1 / 3 : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 2
    norm_num at this ⊢
    linarith
  have hcube : (D ^ (1 / 3 : ℝ)) ^ 3 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hsq : (2 * D ^ (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD0.le, mul_pow]
    have hx0 : 0 ≤ D ^ (1 / 3 : ℝ) := Real.rpow_nonneg hD0.le _
    have hx2 : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := by
      nlinarith [h4, sq_nonneg (D ^ (1 / 3 : ℝ))]
    have : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ D := by
      calc 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := hx2
        _ = (D ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = D := hcube
    norm_num
    linarith
  nlinarith [hsq, hD0, Real.sqrt_nonneg D, Real.rpow_nonneg hD0.le (1/3:ℝ)]
lemma l118tnA_bin_mass_le {K D ρ ηb : ℝ} (hK : 0 < K) (hD : (2:ℝ) ^ 45 ≤ D) (hρ : 1 < ρ)
    (hηb : 0 < ηb) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (k : ℕ) (hb : (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ 1 / 3)
    (hsmall : (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ) :
    ∑ p ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / Real.log D ∧
        Real.log p / Real.log D < (1 / 45 : ℝ) * ρ ^ (k + 1)),
      g p / (1 - g p) ≤ (1 + ηb) * Real.log ρ := by
  have hD0 : 0 < D := by positivity
  have hD1 : 1 < D := by
    have : (2:ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hD64 : (64:ℝ) ≤ D := by
    have : (2:ℝ)^45 ≥ 64 := by norm_num
    linarith
  have hL : 0 < Real.log D := Real.log_pos hD1
  set a : ℝ := (1 / 45) * ρ ^ k with hadef
  set b : ℝ := (1 / 45) * ρ ^ (k + 1) with hbdef
  have hρpos : 0 < ρ := by linarith
  have hρk : 0 < ρ ^ k := pow_pos hρpos k
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hab : a < b := by
    rw [hadef, hbdef, pow_succ]
    have h1 : (1/45:ℝ) * ρ ^ k > 0 := by positivity
    nlinarith [hρk, hρpos]
  have ha_ge : (1 : ℝ) / 45 ≤ a := by
    rw [hadef]
    have h1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρ.le
    nlinarith [h1]
  set w : ℝ := D ^ a with hwdef
  set z' : ℝ := D ^ b with hzdef
  have hwpos : 0 < w := Real.rpow_pos_of_pos hD0 a
  have hzpos : 0 < z' := Real.rpow_pos_of_pos hD0 b
  have hlogw : Real.log w = a * Real.log D := Real.log_rpow hD0 a
  have hlogz : Real.log z' = b * Real.log D := Real.log_rpow hD0 b
  have hw2 : 2 ≤ w := by
    rw [hwdef]
    have h1 : D ^ ((1 : ℝ) / 45) ≤ D ^ a :=
      Real.rpow_le_rpow_of_exponent_le hD1.le ha_ge
    have h2 : (2 : ℝ) ≤ D ^ ((1 : ℝ) / 45) := by
      have hbase : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) ≤ D ^ ((1:ℝ)/45) :=
        Real.rpow_le_rpow (by positivity) hD (by norm_num)
      have heq : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) = 2 := by
        rw [← Real.rpow_natCast (2:ℝ) 45, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      linarith
    linarith
  have hwlt : w < z' := by
    rw [hwdef, hzdef]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1 hab
  have hzle : 2 * z' ≤ Real.sqrt D := by
    have hb13 : b ≤ 1 / 3 := by rw [hbdef]; exact hb
    have h1 : z' ≤ D ^ (1 / 3 : ℝ) := by
      rw [hzdef]
      exact Real.rpow_le_rpow_of_exponent_le hD1.le hb13
    have h2 := l118tnA_two_mul_rpow_third_le_sqrt hD64
    linarith
  have hfilter : PP.filter (fun p : ℕ => a ≤ Real.log p / Real.log D ∧
      Real.log p / Real.log D < b) =
      PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw]
        have := (le_div_iff₀ hL).mp hlo
        linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz]
        have := (div_lt_iff₀ hL).mp hhi
        linarith
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw] at hlo
        rw [le_div_iff₀ hL]; linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz] at hhi
        rw [div_lt_iff₀ hL]; linarith
  rw [hfilter]
  have hratio : Real.log z' / Real.log w = ρ := by
    rw [hlogw, hlogz]
    have h1 : a = (1 / 45) * ρ ^ k := hadef
    have h2 : b = (1 / 45) * ρ ^ (k + 1) := hbdef
    rw [h1, h2]
    field_simp [hL.ne', hρk.ne']
    ring
  have h := l118tnA_x_window_sum_le hK hg hA hw2 hwlt hzle
  have hlogratio : Real.log (Real.log z' / Real.log w) = Real.log ρ := by rw [hratio]
  rw [hlogratio] at h
  have hlogw_ge : Real.log D / 45 ≤ Real.log w := by
    rw [hlogw]
    have : (1 / 45 : ℝ) ≤ a := ha_ge
    nlinarith
  have hBw : (Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2 ≤
      (Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 := by
    have h1 : (Real.log 2 + K) / Real.log w ≤ (Real.log 2 + K) / (Real.log D / 45) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogw_ge
    have hsq : (Real.log D / 45) ^ 2 ≤ (Real.log w) ^ 2 := by nlinarith
    have h2 : (Real.log 2 * K) / (Real.log w) ^ 2 ≤
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    linarith
  have hE : Real.log (1 + K / Real.log w) ≤ Real.log (1 + K / (Real.log D / 45)) := by
    apply Real.log_le_log
    · have : 0 < K / Real.log w := by
        have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
        positivity
      linarith
    · have h := div_le_div_of_nonneg_left hK.le (by positivity : 0 < Real.log D / 45) hlogw_ge
      linarith
  have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
  have hBw0 : 0 ≤ 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) := by
    positivity
  have hsum : (Real.log ρ + Real.log (1 + K / Real.log w)) *
      (1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2)) ≤
      (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) := by
    have hlogρ0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ.le
    have hlogE0 : 0 ≤ Real.log (1 + K / Real.log w) := by
      apply Real.log_nonneg
      have : 0 < K / Real.log w := by positivity
      linarith
    have hsum1 : Real.log ρ + Real.log (1 + K / Real.log w) ≤
        Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by linarith
    have hsum1_0 : 0 ≤ Real.log ρ + Real.log (1 + K / Real.log w) := by linarith
    have hB2 : 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) ≤
        1 + ((Real.log 2 + K) / (Real.log D / 45) +
          (Real.log 2 * K) / (Real.log D / 45) ^ 2) := by linarith
    have hsum2_0 : 0 ≤ Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by
      have h2 : 0 ≤ Real.log (1 + K / (Real.log D / 45)) := by
        apply Real.log_nonneg
        have : 0 < K / (Real.log D / 45) := by positivity
        linarith
      linarith
    exact mul_le_mul hsum1 hB2 hBw0 hsum2_0
  have hsmall' : (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) ≤ (1 + ηb) * Real.log ρ := by
    simpa [mul_comm] using hsmall
  exact h.trans (hsum.trans hsmall')
end ApproxBin
lemma l118tnA_bin_mass_eventually {K ρ ηb : ℝ} (hK : 0 < K) (hρ : 1 < ρ) (hηb : 0 < ηb) :
    ∃ D0 : ℝ, (2 : ℝ) ^ 45 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      (1 + ((Real.log 2 + K) / (Real.log D / 45) + (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  set η : ℝ := min ηb 1 with hηdef
  have hη0 : 0 < η := lt_min hηb one_pos
  have hηb_le : η ≤ ηb := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  set s0 : ℝ := 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
    180 * K / (η * Real.log ρ) + 1 with hs0def
  have hs0pos : 0 < s0 := by rw [hs0def]; positivity
  refine ⟨max ((2 : ℝ) ^ 45) (Real.exp s0), le_max_left _ _, ?_⟩
  intro D hD
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_left _ _) hD
  have hD1 : 1 < D := by
    have h2 : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDs : s0 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos s0) (le_trans (le_max_right _ _) hD)
    rwa [Real.log_exp] at this
  set s : ℝ := Real.log D with hsdef
  have hDs' : 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
      180 * K / (η * Real.log ρ) + 1 ≤ s := by rwa [hs0def] at hDs
  have hp1 : 0 ≤ 180 * (Real.log 2 + K) / η := by positivity
  have hp2 : 0 ≤ 16200 * Real.log 2 * K / η := by positivity
  have hp3 : 0 ≤ 180 * K / (η * Real.log ρ) := by positivity
  have hs1 : 1 ≤ s := by linarith [hDs', hp1, hp2, hp3]
  have hs0 : 0 < s := by linarith [hDs', hp1, hp2, hp3]
  have hspos : 0 < s / 45 := by positivity
  have hB1 : (Real.log 2 + K) / (s / 45) ≤ η / 4 := by
    rw [div_le_iff₀ hspos]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp2, hp3] : 180 * (Real.log 2 + K) / η ≤ s)
    nlinarith [h]
  have hB2 : (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < (s / 45) ^ 2)]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp1, hp3] : 16200 * Real.log 2 * K / η ≤ s)
    have hsq : (s / 45) ^ 2 = s * s / 2025 := by ring
    rw [hsq]
    have hss : s ≤ s * s := by nlinarith [hs1]
    have hmul : η * s ≤ η * (s * s) := mul_le_mul_of_nonneg_left hss hη0.le
    nlinarith [h, hmul]
  have hBle : (Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 2 := by
    linarith
  have hE : Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
    have hle1 : Real.log (1 + K / (s / 45)) ≤ K / (s / 45) := by
      have hpos : 0 < 1 + K / (s / 45) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hk : K / (s / 45) ≤ η * Real.log ρ / 4 := by
      rw [div_le_iff₀ hspos]
      have h := (div_le_iff₀ (by positivity : 0 < η * Real.log ρ)).mp
        (by linarith [hDs', hp1, hp2] : 180 * K / (η * Real.log ρ) ≤ s)
      nlinarith [h, hη0, hlogρ]
    linarith
  have hE0 : 0 ≤ Real.log (1 + K / (s / 45)) := by
    apply Real.log_nonneg
    have : 0 < K / (s / 45) := by positivity
    linarith
  have hprod : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
      (Real.log ρ + Real.log (1 + K / (s / 45))) ≤ (1 + ηb) * Real.log ρ := by
    have hBe : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
        Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
      have h1 := mul_le_mul hBle hE hE0 (by positivity : 0 ≤ η / 2)
      nlinarith [h1, hη0, hη1, hlogρ]
    have hBρ : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        ≤ η * Real.log ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hBle hlogρ.le; linarith
    have hstep : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (s / 45))) =
        Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
          + Real.log (1 + K / (s / 45))
          + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
              Real.log (1 + K / (s / 45)) := by ring
    rw [hstep]
    have hsum : Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        + Real.log (1 + K / (s / 45))
        + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log (1 + K / (s / 45))
        ≤ (1 + η) * Real.log ρ := by linarith
    have hle : (1 + η) * Real.log ρ ≤ (1 + ηb) * Real.log ρ := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 1 + ηb) hlogρ.le
      linarith
    linarith
  simpa [hsdef] using hprod

end ApproxPrelude




lemma l118tnA_grid_scale_le {η0 ηb δ K L : ℝ}
    (hη0pos : 0 < η0) (hη0le : η0 ≤ 1 / 2) (hηbpos : 0 < ηb)
    (hηb2 : ηb ≤ η0 / 100) (hδ3 : δ ≤ η0 / 40) (hδ0 : 0 ≤ δ)
    (hKpos : 0 < K) (hLpos : 0 < L) (h45 : 45 * K / L ≤ ηb) :
    (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ) ≤ 1 + η0 := by
  have hb0 : 0 ≤ ηb := le_of_lt hηbpos
  have hb1 : ηb ≤ 1 := by linarith
  have h2 : ηb ^ 2 ≤ ηb := by nlinarith
  have h3 : ηb ^ 3 ≤ ηb := by
    calc ηb ^ 3 = ηb ^ 2 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h2 hb1 hb0 hb0
      _ = ηb := by ring
  have h4 : ηb ^ 4 ≤ ηb := by
    calc ηb ^ 4 = ηb ^ 3 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h3 hb1 hb0 hb0
      _ = ηb := by ring
  have h5 : ηb ^ 5 ≤ ηb := by
    calc ηb ^ 5 = ηb ^ 4 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h4 hb1 hb0 hb0
      _ = ηb := by ring
  have hpow5 : (1 + ηb) ^ 5 ≤ 1 + 31 * ηb := by
    have e : (1 + ηb) ^ 5 = 1 + 5 * ηb + 10 * ηb ^ 2 + 10 * ηb ^ 3 +
        5 * ηb ^ 4 + ηb ^ 5 := by ring
    nlinarith [e, h2, h3, h4, h5, hb0]
  have hx_le : 45 * K / L ≤ η0 / 100 := by linarith
  have hprod_le : (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) ≤
      (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := by
    gcongr <;> linarith
  have hfinal : (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) ≤ 1 + η0 := by
    nlinarith [hη0pos, hη0le, sq_nonneg η0, pow_nonneg (le_of_lt hη0pos) 3]
  calc (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ)
      ≤ (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) := by gcongr
    _ ≤ (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := hprod_le
    _ ≤ 1 + η0 := hfinal

lemma l118tnA_valid118_t_bounds (D : ℝ) (hD : 1 < D) {PP : Finset ℕ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    {q a b c d : ℕ} (hq : q ∈ PP) (ha : a ∈ PP) (hb : b ∈ PP)
    (hc : c ∈ PP) (hd : d ∈ PP)
    (hqa : q < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hross : rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ))
    (hle : D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3) :
    let L := Real.log D;
    (1 / 45 : ℝ) ≤ Real.log q / L ∧ Real.log q / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log a / L ∧ Real.log a / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log b / L ∧ Real.log b / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log c / L ∧ Real.log c / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log d / L ∧ Real.log d / L < 1 / 3 := by
  intro L
  have hL : 0 < L := Real.log_pos hD
  have hq0N : 0 < q := by
    have := (hPP q hq).1.two_le; omega
  have ha0N : 0 < a := by have := (hPP a ha).1.two_le; omega
  have hb0N : 0 < b := by have := (hPP b hb).1.two_le; omega
  have hc0N : 0 < c := by have := (hPP c hc).1.two_le; omega
  have hd0N : 0 < d := by have := (hPP d hd).1.two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0N
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha0N
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb0N
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc0N
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0N
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP q hq).1.two_le
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP a ha).1.two_le
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP b hb).1.two_le
  have hc1 : 1 < c := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP c hc).1.two_le
  have hd1 : 1 < d := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP d hd).1.two_le
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq1)
  have hloga : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha1)
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb1)
  have hlogc : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc1)
  have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd1)
  have hlt_qa : Real.log q < Real.log a := Real.log_lt_log hq0 (by exact_mod_cast hqa)
  have hlt_ab : Real.log a < Real.log b := Real.log_lt_log ha0 (by exact_mod_cast hab)
  have hlt_bc : Real.log b < Real.log c := Real.log_lt_log hb0 (by exact_mod_cast hbc)
  have hlt_cd : Real.log c < Real.log d := Real.log_lt_log hc0 (by exact_mod_cast hcd)
  have hR := (l118tnA_rosserUpper118TwoI_card_four D a b c d hab hbc hcd).mp hross
  have hd3 : (d : ℝ) ^ 3 < D := hR.1
  have hb3 : (b : ℝ) ^ 3 * (c : ℝ) * (d : ℝ) < D := hR.2
  have hlogd3 : 3 * Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (d : ℝ)^3) hd3
    rw [Real.log_pow] at h
    simpa [L, Nat.cast_ofNat] using h
  have hlogb3 : 3 * Real.log b + Real.log c + Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (b : ℝ)^3 * (c : ℝ) * (d : ℝ)) hb3
    have e : Real.log ((b : ℝ)^3 * (c : ℝ) * (d : ℝ)) =
        3 * Real.log b + Real.log c + Real.log d := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  rw [l118tnA_prod_card_four_cast a b c d hab hbc hcd] at hle
  have hlogs : L ≤ Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < D) hle
    have e : Real.log ((a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (q : ℝ)^3) =
        Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  set t1 : ℝ := Real.log d / L with ht1
  set t2 : ℝ := Real.log c / L with ht2
  set t3 : ℝ := Real.log b / L with ht3
  set t4 : ℝ := Real.log a / L with ht4
  set t5 : ℝ := Real.log q / L with ht5
  have ht5pos : 0 < t5 := by rw [ht5]; positivity
  have ht54 : t5 < t4 := by
    rw [ht5, ht4]; exact div_lt_div_of_pos_right hlt_qa hL
  have ht43 : t4 < t3 := by
    rw [ht4, ht3]; exact div_lt_div_of_pos_right hlt_ab hL
  have ht32 : t3 < t2 := by
    rw [ht3, ht2]; exact div_lt_div_of_pos_right hlt_bc hL
  have ht21 : t2 < t1 := by
    rw [ht2, ht1]; exact div_lt_div_of_pos_right hlt_cd hL
  have ht13 : 3 * t1 < 1 := by
    rw [ht1, mul_div_assoc', div_lt_one hL]; exact hlogd3
  have ht12 : t1 < 1 / 2 := by linarith
  have ht123 : t1 + t2 + 3 * t3 < 1 := by
    rw [ht1, ht2, ht3]
    have e : Real.log d / L + Real.log c / L + 3 * (Real.log b / L) =
        (3 * Real.log b + Real.log c + Real.log d) / L := by ring
    rw [e, div_lt_one hL]; exact hlogb3
  have htlower : 1 ≤ t1 + t2 + t3 + t4 + 3 * t5 := by
    rw [ht1, ht2, ht3, ht4, ht5]
    have e : Real.log d / L + Real.log c / L + Real.log b / L + Real.log a / L +
        3 * (Real.log q / L) =
        (Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q) / L := by ring
    rw [e, le_div_iff₀ hL]; simpa using hlogs
  have hcube := l118tnA_leaf118_region_mem_cube_weak
    ⟨ht5pos, ht54, ht43, ht32, ht21, ht12, ht13, ht123, htlower⟩
  rcases hcube with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h5a
  · exact h5b
  · exact h4a
  · exact h4b
  · exact h3a
  · exact h3b
  · exact h2a
  · exact h2b
  · exact h1a
  · exact h1b





end LeanLab.Cai2002

