/-
Split of the separated root correlation leaf into four subregimes.
The ordered root pair sum is split into its forward and backward orientations,
and the block length is split at the square root of the window height.
Each LEAF is one estimate; the assembly rebuilds the exact statement from the
four leaves. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Recut972_SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem separated_sum_eq_forward_add_backward (s : Finset ℕ) (D : ℕ) (z : ℕ → ℂ) :
    (∑ m ∈ s, ∑ r ∈ s with ¬(m ≤ r + D ∧ r ≤ m + D),
        (z m * (starRingEnd ℂ) (z r)).re) =
      (∑ m ∈ s, ∑ r ∈ s with m + D < r,
          (z m * (starRingEnd ℂ) (z r)).re) +
      (∑ m ∈ s, ∑ r ∈ s with r + D < m,
          (z m * (starRingEnd ℂ) (z r)).re) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hdisj : Disjoint (s.filter fun r : ℕ => m + D < r)
      (s.filter fun r : ℕ => r + D < m) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    omega
  have hunion : s.filter (fun r : ℕ => ¬(m ≤ r + D ∧ r ≤ m + D)) =
      s.filter (fun r : ℕ => m + D < r) ∪
      s.filter (fun r : ℕ => r + D < m) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hs, hsep⟩
      have hcases : m + D < r ∨ r + D < m := by omega
      rcases hcases with hf | hb
      · exact Or.inl ⟨hs, hf⟩
      · exact Or.inr ⟨hs, hb⟩
    · rintro (⟨hs, hf⟩ | ⟨hs, hb⟩)
      · exact ⟨hs, by omega⟩
      · exact ⟨hs, by omega⟩
  rw [hunion, Finset.sum_union hdisj]

/-- LEAF: forward orientation, low block length. On the lower block length
range H at most the square root of Y, the real correlation sum over ordered
root pairs with r farther than D above m is bounded by the required scale. -/
theorem leaf_separated_root_forward_low_H (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K → H ≤ Real.sqrt Y →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with m + D < r,
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: backward orientation, low block length. On the lower block length
range H at most the square root of Y, the real correlation sum over ordered
root pairs with r farther than D below m is bounded by the required scale. -/
theorem leaf_separated_root_backward_low_H (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K → H ≤ Real.sqrt Y →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with r + D < m,
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨B0, hB0, hF⟩ := leaf_separated_root_forward_low_H A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η, C, hη, hC, hF⟩ := hF B hB ε hεlo hεhi
  refine ⟨η, C, hη, hC, ?_⟩
  filter_upwards [hF] with X hF
  intro Y P K D H hHlo hHX hHY hH718 hHdisc hHθ hHK hHsqrt
  have hsymm :
      (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with r + D < m,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) =
      (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with m + D < r,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) := by
    apply Finset.sum_congr rfl
    intro n _
    let S := squareWindow Y
    let z : ℕ → ℂ := fun m => rootBandCoefficient X Y H K P n m
    have hterm : ∀ x y : ℕ,
        (z y * (starRingEnd ℂ) (z x)).re =
          (z x * (starRingEnd ℂ) (z y)).re := by
      intro x y
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ m ∈ S, ∑ r ∈ S with r + D < m,
        (z m * (starRingEnd ℂ) (z r)).re) =
      (∑ m ∈ S, ∑ r ∈ S with m + D < r,
        (z m * (starRingEnd ℂ) (z r)).re)
    calc
      (∑ m ∈ S, ∑ r ∈ S with r + D < m,
          (z m * (starRingEnd ℂ) (z r)).re)
          = ∑ m ∈ S, ∑ r ∈ S,
              if r + D < m then
                (z m * (starRingEnd ℂ) (z r)).re else 0 := by
            apply Finset.sum_congr rfl
            intro m _
            rw [Finset.sum_filter]
      _ = ∑ r ∈ S, ∑ m ∈ S,
              if r + D < m then
                (z m * (starRingEnd ℂ) (z r)).re else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ r ∈ S, ∑ m ∈ S with r + D < m,
              (z m * (starRingEnd ℂ) (z r)).re := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_filter]
      _ = ∑ r ∈ S, ∑ m ∈ S with r + D < m,
              (z r * (starRingEnd ℂ) (z m)).re := by
            apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr rfl
            intro m _
            exact hterm r m
  rw [hsymm]
  exact hF H hHlo hHX hHY hH718 hHdisc hHθ hHK hHsqrt

/-- LEAF: forward orientation, high block length. On the upper block length
range H strictly above the square root of Y and below K, the real correlation
sum over ordered root pairs with r farther than D above m is bounded by the
required scale. -/
theorem leaf_separated_root_forward_high_H (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K → Real.sqrt Y < H →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with m + D < r,
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: backward orientation, high block length. On the upper block length
range H strictly above the square root of Y and below K, the real correlation
sum over ordered root pairs with r farther than D below m is bounded by the
required scale. -/
theorem leaf_separated_root_backward_high_H (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K → Real.sqrt Y < H →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with r + D < m,
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly of the separated root correlation estimate from the four
orientation and block length leaves. The separated filtered sum is the sum
of the forward and backward orientation sums, and the block length either
lies at most at the square root of Y or strictly above it. -/
theorem leaf_separated_root_correlation_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨B0_fl, hB0_fl, hfl⟩ := leaf_separated_root_forward_low_H A hA
  obtain ⟨B0_bl, hB0_bl, hbl⟩ := leaf_separated_root_backward_low_H A hA
  obtain ⟨B0_fh, hB0_fh, hfh⟩ := leaf_separated_root_forward_high_H A hA
  obtain ⟨B0_bh, hB0_bh, hbh⟩ := leaf_separated_root_backward_high_H A hA
  let B0 := max (max (max B0_fl B0_bl) B0_fh) B0_bh
  have hB0 : 0 < B0 := by
    have h1 : 0 < max B0_fl B0_bl := lt_of_lt_of_le hB0_fl (le_max_left B0_fl B0_bl)
    have h2 : 0 < max (max B0_fl B0_bl) B0_fh :=
      lt_of_lt_of_le h1 (le_max_left (max B0_fl B0_bl) B0_fh)
    exact lt_of_lt_of_le h2 (le_max_left (max (max B0_fl B0_bl) B0_fh) B0_bh)
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  have hB_fl : B0_fl ≤ B :=
    le_trans (le_trans (le_trans (le_max_left B0_fl B0_bl)
      (le_max_left (max B0_fl B0_bl) B0_fh))
      (le_max_left (max (max B0_fl B0_bl) B0_fh) B0_bh)) hB
  have hB_bl : B0_bl ≤ B :=
    le_trans (le_trans (le_trans (le_max_right B0_fl B0_bl)
      (le_max_left (max B0_fl B0_bl) B0_fh))
      (le_max_left (max (max B0_fl B0_bl) B0_fh) B0_bh)) hB
  have hB_fh : B0_fh ≤ B :=
    le_trans (le_trans (le_max_right (max B0_fl B0_bl) B0_fh)
      (le_max_left (max (max B0_fl B0_bl) B0_fh) B0_bh)) hB
  have hB_bh : B0_bh ≤ B :=
    le_trans (le_max_right (max (max B0_fl B0_bl) B0_fh) B0_bh) hB
  obtain ⟨η_fl, C_fl, hη_fl, hC_fl, hleaf_fl⟩ := hfl B hB_fl ε hεlo hεhi
  obtain ⟨η_bl, C_bl, hη_bl, hC_bl, hleaf_bl⟩ := hbl B hB_bl ε hεlo hεhi
  obtain ⟨η_fh, C_fh, hη_fh, hC_fh, hleaf_fh⟩ := hfh B hB_fh ε hεlo hεhi
  obtain ⟨η_bh, C_bh, hη_bh, hC_bh, hleaf_bh⟩ := hbh B hB_bh ε hεlo hεhi
  let η1 := min η_fl η_bl
  let η2 := min η1 η_fh
  let η := min η2 η_bh
  have hη1pos : 0 < η1 := lt_min hη_fl hη_bl
  have hη2pos : 0 < η2 := lt_min hη1pos hη_fh
  have hηpos : 0 < η := lt_min hη2pos hη_bh
  have hη_le_2 : η ≤ η2 := min_le_left η2 η_bh
  have hη2_le_1 : η2 ≤ η1 := min_le_left η1 η_fh
  have hη1_le_fl : η1 ≤ η_fl := min_le_left η_fl η_bl
  have hη1_le_bl : η1 ≤ η_bl := min_le_right η_fl η_bl
  have hη_le_fl : η ≤ η_fl := le_trans (le_trans hη_le_2 hη2_le_1) hη1_le_fl
  have hη_le_bl : η ≤ η_bl := le_trans (le_trans hη_le_2 hη2_le_1) hη1_le_bl
  have hη_le_fh : η ≤ η_fh := le_trans hη_le_2 (min_le_right η1 η_fh)
  have hη_le_bh : η ≤ η_bh := min_le_right η2 η_bh
  let C := C_fl + C_bl + C_fh + C_bh
  have hCpos : 0 < C := by linarith [hC_fl, hC_bl, hC_fh, hC_bh]
  refine ⟨η, C, hηpos, hCpos, ?_⟩
  filter_upwards [hleaf_fl, hleaf_bl, hleaf_fh, hleaf_bh,
    eventually_ge_atTop (3 : ℝ)] with X hflX hblX hfhX hbhX hX3
  intro Y P K D H hHlo hHX hHY hH718 hHdisc hHθ hHK
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hY1 : 1 ≤ Y := by
    change 1 ≤ windowY X ε
    unfold windowY
    exact Real.one_le_rpow hX1 (by linarith)
  have hYpos : 0 < Y := by linarith
  have hHpos : 0 < H :=
    (Real.rpow_pos_of_pos hXpos (1 - ε)).trans hHlo
  have hLpowpos : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
  have hcoef : 0 ≤ H * Y / Real.log X ^ (3 * A) :=
    div_nonneg (mul_nonneg hHpos.le hYpos.le) hLpowpos.le
  have hbranch : ∀ Ci Cj : ℝ, Ci + Cj ≤ C →
      Ci * H * Y / Real.log X ^ (3 * A) +
        Cj * H * Y / Real.log X ^ (3 * A) ≤
          C * H * Y / Real.log X ^ (3 * A) := by
    intro Ci Cj hsum
    calc Ci * H * Y / Real.log X ^ (3 * A) +
          Cj * H * Y / Real.log X ^ (3 * A)
        = (Ci + Cj) * (H * Y / Real.log X ^ (3 * A)) := by ring
      _ ≤ C * (H * Y / Real.log X ^ (3 * A)) := mul_le_mul_of_nonneg_right hsum hcoef
      _ = C * H * Y / Real.log X ^ (3 * A) := by ring
  have hsplit_n : ∀ n : ℕ,
      (∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) =
      (∑ m ∈ squareWindow Y, ∑ r ∈ squareWindow Y with m + D < r,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) +
      (∑ m ∈ squareWindow Y, ∑ r ∈ squareWindow Y with r + D < m,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) :=
    fun n => separated_sum_eq_forward_add_backward (squareWindow Y) D
      (fun m => rootBandCoefficient X Y H K P n m)
  have htotal :
      (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) =
      (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with m + D < r,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) +
      (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
        ∑ r ∈ squareWindow Y with r + D < m,
          (rootBandCoefficient X Y H K P n m *
            (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact hsplit_n n
  have hθ_fl : H < Y ^ (2 / 3 + η_fl) :=
    hHθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hη_le_fl]))
  have hθ_bl : H < Y ^ (2 / 3 + η_bl) :=
    hHθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hη_le_bl]))
  have hθ_fh : H < Y ^ (2 / 3 + η_fh) :=
    hHθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hη_le_fh]))
  have hθ_bh : H < Y ^ (2 / 3 + η_bh) :=
    hHθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [hη_le_bh]))
  by_cases hlow : H ≤ Real.sqrt Y
  · have hf := hflX H hHlo hHX hHY hH718 hHdisc hθ_fl hHK hlow
    have hb := hblX H hHlo hHX hHY hH718 hHdisc hθ_bl hHK hlow
    calc (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
          ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
            (rootBandCoefficient X Y H K P n m *
              (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re)
        = _ := htotal
      _ ≤ C_fl * H * Y / Real.log X ^ (3 * A) +
          C_bl * H * Y / Real.log X ^ (3 * A) := add_le_add hf hb
      _ ≤ C * H * Y / Real.log X ^ (3 * A) :=
        hbranch C_fl C_bl (by linarith [hC_fh, hC_bh])
  · have hhigh : Real.sqrt Y < H := lt_of_not_ge hlow
    have hf := hfhX H hHlo hHX hHY hH718 hHdisc hθ_fh hHK hhigh
    have hb := hbhX H hHlo hHX hHY hH718 hHdisc hθ_bh hHK hhigh
    calc (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
          ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
            (rootBandCoefficient X Y H K P n m *
              (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re)
        = _ := htotal
      _ ≤ C_fh * H * Y / Real.log X ^ (3 * A) +
          C_bh * H * Y / Real.log X ^ (3 * A) := add_le_add hf hb
      _ ≤ C * H * Y / Real.log X ^ (3 * A) :=
        hbranch C_fh C_bh (by linarith [hC_fl, hC_bl])

end LeanLab.KumchevLiu2007.Task972
