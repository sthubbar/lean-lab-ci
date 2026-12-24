import LeanLab.KumchevLiu2007.Recut893Aux_k7q2

/-!
Auxiliary lemmas for the frequency decomposition of Recut893, part two.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section
lemma sum_image_le_range_k7q2 {α : Type*} [DecidableEq α]
    (S : Finset α) (φ : α → ℕ) (hinj : Set.InjOn φ (S : Set α))
    (N : ℕ) (hφ : ∀ x ∈ S, φ x ≤ N) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ x ∈ S, g (φ x) ≤ ∑ d ∈ Finset.range (N + 1), g d := by
  classical
  have himg : S.image φ ⊆ Finset.range (N + 1) := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ x hx))
  have hrewrite : (∑ x ∈ S, g (φ x)) = ∑ d ∈ S.image φ, g d := by
    rw [Finset.sum_image hinj]
  rw [hrewrite]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun d hd1 hd2 => hg d)

lemma sum_range_succ_eq_Icc_k7q2 (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (i + 1) = ∑ d ∈ Finset.Icc 1 N, f d := by
  cases N with
  | zero => simp
  | succ n =>
    symm
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_range.mpr (by omega)
    · intro d1 hd1 d2 hd2 he
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hd1
      obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hd2
      omega
    · intro i hi
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro d hd
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hd
      congr 1
      omega

lemma range_inv_sq_le_k7q2 (N : ℕ) (D : ℝ) (hD : 0 < D) :
    ∑ d ∈ Finset.range (N + 1), (1 + (d : ℝ) / D)⁻¹ ^ 2 ≤ 1 + 2 * D := by
  rw [Finset.sum_range_succ' (f := fun d : ℕ => (1 + (d : ℝ) / D)⁻¹ ^ 2) (n := N)]
  have h0 : (1 + ((0 : ℕ) : ℝ) / D)⁻¹ ^ 2 = 1 := by norm_num
  rw [h0]
  let g : ℕ → ℝ := fun j => 1 / (D + (j : ℝ))
  have hpt : ∀ i : ℕ,
      (1 + ((i + 1 : ℕ) : ℝ) / D)⁻¹ ^ 2 ≤ 2 * D ^ 2 * (g i - g (i + 1)) := by
    intro i
    let x : ℝ := D + ((i + 1 : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : 0 < x - 1 := by
      have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
      dsimp [x]
      linarith
    have hleft : (1 + ((i + 1 : ℕ) : ℝ) / D)⁻¹ ^ 2 = D ^ 2 / x ^ 2 := by
      dsimp [x]
      field_simp [hD.ne']
    have hdiff : g i - g (i + 1) = 1 / ((x - 1) * x) := by
      dsimp [g, x]
      have hcast : ((i : ℕ) : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have hx1eq : D + ((i + 1 : ℕ) : ℝ) - 1 = D + (i : ℝ) := by
        rw [← hcast]; ring
      have hx1pos : 0 < D + (i : ℝ) := by positivity
      have hxpos : 0 < D + ((i + 1 : ℕ) : ℝ) := by positivity
      rw [hx1eq]
      field_simp [hx1pos.ne', hxpos.ne']
      push_cast
      ring
    have hnum : 0 < 2 * D ^ 2 := by positivity
    have hineq : D ^ 2 / x ^ 2 ≤ 2 * D ^ 2 / ((x - 1) * x) := by
      have hden1 : 0 < x ^ 2 := by positivity
      have hden2 : 0 < (x - 1) * x := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hkey : (x - 1) * x ≤ 2 * x ^ 2 := by nlinarith [hx]
      have hD2pos : 0 < D ^ 2 := by positivity
      calc
        D ^ 2 * ((x - 1) * x) ≤ D ^ 2 * (2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hkey hD2pos.le
        _ = 2 * D ^ 2 * x ^ 2 := by ring
    rw [hleft, hdiff, mul_one_div]
    exact hineq
  have htel : ∑ i ∈ Finset.range N, (g i - g (i + 1)) = g 0 - g N := by
    have h := Finset.sum_range_sub (fun j : ℕ => g j) N
    calc
      ∑ i ∈ Finset.range N, (g i - g (i + 1))
          = -∑ i ∈ Finset.range N, (g (i + 1) - g i) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = -(g N - g 0) := by rw [h]
      _ = g 0 - g N := by ring
  have hbody : ∑ i ∈ Finset.range N, (1 + ((i + 1 : ℕ) : ℝ) / D)⁻¹ ^ 2 ≤ 2 * D := by
    calc
      ∑ i ∈ Finset.range N, (1 + ((i + 1 : ℕ) : ℝ) / D)⁻¹ ^ 2
          ≤ ∑ i ∈ Finset.range N, 2 * D ^ 2 * (g i - g (i + 1)) :=
            Finset.sum_le_sum (fun i _ => hpt i)
      _ = 2 * D ^ 2 * (g 0 - g N) := by
            rw [← Finset.mul_sum, htel]
      _ ≤ 2 * D ^ 2 * (1 / D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hg0 : g 0 = 1 / D := by dsimp [g]; norm_num
            have hgN : 0 ≤ g N := by dsimp [g]; positivity
            rw [hg0]
            linarith
      _ = 2 * D := by field_simp [hD.ne']
  linarith

lemma int_decay_sum_le_k7q2
    (x0 D : ℝ) (N : ℕ) (hx0 : 0 ≤ x0) (hxN : x0 + 1 ≤ (N : ℝ)) (hD : 0 < D) :
    ∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤
      2 * (1 + 2 * D) := by
  classical
  let g : ℕ → ℝ := fun d => (1 + (d : ℝ) / D)⁻¹ ^ 2
  have hg0 : ∀ d, 0 ≤ g d := fun d => by dsimp [g]; positivity
  let k : ℕ := Nat.floor x0
  have hkN : k ≤ N := by
    have hk : (k : ℝ) + 1 ≤ (N : ℝ) := by
      have hkx' : (k : ℝ) ≤ x0 := Nat.floor_le hx0
      linarith [hkx', hxN]
    exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith)
  have hkx : (k : ℝ) ≤ x0 := Nat.floor_le hx0
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ x0 := hx0
      linarith
    exact_mod_cast this
  let Sleft : Finset ℕ := (Finset.Icc 1 N).filter (fun m => m ≤ k)
  let Sright : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ¬ m ≤ k)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 N)
    (p := fun m : ℕ => m ≤ k)
    (f := fun m : ℕ => (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2)
  change (∑ m ∈ Sleft, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2) +
      (∑ m ∈ Sright, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2) =
      ∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 at hsplit
  rw [← hsplit]
  have hleft : ∑ m ∈ Sleft, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤
      ∑ d ∈ Finset.range (N + 1), g d := by
    have hpt : ∀ m ∈ Sleft, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤ g (k - m) := by
      intro m hm
      have hmem := Finset.mem_filter.mp hm
      have hmle : m ≤ k := hmem.2
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmle
      have hd : (k : ℝ) - (m : ℝ) ≤ |(m : ℝ) - x0| := by
        have hx : x0 - (m : ℝ) = |(m : ℝ) - x0| := by
          rw [abs_of_nonpos (by linarith)]
          ring
        linarith [hkx, hx]
      have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub hmle]
      have hdenle : 1 + ((k - m : ℕ) : ℝ) / D ≤ 1 + |(m : ℝ) - x0| / D := by
        rw [hcast]
        gcongr
      have hpos1 : 0 < 1 + ((k - m : ℕ) : ℝ) / D := by positivity
      have hpos2 : 0 < 1 + |(m : ℝ) - x0| / D := by positivity
      have hinv : (1 + |(m : ℝ) - x0| / D)⁻¹ ≤ (1 + ((k - m : ℕ) : ℝ) / D)⁻¹ :=
        inv_anti₀ hpos1 hdenle
      have hpow : (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤
          (1 + ((k - m : ℕ) : ℝ) / D)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      simpa [g] using hpow
    have hinj : Set.InjOn (fun m : ℕ => k - m) (Sleft : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Sleft, Finset.mem_filter] at ha hb
      have ha' : a ≤ k := ha.2
      have hb' : b ≤ k := hb.2
      dsimp at hab
      omega
    have hphi : ∀ m ∈ Sleft, k - m ≤ N := by
      intro m hm
      have hmle : m ≤ k := (Finset.mem_filter.mp hm).2
      omega
    exact (Finset.sum_le_sum hpt).trans
      (sum_image_le_range_k7q2 Sleft (fun m => k - m) hinj N hphi g hg0)
  have hright : ∑ m ∈ Sright, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤
      ∑ d ∈ Finset.range (N + 1), g d := by
    have hpt : ∀ m ∈ Sright, (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤ g (m - k - 1) := by
      intro m hm
      have hmem := Finset.mem_filter.mp hm
      have hmle : ¬ m ≤ k := hmem.2
      have hkm : k + 1 ≤ m := by omega
      have hx : x0 < (k : ℝ) + 1 := Nat.lt_floor_add_one x0
      have hmreal : (m : ℝ) ≥ (k : ℝ) + 1 := by
        have : (m : ℝ) ≥ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
        simpa using this
      have hposdiff : 0 < (m : ℝ) - x0 := by linarith
      have hd : ((m - k - 1 : ℕ) : ℝ) ≤ |(m : ℝ) - x0| := by
        have hcast : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
          rw [show m - k - 1 = m - (k + 1) by omega]
          rw [Nat.cast_sub hkm]
          push_cast
          ring
        rw [hcast, abs_of_pos hposdiff]
        linarith
      have hdenle : 1 + ((m - k - 1 : ℕ) : ℝ) / D ≤ 1 + |(m : ℝ) - x0| / D := by
        gcongr
      have hpos1 : 0 < 1 + ((m - k - 1 : ℕ) : ℝ) / D := by positivity
      have hpos2 : 0 < 1 + |(m : ℝ) - x0| / D := by positivity
      have hinv : (1 + |(m : ℝ) - x0| / D)⁻¹ ≤ (1 + ((m - k - 1 : ℕ) : ℝ) / D)⁻¹ :=
        inv_anti₀ hpos1 hdenle
      have hpow : (1 + |(m : ℝ) - x0| / D)⁻¹ ^ 2 ≤
          (1 + ((m - k - 1 : ℕ) : ℝ) / D)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      simpa [g] using hpow
    have hinj : Set.InjOn (fun m : ℕ => m - k - 1) (Sright : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Sright, Finset.mem_filter] at ha hb
      have ha' : k < a := by omega
      have hb' : k < b := by omega
      dsimp at hab
      omega
    have hphi : ∀ m ∈ Sright, m - k - 1 ≤ N := by
      intro m hm
      have hmI := Finset.mem_filter.mp hm
      have hmN : m ≤ N := (Finset.mem_Icc.mp hmI.1).2
      omega
    exact (Finset.sum_le_sum hpt).trans
      (sum_image_le_range_k7q2 Sright (fun m => m - k - 1) hinj N hphi g hg0)
  have hrange : ∑ d ∈ Finset.range (N + 1), g d ≤ 1 + 2 * D :=
    range_inv_sq_le_k7q2 N D hD
  linarith

lemma abs_log_sub_log_ge_k7q2 {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hmax : max x y ≤ C) (hC : 0 < C) :
    |x - y| / C ≤ |Real.log x - Real.log y| := by
  rcases le_total y x with hyx | hxy
  · have hxle : x ≤ C := le_trans (le_max_left x y) hmax
    have hpos : 0 < x / y := div_pos hx hy
    have hlow := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (x / y)⁻¹ = y / x := by field_simp [hx.ne', hy.ne']
    rw [hinv] at hlow
    have hfrac : (1 : ℝ) - y / x = (x - y) / x := by field_simp [hx.ne']
    rw [hfrac] at hlow
    have hlog : Real.log x - Real.log y = Real.log (x / y) := by
      rw [Real.log_div hx.ne' hy.ne']
    have hnonneg : 0 ≤ x - y := by linarith
    have hleft : |x - y| = x - y := abs_of_nonneg hnonneg
    have hlognn : 0 ≤ Real.log (x / y) :=
      Real.log_nonneg (by rw [le_div_iff₀ hy]; linarith)
    have hright : |Real.log x - Real.log y| = Real.log (x / y) := by
      rw [hlog, abs_of_nonneg hlognn]
    rw [hleft, hright]
    exact (div_le_div_of_nonneg_left hnonneg hx hxle).trans hlow
  · have hyle : y ≤ C := le_trans (le_max_right x y) hmax
    have hpos : 0 < y / x := div_pos hy hx
    have hlow := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (y / x)⁻¹ = x / y := by field_simp [hx.ne', hy.ne']
    rw [hinv] at hlow
    have hfrac : (1 : ℝ) - x / y = (y - x) / y := by field_simp [hy.ne']
    rw [hfrac] at hlow
    have hlog : Real.log y - Real.log x = Real.log (y / x) := by
      rw [Real.log_div hy.ne' hx.ne']
    have hnonneg : 0 ≤ y - x := by linarith
    have hleft : |x - y| = y - x := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    have hlognn : 0 ≤ Real.log (y / x) :=
      Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
    have hright : |Real.log x - Real.log y| = Real.log (y / x) := by
      rw [show Real.log x - Real.log y = -(Real.log y - Real.log x) by ring,
        abs_neg, hlog, abs_of_nonneg hlognn]
    rw [hleft, hright]
    exact (div_le_div_of_nonneg_left hnonneg hy hyle).trans hlow

theorem window_error_sum_le_k7q2
    (R U : ℝ) (N : ℕ) (hR : 4 ≤ R) (hU : 1 ≤ U) (hRN : R + 1 ≤ (N : ℝ)) :
    ∑ m ∈ Finset.Icc 1 N,
      ((∫ x in Real.log (R / 2)..Real.log R,
          U * fej (U * (Real.log (m : ℝ) - x))) -
        (if Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
            Real.log (m : ℝ) ≤ Real.log R then (1 : ℝ) else 0)) ^ 2
      ≤ 64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) := by
  classical
  let a : ℝ := Real.log (R / 2)
  let b : ℝ := Real.log R
  let D : ℝ := 2 * R / U
  have hRpos : 0 < R := by linarith
  have hUpos : 0 < U := by linarith
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hab : a < b := by
    dsimp [a, b]
    apply Real.log_lt_log (by positivity)
    linarith
  have hwidth : b - a ≤ 1 := by
    dsimp [a, b]
    have hdiv : Real.log R - Real.log (R / 2) = Real.log 2 := by
      rw [← Real.log_div hRpos.ne' (by positivity : (R / 2) ≠ 0)]
      congr 1
      field_simp [hRpos.ne']
    rw [hdiv]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  let W : ℝ → ℝ := fun y => ∫ x in a..b, U * fej (U * (y - x))
  have hW (m : ℕ) :
      |W (Real.log (m : ℝ)) -
        (if a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b then (1 : ℝ) else 0)|
        ≤ 4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|) := by
    have hh := (W_approx_x4f9 U a b (Real.log (m : ℝ)) hU hab hwidth).2.2
    simpa [W] using hh
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hpt : ∀ m ∈ Finset.Icc 1 N,
      (W (Real.log (m : ℝ)) -
        (if a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b then (1 : ℝ) else 0)) ^ 2
      ≤ 64 / U ^ 2 +
        (16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
        16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq : (W (Real.log (m : ℝ)) -
        (if a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b then (1 : ℝ) else 0)) ^ 2
        ≤ (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW m) 2
    have hnorm : (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2
        = 16 * (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)⁻¹ ^ 2 := by
      rw [div_pow]
      norm_num
      ring
    have hnormD1 : U * |(m : ℝ) - R / 2| / (2 * R) = |(m : ℝ) - R / 2| / D := by
      dsimp [D]
      field_simp [hUpos.ne', hRpos.ne']
    have hnormD2 : U * |(m : ℝ) - R| / (2 * R) = |(m : ℝ) - R| / D := by
      dsimp [D]
      field_simp [hUpos.ne', hRpos.ne']
    by_cases hnear : R / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * R
    · have hmpos' : 0 < (m : ℝ) := hmpos
      have hmax1 : max (m : ℝ) (R / 2) ≤ 2 * R := by
        apply max_le <;> linarith [hnear.1, hnear.2]
      have hmax2 : max (m : ℝ) R ≤ 2 * R := by
        apply max_le <;> linarith [hnear.1, hnear.2]
      have hd1 : |(m : ℝ) - R / 2| / (2 * R) ≤ |Real.log (m : ℝ) - a| := by
        dsimp [a]
        have hlogR2 : 0 < R / 2 := by linarith
        have h := abs_log_sub_log_ge_k7q2 hmpos' hlogR2 hmax1 (by linarith : 0 < 2 * R)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
      have hd2 : |(m : ℝ) - R| / (2 * R) ≤ |Real.log (m : ℝ) - b| := by
        dsimp [b]
        have h := abs_log_sub_log_ge_k7q2 hmpos' hRpos hmax2 (by linarith : 0 < 2 * R)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
      have hminlog : min (|(m : ℝ) - R / 2| / (2 * R)) (|(m : ℝ) - R| / (2 * R)) ≤
          min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        exact le_min (le_trans (min_le_left _ _) hd1) (le_trans (min_le_right _ _) hd2)
      have hminlog' : U * min (|(m : ℝ) - R / 2| / (2 * R)) (|(m : ℝ) - R| / (2 * R)) ≤
          U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| :=
        mul_le_mul_of_nonneg_left hminlog hUpos.le
      have hD1 : |(m : ℝ) - R / 2| / D = U * (|(m : ℝ) - R / 2| / (2 * R)) := by
        dsimp [D]; field_simp [hUpos.ne', hRpos.ne']
      have hD2 : |(m : ℝ) - R| / D = U * (|(m : ℝ) - R| / (2 * R)) := by
        dsimp [D]; field_simp [hUpos.ne', hRpos.ne']
      have hminD : min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) ≤
          U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        rw [hD1, hD2]
        have hminmul : min (U * (|(m : ℝ) - R / 2| / (2 * R)))
            (U * (|(m : ℝ) - R| / (2 * R))) =
            U * min (|(m : ℝ) - R / 2| / (2 * R)) (|(m : ℝ) - R| / (2 * R)) := by
          rcases le_total (|(m : ℝ) - R / 2| / (2 * R)) (|(m : ℝ) - R| / (2 * R)) with hle | hle
          · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_left hle hUpos.le)]
          · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_left hle hUpos.le)]
        rw [hminmul]
        exact hminlog'
      have hdenle : 1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) ≤
          1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        linarith
      have hdenpos1 : 0 < 1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) := by
        have h1 : 0 ≤ |(m : ℝ) - R / 2| / D := by positivity
        have h2 : 0 ≤ |(m : ℝ) - R| / D := by positivity
        have hmin0 : 0 ≤ min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) := le_min h1 h2
        linarith
      have hdenpos2 : 0 < 1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        have h1 : 0 ≤ |Real.log (m : ℝ) - a| := abs_nonneg _
        have h2 : 0 ≤ |Real.log (m : ℝ) - b| := abs_nonneg _
        have hmin0 : 0 ≤ min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := le_min h1 h2
        have := mul_nonneg hUpos.le hmin0
        linarith
      have hinv : (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)⁻¹ ≤
          (1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D))⁻¹ :=
        inv_anti₀ hdenpos1 hdenle
      have hpowinv : (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)⁻¹ ^ 2 ≤
          (1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D))⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      have hminterm : (1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D))⁻¹ ^ 2 ≤
          (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 + (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2 := by
        rcases le_total (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) with hle | hle
        · have hmin : min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) =
              |(m : ℝ) - R / 2| / D := min_eq_left hle
          rw [hmin]
          have h1 : 0 ≤ (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2 := by positivity
          linarith
        · have hmin : min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D) =
              |(m : ℝ) - R| / D := min_eq_right hle
          rw [hmin]
          have h1 : 0 ≤ (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 := by positivity
          linarith
      calc
        (W (Real.log (m : ℝ)) -
            (if a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b then (1 : ℝ) else 0)) ^ 2
            ≤ (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2 := hsq
        _ = 16 * (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)⁻¹ ^ 2 := hnorm
        _ ≤ 16 * (1 + min (|(m : ℝ) - R / 2| / D) (|(m : ℝ) - R| / D))⁻¹ ^ 2 := by
          gcongr
        _ ≤ 16 * ((1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 + (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := by
          gcongr
        _ = 16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
              16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2 := by ring
        _ ≤ 64 / U ^ 2 +
              (16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
              16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := by
          have hnonneg : 0 ≤ 64 / U ^ 2 := by positivity
          linarith
    · have hfar : (m : ℝ) < R / 4 ∨ 2 * R < (m : ℝ) := by
        by_contra hcon
        push_neg at hcon
        exact hnear hcon
      have hdist : (1 / 2 : ℝ) ≤ min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := hlog2
        rcases hfar with hlt | hgt
        · have hma : a - Real.log (m : ℝ) = Real.log ((R / 2) / (m : ℝ)) := by
            dsimp [a]
            rw [Real.log_div (by positivity) (ne_of_gt hmpos)]
          have hratio : 2 < (R / 2) / (m : ℝ) := by
            rw [lt_div_iff₀ hmpos]
            linarith
          have hlogratio : Real.log 2 < Real.log ((R / 2) / (m : ℝ)) :=
            Real.log_lt_log (by norm_num) hratio
          have h1 : Real.log 2 < a - Real.log (m : ℝ) := by rw [hma]; exact hlogratio
          have h2 : Real.log 2 < b - Real.log (m : ℝ) := by
            dsimp [b]
            have hb : Real.log (m : ℝ) < Real.log (R / 2) :=
              Real.log_lt_log hmpos (by linarith : (m : ℝ) < R / 2)
            linarith [h1]
          have hd1 : Real.log 2 ≤ |Real.log (m : ℝ) - a| := by
            have hneg : Real.log (m : ℝ) - a < 0 := by linarith [h1]
            rw [abs_of_neg hneg]; linarith
          have hd2 : Real.log 2 ≤ |Real.log (m : ℝ) - b| := by
            have hneg : Real.log (m : ℝ) - b < 0 := by linarith [h2]
            rw [abs_of_neg hneg]; linarith
          exact hhalf.trans (le_min hd1 hd2)
        · have hmb : Real.log (m : ℝ) - b = Real.log ((m : ℝ) / R) := by
            dsimp [b]
            rw [Real.log_div (ne_of_gt hmpos) hRpos.ne']
          have hratio : 2 < (m : ℝ) / R := by
            rw [lt_div_iff₀ hRpos]
            linarith
          have hlogratio : Real.log 2 < Real.log ((m : ℝ) / R) :=
            Real.log_lt_log (by norm_num) hratio
          have h2 : Real.log 2 < Real.log (m : ℝ) - b := by rw [hmb]; exact hlogratio
          have h1 : Real.log 2 < Real.log (m : ℝ) - a := by
            have : Real.log (R / 2) < Real.log R := Real.log_lt_log (by positivity) (by linarith)
            linarith
          have hd1 : Real.log 2 ≤ |Real.log (m : ℝ) - a| := by
            have hpos : 0 < Real.log (m : ℝ) - a := by linarith [h1]
            rw [abs_of_pos hpos]; linarith
          have hd2 : Real.log 2 ≤ |Real.log (m : ℝ) - b| := by
            have hpos : 0 < Real.log (m : ℝ) - b := by linarith [h2]
            rw [abs_of_pos hpos]; linarith
          exact hhalf.trans (le_min hd1 hd2)
      have hmin0 : 0 ≤ min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| :=
        le_min (abs_nonneg _) (abs_nonneg _)
      have hden : U / 2 ≤ 1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by
        have : U * (1 / 2 : ℝ) ≤ U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| :=
          mul_le_mul_of_nonneg_left hdist hUpos.le
        linarith
      have hsmall : (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2 ≤
          64 / U ^ 2 := by
        have hdenpos : 0 < 1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b| := by linarith
        have hfrac : 4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|) ≤ 8 / U := by
          rw [div_le_div_iff₀ hdenpos hUpos]
          have : (8 : ℝ) * (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|) ≥ 8 * (U / 2) := by
            gcongr
          ring_nf at this ⊢
          linarith
        calc
          (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2
              ≤ (8 / U) ^ 2 := pow_le_pow_left₀ (by positivity) hfrac 2
          _ = 64 / U ^ 2 := by ring
      have hsq2 : (W (Real.log (m : ℝ)) -
          (if a ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ b then (1 : ℝ) else 0)) ^ 2
          ≤ (4 / (1 + U * min |Real.log (m : ℝ) - a| |Real.log (m : ℝ) - b|)) ^ 2 := hsq
      have hnonneg1 : 0 ≤ 16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 := by positivity
      have hnonneg2 : 0 ≤ 16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2 := by positivity
      linarith
  have hsum := Finset.sum_le_sum hpt
  have hsum1 := int_decay_sum_le_k7q2 (R / 2) D N (by linarith) (by linarith) hDpos
  have hsum2 := int_decay_sum_le_k7q2 R D N (by linarith) hRN hDpos
  have hcard : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    omega
  have hsumTerm : (∑ m ∈ Finset.Icc 1 N,
        (16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
        16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2))
      = 16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2) +
        16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsumRHS : (∑ m ∈ Finset.Icc 1 N,
        (64 / U ^ 2 +
          (16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
          16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2)))
      = (N : ℝ) * (64 / U ^ 2) +
        16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2) +
        16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := by
    rw [Finset.sum_add_distrib, hsumTerm, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  calc
    ∑ m ∈ Finset.Icc 1 N,
      ((∫ x in Real.log (R / 2)..Real.log R,
          U * fej (U * (Real.log (m : ℝ) - x))) -
        (if Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
            Real.log (m : ℝ) ≤ Real.log R then (1 : ℝ) else 0)) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 N,
            (64 / U ^ 2 +
              (16 * (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2 +
              16 * (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2)) := by
          refine Finset.sum_le_sum ?_
          intro m hm
          have := hpt m hm
          simpa [a, b, W] using this
    _ = (N : ℝ) * (64 / U ^ 2) +
        16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R / 2| / D)⁻¹ ^ 2) +
        16 * (∑ m ∈ Finset.Icc 1 N, (1 + |(m : ℝ) - R| / D)⁻¹ ^ 2) := hsumRHS
    _ ≤ (N : ℝ) * (64 / U ^ 2) +
        16 * (2 * (1 + 2 * D)) +
        16 * (2 * (1 + 2 * D)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum1 (by norm_num : (0 : ℝ) ≤ 16)
          have h2 := mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0 : ℝ) ≤ 16)
          linarith
    _ = 64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) := by
          dsimp [D]
          field_simp [hUpos.ne']
          ring

theorem model_weight_props_k7q2
    {z0 : ℝ} {a b : ℕ} (hzexp : Real.exp 1 ≤ z0)
    (ha2 : 2 ≤ a) (hza : z0 ^ 2 ≤ (a : ℝ))
    (hlb : Real.log (b : ℝ) ≤ 5 / 2 * Real.log z0) :
    (∀ m ∈ Finset.Icc a b, 0 ≤ f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ)) ∧
    (∀ m ∈ Finset.Icc a b, f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) ≤ 2) ∧
    (∀ m ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, m ≤ l →
      f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) ≤
        f2Weight z0 (l : ℝ) - 1 / Real.log (l : ℝ)) := by
  have hexp1 : 1 < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hz0 : 1 < z0 := lt_of_lt_of_le hexp1 hzexp
  have hz0pos : 0 < z0 := zero_lt_one.trans hz0
  have hLzpos : 0 < Real.log z0 := Real.log_pos hz0
  have hLz1 : 1 ≤ Real.log z0 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hzexp
  have hmemprop : ∀ m ∈ Finset.Icc a b,
      0 ≤ f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) ∧
      f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) ≤ 2 ∧
      (2 * Real.log z0 ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ 5 / 2 * Real.log z0) := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hm2 : 2 ≤ m := le_trans ha2 hmI.1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hzm : z0 ^ 2 ≤ (m : ℝ) := le_trans hza (by exact_mod_cast hmI.1)
    have hLm2 : 2 * Real.log z0 ≤ Real.log (m : ℝ) := by
      have hlog := Real.log_le_log (pow_pos hz0pos 2) hzm
      have hlogz2 : Real.log (z0 ^ 2) = 2 * Real.log z0 := by
        rw [Real.log_pow]
        norm_num
      linarith
    have hLmpos : 0 < Real.log (m : ℝ) := by linarith [hLzpos, hLm2]
    have hLm1 : 1 ≤ Real.log (m : ℝ) := by linarith [hLz1, hLm2]
    have hLmle : Real.log (m : ℝ) ≤ 5 / 2 * Real.log z0 := by
      have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmI.2
      exact le_trans (Real.log_le_log hmpos hmb) hlb
    have heq := f2Weight_eq_x4f9 hz0 hzm
    set r : ℝ := (Real.log (m : ℝ) - Real.log z0) / Real.log z0 with hrdef
    have hr1 : 1 ≤ r := by
      rw [hrdef, le_div_iff₀ hLzpos]
      linarith [hLm2]
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hr32 : r ≤ 3 / 2 := by
      rw [hrdef, div_le_iff₀ hLzpos]
      linarith [hLmle]
    have hw : f2Weight z0 (m : ℝ) - 1 / Real.log (m : ℝ) =
        Real.log r / Real.log (m : ℝ) := by
      rw [heq]
      dsimp [r]
      field_simp [hLmpos.ne']
      ring
    constructor
    · rw [hw]
      exact div_nonneg (Real.log_nonneg hr1) hLmpos.le
    constructor
    · rw [hw, div_le_iff₀ hLmpos]
      have hlogr : Real.log r ≤ 1 / 2 := by
        have := Real.log_le_sub_one_of_pos hr0
        linarith
      linarith
    · exact ⟨hLm2, hLmle⟩
  constructor
  · intro m hm
    exact (hmemprop m hm).1
  constructor
  · intro m hm
    exact (hmemprop m hm).2.1
  · intro m hm l hl hml
    have hmI := Finset.mem_Icc.mp hm
    have hlI := Finset.mem_Icc.mp hl
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlpos : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hzm : z0 ^ 2 ≤ (m : ℝ) := le_trans hza (by exact_mod_cast hmI.1)
    have hLm2 := (hmemprop m hm).2.2.1
    have hLmpos : 0 < Real.log (m : ℝ) := by linarith
    have hLllb : Real.log (l : ℝ) ≤ 5 / 2 * Real.log z0 := by
      have hlb' : (l : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlI.2
      exact le_trans (Real.log_le_log hlpos hlb') hlb
    have hfmono : f2Weight z0 (m : ℝ) ≤ f2Weight z0 (l : ℝ) := by
      apply f2Weight_mono_x4f9 hz0 hzm (by exact_mod_cast hml) hLllb
    have hlogml : Real.log (m : ℝ) ≤ Real.log (l : ℝ) :=
      Real.log_le_log hmpos (by exact_mod_cast hml)
    have hLllogpos : 0 < Real.log (l : ℝ) := lt_of_lt_of_le hLmpos hlogml
    have hinv : 1 / Real.log (l : ℝ) ≤ 1 / Real.log (m : ℝ) := by
      rw [one_div, one_div]
      exact inv_anti₀ hLmpos hlogml
    linarith

lemma squareWindow_nonempty_k7q2 {Y : ℝ} (hR : 4 ≤ Real.sqrt Y) :
    (squareWindow Y).Nonempty := by
  classical
  let R : ℝ := Real.sqrt Y
  have hRpos : 0 < R := by linarith
  let m : ℕ := ⌊R / 2⌋₊ + 1
  have hm_gt_half : R / 2 < (m : ℝ) := by
    dsimp [m]
    have h := Nat.lt_floor_add_one (R / 2)
    simpa using h
  have hm_lt : (m : ℝ) < R := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (show 0 ≤ R / 2 by positivity)
    linarith
  refine ⟨m, ?_⟩
  unfold squareWindow
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, le_of_lt hm_gt_half, by simpa [R] using hm_lt⟩
  · exact Nat.lt_succ_of_le (Nat.le_floor (by simpa [R] using le_of_lt hm_lt))

lemma squareWindow_eq_Icc_k7q2 {Y : ℝ} (hR : 4 ≤ Real.sqrt Y) :
    squareWindow Y =
      Finset.Icc ((squareWindow Y).min' (squareWindow_nonempty_k7q2 hR))
                 ((squareWindow Y).max' (squareWindow_nonempty_k7q2 hR)) := by
  classical
  let S := squareWindow Y
  have hne : S.Nonempty := squareWindow_nonempty_k7q2 hR
  apply Finset.ext
  intro m
  constructor
  · intro hm
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
  · intro hm
    obtain ⟨hminle, hlemax⟩ := Finset.mem_Icc.mp hm
    have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    have hmin_info := hmin_mem
    have hmax_info := hmax_mem
    simp only [S, squareWindow, Finset.mem_filter, Finset.mem_range] at hmin_info hmax_info ⊢
    refine ⟨lt_of_le_of_lt hlemax hmax_info.1, ?_, ?_⟩
    · have hRle : Real.sqrt Y / 2 ≤ (S.min' hne : ℝ) := hmin_info.2.1
      exact le_trans hRle (by exact_mod_cast hminle)
    · have hmaxlt : (S.max' hne : ℝ) < Real.sqrt Y := hmax_info.2.2
      exact lt_of_le_of_lt (by exact_mod_cast hlemax) hmaxlt

lemma sum_image_Icc_le_k7q2 {α : Type*} [DecidableEq α]
    (Q : Finset α) (f : α → ℕ) (hinj : Set.InjOn f (Q : Set α))
    (N : ℕ) (hf : ∀ x ∈ Q, 1 ≤ f x ∧ f x ≤ N)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ x ∈ Q, g (f x) ≤ ∑ m ∈ Finset.Icc 1 N, g m := by
  classical
  have himg : Q.image f ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr (hf x hx)
  have hrewrite : (∑ x ∈ Q, g (f x)) = ∑ m ∈ Q.image f, g m := by
    rw [Finset.sum_image hinj]
  rw [hrewrite]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun d hd1 hd2 => hg d)

lemma double_sum_split_k7q2 (F : Finset ℕ) (g : ℕ → ℕ → ℂ)
    (hsym : ∀ p ∈ F, ∀ r ∈ F, g p r = g r p) :
    (∑ p ∈ F, ∑ r ∈ F, g p r) =
      (∑ p ∈ F, g p p) +
        2 * (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r), g p r) := by
  classical
  have hinner : ∀ p ∈ F,
      ∑ r ∈ F, g p r =
        (∑ r ∈ F.filter (fun r => p < r), g p r) +
        (∑ r ∈ F.filter (fun r => r < p), g p r) + g p p := by
    intro p hp
    have hpt : ∀ r ∈ F,
        g p r = (if p < r then g p r else 0) +
          (if r < p then g p r else 0) + (if r = p then g p r else 0) := by
      intro r hr
      rcases lt_trichotomy p r with hlt | heq | hgt
      · have hnot1 : ¬ r < p := by omega
        have hnot2 : ¬ r = p := by omega
        simp [hlt, hnot1, hnot2]
      · have hpr : p = r := heq
        simp [hpr]
      · have hnot1 : ¬ p < r := by omega
        have hnot2 : ¬ r = p := by omega
        simp [hnot1, hnot2, hgt]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ r ∈ F, (if p < r then g p r else 0) =
        ∑ r ∈ F.filter (fun r => p < r), g p r := by
      rw [Finset.sum_filter]
    have h2 : ∑ r ∈ F, (if r < p then g p r else 0) =
        ∑ r ∈ F.filter (fun r => r < p), g p r := by
      rw [Finset.sum_filter]
    have h3 : ∑ r ∈ F, (if r = p then g p r else 0) = g p p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r hr hne
        rw [if_neg hne]
      · intro hpnot
        exact False.elim (hpnot hp)
    rw [h1, h2, h3]
  have hBA : (∑ p ∈ F, ∑ r ∈ F.filter (fun r => r < p), g p r) =
      (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r), g p r) := by
    calc
      (∑ p ∈ F, ∑ r ∈ F.filter (fun r => r < p), g p r)
          = ∑ p ∈ F, ∑ r ∈ F, if r < p then g p r else 0 := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_filter]
      _ = ∑ p ∈ F, ∑ r ∈ F, if r < p then g r p else 0 := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro r hr
              by_cases h : r < p
              · simp [h, hsym p hp r hr]
              · simp [h]
      _ = ∑ r ∈ F, ∑ p ∈ F, if r < p then g r p else 0 := Finset.sum_comm
      _ = ∑ p ∈ F, ∑ r ∈ F, if p < r then g p r else 0 := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              rfl
      _ = ∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r), g p r := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_filter]
  calc
    (∑ p ∈ F, ∑ r ∈ F, g p r)
        = ∑ p ∈ F,
            ((∑ r ∈ F.filter (fun r => p < r), g p r) +
             (∑ r ∈ F.filter (fun r => r < p), g p r) + g p p) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hinner p hp
    _ = (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r), g p r) +
          (∑ p ∈ F, ∑ r ∈ F.filter (fun r => r < p), g p r) +
          (∑ p ∈ F, g p p) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ p ∈ F, g p p) +
          2 * (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r), g p r) := by
          rw [hBA]
          ring

lemma setIntegral_abs_band_le_two_k7q2
    {T P64 : ℝ} {f : ℝ → ℝ} (hP64pos : 0 < P64) (hTP : P64 ≤ T)
    (hfcont : Continuous f) (hf0 : ∀ t, 0 ≤ f t) :
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64), f t)
      ≤ (∫ t in Set.Icc P64 T, f t) + (∫ t in Set.Icc (-T) (-P64), f t) := by
  classical
  let A : Set ℝ := Set.Icc P64 T
  let B : Set ℝ := Set.Icc (-T) (-P64)
  have hTpos : 0 < T := lt_of_lt_of_le hP64pos hTP
  have hIntBig : IntegrableOn f (Set.Icc (-T) T) := hfcont.integrableOn_Icc
  have hAint : IntegrableOn f A := hfcont.integrableOn_Icc
  have hBint : IntegrableOn f B := hfcont.integrableOn_Icc
  have hAunion : IntegrableOn f (A ∪ B) := by
    refine hIntBig.mono_set ?_
    intro t ht
    rcases ht with ht | ht
    · exact ⟨by linarith [ht.1, hP64pos, hTpos], ht.2⟩
    · exact ⟨ht.1, by linarith [ht.2, hP64pos, hTpos]⟩
  have hsub : (Set.Icc (-T) T \ Set.Icc (-P64) P64) ⊆ A ∪ B := by
    intro t ht
    rw [Set.mem_diff] at ht
    obtain ⟨htT, htlow⟩ := ht
    obtain ⟨ht1, ht2⟩ := htT
    by_cases hpos : P64 < t
    · left; exact Set.mem_Icc.mpr ⟨le_of_lt hpos, ht2⟩
    · right
      have htle : t ≤ P64 := le_of_not_gt hpos
      have hnot : ¬ (-P64 ≤ t ∧ t ≤ P64) := fun h => htlow (Set.mem_Icc.mpr h)
      have hlt : t < -P64 := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hge, htle⟩
      exact Set.mem_Icc.mpr ⟨ht1, le_of_lt hlt⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    have h1 := htA.1
    have h2 := htB.2
    linarith
  have hmono := setIntegral_mono_set hAunion
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hsub)
  calc
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64), f t)
        ≤ ∫ t in (A ∪ B), f t := hmono
    _ = (∫ t in A, f t) + (∫ t in B, f t) :=
      setIntegral_union (μ := volume) (f := f) hdisj measurableSet_Icc hAint hBint

lemma squareWindow_indicator_closed_k7q2 {Y : ℝ} (hR : 1 ≤ Real.sqrt Y)
    {m : ℕ} (hm : 1 ≤ m) :
    (if m ∈ squareWindow Y then (1 : ℝ) else 0) =
      (if Real.log (Real.sqrt Y / 2) ≤ Real.log (m : ℝ) ∧
          Real.log (m : ℝ) ≤ Real.log (Real.sqrt Y) then (1 : ℝ) else 0) -
        (if (m : ℝ) = Real.sqrt Y then (1 : ℝ) else 0) := by
  classical
  let R : ℝ := Real.sqrt Y
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog1 : Real.log (R / 2) ≤ Real.log (m : ℝ) ↔ R / 2 ≤ (m : ℝ) :=
    Real.log_le_log_iff (by positivity) hmpos
  have hlog2 : Real.log (m : ℝ) ≤ Real.log R ↔ (m : ℝ) ≤ R :=
    Real.log_le_log_iff hmpos hRpos
  have hmem_iff : m ∈ squareWindow Y ↔ R / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    unfold squareWindow
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨h.2.1, h.2.2⟩
    · intro h
      refine ⟨?_, h.1, h.2⟩
      have hle : (m : ℝ) ≤ R := le_of_lt h.2
      have hfloor : m ≤ Nat.floor R := Nat.le_floor (by simpa [R] using hle)
      exact Nat.lt_succ_of_le hfloor
  have hclosed : (Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
      Real.log (m : ℝ) ≤ Real.log R) ↔ R / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ R := by
    rw [hlog1, hlog2]
  by_cases hc : R / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ R
  · have hc_log : Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
        Real.log (m : ℝ) ≤ Real.log R := hclosed.mpr hc
    rw [if_pos hc_log]
    by_cases hmeq : (m : ℝ) = R
    · have hnotmem : m ∉ squareWindow Y := by
        rw [hmem_iff]; intro h; linarith [h.2]
      rw [if_neg hnotmem, if_pos hmeq]; norm_num
    · have hmem : m ∈ squareWindow Y := by
        rw [hmem_iff]; exact ⟨hc.1, lt_of_le_of_ne hc.2 hmeq⟩
      rw [if_pos hmem, if_neg hmeq]; norm_num
  · have hc_log : ¬ (Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
        Real.log (m : ℝ) ≤ Real.log R) := fun h => hc (hclosed.mp h)
    have hnotmem : m ∉ squareWindow Y := by
      rw [hmem_iff]; intro h; exact hc ⟨h.1, le_of_lt h.2⟩
    have hmeq : (m : ℝ) ≠ R := by
      intro heq
      apply hc
      refine ⟨?_, ?_⟩
      · linarith [hR, heq]
      · linarith [heq]
    rw [if_neg hc_log, if_neg hnotmem, if_neg hmeq]; norm_num

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
