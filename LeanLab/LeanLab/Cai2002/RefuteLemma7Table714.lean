/-
Counterexample to the Table 2 inequality in BJS, arXiv 2207.09452v6, pages 6 to 8.
The source is https://arxiv.org/abs/2207.09452.
Midpoint rectangles give lower integrals on each convex piece of the sieve functions.
The cell centered at the break at three uses its right endpoint.
The arithmetic rounds down to integers in units of one over ten to the twenty second.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bLemma7

open Real Set Filter MeasureTheory Finset
open scoped Topology

namespace LeanLab.Cai2002
open Series8Proof2672


private def gridScale : ℕ := 10 ^ 22

private def gridBase : List ℕ :=
  (List.range 301).map (fun k =>
    if 100 ≤ k then gridScale * (300 - k) / k else 0)

private def staggeredSums (values : List ℕ) : List ℕ :=
  (values.scanr (fun v (a, b) => (v + b, a)) (0, 0)).map Prod.fst

private def gridStep (n : ℕ) (previous : List ℕ) : List ℕ :=
  if n % 2 = 0 then
    let tails := staggeredSums (previous.set 300 (previous[301]?.getD 0))
    List.replicate 200 0 ++
      ((tails.drop 101).zipIdx 200).map (fun (v, k) => 2 * v / k)
  else
    let tails := (staggeredSums previous).drop 201
    List.replicate 100 0 ++
      ((List.range' 100 200).map (fun k => 2 * tails.headD 0 / k) ++
        (tails.zipIdx 300).map (fun (v, k) => 2 * v / k))

private def grid : ℕ → List ℕ
  | 0 => gridBase
  | n + 1 => gridStep (n + 2) (grid n)

private theorem grid_length (n : ℕ) : (grid n).length = 100 * (n + 3) + 1 := by
  induction n with
  | zero => simp [grid, gridBase]
  | succ n ih =>
    simp only [grid, gridStep]
    split <;> simp only [List.length_append, List.length_replicate, List.length_map,
      List.length_zipIdx, List.length_drop, List.length_range', staggeredSums,
      List.length_scanr, List.length_set, ih] <;> omega

private theorem staggeredFold_eq (values : List ℕ) :
    (values.foldr (fun v (a, b) => (v + b, a)) (0, 0)).1 =
      ∑ i ∈ range ((values.length + 1) / 2), values[2 * i]! := by
  match values with
  | [] => simp
  | [a] => simp
  | a :: b :: values =>
    change a + (values.foldr (fun v (a, b) => (v + b, a)) (0, 0)).1 =
      ∑ i ∈ range (((a :: b :: values).length + 1) / 2), (a :: b :: values)[2 * i]!
    rw [staggeredFold_eq values, show ((a :: b :: values).length + 1) / 2 =
      (values.length + 1) / 2 + 1 by simp; omega, sum_range_succ']
    simp only [Nat.mul_zero, List.getElem!_cons_zero]
    rw [add_comm]
    congr 1

private theorem staggeredSums_get (values : List ℕ) (i : ℕ) (hi : i ≤ values.length) :
    (staggeredSums values)[i]! =
      ∑ j ∈ range ((values.length - i + 1) / 2), values[i + 2 * j]! := by
  have hii : i < (staggeredSums values).length := by simp [staggeredSums]; omega
  rw [getElem!_pos (staggeredSums values) i hii]
  simp only [staggeredSums, List.getElem_map, List.getElem_scanr]
  rw [staggeredFold_eq, List.length_drop]
  apply sum_congr rfl
  intro j hj
  have hlt : i + 2 * j < values.length := by
    have := mem_range.mp hj
    omega
  rw [getElem!_pos (values.drop i) (2 * j) (by simp only [List.length_drop]; omega),
    getElem!_pos values (i + 2 * j) hlt, List.getElem_drop]

private theorem grid_base_get (k : ℕ) (hk : 100 ≤ k) (hk' : k < 301) :
    (grid 0)[k]! = gridScale * (300 - k) / k := by
  simp [grid, gridBase, getElem!_pos, hk, hk']

private theorem grid_step_get (n k : ℕ)
    (hklo : (if (n + 2) % 2 = 0 then 200 else 100) ≤ k)
    (hkhi : k < (grid (n + 1)).length) :
    let prev := grid n
    let start := (if (n + 2) % 2 = 0 then k else max k 300) - 100 + 1
    let sample := fun i => prev[if (n + 2) % 2 = 0 ∧ i = 300 then 301 else i]!
    (grid (n + 1))[k]! = (2 * ∑ i ∈ range ((prev.length - start + 1) / 2),
      sample (start + 2 * i)) / k := by
  have hp : (grid n).length = 100 * (n + 3) + 1 := grid_length n
  rw [getElem!_pos (grid (n + 1)) k hkhi]
  rw [grid_length] at hkhi
  by_cases he : (n + 2) % 2 = 0
  · simp only [he, ite_true] at hklo
    have hs : (staggeredSums ((grid n).set 300 ((grid n)[301]?.getD 0))).length =
        (grid n).length + 1 := by simp [staggeredSums]
    simp only [he, true_and, ite_true, grid, gridStep]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate, List.getElem_map, List.getElem_zipIdx, List.getElem_drop]
    simp only [show 200 + (k - 200) = k by omega, show 101 + (k - 200) = k - 100 + 1 by omega]
    rw [← getElem!_pos (staggeredSums ((grid n).set 300 ((grid n)[301]?.getD 0)))
      (k - 100 + 1) (by rw [hs]; omega), staggeredSums_get _ _ (by simp only [List.length_set]; omega)]
    simp only [List.length_set]
    congr 2
    apply sum_congr rfl
    intro i hi
    have hh : k - 100 + 1 + 2 * i < (grid n).length := by
      have := mem_range.mp hi
      omega
    rw [getElem!_pos ((grid n).set 300 ((grid n)[301]?.getD 0)) _
      (by simpa using hh), List.getElem_set]
    by_cases h : k - 100 + 1 + 2 * i = 300
    · simp [h, List.getElem!_eq_getElem?_getD]
    · simp only [h, Ne.symm h, ite_false, getElem!_pos (grid n) (k - 100 + 1 + 2 * i) hh]
  · simp only [he, ite_false] at hklo
    have hs : (staggeredSums (grid n)).length = (grid n).length + 1 := by
      simp [staggeredSums]
    simp only [he, false_and, ite_false, grid, gridStep]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate]
    by_cases hk : k < 300
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range']; omega)]
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul,
        show 100 + (k - 100) = k by omega, max_eq_right hk.le, show 300 - 100 + 1 = 201 by decide]
      have hh : ((staggeredSums (grid n)).drop 201).headD 0 =
          (staggeredSums (grid n))[201]! := by
        simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop]
      rw [hh, staggeredSums_get _ _ (by omega)]
    · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range']; omega)]
      simp only [List.length_map, List.length_range', List.getElem_map, List.getElem_zipIdx,
        List.getElem_drop, max_eq_left (show 300 ≤ k by omega)]
      simp only [show 300 + (k - 100 - 200) = k by omega,
        show 201 + (k - 100 - 200) = k - 100 + 1 by omega]
      rw [← getElem!_pos (staggeredSums (grid n)) (k - 100 + 1) (by rw [hs]; omega),
        staggeredSums_get _ _ (by omega)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem numeric_bound : 13948 * 10^13 ≤ (grid 32)[100]! := by decide +kernel
private theorem convex_of_weighted_deriv (a : ℝ) (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a)) (hf0 : ∀ x ∈ Ici a, 0 ≤ f x)
    (hg0 : ∀ x ∈ Ici a, 0 ≤ g x) (hfAnti : AntitoneOn f (Ici a))
    (hgAnti : AntitoneOn g (Ici a))
    (hd : ∀ x > a, HasDerivAt (fun t => t * f t) (-g x) x) :
    ConvexOn ℝ (Ici a) f := by
  have hquot (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt f (-(g x + f x) / x) x := by
    have hx0 : 0 < x := ha.trans hx
    have h := (hd x hx).div (hasDerivAt_id x) hx0.ne'
    have hval : (-g x * id x - x * f x * 1) / id x ^ 2 = -(g x + f x) / x := by
      dsimp [id]
      field_simp
      ring
    rw [hval] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx0] with t ht
    dsimp [id]
    exact (mul_div_cancel_left₀ (f t) (ne_of_gt ht)).symm
  apply MonotoneOn.convexOn_of_deriv (convex_Ici a) hf
  · rw [interior_Ici]
    exact fun x hx => (hquot x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx0 : 0 < x := ha.trans hx
    have hxi : x ∈ Ici a := mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx))
    have hyi : y ∈ Ici a := mem_Ici.mpr (le_of_lt (mem_Ioi.mp hy))
    rw [(hquot x hx).deriv, (hquot y hy).deriv, neg_div, neg_div, neg_le_neg_iff]
    calc
      (g y + f y) / y ≤ (g y + f y) / x :=
        div_le_div_of_nonneg_left (add_nonneg (hg0 y hyi) (hf0 y hyi)) hx0 hxy
      _ ≤ (g x + f x) / x :=
        div_le_div_of_nonneg_right (add_le_add (hgAnti hxi hyi hxy) (hfAnti hxi hyi hxy)) hx0.le

private theorem midpoint_integral_lower {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hi : IntervalIntegrable f volume a b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  have hr : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    convert (hi.comp_sub_left (a + b)).symm using 1 <;> ring
  have hm : ∀ x ∈ Icc a b, (2 : ℝ) * f ((a + b) / 2) ≤ f x + f (a + b - x) := by
    intro x hx
    have hrev : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hc := hf.2 hx hrev (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hc
    rw [show (1 / 2 : ℝ) * x + 1 / 2 * (a + b - x) = (a + b) / 2 by ring] at hc
    linarith
  have hbound := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi.add hr) hm
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hi hr,
    intervalIntegral.integral_comp_sub_left] at hbound
  simp only [smul_eq_mul] at hbound
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at hbound
  linarith

private theorem inverse_convex : ConvexOn ℝ (Ici 1) (fun x : ℝ => x⁻¹) := by
  apply convex_of_weighted_deriv 1 (by norm_num) (g := fun _ => 0)
  · exact continuousOn_inv₀.mono (fun x hx => by
      have : (1 : ℝ) ≤ x := hx
      exact ne_of_gt (by linarith))
  · intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    exact inv_nonneg.mpr (by linarith)
  · exact fun _ _ => le_rfl
  · intro x hx y _ hxy
    have hx1 : (1 : ℝ) ≤ x := hx
    exact inv_anti₀ (by linarith) hxy
  · exact fun _ _ _ _ _ => le_rfl
  · intro x hx
    have h := hasDerivAt_const x (1 : ℝ)
    simp only [neg_zero]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 0 < x by linarith)] with t ht
    exact mul_inv_cancel₀ (ne_of_gt ht)

private theorem fn_convex_small (n : ℕ) (hn : Odd n) :
    ConvexOn ℝ (Icc (1 : ℝ) 3) (bjsF306 n) := by
  have hi : ConvexOn ℝ (Icc (1 : ℝ) 3) (fun x : ℝ => x⁻¹) :=
    inverse_convex.subset Icc_subset_Ici_self (convex_Icc _ _)
  match n with
  | 0 => exact absurd hn (by decide)
  | 1 =>
    have h := (hi.smul (by norm_num : (0 : ℝ) ≤ 3)).add
      (convexOn_const (c := (-1 : ℝ)) (convex_Icc 1 3))
    refine h.congr (fun x hx => ?_)
    have hx0 : x ≠ 0 := by linarith [hx.1]
    simp only [Pi.add_apply, smul_eq_mul, bjsF306, ite_eq_left hx.2]
    field_simp
    ring
  | m + 2 =>
    let c := ∫ t in Ioi (3 : ℝ), bjsF306 (m + 1) (t - 1)
    have hc : 0 ≤ c := by
      have h := leaf306_fn_nonneg (m + 2) 1 (Or.inl ⟨hn, le_rfl⟩)
      simpa only [bjsF306, hn, show (1 : ℝ) ≤ 3 by norm_num, and_self, ite_true,
        div_one] using h
    refine (hi.smul hc).congr (fun x hx => ?_)
    simp only [smul_eq_mul, bjsF306, hn, hx.2, and_self, ite_true, div_eq_mul_inv]
    rfl

private theorem fn_convex_tail (n : ℕ) (hn : 1 ≤ n) :
    ConvexOn ℝ (Ici (if Odd n then 3 else 2 : ℝ)) (bjsF306 n) := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [odd_one, ite_true]
    refine (convexOn_const (c := (0 : ℝ)) (convex_Ici 3)).congr (fun x hx => ?_)
    symm
    exact fn_support1122 1 (by norm_num) x (by norm_num; exact hx)
  | m + 2 =>
    let a : ℝ := if Odd (m + 2) then 3 else 2
    have hdom (x : ℝ) (hx : x ∈ Ici a) :
        ((Odd (m + 2) ∧ 1 ≤ x) ∨ (Even (m + 2) ∧ 2 ≤ x)) ∧
        ((Odd (m + 1) ∧ 1 ≤ x - 1) ∨ (Even (m + 1) ∧ 2 ≤ x - 1)) := by
      have hxa : a ≤ x := hx
      rcases Nat.even_or_odd (m + 2) with he | ho
      · have hnodd := Nat.not_odd_iff_even.mpr he
        have hpodd : Odd (m + 1) := by
          rw [Nat.even_iff] at he
          rw [Nat.odd_iff]
          omega
        simp only [a, hnodd, ite_false] at hxa
        exact ⟨Or.inr ⟨he, hxa⟩, Or.inl ⟨hpodd, by linarith⟩⟩
      · have hpeven := even_of_odd_o8 m ho
        simp only [a, ho, ite_true] at hxa
        exact ⟨Or.inl ⟨ho, by linarith⟩, Or.inr ⟨hpeven, by linarith⟩⟩
    have ha : 0 < a := by unfold a; split <;> norm_num
    have hc : ContinuousOn (bjsF306 (m + 2)) (Ici a) := by
      rcases Nat.even_or_odd (m + 2) with he | ho
      · simp only [a, Nat.not_odd_iff_even.mpr he, ite_false]
        exact (contOn_fn_c8 (m + 2)).2 he
      · simp only [a, ho, ite_true]
        exact ((contOn_fn_c8 (m + 2)).1 ho).mono (Ici_subset_Ici.mpr (by norm_num))
    apply convex_of_weighted_deriv a ha (g := fun x => bjsF306 (m + 1) (x - 1)) hc
    · exact fun x hx => leaf306_fn_nonneg _ _ (hdom x hx).1
    · exact fun x hx => leaf306_fn_nonneg _ _ (hdom x hx).2
    · exact fun x hx y _ hxy => fn_antitone1122 _ (by omega) x y (hdom x hx).1 hxy
    · exact fun x hx y _ hxy => fn_antitone1122 _ (by omega) _ _ (hdom x hx).2 (by linarith)
    · intro x hx
      rcases Nat.even_or_odd (m + 2) with he | ho
      · exact deriv_term_even_d8 m he x (by simpa only [a, Nat.not_odd_iff_even.mpr he, ite_false] using hx)
      · have hx3 : 3 < x := by simpa only [a, ho, ite_true] using hx
        have hd := gOdd_deriv_o8 (m + 2) x
        simp only [gOdd'_o8, ho, show 2 ≤ m + 2 by omega, and_self, ite_true,
          show m + 2 - 2 = m by omega, phiExt_o8, max_eq_left hx3.le] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx3] with y hy
        exact (by simpa only [ho, ite_true] using (gOdd_eq_o8 (m + 2) y hy.le).symm)

private theorem grid_cell_lower (n j : ℕ) (hn : 1 ≤ n)
    (hj : (if Odd n then 101 else 201) ≤ j) :
    (2 / 100 : ℝ) * bjsF306 n ((if Odd n ∧ j = 300 then (301 : ℕ) else j : ℕ) / (100 : ℝ)) ≤
      ∫ x in ((j : ℝ) - 1) / 100..((j : ℝ) + 1) / 100, bjsF306 n x := by
  let a : ℝ := ((j : ℝ) - 1) / 100
  let b : ℝ := ((j : ℝ) + 1) / 100
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hspan : b - a = 2 / 100 := by dsimp [a, b]; ring
  have hmid : (a + b) / 2 = (j : ℝ) / 100 := by dsimp [a, b]; ring
  have hc : ContinuousOn (bjsF306 n) (Icc a b) := by
    rcases Nat.even_or_odd n with he | ho
    · have hjr : (201 : ℝ) ≤ j := by
        exact_mod_cast (by simpa only [Nat.not_odd_iff_even.mpr he, ite_false] using hj : 201 ≤ j)
      refine ((contOn_fn_c8 n).2 he).mono ?_
      exact fun x hx => by have := hx.1; dsimp [a] at this; show 2 ≤ x; linarith
    · have hjr : (101 : ℝ) ≤ j := by
        exact_mod_cast (by simpa only [ho, ite_true] using hj : 101 ≤ j)
      refine ((contOn_fn_c8 n).1 ho).mono ?_
      exact fun x hx => by have := hx.1; dsimp [a] at this; show 1 ≤ x; linarith
  have hi : IntervalIntegrable (bjsF306 n) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  change _ ≤ ∫ x in a..b, bjsF306 n x
  by_cases h : Odd n ∧ j = 300
  · have hb : b = (301 : ℝ) / 100 := by dsimp [b]; rw [h.2]; norm_num
    rw [ite_eq_left h, ← hspan, show ((301 : ℕ) : ℝ) = 301 by norm_num, ← hb]
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    intro x hx
    have hx1 : 1 ≤ x := by have := hx.1; dsimp [a] at this; rw [h.2] at this; norm_num at this; linarith
    exact fn_antitone1122 n hn x b (Or.inl ⟨h.1, hx1⟩) hx.2
  · rw [ite_eq_right h, ← hspan, ← hmid]
    apply midpoint_integral_lower hab _ hi
    rcases Nat.even_or_odd n with he | ho
    · have hjr : (201 : ℝ) ≤ j := by
        exact_mod_cast (by simpa only [Nat.not_odd_iff_even.mpr he, ite_false] using hj : 201 ≤ j)
      refine (fn_convex_tail n hn).subset ?_ (convex_Icc a b)
      simp only [Nat.not_odd_iff_even.mpr he, ite_false]
      exact fun x hx => by have := hx.1; dsimp [a] at this; show 2 ≤ x; linarith
    · have hjne : j ≠ 300 := fun heq => h ⟨ho, heq⟩
      by_cases hj3 : j < 300
      · have hjr : (101 : ℝ) ≤ j := by exact_mod_cast (by simpa only [ho, ite_true] using hj : 101 ≤ j)
        have hjr3 : (j : ℝ) ≤ 299 := by exact_mod_cast (show j ≤ 299 by omega)
        refine (fn_convex_small n ho).subset ?_ (convex_Icc a b)
        intro x hx
        have hlo := hx.1
        have hhi := hx.2
        dsimp [a] at hlo
        dsimp [b] at hhi
        exact ⟨by linarith, by linarith⟩
      · have hjr3 : (301 : ℝ) ≤ j := by exact_mod_cast (show 301 ≤ j by omega)
        refine (fn_convex_tail n hn).subset ?_ (convex_Icc a b)
        simp only [ho, ite_true]
        exact fun x hx => by have := hx.1; dsimp [a] at this; show 3 ≤ x; linarith


private theorem grid_lower (m k : ℕ) (hk : (if Odd (m + 1) then 100 else 200) ≤ k) :
    ((grid m)[k]! : ℝ) / (gridScale : ℝ) ≤ bjsF306 (m + 1) ((k : ℝ) / 100) := by
  induction m generalizing k with
  | zero =>
    have hk1 : 100 ≤ k := by simpa using hk
    have hkr : (100 : ℝ) ≤ k := by exact_mod_cast hk1
    by_cases hk3 : k < 301
    · have hk3r : (k : ℝ) ≤ 300 := by exact_mod_cast (show k ≤ 300 by omega)
      have hN := Nat.div_mul_le_self (gridScale * (300 - k)) k
      have hcast : ((gridScale * (300 - k) / k : ℕ) : ℝ) * k ≤
          (gridScale : ℝ) * (300 - (k : ℝ)) := by
        have hN' : ((((gridScale * (300 - k) / k : ℕ) * k : ℕ) : ℝ)) ≤
            ((gridScale * (300 - k) : ℕ) : ℝ) := by exact_mod_cast hN
        simpa only [Nat.cast_mul, Nat.cast_sub (show k ≤ 300 by omega), Nat.cast_ofNat] using hN'
      rw [grid_base_get k hk1 hk3]
      simp only [bjsF306, ite_eq_left (show (k : ℝ) / 100 ≤ 3 by linarith)]
      have hscale : (0 : ℝ) < (gridScale : ℝ) := by norm_num [gridScale]
      have hk0 : (0 : ℝ) < k := by linarith
      rw [div_le_div_iff₀ hscale (by positivity)]
      linarith
    · have hzero : (grid 0)[k]! = 0 := by
        apply getElem!_neg
        rw [grid_length]
        omega
      rw [hzero, Nat.cast_zero, zero_div]
      exact leaf306_fn_nonneg 1 _ (Or.inl ⟨odd_one, by linarith⟩)
  | succ m ih =>
    let n := m + 2
    have hnprev : 1 ≤ m + 1 := by omega
    let u := grid m
    let s : ℝ := (k : ℝ) / 100
    have hparity : Odd (m + 1) ↔ n % 2 = 0 := by
      rw [Nat.odd_iff]
      dsimp [n]
      omega
    have hodd : Odd n ↔ n % 2 ≠ 0 :=
      Nat.not_even_iff_odd.symm.trans (not_congr Nat.even_iff)
    have hklo : (if n % 2 = 0 then 200 else 100) ≤ k := by
      by_cases he : n % 2 = 0
      · have hne : ¬ Odd (m + 1 + 1) := fun h => (hodd.mp h) he
        simpa only [he, ite_true, hne, ite_false] using hk
      · have ho : Odd (m + 1 + 1) := hodd.mpr he
        simpa only [he, ite_false, ho, ite_true] using hk
    have hk100 : 100 ≤ k := by split at hklo <;> omega
    have hkr : (100 : ℝ) ≤ k := by exact_mod_cast hk100
    have hspos : 0 < s := by dsimp [s]; linarith
    have hdom : (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) := by
      by_cases he : n % 2 = 0
      · have hk200 : 200 ≤ k := by simpa only [he, ite_true] using hklo
        have hr : (200 : ℝ) ≤ k := by exact_mod_cast hk200
        exact Or.inr ⟨Nat.even_iff.mpr he, by dsimp [s]; linarith⟩
      · exact Or.inl ⟨hodd.mpr he, by dsimp [s]; linarith⟩
    by_cases hkin : k < (grid (m + 1)).length
    · let start := if n % 2 = 0 then k else max k 300
      let first := start - 100 + 1
      let len := (u.length - first + 1) / 2
      let z (i : ℕ) : ℝ := ((start : ℝ) + 2 * i) / 100
      let sample (j : ℕ) : ℕ := if Odd (m + 1) ∧ j = 300 then 301 else j
      let f : ℝ → ℝ := bjsF306 (m + 1)
      let φ : ℝ → ℝ := fun t => f (t - 1)
      let G : ℝ := gridScale
      have hG : 0 < G := by norm_num [G, gridScale]
      have hz (i : ℕ) : z 0 ≤ z i := by
        dsimp [z]
        have : (0 : ℝ) ≤ i := by positivity
        linarith
      have hzi (i : ℕ) : z i ≤ z (i + 1) := by dsimp [z]; push_cast; linarith
      have hjlo (i : ℕ) : (if Odd (m + 1) then 101 else 201) ≤ first + 2 * i := by
        dsimp [first, start]
        by_cases he : n % 2 = 0
        · simp only [hparity.mpr he, ite_true, he] at hklo ⊢
          omega
        · simp only [he, hparity.not.mpr he, ite_false]
          have := le_max_right k 300
          omega
      have hstart : 200 ≤ start := by
        dsimp [start]
        split
        · rename_i he
          simpa only [he, ite_true] using hklo
        · exact (by norm_num : 200 ≤ 300).trans (le_max_right _ _)
      have hstartR : (200 : ℝ) ≤ start := by exact_mod_cast hstart
      have hz2 : (2 : ℝ) ≤ z 0 := by dsimp [z]; linarith
      have hzdom (t : ℝ) (ht : z 0 ≤ t) :
          (Odd (m + 1) ∧ 1 ≤ t - 1) ∨ (Even (m + 1) ∧ 2 ≤ t - 1) := by
        rcases Nat.even_or_odd (m + 1) with he | ho
        · have hnot : ¬ n % 2 = 0 := fun h => (Nat.not_odd_iff_even.mpr he) (hparity.mpr h)
          have h300 : (300 : ℝ) ≤ start := by
            exact_mod_cast (by simpa only [start, hnot, ite_false] using le_max_right k 300)
          exact Or.inr ⟨he, by dsimp [z] at ht; linarith⟩
        · exact Or.inl ⟨ho, by linarith⟩
      have hcont : ContinuousOn φ (Ici (z 0)) := by
        apply contOn_shift_c8
        rcases Nat.even_or_odd (m + 1) with he | ho
        · have hh : 2 ≤ z 0 - 1 := by
            rcases hzdom (z 0) le_rfl with h | h
            · exact absurd h.1 (Nat.not_odd_iff_even.mpr he)
            · exact h.2
          exact ((contOn_fn_c8 (m + 1)).2 he).mono (Ici_subset_Ici.mpr hh)
        · exact ((contOn_fn_c8 (m + 1)).1 ho).mono (Ici_subset_Ici.mpr (by linarith))
      have hin : IntegrableOn φ (Ioi (z 0)) :=
        integrableOn_shift_c8 (m + 1) hnprev (z 0) (by linarith)
          (hcont.mono Ioi_subset_Ici_self) (fun t ht => hzdom t (le_of_lt ht))
      have hcell (i : ℕ) :
          (2 / 100 : ℝ) * ((u[sample (first + 2 * i)]! : ℕ) : ℝ) / G ≤
            ∫ t in z i..z (i + 1), φ t := by
        let j := first + 2 * i
        have hjs : (if Odd (m + 1) then 100 else 200) ≤ sample j := by
          have hj := hjlo i
          by_cases ho : Odd (m + 1)
          · simp only [ho, ite_true] at hj ⊢
            unfold sample
            split <;> omega
          · simp only [ho, ite_false] at hj ⊢
            simpa only [sample, ho, false_and, ite_false] using (show 200 ≤ j by omega)
        have hc := grid_cell_lower (m + 1) j hnprev (hjlo i)
        have hL : z i - 1 = ((j : ℝ) - 1) / 100 := by
          dsimp [z, j, first]
          have h100 : 100 ≤ start := by omega
          push_cast [Nat.cast_sub h100]
          ring
        have hR : z (i + 1) - 1 = ((j : ℝ) + 1) / 100 := by
          dsimp [z, j, first]
          have h100 : 100 ≤ start := by omega
          push_cast [Nat.cast_sub h100]
          ring
        calc
          _ = (2 / 100 : ℝ) * ((u[sample j]! : ℕ) / G) := by ring
          _ ≤ (2 / 100 : ℝ) * f ((sample j : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left (ih _ hjs) (by norm_num)
          _ ≤ ∫ x in ((j : ℝ) - 1) / 100..((j : ℝ) + 1) / 100, f x := hc
          _ = ∫ t in z i..z (i + 1), φ t := by
            dsimp only [φ]
            rw [intervalIntegral.integral_comp_sub_right, hL, hR]
      have hsum : (2 / 100 : ℝ) *
          ((∑ i ∈ range len, u[sample (first + 2 * i)]! : ℕ) : ℝ) / G ≤
            ∫ t in Ioi (z 0), φ t := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
        calc
          _ ≤ ∑ i ∈ range len, ∫ t in z i..z (i + 1), φ t :=
            sum_le_sum fun i _ => hcell i
          _ = ∫ t in z 0..z len, φ t := by
            apply intervalIntegral.sum_integral_adjacent_intervals
            intro i _
            apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hzi i)).mpr
            exact hin.mono_set fun t ht => (hz i).trans_lt ht.1
          _ ≤ ∫ t in Ioi (z 0), φ t := by
            rw [← intervalIntegral.integral_Ioi_sub_Ioi hin (hz len)]
            apply sub_le_self
            exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
              leaf306_fn_nonneg _ _ (hzdom t ((hz len).trans (le_of_lt ht)))
      have hform : bjsF306 (m + 2) s = (∫ t in Ioi (z 0), φ t) / s := by
        rw [bjsF306]
        by_cases he : n % 2 = 0
        · have hno : ¬ Odd (m + 2) := fun h => (hodd.mp h) he
          simp only [hno, false_and, ite_false, z, start, he, ite_true, Nat.cast_zero, mul_zero,
            add_zero]
          rfl
        · have ho : Odd (m + 2) := hodd.mpr he
          by_cases hk300 : k ≤ 300
          · have hs3 : s ≤ 3 := by
              have hr : (k : ℝ) ≤ 300 := by exact_mod_cast hk300
              dsimp [s]; linarith
            simp only [ho, hs3, and_self, ite_true, z, start, he, ite_false,
              max_eq_right hk300, Nat.cast_zero, mul_zero, add_zero]
            norm_num [φ, f]
          · have hs3 : ¬ s ≤ 3 := by
              have hr : (300 : ℝ) < k := by exact_mod_cast (show 300 < k by omega)
              dsimp [s]; linarith
            simp only [ho, hs3, and_false, ite_false, z, start, he,
              max_eq_left (show 300 ≤ k by omega), Nat.cast_zero, mul_zero, add_zero]
            rfl
      let T : ℕ := ∑ i ∈ range len, u[sample (first + 2 * i)]!
      have hrec : (grid (m + 1))[k]! = 2 * T / k := by
        simpa only [T, u, len, first, start, n, sample, hparity] using grid_step_get m k hklo hkin
      have hround : ((grid (m + 1))[k]! : ℝ) / G * s ≤ (2 / 100 : ℝ) * (T : ℝ) / G := by
        rw [hrec]
        have hnat := Nat.div_mul_le_self (2 * T) k
        have hR : ((2 * T / k : ℕ) : ℝ) * k ≤ 2 * (T : ℝ) := by exact_mod_cast hnat
        dsimp [s]
        apply (le_div_iff₀ hG).mpr
        calc
          _ = (((2 * T / k : ℕ) : ℝ) * k) / 100 := by field_simp
          _ ≤ _ := by linarith
      change _ ≤ bjsF306 (m + 2) s
      rw [hform]
      exact (le_div_iff₀ hspos).mpr (hround.trans hsum)
    · rw [getElem!_neg (grid (m + 1)) k hkin]
      simp only [default, Nat.cast_zero, zero_div]
      exact leaf306_fn_nonneg _ _ hdom

/-- Certified lower bound for the Table 2 test at n equal to 33 and s equal to 1.
BJS pages 6 to 8, displays 15 to 18 and 21. -/
theorem bjs_f33_lower714 : (0.000013948 : ℝ) ≤ bjsF306 33 1 := by
  have h := grid_lower 32 100 (by decide)
  have hc : ((13948 * 10^13 : ℕ) : ℝ) ≤ ((grid 32)[100]! : ℝ) := by exact_mod_cast numeric_bound
  have hG : (0 : ℝ) < (gridScale : ℝ) := by norm_num [gridScale]
  have hh := div_le_div_of_nonneg_right hc hG.le
  rw [show ((100 : ℕ) : ℝ) / 100 = 1 by norm_num] at h
  calc
    (0.000013948 : ℝ) = ((13948 * 10^13 : ℕ) : ℝ) / (gridScale : ℝ) := by
      norm_num [gridScale]
    _ ≤ _ := hh.trans h

/-- The numerical claim of BJS Lemma 7 fails for Table 2 at n equal to 33 and s equal to 1.
The same witness defeats the odd grid certificate at i equal to zero. -/
theorem bjs_lemma7_counterexample714 :
    2 * exp 2 * bjsC306 33 ^ (33 - 1) * LeanLab.ChenExplicit.hSieve 1 < bjsF306 33 1 ∧
    2 * exp 2 * bjsC306 33 ^ (33 - 1) * LeanLab.ChenExplicit.hSieve (1 + 1 / 1000) <
      bjsF306 33 1 := by
  have hexp : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
  have h1 : LeanLab.ChenExplicit.hSieve 1 = exp (-2) := by norm_num [LeanLab.ChenExplicit.hSieve]
  rw [h1, hSieve_at_1001_1122, bjsC306_at_33_1122]
  refine ⟨?_, ?_⟩ <;>
    calc
      _ = 2 * (0.69 : ℝ) ^ (33 - 1 : ℕ) := by
        calc
          _ = 2 * (0.69 : ℝ) ^ (33 - 1 : ℕ) * (exp 2 * exp (-2)) := by ring
          _ = _ := by rw [hexp, mul_one]
      _ < 0.000013948 := by norm_num
      _ ≤ _ := bjs_f33_lower714

/-- The sealed BJS Lemma 7 statement fails at index 33 and argument 1. -/
theorem not_leaf306_lemma7_714 :
    ¬ (∀ (n : ℕ), 2 ≤ n → n ≤ 500 → ∀ (s : ℝ),
      (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s) := by
  intro h
  exact (not_le_of_gt bjs_lemma7_counterexample714.1)
    (h 33 (by norm_num) (by norm_num) 1 (Or.inl ⟨by decide, le_rfl⟩))

/-- The sealed odd grid statement fails at index 33 and grid index zero. -/
theorem not_lemma7_grid_odd1122_714 :
    ¬ (∀ n : ℕ, 3 ≤ n → n ≤ 500 → Odd n → ∀ i : ℕ, i < 1000 * (n + 1) →
      bjsF306 n (1 + (i : ℝ) / 1000) ≤
        2 * exp 2 * bjsC306 n ^ (n - 1) * LeanLab.ChenExplicit.hSieve
          (1 + ((i : ℝ) + 1) / 1000)) := by
  intro h
  have hw := h 33 (by norm_num) (by norm_num) (by decide) 0 (by norm_num)
  simp only [Nat.cast_zero, zero_div, add_zero, zero_add] at hw
  exact (not_le_of_gt bjs_lemma7_counterexample714.2) hw

#print axioms grid_length
#print axioms staggeredFold_eq
#print axioms staggeredSums_get
#print axioms grid_base_get
#print axioms grid_step_get
#print axioms numeric_bound
#print axioms convex_of_weighted_deriv
#print axioms midpoint_integral_lower
#print axioms inverse_convex
#print axioms fn_convex_small
#print axioms fn_convex_tail
#print axioms grid_cell_lower
#print axioms grid_lower
#print axioms bjs_f33_lower714
#print axioms bjs_lemma7_counterexample714
#print axioms not_leaf306_lemma7_714
#print axioms not_lemma7_grid_odd1122_714

end LeanLab.Cai2002
