/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Test the index 33 entry of BJS Table 2 against display 18.
https://arxiv.org/abs/2207.09452v6 -/
import LeanLab.BS2022GRH.SPLIT_lower_stopping_even
import LeanLab.BS2022GRH.SPLIT_delay_odd_tsum_le
import Mathlib.Analysis.Convex.Mul

namespace LeanLab.BS2022GRH.RosserDelayTable883

open Real Finset Set MeasureTheory intervalIntegral Decomp327a

private def domainStart (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 2

private theorem domainStart_pos (n : ℕ) : 0 < domainStart n := by
  unfold domainStart
  split <;> decide

private theorem child_domain_le (n : ℕ) (s : ℝ) (hs : (domainStart (n + 2) : ℝ) ≤ s) :
    (domainStart (n + 1) : ℝ) + 1 ≤ if (n + 2) % 2 = 1 then max s 3 else s := by
  by_cases hn : (n + 2) % 2 = 1
  · have hp : (n + 1) % 2 ≠ 1 := by omega
    rw [ite_eq_left hn]
    simp only [domainStart, ite_eq_right hp, Nat.cast_ofNat]
    linarith [le_max_right s (3 : ℝ)]
  · have hp : (n + 1) % 2 = 1 := by omega
    rw [ite_eq_right hn]
    simp only [domainStart, ite_eq_left hp, ite_eq_right hn, Nat.cast_ofNat, Nat.cast_one] at hs ⊢
    linarith

private theorem integral_tail_integrable {f : ℝ → ℝ} {a c : ℝ}
    (ha : c ≤ a) (hf : AntitoneOn f (Ici c)) {b : ℝ}
    (hzero : ∀ t, b ≤ t → f t = 0) : IntegrableOn f (Ioi a) := by
  let M := max a b
  have hI : IntegrableOn f (Ioc a M) :=
    ((hf.mono (fun _ h => ha.trans h.1)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← integrable_indicator_iff measurableSet_Ioi] at ⊢
  rw [← integrable_indicator_iff measurableSet_Ioc] at hI
  convert hI using 1
  funext t
  by_cases ht : a < t
  · by_cases htM : t ≤ M
    · simp [ht, htM]
    · have hbt : b ≤ t := (le_max_right a b).trans (le_of_not_ge htM)
      simp [ht, htM, hzero t hbt]
  · simp [ht]

private theorem delay_antitone (n : ℕ) :
    AntitoneOn (delayTerm n) (Ici (domainStart n : ℝ)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [delayTerm, AntitoneOn]
  | one =>
    intro a ha b hb hab
    have ha1 : 1 ≤ a := by simpa [domainStart] using ha
    have hb1 : 1 ≤ b := ha1.trans hab
    simp only [delayTerm]
    calc
      _ ≤ max (3 - a) 0 / b := div_le_div_of_nonneg_right
        (max_le_max_right _ (by linarith)) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) hab
  | more n _ ih =>
    let j (x : ℝ) := if (n + 2) % 2 = 1 then max x 3 else x
    let g (t : ℝ) := delayTerm (n + 1) (t - 1)
    have hg : AntitoneOn g (Ici ((domainStart (n + 1) : ℝ) + 1)) := by
      intro x hx y hy hxy
      exact ih (by rw [Set.mem_Ici]; linarith [Set.mem_Ici.mp hx])
        (by rw [Set.mem_Ici]; linarith [Set.mem_Ici.mp hy]) (sub_le_sub_right hxy 1)
    have hg0 (t : ℝ) (ht : (domainStart (n + 1) : ℝ) + 1 ≤ t) : 0 ≤ g t := by
      apply delayTerm_nonneg
      unfold domainStart at ht
      split_ifs at ht ⊢ <;> norm_num at ht ⊢ <;> linarith
    intro a ha b hb hab
    have ha0 : 0 < a :=
      (show (0 : ℝ) < domainStart (n + 2) by exact_mod_cast domainStart_pos (n + 2)).trans_le ha
    have hja := child_domain_le n a ha
    have hjb := child_domain_le n b hb
    have hj : j a ≤ j b := by
      dsimp [j]
      split_ifs
      · exact max_le_max_right 3 hab
      · exact hab
    have hi : IntegrableOn g (Ioi (j a)) :=
      integral_tail_integrable hja hg (b := (n : ℝ) + 4) (fun t ht =>
        delayTerm_eq_zero_of_endpoint _ _ (by push_cast; linarith))
    have htail : (∫ t in Ioi (j b), g t) ≤ ∫ t in Ioi (j a), g t := by
      apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hg0 t (hja.trans (mem_Ioi.mp ht).le)
      · exact (Set.Ioi_subset_Ioi hj).eventuallySubset
    have hnonneg : 0 ≤ ∫ t in Ioi (j b), g t :=
      setIntegral_nonneg measurableSet_Ioi (fun t ht => hg0 t (hjb.trans (mem_Ioi.mp ht).le))
    rw [delayTerm, delayTerm]
    calc
      _ ≤ (∫ t in Ioi (j b), g t) / a := div_le_div_of_nonneg_left hnonneg ha0 hab
      _ ≤ _ := div_le_div_of_nonneg_right htail ha0.le

private theorem tailConvex {f : ℝ → ℝ} {c B : ℝ} (hf : AntitoneOn f (Ici c))
    (hzero : ∀ t, B ≤ t → f t = 0) :
    ConvexOn ℝ (Ici c) (fun a => ∫ t in Ioi a, f t) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici c)
  intro a b d ha hd hab hbd
  have hb : c ≤ b := ha.trans hab.le
  have haI := integral_tail_integrable ha hf hzero
  have hbI := integral_tail_integrable hb hf hzero
  have hi₁ := integral_Ioi_sub_Ioi haI hab.le
  have hi₂ := integral_Ioi_sub_Ioi hbI hbd.le
  have hm₁ : (b - a) * f b ≤ ∫ t in a..b, f t := by
    rw [← show (∫ _ in a..b, f b) = (b - a) * f b by simp]
    exact integral_mono_on hab.le intervalIntegrable_const
      ((hf.mono (by rw [uIcc_of_le hab.le]; exact fun _ h => ha.trans h.1)).intervalIntegrable)
      (fun t ht => hf (ha.trans ht.1) hb ht.2)
  have hm₂ : (∫ t in b..d, f t) ≤ (d - b) * f b := by
    rw [← show (∫ _ in b..d, f b) = (d - b) * f b by simp]
    exact integral_mono_on hbd.le
      ((hf.mono (by rw [uIcc_of_le hbd.le]; exact fun _ h => hb.trans h.1)).intervalIntegrable)
      intervalIntegrable_const (fun t ht => hf hb (hb.trans ht.1) ht.1)
  calc
    _ ≤ -f b := (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith [hi₁, hm₁])
    _ ≤ _ := (le_div_iff₀ (sub_pos.mpr hbd)).2 (by linarith [hi₂, hm₂])

private theorem delay_convex_piece (n : ℕ) {a b : ℝ}
    (ha : (domainStart n : ℝ) ≤ a) (hside : n % 2 ≠ 1 ∨ b ≤ 3 ∨ 3 ≤ a) :
    ConvexOn ℝ (Icc a b) (delayTerm n) := by
  have hapos : 0 < a := (show (0 : ℝ) < domainStart n by
    exact_mod_cast domainStart_pos n).trans_le ha
  have hinv0 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x⁻¹) := by
    simpa using (convexOn_zpow (-1) : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ (-1 : ℤ)))
  have hinv : ConvexOn ℝ (Icc a b) (fun x : ℝ => x⁻¹) :=
    hinv0.subset (fun _ ht => hapos.trans_le ht.1) (convex_Icc a b)
  have hInvAnti : AntitoneOn (fun x : ℝ => x⁻¹) (Icc a b) :=
    fun _ hx _ _ hxy => inv_anti₀ (hapos.trans_le hx.1) hxy
  have hmul (f : ℝ → ℝ) (hconv : ConvexOn ℝ (Icc a b) f)
      (hanti : AntitoneOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 ≤ f x) :
      ConvexOn ℝ (Icc a b) (fun x => f x / x) := by
    simp only [div_eq_mul_inv]
    change ConvexOn ℝ (Icc a b) (f * fun x : ℝ => x⁻¹)
    exact hconv.mul hinv hpos (fun _ hx => inv_nonneg.mpr (hapos.trans_le hx.1).le)
      (hanti.monovaryOn hInvAnti)
  rcases n with _ | _ | n
  · exact convexOn_const 0 (convex_Icc a b)
  · have hmax : ConvexOn ℝ (Icc a b) (fun x : ℝ => max (3 - x) 0) := by
      exact ((convexOn_const 3 (convex_Icc a b)).sub (concaveOn_id (convex_Icc a b))).sup
        (convexOn_const 0 (convex_Icc a b))
    exact hmul _ hmax (fun _ _ _ _ hxy => max_le_max_right 0 (sub_le_sub_left hxy 3))
      (fun _ _ => le_max_right _ _)
  · let j (x : ℝ) := if (n + 2) % 2 = 1 then max x 3 else x
    let g (t : ℝ) := delayTerm (n + 1) (t - 1)
    let F (x : ℝ) := ∫ t in Ioi x, g t
    let c : ℝ := (domainStart (n + 1) : ℝ) + 1
    have hg : AntitoneOn g (Ici c) := by
      intro x hx y hy hxy
      have hx' : (domainStart (n + 1) : ℝ) + 1 ≤ x := hx
      have hy' : (domainStart (n + 1) : ℝ) + 1 ≤ y := hy
      exact delay_antitone (n + 1) (by show _ ≤ x - 1; linarith)
        (by show _ ≤ y - 1; linarith) (sub_le_sub_right hxy 1)
    have hzero (t : ℝ) (ht : (n : ℝ) + 4 ≤ t) : g t = 0 :=
      delayTerm_eq_zero_of_endpoint _ _ (by push_cast; linarith)
    have hFconv : ConvexOn ℝ (Ici c) F := tailConvex hg hzero
    have hg0 (t : ℝ) (ht : c ≤ t) : 0 ≤ g t := by
      apply delayTerm_nonneg
      dsimp [c, domainStart] at ht
      split_ifs at ht ⊢ <;> norm_num at ht ⊢ <;> linarith
    have hjmin (x : ℝ) (hx : x ∈ Icc a b) : c ≤ j x :=
      child_domain_le n x (ha.trans hx.1)
    have hjmono : Monotone j := by
      intro x y hxy
      unfold j
      split_ifs
      · exact max_le_max_right 3 hxy
      · exact hxy
    have hFanti : AntitoneOn (fun x => F (j x)) (Icc a b) := by
      intro x hx y hy hxy
      have hi := integral_tail_integrable (hjmin x hx) hg hzero
      exact setIntegral_mono_set hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hg0 t ((hjmin x hx).trans (Set.mem_Ioi.mp ht).le))
        (Set.Ioi_subset_Ioi (hjmono hxy)).eventuallySubset
    have hconv : ConvexOn ℝ (Icc a b) (fun x => F (j x)) := by
      rcases hside with hnot | hlow | hhigh
      · refine (hFconv.subset (fun x hx => ?_) (convex_Icc a b)).congr (fun x hx => ?_)
        · simpa only [Set.mem_Ici, j, ite_eq_right hnot] using hjmin x hx
        · simp only [j, ite_eq_right hnot]
      · by_cases hn : (n + 2) % 2 = 1
        · refine (convexOn_const (F 3) (convex_Icc a b)).congr (fun x hx => ?_)
          simp only [j, ite_eq_left hn, max_eq_right (hx.2.trans hlow)]
        · refine (hFconv.subset (fun x hx => ?_) (convex_Icc a b)).congr (fun x hx => ?_)
          · simpa only [Set.mem_Ici, j, ite_eq_right hn] using hjmin x hx
          · simp only [j, ite_eq_right hn]
      · have hjid (x : ℝ) (hx : x ∈ Icc a b) : j x = x := by
          unfold j
          split_ifs
          · exact max_eq_left (hhigh.trans hx.1)
          · rfl
        exact (hFconv.subset (fun x hx => (hjid x hx) ▸ hjmin x hx)
          (convex_Icc a b)).congr (fun x hx => by rw [hjid x hx])
    exact hmul _ hconv hFanti (fun x hx => setIntegral_nonneg measurableSet_Ioi
      (fun t ht => hg0 t ((hjmin x hx).trans (Set.mem_Ioi.mp ht).le)))

private theorem midpoint_integral_lower {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ConvexOn ℝ (Icc a b) f) (hi : IntervalIntegrable f volume a b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ t in a..b, f t := by
  have hir : IntervalIntegrable (fun t : ℝ => f (a + b - t)) volume a b := by
    convert (hi.comp_sub_left (a + b)).symm using 1 <;> ring
  have hconv t (ht : t ∈ Icc a b) :
      2 * f ((a + b) / 2) ≤ f t + f (a + b - t) := by
    have hr : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := hc.2 ht hr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * t + 1 / 2 * (a + b - t) = (a + b) / 2 by ring] at h
    linarith
  have h := integral_mono_on hab intervalIntegrable_const (hi.add hir) hconv
  rw [integral_add hi hir, integral_comp_sub_left] at h
  have heq (t : ℝ) : ∫ _ in a..b, t = (b - a) * t := by simp
  rw [heq, show a + b - b = a by ring, show a + b - a = b by ring] at h
  linarith

private def scale : ℕ := 10 ^ 15

private def rowSize (k n : ℕ) : ℕ := (if n % 2 = 1 then 7 else 6) * k + 1

private def midStep (boundary : ℕ) (s : ℕ × ℕ × ℕ) (a : ℕ) : ℕ × ℕ × ℕ :=
  (s.1 + 1, s.2.2, if s.1 = 0 ∨ s.1 = boundary then s.2.2 + a else s.2.1 + 2 * a)

/-- Accumulate the two preceding integral bounds. Use one right rectangle at
the first cell and at any pair whose midpoint is at the change of convexity. -/
private def midpointSums (boundary : ℕ) (l : List ℕ) : List ℕ :=
  (l.scanl (midStep boundary) (0, 0, 0)).map (·.2.2)

private def accumulated (boundary : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => (l[0]?).getD 0
  | i + 2 =>
    if i + 1 = boundary then accumulated boundary l (i + 1) + (l[i + 1]?).getD 0
    else accumulated boundary l i + 2 * (l[i + 1]?).getD 0

private theorem midpointSums_get (boundary : ℕ) (l : List ℕ) (m : ℕ) (hm : m ≤ l.length) :
    (midpointSums boundary l)[m]? = some (accumulated boundary l m) := by
  have hs (i : ℕ) (hi : i ≤ l.length) :
      (l.scanl (midStep boundary) (0, 0, 0))[i]? =
        some (i, accumulated boundary l (i - 1), accumulated boundary l i) := by
    induction i with
    | zero => simp [accumulated]
    | succ i ih =>
      have hil : i < l.length := by omega
      rw [List.getElem?_succ_scanl, ih hil.le, getElem?_pos l i hil]
      cases i with
      | zero => simp [accumulated, midStep, getElem?_pos l 0 hil]
      | succ i =>
        simp only [Option.bind_some, Option.map_some, midStep, Nat.succ_ne_zero, false_or,
          Nat.add_sub_cancel, accumulated, getElem?_pos l (i + 1) hil, Option.getD_some]
  rw [midpointSums, List.getElem?_map, hs m hm, Option.map_some]

/-- The finite lower quadrature is stored from the largest parameter to the
start of each parity domain. The cutoff at eight makes every row finite. -/
private def rows (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => (List.range (rowSize k 1)).map (fun i => scale * (3 * k - (8 * k - i)) / (8 * k - i))
  | n + 2 =>
    let sums := (midpointSums (if (n + 2) % 2 = 1 then 0 else 5 * k) (rows k (n + 1))).drop k
    let selected := if (n + 2) % 2 = 1 then
      sums.take (5 * k + 1) ++ List.replicate (2 * k) ((sums[5 * k]?).getD 0) else sums
    selected.zipWith (fun a i => a / (8 * k - i)) (List.range (rowSize k (n + 2)))

private theorem rows_length (k n : ℕ) (hn : 0 < n) :
    (rows k n).length = rowSize k n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp [rows]
  | more n _ ih =>
    rw [rows, List.length_zipWith, List.length_range]
    have hlen := ih (by omega)
    by_cases h : (n + 2) % 2 = 1
    · have he : (n + 1) % 2 ≠ 1 := by omega
      simp only [ite_eq_left h, List.length_append, List.length_take, List.length_drop, midpointSums,
        List.length_map, List.length_scanl, List.length_replicate, hlen, rowSize, ite_eq_right he]
      omega
    · have ho : (n + 1) % 2 = 1 := by omega
      simp only [ite_eq_right h, List.length_drop, midpointSums, List.length_map,
        List.length_scanl, hlen, rowSize, ite_eq_left ho]
      omega

private theorem row_step (k n i : ℕ) (hi : i < rowSize k (n + 2)) :
    ((rows k (n + 2))[i]?).getD 0 =
      accumulated (if (n + 2) % 2 = 1 then 0 else 5 * k) (rows k (n + 1))
        (k + if (n + 2) % 2 = 1 then min i (5 * k) else i) / (8 * k - i) := by
  let l := rows k (n + 1)
  let b := if (n + 2) % 2 = 1 then 0 else 5 * k
  let a := (midpointSums b l).drop k
  let j := if (n + 2) % 2 = 1 then min i (5 * k) else i
  have hl : l.length = rowSize k (n + 1) := rows_length k (n + 1) (by omega)
  have hj : k + j ≤ l.length := by
    rw [hl]
    by_cases ho : (n + 2) % 2 = 1
    · have he : (n + 1) % 2 ≠ 1 := by omega
      simp only [j, ite_eq_left ho, rowSize, ite_eq_right he]
      omega
    · have he : (n + 1) % 2 = 1 := by omega
      simp only [j, ite_eq_right ho, rowSize, ite_eq_left he]
      simp only [rowSize, ite_eq_right ho] at hi
      omega
  have ha (t : ℕ) (ht : k + t ≤ l.length) : a[t]? = some (accumulated b l (k + t)) := by
    change ((midpointSums b l).drop k)[t]? = _
    rw [List.getElem?_drop, midpointSums_get b l (k + t) ht]
  have hselected :
      (if (n + 2) % 2 = 1 then a.take (5 * k + 1) ++
        List.replicate (2 * k) ((a[5 * k]?).getD 0) else a)[i]? =
          some (accumulated b l (k + j)) := by
    by_cases ho : (n + 2) % 2 = 1
    · simp only [ite_eq_left ho]
      have haLen : (a.take (5 * k + 1)).length = 5 * k + 1 := by
        have he : (n + 1) % 2 ≠ 1 := by omega
        simp only [a, List.length_take, List.length_drop, midpointSums, List.length_map,
          List.length_scanl, hl, rowSize, ite_eq_right he]
        omega
      by_cases hji : i ≤ 5 * k
      · have heq : j = i := by simp only [j, ite_eq_left ho, min_eq_left hji]
        rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega), heq]
        exact ha _ (by omega)
      · have heq : j = 5 * k := by simp only [j, ite_eq_left ho, min_eq_right (by omega : 5 * k ≤ i)]
        simp only [rowSize, ite_eq_left ho] at hi
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega), heq,
          ha _ (by omega), Option.getD_some]
    · simp only [ite_eq_right ho]
      have heq : j = i := ite_eq_right ho
      rw [heq]
      exact ha _ (by omega)
  change ((List.zipWith (fun a i => a / (8 * k - i))
    (if (n + 2) % 2 = 1 then a.take (5 * k + 1) ++
      List.replicate (2 * k) ((a[5 * k]?).getD 0) else a) (List.range (rowSize k (n + 2))))[i]?).getD 0 = _
  rw [List.getElem?_zipWith, hselected, List.getElem?_range hi]
  rfl

private theorem cast_div_le (a j : ℕ) (hj : 0 < j) :
    ((a / j : ℕ) : ℝ) ≤ (a : ℝ) / j :=
  (le_div_iff₀ (by exact_mod_cast hj)).2 (by exact_mod_cast Nat.div_mul_le_self a j)

private noncomputable def coord (k i : ℕ) : ℝ := 8 - (i : ℝ) / k

private theorem coord_antitone (k : ℕ) : Antitone (coord k) := by
  intro i j hij
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) 8

private theorem prefix_sound (k n : ℕ) (l : List ℕ) (hk : 0 < k) (m : ℕ)
    (hstart : (domainStart n : ℝ) ≤ coord k m)
    (hpoints : ∀ i < m, (((l[i]?).getD 0 : ℕ) : ℝ) / scale ≤ delayTerm n (coord k i)) :
    (accumulated (if n % 2 = 1 then 5 * k else 0) l m : ℝ) / scale / k ≤
      ∫ t in coord k m..8, delayTerm n t := by
  let f := delayTerm n
  let boundary := if n % 2 = 1 then 5 * k else 0
  let q := coord k
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq : Antitone q := coord_antitone k
  have hq8 (i : ℕ) : q i ≤ 8 := sub_le_self _ (by positivity)
  have hint {a b : ℝ} (ha : (domainStart n : ℝ) ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    ((delay_antitone n).mono (by rw [uIcc_of_le hab]; exact fun _ h => ha.trans h.1)).intervalIntegrable
  have extend {i j : ℕ} (hij : i ≤ j) (hj : (domainStart n : ℝ) ≤ q j) {A B : ℝ}
      (hA : A ≤ ∫ t in q i..8, f t) (hB : B ≤ ∫ t in q j..q i, f t) :
      B + A ≤ ∫ t in q j..8, f t := by
    apply (add_le_add hB hA).trans_eq
    exact integral_add_adjacent_intervals (hint hj (hq hij)) (hint (hj.trans (hq hij)) (hq8 i))
  have oneCell (i : ℕ) (hi : (domainStart n : ℝ) ≤ q (i + 1)) :
      f (q i) / k ≤ ∫ t in q (i + 1)..q i, f t := by
    have hqi : q (i + 1) ≤ q i := hq (by omega)
    have he : q i - q (i + 1) = 1 / (k : ℝ) := by
      simp only [q, coord, Nat.cast_add, Nat.cast_one]
      ring
    calc
      _ = ∫ _ in q (i + 1)..q i, f (q i) := by simp [he, div_eq_mul_inv, mul_comm]
      _ ≤ _ := integral_mono_on hqi intervalIntegrable_const (hint hi hqi)
        (fun x hx => delay_antitone n (hi.trans hx.1) (hi.trans hqi) hx.2)
  have twoCells (i : ℕ) (hi : (domainStart n : ℝ) ≤ q (i + 2))
      (hb : i + 1 ≠ boundary) :
      2 * f (q (i + 1)) / k ≤ ∫ t in q (i + 2)..q i, f t := by
    have hqi : q (i + 2) ≤ q i := hq (by omega)
    have hside : n % 2 ≠ 1 ∨ q i ≤ 3 ∨ 3 ≤ q (i + 2) := by
      by_cases hn : n % 2 = 1
      · simp only [boundary, ite_eq_left hn] at hb
        by_cases hcut : 5 * k ≤ i
        · right; left
          have hh : (5 : ℝ) ≤ (i : ℝ) / k := (le_div_iff₀ hk0).mpr (by exact_mod_cast hcut)
          exact sub_le_iff_le_add.mpr (by linarith)
        · right; right
          have hc : i + 2 ≤ 5 * k := by omega
          have hh : ((i + 2 : ℕ) : ℝ) / k ≤ 5 := (div_le_iff₀ hk0).mpr (by exact_mod_cast hc)
          exact le_sub_iff_add_le.mpr (by linarith)
      · exact Or.inl hn
    have hc := delay_convex_piece n hi hside
    have hbound := midpoint_integral_lower hqi hc (hint hi hqi)
    have he : q i - q (i + 2) = 2 / (k : ℝ) := by
      simp only [q, coord, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hm : (q (i + 2) + q i) / 2 = q (i + 1) := by
      simp only [q, coord, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [he, hm] at hbound
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hbound
  change (accumulated boundary l m : ℝ) / scale / k ≤ ∫ t in q m..8, f t
  induction m using Nat.twoStepInduction with
  | zero => simp [accumulated, q, coord]
  | one =>
    have hp := div_le_div_of_nonneg_right (hpoints 0 (by decide)) hk0.le
    exact hp.trans ((oneCell 0 hstart).trans_eq (by simp [q, coord]))
  | more i ih₀ ih₁ =>
    have hsmall (j : ℕ) (hj : j ≤ i + 2) : (domainStart n : ℝ) ≤ q j :=
      hstart.trans (hq hj)
    have hp := hpoints (i + 1) (by omega)
    by_cases hcut : i + 1 = boundary
    · have hA := ih₁ (hsmall (i + 1) (by omega)) (fun j hj => hpoints j (by omega))
      have hB := (div_le_div_of_nonneg_right hp hk0.le).trans (oneCell (i + 1) hstart)
      have h := extend (show i + 1 ≤ i + 2 by omega) hstart hA hB
      rw [accumulated, ite_eq_left hcut]
      push_cast
      linear_combination h
    · have hA := ih₀ (hsmall i (by omega)) (fun j hj => hpoints j (by omega))
      have hB := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) hk0.le).trans
        (twoCells i hstart hcut)
      have h := extend (show i ≤ i + 2 by omega) hstart hA hB
      rw [accumulated, ite_eq_right hcut]
      push_cast
      linear_combination h

private theorem row_domain (k n i : ℕ) (hk : 0 < k) (hi : i < rowSize k n) :
    (domainStart n : ℝ) ≤ coord k i := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases hn : n % 2 = 1
  · simp only [domainStart, ite_eq_left hn, Nat.cast_one, coord]
    have hn' : i ≤ 7 * k := by simpa only [rowSize, ite_eq_left hn, Nat.lt_add_one_iff] using hi
    have hq : (i : ℝ) / k ≤ 7 := (div_le_iff₀ hk0).mpr (by exact_mod_cast hn')
    linarith
  · simp only [domainStart, ite_eq_right hn, Nat.cast_ofNat, coord]
    have hn' : i ≤ 6 * k := by simpa only [rowSize, ite_eq_right hn, Nat.lt_add_one_iff] using hi
    have hq : (i : ℝ) / k ≤ 6 := (div_le_iff₀ hk0).mpr (by exact_mod_cast hn')
    linarith

private theorem grid_num (k n i : ℕ) (hk : 0 < k) (hi : i < rowSize k n) :
    ((8 * k - i : ℕ) : ℝ) = coord k i * k := by
  have hki : i ≤ 8 * k := by
    unfold rowSize at hi
    split_ifs at hi <;> omega
  simp only [Nat.cast_sub hki, Nat.cast_mul, Nat.cast_ofNat, coord]
  field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']

private theorem rows_sound (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 0 < n) (i : ℕ)
    (hi : i < rowSize k n) :
    ((((rows k n)[i]?).getD 0 : ℕ) : ℝ) / scale ≤ delayTerm n (coord k i) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hscale : (0 : ℝ) < scale := by norm_num [scale]
  induction n using Nat.twoStepInduction generalizing i with
  | zero => omega
  | one =>
    let j := 8 * k - i
    have hj : 0 < j := by
      simp only [rowSize, show 1 % 2 = 1 by decide, ite_true] at hi
      dsimp [j]
      omega
    have hq : 0 < coord k i := (by norm_num [domainStart] : (0 : ℝ) < domainStart 1).trans_le
      (row_domain k 1 i hk hi)
    have hjr : (j : ℝ) = coord k i * k := grid_num k 1 i hk hi
    have hn : ((3 * k - j : ℕ) : ℝ) = max (3 - coord k i) 0 * k := by
      by_cases h : j ≤ 3 * k
      · have hR : (j : ℝ) ≤ 3 * k := by exact_mod_cast h
        have hq' : coord k i ≤ 3 := by
          rw [hjr] at hR
          nlinarith [mul_pos hk0 (show 0 < 1 by norm_num : (0 : ℝ) < 1)]
        rw [Nat.cast_sub h, max_eq_left (by linarith), hjr]
        push_cast
        ring
      · have hR : (3 : ℝ) * k ≤ j := by exact_mod_cast (by omega : 3 * k ≤ j)
        have hq' : 3 ≤ coord k i := by
          rw [hjr] at hR
          nlinarith
        rw [Nat.sub_eq_zero_of_le (by omega), max_eq_right (by linarith)]
        simp
    rw [rows, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    change ((scale * (3 * k - j) / j : ℕ) : ℝ) / scale ≤ _
    calc
      _ ≤ (((scale * (3 * k - j) : ℕ) : ℝ) / j) / scale :=
        div_le_div_of_nonneg_right (cast_div_le _ _ hj) hscale.le
      _ = _ := by
        rw [delayTerm, Nat.cast_mul, hn, hjr]
        field_simp [hscale.ne', hk0.ne', hq.ne']
  | more n _ ih =>
    let j := 8 * k - i
    let b := if (n + 2) % 2 = 1 then 0 else 5 * k
    let m := k + if (n + 2) % 2 = 1 then min i (5 * k) else i
    let a := if (n + 2) % 2 = 1 then max (coord k i) 3 else coord k i
    let g (t : ℝ) := delayTerm (n + 1) (t - 1)
    have hj : 0 < j := by
      unfold rowSize at hi
      dsimp [j]
      split_ifs at hi <;> omega
    have hdom := row_domain k (n + 2) i hk hi
    have hq : 0 < coord k i :=
      (show (0 : ℝ) < domainStart (n + 2) by exact_mod_cast domainStart_pos (n + 2)).trans_le hdom
    have hm : m ≤ rowSize k (n + 1) := by
      by_cases ho : (n + 2) % 2 = 1
      · have he : (n + 1) % 2 ≠ 1 := by omega
        simp only [m, ite_eq_left ho, rowSize, ite_eq_right he]
        omega
      · have he : (n + 1) % 2 = 1 := by omega
        simp only [m, ite_eq_right ho, rowSize, ite_eq_left he]
        simp only [rowSize, ite_eq_right ho] at hi
        omega
    have hcut : a - 1 = coord k m := by
      by_cases ho : (n + 2) % 2 = 1
      · by_cases hi' : i ≤ 5 * k
        · have hq' : 3 ≤ coord k i := by
            have hh : (i : ℝ) / k ≤ 5 := (div_le_iff₀ hk0).mpr (by exact_mod_cast hi')
            dsimp [coord]
            linarith
          simp only [a, m, ite_eq_left ho, min_eq_left hi', max_eq_left hq']
          simp only [coord, Nat.cast_add]
          field_simp
          ring
        · have hq' : coord k i ≤ 3 := by
            have hh : (5 : ℝ) ≤ (i : ℝ) / k := (le_div_iff₀ hk0).mpr
              (by exact_mod_cast (by omega : 5 * k ≤ i))
            dsimp [coord]
            linarith
          simp only [a, m, ite_eq_left ho, min_eq_right (by omega : 5 * k ≤ i), max_eq_right hq']
          simp only [coord, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          field_simp
          ring
      · simp only [a, m, ite_eq_right ho, coord, Nat.cast_add]
        field_simp
        ring
    have hca : (domainStart (n + 1) : ℝ) + 1 ≤ a := child_domain_le n _ hdom
    have hc : (domainStart (n + 1) : ℝ) ≤ coord k m := by linarith
    have hb : b = if (n + 1) % 2 = 1 then 5 * k else 0 := by
      by_cases h : (n + 2) % 2 = 1
      · have h' : (n + 1) % 2 ≠ 1 := by omega
        simp only [b, ite_eq_left h, ite_eq_right h']
      · have h' : (n + 1) % 2 = 1 := by omega
        simp only [b, ite_eq_right h, ite_eq_left h']
    have hp := prefix_sound k (n + 1) (rows k (n + 1)) hk m hc
      (fun t ht => ih (by omega) t (ht.trans_le hm))
    rw [← hb, ← hcut] at hp
    have hshift : (∫ t in a..9, g t) = ∫ t in (a - 1)..8, delayTerm (n + 1) t := by
      simp only [g, integral_comp_sub_right]
      norm_num
    rw [← hshift] at hp
    have ha9 : a ≤ 9 := by
      have hq8 : coord k m ≤ 8 := sub_le_self _ (by positivity)
      linarith
    have hg : AntitoneOn g (Ici ((domainStart (n + 1) : ℝ) + 1)) := by
      intro x hx y hy hxy
      exact delay_antitone (n + 1) (by rw [Set.mem_Ici]; linarith [Set.mem_Ici.mp hx])
        (by rw [Set.mem_Ici]; linarith [Set.mem_Ici.mp hy]) (sub_le_sub_right hxy 1)
    have hint := integral_tail_integrable hca hg (b := (n : ℝ) + 4)
      (fun t ht => delayTerm_eq_zero_of_endpoint _ _ (by push_cast; linarith))
    have hInt : (∫ t in a..9, g t) ≤ ∫ t in Ioi a, g t := by
      rw [integral_of_le ha9]
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hbelow := hca.trans (Set.mem_Ioi.mp ht).le
        apply delayTerm_nonneg
        unfold domainStart at hbelow
        split_ifs at hbelow ⊢ <;> norm_num at hbelow ⊢ <;> linarith
      · exact Set.Ioc_subset_Ioi_self.eventuallySubset
    rw [row_step k n i hi]
    change ((accumulated b (rows k (n + 1)) m / j : ℕ) : ℝ) / scale ≤ _
    calc
      _ ≤ ((accumulated b (rows k (n + 1)) m : ℝ) / j) / scale :=
        div_le_div_of_nonneg_right (cast_div_le _ _ hj) hscale.le
      _ = ((accumulated b (rows k (n + 1)) m : ℝ) / scale / k) / coord k i := by
        rw [show (j : ℝ) = coord k i * k from grid_num k (n + 2) i hk hi]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (hp.trans hInt) hq.le

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem row_33_certificate : (rows 64 33).getLast? = some 13952215713 := by
  decide +kernel

/-- The delay term at index 33 and parameter one exceeds the printed bound. -/
theorem delayTerm_33_one_exceeds : 2 * (69 / 100 : ℝ) ^ 32 < delayTerm 33 1 := by
  have h := rows_sound 64 (by decide) 33 (by decide) 448 (by decide)
  have hval : ((rows 64 33)[448]?).getD 0 = 13952215713 := by
    have hc := row_33_certificate
    rw [List.getLast?_eq_getElem?, rows_length 64 33 (by decide)] at hc
    change (rows 64 33)[448]? = some 13952215713 at hc
    simp only [hc, Option.getD_some]
  rw [hval, show coord 64 448 = 1 by norm_num [coord]] at h
  exact (show 2 * (69 / 100 : ℝ) ^ 32 < (13952215713 : ℝ) / scale by norm_num [scale]).trans_le h

/-- Index 33 at parameter one refutes the sealed numerical envelope claim. -/
theorem not_bjsTable2C_display18 :
    ¬ (∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, (m % 2 = 1 ∧ 1 ≤ s) ∨ (m % 2 = 0 ∧ 2 ≤ s) →
      delayTerm m s ≤ 2 * exp 2 * Decomp327c.bjsTable2C m ^ (m - 1) * hS s) := by
  intro h
  have hbound := h 33 (by decide) 1 (Or.inl ⟨by decide, le_rfl⟩)
  have ht : Decomp327c.bjsTable2C 33 = 69 / 100 := by
    norm_num [Decomp327c.bjsTable2C]
  have hh : hS 1 = exp (-2) := by norm_num [hS]
  rw [ht, hh, show (33 : ℕ) - 1 = 32 by decide] at hbound
  have hc : 2 * exp 2 * (69 / 100 : ℝ) ^ 32 * exp (-2) = 2 * (69 / 100 : ℝ) ^ 32 := by
    calc
      _ = 2 * (69 / 100 : ℝ) ^ 32 * (exp 2 * exp (-2)) := by ring
      _ = _ := by rw [← exp_add]; norm_num
  rw [hc] at hbound
  exact (not_le_of_gt delayTerm_33_one_exceeds) hbound

#print axioms domainStart_pos
#print axioms child_domain_le
#print axioms integral_tail_integrable
#print axioms delay_antitone
#print axioms tailConvex
#print axioms delay_convex_piece
#print axioms midpoint_integral_lower
#print axioms midpointSums_get
#print axioms rows_length
#print axioms row_step
#print axioms cast_div_le
#print axioms coord_antitone
#print axioms prefix_sound
#print axioms row_domain
#print axioms grid_num
#print axioms rows_sound
#print axioms row_33_certificate
#print axioms delayTerm_33_one_exceeds
#print axioms not_bjsTable2C_display18

/-- The printed odd lower series is positive at two, where the lower sieve
function is zero. BJS v6 displays 8 and 14. -/
theorem printed_odd_lower_series_pos_at_two :
    0 < 1 - (∑' n : ℕ, if n % 2 = 1 then delayTerm n 2 else 0) := by
  have hseries := delay_odd_tsum_le 2 (by norm_num) (by norm_num)
  have hgamma : eulerMascheroniConstant < log 2 := by
    linarith [eulerMascheroniConstant_lt_two_thirds, log_two_gt_d9]
  have he : exp eulerMascheroniConstant < 2 := by
    calc
      _ < exp (log 2) := exp_lt_exp.mpr hgamma
      _ = 2 := exp_log (by norm_num)
  linarith

#print axioms printed_odd_lower_series_pos_at_two

end LeanLab.BS2022GRH.RosserDelayTable883
