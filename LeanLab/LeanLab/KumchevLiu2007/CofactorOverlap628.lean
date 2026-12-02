/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIDiagonal628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators

/-- Liu and Zhan 1997 page 383 before display 17 and page 385 before
display 20. At a fixed gap in the indices, the exact
overlap is increasing before the lower integration endpoint clips the
overlap and decreasing after the lower endpoint ceases to clip it. -/
theorem cofactor_overlap_gap_shape (H a b : ℝ) (r : ℕ) :
    MonotoneOn (fun n : ℕ => quadraticOverlap H a b (n + r) n)
      {n | ((n + r : ℕ) : ℝ) ^ 2 ≤ a + H} ∧
    AntitoneOn (fun n : ℕ => quadraticOverlap H a b (n + r) n)
      {n | a + H ≤ ((n + r : ℕ) : ℝ) ^ 2} := by
  have hsq (n : ℕ) : (n : ℝ) ^ 2 ≤ ((n + r : ℕ) : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n r) 2
  have hbefore (n : ℕ) (hn : ((n + r : ℕ) : ℝ) ^ 2 ≤ a + H) :
      quadraticOverlap H a b (n + r) n = max 0 (min b ((n : ℝ) ^ 2) - a) := by
    unfold quadraticOverlap
    rw [min_eq_right (hsq n), max_eq_left (hsq n),
      max_eq_left (show ((n + r : ℕ) : ℝ) ^ 2 - H ≤ a by linarith)]
  have hafter (n : ℕ) (hn : a + H ≤ ((n + r : ℕ) : ℝ) ^ 2) :
      quadraticOverlap H a b (n + r) n =
        max 0 (min (b + H - ((n + r : ℕ) : ℝ) ^ 2)
          (H - (2 * (n : ℝ) * (r : ℝ) + (r : ℝ) ^ 2))) := by
    unfold quadraticOverlap
    rw [min_eq_right (hsq n), max_eq_left (hsq n),
      max_eq_right (show a ≤ ((n + r : ℕ) : ℝ) ^ 2 - H by linarith), ← min_sub_sub_right]
    push_cast
    congr 2 <;> ring
  constructor
  · intro m hm n hn hmn
    change quadraticOverlap H a b (m + r) m ≤ quadraticOverlap H a b (n + r) n
    rw [hbefore m hm, hbefore n hn]
    exact max_le_max_left _ (sub_le_sub_right
      (min_le_min_left _ (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmn) 2)) _)
  · intro m hm n hn hmn
    change quadraticOverlap H a b (n + r) n ≤ quadraticOverlap H a b (m + r) m
    rw [hafter m hm, hafter n hn]
    apply max_le_max_left
    refine min_le_min (sub_le_sub_left ?_ _) (sub_le_sub_left ?_ _)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hmn r) 2
    · have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      gcongr

/-- Liu and Zhan 1997 page 384 display 17. A pair with positive
overlap lies in the square window and its gap is at most H over twice
the square root of x. -/
theorem cofactor_overlap_gap_support {x H : ℝ} (hx : 0 < x) {n r : ℕ}
    (h : 0 < quadraticOverlap H x (2 * x) (n + r) n) :
    x < (n : ℝ) ^ 2 ∧ ((n + r : ℕ) : ℝ) ^ 2 < 2 * x + H ∧
      (r : ℝ) ≤ H / (2 * Real.sqrt x) := by
  have hsq : (n : ℝ) ^ 2 ≤ ((n + r : ℕ) : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n r) 2
  unfold quadraticOverlap at h
  rw [min_eq_right hsq, max_eq_left hsq, lt_max_iff] at h
  have hgap := h.resolve_left (lt_irrefl _)
  have hinterval : max x (((n + r : ℕ) : ℝ) ^ 2 - H) < min (2 * x) ((n : ℝ) ^ 2) := by
    linarith
  have hn := (le_max_left _ _).trans_lt (hinterval.trans_le (min_le_right _ _))
  have hleft := (le_max_right _ _).trans_lt hinterval
  refine ⟨hn, by linarith [hleft.trans_le (min_le_left _ _)], ?_⟩
  have hns : Real.sqrt x ≤ (n : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg _)).2 hn.le
  apply (le_div_iff₀ (show 0 < 2 * Real.sqrt x by positivity)).2
  have hr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hns (show (0 : ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg r)
  have hg := hleft.trans_le (min_le_right _ _)
  push_cast at hg
  nlinarith [sq_nonneg (r : ℝ)]

/-- Liu and Zhan 1997 page 385 before display 20. Partial summation on
a single monotone piece with weights between zero and H. -/
theorem cofactor_abel_monotone_piece (f : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (H E : ℝ)
    (hH : 0 ≤ H) (hw : ∀ n < N, 0 ≤ w n ∧ w n ≤ H)
    (hm : MonotoneOn w (Set.Iio N) ∨ AntitoneOn w (Set.Iio N))
    (hE : ∀ k ≤ N, ‖∑ n ∈ Finset.range k, f n‖ ≤ E) :
    ‖∑ n ∈ Finset.range N, w n • f n‖ ≤ 2 * H * E := by
  have hE0 : 0 ≤ E := by simpa using hE 0 (Nat.zero_le _)
  cases N with
  | zero => simpa using mul_nonneg (mul_nonneg (by norm_num) hH) hE0
  | succ N =>
    have hv : (∑ n ∈ Finset.range N, |w (n + 1) - w n|) ≤ H := by
      rcases hm with h | h
      · have he : (∑ n ∈ Finset.range N, |w (n + 1) - w n|) = w N - w 0 := by
          rw [← Finset.sum_range_sub]
          refine Finset.sum_congr rfl (fun n hn => abs_of_nonneg (sub_nonneg.mpr ?_))
          have hn' := Finset.mem_range.mp hn
          exact h (show n < N + 1 by omega) (show n + 1 < N + 1 by omega) (by omega)
        rw [he]
        linarith [(hw N (by omega)).2, (hw 0 (by omega)).1]
      · have he : (∑ n ∈ Finset.range N, |w (n + 1) - w n|) = -(w N - w 0) := by
          rw [← Finset.sum_range_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun n hn => abs_of_nonpos (sub_nonpos.mpr ?_))
          have hn' := Finset.mem_range.mp hn
          exact h (show n < N + 1 by omega) (show n + 1 < N + 1 by omega) (by omega)
        rw [he]
        linarith [(hw N (by omega)).1, (hw 0 (by omega)).2]
    rw [Finset.sum_range_by_parts, Nat.add_sub_cancel]
    calc
      _ ≤ ‖w N • ∑ n ∈ Finset.range (N + 1), f n‖ +
          ‖∑ n ∈ Finset.range N, (w (n + 1) - w n) • ∑ j ∈ Finset.range (n + 1), f j‖ :=
        norm_sub_le _ _
      _ ≤ H * E + ∑ n ∈ Finset.range N, |w (n + 1) - w n| * E := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw N (by omega)).1]
          exact mul_le_mul (hw N (by omega)).2 (hE _ le_rfl) (norm_nonneg _) hH
        · apply (norm_sum_le _ _).trans
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hE _ (by have := Finset.mem_range.mp hn; omega)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, two_mul, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv hE0)

/-- Liu and Zhan 1997 pages 383 and 385. Exact clipped overlap on a
progression costs at most four window lengths times the geometric cap. -/
theorem cofactor_overlap_progression_geometric (H a b β θ : ℝ) (hH : 0 ≤ H)
    (u s r N : ℕ) :
    ‖∑ j ∈ Finset.range N,
      quadraticOverlap H a b (u + j * s + r) (u + j * s) • e (β + (j : ℝ) * θ)‖ ≤
      4 * H * G N θ := by
  let n (j : ℕ) := u + j * s
  let w (j : ℕ) := quadraticOverlap H a b (n j + r) (n j)
  let f (j : ℕ) := e (β + (j : ℝ) * θ)
  have hn : Monotone n := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right s h) u
  have hg (j : ℕ) : 0 ≤ w j ∧ w j ≤ H := by
    refine ⟨le_max_left _ _, ?_⟩
    exact (Task674.short_overlap_le_triangle _ _ _ _ _).trans
      (max_le hH (sub_le_self H (abs_nonneg _)))
  have hf (i k : ℕ) (hk : k ≤ N) : ‖∑ j ∈ Finset.range k, f (i + j)‖ ≤ G N θ := by
    have he : (∑ j ∈ Finset.range k, f (i + j)) =
        e (β + (i : ℝ) * θ) * (∑ j ∈ Finset.range k, e ((j : ℝ) * θ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have he' : β + ((i + j : ℕ) : ℝ) * θ = β + (i : ℝ) * θ + (j : ℝ) * θ := by
        push_cast
        ring
      simpa only [f, e_add] using congrArg e he'
    rw [he, norm_mul, norm_e, one_mul]
    have hp := norm_sum_Ioc_e_le 0 k θ
    rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul] at hp
    exact hp.trans (G_mono (by exact_mod_cast hk) θ)
  let P (j : ℕ) := ((n j + r : ℕ) : ℝ) ^ 2
  have hP : Monotone P := fun j k hjk => pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.add_le_add_right (hn hjk) r) 2
  have hsplit : ∃ K ≤ N, (∀ j < K, P j ≤ a + H) ∧ (∀ j, K ≤ j → j < N → a + H ≤ P j) := by
    by_cases h : ∃ j, j < N ∧ a + H < P j
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, ?_, ?_⟩
      · intro j hj
        by_contra! hbad
        exact (Nat.find_min h hj) ⟨hj.trans (Nat.find_spec h).1, hbad⟩
      · intro j hj _
        exact (Nat.find_spec h).2.le.trans (hP hj)
    · push Not at h
      exact ⟨N, le_rfl, h, fun j hj hjN => (Nat.not_lt_of_ge hj hjN).elim⟩
  obtain ⟨K, hK, hleft, hright⟩ := hsplit
  obtain ⟨hup, hdown⟩ := cofactor_overlap_gap_shape H a b r
  have hw1 : MonotoneOn w (Set.Iio K) :=
    fun _ hi _ hj hij => hup (hleft _ hi) (hleft _ hj) (hn hij)
  have hw2 : AntitoneOn (fun j : ℕ => w (K + j)) (Set.Iio (N - K)) := by
    intro i hi j hj hij
    have hi' : i < N - K := hi
    have hj' : j < N - K := hj
    exact hdown (hright _ (by omega) (by omega)) (hright _ (by omega) (by omega))
      (hn (Nat.add_le_add_left hij K))
  have h1 := cofactor_abel_monotone_piece f w K H (G N θ) hH (fun j _ => hg j)
    (.inl hw1) (fun k hk => by simpa using hf 0 k (hk.trans hK))
  have h2 := cofactor_abel_monotone_piece (fun j => f (K + j)) (fun j => w (K + j))
    (N - K) H (G N θ) hH (fun j _ => hg (K + j)) (.inr hw2) (fun k hk => hf K k (by omega))
  change ‖∑ j ∈ Finset.range N, w j • f j‖ ≤ _
  have he := Finset.sum_range_add (fun j => w j • f j) K (N - K)
  rw [Nat.add_sub_cancel' hK] at he
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end LeanLab.KumchevLiu2007.BlockSplit628
