import LeanLab.LPZ2007.Decomp407a
import LeanLab.Linnik.Decomp1532b2
import LeanLab.PNTPort.ExplicitPsi1.CharGoodHeight1122

/-!
Jutila 1977 page 51, Lemma 8 and display 3.1.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Filter LeanLab.PNTPort.DirichletZF

/-- Jutila 1977 page 51, Lemma 8 at the height mesh of display 3.1.
The shrinking disc count bounds every finite set in one character window. -/
theorem local_window_multiplicity780 :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ w ∈ u, w ∈ EZero X H T P) →
          (∀ w ∈ u,
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ ∧
            |z.2.2.im - w.2.2.im| < 1 / Real.log (P ^ 2 * T)) →
          (u.card : ℝ) ≤ ∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ) ∧
            (∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ)) ≤ C * (H + 1) := by
  classical
  obtain ⟨B, hB, hb⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  have hzlog : 0 ≤ log (2 * Z) := log_nonneg (by linarith [one_le_Z])
  refine ⟨B * (5 + log (2 * Z)) + 1, by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Y, hY⟩ := Decomp407a.bounded_moduli_empty H T (exp 32)
  have hlim : Tendsto (fun X : ℝ => H / log X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  obtain ⟨W, hW⟩ := eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  refine ⟨max 2 (max Y W), ?_⟩
  intro X P hX hP hTP hPX z hz u hu hnear
  rcases z with ⟨q, χ, ρ⟩
  have hX1 : 1 < X := by linarith [le_trans (le_max_left 2 (max Y W)) hX]
  have hYW := (le_max_right 2 (max Y W)).trans hX
  have hsmall := hW X ((le_max_right _ _).trans hYW)
  obtain ⟨hq, hqP, hp, hzero, hre, him⟩ := hz
  change 1 ≤ q at hq
  have : NeZero q := ⟨by omega⟩
  have hqbig : exp 32 < (q : ℝ) := by
    by_contra! h
    have hmem : (⟨q, χ, ρ⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈
        EZero X H T (exp 32) := ⟨hq, h, hp, hzero, hre, him⟩
    rw [hY X (exp 32) ((le_max_left _ _).trans hYW) le_rfl] at hmem
    exact hmem
  have hχ : χ ≠ 1 := by
    intro he
    rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hp
    simp only at hp
    have h1 : q = 1 := hp.symm
    rw [h1, Nat.cast_one] at hqbig
    linarith [Real.add_one_le_exp (32 : ℝ)]
  let D := P ^ 2 * T
  have hDP : P ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hT)]
  have hLD : 32 < log D := by
    simpa only [log_exp] using log_lt_log (exp_pos _) (hqbig.trans_le (hqP.trans hDP))
  have hmesh : 1 / log D ≤ 1 / 32 := by
    exact one_div_le_one_div_of_le (by norm_num) hLD.le
  let r := H / log X + 2 / log D
  have hmeshpos : 0 < 1 / log D := one_div_pos.mpr (by linarith)
  have hr : 0 < r := by dsimp [r]; positivity [log_pos hX1]
  have hdbl : 2 / log D = 2 * (1 / log D) := by ring
  have hr8 : r ≤ 1 / 8 := by rw [show r = H / log X + 2 / log D from rfl, hdbl]; linarith only [hsmall, hmesh]
  let S := u.image (fun w => w.2.2)
  have hpair : ∀ w ∈ u, ∃ ξ : ℂ, w = ⟨q, χ, ξ⟩ := by
    rintro ⟨s, ψ, ξ⟩ hw
    have he := (hnear _ hw).1
    cases he
    exact ⟨_, rfl⟩
  have hinj : Set.InjOn (fun w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ => w.2.2) u := by
    intro v hv w hw he
    obtain ⟨a, rfl⟩ := hpair v hv
    obtain ⟨b, rfl⟩ := hpair w hw
    change a = b at he
    subst b
    rfl
  have hS : ∀ ξ ∈ S, χ.LFunction ξ = 0 ∧ ‖ξ - (1 + Complex.I * ρ.im)‖ ≤ r := by
    intro ξ hξ
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hξ
    obtain ⟨ξ, rfl⟩ := hpair w hw
    obtain ⟨_, _, hprim, hf, hleft, _⟩ := hu _ hw
    have hright := ZeroFamily373.primitive_zero_re_lt_one hq χ hprim hf
    have hdist := (hnear _ hw).2
    change |ρ.im - ξ.im| < 1 / log D at hdist
    have hq0 : q ≠ 0 := NeZero.ne _
    refine ⟨by simpa [Lfun, hq0] using hf, ?_⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      mul_zero, add_zero, zero_add, sub_self]
    rw [abs_of_nonpos (by linarith : ξ.re - 1 ≤ 0), abs_sub_comm ξ.im ρ.im]
    change 1 - H / log X ≤ ξ.re at hleft
    rw [show r = H / log X + 2 / log D from rfl, hdbl]
    linarith only [hleft, hdist, hmeshpos]
  have hmult : (S.card : ℝ) ≤ ∑ ξ ∈ S, (analyticOrderNatAt χ.LFunction ξ : ℝ) := by
    calc
      _ = ∑ _ξ ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun ξ hξ => by
        exact_mod_cast LeanLab.PNTPort.ExplicitPsi1.one_le_mult1122 hχ (hS ξ hξ).1
  have hw := Extraction637.width_cost_le hX1 (by linarith : 0 ≤ H) hT hP hTP hPX
    (show 1 ≤ (q : ℝ) by exact_mod_cast hq) hqP him
  change r * log ((q : ℝ) * (|ρ.im| + 3)) + 1 ≤ 5 * (H + 1) at hw
  have hbt : log (Bt q ρ.im) = log ((q : ℝ) * (|ρ.im| + 3)) + log (2 * Z) := by
    rw [← log_mul (by positivity) (by positivity [Z_pos])]
    unfold Bt
    congr 1
    ring
  have hweight : (∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ)) =
      ∑ ξ ∈ S, (analyticOrderNatAt χ.LFunction ξ : ℝ) := by
    rw [Finset.sum_image hinj]
    apply sum_congr rfl
    intro w hw
    obtain ⟨ξ, rfl⟩ := hpair w hw
    have hf : Lfun χ = χ.LFunction := by funext z; simp [Lfun, NeZero.ne q]
    change (analyticOrderNatAt (Lfun χ) ξ : ℝ) = _
    rw [hf]
  rw [hweight, ← Finset.card_image_of_injOn hinj]
  refine ⟨hmult, (hb q χ hχ ρ.im r hr hr8 S hS).trans ?_⟩
  rw [hbt, mul_add]
  have hz := mul_le_mul_of_nonneg_right (show r ≤ H + 1 by linarith) hzlog
  have hm : 1 + (r * log ((q : ℝ) * (|ρ.im| + 3)) + r * log (2 * Z)) ≤
      (5 + log (2 * Z)) * (H + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hm hB]

/-- Jutila page 51, Lemma 8 and display 3.1. This is the full distinct zero
window estimate stated in Extraction637. -/
theorem local_window_count780 :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ w ∈ u, w ∈ EZero X H T P) →
          (∀ w ∈ u,
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ ∧
            |z.2.2.im - w.2.2.im| < 1 / Real.log (P ^ 2 * T)) →
          (u.card : ℝ) ≤ C * (H + 1) := by
  obtain ⟨C, hC, Hc⟩ := local_window_multiplicity780
  refine ⟨C, hC, fun H T hH hT => ?_⟩
  obtain ⟨Y, hY⟩ := Hc H T hH hT
  refine ⟨Y, fun X P hX hp htp hpx z hz u hu hnear => ?_⟩
  have h := hY X P hX hp htp hpx z hz u hu hnear
  exact h.1.trans h.2

/-- Jutila page 51, display 3.1. A separated subfamily controls the
distinct exceptional zeros at the cost of a constant times H plus one. -/
theorem separated_extraction780 :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∃ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) ∧
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) ∧
          ((EZero X H T P).ncard : ℝ) ≤ C * (H + 1) * s.card := by
  exact Extraction637.extraction_of_local_count local_window_count780

/-- Jutila page 51, display 3.1. Greedy selection works for multiplicity
weights if the total weight of each conflict neighborhood is bounded. -/
theorem weighted_separated_selection780 {α : Type*} (u : Finset α) (R : α → α → Prop)
    (hsymm : ∀ {x y}, R x y → R y x) (hirr : ∀ x, ¬ R x x) (w : α → ℝ) (K : ℝ)
    (hcost : ∀ x ∈ u, ∀ v : Finset α, v ⊆ u → (∀ y ∈ v, ¬ R x y) →
      ∑ y ∈ v, w y ≤ K) :
    ∃ s : Finset α, s ⊆ u ∧ (s : Set α).Pairwise R ∧ ∑ y ∈ u, w y ≤ K * s.card := by
  classical
  induction u using Finset.strongInduction with
  | H u ih =>
    rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    let v := u.filter (R x)
    have hv : v ⊂ u := filter_ssubset.mpr ⟨x, hx, hirr x⟩
    obtain ⟨s, hs, hsep, hw⟩ := ih v hv fun y hy t ht =>
      hcost y (hv.subset hy) t (ht.trans hv.subset)
    have hgood {y : α} (hy : y ∈ s) : R x y := (mem_filter.mp (hs hy)).2
    have hxs : x ∉ s := fun h => hirr x (hgood h)
    have hbad := hcost x hx (u.filter fun y => ¬ R x y) (filter_subset _ _)
      fun y hy => (mem_filter.mp hy).2
    refine ⟨insert x s, insert_subset hx (hs.trans hv.subset), ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert_of_notMem hxs]
      exact ⟨hsep, fun y hy => ⟨hgood hy, hsymm (hgood hy)⟩⟩
    · rw [card_insert_of_notMem hxs, Nat.cast_add_one]
      have hadd := sum_filter_add_sum_filter_not u (R x) w
      change (∑ y ∈ v, w y) + _ = _ at hadd
      linarith only [hadd, hw, hbad]

/-- Jutila pages 46 and 51 to 54, Theorem 1 and display 3.1.
The separated density estimate counts all primitive zeros with analytic
multiplicity after the local extraction loss. -/
theorem jutila_multiplicity_of_separated780
    (hdensity :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) →
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
          (s.card : ℝ) ≤ C * Real.exp ((15 / 4 : ℝ) * H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → T ≤ P → P ≤ Real.sqrt X →
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ u, z ∈ EZero X H T P) →
          (∑ z ∈ u, (analyticOrderNatAt (Lfun z.2.1) z.2.2 : ℝ)) ≤ C * Real.exp (4 * H) := by
  classical
  obtain ⟨Ce, hCe, he⟩ := local_window_multiplicity780
  obtain ⟨Cd, hCd, hd⟩ := hdensity
  refine ⟨4 * Ce * Cd, by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Xe, he⟩ := he H T hH hT
  obtain ⟨Xd, hd⟩ := hd H T hH hT
  obtain ⟨Xb, hb⟩ := Decomp407a.bounded_moduli_empty H T 2
  refine ⟨max Xe (max Xd Xb), ?_⟩
  intro X P hX hTP hPX u hu
  have hdb := (le_max_right Xe (max Xd Xb)).trans hX
  by_cases hP : 2 ≤ P
  · let R := fun z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ =>
      (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨w.1, w.2.1⟩ ∨
        1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|
    have hlog : 0 < Real.log (P ^ 2 * T) := Real.log_pos (by nlinarith)
    have hsymm : ∀ {z w}, R z w → R w z := by
      intro z w h
      rcases h with hn | hh
      · exact Or.inl hn.symm
      · exact Or.inr (by simpa only [abs_sub_comm] using hh)
    have hirr (z) : ¬ R z z := by
      rintro (hn | hh)
      · exact hn rfl
      · simp only [sub_self, abs_zero, not_le.mpr (one_div_pos.mpr hlog)] at hh
    obtain ⟨s, hs, hsep, hmass⟩ := weighted_separated_selection780 u R (@hsymm) hirr
      (fun z => (analyticOrderNatAt (Lfun z.2.1) z.2.2 : ℝ)) (Ce * (H + 1)) (by
        intro z hz v hv hnear
        apply (he X P ((le_max_left _ _).trans hX) hP hTP hPX z (hu z hz) v
          (fun w hw => hu w (hv hw)) ?_).2
        intro w hw
        have hh := hnear w hw
        dsimp only [R] at hh
        push Not at hh
        exact hh)
    have hd' := hd X P ((le_max_left _ _).trans hdb) hP hTP hPX s
      (fun z hz => hu z (hs hz)) (fun z hz w hw hne heq => (hsep hz hw hne).resolve_left (not_not.mpr heq))
    calc _ ≤ Ce * (H + 1) * s.card := hmass
         _ ≤ Ce * (H + 1) * (Cd * Real.exp ((15 / 4 : ℝ) * H)) :=
           mul_le_mul_of_nonneg_left hd' (by positivity)
         _ = Ce * Cd * ((H + 1) * Real.exp ((15 / 4 : ℝ) * H)) := by ring
         _ ≤ Ce * Cd * (4 * Real.exp (4 * H)) :=
           mul_le_mul_of_nonneg_left (Decomp407a.extraction_loss_le (by linarith)) (by positivity)
         _ = _ := by ring
  · have hzero : u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hh := hu z hz
      rw [hb X P ((le_max_right _ _).trans hdb) (le_of_not_ge hP)] at hh
      exact hh
    rw [hzero, sum_empty]
    positivity

open Classical in
/-- P0045 pages 4 and 5, display 8 and Lemma 4.1. A distinct zero count
bounds an indexed family if each fiber uses at most the analytic order.
The local count introduces a factor of H plus one. -/
theorem indexed_zero_count_of_jutila780 (hc : JutilaBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → T ≤ P → P ≤ Real.sqrt X →
        ∀ {ι : Type*} (s : Finset ι) (z : ι → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ i ∈ s, z i ∈ EZero X H T P) →
          (∀ w ∈ s.image z, (s.filter fun i => z i = w).card ≤ analyticOrderNatAt (Lfun w.2.1) w.2.2) →
          (s.card : ℝ) ≤ B * (H + 1) * Real.exp (4 * H) := by
  classical
  obtain ⟨C, hC⟩ := hc
  obtain ⟨L, hL, hl⟩ := local_window_multiplicity780
  refine ⟨L * (|C| + 1), by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Xc, hcount⟩ := hC H T hH hT
  obtain ⟨Xl, hlocal⟩ := hl H T hH hT
  obtain ⟨Xb, hbase⟩ := Decomp407a.bounded_moduli_empty H T 2
  refine ⟨max Xc (max Xl Xb), ?_⟩
  intro X P hX hTP hPX ι s z hz hfib
  have hXlb := (le_max_right Xc (max Xl Xb)).trans hX
  obtain ⟨hfinite, hcard⟩ := hcount X P ((le_max_left _ _).trans hX) hTP hPX
  let u := s.image z
  have hu (w) (hw : w ∈ u) : w ∈ EZero X H T P := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact hz i hi
  have hord (w) (hw : w ∈ u) : (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ) ≤ L * (H + 1) := by
    by_cases hP : 2 ≤ P
    · have hlog : 0 < Real.log (P ^ 2 * T) := Real.log_pos (by nlinarith)
      have hh := hlocal X P ((le_max_left _ _).trans hXlb) hP hTP hPX w (hu w hw) {w}
        (by simpa using hu w hw) (by simp [hlog])
      simpa using hh.2
    · have h := hu w hw
      rw [hbase X P ((le_max_right _ _).trans hXlb) (le_of_not_ge hP)] at h
      exact h.elim
  have huc : u.card ≤ (EZero X H T P).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinite]
    exact card_le_card fun w hw => hfinite.mem_toFinset.mpr (hu w hw)
  have hbounds (w) (hw : w ∈ u) : ((s.filter fun i => z i = w).card : ℝ) ≤ L * (H + 1) :=
    (show ((s.filter fun i => z i = w).card : ℝ) ≤ (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ)
      by exact_mod_cast hfib w hw).trans (hord w hw)
  have huR : (u.card : ℝ) ≤ (|C| + 1) * Real.exp (4 * H) :=
    (show (u.card : ℝ) ≤ (EZero X H T P).ncard by exact_mod_cast huc).trans
      (hcard.trans (mul_le_mul_of_nonneg_right (show C ≤ |C| + 1 by linarith [le_abs_self C]) (Real.exp_pos _).le))
  calc
    (s.card : ℝ) = ∑ w ∈ u, ((s.filter fun i => z i = w).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image z s
    _ ≤ ∑ _w ∈ u, L * (H + 1) := sum_le_sum hbounds
    _ = (u.card : ℝ) * (L * (H + 1)) := by simp
    _ ≤ ((|C| + 1) * Real.exp (4 * H)) * (L * (H + 1)) :=
      mul_le_mul_of_nonneg_right huR (by positivity)
    _ = _ := by ring

end LeanLab.LPZ2007
