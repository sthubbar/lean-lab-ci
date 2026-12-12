import LeanLab.Cai2002.Split306TwoParamG

/-
Split306TwoParamI: the MEDIUM LEAF leaf306_abel_weights_tp of Split306TwoParamG.lean PROVED, and
with it the HARD LEAF leaf306_stieltjes_large_tp of Split306TwoParamC.lean, BJS display 34.
ROUTE BURST S9 burst-20261210, unit S9-01.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, Lemma 11, page 11;
Nathanson, Additive Number Theory: The Classical Bases, Theorem 9.5.
* abel_step_tp306 and abel_core_tp306: the finite Abel summation of Theorem 9.5 in the variable
  t = log D / log p, by induction on the point with the largest t. PROVED.
* leaf306_abel_weights_tp_proved306: the exact statement of leaf306_abel_weights_tp. PROVED.
* leaf306_abel_stieltjes_tp_proved306: the proof of leaf306_abel_stieltjes_tp_final306 of G with
  the PROVED lemma in place of the LEAF. PROVED.
* leaf306_stieltjes_large_tp_proved306: the proof of leaf306_stieltjes_large_tp_live306 of H with
  the PROVED lemma in place of the LEAF; the exact statement of leaf306_stieltjes_large_tp. PROVED.
No new definition, no new LEAF. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

/-- One step of the Abel summation of Nathanson Theorem 9.5, BJS display 34, page 11, in the
variable t = log D / log p: for s ≤ a ≤ M and a tail mass W at most the cap α + β (a - s) at a,
moving the upper end from a to M costs at most β times the integral of ψ over [a, M], because ψ
is nonincreasing. PROVED. -/
theorem abel_step_tp306 (ψ : ℝ → ℝ) (s : ℝ) (hψa : ∀ x y : ℝ, s ≤ x → x ≤ y → ψ y ≤ ψ x)
    (α β : ℝ) (hβ : 0 ≤ β) (a M W : ℝ) (hsa : s ≤ a)
    (haM : a ≤ M) (hW : W ≤ α + β * (a - s)) :
    ψ M * (α + β * (M - s) - W) ≤ ψ a * (α + β * (a - s) - W) + β * ∫ x in a..M, ψ x := by
  have hint : IntervalIntegrable ψ volume a M := by
    apply AntitoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le haM] at hx hy
    exact hψa x y (le_trans hsa hx.1) hxy
  have hlow : (M - a) * ψ M ≤ ∫ x in a..M, ψ x := by
    have h := intervalIntegral.integral_mono_on haM intervalIntegrable_const hint
      (fun x hx => hψa x M (le_trans hsa hx.1) hx.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  have h1 : ψ M ≤ ψ a := hψa a M hsa haM
  have h2 : 0 ≤ α + β * (a - s) - W := by linarith
  have h3 : ψ M * (α + β * (a - s) - W) ≤ ψ a * (α + β * (a - s) - W) :=
    mul_le_mul_of_nonneg_right h1 h2
  have h4 : β * ((M - a) * ψ M) ≤ β * ∫ x in a..M, ψ x := mul_le_mul_of_nonneg_left hlow hβ
  nlinarith

/-- The finite Abel summation of Nathanson Theorem 9.5, BJS display 34, page 11, in the variable
t: points t_p > s with weights w_p ≥ 0 whose cumulative mass up to x is at most the cap
α + β (x - s), against ψ nonincreasing on [s, ∞). PROVED by induction on S, removing the point
with the largest t. -/
theorem abel_core_tp306 (ψ : ℝ → ℝ) (s : ℝ) (hψa : ∀ x y : ℝ, s ≤ x → x ≤ y → ψ y ≤ ψ x)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (t w : ℕ → ℝ) (S : Finset ℕ) (hw : ∀ p ∈ S, 0 ≤ w p) (hts : ∀ p ∈ S, s < t p) :
    ∀ M : ℝ, s ≤ M → (∀ p ∈ S, t p ≤ M) →
      (∀ x : ℝ, s < x → x ≤ M → ∑ p ∈ S.filter (fun p => t p ≤ x), w p ≤ α + β * (x - s)) →
      ∑ p ∈ S, w p * ψ (t p) + ψ M * (α + β * (M - s) - ∑ p ∈ S, w p) ≤
        α * ψ s + β * ∫ x in s..M, ψ x := by
  induction S using Finset.induction_on_max_value t with
  | empty =>
    intro M hsM _ _
    have := abel_step_tp306 ψ s hψa α β hβ s M 0 le_rfl hsM (by simp [hα])
    simp only [sub_self, mul_zero, add_zero, sub_zero, sum_empty, Finset.sum_empty] at this ⊢
    linarith
  | insert a S haS hmax ih =>
    intro M hsM hM htail
    have hw' : ∀ p ∈ S, 0 ≤ w p := fun p hp => hw p (mem_insert_of_mem hp)
    have hts' : ∀ p ∈ S, s < t p := fun p hp => hts p (mem_insert_of_mem hp)
    have hsa : s < t a := hts a (mem_insert_self a S)
    have haM : t a ≤ M := hM a (mem_insert_self a S)
    have hsub : ∀ x, ∑ p ∈ S.filter (fun p => t p ≤ x), w p ≤
        ∑ p ∈ (insert a S).filter (fun p => t p ≤ x), w p := fun x =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (subset_insert a S))
        (fun p hp _ => hw p (mem_filter.mp hp).1)
    have IH := ih (hw') (hts') (t a) hsa.le hmax
      (fun x hx hxa => le_trans (hsub x) (htail x hx (le_trans hxa haM)))
    have hall : (insert a S).filter (fun p => t p ≤ t a) = insert a S := by
      apply Finset.filter_true_of_mem
      intro p hp
      rcases mem_insert.mp hp with h | h
      · rw [h]
      · exact hmax p h
    have hWa := htail (t a) hsa haM
    rw [hall, Finset.sum_insert haS] at hWa
    have hstep := abel_step_tp306 ψ s hψa α β hβ (t a) M (w a + ∑ p ∈ S, w p) hsa.le haM hWa
    have hsplit : ∫ x in s..M, ψ x = (∫ x in s..t a, ψ x) + ∫ x in t a..M, ψ x := by
      have hi : ∀ u v : ℝ, s ≤ u → u ≤ v → IntervalIntegrable ψ volume u v := fun u v hu huv => by
        apply AntitoneOn.intervalIntegrable
        intro x hx y hy hxy
        rw [Set.uIcc_of_le huv] at hx hy
        exact hψa x y (le_trans hu hx.1) hxy
      exact (intervalIntegral.integral_add_adjacent_intervals (hi s (t a) le_rfl hsa.le)
        (hi (t a) M hsa.le haM)).symm
    rw [Finset.sum_insert haS, Finset.sum_insert haS, hsplit]
    nlinarith

/-- The exact statement of the LEAF leaf306_abel_weights_tp of Split306TwoParamG.lean,
Nathanson Theorem 9.5 and BJS display 34, page 11. PROVED: in the variable t_p = log D / log p
the tail hypothesis at u = exp (log D / x) is the cap c (K - 1) + (c K / s)(x - s) on the mass
of the t_p ≤ x, abel_core_tp306 applies with M the largest t_p, and the interval integral up to
M is at most the integral over t > s since ψ ≥ 0 is integrable there. -/
theorem leaf306_abel_weights_tp_proved306 (S : Finset ℕ) (z : ℝ) (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (c K : ℝ)
    (hc : 0 ≤ c) (hK1 : 1 < K)
    (htail : ∀ u : ℝ, 1 < u → u < z →
      ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), w p ≤ c * (K * (log z / log u) - 1))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 2 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 2 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 3 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ S, w p * φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      c * ((K - 1) * φ (log D / log z - 1) +
        K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set s := log D / log z with hsdef
  have hlz : 0 < log z := Real.log_pos (by linarith)
  have hs0 : 0 < s := by linarith
  have hlD : 0 < log D := by
    have := mul_pos hs0 hlz
    rwa [hsdef, div_mul_cancel₀ _ hlz.ne'] at this
  set ψ : ℝ → ℝ := fun t => φ (t - 1) with hψdef
  set t : ℕ → ℝ := fun p => log D / log (p : ℝ) with htdef
  have hψa : ∀ x y : ℝ, s ≤ x → x ≤ y → ψ y ≤ ψ x := fun x y hx hxy =>
    hφa (x - 1) (y - 1) (by linarith) (by linarith)
  have hψ0 : ∀ x : ℝ, s ≤ x → 0 ≤ ψ x := fun x hx => hφ0 (x - 1) (by linarith)
  have hlp : ∀ p ∈ S, 0 < log (p : ℝ) := fun p hp => Real.log_pos (by
    have := (hS p hp).1; exact_mod_cast (show 1 < p by omega))
  have hlpz : ∀ p ∈ S, log (p : ℝ) < log z := fun p hp =>
    Real.log_lt_log (by have := (hS p hp).1; positivity) (hS p hp).2
  have hts : ∀ p ∈ S, s < t p := fun p hp => by
    simp only [htdef, hsdef]
    exact div_lt_div_of_pos_left hlD (hlp p hp) (hlpz p hp)
  have hφt : ∀ p ∈ S, φ (log (D / (p : ℝ)) / log (p : ℝ)) = ψ (t p) := fun p hp => by
    have hp0 : (0 : ℝ) < p := by have := (hS p hp).1; positivity
    simp only [hψdef, htdef]
    rw [Real.log_div hD0.ne' hp0.ne', sub_div, div_self (hlp p hp).ne']
  rw [Finset.sum_congr rfl (fun p hp => by rw [hφt p hp])]
  -- the tail in the t variable
  have htail' : ∀ x : ℝ, s < x → ∑ p ∈ S.filter (fun p => t p ≤ x), w p ≤
      c * (K - 1) + c * K / s * (x - s) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    set u := Real.exp (log D / x) with hu
    have hlu : log u = log D / x := Real.log_exp _
    have hu1 : 1 < u := Real.one_lt_exp_iff.mpr (div_pos hlD hx0)
    have huz : u < z := by
      have hz0 : 0 < z := by linarith
      rw [← Real.exp_log hz0, hu, Real.exp_lt_exp, div_lt_iff₀ hx0]
      have : log D = s * log z := by rw [hsdef, div_mul_cancel₀ _ hlz.ne']
      rw [this]; nlinarith
    have hfil : S.filter (fun p : ℕ => u ≤ (p : ℝ)) = S.filter (fun p => t p ≤ x) := by
      apply Finset.filter_congr
      intro p hp
      have hp0 : (0 : ℝ) < p := by have := (hS p hp).1; positivity
      rw [← Real.log_le_log_iff (by positivity) hp0, hlu, htdef]
      simp only
      rw [div_le_iff₀ hx0, div_le_iff₀ (hlp p hp), mul_comm]
    have h := htail u hu1 huz
    rw [hfil, hlu] at h
    have : c * (K * (log z / (log D / x)) - 1) = c * (K - 1) + c * K / s * (x - s) := by
      rw [hsdef]; field_simp; ring
    linarith
  have hα : 0 ≤ c * (K - 1) := mul_nonneg hc (by linarith)
  have hβ : 0 ≤ c * K / s := by positivity
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    simp only [Finset.sum_empty]
    have hI : 0 ≤ ∫ t in Set.Ioi s, φ (t - 1) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun x hx => hφ0 _ (by
        have := (Set.mem_Ioi.mp hx); linarith))
    have : 0 ≤ (K - 1) * φ (s - 1) + K / s * ∫ t in Set.Ioi s, φ (t - 1) := by
      have := hφ0 (s - 1) (by linarith)
      positivity
    exact mul_nonneg hc this
  set M := S.sup' hSne t with hM
  have hMt : ∀ p ∈ S, t p ≤ M := fun p hp => Finset.le_sup' t hp
  obtain ⟨p0, hp0, hp0M⟩ := Finset.exists_mem_eq_sup' hSne t
  have hsM : s < M := lt_of_lt_of_le (hts p0 hp0) (hMt p0 hp0)
  have hcore := abel_core_tp306 ψ s hψa (c * (K - 1)) (c * K / s) hα hβ t w S hw hts M hsM.le hMt
    (fun x hx _ => htail' x hx)
  have hallM : S.filter (fun p => t p ≤ M) = S := Finset.filter_true_of_mem hMt
  have hWM := htail' M hsM
  rw [hallM] at hWM
  have hrem : 0 ≤ ψ M * (c * (K - 1) + c * K / s * (M - s) - ∑ p ∈ S, w p) :=
    mul_nonneg (hψ0 M hsM.le) (by linarith)
  have hII : ∫ x in s..M, ψ x ≤ ∫ t in Set.Ioi s, φ (t - 1) := by
    rw [intervalIntegral.integral_of_le hsM.le]
    apply MeasureTheory.setIntegral_mono_set hint
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      exact hψ0 x (le_of_lt hx)
    · exact Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self
  have h3 : c * K / s * ∫ x in s..M, ψ x ≤ c * K / s * ∫ t in Set.Ioi s, φ (t - 1) :=
    mul_le_mul_of_nonneg_left hII hβ
  have hgoal : c * ((K - 1) * φ (s - 1) + K / s * ∫ t in Set.Ioi s, φ (t - 1)) =
      c * (K - 1) * ψ s + c * K / s * ∫ t in Set.Ioi s, φ (t - 1) := by
    simp only [hψdef]; ring
  rw [hgoal]
  linarith

/-- Check, not a new statement: same type as the LEAF of Split306TwoParamG.lean. -/
example : (type_of% @leaf306_abel_weights_tp) = (type_of% @leaf306_abel_weights_tp_proved306) :=
  rfl

open Classical in
/-- The exact statement of leaf306_abel_stieltjes_tp of Split306TwoParamF.lean. PROVED: the proof
of leaf306_abel_stieltjes_tp_final306 of Split306TwoParamG.lean with S the primes of P below z,
w_p = g(p) V(p), c = V(z), the tail bound from tail_telescope_tp306 and display 29 at w = z, and
leaf306_abel_weights_tp_proved306 in place of the LEAF. -/
theorem leaf306_abel_stieltjes_tp_proved306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 2 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 2 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 3 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * φ (log D / log z - 1) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set S := LeanLab.ChenExplicit.primesBelowIn P z with hSdef
  have hmem : ∀ p, p ∈ S ↔ p < ⌈z⌉₊ ∧ p ∈ P := fun p => by
    simp [hSdef, LeanLab.ChenExplicit.primesBelowIn]
  have hSP : ∀ p ∈ S, p ∈ P := fun p hp => ((hmem p).1 hp).2
  have hSz : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z := fun p hp => by
    obtain ⟨h1, h2⟩ := (hmem p).1 hp
    exact ⟨(hP p h2).two_le, Nat.lt_ceil.mp h1⟩
  have hV : ∀ p ∈ S, LeanLab.ChenExplicit.primesBelowIn P (p : ℝ) =
      S.filter (fun q : ℕ => q < p) := fun p hp => by
    ext q
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range,
      Nat.ceil_natCast, hSdef]
    have hp1 : p < ⌈z⌉₊ := ((hmem p).1 hp).1
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hpos : ∀ q ∈ S, 0 < 1 - g q := fun q hq => by linarith [(hgp q (hSP q hq)).2]
  have hB : 0 ≤ ∏ q ∈ S, (1 - g q) := Finset.prod_nonneg (fun q hq => (hpos q hq).le)
  have hw0 : ∀ p ∈ S, 0 ≤ g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) :=
    fun p hp => by
      apply mul_nonneg (hgp p (hSP p hp)).1
      rw [hV p hp]
      exact Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)
  refine leaf306_abel_weights_tp_proved306 S z hz hSz
    (fun p => g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) hw0
    (∏ q ∈ S, (1 - g q)) K hB hK1 ?_ φ hφa hφ0 D hD0 hs hint
  intro u hu1 huz
  have hsum : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) =
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) - ∏ q ∈ S, (1 - g q) := by
    rw [← tail_telescope_tp306 g u S]
    exact Finset.sum_congr rfl (fun p hp => by rw [hV p (mem_filter.mp hp).1])
  show ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) ≤ _
  rw [hsum]
  have hsplit : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) *
      ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) = ∏ q ∈ S, (1 - g q) := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun q : ℕ => (q : ℝ) < u) (fun q => 1 - g q)
    simp only [not_lt] at this
    exact this
  have hQpos : 0 < ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) :=
    Finset.prod_pos (fun q hq => hpos q (mem_filter.mp hq).1)
  have hA : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) =
      (∏ q ∈ S, (1 - g q)) *
        ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← hsplit]
    field_simp
  have h29' := h29 z u hu1 huz le_rfl
  rw [hA]
  have : (∏ q ∈ S, (1 - g q)) * ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ ≤
      (∏ q ∈ S, (1 - g q)) * (K * (log z / log u)) :=
    mul_le_mul_of_nonneg_left h29' hB
  linarith


/-- Check, not a new statement: same type as the LEAF of Split306TwoParamF.lean. -/
example : (type_of% @leaf306_abel_stieltjes_tp) = (type_of% @leaf306_abel_stieltjes_tp_proved306) :=
  rfl

/-- The exact statement of the HARD LEAF leaf306_stieltjes_large_tp of Split306TwoParamC.lean,
BJS display 34 for s ≥ 3. PROVED: the proof of leaf306_stieltjes_large_tp_final306 of
Split306TwoParamF.lean with phi = f_(n-1) + B h and leaf306_abel_stieltjes_tp_proved306 in place of
the LEAF. -/
theorem leaf306_stieltjes_large_tp_proved306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  have hdom : ∀ x : ℝ, 2 ≤ x → (Odd (n - 1) ∧ 1 ≤ x) ∨ (Even (n - 1) ∧ 2 ≤ x) := fun x hx => by
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, hx⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hint_f := fshift_integrable_tp306 (n - 1) (by omega) (log D / log z) hs
  have hint_h := leaf306_hshift_integrable (log D / log z) (by linarith)
  exact leaf306_abel_stieltjes_tp_proved306 P hP z hz g hgp K hK1 h29
    (fun x => bjsF306 (n - 1) x + B * LeanLab.ChenExplicit.hSieve x)
    (fun x y hx hxy => add_le_add (fn_antitone_tp306 (n - 1) (by omega) x y (hdom x hx) hxy)
      (mul_le_mul_of_nonneg_left (hSieve_antitone_tp306 x y (by linarith) hxy) hB))
    (fun x hx => add_nonneg (leaf306_fn_nonneg (n - 1) x (hdom x hx))
      (mul_nonneg hB (hSieve_nonneg306 x (by linarith))))
    D hD0 hs (hint_f.add (hint_h.const_mul B))

/-- Check, not a new statement: same type as the HARD LEAF of Split306TwoParamC.lean. -/
example : (type_of% @leaf306_stieltjes_large_tp) = (type_of% @leaf306_stieltjes_large_tp_proved306) :=
  rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.abel_core_tp306
#print axioms LeanLab.Cai2002.leaf306_abel_weights_tp_proved306
#print axioms LeanLab.Cai2002.leaf306_abel_stieltjes_tp_proved306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_large_tp_proved306
