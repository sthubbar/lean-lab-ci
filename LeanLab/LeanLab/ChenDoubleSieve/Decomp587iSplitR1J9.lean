import LeanLab.ChenDoubleSieve.Decomp587i
import LeanLab.ChenDoubleSieve.Task587CapChain1122
import LeanLab.ChenDoubleSieve.Task587CapChain562

/-!
Split of `r1j9_short` from `LeanLab.ChenDoubleSieve.Decomp587i`.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 113 / 50 and 63 / 25.
Above 63 / 25 the kernel argument is at least 31 / 10 on the whole box, so a uniform cap
563 / 1000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR1J9
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30. For u at least 31 / 10 one has omega u at most
563 / 1000; numerically the last crossing of this level is below 31 / 10 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (31 / 10 : ℝ) ≤ u) :
    ω u ≤ (563 / 1000 : ℝ) :=
  CapChain.cap_563 hω hu

/-! ### Iterated integral reduction on the ordered chamber -/

private theorem int_fin1_eq {g : ℝ → ℝ} :
    (∫ y : Fin 1 → ℝ, g (y 0)) = ∫ t : ℝ, g t := by
  have h := integral_fin_nat_prod_volume_eq_prod (n := 1) (E := fun _ : Fin 1 => ℝ)
    (f := fun _ t => g t)
  simpa using h

private theorem int_fin1_set {g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ y : Fin 1 → ℝ in {y : Fin 1 → ℝ | y 0 ∈ s}, g (y 0)) = ∫ t in s, g t := by
  have hm : MeasurableSet {y : Fin 1 → ℝ | y 0 ∈ s} :=
    hs.preimage (measurable_pi_apply (0 : Fin 1))
  rw [← MeasureTheory.integral_indicator hm, ← MeasureTheory.integral_indicator hs]
  have he : (fun y : Fin 1 → ℝ =>
        {y : Fin 1 → ℝ | y 0 ∈ s}.indicator (fun y : Fin 1 → ℝ => g (y 0)) y)
      = fun y : Fin 1 → ℝ => s.indicator g (y 0) := by
    funext y
    by_cases hy : y 0 ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : Fin 1 → ℝ | y 0 ∈ s} from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : Fin 1 → ℝ | y 0 ∈ s} from hy)]
  rw [he, int_fin1_eq]

private theorem domain2_fin_eq (a H : ℝ) (haH : a ≤ H) (G : ℝ → ℝ → ℝ)
    (hG : ContinuousOn (fun y : Fin 2 → ℝ => G (y 0) (y 1))
      (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H))) :
    (∫ y in domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H), G (y 0) (y 1))
      = ∫ x1 in a..H, ∫ x0 in a..x1, G x0 x1 := by
  have hD : MeasurableSet (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)) :=
    (Wu04I1.domain_isCompact _ _).measurableSet
  have hfi : IntegrableOn (fun y : Fin 2 → ℝ => G (y 0) (y 1))
      (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)) volume :=
    hG.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  rw [← integral_indicator hD]
  rw [Task562.integral_last _ (hfi.integrable_indicator hD)]
  have hinner (u : ℝ) :
      (∫ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)).indicator
          (fun y : Fin 2 → ℝ => G (y 0) (y 1)) (Fin.snoc y u))
        = (Icc a H).indicator (fun u => ∫ x0 in a..u, G x0 u) u := by
    by_cases hu : u ∈ Icc a H
    · have hfun : (fun y : Fin 1 → ℝ => (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)).indicator
            (fun y : Fin 2 → ℝ => G (y 0) (y 1)) (Fin.snoc y u))
          = (domain (fun _ : Fin 1 => a) (fun _ : Fin 1 => u)).indicator
            (fun y : Fin 1 → ℝ => G (y 0) u) := by
        funext y
        by_cases hy : y ∈ domain (fun _ : Fin 1 => a) (fun _ : Fin 1 => u)
        · rw [indicator_of_mem ((Task562.domain_snoc hu y).mpr hy), indicator_of_mem hy]
          simp [Fin.snoc]
        · rw [indicator_of_notMem (fun h => hy ((Task562.domain_snoc hu y).mp h)), indicator_of_notMem hy]
      rw [hfun]
      have hD1 : MeasurableSet (domain (fun _ : Fin 1 => a) (fun _ : Fin 1 => u)) :=
        (Wu04I1.domain_isCompact _ _).measurableSet
      rw [integral_indicator hD1]
      have hset : domain (fun _ : Fin 1 => a) (fun _ : Fin 1 => u)
          = {y : Fin 1 → ℝ | y 0 ∈ Set.Icc a u} := by
        ext y
        constructor
        · intro hy; exact ⟨(hy.2 0).1, (hy.2 0).2⟩
        · intro hy
          refine ⟨?_, ?_⟩
          · intro i j hij
            fin_cases i
            fin_cases j
            simp
          · intro j; fin_cases j; exact hy
      rw [hset]
      rw [int_fin1_set (g := fun t => G t u) (s := Set.Icc a u) measurableSet_Icc]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1]
      exact (indicator_of_mem hu (f := fun u => ∫ x0 in a..u, G x0 u)).symm
    · have hzero : ∀ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)).indicator
          (fun y : Fin 2 → ℝ => G (y 0) (y 1)) (Fin.snoc y u) = 0 := by
        intro y
        exact Set.indicator_of_notMem (s := domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H))
          (f := fun y : Fin 2 → ℝ => G (y 0) (y 1)) (fun h => by
            have h1 : (Fin.snoc y u : Fin 2 → ℝ) (1 : Fin 2) = u := by simp [Fin.snoc]
            have h2 := h.2 1
            rw [h1] at h2
            exact hu h2)
      have hz' : (∫ y : Fin 1 → ℝ, (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)).indicator
          (fun y : Fin 2 → ℝ => G (y 0) (y 1)) (Fin.snoc y u)) = 0 := by
        have hfun0 : (fun y : Fin 1 → ℝ => (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => H)).indicator
            (fun y : Fin 2 → ℝ => G (y 0) (y 1)) (Fin.snoc y u)) = fun _ => (0 : ℝ) := funext hzero
        rw [hfun0]
        simp only [Pi.zero_apply, integral_zero]
      rw [hz']
      exact (Set.indicator_of_notMem (s := Set.Icc a H) hu (fun u => ∫ x0 in a..u, G x0 u)).symm
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le haH]

/-! ### One dimensional power and logarithm integrals -/

private lemma zpow_ne_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (0 : ℝ) ∉ Set.uIcc a b := by
  intro h
  have h1 : a ≤ 0 ∧ 0 ≤ b ∨ b ≤ 0 ∧ 0 ≤ a := Set.mem_uIcc.mp h
  rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma int_zpow_ne {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {E : ℤ} (hE : E ≠ -1) :
    ∫ x in a..b, x ^ E = (b ^ (E + 1) - a ^ (E + 1)) / ((E : ℝ) + 1) := by
  have h := integral_zpow (a := a) (b := b) (n := E) (Or.inr ⟨hE, zpow_ne_of_pos ha hab⟩)
  simpa using h

private lemma int_zpow_neg_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x ^ (-1 : ℤ) = Real.log (b / a) := by
  have h : (fun x : ℝ => x ^ (-1 : ℤ)) = fun x => x⁻¹ := by
    funext x; simp
  rw [h]
  exact integral_inv_of_pos ha (ha.trans_le hab)

private lemma zpow_succ_mul_inv {E : ℤ} {x : ℝ} (hx : x ≠ 0) :
    x ^ (E + 1) * x⁻¹ = x ^ E := by
  rw [← zpow_sub_one₀ hx]
  congr 1
  ring

private lemma hasDerivAt_zpow_log {E : ℤ} (hE : E ≠ -1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ (E + 1) * Real.log t / ((E : ℝ) + 1)
        - t ^ (E + 1) / ((E : ℝ) + 1) ^ 2)
      (x ^ E * Real.log x) x := by
  have hne : ((E : ℝ) + 1) ≠ 0 := by
    intro h
    apply hE
    have h1 : (E : ℝ) = -1 := by linarith
    exact_mod_cast h1
  have hp : HasDerivAt (fun t : ℝ => t ^ (E + 1)) (((E + 1 : ℤ) : ℝ) * x ^ ((E + 1) - 1)) x :=
    hasDerivAt_zpow (E + 1) x (Or.inl hx)
  have hps : ((E + 1 : ℤ) : ℝ) * x ^ ((E + 1) - 1) = ((E : ℝ) + 1) * x ^ E := by
    have hz : (E + 1) - 1 = E := by ring
    rw [hz]; push_cast; ring
  rw [hps] at hp
  have hl : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := hasDerivAt_log hx
  have h1 : HasDerivAt (fun t : ℝ => t ^ (E + 1) * Real.log t)
      ((((E : ℝ) + 1) * x ^ E) * Real.log x + x ^ (E + 1) * x⁻¹) x := hp.mul hl
  have h2 : HasDerivAt (fun t : ℝ => t ^ (E + 1) * Real.log t / ((E : ℝ) + 1))
      (((((E : ℝ) + 1) * x ^ E) * Real.log x + x ^ (E + 1) * x⁻¹) / ((E : ℝ) + 1)) x :=
    h1.div_const _
  have h3 : HasDerivAt (fun t : ℝ => t ^ (E + 1) / ((E : ℝ) + 1) ^ 2)
      ((((E : ℝ) + 1) * x ^ E) / ((E : ℝ) + 1) ^ 2) x := hp.div_const _
  have h4 := h2.sub h3
  refine h4.congr_deriv ?_
  rw [zpow_succ_mul_inv hx]
  field_simp [hne]
  ring

private lemma int_zpow_log_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {E : ℤ} (hE : E ≠ -1) :
    ∫ x in a..b, x ^ E * Real.log x =
      b ^ (E + 1) * Real.log b / ((E : ℝ) + 1) - b ^ (E + 1) / ((E : ℝ) + 1) ^ 2
        - (a ^ (E + 1) * Real.log a / ((E : ℝ) + 1) - a ^ (E + 1) / ((E : ℝ) + 1) ^ 2) := by
  have hzpow_cont : ContinuousOn (fun x : ℝ => x ^ E) (Set.uIcc a b) := by
    refine (continuousOn_zpow₀ E).mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hlog_cont : ContinuousOn (fun x : ℝ => Real.log x) (Set.uIcc a b) := by
    refine Real.continuousOn_log.mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ E * Real.log x) (Set.uIcc a b) :=
    hzpow_cont.mul hlog_cont
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t ^ (E + 1) * Real.log t / ((E : ℝ) + 1)
        - t ^ (E + 1) / ((E : ℝ) + 1) ^ 2)
    (f' := fun x : ℝ => x ^ E * Real.log x)
    (fun x hx => by
      have hx0 : x ≠ 0 := by
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact hasDerivAt_zpow_log hE hx0)
    hcont.intervalIntegrable

private lemma int_zpow_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {E : ℤ} (hE : E ≠ -1) :
    ∫ x in a..b, x ^ E * Real.log (x / a) =
      b ^ (E + 1) * Real.log (b / a) / ((E : ℝ) + 1)
        - (b ^ (E + 1) - a ^ (E + 1)) / ((E : ℝ) + 1) ^ 2 := by
  have hl : ∀ x ∈ Set.uIcc a b, Real.log (x / a) = Real.log x - Real.log a := by
    intro x hx
    have hx0 : 0 < x := by
      rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact Real.log_div hx0.ne' ha.ne'
  have hEq : ∫ x in a..b, x ^ E * Real.log (x / a)
      = ∫ x in a..b, (x ^ E * Real.log x - Real.log a * x ^ E) := by
    apply intervalIntegral.integral_congr
    intro x hx
    show x ^ E * Real.log (x / a) = x ^ E * Real.log x - Real.log a * x ^ E
    rw [hl x (by simpa using hx)]
    ring
  rw [hEq]
  have hzpow_cont : ContinuousOn (fun x : ℝ => x ^ E) (Set.uIcc a b) := by
    refine (continuousOn_zpow₀ E).mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hlog_cont : ContinuousOn (fun x : ℝ => Real.log x) (Set.uIcc a b) := by
    refine Real.continuousOn_log.mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hi1 : IntervalIntegrable (fun x : ℝ => x ^ E * Real.log x) volume a b :=
    (hzpow_cont.mul hlog_cont).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => Real.log a * x ^ E) volume a b :=
    (hzpow_cont.const_mul (Real.log a)).intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    int_zpow_log_mul ha hab hE, int_zpow_ne ha hab hE]
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne']
  field_simp
  ring

/-! ### Three dimensional iterated integral reduction -/

private lemma fin_snoc_eq_vec2 (y : Fin 2 → ℝ) (u : ℝ) :
    (Fin.snoc y u : Fin 3 → ℝ) = ![y 0, y 1, u] := by
  funext i; fin_cases i <;> simp [Fin.snoc]

private lemma fin_snoc_continuous (u : ℝ) :
    Continuous (fun y : Fin 2 → ℝ => (Fin.snoc y u : Fin 3 → ℝ)) := by
  have : (fun y : Fin 2 → ℝ => (Fin.snoc y u : Fin 3 → ℝ)) = fun y => ![y 0, y 1, u] := by
    funext y; exact fin_snoc_eq_vec2 y u
  rw [this]
  fun_prop

private theorem domain3_eq (a b : ℝ) (hab : a ≤ b) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContinuousOn f (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b))) :
    (∫ x in domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b), f x) =
      ∫ x2 in a..b, ∫ x1 in a..x2, ∫ x0 in a..x1, f ![x0, x1, x2] := by
  have hD : MeasurableSet (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)) :=
    (Wu04I1.domain_isCompact _ _).measurableSet
  have hfi : IntegrableOn f (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)) volume :=
    hf.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  rw [← integral_indicator hD]
  rw [Task562.integral_last _ (hfi.integrable_indicator hD)]
  have hinner (u : ℝ) :
      (∫ y : Fin 2 → ℝ, (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)).indicator f (Fin.snoc y u))
        = (Icc a b).indicator (fun u => ∫ x1 in a..u, ∫ x0 in a..x1, f ![x0, x1, u]) u := by
    by_cases hu : u ∈ Icc a b
    · have hfun : (fun y : Fin 2 → ℝ =>
          (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)).indicator f (Fin.snoc y u))
          = (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u)).indicator
              (fun y : Fin 2 → ℝ => f (Fin.snoc y u)) := by
        funext y
        by_cases hy : y ∈ domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u)
        · rw [indicator_of_mem ((Task562.domain_snoc hu y).mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun h => hy ((Task562.domain_snoc hu y).mp h)), indicator_of_notMem hy]
      rw [hfun]
      have hD2 : MeasurableSet (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u)) :=
        (Wu04I1.domain_isCompact _ _).measurableSet
      rw [integral_indicator hD2]
      have hcont : ContinuousOn (fun y : Fin 2 → ℝ => f (Fin.snoc y u))
          (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u)) := by
        apply hf.comp (fin_snoc_continuous u).continuousOn
        intro y hy
        exact (Task562.domain_snoc hu y).mpr hy
      have hGeq : (fun y : Fin 2 → ℝ => f (Fin.snoc y u))
          = fun y : Fin 2 → ℝ => (fun x0 x1 => f ![x0, x1, u]) (y 0) (y 1) := by
        funext y; rw [fin_snoc_eq_vec2 y u]
      have hcont2 : ContinuousOn (fun y : Fin 2 → ℝ => (fun x0 x1 => f ![x0, x1, u]) (y 0) (y 1))
          (domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u)) := by
        rw [← hGeq]; exact hcont
      have h2 := domain2_fin_eq a u hu.1 (fun x0 x1 => f ![x0, x1, u]) hcont2
      have h2' : (∫ y : Fin 2 → ℝ in domain (fun _ : Fin 2 => a) (fun _ : Fin 2 => u), f (Fin.snoc y u))
          = ∫ x1 in a..u, ∫ x0 in a..x1, f ![x0, x1, u] := by
        rw [hGeq]; exact h2
      rw [h2']
      exact (Set.indicator_of_mem hu (f := fun u => ∫ x1 in a..u, ∫ x0 in a..x1, f ![x0, x1, u])).symm
    · have hzero : ∀ y : Fin 2 → ℝ,
          (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)).indicator f (Fin.snoc y u) = 0 := by
        intro y
        refine Set.indicator_of_notMem (s := domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b))
          (f := f) (fun h => hu ?_)
        have h2 := h.2 (2 : Fin 3)
        have hsn : (Fin.snoc y u : Fin 3 → ℝ) 2 = u := by simp [Fin.snoc]
        simp only [hsn] at h2
        exact h2
      have hz' : (∫ y : Fin 2 → ℝ,
          (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)).indicator f (Fin.snoc y u)) = 0 := by
        have hf0 : (fun y : Fin 2 → ℝ =>
            (domain (fun _ : Fin 3 => a) (fun _ : Fin 3 => b)).indicator f (Fin.snoc y u)) = fun _ => (0:ℝ) :=
          funext hzero
        rw [hf0]
        simp
      rw [hz']
      exact (Set.indicator_of_notMem (s := Icc a b) hu
        (fun u => ∫ x1 in a..u, ∫ x0 in a..x1, f ![x0, x1, u])).symm
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-! ### Closed forms for monomial integrals over the ordered simplex -/

private lemma int_E (E : ℤ) :
    ∫ x in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ E
      = if E = -1 then Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ))
        else ((100 / 243 : ℝ) ^ (E + 1) - (50 / 177 : ℝ) ^ (E + 1)) / ((E : ℝ) + 1) := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hab : (50 / 177 : ℝ) ≤ 100 / 243 := by norm_num
  by_cases h : E = -1
  · rw [if_pos h, h]
    exact int_zpow_neg_one ha hab
  · rw [if_neg h]
    exact int_zpow_ne ha hab h

private lemma int_E_log (E : ℤ) (hE : E ≠ -1) :
    ∫ x in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ E * Real.log (x / (50 / 177 : ℝ))
      = (100 / 243 : ℝ) ^ (E + 1) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) / ((E : ℝ) + 1)
        - ((100 / 243 : ℝ) ^ (E + 1) - (50 / 177 : ℝ) ^ (E + 1)) / ((E : ℝ) + 1) ^ 2 :=
  int_zpow_log_div (by norm_num) (by norm_num) hE

private lemma int_zpow_log_anti (E : ℤ) (hE : E ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ (E + 1) * Real.log (t / (50 / 177 : ℝ)) / ((E : ℝ) + 1)
        - t ^ (E + 1) / ((E : ℝ) + 1) ^ 2)
      (x ^ E * Real.log (x / (50 / 177 : ℝ))) x := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t / (50 / 177 : ℝ))) (1 / x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t / (50 / 177 : ℝ)) (1 / (50 / 177 : ℝ)) x := by
      simpa using (hasDerivAt_id x).div_const (50 / 177 : ℝ)
    have h2 := (Real.hasDerivAt_log (x := x / (50 / 177 : ℝ)) (div_ne_zero hx.ne' ha.ne')).comp x h1
    have h3 : (x / (50 / 177 : ℝ))⁻¹ * (1 / (50 / 177 : ℝ)) = 1 / x := by
      field_simp
    rw [h3] at h2
    simpa [Function.comp_def] using h2
  have hp : HasDerivAt (fun t : ℝ => t ^ (E + 1)) (((E : ℝ) + 1) * x ^ E) x := by
    have h := hasDerivAt_zpow (E + 1) x (Or.inl hx.ne')
    have hsub : (E + 1) - 1 = E := by ring
    simpa [hsub] using h
  have hne : ((E : ℝ) + 1) ≠ 0 := by
    intro h
    apply hE
    have h1 : (E : ℝ) = -1 := by linarith
    exact_mod_cast h1
  have h1 : HasDerivAt (fun t : ℝ => t ^ (E + 1) * Real.log (t / (50 / 177 : ℝ)))
      ((((E : ℝ) + 1) * x ^ E) * Real.log (x / (50 / 177 : ℝ)) + x ^ (E + 1) * (1 / x)) x :=
    hp.mul hlog
  have h2 := (h1.div_const ((E : ℝ) + 1)).sub (hp.div_const (((E : ℝ) + 1) ^ 2))
  have hxE : x ^ (E + 1) * (1 / x) = x ^ E := by
    have h1 : (1 / x : ℝ) = x ^ (-1 : ℤ) := by simp
    rw [h1, ← zpow_add₀ hx.ne']
    congr 1; ring
  refine h2.congr_deriv ?_
  rw [hxE]
  field_simp [hne]
  ring

private lemma zpow_add_1 (x : ℝ) (hx : x ≠ 0) (C : ℤ) : x ^ C * x = x ^ (C + 1) := by
  rw [zpow_add_one₀ hx]

private lemma zpow_comb (x : ℝ) (hx : x ≠ 0) (C B : ℤ) :
    x ^ C * (x ^ (B + 1)) = x ^ (C + B + 1) := by
  rw [← zpow_add₀ hx]; congr 1; ring

/-! ### Derivative building blocks and monomial antiderivatives -/

private lemma hasDerivAt_log_div_a {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log (t / (50 / 177 : ℝ))) (1 / x) x := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have h1 : HasDerivAt (fun t : ℝ => t / (50 / 177 : ℝ)) (1 / (50 / 177 : ℝ)) x := by
    simpa using (hasDerivAt_id x).div_const (50 / 177 : ℝ)
  have h2 := (Real.hasDerivAt_log (x := x / (50 / 177 : ℝ)) (div_ne_zero hx.ne' ha.ne')).comp x h1
  have h3 : (x / (50 / 177 : ℝ))⁻¹ * (1 / (50 / 177 : ℝ)) = 1 / x := by
    field_simp
  rw [h3] at h2
  simpa [Function.comp_def] using h2

private lemma hasDerivAt_zpow_div (E : ℤ) (hE : E ≠ -1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ (E + 1) / ((E : ℝ) + 1)) (x ^ E) x := by
  have hp := hasDerivAt_zpow (E + 1) x (Or.inl hx)
  have hne : ((E : ℝ) + 1) ≠ 0 := by
    intro h
    apply hE
    have h1 : (E : ℝ) = -1 := by linarith
    exact_mod_cast h1
  have hcast : ((E : ℝ) + 1) = ((E + 1 : ℤ) : ℝ) := by push_cast; ring
  have hdiv := hp.div_const ((E : ℝ) + 1)
  have hsub : (E + 1) - 1 = E := by ring
  refine hdiv.congr_deriv ?_
  rw [hcast, hsub]
  field_simp [hne]

private lemma anti_negA_neg1 (B : ℤ) (hB : B ≤ -2) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        (1 / ((B : ℝ) + 1)) * (s ^ (B + 1) * Real.log (s / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - s ^ (B + 1) / ((B : ℝ) + 1) ^ 2)
        - (1 / ((B : ℝ) + 1)) ^ 2 * (s ^ (B + 1) / ((B : ℝ) + 1))
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * Real.log (s / (50 / 177 : ℝ)))
      (t ^ (-1 : ℤ) * (t ^ (B + 1) * Real.log (t / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)) t := by
  have htne : t ≠ 0 := ht.ne'
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by
    have h : (B : ℝ) ≤ -2 := by exact_mod_cast hB
    linarith
  have d1 : HasDerivAt (fun s : ℝ => s ^ (B + 1) * Real.log (s / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
        - s ^ (B + 1) / ((B : ℝ) + 1) ^ 2)
      (t ^ B * Real.log (t / (50 / 177 : ℝ))) t :=
    int_zpow_log_anti B hBne ht
  have d2 : HasDerivAt (fun s : ℝ => s ^ (B + 1) / ((B : ℝ) + 1)) (t ^ B) t :=
    hasDerivAt_zpow_div B hBne htne
  have d3 : HasDerivAt (fun s : ℝ => Real.log (s / (50 / 177 : ℝ))) (1 / t) t :=
    hasDerivAt_log_div_a ht
  have h1 := d1.const_mul (1 / ((B : ℝ) + 1))
  have h2 := d2.const_mul ((1 / ((B : ℝ) + 1)) ^ 2)
  have h3 := d3.const_mul ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2)
  have hsum := (h1.sub h2).add h3
  refine hsum.congr_deriv ?_
  have hpow : t ^ (-1 : ℤ) * t ^ (B + 1) = t ^ B := by
    rw [← zpow_add₀ htne]; congr 1; ring
  have hinv : (1 / t : ℝ) = t ^ (-1 : ℤ) := by simp
  rw [hinv, ← hpow]
  field_simp [hB1]
  ring

private lemma anti_negA_pos (B C : ℤ) (hB : B ≤ -2) (hC : 0 ≤ C) (hCB : C + B + 1 ≠ -1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        (1 / ((B : ℝ) + 1)) * (s ^ (C + B + 2) * Real.log (s / (50 / 177 : ℝ)) / (((C + B + 1 : ℤ) : ℝ) + 1)
            - s ^ (C + B + 2) / (((C + B + 1 : ℤ) : ℝ) + 1) ^ 2)
        - (1 / ((B : ℝ) + 1)) ^ 2 * (s ^ (C + B + 2) / (((C + B + 1 : ℤ) : ℝ) + 1))
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * (s ^ (C + 1) / ((C : ℝ) + 1)))
      (t ^ C * (t ^ (B + 1) * Real.log (t / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)) t := by
  have htne : t ≠ 0 := ht.ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by
    have h : (B : ℝ) ≤ -2 := by exact_mod_cast hB
    linarith
  have hCne : C ≠ -1 := by intro h; rw [h] at hC; norm_num at hC
  have d1 : HasDerivAt (fun s : ℝ => s ^ (C + B + 2) * Real.log (s / (50 / 177 : ℝ)) / (((C + B + 1 : ℤ) : ℝ) + 1)
        - s ^ (C + B + 2) / (((C + B + 1 : ℤ) : ℝ) + 1) ^ 2)
      (t ^ (C + B + 1) * Real.log (t / (50 / 177 : ℝ))) t := by
    have h := int_zpow_log_anti (C + B + 1) hCB ht
    have e1 : (C + B + 1) + 1 = C + B + 2 := by ring
    rw [e1] at h
    exact h
  have d2 : HasDerivAt (fun s : ℝ => s ^ (C + B + 2) / (((C + B + 1 : ℤ) : ℝ) + 1))
      (t ^ (C + B + 1)) t := by
    have h := hasDerivAt_zpow_div (C + B + 1) hCB htne
    have e1 : (C + B + 1) + 1 = C + B + 2 := by ring
    rw [e1] at h
    exact h
  have d3 : HasDerivAt (fun s : ℝ => s ^ (C + 1) / ((C : ℝ) + 1)) (t ^ C) t :=
    hasDerivAt_zpow_div C hCne htne
  have h1 := d1.const_mul (1 / ((B : ℝ) + 1))
  have h2 := d2.const_mul ((1 / ((B : ℝ) + 1)) ^ 2)
  have h3 := d3.const_mul ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2)
  have hsum := (h1.sub h2).add h3
  refine hsum.congr_deriv ?_
  have hpow : t ^ C * t ^ (B + 1) = t ^ (C + B + 1) := by
    rw [← zpow_add₀ htne]; congr 1; ring
  rw [← hpow]
  field_simp [hB1]
  ring

/-! ### Monomial integrals over the ordered simplex -/

private lemma cont_zpow_uIcc (E : ℤ) :
    ContinuousOn (fun x : ℝ => x ^ E) (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := by
  refine (continuousOn_zpow₀ E).mono ?_
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  have hx' : (50 / 177 : ℝ) ≤ x := by
    rw [Set.uIcc_of_le (by norm_num : (50 / 177 : ℝ) ≤ 100 / 243)] at hx
    exact hx.1
  linarith

private lemma cont_zpow_log_uIcc (E : ℤ) :
    ContinuousOn (fun x : ℝ => x ^ E * Real.log (x / (50 / 177 : ℝ)))
      (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := by
  apply ContinuousOn.mul (cont_zpow_uIcc E)
  apply ContinuousOn.log (continuousOn_id.div_const _)
  intro x hx
  have hx' : (0 : ℝ) < x := by
    have h : (50 / 177 : ℝ) ≤ x := by
      rw [Set.uIcc_of_le (by norm_num : (50 / 177 : ℝ) ≤ 100 / 243)] at hx
      exact hx.1
    linarith
  exact div_ne_zero hx'.ne' (by norm_num)

private lemma J_negA_neg1 (B : ℤ) (hB : B ≤ -2) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
        (x 0) ^ (-1 : ℤ) * (x 1) ^ B * (x 2) ^ (-1 : ℤ))
      = (1 / ((B : ℝ) + 1)) *
          (((100 / 243 : ℝ) ^ (B + 1) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) / ((B : ℝ) + 1))
            - (((100 / 243 : ℝ) ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2))
        - (1 / ((B : ℝ) + 1)) ^ 2 *
          (((100 / 243 : ℝ) ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) *
          Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hab : (50 / 177 : ℝ) ≤ 100 / 243 := by norm_num
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by
    have h : (B : ℝ) ≤ -2 := by exact_mod_cast hB
    linarith
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => (x 0) ^ (-1 : ℤ) * (x 1) ^ B * (x 2) ^ (-1 : ℤ))
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact ContinuousOn.zpow₀ (continuousOn_apply 0 _) (-1) (fun x hx => Or.inl (by
          have h := (hx.2 0).1; linarith))
      · exact ContinuousOn.zpow₀ (continuousOn_apply 1 _) B (fun x hx => Or.inl (by
          have h := (hx.2 1).1; linarith))
    · exact ContinuousOn.zpow₀ (continuousOn_apply 2 _) (-1) (fun x hx => Or.inl (by
        have h := (hx.2 2).1; linarith))
  rw [domain3_eq (50 / 177) (100 / 243) hab _ hcont]
  have hvec : ∀ x0 x1 x2 : ℝ, (![x0, x1, x2] : Fin 3 → ℝ) 0 ^ (-1 : ℤ) * (![x0, x1, x2] : Fin 3 → ℝ) 1 ^ B * (![x0, x1, x2] : Fin 3 → ℝ) 2 ^ (-1 : ℤ) = x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ (-1 : ℤ) := by
    intro x0 x1 x2; simp
  simp only [hvec]
  have h1 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, ∫ x0 in (50 / 177 : ℝ)..x1,
          x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ (-1 : ℤ))
        = (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ))) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    apply intervalIntegral.integral_congr
    intro x1 hx1
    rw [Set.uIcc_of_le hx2.1] at hx1
    show (∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ (-1 : ℤ))
        = x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ))
    rw [show (fun x0 : ℝ => x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ (-1 : ℤ))
        = fun x0 : ℝ => (x1 ^ B * x2 ^ (-1 : ℤ)) * x0 ^ (-1 : ℤ) by funext x0; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_neg_one ha hx1.1]
  have hstep1 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        ∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ (-1 : ℤ))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
          x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h1 x2 hx2
  rw [hstep1]
  have h2 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ)))
        = x2 ^ (-1 : ℤ) * (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    show (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ)))
        = x2 ^ (-1 : ℤ) * (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)
    rw [show (fun x1 : ℝ => x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ)))
        = fun x1 : ℝ => x2 ^ (-1 : ℤ) * (x1 ^ B * Real.log (x1 / (50 / 177 : ℝ))) by funext x1; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_log_div ha hx2.1 hBne]
  have hstep2 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        x1 ^ B * x2 ^ (-1 : ℤ) * Real.log (x1 / (50 / 177 : ℝ)))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ (-1 : ℤ) *
          (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h2 x2 hx2
  rw [hstep2]
  -- rewrite the integrand as a linear combination of x^B log(x/a), x^B and x^{-1}
  have hcoin : ∀ x ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      x ^ (-1 : ℤ) * (x ^ (B + 1) * Real.log (x / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)
        = (1 / ((B : ℝ) + 1)) * (x ^ B * Real.log (x / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x ^ B
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x ^ (-1 : ℤ) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have h := ha
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.1]
    have hpm1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
    have hpb : x ^ (B + 1) = x ^ B * x := by rw [zpow_add_one₀ hx0]
    rw [hpm1, hpb]
    field_simp [hB1]
    ring
  have hcongr : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ (-1 : ℤ) *
          (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ),
          ((1 / ((B : ℝ) + 1)) * (x2 ^ B * Real.log (x2 / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x2 ^ B
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x2 ^ (-1 : ℤ))) :=
    intervalIntegral.integral_congr hcoin
  rw [hcongr]
  have i1 : IntervalIntegrable (fun x : ℝ => x ^ B * Real.log (x / (50 / 177 : ℝ))) volume (50 / 177) (100 / 243) :=
    (cont_zpow_log_uIcc B).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ B) volume (50 / 177) (100 / 243) :=
    (cont_zpow_uIcc B).intervalIntegrable
  have i3 : IntervalIntegrable (fun x : ℝ => x ^ (-1 : ℤ)) volume (50 / 177) (100 / 243) :=
    (cont_zpow_uIcc (-1)).intervalIntegrable
  have e1 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ),
        (1 / ((B : ℝ) + 1)) * (x ^ B * Real.log (x / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x ^ B
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x ^ (-1 : ℤ))
      = (1 / ((B : ℝ) + 1)) * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ B * Real.log (x / (50 / 177 : ℝ)))
        - (1 / ((B : ℝ) + 1)) ^ 2 * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ B)
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ (-1 : ℤ)) := by
    rw [intervalIntegral.integral_add (i1.const_mul _ |>.sub (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hl2 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ B)
      = ((100 / 243 : ℝ) ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) :=
    int_zpow_ne ha hab hBne
  have hl3 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ (-1 : ℤ))
      = Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) :=
    int_zpow_neg_one ha hab
  rw [e1, int_zpow_log_div ha hab hBne, hl2, hl3]
  try simp only [show (1 : ℤ) + B = B + 1 from by ring]
  try ring

private lemma J_negA_pos (B C : ℤ) (hB : B ≤ -2) (hC : 0 ≤ C) (hCB : C + B + 1 ≠ -1) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
        (x 0) ^ (-1 : ℤ) * (x 1) ^ B * (x 2) ^ C)
      = (1 / ((B : ℝ) + 1)) *
          (((100 / 243 : ℝ) ^ (C + B + 2) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ))
              / (((C + B + 1 : ℤ) : ℝ) + 1))
            - (((100 / 243 : ℝ) ^ (C + B + 2) - (50 / 177 : ℝ) ^ (C + B + 2))
              / ((((C + B + 1 : ℤ) : ℝ) + 1) ^ 2)))
        - (1 / ((B : ℝ) + 1)) ^ 2 *
          (((100 / 243 : ℝ) ^ (C + B + 2) - (50 / 177 : ℝ) ^ (C + B + 2))
            / (((C + B + 1 : ℤ) : ℝ) + 1))
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) *
          (((100 / 243 : ℝ) ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)) := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hab : (50 / 177 : ℝ) ≤ 100 / 243 := by norm_num
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have hCne : C ≠ -1 := by intro h; rw [h] at hC; norm_num at hC
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by
    have h : (B : ℝ) ≤ -2 := by exact_mod_cast hB
    linarith
  have hC1 : ((C : ℝ) + 1) ≠ 0 := by
    have h : (C : ℝ) ≥ 0 := by exact_mod_cast hC
    linarith
  have hCB1 : (((C + B + 1 : ℤ) : ℝ) + 1) ≠ 0 := by
    intro h
    apply hCB
    have h' : ((C + B + 1 : ℤ) : ℝ) = -1 := by linarith
    exact_mod_cast h'
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => (x 0) ^ (-1 : ℤ) * (x 1) ^ B * (x 2) ^ C)
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact ContinuousOn.zpow₀ (continuousOn_apply 0 _) (-1) (fun x hx => Or.inl (by
          have h := (hx.2 0).1; linarith))
      · exact ContinuousOn.zpow₀ (continuousOn_apply 1 _) B (fun x hx => Or.inl (by
          have h := (hx.2 1).1; linarith))
    · exact ContinuousOn.zpow₀ (continuousOn_apply 2 _) C (fun x hx => Or.inr hC)
  rw [domain3_eq (50 / 177) (100 / 243) hab _ hcont]
  have hvec : ∀ x0 x1 x2 : ℝ, (![x0, x1, x2] : Fin 3 → ℝ) 0 ^ (-1 : ℤ) * (![x0, x1, x2] : Fin 3 → ℝ) 1 ^ B * (![x0, x1, x2] : Fin 3 → ℝ) 2 ^ C = x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ C := by
    intro x0 x1 x2; simp
  simp only [hvec]
  have h1 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, ∫ x0 in (50 / 177 : ℝ)..x1,
          x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ C)
        = (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ))) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    apply intervalIntegral.integral_congr
    intro x1 hx1
    rw [Set.uIcc_of_le hx2.1] at hx1
    show (∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ C)
        = x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ))
    rw [show (fun x0 : ℝ => x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ C)
        = fun x0 : ℝ => (x1 ^ B * x2 ^ C) * x0 ^ (-1 : ℤ) by funext x0; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_neg_one ha hx1.1]
  have hstep1 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        ∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ (-1 : ℤ) * x1 ^ B * x2 ^ C)
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
          x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h1 x2 hx2
  rw [hstep1]
  have h2 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ)))
        = x2 ^ C * (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    show (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ)))
        = x2 ^ C * (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)
    rw [show (fun x1 : ℝ => x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ)))
        = fun x1 : ℝ => x2 ^ C * (x1 ^ B * Real.log (x1 / (50 / 177 : ℝ))) by funext x1; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_log_div ha hx2.1 hBne]
  have hstep2 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        x1 ^ B * x2 ^ C * Real.log (x1 / (50 / 177 : ℝ)))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ C *
          (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h2 x2 hx2
  rw [hstep2]
  have hcoin : ∀ x ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      x ^ C * (x ^ (B + 1) * Real.log (x / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2)
        = (1 / ((B : ℝ) + 1)) * (x ^ (C + B + 1) * Real.log (x / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x ^ (C + B + 1)
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x ^ C := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.1]
    have hpb : x ^ C * x ^ (B + 1) = x ^ (C + B + 1) := by
      rw [← zpow_add₀ hx0]; congr 1; ring
    rw [← hpb]
    field_simp [hB1]
    ring
  have hcongr : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ C *
          (x2 ^ (B + 1) * Real.log (x2 / (50 / 177 : ℝ)) / ((B : ℝ) + 1)
            - (x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1) ^ 2))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ),
          ((1 / ((B : ℝ) + 1)) * (x2 ^ (C + B + 1) * Real.log (x2 / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x2 ^ (C + B + 1)
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x2 ^ C)) :=
    intervalIntegral.integral_congr hcoin
  rw [hcongr]
  have i1 : IntervalIntegrable (fun x : ℝ => x ^ (C + B + 1) * Real.log (x / (50 / 177 : ℝ))) volume (50 / 177) (100 / 243) :=
    (cont_zpow_log_uIcc (C + B + 1)).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ (C + B + 1)) volume (50 / 177) (100 / 243) :=
    (cont_zpow_uIcc (C + B + 1)).intervalIntegrable
  have i3 : IntervalIntegrable (fun x : ℝ => x ^ C) volume (50 / 177) (100 / 243) :=
    (cont_zpow_uIcc C).intervalIntegrable
  have e1 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ),
        (1 / ((B : ℝ) + 1)) * (x ^ (C + B + 1) * Real.log (x / (50 / 177 : ℝ)))
          - (1 / ((B : ℝ) + 1)) ^ 2 * x ^ (C + B + 1)
          + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * x ^ C)
      = (1 / ((B : ℝ) + 1)) * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ (C + B + 1) * Real.log (x / (50 / 177 : ℝ)))
        - (1 / ((B : ℝ) + 1)) ^ 2 * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ (C + B + 1))
        + ((50 / 177 : ℝ) ^ (B + 1) / ((B : ℝ) + 1) ^ 2) * (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ C) := by
    rw [intervalIntegral.integral_add (i1.const_mul _ |>.sub (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hl2 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ (C + B + 1))
      = ((100 / 243 : ℝ) ^ (C + B + 2) - (50 / 177 : ℝ) ^ (C + B + 2)) / (((C + B + 1 : ℤ) : ℝ) + 1) := by
    simpa [show C + B + 1 + 1 = C + B + 2 from by ring] using int_zpow_ne ha hab hCB
  have hl3 : (∫ x : ℝ in (50 / 177 : ℝ)..(100 / 243 : ℝ), x ^ C)
      = ((100 / 243 : ℝ) ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1) :=
    int_zpow_ne ha hab hCne
  rw [e1, int_zpow_log_div ha hab hCB, hl2, hl3]
  try simp only [show (1 : ℤ) + C = C + 1 from by ring, show (1 : ℤ) + (C + B + 1) = C + B + 2 from by ring,
    show (C + B + 1 : ℤ) + 1 = C + B + 2 from by ring]
  try ring

/-! ### Antiderivatives for monomials with positive first exponent -/

private lemma hasDerivAt_sub_div (E : ℤ) (hE : E ≠ -1) (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ (E + 1) - c) / ((E : ℝ) + 1)) (x ^ E) x := by
  have h := (hasDerivAt_zpow_div E hE hx).sub_const (c / ((E : ℝ) + 1))
  have heq : (fun s : ℝ => (s ^ (E + 1) - c) / ((E : ℝ) + 1))
      = fun s : ℝ => s ^ (E + 1) / ((E : ℝ) + 1) - c / ((E : ℝ) + 1) := by
    funext s; ring
  rw [heq]
  simpa using h

private lemma anti_pos_mid (A B : ℤ) (hB : B ≤ -2) (hAB : A + B + 1 ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
        ((s ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((s ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))
      (x ^ B * (x ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have d1 := hasDerivAt_sub_div (A + B + 1) hAB ((50 / 177 : ℝ) ^ (A + B + 2)) hxne
  rw [show (A + B + 1) + 1 = A + B + 2 from by ring] at d1
  have d2 := hasDerivAt_sub_div B hBne ((50 / 177 : ℝ) ^ (B + 1)) hxne
  have hcomb := (d1.sub (d2.const_mul ((50 / 177 : ℝ) ^ (A + 1)))).const_mul (1 / ((A : ℝ) + 1))
  refine hcomb.congr_deriv ?_
  have hpow : x ^ B * x ^ (A + 1) = x ^ (A + B + 1) := by
    rw [← zpow_add₀ hxne]; congr 1; ring
  rw [← hpow]
  ring

private lemma anti_pos_neg1 (A B : ℤ) (hB : B ≤ -2) (hAB : A + B + 1 ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
        ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
            (s ^ (A + B + 2) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + B + 2) * Real.log (s / (50 / 177 : ℝ)))
          - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
            (s ^ (B + 1) / ((B : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (B + 1) * Real.log (s / (50 / 177 : ℝ)))))
      (x ^ (-1 : ℤ) * ((1 / ((A : ℝ) + 1)) *
        ((x ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((x ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have e1 : HasDerivAt (fun s : ℝ =>
        s ^ (A + B + 2) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + B + 2) * Real.log (s / (50 / 177 : ℝ)))
      (x ^ (A + B + 1) - (50 / 177 : ℝ) ^ (A + B + 2) * x ^ (-1 : ℤ)) x := by
    have g1 := hasDerivAt_zpow_div (A + B + 1) hAB hxne
    rw [show (A + B + 1) + 1 = A + B + 2 from by ring] at g1
    have hl := (hasDerivAt_log_div_a hx).const_mul ((50 / 177 : ℝ) ^ (A + B + 2))
    have h := g1.sub hl
    have hd : x ^ (A + B + 1) - (50 / 177 : ℝ) ^ (A + B + 2) * (1 / x)
        = x ^ (A + B + 1) - (50 / 177 : ℝ) ^ (A + B + 2) * x ^ (-1 : ℤ) := by
      rw [show (1 / x : ℝ) = x ^ (-1 : ℤ) from by simp]
    rw [hd] at h
    exact h
  have e2 : HasDerivAt (fun s : ℝ =>
        s ^ (B + 1) / ((B : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (B + 1) * Real.log (s / (50 / 177 : ℝ)))
      (x ^ B - (50 / 177 : ℝ) ^ (B + 1) * x ^ (-1 : ℤ)) x := by
    have g1 := hasDerivAt_zpow_div B hBne hxne
    have hl := (hasDerivAt_log_div_a hx).const_mul ((50 / 177 : ℝ) ^ (B + 1))
    have h := g1.sub hl
    have hd : x ^ B - (50 / 177 : ℝ) ^ (B + 1) * (1 / x)
        = x ^ B - (50 / 177 : ℝ) ^ (B + 1) * x ^ (-1 : ℤ) := by
      rw [show (1 / x : ℝ) = x ^ (-1 : ℤ) from by simp]
    rw [hd] at h
    exact h
  have hcomb := ((e1.const_mul (1 / (((A + B + 1 : ℤ) : ℝ) + 1))).sub
    (e2.const_mul ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)))).const_mul (1 / ((A : ℝ) + 1))
  refine hcomb.congr_deriv ?_
  have hp1 : x ^ (A + B + 1) = x ^ (-1 : ℤ) * x ^ (A + B + 2) := by
    rw [← zpow_add₀ hxne]; congr 1; ring
  have hp2 : x ^ B = x ^ (-1 : ℤ) * x ^ (B + 1) := by
    rw [← zpow_add₀ hxne]; congr 1; ring
  rw [hp1, hp2]
  ring

private lemma anti_pos_pos (A B C : ℤ) (hB : B ≤ -2) (hC : 0 ≤ C) (hAB : A + B + 1 ≠ -1)
    (hCB : C + B + 1 ≠ -1) (hCAB : C + A + B + 2 ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
        ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
            ((s ^ ((C + A + B + 2) + 1) - (50 / 177 : ℝ) ^ ((C + A + B + 2) + 1))
                / (((C + A + B + 2 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + B + 2) *
                ((s ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))
          - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
            ((s ^ ((C + B + 1) + 1) - (50 / 177 : ℝ) ^ ((C + B + 1) + 1))
                / (((C + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (B + 1) *
                ((s ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))))
      (x ^ C * ((1 / ((A : ℝ) + 1)) *
        ((x ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((x ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have hCne : C ≠ -1 := by intro h; rw [h] at hC; norm_num at hC
  have d1 := hasDerivAt_sub_div (C + A + B + 2) hCAB ((50 / 177 : ℝ) ^ ((C + A + B + 2) + 1)) hxne
  have d2 := hasDerivAt_sub_div C hCne ((50 / 177 : ℝ) ^ (C + 1)) hxne
  have d3 := hasDerivAt_sub_div (C + B + 1) hCB ((50 / 177 : ℝ) ^ ((C + B + 1) + 1)) hxne
  have e1 := d1.sub (d2.const_mul ((50 / 177 : ℝ) ^ (A + B + 2)))
  have e2 := d3.sub (d2.const_mul ((50 / 177 : ℝ) ^ (B + 1)))
  have hcomb := ((e1.const_mul (1 / (((A + B + 1 : ℤ) : ℝ) + 1))).sub
    (e2.const_mul ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)))).const_mul (1 / ((A : ℝ) + 1))
  refine hcomb.congr_deriv ?_
  have hp1 : x ^ (C + A + B + 2) = x ^ C * x ^ (A + B + 2) := by
    rw [← zpow_add₀ hxne]; congr 1; ring
  have hp2 : x ^ (C + B + 1) = x ^ C * x ^ (B + 1) := by
    rw [← zpow_add₀ hxne]; congr 1; ring
  rw [hp1, hp2]
  ring

/-! ### Monomial integrals with positive first exponent -/

private lemma cont_zpow_interval (E : ℤ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (fun x : ℝ => x ^ E) (Set.uIcc p q) := by
  refine (continuousOn_zpow₀ E).mono ?_
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma J_pos_neg1 (A B : ℤ) (hA : 0 ≤ A) (hB : B ≤ -2) (hAB : A + B + 1 ≠ -1) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
        (x 0) ^ A * (x 1) ^ B * (x 2) ^ (-1 : ℤ))
      = (1 / ((A : ℝ) + 1)) *
          ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
              (((100 / 243 : ℝ) ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2))
                  / (((A + B + 1 : ℤ) : ℝ) + 1)
                - (50 / 177 : ℝ) ^ (A + B + 2) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)))
            - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
              ((((100 / 243 : ℝ) ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))
                - (50 / 177 : ℝ) ^ (B + 1) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)))) := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hab : (50 / 177 : ℝ) ≤ 100 / 243 := by norm_num
  have hAne : A ≠ -1 := by intro h; rw [h] at hA; norm_num at hA
  have hBne : B ≠ -1 := by intro h; rw [h] at hB; norm_num at hB
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => (x 0) ^ A * (x 1) ^ B * (x 2) ^ (-1 : ℤ))
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact ContinuousOn.zpow₀ (continuousOn_apply 0 _) A (fun x hx => Or.inr hA)
      · exact ContinuousOn.zpow₀ (continuousOn_apply 1 _) B (fun x hx => Or.inl (by
          have h := (hx.2 1).1; linarith))
    · exact ContinuousOn.zpow₀ (continuousOn_apply 2 _) (-1) (fun x hx => Or.inl (by
        have h := (hx.2 2).1; linarith))
  rw [domain3_eq (50 / 177) (100 / 243) hab _ hcont]
  have hvec : ∀ x0 x1 x2 : ℝ, (![x0, x1, x2] : Fin 3 → ℝ) 0 ^ A * (![x0, x1, x2] : Fin 3 → ℝ) 1 ^ B * (![x0, x1, x2] : Fin 3 → ℝ) 2 ^ (-1 : ℤ) = x0 ^ A * x1 ^ B * x2 ^ (-1 : ℤ) := by
    intro x0 x1 x2; simp
  simp only [hvec]
  -- inner integral
  have h1 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, ∫ x0 in (50 / 177 : ℝ)..x1,
          x0 ^ A * x1 ^ B * x2 ^ (-1 : ℤ))
        = (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ)) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    apply intervalIntegral.integral_congr
    intro x1 hx1
    rw [Set.uIcc_of_le hx2.1] at hx1
    show (∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ A * x1 ^ B * x2 ^ (-1 : ℤ))
        = x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ)
    rw [show (fun x0 : ℝ => x0 ^ A * x1 ^ B * x2 ^ (-1 : ℤ))
        = fun x0 : ℝ => (x1 ^ B * x2 ^ (-1 : ℤ)) * x0 ^ A by funext x0; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_ne ha hx1.1 hAne]
    ring
  have hstep1 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        ∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ A * x1 ^ B * x2 ^ (-1 : ℤ))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
          x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ)) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h1 x2 hx2
  rw [hstep1]
  -- middle integral
  have h2 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ))
        = x2 ^ (-1 : ℤ) * ((1 / ((A : ℝ) + 1)) *
            ((x2 ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + 1) * ((x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1)))) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    rw [show (fun x1 : ℝ => x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ))
        = fun x1 : ℝ => x2 ^ (-1 : ℤ) * (x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) by funext x1; ring]
    rw [intervalIntegral.integral_const_mul]
    have hx2pos : (0 : ℝ) < x2 := lt_of_lt_of_le ha hx2.1
    have hd : ∀ t ∈ Set.uIcc (50 / 177 : ℝ) x2,
        HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
          ((s ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
            - (50 / 177 : ℝ) ^ (A + 1) * ((s ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))
          (t ^ B * (t ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2.1] at ht
      exact anti_pos_mid A B hB hAB (lt_of_lt_of_le ha ht.1)
    have hint : IntervalIntegrable (fun t : ℝ => t ^ B * (t ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) volume (50 / 177) x2 := by
      apply ContinuousOn.intervalIntegrable
      have hB' := cont_zpow_interval B ha hx2pos
      have hA' := cont_zpow_interval (A + 1) ha hx2pos
      exact (hB'.mul (hA'.sub continuousOn_const)).div_const ((A : ℝ) + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [sub_self, mul_zero, sub_zero, zero_div]
  have hstep2 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ (-1 : ℤ))
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ (-1 : ℤ) * ((1 / ((A : ℝ) + 1)) *
            ((x2 ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + 1) * ((x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h2 x2 hx2
  rw [hstep2]
  -- outer integral via FTC
  have hd : ∀ t ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
        ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
            (s ^ (A + B + 2) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + B + 2) * Real.log (s / (50 / 177 : ℝ)))
          - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
            (s ^ (B + 1) / ((B : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (B + 1) * Real.log (s / (50 / 177 : ℝ)))))
        (t ^ (-1 : ℤ) * ((1 / ((A : ℝ) + 1)) *
        ((t ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact anti_pos_neg1 A B hB hAB (lt_of_lt_of_le ha ht.1)
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-1 : ℤ) * ((1 / ((A : ℝ) + 1)) *
        ((t ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) volume (50 / 177) (100 / 243) := by
    apply ContinuousOn.intervalIntegrable
    have hpos : (0 : ℝ) < 100 / 243 := by norm_num
    have hQ := cont_zpow_interval (-1) ha hpos
    have hT1a := cont_zpow_interval (A + B + 2) ha hpos
    have hT1b : ContinuousOn (fun x : ℝ => (50 / 177 : ℝ) ^ (A + B + 2)) (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := continuousOn_const
    have hT1 := (hT1a.sub hT1b).div_const (((A + B + 1 : ℤ) : ℝ) + 1)
    have hT2a := cont_zpow_interval (B + 1) ha hpos
    have hT2b : ContinuousOn (fun x : ℝ => (50 / 177 : ℝ) ^ (B + 1)) (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := continuousOn_const
    have hT2 := (hT2a.sub hT2b).div_const ((B : ℝ) + 1)
    have hT2c := hT2.const_mul ((50 / 177 : ℝ) ^ (A + 1))
    have hS := hT1.sub hT2c
    have hS2 := hS.const_mul (1 / ((A : ℝ) + 1))
    exact hQ.mul hS2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [div_self (by norm_num : (50 / 177 : ℝ) ≠ 0), Real.log_one, mul_zero, sub_self, sub_zero, zero_div]
  try ring

private lemma J_pos_pos (A B C : ℤ) (hA : 0 ≤ A) (hB : B ≤ -2) (hC : 0 ≤ C)
    (hAB : A + B + 1 ≠ -1) (hCB : C + B + 1 ≠ -1) (hCAB : C + A + B + 2 ≠ -1) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
        (x 0) ^ A * (x 1) ^ B * (x 2) ^ C)
      = (1 / ((A : ℝ) + 1)) *
          ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
              ((((100 / 243 : ℝ) ^ ((C + A + B + 2) + 1) - (50 / 177 : ℝ) ^ ((C + A + B + 2) + 1))
                  / (((C + A + B + 2 : ℤ) : ℝ) + 1))
                - (50 / 177 : ℝ) ^ (A + B + 2) *
                  (((100 / 243 : ℝ) ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))
            - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
              ((((100 / 243 : ℝ) ^ ((C + B + 1) + 1) - (50 / 177 : ℝ) ^ ((C + B + 1) + 1))
                  / (((C + B + 1 : ℤ) : ℝ) + 1))
                - (50 / 177 : ℝ) ^ (B + 1) *
                  (((100 / 243 : ℝ) ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))) := by
  have ha : (0 : ℝ) < 50 / 177 := by norm_num
  have hab : (50 / 177 : ℝ) ≤ 100 / 243 := by norm_num
  have hAne : A ≠ -1 := by intro h; rw [h] at hA; norm_num at hA
  have hCne : C ≠ -1 := by intro h; rw [h] at hC; norm_num at hC
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => (x 0) ^ A * (x 1) ^ B * (x 2) ^ C)
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact ContinuousOn.zpow₀ (continuousOn_apply 0 _) A (fun x hx => Or.inr hA)
      · exact ContinuousOn.zpow₀ (continuousOn_apply 1 _) B (fun x hx => Or.inl (by
          have h := (hx.2 1).1; linarith))
    · exact ContinuousOn.zpow₀ (continuousOn_apply 2 _) C (fun x hx => Or.inr hC)
  rw [domain3_eq (50 / 177) (100 / 243) hab _ hcont]
  have hvec : ∀ x0 x1 x2 : ℝ, (![x0, x1, x2] : Fin 3 → ℝ) 0 ^ A * (![x0, x1, x2] : Fin 3 → ℝ) 1 ^ B * (![x0, x1, x2] : Fin 3 → ℝ) 2 ^ C = x0 ^ A * x1 ^ B * x2 ^ C := by
    intro x0 x1 x2; simp
  simp only [hvec]
  have h1 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, ∫ x0 in (50 / 177 : ℝ)..x1,
          x0 ^ A * x1 ^ B * x2 ^ C)
        = (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    apply intervalIntegral.integral_congr
    intro x1 hx1
    rw [Set.uIcc_of_le hx2.1] at hx1
    show (∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ A * x1 ^ B * x2 ^ C)
        = x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C
    rw [show (fun x0 : ℝ => x0 ^ A * x1 ^ B * x2 ^ C)
        = fun x0 : ℝ => (x1 ^ B * x2 ^ C) * x0 ^ A by funext x0; ring]
    rw [intervalIntegral.integral_const_mul, int_zpow_ne ha hx1.1 hAne]
    ring
  have hstep1 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        ∫ x0 in (50 / 177 : ℝ)..x1, x0 ^ A * x1 ^ B * x2 ^ C)
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
          x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h1 x2 hx2
  rw [hstep1]
  have h2 : ∀ x2 ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      (∫ x1 in (50 / 177 : ℝ)..x2, x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C)
        = x2 ^ C * ((1 / ((A : ℝ) + 1)) *
            ((x2 ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + 1) * ((x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1)))) := by
    intro x2 hx2
    rw [Set.uIcc_of_le hab] at hx2
    rw [show (fun x1 : ℝ => x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C)
        = fun x1 : ℝ => x2 ^ C * (x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) by funext x1; ring]
    rw [intervalIntegral.integral_const_mul]
    have hx2pos : (0 : ℝ) < x2 := lt_of_lt_of_le ha hx2.1
    have hd : ∀ t ∈ Set.uIcc (50 / 177 : ℝ) x2,
        HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
          ((s ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
            - (50 / 177 : ℝ) ^ (A + 1) * ((s ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))
          (t ^ B * (t ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2.1] at ht
      exact anti_pos_mid A B hB hAB (lt_of_lt_of_le ha ht.1)
    have hint : IntervalIntegrable (fun t : ℝ => t ^ B * (t ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1)) volume (50 / 177) x2 := by
      apply ContinuousOn.intervalIntegrable
      have hB' := cont_zpow_interval B ha hx2pos
      have hA' := cont_zpow_interval (A + 1) ha hx2pos
      exact (hB'.mul (hA'.sub continuousOn_const)).div_const ((A : ℝ) + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [sub_self, mul_zero, sub_zero, zero_div]
  have hstep2 : (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), ∫ x1 in (50 / 177 : ℝ)..x2,
        x1 ^ B * (x1 ^ (A + 1) - (50 / 177 : ℝ) ^ (A + 1)) / ((A : ℝ) + 1) * x2 ^ C)
      = (∫ x2 in (50 / 177 : ℝ)..(100 / 243 : ℝ), x2 ^ C * ((1 / ((A : ℝ) + 1)) *
            ((x2 ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + 1) * ((x2 ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) := by
    apply intervalIntegral.integral_congr
    intro x2 hx2
    exact h2 x2 hx2
  rw [hstep2]
  have hd : ∀ t ∈ Set.uIcc (50 / 177 : ℝ) (100 / 243),
      HasDerivAt (fun s : ℝ => (1 / ((A : ℝ) + 1)) *
        ((1 / (((A + B + 1 : ℤ) : ℝ) + 1)) *
            ((s ^ ((C + A + B + 2) + 1) - (50 / 177 : ℝ) ^ ((C + A + B + 2) + 1))
                / (((C + A + B + 2 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (A + B + 2) *
                ((s ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))
          - ((50 / 177 : ℝ) ^ (A + 1) / ((B : ℝ) + 1)) *
            ((s ^ ((C + B + 1) + 1) - (50 / 177 : ℝ) ^ ((C + B + 1) + 1))
                / (((C + B + 1 : ℤ) : ℝ) + 1)
              - (50 / 177 : ℝ) ^ (B + 1) *
                ((s ^ (C + 1) - (50 / 177 : ℝ) ^ (C + 1)) / ((C : ℝ) + 1)))))
        (t ^ C * ((1 / ((A : ℝ) + 1)) *
        ((t ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact anti_pos_pos A B C hB hC hAB hCB hCAB (lt_of_lt_of_le ha ht.1)
  have hint : IntervalIntegrable (fun t : ℝ => t ^ C * ((1 / ((A : ℝ) + 1)) *
        ((t ^ (A + B + 2) - (50 / 177 : ℝ) ^ (A + B + 2)) / (((A + B + 1 : ℤ) : ℝ) + 1)
          - (50 / 177 : ℝ) ^ (A + 1) * ((t ^ (B + 1) - (50 / 177 : ℝ) ^ (B + 1)) / ((B : ℝ) + 1))))) volume (50 / 177) (100 / 243) := by
    apply ContinuousOn.intervalIntegrable
    have hpos : (0 : ℝ) < 100 / 243 := by norm_num
    have hQ := cont_zpow_interval C ha hpos
    have hT1a := cont_zpow_interval (A + B + 2) ha hpos
    have hT1b : ContinuousOn (fun x : ℝ => (50 / 177 : ℝ) ^ (A + B + 2)) (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := continuousOn_const
    have hT1 := (hT1a.sub hT1b).div_const (((A + B + 1 : ℤ) : ℝ) + 1)
    have hT2a := cont_zpow_interval (B + 1) ha hpos
    have hT2b : ContinuousOn (fun x : ℝ => (50 / 177 : ℝ) ^ (B + 1)) (Set.uIcc (50 / 177 : ℝ) (100 / 243)) := continuousOn_const
    have hT2 := (hT2a.sub hT2b).div_const ((B : ℝ) + 1)
    have hT2c := hT2.const_mul ((50 / 177 : ℝ) ^ (A + 1))
    have hS := hT1.sub hT2c
    have hS2 := hS.const_mul (1 / ((A : ℝ) + 1))
    exact hQ.mul hS2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, mul_zero, sub_zero, zero_div]

/-! ### Expansion and integration of polynomial moments over the ordered cube -/

private lemma expand_phi (φ S : ℝ) (k : ℕ) :
    (φ - S)^k = ∑ s ∈ Finset.range (k+1), (Nat.choose k s : ℝ) * φ^s * (-S)^(k-s) := by
  rw [sub_eq_add_neg, add_pow]
  apply Finset.sum_congr rfl
  intro s hs
  ring

private lemma expand_S3 (x0 x1 x2 : ℝ) (m : ℕ) :
    (x0+x1+x2)^m = ∑ p ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m-p+1),
       x2^p * x0^q * x1^(m-p-q) * ((Nat.choose m p : ℝ) * (Nat.choose (m-p) q : ℝ)) := by
  have h1 : (x0+x1+x2)^m = ∑ p ∈ Finset.range (m+1), x2^p * (x0+x1)^(m-p) * (Nat.choose m p : ℝ) := by
    rw [show x0+x1+x2 = x2 + (x0+x1) by ring, add_pow]
  rw [h1]
  apply Finset.sum_congr rfl
  intro p hp
  have h2 : (x0+x1)^(m-p) = ∑ q ∈ Finset.range (m-p+1), x0^q * x1^(m-p-q) * (Nat.choose (m-p) q : ℝ) := by
    rw [add_pow]
  rw [h2, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  ring

private lemma term_identity (φ x0 x1 x2 : ℝ) (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (k s p q : ℕ) (hspq : s + p + q ≤ k) :
    (Nat.choose k s : ℝ) * φ^s * ((-1)^(k-s) * (x2^p * x0^q * x1^(k-s-p-q) *
        ((Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)))) / x1^k / (x0*x1*x2*x1)
      = (Nat.choose k s : ℝ)*(Nat.choose (k-s) p : ℝ)*(Nat.choose (k-s-p) q : ℝ)
        * (-1)^(k-s) * φ^s * (x0)^((q:ℤ)-1) * (x1)^(-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (x2)^((p:ℤ)-1) := by
  have hx0e : x0 ^ ((q:ℤ)-1) = x0^q / x0 := by
    rw [show ((q:ℤ)-1) = (q:ℤ) - 1 from rfl, zpow_sub₀ hx0, zpow_one, zpow_natCast]
  have hx2e : x2 ^ ((p:ℤ)-1) = x2^p / x2 := by
    rw [show ((p:ℤ)-1) = (p:ℤ) - 1 from rfl, zpow_sub₀ hx2, zpow_one, zpow_natCast]
  have hx1e : x1 ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) = x1^(k-s-p-q) / x1^k / x1^2 := by
    have hcast : ((k - s - p - q : ℕ) : ℤ) = (k:ℤ) - s - p - q := by omega
    rw [← zpow_natCast x1 (k-s-p-q), ← zpow_natCast x1 k, ← zpow_natCast x1 2]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
    rw [← zpow_add₀ hx1, ← zpow_add₀ hx1]
    congr 1
    rw [hcast]
    ring
  rw [hx0e, hx1e, hx2e]
  field_simp [hx0, hx1, hx2]

private lemma integrand_expand (φ : ℝ) (k : ℕ) (x : Fin 3 → ℝ)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx2 : x 2 ≠ 0) :
    ((φ - ∑ j, x j) / x 1)^k / ((∏ j, x j) * x 1)
     = ∑ s ∈ Finset.range (k+1), ∑ p ∈ Finset.range (k-s+1), ∑ q ∈ Finset.range (k-s-p+1),
       (Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
       * (-1)^(k-s) * φ^s
       * (x 0) ^ ((q:ℤ)-1) * (x 1) ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (x 2) ^ ((p:ℤ)-1) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, div_pow]
  rw [expand_phi φ (x 0 + x 1 + x 2) k]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [neg_pow, expand_S3 (x 0) (x 1) (x 2) (k - s)]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_range] at hs hp hq
  exact term_identity φ (x 0) (x 1) (x 2) hx0 hx1 hx2 k s p q (by omega)

private lemma integrable_monomial (A B C : ℤ) :
    IntegrableOn (fun x : Fin 3 → ℝ => (x 0)^A * (x 1)^B * (x 2)^C)
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume := by
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · exact ContinuousOn.zpow₀ (continuousOn_apply 0 _) A (fun x hx => Or.inl (by
        have h := (hx.2 0).1; linarith))
    · exact ContinuousOn.zpow₀ (continuousOn_apply 1 _) B (fun x hx => Or.inl (by
        have h := (hx.2 1).1; linarith))
  · exact ContinuousOn.zpow₀ (continuousOn_apply 2 _) C (fun x hx => Or.inl (by
      have h := (hx.2 2).1; linarith))

private lemma integral_moment (φ : ℝ) (k : ℕ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
        ((φ - ∑ j, x j) / x 1)^k / ((∏ j, x j) * x 1))
      = ∑ s ∈ Finset.range (k+1), ∑ p ∈ Finset.range (k-s+1), ∑ q ∈ Finset.range (k-s-p+1),
          (Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
          * (-1)^(k-s) * φ^s
          * (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
              (x 0) ^ ((q:ℤ)-1) * (x 1) ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (x 2) ^ ((p:ℤ)-1)) := by
  have hmeas : MeasurableSet (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) :=
    (Wu04I1.domain_isCompact _ _).measurableSet
  have hcongr : ∀ x ∈ domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
      ((φ - ∑ j, x j) / x 1)^k / ((∏ j, x j) * x 1)
        = ∑ s ∈ Finset.range (k+1), ∑ p ∈ Finset.range (k-s+1), ∑ q ∈ Finset.range (k-s-p+1),
          (Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
          * (-1)^(k-s) * φ^s
          * (x 0) ^ ((q:ℤ)-1) * (x 1) ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (x 2) ^ ((p:ℤ)-1) := by
    intro x hx
    exact integrand_expand φ k x
      (by have h := (hx.2 0).1; linarith)
      (by have h := (hx.2 1).1; linarith)
      (by have h := (hx.2 2).1; linarith)
  rw [setIntegral_congr_fun hmeas hcongr]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [show (fun a : Fin 3 → ℝ =>
              (Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
              * (-1)^(k-s) * φ^s
              * (a 0) ^ ((q:ℤ)-1) * (a 1) ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (a 2) ^ ((p:ℤ)-1))
            = fun a => ((Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
              * (-1)^(k-s) * φ^s)
              * ((a 0) ^ ((q:ℤ)-1) * (a 1) ^ (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) * (a 2) ^ ((p:ℤ)-1)) by
          funext a; ring]
        rw [integral_const_mul]
      · intro q hq
        simpa only [mul_assoc] using
          (integrable_monomial ((q:ℤ)-1) (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) ((p:ℤ)-1)).const_mul
            ((Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
              * (-1)^(k-s) * φ^s)
    · intro p hp
      exact integrable_finsetSum _
        (fun q hq => by
          simpa only [mul_assoc] using
            (integrable_monomial ((q:ℤ)-1) (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) ((p:ℤ)-1)).const_mul
              ((Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
                * (-1)^(k-s) * φ^s))
  · intro s hs
    exact integrable_finsetSum _
      (fun p hp => integrable_finsetSum _
        (fun q hq => by
          simpa only [mul_assoc] using
            (integrable_monomial ((q:ℤ)-1) (-(s:ℤ)-(p:ℤ)-(q:ℤ)-2) ((p:ℤ)-1)).const_mul
              ((Nat.choose k s : ℝ) * (Nat.choose (k-s) p : ℝ) * (Nat.choose (k-s-p) q : ℝ)
                * (-1)^(k-s) * φ^s)))

/-! ### Pointwise majorants from polynomial certificates -/

private lemma log_half_bound {u a b c C0 T2 xmax : ℝ}
    (ha : a = c + 1) (hb : b = c - 1)
    (hc : 0 < c) (hub : 0 < u + b)
    (hxmax0 : 0 < xmax) (hxmax1 : xmax < 1)
    (hxabs : |(u - a) / (u + b)| ≤ xmax)
    (hClog : Real.log c ≤ C0)
    (hT2 : T2 = 2 * xmax^5 / (1 - xmax^2)) :
    Real.log (u - 1) ≤ C0 + 2 * ((u - a) / (u + b) +
      ((u - a) / (u + b))^3 / 3 +
      ((u - a) / (u + b))^5 / 5) +
      T2 * ((u - a) / (u + b))^2 := by
  rw [ha, hb] at hxabs ⊢
  rw [hb] at hub
  set x := (u - (c + 1)) / (u + (c - 1)) with hxdef
  have hub_ : (0:ℝ) < u + (c - 1) := hub
  have hcne : c ≠ 0 := hc.ne'
  have hubl : u + (c - 1) ≠ 0 := hub_.ne'
  have h1x : 0 < 1 - x := by
    have := (abs_le.mp hxabs).2
    linarith
  have h1px : 0 < 1 + x := by
    have := (abs_le.mp hxabs).1
    linarith
  have hx1 : |x| < 1 := by
    rw [abs_lt]; constructor <;> linarith [abs_le.mp hxabs]
  have hratio : (1 + x) / (1 - x) = (u - 1) / c := by
    rw [hxdef]
    field_simp [hubl, hcne]
    ring
  have hlogeq : Real.log (u - 1) = Real.log c + Real.log ((1 + x) / (1 - x)) := by
    have hu1 : u - 1 = c * ((1 + x) / (1 - x)) := by
      rw [hratio]; field_simp [hcne]
    rw [hu1, Real.log_mul hcne (by positivity)]
  have hsum := Real.sum_range_sub_log_div_le (x := x) hx1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  norm_num at hsum
  have hup := (abs_le.mp hsum).2
  have hx2le : x^2 ≤ xmax^2 := by nlinarith [abs_le.mp hxabs, sq_abs x]
  have h1x2 : 0 < 1 - x^2 := by nlinarith [abs_le.mp hxabs, sq_abs x]
  have h1xm : 0 < 1 - xmax^2 := by nlinarith
  have hx5 : |x|^5 ≤ xmax^5 := pow_le_pow_left₀ (abs_nonneg x) hxabs 5
  have hx7 : |x|^7 = |x|^5 * x^2 := by
    rw [show (7:ℕ) = 5 + 2 by norm_num, pow_add, sq_abs]
  have htail : 2 * |x|^7 / (1 - x^2) ≤ T2 * x^2 := by
    rw [hT2]
    have hnum : 2 * |x|^7 ≤ 2 * (xmax^5 * x^2) := by
      rw [hx7]; nlinarith [sq_nonneg x]
    have hstep : 2 * |x|^7 / (1 - x^2) ≤ 2 * (xmax^5 * x^2) / (1 - xmax^2) :=
      div_le_div₀ (by positivity) hnum h1xm (by linarith)
    refine hstep.trans_eq ?_
    field_simp [h1xm.ne']
  have hup2 := mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ) ≤ 2)
  have he : 2 * (1 / 2 * Real.log ((1 + x) / (1 - x)) - (x + x^3 / 3 + x^5 / 5)) =
      Real.log ((1 + x) / (1 - x)) - 2 * (x + x^3 / 3 + x^5 / 5) := by ring
  have hb : 2 * (|x|^7 / (1 - x^2)) = 2 * |x|^7 / (1 - x^2) := by ring
  have hlogineq : Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x^3 / 3 + x^5 / 5) + 2 * |x|^7 / (1 - x^2) := by
    linarith [hup2, he, hb]
  have hlog2 : Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x^3 / 3 + x^5 / 5) + T2 * x^2 := by
    linarith [htail]
  rw [hlogeq]
  linarith [hClog, hlog2]

private lemma log_five_four_le :
    Real.log (5 / 4 : ℝ) ≤ ((21567641742349 / 96653663595720 : ℝ)) := by
  have hx0 : (0:ℝ) ≤ 1/9 := by norm_num
  have hx1 : (1/9:ℝ) < 1 := by norm_num
  have h := Real.log_div_le_sum_range_add hx0 hx1 6
  have heq : ((1 + (1/9:ℝ)) / (1 - 1/9)) = (5 / 4 : ℝ) := by norm_num
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have hsum : 2 * ((∑ i ∈ Finset.range 6, (1/9:ℝ) ^ (2*i+1) / (2*i+1)) +
      (1/9:ℝ) ^ (2*6+1) / (1 - (1/9:ℝ) ^ 2)) =
      ((21567641742349 / 96653663595720 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  rw [← hsum, ← heq]
  convert h2 using 1
  ring

private lemma log_seven_four_le :
    Real.log (7 / 4 : ℝ) ≤ ((40239713723683889512431561 / 71905965822009950365254520 : ℝ)) := by
  have hx0 : (0:ℝ) ≤ 3/11 := by norm_num
  have hx1 : (3/11:ℝ) < 1 := by norm_num
  have h := Real.log_div_le_sum_range_add hx0 hx1 10
  have heq : ((1 + (3/11:ℝ)) / (1 - 3/11)) = (7 / 4 : ℝ) := by norm_num
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have hsum21 : 2 * ((∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
      (3/11:ℝ) ^ (2*10+1) / (1 - (3/11:ℝ) ^ 2)) ≤
      2 * ((∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
      (3/11:ℝ) ^ 19 / (1 - (3/11:ℝ) ^ 2)) := by
    have hpow : (3/11:ℝ) ^ 21 ≤ (3/11:ℝ) ^ 19 := by
      rw [show (21:ℕ) = 19 + 2 by norm_num, pow_add]
      have h19 : 0 ≤ (3/11:ℝ) ^ 19 := by positivity
      have hsq : (3/11:ℝ)^2 ≤ 1 := by norm_num
      nlinarith
    have hden : 0 < 1 - (3/11:ℝ)^2 := by norm_num
    have h1 : (3/11:ℝ) ^ 21 / (1 - (3/11:ℝ) ^ 2) ≤ (3/11:ℝ) ^ 19 / (1 - (3/11:ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hpow hden.le
    have h2' : (∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
        (3/11:ℝ) ^ 21 / (1 - (3/11:ℝ) ^ 2) ≤
        (∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
        (3/11:ℝ) ^ 19 / (1 - (3/11:ℝ) ^ 2) := by linarith
    have := mul_le_mul_of_nonneg_left h2' (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hsum : 2 * ((∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
      (3/11:ℝ) ^ 19 / (1 - (3/11:ℝ) ^ 2)) =
      ((40239713723683889512431561 / 71905965822009950365254520 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have h3 : Real.log (7 / 4 : ℝ) ≤
      2 * ((∑ i ∈ Finset.range 10, (3/11:ℝ) ^ (2*i+1) / (2*i+1)) +
      (3/11:ℝ) ^ 19 / (1 - (3/11:ℝ) ^ 2)) := by
    rw [← heq]
    linarith [h2, hsum21]
  linarith [h3, hsum]

private lemma omega_le_of_log_bound {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (P : ℝ → ℝ) {u a b c C0 T2 : ℝ}
    (ha : a = c + 1) (hb : b = c - 1)
    (hu2 : 2 ≤ u) (hu3 : u ≤ 3)
    (hub : 0 < u + b)
    (hq : 0 ≤ (u * P u - 1) * (u + b) ^ 5 - C0 * (u + b) ^ 5
      - 2 * (u - a) ^ 1 * (u + b) ^ 4
      - (2 / 3) * (u - a) ^ 3 * (u + b) ^ 2
      - (2 / 5) * (u - a) ^ 5
      - T2 * (u - a) ^ 2 * (u + b) ^ 3)
    (hlog : Real.log (u - 1) ≤ C0 + 2 * ((u - a) / (u + b) +
      ((u - a) / (u + b)) ^ 3 / 3 +
      ((u - a) / (u + b)) ^ 5 / 5) +
      T2 * ((u - a) / (u + b)) ^ 2) :
    ω u ≤ P u := by
  rw [hb] at hub
  rw [ha, hb] at hq hlog
  have hbpos : 0 < u + (c - 1) := hub
  have hB : 0 < (u + (c - 1))^5 := by positivity
  set x := (u - (c + 1)) / (u + (c - 1)) with hxdef
  have hxsum : 2 * (x + x^3/3 + x^5/5) * (u + (c-1))^5 =
      2 * (u - (c + 1)) * (u + (c - 1)) ^ 4 +
        (2 / 3) * (u - (c + 1)) ^ 3 * (u + (c - 1)) ^ 2 + (2 / 5) * (u - (c + 1)) ^ 5 := by
    rw [hxdef]
    field_simp [hbpos.ne']
    try ring
  have hxtail : T2 * x^2 * (u + (c-1))^5 = T2 * (u - (c + 1))^2 * (u + (c - 1))^3 := by
    rw [hxdef]; field_simp [hbpos.ne']; try ring
  have hlogmul : (u + (c-1))^5 * Real.log (u - 1) ≤
      (u + (c-1))^5 * (C0 + 2 * (x + x^3/3 + x^5/5) + T2 * x^2) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hB)
  have hR : (u + (c-1))^5 * (C0 + 2 * (x + x^3/3 + x^5/5) + T2 * x^2) =
      C0 * (u + (c-1))^5 + (2 * (u - (c+1)) * (u + (c-1))^4 +
        (2/3)*(u - (c+1))^3*(u + (c-1))^2 + (2/5)*(u - (c+1))^5) +
        T2 * (u - (c+1))^2 * (u + (c-1))^3 := by
    calc (u + (c-1))^5 * (C0 + 2 * (x + x^3/3 + x^5/5) + T2 * x^2)
        = C0 * (u + (c-1))^5 + 2 * (x + x^3/3 + x^5/5) * (u + (c-1))^5 + T2 * x^2 * (u + (c-1))^5 := by ring
      _ = C0 * (u + (c-1))^5 + (2 * (u - (c+1)) * (u + (c-1))^4 + (2/3)*(u - (c+1))^3*(u + (c-1))^2 + (2/5)*(u - (c+1))^5) + T2 * (u - (c+1))^2 * (u + (c-1))^3 := by
          rw [hxsum, hxtail]
  have hq2 : C0 * (u + (c-1))^5 + (2 * (u - (c+1)) * (u + (c-1))^4 +
        (2/3)*(u - (c+1))^3*(u + (c-1))^2 + (2/5)*(u - (c+1))^5) +
        T2 * (u - (c+1))^2 * (u + (c-1))^3 ≤ (u * P u - 1) * (u + (c-1))^5 := by
    linarith [hq]
  have hlogB : Real.log (u - 1) * (u + (c-1))^5 ≤ (u * P u - 1) * (u + (c-1))^5 := by
    have h := hlogmul
    rw [hR] at h
    have hcomm : (u + (c-1))^5 * Real.log (u - 1) = Real.log (u - 1) * (u + (c-1))^5 := by ring
    linarith [h, hq2, hcomm]
  have hBform : (u + (c-1))^5 * Real.log (u - 1) ≤ (u + (c-1))^5 * (u * P u - 1) := by
    calc (u + (c-1))^5 * Real.log (u - 1) = Real.log (u - 1) * (u + (c-1))^5 := by ring
      _ ≤ (u * P u - 1) * (u + (c-1))^5 := hlogB
      _ = (u + (c-1))^5 * (u * P u - 1) := by ring
  have hA : Real.log (u - 1) ≤ u * P u - 1 := (mul_le_mul_iff_right₀ hB).mp hBform
  have hωeq := Wu04Buchstab.formula_two_three hω ⟨hu2, hu3⟩
  rw [hωeq, div_le_iff₀ (by linarith : 0 < u)]
  have hcomm : P u * u = u * P u := by ring
  linarith [hA, hcomm]

private lemma omega_le_of_inv {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (P : ℝ → ℝ) {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hq : 0 ≤ u * P u - 1) :
    ω u ≤ P u := by
  have hu0 : 0 < u := by linarith
  rw [hω.2.1 u hu1 hu2, div_le_iff₀ hu0]
  nlinarith [hq]

private lemma omega_le_of_chain {ω : ℝ → ℝ} (hω : IsBuchstab ω) {a b L Pk C u : ℝ}
    (P : ℝ → ℝ) (h3a : 3 ≤ a) (hab : a ≤ b) (hb : b ≤ 7 / 2)
    (hL : Real.log (b - 2) ≤ L) (hP : a * ω a ≤ Pk) (hC : C = (1 + L) / (a - 1))
    (hpoly : 0 ≤ u * P u - (Pk + (u - a) * C)) (hu : u ∈ Set.Icc a b) :
    ω u ≤ P u := by
  have h := CapChain562.cap_step_log hω h3a hab hb hL hP u hu
  rw [hC] at hpoly
  have hu0 : 0 < u := by linarith [hu.1]
  have h2 : u * ω u ≤ u * P u := by linarith [h, hpoly]
  exact (mul_le_mul_iff_right₀ hu0).mp (by simpa [mul_comm] using h2)

/-! ### Integrability of polynomial kernel terms -/

private lemma integrable_kernel_pow (φ : ℝ) (k : ℕ) :
    IntegrableOn (fun x : Fin 3 → ℝ => ((φ - ∑ j, x j) / x 1)^k / ((∏ j, x j) * x 1))
      (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume := by
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  have hx1 : ∀ x ∈ domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
      x 1 ≠ 0 := by
    intro x hx
    have h : (0:ℝ) < x 1 := by
      have h0 := (hx.2 1).1
      linarith
    exact h.ne'
  have hden : ∀ x ∈ domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
      (∏ j, x j) * x 1 ≠ 0 := by
    intro x hx
    have hp : ∀ j : Fin 3, (0:ℝ) < x j := by
      intro j
      have h0 := (hx.2 j).1
      linarith
    exact (mul_pos (prod_pos fun j _ => hp j) (hp 1)).ne'
  apply ContinuousOn.div
  · exact ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop) hx1) k
  · fun_prop
  · exact hden

/-! ### Logarithm bounds for log(118/81) -/

private lemma log_bounds :
    ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695 : ℝ)) ≤
      Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) ∧
    Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) ≤
      ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180 : ℝ)) := by
  have hx0 : (0:ℝ) ≤ 37/199 := by norm_num
  have hx1 : (37/199:ℝ) < 1 := by norm_num
  have heq : ((1 + (37/199:ℝ)) / (1 - 37/199)) = ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by norm_num
  have hL : Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) =
      2 * (1/2 * Real.log ((1 + (37/199:ℝ)) / (1 - 37/199))) := by
    rw [← heq]; ring
  constructor
  · rw [hL]
    have h := Real.sum_range_le_log_div hx0 hx1 12
    have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
    have hsum : 2 * (∑ i ∈ Finset.range 12, (37/199:ℝ) ^ (2*i+1) / (2*i+1)) =
        ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695 : ℝ)) := by
      norm_num [Finset.sum_range_succ]
    rw [← hsum]
    convert h2 using 1
    try ring
  · rw [hL]
    have h := Real.log_div_le_sum_range_add hx0 hx1 12
    have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
    have hsum : 2 * ((∑ i ∈ Finset.range 12, (37/199:ℝ) ^ (2*i+1) / (2*i+1)) +
        (37/199:ℝ) ^ (2*12+1) / (1 - (37/199:ℝ) ^ 2)) =
        ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180 : ℝ)) := by
      norm_num [Finset.sum_range_succ]
    rw [← hsum]
    convert h2 using 1
    try ring

/-! ### Corner bound for an upper argument -/

private lemma argument_le {d : ℕ} (k : Fin d) {lo hi : Fin d → ℚ} {φ P b : ℝ}
    (hb : 0 ≤ b) (hlo : ∀ j, 0 < lo j) (hφ : φ ≤ P)
    (hcorner : P ≤ b * (lo k : ℝ) + ∑ j, (lo j : ℝ))
    {x : Fin d → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    (φ - ∑ j, x j) / x k ≤ b := by
  have hxk : (0 : ℝ) < x k := by
    have h : (0 : ℝ) < (lo k : ℝ) := by exact_mod_cast hlo k
    exact h.trans_le (hx.2 k).1
  exact Task562.argument_le_of_box (k := k) (b := b) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hb ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hxk hφ hcorner

/-! ### Exact monomial integrals over the ordered cube (120 terms) -/



private lemma I_0_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-111 / 50) : ℝ) + ((597 / 100) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(0 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-30303 / 47200) : ℝ) + ((177 / 100) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-3525101 / 8354400) : ℝ) + ((59 / 50) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-821843889 / 2628851200) : ℝ) + ((177 / 200) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((3 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-479838448899 / 1938777760000) : ℝ) + ((177 / 250) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((4 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-28055808704033 / 137265465408000) : ℝ) + ((59 / 100) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((5 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_6 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((6 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (6 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-4598621081830641 / 26455630699635200) : ℝ) + ((177 / 350) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((6 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (6 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_0_7 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((7 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (0 : ℤ) - (7 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-2155753943450171523 / 14270923074546073600) : ℝ) + ((177 / 400) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((7 : ℤ) - 1) (-(0 : ℤ) - (0 : ℤ) - (7 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((-185 / 432) : ℝ) + ((243 / 200) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((50653 / 1911600) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((1468937 / 60151680) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((2005504229 / 88723728000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((1319582526607 / 62816399424000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((84731183157029 / 4323862160352000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((5 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (5 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_1_6 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((6 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (1 : ℤ) - (6 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((14974951391582677 / 816345175874457600) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((6 : ℤ) - 1) (-(0 : ℤ) - (1 : ℤ) - (6 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((-536611 / 1968300) : ℝ) + ((81 / 100) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((18285733 / 619358400) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((2490050827 / 91355364000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(0 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((653786527439 / 25871839084800) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(0 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((418863463842781 / 17808449236704000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(0 : ℤ) - (2 : ℤ) - (4 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_2_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (2 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((26383767189917567 / 1200798291389184000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((5 : ℤ) - 1) (-(0 : ℤ) - (2 : ℤ) - (5 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_3_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((-163782017 / 850305600) : ℝ) + ((243 / 400) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_3_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((1037930623 / 31355019000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_3_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((271870708001 / 8879741380800) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(0 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_3_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (3 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((69518384201863 / 2444888793513600) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(0 : ℤ) - (3 : ℤ) - (3 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_3_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (3 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((43699329104054621 / 1648553586483456000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(0 : ℤ) - (3 : ℤ) - (4 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_4_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((-10213711879 / 71744535000) : ℝ) + ((243 / 500) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_4_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((379547031893 / 10159026156000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_4_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (4 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((48420625694729 / 1398559267476000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(0 : ℤ) - (4 : ℤ) - (2 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_4_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (4 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((12150448774295689 / 377211413856384000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(0 : ℤ) - (4 : ℤ) - (3 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_5_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((-2227272205589 / 20920706406000) : ℝ) + ((81 / 200) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_5_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (5 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((122279782908943 / 2880083915226000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (5 : ℤ) - (1 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_5_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (5 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((15312094834574539 / 388399887996192000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(0 : ℤ) - (5 : ℤ) - (2 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_6_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (6 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((6 : ℤ) - 1))
      = ((-108187076019091 / 1383904728756900) : ℝ) + ((243 / 700) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (6 : ℤ) - (0 : ℤ) - 2) ((6 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_6_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (6 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((6 : ℤ) - 1))
      = ((18137952278796187 / 373258875413289600) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(0 : ℤ) - (6 : ℤ) - (1 : ℤ) - 2) ((6 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_0_7_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(0 : ℤ) - (7 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((7 : ℤ) - 1))
      = ((-18436672695493313 / 341626767327417600) : ℝ) + ((243 / 800) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(0 : ℤ) - (7 : ℤ) - (0 : ℤ) - 2) ((7 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-66267 / 40000) : ℝ) + ((36873 / 8000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(1 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1686571 / 2360000) : ℝ) + ((10443 / 5000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-2333327337 / 4455680000) : ℝ) + ((31329 / 20000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-168658457049 / 410758000000) : ℝ) + ((31329 / 25000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((3 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-10430573965649 / 31020444160000) : ℝ) + ((10443 / 10000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((4 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-15910312922141697 / 56050065041600000) : ℝ) + ((31329 / 35000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((5 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_0_6 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((6 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (0 : ℤ) - (6 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-846880511464791171 / 3455429315870720000) : ℝ) + ((31329 / 40000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((6 : ℤ) - 1) (-(1 : ℤ) - (0 : ℤ) - (6 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((-921263 / 3240000) : ℝ) + ((19683 / 20000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((10079947 / 127440000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(1 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((10996614341 / 150379200000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(1 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((903460027127 / 13308559200000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(1 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((185450112556991 / 2931431973120000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(1 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_1_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (1 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((102327660300790781 / 1729544864140800000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((5 : ℤ) - 1) (-(1 : ℤ) - (1 : ℤ) - (5 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((-42403517 / 233280000) : ℝ) + ((59049 / 80000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_2_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((1521970691 / 17204400000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(1 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_2_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((399175981147 / 4872286080000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(1 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_2_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((1995977564719 / 26201225925000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(1 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_2_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (2 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((6431124232259317 / 90455615170560000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(1 : ℤ) - (2 : ℤ) - (4 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_3_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((-20261829407 / 177147000000) : ℝ) + ((59049 / 100000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_3_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((624498658921 / 6271003800000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(1 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_3_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((638115675177689 / 6906465518400000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(1 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_3_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (3 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((10018834428367711 / 116423275881600000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(1 : ℤ) - (3 : ℤ) - (3 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_4_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((-108863110991 / 1721868840000) : ℝ) + ((19683 / 40000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_4_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((26754165999313 / 237043943640000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(1 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_4_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (4 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((13415107198407229 / 127868275883520000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(1 : ℤ) - (4 : ℤ) - (2 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_5_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((-75304093276103 / 3796720792200000) : ℝ) + ((59049 / 140000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_5_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (5 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((16489535436333559 / 128003729565600000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(1 : ℤ) - (5 : ℤ) - (1 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_1_6_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(1 : ℤ) - (6 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((6 : ℤ) - 1))
      = ((2463113004100687 / 120503268898560000) : ℝ) + ((59049 / 160000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(1 : ℤ) - (6 : ℤ) - (0 : ℤ) - 2) ((6 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1111591 / 500000) : ℝ) + ((6523419 / 1000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(2 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-2223612939 / 1888000000) : ℝ) + ((1848411 / 500000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(2 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-637283065791 / 696200000000) : ℝ) + ((1848411 / 625000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(2 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-977678743821 / 1314425600000) : ℝ) + ((616137 / 250000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((3 : ℤ) - 1) (-(2 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-4739454825457407 / 7600008819200000) : ℝ) + ((1848411 / 875000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((4 : ℤ) - 1) (-(2 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_0_5 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((5 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-3917797351044945051 / 7320824821760000000) : ℝ) + ((1848411 / 1000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((5 : ℤ) - 1) (-(2 : ℤ) - (0 : ℤ) - (5 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((-9238049 / 48000000) : ℝ) + ((4782969 / 4000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(2 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((1683148537 / 7080000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(2 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_1_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((552577072057 / 2506320000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(2 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_1_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((14164916486603 / 69007344000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(2 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_1_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((24989257469660191 / 130285865472000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((4 : ℤ) - 1) (-(2 : ℤ) - (1 : ℤ) - (4 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((-108494101 / 1518750000) : ℝ) + ((4782969 / 5000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(2 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_2_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((918324656507 / 3440880000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(2 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_2_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((11744212655783 / 47369448000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(2 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_2_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((7384344989265379 / 31940542080000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(2 : ℤ) - (2 : ℤ) - (3 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_3_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((54144486019 / 2125764000000) : ℝ) + ((1594323 / 2000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(2 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_3_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((35307009639823 / 117058737600000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(2 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_3_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((55387432548045383 / 197327586240000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(2 : ℤ) - (3 : ℤ) - (2 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_4_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((87880095529 / 781218270000) : ℝ) + ((4782969 / 7000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(2 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_4_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((14464628327382553 / 42141145536000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(2 : ℤ) - (4 : ℤ) - (1 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_2_5_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(2 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((5 : ℤ) - 1))
      = ((8173771595422399 / 41324852160000000) : ℝ) + ((4782969 / 8000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(2 : ℤ) - (5 : ℤ) - (0 : ℤ) - 2) ((5 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-2443463091 / 640000000) : ℝ) + ((19190884257 / 1600000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(3 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-5455306323909 / 2360000000000) : ℝ) + ((981506241 / 125000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(3 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1298397096873 / 696200000000) : ℝ) + ((327168747 / 50000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(3 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_0_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-25017061566428901 / 16101713600000000) : ℝ) + ((981506241 / 175000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((3 : ℤ) - 1) (-(3 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_0_4 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((4 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1316016495511422237 / 992654213120000000) : ℝ) + ((981506241 / 200000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((4 : ℤ) - 1) (-(3 : ℤ) - (0 : ℤ) - (4 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((4819804297 / 40000000000) : ℝ) + ((3486784401 / 2000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(3 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((15916236313 / 22125000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(3 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_1_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((130447186496887 / 194936000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(3 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_1_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((28743250216560793 / 46004896000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((3 : ℤ) - 1) (-(3 : ℤ) - (1 : ℤ) - (3 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((762075499477 / 2332800000000) : ℝ) + ((1162261467 / 800000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(3 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_2_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((325384676209589 / 401436000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(3 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_2_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((1635423994759259 / 2165460480000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(3 : ℤ) - (2 : ℤ) - (2 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_3_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((802997033317441 / 1543147200000000) : ℝ) + ((3486784401 / 2800000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(3 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_3_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((59800223653787327 / 65032632000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(3 : ℤ) - (3 : ℤ) - (1 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_3_4_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(3 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((4 : ℤ) - 1))
      = ((1952888493394343 / 2720977920000000) : ℝ) + ((3486784401 / 3200000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(3 : ℤ) - (4 : ℤ) - (0 : ℤ) - 2) ((4 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-4711962739581 / 625000000000) : ℝ) + ((6406539958467 / 250000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(4 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-592487296915707 / 118000000000000) : ℝ) + ((57908868219 / 3125000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(4 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1418660209679000031 / 341138000000000000) : ℝ) + ((173726604657 / 10937500000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(4 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_0_3 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((3 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-92796119059048962921 / 26288512000000000000) : ℝ) + ((173726604657 / 12500000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((3 : ℤ) - 1) (-(4 : ℤ) - (0 : ℤ) - (3 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((3884562538603 / 3000000000000) : ℝ) + ((282429536481 / 100000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(4 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((180992580378053 / 82600000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(4 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_1_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((159404533807896161 / 77974400000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((2 : ℤ) - 1) (-(4 : ℤ) - (1 : ℤ) - (2 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((144729779447639 / 82687500000000) : ℝ) + ((847288609443 / 350000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(4 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_2_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((44205877303981439 / 17841600000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(4 : ℤ) - (2 : ℤ) - (1 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_4_3_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(4 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((3 : ℤ) - 1))
      = ((233865295212684967 / 104976000000000000) : ℝ) + ((847288609443 / 400000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(4 : ℤ) - (3 : ℤ) - (0 : ℤ) - 2) ((3 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-65262364646661 / 4000000000000) : ℝ) + ((48308135769981 / 800000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(5 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-26986551455392587 / 2312800000000000) : ℝ) + ((10249869674763 / 218750000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(5 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_0_2 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((2 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-17567000066529362457 / 1782272000000000000) : ℝ) + ((10249869674763 / 250000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((2 : ℤ) - 1) (-(5 : ℤ) - (0 : ℤ) - (2 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((1050573910608189 / 196000000000000) : ℝ) + ((68630377364883 / 14000000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(5 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_1_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((44385621521673087 / 6608000000000000) : ℝ) + (0 : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [J_pos_pos ((1 : ℤ) - 1) (-(5 : ℤ) - (1 : ℤ) - (1 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_5_2_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(5 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((2 : ℤ) - 1))
      = ((7542230310496783 / 1152000000000000) : ℝ) + ((68630377364883 / 16000000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(5 : ℤ) - (2 : ℤ) - (0 : ℤ) - 2) ((2 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_6_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(6 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-646631596955291877 / 17150000000000000) : ℝ) + ((746694687153291291 / 4900000000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(6 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_6_0_1 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((1 : ℤ) - 1) * (x 1) ^ (-(6 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-1053830735346380153499 / 37004800000000000000) : ℝ) + ((5442680797299153 / 43750000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_pos_neg1 ((1 : ℤ) - 1) (-(6 : ℤ) - (0 : ℤ) - (1 : ℤ) - 2) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_6_1_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(6 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((1 : ℤ) - 1))
      = ((5893739336342605077 / 313600000000000000) : ℝ) + ((50031545098999707 / 5600000000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_pos (-(6 : ℤ) - (1 : ℤ) - (0 : ℤ) - 2) ((1 : ℤ) - 1) (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  norm_num
  try ring

private lemma I_7_0_0 :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (x 0) ^ ((0 : ℤ) - 1) * (x 1) ^ (-(7 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) * (x 2) ^ ((0 : ℤ) - 1))
      = ((-46892217365632458387 / 512000000000000000) : ℝ) + ((258776417746276149537 / 640000000000000000) : ℝ) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  simp only [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num, show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
  rw [J_negA_neg1 (-(7 : ℤ) - (0 : ℤ) - (0 : ℤ) - 2) (by norm_num)]
  push_cast
  norm_num
  try ring

/-! ### Exact moments of the Buchstab kernel -/



private lemma moment_0 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^0 / ((∏ j, x j) * x 1))
      = (((-111 / 50) : ℝ)) + (((597 / 100) : ℝ)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_1 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^1 / ((∏ j, x j) * x 1))
      = (((4193099 / 1274400) : ℝ) + (((-66267 / 40000) : ℝ) * φ)) + (((-1791 / 200) : ℝ) + (((36873 / 8000) : ℝ) * φ)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_1_0, I_1_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_2 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^2 / ((∏ j, x j) * x 1))
      = (((-10967211995 / 2192528736) : ℝ) + (((507656761 / 95580000) : ℝ) * φ) + (((-1111591 / 500000) : ℝ) * φ ^ 2)) + (((1393 / 100) : ℝ) + (((-12291 / 800) : ℝ) * φ) + (((6523419 / 1000000) : ℝ) * φ ^ 2)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_1_0, I_0_1_1, I_0_2_0, I_1_0_0, I_1_0_1, I_1_1_0, I_2_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_3 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^3 / ((∏ j, x j) * x 1))
      = (((10755971023332869 / 1397079310579200) : ℝ) + (((-13648597825877 / 1082730240000) : ℝ) * φ) + (((20353031447 / 1888000000) : ℝ) * φ ^ 2) + (((-2443463091 / 640000000) : ℝ) * φ ^ 3)) + (((-1791 / 80) : ℝ) + (((626841 / 16000) : ℝ) * φ) + (((-136991799 / 4000000) : ℝ) * φ ^ 2) + (((19190884257 / 1600000000) : ℝ) * φ ^ 3)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_0_3, I_0_1_0, I_0_1_1, I_0_1_2, I_0_2_0, I_0_2_1, I_0_3_0, I_1_0_0, I_1_0_1, I_1_0_2, I_1_1_0, I_1_1_1, I_1_2_0, I_2_0_0, I_2_0_1, I_2_1_0, I_3_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_4 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^4 / ((∏ j, x j) * x 1))
      = (((-326253980847722673491 / 27819341771908320000) : ℝ) + (((7376133569668060259 / 291058189704000000) : ℝ) * φ) + (((-74098906834123 / 2255688000000) : ℝ) * φ ^ 2) + (((28362416036897 / 1180000000000) : ℝ) * φ ^ 3) + (((-4711962739581 / 625000000000) : ℝ) * φ ^ 4)) + (((18507 / 500) : ℝ) + (((-1806777 / 20000) : ℝ) * φ) + (((606677967 / 5000000) : ℝ) * φ ^ 2) + (((-172717958313 / 2000000000) : ℝ) * φ ^ 3) + (((6406539958467 / 250000000000) : ℝ) * φ ^ 4)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_0_3, I_0_0_4, I_0_1_0, I_0_1_1, I_0_1_2, I_0_1_3, I_0_2_0, I_0_2_1, I_0_2_2, I_0_3_0, I_0_3_1, I_0_4_0, I_1_0_0, I_1_0_1, I_1_0_2, I_1_0_3, I_1_1_0, I_1_1_1, I_1_1_2, I_1_2_0, I_1_2_1, I_1_3_0, I_2_0_0, I_2_0_1, I_2_0_2, I_2_1_0, I_2_1_1, I_2_2_0, I_3_0_0, I_3_0_1, I_3_1_0, I_4_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_5 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^5 / ((∏ j, x j) * x 1))
      = (((4043988655379487580484191 / 239307541790309750304000) : ℝ) + (((-278249972911696234021709 / 6676642025257996800000) : ℝ) * φ) + (((3110305604857592563 / 43658728455600000) : ℝ) * φ ^ 2) + (((-842459342165283277 / 10150596000000000) : ℝ) * φ ^ 3) + (((19939696034453227 / 354000000000000) : ℝ) * φ ^ 4) + (((-65262364646661 / 4000000000000) : ℝ) * φ ^ 5)) + (((-12537 / 200) : ℝ) + (((1585539 / 8000) : ℝ) * φ) + (((-724099509 / 2000000) : ℝ) * φ ^ 2) + (((313451109531 / 800000000) : ℝ) * φ ^ 3) + (((-23490646514379 / 100000000000) : ℝ) * φ ^ 4) + (((48308135769981 / 800000000000) : ℝ) * φ ^ 5)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_0_3, I_0_0_4, I_0_0_5, I_0_1_0, I_0_1_1, I_0_1_2, I_0_1_3, I_0_1_4, I_0_2_0, I_0_2_1, I_0_2_2, I_0_2_3, I_0_3_0, I_0_3_1, I_0_3_2, I_0_4_0, I_0_4_1, I_0_5_0, I_1_0_0, I_1_0_1, I_1_0_2, I_1_0_3, I_1_0_4, I_1_1_0, I_1_1_1, I_1_1_2, I_1_1_3, I_1_2_0, I_1_2_1, I_1_2_2, I_1_3_0, I_1_3_1, I_1_4_0, I_2_0_0, I_2_0_1, I_2_0_2, I_2_0_3, I_2_1_0, I_2_1_1, I_2_1_2, I_2_2_0, I_2_2_1, I_2_3_0, I_3_0_0, I_3_0_1, I_3_0_2, I_3_1_0, I_3_1_1, I_3_2_0, I_4_0_0, I_4_0_1, I_4_1_0, I_5_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_6 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^6 / ((∏ j, x j) * x 1))
      = (((-761584033596166293913954213297 / 37359257579052416358958656000) : ℝ) + (((224227331891588104081059233 / 5790651628506260624640000) : ℝ) * φ) + (((-290390937652800345366401 / 4038956286884467200000) : ℝ) * φ ^ 2) + (((8244592743325369046263 / 56594647998000000000) : ℝ) * φ ^ 3) + (((-599502724474898546623 / 3070242000000000000) : ℝ) * φ ^ 4) + (((156973435646746041 / 1156400000000000) : ℝ) * φ ^ 5) + (((-646631596955291877 / 17150000000000000) : ℝ) * φ ^ 6)) + (((75819 / 700) : ℝ) + (((-11836233 / 28000) : ℝ) * φ) + (((981308601 / 1000000) : ℝ) * φ ^ 2) + (((-4010894809713 / 2800000000) : ℝ) * φ ^ 3) + (((454864337051157 / 350000000000) : ℝ) * φ ^ 4) + (((-1884017295029259 / 2800000000000) : ℝ) * φ ^ 5) + (((746694687153291291 / 4900000000000000) : ℝ) * φ ^ 6)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_0_3, I_0_0_4, I_0_0_5, I_0_0_6, I_0_1_0, I_0_1_1, I_0_1_2, I_0_1_3, I_0_1_4, I_0_1_5, I_0_2_0, I_0_2_1, I_0_2_2, I_0_2_3, I_0_2_4, I_0_3_0, I_0_3_1, I_0_3_2, I_0_3_3, I_0_4_0, I_0_4_1, I_0_4_2, I_0_5_0, I_0_5_1, I_0_6_0, I_1_0_0, I_1_0_1, I_1_0_2, I_1_0_3, I_1_0_4, I_1_0_5, I_1_1_0, I_1_1_1, I_1_1_2, I_1_1_3, I_1_1_4, I_1_2_0, I_1_2_1, I_1_2_2, I_1_2_3, I_1_3_0, I_1_3_1, I_1_3_2, I_1_4_0, I_1_4_1, I_1_5_0, I_2_0_0, I_2_0_1, I_2_0_2, I_2_0_3, I_2_0_4, I_2_1_0, I_2_1_1, I_2_1_2, I_2_1_3, I_2_2_0, I_2_2_1, I_2_2_2, I_2_3_0, I_2_3_1, I_2_4_0, I_3_0_0, I_3_0_1, I_3_0_2, I_3_0_3, I_3_1_0, I_3_1_1, I_3_1_2, I_3_2_0, I_3_2_1, I_3_3_0, I_4_0_0, I_4_0_1, I_4_0_2, I_4_1_0, I_4_1_1, I_4_2_0, I_5_0_0, I_5_0_1, I_5_1_0, I_6_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

private lemma moment_7 (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), ((φ - ∑ j, x j) / x 1)^7 / ((∏ j, x j) * x 1))
      = (((5143800034579309237540634756706733 / 544121575528507421804078985216000) : ℝ) + (((1084442344477745353886912144816531 / 11385678500282641176063590400000) : ℝ) * φ) + (((-728523578404537822919095712491 / 2205962525145242142720000000) : ℝ) * φ ^ 2) + (((4867365011586672606408911713 / 13188428691867648000000000) : ℝ) * φ ^ 3) + (((22464811339318785375694669 / 1207352490624000000000000) : ℝ) * φ ^ 4) + (((-2956499792062872137713 / 7485542400000000000) : ℝ) * φ ^ 5) + (((12275310096018397791099 / 37004800000000000000) : ℝ) * φ ^ 6) + (((-46892217365632458387 / 512000000000000000) : ℝ) * φ ^ 7)) + (((-30447 / 160) : ℝ) + (((28355337 / 32000) : ℝ) * φ) + (((-20020372911 / 8000000) : ℝ) * φ ^ 2) + (((14757789993633 / 3200000000) : ℝ) * φ ^ 3) + (((-2248695525421917 / 400000000000) : ℝ) * φ ^ 4) + (((14057667509064471 / 3200000000000) : ℝ) * φ ^ 5) + (((-2240084061459873873 / 1120000000000000) : ℝ) * φ ^ 6) + (((258776417746276149537 / 640000000000000000) : ℝ) * φ ^ 7)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  rw [integral_moment φ 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [I_0_0_0, I_0_0_1, I_0_0_2, I_0_0_3, I_0_0_4, I_0_0_5, I_0_0_6, I_0_0_7, I_0_1_0, I_0_1_1, I_0_1_2, I_0_1_3, I_0_1_4, I_0_1_5, I_0_1_6, I_0_2_0, I_0_2_1, I_0_2_2, I_0_2_3, I_0_2_4, I_0_2_5, I_0_3_0, I_0_3_1, I_0_3_2, I_0_3_3, I_0_3_4, I_0_4_0, I_0_4_1, I_0_4_2, I_0_4_3, I_0_5_0, I_0_5_1, I_0_5_2, I_0_6_0, I_0_6_1, I_0_7_0, I_1_0_0, I_1_0_1, I_1_0_2, I_1_0_3, I_1_0_4, I_1_0_5, I_1_0_6, I_1_1_0, I_1_1_1, I_1_1_2, I_1_1_3, I_1_1_4, I_1_1_5, I_1_2_0, I_1_2_1, I_1_2_2, I_1_2_3, I_1_2_4, I_1_3_0, I_1_3_1, I_1_3_2, I_1_3_3, I_1_4_0, I_1_4_1, I_1_4_2, I_1_5_0, I_1_5_1, I_1_6_0, I_2_0_0, I_2_0_1, I_2_0_2, I_2_0_3, I_2_0_4, I_2_0_5, I_2_1_0, I_2_1_1, I_2_1_2, I_2_1_3, I_2_1_4, I_2_2_0, I_2_2_1, I_2_2_2, I_2_2_3, I_2_3_0, I_2_3_1, I_2_3_2, I_2_4_0, I_2_4_1, I_2_5_0, I_3_0_0, I_3_0_1, I_3_0_2, I_3_0_3, I_3_0_4, I_3_1_0, I_3_1_1, I_3_1_2, I_3_1_3, I_3_2_0, I_3_2_1, I_3_2_2, I_3_3_0, I_3_3_1, I_3_4_0, I_4_0_0, I_4_0_1, I_4_0_2, I_4_0_3, I_4_1_0, I_4_1_1, I_4_1_2, I_4_2_0, I_4_2_1, I_4_3_0, I_5_0_0, I_5_0_1, I_5_0_2, I_5_1_0, I_5_1_1, I_5_2_0, I_6_0_0, I_6_0_1, I_6_1_0, I_7_0_0]
  push_cast
  norm_num [Nat.choose]
  try ring

/-! ### Integral of the polynomial majorants -/

private lemma integral_P_low (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1))
      = (((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * φ) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * φ ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * φ ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * φ ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * φ ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * φ ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * φ ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * φ) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * φ ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * φ ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * φ ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * φ ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * φ ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * φ ^ 7)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  let c : ℕ → ℝ := fun k => match k with | 0 => (((48971264170497 / 1000000000000) : ℝ)) | 1 => (((-10725810167457 / 100000000000) : ℝ)) | 2 => (((49819849158347 / 500000000000) : ℝ)) | 3 => (((-1260499455483 / 25000000000) : ℝ)) | 4 => (((3007537504979 / 200000000000) : ℝ)) | 5 => (((-1323799013161 / 500000000000) : ℝ)) | 6 => (((127564890991 / 500000000000) : ℝ)) | 7 => (((-10391395769 / 1000000000000) : ℝ)) | _ => 0
  have hfun : (fun x : Fin 3 → ℝ => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1))
      = fun x => ∑ k ∈ Finset.range 8, c k * ((((φ - ∑ j, x j) / x 1))^k / ((∏ j, x j) * x 1)) := by
    funext x
    have hpoly : (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) = ∑ k ∈ Finset.range 8, c k * (((φ - ∑ j, x j) / x 1))^k := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      ring
    rw [hpoly, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hfun, integral_finsetSum]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, integral_const_mul]
    rw [moment_0, moment_1, moment_2, moment_3, moment_4, moment_5, moment_6, moment_7]
    ring
  · intro k hk
    exact (integrable_kernel_pow φ k).const_mul _

private lemma integral_P_mid (φ : ℝ) :
    (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1))
      = (((-80287393142758903578707 / 54813218400000000000000) : ℝ) + (((5663820139828681231 / 95580000000000000000) : ℝ) * φ) + (((-3482499856795843 / 500000000000000000) : ℝ) * φ ^ 2)) + (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * φ) + (((20437198334026887 / 1000000000000000000) : ℝ) * φ ^ 2)) * Real.log ((100 / 243 : ℝ) / (50 / 177 : ℝ)) := by
  let c : ℕ → ℝ := fun k => match k with | 0 => (((307304768989 / 500000000000) : ℝ)) | 1 => (((-6431185073 / 250000000000) : ℝ)) | 2 => (((3132896773 / 1000000000000) : ℝ)) | _ => 0
  have hfun : (fun x : Fin 3 → ℝ => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1))
      = fun x => ∑ k ∈ Finset.range 3, c k * ((((φ - ∑ j, x j) / x 1))^k / ((∏ j, x j) * x 1)) := by
    funext x
    have hpoly : (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) = ∑ k ∈ Finset.range 3, c k * (((φ - ∑ j, x j) / x 1))^k := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      ring
    rw [hpoly, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hfun, integral_finsetSum]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, c, integral_const_mul]
    rw [moment_0, moment_1, moment_2]
    ring
  · intro k hk
    exact (integrable_kernel_pow φ k).const_mul _


/-! Rational polynomial certificates for the two windows of Decomp587iSplitR1J9. -/

-- low: u*P_low(u)-1 >= 0 on [93/50,2]
private lemma low_inv_poly {u : ℝ} (hu1 : ((93 / 50) : ℝ) ≤ u) (hu2 : u ≤ (2 : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1 := by
  have hnn : (0:ℝ) ≤ ((606747348528026288395331 / 39062500000000000000000000) : ℝ) * ((2 : ℝ) - u) ^ 8 + ((56743903172249479451773 / 390625000000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 1 * ((2 : ℝ) - u) ^ 7 + ((2402062013116830841763 / 3906250000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 2 * ((2 : ℝ) - u) ^ 6 + ((469750418166033243351 / 312500000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 3 * ((2 : ℝ) - u) ^ 5 + ((1430846644193844549 / 625000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 4 * ((2 : ℝ) - u) ^ 4 + ((138097316510511701 / 62500000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 5 * ((2 : ℝ) - u) ^ 3 + ((82266993212999 / 62500000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 6 * ((2 : ℝ) - u) ^ 2 + ((22113144636073 / 50000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 7 * ((2 : ℝ) - u) ^ 1 + ((6419855601 / 100000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((606747348528026288395331 / 39062500000000000000000000) : ℝ) * ((2 : ℝ) - u) ^ 8 + ((56743903172249479451773 / 390625000000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 1 * ((2 : ℝ) - u) ^ 7 + ((2402062013116830841763 / 3906250000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 2 * ((2 : ℝ) - u) ^ 6 + ((469750418166033243351 / 312500000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 3 * ((2 : ℝ) - u) ^ 5 + ((1430846644193844549 / 625000000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 4 * ((2 : ℝ) - u) ^ 4 + ((138097316510511701 / 62500000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 5 * ((2 : ℝ) - u) ^ 3 + ((82266993212999 / 62500000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 6 * ((2 : ℝ) - u) ^ 2 + ((22113144636073 / 50000000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 7 * ((2 : ℝ) - u) ^ 1 + ((6419855601 / 100000000000) : ℝ) * (u - ((93 / 50) : ℝ)) ^ 8 = ((2 : ℝ) - ((93 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) := by ring
  have hpos : (0:ℝ) < ((2 : ℝ) - ((93 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

-- low: log bound half 1 [2,5/2]
private lemma low_log_half1_p0 {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((9 / 4) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((15512447213018821040693 / 4190305996800000000000) : ℝ) * (((9 / 4) : ℝ) - u) ^ 13 + ((65033234799905143559275597 / 1508510158848000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((9 / 4) : ℝ) - u) ^ 12 + ((6251058895331506800583825987 / 27153182859264000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((9 / 4) : ℝ) - u) ^ 11 + ((729327644230231167288344924227 / 977514582933504000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((9 / 4) : ℝ) - u) ^ 10 + ((65818647158809694272255073761 / 40217742840692736000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((9 / 4) : ℝ) - u) ^ 9 + ((6497172531521999839883869357644899 / 2533717798963642368000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((9 / 4) : ℝ) - u) ^ 8 + ((14954603272585550726671120685556251 / 5067435597927284736000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((9 / 4) : ℝ) - u) ^ 7 + ((10232609413268921309239673925078023 / 4053948478341827788800000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 * (((9 / 4) : ℝ) - u) ^ 6 + ((259990470415494460543245458996203459 / 162157939133673111552000000000000) : ℝ) * (u - (2 : ℝ)) ^ 8 * (((9 / 4) : ℝ) - u) ^ 5 + ((2420730128783632911010231600609051 / 3243158782673462231040000000000) : ℝ) * (u - (2 : ℝ)) ^ 9 * (((9 / 4) : ℝ) - u) ^ 4 + ((40105645040095397454481993821139 / 162157939133673111552000000000) : ℝ) * (u - (2 : ℝ)) ^ 10 * (((9 / 4) : ℝ) - u) ^ 3 + ((127832566702475212533339365093 / 2316541987623901593600000000) : ℝ) * (u - (2 : ℝ)) ^ 11 * (((9 / 4) : ℝ) - u) ^ 2 + ((24073914953657606864590887779 / 3243158782673462231040000000) : ℝ) * (u - (2 : ℝ)) ^ 12 * (((9 / 4) : ℝ) - u) ^ 1 + ((736470604081362830363296091 / 1621579391336731115520000000) : ℝ) * (u - (2 : ℝ)) ^ 13 := by positivity
  have hid : ((15512447213018821040693 / 4190305996800000000000) : ℝ) * (((9 / 4) : ℝ) - u) ^ 13 + ((65033234799905143559275597 / 1508510158848000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((9 / 4) : ℝ) - u) ^ 12 + ((6251058895331506800583825987 / 27153182859264000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((9 / 4) : ℝ) - u) ^ 11 + ((729327644230231167288344924227 / 977514582933504000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((9 / 4) : ℝ) - u) ^ 10 + ((65818647158809694272255073761 / 40217742840692736000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((9 / 4) : ℝ) - u) ^ 9 + ((6497172531521999839883869357644899 / 2533717798963642368000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((9 / 4) : ℝ) - u) ^ 8 + ((14954603272585550726671120685556251 / 5067435597927284736000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((9 / 4) : ℝ) - u) ^ 7 + ((10232609413268921309239673925078023 / 4053948478341827788800000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 * (((9 / 4) : ℝ) - u) ^ 6 + ((259990470415494460543245458996203459 / 162157939133673111552000000000000) : ℝ) * (u - (2 : ℝ)) ^ 8 * (((9 / 4) : ℝ) - u) ^ 5 + ((2420730128783632911010231600609051 / 3243158782673462231040000000000) : ℝ) * (u - (2 : ℝ)) ^ 9 * (((9 / 4) : ℝ) - u) ^ 4 + ((40105645040095397454481993821139 / 162157939133673111552000000000) : ℝ) * (u - (2 : ℝ)) ^ 10 * (((9 / 4) : ℝ) - u) ^ 3 + ((127832566702475212533339365093 / 2316541987623901593600000000) : ℝ) * (u - (2 : ℝ)) ^ 11 * (((9 / 4) : ℝ) - u) ^ 2 + ((24073914953657606864590887779 / 3243158782673462231040000000) : ℝ) * (u - (2 : ℝ)) ^ 12 * (((9 / 4) : ℝ) - u) ^ 1 + ((736470604081362830363296091 / 1621579391336731115520000000) : ℝ) * (u - (2 : ℝ)) ^ 13 = (((9 / 4) : ℝ) - (2 : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((9 / 4) : ℝ) - (2 : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half1_p1 {u : ℝ} (hu1 : ((9 / 4) : ℝ) ≤ u) (hu2 : u ≤ ((19 / 8) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((736470604081362830363296091 / 1621579391336731115520000000) : ℝ) * (((19 / 8) : ℝ) - u) ^ 13 + ((33370792164688693903746207319 / 6486317565346924462080000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 1 * (((19 / 8) : ℝ) - u) ^ 12 + ((247363845130017760179622044893 / 9266167950495606374400000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 2 * (((19 / 8) : ℝ) - u) ^ 11 + ((15556415770088542460817116282513 / 185323359009912127488000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 3 * (((19 / 8) : ℝ) - u) ^ 10 + ((1321663867937112655605132590092093 / 7412934360396485099520000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 4 * (((19 / 8) : ℝ) - u) ^ 9 + ((200009886303790137150488101872802913 / 741293436039648509952000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 5 * (((19 / 8) : ℝ) - u) ^ 8 + ((55391772505239343071087716328464359 / 185323359009912127488000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 6 * (((19 / 8) : ℝ) - u) ^ 7 + ((254270442108974609245593081104056051 / 1037810810455507913932800000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 7 * (((19 / 8) : ℝ) - u) ^ 6 + ((1539244696383697133313134586534474533 / 10378108104555079139328000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 8 * (((19 / 8) : ℝ) - u) ^ 5 + ((25828525558789132815810794834930569 / 395356499221145871974400000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 9 * (((19 / 8) : ℝ) - u) ^ 4 + ((6685744995789948246783889623201241 / 329463749350954893312000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 10 * (((19 / 8) : ℝ) - u) ^ 3 + ((368544724167030079910910172828837 / 87856999826921304883200000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 11 * (((19 / 8) : ℝ) - u) ^ 2 + ((301761681180849160701668912110781 / 585713332179475365888000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 12 * (((19 / 8) : ℝ) - u) ^ 1 + ((22091548210534498747121197965683 / 780951109572633821184000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 13 := by positivity
  have hid : ((736470604081362830363296091 / 1621579391336731115520000000) : ℝ) * (((19 / 8) : ℝ) - u) ^ 13 + ((33370792164688693903746207319 / 6486317565346924462080000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 1 * (((19 / 8) : ℝ) - u) ^ 12 + ((247363845130017760179622044893 / 9266167950495606374400000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 2 * (((19 / 8) : ℝ) - u) ^ 11 + ((15556415770088542460817116282513 / 185323359009912127488000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 3 * (((19 / 8) : ℝ) - u) ^ 10 + ((1321663867937112655605132590092093 / 7412934360396485099520000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 4 * (((19 / 8) : ℝ) - u) ^ 9 + ((200009886303790137150488101872802913 / 741293436039648509952000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 5 * (((19 / 8) : ℝ) - u) ^ 8 + ((55391772505239343071087716328464359 / 185323359009912127488000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 6 * (((19 / 8) : ℝ) - u) ^ 7 + ((254270442108974609245593081104056051 / 1037810810455507913932800000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 7 * (((19 / 8) : ℝ) - u) ^ 6 + ((1539244696383697133313134586534474533 / 10378108104555079139328000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 8 * (((19 / 8) : ℝ) - u) ^ 5 + ((25828525558789132815810794834930569 / 395356499221145871974400000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 9 * (((19 / 8) : ℝ) - u) ^ 4 + ((6685744995789948246783889623201241 / 329463749350954893312000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 10 * (((19 / 8) : ℝ) - u) ^ 3 + ((368544724167030079910910172828837 / 87856999826921304883200000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 11 * (((19 / 8) : ℝ) - u) ^ 2 + ((301761681180849160701668912110781 / 585713332179475365888000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 12 * (((19 / 8) : ℝ) - u) ^ 1 + ((22091548210534498747121197965683 / 780951109572633821184000000000000) : ℝ) * (u - ((9 / 4) : ℝ)) ^ 13 = (((19 / 8) : ℝ) - ((9 / 4) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((19 / 8) : ℝ) - ((9 / 4) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half1_p2 {u : ℝ} (hu1 : ((19 / 8) : ℝ) ≤ u) (hu2 : u ≤ ((77 / 32) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((22091548210534498747121197965683 / 780951109572633821184000000000000) : ℝ) * (((77 / 32) : ℝ) - u) ^ 13 + ((3100805176330830612881957954865061 / 9371413314871605854208000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 1 * (((77 / 32) : ℝ) - u) ^ 12 + ((19992183857803146369964822140428129 / 11245695977845927025049600000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 2 * (((77 / 32) : ℝ) - u) ^ 11 + ((3918062863675112568504724151225446663 / 674741758670755621502976000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 3 * (((77 / 32) : ℝ) - u) ^ 10 + ((41644301016250292849290280307293575613 / 3238760441619626983214284800000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 4 * (((77 / 32) : ℝ) - u) ^ 9 + ((27710433778552441190388655757927673032201 / 1360279385480243332949999616000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 5 * (((77 / 32) : ℝ) - u) ^ 8 + ((6458836305753025677358193536969999174991 / 272055877096048666589999923200000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 6 * (((77 / 32) : ℝ) - u) ^ 7 + ((16005812766588968668426800334284150918221 / 777302505988710475971428352000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 7 * (((77 / 32) : ℝ) - u) ^ 6 + ((165168758542652218008156302559623280818623 / 12436840095819367615542853632000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 8 * (((77 / 32) : ℝ) - u) ^ 5 + ((12505525500219071954850453503694706851131 / 1989894415331098818486856581120000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 9 * (((77 / 32) : ℝ) - u) ^ 4 + ((1686317938954400944782803655565171196827 / 795957766132439527394742632448000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 10 * (((77 / 32) : ℝ) - u) ^ 3 + ((306452744107765570908031676136910084519 / 636766212905951621915794105958400000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 11 * (((77 / 32) : ℝ) - u) ^ 2 + ((42758520410235872822965929881642472997 / 648343780413332560496081271521280000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 12 * (((77 / 32) : ℝ) - u) ^ 1 + ((117342714063287010074332048788202960627 / 28527126338186632661827575946936320000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 13 := by positivity
  have hid : ((22091548210534498747121197965683 / 780951109572633821184000000000000) : ℝ) * (((77 / 32) : ℝ) - u) ^ 13 + ((3100805176330830612881957954865061 / 9371413314871605854208000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 1 * (((77 / 32) : ℝ) - u) ^ 12 + ((19992183857803146369964822140428129 / 11245695977845927025049600000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 2 * (((77 / 32) : ℝ) - u) ^ 11 + ((3918062863675112568504724151225446663 / 674741758670755621502976000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 3 * (((77 / 32) : ℝ) - u) ^ 10 + ((41644301016250292849290280307293575613 / 3238760441619626983214284800000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 4 * (((77 / 32) : ℝ) - u) ^ 9 + ((27710433778552441190388655757927673032201 / 1360279385480243332949999616000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 5 * (((77 / 32) : ℝ) - u) ^ 8 + ((6458836305753025677358193536969999174991 / 272055877096048666589999923200000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 6 * (((77 / 32) : ℝ) - u) ^ 7 + ((16005812766588968668426800334284150918221 / 777302505988710475971428352000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 7 * (((77 / 32) : ℝ) - u) ^ 6 + ((165168758542652218008156302559623280818623 / 12436840095819367615542853632000000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 8 * (((77 / 32) : ℝ) - u) ^ 5 + ((12505525500219071954850453503694706851131 / 1989894415331098818486856581120000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 9 * (((77 / 32) : ℝ) - u) ^ 4 + ((1686317938954400944782803655565171196827 / 795957766132439527394742632448000000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 10 * (((77 / 32) : ℝ) - u) ^ 3 + ((306452744107765570908031676136910084519 / 636766212905951621915794105958400000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 11 * (((77 / 32) : ℝ) - u) ^ 2 + ((42758520410235872822965929881642472997 / 648343780413332560496081271521280000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 12 * (((77 / 32) : ℝ) - u) ^ 1 + ((117342714063287010074332048788202960627 / 28527126338186632661827575946936320000000) : ℝ) * (u - ((19 / 8) : ℝ)) ^ 13 = (((77 / 32) : ℝ) - ((19 / 8) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((77 / 32) : ℝ) - ((19 / 8) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half1_p3 {u : ℝ} (hu1 : ((77 / 32) : ℝ) ≤ u) (hu2 : u ≤ ((39 / 16) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((117342714063287010074332048788202960627 / 28527126338186632661827575946936320000000) : ℝ) * (((39 / 16) : ℝ) - u) ^ 13 + ((194922611265847309620355392283501360739 / 4754521056364438776971262657822720000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 1 * (((39 / 16) : ℝ) - u) ^ 12 + ((3241882606602726886762122723649027510777 / 17829453961366645413642234966835200000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 2 * (((39 / 16) : ℝ) - u) ^ 11 + ((20936478674982495569437223605206642482923 / 44573634903416613534105587417088000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 3 * (((39 / 16) : ℝ) - u) ^ 10 + ((172699915391413195577028665842868415911597 / 222868174517083067670527937085440000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 4 * (((39 / 16) : ℝ) - u) ^ 9 + ((30358010201077790198259099217626687453299 / 36179898460565433063397392384000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 5 * (((39 / 16) : ℝ) - u) ^ 8 + ((205224104927295824474223196937079253302979 / 348231522682942293235199901696000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 6 * (((39 / 16) : ℝ) - u) ^ 7 + ((46216318537141010625878505322013137626877 / 174115761341471146617599950848000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 7 * (((39 / 16) : ℝ) - u) ^ 6 + ((36856118860099269032563086062818664723881 / 348231522682942293235199901696000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 8 * (((39 / 16) : ℝ) - u) ^ 5 + ((3053133006035522248514652456913693060831 / 34823152268294229323519990169600000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 9 * (((39 / 16) : ℝ) - u) ^ 4 + ((678175208187905197311051220286852996941 / 8705788067073557330879997542400000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 10 * (((39 / 16) : ℝ) - u) ^ 3 + ((896405871810770492150882475103398705751 / 21764470167683893327199993856000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 11 * (((39 / 16) : ℝ) - u) ^ 2 + ((11939295603766434847138719590455206391 / 1036403341318280634628571136000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 12 * (((39 / 16) : ℝ) - u) ^ 1 + ((14617866093530006570964913761158067569 / 10882235083841946663599996928000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 13 := by positivity
  have hid : ((117342714063287010074332048788202960627 / 28527126338186632661827575946936320000000) : ℝ) * (((39 / 16) : ℝ) - u) ^ 13 + ((194922611265847309620355392283501360739 / 4754521056364438776971262657822720000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 1 * (((39 / 16) : ℝ) - u) ^ 12 + ((3241882606602726886762122723649027510777 / 17829453961366645413642234966835200000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 2 * (((39 / 16) : ℝ) - u) ^ 11 + ((20936478674982495569437223605206642482923 / 44573634903416613534105587417088000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 3 * (((39 / 16) : ℝ) - u) ^ 10 + ((172699915391413195577028665842868415911597 / 222868174517083067670527937085440000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 4 * (((39 / 16) : ℝ) - u) ^ 9 + ((30358010201077790198259099217626687453299 / 36179898460565433063397392384000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 5 * (((39 / 16) : ℝ) - u) ^ 8 + ((205224104927295824474223196937079253302979 / 348231522682942293235199901696000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 6 * (((39 / 16) : ℝ) - u) ^ 7 + ((46216318537141010625878505322013137626877 / 174115761341471146617599950848000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 7 * (((39 / 16) : ℝ) - u) ^ 6 + ((36856118860099269032563086062818664723881 / 348231522682942293235199901696000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 8 * (((39 / 16) : ℝ) - u) ^ 5 + ((3053133006035522248514652456913693060831 / 34823152268294229323519990169600000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 9 * (((39 / 16) : ℝ) - u) ^ 4 + ((678175208187905197311051220286852996941 / 8705788067073557330879997542400000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 10 * (((39 / 16) : ℝ) - u) ^ 3 + ((896405871810770492150882475103398705751 / 21764470167683893327199993856000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 11 * (((39 / 16) : ℝ) - u) ^ 2 + ((11939295603766434847138719590455206391 / 1036403341318280634628571136000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 12 * (((39 / 16) : ℝ) - u) ^ 1 + ((14617866093530006570964913761158067569 / 10882235083841946663599996928000000000000) : ℝ) * (u - ((77 / 32) : ℝ)) ^ 13 = (((39 / 16) : ℝ) - ((77 / 32) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((39 / 16) : ℝ) - ((77 / 32) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half1_p4 {u : ℝ} (hu1 : ((39 / 16) : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((14617866093530006570964913761158067569 / 10882235083841946663599996928000000000000) : ℝ) * (((5 / 2) : ℝ) - u) ^ 13 + ((5322859499476252074628642088093421683 / 181370584730699111059999948800000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 1 * (((5 / 2) : ℝ) - u) ^ 12 + ((94638945776005651646320700004863275417 / 340069846370060833237499904000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 2 * (((5 / 2) : ℝ) - u) ^ 11 + ((25514725110137504635360011009812715401 / 17003492318503041661874995200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 3 * (((5 / 2) : ℝ) - u) ^ 10 + ((44172575671432880471859879152315877313 / 8501746159251520830937497600000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 4 * (((5 / 2) : ℝ) - u) ^ 9 + ((18758708104212297204951492695739597311 / 1518168957009200148381696000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 5 * (((5 / 2) : ℝ) - u) ^ 8 + ((6964987907047369449001743423888997733 / 332099459345762532458496000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 6 * (((5 / 2) : ℝ) - u) ^ 7 + ((537942309253622445302274915002515783 / 20756216209110158278656000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 7 * (((5 / 2) : ℝ) - u) ^ 6 + ((6083518640033481780575140093274107 / 259452702613876978483200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 8 * (((5 / 2) : ℝ) - u) ^ 5 + ((363297642919154283636341051724083 / 23586609328534270771200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 9 * (((5 / 2) : ℝ) - u) ^ 4 + ((52802908984687406163243371728441 / 7370815415166959616000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 10 * (((5 / 2) : ℝ) - u) ^ 3 + ((1031677436105831673868628182489 / 460675963447934976000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 11 * (((5 / 2) : ℝ) - u) ^ 2 + ((171673606596615494101539703 / 406239826673664000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 12 * (((5 / 2) : ℝ) - u) ^ 1 + ((419342697495300633262049683 / 11516899086198374400000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 13 := by positivity
  have hid : ((14617866093530006570964913761158067569 / 10882235083841946663599996928000000000000) : ℝ) * (((5 / 2) : ℝ) - u) ^ 13 + ((5322859499476252074628642088093421683 / 181370584730699111059999948800000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 1 * (((5 / 2) : ℝ) - u) ^ 12 + ((94638945776005651646320700004863275417 / 340069846370060833237499904000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 2 * (((5 / 2) : ℝ) - u) ^ 11 + ((25514725110137504635360011009812715401 / 17003492318503041661874995200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 3 * (((5 / 2) : ℝ) - u) ^ 10 + ((44172575671432880471859879152315877313 / 8501746159251520830937497600000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 4 * (((5 / 2) : ℝ) - u) ^ 9 + ((18758708104212297204951492695739597311 / 1518168957009200148381696000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 5 * (((5 / 2) : ℝ) - u) ^ 8 + ((6964987907047369449001743423888997733 / 332099459345762532458496000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 6 * (((5 / 2) : ℝ) - u) ^ 7 + ((537942309253622445302274915002515783 / 20756216209110158278656000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 7 * (((5 / 2) : ℝ) - u) ^ 6 + ((6083518640033481780575140093274107 / 259452702613876978483200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 8 * (((5 / 2) : ℝ) - u) ^ 5 + ((363297642919154283636341051724083 / 23586609328534270771200000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 9 * (((5 / 2) : ℝ) - u) ^ 4 + ((52802908984687406163243371728441 / 7370815415166959616000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 10 * (((5 / 2) : ℝ) - u) ^ 3 + ((1031677436105831673868628182489 / 460675963447934976000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 11 * (((5 / 2) : ℝ) - u) ^ 2 + ((171673606596615494101539703 / 406239826673664000000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 12 * (((5 / 2) : ℝ) - u) ^ 1 + ((419342697495300633262049683 / 11516899086198374400000000000) : ℝ) * (u - ((39 / 16) : ℝ)) ^ 13 = (((5 / 2) : ℝ) - ((39 / 16) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((5 / 2) : ℝ) - ((39 / 16) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half1 {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  rcases le_total u ((9 / 4) : ℝ) with h | h
  · exact low_log_half1_p0 hu1 h
  rcases le_total u ((19 / 8) : ℝ) with h | h
  · exact low_log_half1_p1 (by linarith) h
  rcases le_total u ((77 / 32) : ℝ) with h | h
  · exact low_log_half1_p2 (by linarith) h
  rcases le_total u ((39 / 16) : ℝ) with h | h
  · exact low_log_half1_p3 (by linarith) h
  exact low_log_half1_p4 (by linarith) hu2

-- low: log bound half 2 [5/2,3]
private lemma low_log_half2_p0 {u : ℝ} (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ ((11 / 4) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((261081762833583017242713267032317749977 / 3107096291941479631079551795200000000000) : ℝ) * (((11 / 4) : ℝ) - u) ^ 13 + ((78499074504473172784663592075083470819007 / 50490314744049044005042716672000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 1 * (((11 / 4) : ℝ) - u) ^ 12 + ((8127418261785312505703457689187526296040867 / 656374091672637572065555316736000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 2 * (((11 / 4) : ℝ) - u) ^ 11 + ((1287556051032808601014499540618783575399032239 / 22754301844651435831605917646848000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 3 * (((11 / 4) : ℝ) - u) ^ 10 + ((24330826130201710024641366851327065730930243 / 145627531805769189322277872939827200000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 4 * (((11 / 4) : ℝ) - u) ^ 9 + ((363077564652417350724121848188379538644983969 / 1070790675042420509722631418675200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 5 * (((11 / 4) : ℝ) - u) ^ 8 + ((8903039250798277821994901033110399839110275151 / 18203441475721148665284734117478400000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 6 * (((11 / 4) : ℝ) - u) ^ 7 + ((185394383848582397086461630466752090783784023593 / 364068829514422973305694682349568000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 7 * (((11 / 4) : ℝ) - u) ^ 6 + ((5969083560628847436329081170286834900088294917 / 15575137091526116505056456998912000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 8 * (((11 / 4) : ℝ) - u) ^ 5 + ((179891620635765897089244845023896483124146919087 / 873765190834615135933667237638963200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 9 * (((11 / 4) : ℝ) - u) ^ 4 + ((16736048443249576694796367369955132452807617757 / 218441297708653783983416809409740800000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 10 * (((11 / 4) : ℝ) - u) ^ 3 + ((10184037297238277357179239266925123022076042587 / 546103244271634459958542023524352000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 11 * (((11 / 4) : ℝ) - u) ^ 2 + ((114195399275145997341268431504791882188723 / 43085068581588517550969784893440000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 12 * (((11 / 4) : ℝ) - u) ^ 1 + ((89142229014183198619503147438203097131853 / 538563357269856469387122311168000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 13 := by positivity
  have hid : ((261081762833583017242713267032317749977 / 3107096291941479631079551795200000000000) : ℝ) * (((11 / 4) : ℝ) - u) ^ 13 + ((78499074504473172784663592075083470819007 / 50490314744049044005042716672000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 1 * (((11 / 4) : ℝ) - u) ^ 12 + ((8127418261785312505703457689187526296040867 / 656374091672637572065555316736000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 2 * (((11 / 4) : ℝ) - u) ^ 11 + ((1287556051032808601014499540618783575399032239 / 22754301844651435831605917646848000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 3 * (((11 / 4) : ℝ) - u) ^ 10 + ((24330826130201710024641366851327065730930243 / 145627531805769189322277872939827200000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 4 * (((11 / 4) : ℝ) - u) ^ 9 + ((363077564652417350724121848188379538644983969 / 1070790675042420509722631418675200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 5 * (((11 / 4) : ℝ) - u) ^ 8 + ((8903039250798277821994901033110399839110275151 / 18203441475721148665284734117478400000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 6 * (((11 / 4) : ℝ) - u) ^ 7 + ((185394383848582397086461630466752090783784023593 / 364068829514422973305694682349568000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 7 * (((11 / 4) : ℝ) - u) ^ 6 + ((5969083560628847436329081170286834900088294917 / 15575137091526116505056456998912000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 8 * (((11 / 4) : ℝ) - u) ^ 5 + ((179891620635765897089244845023896483124146919087 / 873765190834615135933667237638963200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 9 * (((11 / 4) : ℝ) - u) ^ 4 + ((16736048443249576694796367369955132452807617757 / 218441297708653783983416809409740800000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 10 * (((11 / 4) : ℝ) - u) ^ 3 + ((10184037297238277357179239266925123022076042587 / 546103244271634459958542023524352000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 11 * (((11 / 4) : ℝ) - u) ^ 2 + ((114195399275145997341268431504791882188723 / 43085068581588517550969784893440000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 12 * (((11 / 4) : ℝ) - u) ^ 1 + ((89142229014183198619503147438203097131853 / 538563357269856469387122311168000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 13 = (((11 / 4) : ℝ) - ((5 / 2) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((11 / 4) : ℝ) - ((5 / 2) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half2_p1 {u : ℝ} (hu1 : ((11 / 4) : ℝ) ≤ u) (hu2 : u ≤ ((45 / 16) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((89142229014183198619503147438203097131853 / 538563357269856469387122311168000000000000) : ℝ) * (((45 / 16) : ℝ) - u) ^ 13 + ((1746720957993033177400739675869321114484563 / 861701371631770351019395697868800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 1 * (((45 / 16) : ℝ) - u) ^ 12 + ((99599365578234185009488170537089880576365137987 / 8737651908346151359336672376389632000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 2 * (((45 / 16) : ℝ) - u) ^ 11 + ((181530436203739300342428457077497877538132644419 / 4660081017784614058312891934074470400000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 3 * (((45 / 16) : ℝ) - u) ^ 10 + ((6726599089244699619274956810739111798681281163029 / 74561296284553824933006270945191526400000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 4 * (((45 / 16) : ℝ) - u) ^ 9 + ((445687092653598371998390645728984977401092609578571 / 2982451851382152997320250837807661056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 5 * (((45 / 16) : ℝ) - u) ^ 8 + ((271438731130835959577018566294485307010734681721323 / 1491225925691076498660125418903830528000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 6 * (((45 / 16) : ℝ) - u) ^ 7 + ((393574734421164406290440093359777942618339834807079 / 2385961481105722397856200670246128844800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 7 * (((45 / 16) : ℝ) - u) ^ 6 + ((1060491418404813064737713674117978225210828964362299 / 9543845924422889591424802680984515379200000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 8 * (((45 / 16) : ℝ) - u) ^ 5 + ((8824226917600986267280971616353264325543087291307 / 160738457674490772066101939890265522176000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 9 * (((45 / 16) : ℝ) - u) ^ 4 + ((388043684336007795355343912819693082280338604600471 / 20092307209311346508262742486283190272000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 10 * (((45 / 16) : ℝ) - u) ^ 3 + ((2206387815312283780835166968413477604796454023220561 / 482215373023472316198305819670796566528000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 11 * (((45 / 16) : ℝ) - u) ^ 2 + ((64630084130686582955513665099944136843718667615511 / 98915973953532782809908886086317244416000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 12 * (((45 / 16) : ℝ) - u) ^ 1 + ((87263643035948477054460257047886630834627801798269 / 2057452258233481882446104830595398683852800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 13 := by positivity
  have hid : ((89142229014183198619503147438203097131853 / 538563357269856469387122311168000000000000) : ℝ) * (((45 / 16) : ℝ) - u) ^ 13 + ((1746720957993033177400739675869321114484563 / 861701371631770351019395697868800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 1 * (((45 / 16) : ℝ) - u) ^ 12 + ((99599365578234185009488170537089880576365137987 / 8737651908346151359336672376389632000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 2 * (((45 / 16) : ℝ) - u) ^ 11 + ((181530436203739300342428457077497877538132644419 / 4660081017784614058312891934074470400000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 3 * (((45 / 16) : ℝ) - u) ^ 10 + ((6726599089244699619274956810739111798681281163029 / 74561296284553824933006270945191526400000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 4 * (((45 / 16) : ℝ) - u) ^ 9 + ((445687092653598371998390645728984977401092609578571 / 2982451851382152997320250837807661056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 5 * (((45 / 16) : ℝ) - u) ^ 8 + ((271438731130835959577018566294485307010734681721323 / 1491225925691076498660125418903830528000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 6 * (((45 / 16) : ℝ) - u) ^ 7 + ((393574734421164406290440093359777942618339834807079 / 2385961481105722397856200670246128844800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 7 * (((45 / 16) : ℝ) - u) ^ 6 + ((1060491418404813064737713674117978225210828964362299 / 9543845924422889591424802680984515379200000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 8 * (((45 / 16) : ℝ) - u) ^ 5 + ((8824226917600986267280971616353264325543087291307 / 160738457674490772066101939890265522176000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 9 * (((45 / 16) : ℝ) - u) ^ 4 + ((388043684336007795355343912819693082280338604600471 / 20092307209311346508262742486283190272000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 10 * (((45 / 16) : ℝ) - u) ^ 3 + ((2206387815312283780835166968413477604796454023220561 / 482215373023472316198305819670796566528000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 11 * (((45 / 16) : ℝ) - u) ^ 2 + ((64630084130686582955513665099944136843718667615511 / 98915973953532782809908886086317244416000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 12 * (((45 / 16) : ℝ) - u) ^ 1 + ((87263643035948477054460257047886630834627801798269 / 2057452258233481882446104830595398683852800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 13 = (((45 / 16) : ℝ) - ((11 / 4) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((45 / 16) : ℝ) - ((11 / 4) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half2_p2 {u : ℝ} (hu1 : ((45 / 16) : ℝ) ≤ u) (hu2 : u ≤ ((91 / 32) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((87263643035948477054460257047886630834627801798269 / 2057452258233481882446104830595398683852800000000000) : ℝ) * (((91 / 32) : ℝ) - u) ^ 13 + ((791913972493734492172794534918746367769667686049947 / 1582655583256524524958542177381075910656000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 1 * (((91 / 32) : ℝ) - u) ^ 12 + ((167084938196325962800293853145068122183477867882234461 / 61723567747004456473383144917861960515584000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 2 * (((91 / 32) : ℝ) - u) ^ 11 + ((365639917980244070449459905902079597258292641803596173 / 41149045164669637648922096611907973677056000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 3 * (((91 / 32) : ℝ) - u) ^ 10 + ((649468704116987373302894010296545565404202540953041583 / 32919236131735710119137677289526378941644800000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 4 * (((91 / 32) : ℝ) - u) ^ 9 + ((209110246682594725101492044324123566256613632698610961 / 6689470443882122911910330144395734758195200000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 5 * (((91 / 32) : ℝ) - u) ^ 8 + ((113592765860151646592734682556795413753717633549039474911 / 3127327432514892461318079342505005999456256000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 6 * (((91 / 32) : ℝ) - u) ^ 7 + ((39153440648956385534032866364271079801340182785844814289 / 1250930973005956984527231737002002399782502400000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 7 * (((91 / 32) : ℝ) - u) ^ 6 + ((999380399800232555689852558034844117019319061425634199317 / 50037238920238279381089269480080095991300096000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 8 * (((91 / 32) : ℝ) - u) ^ 5 + ((3386767063646825438363505190758442662224295653808191433 / 363907192147187486407921959855127970845818880000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 9 * (((91 / 32) : ℝ) - u) ^ 4 + ((189246118546238913314296807920066762612983192465846189 / 61584294055677882315186793206252425835446272000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 10 * (((91 / 32) : ℝ) - u) ^ 3 + ((653158632441635951285640221320292283219142593625170589 / 960714987268574964116913974017537843032961843200000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 11 * (((91 / 32) : ℝ) - u) ^ 2 + ((23126857761765152972826056939158355780194184775409467 / 256190663271619990431177059738010091475456491520000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 12 * (((91 / 32) : ℝ) - u) ^ 1 + ((2787815992385483208741836004968175239919089209836333 / 512381326543239980862354119476020182950912983040000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 13 := by positivity
  have hid : ((87263643035948477054460257047886630834627801798269 / 2057452258233481882446104830595398683852800000000000) : ℝ) * (((91 / 32) : ℝ) - u) ^ 13 + ((791913972493734492172794534918746367769667686049947 / 1582655583256524524958542177381075910656000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 1 * (((91 / 32) : ℝ) - u) ^ 12 + ((167084938196325962800293853145068122183477867882234461 / 61723567747004456473383144917861960515584000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 2 * (((91 / 32) : ℝ) - u) ^ 11 + ((365639917980244070449459905902079597258292641803596173 / 41149045164669637648922096611907973677056000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 3 * (((91 / 32) : ℝ) - u) ^ 10 + ((649468704116987373302894010296545565404202540953041583 / 32919236131735710119137677289526378941644800000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 4 * (((91 / 32) : ℝ) - u) ^ 9 + ((209110246682594725101492044324123566256613632698610961 / 6689470443882122911910330144395734758195200000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 5 * (((91 / 32) : ℝ) - u) ^ 8 + ((113592765860151646592734682556795413753717633549039474911 / 3127327432514892461318079342505005999456256000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 6 * (((91 / 32) : ℝ) - u) ^ 7 + ((39153440648956385534032866364271079801340182785844814289 / 1250930973005956984527231737002002399782502400000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 7 * (((91 / 32) : ℝ) - u) ^ 6 + ((999380399800232555689852558034844117019319061425634199317 / 50037238920238279381089269480080095991300096000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 8 * (((91 / 32) : ℝ) - u) ^ 5 + ((3386767063646825438363505190758442662224295653808191433 / 363907192147187486407921959855127970845818880000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 9 * (((91 / 32) : ℝ) - u) ^ 4 + ((189246118546238913314296807920066762612983192465846189 / 61584294055677882315186793206252425835446272000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 10 * (((91 / 32) : ℝ) - u) ^ 3 + ((653158632441635951285640221320292283219142593625170589 / 960714987268574964116913974017537843032961843200000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 11 * (((91 / 32) : ℝ) - u) ^ 2 + ((23126857761765152972826056939158355780194184775409467 / 256190663271619990431177059738010091475456491520000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 12 * (((91 / 32) : ℝ) - u) ^ 1 + ((2787815992385483208741836004968175239919089209836333 / 512381326543239980862354119476020182950912983040000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 13 = (((91 / 32) : ℝ) - ((45 / 16) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((91 / 32) : ℝ) - ((45 / 16) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half2_p3 {u : ℝ} (hu1 : ((91 / 32) : ℝ) ≤ u) (hu2 : u ≤ ((23 / 8) : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((2787815992385483208741836004968175239919089209836333 / 512381326543239980862354119476020182950912983040000000) : ℝ) * (((23 / 8) : ℝ) - u) ^ 13 + ((6557375069623064370408905562713961169376987476231431 / 128095331635809995215588529869005045737728245760000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 1 * (((23 / 8) : ℝ) - u) ^ 12 + ((50653447357069965211317289925605694588583287898143341 / 240178746817143741029228493504384460758240460800000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 2 * (((23 / 8) : ℝ) - u) ^ 11 + ((150434964869026688433042111575027590912265324946577703 / 300223433521429676286535616880480575947800576000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 3 * (((23 / 8) : ℝ) - u) ^ 10 + ((30944367096200357439157271016775154120707200145312691 / 39503083358082852142965212747431654729973760000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 4 * (((23 / 8) : ℝ) - u) ^ 9 + ((88545165157325842371221877340864166755112935108630457 / 91980218603379190038767039485441352925184000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 5 * (((23 / 8) : ℝ) - u) ^ 8 + ((121232699886743411304368150212155107605266669542050949 / 97728982266090389416189979453281437483008000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 6 * (((23 / 8) : ℝ) - u) ^ 7 + ((8672231455304780701479767909353977770460430676326079 / 4886449113304519470809498972664071874150400000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 7 * (((23 / 8) : ℝ) - u) ^ 6 + ((3137242363880764060780293793341450053827784020858087 / 1437190915677799844355734991960021139456000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 8 * (((23 / 8) : ℝ) - u) ^ 5 + ((2378304308335219965075662927693495096977608426319249 / 1221612278326129867702374743166017968537600000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 9 * (((23 / 8) : ℝ) - u) ^ 4 + ((47454821065887484516364737613559655849795644222621 / 40184614418622693016525484972566380544000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 10 * (((23 / 8) : ℝ) - u) ^ 3 + ((10593771418863013576668406351044363279157994332891 / 22905230218614935019419526434362836910080000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 11 * (((23 / 8) : ℝ) - u) ^ 2 + ((30295073346733820382141475850699380056618208155527 / 286315377732686687742744080429535461376000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 12 * (((23 / 8) : ℝ) - u) ^ 1 + ((771148285482747776355156576646767328535376612269 / 71578844433171671935686020107383865344000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 13 := by positivity
  have hid : ((2787815992385483208741836004968175239919089209836333 / 512381326543239980862354119476020182950912983040000000) : ℝ) * (((23 / 8) : ℝ) - u) ^ 13 + ((6557375069623064370408905562713961169376987476231431 / 128095331635809995215588529869005045737728245760000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 1 * (((23 / 8) : ℝ) - u) ^ 12 + ((50653447357069965211317289925605694588583287898143341 / 240178746817143741029228493504384460758240460800000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 2 * (((23 / 8) : ℝ) - u) ^ 11 + ((150434964869026688433042111575027590912265324946577703 / 300223433521429676286535616880480575947800576000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 3 * (((23 / 8) : ℝ) - u) ^ 10 + ((30944367096200357439157271016775154120707200145312691 / 39503083358082852142965212747431654729973760000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 4 * (((23 / 8) : ℝ) - u) ^ 9 + ((88545165157325842371221877340864166755112935108630457 / 91980218603379190038767039485441352925184000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 5 * (((23 / 8) : ℝ) - u) ^ 8 + ((121232699886743411304368150212155107605266669542050949 / 97728982266090389416189979453281437483008000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 6 * (((23 / 8) : ℝ) - u) ^ 7 + ((8672231455304780701479767909353977770460430676326079 / 4886449113304519470809498972664071874150400000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 7 * (((23 / 8) : ℝ) - u) ^ 6 + ((3137242363880764060780293793341450053827784020858087 / 1437190915677799844355734991960021139456000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 8 * (((23 / 8) : ℝ) - u) ^ 5 + ((2378304308335219965075662927693495096977608426319249 / 1221612278326129867702374743166017968537600000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 9 * (((23 / 8) : ℝ) - u) ^ 4 + ((47454821065887484516364737613559655849795644222621 / 40184614418622693016525484972566380544000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 10 * (((23 / 8) : ℝ) - u) ^ 3 + ((10593771418863013576668406351044363279157994332891 / 22905230218614935019419526434362836910080000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 11 * (((23 / 8) : ℝ) - u) ^ 2 + ((30295073346733820382141475850699380056618208155527 / 286315377732686687742744080429535461376000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 12 * (((23 / 8) : ℝ) - u) ^ 1 + ((771148285482747776355156576646767328535376612269 / 71578844433171671935686020107383865344000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 13 = (((23 / 8) : ℝ) - ((91 / 32) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((23 / 8) : ℝ) - ((91 / 32) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half2_p4 {u : ℝ} (hu1 : ((23 / 8) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((771148285482747776355156576646767328535376612269 / 71578844433171671935686020107383865344000000000000) : ℝ) * ((3 : ℝ) - u) ^ 13 + ((9914782604822392540471850815670248149090635820979 / 35789422216585835967843010053691932672000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 1 * ((3 : ℝ) - u) ^ 12 + ((5393083170761990494937177274286291280119790530937 / 1789471110829291798392150502684596633600000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 2 * ((3 : ℝ) - u) ^ 11 + ((27181291338740489065332288310294857344321904293097 / 1491225925691076498660125418903830528000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 3 * ((3 : ℝ) - u) ^ 10 + ((20817677650936138244287022696681508063278183511759 / 298245185138215299732025083780766105600000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 4 * ((3 : ℝ) - u) ^ 9 + ((7981443382915381951697431801020619514104565746109 / 43859586049737544078238982908936192000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 5 * ((3 : ℝ) - u) ^ 8 + ((3137790784400518326843543857465173829120489860507 / 9320162035569228116625783868148940800000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 6 * ((3 : ℝ) - u) ^ 7 + ((101191624244521099710585004434507258563946213699 / 224042356624260291265042881445888000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 7 * ((3 : ℝ) - u) ^ 6 + ((644143322714780490898016888158009002372222502321 / 1456275318057691893222778729398272000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 8 * ((3 : ℝ) - u) ^ 5 + ((6855370680552271991212964413629150010808446939 / 21844129770865378398341680940974080000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 9 * ((3 : ℝ) - u) ^ 4 + ((42972396919998376825115055224895615046608197 / 273051622135817229979271011762176000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 10 * ((3 : ℝ) - u) ^ 3 + ((361601371056928865086670957648252151578291 / 6826290553395430749481775294054400000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 11 * ((3 : ℝ) - u) ^ 2 + ((5559295728893093119584366095005271239 / 517143223742078087081952673792000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 12 * ((3 : ℝ) - u) ^ 1 + ((14152474106617424686393654094777513353 / 14221438652907147394753698529280000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 13 := by positivity
  have hid : ((771148285482747776355156576646767328535376612269 / 71578844433171671935686020107383865344000000000000) : ℝ) * ((3 : ℝ) - u) ^ 13 + ((9914782604822392540471850815670248149090635820979 / 35789422216585835967843010053691932672000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 1 * ((3 : ℝ) - u) ^ 12 + ((5393083170761990494937177274286291280119790530937 / 1789471110829291798392150502684596633600000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 2 * ((3 : ℝ) - u) ^ 11 + ((27181291338740489065332288310294857344321904293097 / 1491225925691076498660125418903830528000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 3 * ((3 : ℝ) - u) ^ 10 + ((20817677650936138244287022696681508063278183511759 / 298245185138215299732025083780766105600000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 4 * ((3 : ℝ) - u) ^ 9 + ((7981443382915381951697431801020619514104565746109 / 43859586049737544078238982908936192000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 5 * ((3 : ℝ) - u) ^ 8 + ((3137790784400518326843543857465173829120489860507 / 9320162035569228116625783868148940800000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 6 * ((3 : ℝ) - u) ^ 7 + ((101191624244521099710585004434507258563946213699 / 224042356624260291265042881445888000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 7 * ((3 : ℝ) - u) ^ 6 + ((644143322714780490898016888158009002372222502321 / 1456275318057691893222778729398272000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 8 * ((3 : ℝ) - u) ^ 5 + ((6855370680552271991212964413629150010808446939 / 21844129770865378398341680940974080000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 9 * ((3 : ℝ) - u) ^ 4 + ((42972396919998376825115055224895615046608197 / 273051622135817229979271011762176000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 10 * ((3 : ℝ) - u) ^ 3 + ((361601371056928865086670957648252151578291 / 6826290553395430749481775294054400000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 11 * ((3 : ℝ) - u) ^ 2 + ((5559295728893093119584366095005271239 / 517143223742078087081952673792000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 12 * ((3 : ℝ) - u) ^ 1 + ((14152474106617424686393654094777513353 / 14221438652907147394753698529280000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 13 = ((3 : ℝ) - ((23 / 8) : ℝ)) ^ 13 * ((u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < ((3 : ℝ) - ((23 / 8) : ℝ)) ^ 13 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_log_half2 {u : ℝ} (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    0 ≤ (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  rcases le_total u ((11 / 4) : ℝ) with h | h
  · exact low_log_half2_p0 hu1 h
  rcases le_total u ((45 / 16) : ℝ) with h | h
  · exact low_log_half2_p1 (by linarith) h
  rcases le_total u ((91 / 32) : ℝ) with h | h
  · exact low_log_half2_p2 (by linarith) h
  rcases le_total u ((23 / 8) : ℝ) with h | h
  · exact low_log_half2_p3 (by linarith) h
  exact low_log_half2_p4 (by linarith) hu2

-- low chain panels
private lemma low_chain_0 {u : ℝ} (hu1 : (3 : ℝ) ≤ u) (hu2 : u ≤ ((301 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((4233 / 2500) : ℝ) + (u - (3 : ℝ)) * ((1009950331 / 2000000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1289141151 / 1000000000000) : ℝ) * (((301 / 100) : ℝ) - u) ^ 8 + ((262035256819 / 25000000000000) : ℝ) * (u - (3 : ℝ)) ^ 1 * (((301 / 100) : ℝ) - u) ^ 7 + ((186360846451667 / 5000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 2 * (((301 / 100) : ℝ) - u) ^ 6 + ((37857740095523171 / 500000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 3 * (((301 / 100) : ℝ) - u) ^ 5 + ((1922086791142826879 / 20000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 4 * (((301 / 100) : ℝ) - u) ^ 4 + ((780484870230361000969 / 10000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 5 * (((301 / 100) : ℝ) - u) ^ 3 + ((9901337445443538063053 / 250000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 6 * (((301 / 100) : ℝ) - u) ^ 2 + ((574073440422706368827963 / 50000000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 7 * (((301 / 100) : ℝ) - u) ^ 1 + ((14558465150476722321076831 / 10000000000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 8 := by positivity
  have hid : ((1289141151 / 1000000000000) : ℝ) * (((301 / 100) : ℝ) - u) ^ 8 + ((262035256819 / 25000000000000) : ℝ) * (u - (3 : ℝ)) ^ 1 * (((301 / 100) : ℝ) - u) ^ 7 + ((186360846451667 / 5000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 2 * (((301 / 100) : ℝ) - u) ^ 6 + ((37857740095523171 / 500000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 3 * (((301 / 100) : ℝ) - u) ^ 5 + ((1922086791142826879 / 20000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 4 * (((301 / 100) : ℝ) - u) ^ 4 + ((780484870230361000969 / 10000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 5 * (((301 / 100) : ℝ) - u) ^ 3 + ((9901337445443538063053 / 250000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 6 * (((301 / 100) : ℝ) - u) ^ 2 + ((574073440422706368827963 / 50000000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 7 * (((301 / 100) : ℝ) - u) ^ 1 + ((14558465150476722321076831 / 10000000000000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 8 = (((301 / 100) : ℝ) - (3 : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((4233 / 2500) : ℝ) + (u - (3 : ℝ)) * ((1009950331 / 2000000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((301 / 100) : ℝ) - (3 : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_1 {u : ℝ} (hu1 : ((301 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((151 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((212281219 / 125000000) : ℝ) + (u - ((301 / 100) : ℝ)) * ((254950657 / 502500000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((14558461700476722321076831 / 10000000000000000000000000000) : ℝ) * (((151 / 50) : ℝ) - u) ^ 8 + ((2961780077236292869712371987 / 251250000000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 1 * (((151 / 50) : ℝ) - u) ^ 7 + ((655642114595694332364454399 / 15703125000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 2 * (((151 / 50) : ℝ) - u) ^ 6 + ((1769005007449718921235890203 / 20937500000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 3 * (((151 / 50) : ℝ) - u) ^ 5 + ((1342190043086738077511511667 / 12562500000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 4 * (((151 / 50) : ℝ) - u) ^ 4 + ((1357595758139768523709547309 / 15703125000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 5 * (((151 / 50) : ℝ) - u) ^ 3 + ((57207231390624003073392607 / 1308593750000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 6 * (((151 / 50) : ℝ) - u) ^ 2 + ((49583073837110598408926287 / 3925781250000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 7 * (((151 / 50) : ℝ) - u) ^ 1 + ((12532642186066788578541731 / 7851562500000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((14558461700476722321076831 / 10000000000000000000000000000) : ℝ) * (((151 / 50) : ℝ) - u) ^ 8 + ((2961780077236292869712371987 / 251250000000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 1 * (((151 / 50) : ℝ) - u) ^ 7 + ((655642114595694332364454399 / 15703125000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 2 * (((151 / 50) : ℝ) - u) ^ 6 + ((1769005007449718921235890203 / 20937500000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 3 * (((151 / 50) : ℝ) - u) ^ 5 + ((1342190043086738077511511667 / 12562500000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 4 * (((151 / 50) : ℝ) - u) ^ 4 + ((1357595758139768523709547309 / 15703125000000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 5 * (((151 / 50) : ℝ) - u) ^ 3 + ((57207231390624003073392607 / 1308593750000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 6 * (((151 / 50) : ℝ) - u) ^ 2 + ((49583073837110598408926287 / 3925781250000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 7 * (((151 / 50) : ℝ) - u) ^ 1 + ((12532642186066788578541731 / 7851562500000000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 8 = (((151 / 50) : ℝ) - ((301 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((212281219 / 125000000) : ℝ) + (u - ((301 / 100) : ℝ)) * ((254950657 / 502500000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((151 / 50) : ℝ) - ((301 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_2 {u : ℝ} (hu1 : ((151 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((303 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1703323397 / 1000000000) : ℝ) + (u - ((151 / 50) : ℝ)) * ((1029558803 / 2020000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((62351450358230291435531 / 39062500000000000000000000) : ℝ) * (((303 / 100) : ℝ) - u) ^ 8 + ((25419367493075859985871461 / 1972656250000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 1 * (((303 / 100) : ℝ) - u) ^ 7 + ((89769198558527312717652839 / 1972656250000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 2 * (((303 / 100) : ℝ) - u) ^ 6 + ((724554821220884447279342343 / 7890625000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 3 * (((303 / 100) : ℝ) - u) ^ 5 + ((730947299741556299812280927 / 6312500000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 4 * (((303 / 100) : ℝ) - u) ^ 4 + ((2949329314094589860459663787 / 31562500000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 5 * (((303 / 100) : ℝ) - u) ^ 3 + ((743711204798849886711916067 / 15781250000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 6 * (((303 / 100) : ℝ) - u) ^ 2 + ((1714480499339178432771149769 / 126250000000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 7 * (((303 / 100) : ℝ) - u) ^ 1 + ((1729041490264564265546554891 / 1010000000000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((62351450358230291435531 / 39062500000000000000000000) : ℝ) * (((303 / 100) : ℝ) - u) ^ 8 + ((25419367493075859985871461 / 1972656250000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 1 * (((303 / 100) : ℝ) - u) ^ 7 + ((89769198558527312717652839 / 1972656250000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 2 * (((303 / 100) : ℝ) - u) ^ 6 + ((724554821220884447279342343 / 7890625000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 3 * (((303 / 100) : ℝ) - u) ^ 5 + ((730947299741556299812280927 / 6312500000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 4 * (((303 / 100) : ℝ) - u) ^ 4 + ((2949329314094589860459663787 / 31562500000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 5 * (((303 / 100) : ℝ) - u) ^ 3 + ((743711204798849886711916067 / 15781250000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 6 * (((303 / 100) : ℝ) - u) ^ 2 + ((1714480499339178432771149769 / 126250000000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 7 * (((303 / 100) : ℝ) - u) ^ 1 + ((1729041490264564265546554891 / 1010000000000000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 8 = (((303 / 100) : ℝ) - ((151 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1703323397 / 1000000000) : ℝ) + (u - ((151 / 50) : ℝ)) * ((1029558803 / 2020000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((303 / 100) : ℝ) - ((151 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_3 {u : ℝ} (hu1 : ((303 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((76 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1708420223 / 1000000000) : ℝ) + (u - ((303 / 100) : ℝ)) * ((74230051 / 145000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((17119220250144200648975791 / 10000000000000000000000000000) : ℝ) * (((76 / 25) : ℝ) - u) ^ 8 + ((499823072043401513379572677 / 36250000000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 1 * (((76 / 25) : ℝ) - u) ^ 7 + ((440288106311051539168264869 / 9062500000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 2 * (((76 / 25) : ℝ) - u) ^ 6 + ((443229705140859363625912917 / 4531250000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 3 * (((76 / 25) : ℝ) - u) ^ 5 + ((6971417449137467246365429 / 56640625000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 4 * (((76 / 25) : ℝ) - u) ^ 4 + ((14034745907515408825487369 / 141601562500000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 5 * (((76 / 25) : ℝ) - u) ^ 3 + ((1765835490639416796539349 / 35400390625000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 6 * (((76 / 25) : ℝ) - u) ^ 2 + ((253904846890059847436651 / 17700195312500000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 7 * (((76 / 25) : ℝ) - u) ^ 1 + ((1996474713480923163981 / 1106262207031250000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((17119220250144200648975791 / 10000000000000000000000000000) : ℝ) * (((76 / 25) : ℝ) - u) ^ 8 + ((499823072043401513379572677 / 36250000000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 1 * (((76 / 25) : ℝ) - u) ^ 7 + ((440288106311051539168264869 / 9062500000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 2 * (((76 / 25) : ℝ) - u) ^ 6 + ((443229705140859363625912917 / 4531250000000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 3 * (((76 / 25) : ℝ) - u) ^ 5 + ((6971417449137467246365429 / 56640625000000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 4 * (((76 / 25) : ℝ) - u) ^ 4 + ((14034745907515408825487369 / 141601562500000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 5 * (((76 / 25) : ℝ) - u) ^ 3 + ((1765835490639416796539349 / 35400390625000000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 6 * (((76 / 25) : ℝ) - u) ^ 2 + ((253904846890059847436651 / 17700195312500000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 7 * (((76 / 25) : ℝ) - u) ^ 1 + ((1996474713480923163981 / 1106262207031250000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 8 = (((76 / 25) : ℝ) - ((303 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1708420223 / 1000000000) : ℝ) + (u - ((303 / 100) : ℝ)) * ((74230051 / 145000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((76 / 25) : ℝ) - ((303 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_4 {u : ℝ} (hu1 : ((76 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((61 / 20) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1713539537 / 1000000000) : ℝ) + (u - ((76 / 25) : ℝ)) * ((209758033 / 408000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((68843950375621811689 / 38146972656250000000000) : ℝ) * (((61 / 20) : ℝ) - u) ^ 8 + ((90325059293744367889943 / 6225585937500000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 1 * (((61 / 20) : ℝ) - u) ^ 7 + ((127075071285606679131479 / 2490234375000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 2 * (((61 / 20) : ℝ) - u) ^ 6 + ((68104473325389350761951 / 664062500000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 3 * (((61 / 20) : ℝ) - u) ^ 5 + ((20530836288262573047631 / 159375000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 4 * (((61 / 20) : ℝ) - u) ^ 4 + ((264070723994579810370961 / 2550000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 5 * (((61 / 20) : ℝ) - u) ^ 3 + ((17689975386024835159973 / 340000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 6 * (((61 / 20) : ℝ) - u) ^ 2 + ((12188883064105782954169 / 816000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 7 * (((61 / 20) : ℝ) - u) ^ 1 + ((2449533003684567809101 / 1305600000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((68843950375621811689 / 38146972656250000000000) : ℝ) * (((61 / 20) : ℝ) - u) ^ 8 + ((90325059293744367889943 / 6225585937500000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 1 * (((61 / 20) : ℝ) - u) ^ 7 + ((127075071285606679131479 / 2490234375000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 2 * (((61 / 20) : ℝ) - u) ^ 6 + ((68104473325389350761951 / 664062500000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 3 * (((61 / 20) : ℝ) - u) ^ 5 + ((20530836288262573047631 / 159375000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 4 * (((61 / 20) : ℝ) - u) ^ 4 + ((264070723994579810370961 / 2550000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 5 * (((61 / 20) : ℝ) - u) ^ 3 + ((17689975386024835159973 / 340000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 6 * (((61 / 20) : ℝ) - u) ^ 2 + ((12188883064105782954169 / 816000000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 7 * (((61 / 20) : ℝ) - u) ^ 1 + ((2449533003684567809101 / 1305600000000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 8 = (((61 / 20) : ℝ) - ((76 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1713539537 / 1000000000) : ℝ) + (u - ((76 / 25) : ℝ)) * ((209758033 / 408000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((61 / 20) : ℝ) - ((76 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_5 {u : ℝ} (hu1 : ((61 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((153 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((859340333 / 500000000) : ℝ) + (u - ((61 / 20) : ℝ)) * ((1058268909 / 2050000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((48030039946756231551 / 25600000000000000000000) : ℝ) * (((153 / 50) : ℝ) - u) ^ 8 + ((9879533899637954913931 / 656000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 1 * (((153 / 50) : ℝ) - u) ^ 7 + ((43369569464442009219809 / 820000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 2 * (((153 / 50) : ℝ) - u) ^ 6 + ((435168306749872573425313 / 4100000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 3 * (((153 / 50) : ℝ) - u) ^ 5 + ((545810083315997892807327 / 4100000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 4 * (((153 / 50) : ℝ) - u) ^ 4 + ((2738347452511455508987557 / 25625000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 5 * (((153 / 50) : ℝ) - u) ^ 3 + ((214663817301477849880783 / 4003906250000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 6 * (((153 / 50) : ℝ) - u) ^ 2 + ((2461698619079606714757839 / 160156250000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 7 * (((153 / 50) : ℝ) - u) ^ 1 + ((3087687512787760085580331 / 1601562500000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 8 := by positivity
  have hid : ((48030039946756231551 / 25600000000000000000000) : ℝ) * (((153 / 50) : ℝ) - u) ^ 8 + ((9879533899637954913931 / 656000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 1 * (((153 / 50) : ℝ) - u) ^ 7 + ((43369569464442009219809 / 820000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 2 * (((153 / 50) : ℝ) - u) ^ 6 + ((435168306749872573425313 / 4100000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 3 * (((153 / 50) : ℝ) - u) ^ 5 + ((545810083315997892807327 / 4100000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 4 * (((153 / 50) : ℝ) - u) ^ 4 + ((2738347452511455508987557 / 25625000000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 5 * (((153 / 50) : ℝ) - u) ^ 3 + ((214663817301477849880783 / 4003906250000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 6 * (((153 / 50) : ℝ) - u) ^ 2 + ((2461698619079606714757839 / 160156250000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 7 * (((153 / 50) : ℝ) - u) ^ 1 + ((3087687512787760085580331 / 1601562500000000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 8 = (((153 / 50) : ℝ) - ((61 / 20) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((859340333 / 500000000) : ℝ) + (u - ((61 / 20) : ℝ)) * ((1058268909 / 2050000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((153 / 50) : ℝ) - ((61 / 20) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_6 {u : ℝ} (hu1 : ((153 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((307 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((861921477 / 500000000) : ℝ) + (u - ((153 / 50) : ℝ)) * ((1067658649 / 2060000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((75309426569518538672691 / 39062500000000000000000000) : ℝ) * (((307 / 100) : ℝ) - u) ^ 8 + ((31092357747574877497997699 / 2011718750000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 1 * (((307 / 100) : ℝ) - u) ^ 7 + ((54526332487552760277651949 / 1005859375000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 2 * (((307 / 100) : ℝ) - u) ^ 6 + ((874276641534195796103525873 / 8046875000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 3 * (((307 / 100) : ℝ) - u) ^ 5 + ((876153161759909070010833481 / 6437500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 4 * (((307 / 100) : ℝ) - u) ^ 4 + ((3512208206594689075029960653 / 32187500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 5 * (((307 / 100) : ℝ) - u) ^ 3 + ((1759948947705517999808139133 / 32187500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 6 * (((307 / 100) : ℝ) - u) ^ 2 + ((2015820759876977576127892319 / 128750000000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 7 * (((307 / 100) : ℝ) - u) ^ 1 + ((2020330337980150572263327593 / 1030000000000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((75309426569518538672691 / 39062500000000000000000000) : ℝ) * (((307 / 100) : ℝ) - u) ^ 8 + ((31092357747574877497997699 / 2011718750000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 1 * (((307 / 100) : ℝ) - u) ^ 7 + ((54526332487552760277651949 / 1005859375000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 2 * (((307 / 100) : ℝ) - u) ^ 6 + ((874276641534195796103525873 / 8046875000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 3 * (((307 / 100) : ℝ) - u) ^ 5 + ((876153161759909070010833481 / 6437500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 4 * (((307 / 100) : ℝ) - u) ^ 4 + ((3512208206594689075029960653 / 32187500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 5 * (((307 / 100) : ℝ) - u) ^ 3 + ((1759948947705517999808139133 / 32187500000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 6 * (((307 / 100) : ℝ) - u) ^ 2 + ((2015820759876977576127892319 / 128750000000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 7 * (((307 / 100) : ℝ) - u) ^ 1 + ((2020330337980150572263327593 / 1030000000000000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 8 = (((307 / 100) : ℝ) - ((153 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((861921477 / 500000000) : ℝ) + (u - ((153 / 50) : ℝ)) * ((1067658649 / 2060000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((307 / 100) : ℝ) - ((153 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_7 {u : ℝ} (hu1 : ((307 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((77 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1729025763 / 1000000000) : ℝ) + (u - ((307 / 100) : ℝ)) * ((59831169 / 115000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((19614857407574277400614831 / 10000000000000000000000000000) : ℝ) * (((77 / 25) : ℝ) - u) ^ 8 + ((451576549095062544399723747 / 28750000000000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 1 * (((77 / 25) : ℝ) - u) ^ 7 + ((12360046629153091682187421 / 224609375000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 2 * (((77 / 25) : ℝ) - u) ^ 6 + ((395925551906151379710566993 / 3593750000000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 3 * (((77 / 25) : ℝ) - u) ^ 5 + ((24771385467210426853315287 / 179687500000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 4 * (((77 / 25) : ℝ) - u) ^ 4 + ((12399120082961925573146739 / 112304687500000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 5 * (((77 / 25) : ℝ) - u) ^ 3 + ((1551621395898611163072527 / 28076171875000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 6 * (((77 / 25) : ℝ) - u) ^ 2 + ((27739422958530259826523 / 1754760742187500000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 7 * (((77 / 25) : ℝ) - u) ^ 1 + ((6943083935897017281353 / 3509521484375000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((19614857407574277400614831 / 10000000000000000000000000000) : ℝ) * (((77 / 25) : ℝ) - u) ^ 8 + ((451576549095062544399723747 / 28750000000000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 1 * (((77 / 25) : ℝ) - u) ^ 7 + ((12360046629153091682187421 / 224609375000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 2 * (((77 / 25) : ℝ) - u) ^ 6 + ((395925551906151379710566993 / 3593750000000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 3 * (((77 / 25) : ℝ) - u) ^ 5 + ((24771385467210426853315287 / 179687500000000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 4 * (((77 / 25) : ℝ) - u) ^ 4 + ((12399120082961925573146739 / 112304687500000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 5 * (((77 / 25) : ℝ) - u) ^ 3 + ((1551621395898611163072527 / 28076171875000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 6 * (((77 / 25) : ℝ) - u) ^ 2 + ((27739422958530259826523 / 1754760742187500000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 7 * (((77 / 25) : ℝ) - u) ^ 1 + ((6943083935897017281353 / 3509521484375000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 8 = (((77 / 25) : ℝ) - ((307 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1729025763 / 1000000000) : ℝ) + (u - ((307 / 100) : ℝ)) * ((59831169 / 115000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((77 / 25) : ℝ) - ((307 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_8 {u : ℝ} (hu1 : ((77 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((309 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((867114237 / 500000000) : ℝ) + (u - ((77 / 25) : ℝ)) * ((1086177697 / 2080000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((301873115090376430711 / 152587890625000000000000) : ℝ) * (((309 / 100) : ℝ) - u) ^ 8 + ((62787459534396950761599 / 3967285156250000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 1 * (((309 / 100) : ℝ) - u) ^ 7 + ((879026474967503721869353 / 15869140625000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 2 * (((309 / 100) : ℝ) - u) ^ 6 + ((7032493775289769517293727 / 63476562500000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 3 * (((309 / 100) : ℝ) - u) ^ 5 + ((14066100030168125641414717 / 101562500000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 4 * (((309 / 100) : ℝ) - u) ^ 4 + ((225084450220194338323664181 / 2031250000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 5 * (((309 / 100) : ℝ) - u) ^ 3 + ((56280155341612547987087847 / 1015625000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 6 * (((309 / 100) : ℝ) - u) ^ 2 + ((257333009131064017477959631 / 16250000000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 7 * (((309 / 100) : ℝ) - u) ^ 1 + ((257396573564801631591857363 / 130000000000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((301873115090376430711 / 152587890625000000000000) : ℝ) * (((309 / 100) : ℝ) - u) ^ 8 + ((62787459534396950761599 / 3967285156250000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 1 * (((309 / 100) : ℝ) - u) ^ 7 + ((879026474967503721869353 / 15869140625000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 2 * (((309 / 100) : ℝ) - u) ^ 6 + ((7032493775289769517293727 / 63476562500000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 3 * (((309 / 100) : ℝ) - u) ^ 5 + ((14066100030168125641414717 / 101562500000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 4 * (((309 / 100) : ℝ) - u) ^ 4 + ((225084450220194338323664181 / 2031250000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 5 * (((309 / 100) : ℝ) - u) ^ 3 + ((56280155341612547987087847 / 1015625000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 6 * (((309 / 100) : ℝ) - u) ^ 2 + ((257333009131064017477959631 / 16250000000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 7 * (((309 / 100) : ℝ) - u) ^ 1 + ((257396573564801631591857363 / 130000000000000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 8 = (((309 / 100) : ℝ) - ((77 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((867114237 / 500000000) : ℝ) + (u - ((77 / 25) : ℝ)) * ((1086177697 / 2080000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((309 / 100) : ℝ) - ((77 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_9 {u : ℝ} (hu1 : ((309 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((31 / 10) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1739450483 / 1000000000) : ℝ) + (u - ((309 / 100) : ℝ)) * ((54765509 / 104500000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((19799728014600125507065951 / 10000000000000000000000000000) : ℝ) * (((31 / 10) : ℝ) - u) ^ 8 + ((826855396402274266961581767 / 52250000000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 1 * (((31 / 10) : ℝ) - u) ^ 7 + ((72285358644020382448494817 / 1306250000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 2 * (((31 / 10) : ℝ) - u) ^ 6 + ((57779300295739603424112909 / 522500000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 3 * (((31 / 10) : ℝ) - u) ^ 5 + ((2886649296239981386917523 / 20900000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 4 * (((31 / 10) : ℝ) - u) ^ 4 + ((576894112454820654225849 / 5225000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 5 * (((31 / 10) : ℝ) - u) ^ 3 + ((14412160776444401769039 / 261250000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 6 * (((31 / 10) : ℝ) - u) ^ 2 + ((823010682222409491027 / 52250000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 7 * (((31 / 10) : ℝ) - u) ^ 1 + ((41125564888366325419 / 20900000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((19799728014600125507065951 / 10000000000000000000000000000) : ℝ) * (((31 / 10) : ℝ) - u) ^ 8 + ((826855396402274266961581767 / 52250000000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 1 * (((31 / 10) : ℝ) - u) ^ 7 + ((72285358644020382448494817 / 1306250000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 2 * (((31 / 10) : ℝ) - u) ^ 6 + ((57779300295739603424112909 / 522500000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 3 * (((31 / 10) : ℝ) - u) ^ 5 + ((2886649296239981386917523 / 20900000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 4 * (((31 / 10) : ℝ) - u) ^ 4 + ((576894112454820654225849 / 5225000000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 5 * (((31 / 10) : ℝ) - u) ^ 3 + ((14412160776444401769039 / 261250000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 6 * (((31 / 10) : ℝ) - u) ^ 2 + ((823010682222409491027 / 52250000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 7 * (((31 / 10) : ℝ) - u) ^ 1 + ((41125564888366325419 / 20900000000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 8 = (((31 / 10) : ℝ) - ((309 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1739450483 / 1000000000) : ℝ) + (u - ((309 / 100) : ℝ)) * ((54765509 / 104500000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((31 / 10) : ℝ) - ((309 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_10 {u : ℝ} (hu1 : ((31 / 10) : ℝ) ≤ u) (hu2 : u ≤ ((311 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((872345601 / 500000000) : ℝ) + (u - ((31 / 10) : ℝ)) * ((69022501 / 131250000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((196772994202709691 / 100000000000000000000) : ℝ) * (((311 / 100) : ℝ) - u) ^ 8 + ((82499252243813942777 / 5250000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 1 * (((311 / 100) : ℝ) - u) ^ 7 + ((205895161941463057183 / 3750000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 2 * (((311 / 100) : ℝ) - u) ^ 6 + ((2740706313208729629879 / 25000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 3 * (((311 / 100) : ℝ) - u) ^ 5 + ((41044359736469452395121 / 300000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 4 * (((311 / 100) : ℝ) - u) ^ 4 + ((819607475098098356485297 / 7500000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 5 * (((311 / 100) : ℝ) - u) ^ 3 + ((170494510706498678151449 / 3125000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 6 * (((311 / 100) : ℝ) - u) ^ 2 + ((11674094731179226012818251 / 750000000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 7 * (((311 / 100) : ℝ) - u) ^ 1 + ((408023656629874247311642331 / 210000000000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 8 := by positivity
  have hid : ((196772994202709691 / 100000000000000000000) : ℝ) * (((311 / 100) : ℝ) - u) ^ 8 + ((82499252243813942777 / 5250000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 1 * (((311 / 100) : ℝ) - u) ^ 7 + ((205895161941463057183 / 3750000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 2 * (((311 / 100) : ℝ) - u) ^ 6 + ((2740706313208729629879 / 25000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 3 * (((311 / 100) : ℝ) - u) ^ 5 + ((41044359736469452395121 / 300000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 4 * (((311 / 100) : ℝ) - u) ^ 4 + ((819607475098098356485297 / 7500000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 5 * (((311 / 100) : ℝ) - u) ^ 3 + ((170494510706498678151449 / 3125000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 6 * (((311 / 100) : ℝ) - u) ^ 2 + ((11674094731179226012818251 / 750000000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 7 * (((311 / 100) : ℝ) - u) ^ 1 + ((408023656629874247311642331 / 210000000000000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 8 = (((311 / 100) : ℝ) - ((31 / 10) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((872345601 / 500000000) : ℝ) + (u - ((31 / 10) : ℝ)) * ((69022501 / 131250000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((311 / 100) : ℝ) - ((31 / 10) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_11 {u : ℝ} (hu1 : ((311 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((78 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((87497503 / 50000000) : ℝ) + (u - ((311 / 100) : ℝ)) * ((556664343 / 1055000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((19429690125232107014840111 / 10000000000000000000000000000) : ℝ) * (((78 / 25) : ℝ) - u) ^ 8 + ((4089303634216588012421441907 / 263750000000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 1 * (((78 / 25) : ℝ) - u) ^ 7 + ((3569284511806269122011198601 / 65937500000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 2 * (((78 / 25) : ℝ) - u) ^ 6 + ((3560641985891705303844277467 / 32968750000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 3 * (((78 / 25) : ℝ) - u) ^ 5 + ((111006781702914888068308127 / 824218750000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 4 * (((78 / 25) : ℝ) - u) ^ 4 + ((110750420972490530117340659 / 1030273437500000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 5 * (((78 / 25) : ℝ) - u) ^ 3 + ((13812637462231664692278041 / 257568359375000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 6 * (((78 / 25) : ℝ) - u) ^ 2 + ((1968909580126403889550421 / 128784179687500000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 7 * (((78 / 25) : ℝ) - u) ^ 1 + ((30698674308509454811313 / 16098022460937500000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((19429690125232107014840111 / 10000000000000000000000000000) : ℝ) * (((78 / 25) : ℝ) - u) ^ 8 + ((4089303634216588012421441907 / 263750000000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 1 * (((78 / 25) : ℝ) - u) ^ 7 + ((3569284511806269122011198601 / 65937500000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 2 * (((78 / 25) : ℝ) - u) ^ 6 + ((3560641985891705303844277467 / 32968750000000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 3 * (((78 / 25) : ℝ) - u) ^ 5 + ((111006781702914888068308127 / 824218750000000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 4 * (((78 / 25) : ℝ) - u) ^ 4 + ((110750420972490530117340659 / 1030273437500000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 5 * (((78 / 25) : ℝ) - u) ^ 3 + ((13812637462231664692278041 / 257568359375000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 6 * (((78 / 25) : ℝ) - u) ^ 2 + ((1968909580126403889550421 / 128784179687500000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 7 * (((78 / 25) : ℝ) - u) ^ 1 + ((30698674308509454811313 / 16098022460937500000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 8 = (((78 / 25) : ℝ) - ((311 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((87497503 / 50000000) : ℝ) + (u - ((311 / 100) : ℝ)) * ((556664343 / 1055000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((78 / 25) : ℝ) - ((311 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_12 {u : ℝ} (hu1 : ((78 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((313 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((3510453 / 2000000) : ℝ) + (u - ((78 / 25) : ℝ)) * ((1122217633 / 2120000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((145491291749961500883 / 76293945312500000000000) : ℝ) * (((313 / 100) : ℝ) - u) ^ 8 + ((491901660888919370838389 / 32348632812500000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 1 * (((313 / 100) : ℝ) - u) ^ 7 + ((3432306456326842365407227 / 64697265625000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 2 * (((313 / 100) : ℝ) - u) ^ 6 + ((27372267257454957162946459 / 258789062500000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 3 * (((313 / 100) : ℝ) - u) ^ 5 + ((27287969006671417986468641 / 207031250000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 4 * (((313 / 100) : ℝ) - u) ^ 4 + ((870578744492433292471822163 / 8281250000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 5 * (((313 / 100) : ℝ) - u) ^ 3 + ((868004674891965922396444787 / 16562500000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 6 * (((313 / 100) : ℝ) - u) ^ 2 + ((989135660872267351757242747 / 66250000000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 7 * (((313 / 100) : ℝ) - u) ^ 1 + ((986339112525143449861101803 / 530000000000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((145491291749961500883 / 76293945312500000000000) : ℝ) * (((313 / 100) : ℝ) - u) ^ 8 + ((491901660888919370838389 / 32348632812500000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 1 * (((313 / 100) : ℝ) - u) ^ 7 + ((3432306456326842365407227 / 64697265625000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 2 * (((313 / 100) : ℝ) - u) ^ 6 + ((27372267257454957162946459 / 258789062500000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 3 * (((313 / 100) : ℝ) - u) ^ 5 + ((27287969006671417986468641 / 207031250000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 4 * (((313 / 100) : ℝ) - u) ^ 4 + ((870578744492433292471822163 / 8281250000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 5 * (((313 / 100) : ℝ) - u) ^ 3 + ((868004674891965922396444787 / 16562500000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 6 * (((313 / 100) : ℝ) - u) ^ 2 + ((989135660872267351757242747 / 66250000000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 7 * (((313 / 100) : ℝ) - u) ^ 1 + ((986339112525143449861101803 / 530000000000000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 8 = (((313 / 100) : ℝ) - ((78 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((3510453 / 2000000) : ℝ) + (u - ((78 / 25) : ℝ)) * ((1122217633 / 2120000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((313 / 100) : ℝ) - ((78 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_13 {u : ℝ} (hu1 : ((313 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((157 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((88025999 / 50000000) : ℝ) + (u - ((313 / 100) : ℝ)) * ((377009421 / 710000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((18610165943870631129454751 / 10000000000000000000000000000) : ℝ) * (((157 / 50) : ℝ) - u) ^ 8 + ((1316109983114658262368155113 / 88750000000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 1 * (((157 / 50) : ℝ) - u) ^ 7 + ((1147121636085328601301067081 / 22187500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 2 * (((157 / 50) : ℝ) - u) ^ 6 + ((2285467918538080774389782411 / 22187500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 3 * (((157 / 50) : ℝ) - u) ^ 5 + ((569217194404567237484342377 / 4437500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 4 * (((157 / 50) : ℝ) - u) ^ 4 + ((567112047650691935476967431 / 5546875000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 5 * (((157 / 50) : ℝ) - u) ^ 3 + ((35315757370724828833339223 / 693359375000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 6 * (((157 / 50) : ℝ) - u) ^ 2 + ((20108499180253057717582693 / 1386718750000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 7 * (((157 / 50) : ℝ) - u) ^ 1 + ((5009555268029963513374101 / 2773437500000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((18610165943870631129454751 / 10000000000000000000000000000) : ℝ) * (((157 / 50) : ℝ) - u) ^ 8 + ((1316109983114658262368155113 / 88750000000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 1 * (((157 / 50) : ℝ) - u) ^ 7 + ((1147121636085328601301067081 / 22187500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 2 * (((157 / 50) : ℝ) - u) ^ 6 + ((2285467918538080774389782411 / 22187500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 3 * (((157 / 50) : ℝ) - u) ^ 5 + ((569217194404567237484342377 / 4437500000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 4 * (((157 / 50) : ℝ) - u) ^ 4 + ((567112047650691935476967431 / 5546875000000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 5 * (((157 / 50) : ℝ) - u) ^ 3 + ((35315757370724828833339223 / 693359375000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 6 * (((157 / 50) : ℝ) - u) ^ 2 + ((20108499180253057717582693 / 1386718750000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 7 * (((157 / 50) : ℝ) - u) ^ 1 + ((5009555268029963513374101 / 2773437500000000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 8 = (((157 / 50) : ℝ) - ((313 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((88025999 / 50000000) : ℝ) + (u - ((313 / 100) : ℝ)) * ((377009421 / 710000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((157 / 50) : ℝ) - ((313 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_14 {u : ℝ} (hu1 : ((157 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((63 / 20) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((441457493 / 250000000) : ℝ) + (u - ((157 / 50) : ℝ)) * ((1139761943 / 2140000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((70557110399189626948931 / 39062500000000000000000000) : ℝ) * (((63 / 20) : ℝ) - u) ^ 8 + ((6011819343552182300470091 / 417968750000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 1 * (((63 / 20) : ℝ) - u) ^ 7 + ((65454911124336453842723 / 1306152343750000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 2 * (((63 / 20) : ℝ) - u) ^ 6 + ((6672493803350557529204937 / 66875000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 3 * (((63 / 20) : ℝ) - u) ^ 5 + ((1328595421563900600678269 / 10700000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 4 * (((63 / 20) : ℝ) - u) ^ 4 + ((1058246313757738693095237 / 10700000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 5 * (((63 / 20) : ℝ) - u) ^ 3 + ((105370998866316755920747 / 2140000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 6 * (((63 / 20) : ℝ) - u) ^ 2 + ((23983277700529555150791 / 1712000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 7 * (((63 / 20) : ℝ) - u) ^ 1 + ((4776788892282583157317 / 2739200000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((70557110399189626948931 / 39062500000000000000000000) : ℝ) * (((63 / 20) : ℝ) - u) ^ 8 + ((6011819343552182300470091 / 417968750000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 1 * (((63 / 20) : ℝ) - u) ^ 7 + ((65454911124336453842723 / 1306152343750000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 2 * (((63 / 20) : ℝ) - u) ^ 6 + ((6672493803350557529204937 / 66875000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 3 * (((63 / 20) : ℝ) - u) ^ 5 + ((1328595421563900600678269 / 10700000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 4 * (((63 / 20) : ℝ) - u) ^ 4 + ((1058246313757738693095237 / 10700000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 5 * (((63 / 20) : ℝ) - u) ^ 3 + ((105370998866316755920747 / 2140000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 6 * (((63 / 20) : ℝ) - u) ^ 2 + ((23983277700529555150791 / 1712000000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 7 * (((63 / 20) : ℝ) - u) ^ 1 + ((4776788892282583157317 / 2739200000000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 8 = (((63 / 20) : ℝ) - ((157 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((441457493 / 250000000) : ℝ) + (u - ((157 / 50) : ℝ)) * ((1139761943 / 2140000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((63 / 20) : ℝ) - ((157 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_15 {u : ℝ} (hu1 : ((63 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((79 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1771155963 / 1000000000) : ℝ) + (u - ((63 / 20) : ℝ)) * ((13353721 / 25000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((44642871172734422031 / 25600000000000000000000) : ℝ) * (((79 / 25) : ℝ) - u) ^ 8 + ((222038039640152116097 / 16000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 1 * (((79 / 25) : ℝ) - u) ^ 7 + ((483179767662502649753 / 10000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 2 * (((79 / 25) : ℝ) - u) ^ 6 + ((4806965499101732398547 / 50000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 3 * (((79 / 25) : ℝ) - u) ^ 5 + ((1494559471543364772579 / 12500000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 4 * (((79 / 25) : ℝ) - u) ^ 4 + ((3717716225516981918049 / 39062500000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 5 * (((79 / 25) : ℝ) - u) ^ 3 + ((2312123768949901172311 / 48828125000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 6 * (((79 / 25) : ℝ) - u) ^ 2 + ((205437926278712565497 / 15258789062500000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 7 * (((79 / 25) : ℝ) - u) ^ 1 + ((255571187802465336791 / 152587890625000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 8 := by positivity
  have hid : ((44642871172734422031 / 25600000000000000000000) : ℝ) * (((79 / 25) : ℝ) - u) ^ 8 + ((222038039640152116097 / 16000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 1 * (((79 / 25) : ℝ) - u) ^ 7 + ((483179767662502649753 / 10000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 2 * (((79 / 25) : ℝ) - u) ^ 6 + ((4806965499101732398547 / 50000000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 3 * (((79 / 25) : ℝ) - u) ^ 5 + ((1494559471543364772579 / 12500000000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 4 * (((79 / 25) : ℝ) - u) ^ 4 + ((3717716225516981918049 / 39062500000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 5 * (((79 / 25) : ℝ) - u) ^ 3 + ((2312123768949901172311 / 48828125000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 6 * (((79 / 25) : ℝ) - u) ^ 2 + ((205437926278712565497 / 15258789062500000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 7 * (((79 / 25) : ℝ) - u) ^ 1 + ((255571187802465336791 / 152587890625000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 8 = (((79 / 25) : ℝ) - ((63 / 20) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1771155963 / 1000000000) : ℝ) + (u - ((63 / 20) : ℝ)) * ((13353721 / 25000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((79 / 25) : ℝ) - ((63 / 20) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_16 {u : ℝ} (hu1 : ((79 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((317 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((444124363 / 250000000) : ℝ) + (u - ((79 / 25) : ℝ)) * ((925603 / 1728000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((255571096249730961791 / 152587890625000000000000) : ℝ) * (((317 / 100) : ℝ) - u) ^ 8 + ((13719163035540780272693 / 1029968261718750000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 1 * (((317 / 100) : ℝ) - u) ^ 7 + ((1527555172379121582078517 / 32958984375000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 2 * (((317 / 100) : ℝ) - u) ^ 6 + ((4049925873668581147241419 / 43945312500000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 3 * (((317 / 100) : ℝ) - u) ^ 5 + ((24160780888378665674551793 / 210937500000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 4 * (((317 / 100) : ℝ) - u) ^ 4 + ((384393322324564017892409131 / 4218750000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 5 * (((317 / 100) : ℝ) - u) ^ 3 + ((63709288350827448141369887 / 1406250000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 6 * (((317 / 100) : ℝ) - u) ^ 2 + ((434468656205497883470175041 / 33750000000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 7 * (((317 / 100) : ℝ) - u) ^ 1 + ((432121949588114753385242117 / 270000000000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((255571096249730961791 / 152587890625000000000000) : ℝ) * (((317 / 100) : ℝ) - u) ^ 8 + ((13719163035540780272693 / 1029968261718750000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 1 * (((317 / 100) : ℝ) - u) ^ 7 + ((1527555172379121582078517 / 32958984375000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 2 * (((317 / 100) : ℝ) - u) ^ 6 + ((4049925873668581147241419 / 43945312500000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 3 * (((317 / 100) : ℝ) - u) ^ 5 + ((24160780888378665674551793 / 210937500000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 4 * (((317 / 100) : ℝ) - u) ^ 4 + ((384393322324564017892409131 / 4218750000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 5 * (((317 / 100) : ℝ) - u) ^ 3 + ((63709288350827448141369887 / 1406250000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 6 * (((317 / 100) : ℝ) - u) ^ 2 + ((434468656205497883470175041 / 33750000000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 7 * (((317 / 100) : ℝ) - u) ^ 1 + ((432121949588114753385242117 / 270000000000000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 8 = (((317 / 100) : ℝ) - ((79 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((444124363 / 250000000) : ℝ) + (u - ((79 / 25) : ℝ)) * ((925603 / 1728000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((317 / 100) : ℝ) - ((79 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_17 {u : ℝ} (hu1 : ((317 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((159 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1781853951 / 1000000000) : ℝ) + (u - ((317 / 100) : ℝ)) * ((1165514439 / 2170000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((16004515077337583458712671 / 10000000000000000000000000000) : ℝ) * (((159 / 50) : ℝ) - u) ^ 8 + ((3450176466086528231709892403 / 271250000000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 1 * (((159 / 50) : ℝ) - u) ^ 7 + ((53558774689825049722590633 / 1210937500000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 2 * (((159 / 50) : ℝ) - u) ^ 6 + ((851434585274155591567383287 / 9687500000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 3 * (((159 / 50) : ℝ) - u) ^ 5 + ((211506870470158525137380437 / 1937500000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 4 * (((159 / 50) : ℝ) - u) ^ 4 + ((210179966838544754012839723 / 2421875000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 5 * (((159 / 50) : ℝ) - u) ^ 3 + ((26109766000832281176532599 / 605468750000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 6 * (((159 / 50) : ℝ) - u) ^ 2 + ((7414340839739017600227081 / 605468750000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 7 * (((159 / 50) : ℝ) - u) ^ 1 + ((12896899990447758517876467 / 8476562500000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((16004515077337583458712671 / 10000000000000000000000000000) : ℝ) * (((159 / 50) : ℝ) - u) ^ 8 + ((3450176466086528231709892403 / 271250000000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 1 * (((159 / 50) : ℝ) - u) ^ 7 + ((53558774689825049722590633 / 1210937500000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 2 * (((159 / 50) : ℝ) - u) ^ 6 + ((851434585274155591567383287 / 9687500000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 3 * (((159 / 50) : ℝ) - u) ^ 5 + ((211506870470158525137380437 / 1937500000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 4 * (((159 / 50) : ℝ) - u) ^ 4 + ((210179966838544754012839723 / 2421875000000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 5 * (((159 / 50) : ℝ) - u) ^ 3 + ((26109766000832281176532599 / 605468750000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 6 * (((159 / 50) : ℝ) - u) ^ 2 + ((7414340839739017600227081 / 605468750000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 7 * (((159 / 50) : ℝ) - u) ^ 1 + ((12896899990447758517876467 / 8476562500000000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 8 = (((159 / 50) : ℝ) - ((317 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1781853951 / 1000000000) : ℝ) + (u - ((317 / 100) : ℝ)) * ((1165514439 / 2170000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((159 / 50) : ℝ) - ((317 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_18 {u : ℝ} (hu1 : ((159 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((319 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((893612493 / 500000000) : ℝ) + (u - ((159 / 50) : ℝ)) * ((293488327 / 545000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((59432690768192435566251 / 39062500000000000000000000) : ℝ) * (((319 / 100) : ℝ) - u) ^ 8 + ((25725580188437701606520813 / 2128906250000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 1 * (((319 / 100) : ℝ) - u) ^ 7 + ((89395956861236434447864739 / 2128906250000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 2 * (((319 / 100) : ℝ) - u) ^ 6 + ((710109173463720586416609071 / 8515625000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 3 * (((319 / 100) : ℝ) - u) ^ 5 + ((705141446006437837983863143 / 6812500000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 4 * (((319 / 100) : ℝ) - u) ^ 4 + ((2801060427201929677764150851 / 34062500000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 5 * (((319 / 100) : ℝ) - u) ^ 3 + ((695480779393327985665635377 / 17031250000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 6 * (((319 / 100) : ℝ) - u) ^ 2 + ((1578946460777801420927890433 / 136250000000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 7 * (((319 / 100) : ℝ) - u) ^ 1 + ((1568435658168756887712247939 / 1090000000000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((59432690768192435566251 / 39062500000000000000000000) : ℝ) * (((319 / 100) : ℝ) - u) ^ 8 + ((25725580188437701606520813 / 2128906250000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 1 * (((319 / 100) : ℝ) - u) ^ 7 + ((89395956861236434447864739 / 2128906250000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 2 * (((319 / 100) : ℝ) - u) ^ 6 + ((710109173463720586416609071 / 8515625000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 3 * (((319 / 100) : ℝ) - u) ^ 5 + ((705141446006437837983863143 / 6812500000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 4 * (((319 / 100) : ℝ) - u) ^ 4 + ((2801060427201929677764150851 / 34062500000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 5 * (((319 / 100) : ℝ) - u) ^ 3 + ((695480779393327985665635377 / 17031250000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 6 * (((319 / 100) : ℝ) - u) ^ 2 + ((1578946460777801420927890433 / 136250000000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 7 * (((319 / 100) : ℝ) - u) ^ 1 + ((1568435658168756887712247939 / 1090000000000000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 8 = (((319 / 100) : ℝ) - ((159 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((893612493 / 500000000) : ℝ) + (u - ((159 / 50) : ℝ)) * ((293488327 / 545000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((319 / 100) : ℝ) - ((159 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_19 {u : ℝ} (hu1 : ((319 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((16 / 5) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1792610093 / 1000000000) : ℝ) + (u - ((319 / 100) : ℝ)) * ((197053593 / 365000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((14389317139162907226717871 / 10000000000000000000000000000) : ℝ) * (((16 / 5) : ℝ) - u) ^ 8 + ((208427566001576150235325133 / 18250000000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 1 * (((16 / 5) : ℝ) - u) ^ 7 + ((36189937706354131255260957 / 912500000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 2 * (((16 / 5) : ℝ) - u) ^ 6 + ((7182015703164026619041157 / 91250000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 3 * (((16 / 5) : ℝ) - u) ^ 5 + ((2784006106238278528561 / 28515625000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 4 * (((16 / 5) : ℝ) - u) ^ 4 + ((8841391935866825543201 / 114062500000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 5 * (((16 / 5) : ℝ) - u) ^ 3 + ((219381111220747658397 / 5703125000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 6 * (((16 / 5) : ℝ) - u) ^ 2 + ((6221703262059827371 / 570312500000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 7 * (((16 / 5) : ℝ) - u) ^ 1 + ((4825234170711391 / 3564453125000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((14389317139162907226717871 / 10000000000000000000000000000) : ℝ) * (((16 / 5) : ℝ) - u) ^ 8 + ((208427566001576150235325133 / 18250000000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 1 * (((16 / 5) : ℝ) - u) ^ 7 + ((36189937706354131255260957 / 912500000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 2 * (((16 / 5) : ℝ) - u) ^ 6 + ((7182015703164026619041157 / 91250000000000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 3 * (((16 / 5) : ℝ) - u) ^ 5 + ((2784006106238278528561 / 28515625000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 4 * (((16 / 5) : ℝ) - u) ^ 4 + ((8841391935866825543201 / 114062500000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 5 * (((16 / 5) : ℝ) - u) ^ 3 + ((219381111220747658397 / 5703125000000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 6 * (((16 / 5) : ℝ) - u) ^ 2 + ((6221703262059827371 / 570312500000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 7 * (((16 / 5) : ℝ) - u) ^ 1 + ((4825234170711391 / 3564453125000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 8 = (((16 / 5) : ℝ) - ((319 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1792610093 / 1000000000) : ℝ) + (u - ((319 / 100) : ℝ)) * ((197053593 / 365000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((16 / 5) : ℝ) - ((319 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_20 {u : ℝ} (hu1 : ((16 / 5) : ℝ) ≤ u) (hu2 : u ≤ ((321 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((899004411 / 500000000) : ℝ) + (u - ((16 / 5) : ℝ)) * ((1190620361 / 2200000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((16524769373423 / 12207031250000000) : ℝ) * (((321 / 100) : ℝ) - u) ^ 8 + ((922700542702863623 / 85937500000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 1 * (((321 / 100) : ℝ) - u) ^ 7 + ((32020290832757401099 / 859375000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 2 * (((321 / 100) : ℝ) - u) ^ 6 + ((1270038742747541495453 / 17187500000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 3 * (((321 / 100) : ℝ) - u) ^ 5 + ((787164483117625264719 / 8593750000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 4 * (((321 / 100) : ℝ) - u) ^ 4 + ((999268789761428789913601 / 13750000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 5 * (((321 / 100) : ℝ) - u) ^ 3 + ((4955632907342070812912259 / 137500000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 6 * (((321 / 100) : ℝ) - u) ^ 2 + ((28089849408410918641432889 / 2750000000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 7 * (((321 / 100) : ℝ) - u) ^ 1 + ((139332004521801241994962901 / 110000000000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 8 := by positivity
  have hid : ((16524769373423 / 12207031250000000) : ℝ) * (((321 / 100) : ℝ) - u) ^ 8 + ((922700542702863623 / 85937500000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 1 * (((321 / 100) : ℝ) - u) ^ 7 + ((32020290832757401099 / 859375000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 2 * (((321 / 100) : ℝ) - u) ^ 6 + ((1270038742747541495453 / 17187500000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 3 * (((321 / 100) : ℝ) - u) ^ 5 + ((787164483117625264719 / 8593750000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 4 * (((321 / 100) : ℝ) - u) ^ 4 + ((999268789761428789913601 / 13750000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 5 * (((321 / 100) : ℝ) - u) ^ 3 + ((4955632907342070812912259 / 137500000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 6 * (((321 / 100) : ℝ) - u) ^ 2 + ((28089849408410918641432889 / 2750000000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 7 * (((321 / 100) : ℝ) - u) ^ 1 + ((139332004521801241994962901 / 110000000000000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 8 = (((321 / 100) : ℝ) - ((16 / 5) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((899004411 / 500000000) : ℝ) + (u - ((16 / 5) : ℝ)) * ((1190620361 / 2200000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((321 / 100) : ℝ) - ((16 / 5) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_21 {u : ℝ} (hu1 : ((321 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((161 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1803420733 / 1000000000) : ℝ) + (u - ((321 / 100) : ℝ)) * ((92219297 / 170000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((12666543183800112908632991 / 10000000000000000000000000000) : ℝ) * (((161 / 50) : ℝ) - u) ^ 8 + ((213333568394437649391540279 / 21250000000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 1 * (((161 / 50) : ℝ) - u) ^ 7 + ((184950046956789154396519837 / 5312500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 2 * (((161 / 50) : ℝ) - u) ^ 6 + ((366529015865847237142107293 / 5312500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 3 * (((161 / 50) : ℝ) - u) ^ 5 + ((90805203078487855063654519 / 1062500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 4 * (((161 / 50) : ℝ) - u) ^ 4 + ((89993944578961814887457833 / 1328125000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 5 * (((161 / 50) : ℝ) - u) ^ 3 + ((2787454704871482238069183 / 83007812500000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 6 * (((161 / 50) : ℝ) - u) ^ 2 + ((3157824693634235031219939 / 332031250000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 7 * (((161 / 50) : ℝ) - u) ^ 1 + ((782639606381820135622787 / 664062500000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((12666543183800112908632991 / 10000000000000000000000000000) : ℝ) * (((161 / 50) : ℝ) - u) ^ 8 + ((213333568394437649391540279 / 21250000000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 1 * (((161 / 50) : ℝ) - u) ^ 7 + ((184950046956789154396519837 / 5312500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 2 * (((161 / 50) : ℝ) - u) ^ 6 + ((366529015865847237142107293 / 5312500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 3 * (((161 / 50) : ℝ) - u) ^ 5 + ((90805203078487855063654519 / 1062500000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 4 * (((161 / 50) : ℝ) - u) ^ 4 + ((89993944578961814887457833 / 1328125000000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 5 * (((161 / 50) : ℝ) - u) ^ 3 + ((2787454704871482238069183 / 83007812500000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 6 * (((161 / 50) : ℝ) - u) ^ 2 + ((3157824693634235031219939 / 332031250000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 7 * (((161 / 50) : ℝ) - u) ^ 1 + ((782639606381820135622787 / 664062500000000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 8 = (((161 / 50) : ℝ) - ((321 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1803420733 / 1000000000) : ℝ) + (u - ((321 / 100) : ℝ)) * ((92219297 / 170000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((161 / 50) : ℝ) - ((321 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_22 {u : ℝ} (hu1 : ((161 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((323 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((904422699 / 500000000) : ℝ) + (u - ((161 / 50) : ℝ)) * ((301753543 / 555000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((46037605522460007977811 / 39062500000000000000000000) : ℝ) * (((323 / 100) : ℝ) - u) ^ 8 + ((20235919565775731880448331 / 2167968750000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 1 * (((323 / 100) : ℝ) - u) ^ 7 + ((35061029881219105535828707 / 1083984375000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 2 * (((323 / 100) : ℝ) - u) ^ 6 + ((185150717149505229202817011 / 2890625000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 3 * (((323 / 100) : ℝ) - u) ^ 5 + ((550033205776459157347903697 / 6937500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 4 * (((323 / 100) : ℝ) - u) ^ 4 + ((2178880272186725513144302117 / 34687500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 5 * (((323 / 100) : ℝ) - u) ^ 3 + ((359675436205016878844232963 / 11562500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 6 * (((323 / 100) : ℝ) - u) ^ 2 + ((1221515130750127852764175319 / 138750000000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 7 * (((323 / 100) : ℝ) - u) ^ 1 + ((1210101962253747625860388321 / 1110000000000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((46037605522460007977811 / 39062500000000000000000000) : ℝ) * (((323 / 100) : ℝ) - u) ^ 8 + ((20235919565775731880448331 / 2167968750000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 1 * (((323 / 100) : ℝ) - u) ^ 7 + ((35061029881219105535828707 / 1083984375000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 2 * (((323 / 100) : ℝ) - u) ^ 6 + ((185150717149505229202817011 / 2890625000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 3 * (((323 / 100) : ℝ) - u) ^ 5 + ((550033205776459157347903697 / 6937500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 4 * (((323 / 100) : ℝ) - u) ^ 4 + ((2178880272186725513144302117 / 34687500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 5 * (((323 / 100) : ℝ) - u) ^ 3 + ((359675436205016878844232963 / 11562500000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 6 * (((323 / 100) : ℝ) - u) ^ 2 + ((1221515130750127852764175319 / 138750000000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 7 * (((323 / 100) : ℝ) - u) ^ 1 + ((1210101962253747625860388321 / 1110000000000000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 8 = (((323 / 100) : ℝ) - ((161 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((904422699 / 500000000) : ℝ) + (u - ((161 / 50) : ℝ)) * ((301753543 / 555000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((323 / 100) : ℝ) - ((161 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_23 {u : ℝ} (hu1 : ((323 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((81 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1814282399 / 1000000000) : ℝ) + (u - ((323 / 100) : ℝ)) * ((1215111383 / 2230000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((10901817227511239872616111 / 10000000000000000000000000000) : ℝ) * (((81 / 25) : ℝ) - u) ^ 8 + ((2404850820622909278984883739 / 278750000000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 1 * (((81 / 25) : ℝ) - u) ^ 7 + ((520425467867497803712581307 / 17421875000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 2 * (((81 / 25) : ℝ) - u) ^ 6 + ((2059590880906079132305505289 / 34843750000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 3 * (((81 / 25) : ℝ) - u) ^ 5 + ((127369564793929847101392827 / 1742187500000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 4 * (((81 / 25) : ℝ) - u) ^ 4 + ((63020932359248467466646963 / 1088867187500000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 5 * (((81 / 25) : ℝ) - u) ^ 3 + ((7796338790087292939763043 / 272216796875000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 6 * (((81 / 25) : ℝ) - u) ^ 2 + ((137799465009904978420989 / 17013549804687500000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 7 * (((81 / 25) : ℝ) - u) ^ 1 + ((34102301927054285679833 / 34027099609375000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((10901817227511239872616111 / 10000000000000000000000000000) : ℝ) * (((81 / 25) : ℝ) - u) ^ 8 + ((2404850820622909278984883739 / 278750000000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 1 * (((81 / 25) : ℝ) - u) ^ 7 + ((520425467867497803712581307 / 17421875000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 2 * (((81 / 25) : ℝ) - u) ^ 6 + ((2059590880906079132305505289 / 34843750000000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 3 * (((81 / 25) : ℝ) - u) ^ 5 + ((127369564793929847101392827 / 1742187500000000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 4 * (((81 / 25) : ℝ) - u) ^ 4 + ((63020932359248467466646963 / 1088867187500000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 5 * (((81 / 25) : ℝ) - u) ^ 3 + ((7796338790087292939763043 / 272216796875000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 6 * (((81 / 25) : ℝ) - u) ^ 2 + ((137799465009904978420989 / 17013549804687500000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 7 * (((81 / 25) : ℝ) - u) ^ 1 + ((34102301927054285679833 / 34027099609375000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 8 = (((81 / 25) : ℝ) - ((323 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1814282399 / 1000000000) : ℝ) + (u - ((323 / 100) : ℝ)) * ((1215111383 / 2230000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((81 / 25) : ℝ) - ((323 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_24 {u : ℝ} (hu1 : ((81 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((13 / 4) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1819731329 / 1000000000) : ℝ) + (u - ((81 / 25) : ℝ)) * ((305785889 / 560000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((152925115959367943071 / 152587890625000000000000) : ℝ) * (((13 / 4) : ℝ) - u) ^ 8 + ((338568316144160838601 / 42724609375000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 1 * (((13 / 4) : ℝ) - u) ^ 7 + ((53545799808181677189 / 1953125000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 2 * (((13 / 4) : ℝ) - u) ^ 6 + ((16938562405035956619 / 312500000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 3 * (((13 / 4) : ℝ) - u) ^ 5 + ((1339714323616724213 / 20000000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 4 * (((13 / 4) : ℝ) - u) ^ 4 + ((847783287230120849 / 16000000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 5 * (((13 / 4) : ℝ) - u) ^ 3 + ((20958833070057 / 800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 6 * (((13 / 4) : ℝ) - u) ^ 2 + ((1516119444592547 / 204800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 7 * (((13 / 4) : ℝ) - u) ^ 1 + ((83978988563397 / 91750400000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((152925115959367943071 / 152587890625000000000000) : ℝ) * (((13 / 4) : ℝ) - u) ^ 8 + ((338568316144160838601 / 42724609375000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 1 * (((13 / 4) : ℝ) - u) ^ 7 + ((53545799808181677189 / 1953125000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 2 * (((13 / 4) : ℝ) - u) ^ 6 + ((16938562405035956619 / 312500000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 3 * (((13 / 4) : ℝ) - u) ^ 5 + ((1339714323616724213 / 20000000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 4 * (((13 / 4) : ℝ) - u) ^ 4 + ((847783287230120849 / 16000000000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 5 * (((13 / 4) : ℝ) - u) ^ 3 + ((20958833070057 / 800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 6 * (((13 / 4) : ℝ) - u) ^ 2 + ((1516119444592547 / 204800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 7 * (((13 / 4) : ℝ) - u) ^ 1 + ((83978988563397 / 91750400000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 8 = (((13 / 4) : ℝ) - ((81 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1819731329 / 1000000000) : ℝ) + (u - ((81 / 25) : ℝ)) * ((305785889 / 560000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((13 / 4) : ℝ) - ((81 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_25 {u : ℝ} (hu1 : ((13 / 4) : ℝ) ≤ u) (hu2 : u ≤ ((163 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((114074487 / 62500000) : ℝ) + (u - ((13 / 4) : ℝ)) * ((8549387 / 15625000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((11996989237971 / 13107200000000000) : ℝ) * (((163 / 50) : ℝ) - u) ^ 8 + ((1480846432836203 / 204800000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 1 * (((163 / 50) : ℝ) - u) ^ 7 + ((639819272155023 / 25600000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 2 * (((163 / 50) : ℝ) - u) ^ 6 + ((1579831610960720177 / 32000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 3 * (((163 / 50) : ℝ) - u) ^ 5 + ((9753294331870818179 / 160000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 4 * (((163 / 50) : ℝ) - u) ^ 4 + ((240880562913872273221 / 5000000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 5 * (((163 / 50) : ℝ) - u) ^ 3 + ((743729529256758585499 / 31250000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 6 * (((163 / 50) : ℝ) - u) ^ 2 + ((5249356200359847243071 / 781250000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 7 * (((163 / 50) : ℝ) - u) ^ 1 + ((32423803312097705222651 / 39062500000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 8 := by positivity
  have hid : ((11996989237971 / 13107200000000000) : ℝ) * (((163 / 50) : ℝ) - u) ^ 8 + ((1480846432836203 / 204800000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 1 * (((163 / 50) : ℝ) - u) ^ 7 + ((639819272155023 / 25600000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 2 * (((163 / 50) : ℝ) - u) ^ 6 + ((1579831610960720177 / 32000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 3 * (((163 / 50) : ℝ) - u) ^ 5 + ((9753294331870818179 / 160000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 4 * (((163 / 50) : ℝ) - u) ^ 4 + ((240880562913872273221 / 5000000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 5 * (((163 / 50) : ℝ) - u) ^ 3 + ((743729529256758585499 / 31250000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 6 * (((163 / 50) : ℝ) - u) ^ 2 + ((5249356200359847243071 / 781250000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 7 * (((163 / 50) : ℝ) - u) ^ 1 + ((32423803312097705222651 / 39062500000000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 8 = (((163 / 50) : ℝ) - ((13 / 4) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((114074487 / 62500000) : ℝ) + (u - ((13 / 4) : ℝ)) * ((8549387 / 15625000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((163 / 50) : ℝ) - ((13 / 4) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_26 {u : ℝ} (hu1 : ((163 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((327 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((9153317 / 5000000) : ℝ) + (u - ((163 / 50) : ℝ)) * ((123901691 / 226000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((32423790812097705222651 / 39062500000000000000000000) : ℝ) * (((327 / 100) : ℝ) - u) ^ 8 + ((14457915903901007059600929 / 2207031250000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 1 * (((327 / 100) : ℝ) - u) ^ 7 + ((49925310243949645286344353 / 2207031250000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 2 * (((327 / 100) : ℝ) - u) ^ 6 + ((394098243012932327695757123 / 8828125000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 3 * (((327 / 100) : ℝ) - u) ^ 5 + ((388909154204127468906858571 / 7062500000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 4 * (((327 / 100) : ℝ) - u) ^ 4 + ((1535341721619714361525652543 / 35312500000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 5 * (((327 / 100) : ℝ) - u) ^ 3 + ((5919957432675965332269631 / 275878906250000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 6 * (((327 / 100) : ℝ) - u) ^ 2 + ((854936876260580075339962109 / 141250000000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 7 * (((327 / 100) : ℝ) - u) ^ 1 + ((844133567952422727522506943 / 1130000000000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((32423790812097705222651 / 39062500000000000000000000) : ℝ) * (((327 / 100) : ℝ) - u) ^ 8 + ((14457915903901007059600929 / 2207031250000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 1 * (((327 / 100) : ℝ) - u) ^ 7 + ((49925310243949645286344353 / 2207031250000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 2 * (((327 / 100) : ℝ) - u) ^ 6 + ((394098243012932327695757123 / 8828125000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 3 * (((327 / 100) : ℝ) - u) ^ 5 + ((388909154204127468906858571 / 7062500000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 4 * (((327 / 100) : ℝ) - u) ^ 4 + ((1535341721619714361525652543 / 35312500000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 5 * (((327 / 100) : ℝ) - u) ^ 3 + ((5919957432675965332269631 / 275878906250000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 6 * (((327 / 100) : ℝ) - u) ^ 2 + ((854936876260580075339962109 / 141250000000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 7 * (((327 / 100) : ℝ) - u) ^ 1 + ((844133567952422727522506943 / 1130000000000000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 8 = (((327 / 100) : ℝ) - ((163 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((9153317 / 5000000) : ℝ) + (u - ((163 / 50) : ℝ)) * ((123901691 / 226000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((327 / 100) : ℝ) - ((163 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_27 {u : ℝ} (hu1 : ((327 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((82 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((114759111 / 62500000) : ℝ) + (u - ((327 / 100) : ℝ)) * ((124686009 / 227000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7470205645596661305508911 / 10000000000000000000000000000) : ℝ) * (((82 / 25) : ℝ) - u) ^ 8 + ((1671083455070780895513688083 / 283750000000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 1 * (((82 / 25) : ℝ) - u) ^ 7 + ((1441092281909861379234143973 / 70937500000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 2 * (((82 / 25) : ℝ) - u) ^ 6 + ((1420453105980622713220005947 / 35468750000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 3 * (((82 / 25) : ℝ) - u) ^ 5 + ((43758787052651844162163369 / 886718750000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 4 * (((82 / 25) : ℝ) - u) ^ 4 + ((43143036508124954444681891 / 1108398437500000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 5 * (((82 / 25) : ℝ) - u) ^ 3 + ((5317740851649833513348453 / 277099609375000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 6 * (((82 / 25) : ℝ) - u) ^ 2 + ((749204919921849393459381 / 138549804687500000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 7 * (((82 / 25) : ℝ) - u) ^ 1 + ((11546790968287827821031 / 17318725585937500000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((7470205645596661305508911 / 10000000000000000000000000000) : ℝ) * (((82 / 25) : ℝ) - u) ^ 8 + ((1671083455070780895513688083 / 283750000000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 1 * (((82 / 25) : ℝ) - u) ^ 7 + ((1441092281909861379234143973 / 70937500000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 2 * (((82 / 25) : ℝ) - u) ^ 6 + ((1420453105980622713220005947 / 35468750000000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 3 * (((82 / 25) : ℝ) - u) ^ 5 + ((43758787052651844162163369 / 886718750000000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 4 * (((82 / 25) : ℝ) - u) ^ 4 + ((43143036508124954444681891 / 1108398437500000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 5 * (((82 / 25) : ℝ) - u) ^ 3 + ((5317740851649833513348453 / 277099609375000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 6 * (((82 / 25) : ℝ) - u) ^ 2 + ((749204919921849393459381 / 138549804687500000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 7 * (((82 / 25) : ℝ) - u) ^ 1 + ((11546790968287827821031 / 17318725585937500000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 8 = (((82 / 25) : ℝ) - ((327 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((114759111 / 62500000) : ℝ) + (u - ((327 / 100) : ℝ)) * ((124686009 / 227000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((82 / 25) : ℝ) - ((327 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_28 {u : ℝ} (hu1 : ((82 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((329 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((230204819 / 125000000) : ℝ) + (u - ((82 / 25) : ℝ)) * ((209107039 / 380000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((50866899727150742053 / 76293945312500000000000) : ℝ) * (((329 / 100) : ℝ) - u) ^ 8 + ((60883100339865343628939 / 11596679687500000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 1 * (((329 / 100) : ℝ) - u) ^ 7 + ((419537888219818657031689 / 23193359375000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 2 * (((329 / 100) : ℝ) - u) ^ 6 + ((3304382221196276780585341 / 92773437500000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 3 * (((329 / 100) : ℝ) - u) ^ 5 + ((3253692210987087530812513 / 74218750000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 4 * (((329 / 100) : ℝ) - u) ^ 4 + ((102535494706500758387702613 / 2968750000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 5 * (((329 / 100) : ℝ) - u) ^ 3 + ((100992295699180955057887409 / 5937500000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 6 * (((329 / 100) : ℝ) - u) ^ 2 + ((113701237659624235317078253 / 23750000000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 7 * (((329 / 100) : ℝ) - u) ^ 1 + ((112027865334176840247316429 / 190000000000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((50866899727150742053 / 76293945312500000000000) : ℝ) * (((329 / 100) : ℝ) - u) ^ 8 + ((60883100339865343628939 / 11596679687500000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 1 * (((329 / 100) : ℝ) - u) ^ 7 + ((419537888219818657031689 / 23193359375000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 2 * (((329 / 100) : ℝ) - u) ^ 6 + ((3304382221196276780585341 / 92773437500000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 3 * (((329 / 100) : ℝ) - u) ^ 5 + ((3253692210987087530812513 / 74218750000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 4 * (((329 / 100) : ℝ) - u) ^ 4 + ((102535494706500758387702613 / 2968750000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 5 * (((329 / 100) : ℝ) - u) ^ 3 + ((100992295699180955057887409 / 5937500000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 6 * (((329 / 100) : ℝ) - u) ^ 2 + ((113701237659624235317078253 / 23750000000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 7 * (((329 / 100) : ℝ) - u) ^ 1 + ((112027865334176840247316429 / 190000000000000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 8 = (((329 / 100) : ℝ) - ((82 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((230204819 / 125000000) : ℝ) + (u - ((82 / 25) : ℝ)) * ((209107039 / 380000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((329 / 100) : ℝ) - ((82 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_29 {u : ℝ} (hu1 : ((329 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((33 / 10) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1847141369 / 1000000000) : ℝ) + (u - ((329 / 100) : ℝ)) * ((252472857 / 458000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((5896201596535623170911391 / 10000000000000000000000000000) : ℝ) * (((33 / 10) : ℝ) - u) ^ 8 + ((265457516548674136270105311 / 57250000000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 1 * (((33 / 10) : ℝ) - u) ^ 7 + ((45671123920758108547036031 / 2862500000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 2 * (((33 / 10) : ℝ) - u) ^ 6 + ((17962497504596281831820613 / 572500000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 3 * (((33 / 10) : ℝ) - u) ^ 5 + ((883208712238962948945803 / 22900000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 4 * (((33 / 10) : ℝ) - u) ^ 4 + ((173734833899308550500897 / 5725000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 5 * (((33 / 10) : ℝ) - u) ^ 3 + ((2136303483414154777783 / 143125000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 6 * (((33 / 10) : ℝ) - u) ^ 2 + ((240214427615130975899 / 57250000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 7 * (((33 / 10) : ℝ) - u) ^ 1 + ((11819450839248337519 / 22900000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((5896201596535623170911391 / 10000000000000000000000000000) : ℝ) * (((33 / 10) : ℝ) - u) ^ 8 + ((265457516548674136270105311 / 57250000000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 1 * (((33 / 10) : ℝ) - u) ^ 7 + ((45671123920758108547036031 / 2862500000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 2 * (((33 / 10) : ℝ) - u) ^ 6 + ((17962497504596281831820613 / 572500000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 3 * (((33 / 10) : ℝ) - u) ^ 5 + ((883208712238962948945803 / 22900000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 4 * (((33 / 10) : ℝ) - u) ^ 4 + ((173734833899308550500897 / 5725000000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 5 * (((33 / 10) : ℝ) - u) ^ 3 + ((2136303483414154777783 / 143125000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 6 * (((33 / 10) : ℝ) - u) ^ 2 + ((240214427615130975899 / 57250000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 7 * (((33 / 10) : ℝ) - u) ^ 1 + ((11819450839248337519 / 22900000000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 8 = (((33 / 10) : ℝ) - ((329 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1847141369 / 1000000000) : ℝ) + (u - ((329 / 100) : ℝ)) * ((252472857 / 458000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((33 / 10) : ℝ) - ((329 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_30 {u : ℝ} (hu1 : ((33 / 10) : ℝ) ≤ u) (hu2 : u ≤ ((331 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1852653877 / 1000000000) : ℝ) + (u - ((33 / 10) : ℝ)) * ((1270027163 / 2300000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((51613301918115011 / 100000000000000000000) : ℝ) * (((331 / 100) : ℝ) - u) ^ 8 + ((23304148059106803807 / 5750000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 1 * (((331 / 100) : ℝ) - u) ^ 7 + ((100087478750667812983 / 7187500000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 2 * (((331 / 100) : ℝ) - u) ^ 6 + ((15722763688541855853541 / 575000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 3 * (((331 / 100) : ℝ) - u) ^ 5 + ((77196029150600161017601 / 2300000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 4 * (((331 / 100) : ℝ) - u) ^ 4 + ((1516332327979712007373169 / 57500000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 5 * (((331 / 100) : ℝ) - u) ^ 3 + ((3723778906730276154780667 / 287500000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 6 * (((331 / 100) : ℝ) - u) ^ 2 + ((20906545425995938031322603 / 5750000000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 7 * (((331 / 100) : ℝ) - u) ^ 1 + ((102726571862428239099243833 / 230000000000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 8 := by positivity
  have hid : ((51613301918115011 / 100000000000000000000) : ℝ) * (((331 / 100) : ℝ) - u) ^ 8 + ((23304148059106803807 / 5750000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 1 * (((331 / 100) : ℝ) - u) ^ 7 + ((100087478750667812983 / 7187500000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 2 * (((331 / 100) : ℝ) - u) ^ 6 + ((15722763688541855853541 / 575000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 3 * (((331 / 100) : ℝ) - u) ^ 5 + ((77196029150600161017601 / 2300000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 4 * (((331 / 100) : ℝ) - u) ^ 4 + ((1516332327979712007373169 / 57500000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 5 * (((331 / 100) : ℝ) - u) ^ 3 + ((3723778906730276154780667 / 287500000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 6 * (((331 / 100) : ℝ) - u) ^ 2 + ((20906545425995938031322603 / 5750000000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 7 * (((331 / 100) : ℝ) - u) ^ 1 + ((102726571862428239099243833 / 230000000000000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 8 = (((331 / 100) : ℝ) - ((33 / 10) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1852653877 / 1000000000) : ℝ) + (u - ((33 / 10) : ℝ)) * ((1270027163 / 2300000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((331 / 100) : ℝ) - ((33 / 10) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_31 {u : ℝ} (hu1 : ((331 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((83 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((371635147 / 200000000) : ℝ) + (u - ((331 / 100) : ℝ)) * ((127763177 / 231000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((4466364994018619091271471 / 10000000000000000000000000000) : ℝ) * (((83 / 25) : ℝ) - u) ^ 8 + ((1010986795240936436420567147 / 288750000000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 1 * (((83 / 25) : ℝ) - u) ^ 7 + ((61924604126229026751476299 / 5156250000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 2 * (((83 / 25) : ℝ) - u) ^ 6 + ((40464616734949949907479077 / 1718750000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 3 * (((83 / 25) : ℝ) - u) ^ 5 + ((7437953363001600935098327 / 257812500000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 4 * (((83 / 25) : ℝ) - u) ^ 4 + ((3646543491258869460774997 / 161132812500000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 5 * (((83 / 25) : ℝ) - u) ^ 3 + ((149010717110212463205041 / 13427734375000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 6 * (((83 / 25) : ℝ) - u) ^ 2 + ((7830617455201858587851 / 2517700195312500000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 7 * (((83 / 25) : ℝ) - u) ^ 1 + ((13445782492638863750401 / 35247802734375000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((4466364994018619091271471 / 10000000000000000000000000000) : ℝ) * (((83 / 25) : ℝ) - u) ^ 8 + ((1010986795240936436420567147 / 288750000000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 1 * (((83 / 25) : ℝ) - u) ^ 7 + ((61924604126229026751476299 / 5156250000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 2 * (((83 / 25) : ℝ) - u) ^ 6 + ((40464616734949949907479077 / 1718750000000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 3 * (((83 / 25) : ℝ) - u) ^ 5 + ((7437953363001600935098327 / 257812500000000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 4 * (((83 / 25) : ℝ) - u) ^ 4 + ((3646543491258869460774997 / 161132812500000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 5 * (((83 / 25) : ℝ) - u) ^ 3 + ((149010717110212463205041 / 13427734375000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 6 * (((83 / 25) : ℝ) - u) ^ 2 + ((7830617455201858587851 / 2517700195312500000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 7 * (((83 / 25) : ℝ) - u) ^ 1 + ((13445782492638863750401 / 35247802734375000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 8 = (((83 / 25) : ℝ) - ((331 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((371635147 / 200000000) : ℝ) + (u - ((331 / 100) : ℝ)) * ((127763177 / 231000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((83 / 25) : ℝ) - ((331 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_32 {u : ℝ} (hu1 : ((83 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((333 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1863706609 / 1000000000) : ℝ) + (u - ((83 / 25) : ℝ)) * ((160647373 / 290000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((58206768708833014071 / 152587890625000000000000) : ℝ) * (((333 / 100) : ℝ) - u) ^ 8 + ((6603298816965908393709 / 2212524414062500000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 1 * (((333 / 100) : ℝ) - u) ^ 7 + ((361693844854321061474151 / 35400390625000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 2 * (((333 / 100) : ℝ) - u) ^ 6 + ((2830706791580937244402127 / 141601562500000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 3 * (((333 / 100) : ℝ) - u) ^ 5 + ((5539489155521001758559851 / 226562500000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 4 * (((333 / 100) : ℝ) - u) ^ 4 + ((86741202189166172239936429 / 4531250000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 5 * (((333 / 100) : ℝ) - u) ^ 3 + ((42455344910819236843891213 / 4531250000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 6 * (((333 / 100) : ℝ) - u) ^ 2 + ((95017405436676376308912311 / 36250000000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 7 * (((333 / 100) : ℝ) - u) ^ 1 + ((93062579860288877536088259 / 290000000000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((58206768708833014071 / 152587890625000000000000) : ℝ) * (((333 / 100) : ℝ) - u) ^ 8 + ((6603298816965908393709 / 2212524414062500000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 1 * (((333 / 100) : ℝ) - u) ^ 7 + ((361693844854321061474151 / 35400390625000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 2 * (((333 / 100) : ℝ) - u) ^ 6 + ((2830706791580937244402127 / 141601562500000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 3 * (((333 / 100) : ℝ) - u) ^ 5 + ((5539489155521001758559851 / 226562500000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 4 * (((333 / 100) : ℝ) - u) ^ 4 + ((86741202189166172239936429 / 4531250000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 5 * (((333 / 100) : ℝ) - u) ^ 3 + ((42455344910819236843891213 / 4531250000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 6 * (((333 / 100) : ℝ) - u) ^ 2 + ((95017405436676376308912311 / 36250000000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 7 * (((333 / 100) : ℝ) - u) ^ 1 + ((93062579860288877536088259 / 290000000000000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 8 = (((333 / 100) : ℝ) - ((83 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1863706609 / 1000000000) : ℝ) + (u - ((83 / 25) : ℝ)) * ((160647373 / 290000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((333 / 100) : ℝ) - ((83 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_33 {u : ℝ} (hu1 : ((333 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((167 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((934623087 / 500000000) : ℝ) + (u - ((333 / 100) : ℝ)) * ((1292669667 / 2330000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((3209050340009961294347871 / 10000000000000000000000000000) : ℝ) * (((167 / 50) : ℝ) - u) ^ 8 + ((729563818815483491442777939 / 291250000000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 1 * (((167 / 50) : ℝ) - u) ^ 7 + ((155743378720023785517373197 / 18203125000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 2 * (((167 / 50) : ℝ) - u) ^ 6 + ((1216120278297570531394525873 / 72812500000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 3 * (((167 / 50) : ℝ) - u) ^ 5 + ((296813827507147135278016051 / 14562500000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 4 * (((167 / 50) : ℝ) - u) ^ 4 + ((289837731681092089241136173 / 18203125000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 5 * (((167 / 50) : ℝ) - u) ^ 3 + ((35387682840627901442047013 / 4550781250000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 6 * (((167 / 50) : ℝ) - u) ^ 2 + ((9878738627569813343646639 / 4550781250000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 7 * (((167 / 50) : ℝ) - u) ^ 1 + ((2413812764106490856120643 / 9101562500000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((3209050340009961294347871 / 10000000000000000000000000000) : ℝ) * (((167 / 50) : ℝ) - u) ^ 8 + ((729563818815483491442777939 / 291250000000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 1 * (((167 / 50) : ℝ) - u) ^ 7 + ((155743378720023785517373197 / 18203125000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 2 * (((167 / 50) : ℝ) - u) ^ 6 + ((1216120278297570531394525873 / 72812500000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 3 * (((167 / 50) : ℝ) - u) ^ 5 + ((296813827507147135278016051 / 14562500000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 4 * (((167 / 50) : ℝ) - u) ^ 4 + ((289837731681092089241136173 / 18203125000000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 5 * (((167 / 50) : ℝ) - u) ^ 3 + ((35387682840627901442047013 / 4550781250000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 6 * (((167 / 50) : ℝ) - u) ^ 2 + ((9878738627569813343646639 / 4550781250000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 7 * (((167 / 50) : ℝ) - u) ^ 1 + ((2413812764106490856120643 / 9101562500000000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 8 = (((167 / 50) : ℝ) - ((333 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((934623087 / 500000000) : ℝ) + (u - ((333 / 100) : ℝ)) * ((1292669667 / 2330000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((167 / 50) : ℝ) - ((333 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_34 {u : ℝ} (hu1 : ((167 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((67 / 20) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1874794113 / 1000000000) : ℝ) + (u - ((167 / 50) : ℝ)) * ((1300104659 / 2340000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((10359691315907686077771 / 39062500000000000000000000) : ℝ) * (((67 / 20) : ℝ) - u) ^ 8 + ((943536781245540047315249 / 457031250000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 1 * (((67 / 20) : ℝ) - u) ^ 7 + ((642784907391616553841847 / 91406250000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 2 * (((67 / 20) : ℝ) - u) ^ 6 + ((333703229933065577347361 / 24375000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 3 * (((67 / 20) : ℝ) - u) ^ 5 + ((194944237910421107011039 / 11700000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 4 * (((67 / 20) : ℝ) - u) ^ 4 + ((151886200571830230668623 / 11700000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 5 * (((67 / 20) : ℝ) - u) ^ 3 + ((2466161884529176910957 / 390000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 6 * (((67 / 20) : ℝ) - u) ^ 2 + ((3296129084747268350909 / 1872000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 7 * (((67 / 20) : ℝ) - u) ^ 1 + ((642714107876849837147 / 2995200000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((10359691315907686077771 / 39062500000000000000000000) : ℝ) * (((67 / 20) : ℝ) - u) ^ 8 + ((943536781245540047315249 / 457031250000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 1 * (((67 / 20) : ℝ) - u) ^ 7 + ((642784907391616553841847 / 91406250000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 2 * (((67 / 20) : ℝ) - u) ^ 6 + ((333703229933065577347361 / 24375000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 3 * (((67 / 20) : ℝ) - u) ^ 5 + ((194944237910421107011039 / 11700000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 4 * (((67 / 20) : ℝ) - u) ^ 4 + ((151886200571830230668623 / 11700000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 5 * (((67 / 20) : ℝ) - u) ^ 3 + ((2466161884529176910957 / 390000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 6 * (((67 / 20) : ℝ) - u) ^ 2 + ((3296129084747268350909 / 1872000000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 7 * (((67 / 20) : ℝ) - u) ^ 1 + ((642714107876849837147 / 2995200000000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 8 = (((67 / 20) : ℝ) - ((167 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1874794113 / 1000000000) : ℝ) + (u - ((167 / 50) : ℝ)) * ((1300104659 / 2340000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((67 / 20) : ℝ) - ((167 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_35 {u : ℝ} (hu1 : ((67 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((84 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((470087529 / 250000000) : ℝ) + (u - ((67 / 20) : ℝ)) * ((653742391 / 1175000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((5493278269032904591 / 25600000000000000000000) : ℝ) * (((84 / 25) : ℝ) - u) ^ 8 + ((1251918664770921461251 / 752000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 1 * (((84 / 25) : ℝ) - u) ^ 7 + ((5312622771573885688327 / 940000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 2 * (((84 / 25) : ℝ) - u) ^ 6 + ((25771004023332072814651 / 2350000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 3 * (((84 / 25) : ℝ) - u) ^ 5 + ((1953853910086104749817 / 146875000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 4 * (((84 / 25) : ℝ) - u) ^ 4 + ((18967209570238404657167 / 1835937500000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 5 * (((84 / 25) : ℝ) - u) ^ 3 + ((11512222905890427402087 / 2294921875000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 6 * (((84 / 25) : ℝ) - u) ^ 2 + ((7989074465242505050933 / 5737304687500000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 7 * (((84 / 25) : ℝ) - u) ^ 1 + ((303345853472038404743 / 1792907714843750000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 8 := by positivity
  have hid : ((5493278269032904591 / 25600000000000000000000) : ℝ) * (((84 / 25) : ℝ) - u) ^ 8 + ((1251918664770921461251 / 752000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 1 * (((84 / 25) : ℝ) - u) ^ 7 + ((5312622771573885688327 / 940000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 2 * (((84 / 25) : ℝ) - u) ^ 6 + ((25771004023332072814651 / 2350000000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 3 * (((84 / 25) : ℝ) - u) ^ 5 + ((1953853910086104749817 / 146875000000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 4 * (((84 / 25) : ℝ) - u) ^ 4 + ((18967209570238404657167 / 1835937500000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 5 * (((84 / 25) : ℝ) - u) ^ 3 + ((11512222905890427402087 / 2294921875000000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 6 * (((84 / 25) : ℝ) - u) ^ 2 + ((7989074465242505050933 / 5737304687500000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 7 * (((84 / 25) : ℝ) - u) ^ 1 + ((303345853472038404743 / 1792907714843750000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 8 = (((84 / 25) : ℝ) - ((67 / 20) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((470087529 / 250000000) : ℝ) + (u - ((67 / 20) : ℝ)) * ((653742391 / 1175000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((84 / 25) : ℝ) - ((67 / 20) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_36 {u : ℝ} (hu1 : ((84 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((337 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((942956941 / 500000000) : ℝ) + (u - ((84 / 25) : ℝ)) * ((1314810841 / 2360000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6454130084469899569 / 38146972656250000000000) : ℝ) * (((337 / 100) : ℝ) - u) ^ 8 + ((47070364788432142890171 / 36010742187500000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 1 * (((337 / 100) : ℝ) - u) ^ 7 + ((318256238990562437860799 / 72021484375000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 2 * (((337 / 100) : ℝ) - u) ^ 6 + ((2459848819433446524735489 / 288085937500000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 3 * (((337 / 100) : ℝ) - u) ^ 5 + ((1188664081492313844667169 / 115234375000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 4 * (((337 / 100) : ℝ) - u) ^ 4 + ((73551317232305889905565597 / 9218750000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 5 * (((337 / 100) : ℝ) - u) ^ 3 + ((71145304088273996631610599 / 18437500000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 6 * (((337 / 100) : ℝ) - u) ^ 2 + ((78692738762330446737922077 / 73750000000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 7 * (((337 / 100) : ℝ) - u) ^ 1 + ((76209736848554994870617509 / 590000000000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((6454130084469899569 / 38146972656250000000000) : ℝ) * (((337 / 100) : ℝ) - u) ^ 8 + ((47070364788432142890171 / 36010742187500000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 1 * (((337 / 100) : ℝ) - u) ^ 7 + ((318256238990562437860799 / 72021484375000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 2 * (((337 / 100) : ℝ) - u) ^ 6 + ((2459848819433446524735489 / 288085937500000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 3 * (((337 / 100) : ℝ) - u) ^ 5 + ((1188664081492313844667169 / 115234375000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 4 * (((337 / 100) : ℝ) - u) ^ 4 + ((73551317232305889905565597 / 9218750000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 5 * (((337 / 100) : ℝ) - u) ^ 3 + ((71145304088273996631610599 / 18437500000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 6 * (((337 / 100) : ℝ) - u) ^ 2 + ((78692738762330446737922077 / 73750000000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 7 * (((337 / 100) : ℝ) - u) ^ 1 + ((76209736848554994870617509 / 590000000000000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 8 = (((337 / 100) : ℝ) - ((84 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((942956941 / 500000000) : ℝ) + (u - ((84 / 25) : ℝ)) * ((1314810841 / 2360000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((337 / 100) : ℝ) - ((84 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_37 {u : ℝ} (hu1 : ((337 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((169 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((378297023 / 200000000) : ℝ) + (u - ((337 / 100) : ℝ)) * ((440694541 / 790000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1291684226246694828315551 / 10000000000000000000000000000) : ℝ) * (((169 / 50) : ℝ) - u) ^ 8 + ((98009377386187862665452921 / 98750000000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 1 * (((169 / 50) : ℝ) - u) ^ 7 + ((82384771315980649026907191 / 24687500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 2 * (((169 / 50) : ℝ) - u) ^ 6 + ((158333871960964515091147843 / 24687500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 3 * (((169 / 50) : ℝ) - u) ^ 5 + ((38052126270304577410786233 / 4937500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 4 * (((169 / 50) : ℝ) - u) ^ 4 + ((36598131115012902331604167 / 6171875000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 5 * (((169 / 50) : ℝ) - u) ^ 3 + ((68791498321072891585859 / 24108886718750000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 6 * (((169 / 50) : ℝ) - u) ^ 2 + ((1211472607568287921077789 / 1542968750000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 7 * (((169 / 50) : ℝ) - u) ^ 1 + ((291945013353370780656509 / 3085937500000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((1291684226246694828315551 / 10000000000000000000000000000) : ℝ) * (((169 / 50) : ℝ) - u) ^ 8 + ((98009377386187862665452921 / 98750000000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 1 * (((169 / 50) : ℝ) - u) ^ 7 + ((82384771315980649026907191 / 24687500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 2 * (((169 / 50) : ℝ) - u) ^ 6 + ((158333871960964515091147843 / 24687500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 3 * (((169 / 50) : ℝ) - u) ^ 5 + ((38052126270304577410786233 / 4937500000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 4 * (((169 / 50) : ℝ) - u) ^ 4 + ((36598131115012902331604167 / 6171875000000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 5 * (((169 / 50) : ℝ) - u) ^ 3 + ((68791498321072891585859 / 24108886718750000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 6 * (((169 / 50) : ℝ) - u) ^ 2 + ((1211472607568287921077789 / 1542968750000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 7 * (((169 / 50) : ℝ) - u) ^ 1 + ((291945013353370780656509 / 3085937500000000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 8 = (((169 / 50) : ℝ) - ((337 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((378297023 / 200000000) : ℝ) + (u - ((337 / 100) : ℝ)) * ((440694541 / 790000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((169 / 50) : ℝ) - ((337 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_38 {u : ℝ} (hu1 : ((169 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((339 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1897063527 / 1000000000) : ℝ) + (u - ((169 / 50) : ℝ)) * ((664651949 / 1190000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((3695503036909756717171 / 39062500000000000000000000) : ℝ) * (((339 / 100) : ℝ) - u) ^ 8 + ((1677210259959274944009363 / 2324218750000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 1 * (((339 / 100) : ℝ) - u) ^ 7 + ((399870794225371924138591 / 166015625000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 2 * (((339 / 100) : ℝ) - u) ^ 6 + ((6103459583328790839319543 / 1328125000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 3 * (((339 / 100) : ℝ) - u) ^ 5 + ((5825367195242933008453279 / 1062500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 4 * (((339 / 100) : ℝ) - u) ^ 4 + ((22254399252260868023714523 / 5312500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 5 * (((339 / 100) : ℝ) - u) ^ 3 + ((10636200918304497110204547 / 5312500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 6 * (((339 / 100) : ℝ) - u) ^ 2 + ((11631567816754742801310329 / 21250000000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 7 * (((339 / 100) : ℝ) - u) ^ 1 + ((78010748110267057961630809 / 1190000000000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((3695503036909756717171 / 39062500000000000000000000) : ℝ) * (((339 / 100) : ℝ) - u) ^ 8 + ((1677210259959274944009363 / 2324218750000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 1 * (((339 / 100) : ℝ) - u) ^ 7 + ((399870794225371924138591 / 166015625000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 2 * (((339 / 100) : ℝ) - u) ^ 6 + ((6103459583328790839319543 / 1328125000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 3 * (((339 / 100) : ℝ) - u) ^ 5 + ((5825367195242933008453279 / 1062500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 4 * (((339 / 100) : ℝ) - u) ^ 4 + ((22254399252260868023714523 / 5312500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 5 * (((339 / 100) : ℝ) - u) ^ 3 + ((10636200918304497110204547 / 5312500000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 6 * (((339 / 100) : ℝ) - u) ^ 2 + ((11631567816754742801310329 / 21250000000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 7 * (((339 / 100) : ℝ) - u) ^ 1 + ((78010748110267057961630809 / 1190000000000000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 8 = (((339 / 100) : ℝ) - ((169 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1897063527 / 1000000000) : ℝ) + (u - ((169 / 50) : ℝ)) * ((664651949 / 1190000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((339 / 100) : ℝ) - ((169 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_39 {u : ℝ} (hu1 : ((339 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((17 / 5) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((951324419 / 500000000) : ℝ) + (u - ((339 / 100) : ℝ)) * ((1336472419 / 2390000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((655547463111487882030511 / 10000000000000000000000000000) : ℝ) * (((17 / 5) : ℝ) - u) ^ 8 + ((29569543994583141174903103 / 59750000000000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 1 * (((17 / 5) : ℝ) - u) ^ 7 + ((610481286562160553664023 / 373437500000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 2 * (((17 / 5) : ℝ) - u) ^ 6 + ((922225591752364668301613 / 298750000000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 3 * (((17 / 5) : ℝ) - u) ^ 5 + ((10891087425260249710551 / 2987500000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 4 * (((17 / 5) : ℝ) - u) ^ 4 + ((1029925433618266881391 / 373437500000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 5 * (((17 / 5) : ℝ) - u) ^ 3 + ((24380358178917035239 / 18671875000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 6 * (((17 / 5) : ℝ) - u) ^ 2 + ((82585477933834183 / 233398437500000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 7 * (((17 / 5) : ℝ) - u) ^ 1 + ((3924714773849889 / 93359375000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((655547463111487882030511 / 10000000000000000000000000000) : ℝ) * (((17 / 5) : ℝ) - u) ^ 8 + ((29569543994583141174903103 / 59750000000000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 1 * (((17 / 5) : ℝ) - u) ^ 7 + ((610481286562160553664023 / 373437500000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 2 * (((17 / 5) : ℝ) - u) ^ 6 + ((922225591752364668301613 / 298750000000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 3 * (((17 / 5) : ℝ) - u) ^ 5 + ((10891087425260249710551 / 2987500000000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 4 * (((17 / 5) : ℝ) - u) ^ 4 + ((1029925433618266881391 / 373437500000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 5 * (((17 / 5) : ℝ) - u) ^ 3 + ((24380358178917035239 / 18671875000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 6 * (((17 / 5) : ℝ) - u) ^ 2 + ((82585477933834183 / 233398437500000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 7 * (((17 / 5) : ℝ) - u) ^ 1 + ((3924714773849889 / 93359375000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 8 = (((17 / 5) : ℝ) - ((339 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((951324419 / 500000000) : ℝ) + (u - ((339 / 100) : ℝ)) * ((1336472419 / 2390000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((17 / 5) : ℝ) - ((339 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_40 {u : ℝ} (hu1 : ((17 / 5) : ℝ) ≤ u) (hu2 : u ≤ ((341 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1908240773 / 1000000000) : ℝ) + (u - ((17 / 5) : ℝ)) * ((111965827 / 200000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((16421325544351 / 390625000000000000) : ℝ) * (((341 / 100) : ℝ) - u) ^ 8 + ((76275257913267 / 244140625000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 1 * (((341 / 100) : ℝ) - u) ^ 7 + ((79361143252788761 / 78125000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 2 * (((341 / 100) : ℝ) - u) ^ 6 + ((2950242455493236271 / 1562500000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 3 * (((341 / 100) : ℝ) - u) ^ 5 + ((27444433520693503689 / 12500000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 4 * (((341 / 100) : ℝ) - u) ^ 4 + ((2045574935999440228733 / 1250000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 5 * (((341 / 100) : ℝ) - u) ^ 3 + ((2387737302489197484309 / 3125000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 6 * (((341 / 100) : ℝ) - u) ^ 2 + ((51123812577753423312303 / 250000000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 7 * (((341 / 100) : ℝ) - u) ^ 1 + ((240419815577194916371551 / 10000000000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 8 := by positivity
  have hid : ((16421325544351 / 390625000000000000) : ℝ) * (((341 / 100) : ℝ) - u) ^ 8 + ((76275257913267 / 244140625000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 1 * (((341 / 100) : ℝ) - u) ^ 7 + ((79361143252788761 / 78125000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 2 * (((341 / 100) : ℝ) - u) ^ 6 + ((2950242455493236271 / 1562500000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 3 * (((341 / 100) : ℝ) - u) ^ 5 + ((27444433520693503689 / 12500000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 4 * (((341 / 100) : ℝ) - u) ^ 4 + ((2045574935999440228733 / 1250000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 5 * (((341 / 100) : ℝ) - u) ^ 3 + ((2387737302489197484309 / 3125000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 6 * (((341 / 100) : ℝ) - u) ^ 2 + ((51123812577753423312303 / 250000000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 7 * (((341 / 100) : ℝ) - u) ^ 1 + ((240419815577194916371551 / 10000000000000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 8 = (((341 / 100) : ℝ) - ((17 / 5) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1908240773 / 1000000000) : ℝ) + (u - ((17 / 5) : ℝ)) * ((111965827 / 200000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((341 / 100) : ℝ) - ((17 / 5) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_41 {u : ℝ} (hu1 : ((341 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((171 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((382767813 / 200000000) : ℝ) + (u - ((341 / 100) : ℝ)) * ((675328567 / 1205000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((240413315577194916371551 / 10000000000000000000000000000) : ℝ) * (((171 / 50) : ℝ) - u) ^ 8 + ((52440442139515074599762467 / 301250000000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 1 * (((171 / 50) : ℝ) - u) ^ 7 + ((20754636824151754255806133 / 37656250000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 2 * (((171 / 50) : ℝ) - u) ^ 6 + ((75133598447689909600785209 / 75312500000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 3 * (((171 / 50) : ℝ) - u) ^ 5 + ((17027956285781609485336227 / 15062500000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 4 * (((171 / 50) : ℝ) - u) ^ 4 + ((15487265508948129090377549 / 18828125000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 5 * (((171 / 50) : ℝ) - u) ^ 3 + ((1770033787552249513639311 / 4707031250000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 6 * (((171 / 50) : ℝ) - u) ^ 2 + ((465924936290712004958327 / 4707031250000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 7 * (((171 / 50) : ℝ) - u) ^ 1 + ((108420192253026382615531 / 9414062500000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((240413315577194916371551 / 10000000000000000000000000000) : ℝ) * (((171 / 50) : ℝ) - u) ^ 8 + ((52440442139515074599762467 / 301250000000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 1 * (((171 / 50) : ℝ) - u) ^ 7 + ((20754636824151754255806133 / 37656250000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 2 * (((171 / 50) : ℝ) - u) ^ 6 + ((75133598447689909600785209 / 75312500000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 3 * (((171 / 50) : ℝ) - u) ^ 5 + ((17027956285781609485336227 / 15062500000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 4 * (((171 / 50) : ℝ) - u) ^ 4 + ((15487265508948129090377549 / 18828125000000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 5 * (((171 / 50) : ℝ) - u) ^ 3 + ((1770033787552249513639311 / 4707031250000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 6 * (((171 / 50) : ℝ) - u) ^ 2 + ((465924936290712004958327 / 4707031250000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 7 * (((171 / 50) : ℝ) - u) ^ 1 + ((108420192253026382615531 / 9414062500000000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 8 = (((171 / 50) : ℝ) - ((341 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((382767813 / 200000000) : ℝ) + (u - ((341 / 100) : ℝ)) * ((675328567 / 1205000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((171 / 50) : ℝ) - ((341 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_42 {u : ℝ} (hu1 : ((171 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((343 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((479860863 / 250000000) : ℝ) + (u - ((171 / 50) : ℝ)) * ((1357674757 / 2420000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((449854759089321089691 / 39062500000000000000000000) : ℝ) * (((343 / 100) : ℝ) - u) ^ 8 + ((187739584945488633908201 / 2363281250000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 1 * (((343 / 100) : ℝ) - u) ^ 7 + ((565398954016611818895389 / 2363281250000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 2 * (((343 / 100) : ℝ) - u) ^ 6 + ((3895335337580290785647723 / 9453125000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 3 * (((343 / 100) : ℝ) - u) ^ 5 + ((3372585704677511845798867 / 7562500000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 4 * (((343 / 100) : ℝ) - u) ^ 4 + ((11817525455063055888973847 / 37812500000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 5 * (((343 / 100) : ℝ) - u) ^ 3 + ((1320076729393117772147911 / 9453125000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 6 * (((343 / 100) : ℝ) - u) ^ 2 + ((5552744551907490447897269 / 151250000000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 7 * (((343 / 100) : ℝ) - u) ^ 1 + ((5305862094866824283901751 / 1210000000000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((449854759089321089691 / 39062500000000000000000000) : ℝ) * (((343 / 100) : ℝ) - u) ^ 8 + ((187739584945488633908201 / 2363281250000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 1 * (((343 / 100) : ℝ) - u) ^ 7 + ((565398954016611818895389 / 2363281250000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 2 * (((343 / 100) : ℝ) - u) ^ 6 + ((3895335337580290785647723 / 9453125000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 3 * (((343 / 100) : ℝ) - u) ^ 5 + ((3372585704677511845798867 / 7562500000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 4 * (((343 / 100) : ℝ) - u) ^ 4 + ((11817525455063055888973847 / 37812500000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 5 * (((343 / 100) : ℝ) - u) ^ 3 + ((1320076729393117772147911 / 9453125000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 6 * (((343 / 100) : ℝ) - u) ^ 2 + ((5552744551907490447897269 / 151250000000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 7 * (((343 / 100) : ℝ) - u) ^ 1 + ((5305862094866824283901751 / 1210000000000000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 8 = (((343 / 100) : ℝ) - ((171 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((479860863 / 250000000) : ℝ) + (u - ((171 / 50) : ℝ)) * ((1357674757 / 2420000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((343 / 100) : ℝ) - ((171 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_43 {u : ℝ} (hu1 : ((343 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((86 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1925053679 / 1000000000) : ℝ) + (u - ((343 / 100) : ℝ)) * ((272928697 / 486000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((43842785907990283338031 / 10000000000000000000000000000) : ℝ) * (((86 / 25) : ℝ) - u) ^ 8 + ((8459864546419474571381939 / 303750000000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 1 * (((86 / 25) : ℝ) - u) ^ 7 + ((5895656620667552909500673 / 75937500000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 2 * (((86 / 25) : ℝ) - u) ^ 6 + ((1599851318278602715601353 / 12656250000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 3 * (((86 / 25) : ℝ) - u) ^ 5 + ((128490635796875782020371 / 949218750000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 4 * (((86 / 25) : ℝ) - u) ^ 4 + ((119677929105218879003443 / 1186523437500000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 5 * (((86 / 25) : ℝ) - u) ^ 3 + ((5144666030721510511931 / 98876953125000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 6 * (((86 / 25) : ℝ) - u) ^ 2 + ((2496356549389144321717 / 148315429687500000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 7 * (((86 / 25) : ℝ) - u) ^ 1 + ((47034646190702982749 / 18539428710937500000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((43842785907990283338031 / 10000000000000000000000000000) : ℝ) * (((86 / 25) : ℝ) - u) ^ 8 + ((8459864546419474571381939 / 303750000000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 1 * (((86 / 25) : ℝ) - u) ^ 7 + ((5895656620667552909500673 / 75937500000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 2 * (((86 / 25) : ℝ) - u) ^ 6 + ((1599851318278602715601353 / 12656250000000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 3 * (((86 / 25) : ℝ) - u) ^ 5 + ((128490635796875782020371 / 949218750000000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 4 * (((86 / 25) : ℝ) - u) ^ 4 + ((119677929105218879003443 / 1186523437500000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 5 * (((86 / 25) : ℝ) - u) ^ 3 + ((5144666030721510511931 / 98876953125000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 6 * (((86 / 25) : ℝ) - u) ^ 2 + ((2496356549389144321717 / 148315429687500000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 7 * (((86 / 25) : ℝ) - u) ^ 1 + ((47034646190702982749 / 18539428710937500000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 8 = (((86 / 25) : ℝ) - ((343 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((1925053679 / 1000000000) : ℝ) + (u - ((343 / 100) : ℝ)) * ((272928697 / 486000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((86 / 25) : ℝ) - ((343 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_44 {u : ℝ} (hu1 : ((86 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((69 / 20) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((241333687 / 125000000) : ℝ) + (u - ((86 / 25) : ℝ)) * ((274312799 / 488000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((193543772301311143 / 76293945312500000000000) : ℝ) * (((69 / 20) : ℝ) - u) ^ 8 + ((137101674096324903337 / 7446289062500000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 1 * (((69 / 20) : ℝ) - u) ^ 7 + ((187947452679064819539 / 2978515625000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 2 * (((69 / 20) : ℝ) - u) ^ 6 + ((319174986317823234927 / 2382812500000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 3 * (((69 / 20) : ℝ) - u) ^ 5 + ((72465429656108667717 / 381250000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 4 * (((69 / 20) : ℝ) - u) ^ 4 + ((550416518896035159199 / 3050000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 5 * (((69 / 20) : ℝ) - u) ^ 3 + ((133650191584640373179 / 1220000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 6 * (((69 / 20) : ℝ) - u) ^ 2 + ((37351936075220756671 / 976000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 7 * (((69 / 20) : ℝ) - u) ^ 1 + ((9112446940361729091 / 1561600000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((193543772301311143 / 76293945312500000000000) : ℝ) * (((69 / 20) : ℝ) - u) ^ 8 + ((137101674096324903337 / 7446289062500000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 1 * (((69 / 20) : ℝ) - u) ^ 7 + ((187947452679064819539 / 2978515625000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 2 * (((69 / 20) : ℝ) - u) ^ 6 + ((319174986317823234927 / 2382812500000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 3 * (((69 / 20) : ℝ) - u) ^ 5 + ((72465429656108667717 / 381250000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 4 * (((69 / 20) : ℝ) - u) ^ 4 + ((550416518896035159199 / 3050000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 5 * (((69 / 20) : ℝ) - u) ^ 3 + ((133650191584640373179 / 1220000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 6 * (((69 / 20) : ℝ) - u) ^ 2 + ((37351936075220756671 / 976000000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 7 * (((69 / 20) : ℝ) - u) ^ 1 + ((9112446940361729091 / 1561600000000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 8 = (((69 / 20) : ℝ) - ((86 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((241333687 / 125000000) : ℝ) + (u - ((86 / 25) : ℝ)) * ((274312799 / 488000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((69 / 20) : ℝ) - ((86 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_45 {u : ℝ} (hu1 : ((69 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((173 / 50) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((96814533 / 50000000) : ℝ) + (u - ((69 / 20) : ℝ)) * ((172304619 / 306250000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((149382172792815231 / 25600000000000000000000) : ℝ) * (((173 / 50) : ℝ) - u) ^ 8 + ((39188052371990658651 / 784000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 1 * (((173 / 50) : ℝ) - u) ^ 7 + ((26817292292614737513 / 140000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 2 * (((173 / 50) : ℝ) - u) ^ 6 + ((298435912278678116479 / 700000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 3 * (((173 / 50) : ℝ) - u) ^ 5 + ((419581858293569120729 / 700000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 4 * (((173 / 50) : ℝ) - u) ^ 4 + ((2373827266299237866291 / 4375000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 5 * (((173 / 50) : ℝ) - u) ^ 3 + ((841458573705753943979 / 2734375000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 6 * (((173 / 50) : ℝ) - u) ^ 2 + ((2726889275246284196577 / 27343750000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 7 * (((173 / 50) : ℝ) - u) ^ 1 + ((27014502252589204075539 / 1914062500000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 8 := by positivity
  have hid : ((149382172792815231 / 25600000000000000000000) : ℝ) * (((173 / 50) : ℝ) - u) ^ 8 + ((39188052371990658651 / 784000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 1 * (((173 / 50) : ℝ) - u) ^ 7 + ((26817292292614737513 / 140000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 2 * (((173 / 50) : ℝ) - u) ^ 6 + ((298435912278678116479 / 700000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 3 * (((173 / 50) : ℝ) - u) ^ 5 + ((419581858293569120729 / 700000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 4 * (((173 / 50) : ℝ) - u) ^ 4 + ((2373827266299237866291 / 4375000000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 5 * (((173 / 50) : ℝ) - u) ^ 3 + ((841458573705753943979 / 2734375000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 6 * (((173 / 50) : ℝ) - u) ^ 2 + ((2726889275246284196577 / 27343750000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 7 * (((173 / 50) : ℝ) - u) ^ 1 + ((27014502252589204075539 / 1914062500000000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 8 = (((173 / 50) : ℝ) - ((69 / 20) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((96814533 / 50000000) : ℝ) + (u - ((69 / 20) : ℝ)) * ((172304619 / 306250000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((173 / 50) : ℝ) - ((69 / 20) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_46 {u : ℝ} (hu1 : ((173 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((347 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((970958467 / 500000000) : ℝ) + (u - ((173 / 50) : ℝ)) * ((92350867 / 164000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((551287992399779675011 / 39062500000000000000000000) : ℝ) * (((347 / 100) : ℝ) - u) ^ 8 + ((97062682676254410503853 / 800781250000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 1 * (((347 / 100) : ℝ) - u) ^ 7 + ((45858740151872212102817 / 100097656250000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 2 * (((347 / 100) : ℝ) - u) ^ 6 + ((3182895403239168792999591 / 3203125000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 3 * (((347 / 100) : ℝ) - u) ^ 5 + ((3461329326182501900068287 / 2562500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 4 * (((347 / 100) : ℝ) - u) ^ 4 + ((15080100869558548322678611 / 12812500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 5 * (((347 / 100) : ℝ) - u) ^ 3 + ((8217490318814717112979401 / 12812500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 6 * (((347 / 100) : ℝ) - u) ^ 2 + ((10233712627082694413117433 / 51250000000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 7 * (((347 / 100) : ℝ) - u) ^ 1 + ((11143533165822619397028231 / 410000000000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 8 := by positivity
  have hid : ((551287992399779675011 / 39062500000000000000000000) : ℝ) * (((347 / 100) : ℝ) - u) ^ 8 + ((97062682676254410503853 / 800781250000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 1 * (((347 / 100) : ℝ) - u) ^ 7 + ((45858740151872212102817 / 100097656250000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 2 * (((347 / 100) : ℝ) - u) ^ 6 + ((3182895403239168792999591 / 3203125000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 3 * (((347 / 100) : ℝ) - u) ^ 5 + ((3461329326182501900068287 / 2562500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 4 * (((347 / 100) : ℝ) - u) ^ 4 + ((15080100869558548322678611 / 12812500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 5 * (((347 / 100) : ℝ) - u) ^ 3 + ((8217490318814717112979401 / 12812500000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 6 * (((347 / 100) : ℝ) - u) ^ 2 + ((10233712627082694413117433 / 51250000000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 7 * (((347 / 100) : ℝ) - u) ^ 1 + ((11143533165822619397028231 / 410000000000000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 8 = (((347 / 100) : ℝ) - ((173 / 50) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((970958467 / 500000000) : ℝ) + (u - ((173 / 50) : ℝ)) * ((92350867 / 164000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((347 / 100) : ℝ) - ((173 / 50) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_47 {u : ℝ} (hu1 : ((347 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((87 / 25) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((389509617 / 200000000) : ℝ) + (u - ((347 / 100) : ℝ)) * ((1392042793 / 2470000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((271787760142015107244591 / 10000000000000000000000000000) : ℝ) * (((87 / 25) : ℝ) - u) ^ 8 + ((71176893765901182002242443 / 308750000000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 1 * (((87 / 25) : ℝ) - u) ^ 7 + ((33087691984989637506058499 / 38593750000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 2 * (((87 / 25) : ℝ) - u) ^ 6 + ((70424022013918195625034457 / 38593750000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 3 * (((87 / 25) : ℝ) - u) ^ 5 + ((4688922473158775236848493 / 1929687500000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 4 * (((87 / 25) : ℝ) - u) ^ 4 + ((2499019915118952582380331 / 1206054687500000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 5 * (((87 / 25) : ℝ) - u) ^ 3 + ((333041693309585109110913 / 301513671875000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 6 * (((87 / 25) : ℝ) - u) ^ 2 + ((6339973817427501318307 / 18844604492187500000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 7 * (((87 / 25) : ℝ) - u) ^ 1 + ((1689090154261409026697 / 37689208984375000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((271787760142015107244591 / 10000000000000000000000000000) : ℝ) * (((87 / 25) : ℝ) - u) ^ 8 + ((71176893765901182002242443 / 308750000000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 1 * (((87 / 25) : ℝ) - u) ^ 7 + ((33087691984989637506058499 / 38593750000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 2 * (((87 / 25) : ℝ) - u) ^ 6 + ((70424022013918195625034457 / 38593750000000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 3 * (((87 / 25) : ℝ) - u) ^ 5 + ((4688922473158775236848493 / 1929687500000000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 4 * (((87 / 25) : ℝ) - u) ^ 4 + ((2499019915118952582380331 / 1206054687500000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 5 * (((87 / 25) : ℝ) - u) ^ 3 + ((333041693309585109110913 / 301513671875000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 6 * (((87 / 25) : ℝ) - u) ^ 2 + ((6339973817427501318307 / 18844604492187500000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 7 * (((87 / 25) : ℝ) - u) ^ 1 + ((1689090154261409026697 / 37689208984375000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 8 = (((87 / 25) : ℝ) - ((347 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((389509617 / 200000000) : ℝ) + (u - ((347 / 100) : ℝ)) * ((1392042793 / 2470000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((87 / 25) : ℝ) - ((347 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_48 {u : ℝ} (hu1 : ((87 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((349 / 100) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((976591943 / 500000000) : ℝ) + (u - ((87 / 25) : ℝ)) * ((69938847 / 124000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6838388317875770351 / 152587890625000000000000) : ℝ) * (((349 / 100) : ℝ) - u) ^ 8 + ((889744577641215062387 / 2365112304687500000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 1 * (((349 / 100) : ℝ) - u) ^ 7 + ((52331395186851426279961 / 37841796875000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 2 * (((349 / 100) : ℝ) - u) ^ 6 + ((440011055895892056105469 / 151367187500000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 3 * (((349 / 100) : ℝ) - u) ^ 5 + ((925346611791190302100469 / 242187500000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 4 * (((349 / 100) : ℝ) - u) ^ 4 + ((15572028196313631404198127 / 4843750000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 5 * (((349 / 100) : ℝ) - u) ^ 3 + ((8189706731979827937127813 / 4843750000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 6 * (((349 / 100) : ℝ) - u) ^ 2 + ((19688356028065806282009197 / 38750000000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 7 * (((349 / 100) : ℝ) - u) ^ 1 + ((20703234113045849745036161 / 310000000000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 8 := by positivity
  have hid : ((6838388317875770351 / 152587890625000000000000) : ℝ) * (((349 / 100) : ℝ) - u) ^ 8 + ((889744577641215062387 / 2365112304687500000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 1 * (((349 / 100) : ℝ) - u) ^ 7 + ((52331395186851426279961 / 37841796875000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 2 * (((349 / 100) : ℝ) - u) ^ 6 + ((440011055895892056105469 / 151367187500000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 3 * (((349 / 100) : ℝ) - u) ^ 5 + ((925346611791190302100469 / 242187500000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 4 * (((349 / 100) : ℝ) - u) ^ 4 + ((15572028196313631404198127 / 4843750000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 5 * (((349 / 100) : ℝ) - u) ^ 3 + ((8189706731979827937127813 / 4843750000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 6 * (((349 / 100) : ℝ) - u) ^ 2 + ((19688356028065806282009197 / 38750000000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 7 * (((349 / 100) : ℝ) - u) ^ 1 + ((20703234113045849745036161 / 310000000000000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 8 = (((349 / 100) : ℝ) - ((87 / 25) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((976591943 / 500000000) : ℝ) + (u - ((87 / 25) : ℝ)) * ((69938847 / 124000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((349 / 100) : ℝ) - ((87 / 25) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma low_chain_49 {u : ℝ} (hu1 : ((349 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((7 / 2) : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((489706029 / 250000000) : ℝ) + (u - ((349 / 100) : ℝ)) * ((2822221 / 5000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((667842229453091927259231 / 10000000000000000000000000000) : ℝ) * (((7 / 2) : ℝ) - u) ^ 8 + ((1112503565059400939771 / 2000000000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 1 * (((7 / 2) : ℝ) - u) ^ 7 + ((12674660511380521287 / 6250000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 2 * (((7 / 2) : ℝ) - u) ^ 6 + ((84524442089080923233 / 20000000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 3 * (((7 / 2) : ℝ) - u) ^ 5 + ((880934630708895179 / 160000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 4 * (((7 / 2) : ℝ) - u) ^ 4 + ((7345859948494937 / 1600000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 5 * (((7 / 2) : ℝ) - u) ^ 3 + ((191424300781441 / 80000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 6 * (((7 / 2) : ℝ) - u) ^ 2 + ((2280194426687 / 3200000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 7 * (((7 / 2) : ℝ) - u) ^ 1 + ((23762433707 / 256000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 8 := by positivity
  have hid : ((667842229453091927259231 / 10000000000000000000000000000) : ℝ) * (((7 / 2) : ℝ) - u) ^ 8 + ((1112503565059400939771 / 2000000000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 1 * (((7 / 2) : ℝ) - u) ^ 7 + ((12674660511380521287 / 6250000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 2 * (((7 / 2) : ℝ) - u) ^ 6 + ((84524442089080923233 / 20000000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 3 * (((7 / 2) : ℝ) - u) ^ 5 + ((880934630708895179 / 160000000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 4 * (((7 / 2) : ℝ) - u) ^ 4 + ((7345859948494937 / 1600000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 5 * (((7 / 2) : ℝ) - u) ^ 3 + ((191424300781441 / 80000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 6 * (((7 / 2) : ℝ) - u) ^ 2 + ((2280194426687 / 3200000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 7 * (((7 / 2) : ℝ) - u) ^ 1 + ((23762433707 / 256000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 8 = (((7 / 2) : ℝ) - ((349 / 100) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((489706029 / 250000000) : ℝ) + (u - ((349 / 100) : ℝ)) * ((2822221 / 5000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((7 / 2) : ℝ) - ((349 / 100) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

-- low extension [7/2,4]
private lemma low_ext_poly {u : ℝ} (hu1 : ((7 / 2) : ℝ) ≤ u) (hu2 : u ≤ (4 : ℝ)) :
    0 ≤ u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((982234279 / 500000000) : ℝ) + (u - ((7 / 2) : ℝ)) * ((70893 / 125000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((23762433707 / 256000000000000) : ℝ) * ((4 : ℝ) - u) ^ 8 + ((57180211427 / 64000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 1 * ((4 : ℝ) - u) ^ 7 + ((214266634743 / 16000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 2 * ((4 : ℝ) - u) ^ 6 + ((1803300719089 / 32000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 3 * ((4 : ℝ) - u) ^ 5 + ((40826144113 / 400000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 4 * ((4 : ℝ) - u) ^ 4 + ((14441158983 / 160000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 5 * ((4 : ℝ) - u) ^ 3 + ((9451519593 / 250000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 6 * ((4 : ℝ) - u) ^ 2 + ((11789383279 / 2000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 7 * ((4 : ℝ) - u) ^ 1 + ((501709 / 250000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 8 := by positivity
  have hid : ((23762433707 / 256000000000000) : ℝ) * ((4 : ℝ) - u) ^ 8 + ((57180211427 / 64000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 1 * ((4 : ℝ) - u) ^ 7 + ((214266634743 / 16000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 2 * ((4 : ℝ) - u) ^ 6 + ((1803300719089 / 32000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 3 * ((4 : ℝ) - u) ^ 5 + ((40826144113 / 400000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 4 * ((4 : ℝ) - u) ^ 4 + ((14441158983 / 160000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 5 * ((4 : ℝ) - u) ^ 3 + ((9451519593 / 250000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 6 * ((4 : ℝ) - u) ^ 2 + ((11789383279 / 2000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 7 * ((4 : ℝ) - u) ^ 1 + ((501709 / 250000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 8 = ((4 : ℝ) - ((7 / 2) : ℝ)) ^ 8 * (u * (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - (((982234279 / 500000000) : ℝ) + (u - ((7 / 2) : ℝ)) * ((70893 / 125000) : ℝ))) := by ring
  have hpos : (0:ℝ) < ((4 : ℝ) - ((7 / 2) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

-- low const [4,12501/2500]
private lemma low_const_poly_p0 {u : ℝ} (hu1 : (4 : ℝ) ≤ u) (hu2 : u ≤ ((82501 / 20000) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((210641209 / 1000000000000) : ℝ) * (((82501 / 20000) : ℝ) - u) ^ 7 + ((12674083168111 / 10000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 1 * (((82501 / 20000) : ℝ) - u) ^ 6 + ((626856381306276499 / 200000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 2 * (((82501 / 20000) : ℝ) - u) ^ 5 + ((163386012751186045571 / 40000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 3 * (((82501 / 20000) : ℝ) - u) ^ 4 + ((19080471796024552714496063 / 6400000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 4 * (((82501 / 20000) : ℝ) - u) ^ 3 + ((1905183876223678220993256518931 / 1600000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 5 * (((82501 / 20000) : ℝ) - u) ^ 2 + ((300191827116955699627636467588609 / 1280000000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 6 * (((82501 / 20000) : ℝ) - u) ^ 1 + ((22999259482229940084115902779935396731 / 1280000000000000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 7 := by positivity
  have hid : ((210641209 / 1000000000000) : ℝ) * (((82501 / 20000) : ℝ) - u) ^ 7 + ((12674083168111 / 10000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 1 * (((82501 / 20000) : ℝ) - u) ^ 6 + ((626856381306276499 / 200000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 2 * (((82501 / 20000) : ℝ) - u) ^ 5 + ((163386012751186045571 / 40000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 3 * (((82501 / 20000) : ℝ) - u) ^ 4 + ((19080471796024552714496063 / 6400000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 4 * (((82501 / 20000) : ℝ) - u) ^ 3 + ((1905183876223678220993256518931 / 1600000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 5 * (((82501 / 20000) : ℝ) - u) ^ 2 + ((300191827116955699627636467588609 / 1280000000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 6 * (((82501 / 20000) : ℝ) - u) ^ 1 + ((22999259482229940084115902779935396731 / 1280000000000000000000000000000000000000000) : ℝ) * (u - (4 : ℝ)) ^ 7 = (((82501 / 20000) : ℝ) - (4 : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((82501 / 20000) : ℝ) - (4 : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly_p1 {u : ℝ} (hu1 : ((82501 / 20000) : ℝ) ≤ u) (hu2 : u ≤ ((66501 / 16000) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((22999259482229940084115902779935396731 / 1280000000000000000000000000000000000000000) : ℝ) * (((66501 / 16000) : ℝ) - u) ^ 7 + ((100956450952218440663284025941825977117 / 1024000000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 1 * (((66501 / 16000) : ℝ) - u) ^ 6 + ((183720140625639605285054405878104531351 / 819200000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 2 * (((66501 / 16000) : ℝ) - u) ^ 5 + ((35739853169866007015374907352174377117 / 131072000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 3 * (((66501 / 16000) : ℝ) - u) ^ 4 + ((20023191632021144662362641960244577117 / 104857600000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 4 * (((66501 / 16000) : ℝ) - u) ^ 3 + ((32707568615369889871958036870736331351 / 419430400000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 5 * (((66501 / 16000) : ℝ) - u) ^ 2 + ((6111338446558952393595398182176977117 / 335544320000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 6 * (((66501 / 16000) : ℝ) - u) ^ 1 + ((579960152047599462462317068005596731 / 268435456000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 7 := by positivity
  have hid : ((22999259482229940084115902779935396731 / 1280000000000000000000000000000000000000000) : ℝ) * (((66501 / 16000) : ℝ) - u) ^ 7 + ((100956450952218440663284025941825977117 / 1024000000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 1 * (((66501 / 16000) : ℝ) - u) ^ 6 + ((183720140625639605285054405878104531351 / 819200000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 2 * (((66501 / 16000) : ℝ) - u) ^ 5 + ((35739853169866007015374907352174377117 / 131072000000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 3 * (((66501 / 16000) : ℝ) - u) ^ 4 + ((20023191632021144662362641960244577117 / 104857600000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 4 * (((66501 / 16000) : ℝ) - u) ^ 3 + ((32707568615369889871958036870736331351 / 419430400000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 5 * (((66501 / 16000) : ℝ) - u) ^ 2 + ((6111338446558952393595398182176977117 / 335544320000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 6 * (((66501 / 16000) : ℝ) - u) ^ 1 + ((579960152047599462462317068005596731 / 268435456000000000000000000000000000000000) : ℝ) * (u - ((82501 / 20000) : ℝ)) ^ 7 = (((66501 / 16000) : ℝ) - ((82501 / 20000) : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((66501 / 16000) : ℝ) - ((82501 / 20000) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly_p2 {u : ℝ} (hu1 : ((66501 / 16000) : ℝ) ≤ u) (hu2 : u ≤ ((167503 / 40000) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((579960152047599462462317068005596731 / 268435456000000000000000000000000000000000) : ℝ) * (((167503 / 40000) : ℝ) - u) ^ 7 + ((8075928428548076398990301015841931351 / 671088640000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 1 * (((167503 / 40000) : ℝ) - u) ^ 6 + ((68629047492932133664824717255264982159 / 1677721600000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 2 * (((167503 / 40000) : ℝ) - u) ^ 5 + ((84730205309035310755477308911120582159 / 838860800000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 3 * (((167503 / 40000) : ℝ) - u) ^ 4 + ((335627931317746195336822168490432546477 / 2097152000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 4 * (((167503 / 40000) : ℝ) - u) ^ 3 + ((3879761693684679779118322098773066118293 / 26214400000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 5 * (((167503 / 40000) : ℝ) - u) ^ 2 + ((4748611815879555202693331053117775318293 / 65536000000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 6 * (((167503 / 40000) : ℝ) - u) ^ 1 + ((2379455604479307152611341187809151650697 / 163840000000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 7 := by positivity
  have hid : ((579960152047599462462317068005596731 / 268435456000000000000000000000000000000000) : ℝ) * (((167503 / 40000) : ℝ) - u) ^ 7 + ((8075928428548076398990301015841931351 / 671088640000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 1 * (((167503 / 40000) : ℝ) - u) ^ 6 + ((68629047492932133664824717255264982159 / 1677721600000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 2 * (((167503 / 40000) : ℝ) - u) ^ 5 + ((84730205309035310755477308911120582159 / 838860800000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 3 * (((167503 / 40000) : ℝ) - u) ^ 4 + ((335627931317746195336822168490432546477 / 2097152000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 4 * (((167503 / 40000) : ℝ) - u) ^ 3 + ((3879761693684679779118322098773066118293 / 26214400000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 5 * (((167503 / 40000) : ℝ) - u) ^ 2 + ((4748611815879555202693331053117775318293 / 65536000000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 6 * (((167503 / 40000) : ℝ) - u) ^ 1 + ((2379455604479307152611341187809151650697 / 163840000000000000000000000000000000000000000) : ℝ) * (u - ((66501 / 16000) : ℝ)) ^ 7 = (((167503 / 40000) : ℝ) - ((66501 / 16000) : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((167503 / 40000) : ℝ) - ((66501 / 16000) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly_p3 {u : ℝ} (hu1 : ((167503 / 40000) : ℝ) ≤ u) (hu2 : u ≤ ((42501 / 10000) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((2379455604479307152611341187809151650697 / 163840000000000000000000000000000000000000000) : ℝ) * (((42501 / 10000) : ℝ) - u) ^ 7 + ((6556377153666918547842877419600827018293 / 40960000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 1 * (((42501 / 10000) : ℝ) - u) ^ 6 + ((7458505509971629879943858886541033518293 / 10240000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 2 * (((42501 / 10000) : ℝ) - u) ^ 5 + ((901299214288778257761174666745404446477 / 512000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 3 * (((42501 / 10000) : ℝ) - u) ^ 4 + ((313703869782972745689127713226060982159 / 128000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 4 * (((42501 / 10000) : ℝ) - u) ^ 3 + ((316469892078580231581871079656520482159 / 160000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 5 * (((42501 / 10000) : ℝ) - u) ^ 2 + ((34469338539771016355215704430353331351 / 40000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 6 * (((42501 / 10000) : ℝ) - u) ^ 1 + ((1570829755212707948547397771830896731 / 10000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 7 := by positivity
  have hid : ((2379455604479307152611341187809151650697 / 163840000000000000000000000000000000000000000) : ℝ) * (((42501 / 10000) : ℝ) - u) ^ 7 + ((6556377153666918547842877419600827018293 / 40960000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 1 * (((42501 / 10000) : ℝ) - u) ^ 6 + ((7458505509971629879943858886541033518293 / 10240000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 2 * (((42501 / 10000) : ℝ) - u) ^ 5 + ((901299214288778257761174666745404446477 / 512000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 3 * (((42501 / 10000) : ℝ) - u) ^ 4 + ((313703869782972745689127713226060982159 / 128000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 4 * (((42501 / 10000) : ℝ) - u) ^ 3 + ((316469892078580231581871079656520482159 / 160000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 5 * (((42501 / 10000) : ℝ) - u) ^ 2 + ((34469338539771016355215704430353331351 / 40000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 6 * (((42501 / 10000) : ℝ) - u) ^ 1 + ((1570829755212707948547397771830896731 / 10000000000000000000000000000000000000000) : ℝ) * (u - ((167503 / 40000) : ℝ)) ^ 7 = (((42501 / 10000) : ℝ) - ((167503 / 40000) : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((42501 / 10000) : ℝ) - ((167503 / 40000) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly_p4 {u : ℝ} (hu1 : ((42501 / 10000) : ℝ) ≤ u) (hu2 : u ≤ ((22501 / 5000) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((1570829755212707948547397771830896731 / 10000000000000000000000000000000000000000) : ℝ) * (((22501 / 5000) : ℝ) - u) ^ 7 + ((10254851446336880921971608791864027117 / 5000000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 1 * (((22501 / 5000) : ℝ) - u) ^ 6 + ((26768839343030353478195944239285331351 / 2500000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 2 * (((22501 / 5000) : ℝ) - u) ^ 5 + ((7240154492277705069752862891509527117 / 250000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 3 * (((22501 / 5000) : ℝ) - u) ^ 4 + ((5526708233026501272449213852107277117 / 125000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 4 * (((22501 / 5000) : ℝ) - u) ^ 3 + ((12001631192598451747282984759665081351 / 312500000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 5 * (((22501 / 5000) : ℝ) - u) ^ 2 + ((2760508688393767053903166719852777117 / 156250000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 6 * (((22501 / 5000) : ℝ) - u) ^ 1 + ((260007506992351824873669982428646731 / 78125000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 7 := by positivity
  have hid : ((1570829755212707948547397771830896731 / 10000000000000000000000000000000000000000) : ℝ) * (((22501 / 5000) : ℝ) - u) ^ 7 + ((10254851446336880921971608791864027117 / 5000000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 1 * (((22501 / 5000) : ℝ) - u) ^ 6 + ((26768839343030353478195944239285331351 / 2500000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 2 * (((22501 / 5000) : ℝ) - u) ^ 5 + ((7240154492277705069752862891509527117 / 250000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 3 * (((22501 / 5000) : ℝ) - u) ^ 4 + ((5526708233026501272449213852107277117 / 125000000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 4 * (((22501 / 5000) : ℝ) - u) ^ 3 + ((12001631192598451747282984759665081351 / 312500000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 5 * (((22501 / 5000) : ℝ) - u) ^ 2 + ((2760508688393767053903166719852777117 / 156250000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 6 * (((22501 / 5000) : ℝ) - u) ^ 1 + ((260007506992351824873669982428646731 / 78125000000000000000000000000000000000) : ℝ) * (u - ((42501 / 10000) : ℝ)) ^ 7 = (((22501 / 5000) : ℝ) - ((42501 / 10000) : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((22501 / 5000) : ℝ) - ((42501 / 10000) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly_p5 {u : ℝ} (hu1 : ((22501 / 5000) : ℝ) ≤ u) (hu2 : u ≤ ((12501 / 2500) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((260007506992351824873669982428646731 / 78125000000000000000000000000000000000) : ℝ) * (((12501 / 2500) : ℝ) - u) ^ 7 + ((1349824479222810634221951455574402117 / 39062500000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 1 * (((12501 / 2500) : ℝ) - u) ^ 6 + ((2863473405766284919537402620332331351 / 19531250000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 2 * (((12501 / 2500) : ℝ) - u) ^ 5 + ((635733697461454801892233208734652117 / 1953125000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 3 * (((12501 / 2500) : ℝ) - u) ^ 4 + ((389895955054279008330306039571027117 / 976562500000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 4 * (((12501 / 2500) : ℝ) - u) ^ 3 + ((627111364919918584493480832234706351 / 2441406250000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 5 * (((12501 / 2500) : ℝ) - u) ^ 2 + ((82773429961972073999791000381277117 / 1220703125000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 6 * (((12501 / 2500) : ℝ) - u) ^ 1 + ((1221350960592823295469515021731 / 610351562500000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 7 := by positivity
  have hid : ((260007506992351824873669982428646731 / 78125000000000000000000000000000000000) : ℝ) * (((12501 / 2500) : ℝ) - u) ^ 7 + ((1349824479222810634221951455574402117 / 39062500000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 1 * (((12501 / 2500) : ℝ) - u) ^ 6 + ((2863473405766284919537402620332331351 / 19531250000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 2 * (((12501 / 2500) : ℝ) - u) ^ 5 + ((635733697461454801892233208734652117 / 1953125000000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 3 * (((12501 / 2500) : ℝ) - u) ^ 4 + ((389895955054279008330306039571027117 / 976562500000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 4 * (((12501 / 2500) : ℝ) - u) ^ 3 + ((627111364919918584493480832234706351 / 2441406250000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 5 * (((12501 / 2500) : ℝ) - u) ^ 2 + ((82773429961972073999791000381277117 / 1220703125000000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 6 * (((12501 / 2500) : ℝ) - u) ^ 1 + ((1221350960592823295469515021731 / 610351562500000000000000000000000000) : ℝ) * (u - ((22501 / 5000) : ℝ)) ^ 7 = (((12501 / 2500) : ℝ) - ((22501 / 5000) : ℝ)) ^ 7 * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((12501 / 2500) : ℝ) - ((22501 / 5000) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_const_poly {u : ℝ} (hu1 : (4 : ℝ) ≤ u) (hu2 : u ≤ ((12501 / 2500) : ℝ)) :
    0 ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) - ((2809 / 5000) : ℝ) := by
  rcases le_total u ((82501 / 20000) : ℝ) with h | h
  · exact low_const_poly_p0 hu1 h
  rcases le_total u ((66501 / 16000) : ℝ) with h | h
  · exact low_const_poly_p1 (by linarith) h
  rcases le_total u ((167503 / 40000) : ℝ) with h | h
  · exact low_const_poly_p2 (by linarith) h
  rcases le_total u ((42501 / 10000) : ℝ) with h | h
  · exact low_const_poly_p3 (by linarith) h
  rcases le_total u ((22501 / 5000) : ℝ) with h | h
  · exact low_const_poly_p4 (by linarith) h
  exact low_const_poly_p5 (by linarith) hu2

-- mid: log bound half 1 [12459/5000,5/2]
private lemma mid_log_half1_p0 {u : ℝ} (hu1 : ((12459 / 5000) : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((2960856915832977781814972732982493227042707309759604719 / 943883433551953125000000000000000000000000000000000000) : ℝ) * (((5 / 2) : ℝ) - u) ^ 8 + ((18864434496792734002052776596646351109066608633971379 / 755106746841562500000000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 1 * (((5 / 2) : ℝ) - u) ^ 7 + ((13145601268308342748021739577625424700534983477891 / 151021349368312500000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 2 * (((5 / 2) : ℝ) - u) ^ 6 + ((2791708014728105478706451534010785232509335763 / 16108943932620000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 3 * (((5 / 2) : ℝ) - u) ^ 5 + ((2079332829176981393151632328441686248561 / 9642465504000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 4 * (((5 / 2) : ℝ) - u) ^ 4 + ((1609516265604933626771621783841298480367 / 9372476469888000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 5 * (((5 / 2) : ℝ) - u) ^ 3 + ((961288666135836635019921244585592293 / 11246971763865600000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 6 * (((5 / 2) : ℝ) - u) ^ 2 + ((15622372556089081873280851462657 / 642684100792320000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 7 * (((5 / 2) : ℝ) - u) ^ 1 + ((1088519762798092376589005921 / 359903096443699200000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 8 := by positivity
  have hid : ((2960856915832977781814972732982493227042707309759604719 / 943883433551953125000000000000000000000000000000000000) : ℝ) * (((5 / 2) : ℝ) - u) ^ 8 + ((18864434496792734002052776596646351109066608633971379 / 755106746841562500000000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 1 * (((5 / 2) : ℝ) - u) ^ 7 + ((13145601268308342748021739577625424700534983477891 / 151021349368312500000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 2 * (((5 / 2) : ℝ) - u) ^ 6 + ((2791708014728105478706451534010785232509335763 / 16108943932620000000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 3 * (((5 / 2) : ℝ) - u) ^ 5 + ((2079332829176981393151632328441686248561 / 9642465504000000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 4 * (((5 / 2) : ℝ) - u) ^ 4 + ((1609516265604933626771621783841298480367 / 9372476469888000000000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 5 * (((5 / 2) : ℝ) - u) ^ 3 + ((961288666135836635019921244585592293 / 11246971763865600000000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 6 * (((5 / 2) : ℝ) - u) ^ 2 + ((15622372556089081873280851462657 / 642684100792320000000000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 7 * (((5 / 2) : ℝ) - u) ^ 1 + ((1088519762798092376589005921 / 359903096443699200000000000) : ℝ) * (u - ((12459 / 5000) : ℝ)) ^ 8 = (((5 / 2) : ℝ) - ((12459 / 5000) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((5 / 2) : ℝ) - ((12459 / 5000) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half1 {u : ℝ} (hu1 : ((12459 / 5000) : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((1 / 4) : ℝ))^5 - (((21567641742349 / 96653663595720) : ℝ)) * (u + ((1 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((9 / 4) : ℝ))^1 * (u + ((1 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((9 / 4) : ℝ))^3 * (u + ((1 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((9 / 4) : ℝ))^5 - (((1 / 29160) : ℝ)) * (u - ((9 / 4) : ℝ))^2 * (u + ((1 / 4) : ℝ))^3 := by
  exact mid_log_half1_p0 (by linarith) hu2

-- mid: log bound half 2 [5/2,3]
private lemma mid_log_half2_p0 {u : ℝ} (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ ((11 / 4) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((677039558011090072828692701908314234499 / 97096759123171238471235993600000000000) : ℝ) * (((11 / 4) : ℝ) - u) ^ 8 + ((598450020713355037237921402912188085375427 / 12622578686012261001260679168000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 1 * (((11 / 4) : ℝ) - u) ^ 7 + ((45219212322215009565173526465282747223474897 / 328187045836318786032777658368000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 2 * (((11 / 4) : ℝ) - u) ^ 6 + ((1896930863019261291028655471978240926414014977 / 8532863191744288436852219117568000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 3 * (((11 / 4) : ℝ) - u) ^ 5 + ((2170033958314960739342469339481726613731643 / 10038662578522692278649669550080000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 4 * (((11 / 4) : ℝ) - u) ^ 4 + ((2489602420405265294606627477565886157078611 / 19392870890327928265573225267200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 5 * (((11 / 4) : ℝ) - u) ^ 3 + ((23910341050349927662947502711528608743978821 / 533303949484018027303263694848000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 6 * (((11 / 4) : ℝ) - u) ^ 2 + ((8707396735509246809781983411276634362543 / 1051881557167688416771723264000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 7 * (((11 / 4) : ℝ) - u) ^ 1 + ((323623435480985772705927387159465580269 / 525940778583844208385861632000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 8 := by positivity
  have hid : ((677039558011090072828692701908314234499 / 97096759123171238471235993600000000000) : ℝ) * (((11 / 4) : ℝ) - u) ^ 8 + ((598450020713355037237921402912188085375427 / 12622578686012261001260679168000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 1 * (((11 / 4) : ℝ) - u) ^ 7 + ((45219212322215009565173526465282747223474897 / 328187045836318786032777658368000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 2 * (((11 / 4) : ℝ) - u) ^ 6 + ((1896930863019261291028655471978240926414014977 / 8532863191744288436852219117568000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 3 * (((11 / 4) : ℝ) - u) ^ 5 + ((2170033958314960739342469339481726613731643 / 10038662578522692278649669550080000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 4 * (((11 / 4) : ℝ) - u) ^ 4 + ((2489602420405265294606627477565886157078611 / 19392870890327928265573225267200000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 5 * (((11 / 4) : ℝ) - u) ^ 3 + ((23910341050349927662947502711528608743978821 / 533303949484018027303263694848000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 6 * (((11 / 4) : ℝ) - u) ^ 2 + ((8707396735509246809781983411276634362543 / 1051881557167688416771723264000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 7 * (((11 / 4) : ℝ) - u) ^ 1 + ((323623435480985772705927387159465580269 / 525940778583844208385861632000000000000) : ℝ) * (u - ((5 / 2) : ℝ)) ^ 8 = (((11 / 4) : ℝ) - ((5 / 2) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((11 / 4) : ℝ) - ((5 / 2) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2_p1 {u : ℝ} (hu1 : ((11 / 4) : ℝ) ≤ u) (hu2 : u ≤ ((45 / 16) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((323623435480985772705927387159465580269 / 525940778583844208385861632000000000000) : ℝ) * (((45 / 16) : ℝ) - u) ^ 8 + ((17182478102969615006692207561480612058977 / 4207526228670753667086893056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 1 * (((45 / 16) : ℝ) - u) ^ 7 + ((49552750241571022245016733242106700427794743 / 4266431595872144218426109558784000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 2 * (((45 / 16) : ℝ) - u) ^ 6 + ((2076806558410632328461804909997107207600601 / 112831248816453400817880583372800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 3 * (((45 / 16) : ℝ) - u) ^ 5 + ((13545036106452595281739607401434136037180783 / 766460693714574680643567752314880000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 4 * (((45 / 16) : ℝ) - u) ^ 4 + ((4802901552592208150516867922117046939685210317 / 459876416228744808386140651388928000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 5 * (((45 / 16) : ℝ) - u) ^ 3 + ((6756178183448888317744396817114115359766718693 / 1839505664914979233544562605555712000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 6 * (((45 / 16) : ℝ) - u) ^ 2 + ((154944066653177693675198639300234321306580959 / 222970383626058088914492437037056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 7 * (((45 / 16) : ℝ) - u) ^ 1 + ((105881345316512865478769934853425431823078451 / 1962139375909311182447533445926092800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 8 := by positivity
  have hid : ((323623435480985772705927387159465580269 / 525940778583844208385861632000000000000) : ℝ) * (((45 / 16) : ℝ) - u) ^ 8 + ((17182478102969615006692207561480612058977 / 4207526228670753667086893056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 1 * (((45 / 16) : ℝ) - u) ^ 7 + ((49552750241571022245016733242106700427794743 / 4266431595872144218426109558784000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 2 * (((45 / 16) : ℝ) - u) ^ 6 + ((2076806558410632328461804909997107207600601 / 112831248816453400817880583372800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 3 * (((45 / 16) : ℝ) - u) ^ 5 + ((13545036106452595281739607401434136037180783 / 766460693714574680643567752314880000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 4 * (((45 / 16) : ℝ) - u) ^ 4 + ((4802901552592208150516867922117046939685210317 / 459876416228744808386140651388928000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 5 * (((45 / 16) : ℝ) - u) ^ 3 + ((6756178183448888317744396817114115359766718693 / 1839505664914979233544562605555712000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 6 * (((45 / 16) : ℝ) - u) ^ 2 + ((154944066653177693675198639300234321306580959 / 222970383626058088914492437037056000000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 7 * (((45 / 16) : ℝ) - u) ^ 1 + ((105881345316512865478769934853425431823078451 / 1962139375909311182447533445926092800000000000) : ℝ) * (u - ((11 / 4) : ℝ)) ^ 8 = (((45 / 16) : ℝ) - ((11 / 4) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((45 / 16) : ℝ) - ((11 / 4) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2_p2 {u : ℝ} (hu1 : ((45 / 16) : ℝ) ≤ u) (hu2 : u ≤ ((181 / 64) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((105881345316512865478769934853425431823078451 / 1962139375909311182447533445926092800000000000) : ℝ) * (((181 / 64) : ℝ) - u) ^ 8 + ((3589682532640688643511311710368694056781532001 / 9810696879546555912237667229630464000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 1 * (((181 / 64) : ℝ) - u) ^ 7 + ((4846263354046984190688239917958753033290261577 / 4528013944406102728725077182906368000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 2 * (((181 / 64) : ℝ) - u) ^ 6 + ((75352210633140949419632008665970823714212463833 / 42810313656203153071582547911114752000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 3 * (((181 / 64) : ℝ) - u) ^ 5 + ((53507961499140105589894994812750427833105789457 / 30138460813967019762394113729424785408000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 4 * (((181 / 64) : ℝ) - u) ^ 4 + ((32109138480353281052839698853381450672433117084167 / 28631537773268668774274408042953546137600000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 5 * (((181 / 64) : ℝ) - u) ^ 3 + ((30918440076369943914034514853061778558876226473503 / 71578844433171671935686020107383865344000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 6 * (((181 / 64) : ℝ) - u) ^ 2 + ((212032864437058765959970745219016950534680981652411 / 2290523021861493501941952643436283691008000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 7 * (((181 / 64) : ℝ) - u) ^ 1 + ((310252511513913102655582468225487977441457671111411 / 36648368349783896031071242294980539056128000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 8 := by positivity
  have hid : ((105881345316512865478769934853425431823078451 / 1962139375909311182447533445926092800000000000) : ℝ) * (((181 / 64) : ℝ) - u) ^ 8 + ((3589682532640688643511311710368694056781532001 / 9810696879546555912237667229630464000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 1 * (((181 / 64) : ℝ) - u) ^ 7 + ((4846263354046984190688239917958753033290261577 / 4528013944406102728725077182906368000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 2 * (((181 / 64) : ℝ) - u) ^ 6 + ((75352210633140949419632008665970823714212463833 / 42810313656203153071582547911114752000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 3 * (((181 / 64) : ℝ) - u) ^ 5 + ((53507961499140105589894994812750427833105789457 / 30138460813967019762394113729424785408000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 4 * (((181 / 64) : ℝ) - u) ^ 4 + ((32109138480353281052839698853381450672433117084167 / 28631537773268668774274408042953546137600000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 5 * (((181 / 64) : ℝ) - u) ^ 3 + ((30918440076369943914034514853061778558876226473503 / 71578844433171671935686020107383865344000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 6 * (((181 / 64) : ℝ) - u) ^ 2 + ((212032864437058765959970745219016950534680981652411 / 2290523021861493501941952643436283691008000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 7 * (((181 / 64) : ℝ) - u) ^ 1 + ((310252511513913102655582468225487977441457671111411 / 36648368349783896031071242294980539056128000000000000) : ℝ) * (u - ((45 / 16) : ℝ)) ^ 8 = (((181 / 64) : ℝ) - ((45 / 16) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((181 / 64) : ℝ) - ((45 / 16) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2_p3 {u : ℝ} (hu1 : ((181 / 64) : ℝ) ≤ u) (hu2 : u ≤ ((91 / 32) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((310252511513913102655582468225487977441457671111411 / 36648368349783896031071242294980539056128000000000000) : ℝ) * (((91 / 32) : ℝ) - u) ^ 8 + ((52834667604547787356434493279435732601816401 / 1232126423809302583077973449938829312000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 1 * (((91 / 32) : ℝ) - u) ^ 7 + ((14822889301723630799891639985396572960669938599863 / 176194078604730269380150203341252591616000000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 2 * (((91 / 32) : ℝ) - u) ^ 6 + ((22532452571803314060105538402680804532679241426097 / 286315377732686687742744080429535461376000000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 3 * (((91 / 32) : ℝ) - u) ^ 5 + ((107262352799739076006462535766940096003839147821 / 2694732966895874708167003109925039636480000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 4 * (((91 / 32) : ℝ) - u) ^ 4 + ((730036050574805358175735113056618343242166353 / 26028670702971517067522189129957769216000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 5 * (((91 / 32) : ℝ) - u) ^ 3 + ((7749500347785097818121194435954337269680601223 / 229052302186149350194195264343628369100800000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 6 * (((91 / 32) : ℝ) - u) ^ 2 + ((41190398336985559395328657195247586448174723 / 1908769184884577918284960536196903075840000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 7 * (((91 / 32) : ℝ) - u) ^ 1 + ((75963812377269702421462137328069992428315013 / 15270153479076623346279684289575224606720000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 8 := by positivity
  have hid : ((310252511513913102655582468225487977441457671111411 / 36648368349783896031071242294980539056128000000000000) : ℝ) * (((91 / 32) : ℝ) - u) ^ 8 + ((52834667604547787356434493279435732601816401 / 1232126423809302583077973449938829312000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 1 * (((91 / 32) : ℝ) - u) ^ 7 + ((14822889301723630799891639985396572960669938599863 / 176194078604730269380150203341252591616000000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 2 * (((91 / 32) : ℝ) - u) ^ 6 + ((22532452571803314060105538402680804532679241426097 / 286315377732686687742744080429535461376000000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 3 * (((91 / 32) : ℝ) - u) ^ 5 + ((107262352799739076006462535766940096003839147821 / 2694732966895874708167003109925039636480000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 4 * (((91 / 32) : ℝ) - u) ^ 4 + ((730036050574805358175735113056618343242166353 / 26028670702971517067522189129957769216000000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 5 * (((91 / 32) : ℝ) - u) ^ 3 + ((7749500347785097818121194435954337269680601223 / 229052302186149350194195264343628369100800000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 6 * (((91 / 32) : ℝ) - u) ^ 2 + ((41190398336985559395328657195247586448174723 / 1908769184884577918284960536196903075840000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 7 * (((91 / 32) : ℝ) - u) ^ 1 + ((75963812377269702421462137328069992428315013 / 15270153479076623346279684289575224606720000000) : ℝ) * (u - ((181 / 64) : ℝ)) ^ 8 = (((91 / 32) : ℝ) - ((181 / 64) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((91 / 32) : ℝ) - ((181 / 64) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2_p4 {u : ℝ} (hu1 : ((91 / 32) : ℝ) ≤ u) (hu2 : u ≤ ((23 / 8) : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((75963812377269702421462137328069992428315013 / 15270153479076623346279684289575224606720000000) : ℝ) * (((23 / 8) : ℝ) - u) ^ 8 + ((145510640457837988473729097593714804388595593 / 1908769184884577918284960536196903075840000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 1 * (((23 / 8) : ℝ) - u) ^ 7 + ((265725010958684247772007751393928088362866707 / 550606495639782091812969385441414348800000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 2 * (((23 / 8) : ℝ) - u) ^ 6 + ((14102823563705961813898735611473564806161477983 / 8947355554146458991960752513422983168000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 3 * (((23 / 8) : ℝ) - u) ^ 5 + ((88573281101566002439509668039353893626648003 / 29904263215730143689708397437911040000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 4 * (((23 / 8) : ℝ) - u) ^ 4 + ((234036102475200947239478217072039027588921467701 / 69901215266769210874693379011117056000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 5 * (((23 / 8) : ℝ) - u) ^ 3 + ((39449796316674697695791101244670259530178567249 / 17475303816692302718673344752779264000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 6 * (((23 / 8) : ℝ) - u) ^ 2 + ((3665436587209173105320023021178947028174564689 / 4368825954173075679668336188194816000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 7 * (((23 / 8) : ℝ) - u) ^ 1 + ((289642833047556641281361661830113727776571281 / 2184412977086537839834168094097408000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 8 := by positivity
  have hid : ((75963812377269702421462137328069992428315013 / 15270153479076623346279684289575224606720000000) : ℝ) * (((23 / 8) : ℝ) - u) ^ 8 + ((145510640457837988473729097593714804388595593 / 1908769184884577918284960536196903075840000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 1 * (((23 / 8) : ℝ) - u) ^ 7 + ((265725010958684247772007751393928088362866707 / 550606495639782091812969385441414348800000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 2 * (((23 / 8) : ℝ) - u) ^ 6 + ((14102823563705961813898735611473564806161477983 / 8947355554146458991960752513422983168000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 3 * (((23 / 8) : ℝ) - u) ^ 5 + ((88573281101566002439509668039353893626648003 / 29904263215730143689708397437911040000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 4 * (((23 / 8) : ℝ) - u) ^ 4 + ((234036102475200947239478217072039027588921467701 / 69901215266769210874693379011117056000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 5 * (((23 / 8) : ℝ) - u) ^ 3 + ((39449796316674697695791101244670259530178567249 / 17475303816692302718673344752779264000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 6 * (((23 / 8) : ℝ) - u) ^ 2 + ((3665436587209173105320023021178947028174564689 / 4368825954173075679668336188194816000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 7 * (((23 / 8) : ℝ) - u) ^ 1 + ((289642833047556641281361661830113727776571281 / 2184412977086537839834168094097408000000000000) : ℝ) * (u - ((91 / 32) : ℝ)) ^ 8 = (((23 / 8) : ℝ) - ((91 / 32) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < (((23 / 8) : ℝ) - ((91 / 32) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2_p5 {u : ℝ} (hu1 : ((23 / 8) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  have hnn : (0:ℝ) ≤ ((289642833047556641281361661830113727776571281 / 2184412977086537839834168094097408000000000000) : ℝ) * ((3 : ℝ) - u) ^ 8 + ((2127420073741959720307210215423327527356860931 / 1092206488543268919917084047048704000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 1 * ((3 : ℝ) - u) ^ 7 + ((3133626832749615864516719285986729566467187871 / 273051622135817229979271011762176000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 2 * ((3 : ℝ) - u) ^ 6 + ((441516981894003952568278983574086542531688313 / 12411437369809874089966864171008000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 3 * ((3 : ℝ) - u) ^ 5 + ((352915695238996349994042854970875431759305557 / 5461032442716344599585420235243520000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 4 * ((3 : ℝ) - u) ^ 4 + ((39069169938324546151403318718179687380213763 / 546103244271634459958542023524352000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 5 * ((3 : ℝ) - u) ^ 3 + ((650679317651082823311234037005566927634229 / 13652581106790861498963550588108800000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 6 * ((3 : ℝ) - u) ^ 2 + ((400675628839522243816512607062025712697 / 22754301844651435831605917646848000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 7 * ((3 : ℝ) - u) ^ 1 + ((39516553830159938882619024103518109831 / 14221438652907147394753698529280000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 8 := by positivity
  have hid : ((289642833047556641281361661830113727776571281 / 2184412977086537839834168094097408000000000000) : ℝ) * ((3 : ℝ) - u) ^ 8 + ((2127420073741959720307210215423327527356860931 / 1092206488543268919917084047048704000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 1 * ((3 : ℝ) - u) ^ 7 + ((3133626832749615864516719285986729566467187871 / 273051622135817229979271011762176000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 2 * ((3 : ℝ) - u) ^ 6 + ((441516981894003952568278983574086542531688313 / 12411437369809874089966864171008000000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 3 * ((3 : ℝ) - u) ^ 5 + ((352915695238996349994042854970875431759305557 / 5461032442716344599585420235243520000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 4 * ((3 : ℝ) - u) ^ 4 + ((39069169938324546151403318718179687380213763 / 546103244271634459958542023524352000000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 5 * ((3 : ℝ) - u) ^ 3 + ((650679317651082823311234037005566927634229 / 13652581106790861498963550588108800000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 6 * ((3 : ℝ) - u) ^ 2 + ((400675628839522243816512607062025712697 / 22754301844651435831605917646848000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 7 * ((3 : ℝ) - u) ^ 1 + ((39516553830159938882619024103518109831 / 14221438652907147394753698529280000000) : ℝ) * (u - ((23 / 8) : ℝ)) ^ 8 = ((3 : ℝ) - ((23 / 8) : ℝ)) ^ 8 * ((u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3) := by ring
  have hpos : (0:ℝ) < ((3 : ℝ) - ((23 / 8) : ℝ)) ^ 8 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_log_half2 {u : ℝ} (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    0 ≤ (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - 1) * (u + ((3 / 4) : ℝ))^5 - (((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) * (u + ((3 / 4) : ℝ))^5 - ((2 : ℝ)) * (u - ((11 / 4) : ℝ))^1 * (u + ((3 / 4) : ℝ))^4 - (((2 / 3) : ℝ)) * (u - ((11 / 4) : ℝ))^3 * (u + ((3 / 4) : ℝ))^2 - (((2 / 5) : ℝ)) * (u - ((11 / 4) : ℝ))^5 - (((1 / 184548) : ℝ)) * (u - ((11 / 4) : ℝ))^2 * (u + ((3 / 4) : ℝ))^3 := by
  rcases le_total u ((11 / 4) : ℝ) with h | h
  · exact mid_log_half2_p0 hu1 h
  rcases le_total u ((45 / 16) : ℝ) with h | h
  · exact mid_log_half2_p1 (by linarith) h
  rcases le_total u ((181 / 64) : ℝ) with h | h
  · exact mid_log_half2_p2 (by linarith) h
  rcases le_total u ((91 / 32) : ℝ) with h | h
  · exact mid_log_half2_p3 (by linarith) h
  rcases le_total u ((23 / 8) : ℝ) with h | h
  · exact mid_log_half2_p4 (by linarith) h
  exact mid_log_half2_p5 (by linarith) hu2

-- mid chain panels
private lemma mid_chain_0 {u : ℝ} (hu1 : (3 : ℝ) ≤ u) (hu2 : u ≤ ((301 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((4233 / 2500) : ℝ) + (u - (3 : ℝ)) * ((1009950331 / 2000000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((3694164177 / 1000000000000) : ℝ) * (((301 / 100) : ℝ) - u) ^ 3 + ((1148123396697 / 100000000000000) : ℝ) * (u - (3 : ℝ)) ^ 1 * (((301 / 100) : ℝ) - u) ^ 2 + ((23760445072013 / 2000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 2 * (((301 / 100) : ℝ) - u) ^ 1 + ((4093155878933273 / 1000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 3 := by positivity
  have hid : ((3694164177 / 1000000000000) : ℝ) * (((301 / 100) : ℝ) - u) ^ 3 + ((1148123396697 / 100000000000000) : ℝ) * (u - (3 : ℝ)) ^ 1 * (((301 / 100) : ℝ) - u) ^ 2 + ((23760445072013 / 2000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 2 * (((301 / 100) : ℝ) - u) ^ 1 + ((4093155878933273 / 1000000000000000000) : ℝ) * (u - (3 : ℝ)) ^ 3 = (((301 / 100) : ℝ) - (3 : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((4233 / 2500) : ℝ) + (u - (3 : ℝ)) * ((1009950331 / 2000000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((301 / 100) : ℝ) - (3 : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_1 {u : ℝ} (hu1 : ((301 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((151 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((212281219 / 125000000) : ℝ) + (u - ((301 / 100) : ℝ)) * ((254950657 / 502500000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((4093155533933273 / 1000000000000000000) : ℝ) * (((151 / 50) : ℝ) - u) ^ 3 + ((1271809253438110369 / 100500000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 1 * (((151 / 50) : ℝ) - u) ^ 2 + ((654778947418449619 / 50250000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 2 * (((151 / 50) : ℝ) - u) ^ 1 + ((112277771853802123 / 25125000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((4093155533933273 / 1000000000000000000) : ℝ) * (((151 / 50) : ℝ) - u) ^ 3 + ((1271809253438110369 / 100500000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 1 * (((151 / 50) : ℝ) - u) ^ 2 + ((654778947418449619 / 50250000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 2 * (((151 / 50) : ℝ) - u) ^ 1 + ((112277771853802123 / 25125000000000000000) : ℝ) * (u - ((301 / 100) : ℝ)) ^ 3 = (((151 / 50) : ℝ) - ((301 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((212281219 / 125000000) : ℝ) + (u - ((301 / 100) : ℝ)) * ((254950657 / 502500000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((151 / 50) : ℝ) - ((301 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_2 {u : ℝ} (hu1 : ((151 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((303 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1703323397 / 1000000000) : ℝ) + (u - ((151 / 50) : ℝ)) * ((1029558803 / 2020000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((558595869297523 / 125000000000000000) : ℝ) * (((303 / 100) : ℝ) - u) ^ 3 + ((347414606673730157 / 25250000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 1 * (((303 / 100) : ℝ) - u) ^ 2 + ((712653662593903221 / 50500000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 2 * (((303 / 100) : ℝ) - u) ^ 1 + ((486994677307858471 / 101000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((558595869297523 / 125000000000000000) : ℝ) * (((303 / 100) : ℝ) - u) ^ 3 + ((347414606673730157 / 25250000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 1 * (((303 / 100) : ℝ) - u) ^ 2 + ((712653662593903221 / 50500000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 2 * (((303 / 100) : ℝ) - u) ^ 1 + ((486994677307858471 / 101000000000000000000) : ℝ) * (u - ((151 / 50) : ℝ)) ^ 3 = (((303 / 100) : ℝ) - ((151 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1703323397 / 1000000000) : ℝ) + (u - ((151 / 50) : ℝ)) * ((1029558803 / 2020000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((303 / 100) : ℝ) - ((151 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_3 {u : ℝ} (hu1 : ((303 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((76 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1708420223 / 1000000000) : ℝ) + (u - ((303 / 100) : ℝ)) * ((74230051 / 145000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((4821729235721371 / 1000000000000000000) : ℝ) * (((76 / 25) : ℝ) - u) ^ 3 + ((419025483747689 / 28320312500000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 1 * (((76 / 25) : ℝ) - u) ^ 2 + ((13708804117265439 / 906250000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 2 * (((76 / 25) : ℝ) - u) ^ 1 + ((145927612387487 / 28320312500000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((4821729235721371 / 1000000000000000000) : ℝ) * (((76 / 25) : ℝ) - u) ^ 3 + ((419025483747689 / 28320312500000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 1 * (((76 / 25) : ℝ) - u) ^ 2 + ((13708804117265439 / 906250000000000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 2 * (((76 / 25) : ℝ) - u) ^ 1 + ((145927612387487 / 28320312500000000) : ℝ) * (u - ((303 / 100) : ℝ)) ^ 3 = (((76 / 25) : ℝ) - ((303 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1708420223 / 1000000000) : ℝ) + (u - ((303 / 100) : ℝ)) * ((74230051 / 145000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((76 / 25) : ℝ) - ((303 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_4 {u : ℝ} (hu1 : ((76 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((61 / 20) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1713539537 / 1000000000) : ℝ) + (u - ((76 / 25) : ℝ)) * ((209758033 / 408000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((5031986499353 / 976562500000000) : ℝ) * (((61 / 20) : ℝ) - u) ^ 3 + ((5025971842740847 / 318750000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 1 * (((61 / 20) : ℝ) - u) ^ 2 + ((256235663115517 / 15937500000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 2 * (((61 / 20) : ℝ) - u) ^ 1 + ((2228713998808523 / 408000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((5031986499353 / 976562500000000) : ℝ) * (((61 / 20) : ℝ) - u) ^ 3 + ((5025971842740847 / 318750000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 1 * (((61 / 20) : ℝ) - u) ^ 2 + ((256235663115517 / 15937500000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 2 * (((61 / 20) : ℝ) - u) ^ 1 + ((2228713998808523 / 408000000000000000) : ℝ) * (u - ((76 / 25) : ℝ)) ^ 3 = (((61 / 20) : ℝ) - ((76 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1713539537 / 1000000000) : ℝ) + (u - ((76 / 25) : ℝ)) * ((209758033 / 408000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((61 / 20) : ℝ) - ((76 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_5 {u : ℝ} (hu1 : ((61 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((153 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((859340333 / 500000000) : ℝ) + (u - ((61 / 20) : ℝ)) * ((1058268909 / 2050000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((43700268564873 / 8000000000000000) : ℝ) * (((153 / 50) : ℝ) - u) ^ 3 + ((13674740446590687 / 820000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 1 * (((153 / 50) : ℝ) - u) ^ 2 + ((34779723733069411 / 2050000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 2 * (((153 / 50) : ℝ) - u) ^ 1 + ((29477682146949461 / 5125000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 3 := by positivity
  have hid : ((43700268564873 / 8000000000000000) : ℝ) * (((153 / 50) : ℝ) - u) ^ 3 + ((13674740446590687 / 820000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 1 * (((153 / 50) : ℝ) - u) ^ 2 + ((34779723733069411 / 2050000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 2 * (((153 / 50) : ℝ) - u) ^ 1 + ((29477682146949461 / 5125000000000000000) : ℝ) * (u - ((61 / 20) : ℝ)) ^ 3 = (((153 / 50) : ℝ) - ((61 / 20) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((859340333 / 500000000) : ℝ) + (u - ((61 / 20) : ℝ)) * ((1058268909 / 2050000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((153 / 50) : ℝ) - ((61 / 20) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_6 {u : ℝ} (hu1 : ((153 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((307 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((861921477 / 500000000) : ℝ) + (u - ((153 / 50) : ℝ)) * ((1067658649 / 2060000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((718967777364621 / 125000000000000000) : ℝ) * (((307 / 100) : ℝ) - u) ^ 3 + ((451248529082287491 / 25750000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 1 * (((307 / 100) : ℝ) - u) ^ 2 + ((916365575054711729 / 51500000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 2 * (((307 / 100) : ℝ) - u) ^ 1 + ((620166805017088817 / 103000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((718967777364621 / 125000000000000000) : ℝ) * (((307 / 100) : ℝ) - u) ^ 3 + ((451248529082287491 / 25750000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 1 * (((307 / 100) : ℝ) - u) ^ 2 + ((916365575054711729 / 51500000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 2 * (((307 / 100) : ℝ) - u) ^ 1 + ((620166805017088817 / 103000000000000000000) : ℝ) * (u - ((153 / 50) : ℝ)) ^ 3 = (((307 / 100) : ℝ) - ((153 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((861921477 / 500000000) : ℝ) + (u - ((153 / 50) : ℝ)) * ((1067658649 / 2060000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((307 / 100) : ℝ) - ((153 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_7 {u : ℝ} (hu1 : ((307 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((77 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1729025763 / 1000000000) : ℝ) + (u - ((307 / 100) : ℝ)) * ((59831169 / 115000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6021036917641639 / 1000000000000000000) : ℝ) * (((77 / 25) : ℝ) - u) ^ 3 + ((105298679895246401 / 5750000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 1 * (((77 / 25) : ℝ) - u) ^ 2 + ((26684068068398061 / 1437500000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 2 * (((77 / 25) : ℝ) - u) ^ 1 + ((2253660791808857 / 359375000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6021036917641639 / 1000000000000000000) : ℝ) * (((77 / 25) : ℝ) - u) ^ 3 + ((105298679895246401 / 5750000000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 1 * (((77 / 25) : ℝ) - u) ^ 2 + ((26684068068398061 / 1437500000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 2 * (((77 / 25) : ℝ) - u) ^ 1 + ((2253660791808857 / 359375000000000000) : ℝ) * (u - ((307 / 100) : ℝ)) ^ 3 = (((77 / 25) : ℝ) - ((307 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1729025763 / 1000000000) : ℝ) + (u - ((307 / 100) : ℝ)) * ((59831169 / 115000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((77 / 25) : ℝ) - ((307 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_8 {u : ℝ} (hu1 : ((77 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((309 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((867114237 / 500000000) : ℝ) + (u - ((77 / 25) : ℝ)) * ((1086177697 / 2080000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((97985241627559 / 15625000000000000) : ℝ) * (((309 / 100) : ℝ) - u) ^ 3 + ((15473418163167167 / 812500000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 1 * (((309 / 100) : ℝ) - u) ^ 2 + ((62645602078154939 / 3250000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 2 * (((309 / 100) : ℝ) - u) ^ 1 + ((84531479463732221 / 13000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((97985241627559 / 15625000000000000) : ℝ) * (((309 / 100) : ℝ) - u) ^ 3 + ((15473418163167167 / 812500000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 1 * (((309 / 100) : ℝ) - u) ^ 2 + ((62645602078154939 / 3250000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 2 * (((309 / 100) : ℝ) - u) ^ 1 + ((84531479463732221 / 13000000000000000000) : ℝ) * (u - ((77 / 25) : ℝ)) ^ 3 = (((309 / 100) : ℝ) - ((77 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((867114237 / 500000000) : ℝ) + (u - ((77 / 25) : ℝ)) * ((1086177697 / 2080000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((309 / 100) : ℝ) - ((77 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_9 {u : ℝ} (hu1 : ((309 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((31 / 10) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1739450483 / 1000000000) : ℝ) + (u - ((309 / 100) : ℝ)) * ((54765509 / 104500000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6502420655864017 / 1000000000000000000) : ℝ) * (((31 / 10) : ℝ) - u) ^ 3 + ((412153145226405201 / 20900000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 1 * (((31 / 10) : ℝ) - u) ^ 2 + ((41661144830487539 / 2090000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 2 * (((31 / 10) : ℝ) - u) ^ 1 + ((1403589602635707 / 209000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6502420655864017 / 1000000000000000000) : ℝ) * (((31 / 10) : ℝ) - u) ^ 3 + ((412153145226405201 / 20900000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 1 * (((31 / 10) : ℝ) - u) ^ 2 + ((41661144830487539 / 2090000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 2 * (((31 / 10) : ℝ) - u) ^ 1 + ((1403589602635707 / 209000000000000000) : ℝ) * (u - ((309 / 100) : ℝ)) ^ 3 = (((31 / 10) : ℝ) - ((309 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1739450483 / 1000000000) : ℝ) + (u - ((309 / 100) : ℝ)) * ((54765509 / 104500000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((31 / 10) : ℝ) - ((309 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_10 {u : ℝ} (hu1 : ((31 / 10) : ℝ) ≤ u) (hu2 : u ≤ ((311 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((872345601 / 500000000) : ℝ) + (u - ((31 / 10) : ℝ)) * ((69022501 / 131250000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6715739290123 / 1000000000000000) : ℝ) * (((311 / 100) : ℝ) - u) ^ 3 + ((4271974617257189 / 210000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 1 * (((311 / 100) : ℝ) - u) ^ 2 + ((43131051169305229 / 2100000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 2 * (((311 / 100) : ℝ) - u) ^ 1 + ((145143640850748623 / 21000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 3 := by positivity
  have hid : ((6715739290123 / 1000000000000000) : ℝ) * (((311 / 100) : ℝ) - u) ^ 3 + ((4271974617257189 / 210000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 1 * (((311 / 100) : ℝ) - u) ^ 2 + ((43131051169305229 / 2100000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 2 * (((311 / 100) : ℝ) - u) ^ 1 + ((145143640850748623 / 21000000000000000000) : ℝ) * (u - ((31 / 10) : ℝ)) ^ 3 = (((311 / 100) : ℝ) - ((31 / 10) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((872345601 / 500000000) : ℝ) + (u - ((31 / 10) : ℝ)) * ((69022501 / 131250000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((311 / 100) : ℝ) - ((31 / 10) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_11 {u : ℝ} (hu1 : ((311 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((78 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((87497503 / 50000000) : ℝ) + (u - ((311 / 100) : ℝ)) * ((556664343 / 1055000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6911601164321363 / 1000000000000000000) : ℝ) * (((78 / 25) : ℝ) - u) ^ 3 + ((551591755358415021 / 26375000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 1 * (((78 / 25) : ℝ) - u) ^ 2 + ((139078078379889983 / 6593750000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 2 * (((78 / 25) : ℝ) - u) ^ 1 + ((5844191296883539 / 824218750000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6911601164321363 / 1000000000000000000) : ℝ) * (((78 / 25) : ℝ) - u) ^ 3 + ((551591755358415021 / 26375000000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 1 * (((78 / 25) : ℝ) - u) ^ 2 + ((139078078379889983 / 6593750000000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 2 * (((78 / 25) : ℝ) - u) ^ 1 + ((5844191296883539 / 824218750000000000) : ℝ) * (u - ((311 / 100) : ℝ)) ^ 3 = (((78 / 25) : ℝ) - ((311 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((87497503 / 50000000) : ℝ) + (u - ((311 / 100) : ℝ)) * ((556664343 / 1055000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((78 / 25) : ℝ) - ((311 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_12 {u : ℝ} (hu1 : ((78 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((313 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((3510453 / 2000000) : ℝ) + (u - ((78 / 25) : ℝ)) * ((1122217633 / 2120000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((27697586233749 / 3906250000000000) : ℝ) * (((313 / 100) : ℝ) - u) ^ 3 + ((35500136240469747 / 1656250000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 1 * (((313 / 100) : ℝ) - u) ^ 2 + ((143078155618888987 / 6625000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 2 * (((313 / 100) : ℝ) - u) ^ 1 + ((384421901319115393 / 53000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((27697586233749 / 3906250000000000) : ℝ) * (((313 / 100) : ℝ) - u) ^ 3 + ((35500136240469747 / 1656250000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 1 * (((313 / 100) : ℝ) - u) ^ 2 + ((143078155618888987 / 6625000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 2 * (((313 / 100) : ℝ) - u) ^ 1 + ((384421901319115393 / 53000000000000000000) : ℝ) * (u - ((78 / 25) : ℝ)) ^ 3 = (((313 / 100) : ℝ) - ((78 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((3510453 / 2000000) : ℝ) + (u - ((78 / 25) : ℝ)) * ((1122217633 / 2120000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((313 / 100) : ℝ) - ((78 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_13 {u : ℝ} (hu1 : ((313 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((157 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((88025999 / 50000000) : ℝ) + (u - ((313 / 100) : ℝ)) * ((377009421 / 710000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7253242822058781 / 1000000000000000000) : ℝ) * (((157 / 50) : ℝ) - u) ^ 3 + ((777671646041643517 / 35500000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 1 * (((157 / 50) : ℝ) - u) ^ 2 + ((391443021126734913 / 17750000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 2 * (((157 / 50) : ℝ) - u) ^ 1 + ((65676156903187119 / 8875000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7253242822058781 / 1000000000000000000) : ℝ) * (((157 / 50) : ℝ) - u) ^ 3 + ((777671646041643517 / 35500000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 1 * (((157 / 50) : ℝ) - u) ^ 2 + ((391443021126734913 / 17750000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 2 * (((157 / 50) : ℝ) - u) ^ 1 + ((65676156903187119 / 8875000000000000000) : ℝ) * (u - ((313 / 100) : ℝ)) ^ 3 = (((157 / 50) : ℝ) - ((313 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((88025999 / 50000000) : ℝ) + (u - ((313 / 100) : ℝ)) * ((377009421 / 710000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((157 / 50) : ℝ) - ((313 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_14 {u : ℝ} (hu1 : ((157 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((63 / 20) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((441457493 / 250000000) : ℝ) + (u - ((157 / 50) : ℝ)) * ((1139761943 / 2140000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((925016275044889 / 125000000000000000) : ℝ) * (((63 / 20) : ℝ) - u) ^ 3 + ((119474355177483451 / 5350000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 1 * (((63 / 20) : ℝ) - u) ^ 2 + ((48071458705205529 / 2140000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 2 * (((63 / 20) : ℝ) - u) ^ 1 + ((6447200786951897 / 856000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((925016275044889 / 125000000000000000) : ℝ) * (((63 / 20) : ℝ) - u) ^ 3 + ((119474355177483451 / 5350000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 1 * (((63 / 20) : ℝ) - u) ^ 2 + ((48071458705205529 / 2140000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 2 * (((63 / 20) : ℝ) - u) ^ 1 + ((6447200786951897 / 856000000000000000) : ℝ) * (u - ((157 / 50) : ℝ)) ^ 3 = (((63 / 20) : ℝ) - ((157 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((441457493 / 250000000) : ℝ) + (u - ((157 / 50) : ℝ)) * ((1139761943 / 2140000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((63 / 20) : ℝ) - ((157 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_15 {u : ℝ} (hu1 : ((63 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((79 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1771155963 / 1000000000) : ℝ) + (u - ((63 / 20) : ℝ)) * ((13353721 / 25000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((60254208064971 / 8000000000000000) : ℝ) * (((79 / 25) : ℝ) - u) ^ 3 + ((227118614126509 / 10000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 1 * (((79 / 25) : ℝ) - u) ^ 2 + ((285359786429487 / 12500000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 2 * (((79 / 25) : ℝ) - u) ^ 1 + ((119510947542597 / 15625000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 3 := by positivity
  have hid : ((60254208064971 / 8000000000000000) : ℝ) * (((79 / 25) : ℝ) - u) ^ 3 + ((227118614126509 / 10000000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 1 * (((79 / 25) : ℝ) - u) ^ 2 + ((285359786429487 / 12500000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 2 * (((79 / 25) : ℝ) - u) ^ 1 + ((119510947542597 / 15625000000000000) : ℝ) * (u - ((63 / 20) : ℝ)) ^ 3 = (((79 / 25) : ℝ) - ((63 / 20) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1771155963 / 1000000000) : ℝ) + (u - ((63 / 20) : ℝ)) * ((13353721 / 25000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((79 / 25) : ℝ) - ((63 / 20) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_16 {u : ℝ} (hu1 : ((79 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((317 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((444124363 / 250000000) : ℝ) + (u - ((79 / 25) : ℝ)) * ((925603 / 1728000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((119510938167597 / 15625000000000000) : ℝ) * (((317 / 100) : ℝ) - u) ^ 3 + ((38894189680247111 / 1687500000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 1 * (((317 / 100) : ℝ) - u) ^ 2 + ((156270024783524503 / 6750000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 2 * (((317 / 100) : ℝ) - u) ^ 1 + ((209288049991964723 / 27000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((119510938167597 / 15625000000000000) : ℝ) * (((317 / 100) : ℝ) - u) ^ 3 + ((38894189680247111 / 1687500000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 1 * (((317 / 100) : ℝ) - u) ^ 2 + ((156270024783524503 / 6750000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 2 * (((317 / 100) : ℝ) - u) ^ 1 + ((209288049991964723 / 27000000000000000000) : ℝ) * (u - ((79 / 25) : ℝ)) ^ 3 = (((317 / 100) : ℝ) - ((79 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((444124363 / 250000000) : ℝ) + (u - ((79 / 25) : ℝ)) * ((925603 / 1728000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((317 / 100) : ℝ) - ((79 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_17 {u : ℝ} (hu1 : ((317 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((159 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1781853951 / 1000000000) : ℝ) + (u - ((317 / 100) : ℝ)) * ((1165514439 / 2170000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7751409101554249 / 1000000000000000000) : ℝ) * (((159 / 50) : ℝ) - u) ^ 3 + ((2532694327341459273 / 108500000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 1 * (((159 / 50) : ℝ) - u) ^ 2 + ((1271174570974509571 / 54250000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 2 * (((159 / 50) : ℝ) - u) ^ 1 + ((212670760511373939 / 27125000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7751409101554249 / 1000000000000000000) : ℝ) * (((159 / 50) : ℝ) - u) ^ 3 + ((2532694327341459273 / 108500000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 1 * (((159 / 50) : ℝ) - u) ^ 2 + ((1271174570974509571 / 54250000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 2 * (((159 / 50) : ℝ) - u) ^ 1 + ((212670760511373939 / 27125000000000000000) : ℝ) * (u - ((317 / 100) : ℝ)) ^ 3 = (((159 / 50) : ℝ) - ((317 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1781853951 / 1000000000) : ℝ) + (u - ((317 / 100) : ℝ)) * ((1165514439 / 2170000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((159 / 50) : ℝ) - ((317 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_18 {u : ℝ} (hu1 : ((159 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((319 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((893612493 / 500000000) : ℝ) + (u - ((159 / 50) : ℝ)) * ((293488327 / 545000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((980049497748267 / 125000000000000000) : ℝ) * (((319 / 100) : ℝ) - u) ^ 3 + ((643005063331362069 / 27250000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 1 * (((319 / 100) : ℝ) - u) ^ 2 + ((1290138199138042229 / 54500000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 2 * (((319 / 100) : ℝ) - u) ^ 1 + ((862859648472873263 / 109000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((980049497748267 / 125000000000000000) : ℝ) * (((319 / 100) : ℝ) - u) ^ 3 + ((643005063331362069 / 27250000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 1 * (((319 / 100) : ℝ) - u) ^ 2 + ((1290138199138042229 / 54500000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 2 * (((319 / 100) : ℝ) - u) ^ 1 + ((862859648472873263 / 109000000000000000000) : ℝ) * (u - ((159 / 50) : ℝ)) ^ 3 = (((319 / 100) : ℝ) - ((159 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((893612493 / 500000000) : ℝ) + (u - ((159 / 50) : ℝ)) * ((293488327 / 545000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((319 / 100) : ℝ) - ((159 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_19 {u : ℝ} (hu1 : ((319 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((16 / 5) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1792610093 / 1000000000) : ℝ) + (u - ((319 / 100) : ℝ)) * ((197053593 / 365000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7916143481402507 / 1000000000000000000) : ℝ) * (((16 / 5) : ℝ) - u) ^ 3 + ((21727518286005083 / 912500000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 1 * (((16 / 5) : ℝ) - u) ^ 2 + ((2178498225038739 / 91250000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 2 * (((16 / 5) : ℝ) - u) ^ 1 + ((9101184687413 / 1140625000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7916143481402507 / 1000000000000000000) : ℝ) * (((16 / 5) : ℝ) - u) ^ 3 + ((21727518286005083 / 912500000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 1 * (((16 / 5) : ℝ) - u) ^ 2 + ((2178498225038739 / 91250000000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 2 * (((16 / 5) : ℝ) - u) ^ 1 + ((9101184687413 / 1140625000000000) : ℝ) * (u - ((319 / 100) : ℝ)) ^ 3 = (((16 / 5) : ℝ) - ((319 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1792610093 / 1000000000) : ℝ) + (u - ((319 / 100) : ℝ)) * ((197053593 / 365000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((16 / 5) : ℝ) - ((319 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_20 {u : ℝ} (hu1 : ((16 / 5) : ℝ) ≤ u) (hu2 : u ≤ ((321 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((899004411 / 500000000) : ℝ) + (u - ((16 / 5) : ℝ)) * ((1190620361 / 2200000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((62336878103 / 7812500000000) : ℝ) * (((321 / 100) : ℝ) - u) ^ 3 + ((329829339805507 / 13750000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 1 * (((321 / 100) : ℝ) - u) ^ 2 + ((3305259459466761 / 137500000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 2 * (((321 / 100) : ℝ) - u) ^ 1 + ((88327643743823783 / 11000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 3 := by positivity
  have hid : ((62336878103 / 7812500000000) : ℝ) * (((321 / 100) : ℝ) - u) ^ 3 + ((329829339805507 / 13750000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 1 * (((321 / 100) : ℝ) - u) ^ 2 + ((3305259459466761 / 137500000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 2 * (((321 / 100) : ℝ) - u) ^ 1 + ((88327643743823783 / 11000000000000000000) : ℝ) * (u - ((16 / 5) : ℝ)) ^ 3 = (((321 / 100) : ℝ) - ((16 / 5) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((899004411 / 500000000) : ℝ) + (u - ((16 / 5) : ℝ)) * ((1190620361 / 2200000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((321 / 100) : ℝ) - ((16 / 5) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_21 {u : ℝ} (hu1 : ((321 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((161 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1803420733 / 1000000000) : ℝ) + (u - ((321 / 100) : ℝ)) * ((92219297 / 170000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((8029785526711253 / 1000000000000000000) : ℝ) * (((161 / 50) : ℝ) - u) ^ 3 + ((205085531199783223 / 8500000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 1 * (((161 / 50) : ℝ) - u) ^ 2 + ((102707654882858343 / 4250000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 2 * (((161 / 50) : ℝ) - u) ^ 1 + ((17145745543150421 / 2125000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((8029785526711253 / 1000000000000000000) : ℝ) * (((161 / 50) : ℝ) - u) ^ 3 + ((205085531199783223 / 8500000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 1 * (((161 / 50) : ℝ) - u) ^ 2 + ((102707654882858343 / 4250000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 2 * (((161 / 50) : ℝ) - u) ^ 1 + ((17145745543150421 / 2125000000000000000) : ℝ) * (u - ((321 / 100) : ℝ)) ^ 3 = (((161 / 50) : ℝ) - ((321 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1803420733 / 1000000000) : ℝ) + (u - ((321 / 100) : ℝ)) * ((92219297 / 170000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((161 / 50) : ℝ) - ((321 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_22 {u : ℝ} (hu1 : ((161 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((323 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((904422699 / 500000000) : ℝ) + (u - ((161 / 50) : ℝ)) * ((301753543 / 555000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1008573208420613 / 125000000000000000) : ℝ) * (((323 / 100) : ℝ) - u) ^ 3 + ((672456651866416747 / 27750000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 1 * (((323 / 100) : ℝ) - u) ^ 2 + ((1346432285535480721 / 55500000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 2 * (((323 / 100) : ℝ) - u) ^ 1 + ((898651320434340601 / 111000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((1008573208420613 / 125000000000000000) : ℝ) * (((323 / 100) : ℝ) - u) ^ 3 + ((672456651866416747 / 27750000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 1 * (((323 / 100) : ℝ) - u) ^ 2 + ((1346432285535480721 / 55500000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 2 * (((323 / 100) : ℝ) - u) ^ 1 + ((898651320434340601 / 111000000000000000000) : ℝ) * (u - ((161 / 50) : ℝ)) ^ 3 = (((323 / 100) : ℝ) - ((161 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((904422699 / 500000000) : ℝ) + (u - ((161 / 50) : ℝ)) * ((301753543 / 555000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((323 / 100) : ℝ) - ((161 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_23 {u : ℝ} (hu1 : ((323 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((81 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1814282399 / 1000000000) : ℝ) + (u - ((323 / 100) : ℝ)) * ((1215111383 / 2230000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((8095957616525591 / 1000000000000000000) : ℝ) * (((81 / 25) : ℝ) - u) ^ 3 + ((1354935512009737213 / 55750000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 1 * (((81 / 25) : ℝ) - u) ^ 2 + ((338961985448672061 / 13937500000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 2 * (((81 / 25) : ℝ) - u) ^ 1 + ((28266390097827989 / 3484375000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((8095957616525591 / 1000000000000000000) : ℝ) * (((81 / 25) : ℝ) - u) ^ 3 + ((1354935512009737213 / 55750000000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 1 * (((81 / 25) : ℝ) - u) ^ 2 + ((338961985448672061 / 13937500000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 2 * (((81 / 25) : ℝ) - u) ^ 1 + ((28266390097827989 / 3484375000000000000) : ℝ) * (u - ((323 / 100) : ℝ)) ^ 3 = (((81 / 25) : ℝ) - ((323 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1814282399 / 1000000000) : ℝ) + (u - ((323 / 100) : ℝ)) * ((1215111383 / 2230000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((81 / 25) : ℝ) - ((323 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_24 {u : ℝ} (hu1 : ((81 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((13 / 4) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1819731329 / 1000000000) : ℝ) + (u - ((81 / 25) : ℝ)) * ((305785889 / 560000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((126755112055843 / 15625000000000000) : ℝ) * (((13 / 4) : ℝ) - u) ^ 3 + ((425990045861383 / 17500000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 1 * (((13 / 4) : ℝ) - u) ^ 2 + ((68174589998997 / 2800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 2 * (((13 / 4) : ℝ) - u) ^ 1 + ((3636913202191 / 448000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((126755112055843 / 15625000000000000) : ℝ) * (((13 / 4) : ℝ) - u) ^ 3 + ((425990045861383 / 17500000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 1 * (((13 / 4) : ℝ) - u) ^ 2 + ((68174589998997 / 2800000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 2 * (((13 / 4) : ℝ) - u) ^ 1 + ((3636913202191 / 448000000000000) : ℝ) * (u - ((81 / 25) : ℝ)) ^ 3 = (((13 / 4) : ℝ) - ((81 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1819731329 / 1000000000) : ℝ) + (u - ((81 / 25) : ℝ)) * ((305785889 / 560000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((13 / 4) : ℝ) - ((81 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_25 {u : ℝ} (hu1 : ((13 / 4) : ℝ) ≤ u) (hu2 : u ≤ ((163 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((114074487 / 62500000) : ℝ) + (u - ((13 / 4) : ℝ)) * ((8549387 / 15625000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((519558984313 / 64000000000000) : ℝ) * (((163 / 50) : ℝ) - u) ^ 3 + ((19479554908333 / 800000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 1 * (((163 / 50) : ℝ) - u) ^ 2 + ((243450419814851 / 10000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 2 * (((163 / 50) : ℝ) - u) ^ 1 + ((1014213826107031 / 125000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 3 := by positivity
  have hid : ((519558984313 / 64000000000000) : ℝ) * (((163 / 50) : ℝ) - u) ^ 3 + ((19479554908333 / 800000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 1 * (((163 / 50) : ℝ) - u) ^ 2 + ((243450419814851 / 10000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 2 * (((163 / 50) : ℝ) - u) ^ 1 + ((1014213826107031 / 125000000000000000) : ℝ) * (u - ((13 / 4) : ℝ)) ^ 3 = (((163 / 50) : ℝ) - ((13 / 4) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((114074487 / 62500000) : ℝ) + (u - ((13 / 4) : ℝ)) * ((8549387 / 15625000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((163 / 50) : ℝ) - ((13 / 4) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_26 {u : ℝ} (hu1 : ((163 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((327 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((9153317 / 5000000) : ℝ) + (u - ((163 / 50) : ℝ)) * ((123901691 / 226000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1014213786107031 / 125000000000000000) : ℝ) * (((327 / 100) : ℝ) - u) ^ 3 + ((687222288314179961 / 28250000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 1 * (((327 / 100) : ℝ) - u) ^ 2 + ((1373643028989921669 / 56500000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 2 * (((327 / 100) : ℝ) - u) ^ 1 + ((915246521381214867 / 113000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((1014213786107031 / 125000000000000000) : ℝ) * (((327 / 100) : ℝ) - u) ^ 3 + ((687222288314179961 / 28250000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 1 * (((327 / 100) : ℝ) - u) ^ 2 + ((1373643028989921669 / 56500000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 2 * (((327 / 100) : ℝ) - u) ^ 1 + ((915246521381214867 / 113000000000000000000) : ℝ) * (u - ((163 / 50) : ℝ)) ^ 3 = (((327 / 100) : ℝ) - ((163 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((9153317 / 5000000) : ℝ) + (u - ((163 / 50) : ℝ)) * ((123901691 / 226000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((327 / 100) : ℝ) - ((163 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_27 {u : ℝ} (hu1 : ((327 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((82 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((114759111 / 62500000) : ℝ) + (u - ((327 / 100) : ℝ)) * ((124686009 / 227000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((8099526445851459 / 1000000000000000000) : ℝ) * (((82 / 25) : ℝ) - u) ^ 3 + ((688788753984281207 / 28375000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 1 * (((82 / 25) : ℝ) - u) ^ 2 + ((172029883059459887 / 7093750000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 2 * (((82 / 25) : ℝ) - u) ^ 1 + ((7161091564079357 / 886718750000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((8099526445851459 / 1000000000000000000) : ℝ) * (((82 / 25) : ℝ) - u) ^ 3 + ((688788753984281207 / 28375000000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 1 * (((82 / 25) : ℝ) - u) ^ 2 + ((172029883059459887 / 7093750000000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 2 * (((82 / 25) : ℝ) - u) ^ 1 + ((7161091564079357 / 886718750000000000) : ℝ) * (u - ((327 / 100) : ℝ)) ^ 3 = (((82 / 25) : ℝ) - ((327 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((114759111 / 62500000) : ℝ) + (u - ((327 / 100) : ℝ)) * ((124686009 / 227000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((82 / 25) : ℝ) - ((327 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_28 {u : ℝ} (hu1 : ((82 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((329 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((230204819 / 125000000) : ℝ) + (u - ((82 / 25) : ℝ)) * ((209107039 / 380000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((31546657805691 / 3906250000000000) : ℝ) * (((329 / 100) : ℝ) - u) ^ 3 + ((14365613512588153 / 593750000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 1 * (((329 / 100) : ℝ) - u) ^ 2 + ((57385016217063991 / 2375000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 2 * (((329 / 100) : ℝ) - u) ^ 1 + ((152823500425610743 / 19000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((31546657805691 / 3906250000000000) : ℝ) * (((329 / 100) : ℝ) - u) ^ 3 + ((14365613512588153 / 593750000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 1 * (((329 / 100) : ℝ) - u) ^ 2 + ((57385016217063991 / 2375000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 2 * (((329 / 100) : ℝ) - u) ^ 1 + ((152823500425610743 / 19000000000000000000) : ℝ) * (u - ((82 / 25) : ℝ)) ^ 3 = (((329 / 100) : ℝ) - ((82 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((230204819 / 125000000) : ℝ) + (u - ((82 / 25) : ℝ)) * ((209107039 / 380000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((329 / 100) : ℝ) - ((82 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_29 {u : ℝ} (hu1 : ((329 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((33 / 10) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1847141369 / 1000000000) : ℝ) + (u - ((329 / 100) : ℝ)) * ((252472857 / 458000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((8043341943453197 / 1000000000000000000) : ℝ) * (((33 / 10) : ℝ) - u) ^ 3 + ((551620905374357523 / 22900000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 1 * (((33 / 10) : ℝ) - u) ^ 2 + ((55067612025094411 / 2290000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 2 * (((33 / 10) : ℝ) - u) ^ 1 + ((1832478171250009 / 229000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((8043341943453197 / 1000000000000000000) : ℝ) * (((33 / 10) : ℝ) - u) ^ 3 + ((551620905374357523 / 22900000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 1 * (((33 / 10) : ℝ) - u) ^ 2 + ((55067612025094411 / 2290000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 2 * (((33 / 10) : ℝ) - u) ^ 1 + ((1832478171250009 / 229000000000000000) : ℝ) * (u - ((329 / 100) : ℝ)) ^ 3 = (((33 / 10) : ℝ) - ((329 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1847141369 / 1000000000) : ℝ) + (u - ((329 / 100) : ℝ)) * ((252472857 / 458000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((33 / 10) : ℝ) - ((329 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_30 {u : ℝ} (hu1 : ((33 / 10) : ℝ) ≤ u) (hu2 : u ≤ ((331 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1852653877 / 1000000000) : ℝ) + (u - ((33 / 10) : ℝ)) * ((1270027163 / 2300000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((8002087878821 / 1000000000000000) : ℝ) * (((331 / 100) : ℝ) - u) ^ 3 + ((5509922849523323 / 230000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 1 * (((331 / 100) : ℝ) - u) ^ 2 + ((54985267542286521 / 2300000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 2 * (((331 / 100) : ℝ) - u) ^ 1 + ((182908483740041689 / 23000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 3 := by positivity
  have hid : ((8002087878821 / 1000000000000000) : ℝ) * (((331 / 100) : ℝ) - u) ^ 3 + ((5509922849523323 / 230000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 1 * (((331 / 100) : ℝ) - u) ^ 2 + ((54985267542286521 / 2300000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 2 * (((331 / 100) : ℝ) - u) ^ 1 + ((182908483740041689 / 23000000000000000000) : ℝ) * (u - ((33 / 10) : ℝ)) ^ 3 = (((331 / 100) : ℝ) - ((33 / 10) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1852653877 / 1000000000) : ℝ) + (u - ((33 / 10) : ℝ)) * ((1270027163 / 2300000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((331 / 100) : ℝ) - ((33 / 10) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_31 {u : ℝ} (hu1 : ((331 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((83 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((371635147 / 200000000) : ℝ) + (u - ((331 / 100) : ℝ)) * ((127763177 / 231000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7952542001740943 / 1000000000000000000) : ℝ) * (((83 / 25) : ℝ) - u) ^ 3 + ((1374426901415390407 / 57750000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 1 * (((83 / 25) : ℝ) - u) ^ 2 + ((342776749742274101 / 14437500000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 2 * (((83 / 25) : ℝ) - u) ^ 1 + ((28496223692439631 / 3609375000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7952542001740943 / 1000000000000000000) : ℝ) * (((83 / 25) : ℝ) - u) ^ 3 + ((1374426901415390407 / 57750000000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 1 * (((83 / 25) : ℝ) - u) ^ 2 + ((342776749742274101 / 14437500000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 2 * (((83 / 25) : ℝ) - u) ^ 1 + ((28496223692439631 / 3609375000000000000) : ℝ) * (u - ((331 / 100) : ℝ)) ^ 3 = (((83 / 25) : ℝ) - ((331 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((371635147 / 200000000) : ℝ) + (u - ((331 / 100) : ℝ)) * ((127763177 / 231000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((83 / 25) : ℝ) - ((331 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_32 {u : ℝ} (hu1 : ((83 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((333 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1863706609 / 1000000000) : ℝ) + (u - ((83 / 25) : ℝ)) * ((160647373 / 290000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((123360267337401 / 15625000000000000) : ℝ) * (((333 / 100) : ℝ) - u) ^ 3 + ((42810417353244737 / 1812500000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 1 * (((333 / 100) : ℝ) - u) ^ 2 + ((170769818903181837 / 7250000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 2 * (((333 / 100) : ℝ) - u) ^ 1 + ((227069344993034229 / 29000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((123360267337401 / 15625000000000000) : ℝ) * (((333 / 100) : ℝ) - u) ^ 3 + ((42810417353244737 / 1812500000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 1 * (((333 / 100) : ℝ) - u) ^ 2 + ((170769818903181837 / 7250000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 2 * (((333 / 100) : ℝ) - u) ^ 1 + ((227069344993034229 / 29000000000000000000) : ℝ) * (u - ((83 / 25) : ℝ)) ^ 3 = (((333 / 100) : ℝ) - ((83 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1863706609 / 1000000000) : ℝ) + (u - ((83 / 25) : ℝ)) * ((160647373 / 290000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((333 / 100) : ℝ) - ((83 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_33 {u : ℝ} (hu1 : ((333 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((167 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((934623087 / 500000000) : ℝ) + (u - ((333 / 100) : ℝ)) * ((1292669667 / 2330000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7829976999759801 / 1000000000000000000) : ℝ) * (((167 / 50) : ℝ) - u) ^ 3 + ((2728084176905110001 / 116500000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 1 * (((167 / 50) : ℝ) - u) ^ 2 + ((1359828158330674099 / 58250000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 2 * (((167 / 50) : ℝ) - u) ^ 1 + ((225941206302682267 / 29125000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7829976999759801 / 1000000000000000000) : ℝ) * (((167 / 50) : ℝ) - u) ^ 3 + ((2728084176905110001 / 116500000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 1 * (((167 / 50) : ℝ) - u) ^ 2 + ((1359828158330674099 / 58250000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 2 * (((167 / 50) : ℝ) - u) ^ 1 + ((225941206302682267 / 29125000000000000000) : ℝ) * (u - ((333 / 100) : ℝ)) ^ 3 = (((167 / 50) : ℝ) - ((333 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((934623087 / 500000000) : ℝ) + (u - ((333 / 100) : ℝ)) * ((1292669667 / 2330000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((167 / 50) : ℝ) - ((333 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_34 {u : ℝ} (hu1 : ((167 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((67 / 20) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1874794113 / 1000000000) : ℝ) + (u - ((167 / 50) : ℝ)) * ((1300104659 / 2340000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((969704683702499 / 125000000000000000) : ℝ) * (((67 / 20) : ℝ) - u) ^ 3 + ((135679474816010329 / 5850000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 1 * (((67 / 20) : ℝ) - u) ^ 2 + ((54086290867253309 / 2340000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 2 * (((67 / 20) : ℝ) - u) ^ 1 + ((7186951980295363 / 936000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((969704683702499 / 125000000000000000) : ℝ) * (((67 / 20) : ℝ) - u) ^ 3 + ((135679474816010329 / 5850000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 1 * (((67 / 20) : ℝ) - u) ^ 2 + ((54086290867253309 / 2340000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 2 * (((67 / 20) : ℝ) - u) ^ 1 + ((7186951980295363 / 936000000000000000) : ℝ) * (u - ((167 / 50) : ℝ)) ^ 3 = (((67 / 20) : ℝ) - ((167 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1874794113 / 1000000000) : ℝ) + (u - ((167 / 50) : ℝ)) * ((1300104659 / 2340000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((67 / 20) : ℝ) - ((167 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_35 {u : ℝ} (hu1 : ((67 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((84 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((470087529 / 250000000) : ℝ) + (u - ((67 / 20) : ℝ)) * ((653742391 / 1175000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((61426938532439 / 8000000000000000) : ℝ) * (((84 / 25) : ℝ) - u) ^ 3 + ((1348232759867161 / 58750000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 1 * (((84 / 25) : ℝ) - u) ^ 2 + ((6715935626580753 / 293750000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 2 * (((84 / 25) : ℝ) - u) ^ 1 + ((696966608366053 / 91796875000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 3 := by positivity
  have hid : ((61426938532439 / 8000000000000000) : ℝ) * (((84 / 25) : ℝ) - u) ^ 3 + ((1348232759867161 / 58750000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 1 * (((84 / 25) : ℝ) - u) ^ 2 + ((6715935626580753 / 293750000000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 2 * (((84 / 25) : ℝ) - u) ^ 1 + ((696966608366053 / 91796875000000000) : ℝ) * (u - ((67 / 20) : ℝ)) ^ 3 = (((84 / 25) : ℝ) - ((67 / 20) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((470087529 / 250000000) : ℝ) + (u - ((67 / 20) : ℝ)) * ((653742391 / 1175000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((84 / 25) : ℝ) - ((67 / 20) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_36 {u : ℝ} (hu1 : ((84 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((337 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((942956941 / 500000000) : ℝ) + (u - ((84 / 25) : ℝ)) * ((1314810841 / 2360000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((14829074878799 / 1953125000000000) : ℝ) * (((337 / 100) : ℝ) - u) ^ 3 + ((41824904583017331 / 1843750000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 1 * (((337 / 100) : ℝ) - u) ^ 2 + ((41654948598937177 / 1843750000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 2 * (((337 / 100) : ℝ) - u) ^ 1 + ((442518287289104871 / 59000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((14829074878799 / 1953125000000000) : ℝ) * (((337 / 100) : ℝ) - u) ^ 3 + ((41824904583017331 / 1843750000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 1 * (((337 / 100) : ℝ) - u) ^ 2 + ((41654948598937177 / 1843750000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 2 * (((337 / 100) : ℝ) - u) ^ 1 + ((442518287289104871 / 59000000000000000000) : ℝ) * (u - ((84 / 25) : ℝ)) ^ 3 = (((337 / 100) : ℝ) - ((84 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((942956941 / 500000000) : ℝ) + (u - ((84 / 25) : ℝ)) * ((1314810841 / 2360000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((337 / 100) : ℝ) - ((84 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_37 {u : ℝ} (hu1 : ((337 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((169 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((378297023 / 200000000) : ℝ) + (u - ((337 / 100) : ℝ)) * ((440694541 / 790000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7500309331171269 / 1000000000000000000) : ℝ) * (((169 / 50) : ℝ) - u) ^ 3 + ((884885471168834961 / 39500000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 1 * (((169 / 50) : ℝ) - u) ^ 2 + ((440503892267951257 / 19750000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 2 * (((169 / 50) : ℝ) - u) ^ 1 + ((73096163924438803 / 9875000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7500309331171269 / 1000000000000000000) : ℝ) * (((169 / 50) : ℝ) - u) ^ 3 + ((884885471168834961 / 39500000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 1 * (((169 / 50) : ℝ) - u) ^ 2 + ((440503892267951257 / 19750000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 2 * (((169 / 50) : ℝ) - u) ^ 1 + ((73096163924438803 / 9875000000000000000) : ℝ) * (u - ((337 / 100) : ℝ)) ^ 3 = (((169 / 50) : ℝ) - ((337 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((378297023 / 200000000) : ℝ) + (u - ((337 / 100) : ℝ)) * ((440694541 / 790000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((169 / 50) : ℝ) - ((337 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_38 {u : ℝ} (hu1 : ((169 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((339 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1897063527 / 1000000000) : ℝ) + (u - ((169 / 50) : ℝ)) * ((664651949 / 1190000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((925267886701757 / 125000000000000000) : ℝ) * (((339 / 100) : ℝ) - u) ^ 3 + ((657533479512182419 / 29750000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 1 * (((339 / 100) : ℝ) - u) ^ 2 + ((1308887330694888689 / 59500000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 2 * (((339 / 100) : ℝ) - u) ^ 1 + ((868496144295836353 / 119000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((925267886701757 / 125000000000000000) : ℝ) * (((339 / 100) : ℝ) - u) ^ 3 + ((657533479512182419 / 29750000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 1 * (((339 / 100) : ℝ) - u) ^ 2 + ((1308887330694888689 / 59500000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 2 * (((339 / 100) : ℝ) - u) ^ 1 + ((868496144295836353 / 119000000000000000000) : ℝ) * (u - ((169 / 50) : ℝ)) ^ 3 = (((339 / 100) : ℝ) - ((169 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1897063527 / 1000000000) : ℝ) + (u - ((169 / 50) : ℝ)) * ((664651949 / 1190000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((339 / 100) : ℝ) - ((169 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_39 {u : ℝ} (hu1 : ((339 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((17 / 5) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((951324419 / 500000000) : ℝ) + (u - ((339 / 100) : ℝ)) * ((1336472419 / 2390000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7298286422654087 / 1000000000000000000) : ℝ) * (((17 / 5) : ℝ) - u) ^ 3 + ((260330622595828797 / 11950000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 1 * (((17 / 5) : ℝ) - u) ^ 2 + ((12951250521963821 / 597500000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 2 * (((17 / 5) : ℝ) - u) ^ 1 + ((214772370080701 / 29875000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7298286422654087 / 1000000000000000000) : ℝ) * (((17 / 5) : ℝ) - u) ^ 3 + ((260330622595828797 / 11950000000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 1 * (((17 / 5) : ℝ) - u) ^ 2 + ((12951250521963821 / 597500000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 2 * (((17 / 5) : ℝ) - u) ^ 1 + ((214772370080701 / 29875000000000000) : ℝ) * (u - ((339 / 100) : ℝ)) ^ 3 = (((17 / 5) : ℝ) - ((339 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((951324419 / 500000000) : ℝ) + (u - ((339 / 100) : ℝ)) * ((1336472419 / 2390000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((17 / 5) : ℝ) - ((339 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_40 {u : ℝ} (hu1 : ((17 / 5) : ℝ) ≤ u) (hu2 : u ≤ ((341 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1908240773 / 1000000000) : ℝ) + (u - ((17 / 5) : ℝ)) * ((111965827 / 200000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((898629139459 / 125000000000000) : ℝ) * (((341 / 100) : ℝ) - u) ^ 3 + ((53630274094541 / 2500000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 1 * (((341 / 100) : ℝ) - u) ^ 2 + ((1066887150464803 / 50000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 2 * (((341 / 100) : ℝ) - u) ^ 1 + ((7074669620048433 / 1000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 3 := by positivity
  have hid : ((898629139459 / 125000000000000) : ℝ) * (((341 / 100) : ℝ) - u) ^ 3 + ((53630274094541 / 2500000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 1 * (((341 / 100) : ℝ) - u) ^ 2 + ((1066887150464803 / 50000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 2 * (((341 / 100) : ℝ) - u) ^ 1 + ((7074669620048433 / 1000000000000000000) : ℝ) * (u - ((17 / 5) : ℝ)) ^ 3 = (((341 / 100) : ℝ) - ((17 / 5) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1908240773 / 1000000000) : ℝ) + (u - ((17 / 5) : ℝ)) * ((111965827 / 200000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((341 / 100) : ℝ) - ((17 / 5) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_41 {u : ℝ} (hu1 : ((341 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((171 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((382767813 / 200000000) : ℝ) + (u - ((341 / 100) : ℝ)) * ((675328567 / 1205000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((7074668970048433 / 1000000000000000000) : ℝ) * (((171 / 50) : ℝ) - u) ^ 3 + ((2543053408374841829 / 120500000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 1 * (((171 / 50) : ℝ) - u) ^ 2 + ((1264345098920604699 / 60250000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 2 * (((171 / 50) : ℝ) - u) ^ 1 + ((209533694467816223 / 30125000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((7074668970048433 / 1000000000000000000) : ℝ) * (((171 / 50) : ℝ) - u) ^ 3 + ((2543053408374841829 / 120500000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 1 * (((171 / 50) : ℝ) - u) ^ 2 + ((1264345098920604699 / 60250000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 2 * (((171 / 50) : ℝ) - u) ^ 1 + ((209533694467816223 / 30125000000000000000) : ℝ) * (u - ((341 / 100) : ℝ)) ^ 3 = (((171 / 50) : ℝ) - ((341 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((382767813 / 200000000) : ℝ) + (u - ((341 / 100) : ℝ)) * ((675328567 / 1205000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((171 / 50) : ℝ) - ((341 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_42 {u : ℝ} (hu1 : ((171 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((343 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((479860863 / 250000000) : ℝ) + (u - ((171 / 50) : ℝ)) * ((1357674757 / 2420000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((869434347895503 / 125000000000000000) : ℝ) * (((343 / 100) : ℝ) - u) ^ 3 + ((627446396585066337 / 30250000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 1 * (((343 / 100) : ℝ) - u) ^ 2 + ((1247405746818618821 / 60500000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 2 * (((343 / 100) : ℝ) - u) ^ 1 + ((826638735140328731 / 121000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((869434347895503 / 125000000000000000) : ℝ) * (((343 / 100) : ℝ) - u) ^ 3 + ((627446396585066337 / 30250000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 1 * (((343 / 100) : ℝ) - u) ^ 2 + ((1247405746818618821 / 60500000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 2 * (((343 / 100) : ℝ) - u) ^ 1 + ((826638735140328731 / 121000000000000000000) : ℝ) * (u - ((171 / 50) : ℝ)) ^ 3 = (((343 / 100) : ℝ) - ((171 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((479860863 / 250000000) : ℝ) + (u - ((171 / 50) : ℝ)) * ((1357674757 / 2420000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((343 / 100) : ℝ) - ((171 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_43 {u : ℝ} (hu1 : ((343 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((86 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1925053679 / 1000000000) : ℝ) + (u - ((343 / 100) : ℝ)) * ((272928697 / 486000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6831724352399411 / 1000000000000000000) : ℝ) * (((86 / 25) : ℝ) - u) ^ 3 + ((618631859147469569 / 30375000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 1 * (((86 / 25) : ℝ) - u) ^ 2 + ((153685654803457663 / 7593750000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 2 * (((86 / 25) : ℝ) - u) ^ 1 + ((6363265076007271 / 949218750000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6831724352399411 / 1000000000000000000) : ℝ) * (((86 / 25) : ℝ) - u) ^ 3 + ((618631859147469569 / 30375000000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 1 * (((86 / 25) : ℝ) - u) ^ 2 + ((153685654803457663 / 7593750000000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 2 * (((86 / 25) : ℝ) - u) ^ 1 + ((6363265076007271 / 949218750000000000) : ℝ) * (u - ((343 / 100) : ℝ)) ^ 3 = (((86 / 25) : ℝ) - ((343 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((1925053679 / 1000000000) : ℝ) + (u - ((343 / 100) : ℝ)) * ((272928697 / 486000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((86 / 25) : ℝ) - ((343 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_44 {u : ℝ} (hu1 : ((86 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((69 / 20) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((241333687 / 125000000) : ℝ) + (u - ((86 / 25) : ℝ)) * ((274312799 / 488000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((26186275293497 / 3906250000000000) : ℝ) * (((69 / 20) : ℝ) - u) ^ 3 + ((7616739142386263 / 381250000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 1 * (((69 / 20) : ℝ) - u) ^ 2 + ((6053111009078647 / 305000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 2 * (((69 / 20) : ℝ) - u) ^ 1 + ((3206952040991037 / 488000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((26186275293497 / 3906250000000000) : ℝ) * (((69 / 20) : ℝ) - u) ^ 3 + ((7616739142386263 / 381250000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 1 * (((69 / 20) : ℝ) - u) ^ 2 + ((6053111009078647 / 305000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 2 * (((69 / 20) : ℝ) - u) ^ 1 + ((3206952040991037 / 488000000000000000) : ℝ) * (u - ((86 / 25) : ℝ)) ^ 3 = (((69 / 20) : ℝ) - ((86 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((241333687 / 125000000) : ℝ) + (u - ((86 / 25) : ℝ)) * ((274312799 / 488000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((69 / 20) : ℝ) - ((86 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_45 {u : ℝ} (hu1 : ((69 / 20) : ℝ) ≤ u) (hu2 : u ≤ ((173 / 50) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((96814533 / 50000000) : ℝ) + (u - ((69 / 20) : ℝ)) * ((172304619 / 306250000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((52572983590017 / 8000000000000000) : ℝ) * (((173 / 50) : ℝ) - u) ^ 3 + ((19186795727885203 / 980000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 1 * (((173 / 50) : ℝ) - u) ^ 2 + ((47634191647718491 / 2450000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 2 * (((173 / 50) : ℝ) - u) ^ 1 + ((39419215570113209 / 6125000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 3 := by positivity
  have hid : ((52572983590017 / 8000000000000000) : ℝ) * (((173 / 50) : ℝ) - u) ^ 3 + ((19186795727885203 / 980000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 1 * (((173 / 50) : ℝ) - u) ^ 2 + ((47634191647718491 / 2450000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 2 * (((173 / 50) : ℝ) - u) ^ 1 + ((39419215570113209 / 6125000000000000000) : ℝ) * (u - ((69 / 20) : ℝ)) ^ 3 = (((173 / 50) : ℝ) - ((69 / 20) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((96814533 / 50000000) : ℝ) + (u - ((69 / 20) : ℝ)) * ((172304619 / 306250000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((173 / 50) : ℝ) - ((69 / 20) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_46 {u : ℝ} (hu1 : ((173 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((347 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((970958467 / 500000000) : ℝ) + (u - ((173 / 50) : ℝ)) * ((92350867 / 164000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((804473696328841 / 125000000000000000) : ℝ) * (((347 / 100) : ℝ) - u) ^ 3 + ((196465186280375677 / 10250000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 1 * (((347 / 100) : ℝ) - u) ^ 2 + ((390073615720547003 / 20500000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 2 * (((347 / 100) : ℝ) - u) ^ 1 + ((258153987164218839 / 41000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 3 := by positivity
  have hid : ((804473696328841 / 125000000000000000) : ℝ) * (((347 / 100) : ℝ) - u) ^ 3 + ((196465186280375677 / 10250000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 1 * (((347 / 100) : ℝ) - u) ^ 2 + ((390073615720547003 / 20500000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 2 * (((347 / 100) : ℝ) - u) ^ 1 + ((258153987164218839 / 41000000000000000000) : ℝ) * (u - ((173 / 50) : ℝ)) ^ 3 = (((347 / 100) : ℝ) - ((173 / 50) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((970958467 / 500000000) : ℝ) + (u - ((173 / 50) : ℝ)) * ((92350867 / 164000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((347 / 100) : ℝ) - ((173 / 50) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_47 {u : ℝ} (hu1 : ((347 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((87 / 25) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((389509617 / 200000000) : ℝ) + (u - ((347 / 100) : ℝ)) * ((1392042793 / 2470000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6296438138151679 / 1000000000000000000) : ℝ) * (((87 / 25) : ℝ) - u) ^ 3 + ((1157565434496476219 / 61750000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 1 * (((87 / 25) : ℝ) - u) ^ 2 + ((287189560429047149 / 15437500000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 2 * (((87 / 25) : ℝ) - u) ^ 1 + ((23749878481684643 / 3859375000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6296438138151679 / 1000000000000000000) : ℝ) * (((87 / 25) : ℝ) - u) ^ 3 + ((1157565434496476219 / 61750000000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 1 * (((87 / 25) : ℝ) - u) ^ 2 + ((287189560429047149 / 15437500000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 2 * (((87 / 25) : ℝ) - u) ^ 1 + ((23749878481684643 / 3859375000000000000) : ℝ) * (u - ((347 / 100) : ℝ)) ^ 3 = (((87 / 25) : ℝ) - ((347 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((389509617 / 200000000) : ℝ) + (u - ((347 / 100) : ℝ)) * ((1392042793 / 2470000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((87 / 25) : ℝ) - ((347 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_48 {u : ℝ} (hu1 : ((87 / 25) : ℝ) ≤ u) (hu2 : u ≤ ((349 / 100) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((976591943 / 500000000) : ℝ) + (u - ((87 / 25) : ℝ)) * ((69938847 / 124000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((96153350760869 / 15625000000000000) : ℝ) * (((349 / 100) : ℝ) - u) ^ 3 + ((35485479507000659 / 1937500000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 1 * (((349 / 100) : ℝ) - u) ^ 2 + ((140813061717896243 / 7750000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 2 * (((349 / 100) : ℝ) - u) ^ 1 + ((186252919788938487 / 31000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 3 := by positivity
  have hid : ((96153350760869 / 15625000000000000) : ℝ) * (((349 / 100) : ℝ) - u) ^ 3 + ((35485479507000659 / 1937500000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 1 * (((349 / 100) : ℝ) - u) ^ 2 + ((140813061717896243 / 7750000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 2 * (((349 / 100) : ℝ) - u) ^ 1 + ((186252919788938487 / 31000000000000000000) : ℝ) * (u - ((87 / 25) : ℝ)) ^ 3 = (((349 / 100) : ℝ) - ((87 / 25) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((976591943 / 500000000) : ℝ) + (u - ((87 / 25) : ℝ)) * ((69938847 / 124000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((349 / 100) : ℝ) - ((87 / 25) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos
private lemma mid_chain_49 {u : ℝ} (hu1 : ((349 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((7 / 2) : ℝ)) :
    0 ≤ u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((489706029 / 250000000) : ℝ) + (u - ((349 / 100) : ℝ)) * ((2822221 / 5000000) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((6008158299643177 / 1000000000000000000) : ℝ) * (((7 / 2) : ℝ) - u) ^ 3 + ((357506225717449 / 20000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 1 * (((7 / 2) : ℝ) - u) ^ 2 + ((7090742136683 / 400000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 2 * (((7 / 2) : ℝ) - u) ^ 1 + ((46877643907 / 8000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 3 := by positivity
  have hid : ((6008158299643177 / 1000000000000000000) : ℝ) * (((7 / 2) : ℝ) - u) ^ 3 + ((357506225717449 / 20000000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 1 * (((7 / 2) : ℝ) - u) ^ 2 + ((7090742136683 / 400000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 2 * (((7 / 2) : ℝ) - u) ^ 1 + ((46877643907 / 8000000000000) : ℝ) * (u - ((349 / 100) : ℝ)) ^ 3 = (((7 / 2) : ℝ) - ((349 / 100) : ℝ)) ^ 3 * (u * (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - (((489706029 / 250000000) : ℝ) + (u - ((349 / 100) : ℝ)) * ((2822221 / 5000000) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((7 / 2) : ℝ) - ((349 / 100) : ℝ)) ^ 3 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

-- mid const [7/2,7401/1250]
private lemma mid_const_poly_p0 {u : ℝ} (hu1 : ((7 / 2) : ℝ) ≤ u) (hu2 : u ≤ ((10263 / 2500) : ℝ)) :
    0 ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((4603729701 / 4000000000000) : ℝ) * (((10263 / 2500) : ℝ) - u) ^ 2 + ((13639787297 / 2500000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 1 * (((10263 / 2500) : ℝ) - u) ^ 1 + ((12501983381637 / 6250000000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 2 := by positivity
  have hid : ((4603729701 / 4000000000000) : ℝ) * (((10263 / 2500) : ℝ) - u) ^ 2 + ((13639787297 / 2500000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 1 * (((10263 / 2500) : ℝ) - u) ^ 1 + ((12501983381637 / 6250000000000000000) : ℝ) * (u - ((7 / 2) : ℝ)) ^ 2 = (((10263 / 2500) : ℝ) - ((7 / 2) : ℝ)) ^ 2 * ((((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((10263 / 2500) : ℝ) - ((7 / 2) : ℝ)) ^ 2 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_const_poly_p1 {u : ℝ} (hu1 : ((10263 / 2500) : ℝ) ≤ u) (hu2 : u ≤ ((2944 / 625) : ℝ)) :
    0 ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((12501983381637 / 6250000000000000000) : ℝ) * (((2944 / 625) : ℝ) - u) ^ 2 + ((994279080253 / 390625000000000000) : ℝ) * (u - ((10263 / 2500) : ℝ)) ^ 1 * (((2944 / 625) : ℝ) - u) ^ 1 + ((224223020464189 / 195312500000000000) : ℝ) * (u - ((10263 / 2500) : ℝ)) ^ 2 := by positivity
  have hid : ((12501983381637 / 6250000000000000000) : ℝ) * (((2944 / 625) : ℝ) - u) ^ 2 + ((994279080253 / 390625000000000000) : ℝ) * (u - ((10263 / 2500) : ℝ)) ^ 1 * (((2944 / 625) : ℝ) - u) ^ 1 + ((224223020464189 / 195312500000000000) : ℝ) * (u - ((10263 / 2500) : ℝ)) ^ 2 = (((2944 / 625) : ℝ) - ((10263 / 2500) : ℝ)) ^ 2 * ((((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((2944 / 625) : ℝ) - ((10263 / 2500) : ℝ)) ^ 2 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_const_poly_p2 {u : ℝ} (hu1 : ((2944 / 625) : ℝ) ≤ u) (hu2 : u ≤ ((7401 / 1250) : ℝ)) :
    0 ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ) := by
  have hnn : (0:ℝ) ≤ ((224223020464189 / 195312500000000000) : ℝ) * (((7401 / 1250) : ℝ) - u) ^ 2 + ((1344343843704881 / 195312500000000000) : ℝ) * (u - ((2944 / 625) : ℝ)) ^ 1 * (((7401 / 1250) : ℝ) - u) ^ 1 + ((16132696758877173 / 1562500000000000000) : ℝ) * (u - ((2944 / 625) : ℝ)) ^ 2 := by positivity
  have hid : ((224223020464189 / 195312500000000000) : ℝ) * (((7401 / 1250) : ℝ) - u) ^ 2 + ((1344343843704881 / 195312500000000000) : ℝ) * (u - ((2944 / 625) : ℝ)) ^ 1 * (((7401 / 1250) : ℝ) - u) ^ 1 + ((16132696758877173 / 1562500000000000000) : ℝ) * (u - ((2944 / 625) : ℝ)) ^ 2 = (((7401 / 1250) : ℝ) - ((2944 / 625) : ℝ)) ^ 2 * ((((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ)) := by ring
  have hpos : (0:ℝ) < (((7401 / 1250) : ℝ) - ((2944 / 625) : ℝ)) ^ 2 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_const_poly {u : ℝ} (hu1 : ((7 / 2) : ℝ) ≤ u) (hu2 : u ≤ ((7401 / 1250) : ℝ)) :
    0 ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) - ((2809 / 5000) : ℝ) := by
  rcases le_total u ((10263 / 2500) : ℝ) with h | h
  · exact mid_const_poly_p0 hu1 h
  rcases le_total u ((2944 / 625) : ℝ) with h | h
  · exact mid_const_poly_p1 (by linarith) h
  exact mid_const_poly_p2 (by linarith) hu2


/-! ### Pointwise Buchstab majorants on the two windows -/

private lemma omega_le_low_half1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  have hub : (0:ℝ) < u + ((1 / 4) : ℝ) := by linarith
  have hxabs : |(u - ((9 / 4) : ℝ)) / (u + ((1 / 4) : ℝ))| ≤ ((1 / 9) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hub]; linarith
    · rw [div_le_iff₀ hub]; linarith
  have hlog := log_half_bound (a := ((9 / 4) : ℝ)) (b := ((1 / 4) : ℝ)) (c := ((5 / 4) : ℝ)) (C0 := ((21567641742349 / 96653663595720) : ℝ)) (T2 := ((1 / 29160) : ℝ)) (xmax := ((1 / 9) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hub (by norm_num) (by norm_num) hxabs log_five_four_le (by norm_num)
  have hq := low_log_half1 hu1 hu2
  exact omega_le_of_log_bound hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((9 / 4) : ℝ)) (b := ((1 / 4) : ℝ)) (c := ((5 / 4) : ℝ)) (C0 := ((21567641742349 / 96653663595720) : ℝ)) (T2 := ((1 / 29160) : ℝ))
      (by norm_num) (by norm_num) (by linarith) (by linarith) hub hq hlog

private lemma omega_le_low_half2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  have hub : (0:ℝ) < u + ((3 / 4) : ℝ) := by linarith
  have hxabs : |(u - ((11 / 4) : ℝ)) / (u + ((3 / 4) : ℝ))| ≤ ((1 / 13) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hub]; linarith
    · rw [div_le_iff₀ hub]; linarith
  have hlog := log_half_bound (a := ((11 / 4) : ℝ)) (b := ((3 / 4) : ℝ)) (c := ((7 / 4) : ℝ)) (C0 := ((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) (T2 := ((1 / 184548) : ℝ)) (xmax := ((1 / 13) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hub (by norm_num) (by norm_num) hxabs log_seven_four_le (by norm_num)
  have hq := low_log_half2 hu1 hu2
  exact omega_le_of_log_bound hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((11 / 4) : ℝ)) (b := ((3 / 4) : ℝ)) (c := ((7 / 4) : ℝ)) (C0 := ((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) (T2 := ((1 / 184548) : ℝ))
      (by norm_num) (by norm_num) (by linarith) (by linarith) hub hq hlog

private lemma omega_le_mid_half1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((12459 / 5000) : ℝ) ≤ u) (hu2 : u ≤ ((5 / 2) : ℝ)) :
    ω u ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) := by
  have hub : (0:ℝ) < u + ((1 / 4) : ℝ) := by linarith
  have hxabs : |(u - ((9 / 4) : ℝ)) / (u + ((1 / 4) : ℝ))| ≤ ((1 / 9) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hub]; linarith
    · rw [div_le_iff₀ hub]; linarith
  have hlog := log_half_bound (a := ((9 / 4) : ℝ)) (b := ((1 / 4) : ℝ)) (c := ((5 / 4) : ℝ)) (C0 := ((21567641742349 / 96653663595720) : ℝ)) (T2 := ((1 / 29160) : ℝ)) (xmax := ((1 / 9) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hub (by norm_num) (by norm_num) hxabs log_five_four_le (by norm_num)
  have hq := mid_log_half1 hu1 hu2
  exact omega_le_of_log_bound hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((9 / 4) : ℝ)) (b := ((1 / 4) : ℝ)) (c := ((5 / 4) : ℝ)) (C0 := ((21567641742349 / 96653663595720) : ℝ)) (T2 := ((1 / 29160) : ℝ))
      (by norm_num) (by norm_num) (by linarith) (by linarith) hub hq hlog

private lemma omega_le_mid_half2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((5 / 2) : ℝ) ≤ u) (hu2 : u ≤ (3 : ℝ)) :
    ω u ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) := by
  have hub : (0:ℝ) < u + ((3 / 4) : ℝ) := by linarith
  have hxabs : |(u - ((11 / 4) : ℝ)) / (u + ((3 / 4) : ℝ))| ≤ ((1 / 13) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hub]; linarith
    · rw [div_le_iff₀ hub]; linarith
  have hlog := log_half_bound (a := ((11 / 4) : ℝ)) (b := ((3 / 4) : ℝ)) (c := ((7 / 4) : ℝ)) (C0 := ((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) (T2 := ((1 / 184548) : ℝ)) (xmax := ((1 / 13) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hub (by norm_num) (by norm_num) hxabs log_seven_four_le (by norm_num)
  have hq := mid_log_half2 hu1 hu2
  exact omega_le_of_log_bound hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((11 / 4) : ℝ)) (b := ((3 / 4) : ℝ)) (c := ((7 / 4) : ℝ)) (C0 := ((40239713723683889512431561 / 71905965822009950365254520) : ℝ)) (T2 := ((1 / 184548) : ℝ))
      (by norm_num) (by norm_num) (by linarith) (by linarith) hub hq hlog

private lemma omega_le_low_inv {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((93 / 50) : ℝ) ≤ u) (hu2 : u ≤ (2:ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  exact omega_le_of_inv hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (by linarith) hu2 (low_inv_poly hu1 hu2)

private lemma node50 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    (((7 / 2) : ℝ)) * ω (((7 / 2) : ℝ)) ≤ ((982234279 / 500000000) : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  exact n50

private lemma omega_le_low_chain {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (3:ℝ) ≤ u) (hu2 : u ≤ ((7 / 2) : ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  rcases le_total u (((301 / 100) : ℝ)) with h0 | h0
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := (3 : ℝ)) (b := ((301 / 100) : ℝ)) (L := ((9950331 / 1000000000) : ℝ)) (Pk := ((4233 / 2500) : ℝ)) (C := ((1009950331 / 2000000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_0) (by simpa using n0) (by norm_num) (low_chain_0 hu1 h0) ⟨hu1, h0⟩
  rcases le_total u (((151 / 50) : ℝ)) with h1 | h1
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((301 / 100) : ℝ)) (b := ((151 / 50) : ℝ)) (L := ((4950657 / 250000000) : ℝ)) (Pk := ((212281219 / 125000000) : ℝ)) (C := ((254950657 / 502500000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_1) (by simpa using n1) (by norm_num) (low_chain_1 (by linarith) h1) ⟨by linarith, h1⟩
  rcases le_total u (((303 / 100) : ℝ)) with h2 | h2
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((151 / 50) : ℝ)) (b := ((303 / 100) : ℝ)) (L := ((29558803 / 1000000000) : ℝ)) (Pk := ((1703323397 / 1000000000) : ℝ)) (C := ((1029558803 / 2020000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_2) (by simpa using n2) (by norm_num) (low_chain_2 (by linarith) h2) ⟨by linarith, h2⟩
  rcases le_total u (((76 / 25) : ℝ)) with h3 | h3
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((303 / 100) : ℝ)) (b := ((76 / 25) : ℝ)) (L := ((19610357 / 500000000) : ℝ)) (Pk := ((1708420223 / 1000000000) : ℝ)) (C := ((74230051 / 145000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_3) (by simpa using n3) (by norm_num) (low_chain_3 (by linarith) h3) ⟨by linarith, h3⟩
  rcases le_total u (((61 / 20) : ℝ)) with h4 | h4
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((76 / 25) : ℝ)) (b := ((61 / 20) : ℝ)) (L := ((9758033 / 200000000) : ℝ)) (Pk := ((1713539537 / 1000000000) : ℝ)) (C := ((209758033 / 408000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_4) (by simpa using n4) (by norm_num) (low_chain_4 (by linarith) h4) ⟨by linarith, h4⟩
  rcases le_total u (((153 / 50) : ℝ)) with h5 | h5
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((61 / 20) : ℝ)) (b := ((153 / 50) : ℝ)) (L := ((58268909 / 1000000000) : ℝ)) (Pk := ((859340333 / 500000000) : ℝ)) (C := ((1058268909 / 2050000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_5) (by simpa using n5) (by norm_num) (low_chain_5 (by linarith) h5) ⟨by linarith, h5⟩
  rcases le_total u (((307 / 100) : ℝ)) with h6 | h6
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((153 / 50) : ℝ)) (b := ((307 / 100) : ℝ)) (L := ((67658649 / 1000000000) : ℝ)) (Pk := ((861921477 / 500000000) : ℝ)) (C := ((1067658649 / 2060000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_6) (by simpa using n6) (by norm_num) (low_chain_6 (by linarith) h6) ⟨by linarith, h6⟩
  rcases le_total u (((77 / 25) : ℝ)) with h7 | h7
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((307 / 100) : ℝ)) (b := ((77 / 25) : ℝ)) (L := ((38480521 / 500000000) : ℝ)) (Pk := ((1729025763 / 1000000000) : ℝ)) (C := ((59831169 / 115000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_7) (by simpa using n7) (by norm_num) (low_chain_7 (by linarith) h7) ⟨by linarith, h7⟩
  rcases le_total u (((309 / 100) : ℝ)) with h8 | h8
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((77 / 25) : ℝ)) (b := ((309 / 100) : ℝ)) (L := ((86177697 / 1000000000) : ℝ)) (Pk := ((867114237 / 500000000) : ℝ)) (C := ((1086177697 / 2080000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_8) (by simpa using n8) (by norm_num) (low_chain_8 (by linarith) h8) ⟨by linarith, h8⟩
  rcases le_total u (((31 / 10) : ℝ)) with h9 | h9
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((309 / 100) : ℝ)) (b := ((31 / 10) : ℝ)) (L := ((4765509 / 50000000) : ℝ)) (Pk := ((1739450483 / 1000000000) : ℝ)) (C := ((54765509 / 104500000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_9) (by simpa using n9) (by norm_num) (low_chain_9 (by linarith) h9) ⟨by linarith, h9⟩
  rcases le_total u (((311 / 100) : ℝ)) with h10 | h10
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((31 / 10) : ℝ)) (b := ((311 / 100) : ℝ)) (L := ((6522501 / 62500000) : ℝ)) (Pk := ((872345601 / 500000000) : ℝ)) (C := ((69022501 / 131250000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_10) (by simpa using n10) (by norm_num) (low_chain_10 (by linarith) h10) ⟨by linarith, h10⟩
  rcases le_total u (((78 / 25) : ℝ)) with h11 | h11
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((311 / 100) : ℝ)) (b := ((78 / 25) : ℝ)) (L := ((56664343 / 500000000) : ℝ)) (Pk := ((87497503 / 50000000) : ℝ)) (C := ((556664343 / 1055000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_11) (by simpa using n11) (by norm_num) (low_chain_11 (by linarith) h11) ⟨by linarith, h11⟩
  rcases le_total u (((313 / 100) : ℝ)) with h12 | h12
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((78 / 25) : ℝ)) (b := ((313 / 100) : ℝ)) (L := ((122217633 / 1000000000) : ℝ)) (Pk := ((3510453 / 2000000) : ℝ)) (C := ((1122217633 / 2120000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_12) (by simpa using n12) (by norm_num) (low_chain_12 (by linarith) h12) ⟨by linarith, h12⟩
  rcases le_total u (((157 / 50) : ℝ)) with h13 | h13
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((313 / 100) : ℝ)) (b := ((157 / 50) : ℝ)) (L := ((131028263 / 1000000000) : ℝ)) (Pk := ((88025999 / 50000000) : ℝ)) (C := ((377009421 / 710000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_13) (by simpa using n13) (by norm_num) (low_chain_13 (by linarith) h13) ⟨by linarith, h13⟩
  rcases le_total u (((63 / 20) : ℝ)) with h14 | h14
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((157 / 50) : ℝ)) (b := ((63 / 20) : ℝ)) (L := ((139761943 / 1000000000) : ℝ)) (Pk := ((441457493 / 250000000) : ℝ)) (C := ((1139761943 / 2140000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_14) (by simpa using n14) (by norm_num) (low_chain_14 (by linarith) h14) ⟨by linarith, h14⟩
  rcases le_total u (((79 / 25) : ℝ)) with h15 | h15
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((63 / 20) : ℝ)) (b := ((79 / 25) : ℝ)) (L := ((74210003 / 500000000) : ℝ)) (Pk := ((1771155963 / 1000000000) : ℝ)) (C := ((13353721 / 25000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_15) (by simpa using n15) (by norm_num) (low_chain_15 (by linarith) h15) ⟨by linarith, h15⟩
  rcases le_total u (((317 / 100) : ℝ)) with h16 | h16
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((79 / 25) : ℝ)) (b := ((317 / 100) : ℝ)) (L := ((125603 / 800000) : ℝ)) (Pk := ((444124363 / 250000000) : ℝ)) (C := ((925603 / 1728000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_16) (by simpa using n16) (by norm_num) (low_chain_16 (by linarith) h16) ⟨by linarith, h16⟩
  rcases le_total u (((159 / 50) : ℝ)) with h17 | h17
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((317 / 100) : ℝ)) (b := ((159 / 50) : ℝ)) (L := ((165514439 / 1000000000) : ℝ)) (Pk := ((1781853951 / 1000000000) : ℝ)) (C := ((1165514439 / 2170000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_17) (by simpa using n17) (by norm_num) (low_chain_17 (by linarith) h17) ⟨by linarith, h17⟩
  rcases le_total u (((319 / 100) : ℝ)) with h18 | h18
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((159 / 50) : ℝ)) (b := ((319 / 100) : ℝ)) (L := ((43488327 / 250000000) : ℝ)) (Pk := ((893612493 / 500000000) : ℝ)) (C := ((293488327 / 545000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_18) (by simpa using n18) (by norm_num) (low_chain_18 (by linarith) h18) ⟨by linarith, h18⟩
  rcases le_total u (((16 / 5) : ℝ)) with h19 | h19
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((319 / 100) : ℝ)) (b := ((16 / 5) : ℝ)) (L := ((91160779 / 500000000) : ℝ)) (Pk := ((1792610093 / 1000000000) : ℝ)) (C := ((197053593 / 365000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_19) (by simpa using n19) (by norm_num) (low_chain_19 (by linarith) h19) ⟨by linarith, h19⟩
  rcases le_total u (((321 / 100) : ℝ)) with h20 | h20
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((16 / 5) : ℝ)) (b := ((321 / 100) : ℝ)) (L := ((190620361 / 1000000000) : ℝ)) (Pk := ((899004411 / 500000000) : ℝ)) (C := ((1190620361 / 2200000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_20) (by simpa using n20) (by norm_num) (low_chain_20 (by linarith) h20) ⟨by linarith, h20⟩
  rcases le_total u (((161 / 50) : ℝ)) with h21 | h21
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((321 / 100) : ℝ)) (b := ((161 / 50) : ℝ)) (L := ((198850861 / 1000000000) : ℝ)) (Pk := ((1803420733 / 1000000000) : ℝ)) (C := ((92219297 / 170000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_21) (by simpa using n21) (by norm_num) (low_chain_21 (by linarith) h21) ⟨by linarith, h21⟩
  rcases le_total u (((323 / 100) : ℝ)) with h22 | h22
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((161 / 50) : ℝ)) (b := ((323 / 100) : ℝ)) (L := ((51753543 / 250000000) : ℝ)) (Pk := ((904422699 / 500000000) : ℝ)) (C := ((301753543 / 555000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_22) (by simpa using n22) (by norm_num) (low_chain_22 (by linarith) h22) ⟨by linarith, h22⟩
  rcases le_total u (((81 / 25) : ℝ)) with h23 | h23
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((323 / 100) : ℝ)) (b := ((81 / 25) : ℝ)) (L := ((215111383 / 1000000000) : ℝ)) (Pk := ((1814282399 / 1000000000) : ℝ)) (C := ((1215111383 / 2230000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_23) (by simpa using n23) (by norm_num) (low_chain_23 (by linarith) h23) ⟨by linarith, h23⟩
  rcases le_total u (((13 / 4) : ℝ)) with h24 | h24
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((81 / 25) : ℝ)) (b := ((13 / 4) : ℝ)) (L := ((55785889 / 250000000) : ℝ)) (Pk := ((1819731329 / 1000000000) : ℝ)) (C := ((305785889 / 560000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_24) (by simpa using n24) (by norm_num) (low_chain_24 (by linarith) h24) ⟨by linarith, h24⟩
  rcases le_total u (((163 / 50) : ℝ)) with h25 | h25
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((13 / 4) : ℝ)) (b := ((163 / 50) : ℝ)) (L := ((14444483 / 62500000) : ℝ)) (Pk := ((114074487 / 62500000) : ℝ)) (C := ((8549387 / 15625000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_25) (by simpa using n25) (by norm_num) (low_chain_25 (by linarith) h25) ⟨by linarith, h25⟩
  rcases le_total u (((327 / 100) : ℝ)) with h26 | h26
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((163 / 50) : ℝ)) (b := ((327 / 100) : ℝ)) (L := ((23901691 / 100000000) : ℝ)) (Pk := ((9153317 / 5000000) : ℝ)) (C := ((123901691 / 226000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_26) (by simpa using n26) (by norm_num) (low_chain_26 (by linarith) h26) ⟨by linarith, h26⟩
  rcases le_total u (((82 / 25) : ℝ)) with h27 | h27
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((327 / 100) : ℝ)) (b := ((82 / 25) : ℝ)) (L := ((24686009 / 100000000) : ℝ)) (Pk := ((114759111 / 62500000) : ℝ)) (C := ((124686009 / 227000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_27) (by simpa using n27) (by norm_num) (low_chain_27 (by linarith) h27) ⟨by linarith, h27⟩
  rcases le_total u (((329 / 100) : ℝ)) with h28 | h28
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((82 / 25) : ℝ)) (b := ((329 / 100) : ℝ)) (L := ((127321117 / 500000000) : ℝ)) (Pk := ((230204819 / 125000000) : ℝ)) (C := ((209107039 / 380000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_28) (by simpa using n28) (by norm_num) (low_chain_28 (by linarith) h28) ⟨by linarith, h28⟩
  rcases le_total u (((33 / 10) : ℝ)) with h29 | h29
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((329 / 100) : ℝ)) (b := ((33 / 10) : ℝ)) (L := ((52472857 / 200000000) : ℝ)) (Pk := ((1847141369 / 1000000000) : ℝ)) (C := ((252472857 / 458000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_29) (by simpa using n29) (by norm_num) (low_chain_29 (by linarith) h29) ⟨by linarith, h29⟩
  rcases le_total u (((331 / 100) : ℝ)) with h30 | h30
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((33 / 10) : ℝ)) (b := ((331 / 100) : ℝ)) (L := ((270027163 / 1000000000) : ℝ)) (Pk := ((1852653877 / 1000000000) : ℝ)) (C := ((1270027163 / 2300000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_30) (by simpa using n30) (by norm_num) (low_chain_30 (by linarith) h30) ⟨by linarith, h30⟩
  rcases le_total u (((83 / 25) : ℝ)) with h31 | h31
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((331 / 100) : ℝ)) (b := ((83 / 25) : ℝ)) (L := ((27763177 / 100000000) : ℝ)) (Pk := ((371635147 / 200000000) : ℝ)) (C := ((127763177 / 231000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_31) (by simpa using n31) (by norm_num) (low_chain_31 (by linarith) h31) ⟨by linarith, h31⟩
  rcases le_total u (((333 / 100) : ℝ)) with h32 | h32
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((83 / 25) : ℝ)) (b := ((333 / 100) : ℝ)) (L := ((35647373 / 125000000) : ℝ)) (Pk := ((1863706609 / 1000000000) : ℝ)) (C := ((160647373 / 290000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_32) (by simpa using n32) (by norm_num) (low_chain_32 (by linarith) h32) ⟨by linarith, h32⟩
  rcases le_total u (((167 / 50) : ℝ)) with h33 | h33
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((333 / 100) : ℝ)) (b := ((167 / 50) : ℝ)) (L := ((292669667 / 1000000000) : ℝ)) (Pk := ((934623087 / 500000000) : ℝ)) (C := ((1292669667 / 2330000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_33) (by simpa using n33) (by norm_num) (low_chain_33 (by linarith) h33) ⟨by linarith, h33⟩
  rcases le_total u (((67 / 20) : ℝ)) with h34 | h34
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((167 / 50) : ℝ)) (b := ((67 / 20) : ℝ)) (L := ((300104659 / 1000000000) : ℝ)) (Pk := ((1874794113 / 1000000000) : ℝ)) (C := ((1300104659 / 2340000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_34) (by simpa using n34) (by norm_num) (low_chain_34 (by linarith) h34) ⟨by linarith, h34⟩
  rcases le_total u (((84 / 25) : ℝ)) with h35 | h35
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((67 / 20) : ℝ)) (b := ((84 / 25) : ℝ)) (L := ((153742391 / 500000000) : ℝ)) (Pk := ((470087529 / 250000000) : ℝ)) (C := ((653742391 / 1175000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_35) (by simpa using n35) (by norm_num) (low_chain_35 (by linarith) h35) ⟨by linarith, h35⟩
  rcases le_total u (((337 / 100) : ℝ)) with h36 | h36
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((84 / 25) : ℝ)) (b := ((337 / 100) : ℝ)) (L := ((314810841 / 1000000000) : ℝ)) (Pk := ((942956941 / 500000000) : ℝ)) (C := ((1314810841 / 2360000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_36) (by simpa using n36) (by norm_num) (low_chain_36 (by linarith) h36) ⟨by linarith, h36⟩
  rcases le_total u (((169 / 50) : ℝ)) with h37 | h37
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((337 / 100) : ℝ)) (b := ((169 / 50) : ℝ)) (L := ((322083623 / 1000000000) : ℝ)) (Pk := ((378297023 / 200000000) : ℝ)) (C := ((440694541 / 790000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_37) (by simpa using n37) (by norm_num) (low_chain_37 (by linarith) h37) ⟨by linarith, h37⟩
  rcases le_total u (((339 / 100) : ℝ)) with h38 | h38
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((169 / 50) : ℝ)) (b := ((339 / 100) : ℝ)) (L := ((164651949 / 500000000) : ℝ)) (Pk := ((1897063527 / 1000000000) : ℝ)) (C := ((664651949 / 1190000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_38) (by simpa using n38) (by norm_num) (low_chain_38 (by linarith) h38) ⟨by linarith, h38⟩
  rcases le_total u (((17 / 5) : ℝ)) with h39 | h39
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((339 / 100) : ℝ)) (b := ((17 / 5) : ℝ)) (L := ((336472419 / 1000000000) : ℝ)) (Pk := ((951324419 / 500000000) : ℝ)) (C := ((1336472419 / 2390000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_39) (by simpa using n39) (by norm_num) (low_chain_39 (by linarith) h39) ⟨by linarith, h39⟩
  rcases le_total u (((341 / 100) : ℝ)) with h40 | h40
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((17 / 5) : ℝ)) (b := ((341 / 100) : ℝ)) (L := ((85897481 / 250000000) : ℝ)) (Pk := ((1908240773 / 1000000000) : ℝ)) (C := ((111965827 / 200000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_40) (by simpa using n40) (by norm_num) (low_chain_40 (by linarith) h40) ⟨by linarith, h40⟩
  rcases le_total u (((171 / 50) : ℝ)) with h41 | h41
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((341 / 100) : ℝ)) (b := ((171 / 50) : ℝ)) (L := ((175328567 / 500000000) : ℝ)) (Pk := ((382767813 / 200000000) : ℝ)) (C := ((675328567 / 1205000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_41) (by simpa using n41) (by norm_num) (low_chain_41 (by linarith) h41) ⟨by linarith, h41⟩
  rcases le_total u (((343 / 100) : ℝ)) with h42 | h42
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((171 / 50) : ℝ)) (b := ((343 / 100) : ℝ)) (L := ((357674757 / 1000000000) : ℝ)) (Pk := ((479860863 / 250000000) : ℝ)) (C := ((1357674757 / 2420000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_42) (by simpa using n42) (by norm_num) (low_chain_42 (by linarith) h42) ⟨by linarith, h42⟩
  rcases le_total u (((86 / 25) : ℝ)) with h43 | h43
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((343 / 100) : ℝ)) (b := ((86 / 25) : ℝ)) (L := ((72928697 / 200000000) : ℝ)) (Pk := ((1925053679 / 1000000000) : ℝ)) (C := ((272928697 / 486000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_43) (by simpa using n43) (by norm_num) (low_chain_43 (by linarith) h43) ⟨by linarith, h43⟩
  rcases le_total u (((69 / 20) : ℝ)) with h44 | h44
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((86 / 25) : ℝ)) (b := ((69 / 20) : ℝ)) (L := ((74312799 / 200000000) : ℝ)) (Pk := ((241333687 / 125000000) : ℝ)) (C := ((274312799 / 488000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_44) (by simpa using n44) (by norm_num) (low_chain_44 (by linarith) h44) ⟨by linarith, h44⟩
  rcases le_total u (((173 / 50) : ℝ)) with h45 | h45
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((69 / 20) : ℝ)) (b := ((173 / 50) : ℝ)) (L := ((47304619 / 125000000) : ℝ)) (Pk := ((96814533 / 50000000) : ℝ)) (C := ((172304619 / 306250000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_45) (by simpa using n45) (by norm_num) (low_chain_45 (by linarith) h45) ⟨by linarith, h45⟩
  rcases le_total u (((347 / 100) : ℝ)) with h46 | h46
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((173 / 50) : ℝ)) (b := ((347 / 100) : ℝ)) (L := ((77052601 / 200000000) : ℝ)) (Pk := ((970958467 / 500000000) : ℝ)) (C := ((92350867 / 164000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_46) (by simpa using n46) (by norm_num) (low_chain_46 (by linarith) h46) ⟨by linarith, h46⟩
  rcases le_total u (((87 / 25) : ℝ)) with h47 | h47
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((347 / 100) : ℝ)) (b := ((87 / 25) : ℝ)) (L := ((392042793 / 1000000000) : ℝ)) (Pk := ((389509617 / 200000000) : ℝ)) (C := ((1392042793 / 2470000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_47) (by simpa using n47) (by norm_num) (low_chain_47 (by linarith) h47) ⟨by linarith, h47⟩
  rcases le_total u (((349 / 100) : ℝ)) with h48 | h48
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((87 / 25) : ℝ)) (b := ((349 / 100) : ℝ)) (L := ((19938847 / 50000000) : ℝ)) (Pk := ((976591943 / 500000000) : ℝ)) (C := ((69938847 / 124000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_48) (by simpa using n48) (by norm_num) (low_chain_48 (by linarith) h48) ⟨by linarith, h48⟩
  · exact omega_le_of_chain hω (fun v => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) (a := ((349 / 100) : ℝ)) (b := ((7 / 2) : ℝ)) (L := ((202733029 / 500000000) : ℝ)) (Pk := ((489706029 / 250000000) : ℝ)) (C := ((2822221 / 5000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_49) (by simpa using n49) (by norm_num) (low_chain_49 (by linarith) hu2) ⟨by linarith, hu2⟩

private lemma omega_le_mid_chain {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (3:ℝ) ≤ u) (hu2 : u ≤ ((7 / 2) : ℝ)) :
    ω u ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  rcases le_total u (((301 / 100) : ℝ)) with h0 | h0
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := (3 : ℝ)) (b := ((301 / 100) : ℝ)) (L := ((9950331 / 1000000000) : ℝ)) (Pk := ((4233 / 2500) : ℝ)) (C := ((1009950331 / 2000000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_0) (by simpa using n0) (by norm_num) (mid_chain_0 hu1 h0) ⟨hu1, h0⟩
  rcases le_total u (((151 / 50) : ℝ)) with h1 | h1
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((301 / 100) : ℝ)) (b := ((151 / 50) : ℝ)) (L := ((4950657 / 250000000) : ℝ)) (Pk := ((212281219 / 125000000) : ℝ)) (C := ((254950657 / 502500000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_1) (by simpa using n1) (by norm_num) (mid_chain_1 (by linarith) h1) ⟨by linarith, h1⟩
  rcases le_total u (((303 / 100) : ℝ)) with h2 | h2
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((151 / 50) : ℝ)) (b := ((303 / 100) : ℝ)) (L := ((29558803 / 1000000000) : ℝ)) (Pk := ((1703323397 / 1000000000) : ℝ)) (C := ((1029558803 / 2020000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_2) (by simpa using n2) (by norm_num) (mid_chain_2 (by linarith) h2) ⟨by linarith, h2⟩
  rcases le_total u (((76 / 25) : ℝ)) with h3 | h3
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((303 / 100) : ℝ)) (b := ((76 / 25) : ℝ)) (L := ((19610357 / 500000000) : ℝ)) (Pk := ((1708420223 / 1000000000) : ℝ)) (C := ((74230051 / 145000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_3) (by simpa using n3) (by norm_num) (mid_chain_3 (by linarith) h3) ⟨by linarith, h3⟩
  rcases le_total u (((61 / 20) : ℝ)) with h4 | h4
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((76 / 25) : ℝ)) (b := ((61 / 20) : ℝ)) (L := ((9758033 / 200000000) : ℝ)) (Pk := ((1713539537 / 1000000000) : ℝ)) (C := ((209758033 / 408000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_4) (by simpa using n4) (by norm_num) (mid_chain_4 (by linarith) h4) ⟨by linarith, h4⟩
  rcases le_total u (((153 / 50) : ℝ)) with h5 | h5
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((61 / 20) : ℝ)) (b := ((153 / 50) : ℝ)) (L := ((58268909 / 1000000000) : ℝ)) (Pk := ((859340333 / 500000000) : ℝ)) (C := ((1058268909 / 2050000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_5) (by simpa using n5) (by norm_num) (mid_chain_5 (by linarith) h5) ⟨by linarith, h5⟩
  rcases le_total u (((307 / 100) : ℝ)) with h6 | h6
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((153 / 50) : ℝ)) (b := ((307 / 100) : ℝ)) (L := ((67658649 / 1000000000) : ℝ)) (Pk := ((861921477 / 500000000) : ℝ)) (C := ((1067658649 / 2060000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_6) (by simpa using n6) (by norm_num) (mid_chain_6 (by linarith) h6) ⟨by linarith, h6⟩
  rcases le_total u (((77 / 25) : ℝ)) with h7 | h7
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((307 / 100) : ℝ)) (b := ((77 / 25) : ℝ)) (L := ((38480521 / 500000000) : ℝ)) (Pk := ((1729025763 / 1000000000) : ℝ)) (C := ((59831169 / 115000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_7) (by simpa using n7) (by norm_num) (mid_chain_7 (by linarith) h7) ⟨by linarith, h7⟩
  rcases le_total u (((309 / 100) : ℝ)) with h8 | h8
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((77 / 25) : ℝ)) (b := ((309 / 100) : ℝ)) (L := ((86177697 / 1000000000) : ℝ)) (Pk := ((867114237 / 500000000) : ℝ)) (C := ((1086177697 / 2080000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_8) (by simpa using n8) (by norm_num) (mid_chain_8 (by linarith) h8) ⟨by linarith, h8⟩
  rcases le_total u (((31 / 10) : ℝ)) with h9 | h9
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((309 / 100) : ℝ)) (b := ((31 / 10) : ℝ)) (L := ((4765509 / 50000000) : ℝ)) (Pk := ((1739450483 / 1000000000) : ℝ)) (C := ((54765509 / 104500000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_9) (by simpa using n9) (by norm_num) (mid_chain_9 (by linarith) h9) ⟨by linarith, h9⟩
  rcases le_total u (((311 / 100) : ℝ)) with h10 | h10
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((31 / 10) : ℝ)) (b := ((311 / 100) : ℝ)) (L := ((6522501 / 62500000) : ℝ)) (Pk := ((872345601 / 500000000) : ℝ)) (C := ((69022501 / 131250000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_10) (by simpa using n10) (by norm_num) (mid_chain_10 (by linarith) h10) ⟨by linarith, h10⟩
  rcases le_total u (((78 / 25) : ℝ)) with h11 | h11
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((311 / 100) : ℝ)) (b := ((78 / 25) : ℝ)) (L := ((56664343 / 500000000) : ℝ)) (Pk := ((87497503 / 50000000) : ℝ)) (C := ((556664343 / 1055000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_11) (by simpa using n11) (by norm_num) (mid_chain_11 (by linarith) h11) ⟨by linarith, h11⟩
  rcases le_total u (((313 / 100) : ℝ)) with h12 | h12
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((78 / 25) : ℝ)) (b := ((313 / 100) : ℝ)) (L := ((122217633 / 1000000000) : ℝ)) (Pk := ((3510453 / 2000000) : ℝ)) (C := ((1122217633 / 2120000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_12) (by simpa using n12) (by norm_num) (mid_chain_12 (by linarith) h12) ⟨by linarith, h12⟩
  rcases le_total u (((157 / 50) : ℝ)) with h13 | h13
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((313 / 100) : ℝ)) (b := ((157 / 50) : ℝ)) (L := ((131028263 / 1000000000) : ℝ)) (Pk := ((88025999 / 50000000) : ℝ)) (C := ((377009421 / 710000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_13) (by simpa using n13) (by norm_num) (mid_chain_13 (by linarith) h13) ⟨by linarith, h13⟩
  rcases le_total u (((63 / 20) : ℝ)) with h14 | h14
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((157 / 50) : ℝ)) (b := ((63 / 20) : ℝ)) (L := ((139761943 / 1000000000) : ℝ)) (Pk := ((441457493 / 250000000) : ℝ)) (C := ((1139761943 / 2140000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_14) (by simpa using n14) (by norm_num) (mid_chain_14 (by linarith) h14) ⟨by linarith, h14⟩
  rcases le_total u (((79 / 25) : ℝ)) with h15 | h15
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((63 / 20) : ℝ)) (b := ((79 / 25) : ℝ)) (L := ((74210003 / 500000000) : ℝ)) (Pk := ((1771155963 / 1000000000) : ℝ)) (C := ((13353721 / 25000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_15) (by simpa using n15) (by norm_num) (mid_chain_15 (by linarith) h15) ⟨by linarith, h15⟩
  rcases le_total u (((317 / 100) : ℝ)) with h16 | h16
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((79 / 25) : ℝ)) (b := ((317 / 100) : ℝ)) (L := ((125603 / 800000) : ℝ)) (Pk := ((444124363 / 250000000) : ℝ)) (C := ((925603 / 1728000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_16) (by simpa using n16) (by norm_num) (mid_chain_16 (by linarith) h16) ⟨by linarith, h16⟩
  rcases le_total u (((159 / 50) : ℝ)) with h17 | h17
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((317 / 100) : ℝ)) (b := ((159 / 50) : ℝ)) (L := ((165514439 / 1000000000) : ℝ)) (Pk := ((1781853951 / 1000000000) : ℝ)) (C := ((1165514439 / 2170000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_17) (by simpa using n17) (by norm_num) (mid_chain_17 (by linarith) h17) ⟨by linarith, h17⟩
  rcases le_total u (((319 / 100) : ℝ)) with h18 | h18
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((159 / 50) : ℝ)) (b := ((319 / 100) : ℝ)) (L := ((43488327 / 250000000) : ℝ)) (Pk := ((893612493 / 500000000) : ℝ)) (C := ((293488327 / 545000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_18) (by simpa using n18) (by norm_num) (mid_chain_18 (by linarith) h18) ⟨by linarith, h18⟩
  rcases le_total u (((16 / 5) : ℝ)) with h19 | h19
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((319 / 100) : ℝ)) (b := ((16 / 5) : ℝ)) (L := ((91160779 / 500000000) : ℝ)) (Pk := ((1792610093 / 1000000000) : ℝ)) (C := ((197053593 / 365000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_19) (by simpa using n19) (by norm_num) (mid_chain_19 (by linarith) h19) ⟨by linarith, h19⟩
  rcases le_total u (((321 / 100) : ℝ)) with h20 | h20
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((16 / 5) : ℝ)) (b := ((321 / 100) : ℝ)) (L := ((190620361 / 1000000000) : ℝ)) (Pk := ((899004411 / 500000000) : ℝ)) (C := ((1190620361 / 2200000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_20) (by simpa using n20) (by norm_num) (mid_chain_20 (by linarith) h20) ⟨by linarith, h20⟩
  rcases le_total u (((161 / 50) : ℝ)) with h21 | h21
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((321 / 100) : ℝ)) (b := ((161 / 50) : ℝ)) (L := ((198850861 / 1000000000) : ℝ)) (Pk := ((1803420733 / 1000000000) : ℝ)) (C := ((92219297 / 170000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_21) (by simpa using n21) (by norm_num) (mid_chain_21 (by linarith) h21) ⟨by linarith, h21⟩
  rcases le_total u (((323 / 100) : ℝ)) with h22 | h22
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((161 / 50) : ℝ)) (b := ((323 / 100) : ℝ)) (L := ((51753543 / 250000000) : ℝ)) (Pk := ((904422699 / 500000000) : ℝ)) (C := ((301753543 / 555000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_22) (by simpa using n22) (by norm_num) (mid_chain_22 (by linarith) h22) ⟨by linarith, h22⟩
  rcases le_total u (((81 / 25) : ℝ)) with h23 | h23
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((323 / 100) : ℝ)) (b := ((81 / 25) : ℝ)) (L := ((215111383 / 1000000000) : ℝ)) (Pk := ((1814282399 / 1000000000) : ℝ)) (C := ((1215111383 / 2230000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_23) (by simpa using n23) (by norm_num) (mid_chain_23 (by linarith) h23) ⟨by linarith, h23⟩
  rcases le_total u (((13 / 4) : ℝ)) with h24 | h24
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((81 / 25) : ℝ)) (b := ((13 / 4) : ℝ)) (L := ((55785889 / 250000000) : ℝ)) (Pk := ((1819731329 / 1000000000) : ℝ)) (C := ((305785889 / 560000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_24) (by simpa using n24) (by norm_num) (mid_chain_24 (by linarith) h24) ⟨by linarith, h24⟩
  rcases le_total u (((163 / 50) : ℝ)) with h25 | h25
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((13 / 4) : ℝ)) (b := ((163 / 50) : ℝ)) (L := ((14444483 / 62500000) : ℝ)) (Pk := ((114074487 / 62500000) : ℝ)) (C := ((8549387 / 15625000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_25) (by simpa using n25) (by norm_num) (mid_chain_25 (by linarith) h25) ⟨by linarith, h25⟩
  rcases le_total u (((327 / 100) : ℝ)) with h26 | h26
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((163 / 50) : ℝ)) (b := ((327 / 100) : ℝ)) (L := ((23901691 / 100000000) : ℝ)) (Pk := ((9153317 / 5000000) : ℝ)) (C := ((123901691 / 226000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_26) (by simpa using n26) (by norm_num) (mid_chain_26 (by linarith) h26) ⟨by linarith, h26⟩
  rcases le_total u (((82 / 25) : ℝ)) with h27 | h27
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((327 / 100) : ℝ)) (b := ((82 / 25) : ℝ)) (L := ((24686009 / 100000000) : ℝ)) (Pk := ((114759111 / 62500000) : ℝ)) (C := ((124686009 / 227000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_27) (by simpa using n27) (by norm_num) (mid_chain_27 (by linarith) h27) ⟨by linarith, h27⟩
  rcases le_total u (((329 / 100) : ℝ)) with h28 | h28
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((82 / 25) : ℝ)) (b := ((329 / 100) : ℝ)) (L := ((127321117 / 500000000) : ℝ)) (Pk := ((230204819 / 125000000) : ℝ)) (C := ((209107039 / 380000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_28) (by simpa using n28) (by norm_num) (mid_chain_28 (by linarith) h28) ⟨by linarith, h28⟩
  rcases le_total u (((33 / 10) : ℝ)) with h29 | h29
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((329 / 100) : ℝ)) (b := ((33 / 10) : ℝ)) (L := ((52472857 / 200000000) : ℝ)) (Pk := ((1847141369 / 1000000000) : ℝ)) (C := ((252472857 / 458000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_29) (by simpa using n29) (by norm_num) (mid_chain_29 (by linarith) h29) ⟨by linarith, h29⟩
  rcases le_total u (((331 / 100) : ℝ)) with h30 | h30
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((33 / 10) : ℝ)) (b := ((331 / 100) : ℝ)) (L := ((270027163 / 1000000000) : ℝ)) (Pk := ((1852653877 / 1000000000) : ℝ)) (C := ((1270027163 / 2300000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_30) (by simpa using n30) (by norm_num) (mid_chain_30 (by linarith) h30) ⟨by linarith, h30⟩
  rcases le_total u (((83 / 25) : ℝ)) with h31 | h31
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((331 / 100) : ℝ)) (b := ((83 / 25) : ℝ)) (L := ((27763177 / 100000000) : ℝ)) (Pk := ((371635147 / 200000000) : ℝ)) (C := ((127763177 / 231000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_31) (by simpa using n31) (by norm_num) (mid_chain_31 (by linarith) h31) ⟨by linarith, h31⟩
  rcases le_total u (((333 / 100) : ℝ)) with h32 | h32
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((83 / 25) : ℝ)) (b := ((333 / 100) : ℝ)) (L := ((35647373 / 125000000) : ℝ)) (Pk := ((1863706609 / 1000000000) : ℝ)) (C := ((160647373 / 290000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_32) (by simpa using n32) (by norm_num) (mid_chain_32 (by linarith) h32) ⟨by linarith, h32⟩
  rcases le_total u (((167 / 50) : ℝ)) with h33 | h33
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((333 / 100) : ℝ)) (b := ((167 / 50) : ℝ)) (L := ((292669667 / 1000000000) : ℝ)) (Pk := ((934623087 / 500000000) : ℝ)) (C := ((1292669667 / 2330000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_33) (by simpa using n33) (by norm_num) (mid_chain_33 (by linarith) h33) ⟨by linarith, h33⟩
  rcases le_total u (((67 / 20) : ℝ)) with h34 | h34
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((167 / 50) : ℝ)) (b := ((67 / 20) : ℝ)) (L := ((300104659 / 1000000000) : ℝ)) (Pk := ((1874794113 / 1000000000) : ℝ)) (C := ((1300104659 / 2340000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_34) (by simpa using n34) (by norm_num) (mid_chain_34 (by linarith) h34) ⟨by linarith, h34⟩
  rcases le_total u (((84 / 25) : ℝ)) with h35 | h35
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((67 / 20) : ℝ)) (b := ((84 / 25) : ℝ)) (L := ((153742391 / 500000000) : ℝ)) (Pk := ((470087529 / 250000000) : ℝ)) (C := ((653742391 / 1175000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_35) (by simpa using n35) (by norm_num) (mid_chain_35 (by linarith) h35) ⟨by linarith, h35⟩
  rcases le_total u (((337 / 100) : ℝ)) with h36 | h36
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((84 / 25) : ℝ)) (b := ((337 / 100) : ℝ)) (L := ((314810841 / 1000000000) : ℝ)) (Pk := ((942956941 / 500000000) : ℝ)) (C := ((1314810841 / 2360000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_36) (by simpa using n36) (by norm_num) (mid_chain_36 (by linarith) h36) ⟨by linarith, h36⟩
  rcases le_total u (((169 / 50) : ℝ)) with h37 | h37
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((337 / 100) : ℝ)) (b := ((169 / 50) : ℝ)) (L := ((322083623 / 1000000000) : ℝ)) (Pk := ((378297023 / 200000000) : ℝ)) (C := ((440694541 / 790000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_37) (by simpa using n37) (by norm_num) (mid_chain_37 (by linarith) h37) ⟨by linarith, h37⟩
  rcases le_total u (((339 / 100) : ℝ)) with h38 | h38
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((169 / 50) : ℝ)) (b := ((339 / 100) : ℝ)) (L := ((164651949 / 500000000) : ℝ)) (Pk := ((1897063527 / 1000000000) : ℝ)) (C := ((664651949 / 1190000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_38) (by simpa using n38) (by norm_num) (mid_chain_38 (by linarith) h38) ⟨by linarith, h38⟩
  rcases le_total u (((17 / 5) : ℝ)) with h39 | h39
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((339 / 100) : ℝ)) (b := ((17 / 5) : ℝ)) (L := ((336472419 / 1000000000) : ℝ)) (Pk := ((951324419 / 500000000) : ℝ)) (C := ((1336472419 / 2390000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_39) (by simpa using n39) (by norm_num) (mid_chain_39 (by linarith) h39) ⟨by linarith, h39⟩
  rcases le_total u (((341 / 100) : ℝ)) with h40 | h40
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((17 / 5) : ℝ)) (b := ((341 / 100) : ℝ)) (L := ((85897481 / 250000000) : ℝ)) (Pk := ((1908240773 / 1000000000) : ℝ)) (C := ((111965827 / 200000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_40) (by simpa using n40) (by norm_num) (mid_chain_40 (by linarith) h40) ⟨by linarith, h40⟩
  rcases le_total u (((171 / 50) : ℝ)) with h41 | h41
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((341 / 100) : ℝ)) (b := ((171 / 50) : ℝ)) (L := ((175328567 / 500000000) : ℝ)) (Pk := ((382767813 / 200000000) : ℝ)) (C := ((675328567 / 1205000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_41) (by simpa using n41) (by norm_num) (mid_chain_41 (by linarith) h41) ⟨by linarith, h41⟩
  rcases le_total u (((343 / 100) : ℝ)) with h42 | h42
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((171 / 50) : ℝ)) (b := ((343 / 100) : ℝ)) (L := ((357674757 / 1000000000) : ℝ)) (Pk := ((479860863 / 250000000) : ℝ)) (C := ((1357674757 / 2420000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_42) (by simpa using n42) (by norm_num) (mid_chain_42 (by linarith) h42) ⟨by linarith, h42⟩
  rcases le_total u (((86 / 25) : ℝ)) with h43 | h43
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((343 / 100) : ℝ)) (b := ((86 / 25) : ℝ)) (L := ((72928697 / 200000000) : ℝ)) (Pk := ((1925053679 / 1000000000) : ℝ)) (C := ((272928697 / 486000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_43) (by simpa using n43) (by norm_num) (mid_chain_43 (by linarith) h43) ⟨by linarith, h43⟩
  rcases le_total u (((69 / 20) : ℝ)) with h44 | h44
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((86 / 25) : ℝ)) (b := ((69 / 20) : ℝ)) (L := ((74312799 / 200000000) : ℝ)) (Pk := ((241333687 / 125000000) : ℝ)) (C := ((274312799 / 488000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_44) (by simpa using n44) (by norm_num) (mid_chain_44 (by linarith) h44) ⟨by linarith, h44⟩
  rcases le_total u (((173 / 50) : ℝ)) with h45 | h45
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((69 / 20) : ℝ)) (b := ((173 / 50) : ℝ)) (L := ((47304619 / 125000000) : ℝ)) (Pk := ((96814533 / 50000000) : ℝ)) (C := ((172304619 / 306250000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_45) (by simpa using n45) (by norm_num) (mid_chain_45 (by linarith) h45) ⟨by linarith, h45⟩
  rcases le_total u (((347 / 100) : ℝ)) with h46 | h46
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((173 / 50) : ℝ)) (b := ((347 / 100) : ℝ)) (L := ((77052601 / 200000000) : ℝ)) (Pk := ((970958467 / 500000000) : ℝ)) (C := ((92350867 / 164000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_46) (by simpa using n46) (by norm_num) (mid_chain_46 (by linarith) h46) ⟨by linarith, h46⟩
  rcases le_total u (((87 / 25) : ℝ)) with h47 | h47
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((347 / 100) : ℝ)) (b := ((87 / 25) : ℝ)) (L := ((392042793 / 1000000000) : ℝ)) (Pk := ((389509617 / 200000000) : ℝ)) (C := ((1392042793 / 2470000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_47) (by simpa using n47) (by norm_num) (mid_chain_47 (by linarith) h47) ⟨by linarith, h47⟩
  rcases le_total u (((349 / 100) : ℝ)) with h48 | h48
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((87 / 25) : ℝ)) (b := ((349 / 100) : ℝ)) (L := ((19938847 / 50000000) : ℝ)) (Pk := ((976591943 / 500000000) : ℝ)) (C := ((69938847 / 124000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_48) (by simpa using n48) (by norm_num) (mid_chain_48 (by linarith) h48) ⟨by linarith, h48⟩
  · exact omega_le_of_chain hω (fun v => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2))) (a := ((349 / 100) : ℝ)) (b := ((7 / 2) : ℝ)) (L := ((202733029 / 500000000) : ℝ)) (Pk := ((489706029 / 250000000) : ℝ)) (C := ((2822221 / 5000000) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (CapChain562.log_cert_49) (by simpa using n49) (by norm_num) (mid_chain_49 (by linarith) hu2) ⟨by linarith, hu2⟩

private lemma omega_le_low_ext {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((7 / 2) : ℝ) ≤ u) (hu2 : u ≤ (4:ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  have hP50 := node50 hω
  have hbase : ω (((7 / 2) : ℝ)) ≤ ((982234279 / 500000000) : ℝ) / (((7 / 2) : ℝ)) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < (((7 / 2) : ℝ)))]
    simpa [mul_comm] using hP50
  have hupper := Task587.delay_affine_upper hω (a := ((7 / 2) : ℝ)) (u := u)
    (B := ((982234279 / 500000000) : ℝ) / (((7 / 2) : ℝ))) (C := ((70893 / 125000) : ℝ))
    (by norm_num) hu1 hbase (fun t ht => by have h := Wu04Buchstab.buchstab_le_567144 hω (u := t - 1) (by linarith [ht.1]); linarith [h])
  have hpoly := low_ext_poly hu1 hu2
  have heq : (((7 / 2) : ℝ)) * (((982234279 / 500000000) : ℝ) / (((7 / 2) : ℝ))) = ((982234279 / 500000000) : ℝ) := by
    field_simp
  have hu0 : (0:ℝ) < u := by linarith
  have h2 : u * ω u ≤ u * ((((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7))) := by linarith [hupper, hpoly, heq]
  exact (mul_le_mul_iff_right₀ hu0).mp (by simpa [mul_comm] using h2)

private lemma omega_le_low_const {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : (4:ℝ) ≤ u) (hu2 : u ≤ ((12501 / 2500) : ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  have h1 := Task587.buchstab_le_5618 hω (by linarith : (((7 / 2) : ℝ)) ≤ u)
  have h2 := low_const_poly hu1 hu2
  linarith

private lemma omega_le_mid_const {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((7 / 2) : ℝ) ≤ u) (hu2 : u ≤ ((7401 / 1250) : ℝ)) :
    ω u ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) := by
  have h1 := Task587.buchstab_le_5618 hω hu1
  have h2 := mid_const_poly hu1 hu2
  linarith

private lemma omega_le_P_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((93 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((12501 / 2500) : ℝ)) :
    ω u ≤ (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * u) + (((49819849158347 / 500000000000) : ℝ) * u ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * u ^ 3) + (((3007537504979 / 200000000000) : ℝ) * u ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * u ^ 5) + (((127564890991 / 500000000000) : ℝ) * u ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * u ^ 7)) := by
  rcases le_total u (2:ℝ) with h | h
  · exact omega_le_low_inv hω (by linarith) h
  rcases le_total u (((5 / 2) : ℝ)) with h1 | h1
  · exact omega_le_low_half1 hω (by linarith) h1
  rcases le_total u (3:ℝ) with h2 | h2
  · exact omega_le_low_half2 hω (by linarith) h2
  rcases le_total u (((7 / 2) : ℝ)) with h3 | h3
  · exact omega_le_low_chain hω (by linarith) h3
  rcases le_total u (4:ℝ) with h4 | h4
  · exact omega_le_low_ext hω (by linarith) h4
  exact omega_le_low_const hω (by linarith) hu2

private lemma omega_le_P_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu1 : ((12459 / 5000) : ℝ) ≤ u) (hu2 : u ≤ ((7401 / 1250) : ℝ)) :
    ω u ≤ (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * u) + (((3132896773 / 1000000000000) : ℝ) * u ^ 2)) := by
  rcases le_total u (((5 / 2) : ℝ)) with h1 | h1
  · exact omega_le_mid_half1 hω hu1 h1
  rcases le_total u (3:ℝ) with h2 | h2
  · exact omega_le_mid_half2 hω (by linarith) h2
  rcases le_total u (((7 / 2) : ℝ)) with h3 | h3
  · exact omega_le_mid_chain hω (by linarith) h3
  exact omega_le_mid_const hω (by linarith) hu2


/-! ### Final polynomial bounds for the two windows -/

private lemma mid_bound_hi {u : ℝ} (hu1 : ((113 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((63 / 25) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-80287393142758903578707 / 54813218400000000000000) : ℝ) + (((5663820139828681231 / 95580000000000000000) : ℝ) * u) + (((-3482499856795843 / 500000000000000000) : ℝ) * u ^ 2)) + (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * u) + (((20437198334026887 / 1000000000000000000) : ℝ) * u ^ 2)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((125013650772246608791520036561807305896151702583110553542451167184241457277638215887 / 82798539706996445682742388720140723761136810767511270801881301373550000000000000000000000) : ℝ) * (((63 / 25) : ℝ) - u) ^ 2 + ((93026818549191075304500075303702842030477217286023335104043942984329090157965046761 / 1789818057576050987502889981732365269272694217718758673348937905631250000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 1 * (((63 / 25) : ℝ) - u) ^ 1 + ((2841219179031079382404413142315045687874186460103763119214474067198834839320426567 / 1881784993340828310971417925457743721844018426534347063679120485762500000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 2 := by positivity
  have hid : ((125013650772246608791520036561807305896151702583110553542451167184241457277638215887 / 82798539706996445682742388720140723761136810767511270801881301373550000000000000000000000) : ℝ) * (((63 / 25) : ℝ) - u) ^ 2 + ((93026818549191075304500075303702842030477217286023335104043942984329090157965046761 / 1789818057576050987502889981732365269272694217718758673348937905631250000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 1 * (((63 / 25) : ℝ) - u) ^ 1 + ((2841219179031079382404413142315045687874186460103763119214474067198834839320426567 / 1881784993340828310971417925457743721844018426534347063679120485762500000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 2 = (((63 / 25) : ℝ) - ((113 / 50) : ℝ)) ^ 2 * (((14713151 / 1000000000) : ℝ) - ((((-80287393142758903578707 / 54813218400000000000000) : ℝ) + (((5663820139828681231 / 95580000000000000000) : ℝ) * u) + (((-3482499856795843 / 500000000000000000) : ℝ) * u ^ 2)) + (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * u) + (((20437198334026887 / 1000000000000000000) : ℝ) * u ^ 2)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((63 / 25) : ℝ) - ((113 / 50) : ℝ)) ^ 2 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma mid_bound_lo {u : ℝ} (hu1 : ((113 / 50) : ℝ) ≤ u) (hu2 : u ≤ ((63 / 25) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-80287393142758903578707 / 54813218400000000000000) : ℝ) + (((5663820139828681231 / 95580000000000000000) : ℝ) * u) + (((-3482499856795843 / 500000000000000000) : ℝ) * u ^ 2)) + (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * u) + (((20437198334026887 / 1000000000000000000) : ℝ) * u ^ 2)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((15626706346573457184281836669638842943720122842057170038579630926829279209719313999 / 10349817463374555710342798590017590470142101345938908850235162671693750000000000000000000) : ℝ) * (((63 / 25) : ℝ) - u) ^ 2 + ((46513409274602890540138658150063376708364293236514192198457754212439906699743090163 / 894909028788025493751444990866182634636347108859379336674468952815625000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 1 * (((63 / 25) : ℝ) - u) ^ 1 + ((355152397379849075210541304559675230183463849046245957287755597993312104096915609 / 235223124167603538871427240682217965230502303316793382959890060720312500000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 2 := by positivity
  have hid : ((15626706346573457184281836669638842943720122842057170038579630926829279209719313999 / 10349817463374555710342798590017590470142101345938908850235162671693750000000000000000000) : ℝ) * (((63 / 25) : ℝ) - u) ^ 2 + ((46513409274602890540138658150063376708364293236514192198457754212439906699743090163 / 894909028788025493751444990866182634636347108859379336674468952815625000000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 1 * (((63 / 25) : ℝ) - u) ^ 1 + ((355152397379849075210541304559675230183463849046245957287755597993312104096915609 / 235223124167603538871427240682217965230502303316793382959890060720312500000000000000000) : ℝ) * (u - ((113 / 50) : ℝ)) ^ 2 = (((63 / 25) : ℝ) - ((113 / 50) : ℝ)) ^ 2 * (((14713151 / 1000000000) : ℝ) - ((((-80287393142758903578707 / 54813218400000000000000) : ℝ) + (((5663820139828681231 / 95580000000000000000) : ℝ) * u) + (((-3482499856795843 / 500000000000000000) : ℝ) * u ^ 2)) + (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * u) + (((20437198334026887 / 1000000000000000000) : ℝ) * u ^ 2)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((63 / 25) : ℝ) - ((113 / 50) : ℝ)) ^ 2 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_bound_hi_sub0 {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((213 / 100) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((2110347108608901093278892158215984894940200131573382825585267029448042514691881353483373842724579511667959977821 / 51691511588540450564669915165997301699773532759300937251486747555433676534740244367538700000000000000000000000000000) : ℝ) * (((213 / 100) : ℝ) - u) ^ 7 + ((175545336912344981395671837395827538115831937756961486170806407537828907122449914447551926655422799263331008282201 / 939845665246190010266725730290860030904973322896380677299759046462430482449822624864340000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((213 / 100) : ℝ) - u) ^ 6 + ((229942789342332197592367323153298979067080109058281526832499007037495424295847361859544268623214309108883917213385993 / 689220154513872674195598868879964022663647103457345830019823300739115687129869924900516000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((213 / 100) : ℝ) - u) ^ 5 + ((24756281218527912879393584427821574697618890915077270417854322838431190291126749466147942391720502487204394449981565409 / 82706418541664720903471864265595682719637652414881499602378796088693882455584390988061920000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((213 / 100) : ℝ) - u) ^ 4 + ((609457408833088709241032557168978436182014010282217603662794795383777193986649810579316379884774056770185343466541829923 / 4135320927083236045173593213279784135981882620744074980118939804434694122779219549403096000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((213 / 100) : ℝ) - u) ^ 3 + ((32883474387994158388969854118887165999894592298045780723117417968736673861140280665236582670133598162669830322510768857937 / 689220154513872674195598868879964022663647103457345830019823300739115687129869924900516000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((213 / 100) : ℝ) - u) ^ 2 + ((24146706239997386344693444718936691901341639049331241980374782691639043249037551482328815466151711451084960144760180775437099 / 1654128370833294418069437285311913654392753048297629992047575921773877649111687819761238400000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((213 / 100) : ℝ) - u) ^ 1 + ((994135867220486150165519439693327533060031122788593100605109224711276267980648180183753162933287366083220443948191182151069791 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 := by positivity
  have hid : ((2110347108608901093278892158215984894940200131573382825585267029448042514691881353483373842724579511667959977821 / 51691511588540450564669915165997301699773532759300937251486747555433676534740244367538700000000000000000000000000000) : ℝ) * (((213 / 100) : ℝ) - u) ^ 7 + ((175545336912344981395671837395827538115831937756961486170806407537828907122449914447551926655422799263331008282201 / 939845665246190010266725730290860030904973322896380677299759046462430482449822624864340000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((213 / 100) : ℝ) - u) ^ 6 + ((229942789342332197592367323153298979067080109058281526832499007037495424295847361859544268623214309108883917213385993 / 689220154513872674195598868879964022663647103457345830019823300739115687129869924900516000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((213 / 100) : ℝ) - u) ^ 5 + ((24756281218527912879393584427821574697618890915077270417854322838431190291126749466147942391720502487204394449981565409 / 82706418541664720903471864265595682719637652414881499602378796088693882455584390988061920000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((213 / 100) : ℝ) - u) ^ 4 + ((609457408833088709241032557168978436182014010282217603662794795383777193986649810579316379884774056770185343466541829923 / 4135320927083236045173593213279784135981882620744074980118939804434694122779219549403096000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((213 / 100) : ℝ) - u) ^ 3 + ((32883474387994158388969854118887165999894592298045780723117417968736673861140280665236582670133598162669830322510768857937 / 689220154513872674195598868879964022663647103457345830019823300739115687129869924900516000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((213 / 100) : ℝ) - u) ^ 2 + ((24146706239997386344693444718936691901341639049331241980374782691639043249037551482328815466151711451084960144760180775437099 / 1654128370833294418069437285311913654392753048297629992047575921773877649111687819761238400000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((213 / 100) : ℝ) - u) ^ 1 + ((994135867220486150165519439693327533060031122788593100605109224711276267980648180183753162933287366083220443948191182151069791 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 = (((213 / 100) : ℝ) - (2 : ℝ)) ^ 7 * (((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((213 / 100) : ℝ) - (2 : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_bound_hi_sub1 {u : ℝ} (hu1 : ((213 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((113 / 50) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((994135867220486150165519439693327533060031122788593100605109224711276267980648180183753162933287366083220443948191182151069791 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (((113 / 50) : ℝ) - u) ^ 7 + ((4544280446543664416689291605959623541286053954587027506198286303815029550960782113053390593917840417474047093161320197513778637 / 165412837083329441806943728531191365439275304829762999204757592177387764911168781976123840000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 1 * (((113 / 50) : ℝ) - u) ^ 6 + ((3444948798063692117778741298821440991147673741575734537085504753400592180502638191429972354108013198872344291585732874287548737 / 27568806180554906967823954755198560906545884138293833200792932029564627485194796996020640000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 2 * (((113 / 50) : ℝ) - u) ^ 5 + ((222003755221573521449538185645526200785549927265621599051984575542551579683345988659762241939452890294278546907044785957527167 / 751876532196952008213380584232688024723978658317104541839807237169944385959858099891472000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 3 * (((113 / 50) : ℝ) - u) ^ 4 + ((1554457217924732496675441942850787056283096854814764977224389587671460265586323016684391875412223211388055301902594121853528937 / 4135320927083236045173593213279784135981882620744074980118939804434694122779219549403096000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 4 * (((113 / 50) : ℝ) - u) ^ 3 + ((889195887000916281465763713749143236136277231906400900340530181398858367371328131869434132629168042960967321359180219303739037 / 3446100772569363370977994344399820113318235517286729150099116503695578435649349624502580000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 5 * (((113 / 50) : ℝ) - u) ^ 2 + ((457142192661784037533543163008702854110269969682965985724761083043013462303298121144441599229954306811150342262717694387429137 / 5169151158854045056466991516599730169977353275930093725148674755543367653474024436753870000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 6 * (((113 / 50) : ℝ) - u) ^ 1 + ((30818543533607028937368647798495104381664934778500287350040651989023938330086006417286210936914838326013034463704025579799891 / 2584575579427022528233495758299865084988676637965046862574337377771683826737012218376935000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 7 := by positivity
  have hid : ((994135867220486150165519439693327533060031122788593100605109224711276267980648180183753162933287366083220443948191182151069791 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (((113 / 50) : ℝ) - u) ^ 7 + ((4544280446543664416689291605959623541286053954587027506198286303815029550960782113053390593917840417474047093161320197513778637 / 165412837083329441806943728531191365439275304829762999204757592177387764911168781976123840000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 1 * (((113 / 50) : ℝ) - u) ^ 6 + ((3444948798063692117778741298821440991147673741575734537085504753400592180502638191429972354108013198872344291585732874287548737 / 27568806180554906967823954755198560906545884138293833200792932029564627485194796996020640000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 2 * (((113 / 50) : ℝ) - u) ^ 5 + ((222003755221573521449538185645526200785549927265621599051984575542551579683345988659762241939452890294278546907044785957527167 / 751876532196952008213380584232688024723978658317104541839807237169944385959858099891472000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 3 * (((113 / 50) : ℝ) - u) ^ 4 + ((1554457217924732496675441942850787056283096854814764977224389587671460265586323016684391875412223211388055301902594121853528937 / 4135320927083236045173593213279784135981882620744074980118939804434694122779219549403096000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 4 * (((113 / 50) : ℝ) - u) ^ 3 + ((889195887000916281465763713749143236136277231906400900340530181398858367371328131869434132629168042960967321359180219303739037 / 3446100772569363370977994344399820113318235517286729150099116503695578435649349624502580000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 5 * (((113 / 50) : ℝ) - u) ^ 2 + ((457142192661784037533543163008702854110269969682965985724761083043013462303298121144441599229954306811150342262717694387429137 / 5169151158854045056466991516599730169977353275930093725148674755543367653474024436753870000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 6 * (((113 / 50) : ℝ) - u) ^ 1 + ((30818543533607028937368647798495104381664934778500287350040651989023938330086006417286210936914838326013034463704025579799891 / 2584575579427022528233495758299865084988676637965046862574337377771683826737012218376935000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 7 = (((113 / 50) : ℝ) - ((213 / 100) : ℝ)) ^ 7 * (((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((113 / 50) : ℝ) - ((213 / 100) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_bound_hi {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((113 / 50) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((19989961418753221495040681150117666809408932100216122944047967749 / 53131517423754432606628302728973610839259165729309038946593288180) : ℝ)) := by
  rcases le_total u ((213 / 100) : ℝ) with h | h
  · exact low_bound_hi_sub0 hu1 h
  exact low_bound_hi_sub1 (by linarith) hu2

private lemma low_bound_lo_sub0 {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((213 / 100) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1055173554333427344924980742702931579706259321331324539359021819186122859870827715251618903280162510328317370443 / 25845755794270225282334957582998650849886766379650468625743373777716838267370122183769350000000000000000000000000000) : ℝ) * (((213 / 100) : ℝ) - u) ^ 7 + ((87772668459833376994749137683781046097557227865508776479401948623834240239265308478935443184432278474946164006733 / 469922832623095005133362865145430015452486661448190338649879523231215241224911312432170000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((213 / 100) : ℝ) - u) ^ 6 + ((14371424334895197631433528022185369763479473516222081066473519462898444311689723930039284942455875134078777074991993 / 43076259657117042137224929304997751416477943966084114376238956296194730445616870306282250000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((213 / 100) : ℝ) - u) ^ 5 + ((6189070305425784694292159047982626870789172165139182777353273836749239352957867656940845833051979067895655768064856761 / 20676604635416180225867966066398920679909413103720374900594699022173470613896097747015480000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((213 / 100) : ℝ) - u) ^ 4 + ((2437829635962887895767650163021031214741761075178855125021807423940902661402060083975179921955635364497744591032808555947 / 16541283708332944180694372853119136543927530482976299920475759217738776491116878197612384000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((213 / 100) : ℝ) - u) ^ 3 + ((263067795229173192454301801226524663998814352160296445348413119351234396184295452197933592063550235600570806823366502739811 / 5513761236110981393564790951039712181309176827658766640158586405912925497038959399204128000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((213 / 100) : ℝ) - u) ^ 2 + ((48293412504864469141484484991376999264419990699585182987310745877953188027853371154184491420736783263867328548240924521781293 / 3308256741666588836138874570623827308785506096595259984095151843547755298223375639522476800000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((213 / 100) : ℝ) - u) ^ 1 + ((1988271735146639777830633761882287090573909630096964572133914306390179926465529007266476720523414109716749316860817208827159187 / 661651348333317767227774914124765461757101219319051996819030368709551059644675127904495360000000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 := by positivity
  have hid : ((1055173554333427344924980742702931579706259321331324539359021819186122859870827715251618903280162510328317370443 / 25845755794270225282334957582998650849886766379650468625743373777716838267370122183769350000000000000000000000000000) : ℝ) * (((213 / 100) : ℝ) - u) ^ 7 + ((87772668459833376994749137683781046097557227865508776479401948623834240239265308478935443184432278474946164006733 / 469922832623095005133362865145430015452486661448190338649879523231215241224911312432170000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 1 * (((213 / 100) : ℝ) - u) ^ 6 + ((14371424334895197631433528022185369763479473516222081066473519462898444311689723930039284942455875134078777074991993 / 43076259657117042137224929304997751416477943966084114376238956296194730445616870306282250000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 2 * (((213 / 100) : ℝ) - u) ^ 5 + ((6189070305425784694292159047982626870789172165139182777353273836749239352957867656940845833051979067895655768064856761 / 20676604635416180225867966066398920679909413103720374900594699022173470613896097747015480000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 3 * (((213 / 100) : ℝ) - u) ^ 4 + ((2437829635962887895767650163021031214741761075178855125021807423940902661402060083975179921955635364497744591032808555947 / 16541283708332944180694372853119136543927530482976299920475759217738776491116878197612384000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 4 * (((213 / 100) : ℝ) - u) ^ 3 + ((263067795229173192454301801226524663998814352160296445348413119351234396184295452197933592063550235600570806823366502739811 / 5513761236110981393564790951039712181309176827658766640158586405912925497038959399204128000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 5 * (((213 / 100) : ℝ) - u) ^ 2 + ((48293412504864469141484484991376999264419990699585182987310745877953188027853371154184491420736783263867328548240924521781293 / 3308256741666588836138874570623827308785506096595259984095151843547755298223375639522476800000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 6 * (((213 / 100) : ℝ) - u) ^ 1 + ((1988271735146639777830633761882287090573909630096964572133914306390179926465529007266476720523414109716749316860817208827159187 / 661651348333317767227774914124765461757101219319051996819030368709551059644675127904495360000000000000000000000000000000000000000000) : ℝ) * (u - (2 : ℝ)) ^ 7 = (((213 / 100) : ℝ) - (2 : ℝ)) ^ 7 * (((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((213 / 100) : ℝ) - (2 : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_bound_lo_sub1 {u : ℝ} (hu1 : ((213 / 100) : ℝ) ≤ u) (hu2 : u ≤ ((113 / 50) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ)) := by
  have hnn : (0:ℝ) ≤ ((1988271735146639777830633761882287090573909630096964572133914306390179926465529007266476720523414109716749316860817208827159187 / 661651348333317767227774914124765461757101219319051996819030368709551059644675127904495360000000000000000000000000000000000000000000) : ℝ) * (((113 / 50) : ℝ) - u) ^ 7 + ((9088560895540031530665987834038309707575368340720233706206325556935940682473365935446887901590220441630512363201628009611985009 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 1 * (((113 / 50) : ℝ) - u) ^ 6 + ((6889897597345316541060557347165856421121512792364679860959382162652965841530983342007774680152044471249487576611200584831965709 / 55137612361109813935647909510397121813091768276587666401585864059129254970389593992041280000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 2 * (((113 / 50) : ℝ) - u) ^ 5 + ((444007510498131416384590428139783505446730880948475940379523867085584754639045016961165223399430499306947842474693602863914219 / 1503753064393904016426761168465376049447957316634209083679614474339888771919716199782944000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 3 * (((113 / 50) : ℝ) - u) ^ 4 + ((3108914436149844630125013377325615657526856825802718141771968793560133140749988447943174644580449767671846151226049298078257109 / 8270641854166472090347186426559568271963765241488149960237879608869388245558439098806192000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 4 * (((113 / 50) : ℝ) - u) ^ 3 + ((1778391774151021929380825942345258833692825092810086379976049460903806091786341338890057395405195165501922920044817557410567809 / 6892201545138726741955988688799640226636471034573458300198233007391156871298699249005160000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 5 * (((113 / 50) : ℝ) - u) ^ 2 + ((914284385397670646177260677548874646293301739698098437228679247663735731938704263885023765253401264934701516474923326752988509 / 10338302317708090112933983033199460339954706551860187450297349511086735306948048873507740000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 6 * (((113 / 50) : ℝ) - u) ^ 1 + ((61637087072472508868698010254043963700739940319758826220493016621733851793094108859226593704681724675068385766759941108359887 / 5169151158854045056466991516599730169977353275930093725148674755543367653474024436753870000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 7 := by positivity
  have hid : ((1988271735146639777830633761882287090573909630096964572133914306390179926465529007266476720523414109716749316860817208827159187 / 661651348333317767227774914124765461757101219319051996819030368709551059644675127904495360000000000000000000000000000000000000000000) : ℝ) * (((113 / 50) : ℝ) - u) ^ 7 + ((9088560895540031530665987834038309707575368340720233706206325556935940682473365935446887901590220441630512363201628009611985009 / 330825674166658883613887457062382730878550609659525998409515184354775529822337563952247680000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 1 * (((113 / 50) : ℝ) - u) ^ 6 + ((6889897597345316541060557347165856421121512792364679860959382162652965841530983342007774680152044471249487576611200584831965709 / 55137612361109813935647909510397121813091768276587666401585864059129254970389593992041280000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 2 * (((113 / 50) : ℝ) - u) ^ 5 + ((444007510498131416384590428139783505446730880948475940379523867085584754639045016961165223399430499306947842474693602863914219 / 1503753064393904016426761168465376049447957316634209083679614474339888771919716199782944000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 3 * (((113 / 50) : ℝ) - u) ^ 4 + ((3108914436149844630125013377325615657526856825802718141771968793560133140749988447943174644580449767671846151226049298078257109 / 8270641854166472090347186426559568271963765241488149960237879608869388245558439098806192000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 4 * (((113 / 50) : ℝ) - u) ^ 3 + ((1778391774151021929380825942345258833692825092810086379976049460903806091786341338890057395405195165501922920044817557410567809 / 6892201545138726741955988688799640226636471034573458300198233007391156871298699249005160000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 5 * (((113 / 50) : ℝ) - u) ^ 2 + ((914284385397670646177260677548874646293301739698098437228679247663735731938704263885023765253401264934701516474923326752988509 / 10338302317708090112933983033199460339954706551860187450297349511086735306948048873507740000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 6 * (((113 / 50) : ℝ) - u) ^ 1 + ((61637087072472508868698010254043963700739940319758826220493016621733851793094108859226593704681724675068385766759941108359887 / 5169151158854045056466991516599730169977353275930093725148674755543367653474024436753870000000000000000000000000000000000000000000) : ℝ) * (u - ((213 / 100) : ℝ)) ^ 7 = (((113 / 50) : ℝ) - ((213 / 100) : ℝ)) ^ 7 * (((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ))) := by ring
  have hpos : (0:ℝ) < (((113 / 50) : ℝ) - ((213 / 100) : ℝ)) ^ 7 := by norm_num
  rw [hid] at hnn
  exact nonneg_of_mul_nonneg_right hnn hpos

private lemma low_bound_lo {u : ℝ} (hu1 : (2 : ℝ) ≤ u) (hu2 : u ≤ ((113 / 50) : ℝ)) :
    0 ≤ ((14713151 / 1000000000) : ℝ) - ((((-1199485632586753495018878384424136984117535612679 / 761770205739910390525710579302400000000000000) : ℝ) + (((146871646434001668899129003514422793286557438371 / 79699749501978488232445132800000000000000000) : ℝ) * u) + (((-22584620499627502492555733792374565230035067 / 15441737676016694999040000000000000000000) : ℝ) * u ^ 2) + (((2980116093828086045001486699360399524857 / 3692760033722941440000000000000000000) : ℝ) * u ^ 3) + (((-105647610123203884790569563130463881211 / 338058697374720000000000000000000000) : ℝ) * u ^ 4) + (((21466073425681690332495156910702747 / 261993984000000000000000000000000) : ℝ) * u ^ 5) + (((-3384685310821444727175218362693173 / 259033600000000000000000000000000) : ℝ) * u ^ 6) + (((487275589132261454091740364603 / 512000000000000000000000000000) : ℝ) * u ^ 7)) + (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * u) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * u ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * u ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * u ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * u ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * u ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * u ^ 7)) * ((9411469594516582596715000965090772824714742980574786120366016 / 25014838711748791246058522942077971204924277650333822479563695) : ℝ)) := by
  rcases le_total u ((213 / 100) : ℝ) with h | h
  · exact low_bound_lo_sub0 hu1 h
  exact low_bound_lo_sub1 (by linarith) hu2


/-! ### Window bounds for the two leaves -/

private lemma integrable_P_low (φ : ℝ) :
    IntegrableOn (fun x : Fin 3 → ℝ => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume := by
  let c : ℕ → ℝ := fun k => match k with | 0 => (((48971264170497 / 1000000000000) : ℝ)) | 1 => (((-10725810167457 / 100000000000) : ℝ)) | 2 => (((49819849158347 / 500000000000) : ℝ)) | 3 => (((-1260499455483 / 25000000000) : ℝ)) | 4 => (((3007537504979 / 200000000000) : ℝ)) | 5 => (((-1323799013161 / 500000000000) : ℝ)) | 6 => (((127564890991 / 500000000000) : ℝ)) | 7 => (((-10391395769 / 1000000000000) : ℝ)) | _ => 0
  have hfun : (fun x : Fin 3 → ℝ => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1))
      = fun x => ∑ k ∈ Finset.range 8, c k * ((((φ - ∑ j, x j) / x 1))^k / ((∏ j, x j) * x 1)) := by
    funext x
    have hpoly : (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) = ∑ k ∈ Finset.range 8, c k * (((φ - ∑ j, x j) / x 1))^k := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      ring
    rw [hpoly, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hfun]
  exact integrable_finsetSum _ (fun k hk => (integrable_kernel_pow φ k).const_mul _)

private lemma integrable_P_mid (φ : ℝ) :
    IntegrableOn (fun x : Fin 3 → ℝ => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume := by
  let c : ℕ → ℝ := fun k => match k with | 0 => (((307304768989 / 500000000000) : ℝ)) | 1 => (((-6431185073 / 250000000000) : ℝ)) | 2 => (((3132896773 / 1000000000000) : ℝ)) | _ => 0
  have hfun : (fun x : Fin 3 → ℝ => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1))
      = fun x => ∑ k ∈ Finset.range 3, c k * ((((φ - ∑ j, x j) / x 1))^k / ((∏ j, x j) * x 1)) := by
    funext x
    have hpoly : (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) = ∑ k ∈ Finset.range 3, c k * (((φ - ∑ j, x j) / x 1))^k := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      ring
    rw [hpoly, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hfun]
  exact integrable_finsetSum _ (fun k hk => (integrable_kernel_pow φ k).const_mul _)

private lemma window_low_aux {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (2 : ℝ) ≤ φ) (hφtop : φ ≤ ((113 / 50) : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  have hdom_eq : domain (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) = domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)) := by
    congr 1 <;> funext j <;> fin_cases j <;> norm_num [r1j9_lo, r1j9_hi]
  rw [buchstabIntegral, hdom_eq]
  have hu_range : ∀ x ∈ domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
      ((93 / 50) : ℝ) ≤ (φ - ∑ j, x j) / x 1 ∧ (φ - ∑ j, x j) / x 1 ≤ ((12501 / 2500) : ℝ) := by
    intro x hx
    have hx1 : (0:ℝ) < x 1 := by
      have := (hx.2 1).1; linarith
    constructor
    · exact Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := ((93 / 50) : ℝ)) (P := (2 : ℝ))
        (lo := fun _ : Fin 3 => (50 / 177 : ℝ)) (hi := fun _ : Fin 3 => (100 / 243 : ℝ))
        (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ (by norm_num [Fin.sum_univ_three])
    · exact Task562.argument_le_of_box (k := (1 : Fin 3)) (b := ((12501 / 2500) : ℝ)) (P := ((113 / 50) : ℝ))
        (lo := fun _ : Fin 3 => (50 / 177 : ℝ)) (hi := fun _ : Fin 3 => (100 / 243 : ℝ))
        (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφtop (by norm_num [Fin.sum_univ_three])
  have hf : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume :=
    Task587.kernel_integrable_above_one hω (n := 1) (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)) φ
      (by intro j; norm_num) (fun x hx => by
        have h := (hu_range x hx).1
        have h1 : (1:ℝ) ≤ (φ - ∑ j, x j) / x 1 := by linarith
        simpa using h1)
  have hmajint : IntegrableOn (fun x : Fin 3 → ℝ => (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume :=
    integrable_P_low φ
  have hmono := setIntegral_mono_on hf hmajint (Wu04I1.domain_isCompact _ _).measurableSet
    (fun x hx => by
      have hd : (0:ℝ) < (∏ j, x j) * x 1 := by
        apply mul_pos
        · exact prod_pos (fun j _ => by have := (hx.2 j).1; linarith)
        · have := (hx.2 1).1; linarith
      exact div_le_div_of_nonneg_right (omega_le_P_low hω (hu_range x hx).1 (hu_range x hx).2) hd.le)
  have hbound : (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (((48971264170497 / 1000000000000) : ℝ) + (((-10725810167457 / 100000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((49819849158347 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2) + (((-1260499455483 / 25000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 3) + (((3007537504979 / 200000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 4) + (((-1323799013161 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 5) + (((127564890991 / 500000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 6) + (((-10391395769 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 7)) / ((∏ j, x j) * x 1)) ≤ ((14713151 / 1000000000) : ℝ) := by
    rw [integral_P_low φ]
    by_cases hs : (0:ℝ) ≤ (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * φ) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * φ ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * φ ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * φ ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * φ ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * φ ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * φ ^ 7))
    · have hL := log_bounds.2
      have hm := mul_le_mul_of_nonneg_left hL hs
      have hb := low_bound_hi hφ hφtop
      linarith
    · have hs' : (((5064409178252474689 / 1120000000000000) : ℝ) + (((-1344182646519704786271 / 224000000000000000) : ℝ) * φ) + (((43490458703772556883799 / 8000000000000000000) : ℝ) * φ ^ 2) + (((-15026567183028366886419507 / 4480000000000000000000) : ℝ) * φ ^ 3) + (((156495765056384562351986619 / 112000000000000000000000) : ℝ) * φ ^ 4) + (((-8449117578336080310043769793 / 22400000000000000000000000) : ℝ) * φ ^ 5) + (((2338748423270341652743359066891 / 39200000000000000000000000000) : ℝ) * φ ^ 6) + (((-2689048172485630495804393108953 / 640000000000000000000000000000) : ℝ) * φ ^ 7)) ≤ 0 := le_of_not_ge hs
      have hL := log_bounds.1
      have hm := mul_le_mul_of_nonpos_left hL hs'
      have hb := low_bound_lo hφ hφtop
      linarith
  exact hmono.trans hbound

private lemma window_mid_aux {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : ((113 / 50) : ℝ) ≤ φ) (hφtop : φ ≤ ((63 / 25) : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  have hdom_eq : domain (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) = domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)) := by
    congr 1 <;> funext j <;> fin_cases j <;> norm_num [r1j9_lo, r1j9_hi]
  rw [buchstabIntegral, hdom_eq]
  have hu_range : ∀ x ∈ domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)),
      ((12459 / 5000) : ℝ) ≤ (φ - ∑ j, x j) / x 1 ∧ (φ - ∑ j, x j) / x 1 ≤ ((7401 / 1250) : ℝ) := by
    intro x hx
    have hx1 : (0:ℝ) < x 1 := by
      have := (hx.2 1).1; linarith
    constructor
    · exact Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := ((12459 / 5000) : ℝ)) (P := ((113 / 50) : ℝ))
        (lo := fun _ : Fin 3 => (50 / 177 : ℝ)) (hi := fun _ : Fin 3 => (100 / 243 : ℝ))
        (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ (by norm_num [Fin.sum_univ_three])
    · exact Task562.argument_le_of_box (k := (1 : Fin 3)) (b := ((7401 / 1250) : ℝ)) (P := ((63 / 25) : ℝ))
        (lo := fun _ : Fin 3 => (50 / 177 : ℝ)) (hi := fun _ : Fin 3 => (100 / 243 : ℝ))
        (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφtop (by norm_num [Fin.sum_univ_three])
  have hf : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume :=
    Task587.kernel_integrable_above_one hω (n := 1) (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)) φ
      (by intro j; norm_num) (fun x hx => by
        have h := (hu_range x hx).1
        have h1 : (1:ℝ) ≤ (φ - ∑ j, x j) / x 1 := by linarith
        simpa using h1)
  have hmajint : IntegrableOn (fun x : Fin 3 → ℝ => (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1)) (domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ))) volume :=
    integrable_P_mid φ
  have hmono := setIntegral_mono_on hf hmajint (Wu04I1.domain_isCompact _ _).measurableSet
    (fun x hx => by
      have hd : (0:ℝ) < (∏ j, x j) * x 1 := by
        apply mul_pos
        · exact prod_pos (fun j _ => by have := (hx.2 j).1; linarith)
        · have := (hx.2 1).1; linarith
      exact div_le_div_of_nonneg_right (omega_le_P_mid hω (hu_range x hx).1 (hu_range x hx).2) hd.le)
  have hbound : (∫ x in domain (fun _ : Fin 3 => (50 / 177 : ℝ)) (fun _ : Fin 3 => (100 / 243 : ℝ)), (((307304768989 / 500000000000) : ℝ) + (((-6431185073 / 250000000000) : ℝ) * ((φ - ∑ j, x j) / x 1)) + (((3132896773 / 1000000000000) : ℝ) * ((φ - ∑ j, x j) / x 1) ^ 2)) / ((∏ j, x j) * x 1)) ≤ ((14713151 / 1000000000) : ℝ) := by
    rw [integral_P_mid φ]
    by_cases hs : (0:ℝ) ≤ (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * φ) + (((20437198334026887 / 1000000000000000000) : ℝ) * φ ^ 2))
    · have hL := log_bounds.2
      have hm := mul_le_mul_of_nonneg_left hL hs
      have hb := mid_bound_hi hφ hφtop
      linarith
    · have hs' : (((394322524309141 / 100000000000000) : ℝ) + (((-666806345578173 / 4000000000000000) : ℝ) * φ) + (((20437198334026887 / 1000000000000000000) : ℝ) * φ ^ 2)) ≤ 0 := le_of_not_ge hs
      have hL := log_bounds.1
      have hm := mul_le_mul_of_nonpos_left hL hs'
      have hb := mid_bound_lo hφ hφtop
      linarith
  exact hmono.trans hbound


/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 113 / 50. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (113 / 50 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  exact window_low_aux hω hz hφ hφtop

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 113 / 50 and 63 / 25. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (113 / 50 : ℝ) ≤ φ) (hφtop : φ ≤ (63 / 25 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  exact window_mid_aux hω hz hφ hφtop

/-- A corner bound puts the kernel argument above `A` on the whole box.
Wu 2004 page 26, derived corner arithmetic. -/
theorem argument_ge {d : ℕ} (k : Fin d) {lo hi : Fin d → ℚ} {φ P A : ℝ}
    (hA : 0 ≤ A) (hlo : ∀ j, 0 < lo j) (hφ : P ≤ φ)
    (hcorner : A * (hi k : ℝ) + ∑ j, (hi j : ℝ) ≤ P)
    {x : Fin d → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    A ≤ (φ - ∑ j, x j) / x k := by
  have hxk : (0 : ℝ) < x k := by
    have h : (0 : ℝ) < (lo k : ℝ) := by exact_mod_cast hlo k
    exact h.trans_le (hx.2 k).1
  exact Task562.argument_ge_of_box (k := k) (a := A) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hA ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hxk hφ hcorner

/-- The reciprocal certificate with an arbitrary cap `C` valid from `A ≥ 1` on.
Wu 2004 pages 9 and 26, derived uniform polynomial reduction. -/
theorem cell_integral_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {n : ℕ}
    (N : ℕ) (lo hi : Fin (n + 2) → ℚ) {φ A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hcap : ∀ u : ℝ, A ≤ u → ω u ≤ C)
    (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    (harg : ∀ x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
      A ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩) :
    buchstabIntegral ω n (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ ≤
      C * ∫ x in domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
        cellPoly N ⟨n, by omega⟩ lo hi x := by
  have hl (j : Fin (n + 2)) : (0 : ℝ) < lo j := by exact_mod_cast hlo j
  have hf := kernel_integrable_above_one hω (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ hl
    (fun x hx => hA.trans (harg x hx))
  have hm := setIntegral_mono_on hf
    ((cellPoly_integrable N ⟨n, by omega⟩ lo hi).const_mul C)
    (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => by
      have hp (j : Fin (n + 2)) : 0 < x j := (hl j).trans_le (hx.2 j).1
      have hd : 0 < (∏ j, x j) * x ⟨n, by omega⟩ := mul_pos (prod_pos fun j _ => hp j) (hp _)
      have hw := div_le_div_of_nonneg_right (hcap _ (harg x hx)) hd.le
      calc
        _ ≤ C / ((∏ j, x j) * x ⟨n, by omega⟩) := hw
        _ = C * (1 / ((∏ j, x j) * x ⟨n, by omega⟩)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_le_cellPoly N _ lo hi hlo hle hx) hC)
  simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm

/-- The window phi at least 63 / 25, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (63 / 25 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 6 r1j9_lo r1j9_hi (A := (31 / 10 : ℝ)) (C := (563 / 1000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r1j9_lo])
    (by intro j; fin_cases j <;> norm_num [r1j9_lo, r1j9_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r1j9_lo) (hi := r1j9_hi)
      (A := (31 / 10 : ℝ)) (P := (63 / 25 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r1j9_lo]) hφ
      (by norm_num [r1j9_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤
    (563 / 1000 : ℝ) * (∫ x in domain (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)),
      cellPoly 6 (1 : Fin 3) r1j9_lo r1j9_hi x) at h
  rw [r1j9_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r1j9_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,9, Table 1 row 2 page 30. -/
theorem r1j9_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j9_lo j : ℝ)) (fun j => (r1j9_hi j : ℝ)) φ ≤ ((14713151 / 1000000000) : ℝ) := by
  rcases le_total φ (113 / 50 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (63 / 25 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR1J9
