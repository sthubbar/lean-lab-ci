/-
P0068 Zhan 1991, Proposition 3 for (3.12), page 269 last paragraph with pages 267 and 268,
display (3.16), split into two cited LEAFs. Burst 20261124, session S9, unit S9-08.
Source: papers/P0068.pdf, journal pages 268 and 269, pdf pages 10 and 11. AI-written Lean code,
Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.

Page 269: "The proof of (3.12) is essentially the same as that of (3.11) ... we only need the
usual power moments of L-functions". For Proposition 3 the proof of page 268 runs over
`t ∈ [T₂, 2T₂]` in place of `(T₁, T₁ + H]`: Cauchy with `F = F₁ F₂`, then the mean value theorem
for Dirichlet polynomials over an interval of length `|T₂|`, Lemma 6, and (3.13) give
`Σ_χ ∫ |F_i|² ≪ (q|T₂| + M_i) L^{c₀}`. The chain
`(q|T₂| + M₁)(q|T₂| + M₂) ≪ qN (|T₂| A / N)² L^{-E}` uses `q ≤ A² N⁻¹ L^{-c₁}`,
`M_i ≤ A L^{-c₆}`, `M₁ M₂ ≤ N`, `q ≥ L^{c₂}` and `|T₂| ≥ T₀ ≥ N A⁻¹`. The two analytic steps
are LEAFs; the chain and the assembly are PROVED below. The products `Π_{j ∈ J} f_j` are
written out, so no new definition is needed.
-/
import LeanLab.Zhan1991.SPLIT_eq312_1122d

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

/-- Private helper: `Π_{j ∈ J} f_j(1/2 + it, χ)` of page 268 is continuous in `t`. -/
private theorem prodFJ_continuous_312_S9 {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)) := by
  unfold fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

open MeasureTheory in
/-- Private helper: Cauchy's inequality for integrals over `(a, b]` of continuous nonnegative
functions. -/
private theorem integral_cauchy_Ioc_312_S9 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (a b : ℝ) :
    ∫ t in Set.Ioc a b, f t * g t ≤
      Real.sqrt (∫ t in Set.Ioc a b, f t ^ 2) * Real.sqrt (∫ t in Set.Ioc a b, g t ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfm : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrableOn_Ioc)
  have hgm : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrableOn_Ioc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc a b)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h


/-- LEAF: page 268, first inequality of the proof of Proposition 3, run over `[T₂, 2T₂]` as
page 269 says: Cauchy's inequality over `χ ≠ χ₀` and `t` with `F = F₁ F₂`,
`F₁ = Π_{J₁} f_j`, `F₂ = Π_{J \ J₁} f_j`. Class EASY. -/
theorem cauchy_312_leaf_S9 (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (J1 : Finset (Fin 20))
    (T2 : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
  have hsplit : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ =
        ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ *
          ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ := by
    intro χ t
    rw [← norm_mul]
    unfold Fprod
    rw [Finset.prod_mul_prod_compl]
  calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ *
              ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ := by
        simp only [hsplit]
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J1ᶜ, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro χ _
        rcases le_total T2 (2 * T2) with hle | hge
        · rw [Set.uIoc_of_le hle]
          exact integral_cauchy_Ioc_312_S9 _ _ (prodFJ_continuous_312_S9 Nv J1 χ).norm
            (prodFJ_continuous_312_S9 Nv J1ᶜ χ).norm (fun _ => norm_nonneg _)
            (fun _ => norm_nonneg _) _ _
        · rw [Set.uIoc_of_ge hge]
          exact integral_cauchy_Ioc_312_S9 _ _ (prodFJ_continuous_312_S9 Nv J1 χ).norm
            (prodFJ_continuous_312_S9 Nv J1ᶜ χ).norm (fun _ => norm_nonneg _)
            (fun _ => norm_nonneg _) _ _
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun χ => MeasureTheory.integral_nonneg (fun _ => by positivity))
          (fun χ => MeasureTheory.integral_nonneg (fun _ => by positivity))

/-! ### Ports of the reciprocal divisor-moment chain -/

private theorem card_divisors_mul_le_S9 (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

private theorem divisors_eq_filter_S9 (N n : ℕ) (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (· ∣ n) := by
  have h1 := (mem_Icc.mp hn).1
  have h2 := (mem_Icc.mp hn).2
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩

private theorem divisor_expand_S9 (N : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), w n := by
  have he : ∀ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Icc 1 N, if a ∣ n then w n else 0 := by
    intro n hn
    rw [← sum_filter, ← divisors_eq_filter_S9 N n hn, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun a _ => (sum_filter _ _).symm

private theorem sum_multiples_le_S9 (N a : ℕ) (ha : 1 ≤ a) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 N).filter (a ∣ ·), f n ≤
      ∑ b ∈ Icc 1 (N / a), f (a * b) := by
  have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 (N / a)).image (a * ·) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hk, b, rfl⟩
    rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine mem_image.mpr ⟨b, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)).trans_eq ?_
  rw [sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

private theorem harmonic_mono_S9 {M N : ℕ} (h : M ≤ N) :
    (harmonic M : ℝ) ≤ (harmonic N : ℝ) := by
  have h1 : ((harmonic M : ℚ) : ℝ) = ∑ i ∈ Icc 1 M, ((i : ℚ) : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, ((i : ℚ) : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [h1, h2]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro k hk
  simp only [mem_Icc] at hk ⊢
  exact ⟨hk.1, hk.2.trans h⟩

private theorem harmonic_nonneg_S9 (N : ℕ) : (0 : ℝ) ≤ (harmonic N : ℝ) := by
  have h := harmonic_mono_S9 (M := 0) (N := N) (Nat.zero_le N)
  simpa using h

private theorem reciprocal_step_S9 (N r e : ℕ)
    (h : ∀ M ≤ N, ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) ^ r / n ≤ (harmonic M : ℝ) ^ e) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n ≤ (harmonic N : ℝ) ^ (2 * e) := by
  have hHN := harmonic_nonneg_S9 N
  have he : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n) =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ r / n := by
    rw [← divisor_expand_S9]
    refine sum_congr rfl fun n _ => ?_
    rw [pow_succ]
    ring
  rw [he]
  calc
    _ ≤ ∑ a ∈ Icc 1 N,
        ((a.divisors.card : ℝ) ^ r / a) * (harmonic N : ℝ) ^ e := by
      refine sum_le_sum fun a ha => ?_
      have ha1 := (mem_Icc.mp ha).1
      refine (sum_multiples_le_S9 N a ha1 _ (fun _ => by positivity)).trans ?_
      calc
        _ ≤ ∑ b ∈ Icc 1 (N / a), ((a.divisors.card : ℝ) ^ r / a) *
            ((b.divisors.card : ℝ) ^ r / b) := by
          refine sum_le_sum fun b hb => ?_
          have hd : ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card :=
            by exact_mod_cast card_divisors_mul_le_S9 a b
          have hp := pow_le_pow_left₀ (by positivity) hd r
          calc
            _ ≤ ((a.divisors.card : ℝ) * b.divisors.card) ^ r / (a * b : ℕ) :=
              div_le_div_of_nonneg_right hp (by positivity)
            _ = _ := by push_cast; rw [mul_pow]; ring
        _ = ((a.divisors.card : ℝ) ^ r / a) *
            ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) ^ r / b := by rw [mul_sum]
        _ ≤ ((a.divisors.card : ℝ) ^ r / a) * (harmonic (N / a) : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left (h _ (Nat.div_le_self _ _)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (harmonic_nonneg_S9 _) (harmonic_mono_S9 (Nat.div_le_self _ _)) e)
          (by positivity)
    _ = (∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ r / a) * (harmonic N : ℝ) ^ e := by
        rw [sum_mul]
    _ ≤ (harmonic N : ℝ) ^ e * (harmonic N : ℝ) ^ e :=
        mul_le_mul_of_nonneg_right (h N le_rfl) (by positivity)
    _ = (harmonic N : ℝ) ^ (2 * e) := by rw [two_mul, pow_add]

private theorem tau_power_reciprocal_S9 : ∀ (r N : ℕ),
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ r / n ≤ (harmonic N : ℝ) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
    intro N
    rw [pow_zero, pow_one]
    have h1 : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [h1]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    simp [one_div]
  | succ r ih =>
    intro N
    have hstep := reciprocal_step_S9 N r (2 ^ r) (fun M _ => ih M)
    have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
    rw [← h2]
    exact hstep

/-! ### The coefficient energy of the product of dyadic blocks -/

/-- The number of tuples in the boxes with product `m` is at most `d(m)^{20}`. -/
private theorem card_pi_filter_le_S9 (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) :
    ∀ m ∈ Icc 1 X,
      (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ≤
        ((m.divisors.card : ℝ)) ^ 20 := by
  intro m hm
  obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hsub : (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m) ⊆
      J.pi (fun _ : Fin 20 => m.divisors) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    refine Finset.mem_pi.mpr ?_
    intro i hi
    have hpt : p i hi ∈ t i := Finset.mem_pi.mp hp1 i hi
    have hpi1 : 1 ≤ p i hi := h1 i hi (p i hi) hpt
    have hdvd : p i hi ∣ m := by
      rw [← hp2]
      exact Finset.dvd_prod_of_mem (f := fun x : ↥J => p x.1 x.2) (Finset.mem_attach J ⟨i, hi⟩)
    exact Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
  calc (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ)
      ≤ ((J.pi (fun _ : Fin 20 => m.divisors)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ((m.divisors.card : ℝ)) ^ J.card := by
        rw [card_pi]
        push_cast
        rw [prod_const]
    _ ≤ ((m.divisors.card : ℝ)) ^ 20 := by
        refine pow_le_pow_right₀ ?_ (card_le_univ J)
        have hpos : 0 < m.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
        exact_mod_cast hpos

/-- The energy of the coefficient sequence of the product of dyadic blocks. -/
private theorem energy_S9 (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) (hX : 1 ≤ X) :
    ∑ m ∈ Icc 1 X, (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ^ 2 / m
      ≤ (harmonic X : ℝ) ^ (2 ^ 40) := by
  calc ∑ m ∈ Icc 1 X,
        (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) ^ 2 / m
      ≤ ∑ m ∈ Icc 1 X, ((((m.divisors.card : ℝ)) ^ 20) ^ 2) / m := by
        refine sum_le_sum fun m hm => ?_
        have hC := card_pi_filter_le_S9 J t X h1 h2 m hm
        have hC0 : (0 : ℝ) ≤
            (((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card : ℝ) := by
          positivity
        have h2' := pow_le_pow_left₀ hC0 hC 2
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
        exact div_le_div_of_nonneg_right h2' hm0
    _ = ∑ m ∈ Icc 1 X, ((m.divisors.card : ℝ)) ^ 40 / m := by
        refine sum_congr rfl fun m _ => ?_
        rw [← pow_mul]
    _ ≤ (harmonic X : ℝ) ^ (2 ^ 40) := tau_power_reciprocal_S9 40 X

/-- `‖a_j(n)‖ ≤ 1 + log X` on the dyadic block of `X`. -/
private theorem aj_norm_le_S9 (j n X : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) (hX : 1 ≤ X) :
    ‖aj j n‖ ≤ 1 + Real.log X := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hlogmono : Real.log n ≤ Real.log X := Real.log_le_log hn0 (by exact_mod_cast hnX)
  unfold aj
  split_ifs with hj1 hj10
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
    linarith
  · rw [norm_one]; linarith
  · have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h2 : |(((ArithmeticFunction.moebius n : ℤ)) : ℝ)| ≤ 1 := by exact_mod_cast h
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith

/-- A product of nonnegative reals each at most `B` is at most `B ^ card`. -/
private theorem prod_le_pow_card_S9 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ B) (hB : 0 ≤ B) :
    ∏ x ∈ s, f x ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hfa := h1 a (Finset.mem_insert_self a s)
    have ih' : ∏ x ∈ s, f x ≤ B ^ s.card :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    calc f a * ∏ x ∈ s, f x ≤ B * B ^ s.card := mul_le_mul hfa ih' hp0 hB
      _ = B ^ s.card * B := by ring

/-- The weighted coefficient moment of the product of the dyadic blocks: the input (3.13). -/
private theorem coeff_moment_S9 (J : Finset (Fin 20)) (t : Fin 20 → Finset ℕ) (X : ℕ)
    (h1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n) (h2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X) (hX : 1 ≤ X)
    (q : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ m ∈ Icc 1 X,
        ((q : ℝ) * T + m) *
          ‖∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
              ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ^ 2 * (m : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ ((q : ℝ) * T + X) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by
  classical
  have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hbase : (1 : ℝ) ≤ 1 + Real.log X := by
    have := Real.log_nonneg h1X; linarith
  set C : ℕ → ℕ := fun m => ((J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m)).card
    with hCdef
  set b : ℕ → ℂ := fun m =>
    ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
      ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2) with hbdef
  -- the uniform bound on one term of the coefficient sum
  have hterm : ∀ (m : ℕ) (_ : m ∈ Icc 1 X) (p : (a : Fin 20) → a ∈ J → ℕ),
      p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m) →
      ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ≤ (1 + Real.log X) ^ 20 := by
    intro m hm p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    rw [norm_prod]
    have hstep : ∀ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖ ≤ 1 + Real.log X := by
      intro x _
      refine aj_norm_le_S9 _ _ X ?_ ?_ hX
      · exact h1 x.val x.2 (p x.val x.2) (mem_pi.mp hp1 x.val x.2)
      · exact h2 x.val x.2 (p x.val x.2) (mem_pi.mp hp1 x.val x.2)
    calc ∏ x ∈ J.attach, ‖aj (x.val.val + 1) (p x x.2)‖
          ≤ (1 + Real.log X) ^ J.attach.card :=
          prod_le_pow_card_S9 _ _ _ (fun _ _ => norm_nonneg _) hstep (by linarith)
      _ = (1 + Real.log X) ^ J.card := by rw [card_attach]
      _ ≤ (1 + Real.log X) ^ 20 := pow_le_pow_right₀ hbase (card_le_univ J)
  -- the bound on the coefficient sequence
  have hnorm : ∀ m ∈ Icc 1 X, ‖b m‖ ≤ (1 + Real.log X) ^ 20 * (C m : ℝ) := by
    intro m hm
    calc ‖b m‖ = ‖∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
              ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ := rfl
      _ ≤ ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
            ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m), (1 + Real.log X) ^ 20 :=
          sum_le_sum (fun p hp => hterm m hm p hp)
      _ = (C m : ℝ) * (1 + Real.log X) ^ 20 := by
          rw [sum_const, nsmul_eq_mul]
      _ = (1 + Real.log X) ^ 20 * (C m : ℝ) := by ring
  -- square it
  have hsq : ∀ m ∈ Icc 1 X, ‖b m‖ ^ 2 ≤ (1 + Real.log X) ^ 40 * (C m : ℝ) ^ 2 := by
    intro m hm
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm m hm) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul]
  -- turn the `rpow` weight into `1 / m`
  have hrpow : ∀ m ∈ Icc 1 X, (m : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 1 / (m : ℝ) := by
    intro m hm
    have h1 : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, one_div]
  rw [sum_congr rfl (fun m hm => by rw [hrpow m hm])]
  -- step A: the reciprocal weighted moment
  have hA : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))
      ≤ (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by
    have hpt : ∀ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))
        ≤ (1 + Real.log X) ^ 40 * ((C m : ℝ) ^ 2 / m) := by
      intro m hm
      obtain ⟨hm1, _⟩ := mem_Icc.mp hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      calc ‖b m‖ ^ 2 * (1 / (m : ℝ))
          = ‖b m‖ ^ 2 / (m : ℝ) := by ring
        _ ≤ ((1 + Real.log X) ^ 40 * (C m : ℝ) ^ 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right (hsq m hm) hm0.le
        _ = (1 + Real.log X) ^ 40 * ((C m : ℝ) ^ 2 / m) := by ring
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]
    simp only [hCdef]
    exact mul_le_mul_of_nonneg_left (energy_S9 J t X h1 h2 hX) (by positivity)
  -- step B: the unweighted moment, from `m ≤ X`
  have hB : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 ≤ (X : ℝ) * ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hXm : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
    have hbb : (0 : ℝ) ≤ ‖b m‖ ^ 2 := by positivity
    calc ‖b m‖ ^ 2 = (m : ℝ) * (‖b m‖ ^ 2 * (1 / (m : ℝ))) := by field_simp
      _ ≤ (X : ℝ) * (‖b m‖ ^ 2 * (1 / (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_right hXm ?_
          positivity
  -- assemble
  have hsplit : ∑ m ∈ Icc 1 X, ((q : ℝ) * T + m) * ‖b m‖ ^ 2 * (1 / (m : ℝ))
      = (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))) +
        ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, _⟩ := mem_Icc.mp hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    field_simp
  rw [hsplit]
  have hqT : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
  have hP : (0 : ℝ) ≤ ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)) :=
    sum_nonneg (fun m _ => by positivity)
  have hA' : (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ)))
      ≤ (q : ℝ) * T * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) :=
    mul_le_mul_of_nonneg_left hA hqT
  have hB' : ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2
      ≤ (X : ℝ) * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) :=
    hB.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have hfin := add_le_add hA' hB'
  calc (q : ℝ) * T * (∑ m ∈ Icc 1 X, ‖b m‖ ^ 2 * (1 / (m : ℝ))) +
        ∑ m ∈ Icc 1 X, ‖b m‖ ^ 2
      ≤ (q : ℝ) * T * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) +
        (X : ℝ) * ((1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)) := hfin
    _ = ((q : ℝ) * T + X) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40) := by ring


/-! ### Expansion of the product of the dyadic blocks as one Dirichlet polynomial -/

/-- `(Π f_i)^z = Π f_i^z` for natural numbers `f_i`. -/
private theorem natCast_prod_cpow_S9 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- The members of `I_j = (N_j, 2N_j]` are `1 ≤ n ≤ ⌊2N_j⌋₊`. -/
private theorem mem_dyad_bounds_S9 {x : ℝ} {n : ℕ} (h : n ∈ dyad x) :
    1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- A product of finite Dirichlet series with character `χ` over positive integers `n ≤ B_i`
is the Dirichlet series over `1 ≤ m ≤ Π B_i` with the convolved coefficients. -/
private theorem prod_dirpoly_S9 {ι : Type*} [DecidableEq ι] {q : ℕ} (s : Finset ι)
    (t : ι → Finset ℕ) (B : ι → ℕ) (ht : ∀ i, ∀ n ∈ t i, 1 ≤ n ∧ n ≤ B i) (c : ι → ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    ∏ i ∈ s, ∑ n ∈ t i, c i n * χ n * (n : ℂ) ^ (-z)
      = ∑ m ∈ Finset.Icc 1 (∏ i ∈ s, B i),
          (∑ p ∈ (s.pi t).filter (fun p => ∏ x ∈ s.attach, p x x.2 = m),
            ∏ x ∈ s.attach, c x (p x x.2)) * χ m * (m : ℂ) ^ (-z) := by
  classical
  rw [Finset.prod_sum]
  have hmap : ∀ p ∈ s.pi t, (∏ x ∈ s.attach, p x x.2) ∈ Finset.Icc 1 (∏ i ∈ s, B i) := by
    intro p hp
    rw [Finset.mem_pi] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.one_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).1)
    · rw [← Finset.prod_attach s B]
      exact Finset.prod_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpm := (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpm, natCast_prod_cpow_S9,
    Nat.cast_prod, map_prod]

/-- `(T₂, 2T₂]` as an interval of length `|T₂|` starting at `min T₂ (2T₂)`. -/
private theorem uIoc_eq_312_S9 (T2 : ℝ) :
    Set.uIoc T2 (2 * T2) = Set.Ioc (min T2 (2 * T2)) (min T2 (2 * T2) + |T2|) := by
  rcases le_total 0 T2 with h | h
  · rw [Set.uIoc_of_le (by linarith), abs_of_nonneg h, min_eq_left (by linarith)]
    congr 1; ring
  · rw [Set.uIoc_of_ge (by linarith), abs_of_nonpos h, min_eq_right (by linarith)]
    congr 1; ring

/-- Monotone products of nonnegative reals. -/
private theorem prod_le_prod_S9 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have hf0 := h0 a (Finset.mem_insert_self a s)
    have ih' : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfa ih' hp0 (le_trans hf0 hfa)

/-- A product of reals each at least `c ≥ 0` is at least `c ^ card`. -/
private theorem prod_ge_pow_card_S9 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c ≤ f x) (hc : 0 ≤ c) :
    c ^ s.card ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hfa := h a (Finset.mem_insert_self a s)
    have ih' : c ^ s.card ≤ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hp0 : (0 : ℝ) ≤ c ^ s.card := by positivity
    calc c ^ s.card * c = c * c ^ s.card := by ring
      _ ≤ f a * ∏ x ∈ s, f x := mul_le_mul hfa ih' hp0 (le_trans hc hfa)

/-- LEAF, proved from the cited mean value theorem `zhan_lemma6_leaf` (Lemma 6 of the paper) and
the divisor moment (3.13) of `coeff_moment_S9`: page 268, second and third lines of the proof of
Proposition 3, run over `[T₂, 2T₂]` as page 269 says. -/
theorem mv_FJ_312_leaf_S9 : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (T2 : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 ≤ |T2| →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * ((q : ℝ) * |T2| + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  obtain ⟨K6, h6⟩ := zhan_lemma6_leaf
  classical
  refine ⟨((40 + 2 ^ 40 : ℕ) : ℝ), by exact_mod_cast Nat.zero_le (40 + 2 ^ 40),
    max K6 0 * 2 ^ 20 * (64 : ℝ) ^ (40 + 2 ^ 40 : ℕ), 3, ?_⟩
  intro N q _ Nv J T2 hN hC hT
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set L : ℝ := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  set B : Fin 20 → ℕ := fun j => ⌊2 * Nv j⌋₊ with hBdef
  set t : Fin 20 → Finset ℕ := fun j => dyad (Nv j) with htdef
  set X : ℕ := ∏ j ∈ J, B j with hXdef
  set M : ℝ := ∏ j ∈ J, Nv j with hMdef
  set b : ℕ → ℂ := fun m => ∑ p ∈ (J.pi t).filter (fun p => ∏ x ∈ J.attach, p x x.2 = m),
      ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2) with hbdef
  have hB1 : ∀ j ∈ J, 1 ≤ B j := by
    intro j _
    have h2 : ((1 : ℕ) : ℝ) ≤ 2 * Nv j := by
      push_cast
      have := hC.1 j
      linarith
    exact Nat.le_floor h2
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Finset.one_le_prod' hB1
  have hMpos : (0 : ℝ) < M := by
    rw [hMdef]
    exact Finset.prod_pos (fun j _ => by have := hC.1 j; linarith)
  -- `M ≤ 2^20 N`
  have hMN : M ≤ 2 ^ 20 * (N : ℝ) := by
    have hprod := Finset.prod_mul_prod_compl J Nv
    have htot : M * ∏ j ∈ Jᶜ, Nv j ≤ (N : ℝ) := by
      rw [hMdef, hprod]
      exact hC.2.2.1
    have hc1 : (1 / 2 : ℝ) ^ 20 ≤ ∏ j ∈ Jᶜ, Nv j := by
      refine le_trans ?_ (prod_ge_pow_card_S9 (Jᶜ) Nv (1 / 2) (fun j _ => hC.1 j) (by norm_num))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_univ (Jᶜ))
    have hM1 : M * (1 / 2 : ℝ) ^ 20 ≤ (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hc1 hMpos.le) htot
    have hid : (1 / 2 : ℝ) ^ 20 * 2 ^ 20 = 1 := by norm_num
    calc M = M * ((1 / 2 : ℝ) ^ 20 * 2 ^ 20) := by rw [hid, mul_one]
      _ = M * (1 / 2 : ℝ) ^ 20 * 2 ^ 20 := by ring
      _ ≤ (N : ℝ) * 2 ^ 20 := mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ = 2 ^ 20 * (N : ℝ) := by ring
  have hbox1 : ∀ i ∈ J, ∀ n ∈ t i, 1 ≤ n := fun i _ n hn => (mem_dyad_bounds_S9 hn).1
  have hbox2 : ∀ i ∈ J, ∀ n ∈ t i, n ≤ X := by
    intro i hi n hn
    rw [hXdef]
    exact le_trans (mem_dyad_bounds_S9 hn).2 (Finset.single_le_prod' hB1 hi)
  -- the Dirichlet polynomial identity
  have hrep : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
      ∏ j ∈ J, fj (j.val + 1) (Nv j) χ s = ∑ m ∈ Icc 1 X, b m * χ m * (m : ℂ) ^ (-s) := by
    intro χ s
    rw [hXdef, hbdef]
    unfold fj
    exact prod_dirpoly_S9 J t B (fun j n hn => mem_dyad_bounds_S9 hn)
      (fun j n => aj (j.val + 1) n) χ s
  -- the integrands
  set g : DirichletCharacter ℂ q → ℝ → ℝ := fun χ u =>
    ‖∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + u * Complex.I)‖ ^ 2 with hgdef
  set G : DirichletCharacter ℂ q → ℝ → ℝ := fun χ u =>
    ‖∑ m ∈ Icc 1 X, b m * χ m * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + u * Complex.I))‖ ^ 2
      with hGdef
  have hgc : ∀ χ, Continuous (g χ) := fun χ => (prodFJ_continuous_312_S9 Nv J χ).norm.pow 2
  have hg0 : ∀ χ u, 0 ≤ g χ u := fun χ u => by positivity
  have hgr : ∀ χ u, g χ u = G χ u := by
    intro χ u
    simp only [hgdef, hGdef]
    rw [hrep χ (1 / 2 + (u : ℂ) * Complex.I)]
    push_cast
    rfl
  -- the mean value theorem of Lemma 6
  set U : ℝ := min T2 (2 * T2) with hUdef
  set S : ℝ := ∑ m ∈ Icc 1 X,
      ((q : ℝ) * |T2| + m) * ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * (1 / 2 : ℝ)) with hSdef
  have hmv := h6 q 0 X b |T2| U (1 / 2) hT
  have hmv' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u ≤ K6 * S := by
    have h := hmv
    simp only [Nat.zero_add] at h
    exact h
  -- the coefficient moment (3.13)
  have hmom := coeff_moment_S9 J t X hbox1 hbox2 hX1 q |T2| (abs_nonneg T2)
  have hUT : U ≤ U + |T2| := by have := abs_nonneg T2; linarith
  have hchain : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ u in Set.uIoc T2 (2 * T2), g χ u
      ≤ max K6 0 * (((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 *
          (harmonic X : ℝ) ^ (2 ^ 40)) := by
    have hstep1 : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in Set.uIoc T2 (2 * T2), g χ u
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in U..(U + |T2|), g χ u := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [intervalIntegral.integral_of_le hUT, hUdef, uIoc_eq_312_S9]
    rw [hstep1]
    have hA : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ u in U..(U + |T2|), g χ u
        ≤ ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, g χ u := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun χ _ _ => intervalIntegral.integral_nonneg hUT (fun u _ => hg0 χ u))) ?_
      exact le_of_eq (intervalIntegral.integral_finset_sum
        (fun χ _ => (hgc χ).intervalIntegrable _ _)).symm
    have hB' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, g χ u
        = ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u := by
      congr 1
      funext u
      exact Finset.sum_congr rfl (fun χ _ => hgr χ u)
    have hC' : ∫ u in U..(U + |T2|), ∑ χ : DirichletCharacter ℂ q, G χ u ≤ K6 * S := hmv'
    have hD : K6 * S ≤ max K6 0 * (((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 *
        (harmonic X : ℝ) ^ (2 ^ 40)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmom (le_max_right K6 0))
      rcases le_total 0 K6 with h | h
      · rw [max_eq_left h]
      · have hS0 : (0 : ℝ) ≤ S := by
          rw [hSdef]
          exact Finset.sum_nonneg (fun m _ => by positivity)
        have : K6 * S ≤ 0 := by nlinarith
        exact le_trans this (by positivity)
    exact le_trans hA (le_trans (le_of_eq hB') (le_trans hC' hD))
  -- the constant arithmetic
  have hXM : (X : ℝ) ≤ 2 ^ 20 * M := by
    rw [hXdef, hMdef, Nat.cast_prod]
    have hstep : ∏ j ∈ J, ((B j : ℕ) : ℝ) ≤ ∏ j ∈ J, (2 * Nv j) := by
      refine prod_le_prod_S9 _ _ _ (fun j _ => by positivity) (fun j _ => ?_)
      rw [hBdef]
      exact Nat.floor_le (mul_nonneg (by norm_num) (by have := hC.1 j; linarith))
    have h2 : ∏ j ∈ J, (2 * Nv j) = (2 : ℝ) ^ J.card * M := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    refine le_trans hstep ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ J)) hMpos.le
  have hlogX : 1 + Real.log X ≤ 64 * L := by
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have h1 : Real.log X ≤ Real.log (2 ^ 40 * (N : ℝ)) := by
      refine Real.log_le_log hX0 ?_
      refine le_trans hXM ?_
      refine le_trans (mul_le_mul_of_nonneg_left hMN (by norm_num)) ?_
      have : (2 : ℝ) ^ 20 * (2 ^ 20 * (N : ℝ)) = 2 ^ 40 * (N : ℝ) := by ring
      rw [← this]
    have h2 : Real.log (2 ^ 40 * (N : ℝ)) = 40 * Real.log 2 + L := by
      rw [Real.log_mul (by positivity) hNpos.ne', Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hharm0 : (0 : ℝ) ≤ (harmonic X : ℝ) := harmonic_nonneg_S9 X
  have hharm : (harmonic X : ℝ) ≤ 1 + Real.log X := harmonic_le_one_add_log X
  have hQ : (0 : ℝ) ≤ (q : ℝ) * |T2| := by positivity
  have e1 : (q : ℝ) * |T2| + (X : ℝ) ≤ (q : ℝ) * |T2| + 2 ^ 20 * M := by linarith
  have e2 : (1 + Real.log X) ^ 40 ≤ (64 * L) ^ 40 :=
    pow_le_pow_left₀ (by linarith) hlogX 40
  have e3 : (harmonic X : ℝ) ^ (2 ^ 40) ≤ (64 * L) ^ (2 ^ 40) :=
    pow_le_pow_left₀ hharm0 (le_trans hharm hlogX) (2 ^ 40)
  have e4 : ((q : ℝ) * |T2| + 2 ^ 20 * M) ≤ 2 ^ 20 * ((q : ℝ) * |T2| + M) := by
    have h2 : (1 : ℝ) ≤ 2 ^ 20 := by norm_num
    nlinarith [mul_nonneg hQ (by norm_num : (0 : ℝ) ≤ 2 ^ 20 - 1), hMpos]
  have hS1 : (0 : ℝ) ≤ (1 + Real.log X) ^ 40 := by positivity
  have hS2 : (0 : ℝ) ≤ (harmonic X : ℝ) ^ (2 ^ 40) := by positivity
  have hS3 : (0 : ℝ) ≤ (64 * L) ^ 40 := by positivity
  have hS4 : (0 : ℝ) ≤ (64 * L) ^ (2 ^ 40) := by positivity
  have f1 : ((q : ℝ) * |T2| + (X : ℝ)) * (1 + Real.log X) ^ 40 * (harmonic X : ℝ) ^ (2 ^ 40)
      ≤ ((q : ℝ) * |T2| + 2 ^ 20 * M) * (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40) :=
    mul_le_mul (mul_le_mul e1 e2 hS1 (by positivity)) e3 hS2 (by positivity)
  have hpow : (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40 : ℕ)
      = (64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) * L ^ (40 + 2 ^ 40 : ℕ) := by
    rw [← pow_add, mul_pow]
  have f2 : ((q : ℝ) * |T2| + 2 ^ 20 * M) * (64 * L) ^ 40 * (64 * L) ^ (2 ^ 40)
      = ((q : ℝ) * |T2| + 2 ^ 20 * M) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
          L ^ (40 + 2 ^ 40 : ℕ)) := by
    rw [mul_assoc, hpow]
  refine le_trans hchain ?_
  refine le_trans (mul_le_mul_of_nonneg_left f1 (le_max_right K6 0)) ?_
  rw [f2]
  have g1 : ((q : ℝ) * |T2| + 2 ^ 20 * M) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
        L ^ (40 + 2 ^ 40 : ℕ))
      ≤ (2 ^ 20 * ((q : ℝ) * |T2| + M)) * ((64 : ℝ) ^ (40 + 2 ^ 40 : ℕ) *
        L ^ (40 + 2 ^ 40 : ℕ)) := by
    refine mul_le_mul_of_nonneg_right e4 ?_
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left g1 (le_max_right K6 0)) ?_
  rw [Real.rpow_natCast]
  simp only [hLdef]
  exact le_of_eq (by ring)


/-- PROVED, page 268 last two lines, read for (3.12): with `a = q T`, `T ≥ N/A`,
`M₁, M₂ ≤ A L^{-c₆}` and `M₁ M₂ ≤ N`,
`(a + M₁)(a + M₂) ≤ 4 q N (T A / N)² L^{-E}` once `c₁, c₂, c₆ ≥ E`. -/
theorem prop3_312_arith_S9 {N : ℕ} {A q L E c1 c2 c6 M1 M2 T : ℝ} (hL : 1 ≤ L) (hA : 0 < A)
    (hN : 0 < (N : ℝ)) (hq0 : 0 < q) (hc1 : E ≤ c1) (hc2 : E ≤ c2) (hc6 : E ≤ c6)
    (hq1 : L ^ c2 ≤ q) (hq2 : q ≤ A ^ 2 / N * L ^ (-c1)) (hT : N / A ≤ T)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM1A : M1 ≤ A * L ^ (-c6)) (hM2A : M2 ≤ A * L ^ (-c6))
    (hMM : M1 * M2 ≤ N) :
    (q * T + M1) * (q * T + M2) ≤ 4 * (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e1 : L ^ (-c1) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e6 : L ^ (-c6) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e2 : L ^ (-E) * L ^ c2 ≥ 1 := by
    rw [← Real.rpow_add hL0]
    exact Real.one_le_rpow hL (by linarith)
  have hE0 : 0 < L ^ (-E) := Real.rpow_pos_of_pos hL0 _
  have hR : (q * N) * (T * A / N) ^ 2 = q * T ^ 2 * A ^ 2 / N := by field_simp
  have hTA : (N : ℝ) ≤ T * A := by rw [div_le_iff₀ hA] at hT; linarith
  have hTA1 : 1 ≤ T * A / N := by rw [le_div_iff₀ hN]; linarith
  -- (qT)² ≤ R L^{-E}
  have t1 : (q * T) * (q * T) ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ q * T ^ 2)
    have h' : A ^ 2 / N * L ^ (-c1) * (q * T ^ 2) = q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := by
      ring
    rw [h'] at h
    calc (q * T) * (q * T) = q * (q * T ^ 2) := by ring
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := h
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-E) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have tM : ∀ M : ℝ, 0 ≤ M → M ≤ A * L ^ (-c6) →
      q * T * M ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    intro M hM hMA
    rw [hR]
    calc q * T * M ≤ q * T * (A * L ^ (-c6)) := mul_le_mul_of_nonneg_left hMA (by positivity)
      _ ≤ q * T * A * L ^ (-E) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left e6 (by positivity)
      _ = q * T * A * 1 * L ^ (-E) := by ring
      _ ≤ q * T * A * (T * A / N) * L ^ (-E) := by gcongr
      _ = q * T ^ 2 * A ^ 2 / N * L ^ (-E) := by ring
  have t3 : M1 * M2 ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    have hsq : 1 ≤ (T * A / N) ^ 2 := one_le_pow₀ hTA1
    calc M1 * M2 ≤ N := hMM
      _ ≤ N * (L ^ (-E) * L ^ c2) := le_mul_of_one_le_right hN.le e2
      _ ≤ N * (L ^ (-E) * q) := by gcongr
      _ = (q * N) * 1 * L ^ (-E) := by ring
      _ ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by gcongr
  have := tM M1 hM1 hM1A
  have := tM M2 hM2 hM2A
  nlinarith

/-- PROVED: `T₀ = 4π (|λ| N + N A⁻¹) ≥ N A⁻¹ ≥ 1` for `0 < A ≤ N`, page 265. -/
theorem T0cut_ge_H_S9 {N : ℕ} {A lam : ℝ} (hA : 0 < A) (hN : 0 ≤ (N : ℝ)) :
    (N : ℝ) / A ≤ T0cut N A lam := by
  unfold T0cut
  have h1 : 0 ≤ |lam| * N := by positivity
  have h2 : 0 ≤ (N : ℝ) / A := by positivity
  nlinarith [Real.pi_gt_three]

/-- PROVED: the target of (3.12) written as `(qN)^{1/2} (|T₂| A / N) L^{-B-c₀}`. -/
theorem eq312_rhs_S9 {N : ℕ} {q A T L e : ℝ} (hN : 0 < (N : ℝ)) (hq : 0 ≤ q) :
    (q / N) ^ (1 / 2 : ℝ) * A * T * L ^ e = (q * N) ^ (1 / 2 : ℝ) * (T * A / N) * L ^ e := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h : q * N = q / N * (N : ℝ) ^ 2 := by field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
  field_simp

/-- PROVED from the two LEAFs: Proposition 3 for (3.12), `Prop3_312`. Constants:
`E = 2 (B + c₀ + c₇)`, `c₆, c₁, c₂ ≥ E`, `c₃ = 1`, `K = 2 max(K₆, 0)`, `N₀ = max(N₀', 3)`. -/
theorem prop3_312_of_leaves_S9 : Prop3_312 := by
  intro B _ c0 _ ε _
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9
  set E : ℝ := 2 * (B + c0 + c7) with hEdef
  refine ⟨E, fun c6 hc6 => ⟨E, fun c1 hc1 => ⟨E, fun c2 hc2 => ⟨1, one_pos,
    2 * max KB 0, max N0B 3, ?_⟩⟩⟩⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 _ J1 hJ1 hJ2
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_max_left _ _) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hA1, hA2, _, hq1, hq3, _⟩ := hH
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9 hA hNpos.le) hT0
  have hT1 : 1 ≤ |T2| := le_trans hHge hTH
  have hpos : ∀ J : Finset (Fin 20), 0 ≤ ∏ j ∈ J, Nv j :=
    fun J => Finset.prod_nonneg (fun j _ => le_trans (by norm_num) (hC.1 j))
  have hMM : (∏ j ∈ J1, Nv j) * ∏ j ∈ J1ᶜ, Nv j ≤ N := by
    rw [Finset.prod_mul_prod_compl]; exact hC.2.2.1
  have h1 := hMV N q Nv J1 T2 hNB hC hT1
  have h2 := hMV N q Nv J1ᶜ T2 hNB hC hT1
  have hcs := cauchy_312_leaf_S9 Nv q J1 T2
  set K' := max KB 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set M1 := ∏ j ∈ J1, Nv j
  set M2 := ∏ j ∈ J1ᶜ, Nv j
  have hLc7 : 0 ≤ L ^ c7 := (Real.rpow_pos_of_pos hL0 _).le
  have b1 : KB * ((q : ℝ) * |T2| + M1) * L ^ c7 ≤ K' * ((q : ℝ) * |T2| + M1) * L ^ c7 := by
    gcongr
    · have := hpos J1; positivity
    · exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M2) * L ^ c7 ≤ K' * ((q : ℝ) * |T2| + M2) * L ^ c7 := by
    gcongr
    · have := hpos J1ᶜ; positivity
    · exact le_max_left _ _
  have har := prop3_312_arith_S9 (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 hc1 hc2 hc6 hq1 hq3 hTH (hpos J1) (hpos J1ᶜ) hJ1 hJ2 hMM
  have hX1 : 0 ≤ (q : ℝ) * |T2| + M1 := by have := hpos J1; positivity
  have hX2 : 0 ≤ (q : ℝ) * |T2| + M2 := by have := hpos J1ᶜ; positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  rw [show ∀ x : ℝ, 2 * max KB 0 * x * A * |T2| * L ^ (-B - c0)
      = 2 * max KB 0 * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9 hNpos hq0.le]
  refine le_trans hcs ?_
  calc _ ≤ Real.sqrt (K' * ((q : ℝ) * |T2| + M1) * L ^ c7) *
        Real.sqrt (K' * ((q : ℝ) * |T2| + M2) * L ^ c7) := by
        gcongr
        · exact le_trans h1 b1
        · exact le_trans h2 b2
    _ = Real.sqrt ((K' * L ^ c7) ^ 2 *
          (((q : ℝ) * |T2| + M1) * ((q : ℝ) * |T2| + M2))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ = K' * L ^ c7 * Real.sqrt (((q : ℝ) * |T2| + M1) * ((q : ℝ) * |T2| + M2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ K' * L ^ c7 * Real.sqrt (4 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E)) := by
        gcongr
    _ = 2 * K' * (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hW,
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        have : L ^ c7 * L ^ (-E * (1 / 2)) = L ^ (-B - c0) := by
          rw [← Real.rpow_add hL0]; congr 1; rw [hEdef]; ring
        calc K' * L ^ c7 * (2 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) *
              L ^ (-E * (1 / 2)))
            = 2 * K' * (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) *
              (L ^ c7 * L ^ (-E * (1 / 2)))) := by ring
          _ = _ := by rw [this]

/-- The LEAF `prop3_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop3_312_split_S9 : Prop3_312 := prop3_312_of_leaves_S9

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.prop3_312_arith_S9
#print axioms LeanLab.Zhan1991.T0cut_ge_H_S9
#print axioms LeanLab.Zhan1991.eq312_rhs_S9
#print axioms LeanLab.Zhan1991.prop3_312_of_leaves_S9
