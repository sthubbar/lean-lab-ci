/-
Split of the HARD LEAF `leaf_wu_R2_small_unrestricted`, Split118WuR2Small.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, page 118, relation 3.6 and Lemma 2.5, page 113. ROUTE BURST
burst-20261211, session S2, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S2-b1211.

* LEAF `leaf_wu_lemma25_short`, class HARD, a CITED wall: Wu Lemma 2.5 in the uniform form
  needed at page 118, one choice of (h, z) per (f, chi), a saving of every power of log X.
* PROVED `wu_R2_small_unrestricted_of_lemma25`: the exact statement of
  `leaf_wu_R2_small_unrestricted` from it. For each l at most L = x^((5 theta - 3)/2 - epsilon) apply
  the lemma at X = x/l, y = x^theta / l, which satisfies y at least X^(3/5 + epsilon') for
  epsilon' = min (epsilon/5) (1/5), with conductors up to log x ^ r below log X ^ (r + 1), then sum
  over l with the harmonic bound, Wu's Cauchy-Schwarz with bounded g replaced by the triangle
  inequality.

QUESTION: the printed second term of Lemma 2.5 is a small stacked fraction, read as 3/5 + epsilon
by one reader and as 1/2 + epsilon from the proof by another. The uniform form above holds under
either reading because the proof's error terms are y X^(-delta) times log powers for y at least
X^(3/5 + epsilon); recorded in notes/burst-20261211.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Small

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- There is no primitive Dirichlet character of modulus `2`. The unit group of `ZMod 2` is
trivial, so its only character is the principal character, whose conductor is `1`. -/
theorem wu25_no_primitive_mod_two :
    ((univ : Finset (DirichletCharacter ℂ 2)).filter (fun χ => χ.IsPrimitive)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro χ hχ
  have hχeq : χ = 1 := by
    ext y
    have hy : y = 1 := Subsingleton.elim _ _
    rw [hy]
    simp
  subst χ
  simp [DirichletCharacter.IsPrimitive]

/-- LEAF: Wu 1993 page 113, Lemma 2.5, in the form used at page 118: for every r, epsilon, A, a
single choice of h at most y and z in (X/2, X] for each conductor f from 2 to log X ^ r and each
primitive chi mod f gives a total of |psi(z + h, chi) - psi(z, chi)| at most K y / log X ^ A,
uniformly in y between X^(3/5 + epsilon) and X. The printed bound is y exp(-c3 log^(1/4) X /
log^(3/4) log X) plus a power of X below y, and the maxima over h and z dominate one choice, so
this follows from the printed lemma; the uniformity in y is as in its proof, T = y^(-1) X^(1 + 2 epsilon/5).
Class HARD, a CITED wall: Wu Lemma 2.5, Siegel's theorem and the zero density estimates behind it. -/
theorem leaf_wu_lemma25_short :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y : ℝ, X ^ (3 / 5 + ε) ≤ y → y ≤ X →
      ∀ (Y Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 0 ≤ Y f χ ∧ Y f χ ≤ y ∧ X / 2 < Z f χ ∧ Z f χ ≤ X) →
        ∑ f ∈ (Icc 2 ⌊log X ^ r⌋₊),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ (range (⌊Z f χ + Y f χ⌋₊ + 1)).filter (fun (n : ℕ) =>
                  Z f χ < (n : ℝ) ∧ (n : ℝ) ≤ Z f χ + Y f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * y / log X ^ A := by
  sorry




theorem wu25_harm (L : ℕ) : ∑ l ∈ Icc 1 L, (1 : ℝ) / (l : ℝ) ≤ 1 + Real.log L := by
  have h := harmonic_le_one_add_log L
  have h2 : ((harmonic L : ℚ) : ℝ) = ∑ l ∈ Icc 1 L, (1 : ℝ) / (l : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp
  rw [← h2]
  exact_mod_cast h

open Classical in
theorem wu25_sl_eq (Z H : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    (range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ => Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H)
      = (range (⌊Z / l + H / l⌋₊ + 1)).filter
          (fun n : ℕ => Z / l < (n : ℝ) ∧ (n : ℝ) ≤ Z / l + H / l) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  ext n
  simp only [mem_filter, mem_range]
  have h1 : Z < ((l * n : ℕ) : ℝ) ↔ Z / l < (n : ℝ) := by
    push_cast; rw [div_lt_iff₀ hl']; rw [mul_comm]
  have h2 : ((l * n : ℕ) : ℝ) ≤ Z + H ↔ (n : ℝ) ≤ Z / l + H / l := by
    push_cast; rw [← add_div, le_div_iff₀ hl']; rw [mul_comm]
  have h3 : (n : ℝ) ≤ (l * n : ℕ) := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  constructor
  · rintro ⟨_, a, b⟩
    refine ⟨?_, h1.1 a, h2.1 b⟩
    have := Nat.le_floor (h2.1 b)
    omega
  · rintro ⟨_, a, b⟩
    refine ⟨?_, h1.2 a, h2.2 b⟩
    have : (n : ℝ) ≤ Z + H := h3.trans (h2.2 b)
    have := Nat.le_floor this
    omega

theorem wu25_step1 {f : ℕ} (χ : DirichletCharacter ℂ f) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (S : ℕ → ℂ) (L : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ‖∑ l ∈ (Icc 1 L).filter p, (g l : ℂ) * χ (l : ZMod f) * S l‖ ≤ ∑ l ∈ Icc 1 L, ‖S l‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun l => ‖S l‖) ?_).trans ?_
  · intro l _
    rw [norm_mul, norm_mul]
    have h1 : ‖(g l : ℂ)‖ ≤ 1 := by simpa using hg l
    have h2 : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h3 : 0 ≤ ‖S l‖ := norm_nonneg _
    have h4 : 0 ≤ ‖χ (l : ZMod f)‖ := norm_nonneg _
    calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖S l‖ ≤ 1 * 1 * ‖S l‖ := by gcongr
      _ = ‖S l‖ := by ring
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)



theorem wu25_cond (θ ε r X0 : ℝ) (hr : 0 < r) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1) :
    ∃ x1 : ℝ, 3 ≤ x1 ∧ ∀ x : ℝ, x1 ≤ x → ∀ l : ℕ, 1 ≤ l →
      (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
      X0 ≤ x / l ∧ (x / l) ^ (3 / 5 + min (ε / 5) (1 / 5)) ≤ x ^ θ / l ∧ x ^ θ / l ≤ x / l ∧
      log x ^ r ≤ log (x / l) ^ (r + 1) ∧ ε * log x ≤ log (x / l) := by
  set c : ℝ := (1 / ε) ^ r with hc
  set X1 : ℝ := max X0 1 with hX1
  have hX1pos : 0 < X1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set T : ℝ := max (log X1 / ε) (c / ε) with hT
  refine ⟨max 3 (exp T), le_max_left _ _, ?_⟩
  intro x hx l hl hlx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxT : exp T ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have ht1 : 1 ≤ log x := by
    have h1 : exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hxpos).2 h1
  have htT : T ≤ log x := (Real.le_log_iff_exp_le hxpos).2 hxT
  set t := log x with ht
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set u := log (l : ℝ) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg hl1
  have hul : u ≤ ((5 * θ - 3) / 2 - ε) * t := by
    have := Real.log_le_log hlpos hlx
    rwa [Real.log_rpow hxpos] at this
  have hlogdiv : log (x / l) = t - u := Real.log_div hxpos.ne' hlpos.ne'
  have hlam : ((5 * θ - 3) / 2 - ε) ≤ 1 - ε := by linarith
  have he : ε * t ≤ t - u := by
    have : ((5 * θ - 3) / 2 - ε) * t ≤ (1 - ε) * t := by
      exact mul_le_mul_of_nonneg_right hlam (by linarith)
    nlinarith
  have hxl : x / l = exp (t - u) := by
    rw [← hlogdiv, Real.exp_log (div_pos hxpos hlpos)]
  have hxθ : x ^ θ / l = exp (θ * t - u) := by
    rw [Real.rpow_def_of_pos hxpos, mul_comm, Real.exp_sub, hu, Real.exp_log hlpos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- X0 ≤ x / l
    have h1 : log X1 ≤ ε * t := by
      have : log X1 / ε ≤ t := (le_max_left _ _).trans htT
      rwa [div_le_iff₀ hε, mul_comm] at this
    have h2 : X1 ≤ exp (ε * t) := by
      rw [← Real.exp_log hX1pos]; exact Real.exp_le_exp.2 h1
    calc X0 ≤ X1 := le_max_left _ _
      _ ≤ exp (ε * t) := h2
      _ ≤ exp (t - u) := Real.exp_le_exp.2 he
      _ = x / l := hxl.symm
  · -- key estimate
    set ε' := min (ε / 5) (1 / 5) with hε'
    have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'1 : ε' ≤ ε / 5 := min_le_left _ _
    have hε'2 : ε' ≤ 1 / 5 := min_le_right _ _
    have hpos : 0 < x / l := div_pos hxpos hlpos
    rw [Real.rpow_def_of_pos hpos, hlogdiv, hxθ]
    apply Real.exp_le_exp.2
    have hs : ε ≤ θ - 3 / 5 := by linarith
    have key : (2 / 5 - ε') * ((5 * θ - 3) / 2 - ε) ≤ θ - 3 / 5 - ε' := by
      nlinarith [mul_nonneg hε'pos.le hε.le, mul_nonneg hε'pos.le (sub_nonneg.2 hs)]
    have h1 : (2 / 5 - ε') * u ≤ (2 / 5 - ε') * (((5 * θ - 3) / 2 - ε) * t) :=
      mul_le_mul_of_nonneg_left hul (by linarith)
    have h2 : (2 / 5 - ε') * (((5 * θ - 3) / 2 - ε) * t) ≤ (θ - 3 / 5 - ε') * t := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right key (by linarith)
    nlinarith
  · -- x^θ / l ≤ x / l
    have : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2
        _ = x := Real.rpow_one x
    exact div_le_div_of_nonneg_right this hlpos.le
  · -- log x ^ r ≤ log (x / l) ^ (r + 1)
    rw [hlogdiv]
    have hm : ε * t ≤ t - u := he
    have hcm : c ≤ ε * t := by
      have : c / ε ≤ t := (le_max_right _ _).trans htT
      rwa [div_le_iff₀ hε, mul_comm] at this
    have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hmpos : 0 < t - u := lt_of_lt_of_le hc0 (hcm.trans hm)
    have h1 : (ε * t) ^ r ≤ (t - u) ^ r := Real.rpow_le_rpow (by positivity) hm hr.le
    have h2 : (ε * t) ^ r = ε ^ r * t ^ r := Real.mul_rpow hε.le (by linarith)
    have h3 : ε ^ r * c = 1 := by
      rw [hc, ← Real.mul_rpow hε.le (by positivity), mul_one_div_cancel hε.ne', Real.one_rpow]
    rw [Real.rpow_add_one hmpos.ne']
    have htr : 0 ≤ t ^ r := Real.rpow_nonneg (by linarith) _
    calc t ^ r = ε ^ r * t ^ r * c := by
          calc t ^ r = (ε ^ r * c) * t ^ r := by rw [h3, one_mul]
            _ = _ := by ring
      _ ≤ (t - u) ^ r * (t - u) := by
          rw [← h2]
          exact mul_le_mul h1 (hcm.trans hm) hc0.le (by positivity)
  · rw [hlogdiv]; exact he


open Classical in
theorem wu_R2_small_unrestricted_of_lemma25 : type_of% leaf_wu_R2_small_unrestricted := by
  intro θ ε A B r hε hθ1 hθ2 hA hB hr
  set ε' : ℝ := min (ε / 5) (1 / 5) with hε'
  have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  obtain ⟨KA, hKA, X0, hX0⟩ :=
    leaf_wu_lemma25_short ε' (r + 1) (A + 2) hε'pos (by linarith) (by linarith)
  obtain ⟨x1, hx1, hx1'⟩ := wu25_cond θ ε r X0 hr hε hθ1 hθ2
  set C : ℝ := 2 * KA / ε ^ (A + 2) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C + 1, by linarith, x1, ?_⟩
  intro x hx g hg M H Z hMHZ
  have hx3 : 3 ≤ x := hx1.trans hx
  have hxpos : 0 < x := by linarith
  have ht1 : 1 ≤ log x := by
    have h1 : exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hxpos).2 h1
  set t := log x with ht
  have htpos : 0 < t := by linarith
  set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
  obtain ⟨Sl, hSl⟩ : ∃ Sl : ℕ → (f : ℕ) → DirichletCharacter ℂ f → ℂ, ∀ l f χ, Sl l f χ =
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) :=
    ⟨fun l f χ => ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f), fun _ _ _ => rfl⟩
  -- Step 1
  have step1 : ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) * Sl l f χ‖ ≤
      ∑ f ∈ Icc 2 ⌊log x ^ r⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ l ∈ Icc 1 L, ‖Sl l f χ‖ := by
    refine (Finset.sum_le_sum (g := fun f => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive), ∑ l ∈ Icc 1 L, ‖Sl l f χ‖) ?_).trans ?_
    · intro f hf
      have hfpos : 0 < f := by
        have := (mem_filter.1 hf).1
        have := (mem_Icc.1 this).1
        omega
      have hφ : (1 : ℝ) ≤ (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hfpos
      have h1 : 1 / (f.totient : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hφ
      have h2 : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) * Sl l f χ‖ ≤
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ∑ l ∈ Icc 1 L, ‖Sl l f χ‖ :=
        Finset.sum_le_sum (fun χ _ => wu25_step1 χ g hg (fun l => Sl l f χ) L _)
      have h3 : 0 ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) * Sl l f χ‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h3
        _ ≤ _ := by rw [one_mul]; exact h2
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro f hf
        rw [mem_filter] at hf
        obtain ⟨hf1, hf2⟩ := hf
        rw [mem_Icc] at hf1 ⊢
        exact ⟨hf1.1, Nat.le_floor hf2⟩
      · intro f _ _
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  -- Step 2: swap
  have step2 : ∑ f ∈ Icc 2 ⌊log x ^ r⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ l ∈ Icc 1 L, ‖Sl l f χ‖ =
      ∑ l ∈ Icc 1 L, ∑ f ∈ Icc 2 ⌊log x ^ r⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖Sl l f χ‖ := by
    rw [Finset.sum_congr rfl (fun f _ => Finset.sum_comm)]
    exact Finset.sum_comm
  -- Step 3: per l
  have hLx : (L : ℝ) ≤ x := by
    have h1 : (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
    refine h1.trans ?_
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have step3 : ∀ l ∈ Icc 1 L, ∑ f ∈ Icc 2 ⌊log x ^ r⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖Sl l f χ‖ ≤ KA * (x ^ θ / l) / (ε * t) ^ (A + 2) := by
    intro l hl
    rw [mem_Icc] at hl
    have hlpos : (0 : ℝ) < l := by exact_mod_cast hl.1
    have hlL : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      (Nat.cast_le.2 hl.2).trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
    obtain ⟨c1, c2, c3, c4, c5⟩ := hx1' x hx l hl.1 hlL
    have hpos : 0 < x / l := div_pos hxpos hlpos
    have hYZ : ∀ f χ, 0 ≤ H f χ / l ∧ H f χ / l ≤ x ^ θ / l ∧ (x / l) / 2 < Z f χ / l ∧
        Z f χ / l ≤ x / l := by
      intro f χ
      obtain ⟨_, _, h0, h1, h2, h3⟩ := hMHZ f χ
      refine ⟨div_nonneg h0 hlpos.le, div_le_div_of_nonneg_right h1 hlpos.le, ?_,
        div_le_div_of_nonneg_right h3 hlpos.le⟩
      rw [div_right_comm]
      exact div_lt_div_of_pos_right h2 hlpos
    have hA' := hX0 (x / l) c1 (x ^ θ / l) c2 c3 (fun f χ => H f χ / l) (fun f χ => Z f χ / l) hYZ
    have hlogpos : 0 < log (x / l) := lt_of_lt_of_le (by positivity) c5
    have hden : (ε * t) ^ (A + 2) ≤ log (x / l) ^ (A + 2) :=
      Real.rpow_le_rpow (by positivity) c5 (by linarith)
    have hnum : 0 ≤ KA * (x ^ θ / l) := by positivity
    have hfin : KA * (x ^ θ / l) / log (x / l) ^ (A + 2) ≤ KA * (x ^ θ / l) / (ε * t) ^ (A + 2) :=
      div_le_div_of_nonneg_left hnum (by positivity) hden
    refine le_trans ?_ (hA'.trans hfin)
    have hsub : Icc 2 ⌊log x ^ r⌋₊ ⊆ Icc 2 ⌊log (x / l) ^ (r + 1)⌋₊ := by
      apply Icc_subset_Icc_right
      exact Nat.floor_le_floor c4
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ =>
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    refine le_of_eq (Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun χ _ => ?_)))
    rw [hSl, wu25_sl_eq (Z f χ) (H f χ) l hl.1]
  -- Step 4: sum over l
  have hE : (ε * t) ^ (A + 2) = ε ^ (A + 2) * (t ^ (A + 1) * t) := by
    rw [Real.mul_rpow hε.le htpos.le, show A + 2 = (A + 1) + 1 by ring, Real.rpow_add_one htpos.ne']
  have hlogL : Real.log L ≤ t := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp; linarith
    · exact Real.log_le_log (by exact_mod_cast h0) hLx
  set D : ℝ := KA * x ^ θ / (ε * t) ^ (A + 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hsum : ∑ l ∈ Icc 1 L, KA * (x ^ θ / l) / (ε * t) ^ (A + 2) = D * ∑ l ∈ Icc 1 L, (1 : ℝ) / (l : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hD]; ring
  have hfinal : ∑ l ∈ Icc 1 L, KA * (x ^ θ / l) / (ε * t) ^ (A + 2) ≤ C * x ^ θ / t ^ (A + 1) := by
    rw [hsum]
    have h1 := wu25_harm L
    have h2 : D * ∑ l ∈ Icc 1 L, (1 : ℝ) / (l : ℝ) ≤ D * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hD0
    refine h2.trans (le_of_eq ?_)
    rw [hD, hC, hE]
    have : t ^ (A + 1) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
    have : ε ^ (A + 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    field_simp
  have hnn : 0 ≤ x ^ θ / t ^ (A + 1) := by positivity
  calc _ = ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) * Sl l f χ‖ := by
        simp only [hSl]
        rfl
    _ ≤ ∑ f ∈ Icc 2 ⌊log x ^ r⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ l ∈ Icc 1 L, ‖Sl l f χ‖ := step1
    _ = _ := step2
    _ ≤ ∑ l ∈ Icc 1 L, KA * (x ^ θ / l) / (ε * t) ^ (A + 2) := Finset.sum_le_sum step3
    _ ≤ C * x ^ θ / t ^ (A + 1) := hfinal
    _ ≤ (C + 1) * x ^ θ / t ^ (A + 1) := by
        have : (C + 1) * x ^ θ / t ^ (A + 1) = C * x ^ θ / t ^ (A + 1) + x ^ θ / t ^ (A + 1) := by ring
        rw [this]; linarith

#print axioms wu_R2_small_unrestricted_of_lemma25

end LeanLab.Cai2002
