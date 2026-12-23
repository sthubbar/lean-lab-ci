import LeanLab.GoldbachAverage.BSPDecomp82
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

/-!
P0050 pages 4 and 5, the primorial progression argument for large G values.
The progression estimate and the finite averaging are separate OPEN leaves.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp287c
open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 8000000

/-- The von Mangoldt mass in one residue class in the window x less than n at most two x.
P0050 page 5, the character window before the display defining S. -/
def progressionMass (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc x (2 * x)).filter (fun n => n % q = a), Λ n

/-- The finite primorial construction on P0050 page 5.
The prime premise is explicit in the scope of the divisor equivalence. -/
theorem finite_primorial (h : ℝ) (q₁ : ℕ) :
  ∃ q : ℕ, q > 0 ∧ (∀ p : ℕ, Nat.Prime p → (p ∣ q ↔ p < h ∧ p ≠ q₁)) := by
  let S := (range ⌈h⌉₊).filter (fun p => Nat.Prime p ∧ p ≠ q₁)
  refine ⟨∏ p ∈ S, p, Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos), ?_⟩
  intro p hp
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r, hr, hpr⟩
    obtain ⟨hrange, hrprime, hrne⟩ := mem_filter.mp hr
    have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrprime).mp hpr
    subst r
    exact ⟨Nat.lt_ceil.mp (mem_range.mp hrange), hrne⟩
  · rintro ⟨hph, hpne⟩
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hph), hp, hpne⟩, dvd_rfl⟩

/-- A source encoding check for the old primorial_exists declaration.
At h zero and excluded index zero its unparenthesized implication makes it false.
This is a Lean statement mismatch, not an assertion that the paper is wrong. -/
theorem old_primorial_zero_impossible :
    ¬ ∃ q : ℕ, q > 0 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ q ↔ (p : ℝ) < 0 ∧ p ≠ 0) := by
  rintro ⟨q, _, hq⟩
  have hzero := (hq 0).mp (fun hp => (Nat.not_prime_zero hp).elim)
  norm_num at hzero

private lemma zero_free_real_weaken_m8v3q {cR cR' c : ℝ}
    (hc : 0 < c) (hcc : c ≤ cR)
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - cR / Real.log (LeanLab.PNTPort.DirichletZF.Bt N ρ.im) ∨
        (1 - cR / Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0) ≤ ρ.re ∧
          |ρ.im| ≤ cR' / Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0) ∧
          χ ^ 2 = 1 ∧ ρ.im = 0)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt N ρ.im) ∨
        (1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0) ≤ ρ.re ∧
          |ρ.im| ≤ cR' / Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0) ∧
          ρ.im = 0) := by
  intro N _ χ hχ ρ hρ
  have hLp : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt N ρ.im) :=
    lt_of_lt_of_le zero_lt_one (LeanLab.PNTPort.DirichletZF.one_le_log_Bt ρ.im)
  have hL0 : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0) :=
    lt_of_lt_of_le zero_lt_one (LeanLab.PNTPort.DirichletZF.one_le_log_Bt 0)
  rcases h N χ hχ ρ hρ with hleft | ⟨hb, hg, hsq, him⟩
  · left
    have hle : c / Real.log (LeanLab.PNTPort.DirichletZF.Bt N ρ.im) ≤
        cR / Real.log (LeanLab.PNTPort.DirichletZF.Bt N ρ.im) :=
      div_le_div_of_nonneg_right hcc hLp.le
    linarith
  · by_cases hc' : ρ.re ≤ 1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt N 0)
    · left
      have him' : ρ.im = 0 := him
      simpa [him'] using hc'
    · right
      push_neg at hc'
      refine ⟨le_of_lt hc', hg, him⟩

set_option maxHeartbeats 4000000 in
private theorem psiChi_no_exceptional_bound_m8v3q (c0 : ℝ) (hc0 : 0 < c0) :
    ∃ K c U0 : ℝ, 0 < K ∧ 0 < c ∧ 0 < U0 ∧
    ∀ (q : ℕ) [NeZero q] (H : ℕ) (X : ℝ),
      2 ≤ H → 4 ≤ X →
      (q : ℝ) ≤ (4 : ℝ) ^ H →
      (H : ℝ) * Real.log 4 ≤ Real.sqrt (Real.log X) →
      U0 ≤ Real.sqrt (Real.log X) →
      (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
          ρ.re ≤ 1 - c0 / Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im)) →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖LeanLab.PNTPort.BV.psiChi X χ‖ ≤
          K * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨ν, hνCont, hνnonneg, hνsupp, hνmassIci⟩ := SmoothExistence
  have hν1 : ContDiff ℝ 1 ν := hνCont.of_le (by simp)
  have hνpos : ∀ x > 0, 0 ≤ ν x := fun x _ => hνnonneg x
  have hνs : ν.support ⊆ Set.Icc (1 / 2 : ℝ) 2 := hνsupp
  have hνm' : ∫ x in Set.Ioi (0 : ℝ), ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  obtain ⟨κ, K, A, C, hκ, hK, hA, hC, hsm⟩ :=
    LeanLab.PNTPort.PsiChi.smoothed_psiChi_bound hν1 hνpos hνs hνm' c0 hc0
  obtain ⟨cP, hcP, KP, hP⟩ := LeanLab.PNTPort.psi_explicit_strong
  have hKP : 0 ≤ KP := LeanLab.PNTPort.PsiChi.KP_nonneg hP
  set Lam : ℝ := 5 with hLam
  have hLampos : 0 < Lam := by rw [hLam]; norm_num
  set a : ℝ := min (κ / (4 * Lam)) (1 / 24) with ha_def
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha24 : a ≤ 1 / 24 := min_le_right _ _
  have haκ : a ≤ κ / (4 * Lam) := min_le_left _ _
  set cF : ℝ := min a (cP / 2) with hcFdef
  have hcF : 0 < cF := lt_min ha (by positivity)
  have hcFa : cF ≤ a := min_le_left _ _
  have hcFP : cF ≤ cP / 2 := min_le_right _ _
  set Kbig : ℝ := 3 + 3 * KP + C * Real.exp 1 / Real.pi * (32 + A) +
    4 * C * K * Lam ^ 2 / a ^ 2 +
    3 * Real.exp 1 * C * K * Lam ^ 2 / (Real.pi * a ^ 2) with hKbig
  have hKbigpos : 0 < Kbig := by
    have hA0 : (0 : ℝ) ≤ A := by linarith
    rw [hKbig]; positivity
  set U0 : ℝ := max (max (1 / (2 * a)) 1) (Real.log (24 * LeanLab.PNTPort.DirichletZF.Z))
    with hU0def
  have hU0pos : 0 < U0 := by
    rw [hU0def]
    have h1 : (1 : ℝ) ≤ max (max (1 / (2 * a)) 1)
        (Real.log (24 * LeanLab.PNTPort.DirichletZF.Z)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  refine ⟨Kbig, cF, U0, hKbigpos, hcF, hU0pos, ?_⟩
  intro q _ H X hH hX4 hq4 huH huU0 hno χ hχ
  have hx0 : 0 < X := by linarith
  have hlx : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set u := Real.sqrt (Real.log X) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : Real.log X = u ^ 2 := (Real.sq_sqrt hlx).symm
  have hu1 : 1 ≤ u := by
    have hUge : (1 : ℝ) ≤ U0 := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  set T := Real.exp u with hTdef
  have hT1 : 1 ≤ T := Real.one_le_exp hu0
  set ε := Real.exp (-(2 * a) * u) with hεdef
  have hεpos : 0 < ε := Real.exp_pos _
  have hε2 : ε ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ 2 * a * u := by
      have hle : 1 / (2 * a) ≤ u := by
        have hUle : (1 / (2 * a)) ≤ U0 :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      rw [div_le_iff₀ (by positivity)] at hle
      linarith
    have h2 : ε ≤ Real.exp (-1) := by
      rw [hεdef]; apply Real.exp_le_exp.mpr; nlinarith
    have he : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    linarith
  have hε1 : ε < 1 := by linarith
  set LT := Real.log (LeanLab.PNTPort.DirichletZF.Bt q T) with hLTdef
  have hLTge : u ≤ LT := LeanLab.PNTPort.PsiChi.log_Bt_exp_ge u
  have hLTle : LT ≤ Lam * u := by
    rw [hLam]
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hqle : Real.log (q : ℝ) ≤ u := by
      have h := Real.log_le_log hqpos hq4
      rw [Real.log_pow] at h
      exact h.trans huH
    have hTpos : 0 < T := Real.exp_pos u
    have hlogT3 : Real.log (T + 3) ≤ u + Real.log 4 := by
      have hpos : 0 < T + 3 := by linarith
      have hle : T + 3 ≤ 4 * T := by nlinarith [hT1]
      have h := Real.log_le_log hpos hle
      rw [Real.log_mul (by norm_num) (ne_of_gt hTpos), Real.log_exp] at h
      linarith
    have hlog2Z : Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) ≤ u := by
      have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
      have hZpos := LeanLab.PNTPort.DirichletZF.Z_pos
      have h24 : 2 * LeanLab.PNTPort.DirichletZF.Z ≤
          24 * LeanLab.PNTPort.DirichletZF.Z := by nlinarith
      have hpos : 0 < 2 * LeanLab.PNTPort.DirichletZF.Z := by positivity
      have h := Real.log_le_log hpos h24
      have hUlog : Real.log (24 * LeanLab.PNTPort.DirichletZF.Z) ≤ u :=
        le_trans (le_max_right _ _) huU0
      exact h.trans hUlog
    have hlog4u : Real.log 4 ≤ u := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
      have hprod := mul_le_mul_of_nonneg_right hH1 h4
      have h1 : Real.log 4 ≤ (H : ℝ) * Real.log 4 := by simpa using hprod
      linarith
    have hBt_eq : LeanLab.PNTPort.DirichletZF.Bt q T =
        (2 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ) * (T + 3) := by
      unfold LeanLab.PNTPort.DirichletZF.Bt
      rw [abs_of_pos hTpos]; ring
    have hlogTpos : 0 < T + 3 := by linarith
    have hLTeq : LT = Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) +
        Real.log (q : ℝ) + Real.log (T + 3) := by
      have hZpos : 0 < LeanLab.PNTPort.DirichletZF.Z :=
        LeanLab.PNTPort.DirichletZF.Z_pos
      have h2Zpos : 0 < 2 * LeanLab.PNTPort.DirichletZF.Z := by positivity
      calc LT = Real.log (LeanLab.PNTPort.DirichletZF.Bt q T) := by rw [hLTdef]
        _ = Real.log ((2 * LeanLab.PNTPort.DirichletZF.Z) *
              (q : ℝ) * (T + 3)) := by rw [hBt_eq]
        _ = Real.log ((2 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ)) +
              Real.log (T + 3) := by
            rw [Real.log_mul (by positivity) hlogTpos.ne']
        _ = (Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) + Real.log (q : ℝ)) +
              Real.log (T + 3) := by
            rw [Real.log_mul h2Zpos.ne' hqpos.ne']
        _ = Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) +
              Real.log (q : ℝ) + Real.log (T + 3) := by ring
    linarith
  have hLTpos : 0 < LT := by linarith
  have hfar : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - c0 / Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im) ∨
      ρ.re ≤ 1 - 2 * κ / LT :=
    fun ρ hρ => Or.inl (hno χ hχ ρ hρ)
  have hS := hsm q χ hχ X ε T (by linarith) hεpos hε1 hT1 hfar
  have hUn := LeanLab.PNTPort.PsiChi.unsmooth_le hνpos hνs hνm' χ hx0 hεpos hε1
  have hW := LeanLab.PNTPort.PsiChi.psi_window hcP hP hX4 hεpos hε2
  have hεinv : C / (2 * Real.pi * ε) = C / (2 * Real.pi) * Real.exp (2 * a * u) := by
    rw [hεdef, div_mul_eq_div_div, div_eq_mul_inv (C / (2 * Real.pi)), ← Real.exp_neg]
    ring_nf
  have p1 : C / (2 * Real.pi * ε) * (2 * Real.exp 1 * (Real.log X + A) * X / T) ≤
      C * Real.exp 1 / Real.pi * (32 + A) * X * Real.exp (-cF * u) := by
    rw [hεinv, hu2, hTdef]
    exact LeanLab.PNTPort.PsiChi.piece1 hC hA ha24 hu0 hx0 hcFa hcF
  have hLT2 : LT ^ 2 ≤ Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u) := by
    have h1 : LT ^ 2 ≤ (Lam * u) ^ 2 := by gcongr
    have h2 := LeanLab.PNTPort.PsiChi.sq_le_exp ha hu0
    calc LT ^ 2 ≤ Lam ^ 2 * u ^ 2 := by rw [← mul_pow]; exact h1
      _ ≤ Lam ^ 2 * (2 / a ^ 2 * Real.exp (a * u)) := by gcongr
      _ = _ := by ring
  have hk : 4 * a * u ≤ κ * u ^ 2 / LT := by
    rw [le_div_iff₀ hLTpos]
    have h4 : 4 * a * Lam ≤ κ := by
      have := haκ; rw [le_div_iff₀ (by positivity)] at this; linarith
    have h5 : LT * (4 * a * u) ≤ (Lam * u) * (4 * a * u) :=
      mul_le_mul_of_nonneg_right hLTle (by positivity)
    have h6 : (Lam * u) * (4 * a * u) = (4 * a * Lam) * u ^ 2 := by ring
    have h7 : (4 * a * Lam) * u ^ 2 ≤ κ * u ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  have p2 : C / (2 * Real.pi * ε) * (4 * Real.pi * (K * LT ^ 2) * X ^ (1 - κ / LT)) ≤
      4 * C * K * Lam ^ 2 / a ^ 2 * X * Real.exp (-cF * u) := by
    rw [hεinv]
    have hrp : X ^ (1 - κ / LT) = X * Real.exp (-(κ * u ^ 2 / LT)) := by
      rw [Real.rpow_def_of_pos hx0, mul_sub, mul_one, Real.exp_sub, Real.exp_log hx0, hu2,
        Real.exp_neg]
      ring_nf
    rw [hrp]; exact LeanLab.PNTPort.PsiChi.piece2 hC hK ha hu0 hx0 hcFa hLT2 hk
  have p3 : C / (2 * Real.pi * ε) * (3 * Real.exp 1 * (K * LT ^ 2) * X / T ^ 2) ≤
      3 * Real.exp 1 * C * K * Lam ^ 2 / (Real.pi * a ^ 2) * X * Real.exp (-cF * u) := by
    rw [hεinv, hTdef]
    exact LeanLab.PNTPort.PsiChi.piece3 hC hK ha ha24 hu0 hx0 hcFa hLT2
  have p4 : 3 * ε * X ≤ 3 * X * Real.exp (-cF * u) := by
    have hεE : ε ≤ Real.exp (-cF * u) := by
      rw [hεdef]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcFa hu0
      have : 0 ≤ a * u := by positivity
      linarith
    have h := mul_le_mul_of_nonneg_left hεE (by positivity : (0 : ℝ) ≤ 3 * X)
    linarith
  have p5 : 3 * KP * X * Real.exp (-(cP / 2) * u) ≤
      3 * KP * X * Real.exp (-cF * u) := by
    have hPE : Real.exp (-(cP / 2) * u) ≤ Real.exp (-cF * u) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcFP hu0
      have : 0 ≤ cP / 2 * u := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hPE (by positivity)
  have htri : ‖LeanLab.PNTPort.BV.psiChi X χ‖ ≤
      ‖LeanLab.PNTPort.BV.psiChi X χ -
        ∑' n : ℕ, χ (n : ZMod q) * ArithmeticFunction.vonMangoldt n *
          Smooth1 ν ε (n / X)‖ +
      ‖∑' n : ℕ, χ (n : ZMod q) * ArithmeticFunction.vonMangoldt n *
          Smooth1 ν ε (n / X)‖ :=
    norm_le_norm_sub_add _ _
  have hS' := hS
  rw [← hLTdef] at hS'
  rw [mul_add, mul_add] at hS'
  have hSb : ‖∑' n : ℕ, χ (n : ZMod q) * ArithmeticFunction.vonMangoldt n *
        Smooth1 ν ε (n / X)‖ ≤
      C * Real.exp 1 / Real.pi * (32 + A) * X * Real.exp (-cF * u) +
        4 * C * K * Lam ^ 2 / a ^ 2 * X * Real.exp (-cF * u) +
        3 * Real.exp 1 * C * K * Lam ^ 2 / (Real.pi * a ^ 2) * X * Real.exp (-cF * u) := by
    refine hS'.trans ?_
    exact add_le_add (add_le_add p1 p2) p3
  have hUb : ‖LeanLab.PNTPort.BV.psiChi X χ -
        ∑' n : ℕ, χ (n : ZMod q) * ArithmeticFunction.vonMangoldt n *
          Smooth1 ν ε (n / X)‖ ≤
      3 * X * Real.exp (-cF * u) + 3 * KP * X * Real.exp (-cF * u) := by
    refine hUn.trans (hW.trans ?_)
    exact add_le_add p4 p5
  calc ‖LeanLab.PNTPort.BV.psiChi X χ‖ ≤
        (3 * X * Real.exp (-cF * u) + 3 * KP * X * Real.exp (-cF * u)) +
        (C * Real.exp 1 / Real.pi * (32 + A) * X * Real.exp (-cF * u) +
          4 * C * K * Lam ^ 2 / a ^ 2 * X * Real.exp (-cF * u) +
          3 * Real.exp 1 * C * K * Lam ^ 2 / (Real.pi * a ^ 2) * X * Real.exp (-cF * u)) :=
      htri.trans (add_le_add hUb hSb)
    _ = Kbig * X * Real.exp (-cF * u) := by rw [hKbig]; ring
    _ = Kbig * X * Real.exp (-cF * Real.sqrt (Real.log X)) := by rw [hudef]

private lemma psiChi_one_error_m8v3q {q : ℕ} [NeZero q] {X : ℝ} (hX : 1 ≤ X) :
    ‖LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - X‖ ≤
      |Chebyshev.psi X - X| + LeanLab.PNTPort.BV.psiBad X q := by
  have h1 := LeanLab.PNTPort.BV.norm_psiChi_one_sub (q := q) X
  have hsplit : LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - X =
      (LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - Chebyshev.psi X) +
        ((Chebyshev.psi X - X : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖((Chebyshev.psi X - X : ℝ) : ℂ)‖ = |Chebyshev.psi X - X| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h2]
  calc ‖LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - Chebyshev.psi X‖ +
        |Chebyshev.psi X - X| ≤ LeanLab.PNTPort.BV.psiBad X q + |Chebyshev.psi X - X| :=
        add_le_add h1 le_rfl
    _ = |Chebyshev.psi X - X| + LeanLab.PNTPort.BV.psiBad X q := add_comm _ _

private lemma prod_prime_ratio_ge_log_m8v3q {H : ℕ} (hH : 2 ≤ H) :
    Real.log (H : ℝ) ≤
      ∏ p ∈ (range H).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  let S : Finset ℕ := (range H).filter Nat.Prime
  have hH1 : 1 ≤ H := by omega
  have hfac : ∀ p ∈ S, (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) ≤
      (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hppos : (0 : ℝ) < p := by linarith
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)
    have hnonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hgeom := geom_sum_mul_neg ((p : ℝ)⁻¹) H
    have h1 : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by linarith
    have hpownonneg : 0 ≤ ((p : ℝ)⁻¹) ^ H := pow_nonneg hnonneg H
    have hsum_le : (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) * (1 - (p : ℝ)⁻¹) ≤ 1 := by
      rw [hgeom]; linarith
    have hsum : (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
      rw [le_div_iff₀ h1]; exact hsum_le
    convert hsum using 1
    have h1ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hppos.ne', h1ne]
  have hprod_le : ∏ p ∈ S, (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) ≤
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact Finset.sum_nonneg fun e he =>
        pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) e
    · intro p hp
      exact hfac p hp
  let T : Finset (∀ p, p ∈ S → ℕ) := S.pi (fun _ : ℕ => Finset.range H)
  let Φ : ℕ → (∀ p, p ∈ S → ℕ) := fun n p _ => padicValNat p n
  let F : (∀ p, p ∈ S → ℕ) → ℝ :=
    fun f => ∏ x ∈ S.attach, ((x.1 : ℝ)⁻¹) ^ (f x.1 x.2)
  have hΦ_mem : ∀ n ∈ Finset.Icc 1 (H - 1), Φ n ∈ T := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hpS
    rw [Finset.mem_range]
    have hpP : p.Prime := (Finset.mem_filter.mp hpS).2
    have hp2 : 2 ≤ p := hpP.two_le
    have hnI := Finset.mem_Icc.mp hn
    have hn_pos : 0 < n := by omega
    have hn_lt : n < H := by omega
    by_contra hge
    push_neg at hge
    have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
    have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn_pos hdvd
    have hpow2 : 2 ^ padicValNat p n ≤ p ^ padicValNat p n :=
      Nat.pow_le_pow_left hp2 _
    have hpowH : 2 ^ H ≤ 2 ^ padicValNat p n :=
      Nat.pow_le_pow_right (by norm_num) hge
    have hHlt : H < 2 ^ H := Nat.lt_two_pow_self
    omega
  have hterm : ∀ n ∈ Finset.Icc 1 (H - 1), F (Φ n) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    have hn_ne : n ≠ 0 := by omega
    have hn_lt : n < H := by omega
    have hprod_nat := Nat.prod_pow_prime_padicValNat n hn_ne H hn_lt
    have hcast : (n : ℝ) = ∏ p ∈ S, (p : ℝ) ^ padicValNat p n := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hprod_nat
      simpa [S, Nat.cast_prod, Nat.cast_pow] using this.symm
    calc F (Φ n) = ∏ p ∈ S, ((p : ℝ)⁻¹) ^ padicValNat p n := by
          dsimp [F, Φ]
          rw [Finset.prod_attach S (fun p => ((p : ℝ)⁻¹) ^ padicValNat p n)]
      _ = (∏ p ∈ S, (p : ℝ) ^ padicValNat p n)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          apply Finset.prod_congr rfl
          intro p hp
          rw [inv_pow]
      _ = (1 : ℝ) / (n : ℝ) := by
          rw [← hcast, one_div]
  have hinj : Set.InjOn Φ (Finset.Icc 1 (H - 1)) := by
    intro n hn m hm hEq
    have hnI := Finset.mem_Icc.mp hn
    have hmI := Finset.mem_Icc.mp hm
    have hpadeq : ∀ p ∈ S, padicValNat p n = padicValNat p m := by
      intro p hp
      have := congrFun (congrFun hEq p) hp
      simpa [Φ] using this
    have hnprod := Nat.prod_pow_prime_padicValNat n (by omega) H (by omega)
    have hmprod := Nat.prod_pow_prime_padicValNat m (by omega) H (by omega)
    calc n = ∏ p ∈ S, p ^ padicValNat p n := by simpa [S] using hnprod.symm
      _ = ∏ p ∈ S, p ^ padicValNat p m := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [hpadeq p hp]
      _ = m := by simpa [S] using hmprod
  have hsub_image : (Finset.Icc 1 (H - 1)).image Φ ⊆ T := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨n, hn, rfl⟩ := hf
    exact hΦ_mem n hn
  have hF_nonneg : ∀ f ∈ T, 0 ≤ F f := by
    intro f hf
    apply Finset.prod_nonneg
    intro x hx
    exact pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg x.1)) _
  have hsum_le_prod : (∑ n ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ S, (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) := by
    calc (∑ n ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (n : ℝ))
        = ∑ f ∈ (Finset.Icc 1 (H - 1)).image Φ, F f := by
          symm
          have him := Finset.sum_image (s := Finset.Icc 1 (H - 1)) (g := Φ) (f := F)
            (fun n hn m hm h => hinj hn hm h)
          rw [him]
          apply Finset.sum_congr rfl
          intro n hn
          exact hterm n hn
      _ ≤ ∑ f ∈ T, F f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_image (fun f hfT hfnot => hF_nonneg f hfT)
      _ = ∏ p ∈ S, (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) := by
          exact (Finset.prod_sum S (fun _ : ℕ => Finset.range H)
            (fun p e => ((p : ℝ)⁻¹) ^ e)).symm
  have hlog_le_harm : Real.log (H : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (n : ℝ) := by
    have h := log_add_one_le_harmonic (H - 1)
    have hHsub : (H - 1) + 1 = H := Nat.sub_add_cancel hH1
    have hharm : (harmonic (H - 1) : ℝ) =
        ∑ n ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (n : ℝ) := by
      have hq := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_eq_sum_Icc (n := H - 1))
      simpa [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hq
    rw [← hharm]
    simpa [hHsub] using h
  calc Real.log (H : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (n : ℝ) := hlog_le_harm
    _ ≤ ∏ p ∈ S, (∑ e ∈ Finset.range H, ((p : ℝ)⁻¹) ^ e) := hsum_le_prod
    _ ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := hprod_le
    _ = ∏ p ∈ (range H).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := rfl

private lemma totient_ratio_prod_m8v3q {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at ht
  have hp : 0 < ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hi := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hall : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    calc _ = (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
          rw [ht]
          field_simp [hn0, hp.ne']
      _ = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := (Finset.prod_inv_distrib _).symm
      _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          have hp0 : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          have hf : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by
            field_simp [hp0.ne']
          rw [hf, inv_div]
  exact hall

private lemma progressionMass_eq_psi_diff_m8v3q {x q a : ℕ} (hx : 1 ≤ x) (ha : a < q) :
    progressionMass x q a =
      LeanLab.HeathBrown1985.psi ((2 * x : ℕ) : ℝ) q a -
        LeanLab.HeathBrown1985.psi (x : ℝ) q a := by
  classical
  have ha_mod : a % q = a := Nat.mod_eq_of_lt ha
  have hpsi1 : LeanLab.HeathBrown1985.psi (x : ℝ) q a =
      ∑ n ∈ (Icc 1 x).filter (fun n => n % q = a), ArithmeticFunction.vonMangoldt n := by
    unfold LeanLab.HeathBrown1985.psi
    have hfloor : ⌊(x : ℝ)⌋₊ = x := Nat.floor_natCast x
    rw [hfloor]
    congr 1
    ext n
    simp [ha_mod]
  have hpsi2 : LeanLab.HeathBrown1985.psi (((2 * x : ℕ) : ℝ)) q a =
      ∑ n ∈ (Icc 1 (2 * x)).filter (fun n => n % q = a),
        ArithmeticFunction.vonMangoldt n := by
    unfold LeanLab.HeathBrown1985.psi
    have hfloor : ⌊(((2 * x : ℕ) : ℝ))⌋₊ = 2 * x := Nat.floor_natCast (2 * x)
    rw [hfloor]
    congr 1
    ext n
    simp [ha_mod]
  rw [progressionMass, hpsi1, hpsi2]
  have hsplit : (Icc 1 (2 * x)).filter (fun n => n % q = a) =
      (Icc 1 x).filter (fun n => n % q = a) ∪
        (Ioc x (2 * x)).filter (fun n => n % q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hmod⟩
      by_cases hle : n ≤ x
      · exact Or.inl ⟨⟨hn1, hle⟩, hmod⟩
      · exact Or.inr ⟨⟨by omega, hn2⟩, hmod⟩
    · rintro (⟨⟨hn1, hn2⟩, hmod⟩ | ⟨⟨hn1, hn2⟩, hmod⟩)
      · exact ⟨⟨hn1, by omega⟩, hmod⟩
      · exact ⟨⟨by omega, hn2⟩, hmod⟩
  have hdisj : Disjoint ((Icc 1 x).filter (fun n => n % q = a))
      ((Ioc x (2 * x)).filter (fun n => n % q = a)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-- LEAF. P0050 pages 4 and 5, Gallagher Theorem 7 and the primorial construction.
The exceptional prime is omitted from q. Mertens gives q over phi q of log log size.
Choose x a fixed sufficiently large power of q so the character estimate applies.
The window estimate is weakened to one half of its main term. -/
theorem primorial_progression_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ x q : ℕ,
      B ≤ x ∧ 2 ≤ x ∧ 0 < q ∧ q ≤ x ∧
      c * Real.log (Real.log (4 * (x : ℝ))) ≤ (q : ℝ) / Nat.totient q ∧
      ∀ a : ℕ, a < q → Nat.Coprime a q →
        (x : ℝ) / (2 * Nat.totient q) ≤ progressionMass x q a := by
  classical
  obtain ⟨cR, cR', hcR, hcR', hzfR⟩ :=
    LeanLab.PNTPort.DirichletZF.zero_free_region_real
  obtain ⟨c5, hc5, hc5le, hone⟩ :=
    LeanLab.PNTPort.DirichletZF.one_exceptional
  let cInit : ℝ := min cR (c5 / 2)
  have hcInit_pos : 0 < cInit := lt_min hcR (by linarith)
  have hcInit_le_R : cInit ≤ cR := min_le_left _ _
  have hcInit_le_c5 : cInit ≤ c5 := by
    have := min_le_right cR (c5 / 2); linarith
  let cUse : ℝ := min cR (cInit / 2)
  have hcUse_pos : 0 < cUse := lt_min hcR (by linarith)
  have hcUse_le_R : cUse ≤ cR := min_le_left _ _
  have hcUse_le_half : cUse ≤ cInit / 2 := min_le_right _ _
  have hzInit := zero_free_real_weaken_m8v3q hcInit_pos hcInit_le_R
    (fun N _ χ hχ ρ hρ => (hzfR N χ hχ).1 ρ hρ)
  have hzUse := zero_free_real_weaken_m8v3q hcUse_pos hcUse_le_R
    (fun N _ χ hχ ρ hρ => (hzfR N χ hχ).1 ρ hρ)
  obtain ⟨Kan, can, U0an, hKan, hcan, hU0an, hpsiB⟩ :=
    psiChi_no_exceptional_bound_m8v3q cUse hcUse_pos
  obtain ⟨cP, hcP, KP, hP⟩ := LeanLab.PNTPort.psi_explicit_strong
  have hKP : 0 ≤ KP := LeanLab.PNTPort.PsiChi.KP_nonneg hP
  let A0 : ℝ := max (max (1 : ℝ) U0an) (max (Real.log 4) 100)
  let B0 : ℝ := max ((Real.log 4 + Real.log (16 * Kan + 16)) / can)
    (Real.log (32 * KP + 32) / cP)
  let R : ℝ := max A0 B0
  have hA0_le : A0 ≤ R := le_max_left _ _
  have hB0_le : B0 ≤ R := le_max_right _ _
  have hR1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ A0 := by
      apply le_trans (le_max_left _ _)
      exact le_max_left _ _
    exact le_trans this hA0_le
  have hR100 : (100 : ℝ) ≤ R := by
    have : (100 : ℝ) ≤ A0 := le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans this hA0_le
  have hRU0 : U0an ≤ R := by
    have : U0an ≤ A0 := le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans this hA0_le
  have hRlog4 : Real.log 4 ≤ R := by
    have : Real.log 4 ≤ A0 := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans this hA0_le
  have hRan : Real.log 4 + Real.log (16 * Kan + 16) ≤ can * R := by
    have hle : (Real.log 4 + Real.log (16 * Kan + 16)) / can ≤ R :=
      le_trans (le_max_left _ _) hB0_le
    rw [div_le_iff₀ hcan] at hle
    linarith
  have hRprin : Real.log (32 * KP + 32) ≤ cP * R := by
    have hle : Real.log (32 * KP + 32) / cP ≤ R :=
      le_trans (le_max_right _ _) hB0_le
    rw [div_le_iff₀ hcP] at hle
    linarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨(1 : ℝ) / 8, by norm_num, ?_⟩
  intro B
  let H : ℕ := B + 100 + Nat.ceil (2 * R ^ 2)
  have hH100 : 100 ≤ H := by dsimp [H]; omega
  have hH2 : 2 ≤ H := by omega
  have hH1 : 1 ≤ H := by omega
  have hH_HB : B ≤ H := by dsimp [H]; omega
  have hHceil : Nat.ceil (2 * R ^ 2) ≤ H := by dsimp [H]; omega
  have hHR2 : 2 * R ^ 2 ≤ (H : ℝ) := by
    have h1 := Nat.le_ceil (2 * R ^ 2)
    have h2 : (Nat.ceil (2 * R ^ 2) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHceil
    linarith
  let t : ℝ := R ^ 2 * (H : ℝ) ^ 2
  have htR : (0 : ℝ) < t := by
    dsimp [t]
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hR2pos : (0 : ℝ) < R ^ 2 := pow_pos hRpos 2
    have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := pow_pos hHpos 2
    exact mul_pos hR2pos hH2pos
  have ht_H : (H : ℝ) ≤ t := by
    dsimp [t]
    have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    have hHle_sq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hprod : (H : ℝ) ^ 2 ≤ R ^ 2 * (H : ℝ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hR2 (sq_nonneg (H : ℝ))
    calc (H : ℝ) ≤ (H : ℝ) ^ 2 := hHle_sq
      _ ≤ R ^ 2 * (H : ℝ) ^ 2 := hprod
      _ = t := by dsimp [t]
  let x : ℕ := Nat.ceil (Real.exp t)
  have hx_exp_le : Real.exp t ≤ (x : ℝ) := Nat.le_ceil (Real.exp t)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have := Real.exp_pos t
    linarith
  have hxB : B ≤ x := by
    have h1 := Real.add_one_le_exp t
    have h2 : (x : ℝ) ≥ t + 1 := by linarith [hx_exp_le]
    have h3 : (B : ℝ) ≤ (x : ℝ) := by
      have hBt : (B : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_HB
      linarith [ht_H]
    exact_mod_cast h3
  have hx4 : 4 ≤ x := by
    have h1 : (4 : ℝ) ≤ (x : ℝ) := by
      have := Real.add_one_le_exp t
      have ht4 : (3 : ℝ) ≤ t := by
        have hH100R : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH100
        have hHsq : (3 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
        have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
        have hprod : (3 : ℝ) ≤ R ^ 2 * (H : ℝ) ^ 2 := by
          calc (3 : ℝ) ≤ (H : ℝ) ^ 2 := hHsq
            _ = 1 * (H : ℝ) ^ 2 := (one_mul _).symm
            _ ≤ R ^ 2 * (H : ℝ) ^ 2 := by
                exact mul_le_mul_of_nonneg_right hR2 (by positivity)
        dsimp [t]
        exact hprod
      linarith [hx_exp_le]
    exact_mod_cast h1
  have hx2 : 2 ≤ x := by omega
  have hx_log_ge : t ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos t) hx_exp_le
    rwa [Real.log_exp] at h
  have hx_lt_two : (x : ℝ) ≤ 2 * Real.exp t := by
    have hceil_bound : (x : ℝ) < Real.exp t + 1 := Nat.ceil_lt_add_one (Real.exp_pos t).le
    have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp htR.le
    linarith
  let S : Finset ℕ := (range H).filter Nat.Prime
  let Qall : ℕ := ∏ p ∈ S, p
  have hQall_prim : Qall = primorial (H - 1) := by
    dsimp [Qall, S, primorial]
    rw [Nat.sub_add_cancel hH1]
  have hQall_pos : 0 < Qall := by
    rw [hQall_prim]
    exact primorial_pos (H - 1)
  haveI : NeZero Qall := ⟨hQall_pos.ne'⟩
  have hQall_le4 : (Qall : ℝ) ≤ (4 : ℝ) ^ H := by
    have h1 : Qall ≤ 4 ^ (H - 1) := by
      rw [hQall_prim]; exact primorial_le_four_pow (H - 1)
    have h2 : 4 ^ (H - 1) ≤ 4 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : Qall ≤ 4 ^ H := h1.trans h2
    exact_mod_cast hnat
  have hBtQ0pos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) :=
    lt_of_lt_of_le zero_lt_one (LeanLab.PNTPort.DirichletZF.one_le_log_Bt 0)
  let Hexc : Prop := ∃ (χ : DirichletCharacter ℂ Qall) (ρ : ℂ),
    χ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 ∧
    1 - cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤ ρ.re ∧
    |ρ.im| ≤ cR' / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ∧ ρ.im = 0
  have hp1_exists : ∃ p1 : ℕ, p1.Prime ∧ p1 < H ∧
      (Hexc → ∃ (χ0 : DirichletCharacter ℂ Qall) (ρ0 : ℂ),
        χ0 ≠ 1 ∧ DirichletCharacter.LFunction χ0 ρ0 = 0 ∧
        1 - cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤ ρ0.re ∧
        |ρ0.im| ≤ cR' / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ∧
        ρ0.im = 0 ∧ p1 ∣ χ0.conductor) := by
    by_cases hE : Hexc
    · obtain ⟨χ0, ρ0, hχ0, hρ0, hβ0, hγ0, him0⟩ := hE
      have hcond_ne1 : χ0.conductor ≠ 1 := by
        intro hc
        exact hχ0 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc)
      obtain ⟨p1, hp1p, hp1dvd⟩ := Nat.exists_prime_and_dvd hcond_ne1
      have hcond_dvd : χ0.conductor ∣ Qall := DirichletCharacter.conductor_dvd_level χ0
      have hp1dvdQ : p1 ∣ Qall := hp1dvd.trans hcond_dvd
      have hp1le : p1 ≤ H - 1 := hp1p.dvd_primorial_iff.mp (by
        simpa [hQall_prim] using hp1dvdQ)
      have hp1lt : p1 < H := by omega
      exact ⟨p1, hp1p, hp1lt,
        fun _ => ⟨χ0, ρ0, hχ0, hρ0, hβ0, hγ0, him0, hp1dvd⟩⟩
    · exact ⟨2, Nat.prime_two, by omega, fun h => (hE h).elim⟩
  obtain ⟨p1, hp1_prime, hp1_lt_H, hp1_spec⟩ := hp1_exists
  have hp1_mem : p1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp1_lt_H, hp1_prime⟩
  let q : ℕ := ∏ p ∈ S.erase p1, p
  have hq_pos : 0 < q := by
    dsimp [q]
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    exact (Finset.mem_filter.mp hpS).2.pos
  haveI : NeZero q := ⟨hq_pos.ne'⟩
  have hQall_eq : Qall = p1 * q := by
    dsimp [Qall, q]
    exact (Finset.mul_prod_erase S (fun p : ℕ => p) hp1_mem).symm
  have hq_le_Qall : q ≤ Qall := by
    calc q = 1 * q := (one_mul q).symm
      _ ≤ p1 * q := Nat.mul_le_mul_right q hp1_prime.one_le
      _ = Qall := hQall_eq.symm
  have hq_le_Qall_real : (q : ℝ) ≤ (Qall : ℝ) := by exact_mod_cast hq_le_Qall
  have hq_le4 : (q : ℝ) ≤ (4 : ℝ) ^ H := hq_le_Qall_real.trans hQall_le4
  have hpf_q : q.primeFactors = S.erase p1 := by
    apply Finset.Subset.antisymm
    · intro r hr
      obtain ⟨hrp, hrdvd, _⟩ := Nat.mem_primeFactors.mp hr
      have hdvd := hrdvd
      dsimp [q] at hdvd
      rw [hrp.prime.dvd_finsetProd_iff] at hdvd
      obtain ⟨t, ht, hrt⟩ := hdvd
      obtain ⟨htne, htS⟩ := Finset.mem_erase.mp ht
      have htp : t.Prime := (Finset.mem_filter.mp htS).2
      have hreq : r = t := (Nat.prime_dvd_prime_iff_eq hrp htp).mp hrt
      simpa [hreq] using ht
    · intro r hr
      obtain ⟨hrne, hrS⟩ := Finset.mem_erase.mp hr
      have hrp : r.Prime := (Finset.mem_filter.mp hrS).2
      have hdvd : r ∣ q := by
        dsimp [q]
        exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hr
      exact Nat.mem_primeFactors.mpr ⟨hrp, hdvd, hq_pos.ne'⟩
  have hq_not_dvd : ¬ p1 ∣ q := by
    intro h
    have : p1 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1_prime, h, hq_pos.ne'⟩
    rw [hpf_q] at this
    exact (Finset.mem_erase.mp this).1 rfl
  -- q ≥ p1, hence log q controls log Qall
  have hq_ge_p1 : p1 ≤ q := by
    by_cases h2 : p1 = 2
    · subst p1
      have hsub : ({3, 5} : Finset ℕ) ⊆ S.erase 2 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by norm_num, by omega, Nat.prime_three⟩
        · simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by norm_num, by omega, Nat.prime_five⟩
      have hprod := Finset.prod_le_prod_of_subset_of_one_le
        (s := ({3, 5} : Finset ℕ)) (t := S.erase 2) (f := fun p : ℕ => p) hsub
        (fun r hr hnot => by
          have hrp : r.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
          exact hrp.one_le)
      have h15 : ∏ r ∈ ({3, 5} : Finset ℕ), r = 15 := by norm_num
      rw [h15] at hprod
      dsimp [q]
      exact le_trans (by norm_num : 2 ≤ 15) hprod
    · by_cases h3 : p1 = 3
      · subst p1
        have hsub : ({2, 5} : Finset ℕ) ⊆ S.erase 3 := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
            exact ⟨by norm_num, by omega, Nat.prime_two⟩
          · simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
            exact ⟨by norm_num, by omega, Nat.prime_five⟩
        have hprod := Finset.prod_le_prod_of_subset_of_one_le
          (s := ({2, 5} : Finset ℕ)) (t := S.erase 3) (f := fun p : ℕ => p) hsub
          (fun r hr hnot => by
            have hrp : r.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            exact hrp.one_le)
        have h10 : ∏ r ∈ ({2, 5} : Finset ℕ), r = 10 := by norm_num
        rw [h10] at hprod
        dsimp [q]
        exact le_trans (by norm_num : 3 ≤ 10) hprod
      · have hp1ge5 : 5 ≤ p1 := by
          have h2le := hp1_prime.two_le
          have h4 : p1 ≠ 4 := by
            intro hp4
            rw [hp4] at hp1_prime
            norm_num at hp1_prime
          omega
        have hsubset : Nat.primesLE (p1 - 1) ⊆ S.erase p1 := by
          intro r hr
          have hr' := hr
          rw [Nat.mem_primesLE] at hr'
          have hp := hr'
          obtain ⟨hrle, hrp⟩ := hp
          simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, hrp⟩
        have hprod := Finset.prod_le_prod_of_subset_of_one_le
          (s := Nat.primesLE (p1 - 1)) (t := S.erase p1) (f := fun r : ℕ => r) hsubset
          (fun r hr hnot => by
            have hrp : r.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            exact hrp.one_le)
        have hprim := lt_primorial_self (n := p1 - 1) (by omega : 2 < p1 - 1)
        rw [primorial_eq_prod_primesLE] at hprim
        have hp1leprod : p1 ≤ ∏ r ∈ Nat.primesLE (p1 - 1), r := by omega
        dsimp [q]
        exact le_trans hp1leprod hprod
  -- ratio lower bound
  have hratio_q_phi : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ S.erase p1, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [totient_ratio_prod_m8v3q hq_pos, hpf_q]
  have hratio_prod_erase : (1 / 2 : ℝ) * (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤
      ∏ p ∈ S.erase p1, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hfac_pos : (0 : ℝ) < (p1 : ℝ) / ((p1 : ℝ) - 1) := by
      have hp1r : (2 : ℝ) ≤ p1 := by exact_mod_cast hp1_prime.two_le
      exact div_pos (by linarith) (by linarith)
    have hfac_le : (p1 : ℝ) / ((p1 : ℝ) - 1) ≤ 2 := by
      have hp1r : (2 : ℝ) ≤ p1 := by exact_mod_cast hp1_prime.two_le
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsplit : (p1 : ℝ) / ((p1 : ℝ) - 1) *
        ∏ p ∈ S.erase p1, ((p : ℝ) / ((p : ℝ) - 1)) =
          ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.mul_prod_erase S (fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1))) hp1_mem
    have hprod_nonneg : 0 ≤ ∏ p ∈ S.erase p1, ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
      have hpp : p.Prime := (Finset.mem_filter.mp hpS).2
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      exact le_of_lt (div_pos (by linarith) (by linarith))
    have hle : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        2 * ∏ p ∈ S.erase p1, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_right hfac_le hprod_nonneg
    have hlogH : Real.log (H : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      simpa [S] using prod_prime_ratio_ge_log_m8v3q hH2
    nlinarith
  have hratio_ge : (1 / 2 : ℝ) * Real.log (H : ℝ) ≤
      (q : ℝ) / (Nat.totient q : ℝ) := by
    rw [hratio_q_phi]
    have hlog : Real.log (H : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      simpa [S] using prod_prime_ratio_ge_log_m8v3q hH2
    have hhalf : (1 / 2 : ℝ) * Real.log (H : ℝ) ≤
        (1 / 2 : ℝ) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    exact hhalf.trans hratio_prod_erase
  -- no exceptional zero at modulus q
  have hq_dvd_Qall : q ∣ Qall := by
    rw [hQall_eq]
    exact ⟨p1, by rw [mul_comm]⟩
  have hno_q : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - cUse / Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im) := by
    intro χ hχ ρ hρ
    rcases hzUse q χ hχ ρ hρ with hclass | ⟨hβq, hγq, himq⟩
    · exact hclass
    · have hρlift : DirichletCharacter.LFunction
            (DirichletCharacter.changeLevel hq_dvd_Qall χ) ρ = 0 := by
        rw [LeanLab.PNTPort.DirichletZF.L_lift hq_dvd_Qall hχ, hρ, zero_mul]
      have hχlift : DirichletCharacter.changeLevel hq_dvd_Qall χ ≠ 1 :=
        LeanLab.PNTPort.DirichletZF.lift_ne_one hq_dvd_Qall hχ
      have hlogBtq_pos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) :=
        lt_of_lt_of_le zero_lt_one (LeanLab.PNTPort.DirichletZF.one_le_log_Bt 0)
      have hqRpos : (0 : ℝ) < q := by exact_mod_cast hq_pos
      have hp1Rpos : (0 : ℝ) < p1 := by exact_mod_cast hp1_prime.pos
      have hBtQ : LeanLab.PNTPort.DirichletZF.Bt Qall 0 =
          (p1 : ℝ) * LeanLab.PNTPort.DirichletZF.Bt q 0 := by
        unfold LeanLab.PNTPort.DirichletZF.Bt
        rw [hQall_eq]
        push_cast
        simp
        ring
      have hlogBtQ_eq : Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) =
          Real.log (p1 : ℝ) + Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) := by
        have hBtq_pos : 0 < LeanLab.PNTPort.DirichletZF.Bt q 0 :=
          lt_trans zero_lt_one (LeanLab.PNTPort.DirichletZF.one_lt_Bt (N := q) 0)
        rw [hBtQ, Real.log_mul hp1Rpos.ne' hBtq_pos.ne']
      have hp1_le_Btq : (p1 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.Bt q 0 := by
        have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
        have hqge : (p1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_p1
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
        have h6 : (1 : ℝ) ≤ 6 * LeanLab.PNTPort.DirichletZF.Z := by nlinarith
        have hq_le : (q : ℝ) ≤ 2 * (q : ℝ) * (|(0 : ℝ)| + 3) *
            LeanLab.PNTPort.DirichletZF.Z := by
          calc (q : ℝ) = 1 * (q : ℝ) := (one_mul _).symm
            _ ≤ (6 * LeanLab.PNTPort.DirichletZF.Z) * (q : ℝ) :=
                mul_le_mul_of_nonneg_right h6 hq0
            _ = 2 * (q : ℝ) * (|(0 : ℝ)| + 3) *
                  LeanLab.PNTPort.DirichletZF.Z := by
              rw [abs_zero]; ring
        exact hqge.trans (by
          unfold LeanLab.PNTPort.DirichletZF.Bt
          exact hq_le)
      have hlogp1_le : Real.log (p1 : ℝ) ≤
          Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) :=
        Real.log_le_log hp1Rpos hp1_le_Btq
      have hlogBtQ_le : Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤
          2 * Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) := by
        linarith
      have hlogBtQ_pos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) :=
        lt_of_lt_of_le zero_lt_one (LeanLab.PNTPort.DirichletZF.one_le_log_Bt 0)
      have hbeta_Q : 1 - cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤ ρ.re := by
        have hfrac : cUse / Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) ≤
            cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) := by
          have hUse_le : cUse ≤ cInit / 2 := hcUse_le_half
          have hstep1 : cUse / Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) ≤
              (cInit / 2) / Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) :=
            div_le_div_of_nonneg_right hUse_le hlogBtq_pos.le
          have hstep2 : (cInit / 2) / Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) ≤
              cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) := by
            rw [div_le_div_iff₀ hlogBtq_pos hlogBtQ_pos]
            have hmul := mul_le_mul_of_nonneg_left hlogBtQ_le
              (by positivity : (0 : ℝ) ≤ cInit / 2)
            have heq : (cInit / 2) * (2 * Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0)) =
                cInit * Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) := by ring
            linarith
          exact hstep1.trans hstep2
        linarith
      by_cases hEx : Hexc
      · obtain ⟨χ0, ρ0, hχ0, hρ0, hβ0, hγ0, him0, hp1cond⟩ := hp1_spec hEx
        have hβ0_box : 1 - c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤ ρ0.re := by
          have hle : cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤
              c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) :=
            div_le_div_of_nonneg_right hcInit_le_c5 hlogBtQ_pos.le
          linarith
        have him0_abs : |ρ0.im| ≤ c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) := by
          rw [him0, abs_zero]
          exact div_nonneg hc5.le hlogBtQ_pos.le
        have hβ1_box : 1 - c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤ ρ.re := by
          have hle : cInit / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) ≤
              c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) :=
            div_le_div_of_nonneg_right hcInit_le_c5 hlogBtQ_pos.le
          linarith
        have him_abs : |ρ.im| ≤ c5 / Real.log (LeanLab.PNTPort.DirichletZF.Bt Qall 0) := by
          rw [himq, abs_zero]
          exact div_nonneg hc5.le hlogBtQ_pos.le
        have hEq : χ0 = DirichletCharacter.changeLevel hq_dvd_Qall χ :=
          hone Qall χ0 (DirichletCharacter.changeLevel hq_dvd_Qall χ) hχ0 hχlift
            ρ0 ρ hρ0 hρlift hβ0_box him0_abs hβ1_box him_abs
        have hcond_eq : χ0.conductor =
            (DirichletCharacter.changeLevel hq_dvd_Qall χ).conductor :=
          congrArg DirichletCharacter.conductor hEq
        rw [DirichletCharacter.conductor_changeLevel χ hq_dvd_Qall] at hcond_eq
        have hp1dvdq : p1 ∣ q := hp1cond.trans (by
          rw [hcond_eq]
          exact DirichletCharacter.conductor_dvd_level χ)
        exact (hq_not_dvd hp1dvdq).elim
      · exfalso
        apply hEx
        refine ⟨DirichletCharacter.changeLevel hq_dvd_Qall χ, ρ, hχlift, hρlift,
          hbeta_Q, ?_, himq⟩
        rw [himq, abs_zero]
        exact div_nonneg hcR'.le hlogBtQ_pos.le
  -- analytic bounds and AP estimate
  have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hq_pos
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos_nat
  have hcard_le : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card ≤
      Nat.totient q := by
    have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    omega
  have ht_ge_10000 : (10000 : ℝ) ≤ t := by
    have h100R : (100 : ℝ) ≤ R := hR100
    have hR2 : (10000 : ℝ) ≤ R ^ 2 := by nlinarith
    have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hHsq : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hcalc : (10000 : ℝ) ≤ R ^ 2 * (H : ℝ) ^ 2 := by
      calc (10000 : ℝ) ≤ R ^ 2 := hR2
        _ = R ^ 2 * 1 := (mul_one _).symm
        _ ≤ R ^ 2 * (H : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hHsq (by positivity)
    dsimp [t]
    exact hcalc
  have ht_ge_Hlin : (10000 : ℝ) * (H : ℝ) ≤ t := by
    have h100R : (100 : ℝ) ≤ R := hR100
    have hR2 : (10000 : ℝ) ≤ R ^ 2 := by nlinarith
    have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hHsq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hHnonneg : (0 : ℝ) ≤ H := by positivity
    calc (10000 : ℝ) * (H : ℝ) ≤ R ^ 2 * (H : ℝ) :=
          mul_le_mul_of_nonneg_right hR2 hHnonneg
      _ ≤ R ^ 2 * (H : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hHsq (by positivity)
      _ = t := by dsimp [t]
  have hpsi_ap_bound : ∀ (X : ℝ) (a : ℕ),
      (x : ℝ) ≤ X → X ≤ 2 * (x : ℝ) → a < q → Nat.Coprime a q →
      |LeanLab.HeathBrown1985.psi X q a - X / (Nat.totient q : ℝ)| ≤
        X / (8 * (Nat.totient q : ℝ)) := by
    intro X a hXge hXle ha hcop
    have hX4 : (4 : ℝ) ≤ X := by
      have hx4r : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx4
      linarith
    have hX0 : 0 < X := by linarith
    have hlogXlow : t ≤ Real.log X := by
      have h1 : t ≤ Real.log (x : ℝ) := hx_log_ge
      have h2 : Real.log (x : ℝ) ≤ Real.log X :=
        Real.log_le_log hx_pos hXge
      linarith
    have hlogXup : Real.log X ≤ t + Real.log 4 := by
      have hXle4 : X ≤ 4 * Real.exp t := by
        have : (x : ℝ) ≤ 2 * Real.exp t := hx_lt_two
        nlinarith
      have hpos4 : 0 < 4 * Real.exp t := by positivity
      have h := Real.log_le_log hX0 hXle4
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos t)), Real.log_exp] at h
      linarith
    have hlogXpos : 0 < Real.log X := lt_of_lt_of_le htR hlogXlow
    let u : ℝ := Real.sqrt (Real.log X)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : Real.log X = u ^ 2 := (Real.sq_sqrt hlogXpos.le).symm
    have hu_low : R * (H : ℝ) ≤ u := by
      have hrh_sq : (R * (H : ℝ)) ^ 2 = t := by dsimp [t]; ring
      have hsq : (R * (H : ℝ)) ^ 2 ≤ Real.log X := by rw [hrh_sq]; exact hlogXlow
      have hnonneg : 0 ≤ R * (H : ℝ) := by positivity
      calc R * (H : ℝ) = Real.sqrt ((R * (H : ℝ)) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hsq
        _ = u := rfl
    have hHlog4u : (H : ℝ) * Real.log 4 ≤ u := by
      have hHnonneg : (0 : ℝ) ≤ H := by positivity
      have h1 : (H : ℝ) * Real.log 4 ≤ (H : ℝ) * R :=
        mul_le_mul_of_nonneg_left hRlog4 hHnonneg
      have h2 : (H : ℝ) * R = R * (H : ℝ) := by ring
      linarith
    have hU0u : U0an ≤ u := by
      have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
      have h1 : U0an * 1 ≤ R * (H : ℝ) := mul_le_mul hRU0 hH1R zero_le_one (by positivity)
      linarith
    have hχbound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖LeanLab.PNTPort.BV.psiChi X χ‖ ≤ Kan * X * Real.exp (-can * u) := by
      intro χ hχ
      exact hpsiB q H X hH2 hX4 hq_le4 hHlog4u hU0u hno_q χ hχ
    have hsum_np_le : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖LeanLab.PNTPort.BV.psiChi X χ‖) ≤ X / 16 := by
      have hsum1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖LeanLab.PNTPort.BV.psiChi X χ‖) ≤
          (Nat.totient q : ℝ) * (Kan * X * Real.exp (-can * u)) := by
        calc _ ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              (Kan * X * Real.exp (-can * u)) := by
              apply Finset.sum_le_sum
              intro χ hχmem
              exact hχbound χ (Finset.mem_erase.mp hχmem).1
          _ = ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card *
                (Kan * X * Real.exp (-can * u)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.totient q : ℝ) * (Kan * X * Real.exp (-can * u)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hcard_le
      have hqphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.totient_le q
      have hq4pow : (q : ℝ) ≤ Real.exp ((H : ℝ) * Real.log 4) := by
        have hpow : (4 : ℝ) ^ H = Real.exp ((H : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
          ring_nf
        rw [← hpow]; exact hq_le4
      have hexp_le : Real.exp (-can * u) ≤ Real.exp (-(can * R * (H : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hu_low hcan.le
        nlinarith
      have hKexp_le : (q : ℝ) * (Kan * Real.exp (-can * u)) ≤ 1 / 16 := by
        have hD : Real.log (16 * Kan + 16) ≤ can * R - Real.log 4 := by linarith
        have hDnonneg : 0 ≤ can * R - Real.log 4 := by
          refine le_trans ?_ hD
          apply Real.log_nonneg
          have : (1 : ℝ) ≤ 16 * Kan + 16 := by nlinarith [hKan]
          exact this
        have hHD : Real.log (16 * Kan + 16) ≤ (H : ℝ) * (can * R - Real.log 4) := by
          have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
          calc Real.log (16 * Kan + 16) ≤ can * R - Real.log 4 := hD
            _ = 1 * (can * R - Real.log 4) := (one_mul _).symm
            _ ≤ (H : ℝ) * (can * R - Real.log 4) :=
                mul_le_mul_of_nonneg_right hH1R hDnonneg
        have hposC : 0 < 16 * Kan + 16 := by nlinarith [hKan]
        have hexpC : Real.exp (-((H : ℝ) * (can * R - Real.log 4))) ≤
            1 / (16 * Kan + 16) := by
          have hExpGrow : (16 * Kan + 16) ≤
              Real.exp ((H : ℝ) * (can * R - Real.log 4)) := by
            have h := Real.exp_le_exp.mpr hHD
            rwa [Real.exp_log hposC] at h
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ hposC hExpGrow
        calc (q : ℝ) * (Kan * Real.exp (-can * u))
            ≤ Real.exp ((H : ℝ) * Real.log 4) *
                (Kan * Real.exp (-(can * R * (H : ℝ)))) := by
              have h2 : Kan * Real.exp (-can * u) ≤
                  Kan * Real.exp (-(can * R * (H : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_le hKan.le
              exact mul_le_mul hq4pow h2 (by positivity) (by positivity)
          _ = Kan * Real.exp (-((H : ℝ) * (can * R - Real.log 4))) := by
              have hpoweq : Real.exp ((H : ℝ) * Real.log 4) *
                  Real.exp (-(can * R * (H : ℝ))) =
                    Real.exp (-((H : ℝ) * (can * R - Real.log 4))) := by
                rw [← Real.exp_add]
                congr 1
                ring
              calc Real.exp ((H : ℝ) * Real.log 4) *
                    (Kan * Real.exp (-(can * R * (H : ℝ))))
                  = Kan * (Real.exp ((H : ℝ) * Real.log 4) *
                      Real.exp (-(can * R * (H : ℝ)))) := by ring
                _ = Kan * Real.exp (-((H : ℝ) * (can * R - Real.log 4))) := by
                    rw [hpoweq]
          _ ≤ Kan * (1 / (16 * Kan + 16)) :=
              mul_le_mul_of_nonneg_left hexpC hKan.le
          _ ≤ 1 / 16 := by
              have h1 : Kan * (1 / (16 * Kan + 16)) = Kan / (16 * Kan + 16) := by ring
              rw [h1, div_le_div_iff₀ hposC (by norm_num : (0 : ℝ) < 16)]
              nlinarith [hKan]
      have hsum_tot : (Nat.totient q : ℝ) * (Kan * X * Real.exp (-can * u)) ≤ X / 16 := by
        calc (Nat.totient q : ℝ) * (Kan * X * Real.exp (-can * u))
            = ((Nat.totient q : ℝ) * (Kan * Real.exp (-can * u))) * X := by ring
          _ ≤ ((q : ℝ) * (Kan * Real.exp (-can * u))) * X := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right hqphi_le (by positivity)
          _ ≤ (1 / 16) * X := by
              apply mul_le_mul_of_nonneg_right hKexp_le (by positivity)
          _ = X / 16 := by ring
      exact hsum1.trans hsum_tot
    have hPrin_le : ‖LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - X‖ ≤ X / 16 := by
      have htri := psiChi_one_error_m8v3q (q := q) (X := X) (by linarith : (1 : ℝ) ≤ X)
      have hPNT : |Chebyshev.psi X - X| ≤ KP * X * Real.exp (-cP * u) := by
        have := hP X (by linarith : (2 : ℝ) ≤ X)
        simpa [u] using this
      have hPNT_le : KP * X * Real.exp (-cP * u) ≤ X / 32 := by
        have hexp_le2 : Real.exp (-cP * u) ≤ Real.exp (-(cP * R * (H : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_left hu_low hcP.le
          nlinarith
        have hKD : Real.log (32 * KP + 32) ≤ cP * R * (H : ℝ) := by
          have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
          calc Real.log (32 * KP + 32) ≤ cP * R := hRprin
            _ = (cP * R) * 1 := (mul_one _).symm
            _ ≤ (cP * R) * (H : ℝ) := by
                apply mul_le_mul_of_nonneg_left hH1R (by positivity)
            _ = cP * R * (H : ℝ) := rfl
        have hposP : 0 < 32 * KP + 32 := by nlinarith [hKP]
        have hExpGrow : (32 * KP + 32) ≤ Real.exp (cP * R * (H : ℝ)) := by
          have h := Real.exp_le_exp.mpr hKD
          rwa [Real.exp_log hposP] at h
        have hexpP2 : Real.exp (-(cP * R * (H : ℝ))) ≤ 1 / (32 * KP + 32) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ hposP hExpGrow
        have hexpP : Real.exp (-cP * u) ≤ 1 / (32 * KP + 32) :=
          hexp_le2.trans hexpP2
        have hKPle : KP * (1 / (32 * KP + 32)) ≤ 1 / 32 := by
          have h1 : KP * (1 / (32 * KP + 32)) = KP / (32 * KP + 32) := by ring
          rw [h1, div_le_div_iff₀ hposP (by norm_num : (0 : ℝ) < 32)]
          nlinarith [hKP]
        calc KP * X * Real.exp (-cP * u) = X * (KP * Real.exp (-cP * u)) := by ring
          _ ≤ X * (KP * (1 / (32 * KP + 32))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hexpP hKP
          _ ≤ X * (1 / 32) := by
              apply mul_le_mul_of_nonneg_left hKPle (by positivity)
          _ = X / 32 := by ring
      have hpsiBad_le := LeanLab.PNTPort.BV.psiBad_le (x := X) (by linarith : (1 : ℝ) ≤ X)
        (q := q) (by omega : 1 ≤ q)
      have hlogq_le_H : Real.log (q : ℝ) ≤ (H : ℝ) * Real.log 4 := by
        have hqposR : (0 : ℝ) < q := by exact_mod_cast hq_pos
        have h := Real.log_le_log hqposR hq_le4
        rw [Real.log_pow] at h
        exact h
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hpsiBad_expr : LeanLab.PNTPort.BV.psiBad X q ≤
          ((H : ℝ) * Real.log 4 / Real.log 2) * Real.log X := by
        refine hpsiBad_le.trans ?_
        have h1 : Real.log (q : ℝ) / Real.log 2 ≤
            ((H : ℝ) * Real.log 4) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogq_le_H hlog2pos.le
        exact mul_le_mul_of_nonneg_right h1 hlogXpos.le
      have hpsiBad_le2 : LeanLab.PNTPort.BV.psiBad X q ≤ 2 * (H : ℝ) * Real.log X := by
        have hcoe : ((H : ℝ) * Real.log 4 / Real.log 2) = 2 * (H : ℝ) := by
          rw [hlog4_eq]
          field_simp [hlog2pos.ne']
        rw [hcoe] at hpsiBad_expr
        linarith
      have hexp_t_ge : 64 * (H : ℝ) * (t + Real.log 4) ≤ Real.exp t := by
        have htlog4 : Real.log 4 ≤ t := by
          have : (10000 : ℝ) ≤ t := ht_ge_10000
          have hlog4le : Real.log 4 ≤ 2 := by
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith
          linarith
        have hpow := Real.pow_div_factorial_le_exp t htR.le 2
        have hexp_quad : t ^ 2 / 2 ≤ Real.exp t := by
          have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
          simpa [hfac2] using hpow
        have hHle : (H : ℝ) ≤ t / 10000 := by
          have := ht_ge_Hlin
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
          nlinarith
        have hbound : 64 * (H : ℝ) * (t + Real.log 4) ≤ t ^ 2 / 2 := by
          have hsum_le : t + Real.log 4 ≤ 2 * t := by linarith
          calc 64 * (H : ℝ) * (t + Real.log 4)
              ≤ 64 * (H : ℝ) * (2 * t) := by
                  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ ≤ 64 * (t / 10000) * (2 * t) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply mul_le_mul_of_nonneg_left hHle (by norm_num)
            _ = (128 / 10000) * t ^ 2 := by ring
            _ ≤ t ^ 2 / 2 := by nlinarith [sq_nonneg t]
        exact hbound.trans hexp_quad
      have hbad_le : LeanLab.PNTPort.BV.psiBad X q ≤ X / 32 := by
        calc LeanLab.PNTPort.BV.psiBad X q
            ≤ 2 * (H : ℝ) * Real.log X := hpsiBad_le2
          _ ≤ 2 * (H : ℝ) * (t + Real.log 4) := by
              apply mul_le_mul_of_nonneg_left hlogXup (by positivity)
          _ ≤ (Real.exp t) / 32 := by
              have := hexp_t_ge
              linarith
          _ ≤ X / 32 := by
              exact div_le_div_of_nonneg_right (le_trans hx_exp_le hXge)
                (by norm_num : (0 : ℝ) ≤ 32)
      calc ‖LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - X‖
          ≤ |Chebyshev.psi X - X| + LeanLab.PNTPort.BV.psiBad X q := htri
        _ ≤ KP * X * Real.exp (-cP * u) + X / 32 := add_le_add hPNT hbad_le
        _ ≤ X / 32 + X / 32 := add_le_add hPNT_le le_rfl
        _ = X / 16 := by ring
    have hapsub := LeanLab.PNTPort.BV.abs_psi_sub_le (q := q) X hcop
    calc |LeanLab.HeathBrown1985.psi X q a - X / (Nat.totient q : ℝ)|
        ≤ (‖LeanLab.PNTPort.BV.psiChi X (1 : DirichletCharacter ℂ q) - X‖ +
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖LeanLab.PNTPort.BV.psiChi X χ‖) / (Nat.totient q : ℝ) := hapsub
      _ ≤ (X / 16 + X / 16) / (Nat.totient q : ℝ) := by
          apply div_le_div_of_nonneg_right _ hphi_pos.le
          linarith
      _ = X / (8 * (Nat.totient q : ℝ)) := by
          field_simp [hphi_pos.ne']
          ring
  have hq_le_x : q ≤ x := by
    have hqR : (q : ℝ) ≤ (x : ℝ) := by
      have h1 : (q : ℝ) ≤ Real.exp ((H : ℝ) * Real.log 4) := by
        have hpow : (4 : ℝ) ^ H = Real.exp ((H : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
          ring_nf
        rw [← hpow]; exact hq_le4
      have htbig : (H : ℝ) * Real.log 4 ≤ t := by
        have hH100R : (100 : ℝ) ≤ H := by exact_mod_cast hH100
        have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
        have hlog4le : Real.log 4 ≤ 2 := by
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith
        have hHnonneg : (0 : ℝ) ≤ (H : ℝ) := by positivity
        calc (H : ℝ) * Real.log 4 ≤ (H : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hlog4le hHnonneg
          _ ≤ (H : ℝ) * 100 := by
              exact mul_le_mul_of_nonneg_left (by norm_num) hHnonneg
          _ ≤ (H : ℝ) * (H : ℝ) :=
              mul_le_mul_of_nonneg_left hH100R hHnonneg
          _ = (H : ℝ) ^ 2 := by ring
          _ = 1 * (H : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ R ^ 2 * (H : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hR2 (by positivity)
          _ = t := by dsimp [t]
      have h2 : Real.exp ((H : ℝ) * Real.log 4) ≤ Real.exp t := Real.exp_le_exp.mpr htbig
      linarith [hx_exp_le]
    exact_mod_cast hqR
  have hratio_final : (1 / 8 : ℝ) * Real.log (Real.log (4 * (x : ℝ))) ≤
      (q : ℝ) / Nat.totient q := by
    have hlog4x_pos : 0 < Real.log (4 * (x : ℝ)) := by
      have hx4r : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx4
      have h4x : (1 : ℝ) < 4 * (x : ℝ) := by nlinarith
      exact Real.log_pos h4x
    have hlog4x_upper : Real.log (4 * (x : ℝ)) ≤ (R ^ 2 + 1) * (H : ℝ) ^ 2 := by
      have h1 : (4 * (x : ℝ)) ≤ 8 * Real.exp t := by nlinarith [hx_lt_two]
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 4 * (x : ℝ)) h1
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos t)), Real.log_exp] at h2
      have hlog8_le8 : Real.log (8 : ℝ) ≤ 8 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
      have hHsq_ge : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by
        have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
        nlinarith
      have hlog8_le_Hsq : Real.log (8 : ℝ) ≤ (H : ℝ) ^ 2 := le_trans hlog8_le8 (by
        have hH100R : (100 : ℝ) ≤ H := by exact_mod_cast hH100
        nlinarith)
      dsimp [t] at h2 ⊢
      nlinarith
    have hloglog_le : Real.log (Real.log (4 * (x : ℝ))) ≤ 3 * Real.log (H : ℝ) := by
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hRHpos : (0 : ℝ) < R ^ 2 + 1 := by positivity
      have hposarg : 0 < (R ^ 2 + 1) * (H : ℝ) ^ 2 :=
        mul_pos hRHpos (pow_pos hHpos 2)
      have h1 := Real.log_le_log hlog4x_pos hlog4x_upper
      have hR2_le_H : R ^ 2 + 1 ≤ (H : ℝ) := by
        have hR0 : (0 : ℝ) ≤ R := by linarith
        have hR2_one : (1 : ℝ) ≤ R ^ 2 := by
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ R * R := mul_le_mul hR1 hR1 zero_le_one hR0
            _ = R ^ 2 := by ring
        linarith [hHR2, hR2_one]
      have hlogRH : Real.log (R ^ 2 + 1) ≤ Real.log (H : ℝ) :=
        Real.log_le_log hRHpos hR2_le_H
      have hlogprod : Real.log ((R ^ 2 + 1) * (H : ℝ) ^ 2) =
          Real.log (R ^ 2 + 1) + 2 * Real.log (H : ℝ) := by
        rw [Real.log_mul hRHpos.ne' (pow_ne_zero 2 hHpos.ne'), Real.log_pow]
        norm_num
      linarith
    have hratio_ge' := hratio_ge
    have hmul := mul_le_mul_of_nonneg_left hloglog_le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have hconst : (1 / 8 : ℝ) * (3 * Real.log (H : ℝ)) = (3 / 8) * Real.log (H : ℝ) := by ring
    have hmul' : (1 / 8 : ℝ) * Real.log (Real.log (4 * (x : ℝ))) ≤
        (3 / 8 : ℝ) * Real.log (H : ℝ) := by
      rw [← hconst]
      exact hmul
    have hlogH_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    have hle1 : (3 / 8 : ℝ) * Real.log (H : ℝ) ≤ (1 / 2 : ℝ) * Real.log (H : ℝ) := by
      nlinarith
    exact hmul'.trans (hle1.trans hratio_ge')
  refine ⟨x, q, hxB, hx2, hq_pos, hq_le_x, hratio_final, ?_⟩
  intro a ha hcop
  have hx1R : (x : ℝ) ≤ (x : ℝ) := le_rfl
  have hX1 := hpsi_ap_bound (x : ℝ) a le_rfl (by nlinarith [hx_pos]) ha hcop
  have hX2 := hpsi_ap_bound (((2 * x : ℕ) : ℝ)) a (by
      have : (x : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by push_cast; nlinarith [hx_pos]
      exact this) (by
      have : ((2 * x : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
      exact this) ha hcop
  have hprog_eq := progressionMass_eq_psi_diff_m8v3q (x := x) (q := q) (a := a) (by omega) ha
  rw [hprog_eq]
  have hphi_pos' : (0 : ℝ) < (Nat.totient q : ℝ) := hphi_pos
  have h2x_cast : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
  rw [h2x_cast] at hX2
  rw [h2x_cast]
  have hψ2_ge : 2 * (x : ℝ) / (Nat.totient q : ℝ) -
      2 * (x : ℝ) / (8 * (Nat.totient q : ℝ)) ≤
      LeanLab.HeathBrown1985.psi (2 * (x : ℝ)) q a := by
    have := (abs_le.mp hX2).1
    linarith
  have hψ1_le : LeanLab.HeathBrown1985.psi (x : ℝ) q a ≤
      (x : ℝ) / (Nat.totient q : ℝ) + (x : ℝ) / (8 * (Nat.totient q : ℝ)) := by
    have := (abs_le.mp hX1).2
    linarith
  have hgoal_alg : (x : ℝ) / (2 * (Nat.totient q : ℝ)) ≤
      2 * (x : ℝ) / (Nat.totient q : ℝ) -
        2 * (x : ℝ) / (8 * (Nat.totient q : ℝ)) -
        ((x : ℝ) / (Nat.totient q : ℝ) + (x : ℝ) / (8 * (Nat.totient q : ℝ))) := by
    field_simp [hphi_pos.ne']
    nlinarith [hx_pos]
  linarith
/-- LEAF. P0050 page 5, the pair count and averaging displays following S.
Pairs in complementary coprime residue classes sum to a multiple of q.
There are at most a constant times x over q such multiples in the pair window.
The constant sixteen leaves room for all integer endpoint terms. -/
theorem progression_pair_average (x q : ℕ) (hx : 2 ≤ x) (hq : 0 < q) (hqx : q ≤ x)
    (hAP : ∀ a : ℕ, a < q → Nat.Coprime a q →
      (x : ℝ) / (2 * Nat.totient q) ≤ progressionMass x q a) :
    ∃ N : ℕ, 2 * x < N ∧ N ≤ 4 * x ∧
      (x : ℝ) * q / (16 * Nat.totient q) ≤ G N := by
  classical
  have ht : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let S := (range q).filter (fun a => Nat.Coprime a q)
  let W : ℕ → Finset ℕ := fun a => (Ioc x (2 * x)).filter (fun n => n % q = a)
  let RPM : ℝ := ∑ a ∈ S, progressionMass x q a * progressionMass x q ((q - a) % q)
  let PW : Finset ℕ := (Ioc (2 * x) (4 * x)).filter (fun n => q ∣ n)
  have hc : S.card = Nat.totient q := by
    simp only [S, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hPW_card : PW.card ≤ 4 * x / q := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro n hn
    dsimp [PW] at hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    have hb := mem_Ioc.mp hn'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb.2⟩, hd⟩
  have hlow : (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) ≤ RPM := by
    have hp : ∀ a ∈ S, ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 ≤
        progressionMass x q a * progressionMass x q ((q - a) % q) := by
      intro a ha
      obtain ⟨haq, hac⟩ := mem_filter.mp ha
      have hal : a < q := mem_range.mp haq
      have hcomp : Nat.Coprime ((q - a) % q) q := by
        rw [ZMod.coprime_mod_iff_coprime]
        exact (Nat.coprime_self_sub_left hal.le).mpr hac
      have h1 := hAP a hal hac
      have h2 := hAP ((q - a) % q) (Nat.mod_lt _ hq) hcomp
      calc ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 =
          ((x : ℝ) / (2 * (Nat.totient q : ℝ))) *
            ((x : ℝ) / (2 * (Nat.totient q : ℝ))) := by ring
        _ ≤ progressionMass x q a * progressionMass x q ((q - a) % q) :=
          mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    have hs := sum_le_sum hp
    rw [sum_const, nsmul_eq_mul, hc] at hs
    have he : (Nat.totient q : ℝ) * ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 =
        (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by
      field_simp [ht.ne']; ring
    rw [he] at hs
    simpa [RPM] using hs
  have hconv : RPM ≤ ∑ n ∈ PW, G n := by
    classical
    let src := S.sigma (fun a => (W a).product (W ((q - a) % q)))
    let dst := PW.sigma (fun n => antidiagonal n)
    let e : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
      fun z => ⟨z.2.1 + z.2.2, z.2⟩
    have hr (z : Σ _ : ℕ, ℕ × ℕ) (hz : z ∈ src) : z.2.1 % q = z.1 := by
      dsimp [src] at hz
      have hp := (mem_sigma.mp hz).2
      exact (mem_filter.mp (mem_product.mp hp).1).2
    have hinj : Set.InjOn e src := by
      intro z hz w hw he
      have hp : z.2 = w.2 := by
        simpa only [e] using (congrArg (fun t : Σ _ : ℕ, ℕ × ℕ => t.2) he)
      have ha : z.1 = w.1 := by rw [← hr z hz, ← hr w hw, hp]
      exact Sigma.ext ha (heq_of_eq hp)
    have hmap (z : Σ _ : ℕ, ℕ × ℕ) (hz : z ∈ src) : e z ∈ dst := by
      dsimp [src] at hz
      obtain ⟨hs, hp⟩ := mem_sigma.mp hz
      obtain ⟨hn, hm⟩ := mem_product.mp hp
      obtain ⟨hnw, hnr⟩ := mem_filter.mp hn
      obtain ⟨hmw, hmr⟩ := mem_filter.mp hm
      have hal : z.1 < q := mem_range.mp (mem_filter.mp hs).1
      have hnwin := mem_Ioc.mp hnw
      have hmwin := mem_Ioc.mp hmw
      have hdiv : q ∣ z.2.1 + z.2.2 := by
        apply Nat.dvd_of_mod_eq_zero
        calc (z.2.1 + z.2.2) % q = (z.2.1 % q + z.2.2 % q) % q := Nat.add_mod _ _ _
          _ = (z.1 + (q - z.1) % q) % q := by rw [hnr, hmr]
          _ = (z.1 + (q - z.1)) % q := by
            rw [Nat.add_mod z.1 (q - z.1) q, Nat.mod_eq_of_lt hal]
          _ = 0 := by rw [Nat.add_sub_of_le hal.le, Nat.mod_self]
      apply mem_sigma.mpr
      constructor
      · dsimp [dst, PW, e]
        apply mem_filter.mpr
        exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hdiv⟩
      · exact mem_antidiagonal.mpr rfl
    have hs : (∑ z ∈ src, (Λ z.2.1 : ℝ) * Λ z.2.2) ≤
        ∑ z ∈ dst, (Λ z.2.1 : ℝ) * Λ z.2.2 := by
      apply sum_le_sum_of_injOn e hinj
      · intro j hj
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
        exact hmap z hz
      · intro z _
        exact le_rfl
      · intro z _ _
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
    have hsrc : RPM = ∑ z ∈ src, (Λ z.2.1 : ℝ) * Λ z.2.2 := by
      simp only [RPM, src, S, W, sum_sigma, progressionMass]
      apply sum_congr rfl
      intro a ha
      simp only [Finset.product_eq_sprod]
      rw [sum_product]
      rw [sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [mul_sum]
    have hdst : (∑ z ∈ dst, (Λ z.2.1 : ℝ) * Λ z.2.2) = ∑ n ∈ PW, G n := by
      simp only [dst, sum_sigma, G]
    rw [← hsrc, hdst] at hs
    exact hs
  have hsumlow : (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) ≤ ∑ n ∈ PW, G n :=
    hlow.trans hconv
  have hne : PW.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hsumlow
    have hp : (0 : ℝ) < (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by positivity
    linarith
  have hex : ∃ N ∈ PW, (x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ)) ≤ G N := by
    by_contra! hn
    obtain ⟨n, hnmem⟩ := hne
    have hs := sum_lt_sum (fun n hnmem => (hn n hnmem).le)
      ⟨n, hnmem, hn n hnmem⟩
    rw [sum_const, nsmul_eq_mul] at hs
    have hcard_real : (PW.card : ℝ) ≤ 4 * (x : ℝ) / q := by
      have hmul : PW.card * q ≤ 4 * x :=
        (Nat.mul_le_mul_right q hPW_card).trans (Nat.div_mul_le_self _ _)
      apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
      exact_mod_cast hmul
    have hcard_mul := mul_le_mul_of_nonneg_right hcard_real
      (show 0 ≤ (x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ)) by positivity)
    have he : (4 * (x : ℝ) / q) * ((x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ))) =
        (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by
      field_simp [hq0.ne', ht.ne']; ring
    rw [he] at hcard_mul
    linarith
  obtain ⟨N, hN, hGN⟩ := hex
  have hN' := hN
  dsimp [PW] at hN'
  have hwin := mem_Ioc.mp (mem_filter.mp hN').1
  exact ⟨N, hwin.1, hwin.2, hGN⟩

/-- The exact large_G statement follows from the progression supply and finite averaging.
CONDITIONAL ON primorial_progression_supply and progression_pair_average. -/
theorem large_G_assembled : ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    c * N * Real.log (Real.log N) ≤ G N := by
  obtain ⟨c, hc, hs⟩ := primorial_progression_supply
  refine ⟨c / 64, by positivity, ?_⟩
  intro B
  obtain ⟨x, q, hBx, hx, hq, hqx, hratio, hAP⟩ := hs B
  obtain ⟨N, hNlo, hNhi, hGN⟩ := progression_pair_average x q hx hq hqx hAP
  refine ⟨N, by omega, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNx : (N : ℝ) ≤ 4 * x := by exact_mod_cast hNhi
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogs : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (4 * (x : ℝ))) :=
    Real.log_le_log hlogN (Real.log_le_log hNpos hNx)
  have hratioN : c * Real.log (Real.log (N : ℝ)) ≤ (q : ℝ) / Nat.totient q :=
    (mul_le_mul_of_nonneg_left hlogs hc.le).trans hratio
  have hR : 0 ≤ (q : ℝ) / Nat.totient q := by positivity
  calc c / 64 * N * Real.log (Real.log N) =
        (N : ℝ) * (c * Real.log (Real.log N)) / 64 := by ring
    _ ≤ (N : ℝ) * ((q : ℝ) / Nat.totient q) / 64 := by gcongr
    _ ≤ (4 * (x : ℝ)) * ((q : ℝ) / Nat.totient q) / 64 := by gcongr
    _ = (x : ℝ) * q / (16 * Nat.totient q) := by ring
    _ ≤ G N := hGN

example : type_of% BSPDecomp82.large_G = type_of% large_G_assembled := rfl

end LeanLab.GoldbachAverage.Decomp287c
