/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termA_low_theta for
FREE-nv-14 task10656. This file splits the low-theta₂ major arc term A
into 8 LEAF lemmas (L3–L10 from the dossier) plus an assembly theorem.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import Mathlib.NumberTheory.Harmonic.Bounds

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: L8: Arc sum on the low-θ₂ range.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₈ such that for X ≥ X₈ and
Y^(2/3+η) P^(-4) ≤ H ≤ Y P^(-4), the identity of Step 1 holds.
Proof: apply `widths_small` with K = Y^(2/3), using 4P^6 ≤ X^(7/18) ≤ K ≤ Y;
K P^(-4) ≤ Y^(2/3+η) P^(-4) ≤ H (needs Y ≥ 1); then apply `termA_eq_general`. -/
theorem LEAF_L8_arc_sum_low_theta {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  sorry

/-- LEAF: L9: Parameters and constant.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₉ such that for X ≥ X₉, with
L = log X, P = L^B, Y = X^(7/12+ε/2), R = √Y, z₀ = Y^(1/4) P^(-2):
(a) L ≥ 2 and P ≥ 1;
(b) 4P^6 ≤ X^(7/18);
(c) P^3/Y ≤ 1/2 (so 0 < b_q ≤ 1/2 for 1 ≤ q ≤ P) and Y P^(-3) > 1;
(d) z₀ ≥ e;
(e) P^4 ≥ 2 (equivalent to z₀² ≤ R/2);
(f) log z₀ ≥ L/10 (from log z₀ ≥ 7/48 L - 2B log L);
(g) 480 P/L ≤ 480 R P^(-1/4); also 1+log R ≤ L, since Y ≤ X.
All of (a)–(g) are "a fixed power of X beats a power of log X", uniform in ε because X^(7/12) ≤ Y ≤ X.
Then the leaf holds with C = 960, X₀ = max(X₈, X₉, threshold of R_gt_one). -/
theorem LEAF_L9_parameters {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X9 : ℝ, ∀ X : ℝ, X9 ≤ X →
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
  have hG6 : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 6)‖ ≤ (1 / 4 : ℝ) * ‖X ^ (7 / 18 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 6)
      (show (0 : ℝ) < 7 / 18 by norm_num)).bound (by norm_num)
  have hG3 : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 3)‖ ≤ (1 / 2 : ℝ) * ‖X ^ (7 / 12 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 3)
      (show (0 : ℝ) < 7 / 12 by norm_num)).bound (by norm_num)
  have hGz : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 2)‖ ≤ (Real.exp 1)⁻¹ * ‖X ^ (7 / 48 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 2)
      (show (0 : ℝ) < 7 / 48 by norm_num)).bound (inv_pos.mpr (Real.exp_pos 1))
  have hGP : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * (5 / 4))‖ ≤ ‖X ^ (7 / 24 : ℝ)‖ := by
    have h := (isLittleO_log_rpow_rpow_atTop (B * (5 / 4))
      (show (0 : ℝ) < 7 / 24 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    simpa only [one_mul] using h
  have hloglogO : (fun x : ℝ => Real.log (Real.log x)) =o[Filter.atTop]
      (fun x : ℝ => Real.log x) := by
    change ((Real.log ∘ Real.log) =o[Filter.atTop] ((fun x : ℝ => x) ∘ Real.log))
    simpa only [Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (show (0 : ℝ) < 1 by norm_num)).comp_tendsto Real.tendsto_log_atTop)
  have hGloglog : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log (Real.log X)‖ ≤ (11 / (480 * B)) * ‖Real.log X‖ := by
    have hbound := hloglogO.bound (div_pos (by norm_num : (0 : ℝ) < 11)
      (by positivity : 0 < 480 * B))
    simpa only [Function.comp_def] using hbound
  have hP2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((Filter.Tendsto.comp (tendsto_rpow_atTop hB) Real.tendsto_log_atTop).eventually_ge_atTop 2)
  obtain ⟨Xr, hR⟩ := BlockSplit628.R_gt_one B hB ε hε
  have hL2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hall : ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hG6, hG3, hGz, hGP,
      hGloglog, hP2, hL2, Filter.eventually_atTop.mpr ⟨Xr, hR⟩] with X hX hb6 hb3 hbz hbP
      hLoglog P2 hL hRone
    dsimp only
    let L := Real.log X
    let P := L ^ B
    let Y := windowY X ε
    let R := Real.sqrt Y
    let s := 7 / 12 + ε / 2
    have hX0 : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hL0 : 0 < L := by dsimp [L]; linarith
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
    have hP1 : 1 ≤ P := by dsimp [P, L]; linarith
    have hYlo : X ^ (7 / 12 : ℝ) ≤ Y := by
      dsimp [Y, windowY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
    have hlogY : Real.log Y = s * L := by
      dsimp [Y, windowY, s, L]
      exact Real.log_rpow hX0 _
    have hnormL : ‖Real.log X‖ = L := by
      rw [Real.norm_of_nonneg hL0.le]
    have hpow6 : L ^ (B * 6) = P ^ (6 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow6] at hb6
    have hfour : 4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) := by linarith
    have hpow3 : L ^ (B * 3) = P ^ (3 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow3] at hb3
    have hthird : P ^ 3 / Y ≤ 1 / 2 := by
      apply (div_le_iff₀ hY0).2
      nlinarith
    have hpow2 : L ^ (B * 2) = P ^ (2 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow2] at hbz
    have hA : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      change X ^ (7 / 48 : ℝ) ≤ (X ^ s) ^ (1 / 4 : ℝ)
      rw [← Real.rpow_mul hX0.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      dsimp [s]
      linarith
    have he : Real.exp 1 * P ^ (2 : ℕ) ≤ Y ^ (1 / 4 : ℝ) := by
      calc
        Real.exp 1 * P ^ (2 : ℕ) ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * Y ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbz.trans (mul_le_mul_of_nonneg_left hA
            (inv_nonneg.mpr (Real.exp_pos 1).le))) (Real.exp_pos 1).le
        _ = Y ^ (1 / 4 : ℝ) := by field_simp [Real.exp_ne_zero]
    have hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hP0 2)).2 he
    have hpfour : P ^ 4 ≥ 2 := by
      calc
        (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) P2 4
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg (by dsimp [L]; linarith)
    rw [Real.norm_of_nonneg hll0, hnormL] at hLoglog
    have hsmall : 2 * B * Real.log L ≤ (7 / 48 - 1 / 10) * L := by
      calc
        2 * B * Real.log L ≤ 2 * B * ((11 / (480 * B)) * L) :=
          mul_le_mul_of_nonneg_left hLoglog (by positivity)
        _ = (7 / 48 - 1 / 10) * L := by field_simp [hB.ne']; ring
    have hlogz : Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) =
        (1 / 4 : ℝ) * (s * L) - 2 * (B * Real.log L) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hY0 _).ne' (zpow_pos hP0 _).ne',
        Real.log_rpow hY0, hlogY, Real.log_zpow]
      have hlogP : Real.log P = B * Real.log L := by
        dsimp [P]
        exact Real.log_rpow hL0 _
      rw [hlogP]
      push_cast
      ring
    have hsL : 7 / 12 * L ≤ s * L := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      dsimp [s]
      linarith
    have hstrong : Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ≥ L / 10 := by
      calc
        L / 10 ≤ (1 / 4 : ℝ) * (7 / 12 * L) - (7 / 48 - 1 / 10) * L := by ring_nf; linarith
        _ ≤ (1 / 4 : ℝ) * (s * L) - 2 * (B * Real.log L) := sub_le_sub
          (mul_le_mul_of_nonneg_left hsL (by norm_num)) (by simpa only [mul_assoc] using hsmall)
        _ = Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := hlogz.symm
    have hpow54 : L ^ (B * (5 / 4)) = P ^ (5 / 4 : ℝ) := by
      dsimp [P]
      rw [← Real.rpow_mul hL0.le]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow54] at hbP
    have hRlow : X ^ (7 / 24 : ℝ) ≤ R := by
      rw [show R = Y ^ (1 / 2 : ℝ) from by dsimp [R]; exact Real.sqrt_eq_rpow _]
      change X ^ (7 / 24 : ℝ) ≤ (X ^ s) ^ (1 / 2 : ℝ)
      rw [← Real.rpow_mul hX0.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      dsimp [s]
      linarith
    have hP54 : P ^ (5 / 4 : ℝ) ≤ L * R := by
      calc
        P ^ (5 / 4 : ℝ) ≤ X ^ (7 / 24 : ℝ) := hbP
        _ ≤ R := hRlow
        _ ≤ L * R := by
          have hR0 : 0 ≤ R := Real.sqrt_nonneg _
          calc
            R = 1 * R := by ring
            _ ≤ L * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    have hP5 : P * P ^ (1 / 4 : ℝ) ≤ L * R := by
      calc
        P * P ^ (1 / 4 : ℝ) = P ^ (1 : ℝ) * P ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (1 + 1 / 4 : ℝ) := (Real.rpow_add hP0 _ _).symm
        _ = P ^ (5 / 4 : ℝ) := by norm_num
        _ ≤ L * R := hP54
    have hmain : P ≤ L * R * P ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hP0.le]
      change P ≤ (L * R) / P ^ (1 / 4 : ℝ)
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hP0 _)).2 hP5
    have hratio : P / L ≤ R * P ^ (-(1 / 4 : ℝ)) := by
      apply (div_le_iff₀ hL0).2
      calc
        P ≤ L * R * P ^ (-(1 / 4 : ℝ)) := hmain
        _ = R * P ^ (-(1 / 4 : ℝ)) * L := by ring
    have hratio' : 480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
      calc
        480 * P / L = 480 * (P / L) := by ring
        _ ≤ 480 * (R * P ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = 480 * R * P ^ (-(1 / 4 : ℝ)) := by ring
    have hlogR : Real.log R = s * L / 2 := by
      dsimp [R]
      rw [Real.log_sqrt hY0.le, hlogY]
    have hsle : s * L ≤ L := by
      calc
        s * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hL0.le
        _ = L := one_mul _
    have hRone' : 1 < windowY X ε * (Real.log X ^ B) ^ (-3 : ℤ) := by
      have hr' := hRone
      change 1 < Y * P ^ (-2 : ℤ) / P at hr'
      have hp : P ^ (-3 : ℤ) = P ^ (-2 : ℤ) / P := by
        rw [show (-3 : ℤ) = -2 - 1 by norm_num, zpow_sub₀ hP0.ne', zpow_one]
      change 1 < Y * P ^ (-3 : ℤ)
      rw [mul_div_assoc, ← hp] at hr'
      exact hr'
    exact ⟨hX, hL, hP1, hfour, hthird, hRone', hz, hpfour,
      hstrong, hratio', by rw [hlogR]; nlinarith⟩
  obtain ⟨X9, hX9⟩ := Filter.eventually_atTop.mp hall
  exact ⟨X9, fun X hX => (hX9 X hX).2⟩

/-- LEAF: L10: Assembly of the tail bound for one q using L3–L7.
For all B > 0, 0 < ε ≤ 5/6, η > 0, there exists C₇ such that for all X ≥ max(X₈, X₉)
and H in the range, for all n : ℕ and all q ≤ P = log X ^ B,
|T_q| ≤ C₇ * √Y * P^(-1/4), where T_q = ∫_{-1/2}^{1/2} F - ∫_{-b_q}^{b_q} F.
This combines L3 (refined Abel), L4 (log weight), L5 (shell lemma), L6 (f2 weight),
and L7 (uniform tail bound). -/
theorem LEAF_L10_tail_assembly {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C7 X10 : ℝ, 0 < C7 ∧ ∀ X H : ℝ, X10 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        let Y := windowY X ε
        let P := Real.log X ^ B
        let b_q := P ^ 3 / (q * Y)
        let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
        ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β -
          ∫ β in (-b_q)..b_q,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β‖ ≤
          C7 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨960, max X9 (Real.exp 12), by norm_num, ?_⟩
  intro X H hX hlo hhi n q hq1 hqP
  dsimp only
  let L := Real.log X
  let P := L ^ B
  let Y := windowY X ε
  let R := Real.sqrt Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let b := P ^ 3 / ((q : ℝ) * Y)
  have hX9 : X9 ≤ X := (le_max_left _ _).trans hX
  have hparams' := hparams X hX9
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hXe : Real.exp 12 ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := by
    have hh := Real.add_one_le_exp (12 : ℝ)
    norm_num at hh ⊢
    linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLbig : 12 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos 12) hXe
    rw [Real.log_exp] at hh
    exact hh
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hYlo : X ^ (7 / 12 : ℝ) ≤ Y := by
    dsimp [Y, windowY]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
  have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := by
    dsimp [Y, windowY, L]
    exact Real.log_rpow hX0 _
  have hseven : 7 ≤ Real.log Y := by
    rw [hlogY]
    calc
      (7 : ℝ) = (7 / 12 : ℝ) * 12 := by norm_num
      _ ≤ (7 / 12 : ℝ) * L := mul_le_mul_of_nonneg_left hLbig (by norm_num)
      _ ≤ (7 / 12 + ε / 2) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hY4 : 4 ≤ Y := by
    have hY7 : Real.exp 7 ≤ Y := by rw [← Real.exp_log hY0]; exact Real.exp_le_exp.mpr hseven
    have hh := Real.add_one_le_exp (7 : ℝ)
    norm_num at hh ⊢
    linarith
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      X ^ (7 / 12 + ε / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one _
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR2 : 2 ≤ R := by
    have hsqrt := Real.sqrt_le_sqrt hY4
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4] at hsqrt
    exact hsqrt
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith [hR2])
  have hYs : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num [R, Real.sqrt_eq_rpow]
  have hp4sq : (P ^ (-2 : ℤ)) ^ (2 : ℕ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num [zpow_neg, zpow_ofNat]
  have hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2 := by
    change (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ R / 2
    have hinv : (P ^ (4 : ℕ))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hP4
    rw [mul_pow, hYs, hp4sq]
    calc
      R * (P ^ (4 : ℕ))⁻¹ ≤ R * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hR0.le
      _ = R / 2 := by ring
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1 / 2 := by
    have hh := (div_le_iff₀ hY0).mp hthird
    have hqY : Y ≤ (q : ℝ) * Y := by
      calc
        Y = 1 * Y := by ring
        _ ≤ (q : ℝ) * Y := mul_le_mul_of_nonneg_right hq1r hY0.le
    change P ^ 3 / ((q : ℝ) * Y) ≤ 1 / 2
    apply (div_le_iff₀ (mul_pos hq0 hY0)).2
    nlinarith
  have ht := LEAF_L7_tail_bound_uniform (X := X) (Y := Y) (P := P) (n := n)
    (b := b) hX3 hY0 hYX hR2 hP1 hz0e hz0sq hb hb'
  change ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β -
    ∫ β in (-b)..b,
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β‖ ≤ 960 * R * P ^ (-(1 / 4 : ℝ))
  change _ ≤ 24 / Real.log z * (2 + 2 * (1 + Real.log R) / (b * R)) at ht
  have hz1 : 1 < z := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have hh := Real.add_one_le_exp (1 : ℝ)
      norm_num at hh ⊢
    exact he1.trans_le hz0e
  have hzlog : 0 < Real.log z := Real.log_pos hz1
  have hYR : Y = R * R := by
    dsimp [R]
    exact (Real.mul_self_sqrt hY0.le).symm
  have hBR : b * R = P ^ 3 / ((q : ℝ) * R) := by
    dsimp [b]
    rw [hYR]
    field_simp [hR0.ne', hq0.ne']
    <;> ring
  have hrec : 1 / (b * R) ≤ R * P ^ (-2 : ℤ) := by
    calc
      1 / (b * R) = (q : ℝ) * R / P ^ 3 := by
        rw [hBR]
        field_simp [hP0.ne', hR0.ne', hq0.ne']
      _ ≤ P * R / P ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqP hR0.le) (by positivity)
      _ = R * P ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]
        field_simp [hP0.ne']
        <;> ring
  have hterm : (1 + Real.log R) / (b * R) ≤ L * (R * P ^ (-2 : ℤ)) := by
    calc
      (1 + Real.log R) / (b * R) = (1 + Real.log R) * (1 / (b * R)) := by ring
      _ ≤ (1 + Real.log R) * (R * P ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hrec (add_nonneg zero_le_one hlogR0)
      _ ≤ L * (R * P ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_right hlogR (by positivity)
  have hE : 2 + 2 * (1 + Real.log R) / (b * R) ≤
      2 + 2 * (L * (R * P ^ (-2 : ℤ))) := by
    calc
      2 + 2 * (1 + Real.log R) / (b * R) =
          2 + 2 * ((1 + Real.log R) / (b * R)) := by ring
      _ ≤ 2 + 2 * (L * (R * P ^ (-2 : ℤ))) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hterm (by norm_num))
  have hcoef : 24 / Real.log z ≤ 240 / L := by
    apply (div_le_div_iff₀ hzlog hL0).2
    nlinarith
  have hqtr : (P ^ (1 / 4 : ℝ)) ≤ P ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hinv' : (P ^ (2 : ℕ))⁻¹ ≤ (P ^ (1 / 4 : ℝ))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hP0 (1 / 4)) hqtr
  have hsecond : 480 * R * P ^ (-2 : ℤ) ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hR0.le)
    rw [zpow_neg, zpow_ofNat, Real.rpow_neg hP0.le]
    exact hinv'
  have hfirst : 480 / L ≤ 480 * P / L := by
    apply div_le_div_of_nonneg_right _ hL0.le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 480)
  have hratioA := hratio
  change 480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) at hratioA
  refine ht.trans ?_
  calc
    (24 / Real.log z) * (2 + 2 * (1 + Real.log R) / (b * R)) ≤
        (24 / Real.log z) * (2 + 2 * (L * (R * P ^ (-2 : ℤ)))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (240 / L) * (2 + 2 * (L * (R * P ^ (-2 : ℤ)))) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 480 / L + 480 * R * P ^ (-2 : ℤ) := by field_simp; ring
    _ ≤ 480 * P / L + 480 * R * P ^ (-2 : ℤ) := add_le_add hfirst le_rfl
    _ ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) + 480 * R * P ^ (-(1 / 4 : ℝ)) := by
      apply add_le_add hratioA hsecond
    _ = 960 * R * P ^ (-(1 / 4 : ℝ)) := by ring

/-- Exact twin of the completed low-theta term-A estimate. The parent now
uses the tail lemmas from their shared upstream module. -/
theorem leaf_termA_low_theta_F10656 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  exact leaf_termA_low_theta

#print axioms leaf_termA_low_theta_F10656
