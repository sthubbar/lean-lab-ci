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
  exact (LeanLab.KumchevLiu2007.Eq33RouteE.prime_short_interval_character_statement_fails
    1 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (LeanLab.KumchevLiu2007.Task556a.prime_short_interval_character
      1 (1 / 10) (by norm_num) (by norm_num) (by norm_num))).elim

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

/-- The independent general arc identity used to compare with L8 without changing its statement. -/
private theorem tail_arc_sum_general {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1)) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨max X9 3, ?_⟩
  intro X H hX hlo hhi n
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  have hparams' := hparams X (le_trans (le_max_left _ _) hX)
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP0 : 0 < P := by dsimp [P]; positivity
  have hY0 : 0 < Y := by dsimp [Y, windowY]; positivity
  have hY1 : 1 ≤ Y := by dsimp [Y, windowY]; exact Real.one_le_rpow hX1 (by positivity)
  have hKY : X ^ (7 / 18 : ℝ) ≤ Y := by
    dsimp [Y, windowY]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hKbase : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
    change X ^ (7 / 18 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (2 / 3 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hHlo : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H := by
    calc
      X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ Y ^ (2 / 3 : ℝ) * P ^ (-4 : ℤ) :=
        mul_le_mul_of_nonneg_right hKbase (zpow_nonneg hP0.le _)
      _ ≤ Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
          (zpow_nonneg hP0.le _)
      _ ≤ H := by
        have hlo' := hlo
        change windowY X ε ^ (2 / 3 + η : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H at hlo'
        exact hlo'
  obtain ⟨hδ, hs, hδ0⟩ := BlockSplit628.widths_small hP1 hK hKY hHlo hhi
  exact BlockSplit628.termA_eq_general X Y H P n hP1 hδ hs hδ0

/-- Exact residual form of L8 after the independently proved general arc
identity. This does not assert either side. It isolates the remaining
arc-radius and center-shift equality which would be needed for L8. -/
private theorem low_theta_residual_iff_F10656 {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        (termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) ↔
        ((∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1))) =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
  obtain ⟨X8, hgeneral⟩ := tail_arc_sum_general hB hε hε' hη
  refine ⟨X8, ?_⟩
  intro X H hX hlo hhi n
  rw [hgeneral X H hX hlo hhi n]

private lemma exp_eq_fourier_F10656 (n : ℕ) (β : ℝ) :
    (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma coe_add_one_F10656 (α : ℝ) : ((α + 1 : ℝ) : AddCircle (1 : ℝ)) = (α : AddCircle (1 : ℝ)) := by
  simpa using AddCircle.coe_add_period 1 α

private lemma T1_periodic_F10656 (X Y : ℝ) : Function.Periodic (T1 X Y) 1 := by
  intro α
  unfold T1
  apply Finset.sum_congr rfl
  intro m hm
  rw [coe_add_one_F10656]

private lemma T2_periodic_F10656 (Y P : ℝ) : Function.Periodic (T2 Y P) 1 := by
  intro α
  unfold T2
  apply Finset.sum_congr rfl
  intro m hm
  rw [coe_add_one_F10656]

private lemma T1T2_periodic_F10656 (X Y P : ℝ) :
    Function.Periodic (fun α => T1 X Y α * T2 Y P α) 1 := by
  intro α
  dsimp only
  rw [T1_periodic_F10656, T2_periodic_F10656]

/-- The two endpoint arc integrals of a shifted model cancel their
center shifts when the radius exceeds one. This is a restricted
periodicity argument, not the false universal shift-removal claim. -/
private theorem endpoint_shift_invariance_F10656 (X Y P : ℝ) (R : ℝ)
    (n : ℕ) (hR : 1 < R) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
        T1 X Y (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
          T2 Y P (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          T1 X Y (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
            T2 Y P (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
        T1 X Y α * T2 Y P α) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          T1 X Y α * T2 Y P α) := by
  norm_num only [Nat.cast_zero, Nat.cast_one, div_one, sub_zero]
  have hper (α : ℝ) :
      T1 X Y (α - 1) * T2 Y P (α - 1) = T1 X Y α * T2 Y P α := by
    have h := T1T2_periodic_F10656 X Y P (α - 1)
    simpa only [sub_add_cancel] using h.symm
  congr 1 <;> try rfl
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun α => by
    convert congrArg (fun z : ℂ => (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) * z)
      (hper α) using 1 <;> ring)

/-- The endpoint identity written directly as an equality of the two
literal arc-pair sums, including their Möbius and Gauss coefficients. -/
private theorem endpoint_arc_sum_invariance_F10656 (X Y P : ℝ) (R : ℝ)
    (n : ℕ) (hR : 1 < R) :
    (∑ v ∈ {((1 : ℕ), (0 : ℕ)), ((1 : ℕ), (1 : ℕ))},
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))) =
      ∑ v ∈ {((1 : ℕ), (0 : ℕ)), ((1 : ℕ), (1 : ℕ))},
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
        ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            T1 X Y β * T2 Y P β) := by
  have h_coeff (a : ℕ) :
      (((ArithmeticFunction.moebius 1 : ℤ) : ℂ) / (Nat.totient 1 : ℂ)) *
        (U1534.gaussS 1 a / (Nat.totient 1 : ℂ)) = 1 := by
    rw [BlockSplit628.gaussS_one, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
    norm_num
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  calc
    _ = (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
              T2 Y P (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) +
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
              T2 Y P (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) := by
      rw [BlockSplit628.gaussS_one, BlockSplit628.gaussS_one]
      norm_num [h_coeff]
    _ = (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y α * T2 Y P α) +
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y α * T2 Y P α) := endpoint_shift_invariance_F10656 X Y P R n hR
    _ = _ := by
      symm
      rw [BlockSplit628.gaussS_one]
      rw [BlockSplit628.gaussS_one]
      norm_num [h_coeff]

/-- A correct restriction of Step 5 to the endpoint cases indexed by
`arcPairs P`. With `1 ≤ P < 2` and `1 < H / P`, only the pair at zero
and the pair at one occur, and the preceding endpoint identity applies. -/
private theorem endpoint_shift_removal_F10656 (X Y H P : ℝ) (n : ℕ)
    (hP1 : 1 ≤ P) (hP2 : P < 2) (hP : 0 < P) (hH : 0 < H) (hR : 1 < H / P) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) =
      ∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
          ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β := by
  have hfloor : ⌊P⌋₊ = 1 := by
    apply (Nat.floor_eq_iff hP.le).2
    constructor
    · exact_mod_cast hP1
    · exact_mod_cast hP2
  have harcs : arcPairs P = {((1 : ℕ), (0 : ℕ)), ((1 : ℕ), (1 : ℕ))} := by
    unfold arcPairs
    rw [hfloor]
    decide
  rw [harcs]
  simpa only [mul_assoc] using
    endpoint_arc_sum_invariance_F10656 X Y P (H / P) n hR

/-- Under the original low-θ₂ hypotheses, the inner model can be centered and
regrouped by conductor. This uses only the independently proved general arc
identity and `regroup_general`, not the parent assembly. -/
private theorem low_theta_centered_arc_sum_F10656 {B ε η : ℝ} (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
            ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                Real.log X ^ B)⁻¹ / (q : ℝ))..
                ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                Real.log X ^ B)⁻¹ / (q : ℝ)),
              (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  obtain ⟨Xi, hinner⟩ := tail_arc_sum_general hB hε hε' hη
  obtain ⟨Xr, hR⟩ := BlockSplit628.R_gt_one B hB ε hε
  refine ⟨max Xi Xr, ?_⟩
  intro X H hX hlo hhi n
  have hi := hinner X H ((le_max_left _ _).trans hX) hlo hhi n
  have hRg := hR X ((le_max_right _ _).trans hX)
  have hr := BlockSplit628.regroup_general (Real.log X ^ B)
    (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) hRg n
    (fun β => T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)
    (BlockSplit628.T1T2_continuous _ _ _)
  rw [hi]
  simpa only [mul_assoc, ← exp_eq_fourier_F10656] using hr

/-- A second exact residual form of L8, using the centered conductor sum on
its left side. The equivalence itself proves neither side of that equality. -/
private theorem low_theta_centered_residual_iff_F10656 {B ε η : ℝ} (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        (termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) ↔
        ((∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
            ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                Real.log X ^ B)⁻¹ / (q : ℝ))..
                ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                Real.log X ^ B)⁻¹ / (q : ℝ)),
              (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
  obtain ⟨X8, hcentered⟩ := low_theta_centered_arc_sum_F10656 hB hε hε' hη
  refine ⟨X8, ?_⟩
  intro X H hX hlo hhi n
  rw [hcentered X H hX hlo hhi n]

/-- A literal unshifted outer arc centered at `a/q`. Unlike the model arcs,
this keeps `g (β + a/q)` on the right; its retention is essential and is not
the false universal shift-removal assertion. -/
private theorem outer_arc_centered_ge_two_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q) (n : ℕ) (g : ℝ → ℂ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) * g α) =
      U1534.ee (-((a * n : ℕ) : ℝ) / q) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            g (β + (a : ℝ) / q) := by
  have h := BlockSplit628.term_ge_two R hR q a hq ha1 ha2 n
    (fun γ => g (γ + (a : ℝ) / q))
  simpa only [sub_add_cancel, ← exp_eq_fourier_F10656] using h

/-- The two endpoint arcs of an unshifted periodic model combine into one
centered integral. -/
private theorem outer_arc_one_centered_F10656 (R : ℝ) (hR : 1 < R)
    (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) (hper : Function.Periodic g 1) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) * g α) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) * g α) =
      ∫ β in -(R⁻¹ / ((1 : ℕ) : ℝ))..(R⁻¹ / ((1 : ℕ) : ℝ)),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) * g β := by
  have h := BlockSplit628.term_one R hR n g hg
  have hshift (α : ℝ) : g (α - 1) = g α := by
    have hp := hper (α - 1)
    simpa only [sub_add_cancel] using hp.symm
  simpa only [Nat.cast_zero, Nat.cast_one, div_one, sub_zero, hshift,
    ← exp_eq_fourier_F10656] using h

/-- Center every arc in the literal outer sum. The `q = 1` branch uses
periodicity. Every branch with `q ≥ 2` retains the phase and the offset
`a/q` in the model, so this is an exact change of variables rather than a
shift-removal claim. -/
private theorem outer_arc_sum_centered_F10656 (P R : ℝ) (hP : 1 ≤ P)
    (hR : 1 < R) (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g)
    (hper : Function.Periodic g 1) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) * g α) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
        if q = 1 then
          ∫ β in -R⁻¹..R⁻¹,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) * g β
        else
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
              (U1534.gaussS q a / (Nat.totient q : ℂ)) *
              (U1534.ee (-((a * n : ℕ) : ℝ) / q) *
                ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
                  (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                    g (β + (a : ℝ) / q)) := by
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.sum_filter]
  rw [Finset.mem_Icc] at hq
  by_cases hq1 : q = 1
  · subst q
    simp only [if_pos]
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ 1 ∧ Nat.Coprime a 1) = {0, 1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Nat.coprime_one_right_eq_true, and_true]
      omega
    rw [hset, Finset.sum_pair (by norm_num)]
    simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one,
      BlockSplit628.gaussS_one]
    norm_num only [Int.cast_one, Nat.cast_one, div_one, one_mul]
    have hone := outer_arc_one_centered_F10656 R hR n g hg hper
    simpa only [Nat.cast_one, div_one] using hone
  · have hq2 : 2 ≤ q := by omega
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ q ∧ Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
        rintro rfl
        rw [Nat.coprime_self] at h3
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1.le, h2⟩
    rw [hset]
    simp only [if_neg hq1]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst a
        rw [Nat.coprime_zero_left] at ha
        omega
      · exact h
    rw [outer_arc_centered_ge_two_F10656 R hR q a hq2 ha1 ha.1 n g]

/-- On the original low-θ₂ range the outer radius is eventually above one.
The proof compares a logarithmic power with the lower power of `Y` and
uses only the lower bound on `H`. -/
private theorem low_theta_outer_radius_gt_one_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      1 < H / (Real.log X ^ B) := by
  have hgrowth : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 5)‖ ≤ (1 : ℝ) * ‖X ^ (7 / 18 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 5)
      (show (0 : ℝ) < 7 / 18 by norm_num)).bound (by norm_num)
  obtain ⟨Xb, hb⟩ := Filter.eventually_atTop.mp hgrowth
  refine ⟨max Xb 3, ?_⟩
  intro X H hX hlo _hhi
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hP0 : 0 < P := by dsimp [P]; positivity
  have hP4 : 0 < P ^ (4 : ℕ) := pow_pos hP0 _
  have hP5 : Real.log X ^ (B * 5) = P ^ (5 : ℕ) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1 <;> ring
  have hpow : P ^ (5 : ℕ) ≤ X ^ (7 / 18 : ℝ) := by
    have hh := hb X ((le_max_left _ _).trans hX)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hP5, one_mul] at hh
    exact hh
  have hY2 : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
    dsimp [Y, windowY]
    change X ^ (7 / 18 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (2 / 3 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY1 : 1 < Y := by
    dsimp [Y, windowY]
    exact Real.one_lt_rpow (by linarith) (by positivity)
  have hYeta : Y ^ (2 / 3 : ℝ) < Y ^ (2 / 3 + η : ℝ) :=
    (Real.rpow_lt_rpow_left_iff hY1).2 (by linarith)
  have hlo' : Y ^ (2 / 3 + η : ℝ) ≤ H * P ^ (4 : ℕ) := by
    apply (div_le_iff₀ hP4).1
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hlo
  have hP5H : P ^ (5 : ℕ) < H * P ^ (4 : ℕ) :=
    hpow.trans_lt (hY2.trans_lt (hYeta.trans_le hlo'))
  have hPH : P < H := by
    have hh : P * P ^ (4 : ℕ) < H * P ^ (4 : ℕ) := by
      calc
        P * P ^ (4 : ℕ) = P ^ (5 : ℕ) := by ring
        _ < H * P ^ (4 : ℕ) := hP5H
    exact (lt_of_mul_lt_mul_right hh hP4.le)
  exact (one_lt_div hP0).2 hPH

/-- The exact outer sum on the original low-θ₂ range after centering all
arcs. This is only a change of variables; it does not identify the displayed
result with the inner centered sum. -/
private theorem low_theta_outer_centered_arc_sum_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        (∑ v ∈ arcPairs (Real.log X ^ B),
          ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
            (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
          ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) =
        ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊,
          if q = 1 then
            ∫ β in -((H / (Real.log X ^ B))⁻¹)..((H / (Real.log X ^ B))⁻¹),
              (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β
          else
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
                (U1534.gaussS q a / (Nat.totient q : ℂ)) *
                (U1534.ee (-((a * n : ℕ) : ℝ) / q) *
                  ∫ β in -((H / (Real.log X ^ B))⁻¹ / q)..
                      ((H / (Real.log X ^ B))⁻¹ / q),
                    (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                      T1 X (windowY X ε) (β + (a : ℝ) / q) *
                        T2 (windowY X ε) (Real.log X ^ B) (β + (a : ℝ) / q)) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  obtain ⟨Xr, hrad⟩ := low_theta_outer_radius_gt_one_F10656 hB hε hε' hη
  refine ⟨max X9 Xr, ?_⟩
  intro X H hX hlo hhi n
  have hp := hparams X ((le_max_left _ _).trans hX)
  have hr := hrad X H ((le_max_right _ _).trans hX) hlo hhi
  have hc := outer_arc_sum_centered_F10656 (Real.log X ^ B)
    (H / Real.log X ^ B) hp.2.1 hr n
    (fun β => T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)
    (BlockSplit628.T1T2_continuous _ _ _) (T1T2_periodic_F10656 _ _ _)
  simpa only [mul_assoc] using hc

/-- The exact phase attached to a translated Fourier mode on an outer arc. -/
private lemma outer_phase_mul_mode_F10656 (a q : ℕ) (n k : ℤ) :
    U1534.ee (-((a * n : ℤ) : ℝ) / q) *
        fourier k (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      U1534.ee (-((a * (n - k) : ℤ) : ℝ) / q) := by
  rw [fourier_coe_apply]
  unfold U1534.ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A literal unshifted outer arc evaluated on one Fourier mode. The mode is
translated into the centered variable while retaining its twist at `a/q`. -/
private theorem outer_arc_mode_centered_ge_two_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q) (n : ℕ) (k : ℤ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          fourier k (α : AddCircle (1 : ℝ))) =
      (U1534.ee (-((a * n : ℕ) : ℝ) / q) *
          fourier k (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            fourier k (β : AddCircle (1 : ℝ)) := by
  have h := outer_arc_centered_ge_two_F10656 R hR q a hq ha1 ha2 n
    (fun α => fourier k (α : AddCircle (1 : ℝ)))
  have hmode (β : ℝ) :
      fourier k ((β + (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
        fourier k (β : AddCircle (1 : ℝ)) *
          fourier k (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = U1534.ee (-((a * n : ℕ) : ℝ) / q) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            fourier k ((β + (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := h
    _ = U1534.ee (-((a * n : ℕ) : ℝ) / q) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          fourier k (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) *
            ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              fourier k (β : AddCircle (1 : ℝ))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro β _hβ
      dsimp only
      rw [hmode]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      ring

/-- The centered outer-integral calculation for an arbitrary finite Fourier
polynomial on an arc with conductor at least two. The `a/q`-dependent mode
factor is kept in every summand. -/
private theorem outer_arc_finpoly_centered_ge_two_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q) (n : ℕ)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          ∑ k ∈ s, c k * fourier k (α : AddCircle (1 : ℝ))) =
      ∑ k ∈ s, c k * ((U1534.ee (-((a * n : ℕ) : ℝ) / q) *
          fourier k (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            fourier k (β : AddCircle (1 : ℝ))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha2
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hlu : (a : ℝ) / q - R⁻¹ / q ≤ (a : ℝ) / q + R⁻¹ / q := by
    have hh : 0 ≤ R⁻¹ / q := by positivity
    linarith
  have hset : Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a) =
      Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    ext α
    rw [Set.mem_inter_iff, BlockSplit628.mem_arc_iff R q a (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have hh : 0 < (a : ℝ) / q - R⁻¹ / q := by
          rw [← sub_div]
          exact div_pos (by linarith) hqpos
        linarith [h.1]
      · have hh : (a : ℝ) / q + R⁻¹ / q ≤ 1 := by
          rw [← add_div, div_le_one hqpos]
          linarith
        linarith [h.2]
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu]
  have hfun (α : ℝ) :
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          ∑ k ∈ s, c k * fourier k (α : AddCircle (1 : ℝ)) =
        ∑ k ∈ s, c k *
          ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            fourier k (α : AddCircle (1 : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  simp_rw [hfun]
  have hint (k : ℤ) : IntervalIntegrable
      (fun α : ℝ => c k *
        ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          fourier k (α : AddCircle (1 : ℝ)))) MeasureTheory.volume
      ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    exact (by fun_prop : Continuous (fun α : ℝ => c k *
      ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
        fourier k (α : AddCircle (1 : ℝ))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [intervalIntegral.integral_const_mul]
  have hm := outer_arc_mode_centered_ge_two_F10656 R hR q a hq ha1 ha2 n k
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu] at hm
  rw [hm]


/-- The centered outer-integral calculation for an arbitrary pair-indexed finite Fourier
sum on an arc with conductor at least two. The `a/q`-dependent mode
factor is kept in every summand. -/
private theorem outer_arc_pairpoly_centered_ge_two_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q) (n : ℕ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (m : ι → ℤ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          ∑ j ∈ s, c j * fourier (m j) (α : AddCircle (1 : ℝ))) =
      ∑ j ∈ s, c j * ((U1534.ee (-((a * n : ℕ) : ℝ) / q) *
          fourier (m j) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            fourier (m j) (β : AddCircle (1 : ℝ))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha2
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hlu : (a : ℝ) / q - R⁻¹ / q ≤ (a : ℝ) / q + R⁻¹ / q := by
    have hh : 0 ≤ R⁻¹ / q := by positivity
    linarith
  have hset : Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a) =
      Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    ext α
    rw [Set.mem_inter_iff, BlockSplit628.mem_arc_iff R q a (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have hh : 0 < (a : ℝ) / q - R⁻¹ / q := by
          rw [← sub_div]
          exact div_pos (by linarith) hqpos
        linarith [h.1]
      · have hh : (a : ℝ) / q + R⁻¹ / q ≤ 1 := by
          rw [← add_div, div_le_one hqpos]
          linarith
        linarith [h.2]
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu]
  have hfun (α : ℝ) :
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          ∑ j ∈ s, c j * fourier (m j) (α : AddCircle (1 : ℝ)) =
        ∑ j ∈ s, c j *
          ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            fourier (m j) (α : AddCircle (1 : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hk
    ring
  simp_rw [hfun]
  have hint (j : ι) : IntervalIntegrable
      (fun α : ℝ => c j *
        ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          fourier (m j) (α : AddCircle (1 : ℝ)))) MeasureTheory.volume
      ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    exact (by fun_prop : Continuous (fun α : ℝ => c j *
      ((Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
        fourier (m j) (α : AddCircle (1 : ℝ))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  apply Finset.sum_congr rfl
  intro j _hk
  rw [intervalIntegral.integral_const_mul]
  have hm := outer_arc_mode_centered_ge_two_F10656 R hR q a hq ha1 ha2 n (m j)
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu] at hm
  rw [hm]

/-- The actual prime-square model on an outer arc, written as a finite sum
of weighted and twisted centered Fourier modes. -/
private theorem outer_arc_T1T2_modes_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q)
    (X Y P : ℝ) (n : ℕ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          (T1 X Y α * T2 Y P α)) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
          ((U1534.ee (-((a * n : ℕ) : ℝ) / q) *
            fourier ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
              (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) *
            ∫ β in -(R⁻¹ / q)..(R⁻¹ / q),
              (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                fourier ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
                  (β : AddCircle (1 : ℝ))) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  set ca : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set cb : ℕ → ℂ := fun m => ((f2Weight z0 (m : ℝ) : ℝ) : ℂ)
  have hb (α : ℝ) : T1 X Y α * T2 Y P α =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (ca m1 * cb m2) *
          fourier ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) := by
    unfold T1 T2
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m1 _hm1
    apply Finset.sum_congr rfl
    intro m2 _hm2
    rw [fourier_add]
    simp only [ca, cb, z0]
    ring
  have hp := outer_arc_pairpoly_centered_ge_two_F10656 R hR q a hq ha1 ha2 n
    (primeWindow X Y ×ˢ squareWindow Y)
    (fun v : ℕ × ℕ => ca v.1 * cb v.2)
    (fun v : ℕ × ℕ => (v.1 : ℤ) + ((v.2 ^ 2 : ℕ) : ℤ))
  simp only [Finset.sum_product] at hp
  simp_rw [hb]
  exact hp

/-- The centered exponential times a Fourier mode is the standard real
symmetric kernel evaluated at frequency `k - n`. -/
private lemma mode_symm_integral_exp_F10656 (n : ℕ) (k : ℤ) (b : ℝ) :
    (∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          fourier k (β : AddCircle (1 : ℝ))) =
      ((if k - (n : ℤ) = 0 then 2 * b else
        Real.sin (2 * Real.pi * ((k - (n : ℤ) : ℤ) : ℝ) * b) /
          (Real.pi * ((k - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have hf :
      (∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          fourier k (β : AddCircle (1 : ℝ))) =
        ∫ β in (-b)..b, fourier (k - (n : ℤ)) (β : AddCircle (1 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro β _hβ
    dsimp only
    rw [show k - (n : ℤ) = -(n : ℤ) + k by ring, fourier_add,
      fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hf, BlockSplit628.fourier_symm_integral]

/-- The actual prime-square model on an outer arc in real symmetric kernel
form. Every residue `a` and every frequency `m1 + m2^2` remain visible. -/
private theorem outer_arc_T1T2_kernel_F10656 (R : ℝ) (hR : 1 < R)
    (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q)
    (X Y P : ℝ) (n : ℕ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
          (T1 X Y α * T2 Y P α)) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        (U1534.ee (-((a * ((n : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) *
        ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
            2 * (R⁻¹ / q) else
          Real.sin (2 * Real.pi *
              (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) * (R⁻¹ / q)) /
            (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) := by
  rw [outer_arc_T1T2_modes_F10656 R hR q a hq ha1 ha2 X Y P n]
  apply Finset.sum_congr rfl
  intro m1 _hm1
  apply Finset.sum_congr rfl
  intro m2 _hm2
  have hp :
      U1534.ee (-((a * n : ℕ) : ℝ) / q) *
          fourier ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
        U1534.ee (-((a * ((n : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) := by
    simpa only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] using
      (outer_phase_mul_mode_F10656 a q (n : ℤ) ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)))
  rw [hp, mode_symm_integral_exp_F10656]

/-- The same centered prime-square expansion used by the inner model, now
specialized to the symmetric real sine kernel. -/
private theorem centered_T1T2_kernel_F10656 (X Y P b : ℝ) (n : ℕ) :
    (∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          (T1 X Y β * T2 Y P β)) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
            2 * b else
          Real.sin (2 * Real.pi *
              (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) * b) /
            (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) := by
  simp_rw [exp_eq_fourier_F10656]
  rw [BlockSplit628.integral_expand]
  apply Finset.sum_congr rfl
  intro m1 _hm1
  apply Finset.sum_congr rfl
  intro m2 _hm2
  rw [BlockSplit628.fourier_symm_integral,
    show -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) =
      (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) by ring]

/-- The whole outer arc sum in prime-square sine-kernel form. All
coefficients, phases and conductor-dependent radii are retained. -/
private theorem outer_arc_sum_kernel_F10656 (P R X Y : ℝ) (hP : 1 ≤ P)
    (hR : 1 < R) (n : ℕ) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            (T1 X Y α * T2 Y P α)) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
        if q = 1 then
          ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
            (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
              ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
            ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
                2 * R⁻¹ else
              Real.sin (2 * Real.pi *
                  (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) * R⁻¹) /
                (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)
        else
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
              (U1534.gaussS q a / (Nat.totient q : ℂ)) *
              (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
                (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
                  ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
                (U1534.ee (-((a * ((n : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) *
                ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
                    2 * (R⁻¹ / q) else
                  Real.sin (2 * Real.pi *
                      (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) * (R⁻¹ / q)) /
                    (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ))) := by
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.sum_filter]
  rw [Finset.mem_Icc] at hq
  by_cases hq1 : q = 1
  · subst q
    simp only [if_pos]
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ 1 ∧ Nat.Coprime a 1) = {0, 1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Nat.coprime_one_right_eq_true, and_true]
      omega
    rw [hset, Finset.sum_pair (by norm_num)]
    simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one,
      BlockSplit628.gaussS_one]
    norm_num only [Int.cast_one, Nat.cast_one, div_one, one_mul]
    have hone := outer_arc_one_centered_F10656 R hR n
      (fun β => T1 X Y β * T2 Y P β) (BlockSplit628.T1T2_continuous _ _ _)
      (T1T2_periodic_F10656 _ _ _)
    have hker := centered_T1T2_kernel_F10656 X Y P R⁻¹ n
    norm_num only [Nat.cast_one, div_one] at hone
    exact hone.trans hker
  · have hq2 : 2 ≤ q := by omega
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ q ∧ Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
        rintro rfl
        rw [Nat.coprime_self] at h3
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1.le, h2⟩
    rw [hset]
    simp only [if_neg hq1]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst a
        rw [Nat.coprime_zero_left] at ha
        omega
      · exact h
    rw [outer_arc_T1T2_kernel_F10656 R hR q a hq2 ha1 ha.1 X Y P n]

/-- Exact form of L8 after both models have been expanded in the real sine
kernel. This equivalence does not assert or refute either side. -/
private theorem low_theta_kernel_residual_iff_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        (termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) ↔
        ((∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
            ∑ m1 ∈ primeWindow X (windowY X ε), ∑ m2 ∈ squareWindow (windowY X ε),
              (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
                ((f2Weight ((windowY X ε) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
                  (m2 : ℝ) : ℝ) : ℂ)) *
              ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
                  2 * ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                    Real.log X ^ B)⁻¹ / q) else
                Real.sin (2 * Real.pi *
                    (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) *
                  ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
                    Real.log X ^ B)⁻¹ / q)) /
                  (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ))) =
          ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊,
            if q = 1 then
              ∑ m1 ∈ primeWindow X (windowY X ε), ∑ m2 ∈ squareWindow (windowY X ε),
                (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
                  ((f2Weight ((windowY X ε) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
                    (m2 : ℝ) : ℝ) : ℂ)) *
                ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
                    2 * (H / (Real.log X ^ B))⁻¹ else
                  Real.sin (2 * Real.pi *
                      (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) *
                      (H / (Real.log X ^ B))⁻¹) /
                    (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)
            else
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
                  (U1534.gaussS q a / (Nat.totient q : ℂ)) *
                  (∑ m1 ∈ primeWindow X (windowY X ε), ∑ m2 ∈ squareWindow (windowY X ε),
                    (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
                      ((f2Weight ((windowY X ε) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ))
                        (m2 : ℝ) : ℝ) : ℂ)) *
                    (U1534.ee (-((a * ((n : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) *
                    ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) = 0 then
                        2 * ((H / (Real.log X ^ B))⁻¹ / q) else
                      Real.sin (2 * Real.pi *
                          (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) *
                          ((H / (Real.log X ^ B))⁻¹ / q)) /
                        (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ))) := by
  obtain ⟨Xi, hgeneral⟩ := tail_arc_sum_general hB hε hε' hη
  obtain ⟨Xri, hRi⟩ := BlockSplit628.R_gt_one B hB ε hε
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  obtain ⟨Xr, hrad⟩ := low_theta_outer_radius_gt_one_F10656 hB hε hε' hη
  refine ⟨max Xi (max Xri (max X9 Xr)), ?_⟩
  intro X H hX hlo hhi n
  have hi := hgeneral X H ((le_max_left _ _).trans hX) hlo hhi n
  have hRg := hRi X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hp := hparams X ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hr := hrad X H ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))) hlo hhi
  have hiFourier : termA X (windowY X ε) H (Real.log X ^ B) n =
      ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
        ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
            Real.log X ^ B)⁻¹ / (q : ℝ))..
            ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) /
            Real.log X ^ B)⁻¹ / (q : ℝ)),
          fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
            (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
    rw [hi]
    exact BlockSplit628.regroup_general (Real.log X ^ B)
      (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) hRg n
      (fun β => T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)
      (BlockSplit628.T1T2_continuous _ _ _)
  rw [hiFourier]
  have hout := outer_arc_sum_kernel_F10656 (Real.log X ^ B)
    (H / Real.log X ^ B) X (windowY X ε) hp.2.1 hr n
  simp only [mul_assoc] at hout ⊢
  rw [hout]
  simp_rw [BlockSplit628.integral_expand]
  have hcomm (m1 m2 : ℕ) :
      -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) =
        (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (n : ℤ) := by ring
  simp_rw [BlockSplit628.fourier_symm_integral, hcomm]
  simp only [mul_assoc]


/-- The explicit logarithmic lower term already present in `f2Weight`. -/
private lemma f2Weight_ge_inv_log_support {z0 u : ℝ} (hz0 : 1 < z0)
    (hzu : z0 ≤ Real.sqrt u) : 1 / Real.log u ≤ f2Weight z0 u := by
  unfold f2Weight
  have hint : 0 ≤ ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) := by
    apply intervalIntegral.integral_nonneg hzu
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hz0 ht.1
    have hs1 : 1 < Real.sqrt u := lt_of_lt_of_le ht1 ht.2
    have hu0 : 0 ≤ u := by
      by_contra h; push Not at h
      rw [Real.sqrt_eq_zero'.mpr h.le] at hs1; linarith
    have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have htu : t ≤ u := by nlinarith [ht.2]
    have hut : 1 ≤ u / t := by rw [le_div_iff₀ (by linarith)]; linarith
    apply one_div_nonneg.mpr
    apply mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg ht1.le))
      (Real.log_nonneg hut)
  linarith

/-- Every prime-square pair with both indices at least two has strictly
positive weight under the square-side-weight hypotheses. -/
private lemma pair_weight_pos_F10656 {X Y P : ℝ} {v : ℕ × ℕ}
    (hv : v ∈ primeWindow X Y ×ˢ squareWindow Y)
    (hv1 : 2 ≤ v.1) (hv2 : 2 ≤ v.2) (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ (2 : ℕ) ≤ Real.sqrt Y / 2) :
    0 < (1 / Real.log (v.1 : ℝ)) *
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0
  have hvprod := Finset.mem_product.mp hv
  have hmlo : Real.sqrt Y / 2 ≤ (v.2 : ℝ) := (Finset.mem_filter.mp hvprod.2).2.1
  have hzmsq : z0 ^ (2 : ℕ) ≤ (v.2 : ℝ) := hz0sq.trans hmlo
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
  have hz1 : 1 < z0 := he1.trans_le hz0e
  have hzpos : 0 < z0 := by linarith
  have hzu : z0 ≤ Real.sqrt (v.2 : ℝ) := by
    have hh := Real.sqrt_le_sqrt hzmsq
    rwa [Real.sqrt_sq hzpos.le] at hh
  have hv1' : 1 < (v.1 : ℝ) := by exact_mod_cast hv1
  have hv2' : 1 < (v.2 : ℝ) := by exact_mod_cast hv2
  have hlog1 : 0 < (1 / Real.log (v.1 : ℝ) : ℝ) :=
    div_pos zero_lt_one (Real.log_pos hv1')
  have hlog2 : 0 < Real.log (v.2 : ℝ) := Real.log_pos hv2'
  have hw2 : 0 < f2Weight z0 (v.2 : ℝ) :=
    (lt_of_lt_of_le (by positivity : 0 < 1 / Real.log (v.2 : ℝ))
      (f2Weight_ge_inv_log_support hz1 hzu))
  simpa only [hz0] using mul_pos hlog1 hw2

/-- The square factor is nonnegative throughout the square window on the
parameter range. -/
private lemma square_weight_nonneg_F10656 {Y P : ℝ} {m2 : ℕ}
    (hm2 : m2 ∈ squareWindow Y) (hm22 : 2 ≤ m2) (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ (2 : ℕ) ≤ Real.sqrt Y / 2) :
    0 ≤ f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0
  have hmlo : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.mp hm2).2.1
  have hzmsq : z0 ^ (2 : ℕ) ≤ (m2 : ℝ) := hz0sq.trans hmlo
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
  have hz1 : 1 < z0 := he1.trans_le hz0e
  have hzpos : 0 < z0 := by linarith
  have hzu : z0 ≤ Real.sqrt (m2 : ℝ) := by
    have hh := Real.sqrt_le_sqrt hzmsq
    rwa [Real.sqrt_sq hzpos.le] at hh
  have hm2' : 1 < (m2 : ℝ) := by exact_mod_cast (show 1 < m2 by omega)
  have hlog2 : 0 < Real.log (m2 : ℝ) := Real.log_pos hm2'
  exact (lt_of_lt_of_le (by positivity : 0 < 1 / Real.log (m2 : ℝ))
    (f2Weight_ge_inv_log_support hz1 hzu)).le

/-- Every prime-square weight, including indices zero and one in the prime
interval, is real and nonnegative on the parameter range. -/
private lemma pair_weight_nonneg_F10656 {X Y P : ℝ} {v : ℕ × ℕ}
    (hv : v ∈ primeWindow X Y ×ˢ squareWindow Y) (hv2 : 2 ≤ v.2)
    (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ (2 : ℕ) ≤ Real.sqrt Y / 2) :
    0 ≤ (1 / Real.log (v.1 : ℝ)) *
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ) := by
  apply mul_nonneg
  · exact one_div_nonneg.mpr (Real.log_natCast_nonneg _)
  · exact square_weight_nonneg_F10656 (Finset.mem_product.mp hv).2 hv2 hY hP hz0e hz0sq

/-- Eventual window bounds and nonnegative/positive prime-square weights
used by the nonconstancy argument. -/
private theorem low_theta_weight_support_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ Xw : ℝ, ∀ X : ℝ, Xw ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      16 ≤ Y ∧ Y ≤ X ∧
      (∀ v ∈ primeWindow X Y ×ˢ squareWindow Y,
        0 ≤ (1 / Real.log (v.1 : ℝ)) *
          f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ)) ∧
      ∃ v, v ∈ primeWindow X Y ×ˢ squareWindow Y ∧
        0 < (1 / Real.log (v.1 : ℝ)) *
          f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  have ht : Filter.Tendsto (fun X : ℝ => windowY X ε) Filter.atTop Filter.atTop := by
    unfold windowY
    exact tendsto_rpow_atTop (by positivity)
  obtain ⟨Xy, hy⟩ := Filter.eventually_atTop.mp
    (ht.eventually (Filter.eventually_ge_atTop (16 : ℝ)))
  refine ⟨max X9 (max Xy 4), ?_⟩
  intro X hX
  dsimp only
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hX9 : X9 ≤ X := (le_max_left X9 (max Xy 4)).trans hX
  have hXm : max Xy 4 ≤ X := (le_max_right X9 (max Xy 4)).trans hX
  have hXy : Xy ≤ X := (le_max_left Xy 4).trans hXm
  have hX4 : (4 : ℝ) ≤ X := (le_max_right Xy 4).trans hXm
  have hY16 : (16 : ℝ) ≤ Y := hy X hXy
  have hY0 : 0 < Y := by linarith
  have hY4 : (4 : ℝ) ≤ Y := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hYle : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      X ^ (7 / 12 + ε / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hp := hparams X hX9
  dsimp only at hp
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hp
  have hYs : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num [Real.sqrt_eq_rpow]
  have hp4sq : (P ^ (-2 : ℤ)) ^ (2 : ℕ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num [zpow_neg, zpow_ofNat]
  have hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ (2 : ℕ) ≤ Real.sqrt Y / 2 := by
    have hinv : (P ^ (4 : ℕ))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hP4
    rw [mul_pow, hYs, hp4sq]
    calc
      Real.sqrt Y * (P ^ (4 : ℕ))⁻¹ ≤ Real.sqrt Y * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
      _ = Real.sqrt Y / 2 := by ring
  have hYsqrt : (4 : ℝ) ≤ Real.sqrt Y := by
    have hh := Real.sqrt_le_sqrt hY16
    have hs : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hs] at hh
  have htwo (m2 : ℕ) (hm2 : m2 ∈ squareWindow Y) : 2 ≤ m2 := by
    have hlo := (Finset.mem_filter.mp hm2).2.1
    have hcast : (2 : ℝ) ≤ (m2 : ℝ) := by linarith
    exact_mod_cast hcast
  refine ⟨hY16, hYle, ?_, ?_⟩
  · intro v hv
    exact pair_weight_nonneg_F10656 hv (htwo v.2 (Finset.mem_product.mp hv).2)
      hY4 hP1 hz0e hz0sq
  · have hfloorX : 4 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX4)
    have hprime : ⌊X⌋₊ - 1 ∈ primeWindow X Y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have hceil := Nat.lt_floor_add_one X
        rw [Nat.cast_sub (by omega : 1 ≤ ⌊X⌋₊), Nat.cast_one]
        linarith
      · have hlt : ⌊X⌋₊ - 1 < ⌊X⌋₊ := by omega
        have hc : ((⌊X⌋₊ - 1 : ℕ) : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast hlt
        exact hc.trans_le (Nat.floor_le hX0.le)
    have hfloorSq : 4 ≤ ⌊Real.sqrt Y⌋₊ := Nat.le_floor (by exact_mod_cast hYsqrt)
    have hsquare : ⌊Real.sqrt Y⌋₊ - 1 ∈ squareWindow Y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have hceil := Nat.lt_floor_add_one (Real.sqrt Y)
        rw [Nat.cast_sub (by omega : 1 ≤ ⌊Real.sqrt Y⌋₊), Nat.cast_one]
        linarith
      · have hlt : ⌊Real.sqrt Y⌋₊ - 1 < ⌊Real.sqrt Y⌋₊ := by omega
        have hc : ((⌊Real.sqrt Y⌋₊ - 1 : ℕ) : ℝ) < (⌊Real.sqrt Y⌋₊ : ℝ) := by
          exact_mod_cast hlt
        exact hc.trans_le (Nat.floor_le (Real.sqrt_nonneg Y))
    have hp : ((⌊X⌋₊ - 1, (⌊Real.sqrt Y⌋₊ - 1 : ℕ)) : ℕ × ℕ) ∈
        primeWindow X Y ×ˢ squareWindow Y :=
      Finset.mem_product.mpr ⟨hprime, hsquare⟩
    refine ⟨(⌊X⌋₊ - 1, ⌊Real.sqrt Y⌋₊ - 1), hp, ?_⟩
    exact pair_weight_pos_F10656 hp (by omega) (by omega) hY4 hP1 hz0e hz0sq

/-- Exponential-polynomial independence and the sine-kernel expansion used in
the highest-mode analysis. Transplanted from swarm m4's `AuxTest.lean` with
one redundant ring removed; see `L8-exponential-support-axioms.log`. -/
private lemma hasDerivAt_exp_sum {ι : Type*} (s : Finset ι) (c z : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ s, c i * Complex.exp (z i * (x : ℂ)))
      (∑ i ∈ s, c i * (z i * Complex.exp (z i * (t : ℂ)))) t := by
  refine HasDerivAt.fun_sum (fun i _hi => ?_)
  have hlin : HasDerivAt (fun w : ℂ => w * z i) (z i) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const (z i)
  have h1 := (Complex.hasDerivAt_exp ((t : ℂ) * z i)).comp (t : ℂ) hlin
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp (z i * (x : ℂ)))
      (Complex.exp (z i * (t : ℂ)) * z i) t := by
    simpa [mul_comm] using h1.comp_ofReal
  have h3 := h2.const_mul (c i)
  convert h3 using 1
  ring

private lemma exp_sum_eq_zero_imp {s : Finset ℂ} {c : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, ∑ z ∈ s, c z * Complex.exp (z * (t : ℂ)) = 0) :
    ∀ z ∈ s, c z = 0 := by
  classical
  have key : ∀ s : Finset ℂ, ∀ (a b : ℝ) (c : ℂ → ℂ), a < b →
      (∀ t ∈ Set.Icc a b, ∑ z ∈ s, c z * Complex.exp (z * (t : ℂ)) = 0) →
      ∀ z ∈ s, c z = 0 := by
    intro s
    refine Finset.induction_on s ?base ?step
    · intro a b c hab h z hz
      simp at hz
    · intro z0 s hz0 ih a b c hab h
      have hderiv0 : ∀ t ∈ Set.Ioo a b,
          (∑ z ∈ insert z0 s, c z * (z * Complex.exp (z * (t : ℂ)))) = 0 := by
        intro t ht
        have heq : (fun x : ℝ => ∑ z ∈ insert z0 s, c z * Complex.exp (z * (x : ℂ)))
            =ᶠ[nhds t] fun _ => (0 : ℂ) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
          exact h x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have h0 : HasDerivAt (fun x : ℝ => ∑ z ∈ insert z0 s,
            c z * Complex.exp (z * (x : ℂ))) 0 t :=
          (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq heq
        exact (hasDerivAt_exp_sum (insert z0 s) c (fun z : ℂ => z) t).unique h0
      let a' : ℝ := (2 * a + b) / 3
      let b' : ℝ := (a + 2 * b) / 3
      have ha'b' : a' < b' := by dsimp [a', b']; linarith
      have hsub : Set.Icc a' b' ⊆ Set.Ioo a b := by
        intro t ht
        dsimp [a', b'] at ht
        constructor <;> linarith [ht.1, ht.2]
      have hG : ∀ t ∈ Set.Icc a' b',
          ∑ z ∈ s, (c z * (z - z0)) * Complex.exp (z * (t : ℂ)) = 0 := by
        intro t ht
        have ht' := hsub ht
        have hd := hderiv0 t ht'
        have hF0 := h t ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩
        rw [Finset.sum_insert hz0] at hd hF0
        have hs : (∑ z ∈ s, (c z * (z - z0)) * Complex.exp (z * (t : ℂ))) =
            (∑ z ∈ s, c z * (z * Complex.exp (z * (t : ℂ)))) -
              z0 * (∑ z ∈ s, c z * Complex.exp (z * (t : ℂ))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro z hz
          ring
        rw [hs]
        have hd' : (∑ z ∈ s, c z * (z * Complex.exp (z * (t : ℂ)))) =
            -(c z0 * (z0 * Complex.exp (z0 * (t : ℂ)))) := by
          linear_combination hd
        have hF0' : (∑ z ∈ s, c z * Complex.exp (z * (t : ℂ))) =
            -(c z0 * Complex.exp (z0 * (t : ℂ))) := by
          linear_combination hF0
        rw [hd', hF0']
        ring
      have hcs : ∀ z ∈ s, c z * (z - z0) = 0 := by
        exact ih a' b' (fun z => c z * (z - z0)) ha'b' hG
      have hcz : ∀ z ∈ s, c z = 0 := by
        intro z hz
        have hne : z - z0 ≠ 0 := by
          intro hzz
          have hzz' : z = z0 := sub_eq_zero.mp hzz
          exact hz0 (hzz' ▸ hz)
        exact (mul_eq_zero.mp (hcs z hz)).resolve_right hne
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hzs
      · have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
        have hsum := h a ha_mem
        rw [Finset.sum_insert hz0] at hsum
        have hrest : (∑ z ∈ s, c z * Complex.exp (z * (a : ℂ))) = 0 := by
          apply Finset.sum_eq_zero
          intro z hz
          rw [hcz z hz, zero_mul]
        rw [hrest, add_zero] at hsum
        exact (mul_eq_zero.mp hsum).resolve_right (Complex.exp_ne_zero _)
      · exact hcz z hzs
  exact key s a b c hab h

private lemma exp_sum_fiber_eq_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ) (z : ι → ℂ)
    {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, ∑ i ∈ s, c i * Complex.exp (z i * (t : ℂ)) = 0)
    (w : ℂ) : ∑ i ∈ s.filter (fun i => z i = w), c i = 0 := by
  classical
  let S : Finset ℂ := s.image z
  let C : ℂ → ℂ := fun w' => ∑ i ∈ s.filter (fun i => z i = w'), c i
  have hsum : ∀ t ∈ Set.Icc a b, ∑ w' ∈ S, C w' * Complex.exp (w' * (t : ℂ)) = 0 := by
    intro t ht
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := S) (g := z)
      (f := fun i => c i * Complex.exp (z i * (t : ℂ)))
      (fun i hi => Finset.mem_image_of_mem z hi)
    rw [← h t ht, ← hfib]
    apply Finset.sum_congr rfl
    intro w' hw'
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hiz : z i = w' := (Finset.mem_filter.mp hi).2
    rw [hiz]
  have hCert := exp_sum_eq_zero_imp (s := S) (c := C) hab hsum
  by_cases hwS : w ∈ S
  · have hcw := hCert w hwS
    simpa [C] using hcw
  · have hempty : s.filter (fun i => z i = w) = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter]
      rintro ⟨hi, hiz⟩
      exact hwS (hiz ▸ Finset.mem_image_of_mem z hi)
    simp [hempty]

private lemma exp_sum_fiber_eq_zero_const {ι : Type*} (s : Finset ι) (c : ι → ℂ) (z : ι → ℂ)
    (d : ℂ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, (∑ i ∈ s, c i * Complex.exp (z i * (t : ℂ))) + d = 0)
    {w : ℂ} (hw : w ≠ 0) :
    ∑ i ∈ s.filter (fun i => z i = w), c i = 0 := by
  classical
  let s' : Finset (Option ι) := insert none (s.image some)
  let c' : Option ι → ℂ := fun o => Option.elim o d c
  let z' : Option ι → ℂ := fun o => Option.elim o 0 z
  have h' : ∀ t ∈ Set.Icc a b, ∑ o ∈ s', c' o * Complex.exp (z' o * (t : ℂ)) = 0 := by
    intro t ht
    have h0 := h t ht
    have himg : (∑ o ∈ s.image some, c' o * Complex.exp (z' o * (t : ℂ)))
        = ∑ i ∈ s, c i * Complex.exp (z i * (t : ℂ)) := by
      rw [Finset.sum_image]
      · rfl
      · intro x _ y _ hxy
        exact Option.some.inj hxy
    have hn : none ∉ s.image some := by simp
    dsimp only [s', c', z']
    rw [Finset.sum_insert hn, himg]
    simp only [Option.elim_none, zero_mul, Complex.exp_zero, mul_one]
    exact add_comm (∑ i ∈ s, c i * Complex.exp (z i * ↑t)) d ▸ h0
  have hfiber := exp_sum_fiber_eq_zero (s := s') (c := c') (z := z') hab h' w
  have hfilter : s'.filter (fun o => z' o = w) = (s.filter (fun i => z i = w)).image some := by
    ext o
    cases o with
    | none => simp [s', z', Ne.symm hw]
    | some i => simp [s', z', Option.some.injEq]
  have hsum_eq : (∑ o ∈ s'.filter (fun o => z' o = w), c' o)
      = ∑ i ∈ s.filter (fun i => z i = w), c i := by
    rw [hfilter, Finset.sum_image]
    · rfl
    · intro x _ y _ hxy
      exact Option.some.inj hxy
  rw [← hsum_eq]
  exact hfiber

private lemma kernel_eq_exp_terms (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (u : ℝ) :
    ((Real.sin (2 * Real.pi * (m : ℝ) * (u / (q : ℝ))) /
        (Real.pi * (m : ℝ)) : ℝ) : ℂ) =
      (Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) +
        (-Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ))) *
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hdiv : ((Real.sin (2 * Real.pi * (m : ℝ) * (u / (q : ℝ))) /
        (Real.pi * (m : ℝ)) : ℝ) : ℂ)
      = Complex.sin ((2 * Real.pi * (m : ℝ) * (u / (q : ℝ)) : ℝ) : ℂ) /
        ((Real.pi : ℂ) * (m : ℂ)) := by
    rw [← Complex.ofReal_sin]
    push_cast
    ring
  rw [hdiv]
  unfold Complex.sin
  have hx : ((2 * Real.pi * (m : ℝ) * (u / (q : ℝ)) : ℝ) : ℂ)
      = 2 * (Real.pi : ℂ) * (m : ℂ) * ((u : ℂ) / (q : ℂ)) := by
    push_cast
    ring
  rw [hx]
  have hL : (2 * (Real.pi : ℂ) * (m : ℂ) * ((u : ℂ) / (q : ℂ))) * Complex.I
      = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ) * (u : ℂ) := by
    field_simp [hqc]
  rw [hL]
  have hneg : -(2 * (Real.pi : ℂ) * (m : ℂ) * ((u : ℂ) / (q : ℂ))) * Complex.I
      = -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ) * (u : ℂ)) := by
    rw [← hL]
    ring
  rw [hneg]
  field_simp [hpi, hmc]
  ring

/-- A weighted real sine-kernel mode with its phase carried through the
positive/negative complex-exponential split. -/
private lemma phase_kernel_eq_exp_terms_F10656 (q a m : ℕ)
    (hm : 0 < m) (hq : 0 < q) (u : ℝ) :
    U1534.ee ((a * m : ℕ) / (q : ℝ)) *
        ((Real.sin (2 * Real.pi * (m : ℝ) * (u / (q : ℝ))) /
          (Real.pi * (m : ℝ)) : ℝ) : ℂ) =
      (U1534.ee ((a * m : ℕ) / (q : ℝ)) *
        (Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ)))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) +
        (U1534.ee ((a * m : ℕ) / (q : ℝ)) *
          (-Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ)))) *
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) := by
  rw [kernel_eq_exp_terms m q hm hq u]
  unfold U1534.ee
  push_cast
  ring

/-- Split a conductor-indexed sum into its endpoint and higher-conductor
parts, retaining the endpoint's possibly different expression. -/
private lemma sum_conductor_split_F10656 (P : ℝ) (hP : 1 ≤ P)
    (A : ℂ) (B : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, if q = 1 then A else B q) =
      A + ∑ q ∈ Finset.Icc 2 ⌊P⌋₊, B q := by
  by_cases hfloor2 : 2 ≤ ⌊P⌋₊
  · have hset : Finset.Icc 1 ⌊P⌋₊ = insert 1 (Finset.Icc 2 ⌊P⌋₊) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have ht : ∀ q ∈ Finset.Icc 2 ⌊P⌋₊, (if q = 1 then A else B q) = B q := by
      intro q hq
      exact if_neg (by
        have hq' := Finset.mem_Icc.mp hq
        omega)
    rw [Finset.sum_congr rfl ht]
    simp
  · have hfloor : ⌊P⌋₊ = 1 := by
      have hpos : 0 < ⌊P⌋₊ := Nat.floor_pos.mpr hP
      omega
    rw [hfloor]
    norm_num

/-- Scaled positive and negative exponential terms of one mode at zero. -/
private lemma weighted_mode_zero_expansion_F10656 (q a m : ℕ)
    (hm : 0 < m) (hq : 0 < q) (c : ℂ) (u : ℝ) :
    c * U1534.ee ((a * m : ℕ) / (q : ℝ)) *
        ((Real.sin (2 * Real.pi * (m : ℝ) * (u / (q : ℝ))) /
          (Real.pi * (m : ℝ)) : ℝ) : ℂ) =
      (c * (U1534.ee ((a * m : ℕ) / (q : ℝ)) *
        (Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ))))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) +
      (c * (U1534.ee ((a * m : ℕ) / (q : ℝ)) *
        (-Complex.I / (2 * (Real.pi : ℂ) * (m : ℂ))))) *
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) * (u : ℂ)) := by
  have hbase := phase_kernel_eq_exp_terms_F10656 q a m hm hq u
  simpa only [mul_assoc, mul_add] using congrArg (fun z : ℂ => c * z) hbase

/-- Summing the two complex exponentials for every prime-square pair in
 the finite windows, under positivity of `Y`. -/
private lemma weighted_mode_zero_sum_F10656 (q a : ℕ)
    (hq : 0 < q) (X Y P : ℝ) (hY : 0 < Y) (u : ℝ) :
    (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
      (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
        ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
      (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
        ((Real.sin (2 * Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ)) *
          (u / (q : ℝ))) / (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ))) : ℝ) : ℂ))) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
          (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
            (Complex.I / (2 * (Real.pi : ℂ) * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ))))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
            (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ)) * (u : ℂ))) +
        ((((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
          (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
            (-Complex.I / (2 * (Real.pi : ℂ) * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ))))) *
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I *
            (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ)) * (u : ℂ)))) := by
  apply Finset.sum_congr rfl
  intro m1 hm1
  apply Finset.sum_congr rfl
  intro m2 hm2
  have hm20 : 0 < m2 := by
    rcases Nat.eq_zero_or_pos m2 with hzero | hpos
    · subst m2
      have hlo := (Finset.mem_filter.mp hm2).2.1
      norm_num at hlo
      have hp := Real.sqrt_pos.mpr hY
      linarith
    · exact hpos
  have hmsq : 0 < m2 ^ 2 := pow_pos hm20 2
  have hk : 0 < m1 + m2 ^ 2 := by
    exact Nat.add_pos_right m1 hmsq
  simpa only [Nat.cast_add, Nat.cast_pow, Int.cast_add, Int.cast_pow,
    Int.cast_natCast, mul_assoc, mul_add, ← Complex.exp_add] using
    weighted_mode_zero_expansion_F10656 q a (m1 + m2 ^ 2) hk hq
      (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
        ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) u

/-- Boolean-indexed form of the two exponentials of each zero mode. -/
private lemma weighted_mode_zero_bool_F10656 (q a : ℕ)
    (hq : 0 < q) (X Y P : ℝ) (hY : 0 < Y) (u : ℝ) :
    (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
      (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
        ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
      (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
        ((Real.sin (2 * Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ)) *
          (u / (q : ℝ))) / (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ))) : ℝ) : ℂ))) =
      ∑ b : Bool, ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
          (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
            (if b then Complex.I / (2 * (Real.pi : ℂ) *
                (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)))
              else -Complex.I / (2 * (Real.pi : ℂ) *
                (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)))))) *
          Complex.exp ((if b then
            -(2 * (Real.pi : ℂ) * Complex.I *
              (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ))
            else 2 * (Real.pi : ℂ) * Complex.I *
              (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ)) * (u : ℂ))) := by
  rw [weighted_mode_zero_sum_F10656 q a hq X Y P hY u, Fintype.sum_bool]
  simp [Finset.sum_add_distrib]

/-- The endpoint-filtered arc-pair index set splits into its one surviving
endpoint and the coprime residues at conductors at least two. -/
private lemma filtered_arc_pairs_sum_split_F10656 (P : ℝ) (hP : 1 ≤ P)
    (F : (ℕ × ℕ) → ℂ) :
    (∑ v ∈ (arcPairs P).filter (fun v => v.1 = 1 → v.2 = 0), F v) =
      F (1, 0) + ∑ q ∈ Finset.Icc 2 ⌊P⌋₊,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F (q, a) := by
  classical
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
  rw [← sum_conductor_split_F10656 P hP (F (1, 0))
    (fun q => ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F (q, a))]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.sum_filter]
  rw [Finset.mem_Icc] at hq
  by_cases hq1 : q = 1
  · subst q
    simp only [Prod.fst, Prod.snd, if_pos, true_implies, ite_true]
    have hzero : 0 ∈ (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ 1 ∧ Nat.Coprime a 1) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, Nat.zero_le _, Nat.coprime_one_right 0⟩
      have hp := Nat.floor_pos.mpr hP
      omega
    rw [Finset.sum_eq_single_of_mem 0 hzero]
    · simp
    · intro a ha ha0
      simp [ha0]
  · have hq2 : 2 ≤ q := by omega
    simp only [Prod.fst, Prod.snd, hq1, false_implies, ite_true, if_neg]
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ q ∧ Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
        rintro rfl
        rw [Nat.coprime_self] at h3
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1.le, h2⟩
    rw [hset]
    simp only [if_false]

/-- Every prime-square pair on a nonempty square window has strictly positive
natural frequency. -/
private lemma pair_frequency_pos_F10656 {X Y : ℝ} (hY : 0 < Y)
    {m1 m2 : ℕ} (hm2 : m2 ∈ squareWindow Y) : 0 < m1 + m2 ^ 2 := by
  have hm20 : 0 < m2 := by
    rcases Nat.eq_zero_or_pos m2 with hzero | hpos
    · subst m2
      have hlo := (Finset.mem_filter.mp hm2).2.1
      norm_num at hlo
      have hp := Real.sqrt_pos.mpr hY
      linarith
    · exact hpos
  have hmsq : 0 < m2 ^ 2 := pow_pos hm20 2
  exact Nat.add_pos_right m1 hmsq

/-- The zero-index phase and nonconstant sine kernel in their simplified
natural-frequency form. -/
private lemma zero_outer_mode_eq_F10656 (q a m1 m2 : ℕ)
    (hk : 0 < m1 + m2 ^ 2) (u : ℝ) :
    U1534.ee (-((a * ((0 : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) *
      ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) = 0 then 2 * (u / q) else
        Real.sin (2 * Real.pi *
            (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ) * (u / q)) /
          (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) =
    U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
      ((Real.sin (2 * Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ)) *
        (u / (q : ℝ))) / (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ))) : ℝ) : ℂ) := by
  have hkZ : (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hk.ne'
  have hphase :
      U1534.ee (-((a * ((0 : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) / q) =
        U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) := by
    unfold U1534.ee
    congr 1
    push_cast
    ring
  rw [hphase]
  simp only [sub_zero, if_neg hkZ, Int.cast_add, Int.cast_pow, Int.cast_natCast]

/-- Imaginary part of a positive natural-frequency complex mode. -/
private lemma im_two_pi_I_div_nat_F10656 (q k : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ)).im =
      2 * Real.pi * (k : ℝ) / (q : ℝ) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  simp

/-- Imaginary part of a negative natural-frequency complex mode. -/
private lemma im_neg_two_pi_I_div_nat_F10656 (q k : ℕ) :
    (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ))).im =
      -(2 * Real.pi * (k : ℝ) / (q : ℝ)) := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ)) =
    (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) / (q : ℂ) by ring]
  have h : (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) / (q : ℂ) =
      (((-(2 * Real.pi * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  simp

/-- At an endpoint, equality of negative exponential modes is equality of
natural frequencies. -/
private lemma endpoint_frequency_eq_iff_F10656 (k M : ℕ) (hM : 0 < M) :
    -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ)) ↔ k = M := by
  constructor
  · intro h
    have hi := congrArg Complex.im h
    have hk := im_neg_two_pi_I_div_nat_F10656 1 k
    have hM' := im_neg_two_pi_I_div_nat_F10656 1 M
    norm_num only [Nat.cast_one, div_one] at hk hM'
    rw [hk, hM'] at hi
    have hreal : (k : ℝ) = (M : ℝ) := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hreal
  · rintro rfl
    rfl

/-- Imaginary part of a positively weighted nonconstant sine coefficient. -/
private lemma im_sine_coefficient_F10656 (w : ℝ) (k : ℕ) (hk : 0 < k) :
    (((w : ℝ) : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ)))).im =
      w / (2 * Real.pi * (k : ℝ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : ((w : ℝ) : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ))) =
      (((w / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [hpi, hkC]
  rw [h]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, one_mul, mul_one, add_zero, sub_zero]

/-- The imaginary part of either sign in the zero-index arc expansion. -/
private lemma outer_boolean_frequency_im_F10656 (b : Bool) (q m1 m2 : ℕ) :
    (if b then -(2 * (Real.pi : ℂ) * Complex.I *
      (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ))
      else 2 * (Real.pi : ℂ) * Complex.I *
        (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)) / (q : ℂ)).im =
    if b then -(2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ))
      else 2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ) := by
  cases b <;>
    simp [im_two_pi_I_div_nat_F10656, im_neg_two_pi_I_div_nat_F10656] <;> norm_cast

/-- A candidate exponential-polynomial form of the zero-index outer arc sum. -/
private theorem outer_arc_sum_zero_exponential_F10656 (P X Y : ℝ)
    (hP : 1 ≤ P) (hY : 0 < Y)
    (hnonneg : ∀ v ∈ primeWindow X Y ×ˢ squareWindow Y,
      0 ≤ (1 / Real.log (v.1 : ℝ)) *
        f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ))
    (hpos : ∃ v, v ∈ primeWindow X Y ×ˢ squareWindow Y ∧
      0 < (1 / Real.log (v.1 : ℝ)) *
        f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ)) :
    ∃ (S : Finset (Bool × (ℕ × ℕ) × (ℕ × ℕ)))
      (C Z : (Bool × (ℕ × ℕ) × (ℕ × ℕ)) → ℂ),
      (∀ R : ℝ, 1 < R →
        (∑ v ∈ arcPairs P,
          ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
            (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
          ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
            (Complex.exp (-(Complex.I * (2 * Real.pi * ((0 : ℕ) : ℝ) * β))) : ℂ) *
              (T1 X Y β * T2 Y P β)) =
          ∑ v ∈ S, C v * Complex.exp (Z v * (R⁻¹ : ℂ))) ∧
      ∃ M : ℕ, 0 < M ∧ (∑ v ∈ S.filter (fun v =>
        Z v = -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ))), C v) ≠ 0 := by
  classical
  let A : Finset (ℕ × ℕ) :=
    (arcPairs P).filter (fun v => v.1 = 1 → v.2 = 0)
  let C : (Bool × (ℕ × ℕ) × (ℕ × ℕ)) → ℂ := fun v =>
    (((ArithmeticFunction.moebius v.2.1.1 : ℤ) : ℂ) /
        (Nat.totient v.2.1.1 : ℂ)) *
      (U1534.gaussS v.2.1.1 v.2.1.2 / (Nat.totient v.2.1.1 : ℂ) *
        ((((1 / Real.log (v.2.2.1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2.2.2 : ℝ) : ℝ) : ℂ)) *
          (U1534.ee ((v.2.1.2 * (v.2.2.1 + v.2.2.2 ^ 2) : ℕ) /
              (v.2.1.1 : ℝ)) *
            (if v.1 then
              (Complex.I / (2 * (Real.pi : ℂ) *
                (((v.2.2.1 : ℤ) + ((v.2.2.2 ^ 2 : ℕ) : ℤ) : ℂ))))
            else
              (-Complex.I / (2 * (Real.pi : ℂ) *
                (((v.2.2.1 : ℤ) + ((v.2.2.2 ^ 2 : ℕ) : ℤ) : ℂ))))))))
  let Z : (Bool × (ℕ × ℕ) × (ℕ × ℕ)) → ℂ := fun v => if v.1 then
    -(2 * (Real.pi : ℂ) * Complex.I *
      (((v.2.2.1 : ℤ) + ((v.2.2.2 ^ 2 : ℕ) : ℤ) : ℂ)) / (v.2.1.1 : ℂ))
    else
    2 * (Real.pi : ℂ) * Complex.I *
      (((v.2.2.1 : ℤ) + ((v.2.2.2 ^ 2 : ℕ) : ℤ) : ℂ)) / (v.2.1.1 : ℂ)
  refine ⟨{false, true} ×ˢ (A ×ˢ (primeWindow X Y ×ˢ squareWindow Y)), C, Z, ?_, ?_⟩
  intro R hR
  let F : (ℕ × ℕ) → ℂ := fun r =>
    ((ArithmeticFunction.moebius r.1 : ℤ) : ℂ) / (Nat.totient r.1 : ℂ) *
      (U1534.gaussS r.1 r.2 / (Nat.totient r.1 : ℂ)) *
      (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        (U1534.ee (-((r.2 * ((0 : ℤ) - ((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) : ℤ) : ℝ) /
            (r.1 : ℝ)) *
          ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) = 0 then
              2 * (R⁻¹ / (r.1 : ℝ)) else
            Real.sin (2 * Real.pi *
                (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ) *
              (R⁻¹ / (r.1 : ℝ))) /
              (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)))
  have h_one :
      (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        ((if (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) = 0 then
            2 * R⁻¹ else
          Real.sin (2 * Real.pi *
              (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ) * R⁻¹) /
            (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) - (0 : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) =
        F (1, 0) := by
    dsimp only [F]
    norm_num only [Prod.fst, Prod.snd, Nat.totient_one,
      ArithmeticFunction.moebius_apply_one, BlockSplit628.gaussS_one,
      Int.cast_one, Nat.cast_one, div_one, one_mul]
    apply Finset.sum_congr rfl
    intro m1 hm1
    apply Finset.sum_congr rfl
    intro m2 hm2
    have hk : 0 < m1 + m2 ^ 2 := pair_frequency_pos_F10656 (X := X) (m1 := m1) hY hm2
    have hz := congrArg (fun z : ℂ =>
      (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
        ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) * z)
      (zero_outer_mode_eq_F10656 1 0 m1 m2 hk R⁻¹)
    simpa [U1534.ee] using hz
  rw [outer_arc_sum_kernel_F10656 P R X Y hP hR 0]
  rw [sum_conductor_split_F10656 P hP]
  simp only [Nat.cast_zero]
  rw [h_one, ← filtered_arc_pairs_sum_split_F10656 P hP F]
  have hgroup : (∑ r ∈ A, F r) =
      ∑ r ∈ A, ∑ b : Bool, ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        C (b, r, (m1, m2)) * Complex.exp (Z (b, r, (m1, m2)) * (R⁻¹ : ℂ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rcases r with ⟨q, a⟩
    have hA : (q, a) ∈ (arcPairs P).filter (fun v => v.1 = 1 → v.2 = 0) := hr
    have harc := (Finset.mem_filter.mp hA).1
    have hq : 0 < q := by
      have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp harc).1).1
      have hq1 := (Finset.mem_Icc.mp hmem).1
      omega
    let coeff : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
      (U1534.gaussS q a / (Nat.totient q : ℂ))
    calc
      F (q, a) = coeff * (∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
          ((Real.sin (2 * Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ)) *
            (R⁻¹ / (q : ℝ))) / (Real.pi * (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℝ))) : ℝ) : ℂ))) := by
          dsimp only [F, coeff]
          apply congrArg (fun z : ℂ =>
            (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
              (U1534.gaussS q a / (Nat.totient q : ℂ))) * z)
          apply Finset.sum_congr rfl
          intro m1 hm1
          apply Finset.sum_congr rfl
          intro m2 hm2
          exact congrArg (fun z : ℂ =>
            (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
              ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) * z)
            (zero_outer_mode_eq_F10656 q a m1 m2
              (pair_frequency_pos_F10656 (X := X) (m1 := m1) hY hm2) R⁻¹)
      _ = _ := by
        refine (congrArg (fun z : ℂ => coeff * z)
          (weighted_mode_zero_bool_F10656 q a hq X Y P hY R⁻¹)).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _hb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m1 _hm1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m2 _hm2
        cases b <;> simp [coeff, C, Z, mul_assoc]
  rw [hgroup]
  simp only [Finset.sum_product]
  rw [show {false, true} = (Finset.univ : Finset Bool) by decide, Finset.sum_comm]
  let w : (ℕ × ℕ) → ℝ := fun v =>
    (1 / Real.log (v.1 : ℝ)) *
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ)
  let W : Finset (ℕ × ℕ) := (primeWindow X Y ×ˢ squareWindow Y).filter
    (fun v => 0 < w v)
  let K : Finset ℕ := W.image (fun v => v.1 + v.2 ^ 2)
  obtain ⟨p, hp, hwp⟩ := hpos
  have hWne : W.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hwp⟩⟩
  have hKne : K.Nonempty := hWne.image _
  let M : ℕ := K.max' hKne
  have hMmem : M ∈ K := Finset.max'_mem K hKne
  obtain ⟨v0, hv0W, hv0M⟩ := Finset.mem_image.mp hMmem
  have hv0 := Finset.mem_filter.mp hv0W
  have hM : 0 < M := by
    rw [← hv0M]
    exact pair_frequency_pos_F10656 (X := X) (m1 := v0.1) hY
      (Finset.mem_product.mp hv0.1).2
  refine ⟨M, hM, ?_⟩
  have hmax (v : ℕ × ℕ) (hv : v ∈ W) : v.1 + v.2 ^ 2 ≤ M := by
    exact Finset.le_max' K (v.1 + v.2 ^ 2) (Finset.mem_image_of_mem _ hv)
  have hendpoint : (1, 0) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, fun _ => rfl⟩
    simp [arcPairs, Nat.floor_pos.mpr hP, hP]
  have hzero_weight {m1 m2 : ℕ}
      (hpair : (m1, m2) ∈ primeWindow X Y ×ˢ squareWindow Y)
      (hw : ¬ 0 < w (m1, m2)) : w (m1, m2) = 0 := by
    exact le_antisymm (le_of_not_gt hw) (hnonneg (m1, m2) hpair)
  have htarget : (-(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ))).im =
      -(2 * Real.pi * (M : ℝ)) := by
    have hh := im_neg_two_pi_I_div_nat_F10656 1 M
    norm_num only [Nat.cast_one, div_one] at hh
    exact hh
  let T : Finset (Bool × (ℕ × ℕ) × (ℕ × ℕ)) :=
    {true} ×ˢ ({(1, 0)} ×ˢ
      ((primeWindow X Y ×ˢ squareWindow Y).filter (fun v => v.1 + v.2 ^ 2 = M)))
  have hsub : T ⊆ ({false, true} ×ˢ (A ×ˢ (primeWindow X Y ×ˢ squareWindow Y))).filter
      (fun v => Z v = -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ))) := by
    intro i hi
    rcases i with ⟨b, ⟨q, a⟩, ⟨m1, m2⟩⟩
    have hb : b = true := Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
    subst b
    have hi2 := (Finset.mem_product.mp hi).2
    have hqa : q = 1 ∧ a = 0 := Prod.mk.inj
      (Finset.mem_singleton.mp (Finset.mem_product.mp hi2).1)
    have hpm := (Finset.mem_product.mp hi2).2
    rcases hqa with ⟨rfl, rfl⟩
    rcases Finset.mem_filter.mp hpm with ⟨hpair, hk⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨by simp, Finset.mem_product.mpr ⟨hendpoint, hpair⟩⟩
    · rw [← hk]
      simp [Z]
  have hout : ∀ i ∈ ({false, true} ×ˢ (A ×ˢ (primeWindow X Y ×ˢ squareWindow Y))).filter
        (fun v => Z v = -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ))),
      i ∉ T → C i = 0 := by
    intro i hi hin
    rcases i with ⟨b, ⟨q, a⟩, ⟨m1, m2⟩⟩
    have hz := (Finset.mem_filter.mp hi).2
    have hS := (Finset.mem_filter.mp hi).1
    have hA := (Finset.mem_product.mp (Finset.mem_product.mp hS).2).1
    have hpair := (Finset.mem_product.mp (Finset.mem_product.mp hS).2).2
    have harc := (Finset.mem_filter.mp hA).1
    simp only [Prod.fst, Prod.snd] at hA harc hpair
    have hq : 0 < q := by
      have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp harc).1).1
      have hq1 := (Finset.mem_Icc.mp hmem).1
      omega
    have htarget' := htarget
    cases b with
    | false =>
        exfalso
        have hi0 := congrArg Complex.im hz
        have hmode : (Z (false, (q, a), (m1, m2))).im =
            2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ) := by
          simpa [Z] using (outer_boolean_frequency_im_F10656 false q m1 m2)
        rw [hmode, htarget'] at hi0
        have hf : 0 ≤ 2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ) := by
          positivity
        have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hpos : 0 < 2 * Real.pi * (M : ℝ) := by positivity
        linarith
    | true =>
        by_cases hq1 : q = 1
        · subst q
          have ha : a = 0 := (Finset.mem_filter.mp hA).2 rfl
          subst a
          have hk : m1 + m2 ^ 2 = M := by
            apply (endpoint_frequency_eq_iff_F10656 _ _ hM).mp
            simpa [Z] using hz
          exfalso
          apply hin
          apply Finset.mem_product.mpr
          refine ⟨by simp, ?_⟩
          apply Finset.mem_product.mpr
          refine ⟨by simp, ?_⟩
          exact Finset.mem_filter.mpr ⟨hpair, hk⟩
        · have hq2 : 2 ≤ q := by omega
          by_cases hwp : 0 < w (m1, m2)
          · exfalso
            have hkM := hmax (m1, m2) (Finset.mem_filter.mpr ⟨hpair, hwp⟩)
            have hi0 := congrArg Complex.im hz
            have hmode : (Z (true, (q, a), (m1, m2))).im =
                -(2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ)) := by
              simpa [Z] using (outer_boolean_frequency_im_F10656 true q m1 m2)
            rw [hmode, htarget'] at hi0
            have hk0 : 0 < m1 + m2 ^ 2 :=
              pair_frequency_pos_F10656 (X := X) (m1 := m1) hY
                (Finset.mem_product.mp hpair).2
            have hkR : (0 : ℝ) < ((m1 + m2 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk0
            have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
            have hqR2 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
            have hkMR : ((m1 + m2 ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
            have hfk : 2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ) <
                2 * Real.pi * (M : ℝ) := by
              have hmul : 2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) ≤
                  2 * Real.pi * (M : ℝ) := by
                exact mul_le_mul_of_nonneg_left hkMR (by positivity)
              have hmaxpos : 0 < 2 * Real.pi * (M : ℝ) := by positivity
              calc
                2 * Real.pi * ((m1 + m2 ^ 2 : ℕ) : ℝ) / (q : ℝ) ≤
                    (2 * Real.pi * (M : ℝ)) / (q : ℝ) :=
                  div_le_div_of_nonneg_right hmul hqR.le
                _ < 2 * Real.pi * (M : ℝ) := by
                  rw [div_lt_iff₀ hqR]
                  nlinarith
            nlinarith
          · have hw0 := hzero_weight hpair hwp
            have hC : C (true, (q, a), (m1, m2)) =
                ((w (m1, m2) : ℝ) : ℂ) *
                  (((((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) *
                    (U1534.gaussS q a / (Nat.totient q : ℂ))) *
                    (U1534.ee ((a * (m1 + m2 ^ 2) : ℕ) / (q : ℝ)) *
                      (Complex.I / (2 * (Real.pi : ℂ) *
                        (((m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℂ)))))) := by
              dsimp only [C, w]
              simp only [ite_true]
              push_cast
              ring
            have hwC : ((w (m1, m2) : ℝ) : ℂ) = 0 := by rw [hw0]; rfl
            rw [hC, hwC, zero_mul]
  have hsum : (∑ v ∈ ({false, true} ×ˢ (A ×ˢ (primeWindow X Y ×ˢ squareWindow Y))).filter
          (fun v => Z v = -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ))), C v) =
      ∑ v ∈ T, C v := (Finset.sum_subset hsub hout).symm
  rw [hsum]
  have him_nonneg (i : Bool × (ℕ × ℕ) × (ℕ × ℕ)) (hi : i ∈ T) : 0 ≤ (C i).im := by
    rcases i with ⟨b, ⟨q, a⟩, ⟨m1, m2⟩⟩
    have hb : b = true := Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
    subst b
    have hi2 := (Finset.mem_product.mp hi).2
    have hqa : q = 1 ∧ a = 0 := Prod.mk.inj
      (Finset.mem_singleton.mp (Finset.mem_product.mp hi2).1)
    have hpm := (Finset.mem_product.mp hi2).2
    rcases hqa with ⟨rfl, rfl⟩
    rcases Finset.mem_filter.mp hpm with ⟨hpair, hk⟩
    have hw := hnonneg (m1, m2) hpair
    have him : (C (true, (1, 0), (m1, m2))).im =
        w (m1, m2) / (2 * Real.pi * (M : ℝ)) := by
      have hC : C (true, (1, 0), (m1, m2)) =
          ((w (m1, m2) : ℝ) : ℂ) *
            (Complex.I / (2 * (Real.pi : ℂ) * (M : ℂ))) := by
        rw [← hk]
        simp [C, w, U1534.ee, BlockSplit628.gaussS_one, Nat.cast_add, Nat.cast_pow, mul_assoc]
      rw [hC, im_sine_coefficient_F10656 (w (m1, m2)) M hM]
    rw [him]
    exact div_nonneg hw (by positivity)
  have hi0 : (true, (1, 0), (v0.1, v0.2)) ∈ T := by
    apply Finset.mem_product.mpr
    refine ⟨by simp, ?_⟩
    apply Finset.mem_product.mpr
    refine ⟨by simp, ?_⟩
    exact Finset.mem_filter.mpr ⟨hv0.1, hv0M⟩
  have hposim : 0 < (C (true, (1, 0), (v0.1, v0.2))).im := by
    have him : (C (true, (1, 0), (v0.1, v0.2))).im =
        w (v0.1, v0.2) / (2 * Real.pi * (M : ℝ)) := by
      have hC : C (true, (1, 0), (v0.1, v0.2)) =
          ((w (v0.1, v0.2) : ℝ) : ℂ) *
            (Complex.I / (2 * (Real.pi : ℂ) * (M : ℂ))) := by
        rw [← hv0M]
        simp [C, w, U1534.ee, BlockSplit628.gaussS_one, Nat.cast_add, Nat.cast_pow, mul_assoc]
      rw [hC, im_sine_coefficient_F10656 (w (v0.1, v0.2)) M hM]
    rw [him]
    exact div_pos hv0.2 (by positivity)
  have hsumim : 0 < (∑ v ∈ T, C v).im := by
    simp only [Complex.im_sum]
    exact Finset.sum_pos' him_nonneg ⟨(true, (1, 0), (v0.1, v0.2)), hi0, hposim⟩
  exact fun h => by rw [h] at hsumim; simp at hsumim

/-- A nondegenerate pair of admissible low-theta radii, written in the original
parameters rather than in a specialized numerical exponent. -/
private theorem low_theta_radius_interval_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η)
    (hηlt : 2 / 3 + η < 1) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∃ H1 H2 : ℝ,
        (Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H1) ∧ H1 ≤ Y * P ^ (-4 : ℤ) ∧
        (Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H2) ∧ H2 ≤ Y * P ^ (-4 : ℤ) ∧
        0 < H1 ∧ 0 < H2 ∧ H1 < H2 ∧ 0 < P ∧ 1 ≤ P ∧
        0 < P / H2 ∧ P / H2 < P / H1 := by
  obtain ⟨Xw, hw⟩ := low_theta_weight_support_F10656 hB hε hε' hη
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨max Xw X9, ?_⟩
  intro X hX
  dsimp only
  have hY16 := (hw X ((le_max_left _ _).trans hX)).1
  have hP1 := (hparams X ((le_max_right _ _).trans hX)).2.1
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hP0 : 0 < P := by linarith
  have hl0 : 0 < Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) :=
    mul_pos (Real.rpow_pos_of_pos hY0 _) (zpow_pos hP0 _)
  have hu0 : 0 < Y * P ^ (-4 : ℤ) := mul_pos hY0 (zpow_pos hP0 _)
  have hLH : Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) < Y * P ^ (-4 : ℤ) := by
    have hy : Y ^ (2 / 3 + η : ℝ) < Y := by
      calc
        Y ^ (2 / 3 + η : ℝ) < Y ^ (1 : ℝ) :=
          (Real.rpow_lt_rpow_left_iff hY1).2 hηlt
        _ = Y := Real.rpow_one Y
    exact mul_lt_mul_of_pos_right hy (zpow_pos hP0 _)
  refine ⟨Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ),
    (Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) + Y * P ^ (-4 : ℤ)) / 2,
    le_rfl, hLH.le, by linarith, by linarith, hl0, by linarith,
    by linarith, hP0, hP1, div_pos hP0 (by linarith), ?_⟩
  apply (div_lt_div_iff₀ (by linarith : 0 <
    (Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) + Y * P ^ (-4 : ℤ)) / 2)
    (by linarith : 0 < Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ))).2
  nlinarith [mul_lt_mul_of_pos_left hLH hP0]

/-- A putative original L8 eventual assertion is incompatible with the
nonconstant zero-index outer exponential polynomial. -/
private theorem LEAF_L8_eventual_contradiction_F10656 {B ε η : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η)
    (hηlt : 2 / 3 + η < 1)
    (hL8 : ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) : False := by
  obtain ⟨X8, hL8'⟩ := hL8
  obtain ⟨Xg, hg⟩ := tail_arc_sum_general hB hε hε' hη
  obtain ⟨Xr, hr⟩ := low_theta_outer_radius_gt_one_F10656 hB hε hε' hη
  obtain ⟨Xw, hw⟩ := low_theta_weight_support_F10656 hB hε hε' hη
  obtain ⟨Xi, hi⟩ := low_theta_radius_interval_F10656 hB hε hε' hη hηlt
  let X := max X8 (max Xg (max Xr (max Xw Xi)))
  have hX8 : X8 ≤ X := le_max_left _ _
  have hXg : Xg ≤ X := (le_max_left Xg (max Xr (max Xw Xi))).trans
    (le_max_right X8 (max Xg (max Xr (max Xw Xi))))
  have hXr : Xr ≤ X := (le_max_left Xr (max Xw Xi)).trans
    ((le_max_right Xg (max Xr (max Xw Xi))).trans
      (le_max_right X8 (max Xg (max Xr (max Xw Xi)))))
  have hXw : Xw ≤ X := (le_max_left Xw Xi).trans
    ((le_max_right Xr (max Xw Xi)).trans
      ((le_max_right Xg (max Xr (max Xw Xi))).trans
        (le_max_right X8 (max Xg (max Xr (max Xw Xi))))))
  have hXi : Xi ≤ X := (le_max_right Xw Xi).trans
    ((le_max_right Xr (max Xw Xi)).trans
      ((le_max_right Xg (max Xr (max Xw Xi))).trans
        (le_max_right X8 (max Xg (max Xr (max Xw Xi))))))
  have hww := hw X hXw
  dsimp only at hww
  obtain ⟨hY16, hYX, hnonneg, hpos⟩ := hww
  obtain ⟨H1, H2, hl1, hu1, hl2, hu2, h10, h20, h12, hP0, hP1, ha0, hab⟩ :=
    hi X hXi
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY0 : 0 < Y := by linarith
  let d : ℂ := -termA X Y H1 P 0
  let a : ℝ := P / H2
  let b : ℝ := P / H1
  obtain ⟨S, C, Z, hrep, M, hM, hcoef⟩ :=
    outer_arc_sum_zero_exponential_F10656 P X Y hP1 hY0 hnonneg hpos
  have hab' : a < b := hab
  have hconst : ∀ t ∈ Set.Icc a b, (∑ i ∈ S, C i * Complex.exp (Z i * (t : ℂ))) + d = 0 := by
    intro t ht
    have hat : a ≤ t := ht.1
    have htb : t ≤ b := ht.2
    have ht0 : 0 < t := ha0.trans_le hat
    let Ht : ℝ := P / t
    have hb0 : 0 < b := ha0.trans hab'
    have hlow1 : P / b ≤ P / t :=
      (div_le_div_iff₀ hb0 ht0).2 (mul_le_mul_of_nonneg_left htb hP0.le)
    have hhigh1 : P / t ≤ P / a :=
      (div_le_div_iff₀ ht0 ha0).2 (mul_le_mul_of_nonneg_left hat hP0.le)
    have hPB : P / (P / H1) = H1 := by
      field_simp [hP0.ne', h10.ne']
      exact div_self hP0.ne'
    have hPA : P / (P / H2) = H2 := by
      field_simp [hP0.ne', h20.ne']
      exact div_self hP0.ne'
    have hlow1' : H1 ≤ P / t := by simpa only [b, hPB] using hlow1
    have hhigh1' : P / t ≤ H2 := by simpa only [a, hPA] using hhigh1
    have hlo : Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) ≤ Ht := by
      simpa [Ht] using hl1.trans hlow1'
    have hhi : Ht ≤ Y * P ^ (-4 : ℤ) := by
      simpa [Ht] using hhigh1'.trans hu2
    have hleaf := hL8' X Ht hX8 hlo hhi 0
    have hrad := hr X Ht hXr hlo hhi
    have hpoly := hrep (Ht / P) hrad
    have hPa : (Ht / P)⁻¹ = t := by
      dsimp [Ht]
      field_simp [hP0.ne', ht0.ne']
      exact div_self hP0.ne'
    have hPaC : (((Ht / P : ℝ) : ℂ)⁻¹) = (t : ℂ) := by
      rw [← Complex.ofReal_inv, ← hPa]
    rw [hPaC] at hpoly
    dsimp only [Y, P] at hpoly
    simp only [mul_assoc] at hpoly hleaf
    rw [← hleaf] at hpoly
    have hterm : termA X Y Ht P 0 = termA X Y H1 P 0 := by
      have ha := hg X Ht hXg hlo hhi 0
      have hb := hg X H1 hXg hl1 hu1 0
      exact ha.trans hb.symm
    dsimp [d]
    rw [← hpoly, hterm]
    simp

  have hw : -(2 * (Real.pi : ℂ) * Complex.I * (M : ℂ)) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hM.ne')
  exact hcoef (exp_sum_fiber_eq_zero_const S C Z d hab' hconst hw)

/-- The original eventual L8 proposition is false, as exhibited by the
nonconstant exponential-polynomial obstruction at `B = 1`, `ε = 1/2`, and
`η = 1/6`. This proof uses none of the existing low-theta leaf assumptions. -/
private theorem LEAF_L8_arc_sum_low_theta_false_F10656 :
    ¬ (∀ {B ε η : ℝ}, 0 < B → 0 < ε → ε ≤ 5 / 6 → 0 < η →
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
                    T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
  intro h
  exact LEAF_L8_eventual_contradiction_F10656
    (B := 1) (ε := 1 / 2) (η := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h (by norm_num) (by norm_num) (by norm_num) (by norm_num))

