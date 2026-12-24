/-
Jia 1996 pages 270, 274 and 275, Lemma 25 and display 65 on page 286.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The two source transfers remain OPEN. The assembly is CONDITIONAL.
-/
import LeanLab.Languasco2004.GroupSplit548
import LeanLab.Languasco2004.Numeric548
import LeanLab.Languasco2004.Decomp316a
namespace LeanLab.Languasco2004.Decomp567a
open Finset Real Decomp279a Decomp316c GroupSplit548 Numeric548 Integral548
noncomputable section
attribute [local instance] Classical.propDecidable
/-- Page 263 display 48 and page 270: the integer model S of B_d and z.
The prime divisors used for this model are all primes below z. -/
def roughCount (Y : ℝ) (d : ℕ) (z : ℝ) : ℕ :=
  ((range (⌊2 * Y⌋₊ + 1)).filter (fun a : ℕ =>
    Y < (a : ℝ) ∧ (a : ℝ) ≤ 2 * Y ∧ d ∣ a ∧
    ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ a)).card
/-- Pages 270 and 274: the rough integer model for the selected region 47.
The finite caps and region selection are the caps of pieceSum. -/
def roughModel47 (N Y : ℝ) (n : ℕ) : ℝ :=
  singular n / Real.log N *
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧
      Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y)),
      ∑ q ∈ (range (n + 1)).filter (fun q : ℕ => q.Prime ∧
        Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ)))),
        if groupOf (regionIndex Y p q) = 2 ∧ regionIndex Y p q = 47
          then (roughCount Y (p * q) q : ℝ) else 0
/-- Page 275: the exact numerical coefficient before its printed rounding. -/
def integral47 : ℝ := ∫ t in (11 / 27 : ℝ)..(34 / 81), inner47 t
set_option maxHeartbeats 0
private lemma theta_eventually_asymp_q7w3z (η : ℝ) (hη : 0 < η) : ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → (1 - η) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + η) * x := by
  obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
  let η1 : ℝ := η / 4
  have hη1 : 0 < η1 := by dsimp [η1]; linarith
  have hpsi_ev : ∀ᶠ x : ℝ in Filter.atTop, |Chebyshev.psi x - x| ≤ η1 * x := by
    have hlog : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt x) Filter.atTop Filter.atTop := by
      have h := _root_.tendsto_rpow_atTop (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)
      simpa [Real.sqrt_eq_rpow] using h
    have hctop : Filter.Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc (hsqrt.comp hlog)
    have hneg : Filter.Tendsto (fun x : ℝ => -(c * Real.sqrt (Real.log x))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hctop
    have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(c * Real.sqrt (Real.log x)))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    let K0 : ℝ := max K 0
    have hK0nn : 0 ≤ K0 := le_max_right _ _
    have hδpos : 0 < η1 / (K0 + 1) := by positivity
    have hδev : ∀ᶠ x : ℝ in Filter.atTop, dist (Real.exp (-(c * Real.sqrt (Real.log x)))) 0 < η1 / (K0 + 1) :=
      Metric.tendsto_nhds.mp hexp (η1 / (K0 + 1)) hδpos
    filter_upwards [hδev, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    rw [Real.dist_eq, sub_zero] at hx
    have hxnn : 0 ≤ x := by linarith
    have hexppos : 0 < Real.exp (-(c * Real.sqrt (Real.log x))) := Real.exp_pos _
    have hexp_le : Real.exp (-(c * Real.sqrt (Real.log x))) ≤ η1 / (K0 + 1) := by
      rw [abs_of_pos hexppos] at hx
      exact hx.le
    have hKx : |Chebyshev.psi x - x| ≤ K * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by simpa [neg_mul] using hK x hx2
    have hKle : K ≤ K0 := le_max_left _ _
    have hstep1 : |Chebyshev.psi x - x| ≤ K0 * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
      calc |Chebyshev.psi x - x|
          ≤ K * x * Real.exp (-(c * Real.sqrt (Real.log x))) := hKx
        _ = K * (x * Real.exp (-(c * Real.sqrt (Real.log x)))) := by ring
        _ ≤ K0 * (x * Real.exp (-(c * Real.sqrt (Real.log x)))) :=
            mul_le_mul_of_nonneg_right hKle (mul_nonneg hxnn hexppos.le)
        _ = K0 * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by ring
    have hstep2 : K0 * x * Real.exp (-(c * Real.sqrt (Real.log x))) ≤ η1 * x := by
      have h1 : K0 * x * Real.exp (-(c * Real.sqrt (Real.log x))) ≤ K0 * x * (η1 / (K0 + 1)) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hK0nn hxnn)
      have h2 : K0 * x * (η1 / (K0 + 1)) = (K0 / (K0 + 1)) * (η1 * x) := by
        have hne : K0 + 1 ≠ 0 := by positivity
        field_simp [hne]
        try ring
      have h3 : K0 / (K0 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc K0 * x * Real.exp (-(c * Real.sqrt (Real.log x))) ≤ K0 * x * (η1 / (K0 + 1)) := h1
        _ = (K0 / (K0 + 1)) * (η1 * x) := h2
        _ ≤ 1 * (η1 * x) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = η1 * x := by ring
    exact hstep1.trans hstep2
  have hgap_ev : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.psi x - Chebyshev.theta x ≤ η1 * x := by
    have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have h := Real.log_le_rpow_div hx0 (show (0 : ℝ) < (1 / 4 : ℝ) by norm_num)
      have h' : x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * x ^ (1 / 4 : ℝ) := by ring
      rwa [h'] at h
    have hsmall_ev : ∀ᶠ x : ℝ in Filter.atTop, 8 * x ^ (3 / 4 : ℝ) ≤ η1 * x := by
      have hbase : 0 < 32 / η1 := by positivity
      filter_upwards [Filter.eventually_ge_atTop
        (max (1 : ℝ) ((32 / η1) ^ (4 : ℕ)))] with x hx
      have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hxT : (32 / η1) ^ (4 : ℕ) ≤ x := (le_max_right _ _).trans hx
      have hpow : 32 / η1 ≤ x ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow
          (pow_nonneg (div_nonneg (by norm_num) hη1.le) 4) hxT
          (show (0 : ℝ) ≤ (1 / 4 : ℝ) by norm_num)
        have heq : ((32 / η1) ^ (4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 32 / η1 := by
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul hbase.le]
          rw [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
        rwa [heq] at h
      have hmul : (32 / η1) * x ^ (3 / 4 : ℝ) ≤ x := by
        have hx34 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
        have h := mul_le_mul_of_nonneg_right hpow hx34
        calc (32 / η1) * x ^ (3 / 4 : ℝ)
            ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := h
          _ = x ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := (Real.rpow_add hx0 _ _).symm
          _ = x := by rw [show (1 / 4 : ℝ) + (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hfin : 8 * x ^ (3 / 4 : ℝ) ≤ (η1 / 4) * x := by
        have h := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ η1 / 4)
        have heq : (η1 / 4) * ((32 / η1) * x ^ (3 / 4 : ℝ)) = 8 * x ^ (3 / 4 : ℝ) := by
          field_simp [ne_of_gt hη1]
          try ring
        rwa [heq] at h
      have hle : (η1 / 4) * x ≤ η1 * x := by
        have h4 : η1 / 4 ≤ η1 := by linarith
        exact mul_le_mul_of_nonneg_right h4 hx0.le
      exact le_trans hfin hle
    filter_upwards [hlog_ev, hsmall_ev, Filter.eventually_ge_atTop (1 : ℝ)]
      with x hlogx hsmallx hx1
    have hgap := Chebyshev.psi_sub_theta_le (x := x) hx1
    have hmul := mul_le_mul_of_nonneg_left hlogx
      (show 0 ≤ 2 * Real.sqrt x by positivity)
    have heq : 2 * Real.sqrt x * (4 * x ^ (1 / 4 : ℝ)) = 8 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc 2 * x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ))
          = 8 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
        _ = 8 * x ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) := by
            rw [Real.rpow_add (by linarith : 0 < x)]
        _ = 8 * x ^ (3 / 4 : ℝ) := by congr 1; norm_num
    have hstep : 2 * Real.sqrt x * Real.log x ≤ 8 * x ^ (3 / 4 : ℝ) := by
      calc 2 * Real.sqrt x * Real.log x
          ≤ 2 * Real.sqrt x * (4 * x ^ (1 / 4 : ℝ)) := hmul
        _ = 8 * x ^ (3 / 4 : ℝ) := heq
    exact hgap.trans (hstep.trans hsmallx)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (1 - η) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + η) * x := by
    filter_upwards [hpsi_ev, hgap_ev, Filter.eventually_ge_atTop (2 : ℝ)]
      with x hpsi hgap hx2
    have hx0 : 0 ≤ x := by linarith
    rw [abs_le] at hpsi
    have hpsi_lo : x - η1 * x ≤ Chebyshev.psi x := by linarith [hpsi.1]
    have hpsi_hi : Chebyshev.psi x ≤ x + η1 * x := by linarith [hpsi.2]
    have hθle := Chebyshev.theta_le_psi x
    constructor
    · have hsub : x - 2 * η1 * x ≤ Chebyshev.theta x := by linarith
      have hcoef : (1 - η) * x ≤ x - 2 * η1 * x := by
        have h24 : 2 * η1 ≤ η := by dsimp [η1]; linarith
        have hm := mul_le_mul_of_nonneg_right h24 hx0
        linarith
      linarith
    · have hxη : Chebyshev.psi x ≤ (1 + η) * x := by
        have h1η : η1 ≤ η := by dsimp [η1]; linarith
        have hm := mul_le_mul_of_nonneg_right h1η hx0
        linarith
      linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max X 2, le_max_right _ _, fun x hx => hX x ((le_max_left _ _).trans hx)⟩
private lemma primesLE_union_Ioc_q7w3z (A B : ℕ) (hAB : A ≤ B) : Nat.primesLE B = Nat.primesLE A ∪ (Finset.Ioc A B).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hpB, hpp⟩
    by_cases hpA : p ≤ A
    · exact Or.inl ⟨hpA, hpp⟩
    · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
  · rintro (⟨hpA, hpp⟩ | ⟨⟨_, hpB⟩, hpp⟩)
    · exact ⟨le_trans hpA hAB, hpp⟩
    · exact ⟨hpB, hpp⟩
private lemma primesLE_disjoint_Ioc_q7w3z (A B : ℕ) : Disjoint (Nat.primesLE A) ((Finset.Ioc A B).filter Nat.Prime) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Nat.mem_primesLE.mp hp1).1
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega
private lemma card_prime_Ioc_eq_primeCounting_diff_q7w3z (A B : ℕ) (hAB : A ≤ B) : ((Finset.Ioc A B).filter Nat.Prime).card = Nat.primeCounting B - Nat.primeCounting A := by
  have hunion := primesLE_union_Ioc_q7w3z A B hAB
  have hdisj := primesLE_disjoint_Ioc_q7w3z A B
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  omega
private lemma theta_sub_theta_eq_sum_q7w3z (x : ℝ) (hx : 0 ≤ x) : Chebyshev.theta (2 * x) - Chebyshev.theta x = ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime, Real.log p := by
  have hAB : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hunion := primesLE_union_Ioc_q7w3z ⌊x⌋₊ ⌊2 * x⌋₊ hAB
  have hdisj := primesLE_disjoint_Ioc_q7w3z ⌊x⌋₊ ⌊2 * x⌋₊
  have hsum := congrArg (fun s : Finset ℕ => ∑ p ∈ s, Real.log p) hunion
  rw [Finset.sum_union hdisj] at hsum
  rw [Chebyshev.theta_eq_sum_primesLE (2 * x), Chebyshev.theta_eq_sum_primesLE x]
  linarith
private lemma primeCounting_diff_lower_x_q7w3z (η : ℝ) (hη0 : 0 < η) (hηhalf : η < 1 / 2) : ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → (1 - η) * (x / Real.log x) ≤ ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) := by
  let δ : ℝ := η / 8
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨X0, hX0ge, hθ⟩ := theta_eventually_asymp_q7w3z δ hδ0
  let T : ℝ := 4 * Real.log 2 / η
  have hηne : η ≠ 0 := ne_of_gt hη0
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : 0 < T := by dsimp [T]; positivity
  refine ⟨max (max X0 2) (Real.exp T), le_trans (le_max_right X0 2) (le_max_left _ _), ?_⟩
  intro x hx
  have hxX0 : X0 ≤ x := by
    have h1 : max (max X0 2) (Real.exp T) ≤ x := hx
    exact (le_trans (le_max_left X0 2) (le_max_left _ _)).trans h1
  have hx2 : 2 ≤ x := by
    have h1 : max (max X0 2) (Real.exp T) ≤ x := hx
    exact (le_max_right X0 2).trans ((le_max_left _ _).trans h1)
  have hxExp : Real.exp T ≤ x :=
    (le_max_right _ _).trans hx
  have hlogx : T ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos T) hxExp
    rwa [Real.log_exp] at h
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ (η / 4) * Real.log x := by
    have h1 : (η / 4) * T = Real.log 2 := by
      dsimp [T]
      field_simp [hηne]
      try ring
    have h2 : (η / 4) * T ≤ (η / 4) * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    linarith
  have hlog2xle : Real.log (2 * x) ≤ (1 + η / 4) * Real.log x := by
    have h2x : Real.log (2 * x) = Real.log 2 + Real.log x := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    linarith
  have hlog2xpos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hθ2 := hθ (2 * x) (by linarith)
  have hθx := hθ x hxX0
  have hdiff_eq := theta_sub_theta_eq_sum_q7w3z x (by linarith)
  set S : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime with hS
  have hsum_le : (∑ p ∈ S, Real.log p) ≤ (S.card : ℝ) * Real.log (2 * x) := by
    have hle : ∀ p ∈ S, Real.log p ≤ Real.log (2 * x) := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
      have hp_le : (p : ℝ) ≤ 2 * x := by
        have h1 : p ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hpI).2
        have h2 : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x :=
          Nat.floor_le (by linarith)
        exact le_trans (by exact_mod_cast h1) h2
      exact Real.log_le_log hp0 hp_le
    calc (∑ p ∈ S, Real.log p) ≤ ∑ _p ∈ S, Real.log (2 * x) :=
          Finset.sum_le_sum hle
      _ = (S.card : ℝ) * Real.log (2 * x) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_ge : (1 - 3 * δ) * x ≤ Chebyshev.theta (2 * x) - Chebyshev.theta x := by
    linarith [hθ2.1, hθx.2]
  have hcard_le : (1 - 3 * δ) * x ≤ (S.card : ℝ) * Real.log (2 * x) := by
    rw [hdiff_eq] at hdiff_ge
    exact hdiff_ge.trans hsum_le
  have hcard_ge : (1 - 3 * δ) * x / Real.log (2 * x) ≤ (S.card : ℝ) :=
    (div_le_iff₀ hlog2xpos).mpr hcard_le
  have hlog2x_le : Real.log (2 * x) ≤ (1 + η / 4) * Real.log x := hlog2xle
  have h1ηfac : 0 < 1 + η / 4 := by linarith
  have hfac : 0 < (1 + η / 4) * Real.log x := mul_pos h1ηfac hlogxpos
  have hδeq : δ = η / 8 := rfl
  have hstep : (1 - 3 * δ) * x / ((1 + η / 4) * Real.log x) ≤ (1 - 3 * δ) * x / Real.log (2 * x) := by
    have ha : 0 ≤ (1 - 3 * δ) * x := by
      have hpos1 : 0 < 1 - 3 * δ := by rw [hδeq]; nlinarith [hηhalf]
      exact mul_nonneg hpos1.le (by linarith)
    exact div_le_div_of_nonneg_left ha hlog2xpos hlog2x_le
  have hratio : (1 - η) * (x / Real.log x) ≤ (1 - 3 * δ) * x / ((1 + η / 4) * Real.log x) := by
    have hcoef : 1 - η ≤ (1 - 3 * δ) / (1 + η / 4) := by
      rw [le_div_iff₀ h1ηfac]
      rw [hδeq]
      nlinarith [hη0.le]
    have hxlog : 0 ≤ x / Real.log x := by positivity
    have h1 : (1 - η) * (x / Real.log x) ≤ ((1 - 3 * δ) / (1 + η / 4)) * (x / Real.log x) :=
      mul_le_mul_of_nonneg_right hcoef hxlog
    have h2 : ((1 - 3 * δ) / (1 + η / 4)) * (x / Real.log x) = (1 - 3 * δ) * x / ((1 + η / 4) * Real.log x) := by
      field_simp [ne_of_gt hlogxpos, ne_of_gt hfac, ne_of_gt h1ηfac]
      try ring
    rwa [h2] at h1
  have hAB_x : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hcard_eq : S.card = Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ := by
    rw [hS]
    exact card_prime_Ioc_eq_primeCounting_diff_q7w3z ⌊x⌋₊ ⌊2 * x⌋₊ hAB_x
  have hcast : (S.card : ℝ) = ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) := by rw [hcard_eq]
  calc (1 - η) * (x / Real.log x)
      ≤ (1 - 3 * δ) * x / ((1 + η / 4) * Real.log x) := hratio
    _ ≤ (1 - 3 * δ) * x / Real.log (2 * x) := hstep
    _ ≤ (S.card : ℝ) := hcard_ge
    _ = ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) := hcast
private lemma log_log_sub_integral_q7w3z {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : Real.log (Real.log b) - Real.log (Real.log a) = ∫ x in a..b, 1 / (x * Real.log x) := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.log continuousOn_id
      intro x hx
      exact ne_of_gt (show 0 < x by linarith [hx.1])
    · intro x hx
      exact mul_ne_zero (by linarith [hx.1])
        (ne_of_gt (Real.log_pos (by linarith [hx.1])))
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx2 : 2 ≤ x := ha.trans hx.1
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x ≠ 1 := by linarith
    have hxm1 : x ≠ -1 := by linarith
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h := Real.hasDerivAt_log_log hx0 hx1 hxm1
    convert h using 1
    field_simp [hx0, hl]
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.log x)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
private lemma prime_recip_abel_identity_q7w3z {L V : ℕ} (hL : 2 ≤ L) (hLV : L ≤ V) : (∑ p ∈ (Finset.Ioc L V).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) = (Nat.primeCounting V : ℝ) / (V : ℝ) - (Nat.primeCounting L : ℝ) / (L : ℝ) + ∫ t in (L : ℝ)..(V : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  let c : ℕ → ℝ := fun k => if k.Prime then 1 else 0
  have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLVreal : (L : ℝ) ≤ (V : ℝ) := by exact_mod_cast hLV
  have hsum_c : ∀ n : ℕ, (∑ k ∈ Finset.Icc 0 n, c k) = (Nat.primeCounting n : ℝ) := by
    intro n
    have h1 : (∑ k ∈ Finset.Icc 0 n, c k) = (((Finset.Icc 0 n).filter Nat.Prime).card : ℝ) := by
      dsimp [c]
      exact Finset.sum_boole (fun k : ℕ => k.Prime) (Finset.Icc 0 n)
    rw [h1]
    have h2 : (Finset.Icc 0 n).filter Nat.Prime = Nat.primesLE n := by
      rw [Nat.primesLE_eq_filter_Icc_zero]
    rw [h2, Nat.primesLE_card_eq_primeCounting]
  have hf_diff : ∀ t ∈ Set.Icc (L : ℝ) (V : ℝ), DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : (2 : ℝ) ≤ t := hL2R.trans ht.1
      linarith
    exact (hasDerivAt_inv (𝕜 := ℝ) ht0).differentiableAt
  have hf_int : MeasureTheory.IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc (L : ℝ) (V : ℝ)) := by
    rw [deriv_inv' (𝕜 := ℝ)]
    refine ContinuousOn.integrableOn_Icc fun z hz => ?_
    have hz2 : (2 : ℝ) ≤ z := hL2R.trans hz.1
    have hz0 : z ≠ 0 := by linarith
    have hcont : ContinuousAt (fun z : ℝ => -(z ^ 2)⁻¹) z := by
      have hsq : ContinuousAt (fun z : ℝ => z ^ 2) z := continuousAt_id.pow 2
      exact ContinuousAt.neg (ContinuousAt.inv₀ hsq (pow_ne_zero 2 hz0))
    exact hcont.continuousWithinAt
  have habel := sum_mul_eq_sub_sub_integral_mul'
    (f := fun x : ℝ => x⁻¹) (c := c) hLV hf_diff hf_int
  have hLHS : (∑ k ∈ Finset.Ioc L V, (k : ℝ)⁻¹ * c k) = ∑ p ∈ (Finset.Ioc L V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpp : p.Prime
    · simp [c, hpp, one_div]
    · simp [c, hpp]
  rw [← hLHS, habel]
  rw [hsum_c V, hsum_c L]
  rw [← intervalIntegral.integral_of_le hLVreal]
  have hint_congr : ∀ t ∈ Set.uIcc (L : ℝ) (V : ℝ), deriv (fun x : ℝ => x⁻¹) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = -((Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) := by
    intro t ht
    rw [hsum_c ⌊t⌋₊, deriv_inv (𝕜 := ℝ) (x := t)]
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le hLVreal] at ht
      have ht2 : (2 : ℝ) ≤ t := hL2R.trans ht.1
      linarith
    field_simp [ht0]
    try ring
  rw [intervalIntegral.integral_congr hint_congr]
  rw [intervalIntegral.integral_neg]
  rw [sub_neg_eq_add]
  have hVposR : 0 < (V : ℝ) := by linarith
  have hLposR : 0 < (L : ℝ) := by linarith
  have hV0 : (V : ℝ) ≠ 0 := ne_of_gt hVposR
  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLposR
  have h1 : (V : ℝ)⁻¹ * (Nat.primeCounting V : ℝ) = (Nat.primeCounting V : ℝ) / (V : ℝ) := by field_simp [hV0]
  have h2 : (L : ℝ)⁻¹ * (Nat.primeCounting L : ℝ) = (Nat.primeCounting L : ℝ) / (L : ℝ) := by field_simp [hL0]
  rw [h1, h2]
private lemma prime_recip_interval_lower_q7w3z (η : ℝ) (hη0 : 0 < η) (hηhalf : η < 1 / 2) : ∃ X : ℝ, 2 ≤ X ∧ ∀ (L V : ℕ), X ≤ (L : ℝ) → L ≤ V → (1 - η) * (Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ))) - (Real.log 4 + 1) / Real.log (L : ℝ) ≤ ∑ p ∈ (Finset.Ioc L V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let δ : ℝ := η / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨X1, hX1ge, hθ⟩ := theta_eventually_asymp_q7w3z δ hδ0
  have hupEv : ∀ᶠ x : ℝ in Filter.atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
    simpa using (Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) (by norm_num))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp hupEv
  refine ⟨max (max X1 X2) 2, le_max_right _ _, ?_⟩
  intro L V hXL hLV
  have hL2R : (2 : ℝ) ≤ (L : ℝ) := by
    have h1 : max (max X1 X2) 2 ≤ (L : ℝ) := hXL
    exact (le_max_right _ _).trans h1
  have hL2nat : 2 ≤ L := by exact_mod_cast hL2R
  have hLVreal : (L : ℝ) ≤ (V : ℝ) := by exact_mod_cast hLV
  have hLposR : 0 < (L : ℝ) := by linarith
  have hVposR : 0 < (V : ℝ) := by linarith
  have hlogLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlogVpos : 0 < Real.log (V : ℝ) := Real.log_pos (by linarith)
  have hXLX1 : X1 ≤ (L : ℝ) :=
    (le_trans (le_max_left X1 X2) (le_max_left _ _)).trans hXL
  have hXLX2 : X2 ≤ (L : ℝ) :=
    (le_trans (le_max_right X1 X2) (le_max_left _ _)).trans hXL
  have hπL_up : (Nat.primeCounting L : ℝ) / (L : ℝ) ≤ (Real.log 4 + 1) / Real.log (L : ℝ) := by
    have h0 := hX2 (L : ℝ) hXLX2
    simp only [Nat.floor_natCast] at h0
    calc (Nat.primeCounting L : ℝ) / (L : ℝ)
        ≤ ((Real.log 4 + 1) * (L : ℝ) / Real.log (L : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right h0 hLposR.le
      _ = (Real.log 4 + 1) / Real.log (L : ℝ) := by
          field_simp [hLposR.ne', hlogLpos.ne']
          try ring
  have hpoint : ∀ t ∈ Set.Icc (L : ℝ) (V : ℝ), (1 - δ) / (t * Real.log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
    intro t ht
    have htX1 : X1 ≤ t := hXLX1.trans ht.1
    have ht2 : (2 : ℝ) ≤ t := hL2R.trans ht.1
    have htpos : 0 < t := by linarith
    have hlogtpos : 0 < Real.log t := Real.log_pos (by linarith)
    have hθlo := (hθ t htX1).1
    have hθle := Chebyshev.theta_le_pi_mul_log' t
    have hpi_ge : (1 - δ) * t / Real.log t ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      rw [div_le_iff₀ hlogtpos]
      linarith [hθlo, hθle]
    have hdiv := div_le_div_of_nonneg_right hpi_ge (by positivity : 0 ≤ t ^ 2)
    have hleft : (1 - δ) / (t * Real.log t) = ((1 - δ) * t / Real.log t) / t ^ 2 := by
      field_simp [htpos.ne', hlogtpos.ne']
      try ring
    rw [hleft]
    exact hdiv
  have hpi_mono : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) := by
    intro a b hab
    have h1 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    have h2 : Nat.primeCounting ⌊a⌋₊ ≤ Nat.primeCounting ⌊b⌋₊ :=
      Nat.monotone_primeCounting h1
    dsimp only
    exact_mod_cast h2
  have hpi_int : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) MeasureTheory.volume (L : ℝ) (V : ℝ) :=
    hpi_mono.intervalIntegrable
  have hinv_cont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (L : ℝ) (V : ℝ)) := by
    have hsqcont : ContinuousOn (fun t : ℝ => t ^ 2) (Set.uIcc (L : ℝ) (V : ℝ)) := by fun_prop
    refine ContinuousOn.inv₀ hsqcont ?_
    intro t ht
    rw [Set.uIcc_of_le hLVreal] at ht
    have ht2 : (2 : ℝ) ≤ t := hL2R.trans ht.1
    exact pow_ne_zero 2 (by linarith)
  have hf_int : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) MeasureTheory.volume (L : ℝ) (V : ℝ) := by
    have h1 := hpi_int.mul_continuousOn hinv_cont
    simpa [div_eq_mul_inv] using h1
  have hg_int : IntervalIntegrable (fun t : ℝ => (1 - δ) / (t * Real.log t)) MeasureTheory.volume (L : ℝ) (V : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hLVreal
    have hlog : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc (L : ℝ) (V : ℝ)) :=
      continuousOn_id.log (fun t ht => by
        have ht2 : (2 : ℝ) ≤ t := hL2R.trans ht.1
        change t ≠ 0
        linarith)
    have hden : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc (L : ℝ) (V : ℝ)) := continuousOn_id.mul hlog
    exact ContinuousOn.div continuousOn_const hden (fun t ht => by
      have ht2 : (2 : ℝ) ≤ t := hL2R.trans ht.1
      have htpos : (0 : ℝ) < t := by linarith
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
      exact mul_ne_zero htpos.ne' hlogpos.ne')
  have hint_mono := intervalIntegral.integral_mono_on hLVreal hg_int hf_int hpoint
  have hgint : (∫ t in (L : ℝ)..(V : ℝ), (1 - δ) / (t * Real.log t)) = (1 - δ) * (Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ))) := by
    have hfun_eq : (fun t : ℝ => (1 - δ) / (t * Real.log t)) = fun t : ℝ => (1 - δ) * (1 / (t * Real.log t)) := by
      funext t
      rw [mul_one_div]
    rw [hfun_eq, intervalIntegral.integral_const_mul]
    rw [← log_log_sub_integral_q7w3z hL2R hLVreal]
  have hI_le : (1 - δ) * (Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ))) ≤ ∫ t in (L : ℝ)..(V : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
    rw [← hgint]
    exact hint_mono
  have hnonneg : 0 ≤ (Nat.primeCounting V : ℝ) / (V : ℝ) := by positivity
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ)) := by
    have hlogVle : Real.log (L : ℝ) ≤ Real.log (V : ℝ) :=
      Real.log_le_log hLposR hLVreal
    have h2 := Real.log_le_log hlogLpos hlogVle
    linarith
  have hcoef : (1 - η) ≤ 1 - δ := by dsimp [δ]; linarith
  have hcoefmul : (1 - η) * (Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ))) ≤ (1 - δ) * (Real.log (Real.log (V : ℝ)) - Real.log (Real.log (L : ℝ))) :=
    mul_le_mul_of_nonneg_right hcoef hloglog_nonneg
  have hπL : -((Real.log 4 + 1) / Real.log (L : ℝ)) ≤ -((Nat.primeCounting L : ℝ) / (L : ℝ)) := by linarith [hπL_up]
  rw [prime_recip_abel_identity_q7w3z hL2nat hLV]
  linarith [hI_le, hnonneg, hπL, hcoefmul]
private lemma floor_power_loglog_lower_q7w3z {Y a b : ℝ} (hY : 1 < Y) (hL : 1000 ≤ Real.log Y) (ha : 1 / 10 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Real.log (b / a) - 20 / Real.log Y ≤ Real.log (Real.log (⌊Y ^ b⌋₊ : ℝ)) - Real.log (Real.log (⌊Y ^ a⌋₊ : ℝ)) := by
  let L0 : ℝ := Real.log Y
  have hL0 : 1000 ≤ L0 := hL
  have hL0pos : 0 < L0 := by linarith
  have hYpos : 0 < Y := by linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := hapos.trans_le hab
  have habpos : 0 < b / a := div_pos hbpos hapos
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbL100 : 100 ≤ b * L0 := by
    have h := mul_le_mul (ha.trans hab) hL0 (by norm_num) hbpos.le
    norm_num at h
    linarith
  have hbLpos : 0 < b * L0 := by linarith
  set A : ℕ := ⌊Y ^ a⌋₊
  set B : ℕ := ⌊Y ^ b⌋₊
  have hYa2 : (2 : ℝ) ≤ Y ^ a := by
    have hlogYa : Real.log (Y ^ a) = a * L0 := Real.log_rpow hYpos a
    have hge : Real.log 2 ≤ Real.log (Y ^ a) := by
      rw [hlogYa]
      have h := mul_le_mul ha hL0 (show (0 : ℝ) ≤ 1000 by norm_num) hapos.le
      norm_num at h
      linarith
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hYpos a)).mp hge
  have hYb2 : (2 : ℝ) ≤ Y ^ b :=
    hYa2.trans (Real.rpow_le_rpow_of_exponent_le hY.le hab)
  have hA2 : 2 ≤ A := by
    have h := Nat.le_floor (show (2 : ℝ) ≤ Y ^ a from hYa2)
    simpa [A] using h
  have hB2 : 2 ≤ B := by
    have h := Nat.le_floor (show (2 : ℝ) ≤ Y ^ b from hYb2)
    simpa [B] using h
  have hA_lo : Y ^ a / 2 ≤ (A : ℝ) := by
    have hlt : Y ^ a < (A : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Y ^ a)
      simpa [A] using this
    linarith [hYa2]
  have hA_le : (A : ℝ) ≤ Y ^ a := by
    simpa [A] using Nat.floor_le (Real.rpow_nonneg hYpos.le a)
  have hB_lo : Y ^ b / 2 ≤ (B : ℝ) := by
    have hlt : Y ^ b < (B : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Y ^ b)
      simpa [B] using this
    linarith [hYb2]
  have hB_le : (B : ℝ) ≤ Y ^ b := by
    simpa [B] using Nat.floor_le (Real.rpow_nonneg hYpos.le b)
  have hApos : 0 < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
    linarith)
  have hlogA_le : Real.log (A : ℝ) ≤ a * L0 := by
    have h := Real.log_le_log hApos hA_le
    rwa [Real.log_rpow hYpos a] at h
  have hlogB_ge : b * L0 - Real.log 2 ≤ Real.log (B : ℝ) := by
    have h := Real.log_le_log
      (show 0 < Y ^ b / 2 by positivity) hB_lo
    rw [Real.log_div (Real.rpow_pos_of_pos hYpos b).ne' (by norm_num),
      Real.log_rpow hYpos b] at h
    exact h
  have hnum_pos : 0 < b * L0 - Real.log 2 := by linarith
  have hr_ge1 : (b * L0 - Real.log 2) / (a * L0) ≤ Real.log (B : ℝ) / Real.log (A : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlogB_ge hlogA_pos.le
    have h2 : (b * L0 - Real.log 2) / (a * L0) ≤ (b * L0 - Real.log 2) / Real.log (A : ℝ) :=
      div_le_div_of_nonneg_left hnum_pos.le hlogA_pos hlogA_le
    exact le_trans h2 h1
  set s : ℝ := Real.log 2 / (b * L0)
  have hs0 : 0 ≤ s := by positivity
  have hs_le_half : s ≤ 1 / 2 := by
    dsimp [s]
    rw [div_le_iff₀ hbLpos]
    nlinarith [hlog2le, hbL100]
  have hratio_eq : (b * L0 - Real.log 2) / (a * L0) = (b / a) * (1 - s) := by
    dsimp [s]
    field_simp [hapos.ne', hL0pos.ne', hbLpos.ne']
    try ring
  have hprod_pos : 0 < (b / a) * (1 - s) :=
    mul_pos habpos (by linarith)
  have hlog_ratio_ge : Real.log (b / a) + Real.log (1 - s) ≤ Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
    have h1 : (b / a) * (1 - s) ≤ Real.log (B : ℝ) / Real.log (A : ℝ) := by
      rw [← hratio_eq]
      exact hr_ge1
    have h2 := Real.log_le_log hprod_pos h1
    have h1sne : (1 - s) ≠ 0 := ne_of_gt (by linarith)
    rw [Real.log_mul habpos.ne' h1sne] at h2
    exact h2
  have hlog1s : -2 * s ≤ Real.log (1 - s) := by
    have h1s : 0 < 1 - s := by linarith
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1s)
    have hloginv : Real.log (1 / (1 - s)) = - Real.log (1 - s) := by
      rw [one_div, Real.log_inv]
    rw [hloginv] at h
    have heq : 1 / (1 - s) - 1 = s / (1 - s) := by
      field_simp [h1s.ne']
      try ring
    rw [heq] at h
    have hle : s / (1 - s) ≤ 2 * s := by
      rw [div_le_iff₀ h1s]
      nlinarith [hs_le_half, hs0]
    linarith
  have hbl_ge : L0 / 10 ≤ b * L0 := by
    have h := mul_le_mul_of_nonneg_right (ha.trans hab) hL0pos.le
    have h' : (1 / 10 : ℝ) * L0 = L0 / 10 := by ring
    linarith [h, h']
  have hs_le : s ≤ 10 * Real.log 2 / L0 := by
    dsimp [s]
    have h := div_le_div_of_nonneg_left hlog2pos.le
      (by positivity : (0 : ℝ) < L0 / 10) hbl_ge
    have heq : Real.log 2 / (L0 / 10) = 10 * Real.log 2 / L0 := by
      field_simp [hL0pos.ne']
      try ring
    rwa [heq] at h
  have h2s_le : 2 * s ≤ 20 / L0 := by
    have h1 : 2 * s ≤ 2 * (10 * Real.log 2 / L0) := by linarith [hs_le]
    have h2 : 2 * (10 * Real.log 2 / L0) = 20 * Real.log 2 / L0 := by ring
    have h3 : 20 * Real.log 2 / L0 ≤ 20 / L0 :=
      div_le_div_of_nonneg_right (by nlinarith [hlog2le]) hL0pos.le
    linarith
  have hlogdiv : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) = Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']
  linarith [hlog_ratio_ge, hlog1s, h2s_le, hlogdiv]
private lemma prime_recip_power_lower_q7w3z (η : ℝ) (hη0 : 0 < η) (hηhalf : η < 1 / 2) : ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y a b : ℝ, Y₀ ≤ Y → 1 < Y → 1 / 10 ≤ a → a ≤ b → b ≤ 1 → Real.log (b / a) - η ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let Lmax : ℝ := Real.log 10
  have hLmaxpos : 0 < Lmax := Real.log_pos (by norm_num)
  let C : ℝ := Real.log 4 + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  let eps : ℝ := η / (16 * (Lmax + 2))
  have hdenpos : 0 < 16 * (Lmax + 2) := by positivity
  have heps0 : 0 < eps := by dsimp [eps]; positivity
  have hepshalf : eps < 1 / 2 := by
    dsimp [eps]
    rw [div_lt_iff₀ hdenpos]
    nlinarith [hηhalf, hLmaxpos]
  obtain ⟨X1, hX1ge, hrec⟩ :=
    prime_recip_interval_lower_q7w3z eps heps0 hepshalf
  have hX1pos : 0 < X1 := by linarith
  have hlogX1pos : 0 < Real.log X1 := Real.log_pos (by linarith)
  let T : ℝ := max 1000 (max (20 / eps) (max (20 * Real.log X1) (20 * C / eps)))
  have hT1000 : 1000 ≤ T := le_max_left _ _
  have hTeps1 : 20 / eps ≤ T :=
    (le_max_left _ _).trans (le_max_right 1000 _)
  have hTlog : 20 * Real.log X1 ≤ T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 1000 _)
  have hTC : 20 * C / eps ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 1000 _)
  refine ⟨Real.exp T, Real.one_le_exp (by linarith [hT1000]), ?_⟩
  intro Y a b hYexp hY1 ha hab hb
  let L0 : ℝ := Real.log Y
  have hYpos : 0 < Y := by linarith
  have hTle : T ≤ L0 := by
    have h := Real.log_le_log (Real.exp_pos T) hYexp
    rwa [Real.log_exp] at h
  have hL0 : 1000 ≤ L0 := hT1000.trans hTle
  have hL0pos : 0 < L0 := by linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := hapos.trans_le hab
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h20C_le : 20 * C ≤ eps * L0 := by
    have h1 : 20 * C / eps ≤ L0 := hTC.trans hTle
    have h2 := (div_le_iff₀ heps0).mp h1
    linarith
  set A : ℕ := ⌊Y ^ a⌋₊
  set B : ℕ := ⌊Y ^ b⌋₊
  have haL100 : 100 ≤ a * L0 := by
    have h := mul_le_mul ha hL0 (show (0 : ℝ) ≤ 1000 by norm_num) (by linarith)
    norm_num at h
    linarith
  have haLpos : 0 < a * L0 := by linarith
  have hYa2 : (2 : ℝ) ≤ Y ^ a := by
    have hlogYa : Real.log (Y ^ a) = a * L0 := Real.log_rpow hYpos a
    have hge : Real.log 2 ≤ Real.log (Y ^ a) := by
      rw [hlogYa]
      linarith
    exact (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hYpos a)).mp hge
  have hA2 : 2 ≤ A := by
    have h := Nat.le_floor (show (2 : ℝ) ≤ Y ^ a from hYa2)
    simpa [A] using h
  have hA_lo : Y ^ a / 2 ≤ (A : ℝ) := by
    have hlt : Y ^ a < (A : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Y ^ a)
      simpa [A] using this
    linarith [hYa2]
  have hApos : 0 < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_lo : a * L0 - Real.log 2 ≤ Real.log (A : ℝ) := by
    have h := Real.log_le_log (show 0 < Y ^ a / 2 by positivity) hA_lo
    rw [Real.log_div (Real.rpow_pos_of_pos hYpos a).ne' (by norm_num),
      Real.log_rpow hYpos a] at h
    exact h
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by
    have h2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith)
  have hlogA_ge_logX1 : Real.log X1 ≤ Real.log (A : ℝ) := by
    have h2log : 2 * Real.log X1 ≤ a * L0 := by
      have h20 : 20 * Real.log X1 ≤ L0 := by linarith
      have h := mul_le_mul ha h20 (mul_nonneg (by norm_num) hlogX1pos.le) hapos.le
      norm_num at h
      linarith
    have hlog2half : Real.log 2 ≤ a * L0 / 2 := by nlinarith [hlog2le, haL100]
    linarith
  have hAX1 : (X1 : ℝ) ≤ (A : ℝ) :=
    (Real.log_le_log_iff hX1pos hApos).mp hlogA_ge_logX1
  have hAB : A ≤ B := by
    have hpow : Y ^ a ≤ Y ^ b := Real.rpow_le_rpow_of_exponent_le hY1.le hab
    exact Nat.floor_mono hpow
  have hAX1nat : X1 ≤ (A : ℝ) := hAX1
  have hrecAB := hrec A B hAX1nat hAB
  have hloglog_low := floor_power_loglog_lower_q7w3z (Y := Y) (a := a) (b := b)
    hY1 (by simpa [L0] using hL0) ha hab hb
  have hlogA_ge : L0 / 20 ≤ Real.log (A : ℝ) := by
    have h1 : L0 / 10 ≤ a * L0 := by
      have h := mul_le_mul_of_nonneg_right ha hL0pos.le
      have h' : (1 / 10 : ℝ) * L0 = L0 / 10 := by ring
      linarith [h, h']
    have h2 : L0 / 20 + 1 ≤ L0 / 10 := by linarith
    linarith [hlogA_lo, h1, h2, hlog2le]
  have hCdiv_le : C / Real.log (A : ℝ) ≤ eps := by
    have h1 : C / Real.log (A : ℝ) ≤ C / (L0 / 20) :=
      div_le_div_of_nonneg_left hCpos.le (by positivity : 0 < L0 / 20) hlogA_ge
    have h2 : C / (L0 / 20) = 20 * C / L0 := by
      field_simp [hL0pos.ne']
      try ring
    have h3 : 20 * C / L0 ≤ eps := by
      rw [div_le_iff₀ hL0pos]
      linarith [h20C_le]
    linarith
  have h20div_le : 20 / L0 ≤ eps := by
    have h1 : 20 / eps ≤ L0 := hTeps1.trans hTle
    have h2 := (div_le_iff₀ heps0).mp h1
    rw [div_le_iff₀ hL0pos]
    linarith
  have hLbound : Real.log (b / a) ≤ Lmax := by
    have hba : 0 < b / a := div_pos hbpos hapos
    have hle10 : b / a ≤ 10 := by
      rw [div_le_iff₀ hapos]
      nlinarith [hb, ha]
    have h := Real.log_le_log hba hle10
    simpa [Lmax] using h
  have hnonneg_coef : 0 ≤ 1 - eps := by linarith
  have hepsmul : (1 - eps) * (Real.log (b / a) - 20 / L0) ≤ (1 - eps) * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) :=
    mul_le_mul_of_nonneg_left hloglog_low hnonneg_coef
  have hbound : (1 - eps) * (Real.log (b / a) - 20 / L0) - C / Real.log (A : ℝ) ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    linarith [hrecAB, hepsmul]
  have hLdiff : Real.log (b / a) - eps ≤ Real.log (b / a) - 20 / L0 := by
    linarith [h20div_le]
  have hmul := mul_le_mul_of_nonneg_left hLdiff hnonneg_coef
  have hbound2 : (1 - eps) * (Real.log (b / a) - eps) - eps ≤ (1 - eps) * (Real.log (b / a) - 20 / L0) - C / Real.log (A : ℝ) := by
    linarith [hmul, hCdiv_le]
  have hepsL : eps * Real.log (b / a) ≤ eps * Lmax :=
    mul_le_mul_of_nonneg_left hLbound heps0.le
  have hepsgap : eps * (Lmax + 2) ≤ η := by
    have h1 : eps * (Lmax + 2) = η / 16 := by
      dsimp [eps]
      field_simp [ne_of_gt hdenpos]
      try ring
    rw [h1]
    linarith
  have harith : Real.log (b / a) - η ≤ (1 - eps) * (Real.log (b / a) - eps) - eps := by
    nlinarith [heps0.le, hepsgap, hepsL]
  exact le_trans harith (le_trans hbound2 hbound)
private lemma region47_kernel_le35_q7w3z {t u : ℝ} (ht0 : 11 / 27 ≤ t) (ht1 : t ≤ 34 / 81) (hu0 : 17 / 12 - 23 / 8 * t ≤ u) (hu1 : u ≤ 25 / 72 - t / 4) : 1 / (t * u * (1 - t - u)) ≤ 35 := by
  have htpos : 0 < t := by linarith
  have hu_min : 17 / 81 ≤ u := by linarith [hu0, ht1]
  have hu_max : u ≤ 53 / 216 := by linarith [hu1, ht0]
  have hv_min : 217 / 648 ≤ 1 - t - u := by linarith [hu_max, ht1]
  have hupos : 0 < u := by linarith
  have hvpos : 0 < 1 - t - u := by linarith
  have htu : (11 / 27 : ℝ) * (17 / 81) ≤ t * u :=
    mul_le_mul ht0 hu_min (by norm_num) (by linarith)
  have hden : ((11 / 27 : ℝ) * (17 / 81)) * (217 / 648) ≤ t * u * (1 - t - u) :=
    mul_le_mul htu hv_min (by norm_num) (mul_nonneg htpos.le hupos.le)
  have hconst : (1 : ℝ) < 35 * (((11 / 27 : ℝ) * (17 / 81)) * (217 / 648)) := by norm_num
  have h35 : (1 : ℝ) ≤ 35 * (t * u * (1 - t - u)) := by nlinarith [hden, hconst]
  have hdenpos : 0 < t * u * (1 - t - u) := mul_pos (mul_pos htpos hupos) hvpos
  exact (div_le_iff₀ hdenpos).mpr h35
private lemma integral47_le_one_q7w3z : integral47 ≤ 1 := by
  have hint := inner47_continuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    (by norm_num : (11 / 27 : ℝ) ≤ 34 / 81)
  have hconst : IntervalIntegrable (fun _t : ℝ => (35 * (21 / 648) : ℝ)) MeasureTheory.volume (11 / 27 : ℝ) (34 / 81) := intervalIntegrable_const
  have hbound : ∀ t ∈ Set.Icc (11 / 27 : ℝ) (34 / 81), inner47 t ≤ (35 * (21 / 648) : ℝ) := by
    intro t ht
    have hab : 17 / 12 - 23 / 8 * t ≤ 25 / 72 - t / 4 := by linarith [ht.1]
    have htpos : 0 < t := by linarith [ht.1]
    have hr : IntervalIntegrable (fun u : ℝ => 1 / (t * u * (1 - t - u))) MeasureTheory.volume (17 / 12 - 23 / 8 * t) (25 / 72 - t / 4) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply ContinuousOn.div continuousOn_const
      · apply ContinuousOn.mul (continuousOn_const.mul continuousOn_id)
        exact continuousOn_const.sub continuousOn_id
      · intro u hu
        have hu0 : 0 < u := by
          have hL : 17 / 81 ≤ 17 / 12 - 23 / 8 * t := by linarith [ht.2]
          linarith [hu.1, hL]
        have hv : 0 < 1 - t - u := by
          have huU : u ≤ 53 / 216 := by linarith [hu.2, ht.1]
          linarith [ht.2]
        exact (mul_pos (mul_pos htpos hu0) hv).ne'
    have hm := intervalIntegral.integral_mono_on hab hr (intervalIntegrable_const (c := (35 : ℝ)))
      (fun u hu => region47_kernel_le35_q7w3z ht.1 ht.2 hu.1 hu.2)
    have hval : (∫ u in (17 / 12 - 23 / 8 * t)..(25 / 72 - t / 4), (35 : ℝ)) = 35 * ((25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t)) := by
      rw [intervalIntegral.integral_const]
      try ring
    have hwidth : (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) ≤ 21 / 648 := by
      linarith [ht.2]
    have hwid_nonneg : 0 ≤ (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) := by
      linarith [ht.1]
    unfold inner47
    rw [hval] at hm
    nlinarith [hm, hwidth]
  have hm := intervalIntegral.integral_mono_on
    (by norm_num : (11 / 27 : ℝ) ≤ 34 / 81) hint hconst hbound
  have hval : (∫ _t in (11 / 27 : ℝ)..(34 / 81), (35 * (21 / 648) : ℝ)) = 35 * (21 / 648) * (34 / 81 - 11 / 27) := by
    rw [intervalIntegral.integral_const]
    try ring
  rw [hval] at hm
  unfold integral47
  norm_num at hm ⊢
  linarith
private lemma region47_geometry_consequences_q7w3z {Y p q : ℝ} (hY : 1 < Y) (hp0 : 0 < p) (hq0 : 0 < q) (hpgt : Y ^ (11 / 27 : ℝ) < p) (hple : p ≤ Y ^ (34 / 81 : ℝ)) (hqgt : p ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < q) (hqle : q < p ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) : Y ^ (16 / 135 : ℝ) < p ∧ p ≤ Real.sqrt (2 * Y) ∧ Y ^ (16 / 135 : ℝ) < q ∧ q < p ∧ q < Real.sqrt (2 * Y / p) ∧ p * q ^ 2 ≤ Y ∧ p ≤ 2 * Y ∧ q ≤ 2 * Y ∧ q < Y ^ (53 / 216 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have h16p : Y ^ (16 / 135 : ℝ) < p := by
    have h1 : Y ^ (16 / 135 : ℝ) ≤ Y ^ (11 / 27 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    linarith
  have hsqrt2Y : p ≤ Real.sqrt (2 * Y) := by
    have h1 : p ≤ Y ^ (1 / 2 : ℝ) :=
      le_trans hple (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num))
    have h2 : Y ^ (1 / 2 : ℝ) ≤ (2 * Y) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hYpos.le (by linarith) (by norm_num)
    rw [Real.sqrt_eq_rpow]
    exact le_trans h1 h2
  have hqgt16 : Y ^ (16 / 135 : ℝ) < q := by
    have h1 : (p : ℝ) ^ (-23 / 8 : ℝ) ≥ (Y ^ (34 / 81 : ℝ)) ^ (-23 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp0 hple (by norm_num)
    have h2 : (Y ^ (34 / 81 : ℝ)) ^ (-23 / 8 : ℝ) = Y ^ (-391 / 324 : ℝ) := by
      rw [← Real.rpow_mul hYpos.le]
      congr 1
      norm_num
    have h3 : Y ^ (-391 / 324 : ℝ) * Y ^ (17 / 12 : ℝ) = Y ^ (17 / 81 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      congr 1
      norm_num
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hYpos.le (17 / 12 : ℝ))
    rw [h2, h3] at hmul
    have h4 : Y ^ (16 / 135 : ℝ) < Y ^ (17 / 81 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
    exact lt_of_lt_of_le h4 (le_trans hmul hqgt.le)
  have hqp : q < p := by
    have hp54gt : Y ^ (25 / 72 : ℝ) < p ^ (5 / 4 : ℝ) := by
      have h1 : (Y ^ (11 / 27 : ℝ)) ^ (5 / 4 : ℝ) < p ^ (5 / 4 : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hYpos.le _) hpgt (by norm_num)
      have h2 : (Y ^ (11 / 27 : ℝ)) ^ (5 / 4 : ℝ) = Y ^ (55 / 108 : ℝ) := by
        rw [← Real.rpow_mul hYpos.le]
        congr 1
        norm_num
      have h3 : Y ^ (25 / 72 : ℝ) < Y ^ (55 / 108 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      rw [h2] at h1
      exact lt_trans h3 h1
    have hmul := mul_lt_mul_of_pos_left hp54gt
      (Real.rpow_pos_of_pos hp0 (-1 / 4 : ℝ))
    have hid : p ^ (-1 / 4 : ℝ) * p ^ (5 / 4 : ℝ) = p := by
      rw [← Real.rpow_add hp0, show (-1 / 4 : ℝ) + 5 / 4 = 1 by norm_num, Real.rpow_one]
    rw [hid] at hmul
    exact lt_trans hqle hmul
  have hq53 : q < Y ^ (53 / 216 : ℝ) := by
    have h1 : p ^ (-1 / 4 : ℝ) < (Y ^ (11 / 27 : ℝ)) ^ (-1 / 4 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hYpos (11 / 27 : ℝ)) hpgt
        (by norm_num)
    have h2 : (Y ^ (11 / 27 : ℝ)) ^ (-1 / 4 : ℝ) = Y ^ (-11 / 108 : ℝ) := by
      rw [← Real.rpow_mul hYpos.le]
      congr 1
      norm_num
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hYpos (25 / 72 : ℝ))
    have h3 : Y ^ (-11 / 108 : ℝ) * Y ^ (25 / 72 : ℝ) = Y ^ (53 / 216 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      congr 1
      norm_num
    rw [h2, h3] at hmul
    exact lt_trans hqle hmul
  have hq2_lt : q ^ 2 < p ^ (-1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) := by
    have hApos : 0 < p ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hYpos _)
    have hs := mul_lt_mul hqle hqle.le hq0 hApos.le
    have hA_sq : (p ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) ^ 2 = p ^ (-1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (p ^ (-1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hp0.le, ← Real.rpow_natCast (Y ^ (25 / 72 : ℝ)) 2,
        ← Real.rpow_mul hYpos.le,
        show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -1 / 2 by norm_num,
        show (25 / 72 : ℝ) * ((2 : ℕ) : ℝ) = 25 / 36 by norm_num]
    rw [← sq, ← sq] at hs
    rwa [hA_sq] at hs
  have hp12 : p ^ (1 / 2 : ℝ) ≤ Y ^ (17 / 81 : ℝ) := by
    have h := Real.rpow_le_rpow hp0.le hple (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq : (Y ^ (34 / 81 : ℝ)) ^ (1 / 2 : ℝ) = Y ^ (17 / 81 : ℝ) := by
      rw [← Real.rpow_mul hYpos.le]
      congr 1
      norm_num
    rwa [heq] at h
  have hsqrtprod : p ^ (1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) ≤ Y ^ (293 / 324 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hp12 (Real.rpow_nonneg hYpos.le (25 / 36 : ℝ))
    have heq : Y ^ (17 / 81 : ℝ) * Y ^ (25 / 36 : ℝ) = Y ^ (293 / 324 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      congr 1
      norm_num
    rwa [heq] at h
  have hsqrtprod_lt2Y : p ^ (1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) < 2 * Y := by
    refine lt_of_le_of_lt hsqrtprod ?_
    have h1 : Y ^ (293 / 324 : ℝ) < Y ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hq2_lt2Yp : q ^ 2 < 2 * Y / p := by
    refine lt_of_lt_of_le hq2_lt ?_
    have hid : p ^ (-1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) = (p ^ (1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ)) / p := by
      have hp_sub : p ^ (-1 / 2 : ℝ) = p ^ (1 / 2 : ℝ) / p := by
        rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hp0 (1 / 2 : ℝ) 1, Real.rpow_one]
      rw [hp_sub]
      try ring
    rw [hid]
    exact le_of_lt (div_lt_div_of_pos_right hsqrtprod_lt2Y hp0)
  have hq_sqrt : q < Real.sqrt (2 * Y / p) := Real.lt_sqrt_of_sq_lt hq2_lt2Yp
  have hpq2_le : p * q ^ 2 ≤ Y := by
    have hmul := mul_lt_mul_of_pos_left hq2_lt hp0
    have hid : p * (p ^ (-1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ)) = p ^ (1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) := by
      rw [← mul_assoc]
      congr 1
      have h := Real.rpow_add hp0 1 (-1 / 2 : ℝ)
      rw [show (1 : ℝ) + (-1 / 2) = 1 / 2 by norm_num, Real.rpow_one] at h
      exact h.symm
    rw [hid] at hmul
    have hltY : p ^ (1 / 2 : ℝ) * Y ^ (25 / 36 : ℝ) < Y := by
      refine lt_of_le_of_lt hsqrtprod ?_
      have h1 : Y ^ (293 / 324 : ℝ) < Y ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      rwa [Real.rpow_one] at h1
    exact le_of_lt (lt_trans hmul hltY)
  have hpY : p ≤ Y := by
    have h1 : Y ^ (34 / 81 : ℝ) ≤ Y ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    rw [Real.rpow_one] at h1
    exact le_trans hple h1
  exact ⟨h16p, hsqrt2Y, hqgt16, hqp, hq_sqrt, hpq2_le,
    by linarith [hpY, hYpos], by linarith [hqp, hpY], hq53⟩
private lemma cell_prime_region_q7w3z {Y h ti uk : ℝ} (hY : 1 < Y) (hh : 0 < h) (hti0 : 11 / 27 ≤ ti) (hti1 : ti + h ≤ 34 / 81) (huk0 : 17 / 81 ≤ uk) (hadm1 : 17 / 12 - 23 / 8 * ti ≤ uk) (hadm2 : uk + h < 25 / 72 - (ti + h) / 4) {p q : ℕ} (hpP : p.Prime) (hqP : q.Prime) (hpI : ⌊Y ^ ti⌋₊ < p ∧ p ≤ ⌊Y ^ (ti + h)⌋₊) (hqI : ⌊Y ^ uk⌋₊ < q ∧ q ≤ ⌊Y ^ (uk + h)⌋₊) : Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
  have hpgt_ti : Y ^ ti < (p : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg hYpos.le ti)).mp hpI.1
  have hp_le_ti1 : (p : ℝ) ≤ Y ^ (ti + h) :=
    le_trans (by exact_mod_cast hpI.2) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
  have hqgt_uk : Y ^ uk < (q : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg hYpos.le uk)).mp hqI.1
  have hq_le_ukh : (q : ℝ) ≤ Y ^ (uk + h) :=
    le_trans (by exact_mod_cast hqI.2) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
  have hplt : Y ^ (11 / 27 : ℝ) < (p : ℝ) := by
    have h1 : Y ^ (11 / 27 : ℝ) ≤ Y ^ ti :=
      Real.rpow_le_rpow_of_exponent_le hY.le hti0
    linarith
  have hple : (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) := by
    have h1 : Y ^ (ti + h) ≤ Y ^ (34 / 81 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le hti1
    linarith
  have hqgt : (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) := by
    have hinv : (p : ℝ) ^ (-23 / 8 : ℝ) < (Y ^ ti) ^ (-23 / 8 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hYpos ti) hpgt_ti (by norm_num)
    have hmul := mul_lt_mul_of_pos_right hinv
      (Real.rpow_pos_of_pos hYpos (17 / 12 : ℝ))
    have heq : (Y ^ ti) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) = Y ^ (17 / 12 - 23 / 8 * ti : ℝ) := by
      rw [← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
      congr 1
      try ring
    have hpow_le : Y ^ (17 / 12 - 23 / 8 * ti : ℝ) ≤ Y ^ uk :=
      Real.rpow_le_rpow_of_exponent_le hY.le hadm1
    refine lt_of_lt_of_le ?_ (le_trans hpow_le (le_of_lt hqgt_uk))
    rwa [heq] at hmul
  have hqle : (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ) := by
    have hq_lt_U : (q : ℝ) < Y ^ (25 / 72 - (ti + h) / 4 : ℝ) := by
      exact lt_of_le_of_lt hq_le_ukh (Real.rpow_lt_rpow_of_exponent_lt hY hadm2)
    have hinv_ge : (Y ^ (ti + h)) ^ (-1 / 4 : ℝ) ≤ (p : ℝ) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp0 hp_le_ti1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hinv_ge
      (Real.rpow_nonneg hYpos.le (25 / 72 : ℝ))
    have heq : (Y ^ (ti + h)) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ) = Y ^ (25 / 72 - (ti + h) / 4 : ℝ) := by
      rw [← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
      congr 1
      try ring
    rw [heq] at hmul
    exact lt_of_lt_of_le hq_lt_U hmul
  exact ⟨hplt, hple, hqgt, hqle⟩
private lemma roughCount_prime_lower_q7w3z (Y : ℝ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hpq2 : (p : ℝ) * (q : ℝ) ^ 2 ≤ Y) : ((Nat.primeCounting ⌊2 * (Y / ((p : ℝ) * (q : ℝ)))⌋₊ - Nat.primeCounting ⌊Y / ((p : ℝ) * (q : ℝ))⌋₊ : ℕ) : ℝ) ≤ (roughCount Y (p * q) q : ℝ) := by
  have hp0n : 0 < p := hp.pos
  have hq0n : 0 < q := hq.pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp0n
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0n
  have hpq0 : 0 < (p : ℝ) * (q : ℝ) := mul_pos hp0 hq0
  have hYpos : 0 < Y :=
    lt_of_lt_of_le (mul_pos hp0 (pow_pos hq0 2)) hpq2
  set x : ℝ := Y / ((p : ℝ) * (q : ℝ)) with hxdef
  have hxpos : 0 < x := div_pos hYpos hpq0
  set S : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime with hS
  set T : Finset ℕ := (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun a : ℕ =>
    Y < (a : ℝ) ∧ (a : ℝ) ≤ 2 * Y ∧ (p * q) ∣ a ∧
      ∀ r : ℕ, r.Prime → (r : ℝ) < (q : ℝ) → ¬ r ∣ a) with hT
  have hTcard : T.card = roughCount Y (p * q) q := rfl
  have hmemT : ∀ m ∈ S, p * q * m ∈ T := by
    intro m hmS
    obtain ⟨hmI, hmp⟩ := Finset.mem_filter.mp hmS
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hmI
    have hmpos : 0 < m := hmp.pos
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hx_lt_m : x < (m : ℝ) := (Nat.floor_lt hxpos.le).mp hmlo
    have hm_le_2x : (m : ℝ) ≤ 2 * x :=
      le_trans (by exact_mod_cast hmhi) (Nat.floor_le (by positivity))
    have hpqR : (0 : ℝ) < (p : ℝ) * (q : ℝ) := hpq0
    have ha_gt : Y < ((p * q * m : ℕ) : ℝ) := by
      have h1 : (p : ℝ) * (q : ℝ) * x < (p : ℝ) * (q : ℝ) * (m : ℝ) :=
        mul_lt_mul_of_pos_left hx_lt_m hpqR
      have h2 : (p : ℝ) * (q : ℝ) * x = Y := by
        dsimp [x]
        field_simp [hpq0.ne']
      have h3 : ((p * q * m : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) * (m : ℝ) := by
        push_cast
        try ring
      linarith
    have ha_le : ((p * q * m : ℕ) : ℝ) ≤ 2 * Y := by
      have h1 : (p : ℝ) * (q : ℝ) * (m : ℝ) ≤ (p : ℝ) * (q : ℝ) * (2 * x) :=
        mul_le_mul_of_nonneg_left hm_le_2x hpqR.le
      have h2 : (p : ℝ) * (q : ℝ) * (2 * x) = 2 * Y := by
        dsimp [x]
        field_simp [hpq0.ne']
        try ring
      have h3 : ((p * q * m : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) * (m : ℝ) := by
        push_cast
        try ring
      linarith
    have hdiv : (p * q) ∣ p * q * m := ⟨m, by ring⟩
    have hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < (q : ℝ) → ¬ r ∣ p * q * m := by
      intro r hrp hrq hrdvd
      have hr_ne_one : r ≠ 1 := hrp.ne_one
      have hr_lt_q : r < q := by exact_mod_cast hrq
      have hr_ne_q : r ≠ q := by omega
      have hr_ne_p : r ≠ p := by omega
      have hnotrp : ¬ r ∣ p := by
        intro hdivp
        have hc := hp.eq_one_or_self_of_dvd r hdivp
        rcases hc with h1 | h2
        · exact hr_ne_one h1
        · exact hr_ne_p h2
      have hnotrq : ¬ r ∣ q := by
        intro hdivq
        have hc := hq.eq_one_or_self_of_dvd r hdivq
        rcases hc with h1 | h2
        · exact hr_ne_one h1
        · exact hr_ne_q h2
      have hnotrpq : ¬ r ∣ p * q := by
        intro hdivpq
        rcases (Nat.Prime.dvd_mul hrp).mp hdivpq with h | h
        · exact hnotrp h
        · exact hnotrq h
      have hrm : r ∣ m := by
        rcases (Nat.Prime.dvd_mul hrp).mp hrdvd with h | h
        · exact False.elim (hnotrpq h)
        · exact h
      have hc := hmp.eq_one_or_self_of_dvd r hrm
      rcases hc with h1 | h2
      · exact hr_ne_one h1
      · have hxq : (q : ℝ) ≤ x := by
          dsimp [x]
          rw [le_div_iff₀ hpq0]
          calc (q : ℝ) * ((p : ℝ) * (q : ℝ)) = (p : ℝ) * (q : ℝ) ^ 2 := by ring
            _ ≤ Y := hpq2
        have : (q : ℝ) < (q : ℝ) := by
          calc (q : ℝ) ≤ x := hxq
            _ < (m : ℝ) := hx_lt_m
            _ = (r : ℝ) := by rw [← h2]
            _ < (q : ℝ) := hrq
        linarith
    have hmem_range : p * q * m < ⌊2 * Y⌋₊ + 1 := by
      have hle_floor : p * q * m ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by linarith)
      exact Nat.lt_succ_of_le hle_floor
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem_range,
      ⟨ha_gt, ha_le, hdiv, hrough⟩⟩
  let f : ℕ → ℕ := fun m => p * q * m
  have hpqpos : 0 < p * q := Nat.mul_pos hp0n hq0n
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a _ b _ heq
    dsimp [f] at heq
    exact Nat.mul_left_cancel hpqpos heq
  have hcardimg : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have hsub : S.image f ⊆ T := by
    intro a ha
    obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp ha
    exact hmemT m hmS
  have hcard_le : S.card ≤ T.card := by
    rw [← hcardimg]
    exact Finset.card_le_card hsub
  have hcard_eq : S.card = Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ := by
    rw [hS]
    exact card_prime_Ioc_eq_primeCounting_diff_q7w3z ⌊x⌋₊ ⌊2 * x⌋₊
      (Nat.floor_mono (by linarith))
  have hcast : (S.card : ℝ) = ((Nat.primeCounting ⌊2 * (Y / ((p : ℝ) * (q : ℝ)))⌋₊ - Nat.primeCounting ⌊Y / ((p : ℝ) * (q : ℝ))⌋₊ : ℕ) : ℝ) := by
    rw [hcard_eq]
  rw [← hTcard]
  rw [← hcast]
  exact_mod_cast hcard_le
private lemma x_div_log_x_lower_q7w3z {Y L0 ti uk p q : ℝ} (hL0 : L0 = Real.log Y) (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q) (hpgt : Y ^ ti < p) (hqgt : Y ^ uk < q) (hden : 0 < 1 - ti - uk) (hxgt1 : 1 < Y / (p * q)) : Y / L0 * (1 / (p * q * (1 - ti - uk))) ≤ (Y / (p * q)) / Real.log (Y / (p * q)) := by
  have hYpos : 0 < Y := by linarith
  have hL0pos : 0 < L0 := by rw [hL0]; exact Real.log_pos hY
  have hpqpos : 0 < p * q := mul_pos hp hq
  have hxpos : 0 < Y / (p * q) := by positivity
  have hlogxpos : 0 < Real.log (Y / (p * q)) := Real.log_pos hxgt1
  have hlogp : ti * L0 < Real.log p := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hYpos ti) hpgt
    have hlogYti : Real.log (Y ^ ti) = ti * Real.log Y := Real.log_rpow hYpos ti
    rw [hlogYti, ← hL0] at h
    exact h
  have hlogq : uk * L0 < Real.log q := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hYpos uk) hqgt
    have hlogYuk : Real.log (Y ^ uk) = uk * Real.log Y := Real.log_rpow hYpos uk
    rw [hlogYuk, ← hL0] at h
    exact h
  have hlogx_lt : Real.log (Y / (p * q)) < L0 * (1 - ti - uk) := by
    have h1 : Real.log (Y / (p * q)) = L0 - (Real.log p + Real.log q) := by
      have h := Real.log_div (ne_of_gt hYpos) (ne_of_gt hpqpos)
      rw [Real.log_mul (ne_of_gt hp) (ne_of_gt hq)] at h
      rw [h, ← hL0]
      try ring
    have hsum : (ti + uk) * L0 < Real.log p + Real.log q := by
      have := add_lt_add hlogp hlogq
      nlinarith [this]
    rw [h1]
    have hdist : L0 * (1 - ti - uk) = L0 - (ti + uk) * L0 := by ring
    rw [hdist]
    linarith [hsum]
  have hDpos : 0 < L0 * (1 - ti - uk) := mul_pos hL0pos hden
  have hstep : (Y / (p * q)) / (L0 * (1 - ti - uk)) ≤ (Y / (p * q)) / Real.log (Y / (p * q)) :=
    div_le_div_of_nonneg_left hxpos.le hlogxpos hlogx_lt.le
  have heq : (Y / (p * q)) / (L0 * (1 - ti - uk)) = Y / L0 * (1 / (p * q * (1 - ti - uk))) := by
    have hL0ne : L0 ≠ 0 := hL0pos.ne'
    have hDne : 1 - ti - uk ≠ 0 := hden.ne'
    field_simp [ne_of_gt hpqpos, hL0ne, hDne]
    try ring
  rwa [heq] at hstep
private lemma cell_integral_upper_q7w3z {ti uk h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 81) (hti0 : 11 / 27 ≤ ti) (hti1 : ti ≤ 34 / 81) (huk0 : 17 / 81 ≤ uk) (huk1 : uk ≤ 53 / 216) (hvpos : 0 < 1 - ti - uk - 2 * h) : h ^ 2 / (ti * uk * (1 - ti - uk - 2 * h)) ≤ (1 + 1000 * h) * (Real.log ((ti + h) / ti) * Real.log ((uk + h) / uk) / (1 - ti - uk)) := by
  have htpos : 0 < ti := by linarith
  have hukpos : 0 < uk := by linarith
  let v : ℝ := 1 - ti - uk
  have hvdef : v = 1 - ti - uk := rfl
  have hvpos' : 0 < v := by rw [hvdef]; linarith [hvpos]
  have hv2pos : 0 < v - 2 * h := by rw [hvdef]; linarith [hvpos]
  have hlogt_ge : h / (ti + h) ≤ Real.log ((ti + h) / ti) := by
    have hineq := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (ti + h) / ti by positivity)
    have heq : 1 - ((ti + h) / ti)⁻¹ = h / (ti + h) := by
      field_simp [htpos.ne', (show ti + h ≠ 0 by linarith)]
      try ring
    rwa [heq] at hineq
  have hlogu_ge : h / (uk + h) ≤ Real.log ((uk + h) / uk) := by
    have hineq := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (uk + h) / uk by positivity)
    have heq : 1 - ((uk + h) / uk)⁻¹ = h / (uk + h) := by
      field_simp [hukpos.ne', (show uk + h ≠ 0 by linarith)]
      try ring
    rwa [heq] at hineq
  have hlogt_nn : 0 ≤ Real.log ((ti + h) / ti) :=
    le_trans (by positivity) hlogt_ge
  have hprod_ge : h ^ 2 / ((ti + h) * (uk + h)) ≤ Real.log ((ti + h) / ti) * Real.log ((uk + h) / uk) := by
    have h1 := mul_le_mul hlogt_ge hlogu_ge
      (div_nonneg hh0.le (by linarith [hukpos, hh0])) hlogt_nn
    have heq : (h / (ti + h)) * (h / (uk + h)) = h ^ 2 / ((ti + h) * (uk + h)) := by
      field_simp [(show ti + h ≠ 0 by linarith), (show uk + h ≠ 0 by linarith)]
      try ring
    rwa [heq] at h1
  have hprod_div : h ^ 2 / ((ti + h) * (uk + h) * v) ≤ Real.log ((ti + h) / ti) * Real.log ((uk + h) / uk) / v := by
    have h1 := div_le_div_of_nonneg_right hprod_ge hvpos'.le
    have heq : (h ^ 2 / ((ti + h) * (uk + h))) / v = h ^ 2 / ((ti + h) * (uk + h) * v) := by
      field_simp [(show ti + h ≠ 0 by linarith), (show uk + h ≠ 0 by linarith),
        hvpos'.ne']
      try ring
    rwa [heq] at h1
  have hdiv_t : h / ti ≤ 3 * h := by
    rw [div_le_iff₀ htpos]
    nlinarith [hh0, hti0]
  have hdiv_u : h / uk ≤ 5 * h := by
    rw [div_le_iff₀ hukpos]
    nlinarith [hh0, huk0]
  have hcross_small : (h / ti) * (h / uk) ≤ h / 5 := by
    have h1 := mul_le_mul hdiv_t hdiv_u (div_nonneg hh0.le hukpos.le)
      (by linarith : 0 ≤ 3 * h)
    have hh2le : h ^ 2 ≤ h / 81 := by
      have := mul_le_mul_of_nonneg_left hh hh0.le
      nlinarith
    have heq : (3 * h) * (5 * h) ≤ h / 5 := by nlinarith [hh2le, hh0]
    exact le_trans h1 heq
  have hA : (1 + h / ti) * (1 + h / uk) ≤ 1 + 9 * h := by
    have hexp : (1 + h / ti) * (1 + h / uk) = 1 + (h / ti + h / uk + (h / ti) * (h / uk)) := by ring
    rw [hexp]
    linarith [hdiv_t, hdiv_u, hcross_small, hh0]
  have hv_ge : (217 / 648 : ℝ) ≤ v := by
    rw [hvdef]
    linarith [hti1, huk1]
  have h2v : 2 * h / v ≤ 6 * h := by
    rw [div_le_iff₀ hvpos']
    have hlin : (2 : ℝ) ≤ 6 * v := by nlinarith [hv_ge]
    have hm := mul_le_mul_of_nonneg_right hlin hh0.le
    nlinarith [hm]
  have h2000 : 2000 * h ^ 2 / v ≤ 100 * h := by
    rw [div_le_iff₀ hvpos']
    have hlin : 2000 * h ≤ 100 * v := by nlinarith [hv_ge, hh, hh0]
    have hm := mul_le_mul_of_nonneg_left hlin hh0.le
    nlinarith [hm]
  have hB : 1 + 9 * h ≤ (1 + 1000 * h) * (1 - 2 * h / v) := by
    have hexp : (1 + 1000 * h) * (1 - 2 * h / v) = 1 + 1000 * h - 2 * h / v - 2000 * h ^ 2 / v := by
      field_simp [hvpos'.ne']
      try ring
    rw [hexp]
    linarith [h2v, h2000, hh0]
  have hAB : (1 + h / ti) * (1 + h / uk) ≤ (1 + 1000 * h) * (1 - 2 * h / v) := le_trans hA hB
  have hAeq : (1 + h / ti) * (1 + h / uk) = ((ti + h) * (uk + h)) / (ti * uk) := by
    field_simp [htpos.ne', hukpos.ne']
    try ring
  have hBeq : (1 + 1000 * h) * (1 - 2 * h / v) = (1 + 1000 * h) * (v - 2 * h) / v := by
    field_simp [hvpos'.ne']
    try ring
  rw [hAeq, hBeq] at hAB
  have hcross_ineq : (ti + h) * (uk + h) * v ≤ (1 + 1000 * h) * ti * uk * (v - 2 * h) := by
    have hposmult : 0 < (ti * uk) * v := mul_pos (mul_pos htpos hukpos) hvpos'
    have hm := mul_le_mul_of_nonneg_right hAB hposmult.le
    have h1 : (((ti + h) * (uk + h)) / (ti * uk)) * ((ti * uk) * v) = (ti + h) * (uk + h) * v := by
      field_simp [htpos.ne', hukpos.ne']
      try ring
    have h2 : ((1 + 1000 * h) * (v - 2 * h) / v) * ((ti * uk) * v) = (1 + 1000 * h) * ti * uk * (v - 2 * h) := by
      field_simp [hvpos'.ne']
      try ring
    rwa [h1, h2] at hm
  have hmain : h ^ 2 / (ti * uk * (v - 2 * h)) ≤ (1 + 1000 * h) * (h ^ 2 / ((ti + h) * (uk + h) * v)) := by
    have hDpos : 0 < (ti + h) * (uk + h) * v := by positivity
    have hdenpos : 0 < ti * uk * (v - 2 * h) := by positivity
    have hh2pos : 0 < h ^ 2 := pow_pos hh0 2
    rw [div_le_iff₀ hdenpos]
    have hgoal : ((1 + 1000 * h) * (h ^ 2 / ((ti + h) * (uk + h) * v))) * (ti * uk * (v - 2 * h)) = h ^ 2 * ((1 + 1000 * h) * ti * uk * (v - 2 * h)) / ((ti + h) * (uk + h) * v) := by
      field_simp [(show ti + h ≠ 0 by linarith), (show uk + h ≠ 0 by linarith),
        hvpos'.ne']
      try ring
    rw [hgoal]
    rw [le_div_iff₀ hDpos]
    have hm := mul_le_mul_of_nonneg_left hcross_ineq hh2pos.le
    linarith [hm]
  have hstep := mul_le_mul_of_nonneg_left hprod_div
    (by positivity : (0 : ℝ) ≤ 1 + 1000 * h)
  have hv_eq : v = 1 - ti - uk := hvdef
  refine le_trans hmain ?_
  refine le_trans hstep ?_
  rw [hv_eq]
private lemma inner47_le_width_q7w3z {t : ℝ} (ht0 : 11 / 27 ≤ t) (ht1 : t ≤ 34 / 81) : inner47 t ≤ 35 * ((25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t)) := by
  have hab : 17 / 12 - 23 / 8 * t ≤ 25 / 72 - t / 4 := by linarith [ht0]
  have htpos : 0 < t := by linarith [ht0]
  have hr : IntervalIntegrable (fun u : ℝ => 1 / (t * u * (1 - t - u))) MeasureTheory.volume (17 / 12 - 23 / 8 * t) (25 / 72 - t / 4) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub continuousOn_id)
    · intro u hu
      have hL : 17 / 81 ≤ 17 / 12 - 23 / 8 * t := by linarith [ht1]
      have hu0 : 0 < u := by linarith [hu.1, hL]
      have hU : 25 / 72 - t / 4 ≤ 53 / 216 := by linarith [ht0]
      have hv : 0 < 1 - t - u := by linarith [hu.2, hU, ht1]
      exact (mul_pos (mul_pos htpos hu0) hv).ne'
  have hm := intervalIntegral.integral_mono_on hab hr
    (intervalIntegrable_const (c := (35 : ℝ)))
    (fun u hu => region47_kernel_le35_q7w3z ht0 ht1 hu.1 hu.2)
  have hval : (∫ u in (17 / 12 - 23 / 8 * t)..(25 / 72 - t / 4), (35 : ℝ)) = 35 * ((25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t)) := by
    rw [intervalIntegral.integral_const]
    try ring
  unfold inner47
  rwa [hval] at hm
private lemma kernel_interval_le35_mul_q7w3z {t a b : ℝ} (ht0 : 11 / 27 ≤ t) (ht1 : t ≤ 34 / 81) (ha : 17 / 12 - 23 / 8 * t ≤ a) (hb : b ≤ 25 / 72 - t / 4) (hab : a ≤ b) : (∫ u in a..b, 1 / (t * u * (1 - t - u))) ≤ 35 * (b - a) := by
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (t * u * (1 - t - u))) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub continuousOn_id)
    · intro u hu
      have htpos : 0 < t := by linarith
      have hL : 17 / 81 ≤ 17 / 12 - 23 / 8 * t := by linarith [ht1]
      have hupos : 0 < u := by linarith [hu.1, ha, hL]
      have hU : 25 / 72 - t / 4 ≤ 53 / 216 := by linarith [ht0]
      have hvpos : 0 < 1 - t - u := by linarith [hu.2, hb, hU, ht1]
      exact (mul_pos (mul_pos htpos hupos) hvpos).ne'
  have hbound : ∀ u ∈ Set.Icc a b, 1 / (t * u * (1 - t - u)) ≤ 35 := by
    intro u hu
    exact region47_kernel_le35_q7w3z ht0 ht1 (le_trans ha hu.1) (le_trans hu.2 hb)
  have hm := intervalIntegral.integral_mono_on hab hint
    (intervalIntegrable_const (c := (35 : ℝ))) hbound
  have hval : (∫ u in a..b, (35 : ℝ)) = 35 * (b - a) := by
    rw [intervalIntegral.integral_const]
    try ring
  rwa [hval] at hm
private lemma cell_g_intervalIntegrable_q7w3z {t a b : ℝ} (ht0 : 11 / 27 ≤ t) (ht1 : t ≤ 34 / 81) (ha0 : 17 / 81 ≤ a) (hb1 : b ≤ 41 / 81) (hab : a ≤ b) : IntervalIntegrable (fun u : ℝ => 1 / (t * u * (1 - t - u))) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.div continuousOn_const
  · exact (continuousOn_const.mul continuousOn_id).mul
      (continuousOn_const.sub continuousOn_id)
  · intro u hu
    have htpos : 0 < t := by linarith
    have hupos : 0 < u := by linarith [hu.1, ha0]
    have hvpos : 0 < 1 - t - u := by linarith [hu.2, hb1, ht1]
    exact (mul_pos (mul_pos htpos hupos) hvpos).ne'
private lemma grid_column_cover_q7w3z (M : ℕ) (hM : 0 < M) (h : ℝ) (hhdef : h = 1 / (81 * (M : ℝ))) (i : ℕ) (hi : i < M) (t ti ti1 : ℝ) (htidef : ti = 11 / 27 + (i : ℝ) * h) (hti1def : ti1 = ti + h) (htlo : ti ≤ t) (hthi : t ≤ ti1) (uk : ℕ → ℝ) (hukdef : ∀ k, uk k = 17 / 81 + (k : ℝ) * h) : inner47 t ≤ (∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * ti ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti1 / 4) then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) + 35 * (41 / 8) * h := by
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hhle : h ≤ 1 / 81 := by
    rw [hhdef, div_le_iff₀ (by positivity : (0 : ℝ) < 81 * (M : ℝ))]
    norm_num
    nlinarith [hMge1]
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hMh : (M : ℝ) * h = 1 / 81 := by
    rw [hhdef]
    field_simp [hMne]
    try ring
  have hti0 : 11 / 27 ≤ ti := by
    rw [htidef]
    have h1 : 0 ≤ (i : ℝ) * h := by positivity
    linarith
  have hti1_le : ti1 ≤ 34 / 81 := by
    rw [hti1def, htidef]
    have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hi
    have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
      mul_le_mul_of_nonneg_right hile hhpos.le
    rw [hMh] at hmul
    have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
    linarith
  have ht0 : 11 / 27 ≤ t := hti0.trans htlo
  have ht1 : t ≤ 34 / 81 := le_trans hthi hti1_le
  let K : ℕ := 24 * M
  let Adm : ℕ → Prop := fun k =>
    17 / 12 - 23 / 8 * ti ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti1 / 4
  have hKreal : (K : ℝ) = 24 * (M : ℝ) := by dsimp [K]; push_cast; ring
  have hK_eq : (K : ℝ) * h = 8 / 27 := by
    rw [hKreal]
    calc (24 * (M : ℝ)) * h = 24 * ((M : ℝ) * h) := by ring
      _ = 24 * (1 / 81) := by rw [hMh]
      _ = 8 / 27 := by norm_num
  have huk_mono : ∀ a b : ℕ, a ≤ b → uk a ≤ uk b := by
    intro a b hab
    rw [hukdef a, hukdef b]
    have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hm := mul_le_mul_of_nonneg_right hR hhpos.le
    linarith
  have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
    intro k
    rw [hukdef k, hukdef (k + 1)]
    push_cast
    try ring
  have huk_nonneg : ∀ k : ℕ, 17 / 81 ≤ uk k := by
    intro k
    rw [hukdef k]
    have h1 : 0 ≤ (k : ℝ) * h := by positivity
    linarith
  have huk_leK : ∀ k : ℕ, k ≤ K → uk k ≤ 41 / 81 := by
    intro k hk
    rw [hukdef k]
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hkR hhpos.le
    rw [hK_eq] at hm
    linarith
  have hterm_nn : ∀ k ∈ Finset.range K, 0 ≤ (if Adm k then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) := by
    intro k hkrange
    have hklt : k < K := Finset.mem_range.mp hkrange
    split_ifs with hkadm
    · apply intervalIntegral.integral_nonneg
      · rw [huk_succ k]
        linarith [hhpos]
      · intro u hu
        have hupos : 0 < u := by linarith [hu.1, huk_nonneg k]
        have huk1le : uk (k + 1) ≤ 41 / 81 := by
          apply huk_leK (k + 1)
          omega
        have hdenpos : 0 < t * u * (1 - t - u) := by
          have htpos : 0 < t := by linarith
          have hvpos : 0 < 1 - t - u := by linarith [hu.2, huk1le, ht1]
          exact mul_pos (mul_pos htpos hupos) hvpos
        exact div_nonneg (by norm_num) hdenpos.le
    · simp
  have hsum_nn : 0 ≤ (∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * ti ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti1 / 4) then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) := by
    have := Finset.sum_nonneg hterm_nn
    simpa [K, Adm] using this
  by_cases hi0 : i = 0
  · have hti_eq : ti = 11 / 27 := by rw [htidef, hi0]; norm_num
    have hw : (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) ≤ 21 / 8 * h := by
      have htsub : t - 11 / 27 ≤ h := by
        have h1 : ti1 = 11 / 27 + h := by rw [hti1def, hti_eq]; try ring
        linarith
      have heq : (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) = 21 / 8 * (t - 11 / 27) := by
        try ring
      rw [heq]
      nlinarith [htsub, hhpos]
    have hinner := inner47_le_width_q7w3z ht0 ht1
    have hw_nn : 0 ≤ (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) := by
      have heq : (25 / 72 - t / 4) - (17 / 12 - 23 / 8 * t) = 21 / 8 * (t - 11 / 27) := by
        try ring
      rw [heq]
      nlinarith [ht0]
    have hstep1 : inner47 t ≤ 35 * (21 / 8 * h) := by
      refine le_trans hinner ?_
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
    have hstep2 : 35 * (21 / 8 * h) ≤ 35 * (41 / 8) * h + 35 * (41 / 8) * h := by
      have h1 : (21 / 8 : ℝ) ≤ 2 * (41 / 8) := by norm_num
      have h2 : 35 * (21 / 8 * h) = 35 * (21 / 8) * h := by ring
      have h3 : 35 * (41 / 8) * h + 35 * (41 / 8) * h = 35 * (2 * (41 / 8)) * h := by ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 35)) hhpos.le
    linarith [hstep1, hstep2, hsum_nn]
  · have hi1 : 1 ≤ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0)
    have hLti_ge : 17 / 81 ≤ 17 / 12 - 23 / 8 * ti := by linarith [hti1_le]
    let z : ℝ := (17 / 12 - 23 / 8 * ti - 17 / 81) / h
    have hz0 : 0 ≤ z := by
      dsimp [z]
      apply div_nonneg <;> linarith
    let kk : ℕ := Nat.ceil z
    have hz_h : z * h = 17 / 12 - 23 / 8 * ti - 17 / 81 := by
      dsimp [z]
      field_simp [hhpos.ne']
    have hkk_ge : z ≤ (kk : ℝ) := Nat.le_ceil z
    have hkk_sum : 17 / 12 - 23 / 8 * ti ≤ uk kk := by
      have hm := mul_le_mul_of_nonneg_right hkk_ge hhpos.le
      rw [hz_h] at hm
      rw [hukdef kk]
      linarith
    have hkk_lt : uk kk < 17 / 12 - 23 / 8 * ti + h := by
      have hlt : (kk : ℝ) < z + 1 := Nat.ceil_lt_add_one hz0
      have hm := mul_lt_mul_of_pos_right hlt hhpos
      rw [add_mul, one_mul, hz_h] at hm
      rw [hukdef kk]
      linarith
    have hwidth_col : (25 / 72 - ti1 / 4) - (17 / 12 - 23 / 8 * ti) = (21 / 8 * (i : ℝ) - 1 / 4) * h := by
      rw [hti1def, htidef]
      try ring
    have hwidth_ge : 2 * h ≤ (25 / 72 - ti1 / 4) - (17 / 12 - 23 / 8 * ti) := by
      rw [hwidth_col]
      have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      nlinarith [hiR, hhpos]
    have hkk_uk_lt : uk (kk + 1) < 25 / 72 - ti1 / 4 := by
      rw [huk_succ kk]
      linarith
    have hkk_Kreal : (kk : ℝ) < (K : ℝ) := by
      have hL_le : 17 / 12 - 23 / 8 * ti - 17 / 81 ≤ 23 / 648 := by
        linarith [hti0]
      have hz_le : z ≤ 23 * (M : ℝ) / 8 := by
        dsimp [z]
        have h1 := div_le_div_of_nonneg_right hL_le hhpos.le
        have heq : (23 / 648 : ℝ) / h = 23 * (M : ℝ) / 8 := by
          rw [hhdef]
          field_simp [hMne]
          ring_nf
        linarith [h1, heq]
      have hlt : (kk : ℝ) < z + 1 := Nat.ceil_lt_add_one hz0
      rw [hKreal]
      nlinarith [hlt, hz_le, hMge1]
    have hkk_K : kk < K := by exact_mod_cast hkk_Kreal
    let S : Finset ℕ := (Finset.range K).filter Adm
    have hkkS : kk ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkk_K, ?_⟩
      exact ⟨hkk_sum, hkk_uk_lt⟩
    have hSne : S.Nonempty := ⟨kk, hkkS⟩
    let k0 : ℕ := S.min' hSne
    let kmax : ℕ := S.max' hSne
    have hk0mem : k0 ∈ S := S.min'_mem hSne
    have hkmaxmem : kmax ∈ S := S.max'_mem hSne
    have hk0adm : Adm k0 := (Finset.mem_filter.mp hk0mem).2
    have hkmaxadm : Adm kmax := (Finset.mem_filter.mp hkmaxmem).2
    have hk0le : ∀ k ∈ S, k0 ≤ k := fun k hk => S.min'_le k hk
    have hlekmax : ∀ k ∈ S, k ≤ kmax := fun k hk => S.le_max' k hk
    have hS_eq : S = Finset.Ico k0 (kmax + 1) := by
      ext k
      simp only [Finset.mem_Ico]
      constructor
      · intro hk
        exact ⟨hk0le k hk, Nat.lt_succ_of_le (hlekmax k hk)⟩
      · rintro ⟨hk0k, hklt⟩
        have hkSrange : k ∈ Finset.range K := by
          have hkmax_mem_range := (Finset.mem_filter.mp hkmaxmem).1
          have hkmaxK : kmax < K := Finset.mem_range.mp hkmax_mem_range
          exact Finset.mem_range.mpr (lt_of_le_of_lt (by omega : k ≤ kmax) hkmaxK)
        have hkmax' : k ≤ kmax := by omega
        refine Finset.mem_filter.mpr ⟨hkSrange, ?_⟩
        constructor
        · exact le_trans hk0adm.1 (huk_mono k0 k hk0k)
        · have h1 : uk (k + 1) ≤ uk (kmax + 1) :=
            huk_mono (k + 1) (kmax + 1) (by omega)
          exact lt_of_le_of_lt h1 hkmaxadm.2
    have hk0max : k0 ≤ kmax := S.min'_le_max' hSne
    let a0 : ℝ := uk k0
    let a1 : ℝ := uk (kmax + 1)
    have ha0a1 : a0 ≤ a1 := huk_mono k0 (kmax + 1) (by omega)
    have hLa0 : 17 / 12 - 23 / 8 * t ≤ a0 := by
      have hLdec : 17 / 12 - 23 / 8 * t ≤ 17 / 12 - 23 / 8 * ti := by nlinarith [htlo]
      exact le_trans hLdec hk0adm.1
    have ha1U : a1 ≤ 25 / 72 - t / 4 := by
      have hUdec : 25 / 72 - ti1 / 4 ≤ 25 / 72 - t / 4 := by nlinarith [hthi]
      exact le_trans (le_of_lt hkmaxadm.2) hUdec
    have hW_eq : (∑ k ∈ Finset.range (24 * M), if Adm k then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) = ∫ u in a0..a1, 1 / (t * u * (1 - t - u)) := by
      have h1 : (∑ k ∈ Finset.range K, if Adm k then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) = ∑ k ∈ S, ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) := by
        dsimp [S]
        rw [Finset.sum_filter]
      have h2 : (∑ k ∈ S, ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u))) = ∑ k ∈ Finset.Ico k0 (kmax + 1), ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) := by
        rw [hS_eq]
      have h3 : (∑ k ∈ Finset.Ico k0 (kmax + 1), ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u))) = ∫ u in a0..a1, 1 / (t * u * (1 - t - u)) := by
        refine intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => uk k) (f := fun u : ℝ => 1 / (t * u * (1 - t - u)))
          (μ := MeasureTheory.volume) (m := k0) (n := kmax + 1) (by omega) ?_
        intro k hk
        obtain ⟨_, hklt⟩ := hk
        have hkmaxK : kmax < K :=
          Finset.mem_range.mp (Finset.mem_filter.mp hkmaxmem).1
        have hk1K : k + 1 ≤ K := by omega
        have hle : uk k ≤ uk (k + 1) := by
          rw [huk_succ k]
          linarith [hhpos]
        exact cell_g_intervalIntegrable_q7w3z ht0 ht1 (huk_nonneg k)
          (huk_leK (k + 1) hk1K) hle
      calc (∑ k ∈ Finset.range (24 * M),
          if Adm k then
            ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0)
          = ∑ k ∈ Finset.range K,
              if Adm k then
                ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0 := by
              dsimp [K]
        _ = ∑ k ∈ S, ∫ u in (uk k)..(uk (k + 1)),
              1 / (t * u * (1 - t - u)) := h1
        _ = ∑ k ∈ Finset.Ico k0 (kmax + 1),
              ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) := h2
        _ = ∫ u in a0..a1, 1 / (t * u * (1 - t - u)) := h3
    have hgap_low : a0 - (17 / 12 - 23 / 8 * t) ≤ 31 / 8 * h := by
      have huk0_lt : uk k0 < 17 / 12 - 23 / 8 * ti + h := by
        exact lt_of_le_of_lt (huk_mono k0 kk (hk0le kk hkkS)) hkk_lt
      have hLdiff : (17 / 12 - 23 / 8 * ti) - (17 / 12 - 23 / 8 * t) = 23 / 8 * (t - ti) := by ring
      have htminus : t - ti ≤ h := by linarith [hthi, hti1def]
      have hLpart : (17 / 12 - 23 / 8 * ti) - (17 / 12 - 23 / 8 * t) ≤ 23 / 8 * h := by
        rw [hLdiff]
        nlinarith [htminus, hhpos]
      dsimp [a0]
      linarith [huk0_lt, hLpart]
    have hgap_high : (25 / 72 - t / 4) - a1 ≤ 5 / 4 * h := by
      have hkmaxK : kmax < K :=
        Finset.mem_range.mp (Finset.mem_filter.mp hkmaxmem).1
      have hkmax1K : kmax + 1 < K := by
        by_contra hnot
        have heq : kmax + 1 = K := by omega
        have ha1_eq : a1 = 41 / 81 := by
          dsimp [a1]
          rw [heq, hukdef K]
          rw [hK_eq]
          norm_num
        have hti1_ge : 11 / 27 ≤ ti1 := by linarith [hti1def, hti0, hhpos]
        have hUle : 25 / 72 - ti1 / 4 ≤ 53 / 216 := by linarith
        have hlt1 : a1 < 25 / 72 - ti1 / 4 := hkmaxadm.2
        rw [ha1_eq] at hlt1
        linarith
      have hk'low : 17 / 12 - 23 / 8 * ti ≤ uk (kmax + 1) :=
        le_trans hk0adm.1 (huk_mono k0 (kmax + 1) (by omega))
      have hnotadm : ¬ uk (kmax + 2) < 25 / 72 - ti1 / 4 := by
        intro hlt
        have hmem : kmax + 1 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkmax1K, ?_⟩
          exact ⟨hk'low, hlt⟩
        have := hlekmax (kmax + 1) hmem
        omega
      have hUle_uk : 25 / 72 - ti1 / 4 ≤ uk (kmax + 2) := le_of_not_gt hnotadm
      have hpart1 : (25 / 72 - t / 4) - (25 / 72 - ti1 / 4) = (ti1 - t) / 4 := by ring
      have hpart1le : (ti1 - t) / 4 ≤ h / 4 := by nlinarith [hthi, hti1def]
      have hpart2 : (25 / 72 - ti1 / 4) - a1 ≤ h := by
        have hdiff : uk (kmax + 2) - a1 = h := by
          dsimp [a1]
          rw [huk_succ (kmax + 1)]
          try ring
        linarith [hUle_uk, hdiff]
      linarith [hpart1, hpart1le, hpart2]
    have hL17 : 17 / 81 ≤ 17 / 12 - 23 / 8 * t := by linarith [ht1]
    have hU41 : 25 / 72 - t / 4 ≤ 41 / 81 := by
      have hUle : 25 / 72 - t / 4 ≤ 53 / 216 := by linarith [ht0]
      linarith
    have ha0_17 : 17 / 81 ≤ a0 := le_trans hL17 hLa0
    have ha0_41 : a0 ≤ 41 / 81 :=
      le_trans ha0a1 (le_trans ha1U hU41)
    have ha1_17 : 17 / 81 ≤ a1 := le_trans ha0_17 ha0a1
    have ha1_41 : a1 ≤ 41 / 81 := le_trans ha1U hU41
    have hLa0_41 : 17 / 12 - 23 / 8 * t ≤ 41 / 81 := le_trans hLa0 ha0_41
    have ha1U_17 : 17 / 81 ≤ 25 / 72 - t / 4 := le_trans ha1_17 ha1U
    have hL_le_a1 : 17 / 12 - 23 / 8 * t ≤ a1 := le_trans hLa0 ha0a1
    let g : ℝ → ℝ := fun u => 1 / (t * u * (1 - t - u))
    have hint_La0 : IntervalIntegrable g MeasureTheory.volume (17 / 12 - 23 / 8 * t) a0 :=
      cell_g_intervalIntegrable_q7w3z ht0 ht1 hL17 ha0_41 hLa0
    have hint_a0U : IntervalIntegrable g MeasureTheory.volume a0 (25 / 72 - t / 4) :=
      cell_g_intervalIntegrable_q7w3z ht0 ht1 ha0_17 hU41 (le_trans ha0a1 ha1U)
    have hint_a0a1 : IntervalIntegrable g MeasureTheory.volume a0 a1 :=
      cell_g_intervalIntegrable_q7w3z ht0 ht1 ha0_17 ha1_41 ha0a1
    have hint_a1U : IntervalIntegrable g MeasureTheory.volume a1 (25 / 72 - t / 4) :=
      cell_g_intervalIntegrable_q7w3z ht0 ht1 ha1_17 hU41 ha1U
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_La0 hint_a0U
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_a0a1 hint_a1U
    have hinner_split : inner47 t = (∫ u in (17 / 12 - 23 / 8 * t)..a0, g u) + (∫ u in a0..a1, g u) + (∫ u in a1..(25 / 72 - t / 4), g u) := by
      unfold inner47
      change (∫ u in (17 / 12 - 23 / 8 * t)..(25 / 72 - t / 4), g u) = _
      linarith [hsplit1, hsplit2]
    have hb1 := kernel_interval_le35_mul_q7w3z ht0 ht1
      (le_rfl : 17 / 12 - 23 / 8 * t ≤ 17 / 12 - 23 / 8 * t)
      (le_trans ha0a1 ha1U) hLa0
    have hb2 := kernel_interval_le35_mul_q7w3z ht0 ht1
      hL_le_a1 (le_rfl : 25 / 72 - t / 4 ≤ 25 / 72 - t / 4)
      ha1U
    change (∫ u in (17 / 12 - 23 / 8 * t)..a0, g u) ≤
      35 * (a0 - (17 / 12 - 23 / 8 * t)) at hb1
    change (∫ u in a1..(25 / 72 - t / 4), g u) ≤
      35 * ((25 / 72 - t / 4) - a1) at hb2
    have htotal_gap : 35 * (a0 - (17 / 12 - 23 / 8 * t)) + 35 * ((25 / 72 - t / 4) - a1) ≤ 35 * (41 / 8) * h := by
      nlinarith [hgap_low, hgap_high, hhpos]
    change inner47 t ≤ (∑ k ∈ Finset.range (24 * M),
        if Adm k then
          ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0)
        + 35 * (41 / 8) * h
    change (∑ k ∈ Finset.range (24 * M),
        if Adm k then
          ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0)
        = ∫ u in a0..a1, g u at hW_eq
    linarith [hinner_split, hb1, hb2, htotal_gap, hW_eq]
private lemma cell_u_integral_le_const_q7w3z {t ti uk h : ℝ} (hh0 : 0 < h) (htlo : ti ≤ t) (hthi : t ≤ ti + h) (hti0 : 11 / 27 ≤ ti) (hti1 : ti + h ≤ 34 / 81) (huk0 : 17 / 81 ≤ uk) (huk1 : uk + h ≤ 41 / 81) (hvpos : 0 < 1 - ti - uk - 2 * h) : (∫ u in uk..(uk + h), 1 / (t * u * (1 - t - u))) ≤ h * (1 / (ti * uk * (1 - ti - uk - 2 * h))) := by
  have ht0 : 11 / 27 ≤ t := hti0.trans htlo
  have ht1 : t ≤ 34 / 81 := le_trans hthi hti1
  have htpos : 0 < t := by linarith
  have hukpos : 0 < uk := by linarith
  have habe : uk ≤ uk + h := by linarith
  have hint := cell_g_intervalIntegrable_q7w3z (t := t) (a := uk) (b := uk + h)
    ht0 ht1 huk0 huk1 habe
  have htipos : 0 < ti := by linarith
  have hdenbase : 0 < ti * uk * (1 - ti - uk - 2 * h) :=
    mul_pos (mul_pos htipos hukpos) hvpos
  have hbound : ∀ u ∈ Set.Icc uk (uk + h), 1 / (t * u * (1 - t - u)) ≤ 1 / (ti * uk * (1 - ti - uk - 2 * h)) := by
    intro u hu
    have hupos : 0 < u := by linarith [hu.1, hukpos]
    have htu_le : ti * uk ≤ t * u :=
      mul_le_mul htlo hu.1 hukpos.le htpos.le
    have hv_le : 1 - ti - uk - 2 * h ≤ 1 - t - u := by
      linarith [hthi, hu.2]
    have hden : ti * uk * (1 - ti - uk - 2 * h) ≤ t * u * (1 - t - u) :=
      mul_le_mul htu_le hv_le hvpos.le (mul_nonneg htpos.le hupos.le)
    exact one_div_le_one_div_of_le hdenbase hden
  have hm := intervalIntegral.integral_mono_on habe hint
    (intervalIntegrable_const (c := (1 / (ti * uk * (1 - ti - uk - 2 * h)) : ℝ)))
    hbound
  have hval : (∫ _u in uk..(uk + h), (1 / (ti * uk * (1 - ti - uk - 2 * h)) : ℝ)) = h * (1 / (ti * uk * (1 - ti - uk - 2 * h))) := by
    rw [intervalIntegral.integral_const]
    try ring
  rwa [hval] at hm
private lemma sum_Ioc_partition_q7w3z (f : ℕ → ℝ) (X : ℕ → ℕ) (M : ℕ) (hmono : ∀ i j, i ≤ j → j ≤ M → X i ≤ X j) : (∑ n ∈ Finset.Ioc (X 0) (X M), f n) = ∑ i ∈ Finset.range M, ∑ n ∈ Finset.Ioc (X i) (X (i + 1)), f n := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h0M : X 0 ≤ X M := hmono 0 M (Nat.zero_le M) (Nat.le_succ M)
    have hMM1 : X M ≤ X (M + 1) := hmono M (M + 1) (Nat.le_succ M) (le_refl (M + 1))
    have hunion : Finset.Ioc (X 0) (X M) ∪ Finset.Ioc (X M) (X (M + 1)) = Finset.Ioc (X 0) (X (M + 1)) := Finset.Ioc_union_Ioc_eq_Ioc h0M hMM1
    have hdisj : Disjoint (Finset.Ioc (X 0) (X M)) (Finset.Ioc (X M) (X (M + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have h1' := (Finset.mem_Ioc.mp h1).2
      have h2' := (Finset.mem_Ioc.mp h2).1
      omega
    have ih' := ih (fun i j hij hj => hmono i j hij (le_trans hj (Nat.le_succ M)))
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_range_succ, ← ih']
private lemma grid_riemann_upper_q7w3z (M : ℕ) (hM : 0 < M) (h : ℝ) (hhdef : h = 1 / (81 * (M : ℝ))) (uk : ℕ → ℝ) (hukdef : ∀ k, uk k = 17 / 81 + (k : ℝ) * h) : integral47 ≤ (1 + 1000 * h) * (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (uk (k + 1) / uk k) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) else 0) + 35 * (41 / 8) * (h / 81) := by
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hhle : h ≤ 1 / 81 := by
    rw [hhdef, div_le_iff₀ (by positivity : (0 : ℝ) < 81 * (M : ℝ))]
    norm_num
    nlinarith [hMge1]
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hMh : (M : ℝ) * h = 1 / 81 := by
    rw [hhdef]
    field_simp [hMne]
    try ring
  let K : ℕ := 24 * M
  let ti : ℕ → ℝ := fun i => 11 / 27 + (i : ℝ) * h
  have hti_succ : ∀ i : ℕ, ti (i + 1) = ti i + h := by
    intro i
    dsimp [ti]
    push_cast
    try ring
  have hti_mono : ∀ i j : ℕ, i ≤ j → ti i ≤ ti j := by
    intro i j hij
    dsimp [ti]
    have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_right hR hhpos.le
    linarith
  have hti0 : ti 0 = 11 / 27 := by dsimp [ti]; norm_num
  have htiM : ti M = 34 / 81 := by
    dsimp [ti]
    have hMh' : (M : ℝ) * h = 1 / 81 := hMh
    linarith
  have hinner_cont : ContinuousOn inner47 (Set.Icc (11 / 27 : ℝ) (34 / 81)) :=
    inner47_continuousOn
  have hint_part : (∑ i ∈ Finset.range M, ∫ t in (ti i)..(ti (i + 1)), inner47 t) = integral47 := by
    have hint : ∀ i < M, IntervalIntegrable inner47 MeasureTheory.volume (ti i) (ti (i + 1)) := by
      intro i hi
      have hsub : Set.Icc (ti i) (ti (i + 1)) ⊆ Set.Icc (11 / 27 : ℝ) (34 / 81) := by
        intro x hx
        have h1 : ti 0 ≤ ti i := hti_mono 0 i (Nat.zero_le i)
        have h2 : ti (i + 1) ≤ ti M := hti_mono (i + 1) M (by omega)
        rw [hti0] at h1
        rw [htiM] at h2
        exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩
      have hcont : ContinuousOn inner47 (Set.Icc (ti i) (ti (i + 1))) :=
        hinner_cont.mono hsub
      have hle : ti i ≤ ti (i + 1) := by rw [hti_succ i]; linarith [hhpos]
      exact hcont.intervalIntegrable_of_Icc hle
    have hpart := intervalIntegral.sum_integral_adjacent_intervals
      (a := ti) (f := inner47) (n := M) hint
    rw [hti0, htiM] at hpart
    unfold integral47
    exact hpart
  have hstep_i : ∀ i ∈ Finset.range M, (∫ t in (ti i)..(ti (i + 1)), inner47 t) ≤ h * ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h) := by
    intro i hi
    have hti0_i : 11 / 27 ≤ ti i := by
      dsimp [ti]
      have h1 : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    have hti1_i : ti (i + 1) ≤ 34 / 81 := by
      rw [hti_succ i]
      have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
        mul_le_mul_of_nonneg_right hile hhpos.le
      rw [hMh] at hmul
      dsimp [ti]
      have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
      linarith
    have hti1_ge : 11 / 27 ≤ ti (i + 1) := by
      rw [hti_succ i]; linarith [hti0_i, hhpos]
    have hti_i_eq : ti i = 11 / 27 + (i : ℝ) * h := rfl
    have hti1_eq : ti (i + 1) = ti i + h := hti_succ i
    have hK_eq : (K : ℝ) * h = 8 / 27 := by
      dsimp [K]
      have hKreal : ((24 * M : ℕ) : ℝ) = 24 * (M : ℝ) := by push_cast; ring
      rw [hKreal]
      calc (24 * (M : ℝ)) * h = 24 * ((M : ℝ) * h) := by ring
        _ = 24 * (1 / 81) := by rw [hMh]
        _ = 8 / 27 := by norm_num
    have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
      intro k
      rw [hukdef k, hukdef (k + 1)]
      push_cast
      try ring
    have huk_nonneg : ∀ k : ℕ, 17 / 81 ≤ uk k := by
      intro k
      rw [hukdef k]
      have h1 : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    have huk_leK : ∀ k : ℕ, k ≤ K → uk k ≤ 41 / 81 := by
      intro k hk
      rw [hukdef k]
      have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      have hm := mul_le_mul_of_nonneg_right hkR hhpos.le
      rw [hK_eq] at hm
      linarith
    let Ci : ℝ := (∑ k ∈ Finset.range K,
        if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧
            uk (k + 1) < 25 / 72 - ti (i + 1) / 4)
        then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0)
        + 35 * (41 / 8) * h
    have hpoint : ∀ t ∈ Set.Icc (ti i) (ti (i + 1)), inner47 t ≤ Ci := by
      intro t ht
      have hcol := grid_column_cover_q7w3z M hM h hhdef i (Finset.mem_range.mp hi) t (ti i) (ti (i + 1))
        hti_i_eq hti1_eq ht.1 ht.2 uk hukdef
      have hsum_le : (∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then ∫ u in (uk k)..(uk (k + 1)), 1 / (t * u * (1 - t - u)) else 0) ≤ ∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0 := by
        dsimp [K]
        apply Finset.sum_le_sum
        intro k hkrange
        have hklt : k < 24 * M := Finset.mem_range.mp hkrange
        by_cases hAd : (17 / 12 - 23 / 8 * ti i ≤ uk k ∧
            uk (k + 1) < 25 / 72 - ti (i + 1) / 4)
        · rw [if_pos hAd, if_pos hAd]
          rw [huk_succ k]
          have hk1K : k + 1 ≤ K := by
            dsimp [K]; omega
          have huk1le : uk k + h ≤ 41 / 81 := by
            rw [← huk_succ k]
            exact huk_leK (k + 1) hk1K
          have hvpos : 0 < 1 - ti i - uk k - 2 * h := by
            have hti_le : ti i ≤ 34 / 81 := le_trans (by rw [hti_succ i]; linarith [hhpos]) hti1_i
            linarith [hti_le, huk1le, hhle]
          have ht2 : t ≤ ti i + h := by rw [← hti_succ i]; exact ht.2
          have hti1_h : ti i + h ≤ 34 / 81 := by rw [← hti_succ i]; exact hti1_i
          exact cell_u_integral_le_const_q7w3z hhpos ht.1 ht2 hti0_i hti1_h
            (huk_nonneg k) huk1le hvpos
        · rw [if_neg hAd, if_neg hAd]
      have hfin : inner47 t ≤ (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h := by linarith [hcol, hsum_le]
      simpa [Ci] using hfin
    have hle : ti i ≤ ti (i + 1) := by rw [hti_succ i]; linarith [hhpos]
    have hint_i : IntervalIntegrable inner47 MeasureTheory.volume (ti i) (ti (i + 1)) := by
      have hsub : Set.Icc (ti i) (ti (i + 1)) ⊆ Set.Icc (11 / 27 : ℝ) (34 / 81) := by
        intro x hx
        exact ⟨le_trans hti0_i hx.1, le_trans hx.2 hti1_i⟩
      exact (hinner_cont.mono hsub).intervalIntegrable_of_Icc hle
    have hint_const : IntervalIntegrable (fun _t : ℝ => Ci) MeasureTheory.volume (ti i) (ti (i + 1)) := intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hle hint_i hint_const hpoint
    have hval : (∫ _t in (ti i)..(ti (i + 1)), Ci) = h * Ci := by
      rw [intervalIntegral.integral_const]
      have hdiff : ti (i + 1) - ti i = h := by rw [hti_succ i]; ring
      rw [hdiff]
      try ring
    rw [hval] at hm
    exact hm
  have hsum_bound : (∑ i ∈ Finset.range M, (∫ t in (ti i)..(ti (i + 1)), inner47 t)) ≤ ∑ i ∈ Finset.range M, (h * ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h)) :=
    Finset.sum_le_sum hstep_i
  have hrewrite_i : ∀ i ∈ Finset.range M, h * ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h) = (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h ^ 2 / (ti i * uk k * (1 - ti i - uk k - 2 * h)) else 0) + h * (35 * (41 / 8) * h) := by
    intro i hi
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> ring
  have hAi_le_Bi : ∀ i ∈ Finset.range M, (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h ^ 2 / (ti i * uk k * (1 - ti i - uk k - 2 * h)) else 0) ≤ ∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then (1 + 1000 * h) * (Real.log ((ti i + h) / ti i) * Real.log ((uk k + h) / uk k) / (1 - ti i - uk k)) else 0 := by
    intro i hi
    apply Finset.sum_le_sum
    intro k hkrange
    have hklt : k < K := Finset.mem_range.mp hkrange
    have hti0_i : 11 / 27 ≤ ti i := by
      dsimp [ti]
      have h1 : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    have hti1_i : ti i + h ≤ 34 / 81 := by
      have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
        mul_le_mul_of_nonneg_right hile hhpos.le
      rw [hMh] at hmul
      have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
      have hti_eq : ti i = 11 / 27 + (i : ℝ) * h := rfl
      rw [hti_eq]
      linarith [hmul, hre]
    have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
      intro k
      rw [hukdef k, hukdef (k + 1)]
      push_cast
      try ring
    have huk_nonneg : ∀ k : ℕ, 17 / 81 ≤ uk k := by
      intro k
      rw [hukdef k]
      have h1 : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    have huk_leK : ∀ k : ℕ, k ≤ K → uk k ≤ 41 / 81 := by
      intro k hk
      rw [hukdef k]
      have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      have hm := mul_le_mul_of_nonneg_right hkR hhpos.le
      have hK_eq : (K : ℝ) * h = 8 / 27 := by
        dsimp [K]
        have hKreal : ((24 * M : ℕ) : ℝ) = 24 * (M : ℝ) := by push_cast; ring
        rw [hKreal]
        calc (24 * (M : ℝ)) * h = 24 * ((M : ℝ) * h) := by ring
          _ = 24 * (1 / 81) := by rw [hMh]
          _ = 8 / 27 := by norm_num
      rw [hK_eq] at hm
      linarith
    by_cases hAd : (17 / 12 - 23 / 8 * ti i ≤ uk k ∧
        uk (k + 1) < 25 / 72 - ti (i + 1) / 4)
    · rw [if_pos hAd, if_pos hAd]
      have hti1_ge : 11 / 27 ≤ ti (i + 1) := by
        rw [hti_succ i]; linarith [hti0_i, hhpos]
      have hti_le : ti i ≤ 34 / 81 := by linarith
      have huk_lt53 : uk k < 53 / 216 := by
        have h1 : uk (k + 1) < 25 / 72 - ti (i + 1) / 4 := hAd.2
        have hUle : 25 / 72 - ti (i + 1) / 4 ≤ 53 / 216 := by linarith
        rw [huk_succ k] at h1
        linarith
      have hk1K : k + 1 ≤ K := by omega
      have huk1le : uk k + h ≤ 41 / 81 := by
        rw [← huk_succ k]
        exact huk_leK (k + 1) hk1K
      have hvpos : 0 < 1 - ti i - uk k - 2 * h := by
        have htile : ti i ≤ 34 / 81 := by linarith
        linarith [htile, huk1le, hhle]
      exact cell_integral_upper_q7w3z (ti := ti i) (uk := uk k) (h := h)
        hhpos hhle hti0_i hti_le (huk_nonneg k) (le_of_lt huk_lt53) hvpos
    · rw [if_neg hAd, if_neg hAd]
  have hBi_factor : ∀ i ∈ Finset.range M, (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then (1 + 1000 * h) * (Real.log ((ti i + h) / ti i) * Real.log ((uk k + h) / uk k) / (1 - ti i - uk k)) else 0) = (1 + 1000 * h) * (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then Real.log ((ti i + h) / ti i) * Real.log (uk (k + 1) / uk k) / (1 - ti i - uk k) else 0) := by
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
      intro k
      rw [hukdef k, hukdef (k + 1)]
      push_cast
      try ring
    split_ifs
    · rw [← huk_succ k]
      try ring
    · ring
  have hfinal_bound : (∑ i ∈ Finset.range M, (h * ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h))) ≤ (1 + 1000 * h) * (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then Real.log ((ti i + h) / ti i) * Real.log (uk (k + 1) / uk k) / (1 - ti i - uk k) else 0) + 35 * (41 / 8) * (h / 81) := by
    have h1 : (∑ i ∈ Finset.range M, (h * ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h * (1 / (ti i * uk k * (1 - ti i - uk k - 2 * h))) else 0) + 35 * (41 / 8) * h))) = (∑ i ∈ Finset.range M, ((∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h ^ 2 / (ti i * uk k * (1 - ti i - uk k - 2 * h)) else 0) + h * (35 * (41 / 8) * h))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrewrite_i i hi
    rw [h1, Finset.sum_add_distrib]
    have h2 : (∑ i ∈ Finset.range M, (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then h ^ 2 / (ti i * uk k * (1 - ti i - uk k - 2 * h)) else 0)) ≤ ∑ i ∈ Finset.range M, (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then (1 + 1000 * h) * (Real.log ((ti i + h) / ti i) * Real.log ((uk k + h) / uk k) / (1 - ti i - uk k)) else 0) := Finset.sum_le_sum hAi_le_Bi
    have h3 : (∑ i ∈ Finset.range M, (∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then (1 + 1000 * h) * (Real.log ((ti i + h) / ti i) * Real.log ((uk k + h) / uk k) / (1 - ti i - uk k)) else 0)) = (1 + 1000 * h) * (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then Real.log ((ti i + h) / ti i) * Real.log (uk (k + 1) / uk k) / (1 - ti i - uk k) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hBi_factor i hi
    have h4 : (∑ i ∈ Finset.range M, h * (35 * (41 / 8) * h)) = 35 * (41 / 8) * (h / 81) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hMh72 : (M : ℝ) * h * h = h / 81 := by
        calc (M : ℝ) * h * h = ((M : ℝ) * h) * h := by ring
          _ = (1 / 81) * h := by rw [hMh]
          _ = h / 81 := by ring
      calc (M : ℝ) * (h * (35 * (41 / 8) * h))
          = 35 * (41 / 8) * ((M : ℝ) * h * h) := by ring
        _ = 35 * (41 / 8) * (h / 81) := by rw [hMh72]
    linarith [h2, h3, h4]
  have htarget_eq : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range K, if (17 / 12 - 23 / 8 * ti i ≤ uk k ∧ uk (k + 1) < 25 / 72 - ti (i + 1) / 4) then Real.log ((ti i + h) / ti i) * Real.log (uk (k + 1) / uk k) / (1 - ti i - uk k) else 0) = (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (uk (k + 1) / uk k) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) else 0) := by
    dsimp [K]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    have hti1 : ti (i + 1) = 11 / 27 + ((i : ℝ) + 1) * h := by
      rw [hti_succ i]
      dsimp [ti]
      try ring
    have hti0e : ti i = 11 / 27 + (i : ℝ) * h := rfl
    rw [hti1, hti0e]
    have hnum : (11 / 27 + (i : ℝ) * h) + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
    rw [hnum]
  have hbound_all := le_trans hsum_bound hfinal_bound
  have htarget_all := le_trans hbound_all (le_of_eq (congrArg (fun x =>
      (1 + 1000 * h) * x + 35 * (41 / 8) * (h / 81)) htarget_eq))
  rw [← hint_part]
  exact htarget_all
private lemma cell_sum_eq_q7w3z {Y h ti ua ub : ℝ} (hY : 1 < Y) (hh : 0 < h) (hti0 : 11 / 27 ≤ ti) (hti1 : ti + h ≤ 34 / 81) (huk0 : 17 / 81 ≤ ua) (hadm1 : 17 / 12 - 23 / 8 * ti ≤ ua) (hadm2 : ub < 25 / 72 - (ti + h) / 4) (huaub : ub = ua + h) : (∑ p ∈ Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊, ∑ q ∈ Finset.Ioc ⌊Y ^ ua⌋₊ ⌊Y ^ ub⌋₊, if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0) = ∑ p ∈ (Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ua⌋₊ ⌊Y ^ ub⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) := by
  have hRHS : (∑ p ∈ (Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ua⌋₊ ⌊Y ^ ub⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ)) = ∑ p ∈ Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊, if p.Prime then ∑ q ∈ Finset.Ioc ⌊Y ^ ua⌋₊ ⌊Y ^ ub⌋₊, if q.Prime then (roughCount Y (p * q) q : ℝ) else 0 else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpP : p.Prime
    · simp only [hpP, if_true]
      rw [Finset.sum_filter]
    · simp [hpP]
  rw [hRHS]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpP : p.Prime
  · simp only [hpP, if_true]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqP : q.Prime
    · simp only [hqP, if_true]
      have hpI0 := Finset.mem_Ioc.mp hp
      have hqI0 := Finset.mem_Ioc.mp hq
      have hqI : ⌊Y ^ ua⌋₊ < q ∧ q ≤ ⌊Y ^ (ua + h)⌋₊ := by
        rw [huaub] at hqI0
        exact hqI0
      have hadm2' : ua + h < 25 / 72 - (ti + h) / 4 := by
        rwa [huaub] at hadm2
      have hreg := cell_prime_region_q7w3z (Y := Y) (h := h) (ti := ti) (uk := ua)
        hY hh hti0 hti1 huk0 hadm1 hadm2' hpP hqP hpI0 hqI
      obtain ⟨h1, h2, h3, h4⟩ := hreg
      rw [if_pos ⟨trivial, trivial, h1, h2, h3, h4⟩]
    · simp [hpP, hqP]
  · simp [hpP]
private lemma rough47_full_ge_adm_cells_q7w3z (M : ℕ) (hM : 0 < M) (h : ℝ) (hhdef : h = 1 / (81 * (M : ℝ))) (Y : ℝ) (hY : 1 < Y) (uk : ℕ → ℝ) (hukdef : ∀ k, uk k = 17 / 81 + (k : ℝ) * h) : (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0) ≥ ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then ∑ p ∈ (Finset.Ioc ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊ ⌊Y ^ (11 / 27 + ((i : ℝ) + 1) * h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ (uk k)⌋₊ ⌊Y ^ (uk (k + 1))⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) else 0 := by
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hMh : (M : ℝ) * h = 1 / 81 := by
    rw [hhdef]
    field_simp [hMne]
    try ring
  have hYpos : 0 < Y := by linarith
  let K : ℕ := 24 * M
  let R : ℕ → ℕ → Prop := fun p q =>
    p.Prime ∧ q.Prime ∧
      (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧
        (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧
        (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ))
  let H : ℕ → ℕ → ℝ := fun p q =>
    if R p q then (roughCount Y (p * q) q : ℝ) else 0
  have hH_nonneg : ∀ p q, 0 ≤ H p q := by
    intro p q
    dsimp [H]
    split_ifs <;> positivity
  let X : ℕ → ℕ := fun i => ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊
  let U : ℕ → ℕ := fun k => ⌊Y ^ (uk k)⌋₊
  have hKreal : (K : ℝ) = 24 * (M : ℝ) := by dsimp [K]; push_cast; ring
  have hK_eq : (K : ℝ) * h = 8 / 27 := by
    rw [hKreal]
    calc (24 * (M : ℝ)) * h = 24 * ((M : ℝ) * h) := by ring
      _ = 24 * (1 / 81) := by rw [hMh]
      _ = 8 / 27 := by norm_num
  have hX0 : X 0 = ⌊Y ^ (11 / 27 : ℝ)⌋₊ := by
    dsimp [X]
    congr 1
    norm_num
  have hXM : X M = ⌊Y ^ (34 / 81 : ℝ)⌋₊ := by
    dsimp [X]
    have h1 : (M : ℝ) * h = 1 / 81 := hMh
    have hexp : 11 / 27 + (M : ℝ) * h = 34 / 81 := by rw [h1]; norm_num
    rw [hexp]
  have hUK : U K = ⌊Y ^ (41 / 81 : ℝ)⌋₊ := by
    dsimp [U]
    have hexp : uk K = 41 / 81 := by
      rw [hukdef K]
      rw [hK_eq]
      norm_num
    rw [hexp]
  have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
    intro k
    rw [hukdef k, hukdef (k + 1)]
    push_cast
    try ring
  have hmonoX : ∀ i j : ℕ, i ≤ j → j ≤ M → X i ≤ X j := by
    intro i j hij hj
    dsimp [X]
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le hY.le
    have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_right hR hhpos.le
    linarith
  have hmonoU : ∀ k l : ℕ, k ≤ l → l ≤ K → U k ≤ U l := by
    intro k l hkl hl
    dsimp [U]
    apply Nat.floor_mono
    rw [hukdef k, hukdef l]
    apply Real.rpow_le_rpow_of_exponent_le hY.le
    have hR : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    have hm := mul_le_mul_of_nonneg_right hR hhpos.le
    linarith
  have hY2a : Y ^ (34 / 81 : ℝ) ≤ 2 * Y := by
    have h1 : Y ^ (34 / 81 : ℝ) ≤ Y ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hY2b : Y ^ (41 / 81 : ℝ) ≤ 2 * Y := by
    have h1 : Y ^ (41 / 81 : ℝ) ≤ Y ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hPsub : Finset.Ioc (X 0) (X M) ⊆ Finset.range (⌊2 * Y⌋₊ + 1) := by
    intro p hp
    obtain ⟨_, hp2⟩ := Finset.mem_Ioc.mp hp
    have hXMle : X M ≤ ⌊2 * Y⌋₊ := by
      rw [hXM]
      exact Nat.floor_mono hY2a
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hp2 hXMle))
  have hQsub : Finset.Ioc (U 0) (U K) ⊆ Finset.range (⌊2 * Y⌋₊ + 1) := by
    intro q hq
    obtain ⟨_, hq2⟩ := Finset.mem_Ioc.mp hq
    have hUKle : U K ≤ ⌊2 * Y⌋₊ := by
      rw [hUK]
      exact Nat.floor_mono hY2b
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hq2 hUKle))
  let Res : ℝ := ∑ p ∈ Finset.Ioc (X 0) (X M),
      ∑ q ∈ Finset.Ioc (U 0) (U K), H p q
  have hres_le_full : Res ≤ ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), H p q := by
    dsimp [Res]
    calc (∑ p ∈ Finset.Ioc (X 0) (X M),
          ∑ q ∈ Finset.Ioc (U 0) (U K), H p q)
        ≤ ∑ p ∈ Finset.Ioc (X 0) (X M),
            ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), H p q := by
          apply Finset.sum_le_sum
          intro p hp
          exact Finset.sum_le_sum_of_subset_of_nonneg hQsub
            (fun q _ _ => hH_nonneg p q)
      _ ≤ ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1),
            ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), H p q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
          intro p _ _
          exact Finset.sum_nonneg fun q _ => hH_nonneg p q
  have hres_p : Res = ∑ i ∈ Finset.range M, ∑ p ∈ Finset.Ioc (X i) (X (i + 1)), ∑ q ∈ Finset.Ioc (U 0) (U K), H p q := by
    dsimp [Res]
    exact sum_Ioc_partition_q7w3z (fun p => ∑ q ∈ Finset.Ioc (U 0) (U K), H p q)
      X M hmonoX
  have hres_cells : Res = ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range K, ∑ p ∈ Finset.Ioc (X i) (X (i + 1)), ∑ q ∈ Finset.Ioc (U k) (U (k + 1)), H p q := by
    rw [hres_p]
    apply Finset.sum_congr rfl
    intro i hi
    calc (∑ p ∈ Finset.Ioc (X i) (X (i + 1)),
          ∑ q ∈ Finset.Ioc (U 0) (U K), H p q)
        = ∑ p ∈ Finset.Ioc (X i) (X (i + 1)),
            ∑ k ∈ Finset.range K,
              ∑ q ∈ Finset.Ioc (U k) (U (k + 1)), H p q := by
          apply Finset.sum_congr rfl
          intro p hp
          exact sum_Ioc_partition_q7w3z (fun q => H p q) U K hmonoU
      _ = ∑ k ∈ Finset.range K,
            ∑ p ∈ Finset.Ioc (X i) (X (i + 1)),
              ∑ q ∈ Finset.Ioc (U k) (U (k + 1)), H p q := Finset.sum_comm
  have hcell_eq : ∀ i ∈ Finset.range M, ∀ k ∈ Finset.range K, (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) → (∑ p ∈ Finset.Ioc (X i) (X (i + 1)), ∑ q ∈ Finset.Ioc (U k) (U (k + 1)), H p q) = ∑ p ∈ (Finset.Ioc (X i) (X (i + 1))).filter Nat.Prime, ∑ q ∈ (Finset.Ioc (U k) (U (k + 1))).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) := by
    intro i hi k hk hadm
    have hti0 : 11 / 27 ≤ 11 / 27 + (i : ℝ) * h := by
      have h1 : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    have hti1 : (11 / 27 + (i : ℝ) * h) + h ≤ 34 / 81 := by
      have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
        mul_le_mul_of_nonneg_right hile hhpos.le
      rw [hMh] at hmul
      have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
      linarith
    have huk0 : 17 / 81 ≤ uk k := by
      rw [hukdef k]
      have h1 : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    have huaub : uk (k + 1) = uk k + h := huk_succ k
    have hadm2 : uk (k + 1) < 25 / 72 - ((11 / 27 + (i : ℝ) * h) + h) / 4 := by
      have hEq : 11 / 27 + ((i : ℝ) + 1) * h = (11 / 27 + (i : ℝ) * h) + h := by ring
      rw [hEq] at hadm
      exact hadm.2
    have hce := cell_sum_eq_q7w3z (Y := Y) (h := h) (ti := 11 / 27 + (i : ℝ) * h)
      (ua := uk k) (ub := uk (k + 1)) hY hhpos hti0 hti1 huk0 hadm.1 hadm2 huaub
    have hXsucc : X (i + 1) = ⌊Y ^ ((11 / 27 + (i : ℝ) * h) + h)⌋₊ := by
      dsimp [X]
      congr 1
      push_cast
      try ring
    have hXeq : X i = ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊ := rfl
    have hUeq : U k = ⌊Y ^ (uk k)⌋₊ := rfl
    have hUsucc : U (k + 1) = ⌊Y ^ (uk (k + 1))⌋₊ := rfl
    rw [hXeq, hXsucc, hUeq, hUsucc]
    have hce' := hce
    -- replace R/H with the explicit if
    simpa [H, R] using hce
  have hcells_le : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then ∑ p ∈ (Finset.Ioc ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊ ⌊Y ^ (11 / 27 + ((i : ℝ) + 1) * h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ (uk k)⌋₊ ⌊Y ^ (uk (k + 1))⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) else 0) ≤ Res := by
    rw [hres_cells]
    dsimp [K]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro k hk
    by_cases hadm : (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧
        uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4)
    · rw [if_pos hadm]
      have hkK : k ∈ Finset.range K := by simpa [K] using hk
      have hceq := hcell_eq i hi k hkK hadm
      simpa [X, U, Nat.cast_add, Nat.cast_one] using le_of_eq hceq.symm
    · rw [if_neg hadm]
      exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
        hH_nonneg p q))
  simpa [H, R] using le_trans hcells_le hres_le_full
private lemma adm_cell_lower_q7w3z {Y h ti uk ηp ηr X : ℝ} (hY : 1 < Y) (hh : 0 < h) (hti0 : 11 / 27 ≤ ti) (hti1 : ti + h ≤ 34 / 81) (huk0 : 17 / 81 ≤ uk) (hadm1 : 17 / 12 - 23 / 8 * ti ≤ uk) (hadm2 : uk + h < 25 / 72 - (ti + h) / 4) (hηp0 : 0 < ηp) (hηp1 : ηp < 1) (hηr0 : 0 < ηr) (hηr1 : ηr < 1 / 2) (hηrs : ηr ≤ h / 4) (hpdiv : ∀ x : ℝ, X ≤ x → (1 - ηp) * (x / Real.log x) ≤ ((Nat.primeCounting ⌊2 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ)) (hXle : X ≤ Y ^ (217 / 648 : ℝ)) (hrec : ∀ a b : ℝ, 1 / 10 ≤ a → a ≤ b → b ≤ 1 → Real.log (b / a) - ηr ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) : (1 - ηp) * (Y / Real.log Y) * (1 / (1 - ti - uk)) * ((Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr)) ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ uk⌋₊ ⌊Y ^ (uk + h)⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have htipos : 0 < ti := by linarith
  have hukpos : 0 < uk := by linarith
  have hti_le : ti ≤ 34 / 81 := by linarith [hti1, hh]
  have hti1_ge : 11 / 27 ≤ ti + h := by linarith [hti0, hh]
  have hUle : 25 / 72 - (ti + h) / 4 ≤ 53 / 216 := by linarith
  have huk1_lt : uk + h < 53 / 216 := lt_of_lt_of_le hadm2 hUle
  have huk_lt : uk < 53 / 216 := by linarith [huk1_lt, hh]
  have hden_pos : 0 < 1 - ti - uk := by linarith [hti_le, huk_lt]
  have huk1_le1 : uk + h ≤ 1 := by linarith [huk1_lt]
  have hti1_le1 : ti + h ≤ 1 := by linarith [hti1]
  have hlogt_ge_h : h ≤ Real.log ((ti + h) / ti) := by
    have hineq := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (ti + h) / ti by positivity)
    have heq : 1 - ((ti + h) / ti)⁻¹ = h / (ti + h) := by
      field_simp [htipos.ne', (show ti + h ≠ 0 by linarith)]
      try ring
    rw [heq] at hineq
    have hge : h ≤ h / (ti + h) := by
      rw [le_div_iff₀ (show 0 < ti + h by linarith)]
      nlinarith [hh, hti1_le1]
    linarith [hineq, hge]
  have hlogu_ge_h : h ≤ Real.log ((uk + h) / uk) := by
    have hineq := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (uk + h) / uk by positivity)
    have heq : 1 - ((uk + h) / uk)⁻¹ = h / (uk + h) := by
      field_simp [hukpos.ne', (show uk + h ≠ 0 by linarith)]
      try ring
    rw [heq] at hineq
    have hge : h ≤ h / (uk + h) := by
      rw [le_div_iff₀ (show 0 < uk + h by linarith)]
      nlinarith [hh, huk1_le1]
    linarith [hineq, hge]
  have hlogt_nn : 0 ≤ Real.log ((ti + h) / ti) - ηr := by linarith [hlogt_ge_h, hηrs, hh]
  have hlogu_nn : 0 ≤ Real.log ((uk + h) / uk) - ηr := by linarith [hlogu_ge_h, hηrs, hh]
  let P : Finset ℕ := (Finset.Ioc ⌊Y ^ ti⌋₊ ⌊Y ^ (ti + h)⌋₊).filter Nat.Prime
  let Q : Finset ℕ := (Finset.Ioc ⌊Y ^ uk⌋₊ ⌊Y ^ (uk + h)⌋₊).filter Nat.Prime
  have hrecP : Real.log ((ti + h) / ti) - ηr ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    have h := hrec ti (ti + h) (by linarith) (by linarith [hh]) (by linarith [hti1_le1])
    simpa [P] using h
  have hrecQ : Real.log ((uk + h) / uk) - ηr ≤ ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
    have h := hrec uk (uk + h) (by linarith) (by linarith [hh]) (by linarith [huk1_le1])
    simpa [Q] using h
  have hsumP_nn : 0 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    positivity
  have hsumQ_nn : 0 ≤ ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
    apply Finset.sum_nonneg
    intro q hq
    positivity
  have hprod_lower : (Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr) ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) :=
    mul_le_mul hrecP hrecQ hlogu_nn hsumP_nn
  let F : ℝ := (1 - ηp) * (Y / Real.log Y) * (1 / (1 - ti - uk))
  have hF_nn : 0 ≤ F := by
    dsimp [F]
    have h1 : 0 ≤ 1 - ηp := by linarith [hηp1]
    have h2 : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le (Real.log_pos hY).le
    have h3 : 0 ≤ 1 / (1 - ti - uk) := one_div_nonneg.mpr hden_pos.le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hpoint : ∀ p ∈ P, ∀ q ∈ Q, F * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) ≤ (roughCount Y (p * q) q : ℝ) := by
    intro p hp q hq
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqI, hqP⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hqI
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hreg := cell_prime_region_q7w3z (Y := Y) (h := h) (ti := ti) (uk := uk)
      hY hh hti0 hti1 huk0 hadm1 hadm2 hpP hqP (by exact ⟨hp1, hp2⟩)
      (by exact ⟨hq1, hq2⟩)
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hreg
    have hgeo := region47_geometry_consequences_q7w3z hY hp0 hq0 hr1 hr2 hr3 hr4
    obtain ⟨_, _, _, hq_lt_p, _, hpq2_le, _, _, hq53⟩ := hgeo
    have hqp : q ≤ p := by exact_mod_cast (le_of_lt hq_lt_p)
    have hrc := roughCount_prime_lower_q7w3z Y p q hpP hqP hqp hpq2_le
    have hpq_lt : (p : ℝ) * (q : ℝ) < Y ^ (431 / 648 : ℝ) := by
      have h1 : (p : ℝ) * (q : ℝ) ≤ Y ^ (34 / 81 : ℝ) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hr2 hq0.le
      have h2 : Y ^ (34 / 81 : ℝ) * (q : ℝ) < Y ^ (34 / 81 : ℝ) * Y ^ (53 / 216 : ℝ) :=
        mul_lt_mul_of_pos_left hq53 (Real.rpow_pos_of_pos hYpos _)
      have h3 : Y ^ (34 / 81 : ℝ) * Y ^ (53 / 216 : ℝ) = Y ^ (431 / 648 : ℝ) := by
        rw [← Real.rpow_add hYpos]
        congr 1
        norm_num
      linarith
    have hx_gt : Y ^ (217 / 648 : ℝ) < Y / ((p : ℝ) * (q : ℝ)) := by
      have hpqpos : 0 < (p : ℝ) * (q : ℝ) := mul_pos hp0 hq0
      have hlt : Y ^ (431 / 648 : ℝ) < Y := by
        have h := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num : (431 / 648 : ℝ) < 1)
        rwa [Real.rpow_one] at h
      have hinv : 1 / Y ^ (431 / 648 : ℝ) < 1 / ((p : ℝ) * (q : ℝ)) :=
        one_div_lt_one_div_of_lt hpqpos hpq_lt
      have hm := mul_lt_mul_of_pos_left hinv hYpos
      have heq1 : Y * (1 / Y ^ (431 / 648 : ℝ)) = Y ^ (217 / 648 : ℝ) := by
        calc Y * (1 / Y ^ (431 / 648 : ℝ)) = Y / Y ^ (431 / 648 : ℝ) := by rw [mul_one_div]
          _ = Y ^ (1 : ℝ) / Y ^ (431 / 648 : ℝ) := by simp only [Real.rpow_one]
          _ = Y ^ ((1 : ℝ) - 431 / 648) := (Real.rpow_sub hYpos (1 : ℝ) (431 / 648)).symm
          _ = Y ^ (217 / 648 : ℝ) := by congr 1; norm_num
      have heq2 : Y * (1 / ((p : ℝ) * (q : ℝ))) = Y / ((p : ℝ) * (q : ℝ)) := by
        rw [mul_one_div]
      rwa [heq1, heq2] at hm
    have hxX : X ≤ Y / ((p : ℝ) * (q : ℝ)) := le_trans hXle hx_gt.le
    have hpd := hpdiv (Y / ((p : ℝ) * (q : ℝ))) hxX
    have hxgt1 : 1 < Y / ((p : ℝ) * (q : ℝ)) := by
      have h1 : (1 : ℝ) < Y ^ (217 / 648 : ℝ) := Real.one_lt_rpow hY (by norm_num)
      linarith
    have hpgt : Y ^ ti < (p : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hYpos.le ti)).mp hp1
    have hqgt : Y ^ uk < (q : ℝ) :=
      (Nat.floor_lt (Real.rpow_nonneg hYpos.le uk)).mp hq1
    have hxd := x_div_log_x_lower_q7w3z (Y := Y) (L0 := Real.log Y)
      (ti := ti) (uk := uk) (p := (p : ℝ)) (q := (q : ℝ)) rfl hY hp0 hq0
      hpgt hqgt hden_pos hxgt1
    have h1m : 0 ≤ 1 - ηp := by linarith [hηp1]
    have hmul := mul_le_mul_of_nonneg_left hxd h1m
    have hchain : (1 - ηp) * (Y / Real.log Y * (1 / ((p : ℝ) * (q : ℝ) * (1 - ti - uk)))) ≤ (roughCount Y (p * q) q : ℝ) := by
      refine le_trans hmul ?_
      exact le_trans hpd hrc
    have heq : F * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) = (1 - ηp) * (Y / Real.log Y * (1 / ((p : ℝ) * (q : ℝ) * (1 - ti - uk)))) := by
      dsimp [F]
      field_simp [hp0.ne', hq0.ne', hden_pos.ne', (Real.log_pos hY).ne']
      try ring
    rw [heq]
    exact hchain
  have hsum_point := Finset.sum_le_sum (s := P) (fun p hp =>
    Finset.sum_le_sum (s := Q) (fun q hq => hpoint p hp q hq))
  have hfac2 : (∑ p ∈ P, ∑ q ∈ Q, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    rw [Finset.sum_mul_sum]
  have hfac : (∑ p ∈ P, ∑ q ∈ Q, F * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) = F * ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) := by
    rw [← hfac2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    try ring
  have hstep_sum : F * ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) ≤ ∑ p ∈ P, ∑ q ∈ Q, (roughCount Y (p * q) q : ℝ) := by
    rw [← hfac]
    exact hsum_point
  have hFprod : F * ((Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr)) ≤ F * ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hprod_lower hF_nn
  have htarget_eq : F * ((Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr)) = (1 - ηp) * (Y / Real.log Y) * (1 / (1 - ti - uk)) * ((Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr)) := by
    dsimp [F]
    try ring
  rw [← htarget_eq]
  exact le_trans hFprod hstep_sum
private lemma grid_term_shift_le_q7w3z {ti uk h ηr : ℝ} (hh0 : 0 < h) (hti0 : 11 / 27 ≤ ti) (hti1 : ti + h ≤ 34 / 81) (huk0 : 17 / 81 ≤ uk) (hadm2 : uk + h < 25 / 72 - (ti + h) / 4) (hηr0 : 0 < ηr) (hηrs : ηr ≤ h / 4) : Real.log ((ti + h) / ti) * Real.log ((uk + h) / uk) / (1 - ti - uk) - (Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr) / (1 - ti - uk) ≤ 24 * ηr * h := by
  have htipos : 0 < ti := by linarith
  have hukpos : 0 < uk := by linarith
  have hti_le : ti ≤ 34 / 81 := by linarith [hti1, hh0]
  have hti1_ge : 11 / 27 ≤ ti + h := by linarith [hti0, hh0]
  have hUle : 25 / 72 - (ti + h) / 4 ≤ 53 / 216 := by linarith
  have huk1_lt : uk + h < 53 / 216 := lt_of_lt_of_le hadm2 hUle
  have huk_lt : uk < 53 / 216 := by linarith [huk1_lt, hh0]
  have hv_ge : (217 / 648 : ℝ) ≤ 1 - ti - uk := by linarith [hti_le, huk_lt]
  have hvpos : 0 < 1 - ti - uk := by linarith
  have hlogt_le : Real.log ((ti + h) / ti) ≤ 3 * h := by
    have hineq := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (ti + h) / ti by positivity)
    have heq : (ti + h) / ti - 1 = h / ti := by
      field_simp [htipos.ne']
      try ring
    rw [heq] at hineq
    have hle : h / ti ≤ 3 * h := by
      rw [div_le_iff₀ htipos]
      nlinarith [hh0, hti0]
    linarith [hineq, hle]
  have hlogu_le : Real.log ((uk + h) / uk) ≤ 5 * h := by
    have hineq := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (uk + h) / uk by positivity)
    have heq : (uk + h) / uk - 1 = h / uk := by
      field_simp [hukpos.ne']
      try ring
    rw [heq] at hineq
    have hle : h / uk ≤ 5 * h := by
      rw [div_le_iff₀ hukpos]
      nlinarith [hh0, huk0]
    linarith [hineq, hle]
  have hterm_eq : Real.log ((ti + h) / ti) * Real.log ((uk + h) / uk) / (1 - ti - uk) - (Real.log ((ti + h) / ti) - ηr) * (Real.log ((uk + h) / uk) - ηr) / (1 - ti - uk) = (ηr * (Real.log ((ti + h) / ti) + Real.log ((uk + h) / uk)) - ηr ^ 2) / (1 - ti - uk) := by
    field_simp [hvpos.ne']
    try ring
  rw [hterm_eq]
  have hnum : ηr * (Real.log ((ti + h) / ti) + Real.log ((uk + h) / uk)) - ηr ^ 2 ≤ ηr * (8 * h) := by
    have h1 : ηr * Real.log ((ti + h) / ti) ≤ ηr * (3 * h) := mul_le_mul_of_nonneg_left hlogt_le hηr0.le
    have h2 : ηr * Real.log ((uk + h) / uk) ≤ ηr * (5 * h) := mul_le_mul_of_nonneg_left hlogu_le hηr0.le
    have h3 : 0 ≤ ηr ^ 2 := sq_nonneg _
    nlinarith [h1, h2, h3]
  have hdiv_le := div_le_div_of_nonneg_right hnum hvpos.le
  have hv_inv_le : 1 / (1 - ti - uk) ≤ 3 := by
    rw [div_le_iff₀ hvpos]
    linarith
  have hstep2 : ηr * (8 * h) / (1 - ti - uk) ≤ 24 * ηr * h := by
    rw [div_eq_mul_one_div]
    have hpos8 : 0 ≤ ηr * (8 * h) := by positivity
    calc (ηr * (8 * h)) * (1 / (1 - ti - uk))
        ≤ (ηr * (8 * h)) * 3 := mul_le_mul_of_nonneg_left hv_inv_le hpos8
      _ = 24 * ηr * h := by ring
  linarith [hdiv_le, hstep2]
private lemma adm_grid_shift_bound_q7w3z (M : ℕ) (hM : 0 < M) (h : ℝ) (hhdef : h = 1 / (81 * (M : ℝ))) (uk : ℕ → ℝ) (hukdef : ∀ k, uk k = 17 / 81 + (k : ℝ) * h) (ηr : ℝ) (hηr0 : 0 < ηr) (hηrs : ηr ≤ h / 4) : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (uk (k + 1) / uk k) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) - (Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (uk (k + 1) / uk k) - ηr) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) else 0) ≤ 576 * (M : ℝ) ^ 2 * ηr * h := by
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hMh : (M : ℝ) * h = 1 / 81 := by
    rw [hhdef]
    field_simp [hMne]
    try ring
  have huk_succ : ∀ k : ℕ, uk (k + 1) = uk k + h := by
    intro k
    rw [hukdef k, hukdef (k + 1)]
    push_cast
    try ring
  have hcell_bound : ∀ i ∈ Finset.range M, ∀ k ∈ Finset.range (24 * M), (if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (uk (k + 1) / uk k) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) - (Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (uk (k + 1) / uk k) - ηr) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) else 0) ≤ 24 * ηr * h := by
    intro i hi k hk
    by_cases hAdm : (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧
        uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4)
    · rw [if_pos hAdm]
      have hti0 : 11 / 27 ≤ 11 / 27 + (i : ℝ) * h := by
        have h1 : 0 ≤ (i : ℝ) * h := by positivity
        linarith
      have hti1 : (11 / 27 + (i : ℝ) * h) + h ≤ 34 / 81 := by
        have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
          mul_le_mul_of_nonneg_right hile hhpos.le
        rw [hMh] at hmul
        have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
        linarith
      have huk0 : 17 / 81 ≤ uk k := by
        rw [hukdef k]
        have h1 : 0 ≤ (k : ℝ) * h := by positivity
        linarith
      have hti1_eq : 11 / 27 + ((i : ℝ) + 1) * h = (11 / 27 + (i : ℝ) * h) + h := by ring
      have hadm2 : uk k + h < 25 / 72 - ((11 / 27 + (i : ℝ) * h) + h) / 4 := by
        have h1 := hAdm.2
        rw [hti1_eq, huk_succ k] at h1
        exact h1
      have hcell := grid_term_shift_le_q7w3z (ti := 11 / 27 + (i : ℝ) * h)
        (uk := uk k) (h := h) (ηr := ηr) hhpos hti0 hti1 huk0 hadm2 hηr0 hηrs
      have hlogeq : (11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h) = ((11 / 27 + (i : ℝ) * h) + h) / (11 / 27 + (i : ℝ) * h) := by
        rw [hti1_eq]
      rw [hlogeq, huk_succ k]
      exact hcell
    · rw [if_neg hAdm]
      positivity
  have hsum_eq : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), (if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ uk k ∧ uk (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4) then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (uk (k + 1) / uk k) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) - (Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (uk (k + 1) / uk k) - ηr) / (1 - (11 / 27 + (i : ℝ) * h) - uk k) else 0)) ≤ ∑ i ∈ Finset.range M, ∑ _k ∈ Finset.range (24 * M), (24 * ηr * h) :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun k hk => hcell_bound i hi k hk))
  have hconst : (∑ i ∈ Finset.range M, ∑ _k ∈ Finset.range (24 * M), (24 * ηr * h)) = 576 * (M : ℝ) ^ 2 * ηr * h := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    try ring
  rw [← hconst]
  exact hsum_eq
private lemma rough47_model_lower_Y_q7w3z (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → (integral47 - δ) * Y / Real.log Y ≤ ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0 := by
  let Cgrid : ℝ := 1000 + 35 * (41 / 8) / 81 + 1
  have hCgridpos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  let M : ℕ := max 1 (Nat.ceil (6 * Cgrid / (81 * δ)))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h : ℝ := 1 / (81 * (M : ℝ))
  have hhdef : h = 1 / (81 * (M : ℝ)) := rfl
  let ukf : ℕ → ℝ := fun k => 17 / 81 + (k : ℝ) * h
  have hukdef : ∀ k, ukf k = 17 / 81 + (k : ℝ) * h := fun k => rfl
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hhle : h ≤ 1 / 81 := by
    rw [hhdef, div_le_iff₀ (by positivity : (0 : ℝ) < 81 * (M : ℝ))]
    norm_num
    nlinarith [hMge1]
  have hMh : (M : ℝ) * h = 1 / 81 := by
    rw [hhdef]
    field_simp [hMne]
    try ring
  have hMgeceil : 6 * Cgrid / (81 * δ) ≤ (M : ℝ) := by
    have hnat : Nat.ceil (6 * Cgrid / (81 * δ)) ≤ M := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
  have hhCgrid : h * Cgrid ≤ δ / 6 := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 81 * δ)).mp hMgeceil
    dsimp [h]
    rw [one_div, inv_mul_eq_div]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 81 * (M : ℝ))]
    have hmul2 : 6 * Cgrid ≤ 81 * δ * (M : ℝ) := by linarith [hmul]
    have heq : δ / 6 * (81 * (M : ℝ)) = (81 * δ * (M : ℝ)) / 6 := by ring
    rw [heq, le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    simpa [mul_comm] using hmul2
  let G : ℝ := ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M),
    if (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ ukf k ∧
        ukf (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4)
    then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) /
          (11 / 27 + (i : ℝ) * h)) *
        Real.log (ukf (k + 1) / ukf k) /
        (1 - (11 / 27 + (i : ℝ) * h) - ukf k)
    else 0
  have hgrid_up := grid_riemann_upper_q7w3z M hM h hhdef ukf hukdef
  have hgrid_up' : integral47 ≤ (1 + 1000 * h) * G + 35 * (41 / 8) * (h / 81) := by
    simpa [G] using hgrid_up
  let Bgrid : ℝ := 35 * (41 / 8) * (h / 81)
  have hBgrid_h : Bgrid + 1000 * h ≤ δ / 6 := by
    have h1 : Bgrid + 1000 * h ≤ h * Cgrid := by
      dsimp [Bgrid, Cgrid]
      nlinarith [hhpos]
    exact le_trans h1 hhCgrid
  have hI_le1 := integral47_le_one_q7w3z
  have hG_lower : integral47 - δ / 6 ≤ G := by
    by_contra hnot
    have hGlt : G < integral47 - δ / 6 := lt_of_not_ge hnot
    have hfacpos : 0 < 1 + 1000 * h := by positivity
    have hmulG : (1 + 1000 * h) * G < (1 + 1000 * h) * (integral47 - δ / 6) :=
      mul_lt_mul_of_pos_left hGlt hfacpos
    have h1 : integral47 - Bgrid ≤ (1 + 1000 * h) * G := by dsimp [Bgrid]; linarith [hgrid_up']
    have hmul_hI := mul_le_mul_of_nonneg_left hI_le1 hhpos.le
    have hcontr : (1 + 1000 * h) * (integral47 - δ / 6) ≤ integral47 - Bgrid := by
      nlinarith [hBgrid_h, hδ0, hhpos, hmul_hI]
    linarith
  let ηp : ℝ := δ / 1000
  have hηp0 : 0 < ηp := by dsimp [ηp]; linarith
  have hηp1 : ηp < 1 := by dsimp [ηp]; linarith
  have hηphalf : ηp < 1 / 2 := by dsimp [ηp]; linarith
  obtain ⟨Xp, hXpge, hpdiv⟩ := primeCounting_diff_lower_x_q7w3z ηp hηp0 hηphalf
  let ηr : ℝ := min (h / 4) (δ / (100000 * ((M : ℝ) + 1)))
  have hηr0 : 0 < ηr := by
    apply lt_min
    · exact div_pos hhpos (by norm_num)
    · exact div_pos hδ0 (by positivity)
  have hηrs : ηr ≤ h / 4 := min_le_left _ _
  have hηr_small : ηr ≤ δ / (100000 * ((M : ℝ) + 1)) := min_le_right _ _
  have hηr1 : ηr < 1 / 2 := by
    have hh4 : h / 4 ≤ 1 / 324 := by linarith [hhle]
    linarith [hηrs]
  obtain ⟨Yrec, hYrec1, hrec⟩ := prime_recip_power_lower_q7w3z ηr hηr0 hηr1
  let Y0 : ℝ := max (max Yrec (Xp ^ (648 / 217 : ℝ))) 2
  refine ⟨Y0, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro Y hYge
  have hYge2 : 2 ≤ Y := (le_max_right _ _).trans hYge
  have hY1 : 1 < Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hYrec_le : Yrec ≤ Y :=
    (le_trans (le_max_left Yrec _) (le_max_left _ _)).trans hYge
  have hXp_le_Y : Xp ^ (648 / 217 : ℝ) ≤ Y :=
    (le_trans (le_max_right Yrec _) (le_max_left _ _)).trans hYge
  have hXle : Xp ≤ Y ^ (217 / 648 : ℝ) := by
    have hbase : 0 ≤ Xp := by linarith [hXpge]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hXpge]) _)
      hXp_le_Y (by norm_num : (0 : ℝ) ≤ 217 / 648)
    have heq : (Xp ^ (648 / 217 : ℝ)) ^ (217 / 648 : ℝ) = Xp := by
      rw [← Real.rpow_mul hbase, show (648 / 217 : ℝ) * (217 / 648) = 1 by norm_num, Real.rpow_one]
    rwa [heq] at h
  have hrecY : ∀ a b : ℝ, 1 / 10 ≤ a → a ≤ b → b ≤ 1 → Real.log (b / a) - ηr ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := fun a b ha hb hc => hrec Y a b hYrec_le hY1 ha hb hc
  have hfull_pre := rough47_full_ge_adm_cells_q7w3z M hM h hhdef Y hY1 ukf hukdef
  let Adm : ℕ → ℕ → Prop := fun i k =>
    (17 / 12 - 23 / 8 * (11 / 27 + (i : ℝ) * h) ≤ ukf k ∧
      ukf (k + 1) < 25 / 72 - (11 / 27 + ((i : ℝ) + 1) * h) / 4)
  let CellSum : ℝ := ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M),
    if Adm i k then
      ∑ p ∈ (Finset.Ioc ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊
            ⌊Y ^ (11 / 27 + ((i : ℝ) + 1) * h)⌋₊).filter Nat.Prime,
        ∑ q ∈ (Finset.Ioc ⌊Y ^ (ukf k)⌋₊ ⌊Y ^ (ukf (k + 1))⌋₊).filter Nat.Prime,
          (roughCount Y (p * q) q : ℝ)
    else 0
  have hfull : CellSum ≤ ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0 := by
    simpa [CellSum, Adm] using hfull_pre
  let Hsh : ℝ := ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M),
    if Adm i k then
      (1 / (1 - (11 / 27 + (i : ℝ) * h) - ukf k)) *
        ((Real.log ((11 / 27 + ((i : ℝ) + 1) * h) /
            (11 / 27 + (i : ℝ) * h)) - ηr) *
          (Real.log (ukf (k + 1) / ukf k) - ηr))
    else 0
  let F : ℝ := (1 - ηp) * (Y / Real.log Y)
  have hF_nn : 0 ≤ F := by
    dsimp [F]
    have h1 : 0 ≤ 1 - ηp := by linarith [hηp1]
    have h2 : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le (Real.log_pos hY1).le
    exact mul_nonneg h1 h2
  have huk_succ : ∀ k : ℕ, ukf (k + 1) = ukf k + h := by
    intro k
    rw [hukdef k, hukdef (k + 1)]
    push_cast
    try ring
  have hti_succ : ∀ i : ℕ, 11 / 27 + ((i : ℝ) + 1) * h = (11 / 27 + (i : ℝ) * h) + h := by
    intro i
    try ring
  have hcells_lower_sum : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if Adm i k then (1 - ηp) * (Y / Real.log Y) * (1 / (1 - (11 / 27 + (i : ℝ) * h) - ukf k)) * ((Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (ukf (k + 1) / ukf k) - ηr)) else 0) ≤ CellSum := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < 24 * M := Finset.mem_range.mp hk
    by_cases hAdm : Adm i k
    · rw [if_pos hAdm, if_pos hAdm]
      dsimp [Adm] at hAdm
      have hti0 : 11 / 27 ≤ 11 / 27 + (i : ℝ) * h := by
        have h1 : 0 ≤ (i : ℝ) * h := by positivity
        linarith
      have hti1 : (11 / 27 + (i : ℝ) * h) + h ≤ 34 / 81 := by
        have hile : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        have hmul : ((i : ℝ) + 1) * h ≤ (M : ℝ) * h :=
          mul_le_mul_of_nonneg_right hile hhpos.le
        rw [hMh] at hmul
        have hre : 11 / 27 + (i : ℝ) * h + h = 11 / 27 + ((i : ℝ) + 1) * h := by ring
        linarith
      have huk0 : 17 / 81 ≤ ukf k := by
        rw [hukdef k]
        have h1 : 0 ≤ (k : ℝ) * h := by positivity
        linarith
      have hadm2 : ukf k + h < 25 / 72 - ((11 / 27 + (i : ℝ) * h) + h) / 4 := by
        have h := hAdm.2
        rw [hti_succ i, huk_succ k] at h
        exact h
      have hcell := adm_cell_lower_q7w3z (Y := Y) (h := h)
        (ti := 11 / 27 + (i : ℝ) * h) (uk := ukf k)
        (ηp := ηp) (ηr := ηr) (X := Xp)
        hY1 hhpos hti0 hti1 huk0 hAdm.1 hadm2
        hηp0 hηp1 hηr0 hηr1 hηrs hpdiv hXle hrecY
      have hcell' : (1 - ηp) * (Y / Real.log Y) * (1 / (1 - (11 / 27 + (i : ℝ) * h) - ukf k)) * ((Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (ukf (k + 1) / ukf k) - ηr)) ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ (11 / 27 + (i : ℝ) * h)⌋₊ ⌊Y ^ (11 / 27 + ((i : ℝ) + 1) * h)⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ (ukf k)⌋₊ ⌊Y ^ (ukf (k + 1))⌋₊).filter Nat.Prime, (roughCount Y (p * q) q : ℝ) := by
        simpa [hti_succ i, huk_succ k] using hcell
      exact hcell'
    · rw [if_neg hAdm, if_neg hAdm]
  have hfactor_sum : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if Adm i k then (1 - ηp) * (Y / Real.log Y) * (1 / (1 - (11 / 27 + (i : ℝ) * h) - ukf k)) * ((Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (ukf (k + 1) / ukf k) - ηr)) else 0) = F * Hsh := by
    dsimp [F, Hsh]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hAdm : Adm i k
    · rw [if_pos hAdm, if_pos hAdm]
      try ring
    · rw [if_neg hAdm, if_neg hAdm]
      try ring
  have hFH_le_cell : F * Hsh ≤ CellSum := by
    rw [← hfactor_sum]
    exact hcells_lower_sum
  have hsh_bound := adm_grid_shift_bound_q7w3z M hM h hhdef ukf hukdef ηr hηr0 hηrs
  have hsh_bound' : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if Adm i k then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (ukf (k + 1) / ukf k) / (1 - (11 / 27 + (i : ℝ) * h) - ukf k) - (Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (ukf (k + 1) / ukf k) - ηr) / (1 - (11 / 27 + (i : ℝ) * h) - ukf k) else 0) ≤ 576 * (M : ℝ) ^ 2 * ηr * h := by
    simpa [Adm] using hsh_bound
  have hG_minus_H : G - Hsh = (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (24 * M), if Adm i k then Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) * Real.log (ukf (k + 1) / ukf k) / (1 - (11 / 27 + (i : ℝ) * h) - ukf k) - (Real.log ((11 / 27 + ((i : ℝ) + 1) * h) / (11 / 27 + (i : ℝ) * h)) - ηr) * (Real.log (ukf (k + 1) / ukf k) - ηr) / (1 - (11 / 27 + (i : ℝ) * h) - ukf k) else 0) := by
    dsimp [G, Hsh]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hAdm : Adm i k
    · rw [if_pos hAdm, if_pos hAdm, if_pos hAdm]
      try ring
    · rw [if_neg hAdm, if_neg hAdm, if_neg hAdm]
      try ring
  have hG_minus_H_le : G - Hsh ≤ 576 * (M : ℝ) ^ 2 * ηr * h := by
    rw [hG_minus_H]
    exact hsh_bound'
  have hMb_bound : 576 * (M : ℝ) ^ 2 * ηr * h ≤ δ / 1000 := by
    have hEq2 : 576 * (M : ℝ) ^ 2 * ηr * h = (64 / 9) * ((M : ℝ) * ηr) := by
      calc 576 * (M : ℝ) ^ 2 * ηr * h = 576 * ((M : ℝ) * h) * ((M : ℝ) * ηr) := by ring
        _ = 576 * (1 / 81) * ((M : ℝ) * ηr) := by rw [hMh]
        _ = (64 / 9) * ((M : ℝ) * ηr) := by norm_num
    have hMposR : 0 < (M : ℝ) := by exact_mod_cast hM
    have hfrac : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hEq3 : (M : ℝ) * (δ / (100000 * ((M : ℝ) + 1))) = (M : ℝ) / ((M : ℝ) + 1) * (δ / 100000) := by
      field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
      try ring
    have hMηr : (M : ℝ) * ηr ≤ δ / 100000 := by
      calc (M : ℝ) * ηr ≤ (M : ℝ) * (δ / (100000 * ((M : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hηr_small hMposR.le
        _ = (M : ℝ) / ((M : ℝ) + 1) * (δ / 100000) := hEq3
        _ ≤ 1 * (δ / 100000) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = δ / 100000 := by ring
    rw [hEq2]
    nlinarith [hMηr, hδ0]
  have hH_from_G : G - δ / 1000 ≤ Hsh := by linarith
  have hH_lower : integral47 - δ / 6 - δ / 1000 ≤ Hsh := by linarith
  have hF_lower : F * (integral47 - δ / 6 - δ / 1000) ≤ F * Hsh :=
    mul_le_mul_of_nonneg_left hH_lower hF_nn
  by_cases hIgt : δ < integral47
  · let A : ℝ := integral47 - δ / 6 - δ / 1000
    have hAleI : A ≤ integral47 := by dsimp [A]; linarith [hδ0]
    have hηpA : ηp * A ≤ δ / 1000 := by
      have h1 : ηp * A ≤ ηp * integral47 := mul_le_mul_of_nonneg_left hAleI hηp0.le
      have h2 : ηp * integral47 ≤ ηp * 1 :=
        mul_le_mul_of_nonneg_left hI_le1 hηp0.le
      have h3 : ηp * 1 = δ / 1000 := by dsimp [ηp]; ring
      linarith
    have hcoef : integral47 - δ ≤ (1 - ηp) * A := by
      have h4 : (1 - ηp) * A = A - ηp * A := by ring
      dsimp [A] at *
      nlinarith [hηpA, hδ0]
    have hYlog_pos : 0 < Y / Real.log Y := div_pos hYpos (Real.log_pos hY1)
    have hstep_final : (integral47 - δ) * Y / Real.log Y ≤ F * A := by
      have hm := mul_le_mul_of_nonneg_right hcoef hYlog_pos.le
      have heq : Y / Real.log Y * ((1 - ηp) * A) = F * A := by
        dsimp [F]; ring
      have hm' : (integral47 - δ) * (Y / Real.log Y) ≤ Y / Real.log Y * ((1 - ηp) * A) := by
        -- hm has (integral47-δ)*(Y/logY) ≤ ((1-ηp)*A)*(Y/logY)
        calc (integral47 - δ) * (Y / Real.log Y)
            ≤ ((1 - ηp) * A) * (Y / Real.log Y) := hm
          _ = Y / Real.log Y * ((1 - ηp) * A) := by ring
      have htarget_eq : (integral47 - δ) * Y / Real.log Y = (integral47 - δ) * (Y / Real.log Y) := by ring
      rw [htarget_eq]
      exact hm'.trans (le_of_eq heq)
    have hA_eq : F * A = F * (integral47 - δ / 6 - δ / 1000) := by rfl
    calc (integral47 - δ) * Y / Real.log Y
        ≤ F * A := hstep_final
      _ = F * (integral47 - δ / 6 - δ / 1000) := by dsimp [A]
      _ ≤ F * Hsh := hF_lower
      _ ≤ CellSum := hFH_le_cell
      _ ≤ _ := hfull
  · have hI_le : integral47 ≤ δ := le_of_not_gt hIgt
    have hfull_nn : 0 ≤ ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0 := by
      apply Finset.sum_nonneg
      intro p hp
      apply Finset.sum_nonneg
      intro q hq
      split_ifs <;> positivity
    have hYdiv_nn : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le (Real.log_pos hY1).le
    have htarget_nonpos : (integral47 - δ) * Y / Real.log Y ≤ 0 := by
      have h1 : integral47 - δ ≤ 0 := by linarith
      have h2 : (integral47 - δ) * (Y / Real.log Y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 hYdiv_nn
      have : (integral47 - δ) * Y / Real.log Y = (integral47 - δ) * (Y / Real.log Y) := by ring
      rw [this]
      exact h2
    linarith [hfull_nn, htarget_nonpos]
private lemma regionIndex_eq_47_q7w3z (Y : ℝ) (p q : ℕ) (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q) : regionIndex Y p q = 47 ↔ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) := by
  have h := GroupSplit548.regionIndex_eq_iff ⟨46, by decide⟩ Y p q hY hp hq
  have h' : regionIndex Y p q = 46 + 1 ↔ (Y ^ ((regionData 47 0 : ℚ) : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ ((regionData 47 1 : ℚ) : ℝ) ∧ (p : ℝ) ^ ((regionData 47 2 : ℚ) : ℝ) * Y ^ ((regionData 47 3 : ℚ) : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ ((regionData 47 4 : ℚ) : ℝ) * Y ^ ((regionData 47 5 : ℚ) : ℝ)) := by
    simpa using h
  rw [h']
  norm_num [regionData]
private lemma roughModel47_eq_full_q7w3z {N Y : ℝ} {n : ℕ} (hY : 1 < Y) (h2Y : 2 * Y ≤ (n : ℝ)) : roughModel47 N Y n = singular n / Real.log N * (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0) := by
  have hYpos : 0 < Y := by linarith
  have hfloor_le_n : ⌊2 * Y⌋₊ ≤ n := by
    have h2Ynn : 0 ≤ 2 * Y := by linarith
    have h := Nat.floor_le h2Ynn
    have h' : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := le_trans h h2Y
    exact_mod_cast h'
  have hsq_le2Y : Real.sqrt (2 * Y) ≤ 2 * Y := by
    have h1 : (1 : ℝ) ≤ 2 * Y := by linarith
    rw [Real.sqrt_eq_rpow]
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h2
  let capP : ℕ → Prop := fun p : ℕ => p.Prime ∧
    Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y)
  let capQ : ℕ → ℕ → Prop := fun p q : ℕ => q.Prime ∧
    Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ)))
  let R47 : ℕ → ℕ → Prop := fun p q : ℕ => p.Prime ∧ q.Prime ∧
    (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧
      (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ))
  have hg47 : groupOf 47 = 2 := by norm_num [groupOf]
  have hcond : ∀ r : ℕ, (groupOf r = 2 ∧ r = 47) ↔ r = 47 := by
    intro r
    constructor
    · intro h; exact h.2
    · intro h; rw [h]; exact ⟨hg47, rfl⟩
  have hPset : (Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y)) = (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hpr, hpc⟩
      refine ⟨?_, hpc⟩
      have hp_le : (p : ℝ) ≤ 2 * Y := le_trans hpc.2.2 hsq_le2Y
      have hpfloor : p ≤ ⌊2 * Y⌋₊ := Nat.le_floor hp_le
      omega
    · rintro ⟨hpr, hpc⟩
      exact ⟨by omega, hpc⟩
  have hQset : ∀ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP, (Finset.range (n + 1)).filter (fun q : ℕ => q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ)))) = (Finset.range (⌊2 * Y⌋₊ + 1)).filter (capQ p) := by
    intro p hp
    have hpcap := (Finset.mem_filter.mp hp).2
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqr, hqc⟩
      refine ⟨?_, hqc⟩
      have hq_lt_p : (q : ℝ) < (p : ℝ) := lt_of_lt_of_le hqc.2.2 (min_le_left _ _)
      have hq_le : (q : ℝ) ≤ 2 * Y := le_trans hq_lt_p.le (le_trans hpcap.2.2 hsq_le2Y)
      have hqfloor : q ≤ ⌊2 * Y⌋₊ := Nat.le_floor hq_le
      omega
    · rintro ⟨hqr, hqc⟩
      exact ⟨by omega, hqc⟩
  have hLsum : (∑ p ∈ (Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (16 / 135 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Y)), ∑ q ∈ (Finset.range (n + 1)).filter (fun q : ℕ => q.Prime ∧ Y ^ (16 / 135 : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (p : ℝ) (Real.sqrt (2 * Y / (p : ℝ)))), if groupOf (regionIndex Y p q) = 2 ∧ regionIndex Y p q = 47 then (roughCount Y (p * q) q : ℝ) else 0) = ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP, ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (capQ p), if regionIndex Y p q = 47 then (roughCount Y (p * q) q : ℝ) else 0 := by
    rw [hPset]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hQset p hp]
    apply Finset.sum_congr rfl
    intro q hq
    have hiff := hcond (regionIndex Y p q)
    by_cases hr : regionIndex Y p q = 47
    · rw [if_pos (hiff.mpr hr), if_pos hr]
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr]
  have hFull1 : (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if R47 p q then (roughCount Y (p * q) q : ℝ) else 0) = ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP, ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if R47 p q then (roughCount Y (p * q) q : ℝ) else 0 := by
    have hzero : ∀ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ¬ capP p → (∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if R47 p q then (roughCount Y (p * q) q : ℝ) else 0) = 0 := by
      intro p hp hpnot
      apply Finset.sum_eq_zero
      intro q hq
      have hnotR : ¬ R47 p q := by
        intro hR
        obtain ⟨hpP, hqP, h1, h2, h3, h4⟩ := hR
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
        have hgeo := region47_geometry_consequences_q7w3z hY hp0 hq0 h1 h2 h3 h4
        exact hpnot ⟨hpP, hgeo.1, hgeo.2.1⟩
      rw [if_neg hnotR]
    calc (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1),
          ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1),
            if R47 p q then (roughCount Y (p * q) q : ℝ) else 0)
        = ∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1),
            if capP p then
              ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1),
                if R47 p q then (roughCount Y (p * q) q : ℝ) else 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          by_cases hc : capP p
          · simp [hc]
          · simp [hc, hzero p hp hc]
      _ = ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP,
            ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1),
              if R47 p q then (roughCount Y (p * q) q : ℝ) else 0 := by
          rw [Finset.sum_filter]
  have hFull2 : (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP, ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if R47 p q then (roughCount Y (p * q) q : ℝ) else 0) = ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter capP, ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (capQ p), if regionIndex Y p q = 47 then (roughCount Y (p * q) q : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpcap := (Finset.mem_filter.mp hp).2
    have hpP : p.Prime := hpcap.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hp0n : 0 < p := hpP.pos
    have hsum_filter : (∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (capQ p), if regionIndex Y p q = 47 then (roughCount Y (p * q) q : ℝ) else 0) = ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if capQ p q then (if regionIndex Y p q = 47 then (roughCount Y (p * q) q : ℝ) else 0) else 0 := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqcap : capQ p q
    · by_cases hr : regionIndex Y p q = 47
      · have hR : R47 p q := by
          have hqP : q.Prime := hqcap.1
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
          have hq0n : 0 < q := hqP.pos
          have hreg := (regionIndex_eq_47_q7w3z Y p q hY hp0n hq0n).mp hr
          exact ⟨hpP, hqP, hreg⟩
        rw [if_pos hR, if_pos hqcap, if_pos hr]
      · have hnotR : ¬ R47 p q := by
          intro hR
          obtain ⟨_, hqP, h1, h2, h3, h4⟩ := hR
          have hq0n : 0 < q := hqP.pos
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0n
          have hri := (regionIndex_eq_47_q7w3z Y p q hY hp0n hq0n).mpr
            ⟨h1, h2, h3, h4⟩
          exact hr hri
        rw [if_neg hnotR, if_pos hqcap, if_neg hr]
    · have hnotR : ¬ R47 p q := by
        intro hR
        obtain ⟨_, hqP, h1, h2, h3, h4⟩ := hR
        have hq0n : 0 < q := hqP.pos
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0n
        have hgeo := region47_geometry_consequences_q7w3z hY hp0 hq0 h1 h2 h3 h4
        obtain ⟨_, _, hq16, hqp, hqsqrt, _, _, _, _⟩ := hgeo
        exact hqcap ⟨hqP, hq16, lt_min hqp hqsqrt⟩
      rw [if_neg hnotR, if_neg hqcap]
  unfold roughModel47
  rw [hLsum]
  have hfull_eq : (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if R47 p q then (roughCount Y (p * q) q : ℝ) else 0) = (∑ p ∈ Finset.range (⌊2 * Y⌋₊ + 1), ∑ q ∈ Finset.range (⌊2 * Y⌋₊ + 1), if p.Prime ∧ q.Prime ∧ (Y ^ (11 / 27 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (34 / 81 : ℝ) ∧ (p : ℝ) ^ (-23 / 8 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-1 / 4 : ℝ) * Y ^ (25 / 72 : ℝ)) then (roughCount Y (p * q) q : ℝ) else 0) := by simp only [R47]
  rw [← hfull_eq, ← hFull2, ← hFull1]
/-- LEAF. Jia page 274, Lemma 25, using Lemma 10 and Lemma 18,
display 32 on page 253 and the first comparison on page 270.
Only the prime count to rough integer comparison is asserted.
Its exceptional set has the logarithmic saving of page 263. -/
theorem prime_to_rough47 : ∃ K ε₀ : ℝ, 0 ≤ K ∧ 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → (((window N ε).filter (fun n => pieceSum 2 47 true N (localization N ε) n < roughModel47 N (localization N ε) n - K * ε * scale N (localization N ε) n)).card : ℝ) ≤ C * windowLength N ε / Real.log N ^ B := by
  sorry
/-- LEAF. Jia page 275, first integral of Lemma 25, using Lemma 21
on page 262 and the second and third comparisons on page 270.
This deterministic step evaluates the rough model. It asserts no
exceptional prime estimate and uses no printed decimal coefficient. -/
theorem rough_to_integral47 : ∃ K ε₀ : ℝ, 0 ≤ K ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ n ∈ window N ε, (integral47 - K * ε) * scale N (localization N ε) n ≤ roughModel47 N (localization N ε) n := by
  refine ⟨1, 1 / 1000, by norm_num, by norm_num, ?_⟩
  intro ε hε0 hε1
  have hεlt1 : ε < 1 := by linarith
  obtain ⟨Y0, hY0ge1, hmodel⟩ := rough47_model_lower_Y_q7w3z ε hε0 hεlt1
  let N0 : ℝ := max (max (Y0 ^ (12 / 7 : ℝ)) 64) 2
  refine ⟨N0, ?_⟩
  intro N hN n hn
  have hN64 : 64 ≤ N :=
    (le_trans (le_max_right _ 64) (le_max_left _ _)).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1le : 1 ≤ N := by linarith
  have hN1 : 1 < N := by linarith
  have hNpos : 0 < N := by linarith
  have hNgeY0pow : Y0 ^ (12 / 7 : ℝ) ≤ N :=
    (le_trans (le_max_left _ 64) (le_max_left _ _)).trans hN
  let Y : ℝ := localization N ε
  have hY0le : Y0 ≤ Y := by
    have hbase : 0 ≤ Y0 ^ (12 / 7 : ℝ) := Real.rpow_nonneg (by linarith [hY0ge1]) _
    have h2 : (Y0 ^ (12 / 7 : ℝ)) ^ (7 / 12 : ℝ) = Y0 := by
      rw [← Real.rpow_mul (by linarith [hY0ge1] : (0 : ℝ) ≤ Y0), show (12 / 7 : ℝ) * (7 / 12) = 1 by norm_num, Real.rpow_one]
    have h3 : Y0 ≤ N ^ (7 / 12 : ℝ) := by
      have h1' := Real.rpow_le_rpow hbase hNgeY0pow
        (by norm_num : (0 : ℝ) ≤ 7 / 12)
      rwa [h2] at h1'
    have h4 : N ^ (7 / 12 : ℝ) ≤ N ^ (7 / 12 + ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1le (by linarith [hε0])
    dsimp [Y, localization]
    linarith
  have hY1 : 1 < Y := by
    dsimp [Y, localization]
    exact Real.one_lt_rpow hN1 (by linarith : (0 : ℝ) < 7 / 12 + ε)
  have hYpos : 0 < Y := by linarith
  have hNlogpos : 0 < Real.log N := Real.log_pos hN1
  have hYlogpos : 0 < Real.log Y := Real.log_pos hY1
  have hnI := Finset.mem_filter.mp hn
  have hnIoc := Finset.mem_Ioc.mp hnI.1
  have hn_gt_N : N < (n : ℝ) := by
    have hfl : (⌊N⌋₊ : ℝ) < (n : ℝ) := by exact_mod_cast hnIoc.1
    have hN_lt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    have hcast : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      have : ⌊N⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hnIoc.1
      exact_mod_cast this
    linarith
  have h2Y_le_N : 2 * Y ≤ N := by
    have hYleNc : Y ≤ N ^ (7 / 12 + 1 / 1000 : ℝ) := by
      dsimp [Y, localization]
      apply Real.rpow_le_rpow_of_exponent_le hN1le
      linarith [hε1]
    have hN13 : (4 : ℝ) ≤ N ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64)
        (by exact_mod_cast hN64 : (64 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have heq : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
        rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      rwa [heq] at h
    have hExp : (1 / 3 : ℝ) ≤ 5 / 12 - 1 / 1000 := by norm_num
    have hNcomp : (2 : ℝ) ≤ N ^ (5 / 12 - 1 / 1000 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1le hExp
      linarith [hN13, h]
    have hsplit : N ^ (7 / 12 + 1 / 1000 : ℝ) * N ^ (5 / 12 - 1 / 1000 : ℝ) = N := by
      rw [← Real.rpow_add hNpos, show (7 / 12 + 1 / 1000 : ℝ) + (5 / 12 - 1 / 1000) = 1 by norm_num, Real.rpow_one]
    have hsplit' : N ^ (5 / 12 - 1 / 1000 : ℝ) * N ^ (7 / 12 + 1 / 1000 : ℝ) = N := by
      rw [mul_comm, hsplit]
    have hmul : 2 * N ^ (7 / 12 + 1 / 1000 : ℝ) ≤ N := by
      have h := mul_le_mul_of_nonneg_right hNcomp
        (Real.rpow_nonneg hNpos.le (7 / 12 + 1 / 1000 : ℝ))
      rw [hsplit'] at h
      linarith
    linarith
  have h2Y_le_n : 2 * Y ≤ (n : ℝ) := by linarith
  have heq := roughModel47_eq_full_q7w3z (N := N) (Y := Y) (n := n) hY1 h2Y_le_n
  have hmod := hmodel Y hY0le
  have hsing_nn : 0 ≤ singular n / Real.log N :=
    div_nonneg (Decomp316a.singular_nonneg n) hNlogpos.le
  have hmul := mul_le_mul_of_nonneg_left hmod hsing_nn
  have hscale_eq : singular n / Real.log N * ((integral47 - ε) * Y / Real.log Y) = (integral47 - ε) * scale N Y n := by
    unfold scale
    field_simp [hNlogpos.ne', hYlogpos.ne']
    try ring
  have hscale_eq' : singular n / Real.log N * ((integral47 - ε) * Y / Real.log Y) = (integral47 - 1 * ε) * scale N (localization N ε) n := by
    rw [hscale_eq]
    dsimp [Y]
    try ring
  rw [heq]
  rw [← hscale_eq']
  exact hmul
/-- Page 275: the certified integral leaves a reserve of four ten millionths. -/
theorem integral47_reserve : (0.0058884 : ℝ) ≤ integral47 :=
  region47_numeric_margin
/-- Pages 274 and 275: a nonnegative scale absorbs both relative errors.
This is the finite comparison used before counting exceptions. -/
theorem coefficient_comparison (I K L ε s model value : ℝ) (hI : (0.0058884 : ℝ) ≤ I) (hs : 0 ≤ s) (herr : (K + L) * ε ≤ 0.0000004) (hmodel : (I - L * ε) * s ≤ model) (hvalue : model - K * ε * s ≤ value) : 0.005888 * s ≤ value := by
  have hc : (0.005888 : ℝ) ≤ I - (K + L) * ε := by linarith
  have hm := mul_le_mul_of_nonneg_right hc hs
  nlinarith
/-- Pages 274 and 275: the exact sealed region47_lower type follows
from the two strictly smaller source transfers. CONDITIONAL ON
prime_to_rough47 and rough_to_integral47. No admission occurs here. -/
theorem region47_lower_from_transfers : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → (((window N ε).filter (fun n => pieceSum 2 47 true N (localization N ε) n < 0.005888 * scale N (localization N ε) n)).card : ℝ) ≤ C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨K, e1, hK, he1, h1⟩ := prime_to_rough47
  obtain ⟨L, e2, hL, he2, h2⟩ := rough_to_integral47
  let e3 : ℝ := 0.0000004 / (K + L + 1)
  have he3 : 0 < e3 := by dsimp [e3]; positivity
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), ?_⟩
  intro ε B hε he hB
  have hε1 := he.trans_le (min_le_left e1 (min e2 e3))
  have hε2 := he.trans_le ((min_le_right e1 (min e2 e3)).trans (min_le_left e2 e3))
  have hε3 := he.trans_le ((min_le_right e1 (min e2 e3)).trans (min_le_right e2 e3))
  obtain ⟨C, N1, hN1⟩ := h1 ε B hε hε1 hB
  obtain ⟨N2, hN2⟩ := h2 ε hε hε2
  refine ⟨C, max 1 (max N1 N2), ?_⟩
  intro N hN
  have hN0 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN1' : N1 ≤ N := ((le_max_left N1 N2).trans (le_max_right 1 _)).trans hN
  have hN2' : N2 ≤ N := ((le_max_right N1 N2).trans (le_max_right 1 _)).trans hN
  have hY : 1 ≤ localization N ε := by
    unfold localization
    exact Real.one_le_rpow hN0 (by linarith)
  have herr : (K + L) * ε ≤ 0.0000004 := by
    have hh : ε * (K + L + 1) < 0.0000004 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < K + L + 1)).mp hε3
    nlinarith
  have hsub : (window N ε).filter (fun n => pieceSum 2 47 true N (localization N ε) n < 0.005888 * scale N (localization N ε) n) ⊆ (window N ε).filter (fun n => pieceSum 2 47 true N (localization N ε) n < roughModel47 N (localization N ε) n - K * ε * scale N (localization N ε) n) := by
    intro n hn
    obtain ⟨hnw, hbad⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨hnw, ?_⟩
    by_contra hnot
    have hv := le_of_not_gt hnot
    have hc := coefficient_comparison integral47 K L ε
      (scale N (localization N ε) n) (roughModel47 N (localization N ε) n)
      (pieceSum 2 47 true N (localization N ε) n) integral47_reserve
      (Decomp316a.scale_nonneg n hN0 hY) herr (hN2 N hN2' n hnw) hv
    exact (not_lt_of_ge hc) hbad
  exact (show (((window N ε).filter (fun n =>
      pieceSum 2 47 true N (localization N ε) n <
        0.005888 * scale N (localization N ε) n)).card : ℝ) ≤ _ from
      Nat.cast_le.mpr (card_le_card hsub)).trans (hN1 N hN1')
#print axioms integral47_reserve
#print axioms coefficient_comparison
#print axioms prime_to_rough47
#print axioms rough_to_integral47
#print axioms region47_lower_from_transfers
end
end LeanLab.Languasco2004.Decomp567a
