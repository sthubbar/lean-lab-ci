/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_factors
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_log_parameters
import LeanLab.KumchevLiu2007.SPLIT_lower_half_perron_three_cuts_measure
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_dyadic_energy
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_floor_cells
import LeanLab.KumchevLiu2007.SPLIT_lower_half_case_three_swap

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology Classical

set_option maxHeartbeats 3000000 in
/-- P0088 page 12 Case 3, the use of Lemma 3.3
to remove the three conditions on the ordered divisor factors. Assume a
uniform bound for the resulting dyadic bilinear forms. Each of the three
cuts contributes at most two logarithmic powers in mean square and the
dyadic split contributes two more. Truncating the Perron kernels at a
sufficiently high power of x costs a bounded error. -/
theorem lower_half_case_three_cuts :
    ∃ C : ℝ, 0 < C ∧ ∀ x y α P V z D E : ℝ,
      3 ≤ x → Real.sqrt x ≤ y → y ≤ x → 1 < P →
      2 ≤ z → P * z ≤ V → V ≤ D → D ≤ Real.sqrt (3 * x) → 0 ≤ E →
      (∀ (M : ℝ), P ≤ M → M ≤ V → ∀ am bk : ℕ → ℂ,
        (∀ m : ℕ, ‖am m‖ ≤ 1) →
        (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
              am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ E) →
      (∫ t in x..2 * x,
        ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
            if (Squarefree e ∧ Squarefree f ∧
                (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧
                (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z) ∧
                P ≤ (e : ℝ) ∧ 1 < f ∧ f.primeFactors.sup id < e.minFac ∧
                D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
                V ≤ (e : ℝ) * (f.primeFactors.sup id : ℕ))
            then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
              ((ArithmeticFunction.moebius f : ℤ) : ℂ)
            else 0) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
        C * Real.log x ^ (8 : ℕ) * E + C := by
  obtain ⟨C, hC, hPerron⟩ := perron_three_cuts_measure (Ω := ℝ)
  refine ⟨9 * 18 ^ (6 : ℕ) * C + C, by positivity, ?_⟩
  intro x y α P V z D E hx hxy hyx hP hz hzPV hVD hDN hE hBound
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := (Real.sqrt_nonneg x).trans hxy
  have hV : 2 < V := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hP.le)]
  have hPV : P ≤ V := by nlinarith [mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ P)]
  have hxlog : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num; linarith))
  have hNupper : (N : ℝ) ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
  have hNlower : Real.sqrt (3 * x) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsx : Real.sqrt (3 * x) ≤ x := by
    rw [Real.sqrt_le_left hx0.le]
    nlinarith
  let U : ℝ := 4 * ((N + 1 : ℕ) : ℝ) ^ (2 : ℕ)
  have hUB : U = 4 * ((N : ℝ) + 1) ^ (2 : ℕ) := by dsimp [U]; push_cast; ring
  have hUx : x ≤ U := by
    rw [hUB]
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNlower.le 2
    rw [Real.sq_sqrt (by positivity)] at hh
    nlinarith
  have hU : 2 ≤ U := (by linarith : 2 ≤ x).trans hUx
  have hUlog : Real.log U ≤ 18 * Real.log x := by
    have h := hNupper.trans hsx
    have hu : U ≤ 16 * x ^ 2 := by
      rw [hUB]
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) + 1)
        (by linarith : (N : ℝ) + 1 ≤ 2 * x) 2
      nlinarith
    have hl := Real.log_le_log (by linarith : 0 < U) hu
    have he : Real.log (16 * x ^ 2) = Real.log 16 + 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    rw [he] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  obtain ⟨lo, hi, u, v, hEnds, hLog⟩ :=
    case_three_log_parameters N hN2 V D hV hVD (hDN.trans hNlower.le)
  let I := Set.Ioc x (2 * x)
  let ν := (volume : Measure ℝ).restrict I
  have hvol : (volume : Measure ℝ) I = ENNReal.ofReal x := by
    dsimp [I]
    rw [Real.volume_Ioc, show 2 * x - x = x by ring]
  let hFinite : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (hvol.symm ▸ ENNReal.ofReal_ne_top)
  have hν : ν.real Set.univ = x := by
    change (((volume : Measure ℝ).restrict I) Set.univ).toReal = x
    rw [Measure.restrict_apply_univ, hvol, ENNReal.toReal_ofReal hx0.le]
  obtain ⟨cell, J, hc, hJ, hCell⟩ := case_three_floor_cells x y hx0.le hy0
  let R := Finset.Icc 2 N
  let T (i : ℕ) := (Finset.Icc 1 N).filter
    (fun n : ℕ => (Nat.unpair i).1 < n ^ 2 ∧ n ^ 2 ≤ (Nat.unpair i).2)
  let A (e : ℕ) : ℂ := if e ∈ R ∧ Squarefree e ∧
      (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V
    then (ArithmeticFunction.moebius e : ℤ) else 0
  let B (f : ℕ) : ℂ := if f ∈ R ∧ Squarefree f ∧ (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z)
    then (ArithmeticFunction.moebius f : ℤ) else 0
  let phase (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let F (i e f : ℕ) : ℂ :=
    A e * B f * ∑ n ∈ (T i).filter (fun n => e ∣ n ∧ f ∣ n / e), phase n
  let Treal (t : ℝ) := (Finset.range (N + 1)).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  have hT (t : ℝ) (ht : t ∈ I) : T (cell t) = Treal t := by
    ext n
    simp only [T, Treal, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    rw [hCell t ht n]
    constructor
    · rintro ⟨⟨_, hn⟩, hw⟩
      exact ⟨Nat.lt_succ_of_le hn, hw⟩
    · rintro ⟨hn, hw⟩
      refine ⟨⟨?_, Nat.le_of_lt_succ hn⟩, hw⟩
      by_contra hh
      have hn0 : n = 0 := by omega
      rw [hn0] at hw
      norm_num at hw
      linarith [ht.1]
  have hTN (i n : ℕ) (hn : n ∈ T i) : 1 ≤ n ∧ n ≤ N :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hAN (e : ℕ) : ‖A e‖ ≤ 1 := by
    dsimp [A]
    split_ifs
    · rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have hBN (f : ℕ) : ‖B f‖ ≤ 1 := by
    dsimp [B]
    split_ifs
    · rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have hA0 (e : ℕ) (he : e ∉ R) : A e = 0 := by simp [A, he]
  have hB0 (f : ℕ) (hf : f ∉ R) : B f = 0 := by simp [B, hf]
  have hphase (n : ℕ) : ‖phase n‖ = 1 := Circle.norm_coe _
  have hRcard : (R.card : ℝ) ≤ (N : ℝ) + 1 := by
    have hh : R ⊆ Finset.range (N + 1) := fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    have hc := Finset.card_le_card hh
    rw [Finset.card_range] at hc
    exact_mod_cast hc
  have hNU : (N : ℝ) + 1 ≤ U := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    rw [hUB]
    nlinarith
  have hF (i : ℕ) (_ : i ∈ J) : (∑ e ∈ R, ∑ f ∈ R, ‖F i e f‖) ≤ U ^ (3 : ℕ) := by
    have hf (e f : ℕ) : ‖F i e f‖ ≤ (N : ℝ) + 1 := by
      dsimp [F]
      rw [norm_mul, norm_mul]
      have ha : ‖A e‖ * ‖B f‖ ≤ 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) (hBN f)).trans (hAN e)
      refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ((norm_sum_le _ _).trans ?_)
      simp_rw [hphase, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (T i).filter (fun n => e ∣ n ∧ f ∣ n / e) ⊆ Finset.range (N + 1) :=
        fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (hTN i n (Finset.mem_filter.mp hn).1).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      exact_mod_cast hc
    calc
      _ ≤ ∑ _e ∈ R, ∑ _f ∈ R, ((N : ℝ) + 1) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => hf e f
      _ = (R.card : ℝ) ^ 2 * ((N : ℝ) + 1) := by simp [nsmul_eq_mul]; ring
      _ ≤ ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) := by gcongr
      _ = ((N : ℝ) + 1) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hNU 3
  have hGap (k : Fin 3) (e : ℕ) (he : e ∈ R) (f : ℕ) (hf : f ∈ R) :
      1 / U ≤ |u k e + v k f - lo k| ∧ 1 / U ≤ |u k e + v k f - hi k| :=
    (hLog e f (Finset.mem_Icc.mp he).1 (Finset.mem_Icc.mp he).2
      (Finset.mem_Icc.mp hf).1 (Finset.mem_Icc.mp hf).2).1 k
  have hRect (t : ℝ) (ht : t ∈ I) (a b : ℕ → ℂ) (Q : ℕ → ℕ → Prop) :
      (∑ e ∈ R, ∑ f ∈ R, if Q e f then a e * b f * F (cell t) e f else 0) =
      ∑ n ∈ Treal t, ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if Q e f then a e * A e * (b f * B f) * phase n else 0 := by
    let G (n e f : ℕ) := if Q e f then a e * A e * (b f * B f) * phase n else 0
    calc
      _ = ∑ e ∈ R, ∑ f ∈ R,
          ∑ n ∈ (Treal t).filter (fun n => e ∣ n ∧ f ∣ n / e), G n e f := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        by_cases hq : Q e f
        · simp only [hq, G, F, hT t ht, ite_true, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun n _ => by ring)
        · simp [hq, G]
      _ = ∑ n ∈ Treal t, ∑ e ∈ n.divisors.filter (fun e => e ∈ R),
          ∑ f ∈ (n / e).divisors.filter (fun f => f ∈ R), G n e f :=
        case_three_swap (Treal t) R R (fun n hn =>
          Nat.ne_of_gt (by rw [← hT t ht] at hn; exact (hTN _ _ hn).1))
          (fun e he => by have := (Finset.mem_Icc.mp he).1; omega) G
      _ = _ := by
        refine Finset.sum_congr rfl fun n _ => ?_
        calc
          _ = ∑ e ∈ n.divisors.filter (fun e => e ∈ R), ∑ f ∈ (n / e).divisors, G n e f := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro f _ hf
            have hf' : f ∉ R := fun h => hf (Finset.mem_filter.mpr ⟨‹f ∈ (n / e).divisors›, h⟩)
            simp [G, hB0 f hf']
          _ = _ := by
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro e he h
            have he' : e ∉ R := fun heR => h (Finset.mem_filter.mpr ⟨he, heR⟩)
            simp [G, hA0 e he']
  have hUncut (a b : ℕ → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (hb : ∀ f, ‖b f‖ ≤ 1) :
      (∫ t, ‖∑ e ∈ R, ∑ f ∈ R, a e * b f * F (cell t) e f‖ ^ 2 ∂ν) ≤
        9 * Real.log x ^ (2 : ℕ) * E := by
    let am (e : ℕ) := a e * A e
    let bk (k : ℕ) := ∑ f ∈ k.divisors, b f * B f
    have ha' (e : ℕ) : ‖am e‖ ≤ 1 := by
      rw [show am e = a e * A e from rfl, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hAN e)).trans (ha e)
    have hb' (k : ℕ) (_ : k ≠ 0) : ‖bk k‖ ≤ (k.divisors.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _f ∈ k.divisors, (1 : ℝ) := Finset.sum_le_sum fun f _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hBN f)).trans (hb f)
        _ = _ := by simp
    have hh := case_three_dyadic_energy x y α P V E hx hP.le hPV
      (hVD.trans (hDN.trans hsx)) hE am bk ha' hb' hBound
    rw [intervalIntegral.integral_of_le (by linarith)] at hh
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)) hh
    refine congrArg (fun g : ℂ => ‖g‖ ^ 2) ?_
    have hRect' := hRect t ht a b (fun _ _ => True)
    simp only [ite_true] at hRect'
    refine hRect'.trans (Finset.sum_congr rfl fun n _ => ?_)
    simp only [am, bk, Finset.mul_sum, Finset.sum_mul]
    change (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, a e * A e * (b f * B f) * phase n) = _

    refine (Finset.sum_subset (Finset.filter_subset _ _) fun e he he2 => ?_).symm
    have hen : ¬(P ≤ (e : ℝ) ∧ (e : ℝ) ≤ V) :=
      fun hh => he2 (Finset.mem_filter.mpr ⟨he, hh⟩)
    have hzA : A e = 0 := by
      dsimp [A]
      rw [ite_eq_right]
      exact fun h => hen ⟨h.2.2.2.1, h.2.2.2.2.le⟩
    simp [hzA]
  have hCut := @hPerron U hU ν hFinite (hν.le.trans hUx) cell J hc hJ R R lo hi u v F
    (9 * Real.log x ^ (2 : ℕ) * E) hF hEnds hGap hUncut
  let Q (e f : ℕ) := f.primeFactors.sup id < e.minFac ∧
    (D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D) ∧
    V ≤ (e : ℝ) * (f.primeFactors.sup id : ℕ)
  have hReplace (t : ℝ) (ht : t ∈ I) :
      (∑ e ∈ R, ∑ f ∈ R, if ∀ k : Fin 3,
        lo k < u k e + v k f ∧ u k e + v k f < hi k then F (cell t) e f else 0) =
      ∑ n ∈ Treal t,
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧
              (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z) ∧
              P ≤ (e : ℝ) ∧ 1 < f ∧ f.primeFactors.sup id < e.minFac ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
              V ≤ (e : ℝ) * (f.primeFactors.sup id : ℕ))
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) * phase n := by
    calc
      _ = ∑ e ∈ R, ∑ f ∈ R, if Q e f then F (cell t) e f else 0 := by
        refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
        apply if_congr ?_ rfl rfl
        exact (hLog e f (Finset.mem_Icc.mp he).1 (Finset.mem_Icc.mp he).2
          (Finset.mem_Icc.mp hf).1 (Finset.mem_Icc.mp hf).2).2
      _ = ∑ n ∈ Treal t, ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if Q e f then A e * B f * phase n else 0 := by
        simpa only [one_mul] using hRect t ht (fun _ => 1) (fun _ => 1) Q
      _ = _ := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
        have hnN : n ≤ N := by rw [← hT t ht] at hn; exact (hTN _ _ hn).2
        have heN := (Nat.divisor_le he).trans hnN
        have hfN := (Nat.divisor_le hf).trans ((Nat.div_le_self n e).trans hnN)
        let ae := e ∈ R ∧ Squarefree e ∧
          (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V
        let bf := f ∈ R ∧ Squarefree f ∧ (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z)
        let L := Squarefree e ∧ Squarefree f ∧
          (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧
          (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z) ∧
          P ≤ (e : ℝ) ∧ 1 < f ∧ f.primeFactors.sup id < e.minFac ∧
          D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
          V ≤ (e : ℝ) * (f.primeFactors.sup id : ℕ)
        let me := ((ArithmeticFunction.moebius e : ℤ) : ℂ)
        let mf := ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        have hh : (ae ∧ bf ∧ Q e f) ↔ L := by
          constructor
          · rintro ⟨⟨_, hse, hze, heP, heV⟩, ⟨hfR, hsf, hzf⟩, ho, ⟨hDl, hDu⟩, hvc⟩
            exact ⟨hse, hsf, hze, hzf, heP, by have := (Finset.mem_Icc.mp hfR).1; omega,
              ho, hDl, hDu, heV, hvc⟩
          · rintro ⟨hse, hsf, hze, hzf, heP, hf1, ho, hDl, hDu, heV, hvc⟩
            have he1 : 1 < e := by exact_mod_cast hP.trans_le heP
            exact ⟨⟨Finset.mem_Icc.mpr ⟨by omega, heN⟩, hse, hze, heP, heV⟩,
              ⟨Finset.mem_Icc.mpr ⟨by omega, hfN⟩, hsf, hzf⟩, ho, ⟨hDl, hDu⟩, hvc⟩
        change (if Q e f then (if ae then me else 0) * (if bf then mf else 0) * phase n else 0) =
          (if L then me * mf else 0) * phase n
        have hSplit :
            (if Q e f then (if ae then me else 0) * (if bf then mf else 0) * phase n else 0) =
              (if ae ∧ bf ∧ Q e f then me * mf else 0) * phase n := by
          by_cases hA : ae <;> by_cases hB : bf <;> by_cases hQ : Q e f <;> simp [hA, hB, hQ]
        rw [hSplit, if_congr hh rfl rfl]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (le_of_eq_of_le ?_ hCut).trans ?_
  · exact (setIntegral_congr_fun measurableSet_Ioc
      (fun t ht => congrArg (fun q : ℂ => ‖q‖ ^ 2) (hReplace t ht))).symm
  · have hL6 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ U)) hUlog 6
    calc
      _ ≤ C * (18 * Real.log x) ^ (6 : ℕ) * (9 * Real.log x ^ (2 : ℕ) * E) + C := by
        gcongr
      _ = (9 * 18 ^ (6 : ℕ) * C) * Real.log x ^ (8 : ℕ) * E + C := by ring
      _ ≤ _ := by
        gcongr <;> linarith

end LeanLab.KumchevLiu2007.BlockSplit628
