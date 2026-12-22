/-
P0069 Baker Harman Pintz 1997, Section 5, page 53. A split of the OPEN leaf
`upslack_raw_local_density` of Prep1121UpslackRoute along the four terms of the page 53 display
b1 = g - h + j - kept part of k. Each term gets its own local density profile from the prime number
theorem, four LEAF statements; two more LEAF statements say that ANY Lipschitz profile matching
the prefix sums of the raw weight is eventually at most v1 plus eta on J, the page 53 display for
v1, and eventually at least a positive constant on J, because b1 is at least the indicator of the
primes. The assembly adds the four profiles, applies the two limit leaves to the sum, and resets
the profile to the positive constant outside the range where the limit leaves speak, which gives
the lower bound for every x and m that the unit asks for.
New file, no new definition, the unit statement is untouched and not used.

CORRECTION 2026-11-29, after review. This is an ALTERNATIVE split, by the four terms g, h, j,
kept. The unit was already split on 2026-11-24, burst-20261124 unit S4-22, in the file
SPLIT_upslack_raw_local_density.lean, whose assembly is `upslack_raw_local_density_of_leaves`;
on main that split has ONE open leaf, `upslack_deleted_density`, its other leaf
`upslack_rough_c4_density` being proved. This file has six open leaves, so it does NOT reduce the
open leaf count of the unit. It is offered as an alternative route only and the gate may decline
it. Its assembly is named `upslack_raw_local_density_of_term_leaves` so that both files can be
imported together. The reviewer also found that the leaf `upslack_density_limit_lower` looks
provable now, from the four term identity `upper_rough_four_term` and the prime number theorem
in intervals; that proof is not done here.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute
import LeanLab.BHP1997.UpperCofactorProfileTask895

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 53, "from the prime number theorem", for the first term g_m = psi(m, Y^c1)
of the four term display. The numbers in J with no prime factor below `Y^c1` have a local density
profile over `log Y` that varies by at most `K / Y` per unit step on J, with prefix sums matched up
to `O(Y L^-A)` for every `A`. Buchstab iteration of the prime number theorem with error term
`Y exp(-eps L^(1/2))`. MEDIUM. -/
theorem upslack_density_term_g {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperG ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let s := upperC1 ε
  let B := max 4 (Real.exp 1)
  let Z := fun Y : ℝ => ⌈Y ^ s⌉₊
  let W := fun Y : ℝ => Real.log (Z Y : ℝ)
  let D := fun x : ℝ => fun m : ℕ =>
    let Y := x ^ (11 / 20 + ε)
    if B ≤ Y then Real.log Y / W Y * ω (Real.log (m : ℝ) / W Y) else 0
  have hs : 0 < s := by
    have h := (upper_grid_parameters hε.le hε8).1
    dsimp [s, upperC1]
    linarith
  have hs₂ : s ≤ 1 / 2 := by dsimp [s, upperC1]; linarith
  have hBounds (Y : ℝ) (hY : B ≤ Y) :
      0 < W Y ∧ s * Real.log Y ≤ W Y ∧ (Z Y : ℝ) ≤ Y ∧ 1 ≤ Real.log Y := by
    have h4 : 4 ≤ Y := (le_max_left _ _).trans hY
    have h₀ : 0 < Y := by linarith
    have h₁ : 1 ≤ Y := by linarith
    have hL : 1 ≤ Real.log Y :=
      (Real.le_log_iff_exp_le h₀).mpr ((le_max_right _ _).trans hY)
    have hZpow : Y ^ s ≤ (Z Y : ℝ) := Nat.le_ceil _
    have hpow : Y ^ s ≤ Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h₁ hs₂
    have hsq : Real.sqrt Y ≤ Y / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (show 0 ≤ Y - 4 by linarith) h₀.le]
    have hZ : (Z Y : ℝ) ≤ Y := by
      have hc : (Z Y : ℝ) < Y ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hW : s * Real.log Y ≤ W Y := by
      rw [← Real.log_rpow h₀]
      exact Real.log_le_log (Real.rpow_pos_of_pos h₀ _) hZpow
    exact ⟨(by positivity : 0 < s * Real.log Y).trans_le hW, hW, hZ, hL⟩
  refine ⟨D, s⁻¹ * s⁻¹, ?_, ?_⟩
  · intro x m hm n hn
    let Y := x ^ (11 / 20 + ε)
    change |(if B ≤ Y then _ else 0) - (if B ≤ Y then _ else 0)| ≤ _
    by_cases hY : B ≤ Y
    · simp only [ite_eq_left hY]
      obtain ⟨hW, hWL, hZ, hLY⟩ := hBounds Y hY
      have h₀ : 0 < Y := (by norm_num : 0 < (4 : ℝ)).trans_le ((le_max_left _ _).trans hY)
      have hmY : Y ≤ (m : ℝ) := (upslack_del_mem_bounds hm).1.le
      have hnY : Y ≤ (n : ℝ) := (upslack_del_mem_bounds hn).1.le
      have hLog (v : ℕ) (hv : Y ≤ (v : ℝ)) : 1 ≤ Real.log (v : ℝ) / W Y := by
        apply (le_div_iff₀ hW).mpr
        rw [one_mul]
        have hZpos : 0 < (Z Y : ℝ) := (Real.rpow_pos_of_pos h₀ s).trans_le (Nat.le_ceil _)
        exact Real.log_le_log hZpos (hZ.trans hv)
      have hratio : Real.log Y / W Y ≤ s⁻¹ := by
        rw [inv_eq_one_div]
        apply (div_le_div_iff₀ hW hs).mpr
        simpa only [one_mul, mul_comm] using hWL
      have hsW : s ≤ W Y :=
        (by simpa using mul_le_mul_of_nonneg_left hLY hs.le : s ≤ s * Real.log Y).trans hWL
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log Y / W Y)]
      calc
        _ ≤ (Real.log Y / W Y) * |Real.log (m : ℝ) / W Y - Real.log (n : ℝ) / W Y| :=
          mul_le_mul_of_nonneg_left (LowerShortC165.buchstab_lipschitz_abs hω hz (hLog m hmY) (hLog n hnY))
            (by positivity)
        _ = (Real.log Y / W Y) * (|Real.log (m : ℝ) - Real.log (n : ℝ)| / W Y) := by
          rw [← sub_div, abs_div, abs_of_pos hW]
        _ ≤ s⁻¹ * ((|(m : ℝ) - n| / Y) / s) := by
          gcongr
          exact upslack_del_abs_log_sub_le h₀ hmY hnY
        _ = _ := by change _ = _ * _ / Y; ring
    · simp only [ite_eq_right hY, sub_self, abs_zero]
      have h₀ : 0 ≤ Y := (upslack_del_mem_bounds hm).2.2.trans' (by norm_num)
      positivity
  · intro A hA
    obtain ⟨C₀, hC₀, hRough⟩ :=
      LowerShortC165.rough_interval_density ω hω hz (c := s / 2) (by positivity) A hA
    let U := max B C₀
    let C := max (max (U ^ 2) (Real.exp 1)) (2 * C₀ * (2 : ℝ) ^ A)
    refine ⟨C, fun x hx t ht => ?_⟩
    let Y := x ^ (11 / 20 + ε)
    have hxexp : Real.exp 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hx₀ := (Real.exp_pos 1).trans_le hxexp
    have hx₁ : 1 ≤ x := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hxexp
    have hX : U ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx₁
      (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
    have hY : B ≤ Y := (le_max_left _ _).trans hX
    obtain ⟨hW, _, _, hLY⟩ := hBounds Y hY
    have hlogY : 0 < Real.log Y := zero_lt_one.trans_le hLY
    have hY₄ : 4 ≤ Y := (le_max_left _ _).trans hY
    have hY₀ : 0 < Y := by linarith
    have hZ : (2 * Y) ^ (s / 2) ≤ (Z Y : ℝ) := by
      calc
        _ ≤ (Y ^ (2 : ℝ)) ^ (s / 2) := Real.rpow_le_rpow (by positivity)
          (by rw [Real.rpow_two]; nlinarith [mul_nonneg (show 0 ≤ Y - 2 by linarith) hY₀.le]) (by positivity)
        _ = Y ^ s := by rw [← Real.rpow_mul hY₀.le]; congr 1; ring
        _ ≤ _ := Nat.le_ceil _
    have hc₂Y : C₀ ≤ 2 * Y := by linarith [(le_max_right _ _ : C₀ ≤ U).trans hX]
    have hxL : 0 < Real.log x := Real.log_pos ((by simp : (1 : ℝ) < Real.exp 1).trans_le hxexp)
    have hlogScale : Real.log x / 2 ≤ Real.log (2 * Y) := by
      have hy : Real.log x / 2 ≤ Real.log Y := by
        change _ ≤ Real.log (x ^ (11 / 20 + ε))
        rw [Real.log_rpow hx₀]
        nlinarith [mul_nonneg hε.le hxL.le]
      exact hy.trans (Real.log_le_log hY₀ (by linarith))
    have hsave : Real.log (2 * Y) ^ (-A) ≤ (2 : ℝ) ^ A * Real.log x ^ (-A) := by
      calc
        _ ≤ (Real.log x / 2) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogScale (by linarith)
        _ = _ := by
          rw [Real.div_rpow hxL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
    by_cases htY : Y ≤ t
    · have ht₀ := hY₀.le.trans htY
      rw [Decomp514a.rightInterval_filter_eq ε x t ht₀, min_eq_right (Nat.floor_mono ht)]
      let a := ⌊Y⌋₊
      let b := ⌊t⌋₊
      have ha : 1 ≤ a := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ Y by linarith))
      have hb : (b : ℝ) ≤ 2 * Y := (Nat.floor_le ht₀).trans ht
      have hR := hRough (2 * Y) hc₂Y (Z Y) hZ a b ha hb
      have hsum :
          (∑ m ∈ Finset.Ioc a b, (upperG ε Y m - D x m / Real.log Y)) =
          ∑ m ∈ Finset.Ioc a b,
            (Task308.roughIndicator m (Z Y) - ω (Real.log (m : ℝ) / W Y) / W Y) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm₀ : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
        have he : upperG ε Y m = Task308.roughIndicator m (Z Y) := by
          unfold upperG upperRough
          change (if ∀ p ∈ m.primeFactors, Y ^ s ≤ (p : ℝ) then (1 : ℝ) else 0) = _
          by_cases hsupp : ∀ p ∈ m.primeFactors, Y ^ s ≤ (p : ℝ)
          · rw [ite_eq_left hsupp]
            symm
            refine (Task308.rough_indicator_support _ _).mpr fun p hp hpZ hpm => ?_
            exact (not_lt_of_ge (Nat.ceil_le.mpr (hsupp p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm₀⟩)))) hpZ
          · rw [ite_eq_right hsupp]
            unfold Task308.roughIndicator
            rw [ite_eq_right]
            intro h
            apply hsupp
            intro p hp
            obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
            have h' := (Task308.rough_indicator_support m (Z Y)).mp
              (show Task308.roughIndicator m (Z Y) = 1 from ite_eq_left h)
            change Y ^ s ≤ (p : ℝ)
            exact Nat.ceil_le.mp (le_of_not_gt fun hlt => h' p hpp hlt hpm)
        rw [he]
        dsimp only [D]
        rw [ite_eq_left hY]
        change _ - (Real.log Y / W Y * ω (Real.log (m : ℝ) / W Y)) / Real.log Y = _
        field_simp [hlogY.ne', hW.ne']
        <;> ring
      rw [show (∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊,
        (upperG ε Y m - D x m / Real.log Y)) = _ from hsum]
      calc
        _ ≤ C₀ * (b : ℝ) * Real.log (2 * Y) ^ (-A) := hR
        _ ≤ C₀ * (2 * Y) * ((2 : ℝ) ^ A * Real.log x ^ (-A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb hC₀.le) hsave
            (Real.rpow_nonneg ((by positivity : 0 < Real.log x / 2).trans_le hlogScale).le _)
            (by positivity)
        _ = (2 * C₀ * (2 : ℝ) ^ A) * Y * Real.log x ^ (-A) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · have he : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hJ, hmt⟩ := Finset.mem_filter.mp hm
        exact htY ((upslack_del_mem_bounds hJ).1.le.trans hmt)
      rw [he, Finset.sum_empty, abs_zero]
      have hC : 0 ≤ C := (Real.exp_pos 1).le.trans ((le_max_right _ _).trans (le_max_left _ _))
      positivity

/-- An integer prime factor meets a real sifting level exactly when it
meets the integer ceiling of that level. -/
private theorem upperRough_rounded_level (n : ℕ) (w : ℝ) :
    upperRough n w = upperRough n (⌈w⌉₊ : ℝ) := by
  unfold upperRough
  have h : (∀ p ∈ n.primeFactors, w ≤ (p : ℝ)) ↔
      ∀ p ∈ n.primeFactors, (⌈w⌉₊ : ℝ) ≤ (p : ℝ) := by
    constructor
    · intro hp p hm
      have hceil : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr (hp p hm)
      exact_mod_cast hceil
    · intro hp p hm
      exact (Nat.le_ceil w).trans (hp p hm)
  by_cases hw : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ)
  · rw [ite_eq_left hw, ite_eq_left (h.mp hw)]
  · rw [ite_eq_right hw, ite_eq_right (fun hp => hw (h.mpr hp))]

/-- LEAF: P0069 page 53, "from the prime number theorem", for the second term h_m, the sum over
p1 n2 = m with `Y^c1 <= p1 < Y^c4` of psi(n2, Y^c1). Same shape as the leaf for g: a local density
profile over `log Y`, Lipschitz with constant `K / Y` on J, prefix sums matched up to `O(Y L^-A)`.
HARD. -/
theorem upslack_density_term_h {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperH ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  classical
  let P (Y : ℝ) := (Nat.primesLE ⌊Y⌋₊).filter fun p : ℕ =>
    Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε
  have hY₀ : Real.exp 1 ≤ (32 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hc : upperC1 ε ≤ 1 / 5 := by unfold upperC1; linarith
  refine upper_cofactor_density_of_family hε hε8 (upperH ε) P id
    (fun Y _ => ⌈Y ^ upperC1 ε⌉₊) hY₀ (M := 72) (by norm_num) ?_ ?_ ?_
  · intro Y hY p hp
    obtain ⟨hp, _, hhi⟩ := Finset.mem_filter.mp hp
    have hpcap : (p : ℝ) ≤ Y ^ (3 / 5 : ℝ) :=
      hhi.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith))
    exact ⟨(Nat.prime_of_mem_primesLE hp).two_le, upper_cofactor_rounded_level hε8 hc hY hpcap⟩
  · intro Y hY
    apply upper_cofactor_prime_mass hε8 hY
    intro p hp
    obtain ⟨hp, hlo, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hp, hlo, (Nat.le_floor_iff (by linarith)).mp
      (Nat.le_of_mem_primesLE hp)⟩
  · intro Y hY m hm
    have hcap : Y ^ upperC4 ε ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    have heq : m.primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) =
        (P Y).filter (fun p => p ∣ m) := by
      ext p
      simp only [P, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hp, hd, _⟩, hlo, hhi⟩
        exact ⟨⟨⟨Nat.le_floor (hhi.le.trans hcap), hp⟩, hlo, hhi⟩, hd⟩
      · rintro ⟨⟨⟨_, hp⟩, hlo, hhi⟩, hd⟩
        exact ⟨⟨hp, hd, hm⟩, hlo, hhi⟩
    unfold upperH
    simp only [id_eq]
    rw [heq, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => upperRough_rounded_level (m / p) _

/-- LEAF: P0069 page 53, "from the prime number theorem", for the third term j_m, the sum over
p1 p2 n3 = m with `Y^c1 <= p2 < p1 < Y^c4` of psi(n3, Y^c1). Same shape as the leaf for g. HARD. -/
theorem upslack_density_term_j {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  classical
  let P (Y : ℝ) := (Nat.primesLE ⌊Y⌋₊).filter fun p : ℕ =>
    Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε
  let S (Y : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
    ((P Y).sigma fun _ => P Y).filter fun p => p.2 < p.1
  have hY₀ : Real.exp 1 ≤ (32 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hc : upperC1 ε ≤ 1 / 5 := by unfold upperC1; linarith
  refine upper_cofactor_density_of_family hε hε8 (upperJ ε) S (fun p => p.1 * p.2)
    (fun Y _ => ⌈Y ^ upperC1 ε⌉₊) hY₀ (M := 72 ^ 2) (by norm_num) ?_ ?_ ?_
  · intro Y hY p hp
    obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hp1, _, hhi1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2, _, hhi2⟩ := Finset.mem_filter.mp hp2
    have htwo : 2 ≤ p.1 * p.2 := (Nat.prime_of_mem_primesLE hp1).two_le.trans
      (Nat.le_mul_of_pos_right p.1 (Nat.prime_of_mem_primesLE hp2).pos)
    have hprod : ((p.1 * p.2 : ℕ) : ℝ) ≤ Y ^ (3 / 5 : ℝ) := by
      push_cast
      calc
        _ ≤ Y ^ upperC4 ε * Y ^ upperC4 ε := mul_le_mul hhi1.le hhi2.le (by positivity) (by positivity)
        _ = Y ^ (upperC4 ε + upperC4 ε) := (Real.rpow_add (by linarith) _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    exact ⟨htwo, upper_cofactor_rounded_level hε8 hc hY hprod⟩
  · intro Y hY
    have hmass : ∑ p ∈ P Y, (p : ℝ)⁻¹ ≤ 72 := by
      apply upper_cofactor_prime_mass hε8 hY
      intro p hp
      obtain ⟨hp, hlo, _⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primesLE hp, hlo, (Nat.le_floor_iff (by linarith)).mp
        (Nat.le_of_mem_primesLE hp)⟩
    calc
      _ ≤ ∑ p ∈ (P Y).sigma (fun _ => P Y), ((p.1 * p.2 : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ p ∈ P Y, (p : ℝ)⁻¹) ^ 2 := by
        rw [Finset.sum_sigma, pow_two, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        push_cast
        rw [mul_inv_rev, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hmass 2
  · intro Y hY m hm
    let P₁ := m.primeFactors.filter fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε
    let P₂ (p : ℕ) := (m / p).primeFactors.filter fun q : ℕ =>
      Y ^ upperC1 ε ≤ (q : ℝ) ∧ (q : ℝ) < p
    have hcap : Y ^ upperC4 ε ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    have heq : P₁.sigma P₂ = (S Y).filter (fun p => p.1 * p.2 ∣ m) := by
      ext i
      rcases i with ⟨p, q⟩
      simp only [P₁, P₂, S, P, Finset.mem_filter, Finset.mem_sigma, Nat.mem_primesLE, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨hpp, hpd, _⟩, hlo, hhi⟩, ⟨hqp, hqd, _⟩, hqlo, hqhi⟩
        have hqd' := (Nat.dvd_div_iff_mul_dvd hpd).mp hqd
        exact ⟨⟨⟨⟨⟨Nat.le_floor (hhi.le.trans hcap), hpp⟩, hlo, hhi⟩,
          ⟨⟨Nat.le_floor (hqhi.le.trans (hhi.le.trans hcap)), hqp⟩, hqlo, hqhi.trans hhi⟩⟩,
          by exact_mod_cast hqhi⟩, hqd'⟩
      · rintro ⟨⟨⟨⟨⟨_, hpp⟩, hlo, hhi⟩, ⟨⟨_, hqp⟩, hqlo, _⟩⟩, hqp_lt⟩, hd⟩
        have hpd := (Nat.dvd_mul_right p q).trans hd
        have hquot := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpd) hpp.pos
        exact ⟨⟨⟨hpp, hpd, hm⟩, hlo, hhi⟩,
          ⟨hqp, (Nat.dvd_div_iff_mul_dvd hpd).mpr hd, hquot.ne'⟩, hqlo, by exact_mod_cast hqp_lt⟩
    have hs : (∑ p ∈ P₁.sigma P₂, upperRough (m / p.1 / p.2) (Y ^ upperC1 ε)) =
        ∑ p ∈ P₁, ∑ q ∈ P₂ p, upperRough (m / p / q) (Y ^ upperC1 ε) := by
      rw [Finset.sum_sigma]
    change (∑ p ∈ P₁, ∑ q ∈ P₂ p, upperRough (m / p / q) (Y ^ upperC1 ε)) = _
    rw [← hs, heq, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.div_div_eq_div_mul, upperRough_rounded_level]

/-- LEAF: P0069 page 53, "from the prime number theorem", for the kept part of the fourth term
k_m, the sum over p1 p2 p3 n4 = m with `Y^c1 <= p3 < p2 < p1 < Y^c4` and exponents in the region
where Lemma 33 applies, of psi(n4, p3). Same shape as the leaf for g; the region is cut out by
conditions on `log p_i / log Y` only, so the profile is still Lipschitz in m. HARD. -/
theorem upslack_density_term_kept {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  obtain ⟨Dg, Kg, hLg, hPg⟩ := upslack_density_term_g hε hε8
  obtain ⟨Dh, Kh, hLh, hPh⟩ := upslack_density_term_h hε hε8
  obtain ⟨Dj, Kj, hLj, hPj⟩ := upslack_density_term_j hε hε8
  obtain ⟨Db, _, Kb, _, _, hLb, _, hPb⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  let D (x : ℝ) (m : ℕ) := Dg x m - Dh x m + Dj x m - Db x m
  have hnorm (a b c d : ℝ) : |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
    calc
      _ ≤ |a - b + c| + |d| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a - b + c) (-d)
      _ ≤ |a| + |b| + |c| + |d| := by
        have h₁ : |a - b| ≤ |a| + |b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        linarith [abs_add_le (a - b) c]
  refine ⟨D, Kg + Kh + Kj + Kb, ?_, ?_⟩
  · intro x m hm n hn
    have he : D x m - D x n = (Dg x m - Dg x n) - (Dh x m - Dh x n) +
        (Dj x m - Dj x n) - (Db x m - Db x n) := by dsimp [D]; ring
    rw [he]
    refine (hnorm _ _ _ _).trans ?_
    have h := add_le_add (add_le_add (add_le_add (hLg x m hm n hn)
      (hLh x m hm n hn)) (hLj x m hm n hn)) (hLb x m hm n hn)
    convert h using 1
    ring
  · intro A hA
    obtain ⟨Cg, hg⟩ := hPg A hA
    obtain ⟨Ch, hh⟩ := hPh A hA
    obtain ⟨Cj, hj⟩ := hPj A hA
    obtain ⟨Cb, hb⟩ := hPb A hA
    let C := max 1 (|Cg| + |Ch| + |Cj| + |Cb|)
    refine ⟨C, fun x hx t ht => ?_⟩
    let Y := x ^ (11 / 20 + ε)
    let T := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
    have hCx : |Cg| + |Ch| + |Cj| + |Cb| ≤ x := (le_max_right _ _).trans hx
    have hgx : Cg ≤ x := (le_abs_self _).trans (by linarith [abs_nonneg Ch, abs_nonneg Cj, abs_nonneg Cb])
    have hhx : Ch ≤ x := (le_abs_self _).trans (by linarith [abs_nonneg Cg, abs_nonneg Cj, abs_nonneg Cb])
    have hjx : Cj ≤ x := (le_abs_self _).trans (by linarith [abs_nonneg Cg, abs_nonneg Ch, abs_nonneg Cb])
    have hbx : Cb ≤ x := (le_abs_self _).trans (by linarith [abs_nonneg Cg, abs_nonneg Ch, abs_nonneg Cj])
    let a := ∑ m ∈ T, (upperG ε Y m - Dg x m / Real.log Y)
    let b := ∑ m ∈ T, (upperH ε Y m - Dh x m / Real.log Y)
    let c := ∑ m ∈ T, (upperJ ε Y m - Dj x m / Real.log Y)
    let d := ∑ m ∈ T, (upperRawWeight ε Y m - Db x m / Real.log Y)
    have he : (∑ m ∈ T, (upperKept ε Y m - D x m / Real.log Y)) = a - b + c - d := by
      dsimp only [a, b, c, d]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [D, upperRawWeight, add_div, sub_div]
      ring
    change |∑ m ∈ T, (upperKept ε Y m - D x m / Real.log Y)| ≤ C * Y * Real.log x ^ (-A)
    rw [he]
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
    have hsave := Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
    calc
      _ ≤ |a| + |b| + |c| + |d| := hnorm a b c d
      _ ≤ Cg * Y * Real.log x ^ (-A) + Ch * Y * Real.log x ^ (-A) +
          Cj * Y * Real.log x ^ (-A) + Cb * Y * Real.log x ^ (-A) :=
        add_le_add (add_le_add (add_le_add (hg x hgx t ht) (hh x hhx t ht)) (hj x hjx t ht)) (hb x hbx t ht)
      _ = (Cg + Ch + Cj + Cb) * Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((show Cg + Ch + Cj + Cb ≤ |Cg| + |Ch| + |Cj| + |Cb| from
          add_le_add (add_le_add (add_le_add (le_abs_self _) (le_abs_self _))
            (le_abs_self _)) (le_abs_self _)).trans (le_max_right _ _)) hY) hsave

/-- P0069 pages 51 and 53. A bounded prefix sum and a Lipschitz bound
control a profile at each index by its average on a nearby subinterval. -/
theorem upper_prefix_lipschitz_pointwise {a b n : ℕ} (hn : 0 < n) (hab : a + n ≤ b)
    {f : ℕ → ℝ} {K E : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ i ∈ Finset.Ioc a b, ∀ j ∈ Finset.Ioc a b,
      |f i - f j| ≤ K * |(i : ℝ) - j|)
    (hPre : ∀ t : ℕ, t ≤ b → |∑ i ∈ Finset.Ioc a t, f i| ≤ E)
    {m : ℕ} (hm : m ∈ Finset.Ioc a b) :
    |f m| ≤ 2 * E / (n : ℝ) + K * n := by
  obtain ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hm
  let s := min (m - 1) (b - n)
  have has : a ≤ s := le_min (by omega) (by omega)
  have hsm : s < m := (min_le_left _ _).trans_lt (by omega)
  have hsb : s + n ≤ b := by have := min_le_right (m - 1) (b - n); omega
  have hms : m ≤ s + n := by
    rcases le_total (m - 1) (b - n) with hh | hh
    · dsimp only [s]; rw [min_eq_left hh]; omega
    · dsimp only [s]; rw [min_eq_right hh]; omega
  let R := Finset.Ioc s (s+n)
  have hR : ∀ j ∈ R, j ∈ Finset.Ioc a b ∧ |(m : ℝ) - j| ≤ n := by
    intro j hj
    obtain ⟨hsj, hjs⟩ := Finset.mem_Ioc.mp hj
    refine ⟨Finset.mem_Ioc.mpr ⟨has.trans_lt hsj, hjs.trans hsb⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h : j ≤ m + n := by omega
      have hr : (j : ℝ) ≤ (m : ℝ) + n := by exact_mod_cast h
      linarith
    · have h : m ≤ j + n := by omega
      have hr : (m : ℝ) ≤ (j : ℝ) + n := by exact_mod_cast h
      linarith
  have hSum : |∑ j ∈ R, f j| ≤ 2 * E := by
    have h := Finset.sum_union (s₁ := Finset.Ioc a s) (s₂ := R)
      (f := f) (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
    have heq : Finset.Ioc a s ∪ R = Finset.Ioc a (s+n) :=
      Finset.Ioc_union_Ioc_eq_Ioc has (Nat.le_add_right s n)
    rw [heq] at h
    have hsub : ∑ j ∈ R, f j = (∑ j ∈ Finset.Ioc a (s+n), f j) - ∑ j ∈ Finset.Ioc a s, f j := by
      linarith
    rw [hsub]
    calc
      _ ≤ |∑ j ∈ Finset.Ioc a (s+n), f j| + |∑ j ∈ Finset.Ioc a s, f j| := by
        simpa using abs_sub_le (∑ j ∈ Finset.Ioc a (s+n), f j) 0 (∑ j ∈ Finset.Ioc a s, f j)
      _ ≤ _ := by linarith [hPre (s+n) hsb, hPre s (by omega)]
  have hcard : R.card = n := by simp [R, Nat.card_Ioc]
  have hDeviation : |∑ j ∈ R, (f m - f j)| ≤ (n : ℝ) * (K * n) := by
    calc
      _ ≤ ∑ j ∈ R, |f m - f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ R, K * n := Finset.sum_le_sum fun j hj =>
        (hLip m hm j (hR j hj).1).trans (mul_le_mul_of_nonneg_left (hR j hj).2 hK)
      _ = _ := by simp [hcard, nsmul_eq_mul]
  have hid : (n : ℝ) * f m = (∑ j ∈ R, (f m - f j)) + ∑ j ∈ R, f j := by
    simp [Finset.sum_sub_distrib, hcard, nsmul_eq_mul]
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbnd : (n : ℝ) * |f m| ≤ (n : ℝ) * (K * n) + 2 * E := by
    rw [← show |(n : ℝ) * f m| = (n : ℝ) * |f m| by rw [abs_mul, abs_of_pos hp], hid]
    exact (abs_add_le _ _).trans (add_le_add hDeviation hSum)
  apply (mul_le_mul_iff_right₀ hp).mp
  convert hbnd using 1
  field_simp
  ring

/-- P0069 pages 51 and 53. Two Lipschitz profiles of the same sieve weight
that approximate every prefix to logarithmic precision agree uniformly on J
up to any positive tolerance for sufficiently large x. -/
theorem upper_raw_profiles_agree {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {D D' : ℝ → ℕ → ℝ} {K K' : ℝ}
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |D x m - D' x m| ≤ η := by
  intro η hη
  obtain ⟨C₁, h₁⟩ := hPre 2 (by norm_num)
  obtain ⟨C₂, h₂⟩ := hPre' 2 (by norm_num)
  let C := |C₁| + |C₂|
  let H := |K| + |K'|
  let δ := min (1 / 4 : ℝ) (η / (2 * (H + 1)))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₄ : δ ≤ 1 / 4 := min_le_left _ _
  have hδH : H * δ ≤ η / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (H + 1))).mp (min_le_right _ _ : δ ≤ _)
    nlinarith
  let T := max 1 (8 * C / (η * δ))
  let X := max (max C₁ C₂) (max ((2 / δ) ^ 2) (Real.exp T))
  refine ⟨X, fun x hx m hm => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  have hxexp : Real.exp T ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxexp
  have hLT : T ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLT
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hx₁ : 1 ≤ x := (by simp : (1 : ℝ) ≤ Real.exp 1).trans
    ((Real.exp_le_exp.mpr (le_max_left _ _ : (1 : ℝ) ≤ T)).trans hxexp)
  have hY : 2 / δ ≤ Y := Decomp514a.shortY_ge_of_sq_le hε hx₁
    (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hYpos : 0 < Y := (by positivity : 0 < 2 / δ).trans_le hY
  have hδY := (div_le_iff₀ hδ).mp hY
  have hlogY : Real.log Y = (11 / 20 + ε) * L := Real.log_rpow hxpos _
  have hLy : 0 < Real.log Y := by rw [hlogY]; positivity
  have hLyL : Real.log Y ≤ L := by
    rw [hlogY]
    exact mul_le_of_le_one_left hL.le (by linarith)
  let a := ⌊Y⌋₊
  let b := ⌊2*Y⌋₊
  let n := ⌊δ*Y⌋₊
  have hnY : (n : ℝ) ≤ δ * Y := Nat.floor_le (by positivity)
  have hyn : δ * Y / 2 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one (δ*Y)
    dsimp only [n]
    nlinarith
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < δ * Y / 2).trans_le hyn
  have hn : 0 < n := by exact_mod_cast hnpos
  have hab : a + n ≤ b := by
    have ha : (a : ℝ) ≤ Y := Nat.floor_le hYpos.le
    have hb := Nat.lt_floor_add_one (2*Y)
    have hh : δ * Y ≤ Y / 4 := by nlinarith
    have hb' : 2*Y < (b : ℝ) + 1 := hb
    exact_mod_cast (show (a : ℝ) + n ≤ b by linarith)
  let f : ℕ → ℝ := fun j => D x j - D' x j
  have hfLip : ∀ i ∈ Finset.Ioc a b, ∀ j ∈ Finset.Ioc a b,
      |f i - f j| ≤ (H / Y) * |(i : ℝ) - j| := by
    intro i hi j hj
    have he : f i - f j = (D x i - D x j) - (D' x i - D' x j) := by dsimp [f]; ring
    rw [he]
    calc
      _ ≤ |D x i - D x j| + |D' x i - D' x j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (D x i - D x j) 0 (D' x i - D' x j)
      _ ≤ K * |(i : ℝ) - j| / Y + K' * |(i : ℝ) - j| / Y :=
        add_le_add (hLip x i hi j hj) (hLip' x i hi j hj)
      _ ≤ |K| * |(i : ℝ) - j| / Y + |K'| * |(i : ℝ) - j| / Y := by
        gcongr <;> exact le_abs_self _
      _ = _ := by dsimp only [H]; ring
  have hfx (t : ℕ) (ht : t ≤ b) : |∑ j ∈ Finset.Ioc a t, f j| ≤ C * Y / L := by
    have ht' : (t : ℝ) ≤ 2 * Y := (by exact_mod_cast ht : (t : ℝ) ≤ b).trans
      (Nat.floor_le (by positivity))
    have hfilt : (rightInterval ε x).filter (fun j : ℕ => (j : ℝ) ≤ (t : ℝ)) =
        Finset.Ioc a t := by
      rw [Decomp514a.rightInterval_filter_eq ε x t (Nat.cast_nonneg _), Nat.floor_natCast, min_eq_right ht]
    have hC₁ : C₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hC₂ : C₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hP₁ := h₁ x hC₁ t ht'
    have hP₂ := h₂ x hC₂ t ht'
    rw [hfilt] at hP₁ hP₂
    let p := fun j => upperRawWeight ε Y j - D x j / Real.log Y
    let p' := fun j => upperRawWeight ε Y j - D' x j / Real.log Y
    have he : ∑ j ∈ Finset.Ioc a t, f j =
        Real.log Y * ((∑ j ∈ Finset.Ioc a t, p' j) - ∑ j ∈ Finset.Ioc a t, p j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f, p, p']
      field_simp
      ring
    have htotal : |(∑ j ∈ Finset.Ioc a t, p' j) - ∑ j ∈ Finset.Ioc a t, p j| ≤
        C * Y * L ^ (-2 : ℝ) := by
      calc
        _ ≤ |∑ j ∈ Finset.Ioc a t, p' j| + |∑ j ∈ Finset.Ioc a t, p j| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (∑ j ∈ Finset.Ioc a t, p' j) 0 (∑ j ∈ Finset.Ioc a t, p j)
        _ ≤ C₂ * Y * L ^ (-2 : ℝ) + C₁ * Y * L ^ (-2 : ℝ) := add_le_add hP₂ hP₁
        _ ≤ |C₂| * Y * L ^ (-2 : ℝ) + |C₁| * Y * L ^ (-2 : ℝ) := by
          gcongr <;> exact le_abs_self _
        _ = _ := by dsimp only [C]; ring
    rw [he, abs_mul, abs_of_pos hLy]
    calc
      _ ≤ Real.log Y * (C * Y * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left htotal hLy.le
      _ ≤ L * (C * Y * L ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right hLyL (by positivity)
      _ = _ := by
        rw [Real.rpow_neg hL.le, Real.rpow_two]
        field_simp
  have hpoint := upper_prefix_lipschitz_pointwise hn hab (by positivity : 0 ≤ H / Y) hfLip hfx hm
  have hsmall : 2 * (C * Y / L) / (n : ℝ) ≤ η / 2 := by
    have hLc : 8 * C ≤ L * (η * δ) :=
      (div_le_iff₀ (by positivity : 0 < η * δ)).mp ((le_max_right _ _).trans hLT)
    have hu : 2 * (C * Y / L) ≤ η / 2 * (δ * Y / 2) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hL).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hLc hYpos.le]
    exact (div_le_iff₀ hnpos).mpr (hu.trans (mul_le_mul_of_nonneg_left hyn (by positivity)))
  have hwidth : H / Y * (n : ℝ) ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left hnY (by positivity : 0 ≤ H / Y)).trans ?_
    convert hδH using 1
    field_simp
  exact hpoint.trans (by linarith)

/-- LEAF: P0069 page 53, the display for v1, with 5.17 on page 51 read for b1. Any profile `D`
that is Lipschitz with constant `K / Y` on J and matches the prefix sums of the raw weight up to
`O(Y L^-A)` is, uniformly on J and for large x, at most v1 = w(1/c4)/c4 plus the integral over E,
plus any `eta > 0`. The four term identity turns b1 into psi(m, Y^c4) plus the deleted part of k,
and the Buchstab integrals give their masses on subintervals of J of length a small multiple of Y;
the Lipschitz bound turns the mass statement into a pointwise one. HARD. -/
theorem upslack_density_limit_upper
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D : ℝ → ℕ → ℝ} {K : ℝ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε + η := by
  obtain ⟨D', c, K', hc, hcD', hLip', hcap', hPre'⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  intro η hη
  obtain ⟨X₁, h₁⟩ := hcap' (η / 2) (by positivity)
  obtain ⟨X₂, h₂⟩ :=
    upper_raw_profiles_agree hε hε8 hDLip hLip' hDpre hPre' (η / 2) (by positivity)
  refine ⟨max X₁ X₂, fun x hx m hm => ?_⟩
  have hh₁ := h₁ x ((le_max_left _ _).trans hx) m hm
  have hh₂ := (abs_le.mp (h₂ x ((le_max_right _ _).trans hx) m hm)).2
  linarith

/-- LEAF: P0069 page 53, the four term identity with the deletion of nonnegative terms of k: the
raw weight b1 is at least psi(m, Y^c4), so at least the indicator of the primes in J. Hence any
profile `D` that is Lipschitz with constant `K / Y` on J and matches the prefix sums of the raw
weight up to `O(Y L^-A)` is, for large x and uniformly on J, at least a positive constant, by the
prime number theorem on subintervals of J of length a small multiple of Y. MEDIUM. -/
theorem upslack_density_limit_lower
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D : ℝ → ℕ → ℝ} {K : ℝ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ (c X : ℝ), 0 < c ∧ ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, c ≤ D x m := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  obtain ⟨D', c, K', hc, hcD', hLip', hcap', hPre'⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  obtain ⟨X, hX⟩ :=
    upper_raw_profiles_agree hε hε8 hDLip hLip' hDpre hPre' (c / 2) (by positivity)
  refine ⟨c / 2, X, by positivity, fun x hx m hm => ?_⟩
  have h := (abs_le.mp (hX x hx m hm)).1
  linarith [hcD' x m]

/-- P0069 page 53, the four term display read for local densities: the profiles of g, h, j and
the kept part of k combine, with the signs of b1 = g - h + j - kept, to a Lipschitz profile that
matches the prefix sums of the raw weight. PROVED from the four term leaves. -/
theorem upslack_density_raw_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨Dg, Kg, hLg, hPg⟩ := upslack_density_term_g hε hε8
  obtain ⟨Dh, Kh, hLh, hPh⟩ := upslack_density_term_h hε hε8
  obtain ⟨Dj, Kj, hLj, hPj⟩ := upslack_density_term_j hε hε8
  obtain ⟨Dk, Kk, hLk, hPk⟩ := upslack_density_term_kept hε hε8
  refine ⟨fun x m => Dg x m - Dh x m + Dj x m - Dk x m, Kg + Kh + Kj + Kk, ?_, ?_⟩
  · intro x m hm m' hm'
    have h1 := hLg x m hm m' hm'
    have h2 := hLh x m hm m' hm'
    have h3 := hLj x m hm m' hm'
    have h4 := hLk x m hm m' hm'
    have e : (Kg + Kh + Kj + Kk) * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) =
        Kg * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) + Kh * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) +
        Kj * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) + Kk * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
      ring
    rw [e]
    have e2 : Dg x m - Dh x m + Dj x m - Dk x m - (Dg x m' - Dh x m' + Dj x m' - Dk x m') =
        (Dg x m - Dg x m') - (Dh x m - Dh x m') + (Dj x m - Dj x m') - (Dk x m - Dk x m') := by
      ring
    rw [e2]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · intro A hA
    obtain ⟨Cg, hg⟩ := hPg A hA
    obtain ⟨Ch, hh⟩ := hPh A hA
    obtain ⟨Cj, hj⟩ := hPj A hA
    obtain ⟨Ck, hk⟩ := hPk A hA
    set M := max (max (max Cg Ch) (max Cj Ck)) (max 1 (Cg + Ch + Cj + Ck)) with hM
    have hMg : Cg ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMh : Ch ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMj : Cj ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hMk : Ck ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMs : Cg + Ch + Cj + Ck ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨M, fun x hx t ht => ?_⟩
    have hx1 : 1 ≤ x := le_trans hM1 hx
    have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    have b1 := hg x (le_trans hMg hx) t ht
    have b2 := hh x (le_trans hMh hx) t ht
    have b3 := hj x (le_trans hMj hx) t ht
    have b4 := hk x (le_trans hMk hx) t ht
    have es : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          (Dg x m - Dh x m + Dj x m - Dk x m) / Real.log (x ^ (11 / 20 + ε)))) =
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperG ε (x ^ (11 / 20 + ε)) m - Dg x m / Real.log (x ^ (11 / 20 + ε)))) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperH ε (x ^ (11 / 20 + ε)) m - Dh x m / Real.log (x ^ (11 / 20 + ε)))) +
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - Dj x m / Real.log (x ^ (11 / 20 + ε)))) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - Dk x m / Real.log (x ^ (11 / 20 + ε)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold upperRawWeight
      ring
    rw [es]
    have k := mul_le_mul_of_nonneg_right hMs hR
    have e : ∀ c' : ℝ, c' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := fun c' => by ring
    rw [e] at b1 b2 b3 b4 ⊢
    rw [abs_le] at b1 b2 b3 b4 ⊢
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The unit `upslack_raw_local_density` of Prep1121UpslackRoute, verbatim, from the six leaves
above. Take the combined profile of `upslack_density_raw_profile`, get the positive constant `c`
and the threshold `X0` from the lower limit leaf, and reset the profile to `c` wherever
`x < X0` or `m` is outside J; the Lipschitz bound, the upper limit and the prefix sums are not
disturbed, and `c <= D` now holds for every x and m. The unit declaration is not used. -/
theorem upslack_raw_local_density_of_term_leaves
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c ∧ (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D, K, hLip, hPre⟩ := upslack_density_raw_profile hε hε8
  obtain ⟨c, X0, hc, hlow⟩ := upslack_density_limit_lower hε hε8 hLip hPre
  have hup := upslack_density_limit_upper hω hz hε hε8 hLip hPre
  have hD' : ∀ x : ℝ, X0 ≤ x → ∀ m ∈ rightInterval ε x,
      (if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c) = D x m := by
    intro x hx m hm
    rw [if_pos ⟨hx, hm⟩]
  refine ⟨fun x m => if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c, c, K, hc, ?_, ?_, ?_, ?_⟩
  · intro x m
    dsimp only
    split_ifs with h
    · exact hlow x h.1 m h.2
    · exact le_rfl
  · intro x m hm m' hm'
    dsimp only
    by_cases hx : X0 ≤ x
    · rw [hD' x hx m hm, hD' x hx m' hm']
      exact hLip x m hm m' hm'
    · rw [if_neg (fun h => hx h.1), if_neg (fun h => hx h.1), sub_self, abs_zero]
      have h0 := hLip x m hm m' hm'
      exact le_trans (abs_nonneg _) h0
  · intro η hη
    obtain ⟨X, hX⟩ := hup η hη
    refine ⟨max X X0, fun x hx m hm => ?_⟩
    dsimp only
    rw [hD' x (le_trans (le_max_right _ _) hx) m hm]
    exact hX x (le_trans (le_max_left _ _) hx) m hm
  · intro A hA
    obtain ⟨C, hC⟩ := hPre A hA
    refine ⟨max (max C X0) 1, fun x hx t ht => ?_⟩
    have hx0 : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    have es : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          (if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c) /
            Real.log (x ^ (11 / 20 + ε)))) =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hD' x hx0 m (Finset.mem_filter.mp hm).1]
    dsimp only
    rw [es]
    refine le_trans (hC x hxC t ht) ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hR

end LeanLab.BHP1997.DecompC165d
