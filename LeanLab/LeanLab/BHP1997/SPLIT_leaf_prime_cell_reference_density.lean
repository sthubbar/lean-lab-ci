/-
Split of the prime cell reference density leaf in
`LeanLab.BHP1997.SPLIT_P02_buchstab`. The cell count is split by its number of prime
coordinates and by the principal or nonprincipal character. The zero-coordinate case is
proved directly. The one-prime case uses the left limit of each affine row. The nonprincipal
case in higher dimension uses the final prime as the window variable. The principal case in
higher dimension remains open. The assembly combines the
two character bounds by taking the maximum of their constants and uses that the density
factor of a nonprincipal character is zero.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab
import LeanLab.BHP1997.T131C7Nonprincipal866

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- P0069 page 33, the one-prime affine cell. Its rows stabilize from below
at exponent one. The single possible endpoint error is absorbed by the reference
interval on page 24. -/
theorem primeCellCount_dim_one_referenceDensity (δ : ℝ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount 1 δ rows) := by
  classical
  let Stable (P : ℝ → Prop) :=
    ∃ η : ℝ, 0 < η ∧ ∃ R : Prop, ∀ u : ℝ, 1 - η < u → u < 1 → (P u ↔ R)
  let RowOk (row : (Fin 1 → ℝ) × ℝ × Bool) (u : ℝ) :=
    if row.2.2 then row.1 0 * u < row.2.1 else row.1 0 * u ≤ row.2.1
  let RowsOk (rs : List ((Fin 1 → ℝ) × ℝ × Bool)) (u : ℝ) :=
    ∀ row ∈ rs, RowOk row u
  have hrow (a b : ℝ) (strict : Bool) :
      Stable (fun u => if strict then a * u < b else a * u ≤ b) := by
    by_cases hab : a = b
    · subst b
      rcases lt_trichotomy a 0 with hneg | rfl | hpos
      · refine ⟨1, zero_lt_one, False, fun u _ hu => ?_⟩
        have h := mul_lt_mul_of_neg_left hu hneg
        rw [mul_one] at h
        cases strict <;> simp [not_le_of_gt h, not_lt_of_ge h.le]
      · refine ⟨1, zero_lt_one, if strict then False else True, fun _ _ _ => ?_⟩
        cases strict <;> simp
      · refine ⟨1, zero_lt_one, True, fun u _ hu => ?_⟩
        have h := mul_lt_mul_of_pos_left hu hpos
        rw [mul_one] at h
        cases strict <;> simp [h, h.le]
    · have hc : ContinuousAt (fun u : ℝ => a * u) 1 := by fun_prop
      obtain ⟨η, hη, hnear⟩ := (Metric.continuousAt_iff.mp hc) |a - b|
        (abs_pos.mpr (sub_ne_zero.mpr hab))
      refine ⟨η, hη, a < b, fun u hlo hhi => ?_⟩
      have hu : dist u (1 : ℝ) < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hhi)]
        linarith
      have hdist : |a * u - a| < |a - b| := by
        simpa only [Real.dist_eq, mul_one] using hnear hu
      rcases lt_or_gt_of_ne hab with hab' | hab'
      · rw [abs_of_neg (sub_neg.mpr hab')] at hdist
        have hlt : a * u < b := by linarith [(abs_lt.mp hdist).2]
        cases strict <;> simp [hab', hlt, hlt.le]
      · rw [abs_of_pos (sub_pos.mpr hab')] at hdist
        have hgt : b < a * u := by linarith [(abs_lt.mp hdist).1]
        cases strict <;> simp [not_lt_of_ge hab'.le, not_lt_of_ge hgt.le, not_le_of_gt hgt]
  have hrows (rs : List ((Fin 1 → ℝ) × ℝ × Bool)) : Stable (RowsOk rs) := by
    induction rs with
    | nil =>
        exact ⟨1, zero_lt_one, True, by simp [RowsOk]⟩
    | cons row rest ih =>
        obtain ⟨η, hη, P, hP⟩ := hrow (row.1 0) row.2.1 row.2.2
        obtain ⟨ζ, hζ, Q, hQ⟩ := ih
        refine ⟨min η ζ, lt_min hη hζ, P ∧ Q, fun u hlo hhi => ?_⟩
        have hηu : 1 - η < u := by linarith [min_le_left η ζ]
        have hζu : 1 - ζ < u := by linarith [min_le_right η ζ]
        have he : RowsOk (row :: rest) u ↔ RowOk row u ∧ RowsOk rest u := by
          constructor
          · intro hh
            exact ⟨hh row List.mem_cons_self, fun r hr => hh r (List.mem_cons_of_mem _ hr)⟩
          · rintro ⟨hhead, htail⟩ r hr
            rcases List.mem_cons.mp hr with he | hr
            · subst r
              exact hhead
            · exact htail _ hr
        exact he.trans (and_congr (hP u hηu hhi) (hQ u hζu hhi))
  have hmin : Stable (fun u => δ ≤ u) := by
    simpa only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_le_neg_iff] using hrow (-1) (-δ) false
  obtain ⟨η, hη, P, hP⟩ := hmin
  obtain ⟨ζ, hζ, Q, hQ⟩ := hrows rows
  let v : ℝ := if P ∧ Q then 1 else 0
  let a : ℝ → ℕ → ℝ := fun _ k => if P ∧ Q then primeWeight k else 0
  have ha : ReferenceDensity v a := by
    by_cases h : P ∧ Q
    · simpa [v, a, h] using prime_density_I1
    · simpa [v, a, h] using reference_density_zero

  have hcount (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
      primeCellCount 1 δ rows x k =
        if k.Prime ∧ δ ≤ Real.log k / Real.log x ∧ RowsOk rows (Real.log k / Real.log x)
        then 1 else 0 := by
    let p₀ : Fin 1 → ℕ := fun _ => k
    let Good := k.Prime ∧ δ ≤ Real.log k / Real.log x ∧ RowsOk rows (Real.log k / Real.log x)
    let T := (Fintype.piFinset fun _ : Fin 1 => k.divisors).filter
      (fun p : Fin 1 → ℕ =>
        (∏ i, p i) = k ∧ (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
          ∀ row ∈ rows, let u := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
                         if row.2.2 then u < row.2.1 else u ≤ row.2.1)
    have hmem (p : Fin 1 → ℕ) : p ∈ T ↔ p = p₀ ∧ Good := by
      simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Fin.prod_univ_one,
        Fin.forall_fin_one, Fin.sum_univ_one]
      constructor
      · rintro ⟨_, hk0, hpr, hrows⟩
        have he : p = p₀ := funext fun i => by fin_cases i; exact hk0
        subst p
        exact ⟨rfl, hpr.1, hpr.2, hrows⟩
      · rintro ⟨rfl, hpr, hδ, hrows⟩
        exact ⟨Nat.mem_divisors_self k hk, rfl, ⟨hpr, hδ⟩, hrows⟩
    change (T.card : ℝ) = if Good then 1 else 0
    by_cases hg : Good
    · have he : T = {p₀} := by ext p; simp [hmem, hg]
      simp [he, hg]
    · have he : T = ∅ := by ext p; simp [hmem, hg]
      simp [he, hg]
  refine ⟨v, by by_cases h : P ∧ Q <;> simp [v, h], Decomp528a.referenceDensity_of_error ha ?_⟩
  intro A hA
  refine ⟨1, ?_⟩
  apply eventually_atTop.mp
  have hmin0 : 0 < min η ζ := lt_min hη hζ
  have hxlarge : ∀ᶠ x : ℝ in atTop, Real.log 2 / min η ζ < Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop _)
  have hsize := Decomp528g.referenceWidth_absorbs_power_log (ρ := 0) (by norm_num) 0 A 1
  filter_upwards [eventually_ge_atTop (3 : ℝ), hxlarge, hsize] with x hx hbig hsize
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  let U := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  have hcoeff {k : ℕ} (hk : k ∈ U) (hki : k ≠ ⌊x⌋₊) : a x k = primeCellCount 1 δ rows x k := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    have hk0 : k ≠ 0 := by omega
    have hkl : x / 2 < (k : ℝ) := by
      have hleft := (Nat.floor_lt' hk0).mp hlo
      linarith [referenceWidth_lt_half_x hx]
    have hku : (k : ℝ) < x := by
      have hstrict : k < ⌊x⌋₊ := lt_of_le_of_ne hhi hki
      exact (Nat.cast_lt.mpr hstrict).trans_le (Nat.floor_le hx0.le)
    have hlower : 1 - min η ζ < Real.log k / Real.log x := by
      have hlogl : Real.log x - Real.log 2 < Real.log k := by
        rw [← Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.log_lt_log (by positivity) hkl
      exact (lt_div_iff₀ hlog).mpr (by
        nlinarith [(div_lt_iff₀ hmin0).mp hbig])
    have hupper : Real.log k / Real.log x < 1 :=
      (div_lt_iff₀ hlog).mpr (by simpa using Real.log_lt_log (by linarith : (0 : ℝ) < k) hku)
    have hηu : 1 - η < Real.log k / Real.log x := by linarith [min_le_left η ζ]
    have hζu : 1 - ζ < Real.log k / Real.log x := by linarith [min_le_right η ζ]
    have hδu : δ ≤ Real.log k / Real.log x ↔ P := hP _ hηu hupper
    rw [hcount x hk0]
    by_cases hv : P ∧ Q <;> by_cases hp : k.Prime <;>
      simp [a, primeWeight, hδu, hQ _ hζu hupper, hv, hp]
  have hsum : (∑ k ∈ U, |a x k - primeCellCount 1 δ rows x k|) ≤ 1 := by
    calc
      _ ≤ ∑ k ∈ U, if k = ⌊x⌋₊ then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hki : k = ⌊x⌋₊
        · have hk0 : k ≠ 0 := by
            have hklo := (Finset.mem_Ioc.mp hk).1
            omega
          rw [hcount x hk0, ite_eq_left hki]
          simp only [a, primeWeight]
          split_ifs <;> norm_num
        · simp [hki, hcoeff hk hki]
      _ ≤ 1 := by
        by_cases ht : ⌊x⌋₊ ∈ U <;> simp [ht]
  refine hsum.trans ?_
  simpa using hsize

/-- LEAF: Step 1 of 4, the principal character bound in one prime coordinate. For a fixed
positive minimum exponent and finitely many affine row constraints on one prime, there is
a nonnegative density such that the normalized average of the one-prime cell count at the
principal character differs from that density over log x by at most a constant times any
negative power of log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount 1 δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨v, hv, hDensity⟩ := primeCellCount_dim_one_referenceDensity δ rows
  refine ⟨v, hv, fun A hA => ?_⟩
  obtain ⟨C, X, hCX⟩ := hDensity A hA
  exact ⟨C, X, fun x hx q hq hqx χ _ => hCX x hx q hq hqx χ⟩

/-- LEAF: Step 2 of 4, the nonprincipal character bound in one prime coordinate. For a
fixed positive minimum exponent and finitely many affine row constraints on one prime,
the normalized average of the one-prime cell count at every nonprincipal character is at
most a constant times any negative power of log x, uniformly over moduli at most a power
of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount 1 δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  obtain ⟨v, _, hDensity⟩ := primeCellCount_dim_one_referenceDensity δ rows
  intro A hA
  obtain ⟨C, X, hCX⟩ := hDensity A hA
  refine ⟨C, X, fun x hx q hq hqx χ hχ => ?_⟩
  have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
  simpa [hd] using hCX x hx q hq hqx χ

/-- P0069 page 33, the principal character in an affine prime cell.
Every prime factor eventually exceeds the modulus. The principal reference
average then agrees exactly with the average at modulus one. -/
theorem primeCellCount_principal_referenceAverage (r : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ 1) := by
  have hs := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hs.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨X, fun x hx q hq hqx => ?_⟩
  obtain ⟨hsmall, hx1⟩ := hX x hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog := Real.log_pos hx1
  have hxpow : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 _
  have hscale : Real.log x ^ A ≤ (1 / 2 : ℝ) * x ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg hxpow.le] using hsmall
  have hcut : (q : ℝ) < x ^ δ := by linarith [hqx.trans hscale]
  unfold referenceAverage
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : primeCellCount r δ rows x k = 0
  · simp [hk]
  · have hq1 : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    have hχ : (1 : DirichletCharacter ℂ q) (k : ZMod q) = 1 := by
      unfold primeCellCount at hk
      norm_cast at hk
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
      obtain ⟨_, hprod, hprime, _⟩ := Finset.mem_filter.mp hp
      have hpi (i : Fin r) : (1 : DirichletCharacter ℂ q) (p i : ZMod q) = 1 := by
        obtain ⟨hi, hδi⟩ := hprime i
        have hi0 : 0 < (p i : ℝ) := by exact_mod_cast hi.pos
        have hbound : x ^ δ ≤ (p i : ℝ) := by
          rw [Real.rpow_def_of_pos hx0, ← Real.exp_log hi0]
          apply Real.exp_le_exp.mpr
          simpa only [mul_comm] using (le_div_iff₀ hlog).mp hδi
        have hqpi : q < p i := by exact_mod_cast hcut.trans_le hbound
        exact MulChar.one_apply (ZMod.isUnit_prime_of_not_dvd hi
          (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans_le hq) hqpi))
      rw [← hprod, Nat.cast_prod, map_prod]
      simp [hpi]
    simp [hχ, hq1]

/-- LEAF: Step 3 of 4, the principal character bound in at least two prime coordinates.
For at least two prime coordinates, a fixed positive minimum exponent and finitely many
affine row constraints, there is a nonnegative density such that the normalized average
of the multi-prime cell count at the principal character differs from that density over
log x by at most a constant times any negative power of log x, uniformly over moduli at
most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 4 of 4, the nonprincipal character bound in at least two prime
coordinates. For at least two prime coordinates, a fixed positive minimum exponent and
finitely many affine row constraints, the normalized average of the multi-prime cell
count at every nonprincipal character is at most a constant times any negative power of
log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  intro A hA
  obtain ⟨C, X, _, hCX⟩ := T131C7Nonprincipal866.nonprincipal_prime_window_sum_saving
    (ι := Fin d → ℕ) (a := δ / 2) (by positivity) hA ((d : ℝ) + 1)
  obtain ⟨Xδ, hXδ⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).eventually_ge_atTop 2).and
      (Real.tendsto_log_atTop.eventually_ge_atTop (2 ^ d : ℝ)))
  refine ⟨C, max (max X Xδ) 3, fun x hx q hq hqx χ hχ => ?_⟩
  have hX : X ≤ x := (le_max_left X Xδ).trans ((le_max_left _ _).trans hx)
  have hxδ : Xδ ≤ x := (le_max_right X Xδ).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have ⟨hLarge, hLogPow⟩ := hXδ x hxδ
  let L := ⌊x - referenceWidth x⌋₊
  let U := ⌊x⌋₊
  let beta (n : ℕ) := Real.log (n : ℝ) / Real.log x
  let RowOk (row : (Fin (d + 1) → ℝ) × ℝ × Bool) (p : Fin (d + 1) → ℕ) :=
    if row.2.2 then (∑ i, row.1 i * beta (p i)) < row.2.1
    else (∑ i, row.1 i * beta (p i)) ≤ row.2.1
  let P (a : Fin d → ℕ) := ∏ i, a i
  let R := (Fintype.piFinset fun _ : Fin d => Finset.Icc 1 U).filter
    (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
  let W (a : Fin d → ℕ) := (Finset.Ioc (L / P a) (U / P a)).filter
    (fun p => δ ≤ beta p ∧ ∀ row ∈ rows, RowOk row (Fin.lastCases p a))
  let T (k : ℕ) := (Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter
    (fun p => (∏ i, p i) = k ∧ (∀ i, (p i).Prime ∧ δ ≤ beta (p i)) ∧
      ∀ row ∈ rows, RowOk row p)
  have hprod (p : Fin (d + 1) → ℕ) :
      ∏ i, p i = (∏ i : Fin d, p i.castSucc) * p (Fin.last d) := by
    rw [Fin.prod_univ_castSucc]
  have hlast (p : Fin (d + 1) → ℕ) :
      Fin.lastCases (p (Fin.last d)) (fun i => p i.castSucc) = p := by
    funext i
    refine Fin.lastCases (motive := fun j => _ = p j) ?_ (fun j => ?_) i
    · simp
    · simp
  have hSum :
      (∑ k ∈ Finset.Ioc L U, (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q)) =
      ∑ a ∈ R, χ ((P a : ℕ) : ZMod q) *
        ∑ p ∈ (W a).filter Nat.Prime, χ (p : ZMod q) := by
    calc
      _ = ∑ k ∈ Finset.Ioc L U, ∑ _p ∈ T k, χ (k : ZMod q) := by
        apply Finset.sum_congr rfl
        intro k _
        change (((T k).card : ℝ) : ℂ) * χ (k : ZMod q) = _
        simp [nsmul_eq_mul]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        let f : (Σ _ : ℕ, Fin (d + 1) → ℕ) → (Σ _ : Fin d → ℕ, ℕ) :=
          fun z => ⟨fun i => z.2 i.castSucc, z.2 (Fin.last d)⟩
        let g : (Σ _ : Fin d → ℕ, ℕ) → (Σ _ : ℕ, Fin (d + 1) → ℕ) :=
          fun z => ⟨P z.1 * z.2, Fin.lastCases z.2 z.1⟩
        refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
        · rintro ⟨k, p⟩ hk
          obtain ⟨hLU, hp⟩ := Finset.mem_sigma.mp hk
          change p ∈ T k at hp
          obtain ⟨hdiv, hpk, hprime, hrows⟩ := Finset.mem_filter.mp hp
          obtain ⟨hL, hU⟩ := Finset.mem_Ioc.mp hLU
          have hPpos : 0 < ∏ i : Fin d, p i.castSucc :=
            Finset.prod_pos fun i _ => (hprime i.castSucc).1.pos
          have hkp := hpk.symm.trans (hprod p)
          apply Finset.mem_sigma.mpr
          constructor
          · apply Finset.mem_filter.mpr
            refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr
              ⟨(hprime i.castSucc).1.pos, ?_⟩), fun i => hprime i.castSucc⟩
            have hdvd := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hdiv i.castSucc)
            exact (Nat.le_of_dvd ((Nat.zero_le L).trans_lt hL) hdvd).trans hU
          · change p (Fin.last d) ∈ (W (fun i => p i.castSucc)).filter Nat.Prime
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
              (hprime (Fin.last d)).2, ?_⟩, (hprime (Fin.last d)).1⟩
            · apply (Nat.div_lt_iff_lt_mul hPpos).mpr
              rw [mul_comm, ← hkp]
              exact hL
            · apply (Nat.le_div_iff_mul_le hPpos).mpr
              rw [mul_comm, ← hkp]
              exact hU
            · intro row hr
              simpa only [hlast] using hrows row hr
        · rintro ⟨a, p⟩ hp
          obtain ⟨ha, hpW⟩ := Finset.mem_sigma.mp hp
          change a ∈ R at ha
          change p ∈ (W a).filter Nat.Prime at hpW
          obtain ⟨_, haPrime⟩ := Finset.mem_filter.mp ha
          obtain ⟨hpW, hpPrime⟩ := Finset.mem_filter.mp hpW
          obtain ⟨hpRange, hpδ, hpRows⟩ := Finset.mem_filter.mp hpW
          obtain ⟨hpLo, hpHi⟩ := Finset.mem_Ioc.mp hpRange
          have hPpos : 0 < P a := Finset.prod_pos (fun i _ => (haPrime i).1.pos)
          have hL := (Nat.div_lt_iff_lt_mul hPpos).mp hpLo
          have hU := (Nat.le_div_iff_mul_le hPpos).mp hpHi
          let n : Fin (d + 1) → ℕ := Fin.lastCases p a
          have hn (i : Fin (d + 1)) : (n i).Prime ∧ δ ≤ beta (n i) := by
            refine Fin.lastCases (motive := fun j => (n j).Prime ∧ δ ≤ beta (n j)) ?_ (fun j => ?_) i
            · simpa only [n, Fin.lastCases_last] using And.intro hpPrime hpδ
            · simpa only [n, Fin.lastCases_castSucc] using haPrime j
          have hk : 0 < P a * p := Nat.mul_pos hPpos hpPrime.pos
          have hkEq : ∏ i, n i = P a * p := by
            rw [hprod]
            simp only [n, Fin.lastCases_castSucc, Fin.lastCases_last, P]
          apply Finset.mem_sigma.mpr
          constructor
          · change P a * p ∈ Finset.Ioc L U
            exact Finset.mem_Ioc.mpr ⟨by simpa only [Nat.mul_comm p (P a)] using hL,
              by simpa only [Nat.mul_comm p (P a)] using hU⟩
          · change n ∈ T (P a * p)
            refine Finset.mem_filter.mpr ⟨?_, hkEq, hn, hpRows⟩
            refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, hk.ne'⟩
            rw [← hkEq]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        · rintro ⟨k, p⟩ hkp
          have he := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkp).2).2.1
          change (⟨(∏ i : Fin d, p i.castSucc) * p (Fin.last d),
            Fin.lastCases (p (Fin.last d)) (fun i => p i.castSucc)⟩ : Σ _ : ℕ, Fin (d + 1) → ℕ) = ⟨k, p⟩
          rw [← hprod, he, hlast]
        · rintro ⟨a, p⟩ _
          change (⟨fun i : Fin d => Fin.lastCases p a i.castSucc,
            Fin.lastCases p a (Fin.last d)⟩ : Σ _ : Fin d → ℕ, ℕ) = ⟨a, p⟩
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · rintro ⟨k, p⟩ hkp
          have he := (Finset.mem_filter.mp (Finset.mem_sigma.mp hkp).2).2.1
          change χ (k : ZMod q) =
            χ ((∏ i : Fin d, p i.castSucc : ℕ) : ZMod q) * χ (p (Fin.last d) : ZMod q)
          rw [← map_mul, ← Nat.cast_mul, ← hprod, he]

  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hconv {a : Fin d → ℕ} {m n p : ℕ} (hm : m ∈ W a) (hn : n ∈ W a)
      (hmp : m ≤ p) (hpn : p ≤ n) : p ∈ W a := by
    obtain ⟨hmRange, hmδ, hmRows⟩ := Finset.mem_filter.mp hm
    obtain ⟨hnRange, _, hnRows⟩ := Finset.mem_filter.mp hn
    obtain ⟨hmLo, _⟩ := Finset.mem_Ioc.mp hmRange
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt hmLo
    have hp0 : 0 < p := hm0.trans_le hmp
    have hβmp : beta m ≤ beta p := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmp)) hlog.le
    have hβpn : beta p ≤ beta n := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hpn)) hlog.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨hmLo.trans_le hmp, hpn.trans (Finset.mem_Ioc.mp hnRange).2⟩, hmδ.trans hβmp, ?_⟩
    intro row hrow
    let tuple (s : ℕ) : Fin (d + 1) → ℕ := Fin.lastCases s a
    let B := ∑ i : Fin d, row.1 i.castSucc * beta (a i)
    let c := row.1 (Fin.last d)
    have hlin (s : ℕ) :
        (∑ i, row.1 i * beta (tuple s i)) = B + c * beta s := by
      rw [Fin.sum_univ_castSucc]
      simp only [tuple, B, c, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hrow_le {u : ℕ} (h : c * beta p ≤ c * beta u) (hu : RowOk row (Fin.lastCases u a)) :
        RowOk row (Fin.lastCases p a) := by
      have hh : B + c * beta p ≤ B + c * beta u := by linarith only [h]
      change RowOk row (tuple u) at hu
      change RowOk row (tuple p)
      by_cases hs : row.2.2 = true
      · simp only [RowOk, ite_eq_left hs, hlin] at hu ⊢
        exact hh.trans_lt hu
      · simp only [RowOk, ite_eq_right hs, hlin] at hu ⊢
        exact hh.trans hu
    rcases le_or_gt 0 c with hc | hc
    · exact hrow_le (mul_le_mul_of_nonneg_left hβpn hc) (hnRows row hrow)
    · exact hrow_le (mul_le_mul_of_nonpos_left hβmp hc.le) (hmRows row hrow)
  let lo (a : Fin d → ℕ) := if h : (W a).Nonempty then (W a).min' h - 1 else 1
  let hi (a : Fin d → ℕ) := if h : (W a).Nonempty then (W a).max' h else 0
  have hWindow (a : Fin d → ℕ) : W a = Finset.Ioc (lo a) (hi a) := by
    by_cases h : (W a).Nonempty
    · have hmin := Finset.min'_mem (W a) h
      have hmax := Finset.max'_mem (W a) h
      have hmin0 : 0 < (W a).min' h :=
        (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmin).1).1
      ext p
      simp only [lo, hi, dite_eq_left h, Finset.mem_Ioc]
      constructor
      · intro hp
        exact ⟨by have := Finset.min'_le _ _ hp; omega, Finset.le_max' _ _ hp⟩
      · rintro ⟨hlo, hhi⟩
        exact hconv hmin hmax (by omega) hhi
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [lo, hi, h]

  have hPpos {a : Fin d → ℕ} (ha : a ∈ R) : 0 < P a :=
    Finset.prod_pos fun i _ => ((Finset.mem_filter.mp ha).2 i).1.pos
  have hUpper {a : Fin d → ℕ} (ha : a ∈ R) : (hi a : ℝ) ≤ x / (P a : ℝ) := by
    by_cases h : (W a).Nonempty
    · have hmax := Finset.max'_mem (W a) h
      have hle : hi a ≤ U / P a := by
        simpa only [hi, dite_eq_left h] using (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmax).1).2
      have hmul : hi a * P a ≤ U := (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)
      exact (le_div_iff₀ (by exact_mod_cast hPpos ha)).mpr
        ((show (hi a : ℝ) * (P a : ℝ) ≤ U by exact_mod_cast hmul).trans (Nat.floor_le hx0.le))
    · simp only [hi, dite_eq_right h, Nat.cast_zero]
      positivity
  have hdata (a : Fin d → ℕ) (ha : a ∈ R) (hle : lo a ≤ hi a) :
      x ^ (δ / 2) ≤ (lo a : ℝ) ∧ (hi a : ℝ) ≤ x := by
    have hP1 : (1 : ℝ) ≤ P a := by exact_mod_cast hPpos ha
    refine ⟨?_, (hUpper ha).trans (div_le_self hx0.le hP1)⟩
    by_cases h : (W a).Nonempty
    · let m := (W a).min' h
      have hm := Finset.min'_mem (W a) h
      obtain ⟨hmRange, hmδ, _⟩ := Finset.mem_filter.mp hm
      have hm0 : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hmRange).1
      have hpow : x ^ δ ≤ (m : ℝ) := by
        rw [Real.rpow_def_of_pos hx0, ← Real.exp_log (by exact_mod_cast hm0 : 0 < (m : ℝ))]
        apply Real.exp_le_exp.mpr
        simpa only [mul_comm] using (le_div_iff₀ hlog).mp hmδ
      have hsq : (x ^ (δ / 2)) ^ 2 = x ^ δ := by
        rw [pow_two, ← Real.rpow_add hx0]
        congr 1
        ring
      have hminor : x ^ (δ / 2) + 1 ≤ x ^ δ := by
        rw [← hsq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hLarge)
          (show 0 ≤ x ^ (δ / 2) + 1 by positivity)]
      change x ^ (δ / 2) ≤ ((if h : (W a).Nonempty then (W a).min' h - 1 else 1 : ℕ) : ℝ)
      rw [dite_eq_left h, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      linarith [hminor.trans hpow]
    · simp [lo, hi, h] at hle
  have hLog1 : 1 ≤ Real.log x := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hLogPow
  have hrecip : ∑ a ∈ R, (∏ i, (a i : ℝ))⁻¹ ≤ (1 + Real.log x) ^ d := by
    have hUpos : 0 < U := Nat.floor_pos.mpr hx1.le
    have hlogU : Real.log (U : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hUpos) (Nat.floor_le hx0.le)
    have hh : (∑ n ∈ Finset.Icc 1 U, (n : ℝ)⁻¹) ≤ 1 + Real.log (U : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log U
    calc
      _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 U), (∏ i, (a i : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ n ∈ Finset.Icc 1 U, (n : ℝ)⁻¹) ^ d := by
        simp only [← Finset.prod_inv_distrib]
        rw [Finset.sum_prod_piFinset (Finset.Icc 1 U) (fun _ : Fin d => fun n : ℕ => (n : ℝ)⁻¹)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (hh.trans (add_le_add le_rfl hlogU)) d
  have hmass : (∑ a ∈ R, (hi a : ℝ)) ≤ x * Real.log x ^ ((d : ℝ) + 1) := by
    refine (Finset.sum_le_sum fun a ha => hUpper ha).trans ?_
    simp only [div_eq_mul_inv, ← Finset.mul_sum, P, Nat.cast_prod]
    refine mul_le_mul_of_nonneg_left (hrecip.trans ?_) hx0.le
    calc
      _ ≤ (2 * Real.log x) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow, Real.rpow_add hlog, Real.rpow_natCast, Real.rpow_one,
          mul_comm (Real.log x ^ d) (Real.log x)]
        exact mul_le_mul_of_nonneg_right hLogPow (by positivity)
  have h := hCX x hX q hq hqx χ hχ R lo hi
    (fun a => χ (P a : ZMod q)) (fun a _ => DirichletCharacter.norm_le_one χ _) hdata hmass
  have hw := referenceWidth_pos hx0
  rw [referenceAverage, hSum, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  rw [show (∑ a ∈ R, χ (P a : ZMod q) *
      ∑ p ∈ (W a).filter Nat.Prime, χ (p : ZMod q)) =
    ∑ a ∈ R, χ (P a : ZMod q) *
      ∑ p ∈ (Finset.Ioc (lo a) (hi a)).filter Nat.Prime, χ (p : ZMod q) by simp only [hWindow]]
  exact ((div_le_iff₀ hw).mpr (h.trans_eq (by ring)))

/-- A cell with no prime coordinates vanishes away from k equal to one. PROVED. -/
private theorem primeCellCount_zero_dim_zero
    {δ : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) (x : ℝ) {k : ℕ} (hk1 : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hcond
  rcases hcond with ⟨hprod, -, -⟩
  have h1 : (∏ i : Fin 0, p i) = 1 := by simp
  rw [h1] at hprod
  exact hk1 hprod.symm

/-- The zero-dimensional cell count has reference density zero. PROVED. -/
private theorem primeCellCount_dim_zero_referenceDensity
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount 0 δ rows) := by
  refine ⟨0, le_rfl, ?_⟩
  intro A hA
  refine ⟨0, 3, ?_⟩
  intro x hx q hq hqx χ
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q) = 0 := by
    intro k hk
    have hk1 : k ≠ 1 := by
      intro hk1
      have hk0 : k ≠ 0 := by omega
      have hlo := (Nat.floor_lt' hk0).mp (Finset.mem_Ioc.mp hk).1
      have hwh := referenceWidth_lt_half_x hx
      have hkreal : (k : ℝ) = 1 := by exact_mod_cast hk1
      linarith
    rw [primeCellCount_zero_dim_zero (δ := δ) rows x hk1]
    simp
  have hsum : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q)) = 0 :=
    Finset.sum_eq_zero hterm
  unfold referenceAverage
  rw [hsum]
  simp

/-- The principal and nonprincipal character bounds combine into the full reference
density estimate by taking the larger constant and using that the density factor of a
nonprincipal character is zero. PROVED. -/
private theorem referenceDensity_of_halves (r : ℕ) {δ : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprinc : ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A))
    (hnon : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  obtain ⟨v, hv0, hpb⟩ := hprinc
  refine ⟨v, hv0, ?_⟩
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := hpb A hA
  obtain ⟨Cn, Xn, hn⟩ := hnon A hA
  refine ⟨max Cp Cn, max (max Xp Xn) (Real.exp 1), ?_⟩
  intro x hx q hq hqx χ
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith only [h, hxe]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hrpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog (-A)
  have hxXp : Xp ≤ x :=
    le_trans (le_trans (le_max_left Xp Xn) (le_max_left _ _)) hx
  have hxXn : Xn ≤ x :=
    le_trans (le_trans (le_max_right Xp Xn) (le_max_left _ _)) hx
  by_cases hχ : χ = 1
  · have h := hp x hxXp q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hrpow)
  · have hdelta : Thm2.delta χ = 0 := by
      simp [Thm2.delta, hχ]
    have he : referenceAverage (primeCellCount r δ rows) x χ -
        Thm2.delta χ * v / Real.log x =
        referenceAverage (primeCellCount r δ rows) x χ := by
      rw [hdelta]
      simp
    rw [he]
    have h := hn x hxXn q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hrpow)

/-- The split statement: a prime cell count has a reference density. The cases are the
number of prime coordinates and the character. CONDITIONAL on the open
principal leaf with at least two prime coordinates. -/
theorem leaf_prime_cell_reference_density_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    exact primeCellCount_dim_zero_referenceDensity hδ rows
  · by_cases hr1 : r = 1
    · subst hr1
      exact referenceDensity_of_halves 1 rows
        (leaf_prime_cell_principal_dim_one hδ rows)
        (leaf_prime_cell_nonprincipal_dim_one hδ rows)
    · have hr2 : 2 ≤ r := by omega
      exact referenceDensity_of_halves r rows
        (leaf_prime_cell_principal_dim_ge_two r hr2 hδ rows)
        (leaf_prime_cell_nonprincipal_dim_ge_two r hr2 hδ rows)

end LeanLab.BHP1997.P02Buchstab
