/-
Decomposition of the inner prime count leaf `s219f_inner_prime_count` from
SPLIT_upper_deleted_prime_cofactor_prefix_count into smaller leaves.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The PNT
bound for the innermost prime p4 with p1, p2, p3 fixed. The conditions of s219fAdm in v are
monotone (or piecewise linear in 1/log m for the twelve groupings), so the admissible v form
at most K intervals inside (p3, t/(p1 p2 p3)]; each is counted by `hpnt`. The error is
relative to t/(p1 p2 p3), a summable form.

The full inner count uses a finite set of endpoints and disjoint open cells. Its
assembly is s219f_inner_prime_count_F9758. The four auxiliary interval statements remain open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- P0069 page 53, the region of the prime cofactor terms in real variables: with
m = u1 u2 u3 v, Y < m ≤ t at Y = x^(11/20 + ε), m^c1 ≤ u3 < u2 < u1 < m^c4, the exponent triple
log u_i / log m not covered by the twelve Lemma 33 groupings, and u3 < v. At primes this is the
condition under which m = p1 p2 p3 p4 contributes to the deleted prime cofactor triple sum. -/
def s219fAdm (ε x t u1 u2 u3 v : ℝ) : Prop :=
  x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
    (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
    u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
    ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
      (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧
    u3 < v

/-- P0069 page 53, "from the prime number theorem": the prime number theorem replacement for the
number of primes p4 with (u1, u2, u3, p4) in the region s219fAdm, the integral of 1 / log v over
the admissible v. -/
noncomputable def s219fInner (ε x t u1 u2 u3 : ℝ) : ℝ :=
  ∫ v in (2 : ℝ)..t, if s219fAdm ε x t u1 u2 u3 v then 1 / Real.log v else 0

/-- LEAF: For fixed p1, p2, p3 satisfying the static part of s219fAdm, the set of v
satisfying the full condition is a union of at most K intervals (K absolute). The
static conditions are: x^(11/20+ε) < p1*p2*p3*v ≤ t, (p1*p2*p3*v)^c1 ≤ p3, p3 < p2 < p1,
p1 < (p1*p2*p3*v)^c4, ¬upperPrimeCovered ε (log p1/log m) (log p2/log m) (log p3/log m) with m=p1*p2*p3*v,
and p3 < v. The only v-dependent conditions are the bounds on v itself. -/
theorem s219f_admissible_intervals {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    (∃ (K : ℕ) (intervals : List (ℝ × ℝ)),
      (∀ (iv : ℝ × ℝ), iv ∈ intervals → iv.1 ≤ iv.2) ∧
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) ∧
      intervals.length ≤ K) := by
  intro x t hx ht1 ht2 p1 p2 p3 hp1 hp2 hp3
  classical
  -- Attempt: take K to be the number of cells of a finite endpoint set and
  -- list the cells that contain an admissible witness. The sealed statement
  -- requires the cover for every real v, including endpoints, by left-open
  -- right-closed intervals. That representation is the remaining gap.
  refine ⟨1, [], ?_, ?_, ?_⟩
  · intro iv hiv
    cases hiv
  · intro v
    constructor
    · intro hadm
      -- An admissible v would need a covering interval; the empty list has none.
      sorry
    · intro hex
      obtain ⟨iv, hiv, _⟩ := hex
      cases hiv
  · simp

/-- LEAF: The cardinality of admissible primes p4 (with p4 ≠ p1, p4 ≠ p2) equals the
sum of prime counts over the admissible intervals, minus at most 2 for the excluded
primes p1 and p2 (if they fall in the intervals). -/
theorem s219f_prime_count_as_interval_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ∀ (intervals : List (ℝ × ℝ)),
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) →
      (∀ (iv : ℝ × ℝ), iv ∈ intervals → iv.1 ≤ iv.2) →
      ((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
        s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℝ) =
        (intervals.map (fun iv : ℝ × ℝ =>
          (((Finset.Ioc ⌊iv.1⌋₊ ⌊iv.2⌋₊).filter Nat.Prime).card : ℝ))).sum
        - (if (p1 : ℕ) ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)) then 1 else 0 : ℝ)
        - (if (p2 : ℕ) ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
          s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)) then 1 else 0 : ℝ) := by sorry

/-- LEAF: The integral s219fInner equals the sum of integrals of 1/log v over the
admissible intervals. -/
theorem s219f_inner_as_interval_integral {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ∀ (intervals : List (ℝ × ℝ)),
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) →
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
        (intervals.map (fun iv : ℝ × ℝ => ∫ w in iv.1..iv.2, 1 / Real.log w)).sum := by
  intro x t hx ht1 ht2 p1 p2 p3 hp1 hp2 hp3 intervals hcover
  unfold s219fInner
  -- Attempt: rewrite the integrand as the indicator of the admissible set,
  -- then identify that indicator with the sum of indicators of the given
  -- intervals. The rewrite needs disjoint well-ordered intervals inside (2, t].
  -- The cover hypothesis supplies neither disjointness nor iv.1 ≤ iv.2.
  have hpt : ∀ v : ℝ,
      (if s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v then 1 / Real.log v else 0) =
        if (∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) then 1 / Real.log v else 0 := by
    intro v
    by_cases hA : s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v
    · rw [ite_eq_left hA, ite_eq_left ((hcover v).mp hA)]
    · rw [ite_eq_right hA, ite_eq_right (mt (hcover v).mpr hA)]
  simp_rw [hpt]
  -- Remaining: the interval integral of the cover indicator equals the sum of
  -- the oriented interval integrals. Overlaps and reversed pairs break this.
  sorry

/-- LEAF: For each admissible interval (u, v], the PNT approximation error is bounded by
C * v * log(v)^(-A), and since v ≤ t/(p1 p2 p3) and log v ≥ c1 log Y, this is bounded by
C' * (t/(p1 p2 p3)) * log(x)^(-A). -/
theorem s219f_interval_pnt_error {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) :
    ∀ (A : ℝ), 0 < A → ∃ (C : ℝ), ∀ (x t : ℝ) (hx : 0 < x) (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)),
    ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
    ∀ (intervals : List (ℝ × ℝ)),
      (∀ (v : ℝ), s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v ↔
        ∃ iv ∈ intervals, iv.1 < v ∧ v ≤ iv.2) →
      ∀ (u v : ℝ), (u, v) ∈ intervals →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by sorry

/-! ### Generic helpers for the innermost prime count

The admissible set of the innermost variable `v` is cut out by finitely many half lines in `v`,
each coming from a linear inequality in `s = 1 / log (p1 p2 p3 v)`. The lemmas below set up the
translation of a single atom, and the cell decomposition of the real line by a finite set of
endpoints. -/

/-- The naturals in `(a, b]`, as a `Finset`, are `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
private lemma s219f_nat_Ioc_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} :
    n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ a < n ∧ (n : ℝ) ≤ b := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mp h1, le_trans (by exact_mod_cast h2) (Nat.floor_le hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mpr h1, Nat.le_floor h2⟩

/-- The atom `s ≤ r` with `r > 0`, where `s = 1 / log (M v)`, is the half line `exp(1/r)/M ≤ v`. -/
private lemma s219f_s_le_pos {M r v : ℝ} (hM : 0 < M) (hv : 1 < M * v) (hr : 0 < r) :
    1 / Real.log (M * v) ≤ r ↔ Real.exp (1 / r) / M ≤ v := by
  have hMv : 0 < M * v := by linarith
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have h1 : 1 / Real.log (M * v) ≤ r ↔ 1 ≤ r * Real.log (M * v) := by
    rw [div_le_iff₀ hL]
  have h2 : (1 : ℝ) ≤ r * Real.log (M * v) ↔ 1 / r ≤ Real.log (M * v) := by
    rw [div_le_iff₀ hr]; constructor <;> intro h <;> linarith
  have h3 : 1 / r ≤ Real.log (M * v) ↔ Real.exp (1 / r) ≤ M * v := by
    constructor
    · intro h; calc Real.exp (1 / r) ≤ Real.exp (Real.log (M * v)) := Real.exp_le_exp.mpr h
        _ = M * v := Real.exp_log hMv
    · intro h; rw [← Real.log_exp (1 / r)]
      exact Real.log_le_log (Real.exp_pos _) h
  have h4 : Real.exp (1 / r) ≤ M * v ↔ Real.exp (1 / r) / M ≤ v := by
    rw [div_le_iff₀ hM]; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]

/-- The atom `r ≤ s` with `r > 0`, where `s = 1 / log (M v)`, is the half line `v ≤ exp(1/r)/M`. -/
private lemma s219f_le_s_pos {M r v : ℝ} (hM : 0 < M) (hv : 1 < M * v) (hr : 0 < r) :
    r ≤ 1 / Real.log (M * v) ↔ v ≤ Real.exp (1 / r) / M := by
  have hMv : 0 < M * v := by linarith
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have h1 : r ≤ 1 / Real.log (M * v) ↔ r * Real.log (M * v) ≤ 1 := by
    rw [le_div_iff₀ hL]
  have h2 : r * Real.log (M * v) ≤ 1 ↔ Real.log (M * v) ≤ 1 / r := by
    rw [le_div_iff₀ hr]; constructor <;> intro h <;> linarith
  have h3 : Real.log (M * v) ≤ 1 / r ↔ M * v ≤ Real.exp (1 / r) := by
    constructor
    · intro h
      calc M * v = Real.exp (Real.log (M * v)) := (Real.exp_log hMv).symm
        _ ≤ Real.exp (1 / r) := Real.exp_le_exp.mpr h
    · intro h; rw [← Real.log_exp (1 / r)]
      exact Real.log_le_log hMv h
  have h4 : M * v ≤ Real.exp (1 / r) ↔ v ≤ Real.exp (1 / r) / M := by
    rw [le_div_iff₀ hM]; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]

/-- The atom `s ≤ r` with `r ≤ 0` is false. -/
private lemma s219f_s_le_nonpos {M r v : ℝ} (hv : 1 < M * v) (hr : r ≤ 0) :
    ¬ (1 / Real.log (M * v) ≤ r) := by
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have hpos : 0 < 1 / Real.log (M * v) := by positivity
  linarith

/-- The atom `r ≤ s` with `r ≤ 0` is true. -/
private lemma s219f_le_s_nonpos {M r v : ℝ} (hv : 1 < M * v) (hr : r ≤ 0) :
    r ≤ 1 / Real.log (M * v) := by
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have hpos : 0 < 1 / Real.log (M * v) := by positivity
  linarith

/-- One atom of the deleted-set conditions, in the form `α s ≤ β` with `s = 1 / log (M v)`, is
transported across two values of `v` that sit in the same cell of the endpoint set `R`. -/
private lemma s219f_atom_le {R : Finset ℝ} {M α β v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hR : Real.exp (1 / (β / α)) / M ∈ R)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) :
    α * (1 / Real.log (M * v)) ≤ β ↔ α * (1 / Real.log (M * w)) ≤ β := by
  by_cases hα : α = 0
  · rw [hα]; norm_num
  · set r : ℝ := β / α with hrdef
    have hR' : Real.exp (1 / r) / M ∈ R := by rw [hrdef]; exact hR
    have hρ := hcell _ hR'
    have hsv : 0 < 1 / Real.log (M * v) := by
      have : 0 < Real.log (M * v) := Real.log_pos hv
      positivity
    have hsw : 0 < 1 / Real.log (M * w) := by
      have : 0 < Real.log (M * w) := Real.log_pos hw
      positivity
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hkey : ∀ z : ℝ, α * (1 / Real.log (M * z)) ≤ β ↔ r ≤ 1 / Real.log (M * z) := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, div_le_iff_of_neg hneg]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_le_s_pos hM hv hr, s219f_le_s_pos hM hw hr]
        exact hρ.2
      · push_neg at hr
        exact ⟨fun _ => s219f_le_s_nonpos hw hr, fun _ => s219f_le_s_nonpos hv hr⟩
    · have hkey : ∀ z : ℝ, α * (1 / Real.log (M * z)) ≤ β ↔ 1 / Real.log (M * z) ≤ r := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, le_div_iff₀ hpos]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_s_le_pos hM hv hr, s219f_s_le_pos hM hw hr]
        exact hρ.1
      · push_neg at hr
        exact ⟨fun h => absurd h (s219f_s_le_nonpos hv hr),
          fun h => absurd h (s219f_s_le_nonpos hw hr)⟩

/-- One atom of the deleted-set conditions, in the form `β ≤ α s` with `s = 1 / log (M v)`. -/
private lemma s219f_atom_ge {R : Finset ℝ} {M α β v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hR : Real.exp (1 / (β / α)) / M ∈ R)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) :
    β ≤ α * (1 / Real.log (M * v)) ↔ β ≤ α * (1 / Real.log (M * w)) := by
  by_cases hα : α = 0
  · rw [hα]; norm_num
  · set r : ℝ := β / α with hrdef
    have hR' : Real.exp (1 / r) / M ∈ R := by rw [hrdef]; exact hR
    have hρ := hcell _ hR'
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hkey : ∀ z : ℝ, β ≤ α * (1 / Real.log (M * z)) ↔ 1 / Real.log (M * z) ≤ r := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, le_div_iff_of_neg hneg]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_s_le_pos hM hv hr, s219f_s_le_pos hM hw hr]
        exact hρ.1
      · push_neg at hr
        exact ⟨fun h => absurd h (s219f_s_le_nonpos hv hr),
          fun h => absurd h (s219f_s_le_nonpos hw hr)⟩
    · have hkey : ∀ z : ℝ, β ≤ α * (1 / Real.log (M * z)) ↔ r ≤ 1 / Real.log (M * z) := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, div_le_iff₀ hpos]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_le_s_pos hM hv hr, s219f_le_s_pos hM hw hr]
        exact hρ.2
      · push_neg at hr
        exact ⟨fun _ => s219f_le_s_nonpos hw hr, fun _ => s219f_le_s_nonpos hv hr⟩

/-- The cells of a finite set of real endpoints: the set of endpoints strictly below a point
determines the interval in which the point lies, and conversely. -/
private lemma s219f_cell_iff {R σ : Finset ℝ} (hσR : σ ⊆ R) (hne : σ.Nonempty)
    (hne' : (R \ σ).Nonempty) {v : ℝ} :
    R.filter (fun r => r < v) = σ ↔ v ∈ Set.Ioc (σ.max' hne) ((R \ σ).min' hne') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hm : σ.max' hne ∈ R.filter (fun r => r < v) := by
        rw [h]; exact σ.max'_mem hne
      exact (Finset.mem_filter.mp hm).2
    · by_contra hc
      have hlt : (R \ σ).min' hne' < v := not_le.mp hc
      have hb : (R \ σ).min' hne' ∈ R \ σ := (R \ σ).min'_mem hne'
      have hmem : (R \ σ).min' hne' ∈ R.filter (fun r => r < v) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hlt⟩
      rw [h] at hmem
      exact (Finset.mem_sdiff.mp hb).2 hmem
  · rintro ⟨h1, h2⟩
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hrR, hrv⟩
      by_contra hcon
      have hmem : r ∈ R \ σ := Finset.mem_sdiff.mpr ⟨hrR, hcon⟩
      have := (R \ σ).min'_le r hmem
      linarith
    · intro hrσ
      exact ⟨hσR hrσ, lt_of_le_of_lt (σ.le_max' r hrσ) h1⟩

/-- Saturation of one of the twelve pair regions of P0069 Lemma 33: with `s = 1/log(M v)`, every
atom of `upperPairRegion ε (κ1 s) (κ2 s)` is a linear inequality in `s`, hence a half line in `v`;
two points of the same cell of the endpoint set `R` therefore satisfy the same atoms. -/
private lemma s219f_region_sat {R Rs KS : Finset ℝ} {M ε κ1 κ2 v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (hκ1 : κ1 ∈ KS) (hκ2 : κ2 ∈ KS) :
    upperPairRegion ε (κ1 * (1 / Real.log (M * v))) (κ2 * (1 / Real.log (M * v))) ↔
      upperPairRegion ε (κ1 * (1 / Real.log (M * w))) (κ2 * (1 / Real.log (M * w))) := by
  have hc1 : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hc3 : (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hhc : (1 / 2 : ℝ) ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hp1 : (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∈
      ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ) := by simp
  have hp2 : (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ∈
      ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ) := by simp
  set sv : ℝ := 1 / Real.log (M * v) with hsv
  set sw : ℝ := 1 / Real.log (M * w) with hsw
  -- the ten atoms, as half lines in `v` and `w`
  have e1 : (κ2 * sv ≤ κ1 * sv) ↔ (κ2 * sw ≤ κ1 * sw) := by
    have h := s219f_atom_le (R := R) (M := M) (α := κ2 - κ1) (β := 0) (v := v) (w := w)
      hM hv hw (by simpa using hfac 0 h0) hcell
    simpa only [sub_mul, sub_nonpos] using h
  have e2 : (κ1 * sv ≤ 1 / 2) ↔ (κ1 * sw ≤ 1 / 2) :=
    s219f_atom_le (R := R) (M := M) (α := κ1) (β := 1 / 2) (v := v) (w := w) hM hv hw
      (hfac _ (hdiv _ hhc _ hκ1)) hcell
  have e3 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ κ2 * sv) ↔
      ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ κ2 * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := κ2) (β := (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc1 _ hκ2)) hcell
  have e4 : (κ2 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (κ2 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) :=
    s219f_atom_le (R := R) (M := M) (α := κ2) (β := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc3 _ hκ2)) hcell
  have e5a : (2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv) ↔
      (2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw) := by
    have h := s219f_atom_le (R := R) (M := M) (α := 2 * κ2 - κ1)
      (β := 2 * (1 / 16 - 1 / 10 ^ 5) - ε) (v := v) (w := w) hM hv hw
      (hfac _ (h20 κ1 hκ1 κ2 hκ2)) hcell
    have r1 : (2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv) ↔
        ((2 * κ2 - κ1) * sv ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    have r2 : (2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw) ↔
        ((2 * κ2 - κ1) * sw ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    rw [r1, r2]; exact h
  have e5b : (κ1 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (κ1 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) :=
    s219f_atom_le (R := R) (M := M) (α := κ1) (β := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc3 _ hκ1)) hcell
  have conv6 : ∀ z : ℝ, (|4 * (κ1 * z) + 3 * (κ2 * z) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * z) ∧
        ((4 * κ1 + 3 * κ2) * z ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    intro z
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have conv7 : ∀ z : ℝ, (|4 * (κ1 * z) + (κ2 * z) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * z) ∧
        ((4 * κ1 + κ2) * z ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    intro z
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hup6 : ((4 * κ1 + 3 * κ2) * sv ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ↔
      ((4 * κ1 + 3 * κ2) * sw ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :=
    s219f_atom_le (R := R) (M := M) (α := 4 * κ1 + 3 * κ2)
      (β := 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) (v := v) (w := w) hM hv hw
      (hfac _ (h43 _ hp1 _ hκ1 _ hκ2)) hcell
  have hlo6 : (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * sv) ↔
      (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := 4 * κ1 + 3 * κ2)
      (β := 2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε))) (v := v) (w := w) hM hv hw
      (hfac _ (h43 _ hp2 _ hκ1 _ hκ2)) hcell
  have e6 : (|4 * (κ1 * sv) + 3 * (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      (|4 * (κ1 * sw) + 3 * (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    simp only [conv6]
    exact and_congr hlo6 hup6
  have hup7 : ((4 * κ1 + κ2) * sv ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ↔
      ((4 * κ1 + κ2) * sw ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :=
    s219f_atom_le (R := R) (M := M) (α := 4 * κ1 + κ2)
      (β := 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) (v := v) (w := w) hM hv hw
      (hfac _ (h41 _ hp1 _ hκ1 _ hκ2)) hcell
  have hlo7 : (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * sv) ↔
      (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := 4 * κ1 + κ2)
      (β := 2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε))) (v := v) (w := w) hM hv hw
      (hfac _ (h41 _ hp2 _ hκ1 _ hκ2)) hcell
  have e7 : (|4 * (κ1 * sv) + (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      (|4 * (κ1 * sw) + (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    simp only [conv7]
    exact and_congr hlo7 hup7
  have e5 : ((2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv ∧
        κ1 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ∨
        |4 * (κ1 * sv) + 3 * (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
        |4 * (κ1 * sv) + (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw ∧
        κ1 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ∨
        |4 * (κ1 * sw) + 3 * (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
        |4 * (κ1 * sw) + (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    exact or_congr (and_congr e5a e5b) (or_congr e6 e7)
  unfold upperPairRegion
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨e1.mp h1, e2.mp h2, e3.mp h3, e4.mp h4, e5.mp h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3, e4.mpr h4, e5.mpr h5⟩⟩

/-- Saturation of the twelve Lemma 33 groupings: `upperPrimeCovered` is a disjunction of twelve
pair regions, each carried across the cell by `s219f_region_sat`. -/
private lemma s219f_covered_sat {R Rs KS : Finset ℝ} {M ε l1 l2 l3 v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (h1 : l1 ∈ KS) (h2 : l2 ∈ KS) (h3 : l3 ∈ KS)
    (h12 : l1 + l2 ∈ KS) (h13 : l1 + l3 ∈ KS) (h23 : l2 + l3 ∈ KS) :
    upperPrimeCovered ε (l1 * (1 / Real.log (M * v))) (l2 * (1 / Real.log (M * v)))
        (l3 * (1 / Real.log (M * v))) ↔
      upperPrimeCovered ε (l1 * (1 / Real.log (M * w))) (l2 * (1 / Real.log (M * w)))
        (l3 * (1 / Real.log (M * w))) := by
  have RS : ∀ (k1 k2 : ℝ), k1 ∈ KS → k2 ∈ KS →
      (upperPairRegion ε (k1 * (1 / Real.log (M * v))) (k2 * (1 / Real.log (M * v))) ↔
        upperPairRegion ε (k1 * (1 / Real.log (M * w))) (k2 * (1 / Real.log (M * w)))) := by
    intro k1 k2 hk1 hk2
    exact s219f_region_sat (R := R) (Rs := Rs) (KS := KS) (M := M) (ε := ε) (κ1 := k1) (κ2 := k2)
      (v := v) (w := w) hM hv hw hcell hfac h0 hdiv h20 h43 h41 hk1 hk2
  unfold upperPrimeCovered
  simp only [← add_mul]
  rw [RS l1 l2 h1 h2, RS l2 l1 h2 h1, RS l1 l3 h1 h3, RS l3 l1 h3 h1, RS l2 l3 h2 h3,
    RS l3 l2 h3 h2, RS (l1 + l2) l3 h12 h3, RS l3 (l1 + l2) h3 h12, RS (l1 + l3) l2 h13 h2,
    RS l2 (l1 + l3) h2 h13, RS (l2 + l3) l1 h23 h1, RS l1 (l2 + l3) h1 h23]

/-- Saturation of the admissible set `(fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)` in the innermost variable: the five explicit
conditions are half lines in `v`, and the deleted-set condition is `s219f_covered_sat`. -/
private lemma s219f_adm_sat {R Rs KS : Finset ℝ} {ε x t p1 p2 p3 v w : ℝ}
    (hM : 0 < p1 * p2 * p3) (hc1 : 0 < upperC1 ε) (hc4 : 0 < upperC4 ε)
    (hp1pos : 0 < p1) (hp3pos : 0 < p3)
    (hv : 1 < (p1 * p2 * p3) * v) (hw : 1 < (p1 * p2 * p3) * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / (p1 * p2 * p3) ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (hl1 : Real.log p1 ∈ KS) (hl2 : Real.log p2 ∈ KS) (hl3 : Real.log p3 ∈ KS)
    (hl12 : Real.log p1 + Real.log p2 ∈ KS) (hl13 : Real.log p1 + Real.log p3 ∈ KS)
    (hl23 : Real.log p2 + Real.log p3 ∈ KS)
    (hY : x ^ (11 / 20 + ε) / (p1 * p2 * p3) ∈ R)
    (ht : t / (p1 * p2 * p3) ∈ R)
    (hp3 : p3 ^ (1 / upperC1 ε) / (p1 * p2 * p3) ∈ R)
    (hp1 : p1 ^ (1 / upperC4 ε) / (p1 * p2 * p3) ∈ R)
    (hp3' : p3 ∈ R) :
    (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 v ↔ (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 w := by
  have hM0 : 0 < p1 * p2 * p3 := hM
  have hstrict : ∀ ρ ∈ R, (ρ < v ↔ ρ < w) := fun ρ hρ =>
    (not_le.symm).trans ((not_congr (hcell ρ hρ).2).trans not_le)
  have key1 : ∀ z : ℝ, (x ^ (11 / 20 + ε) < (p1 * p2 * p3) * z ↔
      x ^ (11 / 20 + ε) / (p1 * p2 * p3) < z) := by
    intro z; rw [div_lt_iff₀ hM0]; constructor <;> intro h <;> linarith
  have key2 : ∀ z : ℝ, ((p1 * p2 * p3) * z ≤ t ↔ z ≤ t / (p1 * p2 * p3)) := by
    intro z; rw [le_div_iff₀ hM0]; constructor <;> intro h <;> linarith
  have key3 : ∀ z : ℝ, 1 < (p1 * p2 * p3) * z →
      (((p1 * p2 * p3) * z) ^ upperC1 ε ≤ p3 ↔ z ≤ p3 ^ (1 / upperC1 ε) / (p1 * p2 * p3)) := by
    intro z hz
    have hMz : 0 < (p1 * p2 * p3) * z := by linarith
    have hrw : (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε = p3 := by
      rw [← Real.rpow_mul (le_of_lt hp3pos), one_div_mul_cancel hc1.ne', Real.rpow_one]
    have step1 : (((p1 * p2 * p3) * z) ^ upperC1 ε ≤ p3) ↔
        ((p1 * p2 * p3) * z ≤ p3 ^ (1 / upperC1 ε)) := by
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have h2 : (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε < ((p1 * p2 * p3) * z) ^ upperC1 ε :=
          Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hp3pos _)) hc hc1
        rw [hrw] at h2
        linarith
      · intro h
        calc ((p1 * p2 * p3) * z) ^ upperC1 ε
            ≤ (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε := Real.rpow_le_rpow (le_of_lt hMz) h hc1.le
          _ = p3 := hrw
    rw [step1, le_div_iff₀ hM0]
    constructor <;> intro h <;> linarith
  have key5 : ∀ z : ℝ, 1 < (p1 * p2 * p3) * z →
      (p1 < ((p1 * p2 * p3) * z) ^ upperC4 ε ↔
        p1 ^ (1 / upperC4 ε) / (p1 * p2 * p3) < z) := by
    intro z hz
    have hMz : 0 < (p1 * p2 * p3) * z := by linarith
    have hrw : (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε = p1 := by
      rw [← Real.rpow_mul (le_of_lt hp1pos), one_div_mul_cancel hc4.ne', Real.rpow_one]
    have step1 : (p1 < ((p1 * p2 * p3) * z) ^ upperC4 ε) ↔
        (p1 ^ (1 / upperC4 ε) < (p1 * p2 * p3) * z) := by
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have h2 : ((p1 * p2 * p3) * z) ^ upperC4 ε ≤ p1 := by
          calc ((p1 * p2 * p3) * z) ^ upperC4 ε
              ≤ (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε :=
                Real.rpow_le_rpow (le_of_lt hMz) hc hc4.le
            _ = p1 := hrw
        linarith
      · intro h
        calc p1 = (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε := hrw.symm
          _ < ((p1 * p2 * p3) * z) ^ upperC4 ε :=
              Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hp1pos _)) h hc4
    rw [step1, div_lt_iff₀ hM0]
    constructor <;> intro h <;> linarith
  have e1 : (x ^ (11 / 20 + ε) < (p1 * p2 * p3) * v ↔
      x ^ (11 / 20 + ε) < (p1 * p2 * p3) * w) := by
    rw [key1 v, key1 w]; exact hstrict _ hY
  have e2 : ((p1 * p2 * p3) * v ≤ t ↔ (p1 * p2 * p3) * w ≤ t) := by
    rw [key2 v, key2 w]; exact (hcell _ ht).2
  have e3 : (((p1 * p2 * p3) * v) ^ upperC1 ε ≤ p3 ↔
      ((p1 * p2 * p3) * w) ^ upperC1 ε ≤ p3) := by
    rw [key3 v hv, key3 w hw]; exact (hcell _ hp3).2
  have e6 : (p1 < ((p1 * p2 * p3) * v) ^ upperC4 ε ↔
      p1 < ((p1 * p2 * p3) * w) ^ upperC4 ε) := by
    rw [key5 v hv, key5 w hw]; exact hstrict _ hp1
  have e7 : (¬ upperPrimeCovered ε
        (Real.log p1 * (1 / Real.log ((p1 * p2 * p3) * v)))
        (Real.log p2 * (1 / Real.log ((p1 * p2 * p3) * v)))
        (Real.log p3 * (1 / Real.log ((p1 * p2 * p3) * v))) ↔
      ¬ upperPrimeCovered ε
        (Real.log p1 * (1 / Real.log ((p1 * p2 * p3) * w)))
        (Real.log p2 * (1 / Real.log ((p1 * p2 * p3) * w)))
        (Real.log p3 * (1 / Real.log ((p1 * p2 * p3) * w)))) :=
    not_congr (s219f_covered_sat (R := R) (Rs := Rs) (KS := KS) (M := p1 * p2 * p3)
      (ε := ε) (l1 := Real.log p1) (l2 := Real.log p2) (l3 := Real.log p3)
      (v := v) (w := w) hM hv hw hcell hfac h0 hdiv h20 h43 h41 hl1 hl2 hl3 hl12 hl13 hl23)
  have e8 : (p3 < v ↔ p3 < w) := hstrict _ hp3'
  try dsimp only
  rw [div_eq_mul_one_div (Real.log p1) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p2) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p3) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p1) (Real.log (p1 * p2 * p3 * w)),
    div_eq_mul_one_div (Real.log p2) (Real.log (p1 * p2 * p3 * w)),
    div_eq_mul_one_div (Real.log p3) (Real.log (p1 * p2 * p3 * w))]
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨e1.mp a1, e2.mp a2, e3.mp a3, a4, a5, e6.mp a6, e7.mp a7, e8.mp a8⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨e1.mpr a1, e2.mpr a2, e3.mpr a3, a4, a5, e6.mpr a6, e7.mpr a7, e8.mpr a8⟩⟩
/-- The exponent `c1 = (1 + 7 θ2)/15 - ε` of P0069 page 50 is positive for `0 ≤ ε ≤ 10^(-8)`. -/
private lemma s219f_c1_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  unfold upperC1; nlinarith [hε8]

/-- The exponent `c1` is at most `1/8`. -/
private lemma s219f_c1_le {ε : ℝ} (hε : 0 ≤ ε) : upperC1 ε ≤ 1 / 8 := by
  unfold upperC1; nlinarith [hε]

/-- The exponent `c4 = 1/4 + θ2/8 - ε` of P0069 page 50 is positive. -/
private lemma s219f_c4_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4; nlinarith [hε8]

/-- The exponent `c4` is at most `133/500`, so `1 - 3 c4 ≥ 1/5`. -/
private lemma s219f_c4_le {ε : ℝ} (hε : 0 ≤ ε) : upperC4 ε ≤ 133 / 500 := by
  unfold upperC4; nlinarith [hε]

/-- The three consequences of admissibility for the innermost variable `v`: it exceeds `2`, it is
at most `t / (p1 p2 p3)`, and `log v` is at least `(11/100) log x`. The last is the paper's
`v = m^(1 - a - b - c)` with `a, b, c < c4`, so the exponent of `v` in `m = p1 p2 p3 v` is at
least `1 - 3 c4 ≥ 1/5`, and `m > Y = x^(11/20 + ε)`. -/
private lemma s219f_adm_bounds {ε x t p1 p2 p3 v : ℝ}
    (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx1 : 1 ≤ x) (hYt : x ^ (11 / 20 + ε) ≤ t)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp3two : 2 ≤ p3)
    (hadm : (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 v) :
    2 < v ∧ v ≤ t / (p1 * p2 * p3) ∧ (11 / 100) * Real.log x ≤ Real.log v := by
  try dsimp only at hadm
  obtain ⟨hYm, hmt, hc1p3, hp3p2, hp2p1, hp1c4, hnc, hp3v⟩ := hadm
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hm1 : 1 < p1 * p2 * p3 * v := lt_of_le_of_lt hY1 hYm
  have hm0 : 0 < p1 * p2 * p3 * v := by linarith
  have hM0 : 0 < p1 * p2 * p3 := by positivity
  have hlogm : 0 < Real.log (p1 * p2 * p3 * v) := Real.log_pos hm1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hM0]; linarith
  · have hsplit : Real.log (p1 * p2 * p3 * v) =
        Real.log p1 + Real.log p2 + Real.log p3 + Real.log v := by
      rw [Real.log_mul (by positivity) (ne_of_gt (by linarith : (0:ℝ) < v))]
      rw [Real.log_mul (by positivity) (ne_of_gt hp3)]
      rw [Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
    have hp1lt : Real.log p1 < upperC4 ε * Real.log (p1 * p2 * p3 * v) := by
      have h := Real.log_lt_log hp1 hp1c4
      rwa [Real.log_rpow hm0] at h
    have hp2lt : Real.log p2 < Real.log p1 := Real.log_lt_log hp2 hp2p1
    have hp3lt : Real.log p3 < Real.log p2 := Real.log_lt_log hp3 hp3p2
    have hc4 := s219f_c4_le hε
    have hlow : Real.log v > (1 - 3 * upperC4 ε) * Real.log (p1 * p2 * p3 * v) := by
      nlinarith [hsplit, hp1lt, hp2lt, hp3lt]
    have hlogY : Real.log (p1 * p2 * p3 * v) ≥ (11 / 20 + ε) * Real.log x := by
      have h := Real.log_le_log (by positivity : (0:ℝ) < x ^ (11 / 20 + ε)) (le_of_lt hYm)
      rwa [Real.log_rpow (by linarith : (0:ℝ) < x)] at h
    nlinarith [hlow, hc4, hlogY, hlogx, hlogm]



set_option maxHeartbeats 4000000
/-- A product of two cardinal bounds, in `ℝ`. -/
private lemma s219f_card_bound {m k : ℕ} (h1 : m + 1 ≤ 206) (h2 : k + 1 ≤ 2 ^ (205 : ℕ) + 1) :
    ((m + 1) * (k + 1) : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by
  have hnat : (m + 1) * (k + 1) ≤ 206 * (2 ^ (205 : ℕ) + 1) := Nat.mul_le_mul h1 h2
  calc ((m + 1) * (k + 1) : ℝ) = (((m + 1) * (k + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((206 * (2 ^ (205 : ℕ) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by push_cast; ring

private lemma s219f_card_union2 {A B : Finset ℝ} {nA nB : ℕ}
    (hA : A.card ≤ nA) (hB : B.card ≤ nB) : (A ∪ B).card ≤ nA + nB :=
  le_trans (Finset.card_union_le A B) (Nat.add_le_add hA hB)

private lemma s219f_card_union3 {A B C : Finset ℝ} {nA nB nC : ℕ}
    (hA : A.card ≤ nA) (hB : B.card ≤ nB) (hC : C.card ≤ nC) :
    ((A ∪ B) ∪ C).card ≤ nA + nB + nC := by
  have h1 : ((A ∪ B) ∪ C).card ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
  have h2 : (A ∪ B).card ≤ nA + nB := s219f_card_union2 hA hB
  omega

private lemma s219f_card_union5 {A0 A B C D : Finset ℝ} {nA nB nC nD : ℕ}
    (hA0 : A0.card ≤ 1) (hA : A.card ≤ nA) (hB : B.card ≤ nB) (hC : C.card ≤ nC)
    (hD : D.card ≤ nD) :
    (A0 ∪ (A ∪ (B ∪ (C ∪ D)))).card ≤ 1 + nA + nB + nC + nD := by
  have h1 : (A0 ∪ (A ∪ (B ∪ (C ∪ D)))).card ≤
      A0.card + (A ∪ (B ∪ (C ∪ D))).card := Finset.card_union_le _ _
  have h2 : (A ∪ (B ∪ (C ∪ D))).card ≤ nA + nB + nC + nD := by
    have hb : (A ∪ (B ∪ (C ∪ D))).card ≤ A.card + (B ∪ (C ∪ D)).card :=
      Finset.card_union_le _ _
    have hc : (B ∪ (C ∪ D)).card ≤ B.card + (C ∪ D).card := Finset.card_union_le _ _
    have hd : (C ∪ D).card ≤ C.card + D.card := Finset.card_union_le _ _
    omega
  omega

/-- Two points of the same cell of a finite endpoint set satisfy the same order relations to
every endpoint. -/
private lemma s219f_cell_hcell {R σ : Finset ℝ} {v w : ℝ} (hvR : v ∉ R) (hwR : w ∉ R)
    (hv : R.filter (fun ρ => ρ < v) = σ) (hw : R.filter (fun ρ => ρ < w) = σ) :
    ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ) := by
  have hlt : ∀ ρ ∈ R, (ρ < v ↔ ρ < w) := by
    intro ρ hρ
    constructor
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < v) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hv, ← hw] at h1
      exact (Finset.mem_filter.mp h1).2
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hw, ← hv] at h1
      exact (Finset.mem_filter.mp h1).2
  intro ρ hρ
  constructor
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mp h1) (not_lt.mpr hcon.le)
      · exact hvR (h1 ▸ hρ)
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mpr h1) (not_lt.mpr hcon.le)
      · exact hwR (h1 ▸ hρ)
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mpr hcon) (not_lt.mpr hle)
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mp hcon) (not_lt.mpr hle)

/-- A power of `log x` is below `x ^ (11/100)` beyond the explicit threshold
`(400 A / 11) ^ (400 A / 11)`. -/
private lemma s219f_log_pow_le {A x : ℝ} (hA : 0 < A) (hx1 : 1 ≤ x)
    (hx : (400 * A / 11) ^ (400 * A / 11) ≤ x) :
    Real.log x ^ A ≤ x ^ (11 / 100 : ℝ) := by
  have hbase : (0 : ℝ) < 400 * A / 11 := by positivity
  have hδ : (0 : ℝ) < 11 / (400 * A) := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxδ1 : (1 : ℝ) ≤ x ^ (11 / (400 * A)) := Real.one_le_rpow hx1 hδ.le
  have hscale : (400 * A / 11) * (11 / (400 * A)) = 1 := by
    field_simp
  have hxδ : (400 * A / 11 : ℝ) ≤ x ^ (11 / (400 * A)) := by
    by_cases h : (1 : ℝ) ≤ 400 * A / 11
    · calc (400 * A / 11 : ℝ) = (400 * A / 11) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (400 * A / 11) ^ ((400 * A / 11) * (11 / (400 * A))) := by rw [hscale]
        _ = ((400 * A / 11) ^ (400 * A / 11)) ^ (11 / (400 * A)) := by
              rw [Real.rpow_mul hbase.le]
        _ ≤ x ^ (11 / (400 * A)) := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hx hδ.le
    · push_neg at h
      exact le_trans h.le hxδ1
  have hprod1 : (1 : ℝ) ≤ (11 / (400 * A)) * x ^ (11 / (400 * A)) := by
    have h1 : (11 / (400 * A)) * (400 * A / 11) ≤ (11 / (400 * A)) * x ^ (11 / (400 * A)) :=
      mul_le_mul_of_nonneg_left hxδ hδ.le
    have h2 : (11 / (400 * A)) * (400 * A / 11) = 1 := by
      rw [mul_comm]; exact hscale
    rwa [h2] at h1
  have hlog : Real.log x ≤ x ^ (2 * (11 / (400 * A))) := by
    have h1 : Real.log x ≤ x ^ (11 / (400 * A)) / (11 / (400 * A)) :=
      Real.log_le_rpow_div (le_trans zero_le_one hx1) hδ
    have h2 : x ^ (11 / (400 * A)) / (11 / (400 * A)) ≤
        x ^ (2 * (11 / (400 * A))) := by
      rw [div_le_iff₀ hδ]
      have h3 : x ^ (2 * (11 / (400 * A))) * (11 / (400 * A))
          = (x ^ (11 / (400 * A)) * x ^ (11 / (400 * A))) * (11 / (400 * A)) := by
        rw [show (2 : ℝ) * (11 / (400 * A)) = 11 / (400 * A) + 11 / (400 * A) by ring,
          Real.rpow_add hxpos]
      rw [h3]
      have hpx : 0 < x ^ (11 / (400 * A)) := Real.rpow_pos_of_pos hxpos _
      nlinarith [hprod1, hpx]
    linarith
  have hstep : Real.log x ^ A ≤ (x ^ (2 * (11 / (400 * A)))) ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg hx1) hlog hA.le
  have hexp : (2 * (11 / (400 * A))) * A = 11 / 200 := by
    have hA0 : A ≠ 0 := ne_of_gt hA
    field_simp
    ring
  have heq : (x ^ (2 * (11 / (400 * A)))) ^ A = x ^ (11 / 200 : ℝ) := by
    rw [← Real.rpow_mul hxpos.le, hexp]
  have hfin : x ^ (11 / 200 : ℝ) ≤ x ^ (11 / 100 : ℝ) := by
    have h1 : (1 : ℝ) ≤ x ^ (11 / 200 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h2 : x ^ (11 / 100 : ℝ) = x ^ (11 / 200 : ℝ) * x ^ (11 / 200 : ℝ) := by
      rw [show (11 / 100 : ℝ) = 11 / 200 + 11 / 200 by norm_num, Real.rpow_add hxpos]
    rw [h2]
    nlinarith [Real.rpow_pos_of_pos hxpos (11 / 200 : ℝ)]
  calc Real.log x ^ A ≤ (x ^ (2 * (11 / (400 * A)))) ^ A := hstep
    _ = x ^ (11 / 200 : ℝ) := heq
    _ ≤ x ^ (11 / 100 : ℝ) := hfin

/-- The primes of `Sf` are those of the cells, up to `(|R|+1)(|G|+1)` exceptions. -/
private lemma s219f_cell_count {t : ℝ}
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop}
    (ht0 : 0 ≤ t)
    (hR2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ) (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hS2 : ∀ v, Sf v → 2 < v)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p : ℕ => Sf (p : ℝ))).card : ℝ) -
      (∑ σ ∈ G, (((Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime).card : ℝ)))| ≤
      ((R.card + 1) * (G.card + 1) : ℝ) := by
  classical
  set Pr : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime with hPr
  set A0 : Finset ℕ := Pr.filter (fun p : ℕ => Sf (p : ℝ)) with hA0
  set Rp : Finset ℕ := Pr.filter (fun p : ℕ => (p : ℝ) ∈ (R : Set ℝ)) with hRp
  set B : Finset ℝ → Finset ℕ := fun σ => (Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime with hB
  have hPrIff : ∀ p : ℕ, p ∈ Pr ↔ p ≤ ⌊t⌋₊ ∧ Nat.Prime p := by
    intro p
    rw [hPr, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_iff.mp h.1, h.2⟩, fun h => ⟨Nat.lt_succ_of_le h.1, h.2⟩⟩
  have hA0Iff : ∀ p : ℕ, p ∈ A0 ↔ (p ≤ ⌊t⌋₊ ∧ Nat.Prime p) ∧ Sf (p : ℝ) := by
    intro p
    rw [hA0, Finset.mem_filter, hPrIff]
  have hRpIff : ∀ p : ℕ, p ∈ Rp ↔ p ∈ Pr ∧ (p : ℝ) ∈ (R : Set ℝ) := by
    intro p; rw [hRp, Finset.mem_filter]
  have hRcard : Rp.card ≤ R.card := by
    have hsub : Rp.image (fun p : ℕ => (p : ℝ)) ⊆ R := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact ((hRpIff p).mp hp).2
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun p q h => by exact_mod_cast h)] at hc
  have hBmem : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ,
      (p ∈ B σ ↔ ((a σ : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (b σ : ℝ)) ∧ Nat.Prime p) := by
    intro σ hσG p
    have h0a : (0 : ℝ) ≤ a σ := le_trans (by norm_num) (hR2 σ hσG)
    have h0b : (0 : ℝ) ≤ b σ := le_trans h0a (le_of_lt (hab σ hσG))
    rw [hB, Finset.mem_filter, s219f_nat_Ioc_iff h0a h0b]
  have hBPr : ∀ σ ∈ G, B σ ⊆ Pr := by
    intro σ hσG p hp
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hp
    exact (hPrIff p).mpr ⟨Nat.le_floor (le_trans h2 (hbt σ hσG)), hprime⟩
  have hptIoc : ∀ p ∈ A0, (p : ℝ) ∈ Set.Ioc (2 : ℝ) t := by
    intro p hp
    obtain ⟨⟨hle, -⟩, hSf⟩ := (hA0Iff p).mp hp
    exact ⟨hS2 _ hSf, le_trans (by exact_mod_cast hle) (Nat.floor_le ht0)⟩
  have hfwd : ∀ p ∈ A0, (p : ℝ) ∉ (R : Set ℝ) → ∃ σ ∈ G, p ∈ B σ := by
    intro p hp hpR
    obtain ⟨⟨-, hprime⟩, hSf⟩ := (hA0Iff p).mp hp
    obtain ⟨σ, hσG, hvσ⟩ := (hiff _ (hptIoc p hp) hpR).mp hSf
    exact ⟨σ, hσG, (hBmem σ hσG p).mpr ⟨⟨hvσ.1, hvσ.2⟩, hprime⟩⟩
  have hbwd : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ, p ∈ B σ → (p : ℝ) ∉ (R : Set ℝ) → p ∈ A0 := by
    intro σ hσG p hpB hpR
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hpB
    have hle : p ≤ ⌊t⌋₊ := Nat.le_floor (le_trans h2 (hbt σ hσG))
    have hp2 : (2 : ℝ) < p := lt_of_le_of_lt (hR2 σ hσG) h1
    have hSf : Sf (p : ℝ) := (hiff _ ⟨hp2, le_trans h2 (hbt σ hσG)⟩ hpR).mpr ⟨σ, hσG, ⟨h1, h2⟩⟩
    exact (hA0Iff p).mpr ⟨⟨hle, hprime⟩, hSf⟩
  -- the cells' primes are pairwise disjoint
  have hdisj : ∀ σ ∈ G, ∀ τ ∈ G, σ ≠ τ → Disjoint (B σ \ Rp) (B τ \ Rp) := by
    intro σ hσG τ hτG hne
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨h1, h2⟩ := (hBmem σ hσG p).mp (Finset.mem_sdiff.mp hp).1 |>.1
    obtain ⟨h3, h4⟩ := (hBmem τ hτG p).mp (Finset.mem_sdiff.mp hq).1 |>.1
    exact hne (huniq σ hσG τ hτG _ ⟨h1, h2⟩ ⟨h3, h4⟩)
  have hle1n : A0.card ≤ R.card + ∑ σ ∈ G, (B σ).card := by
    have hsub : A0 ⊆ Rp ∪ G.biUnion (fun σ => B σ) := by
      intro p hp
      by_cases hpRp : p ∈ Rp
      · exact Finset.mem_union_left _ hpRp
      · have hpA0' : p ∈ A0 := hp
        have hpPr : p ∈ Pr := Finset.mem_filter.mp hp |>.1
        have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
          intro hc
          exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
        obtain ⟨σ, hσG, hpσ⟩ := hfwd p hp hpR
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσG, hpσ⟩)
    have h1 : A0.card ≤ Rp.card + (G.biUnion (fun σ => B σ)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (G.biUnion (fun σ => B σ)).card ≤ ∑ σ ∈ G, (B σ).card := Finset.card_biUnion_le
    have h3 : A0.card ≤ Rp.card + ∑ σ ∈ G, (B σ).card := le_trans h1 (Nat.add_le_add_left h2 _)
    linarith
  have hle2n : (∑ σ ∈ G, (B σ).card) ≤ A0.card + G.card * R.card := by
    have hEach : ∀ σ ∈ G, B σ ⊆ (B σ \ Rp) ∪ Rp := by
      intro σ hσG p hp
      by_cases h : p ∈ Rp
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    have hEach2 : ∀ σ ∈ G, (B σ).card ≤ (B σ \ Rp).card + Rp.card := by
      intro σ hσG
      have h := Finset.card_le_card (show B σ ⊆ (B σ \ Rp) ∪ Rp from hEach σ hσG)
      have h' : ((B σ \ Rp) ∪ Rp).card ≤ (B σ \ Rp).card + Rp.card := Finset.card_union_le _ _
      omega
    have hstep1 : (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := by
      have h := Finset.sum_le_sum hEach2
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
      exact h
    have hstep2 : (∑ σ ∈ G, (B σ \ Rp).card) ≤ (A0 \ Rp).card := by
      have hdisj' : (↑G : Set (Finset ℝ)).PairwiseDisjoint (fun σ => B σ \ Rp) :=
        fun σ hσ τ hτ hne => hdisj σ hσ τ hτ hne
      have hcard : (G.biUnion (fun σ => B σ \ Rp)).card = ∑ σ ∈ G, (B σ \ Rp).card :=
        Finset.card_biUnion hdisj'
      rw [← hcard]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨σ, hσG, hpσ⟩ := Finset.mem_biUnion.mp hp
      have hpB : p ∈ B σ := (Finset.mem_sdiff.mp hpσ).1
      have hpRp : p ∉ Rp := (Finset.mem_sdiff.mp hpσ).2
      have hpPr : p ∈ Pr := hBPr σ hσG hpB
      have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
        intro hc; exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
      exact Finset.mem_sdiff.mpr ⟨hbwd σ hσG p hpB hpR, hpRp⟩
    have hstep3 : (A0 \ Rp).card ≤ A0.card := Finset.card_le_card Finset.sdiff_subset
    have hstep4 : G.card * Rp.card ≤ G.card * R.card := Nat.mul_le_mul_left _ hRcard
    calc (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := hstep1
      _ ≤ A0.card + G.card * R.card := Nat.add_le_add (le_trans hstep2 hstep3) hstep4
  have hA0le : (A0.card : ℝ) ≤ (R.card : ℝ) + ∑ σ ∈ G, ((B σ).card : ℝ) := by
    exact_mod_cast hle1n
  have hSle : (∑ σ ∈ G, ((B σ).card : ℝ)) ≤ (A0.card : ℝ) + (G.card : ℝ) * (R.card : ℝ) := by
    exact_mod_cast hle2n
  have hKR : (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  have hKG : (G.card : ℝ) * (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- The integral of `1/log` over `Sf` equals the sum over the cells. -/
private lemma s219f_cell_integral {t : ℝ}
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop}
    (h2t : 2 ≤ t) (h2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ)
    (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
  classical
  have hR0 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (R : Set ℝ) = 0 :=
    (Finset.finite_toSet R).measure_zero MeasureTheory.volume
  have hae : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∉ (R : Set ℝ) := by
    rw [← MeasureTheory.measure_eq_zero_iff_ae_notMem]
    exact hR0
  have hlogne : ∀ v ∈ Set.Ioc (2 : ℝ) t, Real.log v ≠ 0 := by
    intro v hv
    exact ne_of_gt (Real.log_pos (by linarith [hv.1]))
  have hpt : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∈ Set.Ioc (2 : ℝ) t →
      (if Sf v then 1 / Real.log v else 0)
        = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
    filter_upwards [hae] with v hvR hv
    by_cases hS : Sf v
    · obtain ⟨σ, hσG, hvσ⟩ := (hiff v hv hvR).mp hS
      have hsum : ∑ τ ∈ G, (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v
          = (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine Finset.sum_eq_single σ ?_ ?_
        · intro τ hτG hτσ
          have hmem : (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v = 0 := by
            by_contra hcon
            have hvτ : v ∈ Set.Ioc (a τ) (b τ) := by
              by_contra hc
              rw [Set.indicator_of_notMem hc] at hcon
              exact hcon rfl
            exact hτσ (huniq τ hτG σ hσG v hvτ hvσ)
          exact hmem
        · intro hσ
          exact absurd hσG hσ
      rw [ite_eq_left hS, hsum, Set.indicator_of_mem hvσ (fun x : ℝ => 1 / Real.log x)]
    · have hnone : ∀ σ ∈ G, v ∉ Set.Ioc (a σ) (b σ) := by
        intro σ hσG hvσ
        exact hS ((hiff v hv hvR).mpr ⟨σ, hσG, hvσ⟩)
      rw [ite_eq_right hS]
      exact (Finset.sum_eq_zero (fun σ hσ => Set.indicator_of_notMem (hnone σ hσ) _)).symm
  have hIntOn : MeasureTheory.IntegrableOn (fun v : ℝ => 1 / Real.log v)
      (Set.Ioc (2 : ℝ) t) MeasureTheory.volume := by
    have hcont : ContinuousOn (fun v : ℝ => 1 / Real.log v) (Set.uIcc (2 : ℝ) t) := by
      rw [Set.uIcc_of_le h2t]
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine Real.continuousOn_log.mono ?_
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.1]
      · intro x hx
        exact ne_of_gt (Real.log_pos (by linarith [hx.1]))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2t).mp hcont.intervalIntegrable
  have hInt : ∀ σ ∈ G,
      MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        (MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)) := by
    intro σ hσG
    have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
      ⟨lt_of_le_of_lt (h2 σ hσG) hx.1, le_trans hx.2 (hbt σ hσG)⟩
    have h1 : MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        MeasureTheory.volume := (hIntOn.mono_set hsub).integrable_indicator measurableSet_Ioc
    exact h1.mono_measure MeasureTheory.Measure.restrict_le_self
  calc (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∫ v in Set.Ioc (2 : ℝ) t, (if Sf v then 1 / Real.log v else 0) :=
        intervalIntegral.integral_of_le h2t
    _ = ∫ v in Set.Ioc (2 : ℝ) t,
          ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine MeasureTheory.integral_congr_ae ?_
        have h : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)),
            (if Sf v then 1 / Real.log v else 0)
              = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hpt] with v hv hvt
          exact hv hvt
        exact h
    _ = ∑ σ ∈ G, ∫ v in Set.Ioc (2 : ℝ) t,
          (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v :=
        MeasureTheory.integral_finsetSum (s := G)
          (f := fun σ x => (Set.Ioc (a σ) (b σ)).indicator (fun y : ℝ => 1 / Real.log y) x) hInt
    _ = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
          ⟨lt_of_le_of_lt (h2 σ hσ) hx.1, le_trans hx.2 (hbt σ hσ)⟩
        rw [Set.inter_eq_right.mpr hsub]
        exact (intervalIntegral.integral_of_le (le_of_lt (hab σ hσ))).symm



/-- LEAF: The total error from summing over all admissible intervals, plus the O(1) error
from excluding p1 and p2, is bounded by C * (t/(p1 p2 p3)) * log(x)^(-A). -/
theorem s219f_total_error_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) :
    ∀ (A : ℝ), 0 < A → ∃ (C : ℝ), ∀ (x : ℝ), C ≤ x → ∀ (t : ℝ), x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ (p1 p2 p3 : ℕ), p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
          C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  intro A hA
  classical
  obtain ⟨CF, hCF⟩ := hpnt A hA
  have hε0 : (0 : ℝ) ≤ ε := le_of_lt hε
  have hc1 : 0 < upperC1 ε := s219f_c1_pos hε8
  have hc4 : 0 < upperC4 ε := s219f_c4_pos hε8
  have hAB : (0 : ℝ) < 400 * A / 11 := by positivity
  have hX0pos : (0 : ℝ) < (400 * A / 11) ^ (400 * A / 11) := Real.rpow_pos_of_pos hAB _
  have hT1 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A := by positivity
  have hT2 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
  set Cc : ℝ := (400 * A / 11) ^ (400 * A / 11) + |CF| +
      (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A +
      206 * ((2 : ℝ) ^ (205 : ℕ) + 1) + 8 with hCcdef
  refine ⟨Cc, fun x hxC t ht1 ht2 p1 p2 p3 hp1 hp2 hp3 => ?_⟩
  have hxC' := hxC
  rw [hCcdef] at hxC'
  have hxX0 : (400 * A / 11) ^ (400 * A / 11) ≤ x := by
    linarith [abs_nonneg CF, hT1, hT2, hX0pos.le, hxC']
  have hx8 : (8 : ℝ) ≤ x := by linarith [abs_nonneg CF, hT1, hT2, hX0pos.le, hxC']
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
  have hp3pos : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp3.pos
  have hp1two : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1.two_le
  have hp2two : (2 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hp2.two_le
  have hp3two : (2 : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast hp3.two_le
  set M : ℝ := (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) with hMdef
  have hM8 : (8 : ℝ) ≤ M := by
    have h2p : (0 : ℝ) ≤ (p2 : ℝ) := by linarith
    have h1 := mul_le_mul hp1two hp2two (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ (p1 : ℝ))
    have h2 := mul_le_mul h1 hp3two (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ (p1 : ℝ)) h2p)
    rw [hMdef]
    calc (8 : ℝ) = (2 * 2) * 2 := by norm_num
      _ ≤ ((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ) := h2
  have hM0 : (0 : ℝ) < M := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by linarith) ht1
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : (2 : ℝ) ≤ x ^ (11 / 20 : ℝ) := by
      have h2 : (2 : ℝ) ^ (20 / 11 : ℝ) ≤ x := by
        calc (2 : ℝ) ^ (20 / 11 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
          _ ≤ x := by linarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ = ((2 : ℝ) ^ (20 / 11 : ℝ)) ^ (11 / 20 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1
              norm_num
        _ ≤ x ^ (11 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [hYdef]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h2t : (2 : ℝ) ≤ t := by linarith
  have htM1 : t / M ≤ t := by
    rw [div_le_iff₀ hM0]; nlinarith
  let Sf : ℝ → Prop := fun v : ℝ => s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v
  have hSfmem : ∀ v : ℝ, Sf v ↔ s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v := fun v => Iff.rfl
  clear_value Sf
  have hInner : s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
      ∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0 := by
    unfold s219fInner
    apply intervalIntegral.integral_congr
    intro v _
    simp only [hSfmem v]
  rw [hInner]
  simp only [← hSfmem]
  -- consequences of admissibility, in the `M` notation
  have hadm : ∀ v : ℝ, Sf v → 2 < v ∧ v ≤ t / M ∧ (11 / 100) * Real.log x ≤ Real.log v := by
    intro v hv
    have h := s219f_adm_bounds hε0 hε8 hx1 ht1 hp1pos hp2pos hp3pos hp3two ((hSfmem v).mp hv)
    exact ⟨h.1, by rw [hMdef]; exact h.2.1, h.2.2⟩
  -- the endpoints
  let TH : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  let KS : Finset ℝ := ({Real.log (p1 : ℝ), Real.log (p2 : ℝ)} : Finset ℝ) ∪
    ({Real.log (p3 : ℝ), Real.log (p1 : ℝ) + Real.log (p2 : ℝ)} : Finset ℝ) ∪
    ({Real.log (p1 : ℝ) + Real.log (p3 : ℝ), Real.log (p2 : ℝ) + Real.log (p3 : ℝ)} : Finset ℝ)
  let S3 : Finset ℝ := ({(1 / 2 : ℝ)}) ∪
    ({(1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ)
  let Rs : Finset ℝ := ({(0 : ℝ)}) ∪
    ((S3.product KS).image (fun q : ℝ × ℝ => q.1 / q.2) ∪
      ((KS.product KS).image (fun q : ℝ × ℝ => TH / (2 * q.2 - q.1)) ∪
        (((({TH, -TH} : Finset ℝ).product KS).product KS).image
            (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + 3 * q.2)) ∪
          (((({TH, -TH} : Finset ℝ).product KS).product KS).image
            (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + q.2))))))
  let R : Finset ℝ := (({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
      ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ)) ∪
    Rs.image (fun r : ℝ => Real.exp (1 / r) / M)
  let G : Finset (Finset ℝ) := R.powerset.filter (fun σ =>
    ∃ v : ℝ, v ∉ R ∧ Sf v ∧ R.filter (fun ρ => ρ < v) = σ)
  let Aa : Finset ℝ → ℝ := fun σ => if h : σ.Nonempty then σ.max' h else 0
  let Bb : Finset ℝ → ℝ := fun σ => if h : (R \ σ).Nonempty then (R \ σ).min' h else 0
  have hAeqOf : ∀ σ (h : σ.Nonempty), Aa σ = σ.max' h := by
    intro σ h
    simp only [Aa]
    rw [dif_pos h]
  have hBeqOf : ∀ σ (h : (R \ σ).Nonempty), Bb σ = (R \ σ).min' h := by
    intro σ h
    simp only [Bb]
    rw [dif_pos h]
  -- membership of the fixed endpoints
  have h2R : (2 : ℝ) ∈ R := by simp [R]
  have hYMR : Y / M ∈ R := by simp [R]
  have htMR : t / M ∈ R := by simp [R]
  have hp3R : (p3 : ℝ) ∈ R := by simp [R]
  have hp3c1R : (p3 : ℝ) ^ (1 / upperC1 ε) / M ∈ R := by simp [R]
  have hp1c4R : (p1 : ℝ) ^ (1 / upperC4 ε) / M ∈ R := by simp [R]
  -- membership in `Rs`
  have h0Rs : (0 : ℝ) ∈ Rs := Finset.mem_union_left _ (Finset.mem_singleton_self 0)
  have himg1 : ∀ c ∈ S3, ∀ κ ∈ KS, c / κ ∈ Rs := by
    intro c hc κ hκ
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨(c, κ), Finset.mem_product.mpr ⟨hc, hκ⟩, rfl⟩
  have himg2 : ∀ a ∈ KS, ∀ b ∈ KS, TH / (2 * b - a) ∈ Rs := by
    intro a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have himg3 : ∀ c ∈ ({TH, -TH} : Finset ℝ), ∀ a ∈ KS, ∀ b ∈ KS,
      (2 + c) / (4 * a + 3 * b) ∈ Rs := by
    intro c hc a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))
    exact Finset.mem_image.mpr ⟨((c, a), b),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hb⟩, rfl⟩
  have himg4 : ∀ c ∈ ({TH, -TH} : Finset ℝ), ∀ a ∈ KS, ∀ b ∈ KS,
      (2 + c) / (4 * a + b) ∈ Rs := by
    intro c hc a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.mpr ⟨((c, a), b),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hb⟩, rfl⟩
  have hKSmem : Real.log (p1 : ℝ) ∈ KS ∧ Real.log (p2 : ℝ) ∈ KS ∧ Real.log (p3 : ℝ) ∈ KS ∧
      (Real.log (p1 : ℝ) + Real.log (p2 : ℝ) ∈ KS) ∧
      (Real.log (p1 : ℝ) + Real.log (p3 : ℝ) ∈ KS) ∧
      (Real.log (p2 : ℝ) + Real.log (p3 : ℝ) ∈ KS) := by
    refine ⟨by simp [KS], by simp [KS], by simp [KS], by simp [KS], by simp [KS], by simp [KS]⟩
  have hfacR : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R := by
    intro r hr
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

  -- structural facts about a cell of the family
  have hCell : ∀ σ ∈ G, σ ⊆ R ∧ σ.Nonempty ∧ (R \ σ).Nonempty ∧
      (2 ≤ Aa σ ∧ Aa σ < Bb σ ∧ Bb σ ≤ t ∧ Bb σ ≤ t / M ∧
        (11 / 100) * Real.log x ≤ Real.log (Bb σ)) := by
    intro σ hσG
    obtain ⟨hpow, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
    obtain ⟨hw2, hwtM, hwlog⟩ := hadm w hwS
    have hσR : σ ⊆ R := Finset.mem_powerset.mp hpow
    have h2in : (2 : ℝ) ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨h2R, hw2⟩
    have htMsdiff : t / M ∈ R \ σ := by
      refine Finset.mem_sdiff.mpr ⟨htMR, ?_⟩
      rw [← hwσ]
      exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hwtM)
    have h2inσ : (2 : ℝ) ∈ σ := hwσ ▸ h2in
    have hσne : σ.Nonempty := ⟨2, h2inσ⟩
    have hσne' : (R \ σ).Nonempty := ⟨t / M, htMsdiff⟩
    have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
    have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
    have hwcell : w ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') :=
      (s219f_cell_iff hσR hσne hσne').mp hwσ
    have h2A : 2 ≤ Aa σ := by
      rw [hAeq]
      exact σ.le_max' 2 h2inσ
    have hABlt : Aa σ < Bb σ := by
      rw [hAeq, hBeq]; exact lt_of_lt_of_le hwcell.1 hwcell.2
    have hBtM : Bb σ ≤ t / M := by
      rw [hBeq]
      exact (R \ σ).min'_le (t / M) htMsdiff
    have hBt : Bb σ ≤ t := le_trans hBtM htM1
    have hlogB : (11 / 100) * Real.log x ≤ Real.log (Bb σ) := by
      have h1 : w ≤ Bb σ := by rw [hBeq]; exact hwcell.2
      have h2 : Real.log w ≤ Real.log (Bb σ) := Real.log_le_log (by linarith) h1
      linarith
    exact ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM, hlogB⟩
  -- the cell of a point of `Sf`, and vice versa
  have hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (Aa σ) (Bb σ)) := by
    intro v hv hvR
    constructor
    · intro hS
      obtain ⟨hv2, hvtM, hvlog⟩ := hadm v hS
      have hσR : R.filter (fun ρ => ρ < v) ⊆ R := Finset.filter_subset _ _
      have hσne : (R.filter (fun ρ => ρ < v)).Nonempty :=
        ⟨2, Finset.mem_filter.mpr ⟨h2R, hv2⟩⟩
      have hσne' : (R \ R.filter (fun ρ => ρ < v)).Nonempty := by
        refine ⟨t / M, Finset.mem_sdiff.mpr ⟨htMR, ?_⟩⟩
        exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hvtM)
      have hcellmem : v ∈ Set.Ioc ((R.filter (fun ρ => ρ < v)).max' hσne)
          ((R \ R.filter (fun ρ => ρ < v)).min' hσne') :=
        (s219f_cell_iff hσR hσne hσne').mp rfl
      refine ⟨R.filter (fun ρ => ρ < v),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσR, v, hvR, hS, rfl⟩, ?_⟩
      have hAeq : Aa (R.filter (fun ρ => ρ < v)) = (R.filter (fun ρ => ρ < v)).max' hσne :=
        hAeqOf _ hσne
      have hBeq : Bb (R.filter (fun ρ => ρ < v)) =
          (R \ R.filter (fun ρ => ρ < v)).min' hσne' := hBeqOf _ hσne'
      rwa [hAeq, hBeq]
    · rintro ⟨σ, hσG, hvcell⟩
      obtain ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM', hlogB⟩ := hCell σ hσG
      obtain ⟨-, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
      have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
      have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
      have hvcell' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
        rwa [hAeq, hBeq] at hvcell
      have hrel := s219f_cell_hcell hvR hwR
        ((s219f_cell_iff hσR hσne hσne').mpr hvcell') hwσ
      have hwY : Y < M * w := ((hSfmem w).mp hwS).1
      have hw1 : 1 < M * w := lt_of_le_of_lt hY1 hwY
      have hv1 : 1 < M * v := by
        have hv2 : (2 : ℝ) < v := lt_of_le_of_lt h2A (by rw [hAeq]; exact hvcell'.1)
        nlinarith
      have key := s219f_adm_sat (R := R) (Rs := Rs) (KS := KS) (ε := ε) (x := x) (t := t)
        (p1 := (p1 : ℝ)) (p2 := (p2 : ℝ)) (p3 := (p3 : ℝ)) (v := v) (w := w)
        hM0 hc1 hc4 hp1pos hp3pos hv1 hw1 hrel hfacR h0Rs himg1 himg2 himg3 himg4
        hKSmem.1 hKSmem.2.1 hKSmem.2.2.1 hKSmem.2.2.2.1 hKSmem.2.2.2.2.1 hKSmem.2.2.2.2.2
        hYMR htMR hp3c1R hp1c4R hp3R
      exact (hSfmem v).mpr (key.mpr ((hSfmem w).mp hwS))
  -- uniqueness of the cell
  have huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (Aa σ) (Bb σ) → v ∈ Set.Ioc (Aa τ) (Bb τ) → σ = τ := by
    intro σ hσG τ hτG v hvσ hvτ
    obtain ⟨hσR, hσne, hσne', -⟩ := hCell σ hσG
    obtain ⟨hτR, hτne, hτne', -⟩ := hCell τ hτG
    have hvσ' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
      rwa [hAeqOf σ hσne, hBeqOf σ hσne'] at hvσ
    have hvτ' : v ∈ Set.Ioc (τ.max' hτne) ((R \ τ).min' hτne') := by
      rwa [hAeqOf τ hτne, hBeqOf τ hτne'] at hvτ
    rw [← (s219f_cell_iff hσR hσne hσne').mpr hvσ',
      (s219f_cell_iff hτR hτne hτne').mpr hvτ']
  -- the two abstract lemmas
  have hcnt := s219f_cell_count (R := R) (G := G) (a := Aa) (b := Bb) (Sf := Sf) (t := t)
    (le_of_lt ht0) (fun σ hσ => (hCell σ hσ).2.2.2.1)
    (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1)
    (fun v hv => (hadm v hv).1) hiff huniq
  have hint := s219f_cell_integral (R := R) (G := G) (a := Aa) (b := Bb) (Sf := Sf) (t := t)
    h2t (fun σ hσ => (hCell σ hσ).2.2.2.1)
    (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1) hiff huniq
  -- the error of a single cell
  have herr : ∀ σ ∈ G, |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
      ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| ≤
      |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
    intro σ hσG
    obtain ⟨-, -, -, h2A, hABlt, -, hBtM, hlogB⟩ := hCell σ hσG
    have hBb2 : (2 : ℝ) < Bb σ := lt_of_le_of_lt (by norm_num) (lt_of_le_of_lt h2A hABlt)
    have hlogpos : 0 < Real.log (Bb σ) := Real.log_pos (by linarith)
    have hL0 : (0 : ℝ) < (11 / 100) * Real.log x := by nlinarith
    have hBb0 : (0 : ℝ) ≤ Bb σ := by linarith
    have hlogA0 : (0 : ℝ) ≤ Real.log (Bb σ) ^ (-A) := Real.rpow_nonneg hlogpos.le _
    have hQ : (11 / 100 : ℝ) ^ (-A) = (100 / 11 : ℝ) ^ A := by
      rw [show (11 / 100 : ℝ) = (100 / 11)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 100 / 11),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100 / 11)]
      simp
    have hpow : Real.log (Bb σ) ^ (-A) ≤ (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : Real.log (Bb σ) ^ (-A) ≤ ((11 / 100) * Real.log x) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos hL0 hlogB (by linarith)
      have h2 : ((11 / 100) * Real.log x) ^ (-A) =
          (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
        rw [Real.mul_rpow (by norm_num) hlogx.le, hQ]
      rwa [h2] at h1
    have hmain := hCF (Aa σ) (Bb σ) h2A hABlt.le
    have hstep1 : CF * (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
        |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) := by
      have h1 : CF * ((Bb σ) * Real.log (Bb σ) ^ (-A)) ≤
          |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self CF) (mul_nonneg hBb0 hlogA0)
      calc CF * (Bb σ) * Real.log (Bb σ) ^ (-A)
          = CF * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := by ring
        _ ≤ |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := h1
        _ = |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) := by ring
    have hstep2 : |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
        |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
          (t / M) * ((100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) :=
        mul_le_mul hBtM hpow (Real.rpow_nonneg hlogpos.le _) (le_trans hBb0 hBtM)
      calc |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A)
          = |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := by ring
        _ ≤ |CF| * ((t / M) * ((100 / 11 : ℝ) ^ A * Real.log x ^ (-A))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg CF)
        _ = |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by ring
    exact le_trans hmain (le_trans hstep1 hstep2)
  -- the number of cells
  have hRcard205 : R.card ≤ 205 := by
    have hpair : ∀ a b : ℝ, ({a, b} : Finset ℝ).card ≤ 2 := by
      intro a b
      have h := Finset.card_insert_le a ({b} : Finset ℝ)
      have h2 : ({b} : Finset ℝ).card = 1 := Finset.card_singleton b
      omega
    have hsingle : ∀ a : ℝ, ({a} : Finset ℝ).card ≤ 1 := by
      intro a; rw [Finset.card_singleton]
    have hbase : ((({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
        ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ))).card ≤ 6 :=
      s219f_card_union3 (hpair _ _) (hpair _ _) (hpair _ _)
    have hS3c : S3.card ≤ 3 := by
      simp only [S3]
      exact s219f_card_union2 (hsingle (1 / 2)) (hpair _ _)
    have hKSc : KS.card ≤ 6 := by
      simp only [KS]
      exact s219f_card_union3 (hpair _ _) (hpair _ _) (hpair _ _)
    have hprod1 : ((S3.product KS).image (fun q : ℝ × ℝ => q.1 / q.2)).card ≤ 18 := by
      refine le_trans Finset.card_image_le ?_
      have hc : (S3.product KS).card = S3.card * KS.card := Finset.card_product S3 KS
      rw [hc]
      nlinarith [hS3c, hKSc]
    have hprod2 : ((KS.product KS).image (fun q : ℝ × ℝ => TH / (2 * q.2 - q.1))).card ≤ 36 := by
      refine le_trans Finset.card_image_le ?_
      have hc : (KS.product KS).card = KS.card * KS.card := Finset.card_product KS KS
      rw [hc]
      nlinarith [hKSc]
    have hinner : (({TH, -TH} : Finset ℝ).product KS).card ≤ 12 := by
      have hc : (({TH, -TH} : Finset ℝ).product KS).card =
          ({TH, -TH} : Finset ℝ).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hpair TH (-TH), hKSc]
    have hprod3 : (((({TH, -TH} : Finset ℝ).product KS).product KS).image
        (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + 3 * q.2))).card ≤ 72 := by
      refine le_trans Finset.card_image_le ?_
      have hc : ((({TH, -TH} : Finset ℝ).product KS).product KS).card =
          (({TH, -TH} : Finset ℝ).product KS).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hinner, hKSc]
    have hprod4 : (((({TH, -TH} : Finset ℝ).product KS).product KS).image
        (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + q.2))).card ≤ 72 := by
      refine le_trans Finset.card_image_le ?_
      have hc : ((({TH, -TH} : Finset ℝ).product KS).product KS).card =
          (({TH, -TH} : Finset ℝ).product KS).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hinner, hKSc]
    have hRsc : Rs.card ≤ 199 := by
      simp only [Rs]
      exact s219f_card_union5 (A0 := ({(0 : ℝ)})) (hsingle 0) hprod1 hprod2 hprod3 hprod4
    have himgc : (Rs.image (fun r : ℝ => Real.exp (1 / r) / M)).card ≤ Rs.card :=
      Finset.card_image_le
    have hunion := Finset.card_union_le
      (({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
        ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ))
      (Rs.image (fun r : ℝ => Real.exp (1 / r) / M))
    simp only [R]
    omega
  have hGc : G.card ≤ 2 ^ (205 : ℕ) := by
    have h1 : G.card ≤ R.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : R.powerset.card = 2 ^ R.card := Finset.card_powerset R
    have h3 : 2 ^ R.card ≤ 2 ^ (205 : ℕ) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hRcard205
    omega
  -- the sum of the cell errors
  have hsumErr : |(∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
      ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| ≤
      (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
    have hE0 : (0 : ℝ) ≤ |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : (0 : ℝ) < t / M := by positivity
      have h2 : (0 : ℝ) < Real.log x ^ (-A) := Real.rpow_pos_of_pos hlogx _
      have h3 : (0 : ℝ) < (100 / 11 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
      positivity
    have hrew : (∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
        ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v
        = ∑ σ ∈ G, ((((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v) := (Finset.sum_sub_distrib _ _).symm
    rw [hrew]
    have hGcast : (G.card : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) := by exact_mod_cast hGc
    calc |(∑ σ ∈ G, ((((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v))|
        ≤ ∑ σ ∈ G, |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ G, |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) :=
          Finset.sum_le_sum (fun σ hσ => herr σ hσ)
      _ = G.card * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hGcast hE0

  -- the target count differs from the count over `Sf` by at most two primes
  have hA1 : |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) -
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ)| ≤ 2 := by
    set A0 : Finset ℕ := ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
      (fun p4 : ℕ => Sf (p4 : ℝ)) with hA0def
    set A1 : Finset ℕ := ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
      (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ)) with hA1def
    have hsub : A1 ⊆ A0 := by
      intro p hp
      obtain ⟨hpPr, h1, h2, hSf⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpPr, hSf⟩
    have hc1 : A1.card ≤ A0.card := Finset.card_le_card hsub
    have hsub2 : A0 ⊆ A1 ∪ {p1, p2} := by
      intro p hp
      obtain ⟨hpPr, hSf⟩ := Finset.mem_filter.mp hp
      by_cases h : p ≠ p1 ∧ p ≠ p2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpPr, h.1, h.2, hSf⟩)
      · rcases not_and_or.mp h with h1 | h2
        · rw [not_not] at h1
          exact Finset.mem_union_right _ (by rw [h1]; simp)
        · rw [not_not] at h2
          exact Finset.mem_union_right _ (by rw [h2]; simp)
    have hc2 : A0.card ≤ A1.card + 2 := by
      have h1 : A0.card ≤ (A1 ∪ {p1, p2} : Finset ℕ).card := Finset.card_le_card hsub2
      have h3 : (A1 ∪ {p1, p2} : Finset ℕ).card ≤ A1.card + ({p1, p2} : Finset ℕ).card :=
        Finset.card_union_le _ _
      have h4 : ({p1, p2} : Finset ℕ).card ≤ 2 := by
        have h5 := Finset.card_insert_le p1 ({p2} : Finset ℕ)
        rw [Finset.card_singleton] at h5
        omega
      omega
    have e1 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) = (A1.card : ℝ) := by
      rw [hA1def]
    have e2 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ) = (A0.card : ℝ) := by
      rw [hA0def]
    have hlo : ((A1.card : ℝ) - (A0.card : ℝ)) ≥ -2 := by
      have hh : (A0.card : ℝ) ≤ (A1.card : ℝ) + 2 := by exact_mod_cast hc2
      linarith only [hh]
    have hhi : (A1.card : ℝ) - (A0.card : ℝ) ≤ 2 := by
      have hh : (A1.card : ℝ) ≤ (A0.card : ℝ) := by exact_mod_cast hc1
      linarith only [hh]
    rw [e1, e2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- triangle inequality for four steps
  have htri : ∀ a b c d e B1 B2 B3 B4 : ℝ, |a - b| ≤ B1 → |b - c| ≤ B2 → |c - d| ≤ B3 →
      |d - e| ≤ B4 → |a - e| ≤ B1 + B2 + B3 + B4 := by
    intro a b c d e B1 B2 B3 B4 r1 r2 r3 r4
    have q1 := abs_sub_le a b e
    have q2 := abs_sub_le b c e
    have q3 := abs_sub_le c d e
    linarith
  have hE0 : (0 : ℝ) ≤ |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg CF) (by positivity))
      (Real.rpow_nonneg (by norm_num) A)) (Real.rpow_nonneg hlogx.le _)
  -- the cell error sum dominates the count difference
  have hK1b : ((R.card + 1) * (G.card + 1) : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) :=
    s219f_card_bound (m := R.card) (k := G.card) (by omega) (by omega)
  -- the bound without the absorption
  have hAbs : |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) -
      (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)| ≤
      2 + 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) +
        (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
    have hlast : |(∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v) -
        (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)| ≤ 0 := by
      have hI : (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
          = ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v := by
        exact hint
      rw [hI]
      simp
    have hstep := htri
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ)
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ)
      (∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ))
      (∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v)
      ((∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0))
      2 ((R.card + 1) * (G.card + 1))
      ((2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))) 0
      hA1 hcnt hsumErr hlast
    linarith
  -- the final absorption
  by_cases hne : ∃ v : ℝ, Sf v
  · obtain ⟨v0, hv0⟩ := hne
    obtain ⟨hv02, hv0tM, hv0log⟩ := hadm v0 hv0
    have hXt : x ^ (11 / 100 : ℝ) ≤ t / M := by
      have hpos : (0 : ℝ) < t / M := by linarith
      have h1 : Real.log (x ^ (11 / 100 : ℝ)) ≤ Real.log (t / M) := by
        rw [Real.log_rpow hx0]
        refine le_trans ?_ (Real.log_le_log (by linarith) hv0tM)
        linarith only [hv0log]
      calc x ^ (11 / 100 : ℝ) = Real.exp (Real.log (x ^ (11 / 100 : ℝ))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (t / M)) := Real.exp_le_exp.mpr h1
        _ = t / M := Real.exp_log hpos
    have hXA : Real.log x ^ A ≤ x ^ (11 / 100 : ℝ) := s219f_log_pow_le hA hx1 hxX0
    set X : ℝ := (t / M) * Real.log x ^ (-A) with hXdef
    have hX1 : (1 : ℝ) ≤ X := by
      have hpA : (0 : ℝ) < Real.log x ^ A := Real.rpow_pos_of_pos hlogx A
      have hneg : Real.log x ^ (-A) = (Real.log x ^ A)⁻¹ := Real.rpow_neg hlogx.le A
      rw [hXdef, hneg, ← div_eq_mul_inv, le_div_iff₀ hpA, one_mul]
      exact le_trans hXA hXt
    have hX0'' : (0 : ℝ) ≤ X := by linarith
    refine le_trans hAbs ?_
    have hfin : 2 + 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) +
        (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
        ≤ Cc * (t / M) * Real.log x ^ (-A) := by
      have hCe : Cc * (t / M) * Real.log x ^ (-A) =
          (400 * A / 11) ^ (400 * A / 11) * X + |CF| * X +
          (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X +
          206 * ((2 : ℝ) ^ (205 : ℕ) + 1) * X + 8 * X := by
        rw [hCcdef, hXdef]; ring
      have hE1 : (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
          ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X := by
        have hK0 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) := by positivity
        have hA1' : |CF| ≤ |CF| + 1 := by linarith
        have hQ0 : (0 : ℝ) ≤ (100 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) A
        have h4 : (0 : ℝ) ≤ (100 / 11 : ℝ) ^ A * X := mul_nonneg hQ0 hX0''
        calc (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
            = (2 : ℝ) ^ (205 : ℕ) * |CF| * ((100 / 11 : ℝ) ^ A * X) := by
              rw [hXdef]; ring
          _ ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * ((100 / 11 : ℝ) ^ A * X) := by
              refine mul_le_mul_of_nonneg_right ?_ h4
              exact mul_le_mul_of_nonneg_left hA1' hK0
          _ = (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X := by ring
      have hstep1 : (2 : ℝ) ≤ 8 * X := by linarith
      have hstep2 : 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) ≤
          206 * ((2 : ℝ) ^ (205 : ℕ) + 1) * X := by
        have h0 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
        nlinarith
      have hz1 : (0 : ℝ) ≤ (400 * A / 11) ^ (400 * A / 11) * X := by
        have := hX0pos
        positivity
      have hz2 : (0 : ℝ) ≤ |CF| * X := by
        have := abs_nonneg CF
        positivity
      rw [hCe]
      linarith [hE1, hstep1, hstep2, hz1, hz2]
    exact hfin
  · push_neg at hne
    have hI0 : (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall (fun v _ => ?_))
      exact ite_eq_right (hne v)
    have hc0 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) = 0 := by
      have hempty : (((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
          (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro p hp
        exact hne (p : ℝ) (Finset.mem_filter.mp hp).2.2.2
      rw [hempty]
      simp
    rw [hc0, hI0]
    simp only [sub_zero, abs_zero]
    have hC0 : (0 : ℝ) ≤ Cc := by
      rw [hCcdef]
      have h1 : (0 : ℝ) ≤ (400 * A / 11) ^ (400 * A / 11) := hX0pos.le
      have h2 : (0 : ℝ) ≤ |CF| := abs_nonneg CF
      have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A := by
        positivity
      have h4 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
      linarith
    have h5 : (0 : ℝ) ≤ t / M := by positivity
    have h6 : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    exact mul_nonneg (mul_nonneg hC0 h5) h6



/-- ASSEMBLY: The inner prime count statement, proved from the leaves without open goals.
This has exactly the statement of `s219f_inner_prime_count` from the SPLIT file. -/
theorem s219f_inner_prime_count_F9758
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
          C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  intro A hA
  exact s219f_total_error_bound hε hε8 hpnt A hA

end LeanLab.BHP1997.Upper312Route
