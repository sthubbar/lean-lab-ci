import LeanLab.HelfgottMajor.S16LargeCount

/-!
S16 large side unit, fifth pass, built on S16LargeCount, branch large-count-p6. Split of the two
MEDIUM LEAFs `S16LargeCount.lemma_16_9_one_sided` and `S16LargeCount.lemma_16_9_one_sided_zeta`:
book Part IV draft of 2020-04-01, Lemma 16.9, page 431, on one half plane, for any nonnegative
antitone f, boundary term kept. The proof of Lemma 16.9 has two parts, and each becomes a LEAF:

* LEAF `abel_antitone_le`, MEDIUM: the partial summation itself, with no zeros and no
  characters: finitely many points above T with nonnegative weights whose counting function is
  at most c + U(t) - U(T), U' = u nonnegative, against a nonnegative antitone f, sum to at most
  c f(T) plus the integral of f u.
* LEAF `up_count_le`, MEDIUM: the count increment on one half plane, with BOTH errors kept, from
  ZeroCount1623.book_zero_count at t, by a right limit, and at T.
* LEAF `up_count_le_zeta`, MEDIUM: the same for q = 1 from the count of Trudgian 2012.
* PROVED `one_sided_of_count`: Lemma 16.9 on one half plane from `abel_antitone_le` and any
  count increment bound of the shape c + M(t) - M(T) + (log t - log T)/4, with
  U(t) = M(t) + (log t)/4, whose derivative is exactly countDensity.
* PROVED `lemma_16_9_one_sided_S16`, `lemma_16_9_one_sided_zeta_S16`, rfl checks.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16OneSided
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailLemma43

/-- LEAF: book Part IV, Lemma 16.9, page 431, the integration by parts of its proof, as a
statement on finite sums with no zeros: points h_i above T with weights w_i >= 0 whose counting
function up to t is at most c + U(t) - U(T), where U has the continuous nonnegative derivative
u on [T, oo) and c >= 0, summed against a nonnegative antitone f, give at most
c f(T) + the integral of f u over (T, oo). MEDIUM.
Route: sort the distinct heights t_1 < ... < t_n; Abel summation gives the sum of
C_k (f(t_k) - f(t_(k+1))) with C_k the counting function and f(t_(n+1)) = 0; bound C_k by
c + U(t_k) - U(T), sum back by parts, and use f(t_k) <= f on (t_(k-1), t_k]. -/
theorem abel_antitone_le {ι : Type*} (S : Finset ι) (h w : ι → ℝ) {T c : ℝ} (f U u : ℝ → ℝ)
    (hc : 0 ≤ c) (hh : ∀ i ∈ S, T < h i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hderiv : ∀ x, T ≤ x → HasDerivAt U (u x) x) (hucont : ContinuousOn u (Set.Ici T))
    (hu : ∀ t, T ≤ t → 0 ≤ u t)
    (hfu : IntegrableOn (fun t => f t * u t) (Set.Ioi T))
    (hcount : ∀ t, T < t → (∑ i ∈ S.filter (fun i => h i ≤ t), w i) ≤ c + (U t - U T)) :
    ∑ i ∈ S, w i * f (h i) ≤ c * f T + ∫ t in Set.Ioi T, f t * u t := by
  sorry

/-- LEAF: book Part IV, proof of Lemma 16.9, page 431, the count step on one half plane: the
zeros of L(s, chi), chi primitive mod q, with ordinate in (T, t], with multiplicity, number at
most M(t) - M(T) + E(t) + E(T), M = bookMain, E = bookError, for 1 <= T < t. MEDIUM.
Stated for any finite set of such zeros. Route: ZeroCount1623.bookCount counts with half weight
at the end heights, so the zeros in (T, t] number at most bookCount(t') - bookCount(T) for every
t' above t; ZeroCount1623.book_zero_count at t' and T, and t' tends to t by continuity. -/
theorem up_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T t : ℝ} (hT : 1 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) := by
  sorry

/-- LEAF: book Part IV, proof of Lemma 16.9, page 431, the count step on one half plane for
q = 1, zeta, with the count of book Part I display 3.62 and the first line of 3.63, Trudgian
2012, the LEAF `BookZeroSplit1122.zeta_362_363_first`: the zeros with ordinate in (T, t] number
at most M(t) - M(T) + (0.17 log t + 2) + (0.17 log T + 2) for 100 <= T < t. MEDIUM.
Route as for `up_count_le`; the shift 7/8 cancels in the difference, and
5/(48 pi t) + 0.068/t^3 is below 0.002 for t >= 100. -/
theorem up_count_le_zeta (χ : DirichletCharacter ℂ 1)
    {T t : ℝ} (hT : 100 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain 1 t - ZeroCount1623.bookMain 1 T) +
        ((0.17 * log t + 2) + (0.17 * log T + 2)) := by
  sorry

/-- PROVED. The derivative of M(t) + (log t)/4, M = bookMain, is the density of P0014 display
4.35, page 41, `TailIntegral123.countDensity`, for t above 0. -/
theorem hasDerivAt_main_add_log (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (TailIntegral123.countDensity q x) x := by
  have h1 := Prep1121TailRepair.hasDerivAt_bookMain q hx
  have h2 := (hasDerivAt_log hx.ne').const_mul (0.25 : ℝ)
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  have e : TailIntegral123.countDensity q x =
      Prep1121TailRepair.mainDensity q x + 1 / (4 * x) := rfl
  have e3 : (0.25 : ℝ) * x⁻¹ = 1 / (4 * x) := by
    rw [one_div, mul_inv]
    ring
  rw [e, e3]

/-- PROVED. The density of display 4.35 is nonnegative for q >= 1 and t >= 100. -/
theorem countDensity_nonneg (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : 0 < t := by linarith
  have hpi := pi_le_four
  have hpi0 := pi_pos
  have hqt : t ≤ q * t := by nlinarith
  have h1 : (1 : ℝ) ≤ q * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : 0 ≤ log (q * t / (2 * π)) := log_nonneg h1
  unfold TailIntegral123.countDensity
  have h3 : 0 ≤ 1 / (2 * π) * log (q * t / (2 * π)) := mul_nonneg (by positivity) h2
  have h4 : 0 ≤ 1 / (4 * t) := by positivity
  linarith

/-- PROVED from the LEAF `abel_antitone_le`: book Lemma 16.9, page 431, on one half plane for
any nonnegative antitone f, from any bound of the count increment of the shape
c + M(t) - M(T) + (log t - log T)/4, with the boundary term c f(T) kept. Here
U(t) = M(t) + (log t)/4 has derivative countDensity, so no density comparison is left. -/
theorem one_sided_of_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : 100 ≤ T) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T))
    (hcount : ∀ (S : Finset (UpIdx χ T)) (t : ℝ), T < t →
      (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
        c + ((ZeroCount1623.bookMain q t + 0.25 * log t) -
          (ZeroCount1623.bookMain q T + 0.25 * log T))) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hfin : ∀ S : Finset (UpIdx χ T),
      ∑ ρ ∈ S, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im ≤
        (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
    intro S
    have h := abel_antitone_le S (fun ρ : UpIdx χ T => ρ.val.im)
      (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ))
      (T := T) (c := c) f (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (fun t => TailIntegral123.countDensity q t) hc
      (fun ρ _ => ρ.property.2.2.2) (fun ρ _ => Nat.cast_nonneg _) hanti hnn
      (fun x hx => hasDerivAt_main_add_log q (by linarith))
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => countDensity_nonneg q (hT.trans ht)) hint
      (fun t ht => hcount S t ht)
    exact h.trans (le_of_eq (add_comm _ _))
  have hnn' : 0 ≤ fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im := by
    intro ρ
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ ρ.property.2.2.2.le)
  exact ⟨summable_of_sum_le hnn' hfin, Real.tsum_le_of_sum_le hnn' hfin⟩

/-- PROVED from the LEAFs `abel_antitone_le` and `up_count_le`. The exact statement of the
MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided`: book Lemma 16.9, page 431, one half plane,
any nonnegative antitone f, boundary term kept. -/
theorem lemma_16_9_one_sided_S16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 100 ≤ T) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) +
        2 * f T * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hE0 : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    have : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
    linarith
  obtain ⟨hs, hb⟩ := one_sided_of_count χ (c := 2 * ZeroCount1623.bookError q T) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := up_count_le χ hχ hT1 ht S
      have ht0 : (0 : ℝ) < t := by linarith
      have hq0 : (0 : ℝ) < q := by linarith
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      have e1 : log ((q : ℝ) * t) = log q + log t := log_mul hq0.ne' ht0.ne'
      have e2 : log ((q : ℝ) * T) = log q + log T := log_mul hq0.ne' hT0.ne'
      unfold ZeroCount1623.bookError at h ⊢
      rw [e1, e2] at h
      rw [e2]
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided =
    type_of% @lemma_16_9_one_sided_S16 := rfl

/-- PROVED from the LEAFs `abel_antitone_le` and `up_count_le_zeta`. The exact statement of
the MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided_zeta`: book Lemma 16.9 on one half plane
for q = 1 with the count of Trudgian 2012. -/
theorem lemma_16_9_one_sided_zeta_S16 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 100 ≤ T)
    (f : ℝ → ℝ) (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t)
      (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * f T * (0.17 * log T + 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlT : 0 ≤ log T := log_nonneg (by linarith)
  obtain ⟨hs, hb⟩ := one_sided_of_count χ (c := 2 * (0.17 * log T + 2)) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := up_count_le_zeta χ hT ht S
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided_zeta =
    type_of% @lemma_16_9_one_sided_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16OneSided

#print axioms LeanLab.HelfgottMajor.S16OneSided.hasDerivAt_main_add_log
#print axioms LeanLab.HelfgottMajor.S16OneSided.countDensity_nonneg
#print axioms LeanLab.HelfgottMajor.S16OneSided.one_sided_of_count
#print axioms LeanLab.HelfgottMajor.S16OneSided.lemma_16_9_one_sided_S16
#print axioms LeanLab.HelfgottMajor.S16OneSided.lemma_16_9_one_sided_zeta_S16
