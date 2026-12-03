/-
Split of `lemma10_reflection_sup` in LeanLab.BakerHarmanPintz1997.DecompJ381 into leaves.
P0069 page 24, the reflection step in the case L > qT, reference 24 eq. (21), with the polar
term of the principal character that the print omits. The sealed statement is unchanged and
is restated verbatim in `lemma10_reflection_sup_split`.

The split follows the two mechanisms of the bound.
Leaf 1, nonprincipal characters: partial summation from the cited Fujii, Gallagher and
Montgomery bound `DecompJ883.fgm_bound` over the block c1 F to c2 F, with qT below F, gives
O(log F) and no main term. HARD.
Leaf 2, the principal character: the same partial summation leaves the main term
phi(q)/q times the integral of y^(-1/2-it) over c1 F to c2 F, with an error O(log F). HARD.
Leaf 3, the size of that main term: at most K F^(1/2)/(1 + |t|), by the explicit
antiderivative y^(1/2-it)/(1/2-it) and the trivial bound. MEDIUM.
The assembly is a triangle inequality. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.DecompJ381

namespace LeanLab.BakerHarmanPintz1997
open Finset MeasureTheory
open scoped Real

set_option maxHeartbeats 2000000


/-! ### Private helpers: Abel summation on a block, and the dyadic prefix chain. -/

/-- Abel summation: a nonnegative decreasing weight costs only its initial value when all partial
sums of the inner sum are bounded. Verbatim from `Decomp90.abel_bound`, copied because this file
may not import that module. -/
private theorem abel_bound' (w : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k, 0 ≤ w k) (hanti : Antitone w)
    (hsum : ∀ k, k ≤ n → ‖∑ i ∈ range k, z i‖ ≤ B) :
    ‖∑ i ∈ range n, w i • z i‖ ≤ w 0 * B := by
  cases n with
  | zero => simpa using mul_nonneg (hw 0) hB
  | succ n =>
    rw [sum_range_by_parts w z (n + 1)]
    simp only [Nat.add_sub_cancel]
    calc
      _ ≤ ‖w n • ∑ i ∈ range (n + 1), z i‖ +
          ‖∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := norm_sub_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
          exact mul_le_mul_of_nonneg_left (hsum (n + 1) (le_refl _)) (hw n)
        · exact norm_sum_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i + 1)) * B := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hanti (Nat.le_succ i))), neg_sub]
        exact mul_le_mul_of_nonneg_left (hsum (i + 1) (by have := mem_range.mp hi; omega))
          (sub_nonneg.mpr (hanti (Nat.le_succ i)))
      _ = w 0 * B := by rw [← sum_mul, sum_range_sub']; ring

/-- Norm of a critical-line term with the weight built in. -/
private lemma norm_cpow_half {t : ℝ} {x : ℝ} (hx : 0 < x) :
    ‖(((x : ℝ)) : ℂ) ^ (-(half t))‖ = x ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-(half t)).re = -1 / 2 := by simp [half]; norm_num
  rw [hre]

/-- The shift identity behind summation by parts on a block of naturals. -/
private theorem sum_shift_Ioc {a : ℕ} {M : Type*} [AddCommMonoid M] (v : ℕ → M) (k : ℕ) :
    (∑ i ∈ range k, v (a + 1 + i)) = ∑ n ∈ Ioc a (a + k), v n := by
  conv_rhs => rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  rw [show a + k + 1 - (a + 1) = k by omega]

/-- Abel summation on a block `Ioc a b` with weight `n ^ (-1/2)`, the bound on prefix sums being
taken from the start `a` of the block. -/
private theorem abel_block {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hsum : ∀ k, k ≤ b - a → ‖∑ n ∈ Ioc a (a + k), f n‖ ≤ B) :
    ‖∑ n ∈ Ioc a b, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n‖ ≤
      (((a + 1 : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) * B := by
  let w : ℕ → ℝ := fun i => (((a + 1 + i : ℕ)) : ℝ) ^ (-1 / 2 : ℝ)
  have hw : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hanti : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hij (a + 1)) (by norm_num)
  have hsub : ∀ k, k ≤ b - a → ‖∑ i ∈ range k, f (a + 1 + i)‖ ≤ B := by
    intro k hk
    rw [sum_shift_Ioc f k]
    exact hsum k hk
  have h := abel_bound' w (fun i => f (a + 1 + i)) (b - a) hB hw hanti hsub
  have heq : (∑ i ∈ range (b - a), w i • f (a + 1 + i)) =
      ∑ n ∈ Ioc a b, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n := by
    rw [sum_shift_Ioc (fun n => ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) (b - a),
      Nat.add_sub_of_le hab]
  rw [heq] at h
  exact h

/-- The dyadic prefix chain: if the unweighted sum has bounded partial sums inside every dyadic
window `[N·2^k, N·2^(k+1)]`, then from `⌊N⌋` up to `N·2^K` it is bounded by `(K+1)` times that
bound. -/
private theorem dyadic_prefix (a : ℕ) (N : ℝ) (hN : 0 < N) (ha : a = ⌊N⌋₊) (f : ℕ → ℂ) (Q : ℝ)
    (hQ : 0 ≤ Q)
    (hblock : ∀ k : ℕ, ∀ u : ℝ, N * (2 : ℝ) ^ k ≤ u → u ≤ 2 * (N * (2 : ℝ) ^ k) →
      ‖∑ n ∈ Ioc ⌊N * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, f n‖ ≤ Q) :
    ∀ (K : ℕ) (v : ℕ), a ≤ v → (v : ℝ) ≤ N * (2 : ℝ) ^ K →
      ‖∑ n ∈ Ioc a v, f n‖ ≤ ((K : ℝ) + 1) * Q := by
  intro K
  induction K with
  | zero =>
    intro v hv hvN
    have hvle : v ≤ a := by
      rw [ha]
      exact Nat.le_floor (by simpa using hvN)
    have hempty : Ioc a v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro n hn
      have h1 := (mem_Ioc.mp hn).1
      have h2 := (mem_Ioc.mp hn).2
      omega)
    rw [hempty, sum_empty, norm_zero]
    simpa using hQ
  | succ K ih =>
    intro v hv hvN
    by_cases hsmall : (v : ℝ) ≤ N * (2 : ℝ) ^ K
    · have := ih v hv hsmall
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_right _ hQ
      push_cast
      linarith
    · simp only [not_le] at hsmall
      have hst : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ]; ring
      have hNk : N * (2 : ℝ) ^ K ≤ (v : ℝ) := le_of_lt hsmall
      have h2le : (v : ℝ) ≤ 2 * (N * (2 : ℝ) ^ K) := by
        rw [hst] at hvN
        linarith
      set m : ℕ := ⌊N * (2 : ℝ) ^ K⌋₊ with hmdef
      have hmv : m < v := by
        have h1 : (m : ℝ) ≤ N * (2 : ℝ) ^ K := Nat.floor_le (by positivity)
        have : (m : ℝ) < (v : ℝ) := lt_of_le_of_lt h1 hsmall
        exact_mod_cast this
      have ham : a ≤ m := by
        rw [ha]
        apply Nat.floor_mono
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      have hunion : Ioc a v = Ioc a m ∪ Ioc m v :=
        (Ioc_union_Ioc_eq_Ioc ham hmv.le).symm
      have hdisj : Disjoint (Ioc a m) (Ioc m v) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        have h1 := (mem_Ioc.mp hx).2
        have h2 := (mem_Ioc.mp hx').1
        omega
      rw [hunion, sum_union hdisj]
      have h1 := ih m ham (Nat.floor_le (by positivity))
      have h2 : ‖∑ n ∈ Ioc m v, f n‖ ≤ Q := by
        have hb := hblock K (v : ℝ) hNk h2le
        simpa [hmdef, Nat.floor_natCast] using hb
      calc ‖∑ x ∈ Ioc a m, f x + ∑ x ∈ Ioc m v, f x‖
          ≤ ‖∑ x ∈ Ioc a m, f x‖ + ‖∑ x ∈ Ioc m v, f x‖ := norm_add_le _ _
        _ ≤ ((K : ℝ) + 1) * Q + Q := add_le_add h1 h2
        _ = ((↑(K + 1) : ℝ) + 1) * Q := by push_cast; ring

/-- The analytic core of the nonprincipal reflection bound: the FGM bound inside every dyadic
window, chained along the windows, then Abel summation on `(⌊c1 F⌋, ⌈c2 F⌉]` with weight
`n ^ (-1/2)`; the extra `F ^ (1/2)` of the FGM bound is cancelled by that weight. -/
private theorem reflect_nonprincipal_bound
    (c1 c2 F : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 2 ≤ F) (hbig : 1 ≤ c1 * F)
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) {T t : ℝ} (hT : 2 < T)
    (hqT : (q : ℝ) * T < F) (ht : |t| ≤ T)
    (K0 : ℕ) (hK0 : c2 / c1 + 1 / (2 * c1) < (2 : ℝ) ^ K0)
    {χ : DirichletCharacter ℂ q}
    (hfgm : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2))) :
    ‖∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2) * Real.log F := by
  have hF0 : (0 : ℝ) < F := by linarith
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < c1 * F := by linarith
  set A : ℕ := ⌊c1 * F⌋₊ with hA
  set B : ℕ := ⌈c2 * F⌉₊ with hB
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) with hf
  set Q : ℝ := C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) with hQdef
  have harg : 1 < (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t, hq1]
  have hQ0 : 0 ≤ Q := by
    have hL : 0 < Real.log ((q : ℝ) * (|t| + 2)) := Real.log_pos harg
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hqpos.le _
    have h3 : (0 : ℝ) ≤ (|t| + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC h2) h3) hL.le
  have hblock : ∀ k : ℕ, ∀ u : ℝ, (c1 * F) * (2 : ℝ) ^ k ≤ u →
      u ≤ 2 * ((c1 * F) * (2 : ℝ) ^ k) → ‖∑ n ∈ Ioc ⌊(c1 * F) * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, f n‖ ≤ Q := by
    intro k u h1 h2
    have h1N : (1 : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ k := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hh := hfgm ((c1 * F) * (2 : ℝ) ^ k) u h1N h1 h2
    simpa [hf] using hh
  have hpre : ∀ (v : ℕ), A ≤ v → (v : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 →
      ‖∑ n ∈ Ioc A v, f n‖ ≤ ((K0 : ℝ) + 1) * Q := by
    intro v hv hvv
    exact dyadic_prefix A (c1 * F) hN0 (by rw [hA]) f Q hQ0 hblock K0 v hv hvv
  have hBA : A ≤ B := by
    have h2 : ⌊c1 * F⌋₊ ≤ ⌊c2 * F⌋₊ := Nat.floor_mono (by nlinarith)
    have h3 : ⌊c2 * F⌋₊ ≤ ⌈c2 * F⌉₊ := Nat.floor_le_ceil (c2 * F)
    rw [hA, hB]
    exact h2.trans h3
  have hBK : ((B : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
    have hceil : ((B : ℕ) : ℝ) < c2 * F + 1 := by
      rw [hB]
      exact Nat.ceil_lt_add_one (by positivity)
    have h1a : (c1 * F) * (c2 / c1) = c2 * F := by
      field_simp
    have h1b : (c1 * F) * (1 / (2 * c1)) = F / 2 := by
      field_simp
    have h1 : c2 * F + 1 ≤ (c1 * F) * (c2 / c1 + 1 / (2 * c1)) := by
      rw [mul_add, h1a, h1b]
      linarith
    have h2 : (c1 * F) * (c2 / c1 + 1 / (2 * c1)) < (c1 * F) * (2 : ℝ) ^ K0 :=
      mul_lt_mul_of_pos_left hK0 hN0
    linarith
  have hsum : ∀ k, k ≤ B - A → ‖∑ n ∈ Ioc A (A + k), f n‖ ≤ ((K0 : ℝ) + 1) * Q := by
    intro k _
    have hAk : A + k ≤ B := by omega
    have hAle : A ≤ A + k := Nat.le_add_right A k
    have hvv : ((A + k : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
      have h1 : ((A + k : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hAk
      linarith
    exact hpre (A + k) hAle hvv
  have habel := abel_block hBA f (by positivity) hsum
  have hterm : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n = χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by
    intro n hn
    have hAB : ((n : ℂ)) ^ ((-1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
        (n : ℂ) ^ (-(half t)) := by
      rw [← Complex.cpow_add]
      · congr 1
        unfold half
        push_cast
        ring
      · exact_mod_cast hn.ne'
    rw [hf]
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hcast : (((n : ℝ)) : ℂ) = (n : ℂ) := by norm_num
    rw [hcast]
    calc ((n : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) * (χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
        = χ (n : ZMod q) * ((n : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          ring
      _ = χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by rw [hAB]
  have hIoc : ‖∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) := by
    have hcongr : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) =
        ∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t)) := by
      apply sum_congr rfl
      intro n hn
      exact hterm n (lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp hn).1)
    rw [← hcongr]
    exact habel
  have hABlt : A < B := by
    have h1 : ((A : ℕ) : ℝ) ≤ c1 * F := by
      rw [hA]; exact Nat.floor_le hN0.le
    have h2 : c2 * F ≤ ((B : ℕ) : ℝ) := by
      rw [hB]; exact Nat.le_ceil _
    have h3 : c1 * F < c2 * F := by nlinarith
    have h4 : ((A : ℕ) : ℝ) < ((B : ℕ) : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
    exact_mod_cast h4
  have hIns : Ioc A B = insert B (Ioo A B) := by
    ext x
    simp only [mem_Ioc, mem_insert, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h
    · rintro (h | ⟨h1, h2⟩)
      · subst h
        exact ⟨hABlt, le_refl B⟩
      · exact ⟨h1, h2.le⟩
  have hnotin : B ∉ Ioo A B := by
    simp only [mem_Ioo]
    exact fun h => lt_irrefl B h.2
  have hsplit : (∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) =
      (∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) +
        χ (B : ZMod q) * (B : ℂ) ^ (-(half t)) := by
    rw [hIns, sum_insert hnotin, add_comm]
  have hcFpos : (0 : ℝ) < c2 * F := by positivity
  have hBpos : 0 < B := by
    rw [hB]
    exact Nat.ceil_pos.mpr hcFpos
  have hBc : ((B : ℕ) : ℂ) = (((B : ℕ) : ℝ) : ℂ) := by norm_num
  have hBterm : ‖χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖ ≤ 1 := by
    rw [norm_mul, hBc]
    have h1 : ‖χ (B : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2 : ‖(((B : ℕ) : ℝ) : ℂ) ^ (-(half t))‖ = ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hBpos)]
      have hre : (-(half t)).re = -1 / 2 := by simp [half]; norm_num
      rw [hre]
    have h3 : ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have h4 : (1 : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hBpos
      have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using h5
    rw [h2]
    nlinarith [norm_nonneg (χ (B : ZMod q))]
  have hIoo_le : ‖∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := by
    have h1 : (∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) =
        (∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) -
          χ (B : ZMod q) * (B : ℂ) ^ (-(half t)) := by
      rw [hsplit]
      ring
    rw [h1]
    calc ‖(∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))) -
          χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖
        ≤ ‖∑ n ∈ Ioc A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ +
          ‖χ (B : ZMod q) * (B : ℂ) ^ (-(half t))‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hIoc, hBterm]
  have hA1 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ (c1 * F) ^ (-1 / 2 : ℝ) := by
    have hcast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
    have h3 := Nat.lt_floor_add_one (c1 * F)
    have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
    have h1 : c1 * F ≤ ((A + 1 : ℕ) : ℝ) := by
      rw [hcast, hAcast]
      linarith
    exact Real.rpow_le_rpow_of_nonpos hN0 h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hq2 : (q : ℝ) * 2 < F := by nlinarith [hqT, hqpos, hT]
  have hqr : (q : ℝ) * (|t| + 1) ≤ 2 * F := by
    have h1 : (q : ℝ) * |t| ≤ (q : ℝ) * T := mul_le_mul_of_nonneg_left ht hqpos.le
    nlinarith [hqT, hq2]
  have hstep : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) ≤
      (2 / c1) ^ (1 / 2 : ℝ) := by
    have hX : (0 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by positivity
    have hXY : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) =
        ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow (le_of_lt hqpos) (by positivity : (0 : ℝ) ≤ |t| + 1)).symm
    have hYh : (0 : ℝ) < (c1 * F) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hYh
    have hcomb : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) *
        (c1 * F) ^ (1 / 2 : ℝ) = ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hN0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    rw [hXY, hcomb]
    have hmul : (2 / c1) * (c1 * F) = 2 * F := by field_simp
    have h2 : (2 / c1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (1 / 2 : ℝ) = (2 * F) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c1) hN0.le, hmul]
    rw [h2]
    exact Real.rpow_le_rpow hX hqr (by norm_num)
  have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (4 * F) := by
    apply Real.log_le_log (by positivity)
    have h1 : (q : ℝ) * (|t| + 2) = (q : ℝ) * (|t| + 1) + q := by ring
    rw [h1]
    linarith
  have hL0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := (Real.log_pos harg).le
  have hQbound : (c1 * F) ^ (-1 / 2 : ℝ) * Q ≤
      C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
    have hCs : 0 ≤ C * Real.log (4 * F) := by
      have hL4 : 0 ≤ Real.log (4 * F) := le_of_lt (Real.log_pos (by linarith))
      exact mul_nonneg hC hL4
    calc (c1 * F) ^ (-1 / 2 : ℝ) * Q
        = C * ((q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ)) *
            Real.log ((q : ℝ) * (|t| + 2)) := by
          rw [hQdef]; ring
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hstep hL0
          nlinarith [hC]
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog hCB
  have hlog4 : Real.log (4 * F) ≤ 4 * Real.log F := by
    rw [Real.log_mul (by norm_num) hF0.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
    linarith
  have hKnonneg : (0 : ℝ) ≤ ((K0 : ℝ) + 1) := by positivity
  calc ‖∑ n ∈ Ioo A B, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖
      ≤ ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := hIoo_le
    _ ≤ (c1 * F) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + 1 := by
        have := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ ((K0 : ℝ) + 1) * Q)
        linarith
    _ = ((K0 : ℝ) + 1) * ((c1 * F) ^ (-1 / 2 : ℝ) * Q) + 1 := by ring
    _ ≤ ((K0 : ℝ) + 1) * (C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F)) + 1 := by
        have := mul_le_mul_of_nonneg_left hQbound hKnonneg
        linarith
    _ ≤ ((K0 : ℝ) + 1) * (C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F)) + 1 := by
        have hBC : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
        have h1 : C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) ≤
            C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F) :=
          mul_le_mul_of_nonneg_left hlog4 hBC
        have h2 := mul_le_mul_of_nonneg_left h1 hKnonneg
        linarith
    _ = (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ)) * Real.log F + 1 := by ring
    _ ≤ (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2) * Real.log F := by
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log F := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2]
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hF]
        nlinarith [h1, hlogF]

/-- LEAF: page 24, nonprincipal case of the reflection step, partial summation from the cited
FGM bound reference 6 Theorem 1, `DecompJ883.fgm_bound`, on the block c1 F to c2 F. HARD.
For qT below F the FGM error q^(1/2) T^(1/2) log(qT) times F^(-1/2) is O(log F).
Non-vacuity: any modulus q at least 2 with a nonprincipal character, T = 3 and F large. -/
theorem leaf_reflection_nonprincipal :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F := by
  intro c1 c2 hc1 hc2
  obtain ⟨C, hC, hfgm⟩ := LeanLab.BakerHarmanPintz1997.DecompJ883.fgm_bound
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (c2 / c1 + 1 / (2 * c1))
    (by norm_num : (1 : ℝ) < 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKc1 : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hKc2 : (0 : ℝ) ≤ (c2 / c1 + 2) / Real.log 2 := by
    apply div_nonneg
    · positivity
    · exact hlog2.le
  refine ⟨4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2,
    by linarith, ?_⟩
  intro F c hF hq hT hqT e he hle hne
  have hF0 : (0 : ℝ) < F := by linarith
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
  rw [show (longDP c1 c2 F).eval e.2 (half e.1) =
      ∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)) by
    simp [DP.eval, longDP]]
  by_cases hcase : c1 * F < 1
  · have hA0 : ⌊c1 * F⌋₊ = 0 := by
      have h3 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) ≤ c1 * F := Nat.floor_le (le_of_lt (mul_pos hc1 hF0))
      have h4 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt h3 hcase
      have h5 : ⌊c1 * F⌋₊ < 1 := by exact_mod_cast h4
      omega
    rw [hA0]
    have hcard : (Ioo 0 ⌈c2 * F⌉₊).card ≤ ⌈c2 * F⌉₊ := by
      have hsub : Ioo 0 ⌈c2 * F⌉₊ ⊆ Finset.range ⌈c2 * F⌉₊ := by
        intro x hx
        simp only [mem_Ioo] at hx
        simp only [Finset.mem_range]
        omega
      calc (Ioo 0 ⌈c2 * F⌉₊).card ≤ (Finset.range ⌈c2 * F⌉₊).card :=
            Finset.card_le_card hsub
        _ = ⌈c2 * F⌉₊ := Finset.card_range _
    have hb1 : ∀ n ∈ Ioo 0 ⌈c2 * F⌉₊, ‖e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
      intro n hn
      have hn1 : 0 < n := (mem_Ioo.mp hn).1
      have hnc : ((n : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
      rw [norm_mul, hnc, norm_cpow_half (t := e.1) (by exact_mod_cast hn1)]
      have h1 : ‖e.2 (n : ZMod c.q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h3 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
        have h4 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h5
      have h5 : (0 : ℝ) ≤ ‖e.2 (n : ZMod c.q)‖ := norm_nonneg _
      have h6 : (0 : ℝ) ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hceil : ((⌈c2 * F⌉₊ : ℕ) : ℝ) < c2 * F + 1 := Nat.ceil_lt_add_one (by positivity)
    have hFlt : F < 1 / c1 := by
      rw [lt_div_iff₀ hc1]
      linarith
    have hcF : c2 * F < c2 / c1 := by
      have := mul_lt_mul_of_pos_left hFlt (hc1.trans hc2)
      rwa [show c2 * (1 / c1) = c2 / c1 by ring] at this
    have hBle : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤ c2 / c1 + 1 := by linarith
    have hmain : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤
        (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
          Real.log F := by
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hp : (0 : ℝ) ≤ c2 / c1 + 2 := by positivity
      have hge : c2 / c1 + 2 ≤ ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 2 = (c2 / c1 + 2) * 1 := by ring
          _ ≤ (c2 / c1 + 2) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
              field_simp
      have hle : (c2 / c1 + 2) / Real.log 2 ≤
          4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
        linarith
      have h1 : ((c2 / c1 + 2) / Real.log 2) * Real.log F ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right hle hlogF.le
      linarith
    have hpos : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
    have hBleK : c2 / c1 + 1 ≤
        (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
          Real.log F := by
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hp : (0 : ℝ) ≤ c2 / c1 + 2 := by linarith
      have hge : c2 / c1 + 2 ≤ ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 2 = (c2 / c1 + 2) * 1 := by ring
          _ ≤ (c2 / c1 + 2) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 2) / Real.log 2) * Real.log F := by
              field_simp
      have h2 : ((c2 / c1 + 2) / Real.log 2) ≤
          4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
        linarith
      have h3 : ((c2 / c1 + 2) / Real.log 2) * Real.log F ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right h2 hlogF.le
      linarith
    calc ‖∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖
        ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, ‖e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, (1 : ℝ) := sum_le_sum hb1
      _ = ((Ioo 0 ⌈c2 * F⌉₊).card : ℝ) := by simp
      _ ≤ ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ c2 / c1 + 1 := hBle
      _ ≤ _ := hBleK
  · have hbig : 1 ≤ c1 * F := le_of_not_gt hcase
    have hfgm' : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
        ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(e.1 : ℂ) * Complex.I)‖ ≤
          C * (c.q : ℝ) ^ (1 / 2 : ℝ) * (|e.1| + 1) ^ (1 / 2 : ℝ) *
            Real.log ((c.q : ℝ) * (|e.1| + 2)) := by
      intro N u h1 h2 h3
      have hh := hfgm c.q hq e.2 e.1 N u h1 h2 h3
      simp only [if_neg hne, zero_mul, zero_div, sub_zero] at hh
      exact hh
    have hmain := reflect_nonprincipal_bound c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0
      (χ := e.2) hfgm'
    refine hmain.trans ?_
    have h5 : 1 / Real.log 2 ≤ (c2 / c1 + 2) / Real.log 2 := by
      have hc2p : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ c2 / c1 + 2)
        (by positivity : (0 : ℝ) ≤ (Real.log 2)⁻¹)
    have h6 : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + 1 / Real.log 2 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (c2 / c1 + 2) / Real.log 2 := by
      linarith
    exact mul_le_mul_of_nonneg_right h6 hlogF.le



/-- The critical-line term as the weight `y ^ (-1/2)` times the pure phase. -/
private lemma cpow_half_eq (tt : ℝ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (-(half tt)) =
      Complex.ofReal (y ^ (-1 / 2 : ℝ)) * ((y : ℂ) ^ (-(tt : ℂ) * Complex.I)) := by
  rw [Complex.ofReal_cpow hy.le]
  have hcp : (y : ℂ) ^ (-(half tt)) =
      (y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * (y : ℂ) ^ (-(tt : ℂ) * Complex.I) := by
    rw [← Complex.cpow_add]
    · congr 1
      unfold half
      push_cast
      ring
    · exact_mod_cast hy.ne'
  rw [hcp]

/-- The pure phase has norm one on the positive axis. -/
private lemma norm_cpow_phase (tt : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (-(tt : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : (-(tt : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero]

/-- The mismatch between the stepped weight `n ^ (-1/2)` and the exact weight `y ^ (-1/2)`
across `(A, B]` is at most `A ^ (-1/2)`. -/
private lemma principal_mismatch (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (tt : ℝ) :
    ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), ((y : ℂ) ^ (-(tt : ℂ) * Complex.I))) -
      ∫ y in ((A : ℝ))..((B : ℝ)), ((y : ℂ) ^ (-(half tt)))‖ ≤ 1 := by
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (-(tt : ℂ) * Complex.I) with hg
  set hf : ℝ → ℂ := fun y => (y : ℂ) ^ (-(half tt)) with hhf
  have hnm : ∀ n ∈ Ioc A B, (1 : ℝ) ≤ (n : ℝ) - 1 := by
    intro n hn
    have h1 := (mem_Ioc.mp hn).1
    have h2' : (A : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
    have h2 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hint_g : ∀ n ∈ Ioc A B, IntervalIntegrable g volume ((n : ℝ) - 1) ((n : ℝ)) := by
    intro n hn
    rw [hg]
    exact intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))
  have hint_h : ∀ n ∈ Ioc A B, IntervalIntegrable hf volume ((n : ℝ) - 1) ((n : ℝ)) := by
    intro n hn
    rw [hhf]
    refine intervalIntegral.intervalIntegrable_cpow (Or.inr ?_)
    have h1 := hnm n hn
    rw [Set.uIcc_of_le (by linarith)]
    simp only [Set.mem_Icc, not_and, not_le]
    intro h2
    linarith
  have hadj : ∫ y in ((A : ℝ))..((B : ℝ)), hf y =
      ∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y := by
    have hmain := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ => ((k : ℝ) - 1)) (f := hf) (μ := volume) (m := A + 1) (n := B + 1)
      (by omega) ?_
    · rw [Ico_add_one_add_one_eq_Ioc] at hmain
      have h1 : ∀ k : ℕ, (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by
        intro k; push_cast; ring
      simp only [h1] at hmain
      exact hmain.symm
    · intro k hk
      have hkr : (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      have hkA : A < k := by
        simp only [Set.mem_Ico] at hk
        omega
      have hkB : k ≤ B := by
        simp only [Set.mem_Ico] at hk
        omega
      rw [hkr]
      exact hint_h k (mem_Ioc.mpr ⟨hkA, hkB⟩)
  have hstep : ∀ n ∈ Ioc A B,
      Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y) +
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
            Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
    intro n hn
    have h1 := hnm n hn
    have hup : ((n : ℝ) - 1) ≤ (n : ℝ) := by linarith
    have hEqOn : Set.EqOn
        (fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y - hf y)
        (fun y : ℝ => Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y)
        (Set.uIcc ((n : ℝ) - 1) ((n : ℝ))) := by
      intro y hy
      have hy0 : 0 < y := by
        rw [Set.uIcc_of_le hup] at hy
        linarith [hy.1]
      show Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * ((y : ℂ) ^ (-(tt : ℂ) * Complex.I)) -
          (y : ℂ) ^ (-(half tt)) =
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) *
          ((y : ℂ) ^ (-(tt : ℂ) * Complex.I))
      rw [cpow_half_eq tt hy0]
      push_cast
      ring
    have hsub : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        ((fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) - hf) y =
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
          Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y :=
      intervalIntegral.integral_congr hEqOn
    have hcg : IntervalIntegrable
        (fun y : ℝ => Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) volume
        ((n : ℝ) - 1) ((n : ℝ)) := (hint_g n hn).const_mul _
    have h3 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y =
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y :=
      intervalIntegral.integral_const_mul _ _
    have h5 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y - hf y) =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y) -
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y :=
      intervalIntegral.integral_sub hcg (hint_h n hn)
    have h4 : ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) * g y =
        (∫ y in ((n : ℝ) - 1)..((n : ℝ)), hf y) +
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
            Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
      simp only [Pi.sub_apply] at hsub
      rw [← hsub, h5]
      ring
    rw [← h3]
    exact h4
  have hsum_eq : (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
      ∫ y in ((A : ℝ))..((B : ℝ)), hf y =
      ∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y := by
    rw [hadj, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have := hstep n hn
    rw [this]
    ring
  rw [hsum_eq]
  have hpiece : ∀ n ∈ Ioc A B,
      ‖∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ ≤
        (((n : ℝ) - 1) ^ (-1 / 2 : ℝ) - (n : ℝ) ^ (-1 / 2 : ℝ)) := by
    intro n hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hnm n hn]
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hpt : ∀ y ∈ Set.uIoc ((n : ℝ) - 1) ((n : ℝ)),
        ‖Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ ≤
          (((n : ℝ) - 1) ^ (-1 / 2 : ℝ) - (n : ℝ) ^ (-1 / 2 : ℝ)) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy1 : ((n : ℝ) - 1) ≤ y := hy.1.le
      have hy2 : y ≤ (n : ℝ) := hy.2
      have hy0 : 0 < y := by linarith
      rw [hg, norm_mul, norm_cpow_phase tt hy0, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos]
      · have h1 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ y ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy0 hy2 (by norm_num)
        have h2 : y ^ (-1 / 2 : ℝ) ≤ ((n : ℝ) - 1) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hn1 hy1 (by norm_num)
        linarith
      · have h1 : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ y ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy0 hy2 (by norm_num)
        linarith
    have hlen : ((n : ℝ)) - ((n : ℝ) - 1) = 1 := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [hlen, abs_one, mul_one] at this
  have htel_eq : (∑ n ∈ Ioc A B,
      ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ)))) =
      (((A : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) - (((B : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [show Ioc A B = Ioc A (A + (B - A)) by rw [Nat.add_sub_of_le hAB],
      ← sum_shift_Ioc (fun n : ℕ =>
        ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ)))) (B - A)]
    have h2 : ∀ i : ℕ, A + 1 + i = A + (i + 1) := by intro i; omega
    have h1 : ∀ i : ℕ, (((A + (i + 1) : ℕ)) : ℝ) - 1 = (((A + i : ℕ)) : ℝ) := by
      intro i; push_cast; ring
    simp only [h2, h1]
    rw [Finset.sum_range_sub' (f := fun i : ℕ => (((A + i : ℕ)) : ℝ) ^ (-1 / 2 : ℝ))
      (n := B - A)]
    rw [Nat.add_sub_of_le hAB]
    simp
  calc ‖∑ n ∈ Ioc A B, ∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖
      ≤ ∑ n ∈ Ioc A B, ‖∫ y in ((n : ℝ) - 1)..((n : ℝ)),
        Complex.ofReal (((n : ℝ) ^ (-1 / 2 : ℝ)) - (y : ℝ) ^ (-1 / 2 : ℝ)) * g y‖ :=
          norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc A B, ((((n : ℝ) - 1) ^ (-1 / 2 : ℝ)) - ((n : ℝ) ^ (-1 / 2 : ℝ))) :=
        Finset.sum_le_sum hpiece
    _ = (((A : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) - (((B : ℕ)) : ℝ) ^ (-1 / 2 : ℝ) := htel_eq
    _ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have h2 : (0 : ℝ) < (A : ℝ) := by linarith
        have h3 : ((A : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
          have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1
            (by norm_num : (-1 / 2 : ℝ) ≤ 0)
          rwa [Real.one_rpow] at this
        have h4 : (0 : ℝ) ≤ ((B : ℝ)) ^ (-1 / 2 : ℝ) :=
          Real.rpow_nonneg (by positivity) _
        linarith


/-- Tiling: the integral over `(N0, v]` is the sum of its unit-interval integrals. -/
private lemma tiling (f : ℝ → ℂ) (N0 v : ℕ) (hv : N0 ≤ v)
    (hf : ∀ n ∈ Ioc N0 v, IntervalIntegrable f volume ((n : ℝ) - 1) ((n : ℝ))) :
    (∑ n ∈ Ioc N0 v, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), f y) =
      ∫ y in ((N0 : ℝ))..((v : ℝ)), f y := by
  have hmain := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => ((k : ℝ) - 1)) (f := f) (μ := volume) (m := N0 + 1) (n := v + 1)
    (by omega) ?_
  · rw [Ico_add_one_add_one_eq_Ioc] at hmain
    have h1 : ∀ k : ℕ, (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by
      intro k; push_cast; ring
    simp only [h1] at hmain
    exact hmain
  · intro k hk
    have hkr : (((k + 1 : ℕ)) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have hkA : N0 < k := by
      simp only [Set.mem_Ico] at hk
      omega
    have hkB : k ≤ v := by
      simp only [Set.mem_Ico] at hk
      omega
    rw [hkr]
    exact hf k (mem_Ioc.mpr ⟨hkA, hkB⟩)

/-- The principal-character reflection bound: the FGM comparison at the trivial character
inside every dyadic window, chained, then Abel summation on `(⌊c1 F⌋, ⌈c2 F⌉]`. -/
private theorem reflect_principal_bound
    (c1 c2 F : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 2 ≤ F) (hbig : 1 ≤ c1 * F)
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) {T t : ℝ} (hT : 2 < T)
    (hqT : (q : ℝ) * T < F) (ht : |t| ≤ T)
    (K0 : ℕ) (hK0 : c2 / c1 + 1 / (2 * c1) < (2 : ℝ) ^ K0)
    (hfgm : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I) -
        ((Nat.totient q : ℂ) / (q : ℂ)) * ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) :
    ‖(∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        (n : ℂ) ^ (-(half t))) -
      ((Nat.totient q : ℂ) / (q : ℂ)) * ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))‖ ≤
      (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2) *
        Real.log F := by
  have hF0 : (0 : ℝ) < F := by linarith
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < c1 * F := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  set A : ℕ := ⌊c1 * F⌋₊ with hA
  set B : ℕ := ⌈c2 * F⌉₊ with hB
  set cc : ℂ := (Nat.totient q : ℂ) / (q : ℂ) with hcc
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (-(t : ℂ) * Complex.I) with hg
  set ch : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q) with hch
  set z : ℕ → ℂ := fun n => ch n * g n - cc * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y with hz
  set Q : ℝ := C * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) with hQdef
  have harg : 1 < (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t, hq1]
  have hQ0 : 0 ≤ Q := by
    have hL : 0 < Real.log ((q : ℝ) * (|t| + 2)) := Real.log_pos harg
    have h2 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hqpos.le _
    have h3 : (0 : ℝ) ≤ (|t| + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC h2) h3) hL.le
  have hcc1 : ‖cc‖ ≤ 1 := by
    rw [hcc, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.totient_le q
  have hcc0 : (0 : ℝ) ≤ ‖cc‖ := norm_nonneg _
  have hgint : ∀ a b : ℝ, 1 ≤ a → IntervalIntegrable g volume a b := by
    intro a b _
    rw [hg]
    exact intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp))
  have hgnorm : ∀ y : ℝ, 1 ≤ y → ‖g y‖ ≤ 1 := by
    intro y hy
    rw [hg]
    rw [norm_cpow_phase t (by linarith)]
  -- the block bound for `z`
  have hzblock : ∀ k : ℕ, ∀ u : ℝ, (c1 * F) * (2 : ℝ) ^ k ≤ u →
      u ≤ 2 * ((c1 * F) * (2 : ℝ) ^ k) →
      ‖∑ n ∈ Ioc ⌊(c1 * F) * (2 : ℝ) ^ k⌋₊ ⌊u⌋₊, z n‖ ≤ Q + 1 := by
    intro k u h1 h2
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hNk1 : (1 : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ k := by nlinarith
    set Nk : ℝ := (c1 * F) * (2 : ℝ) ^ k with hNk
    set M : ℕ := ⌊Nk⌋₊ with hM
    have hM1' : (1 : ℕ) ≤ M := by
      rw [hM]
      exact Nat.le_floor (by simpa using hNk1)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1'
    have hMle : (M : ℝ) ≤ Nk := by
      rw [hM]
      exact Nat.floor_le (by linarith)
    have hMv : M ≤ ⌊u⌋₊ := by
      rw [hM]
      exact Nat.floor_mono h1
    have hulow : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
      have h3 : (M : ℝ) ≤ ((⌊u⌋₊ : ℕ) : ℝ) := by exact_mod_cast hMv
      linarith
    have htil : (∑ n ∈ Ioc M ⌊u⌋₊, ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) =
        ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y := by
      refine tiling g M ⌊u⌋₊ hMv ?_
      intro n hn
      have h3 := (mem_Ioc.mp hn).1
      have h4 : (2 : ℕ) ≤ n := by omega
      have h5 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      exact hgint _ _ (by linarith)
    have hzsum : (∑ n ∈ Ioc M ⌊u⌋₊, z n) =
        ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y) := by
      simp only [hz]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htil]
    have hMN : ⌊Nk⌋₊ = M := hM
    by_cases hcase : Nk ≤ (⌊u⌋₊ : ℝ)
    · rw [hzsum]
      -- FGM at the top of the window
      have hupper : (⌊u⌋₊ : ℝ) ≤ 2 * Nk := by
        have h5 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
        linarith
      have hfgmk := hfgm Nk (⌊u⌋₊ : ℝ) hNk1 hcase hupper
      rw [hMN, Nat.floor_natCast] at hfgmk
      -- split the integral at `Nk`
      have hsp : ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y =
          (∫ y in ((M : ℝ))..Nk, g y) + ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y :=
        (intervalIntegral.integral_add_adjacent_intervals (hgint _ _ hM1) (hgint _ _ hNk1)).symm
      have hid : (∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in ((M : ℝ))..((⌊u⌋₊ : ℝ)), g y =
          ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) +
            (-(cc * ∫ y in ((M : ℝ))..Nk, g y)) := by
        rw [hsp]
        ring
      rw [hid]
      have hstrip : ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 := by
        have hlen : |Nk - (M : ℝ)| ≤ 1 := by
          have h3 : Nk < (M : ℝ) + 1 := by
            rw [hM]
            exact Nat.lt_floor_add_one Nk
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (M : ℝ)) (b := Nk) (C := 1)
          (fun y hy => hgnorm y (by
            have h4 : y ∈ Set.uIoc (M : ℝ) Nk := hy
            rw [Set.uIoc_of_le (by linarith)] at h4
            linarith [h4.1]))
        calc ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 * |Nk - (M : ℝ)| := hnn
          _ ≤ 1 * 1 := by linarith
          _ = 1 := by ring
      have hstep1 : ‖((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) +
            (-(cc * ∫ y in ((M : ℝ))..Nk, g y))‖ ≤
          ‖(∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) - cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y‖ +
            ‖cc * ∫ y in ((M : ℝ))..Nk, g y‖ := by
        simpa using norm_add_le ((∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y) (-(cc * ∫ y in ((M : ℝ))..Nk, g y))
      have h1' : ‖(∑ n ∈ Ioc M ⌊u⌋₊, ch n * g n) -
          cc * ∫ y in Nk..((⌊u⌋₊ : ℝ)), g y‖ ≤ Q := by
        simpa [ch, hch, g, hg, cc, hcc, hQdef] using hfgmk
      have h2' : ‖cc * ∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖cc‖ * ‖∫ y in ((M : ℝ))..Nk, g y‖ ≤ 1 * 1 :=
              mul_le_mul hcc1 hstrip (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
      linarith
    · -- the sum is empty
      push_neg at hcase
      show ‖∑ n ∈ Ioc M ⌊u⌋₊, z n‖ ≤ Q + 1
      have hempty : Ioc M ⌊u⌋₊ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have h3 := (mem_Ioc.mp hn).1
        have h4 := (mem_Ioc.mp hn).2
        have h5 : (M : ℝ) < (n : ℝ) := by exact_mod_cast h3
        have h6 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast h4
        have h7 : Nk < (M : ℝ) + 1 := by
          rw [hM]
          exact Nat.lt_floor_add_one Nk
        have h8 : ((⌊u⌋₊ : ℕ) : ℝ) < Nk := hcase
        have h9 : ((⌊u⌋₊ : ℕ) : ℝ) < (M : ℝ) + 1 := lt_trans h8 h7
        have h10 : (⌊u⌋₊ : ℕ) < M + 1 := by exact_mod_cast h9
        omega
      rw [hempty, sum_empty, norm_zero]
      linarith

  have hpre : ∀ (v : ℕ), A ≤ v → (v : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 →
      ‖∑ n ∈ Ioc A v, z n‖ ≤ ((K0 : ℝ) + 1) * (Q + 1) := by
    intro v hv hvv
    exact dyadic_prefix A (c1 * F) hN0 (by rw [hA]) z (Q + 1) (by linarith) hzblock K0 v hv hvv
  have hBA : A ≤ B := by
    have h2 : ⌊c1 * F⌋₊ ≤ ⌊c2 * F⌋₊ := Nat.floor_mono (by nlinarith)
    have h3 : ⌊c2 * F⌋₊ ≤ ⌈c2 * F⌉₊ := Nat.floor_le_ceil (c2 * F)
    rw [hA, hB]
    exact h2.trans h3
  have hBK : ((B : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
    have hceil : ((B : ℕ) : ℝ) < c2 * F + 1 := by
      rw [hB]
      exact Nat.ceil_lt_add_one (by positivity)
    have h1a : (c1 * F) * (c2 / c1) = c2 * F := by field_simp
    have h1b : (c1 * F) * (1 / (2 * c1)) = F / 2 := by field_simp
    have h1 : c2 * F + 1 ≤ (c1 * F) * (c2 / c1 + 1 / (2 * c1)) := by
      rw [mul_add, h1a, h1b]
      linarith
    have h2 : (c1 * F) * (c2 / c1 + 1 / (2 * c1)) < (c1 * F) * (2 : ℝ) ^ K0 :=
      mul_lt_mul_of_pos_left hK0 hN0
    linarith
  have hsum : ∀ k, k ≤ B - A → ‖∑ n ∈ Ioc A (A + k), z n‖ ≤ ((K0 : ℝ) + 1) * (Q + 1) := by
    intro k _
    have hAk : A + k ≤ B := by omega
    have hAle : A ≤ A + k := Nat.le_add_right A k
    have hvv : ((A + k : ℕ) : ℝ) ≤ (c1 * F) * (2 : ℝ) ^ K0 := by
      have h1 : ((A + k : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hAk
      linarith
    exact hpre (A + k) hAle hvv
  have habel := abel_block hBA z (by positivity) hsum
  -- identify the Abel sum
  have habel' : ‖∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) := habel
  have hterm : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n = ch n * (n : ℂ) ^ (-(half t)) -
        cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
    intro n hn
    have hcast : (((n : ℕ)) : ℂ) = (((n : ℝ)) : ℂ) := by push_cast; ring
    have h1 : ((n : ℝ) ^ (-1 / 2 : ℝ)) • (ch n * g n) = ch n * (n : ℂ) ^ (-(half t)) := by
      rw [hg, Complex.real_smul, hcast, cpow_half_eq t (y := (n : ℝ)) (by exact_mod_cast hn)]
      ring
    have h2 : ((n : ℝ) ^ (-1 / 2 : ℝ)) • (cc * ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) =
        cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
      rw [Complex.real_smul]
      ring
    rw [hz]
    simp only
    rw [smul_sub, h1, h2]
  have hsumz : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n) =
      (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) -
        cc * (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
          ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) := by
    have hcongr : (∑ n ∈ Ioc A B, ((n : ℝ) ^ (-1 / 2 : ℝ)) • z n) =
        ∑ n ∈ Ioc A B, (ch n * (n : ℂ) ^ (-(half t)) -
          cc * (Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n (by
        have h3 := (mem_Ioc.mp hn).1
        have h4 : (1 : ℕ) ≤ A := by
          rw [hA]
          exact Nat.le_floor (n := 1) (by simpa using hbig)
        omega)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the mismatch lemma
  have hmis := principal_mismatch A B (by rw [hA]; exact_mod_cast Nat.le_floor (n := 1) (by simpa using hbig)) hBA t
  have hAm1 : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
  have hA1' : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
    have hle : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (A : ℝ) := by
        rw [hA]
        exact_mod_cast Nat.le_floor (n := 1) (by simpa using hbig)
      have hc : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
      linarith
    have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hle
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    rwa [Real.one_rpow] at this
  -- bound on `Q` scaled by the Abel weight
  have hq2 : (q : ℝ) * 2 < F := by nlinarith [hqT, hqpos, hT]
  have hqr : (q : ℝ) * (|t| + 1) ≤ 2 * F := by
    have h1 : (q : ℝ) * |t| ≤ (q : ℝ) * T := mul_le_mul_of_nonneg_left ht hqpos.le
    nlinarith [hqT, hq2]
  have hstep2 : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) ≤
      (2 / c1) ^ (1 / 2 : ℝ) := by
    have hX : (0 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by positivity
    have hXY : (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) =
        ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hqpos.le (by positivity : (0 : ℝ) ≤ |t| + 1)).symm
    have hYh : (0 : ℝ) < (c1 * F) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hYh
    have hcomb : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ) *
        (c1 * F) ^ (1 / 2 : ℝ) = ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hN0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    rw [hXY, hcomb]
    have hmul : (2 / c1) * (c1 * F) = 2 * F := by field_simp
    have h2 : (2 / c1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (1 / 2 : ℝ) = (2 * F) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / c1) hN0.le, hmul]
    rw [h2]
    exact Real.rpow_le_rpow hX hqr (by norm_num)
  have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (4 * F) := by
    apply Real.log_le_log (by positivity)
    have h1 : (q : ℝ) * (|t| + 2) = (q : ℝ) * (|t| + 1) + q := by ring
    rw [h1]
    linarith
  have hL0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := (Real.log_pos harg).le
  have hQbound : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q ≤
      4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F := by
    have hAinv : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ (c1 * F) ^ (-1 / 2 : ℝ) := by
      have hcast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
      have h3 := Nat.lt_floor_add_one (c1 * F)
      have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
      have h1 : c1 * F ≤ ((A + 1 : ℕ) : ℝ) := by
        rw [hcast, hAcast]
        linarith
      exact Real.rpow_le_rpow_of_nonpos hN0 h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hlog4 : Real.log (4 * F) ≤ 4 * Real.log F := by
      rw [Real.log_mul (by norm_num) hF0.ne']
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
      linarith
    calc ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q
        ≤ (c1 * F) ^ (-1 / 2 : ℝ) * Q :=
          mul_le_mul_of_nonneg_right hAinv hQ0
      _ = C * ((q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * (c1 * F) ^ (-1 / 2 : ℝ)) *
            Real.log ((q : ℝ) * (|t| + 2)) := by
          rw [hQdef]; ring
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hstep2 hL0
          nlinarith [hC]
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log (4 * F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hlog hCB
      _ ≤ C * (2 / c1) ^ (1 / 2 : ℝ) * (4 * Real.log F) := by
          have hCB : 0 ≤ C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left hlog4 hCB
          linarith
      _ = 4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F := by ring
  -- the integral endpoint shift
  have hA0' : (1 : ℕ) ≤ A := by
    rw [hA]
    exact Nat.le_floor (n := 1) (by simpa using hbig)
  have hA0 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA0'
  have hmem : ∀ a b : ℝ, 0 < a → a ≤ b → (0 : ℝ) ∉ Set.uIcc a b := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1]
  have hleA : ((A : ℝ)) ≤ c1 * F := by rw [hA]; exact Nat.floor_le hN0.le
  have hleAB : c1 * F ≤ c2 * F := by nlinarith
  have hleB : c2 * F ≤ ((B : ℝ)) := by rw [hB]; exact Nat.le_ceil _
  have hintA : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      ((A : ℝ)) (c1 * F) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ (by linarith : (0:ℝ) < (A:ℝ)) hleA))
  have hintAB : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      (c1 * F) (c2 * F) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ hN0 hleAB))
  have hintB : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-(half t))) volume
      (c2 * F) ((B : ℝ)) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (hmem _ _ (by nlinarith [hN0, hc1, hc2]) hleB))
  have hstripA : ‖∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hle : ((A : ℝ)) ≤ c1 * F := hleA
    have hlen : |c1 * F - (A : ℝ)| ≤ 1 := by
      have h3 := Nat.lt_floor_add_one (c1 * F)
      have hAcast : ((A : ℕ) : ℝ) = ⌊c1 * F⌋₊ := by rw [hA]
      rw [abs_of_nonneg (by linarith), hAcast]
      linarith
    have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((A : ℝ))) (b := c1 * F) (C := 1)
      (fun y hy => by
        have hy1 : (1 : ℝ) ≤ y := by
          rw [Set.uIoc_of_le hle] at hy
          linarith [hy.1]
        rw [norm_cpow_half (t := t) (by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hy1
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h)
    calc ‖∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))‖ ≤ 1 * |c1 * F - (A : ℝ)| := hnn
      _ ≤ 1 * 1 := by linarith
      _ = 1 := by ring
  have hstripB : ‖∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hle : c2 * F ≤ ((B : ℝ)) := hleB
    have hlen : |((B : ℝ)) - c2 * F| ≤ 1 := by
      have h3 : ((B : ℕ) : ℝ) < c2 * F + 1 := by
        rw [hB]
        exact Nat.ceil_lt_add_one (by positivity)
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hnn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c2 * F) (b := ((B : ℝ))) (C := 1)
      (fun y hy => by
        have hy1 : (1 : ℝ) ≤ y := by
          rw [Set.uIoc_of_le hle] at hy
          nlinarith [hc1, hc2, hF, hy.1]
        rw [norm_cpow_half (t := t) (by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hy1
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h)
    calc ‖∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 * |((B : ℝ)) - c2 * F| := hnn
      _ ≤ 1 * 1 := by linarith
      _ = 1 := by ring
  -- the whole difference of the two integrals is the sum of the two strips
  have hdiffl : ‖(∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
      (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))‖ ≤ 2 := by
    have h1 : ∫ y in ((A : ℝ))..(c2 * F), (y : ℂ) ^ (-(half t)) =
        (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))) +
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)) :=
      (intervalIntegral.integral_add_adjacent_intervals hintA hintAB).symm
    have h2 : ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)) =
        (∫ y in ((A : ℝ))..(c2 * F), (y : ℂ) ^ (-(half t))) +
          ∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hintA.trans hintAB) hintB).symm
    have hid : (∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
        (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))) =
        (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t))) +
          (∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t))) := by
      rw [h2, h1]
      ring
    rw [hid]
    have h3 := norm_add_le (∫ y in ((A : ℝ))..(c1 * F), (y : ℂ) ^ (-(half t)))
      (∫ y in (c2 * F)..((B : ℝ)), (y : ℂ) ^ (-(half t)))
    linarith
  -- `Ioc` sum to `Ioo` sum
  have hIoo_eq : (∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) =
      (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - ch B * (B : ℂ) ^ (-(half t)) := by
    have hABlt : A < B := by
      have h1 : ((A : ℕ) : ℝ) ≤ c1 * F := by rw [hA]; exact Nat.floor_le hN0.le
      have h2 : c2 * F ≤ ((B : ℕ) : ℝ) := by rw [hB]; exact Nat.le_ceil _
      have h3 : c1 * F < c2 * F := by nlinarith
      have h4 : ((A : ℕ) : ℝ) < ((B : ℕ) : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
      exact_mod_cast h4
    have hIns : Ioc A B = insert B (Ioo A B) := by
      ext x
      simp only [mem_Ioc, mem_insert, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h2 with h | h
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl h
      · rintro (h | ⟨h1, h2⟩)
        · subst h
          exact ⟨hABlt, le_refl B⟩
        · exact ⟨h1, h2.le⟩
    have hnotin : B ∉ Ioo A B := by
      simp only [mem_Ioo]
      exact fun h => lt_irrefl B h.2
    have hsum := Finset.sum_insert hnotin (f := fun n => ch n * (n : ℂ) ^ (-(half t)))
    rw [← hIns] at hsum
    rw [hsum]
    ring
  have hBterm : ‖ch B * (B : ℂ) ^ (-(half t))‖ ≤ 1 := by
    have hBpos : 0 < B := by
      rw [hB]
      exact Nat.ceil_pos.mpr (by positivity)
    have hBc : ((B : ℕ) : ℂ) = (((B : ℕ) : ℝ) : ℂ) := by norm_num
    rw [hch, hBc, norm_mul]
    have h1 : ‖(1 : DirichletCharacter ℂ q) (B : ZMod q)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have h2 : ‖(((B : ℕ) : ℝ) : ℂ) ^ (-(half t))‖ = ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) :=
      norm_cpow_half (by exact_mod_cast hBpos)
    have h3 : ((B : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have h4 : (1 : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hBpos
      have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using h5
    rw [h2]
    nlinarith [norm_nonneg ((1 : DirichletCharacter ℂ q) (B : ZMod q))]
  -- the middle bound
  have hm2 : ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
      ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 := by
    simpa [hg] using hmis
  have hmid : ‖(∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
      ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤
      ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 1 := by
    have hab := habel'
    rw [hsumz] at hab
    have hid2 : (∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
        ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)) =
        ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y)) +
        cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) := by
      ring
    rw [hid2]
    have h4 : ‖cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)))‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖cc‖ * ‖(∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
              ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ ≤ 1 * 1 :=
            mul_le_mul hcc1 hm2 (norm_nonneg _) (by norm_num)
        _ = 1 := by ring
    have h3 := norm_add_le ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          (∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y))
      (cc * ((∑ n ∈ Ioc A B, Complex.ofReal ((n : ℝ) ^ (-1 / 2 : ℝ)) *
            ∫ y in ((n : ℝ) - 1)..((n : ℝ)), g y) -
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))))
    linarith
  refine le_trans (b := ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 6) ?_ ?_
  · -- triangle inequality
    have htri : ‖(∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
        ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))‖ ≤
        ‖(∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))‖ + 1 +
          1 * 2 := by
      have hid : (∑ n ∈ Ioo A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)) =
          ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
            ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) +
          (-(ch B * (B : ℂ) ^ (-(half t)))) +
          cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
            (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))) := by
        rw [hIoo_eq]
        ring
      rw [hid]
      have h1 := norm_add_le ((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t)))
        (-(ch B * (B : ℂ) ^ (-(half t))))
      have h2 := norm_add_le (((∑ n ∈ Ioc A B, ch n * (n : ℂ) ^ (-(half t))) - cc *
          ∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) +
          (-(ch B * (B : ℂ) ^ (-(half t)))))
        (cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
          (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t)))))
      have hn1 : ‖-(ch B * (B : ℂ) ^ (-(half t)))‖ ≤ 1 := by
        rw [norm_neg]; exact hBterm
      have hn2 : ‖cc * ((∫ y in ((A : ℝ))..((B : ℝ)), (y : ℂ) ^ (-(half t))) -
          (∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half t))))‖ ≤ 1 * 2 := by
        rw [norm_mul]
        exact mul_le_mul hcc1 hdiffl (norm_nonneg _) (by norm_num)
      linarith
    linarith [htri, hmid]
  · -- the constant
    have hQb := hQbound
    have hK1 : (0 : ℝ) ≤ ((K0 : ℝ) + 1) := by positivity
    have hmidb : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) + 6 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F + ((K0 : ℝ) + 1) + 6 := by
      have h1 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) ≤
          ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) + ((K0 : ℝ) + 1) := by
        have h2 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * (Q + 1)) =
            ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) +
              ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((K0 : ℝ) + 1) := by ring
        rw [h2]
        have h3 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * ((K0 : ℝ) + 1) ≤ 1 * ((K0 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hA1' hK1
        linarith
      have h4 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) ≤
          ((K0 : ℝ) + 1) * (4 * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F) := by
        have h5 : ((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (((K0 : ℝ) + 1) * Q) =
            ((K0 : ℝ) + 1) * (((A + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * Q) := by ring
        rw [h5]
        exact mul_le_mul_of_nonneg_left hQb hK1
      linarith
    have hfin : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) * Real.log F +
        ((K0 : ℝ) + 1) + 6 ≤ (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2) * Real.log F := by
      have h2 : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
      have h5 : (0 : ℝ) < (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
      have h6 : (4 + (K0 : ℝ) + 6) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log F := by
        calc (4 + (K0 : ℝ) + 6) = (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log 2 := by
              rw [div_mul_cancel₀]
              exact ne_of_gt hlog2
          _ ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 * Real.log F :=
              mul_le_mul_of_nonneg_left h2 h5.le
      linarith
    linarith [hmidb, hfin]

/-- LEAF: page 24, principal case of the reflection step: the long sum minus its polar main
term phi(q)/q times the integral of y^(-1/2-it) over c1 F to c2 F is O(log F), by partial
summation from `DecompJ883.fgm_bound` at the principal character. HARD.
Non-vacuity: q = 1, the trivial character, T = 3 and F large. -/
theorem leaf_reflection_principal_error :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1) -
        ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half e.1)))‖ ≤ K * Real.log F := by
  intro c1 c2 hc1 hc2
  obtain ⟨C, hC, hfgm⟩ := LeanLab.BakerHarmanPintz1997.DecompJ883.fgm_bound
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (c2 / c1 + 1 / (2 * c1))
    (by norm_num : (1 : ℝ) < 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2pos : (0 : ℝ) < c2 := hc1.trans hc2
  refine ⟨(4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
      (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
    have h3 : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
      apply div_nonneg _ hlog2.le
      have h4 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
      have h5 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
      linarith
    linarith
  intro F c hF hq hT hqT e he hle heq
  have hF0 : (0 : ℝ) < F := by linarith
  have hlogF : 0 < Real.log F := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log F := Real.log_le_log (by norm_num) hF
  have hqpos : (0 : ℝ) < c.q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ c.q := by exact_mod_cast hq
  rw [show (longDP c1 c2 F).eval e.2 (half e.1) =
      ∑ n ∈ Ioo ⌊c1 * F⌋₊ ⌈c2 * F⌉₊, e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)) by
    simp [DP.eval, longDP]]
  rw [heq]
  have hcc1 : ‖((Nat.totient c.q : ℂ) / (c.q : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hqpos]
    exact_mod_cast Nat.totient_le c.q
  by_cases hcase : c1 * F < 1
  · -- degenerate range: at most `⌈c2 F⌉` terms
    have hA0 : ⌊c1 * F⌋₊ = 0 := by
      have h3 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) ≤ c1 * F :=
        Nat.floor_le (le_of_lt (mul_pos hc1 hF0))
      have h4 : ((⌊c1 * F⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt h3 hcase
      have h5 : ⌊c1 * F⌋₊ < 1 := by exact_mod_cast h4
      omega
    rw [hA0]
    have hnn : ∀ n ∈ Ioo 0 ⌈c2 * F⌉₊,
        ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
      intro n hn
      have hn1 : 0 < n := (mem_Ioo.mp hn).1
      rw [norm_mul]
      have h1 : ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one _ _
      have h2 : ‖(n : ℂ) ^ (-(half e.1))‖ ≤ 1 := by
        rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring,
          norm_cpow_half (t := e.1) (by exact_mod_cast hn1)]
        have h4 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h5 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h4
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        simpa using h5
      have h6 : (0 : ℝ) ≤ ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q)‖ := norm_nonneg _
      have h7 : (0 : ℝ) ≤ ‖(n : ℂ) ^ (-(half e.1))‖ := norm_nonneg _
      nlinarith
    have hcard : (Ioo 0 ⌈c2 * F⌉₊).card ≤ ⌈c2 * F⌉₊ := by
      have hsub : Ioo 0 ⌈c2 * F⌉₊ ⊆ Finset.range ⌈c2 * F⌉₊ := by
        intro x hx
        simp only [mem_Ioo] at hx
        simp only [Finset.mem_range]
        omega
      calc (Ioo 0 ⌈c2 * F⌉₊).card ≤ (Finset.range ⌈c2 * F⌉₊).card :=
            Finset.card_le_card hsub
        _ = ⌈c2 * F⌉₊ := Finset.card_range _
    have hIle : ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ (c2 - c1) / c1 := by
      have hlen : c1 * F ≤ c2 * F := by nlinarith
      have hpos : (0 : ℝ) < c1 * F := mul_pos hc1 hF0
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := c1 * F) (b := c2 * F) (C := (c1 * F) ^ (-1 / 2 : ℝ))
        (f := fun y : ℝ => (y : ℂ) ^ (-(half e.1)))
        (fun y hy => by
          have hy1 : c1 * F ≤ y := by
            rw [Set.uIoc_of_le hlen] at hy
            exact hy.1.le
          have hy0 : 0 < y := lt_of_lt_of_le hpos hy1
          rw [show ((y : ℂ)) = (((y : ℝ)) : ℂ) by push_cast; ring,
            norm_cpow_half (t := e.1) hy0]
          exact Real.rpow_le_rpow_of_nonpos hpos hy1 (by norm_num : (-1 / 2 : ℝ) ≤ 0))
      have hlen2 : |c2 * F - c1 * F| = (c2 - c1) * F := by
        rw [abs_of_nonneg (by nlinarith)]
        ring
      have h2 : (c1 * F) ^ (-1 / 2 : ℝ) * ((c2 - c1) * F) ≤ (c2 - c1) / c1 := by
        have h3 : (c1 * F) ^ (-1 / 2 : ℝ) = ((c1 * F) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
          exact Real.rpow_neg hpos.le (1 / 2)
        have h4 : (c1 * F) ^ (1 / 2 : ℝ) = Real.sqrt (c1 * F) := (Real.sqrt_eq_rpow _).symm
        rw [h3, h4, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hc1]
        have h7 : c1 * F ≤ Real.sqrt (c1 * F) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [hpos, hcase.le]
        have h8 : (0 : ℝ) ≤ c2 - c1 := by linarith
        calc (c2 - c1) * F * c1 = (c2 - c1) * (c1 * F) := by ring
          _ ≤ (c2 - c1) * Real.sqrt (c1 * F) := mul_le_mul_of_nonneg_left h7 h8
      calc ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖
          ≤ (c1 * F) ^ (-1 / 2 : ℝ) * |c2 * F - c1 * F| := h
        _ = (c1 * F) ^ (-1 / 2 : ℝ) * ((c2 - c1) * F) := by rw [hlen2]
        _ ≤ (c2 - c1) / c1 := h2
    have hBle : ((⌈c2 * F⌉₊ : ℕ) : ℝ) ≤ c2 / c1 + 1 := by
      have h1 : ((⌈c2 * F⌉₊ : ℕ) : ℝ) < c2 * F + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : c2 * F < c2 / c1 := by
        have h3 : F < 1 / c1 := by
          rw [lt_div_iff₀ hc1]
          linarith
        calc c2 * F < c2 * (1 / c1) := mul_lt_mul_of_pos_left h3 hc2pos
          _ = c2 / c1 := by ring
      linarith
    have hmainbound : ‖(∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
        (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))) -
        ((Nat.totient c.q : ℂ) / (c.q : ℂ)) * ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤
        (c2 / c1 + 1) + (c2 - c1) / c1 := by
      have h1 : ‖(∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
          (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)))‖ ≤
          ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by
        calc ‖∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
              (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖
            ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
              ‖(1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Ioo 0 ⌈c2 * F⌉₊, (1 : ℝ) := Finset.sum_le_sum hnn
          _ = ((Ioo 0 ⌈c2 * F⌉₊).card : ℝ) := by simp
          _ ≤ ((⌈c2 * F⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ‖((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ (c2 - c1) / c1 := by
        rw [norm_mul]
        calc ‖((Nat.totient c.q : ℂ) / (c.q : ℂ))‖ *
              ‖∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1))‖ ≤ 1 * ((c2 - c1) / c1) :=
              mul_le_mul hcc1 hIle (norm_nonneg _) (by norm_num)
          _ = (c2 - c1) / c1 := by ring
      have h3 := norm_sub_le (∑ n ∈ Ioo 0 ⌈c2 * F⌉₊,
          (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1)))
        (((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
          ∫ y in (c1 * F)..(c2 * F), (y : ℂ) ^ (-(half e.1)))
      linarith
    have hfinal : (c2 / c1 + 1) + (c2 - c1) / c1 ≤
        ((4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) *
          Real.log F := by
      have hp : (0 : ℝ) ≤ c2 / c1 + 1 + (c2 - c1) / c1 := by
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      have hd : 1 ≤ Real.log F / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        linarith
      have hge : c2 / c1 + 1 + (c2 - c1) / c1 ≤
          ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F := by
        calc c2 / c1 + 1 + (c2 - c1) / c1 = (c2 / c1 + 1 + (c2 - c1) / c1) * 1 := by ring
          _ ≤ (c2 / c1 + 1 + (c2 - c1) / c1) * (Real.log F / Real.log 2) :=
              mul_le_mul_of_nonneg_left hd hp
          _ = ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F := by
              field_simp
      have hp2 : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        apply div_nonneg _ hlog2.le
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      have hxyz : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
          (4 + (K0 : ℝ) + 6) / Real.log 2 := by
        have ha : (0 : ℝ) ≤ 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) := by positivity
        have hb : (0 : ℝ) ≤ (4 + (K0 : ℝ) + 6) / Real.log 2 := by positivity
        linarith
      have hle : ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) ≤
          (4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
            (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        linarith
      have h1 : ((c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) * Real.log F ≤
          ((4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) +
            (4 + (K0 : ℝ) + 6) / Real.log 2) + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2) *
            Real.log F := mul_le_mul_of_nonneg_right hle hlogF.le
      linarith
    linarith [hmainbound, hfinal]
  · -- the main range
    have hbig : 1 ≤ c1 * F := le_of_not_gt hcase
    have hfgm' : ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
        ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, (1 : DirichletCharacter ℂ c.q) (n : ZMod c.q) *
            (n : ℂ) ^ (-(e.1 : ℂ) * Complex.I) -
          ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
            ∫ y in N..u, (y : ℂ) ^ (-(e.1 : ℂ) * Complex.I)‖ ≤
          C * (c.q : ℝ) ^ (1 / 2 : ℝ) * (|e.1| + 1) ^ (1 / 2 : ℝ) *
            Real.log ((c.q : ℝ) * (|e.1| + 2)) := by
      intro N u h1 h2 h3
      have hh := hfgm c.q hq (1 : DirichletCharacter ℂ c.q) e.1 N u h1 h2 h3
      simp only [↓reduceIte] at hh
      simpa using hh
    have hmain := reflect_principal_bound c1 c2 F hc1 hc2 hF hbig hC.le hq hT hqT hle K0 hK0 hfgm'
    refine hmain.trans ?_
    have h5 : (4 + (K0 : ℝ) + 6) / Real.log 2 ≤
        (4 + (K0 : ℝ) + 6) / Real.log 2 + (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
      have hp : (0 : ℝ) ≤ (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by
        apply div_nonneg _ hlog2.le
        have h1 : (0 : ℝ) < c2 / c1 := div_pos hc2pos hc1
        have h2 : (0 : ℝ) < (c2 - c1) / c1 := div_pos (by linarith) hc1
        linarith
      linarith
    have h6 : 4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2 ≤
        4 * ((K0 : ℝ) + 1) * C * (2 / c1) ^ (1 / 2 : ℝ) + (4 + (K0 : ℝ) + 6) / Real.log 2 +
          (c2 / c1 + 1 + (c2 - c1) / c1) / Real.log 2 := by linarith [h5]
    exact mul_le_mul_of_nonneg_right h6 hlogF.le


/-- LEAF: page 24, the polar main term is at most K F^(1/2)/(1 + |t|). MEDIUM.
The integral equals the difference of y^(1/2-it)/(1/2-it) at the two ends, of size at most
2 (c2 F)^(1/2)/|1/2 - it|, and |1/2 - it| is at least (1 + |t|)/3; phi(q)/q is at most 1.
Non-vacuity: an explicit bound for every real t and every F at least 2. -/
theorem leaf_reflection_polar_size :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (q : ℕ), 2 ≤ F → 1 ≤ q → ∀ t : ℝ,
    ‖((Nat.totient q : ℂ) / (q : ℂ)) *
        ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half t)))‖ ≤
      K * (F ^ (1 / 2 : ℝ) / (1 + |t|)) := by
  intro c1 c2 hc1 hc2
  refine ⟨3 * (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)), ?_, ?_⟩
  · have := Real.rpow_nonneg hc1.le (1 / 2 : ℝ)
    have := Real.rpow_nonneg (hc1.trans hc2).le (1 / 2 : ℝ)
    linarith
  intro F q hF hq t
  have hF0 : 0 < F := by linarith
  have hc20 : 0 < c2 := hc1.trans hc2
  set r : ℂ := -(half t) with hr
  have hr1 : r + 1 = 1 / 2 - t * Complex.I := by rw [hr, half]; ring
  have hre : (r + 1).re = 1 / 2 := by rw [hr1]; simp
  have him : (r + 1).im = -t := by rw [hr1]; simp
  have hrre : -1 < r.re := by
    have : r.re = (r + 1).re - 1 := by simp
    rw [this, hre]; norm_num
  have hn1 : (1 / 2 : ℝ) ≤ ‖r + 1‖ := by
    have := Complex.abs_re_le_norm (r + 1); rw [hre] at this
    linarith [le_abs_self (1 / 2 : ℝ)]
  have hn2 : |t| ≤ ‖r + 1‖ := by
    have := Complex.abs_im_le_norm (r + 1); rwa [him, abs_neg] at this
  have hnpos : 0 < ‖r + 1‖ := by linarith
  have hnorm : (1 + |t|) / 3 ≤ ‖r + 1‖ := by linarith
  -- phi(q)/q has norm at most 1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : ‖((Nat.totient q : ℂ) / (q : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hq0]
    exact_mod_cast Nat.totient_le q
  rw [integral_cpow (Or.inl hrre), norm_mul]
  have hb : ‖((c2 * F : ℝ) : ℂ) ^ (r + 1)‖ = c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      Real.mul_rpow hc20.le hF0.le]
  have ha : ‖((c1 * F : ℝ) : ℂ) ^ (r + 1)‖ = c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      Real.mul_rpow hc1.le hF0.le]
  have hdiff : ‖((((c2 * F : ℝ) : ℂ) ^ (r + 1) - ((c1 * F : ℝ) : ℂ) ^ (r + 1)) / (r + 1))‖ ≤
      (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * F ^ (1 / 2 : ℝ) / ((1 + |t|) / 3) := by
    rw [norm_div]
    have hnum := norm_sub_le (((c2 * F : ℝ) : ℂ) ^ (r + 1)) (((c1 * F : ℝ) : ℂ) ^ (r + 1))
    rw [hb, ha] at hnum
    have h0 : 0 < (1 + |t|) / 3 := by positivity
    calc _ ≤ (c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ)) /
          ‖r + 1‖ := div_le_div_of_nonneg_right hnum hnpos.le
      _ ≤ (c2 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ)) /
          ((1 + |t|) / 3) := div_le_div_of_nonneg_left (by positivity) h0 hnorm
      _ = _ := by ring
  calc _ ≤ 1 * ((c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * F ^ (1 / 2 : ℝ) / ((1 + |t|) / 3)) :=
        mul_le_mul hphi hdiff (norm_nonneg _) zero_le_one
    _ = 3 * (c2 ^ (1 / 2 : ℝ) + c1 ^ (1 / 2 : ℝ)) * (F ^ (1 / 2 : ℝ) / (1 + |t|)) := by
        have : 0 < 1 + |t| := by positivity
        field_simp

/-- `lemma10_reflection_sup`, verbatim. CONDITIONAL ON `leaf_reflection_nonprincipal`,
`leaf_reflection_principal_error` and `leaf_reflection_polar_size`. -/
theorem lemma10_reflection_sup_split :
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, 0 ≤ K ∧
  ∀ (F : ℝ) (c : Cfg), 2 ≤ F → 1 ≤ c.q → 2 < c.T → (c.q : ℝ) * c.T < F →
    ∀ e ∈ c.S, |e.1| ≤ c.T →
      (e.2 ≠ 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤ K * Real.log F) ∧
      (e.2 = 1 → ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        K * (Real.log F + F ^ (1 / 2 : ℝ) / (1 + |e.1|))) := by
  intro c1 c2 hc1 hc2
  obtain ⟨K1, hK1, h1⟩ := leaf_reflection_nonprincipal c1 c2 hc1 hc2
  obtain ⟨K2, hK2, h2⟩ := leaf_reflection_principal_error c1 c2 hc1 hc2
  obtain ⟨K3, hK3, h3⟩ := leaf_reflection_polar_size c1 c2 hc1 hc2
  refine ⟨K1 + K2 + K3, by positivity, ?_⟩
  intro F c hF hq hT hqT e he het
  have hlog : 0 ≤ Real.log F := Real.log_nonneg (by linarith)
  have hP : 0 ≤ F ^ (1 / 2 : ℝ) / (1 + |e.1|) := by positivity
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have := h1 F c hF hq hT hqT e he het hne
    nlinarith
  · have hE := h2 F c hF hq hT hqT e he het heq
    have hM := h3 F c.q hF hq e.1
    set I : ℂ := ((Nat.totient c.q : ℂ) / (c.q : ℂ)) *
      ∫ y in (c1 * F)..(c2 * F), ((y : ℂ) ^ (-(half e.1)))
    have htri : ‖(longDP c1 c2 F).eval e.2 (half e.1)‖ ≤
        ‖(longDP c1 c2 F).eval e.2 (half e.1) - I‖ + ‖I‖ := by
      have := norm_add_le ((longDP c1 c2 F).eval e.2 (half e.1) - I) I
      rwa [sub_add_cancel] at this
    nlinarith

#print axioms leaf_reflection_nonprincipal
#print axioms leaf_reflection_principal_error
#print axioms leaf_reflection_polar_size
#print axioms lemma10_reflection_sup_split

end LeanLab.BakerHarmanPintz1997
