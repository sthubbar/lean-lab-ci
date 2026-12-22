/-
Split of the OPEN target `upper_self_scaled_conditions` of Upper312RouteSelfScaled into three
leaves, with an assembly that has the target's statement verbatim and uses no sorry.

The target asks for conditions iii and iv of page 3 for the self scaled upper coefficient: the
short-interval character distribution clause at the density v1 plus the deleted integral, and the
short-interval mean square clause at that same density.

Leaf 1: condition iii for the principal character, the density statement.
Leaf 2: condition iii for the non-principal characters, the uniform character sum estimate on every
short initial segment.
Leaf 3: condition iii implies condition iv for this coefficient.

Leaf 2 is PROVED here: the block of private helpers below, up to the leaves, is the development of
`LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution` (sorry-free, but it imports
this file, so it cannot be imported back), transplanted verbatim: the page 53 four term identity,
the g, h, j and kept k character sums of the self scaled coefficient against a non-principal
character, and their assembly. It uses the single extra import `LeanLab.BHP1997.RoughFamily514`,
which carries display 5.17 of page 51.

This file adds no definition, changes no existing file, and leaves the sealed statements untouched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Upper312RouteSelfScaled
import LeanLab.BHP1997.RoughFamily514

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators

/-! ## Transplanted helpers: the non-principal case, proved upstream -/

/-! ### Elementary complex bookkeeping used by the assembly -/

/-- A sum of four alternating complex pieces is the alternating sum of the four sums. -/
private lemma sum_four_sub (s : Finset ℕ) (f g h k : ℕ → ℂ) :
    (∑ m ∈ s, (f m - g m + h m - k m)) =
      (∑ m ∈ s, f m) - (∑ m ∈ s, g m) + (∑ m ∈ s, h m) - (∑ m ∈ s, k m) := by
  have h1 : ∀ m, (f m - g m + h m - k m) = (f m - g m) + (h m - k m) := by
    intro m
    abel
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- A real factor in front of an alternating sum of four real pieces multiplies each piece. -/
private lemma ofReal_mul_four (a b c d e : ℝ) (z : ℂ) :
    ((a * (b - c + d - e) : ℝ) : ℂ) * z =
      ((a * b : ℝ) : ℂ) * z - ((a * c : ℝ) : ℂ) * z + ((a * d : ℝ) : ℂ) * z -
        ((a * e : ℝ) : ℂ) * z := by
  push_cast
  ring

/-- The norm of an alternating sum of four complex numbers is at most the sum of the four norms. -/
private lemma norm_sub_add_sub_le (a b c d : ℂ) :
    ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 : a - b + c - d = (a - b) + (c - d) := by abel
  rw [h1]
  calc ‖(a - b) + (c - d)‖ ≤ ‖a - b‖ + ‖c - d‖ := norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖) + (‖c‖ + ‖d‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by ring

/-! ### Elementary bookkeeping for the self scaled rough indicator -/

/-- For `m ≥ 2` the page 53 rough indicator tests the level against the smallest prime factor. -/
private lemma forall_primeFactors_le_iff {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    (∀ p ∈ m.primeFactors, w ≤ (p : ℝ)) ↔ w ≤ (m.minFac : ℝ) := by
  constructor
  · intro h
    exact h _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩)
  · intro h p hp
    obtain ⟨hpq, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact h.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpq.two_le hpdvd)

/-- Rewriting `upperRough` at `m ≥ 2` as the test `w ≤ minFac m`. -/
private lemma upperRough_eq_minFac {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    upperRough m w = if w ≤ (m.minFac : ℝ) then 1 else 0 := by
  unfold upperRough
  by_cases h : ∀ p ∈ m.primeFactors, w ≤ (p : ℝ)
  · rw [if_pos h, if_pos ((forall_primeFactors_le_iff hm w).1 h)]
  · rw [if_neg h, if_neg (fun hw => h ((forall_primeFactors_le_iff hm w).2 hw))]

/-- Rewriting the lab's `roughIndicator` at `n ≥ 2` as the test `z ≤ minFac n`. -/
private lemma roughIndicator_eq_minFac {n : ℕ} (hn : 2 ≤ n) (z : ℕ) :
    Task308.roughIndicator n z = if z ≤ n.minFac then 1 else 0 := by
  unfold Task308.roughIndicator
  by_cases h : z ≤ n.minFac
  · rw [if_pos (Or.inr h), if_pos h]
  · rw [if_neg (fun hh => hh.elim (by omega) h), if_neg h]

/-- The least prime factor of `p * n` is `p` when `p` is prime and the cofactor `n` has no
prime factor below `p`. -/
private lemma minFac_mul_of_rough {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n)
    (hn : Task308.roughIndicator n p = 1) :
    (p * n).minFac = p := by
  have hle : (p * n).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_right p n)
  have hge : p ≤ (p * n).minFac := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1' : n = 1 := by omega
      subst hn1'
      rw [mul_one, Nat.Prime.minFac_eq hp]
    · have hne : p * n ≠ 1 := by
        have h2 : 2 * 2 ≤ p * n := Nat.mul_le_mul hp.two_le hn2
        omega
      have hq := Nat.minFac_prime hne
      have hqdvd : (p * n).minFac ∣ p * n := Nat.minFac_dvd _
      rcases (hq.dvd_mul.mp hqdvd) with h | h
      · have heq : (p * n).minFac = p := (Nat.dvd_prime_two_le hp hq.two_le).1 h
        rw [heq]
      · have hrough : p ≤ n.minFac := by
          by_contra hlt
          push_neg at hlt
          rw [roughIndicator_eq_minFac hn2, if_neg (by omega)] at hn
          exact absurd hn (by norm_num)
        have := Nat.minFac_le_of_dvd hq.two_le h
        omega
  omega

/-! ### Partial summation -/

/-- Telescoping along an interval of the successive differences of a real sequence. -/
private lemma sum_Ioc_diff (g : ℕ → ℝ) {A M : ℕ} (hAM : A ≤ M) :
    ∑ m ∈ Finset.Ioc A M, (g (m + 1) - g m) = g (M + 1) - g (A + 1) := by
  induction M, hAM using Nat.le_induction with
  | base => simp
  | succ M hAM ih =>
      rw [Finset.sum_Ioc_succ_top hAM, ih]
      ring

/-- Abel summation: an alternating sum with a monotone factor is the top factor times the whole
prefix sum minus the increments against the shorter prefix sums. -/
private lemma abel_identity {f : ℕ → ℂ} (g : ℕ → ℝ) (A : ℕ) :
    ∀ B : ℕ, A ≤ B →
      ∑ m ∈ Finset.Ioc A B, (g m : ℂ) * f m =
        (g B : ℂ) * (∑ m ∈ Finset.Ioc A B, f m) -
          ∑ m ∈ Finset.Ioc A (B - 1), ((g (m + 1) - g m : ℝ) : ℂ) *
            (∑ k ∈ Finset.Ioc A m, f k) := by
  intro B hAB
  induction B, hAB using Nat.le_induction with
  | base =>
      rw [Finset.Ioc_eq_empty_of_le (by omega : A - 1 ≤ A)]
      simp
  | succ B hAB ih =>
      by_cases hBA : A = B
      · subst hBA
        rw [show (A + 1) - 1 = A from by omega, Finset.sum_Ioc_succ_top (le_refl A)]
        simp
      · have hlt : A < B := lt_of_le_of_ne hAB hBA
        have hB1 : B - 1 + 1 = B := by omega
        have hsplit := Finset.sum_Ioc_succ_top (a := A) (b := B - 1)
          (by omega : A ≤ B - 1)
          (fun m => ((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k))
        rw [hB1] at hsplit
        have hP : ∑ m ∈ Finset.Ioc A (B + 1), f m =
            ∑ m ∈ Finset.Ioc A B, f m + f (B + 1) := Finset.sum_Ioc_succ_top hAB _
        have hL : ∑ m ∈ Finset.Ioc A (B + 1), (g m : ℂ) * f m =
            ∑ m ∈ Finset.Ioc A B, (g m : ℂ) * f m + (g (B + 1) : ℂ) * f (B + 1) :=
          Finset.sum_Ioc_succ_top hAB _
        rw [show B + 1 - 1 = B from by omega, hsplit, hP, hL, ih]
        push_cast
        ring

/-- Partial summation bound: a nonnegative monotone factor in front of a sequence is controlled
by twice the value of the factor at the top times the maximal prefix bound. -/
private lemma sum_mono_mul_le_of_prefix {f : ℕ → ℂ} {g : ℕ → ℝ} {A B : ℕ} (hAB : A ≤ B)
    {M : ℝ} (hM : 0 ≤ M) (hgA : 0 ≤ g (A + 1)) (hgB : 0 ≤ g B)
    (hinc : ∀ m ∈ Finset.Ioc A (B - 1), g m ≤ g (m + 1))
    (hP : ∀ k, A ≤ k → k ≤ B → ‖∑ m ∈ Finset.Ioc A k, f m‖ ≤ M) :
    ‖∑ m ∈ Finset.Ioc A B, (g m : ℂ) * f m‖ ≤ 2 * g B * M := by
  rw [abel_identity g A B hAB]
  have hterm : ∀ m ∈ Finset.Ioc A (B - 1),
      ‖((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k)‖
        ≤ (g (m + 1) - g m) * M := by
    intro m hm
    have hmlt : A < m := (Finset.mem_Ioc.mp hm).1
    have hmle : m ≤ B - 1 := (Finset.mem_Ioc.mp hm).2
    have hnn : 0 ≤ (g (m + 1) - g m) := by linarith [hinc m hm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hP m (le_of_lt hmlt) (by omega)) hnn
  have htel : ∑ m ∈ Finset.Ioc A (B - 1), (g (m + 1) - g m) ≤ g B := by
    rcases Nat.lt_or_ge A B with hlt | hge
    · have h := sum_Ioc_diff g (show A ≤ B - 1 by omega)
      rw [show B - 1 + 1 = B from by omega] at h
      rw [h]
      linarith
    · have hnil : Finset.Ioc A (B - 1) = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
      rw [hnil, Finset.sum_empty]
      exact hgB
  have hS : ‖∑ m ∈ Finset.Ioc A (B - 1),
      ((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k)‖ ≤ g B * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.Ioc A (B - 1),
          ‖((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k)‖
        ≤ ∑ m ∈ Finset.Ioc A (B - 1), (g (m + 1) - g m) * M :=
          Finset.sum_le_sum hterm
      _ = M * ∑ m ∈ Finset.Ioc A (B - 1), (g (m + 1) - g m) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ M * g B := mul_le_mul_of_nonneg_left htel hM
      _ = g B * M := by ring
  have h1 : ‖(g B : ℂ) * (∑ m ∈ Finset.Ioc A B, f m)‖ ≤ g B * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgB]
    exact mul_le_mul_of_nonneg_left (hP B hAB le_rfl) hgB
  calc ‖(g B : ℂ) * (∑ m ∈ Finset.Ioc A B, f m) -
        ∑ m ∈ Finset.Ioc A (B - 1),
          ((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k)‖
      ≤ ‖(g B : ℂ) * (∑ m ∈ Finset.Ioc A B, f m)‖ +
        ‖∑ m ∈ Finset.Ioc A (B - 1),
          ((g (m + 1) - g m : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc A m, f k)‖ := norm_sub_le _ _
    _ ≤ g B * M + g B * M := add_le_add h1 hS
    _ = 2 * g B * M := by ring

/-- Turning an exponential bound in a level into a bound in the exponent. -/
private lemma rpow_self_le_iff {cc x p : ℝ} (hcc : 0 < cc) (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ cc ≤ p ↔ x ≤ p ^ (1 / cc) := by
  have h1 : (p ^ (1 / cc)) ^ cc = p := by
    rw [← Real.rpow_mul hp, one_div_mul_cancel hcc.ne', Real.rpow_one]
  have h2 := Real.rpow_le_rpow_iff hx (show (0 : ℝ) ≤ p ^ (1 / cc) by positivity) hcc
  rw [h1] at h2
  exact h2

/-- The self scaled rough sum over an integer interval splits into one sum per possible least
prime factor, and each piece is a rough character sum at the fixed level of that prime. -/
private lemma self_rough_sum_eq {cc : ℝ} (hcc : 0 < cc) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a b : ℕ} (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ioc a b, ((upperRough m ((m : ℝ) ^ cc) : ℝ) : ℂ) * χ (m : ZMod q) =
      ∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
        χ (p : ZMod q) *
          ∑ n ∈ Finset.Ioc (a / p) (min (b / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
            ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q) := by
  have hmem2 : ∀ m ∈ Finset.Ioc a b, 2 ≤ m := by
    intro m hm
    have h1 : a < m := (Finset.mem_Ioc.mp hm).1
    omega
  have hone : ∀ m, upperRough m ((m : ℝ) ^ cc) = 0 ∨ upperRough m ((m : ℝ) ^ cc) = 1 := by
    intro m
    unfold upperRough
    split_ifs <;> simp
  have hone2 : ∀ n p, Task308.roughIndicator n p = 0 ∨ Task308.roughIndicator n p = 1 := by
    intro n p
    unfold Task308.roughIndicator
    split_ifs <;> simp
  -- Step 1: the indicator turns the unfiltered sum into the sum over the rough set.
  have hstep1 : ∑ m ∈ Finset.Ioc a b, ((upperRough m ((m : ℝ) ^ cc) : ℝ) : ℂ) * χ (m : ZMod q) =
      ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
        χ (m : ZMod q) := by
    calc ∑ m ∈ Finset.Ioc a b, ((upperRough m ((m : ℝ) ^ cc) : ℝ) : ℂ) * χ (m : ZMod q)
        = ∑ m ∈ Finset.Ioc a b,
            (if upperRough m ((m : ℝ) ^ cc) = 1 then χ (m : ZMod q) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rcases hone m with h | h <;> rw [h] <;> simp
      _ = ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
            χ (m : ZMod q) := (Finset.sum_filter _ _).symm
  -- Step 2: split into the fibers of the least prime factor.
  have hstep2 : ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
        χ (m : ZMod q) =
      ∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
        ∑ m ∈ ((Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1)).filter
            (fun m => m.minFac = p),
          χ (m : ZMod q) := by
    have hmemP : ∀ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
        m.minFac ∈ (Finset.Icc 2 b).filter Nat.Prime := by
      intro m hm
      have hmI := (Finset.mem_filter.mp hm).1
      have hm2 : 2 ≤ m := hmem2 m hmI
      have hP := Nat.minFac_prime (by omega : m ≠ 1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP.two_le, ?_⟩, hP⟩
      exact le_trans (Nat.minFac_le (by omega)) (Finset.mem_Ioc.mp hmI).2
    have hfib : ∀ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
        (∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
          if m.minFac = p then χ (m : ZMod q) else 0) = χ (m : ZMod q) := by
      intro m hm
      rw [Finset.sum_ite_eq, if_pos (hmemP m hm)]
    calc ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
          χ (m : ZMod q)
        = ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
            ∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
              if m.minFac = p then χ (m : ZMod q) else 0 := by
          exact (Finset.sum_congr rfl fun m hm => (hfib m hm).symm)
      _ = ∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
            ∑ m ∈ (Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1),
              if m.minFac = p then χ (m : ZMod q) else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 2 b).filter Nat.Prime,
            ∑ m ∈ ((Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1)).filter
                (fun m => m.minFac = p),
              χ (m : ZMod q) := by
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
  rw [hstep1, hstep2]
  -- Step 3: for each prime, replace the fiber of `minFac` by the rough sum in the cofactor.
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : 2 ≤ p := hpP.two_le
  have hpb : p ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  set S : Finset ℕ := ((Finset.Ioc a b).filter (fun m => upperRough m ((m : ℝ) ^ cc) = 1)).filter
      (fun m => m.minFac = p) with hS
  set T : Finset ℕ := (Finset.Ioc (a / p) (min (b / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p))).filter
      (fun n => Task308.roughIndicator n p = 1) with hT
  have hSdat : ∀ m ∈ S, a < m ∧ m ≤ b ∧ m.minFac = p ∧ upperRough m ((m : ℝ) ^ cc) = 1 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmI, hm3⟩ := Finset.mem_filter.mp hm1
    exact ⟨(Finset.mem_Ioc.mp hmI).1, (Finset.mem_Ioc.mp hmI).2, hm2, hm3⟩
  have hdivm : ∀ m ∈ S, p * (m / p) = m := by
    intro m hm
    obtain ⟨-, -, hmf, -⟩ := hSdat m hm
    rw [← hmf]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd m)
  -- the cofactor is rough at the level of the prime
  have hrough : ∀ m ∈ S, Task308.roughIndicator (m / p) p = 1 := by
    intro m hm
    obtain ⟨-, -, hmf, -⟩ := hSdat m hm
    rw [Task308.rough_indicator_support]
    intro q hq hqp hqd
    have hqm : q ∣ m := by
      rw [← hdivm m hm]
      exact Dvd.dvd.mul_left hqd p
    have hmin : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    omega
  -- membership of the cofactor in `T`
  have hi : ∀ m ∈ S, m / p ∈ T := by
    intro m hm
    obtain ⟨hma, hmb, hmf, hmr⟩ := hSdat m hm
    have hm2 : 2 ≤ m := hmem2 m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hplevel : ((m : ℝ) ^ cc) ≤ (p : ℝ) := by
      have h1 : ((m : ℝ) ^ cc) ≤ (m.minFac : ℝ) := by
        have h2 := upperRough_eq_minFac hm2 ((m : ℝ) ^ cc)
        rw [h2] at hmr
        by_contra hcon
        push_neg at hcon
        rw [if_neg (by linarith)] at hmr
        exact absurd hmr (by norm_num)
      rwa [hmf] at h1
    have hmle : (m : ℝ) ≤ (p : ℝ) ^ (1 / cc) :=
      (rpow_self_le_iff hcc (by positivity) hpR).1 hplevel
    have hmfloor : m ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ := Nat.le_floor hmle
    have hlower : a / p < m / p := by
      rw [Nat.div_lt_iff_lt_mul hp0]
      calc a < m := hma
        _ = (m / p) * p := by rw [Nat.mul_comm, hdivm m hm]
    have hupper : m / p ≤ min (b / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) := by
      refine le_min (Nat.div_le_div_right hmb) ?_
      rw [Nat.le_div_iff_mul_le hp0]
      calc (m / p) * p = m := by rw [Nat.mul_comm, hdivm m hm]
        _ ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ := hmfloor
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlower, hupper⟩, hrough m hm⟩
  -- the product of the prime and a member of `T` lies in `S`
  have hj : ∀ n ∈ T, p * n ∈ S := by
    intro n hn
    obtain ⟨hnI, hnrough⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hnI
    have hnble : n ≤ b / p := le_trans hn2 (min_le_left _ _)
    have hnfloor : n ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ / p := le_trans hn2 (min_le_right _ _)
    have hnpos : 1 ≤ n := by
      have h0 : 0 ≤ a / p := Nat.zero_le _
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp0] at hn1
      calc a < n * p := hn1
        _ = p * n := by ring
    · rw [Nat.le_div_iff_mul_le hp0] at hnble
      calc p * n = n * p := by ring
        _ ≤ b := hnble
    · have hfloor : p * n ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ := by
        rw [Nat.le_div_iff_mul_le hp0] at hnfloor
        rw [Nat.mul_comm]
        exact hnfloor
      have hreal : ((n * p : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / cc) := by
        rw [Nat.mul_comm]
        exact le_trans (by exact_mod_cast hfloor) (Nat.floor_le (by positivity))
      have hrc : (((p * n : ℕ)) : ℝ) ^ cc ≤ (p : ℝ) := by
        have hpn : (((p * n : ℕ)) : ℝ) = ((n * p : ℕ) : ℝ) := by rw [Nat.mul_comm]
        rw [hpn]
        exact (rpow_self_le_iff hcc (by positivity) hpR).2 hreal
      have hmf : (p * n).minFac = p := minFac_mul_of_rough hpP hnpos hnrough
      have h2n : 2 ≤ p * n := by
        have := Nat.mul_le_mul hp2 hnpos
        simpa using this
      rw [upperRough_eq_minFac h2n, hmf, if_pos hrc]
    · exact minFac_mul_of_rough hpP hnpos hnrough
  -- assemble the bijection
  have hleft : ∀ m ∈ S, p * (m / p) = m := hdivm
  have hright : ∀ n ∈ T, p * n / p = n := by
    intro n _
    exact Nat.mul_div_cancel_left n hp0
  have hsummand : ∀ m ∈ S, χ (m : ZMod q) = χ (p : ZMod q) * χ ((m / p) : ZMod q) := by
    intro m hm
    conv_lhs => rw [← hdivm m hm]
    push_cast
    rw [map_mul]
  calc ∑ m ∈ S, χ (m : ZMod q)
      = ∑ n ∈ T, χ (p : ZMod q) * χ (n : ZMod q) :=
        Finset.sum_bij' (fun m _ => m / p) (fun n _ => p * n) hi hj hleft hright
          (fun m hm => hsummand m hm)
    _ = χ (p : ZMod q) * ∑ n ∈ T, χ (n : ZMod q) := by rw [Finset.mul_sum]
    _ = χ (p : ZMod q) * ∑ n ∈ Finset.Ioc (a / p) (min (b / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
            ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q) := by
        rw [hT, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rcases hone2 n p with h | h <;> rw [h] <;> push_cast <;> simp

/-- Splitting a sum over an integer interval at the point where its lower index passes one. -/
private lemma sum_Ioc_split_low {f : ℕ → ℂ} {low B : ℕ} (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Ioc low B, f n =
      ∑ n ∈ Finset.Ioc (max 1 low) B, f n + (if low = 0 then f 1 else 0) := by
  by_cases hlow : low = 0
  · subst hlow
    have hset : Finset.Ioc 0 B = insert 1 (Finset.Ioc 1 B) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), if_pos rfl,
      max_eq_left (by norm_num : (0 : ℕ) ≤ 1), add_comm]
  · have h1 : 1 ≤ low := by omega
    rw [if_neg hlow, add_zero, max_eq_right h1]

/-- The truncation of the right interval at `t` is again an integer interval. -/
private lemma filter_rightInterval {t : ℝ} {A B : ℕ} (hA : 1 ≤ A) :
    (Finset.Ioc A B).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc A (min B ⌊t⌋₊) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_min h2 (Nat.le_floor h3)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, le_trans h2 (min_le_left _ _)⟩, ?_⟩
    have h3 : m ≤ ⌊t⌋₊ := le_trans h2 (min_le_right _ _)
    exact (Nat.le_floor_iff' (by omega)).mp h3


/-! ### The level ladder: a variable rough level as fixed level fibres

The `g` term needed only the least prime factor of `m`, so its level `m ^ c1` became the fixed level
of one peel prime. The `h`, `j` and `kept` terms sum over prime factors inside a window, so their
cofactor keeps a level that still depends on `m`. The identity below replaces any level `M` by a
lower level `z` plus one fibre per prime of `[z, M)`, and each fibre carries the *fixed* level of
that prime, with an index range that is an interval. That is the page 53 Buchstab step in the form
the three remaining leaves need. -/

/-- A real level can be rounded up to a natural level without changing the page 53 indicator. -/
private lemma upperRough_eq_roughIndicator_ceil {n : ℕ} (hn : 2 ≤ n) (L : ℝ) :
    upperRough n L = Task308.roughIndicator n ⌈L⌉₊ := by
  rw [upperRough_eq_minFac hn, roughIndicator_eq_minFac hn]
  have key : L ≤ (n.minFac : ℝ) ↔ ⌈L⌉₊ ≤ n.minFac := by
    constructor
    · intro h
      exact Nat.ceil_le.mpr h
    · intro h
      exact le_trans (Nat.le_ceil L) (by exact_mod_cast h)
  by_cases h : L ≤ (n.minFac : ℝ)
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun hc => h (key.mpr hc))]

/-- The level ladder. For `1 ≤ z ≤ M` the rough indicator at level `M` is the indicator at the
lower level `z` minus the fibre of every prime of `[z, M)` that is a least prime factor. Each fibre
is a rough indicator at the fixed level of its own prime. -/
private lemma roughIndicator_level_decomp {n z M : ℕ} (hn : 1 ≤ n) (hz : 1 ≤ z) (hzM : z ≤ M) :
    Task308.roughIndicator n M =
      Task308.roughIndicator n z -
        ∑ p ∈ Finset.Ico z M,
          (if p.Prime ∧ p ∣ n then Task308.roughIndicator n p else 0) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: no prime divides `n`, and both indicators are one
    have hn1 : n = 1 := by omega
    subst hn1
    have hzero : ∀ p ∈ Finset.Ico z M,
        (if p.Prime ∧ p ∣ 1 then Task308.roughIndicator 1 p else 0) = (0 : ℝ) := by
      intro p _
      rw [if_neg]
      rintro ⟨hpp, hpd⟩
      have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hpd
      have h2 := hpp.two_le
      omega
    rw [Finset.sum_eq_zero hzero, sub_zero]
    simp [Task308.roughIndicator]
  · -- `n ≥ 2`: only the least prime factor can contribute
    have hqP : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : n.minFac ∣ n := Nat.minFac_dvd n
    have hterm : ∀ p ∈ Finset.Ico z M,
        (if p.Prime ∧ p ∣ n then Task308.roughIndicator n p else 0) =
          (if p = n.minFac then (1 : ℝ) else 0) := by
      intro p _
      by_cases hc : p.Prime ∧ p ∣ n
      · have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hc.1.two_le hc.2
        rw [if_pos hc, roughIndicator_eq_minFac hn2 p]
        by_cases hpe : p = n.minFac
        · rw [if_pos (le_of_eq hpe), if_pos hpe]
        · rw [if_neg (by omega : ¬ p ≤ n.minFac), if_neg hpe]
      · rw [if_neg hc, if_neg]
        rintro rfl
        exact hc ⟨hqP, hqd⟩
    have hsum : ∑ p ∈ Finset.Ico z M, (if p = n.minFac then (1 : ℝ) else 0) =
        if n.minFac ∈ Finset.Ico z M then (1 : ℝ) else 0 := by
      by_cases hq : n.minFac ∈ Finset.Ico z M
      · rw [if_pos hq, Finset.sum_eq_single n.minFac]
        · rw [if_pos rfl]
        · intro b _ hb
          rw [if_neg hb]
        · intro hq'
          exact absurd hq hq'
      · rw [if_neg hq, Finset.sum_eq_zero]
        intro p hp
        by_cases hpq : p = n.minFac
        · rw [if_pos hpq]
          exact absurd (hpq ▸ hp) hq
        · rw [if_neg hpq]
    rw [Finset.sum_congr rfl hterm, hsum, roughIndicator_eq_minFac hn2 M,
      roughIndicator_eq_minFac hn2 z]
    by_cases h1 : M ≤ n.minFac
    · have hzq : z ≤ n.minFac := le_trans hzM h1
      have hnot : n.minFac ∉ Finset.Ico z M := by
        simp only [Finset.mem_Ico]; omega
      rw [if_pos h1, if_pos hzq, if_neg hnot]
      norm_num
    · have hqM : n.minFac < M := by omega
      by_cases h2 : z ≤ n.minFac
      · have hin : n.minFac ∈ Finset.Ico z M := Finset.mem_Ico.mpr ⟨h2, hqM⟩
        rw [if_neg h1, if_pos h2, if_pos hin]
        norm_num
      · have hin : n.minFac ∉ Finset.Ico z M := by
          simp only [Finset.mem_Ico]; omega
        rw [if_neg h1, if_neg h2, if_neg hin]
        norm_num


/-- The level condition of one fibre, read as an interval condition on the cofactor: a prime `p`
is below the level `(d n) ^ c` exactly when the cofactor `n` exceeds `p ^ (1/c) / d`. This is what
turns the ladder's variable upper end into an interval on the summed variable. -/
private lemma peel_level_iff {c : ℝ} (hc : 0 < c) {d p n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (p : ℝ) < ((d : ℝ) * n) ^ c ↔ (p : ℝ) ^ (1 / c) / d < n := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hdn : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) := by positivity
  have hp_eq : ((p : ℝ) ^ (1 / c)) ^ c = (p : ℝ) := by
    rw [← Real.rpow_mul hp0, one_div_mul_cancel hc.ne', Real.rpow_one]
  constructor
  · intro h
    have h1 : (p : ℝ) ^ (1 / c) < (d : ℝ) * (n : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have hle : ((d : ℝ) * (n : ℝ)) ^ c ≤ ((p : ℝ) ^ (1 / c)) ^ c :=
        Real.rpow_le_rpow hdn hcon hc.le
      rw [hp_eq] at hle
      linarith
    exact (div_lt_iff₀ hd0).mpr (by rw [mul_comm]; exact h1)
  · intro h
    have h1 : (p : ℝ) ^ (1 / c) < (d : ℝ) * (n : ℝ) := by
      have h2 := (div_lt_iff₀ hd0).mp h
      rw [mul_comm] at h2
      exact h2
    have h2 : ((p : ℝ) ^ (1 / c)) ^ c < ((d : ℝ) * (n : ℝ)) ^ c :=
      Real.rpow_lt_rpow (by positivity) h1 hc
    rwa [hp_eq] at h2


/-! ### The `h` term: fibres of one outer prime factor

`upperH` sums over the prime factors of `m` inside the page 53 window. The lemma below isolates one
outer prime `p1` and rewrites its contribution as a sum over the cofactor `n = m / p1`, with the
window read on `n` as an explicit condition. That is the reindexing the `h`, `j` and `kept` leaves
need; the conditions themselves are turned into intervals by `peel_level_iff` when the bound is
applied. -/

/-- The multiples of one prime inside an interval, with the page 53 window and the rough cofactor
carried to the cofactor variable. -/
private lemma upperH_fibre_reindex {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L K p1 : ℕ}
    (hp1 : p1.Prime) :
    ∑ m ∈ Finset.Ioc L K,
        (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
          ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q) else 0)
      = χ (p1 : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
            (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
              then ((upperRough n (((p1 : ℝ) * n) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
              else 0) := by
  have hp1pos : 0 < p1 := hp1.pos
  have hp1one : 1 ≤ p1 := by omega
  -- split the conjunction so that the divisibility test can reindex
  have hsplit : ∀ m : ℕ,
      (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
        ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q) else 0)
      = (if p1 ∣ m then
          (if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
            ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q) else 0)
          else 0) := by
    intro m
    by_cases h : p1 ∣ m <;>
      by_cases h2 : ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) <;>
      simp [h, h2]
  rw [Finset.sum_congr rfl (fun m _ => hsplit m)]
  rw [Rough514.sum_dvd_reindex hp1one L K
    (fun m => if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
        ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q) else 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdiv : (p1 * n) / p1 = n := Nat.mul_div_cancel_left n hp1pos
  have hcast : (((p1 * n : ℕ)) : ℝ) = (p1 : ℝ) * (n : ℝ) := by push_cast; ring
  have hchi : χ (((p1 * n : ℕ)) : ZMod q) = χ (p1 : ZMod q) * χ (n : ZMod q) := by
    push_cast
    rw [map_mul]
  rw [hdiv, hcast, hchi]
  by_cases hw : ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
      (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε
  · rw [if_pos hw, if_pos hw]
    ring
  · rw [if_neg hw, if_neg hw]
    ring


/-- The page 53 window read on the cofactor: for a prime `p1 ≥ 2` and a positive exponent `c`, the
two window tests `(p1 n) ^ c ≤ p1` and `p1 < (p1 n) ^ c` are the two halves of an interval in `n`,
with the endpoint `p1 ^ (1 / c - 1)`. -/
private lemma window_interval {c : ℝ} (hc : 0 < c) {p1 n : ℕ} (hp1 : 1 ≤ p1) (hn : 1 ≤ n) :
    (((p1 : ℝ) * n) ^ c ≤ (p1 : ℝ) ↔ n ≤ (p1 : ℝ) ^ (1 / c - 1)) ∧
      ((p1 : ℝ) < ((p1 : ℝ) * n) ^ c ↔ (p1 : ℝ) ^ (1 / c - 1) < n) := by
  have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpnR : (0 : ℝ) < (p1 : ℝ) * (n : ℝ) := by positivity
  have hsub : (p1 : ℝ) ^ (1 / c - 1) = (p1 : ℝ) ^ (1 / c) / (p1 : ℝ) := by
    rw [Real.rpow_sub hp1R (1 / c) 1, Real.rpow_one]
  constructor
  · -- the upper test
    have heq : ((p1 : ℝ) ^ (1 / c)) ^ c = (p1 : ℝ) := by
      rw [← Real.rpow_mul hp1R.le, one_div_mul_cancel hc.ne', Real.rpow_one]
    constructor
    · intro h
      have h1 : (p1 : ℝ) * (n : ℝ) ≤ (p1 : ℝ) ^ (1 / c) := by
        by_contra hcon
        push_neg at hcon
        have hle : ((p1 : ℝ) ^ (1 / c)) ^ c < (((p1 : ℝ) * (n : ℝ))) ^ c :=
          Real.rpow_lt_rpow (by positivity) hcon hc
        rw [heq] at hle
        linarith
      rw [hsub, le_div_iff₀ hp1R]
      calc (n : ℝ) * (p1 : ℝ) = (p1 : ℝ) * (n : ℝ) := by ring
        _ ≤ (p1 : ℝ) ^ (1 / c) := h1
    · intro h
      have h2 : (p1 : ℝ) * (n : ℝ) ≤ (p1 : ℝ) ^ (1 / c) := by
        rw [hsub, le_div_iff₀ hp1R] at h
        calc (p1 : ℝ) * (n : ℝ) = (n : ℝ) * (p1 : ℝ) := by ring
          _ ≤ (p1 : ℝ) ^ (1 / c) := h
      have h3 := Real.rpow_le_rpow (le_of_lt hpnR) h2 hc.le
      rwa [heq] at h3
  · -- the lower test, from the fibre level identity
    have hiff := peel_level_iff (c := c) hc (d := p1) (p := p1) (n := n) hp1 hn
    rw [hsub]
    exact hiff


/-- The `h` term reindexed by its outer prime factor. The page 53 fibre sum of `upperH` over the
interval is the double sum over the outer prime `p1` and the cofactor, with the window carried to
the cofactor variable. This is the sum level form of `upperH_fibre_reindex`. -/
private lemma upperH_sum_reindex {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L K : ℕ} :
    ∑ m ∈ Finset.Ioc L K, ((upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
                then ((upperRough n (((p1 : ℝ) * n) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
                else 0) := by
  have hper : ∀ m ∈ Finset.Ioc L K,
      ((upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := by
    intro m hm
    obtain ⟨hmL, hmK⟩ := Finset.mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hset : m.primeFactors.filter
          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε)
        = ((Finset.Icc 2 K).filter Nat.Prime).filter
            (fun p1 => p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hm0 hpd).trans hmK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    unfold upperH
    rw [hset, Finset.sum_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    by_cases h : (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  calc ∑ m ∈ Finset.Ioc L K, ((upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ Finset.Ioc L K, ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := Finset.sum_congr rfl hper
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ m ∈ Finset.Ioc L K,
            (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
              then ((upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
              else 0) := Finset.sum_comm
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
                then ((upperRough n (((p1 : ℝ) * n) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
                else 0) := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        exact upperH_fibre_reindex (ε := ε) χ (L := L) (K := K) (p1 := p1)
          (Finset.mem_filter.mp hp1).2


/-! ### The `g` term: the self scaled rough sum at a fixed scale -/

/-- The frozen level constant `c1` of page 53 is positive under the standing smallness of `ε`. -/
private lemma upperC1_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  unfold upperC1; nlinarith

/-- The frozen level constant `c1` is at most one, so the self scaled level `m ^ c1` never
exceeds `m` itself. -/
private lemma upperC1_le_one {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 := by
  unfold upperC1; nlinarith

/-- The reciprocal sum over the primes below `k` is at most one logarithm. -/
private lemma prime_inv_sum_le (k : ℕ) :
    ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log k := by
  have hsub : (Finset.Icc 2 k).filter Nat.Prime ⊆ Finset.Icc 1 k := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp hp1
    exact Finset.mem_Icc.mpr ⟨by omega, hpk⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
  have h := harmonic_le_one_add_log k
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- The scale `2 Y` to the exponent `c / 2` is at most `Y ^ c` for `Y ≥ 2`. -/
private lemma level_ge {cc Y : ℝ} (hcc : 0 < cc) (hY : 2 ≤ Y) :
    (2 * Y) ^ (cc / 2) ≤ Y ^ cc := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have h1 : (2 : ℝ) ^ (cc / 2) ≤ Y ^ (cc / 2) :=
    Real.rpow_le_rpow (by norm_num) hY (by linarith)
  have h2 : Y ^ (cc / 2) * Y ^ (cc / 2) = Y ^ cc := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  calc (2 * Y) ^ (cc / 2) = (2 : ℝ) ^ (cc / 2) * Y ^ (cc / 2) :=
        Real.mul_rpow (by norm_num) hY0.le
    _ ≤ Y ^ (cc / 2) * Y ^ (cc / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Y ^ cc := h2

/-- The self scaled rough sum over `(L, k]` is the sum of the primes in `(L, k]` and a sum of
fixed level rough character sums in the cofactors `m / minFac m`, one per least prime factor. -/
private lemma self_rough_sum_split {cc : ℝ} (hcc : 0 < cc) (hcc1 : cc ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {Y : ℝ} {L k : ℕ}
    (hLY : (L : ℝ) ≤ Y) (hLf : ⌊Y⌋₊ ≤ L) (hkY : (k : ℝ) ≤ 2 * Y) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Ioc L k, ((upperRough m ((m : ℝ) ^ cc) : ℝ) : ℂ) * χ (m : ZMod q) =
      (∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
          χ (p : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
              ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)) +
      ∑ m ∈ Finset.Ioc L k, ((primeWeight m : ℝ) : ℂ) * χ (m : ZMod q) := by
  rw [self_rough_sum_eq hcc χ hL]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.Icc 2 k).filter Nat.Prime)
    (p := fun p => p ≤ L)]
  congr 1
  · -- the least prime factors above `L`: the cofactor is `1`, so these are the primes in `(L, k]`
    have hinner : ∀ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => ¬ p ≤ L),
        (∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
              ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)) = 1 := by
      intro p hp
      obtain ⟨hp1, hpL⟩ := Finset.mem_filter.mp hp
      have hpP : p.Prime := (Finset.mem_filter.mp hp1).2
      have hpk : p ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have hp2 : 2 ≤ p := hpP.two_le
      have hp0 : 0 < p := by omega
      have hLp : L < p := lt_of_not_ge hpL
      have hpY : Y < (p : ℝ) := by
        have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
        have h2 : ⌊Y⌋₊ + 1 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_lt hLf hLp)
        calc Y < (⌊Y⌋₊ : ℝ) + 1 := h1
          _ = ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (p : ℝ) := by exact_mod_cast h2
      have hLdiv : L / p = 0 := Nat.div_eq_of_lt hLp
      have hkdiv : k / p = 1 := by
        have h1 : 0 < k / p := Nat.div_pos hpk hp0
        have h2 : k / p < 2 := by
          rw [Nat.div_lt_iff_lt_mul hp0]
          have : (k : ℝ) < 2 * (p : ℝ) := by nlinarith
          exact_mod_cast this
        omega
      have hFge : 1 ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ / p := by
        have hple : (p : ℝ) ≤ (p : ℝ) ^ (1 / cc) := by
          have h1 : (p : ℝ) ^ (1 : ℝ) ≤ (p : ℝ) ^ (1 / cc) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp0) (by
              rw [one_le_div₀ hcc]; exact hcc1)
          rwa [Real.rpow_one] at h1
        have hple' : p ≤ ⌊((p : ℝ) ^ (1 / cc))⌋₊ := Nat.le_floor hple
        exact Nat.one_le_div_iff hp0 |>.mpr hple'
      have hmin : min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) = 1 := by
        rw [hkdiv]
        exact min_eq_left hFge
      rw [hLdiv, hmin]
      have hset : Finset.Ioc 0 1 = ({1} : Finset ℕ) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_singleton]
        omega
      rw [hset, Finset.sum_singleton]
      have hr : Task308.roughIndicator 1 p = 1 := by
        unfold Task308.roughIndicator; rw [if_pos (Or.inl rfl)]
      rw [hr]
      push_cast
      simp
    calc ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => ¬ p ≤ L),
          χ (p : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
              ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
        = ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => ¬ p ≤ L),
            χ (p : ZMod q) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hinner p hp, mul_one]
      _ = ∑ m ∈ Finset.Ioc L k, ((primeWeight m : ℝ) : ℂ) * χ (m : ZMod q) := by
          have hset : ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => ¬ p ≤ L) =
              (Finset.Ioc L k).filter Nat.Prime := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
            constructor
            · rintro ⟨⟨⟨hp2, hpk⟩, hpp⟩, hpL⟩
              exact ⟨⟨lt_of_not_ge hpL, hpk⟩, hpp⟩
            · rintro ⟨⟨hLp, hpk⟩, hpp⟩
              exact ⟨⟨⟨by omega, hpk⟩, hpp⟩, by omega⟩
          rw [hset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold primeWeight
          by_cases h : m.Prime
          · rw [if_pos h, if_pos h]; push_cast; ring
          · rw [if_neg h, if_neg h]; simp


/-- The non-prime part of the self scaled rough sum at the scale `X = 2 Y`: each fibre of the
least prime factor is a fixed level rough character sum bounded by
`Rough514.rough_character_interval`, and the reciprocal sum over the fibres costs one logarithm. -/
private lemma self_rough_rest_bound {cc : ℝ} (hcc : 0 < cc) (hcc1 : cc ≤ 1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Y : ℝ, X = 2 * Y → 2 ≤ Y → ∀ L k : ℕ,
        (L : ℝ) ≤ Y → ⌊Y⌋₊ ≤ L → (k : ℝ) ≤ 2 * Y →
          ‖∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
              χ (p : ZMod q) *
                ∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
                  ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
            C * (k : ℝ) * Real.log X ^ (-A) * (1 + Real.log k) := by
  obtain ⟨C0, hC0pos, hmain⟩ :=
    Rough514.rough_character_interval (c := cc / 2) (A := A) (by linarith) hA
  refine ⟨C0, hC0pos, ?_⟩
  intro X hX q hq hqX χ hχ Y hXY hY2 L k hLY hLf hkY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hX4 : (4 : ℝ) ≤ X := by rw [hXY]; linarith
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hscale : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg hlogX0.le _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hterm : ∀ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
      ‖χ (p : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
            ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * ((k : ℝ) / (p : ℝ)) * Real.log X ^ (-A) := by
    intro p hp
    obtain ⟨hp1, hpL⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp1).2
    have hpk : p ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hp2 : 2 ≤ p := hpP.two_le
    have hp0 : 0 < p := by omega
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hLp : 1 ≤ L / p := Nat.one_le_div_iff hp0 |>.mpr hpL
    have hbX : ((min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) : ℕ) : ℝ) ≤ X := by
      have h1 : ((min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) : ℕ) : ℝ) ≤ ((k / p : ℕ) : ℝ) := by
        exact_mod_cast min_le_left (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)
      have h2 : ((k / p : ℕ) : ℝ) ≤ (k : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hp1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
      have h3 : (k : ℝ) / (p : ℝ) ≤ 2 * Y := by
        rw [div_le_iff₀ hpR]
        nlinarith [hkY, hp1', hY2]
      have h4 : (2 : ℝ) * Y = X := hXY.symm
      linarith
    by_cases hz : p ≤ ⌊Y ^ cc⌋₊
    · have hF : ⌊((p : ℝ) ^ (1 / cc))⌋₊ ≤ L := by
        have hp1' : (p : ℝ) ≤ Y ^ cc :=
          le_trans (by exact_mod_cast hz) (Nat.floor_le (by positivity))
        have h2 : (p : ℝ) ^ (1 / cc) ≤ Y := by
          have hmono : (p : ℝ) ^ (1 / cc) ≤ (Y ^ cc) ^ (1 / cc) :=
            Real.rpow_le_rpow (by positivity) hp1' (by positivity)
          have hYcc : (Y ^ cc) ^ (1 / cc) = Y := by
            rw [← Real.rpow_mul hY0.le, show cc * (1 / cc) = 1 by
              rw [mul_one_div, div_self hcc.ne'], Real.rpow_one]
          rwa [hYcc] at hmono
        exact le_trans (Nat.floor_le_floor h2) hLf
      have hempty : min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) ≤ L / p :=
        le_trans (min_le_right _ _) (Nat.div_le_div_right hF)
      rw [Finset.Ioc_eq_empty_of_le hempty, Finset.sum_empty, mul_zero, norm_zero]
      positivity
    · have hlev : (2 * Y) ^ (cc / 2) ≤ (p : ℝ) := by
        have h1 : Y ^ cc < (⌊Y ^ cc⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : ⌊Y ^ cc⌋₊ + 1 ≤ p := Nat.succ_le_of_lt (lt_of_not_ge hz)
        have h3 : Y ^ cc ≤ (p : ℝ) := by
          calc Y ^ cc ≤ (⌊Y ^ cc⌋₊ : ℝ) + 1 := le_of_lt h1
            _ = ((⌊Y ^ cc⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (p : ℝ) := by exact_mod_cast h2
        exact le_trans (level_ge hcc hY2) h3
      have hlev' : X ^ (cc / 2) ≤ (p : ℝ) := by rw [hXY]; exact hlev
      have hmain' := hmain X hX q hq hqX χ hχ p hlev' (L / p)
        (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)) hLp hbX
      have hbnd : ((min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) : ℕ) : ℝ) ≤ (k : ℝ) / (p : ℝ) :=
        le_trans (by exact_mod_cast min_le_left (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p))
          Nat.cast_div_le
      rw [norm_mul]
      calc ‖χ (p : ZMod q)‖ *
            ‖∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
              ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)‖
          ≤ 1 * (C0 * ((min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) : ℕ) : ℝ) *
              Real.log X ^ (-A)) :=
            mul_le_mul (DirichletCharacter.norm_le_one χ _) hmain' (norm_nonneg _) zero_le_one
        _ = C0 * ((min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p) : ℕ) : ℝ) *
              Real.log X ^ (-A) := by ring
        _ ≤ C0 * ((k : ℝ) / (p : ℝ)) * Real.log X ^ (-A) := by
            refine mul_le_mul_of_nonneg_right ?_ hscale
            exact mul_le_mul_of_nonneg_left hbnd hC0pos.le
  have hSsub : ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
        (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log k :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)) (prime_inv_sum_le k)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
        ‖χ (p : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p) (min (k / p) (⌊((p : ℝ) ^ (1 / cc))⌋₊ / p)),
            ((Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)‖
      ≤ ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L),
          C0 * ((k : ℝ) / (p : ℝ)) * Real.log X ^ (-A) := Finset.sum_le_sum hterm
    _ = (C0 * Real.log X ^ (-A) * (k : ℝ)) *
          ∑ p ∈ ((Finset.Icc 2 k).filter Nat.Prime).filter (fun p => p ≤ L), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (C0 * Real.log X ^ (-A) * (k : ℝ)) * (1 + Real.log k) := by
        refine mul_le_mul_of_nonneg_left hSsub ?_
        exact mul_nonneg (mul_nonneg hC0pos.le hscale) hk0
    _ = C0 * (k : ℝ) * Real.log X ^ (-A) * (1 + Real.log k) := by ring


/-- A saving of the logarithm of the scale `2 Y` in a logarithm power costs a factor of the
scale ratio; `11/20 · log x ≤ log (2 Y)` is the only thing used. -/
private lemma log_scale_transfer {A l lX : ℝ} (hA : 0 < A) (hl : 1 ≤ l)
    (h : (11 / 20) * l ≤ lX) :
    lX ^ (-(A + 3)) ≤ (((11 / 20 : ℝ) ^ (A + 3))⁻¹) * l ^ (-A) := by
  have hl0 : (0 : ℝ) < (11 / 20) * l := by nlinarith
  have hlX0 : 0 < lX := by nlinarith
  have h1 : lX ^ (-(A + 3)) ≤ ((11 / 20) * l) ^ (-(A + 3)) :=
    Real.rpow_le_rpow_of_nonpos hl0 h (by linarith)
  have h2 : ((11 / 20) * l) ^ (-(A + 3)) =
      (((11 / 20 : ℝ) ^ (A + 3))⁻¹) * l ^ (-(A + 3)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 11 / 20) (by linarith : (0 : ℝ) ≤ l),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 11 / 20)]
  have h3 : l ^ (-(A + 3)) ≤ l ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  calc lX ^ (-(A + 3)) ≤ ((11 / 20) * l) ^ (-(A + 3)) := h1
    _ = (((11 / 20 : ℝ) ^ (A + 3))⁻¹) * l ^ (-(A + 3)) := h2
    _ ≤ (((11 / 20 : ℝ) ^ (A + 3))⁻¹) * l ^ (-A) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)


/-! ### The `h` term: the recentring factor inside the reindexed double sum

`upperH` sums the rough indicator of the cofactor over the prime factors of `m` inside the window of
page 53. `upperH_sum_reindex` moves the outer prime factor out; the two lemmas below do the same with
the recentring factor `log m / log Y` carried along, which is what the leaf's summand has. The factor
of `m = p1 * n` is `log (p1 * n) / log Y`, so it passes to the cofactor variable unchanged. -/

/-- The `h` term of one outer prime factor, reindexed by the cofactor, with the recentring factor
carried along. -/
private lemma upperH_fibre_reindex_weighted {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q)
    {L K p1 : ℕ} (hp1 : p1.Prime) :
    ∑ m ∈ Finset.Ioc L K,
        (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
          ((Real.log (m : ℝ) / Real.log Y * upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) *
            χ (m : ZMod q) else 0)
      = χ (p1 : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
            (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
              then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
              else 0) := by
  have hp1pos : 0 < p1 := hp1.pos
  have hp1one : 1 ≤ p1 := by omega
  have hsplit : ∀ m : ℕ,
      (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
        ((Real.log (m : ℝ) / Real.log Y * upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (m : ZMod q) else 0)
      = (if p1 ∣ m then
          (if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
            ((Real.log (m : ℝ) / Real.log Y * upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) *
              χ (m : ZMod q) else 0)
          else 0) := by
    intro m
    by_cases h : p1 ∣ m <;>
      by_cases h2 : ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) <;>
      simp [h, h2]
  rw [Finset.sum_congr rfl (fun m _ => hsplit m)]
  rw [Rough514.sum_dvd_reindex hp1one L K
    (fun m => if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
        ((Real.log (m : ℝ) / Real.log Y * upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (m : ZMod q) else 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdiv : (p1 * n) / p1 = n := Nat.mul_div_cancel_left n hp1pos
  have hcast : (((p1 * n : ℕ)) : ℝ) = (p1 : ℝ) * (n : ℝ) := by push_cast; ring
  have hchi : χ (((p1 * n : ℕ)) : ZMod q) = χ (p1 : ZMod q) * χ (n : ZMod q) := by
    push_cast
    rw [map_mul]
  rw [hdiv, hcast, hchi]
  by_cases hw : ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
      (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε
  · rw [if_pos hw, if_pos hw]
    push_cast
    ring
  · rw [if_neg hw, if_neg hw]
    ring

/-- The `h` term reindexed by its outer prime factor, with the recentring factor inside the double
sum. -/
private lemma upperH_weighted_reindex {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L K : ℕ} :
    ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                  upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
                else 0) := by
  have hper : ∀ m ∈ Finset.Ioc L K,
      ((Real.log (m : ℝ) / Real.log Y * upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
              upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := by
    intro m hm
    obtain ⟨hmL, hmK⟩ := Finset.mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hset : m.primeFactors.filter
          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε)
        = ((Finset.Icc 2 K).filter Nat.Prime).filter
            (fun p1 => p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hm0 hpd).trans hmK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    have hinner : upperH ε (m : ℝ) m =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) else 0) := by
      unfold upperH
      rw [hset, Finset.sum_filter]
    rw [hinner, Finset.mul_sum]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    by_cases h : (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  calc ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ Finset.Ioc L K, ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
              upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := Finset.sum_congr rfl hper
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ m ∈ Finset.Ioc L K,
            (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
              then ((Real.log (m : ℝ) / Real.log Y *
                upperRough (m / p1) ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)
              else 0) := Finset.sum_comm
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * n) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * n) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                  upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
                else 0) := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        exact upperH_fibre_reindex_weighted (Y := Y) χ (L := L) (K := K) (p1 := p1)
          (Finset.mem_filter.mp hp1).2


/-- The page 53 rough indicator is at most one. -/
private lemma roughIndicator_le_one (n z : ℕ) : Task308.roughIndicator n z ≤ 1 := by
  unfold Task308.roughIndicator
  split_ifs <;> norm_num

/-- The page 53 rough indicator is antitone in the level: a larger level divides out more integers.
-/
private lemma roughIndicator_le_of_le {n z z' : ℕ} (h : z ≤ z') :
    Task308.roughIndicator n z' ≤ Task308.roughIndicator n z := by
  have h01 : Task308.roughIndicator n z = 0 ∨ Task308.roughIndicator n z = 1 := by
    unfold Task308.roughIndicator
    split_ifs <;> simp
  have key : Task308.roughIndicator n z = 0 → Task308.roughIndicator n z' = 0 := by
    intro h0
    unfold Task308.roughIndicator at h0 ⊢
    by_cases hh : n = 1 ∨ z' ≤ n.minFac
    · have h2 : n = 1 ∨ z ≤ n.minFac := hh.elim Or.inl (fun h3 => Or.inr (le_trans h h3))
      rw [if_pos h2] at h0
      exact absurd h0 (by norm_num)
    · rw [if_neg hh]
  rcases h01 with h0 | h1
  · rw [h0, key h0]
  · rw [h1]; exact roughIndicator_le_one n z'

/-- The level ladder in its reduced form: the rough indicator at level `M` is the indicator at a
lower level `z` minus the single fibre of the least prime factor in the window `[z, M)`. Composing
`roughIndicator_level_decomp` with the fact that only the least prime factor can carry a fibre. -/
private lemma roughIndicator_eq_sub_minFac {n z M : ℕ} (hn : 2 ≤ n) (hzM : z ≤ M) :
    Task308.roughIndicator n M =
      Task308.roughIndicator n z -
        (if z ≤ n.minFac ∧ n.minFac < M then (1 : ℝ) else 0) := by
  unfold Task308.roughIndicator
  by_cases hz : z ≤ n.minFac
  · by_cases hM : n.minFac < M
    · rw [if_neg (by omega : ¬ (n = 1 ∨ M ≤ n.minFac)),
          if_pos (by omega : n = 1 ∨ z ≤ n.minFac),
          if_pos (by omega : z ≤ n.minFac ∧ n.minFac < M)]
      norm_num
    · rw [if_pos (by omega : n = 1 ∨ M ≤ n.minFac),
          if_pos (by omega : n = 1 ∨ z ≤ n.minFac),
          if_neg (by omega : ¬ (z ≤ n.minFac ∧ n.minFac < M))]
      norm_num
  · rw [if_neg (by omega : ¬ (n = 1 ∨ M ≤ n.minFac)),
        if_neg (by omega : ¬ (n = 1 ∨ z ≤ n.minFac)),
        if_neg (by omega : ¬ (z ≤ n.minFac ∧ n.minFac < M))]
    norm_num

/-- The two window tests of page 53 read as the two ends of an interval in the cofactor. -/
private lemma window_nat_iff {c : ℝ} (hc : 0 < c) {p1 n : ℕ} (hp1 : 1 ≤ p1) (hn : 1 ≤ n) :
    (((p1 : ℝ) * (n : ℝ)) ^ c ≤ (p1 : ℝ) ↔ n ≤ ⌊(p1 : ℝ) ^ (1 / c - 1)⌋₊) ∧
      ((p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ c ↔ ⌊(p1 : ℝ) ^ (1 / c - 1)⌋₊ < n) := by
  obtain ⟨h1, h2⟩ := window_interval (c := c) hc hp1 hn
  have hb : (0 : ℝ) ≤ (p1 : ℝ) ^ (1 / c - 1) := by positivity
  constructor
  · rw [h1, Nat.le_floor_iff hb]
  · rw [h2]
    exact (Nat.floor_lt hb).symm

/-- A sub-interval of an integer interval cut out by two further bounds is again an integer
interval. -/
private lemma filter_window_Ioc {a b p q : ℕ} :
    (Finset.Ioc a b).filter (fun n : ℕ => n ≤ q ∧ p < n) = Finset.Ioc (max a p) (min b q) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor <;> intro h <;> omega

/-- The `h` term's fourth frozen constant is positive and below one under the standing smallness of
`ε`. -/
private lemma upperC4_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4
  have h2 : (2 * (1 / 16 - 1 / 10 ^ 5) / 8 : ℝ) = 1 / 64 - 1 / 400000 := by norm_num
  rw [h2]
  linarith

/-- `upperC4 ε < 1` under the standing smallness of `ε`. -/
private lemma upperC4_lt_one {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC4 ε < 1 := by
  unfold upperC4
  have h2 : (2 * (1 / 16 - 1 / 10 ^ 5) / 8 : ℝ) = 1 / 64 - 1 / 400000 := by norm_num
  rw [h2]
  linarith

/-- A natural below the ceiling of a real is below that real. -/
private lemma nat_lt_ceil_iff {L : ℝ} {p : ℕ} : p < ⌈L⌉₊ ↔ (p : ℝ) < L := by
  rw [← not_le, Nat.ceil_le, not_le]

/-- One term of the level ladder: a prime dividing `n` carries a rough indicator at its own level
exactly when it is the least prime factor of `n`. -/
private lemma ladder_term_eq {n p : ℕ} (hn : 2 ≤ n) :
    (if p.Prime ∧ p ∣ n then Task308.roughIndicator n p else 0) =
      (if p = n.minFac then (1 : ℝ) else 0) := by
  by_cases hc : p.Prime ∧ p ∣ n
  · obtain ⟨hpp, hpd⟩ := hc
    have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hpd
    rw [if_pos ⟨hpp, hpd⟩, roughIndicator_eq_minFac hn p]
    by_cases hpe : p = n.minFac
    · rw [if_pos (le_of_eq hpe), if_pos hpe]
    · rw [if_neg (by omega : ¬ p ≤ n.minFac), if_neg hpe]
  · rw [if_neg hc]
    symm
    by_cases hpe : p = n.minFac
    · rw [if_pos hpe]
      exfalso
      apply hc
      rw [hpe]
      exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
    · rw [if_neg hpe]

/-- The ladder fibres summed over the primes: the number of primes of `[z, P)` that divide `n` and
lie below the level `L` is one exactly when the least prime factor of `n` lies in `[z, L)`. -/
private lemma ladder_sum_eq {n z P : ℕ} {L : ℝ} (hn : 2 ≤ n) (hP : ⌈L⌉₊ ≤ P) :
    (∑ p ∈ Finset.Ico z P,
        (if p.Prime ∧ (p : ℝ) < L ∧ p ∣ n then Task308.roughIndicator n p else 0)) =
      (if z ≤ n.minFac ∧ (n.minFac : ℝ) < L then (1 : ℝ) else 0) := by
  have hterm : ∀ p ∈ Finset.Ico z P,
      (if p.Prime ∧ (p : ℝ) < L ∧ p ∣ n then Task308.roughIndicator n p else 0) =
        (if p = n.minFac ∧ (p : ℝ) < L then (1 : ℝ) else 0) := by
    intro p _
    by_cases hc : p.Prime ∧ (p : ℝ) < L ∧ p ∣ n
    · obtain ⟨hpp, hpL, hpd⟩ := hc
      have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hpd
      rw [if_pos ⟨hpp, hpL, hpd⟩, roughIndicator_eq_minFac hn p]
      by_cases hpe : p = n.minFac
      · rw [if_pos (by omega : p ≤ n.minFac), if_pos ⟨hpe, hpL⟩]
      · rw [if_neg (by omega : ¬ p ≤ n.minFac), if_neg (by rintro ⟨h, -⟩; exact hpe h)]
    · by_cases h2 : p = n.minFac ∧ (p : ℝ) < L
      · exfalso
        apply hc
        refine ⟨?_, h2.2, ?_⟩
        · rw [h2.1]; exact Nat.minFac_prime (by omega)
        · rw [h2.1]; exact Nat.minFac_dvd n
      · rw [if_neg hc, if_neg h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : z ≤ n.minFac ∧ (n.minFac : ℝ) < L
  · have hML : n.minFac < ⌈L⌉₊ := nat_lt_ceil_iff.mpr hq.2
    have hmem : n.minFac ∈ Finset.Ico z P := Finset.mem_Ico.mpr ⟨hq.1, lt_of_lt_of_le hML hP⟩
    rw [if_pos hq, Finset.sum_eq_single n.minFac]
    · rw [if_pos ⟨rfl, hq.2⟩]
    · intro b _ hb
      rw [if_neg (by rintro ⟨hbe, -⟩; exact hb hbe)]
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg]
    rintro ⟨hpe, hpL⟩
    apply hq
    refine ⟨?_, ?_⟩
    · have := (Finset.mem_Ico.mp hp).1
      omega
    · rwa [← hpe]

/-- The level ladder in the form the `h`, `j` and `kept` leaves use: the self scaled rough indicator
of the cofactor is the indicator at a fixed lower level minus the fibres of the primes of
`[z, P)` below the level. -/
private lemma rough_level_decomp_fibre {n z P : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hz : z ≤ ⌈L⌉₊) (hP : ⌈L⌉₊ ≤ P) :
    upperRough n L =
      Task308.roughIndicator n z -
        ∑ p ∈ Finset.Ico z P,
          (if p.Prime ∧ (p : ℝ) < L ∧ p ∣ n then Task308.roughIndicator n p else 0) := by
  rw [upperRough_eq_roughIndicator_ceil hn, roughIndicator_eq_sub_minFac hn hz, ladder_sum_eq hn hP]
  congr 1
  by_cases h1 : z ≤ n.minFac
  · by_cases h3 : n.minFac < ⌈L⌉₊
    · rw [if_pos ⟨h1, h3⟩, if_pos ⟨h1, nat_lt_ceil_iff.mp h3⟩]
    · rw [if_neg (by rintro ⟨-, hc⟩; exact h3 hc),
        if_neg (by rintro ⟨-, hc⟩; exact h3 (nat_lt_ceil_iff.mpr hc))]
  · rw [if_neg (by rintro ⟨h, -⟩; exact h1 h), if_neg (by rintro ⟨h, -⟩; exact h1 h)]


/-- The lower window test forces the cofactor above one: a prime in the window `[m ^ c1, m ^ c4)` with
`c4 < 1` can only be a strict divisor, so `n ≥ 2`. -/
private lemma window_ge_two {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {p1 n : ℕ}
    (hp1 : 1 ≤ p1)
    (hw : ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
      (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) : 2 ≤ n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hw
    simp only [Nat.cast_zero, mul_zero] at hw
    have hc4 : 0 < upperC4 ε := upperC4_pos hε8
    rw [Real.zero_rpow hc4.ne'] at hw
    have hpos1 : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
    linarith [hw.2]
  · obtain ⟨-, h2⟩ := window_nat_iff (c := upperC4 ε) (upperC4_pos hε8) hp1 hpos
    have h3 : ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ < n := h2.mp hw.2
    have hc4 : upperC4 ε < 1 := upperC4_lt_one hε hε8
    have hc4pos : 0 < upperC4 ε := upperC4_pos hε8
    have hexp : (0 : ℝ) < 1 / upperC4 ε - 1 := by
      rw [sub_pos, lt_div_iff₀ hc4pos]
      linarith
    have hgt : (1 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / upperC4 ε - 1) := (Real.one_rpow _).symm
        _ ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp1) hexp.le
    have h4 : ((1 : ℕ) : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) := by exact_mod_cast hgt
    have h5 : 1 ≤ ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ := Nat.le_floor h4
    omega

/-- The level ladder summed over one fibre: the self scaled rough sum of the cofactor is the fixed
level rough sum minus the sums of its least prime factor fibres, summed over the primes of `[z, P)`.

This is the identity the `h`, `j` and `kept` leaves need: every piece on the right has a *fixed*
rough level, so it is a rough character sum over an interval and can be bounded by
`Rough514.rough_character_interval`. -/
private lemma fibre_ladder_identity {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {Y : ℝ}
    {L K Pmax : ℕ} {p1 z : ℕ}
    (hS2 : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
      (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε), 2 ≤ n)
    (hzS : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
      (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
      z ≤ ⌈((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊)
    (hPS : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
      (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
      ⌈((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ ≤ Pmax) :
    ∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
      = ∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
          (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q) -
        ∑ p ∈ Finset.Ico z Pmax,
          ∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
            (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
            (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
              ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
              else 0) := by
  set S : Finset ℕ := (Finset.Ioc (L / p1) (K / p1)).filter
    (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
      (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) with hS
  set F : ℕ → ℂ := fun n =>
    ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
      upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q) with hF
  set G : ℕ → ℂ := fun n =>
    ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
      Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q) with hG
  set H : ℕ → ℕ → ℂ := fun p n =>
    (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
      ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
        Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
      else 0) with hH
  have key : ∀ n ∈ S, F n = G n - ∑ p ∈ Finset.Ico z Pmax, H p n := by
    intro n hn
    rw [hS] at hn
    simp only [hF, hG, hH]
    rw [rough_level_decomp_fibre (hn := hS2 n hn) (hz := hzS n hn) (hP := hPS n hn)]
    rw [mul_sub, Complex.ofReal_sub, sub_mul]
    congr 1
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : (p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n)
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      simp
  calc ∑ n ∈ S, F n
      = ∑ n ∈ S, (G n - ∑ p ∈ Finset.Ico z Pmax, H p n) := Finset.sum_congr rfl key
    _ = ∑ n ∈ S, G n - ∑ n ∈ S, ∑ p ∈ Finset.Ico z Pmax, H p n := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ n ∈ S, G n - ∑ p ∈ Finset.Ico z Pmax, ∑ n ∈ S, H p n := by rw [Finset.sum_comm]


/-- The page 53 window on one fibre as an integer interval in the cofactor. -/
private lemma filter_window_eq_Ioc {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {p1 a b : ℕ}
    (hp1 : 1 ≤ p1) :
    (Finset.Ioc a b).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) =
      Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
        (min b ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊) := by
  have hpred : ∀ n : ℕ,
      (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ↔
      (n ≤ ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ ∧ ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ < n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hc4 : 0 < upperC4 ε := upperC4_pos hε8
      have hzero : ((p1 : ℝ) * ((0 : ℕ) : ℝ)) ^ upperC4 ε = 0 := by
        rw [Nat.cast_zero, mul_zero, Real.zero_rpow hc4.ne']
      constructor
      · rintro ⟨-, h2⟩
        rw [hzero] at h2
        have hp1R : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
        linarith
      · rintro ⟨-, h2⟩
        exact absurd h2 (by omega)
    · obtain ⟨h1, -⟩ := window_nat_iff (c := upperC1 ε) (upperC1_pos hε8) hp1 hpos
      obtain ⟨-, h2⟩ := window_nat_iff (c := upperC4 ε) (upperC4_pos hε8) hp1 hpos
      exact ⟨fun h => ⟨h1.mp h.1, h2.mp h.2⟩, fun h => ⟨h1.mpr h.1, h2.mpr h.2⟩⟩
  calc (Finset.Ioc a b).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
      = (Finset.Ioc a b).filter
          (fun n : ℕ => n ≤ ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ ∧
            ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ < n) := by
        refine Finset.filter_congr fun n _ => ?_
        exact hpred n
    _ = Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
          (min b ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊) := filter_window_Ioc

/-- The fixed level part of one fibre of `h`: Abel summation against the monotone recentring factor,
with the prefix bound of the rough character sum over an interval. -/
private lemma fibre_A_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {L K p1 z : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y) (hz1 : 1 ≤ z)
    (hC0 : 0 ≤ C0)
    (hpre : ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hc4p : 0 < upperC4 ε := upperC4_pos hε8
  have hc4l : upperC4 ε < 1 := upperC4_lt_one hε hε8
  have hexp : (0 : ℝ) < 1 / upperC4 ε - 1 := by
    rw [sub_pos, lt_div_iff₀ hc4p]; linarith
  have hpp1 : 1 ≤ ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ := by
    have hgt : (1 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / upperC4 ε - 1) := (Real.one_rpow _).symm
        _ ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp1one) hexp.le
    exact Nat.le_floor (by exact_mod_cast hgt)
  rw [filter_window_eq_Ioc hε hε8 hp1one]
  by_cases hle : max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ ≤
      min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊
  · have hbK : (min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊) ≤ K / p1 := min_le_left _ _
    have hbK' : ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) ≤ (K : ℝ) := by
      have h1 : ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ)
          ≤ ((K / p1 : ℕ) : ℝ) := by exact_mod_cast hbK
      have h2 : ((K / p1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_le_self K p1
      linarith
    have hbX : ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) ≤ 2 * Y :=
      le_trans hbK' hKY
    have ha1 : 1 ≤ max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ :=
      le_trans hpp1 (le_max_right _ _)
    have hb1 : 1 ≤ min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ := le_trans ha1 hle
    have hposb : (0 : ℝ) < ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) := by
      have : (0 : ℕ) < min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ := by omega
      exact_mod_cast this
    -- the recentring factor at the top of the fibre is at most two
    have hgb : Real.log ((p1 : ℝ) *
        ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ)) / Real.log Y ≤ 2 := by
      rw [div_le_iff₀ hlogY]
      have h3 : (K / p1 : ℕ) * p1 ≤ K := Nat.div_mul_le_self K p1
      have h4 : ((K / p1 : ℕ) * p1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h3
      have h5 : ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ)
          ≤ ((K / p1 : ℕ) : ℝ) := by exact_mod_cast hbK
      have h1 : (p1 : ℝ) * ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) ≤ (K : ℝ) := by
        nlinarith
      have h2 : Real.log ((p1 : ℝ) * ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ))
          ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (le_trans h1 hKY)
      have h6 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
        rw [Real.log_mul (by norm_num) hY0.ne']
        have h7 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
        linarith
      linarith
    have hM0 : (0 : ℝ) ≤ C0 * ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) *
        Real.log (2 * Y) ^ (-(A + 6)) :=
      mul_nonneg (mul_nonneg hC0 (le_of_lt hposb)) (Real.rpow_nonneg hlogX.le _)
    have hterm : ∀ n : ℕ,
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q) =
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y : ℝ) : ℂ) *
          (((Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q)) := by
      intro n; push_cast; ring
    rw [Finset.sum_congr rfl (fun n _ => hterm n)]
    refine le_trans (sum_mono_mul_le_of_prefix
      (f := fun n : ℕ => ((Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q))
      (g := fun n : ℕ => Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y)
      (A := max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
      (B := min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊) hle hM0 ?_ ?_ ?_ ?_) ?_
    · -- nonnegativity at the left end
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h1 : (1 : ℝ) ≤ ((max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ + 1 : ℕ) : ℝ) := by
        have h2 : (1 : ℕ) ≤ max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ + 1 := by omega
        exact_mod_cast h2
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1one
      nlinarith
    · -- nonnegativity at the right end
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1one
      have h4 : (1 : ℝ) ≤ ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hb1
      nlinarith
    · -- monotonicity of the recentring factor
      intro m hm
      refine div_le_div_of_nonneg_right ?_ hlogY.le
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1one
      have hmp : (0 : ℝ) < (p1 : ℝ) * (m : ℝ) := by nlinarith
      refine Real.log_le_log hmp ?_
      push_cast
      nlinarith
    · -- the prefix bound from `rough_character_interval`
      intro k hk1 hk2
      have hkX : (k : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hk2) hbX
      have hb := hpre (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊) k ha1 hkX
      refine le_trans hb ?_
      have hL : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
      have hk : (k : ℝ) ≤ ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hk2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC0) hL
    · -- the arithmetic
      have h1 : (0 : ℝ) ≤ C0 * Real.log (2 * Y) ^ (-(A + 6)) :=
        mul_nonneg hC0 (Real.rpow_nonneg hlogX.le _)
      have h2 : ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ)
          ≤ ((K / p1 : ℕ) : ℝ) := by exact_mod_cast hbK
      have h3 : (0 : ℝ) ≤ ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) :=
        le_of_lt hposb
      have h4 : (2 : ℝ) * (Real.log ((p1 : ℝ) *
          ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ)) / Real.log Y) *
          (C0 * ((min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ : ℕ) : ℝ) *
            Real.log (2 * Y) ^ (-(A + 6)))
          ≤ 2 * 2 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
        nlinarith [hgb, h1, h2, h3]
      linarith
  · rw [Finset.Ioc_eq_empty_of_le (by omega : min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ ≤
      max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊), Finset.sum_empty, norm_zero]
    have hp : (0 : ℝ) ≤ ((K / p1 : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ C0 * ((K / p1 : ℕ) : ℝ) := mul_nonneg hC0 hp
    have h2 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
    linarith [mul_nonneg h1 h2]


/-- The two frozen page 53 exponents are at most a third under the standing smallness of `ε`. -/
private lemma upperC1_le_third {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC1 ε ≤ 1 / 3 := by
  unfold upperC1
  have h2 : (7 * (2 * (1 / 16 - 1 / 10 ^ 5)) : ℝ) = 7 * (1 / 8 - 1 / 50000) := by norm_num
  rw [h2]; linarith

/-- The fourth frozen page 53 exponent is at most a third under the standing smallness of `ε`. -/
private lemma upperC4_le_third {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC4 ε ≤ 1 / 3 := by
  unfold upperC4
  have h2 : (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) = 1 / 8 - 1 / 50000 := by norm_num
  rw [h2]; linarith

/-- The exponent comparison behind the lower end of the prime fibres: with `c1, c4 ≤ 1/3` one has
`(1/c4 - 1) (1/c1 - 2) ≥ 1`. -/
private lemma exponent_product_ge_one {c1 c4 : ℝ} (h1 : 0 < c1) (h1c : c1 ≤ 1 / 3)
    (h4 : 0 < c4) (h4c : c4 ≤ 1 / 3) : 1 ≤ (1 / c4 - 1) * (1 / c1 - 2) := by
  have h1' : 3 ≤ 1 / c1 := by
    rw [le_div_iff₀ h1]; nlinarith
  have h4' : 3 ≤ 1 / c4 := by
    rw [le_div_iff₀ h4]; nlinarith
  have e1 : 1 ≤ 1 / c1 - 2 := by linarith
  have e4 : 2 ≤ 1 / c4 - 1 := by linarith
  have e0 : (0 : ℝ) ≤ 1 / c4 - 1 := by linarith
  nlinarith [e1, e4, e0]

/-- The lower end of a prime fibre of the ladder is at least the prime itself: `p` is either below
the window's low end, or so large that the level condition `p < (p1 n) ^ c1` already forces
`n > thr` with `thr ≥ p`. This is what makes `A / p ≥ 1` for the Abel step. -/
private lemma thr_ge_of_gt {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {p1 p : ℕ} (hp1 : p1.Prime)
    (hp : p.Prime) {A0 : ℕ} (hA0 : ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ ≤ A0) (hpA : A0 < p) :
    (p : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ) := by
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hc1c : upperC1 ε ≤ 1 / 3 := upperC1_le_third hε hε8
  have hc4c : upperC4 ε ≤ 1 / 3 := upperC4_le_third hε hε8
  have hp2 : 2 ≤ p := hp.two_le
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := by
    have := hp1.two_le
    exact_mod_cast (le_trans (by norm_num) this)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by linarith
  -- `p` exceeds the window's low end `p1 ^ (1/c4 - 1)`
  have hlt : (p1 : ℝ) ^ (1 / upperC4 ε - 1) < (p : ℝ) := by
    have hnat : (⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ : ℕ) + 1 ≤ p := by omega
    have h1 : (((⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ : ℕ) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hnat
    push_cast at h1
    have h2 := Nat.lt_floor_add_one ((p1 : ℝ) ^ (1 / upperC4 ε - 1))
    linarith
  -- hence `p ^ (1/c1 - 1) > p1 ^ ((1/c4 - 1) (1/c1 - 1)) ≥ p1`
  have hexp4 : (0 : ℝ) < 1 / upperC4 ε - 1 := by
    rw [sub_pos, lt_div_iff₀ hc4]; linarith
  have hexp1 : (0 : ℝ) < 1 / upperC1 ε - 1 := by
    rw [sub_pos, lt_div_iff₀ hc1]; linarith
  have hexp2 : (0 : ℝ) < 1 / upperC1 ε - 2 := by
    have h3 : (3 : ℝ) ≤ 1 / upperC1 ε := by
      rw [le_div_iff₀ hc1]; nlinarith
    linarith
  have hprod : 1 ≤ (1 / upperC4 ε - 1) * (1 / upperC1 ε - 2) :=
    exponent_product_ge_one hc1 hc1c hc4 hc4c
  have hkey : (p : ℝ) ^ (1 / upperC1 ε - 2) ≥ (p1 : ℝ) := by
    have h1 : ((p1 : ℝ) ^ (1 / upperC4 ε - 1)) ^ (1 / upperC1 ε - 2) <
        (p : ℝ) ^ (1 / upperC1 ε - 2) :=
      Real.rpow_lt_rpow (by positivity) hlt hexp2
    have h2 : ((p1 : ℝ) ^ (1 / upperC4 ε - 1)) ^ (1 / upperC1 ε - 2) =
        (p1 : ℝ) ^ ((1 / upperC4 ε - 1) * (1 / upperC1 ε - 2)) := by
      rw [← Real.rpow_mul (by positivity)]
    have h3 : (p1 : ℝ) ^ (1 : ℝ) ≤ (p1 : ℝ) ^ ((1 / upperC4 ε - 1) * (1 / upperC1 ε - 2)) :=
      Real.rpow_le_rpow_of_exponent_le hp1R hprod
    rw [Real.rpow_one] at h3
    linarith [h1, h2, h3]
  -- `thr = p ^ (1/c1 - 1) / p1 = p ^ (1/c1 - 2) * p / p1 ≥ p`
  have hsplit : (p : ℝ) ^ (1 / upperC1 ε) =
      (p : ℝ) ^ (1 / upperC1 ε - 2) * (p : ℝ) * (p : ℝ) := by
    rw [show 1 / upperC1 ε = (1 / upperC1 ε - 2) + 2 by ring]
    rw [Real.rpow_add hpR, show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hpR,
      Real.rpow_one]
    ring
  rw [hsplit, le_div_iff₀ hp1pos]
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 1 ≤ p := by omega
    exact_mod_cast this
  have hPe : (1 : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε - 2) := Real.one_le_rpow hP1 hexp2.le
  calc (p : ℝ) * (p1 : ℝ) ≤ (p : ℝ) * (p : ℝ) ^ (1 / upperC1 ε - 2) :=
        mul_le_mul_of_nonneg_left hkey hpR.le
    _ ≤ (p : ℝ) * ((p : ℝ) ^ (1 / upperC1 ε - 2) * (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpR.le
        have hPpos : (0 : ℝ) < (p : ℝ) ^ (1 / upperC1 ε - 2) :=
          Real.rpow_pos_of_pos hpR _
        nlinarith [hPpos, hP1]
    _ = (p : ℝ) ^ (1 / upperC1 ε - 2) * (p : ℝ) * (p : ℝ) := by ring


/-- One prime fibre of the ladder reindexed: the fibre over the multiples of `p` becomes a sum over
the cofactor `k = n / p` with the fixed level `p`, the level condition `p < (p1 n) ^ c1` becoming the
lower end `⌊p ^ (1/c1) / p1⌋` of the interval in `k`. -/
private lemma fibre_B_reindex {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {L K p1 p : ℕ} (hp1 : p1.Prime) (hp : p.Prime) :
    ∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
          else 0)
      = χ (p : ZMod q) *
          ∑ k ∈ Finset.Ioc
              (max (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
                ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ / p)
              (min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ / p),
            ((Real.log ((p1 : ℝ) * (p : ℝ) * (k : ℝ)) / Real.log Y *
              Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) := by
  have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
  have hp2 : 2 ≤ p := hp.two_le
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  -- the level condition is a lower bound on the cofactor
  have hlevel : ∀ n : ℕ,
      (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ↔
        ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ < n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hz : ((p1 : ℝ) * ((0 : ℕ) : ℝ)) ^ upperC1 ε = 0 := by
        rw [Nat.cast_zero, mul_zero, Real.zero_rpow hc1.ne']
      rw [hz]
      have h0' : (0 : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ) := by positivity
      constructor
      · intro h
        have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
        linarith
      · intro h
        exact absurd h (by omega)
    · have hiff := peel_level_iff (c := upperC1 ε) hc1 (d := p1) (p := p) (n := n) hp1one hpos
      have h0' : (0 : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ) := by positivity
      rw [hiff]
      exact ⟨fun h => (Nat.floor_lt h0').mpr h, fun h => (Nat.floor_lt h0').mp h⟩
  rw [filter_window_eq_Ioc hε hε8 hp1one]
  -- the prime test is redundant, and the level condition joins the lower end
  have hif : ∀ n : ℕ,
      (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
        else 0)
      = (if ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ < n ∧ p ∣ n then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
        else 0) := by
    intro n
    by_cases h : ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ < n ∧ p ∣ n
    · rw [if_pos ⟨hp, (hlevel n).mpr h.1, h.2⟩, if_pos h]
    · rw [if_neg, if_neg h]
      rintro ⟨-, hlev, hdvd⟩
      exact h ⟨(hlevel n).mp hlev, hdvd⟩
  rw [Finset.sum_congr rfl (fun n _ => hif n)]
  have hset : (Finset.Ioc (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
        (min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊)).filter
        (fun n => ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ < n ∧ p ∣ n)
      = (Finset.Ioc (max (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
          ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊)
          (min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊)).filter (fun n => p ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by omega, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      exact ⟨⟨by omega, h2⟩, by omega, h4⟩
  rw [← Finset.sum_filter, hset, Finset.sum_filter]
  -- reindex the multiples of `p`
  rw [Rough514.sum_dvd_reindex (by omega : 1 ≤ p) _ _
    (fun m => ((Real.log ((p1 : ℝ) * (m : ℝ)) / Real.log Y *
      Task308.roughIndicator m p : ℝ) : ℂ) * χ (m : ZMod q))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hchi : χ (((p * k : ℕ)) : ZMod q) = χ (p : ZMod q) * χ (k : ZMod q) := by
    push_cast
    rw [map_mul]
  have hrough : Task308.roughIndicator (p * k) p = Task308.roughIndicator k p := by
    rw [Rough514.rough_prime_mul hp, if_pos (le_refl p)]
  have harg : ((p1 : ℝ) * (((p * k : ℕ)) : ℝ)) = (p1 : ℝ) * (p : ℝ) * (k : ℝ) := by
    push_cast
    ring
  rw [hchi, hrough, harg]
  ring


set_option maxHeartbeats 20000000 in
/-- One prime fibre of the ladder, bounded: after the reindexing of `fibre_B_reindex` the sum over the
cofactor has the fixed level `p ≥ X ^ (c1/2)`, so Abel summation against the monotone recentring
factor and `Rough514.rough_character_interval` bound it by `4 C0 (K / (p1 p)) (log X) ^ (-(A+6))`. -/
private lemma fibre_B_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {L K p1 z p : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hp : p.Prime) (hpz : z ≤ p)
    (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y) (hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ))
    (hC0 : 0 ≤ C0)
    (hpre : ∀ (ζ a b : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
          else 0)‖ ≤
      4 * (C0 * ((K / p1 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := by omega
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hpL : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp1ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp1oneR : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1one
  rw [fibre_B_reindex hε hε8 χ hp1 hp]
  set A0 : ℕ := max (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
    ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ with hA0def
  set B0 : ℕ := min (K / p1) ⌊(p1 : ℝ) ^ (1 / upperC1 ε - 1)⌋₊ with hB0def
  rw [norm_mul]
  have hχ1 : ‖χ (p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  -- the lower end of the cofactor interval is at least one
  have hpA0 : p ≤ A0 := by
    by_contra hcon
    push_neg at hcon
    have hA0pp : ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊ ≤
        max (max (L / p1) ⌊(p1 : ℝ) ^ (1 / upperC4 ε - 1)⌋₊)
          ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hthr : (p : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ) :=
      thr_ge_of_gt hε hε8 hp1 hp hA0pp (by rw [← hA0def]; exact hcon)
    have hfl : p ≤ ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ := Nat.le_floor hthr
    have h1 : ⌊(p : ℝ) ^ (1 / upperC1 ε) / (p1 : ℝ)⌋₊ ≤ A0 := by
      rw [hA0def]; exact le_max_right _ _
    omega
  by_cases hbA : A0 / p ≤ B0 / p
  · have ha1 : 1 ≤ A0 / p := Nat.one_le_div_iff hp0 |>.mpr hpA0
    have hbB : B0 ≤ K / p1 := by rw [hB0def]; exact min_le_left _ _
    have hbp : ((B0 / p : ℕ) : ℝ) ≤ ((K / p1 / p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_le_div_right hbB)
    have hbX : ((B0 / p : ℕ) : ℝ) ≤ 2 * Y := by
      have h1 : ((K / p1 / p : ℕ) : ℝ) ≤ (K : ℝ) := by
        have h2 : K / p1 / p ≤ K := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
        exact_mod_cast h2
      linarith
    have hposb : (0 : ℝ) < ((B0 / p : ℕ) : ℝ) := by
      have : (0 : ℕ) < B0 / p := lt_of_lt_of_le (by omega : 0 < A0 / p) hbA
      exact_mod_cast this
    -- the recentring factor at the top of the cofactor interval is at most two
    have hgb : Real.log ((p1 : ℝ) * (p : ℝ) * ((B0 / p : ℕ) : ℝ)) / Real.log Y ≤ 2 := by
      rw [div_le_iff₀ hlogY]
      have h1 : (p : ℝ) * ((B0 / p : ℕ) : ℝ) ≤ (B0 : ℝ) := by
        have h2 : p * (B0 / p) ≤ B0 := Nat.mul_div_le B0 p
        exact_mod_cast h2
      have h3 : (B0 : ℝ) ≤ ((K / p1 : ℕ) : ℝ) := by exact_mod_cast hbB
      have h3' : ((K / p1 : ℕ) : ℝ) * (p1 : ℝ) ≤ (K : ℝ) := by
        have h2 : (K / p1) * p1 ≤ K := Nat.div_mul_le_self K p1
        exact_mod_cast h2
      have h4 : (p1 : ℝ) * (p : ℝ) * ((B0 / p : ℕ) : ℝ) ≤ (K : ℝ) := by nlinarith [hp1R]
      have h5 : Real.log ((p1 : ℝ) * (p : ℝ) * ((B0 / p : ℕ) : ℝ)) ≤ Real.log (2 * Y) :=
        Real.log_le_log (by positivity) (le_trans h4 hKY)
      have h6 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
        rw [Real.log_mul (by norm_num) hY0.ne']
        have h7 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
        linarith
      linarith
    set g : ℕ → ℝ := fun k => Real.log ((p1 : ℝ) * (p : ℝ) * (k : ℝ)) / Real.log Y with hgdef
    set F : ℕ → ℂ := fun k => ((Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) with hFdef
    set M : ℝ := C0 * ((B0 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) with hMdef
    have hM0 : (0 : ℝ) ≤ M := by
      rw [hMdef]
      exact mul_nonneg (mul_nonneg hC0 (le_of_lt hposb)) (Real.rpow_nonneg hlogX.le _)
    have hterm : ∀ k : ℕ,
        ((Real.log ((p1 : ℝ) * (p : ℝ) * (k : ℝ)) / Real.log Y *
          Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) = (g k : ℂ) * F k := by
      intro k; rw [hgdef, hFdef]; push_cast; ring
    have hga : (0 : ℝ) ≤ g (A0 / p + 1) := by
      rw [hgdef]
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h1 : (1 : ℝ) ≤ ((A0 / p + 1 : ℕ) : ℝ) := by
        have h2 : (1 : ℕ) ≤ A0 / p + 1 := by omega
        exact_mod_cast h2
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) * (p : ℝ) := by nlinarith [hp1oneR, hp1ge]
      nlinarith [h3, h1]
    have hgb2 : (0 : ℝ) ≤ g (B0 / p) := by
      rw [hgdef]
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h4 : (1 : ℝ) ≤ ((B0 / p : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ B0 / p := by omega
        exact_mod_cast this
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) * (p : ℝ) := by nlinarith [hp1oneR, hp1ge]
      nlinarith [h3, h4]
    have hinc : ∀ m ∈ Finset.Ioc (A0 / p) (B0 / p - 1), g m ≤ g (m + 1) := by
      intro m hm
      rw [hgdef]
      refine div_le_div_of_nonneg_right ?_ hlogY.le
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) * (p : ℝ) := by nlinarith [hp1oneR, hp1ge]
      refine Real.log_le_log (by nlinarith [h3, hmR]) ?_
      push_cast
      nlinarith
    have hP : ∀ k, A0 / p ≤ k → k ≤ B0 / p → ‖∑ m ∈ Finset.Ioc (A0 / p) k, F m‖ ≤ M := by
      intro k hk1 hk2
      have hkX : (k : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hk2) hbX
      have hlev : (2 * Y) ^ (upperC1 ε / 2) ≤ (p : ℝ) := le_trans hzX (by exact_mod_cast hpz)
      have hb := hpre p (A0 / p) k hlev ha1 hkX
      rw [hMdef]
      refine le_trans hb ?_
      have hL : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
      have hk : (k : ℝ) ≤ ((B0 / p : ℕ) : ℝ) := by exact_mod_cast hk2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC0) hL
    have hAbel : ‖∑ k ∈ Finset.Ioc (A0 / p) (B0 / p), (g k : ℂ) * F k‖ ≤ 2 * g (B0 / p) * M :=
      sum_mono_mul_le_of_prefix hbA hM0 hga hgb2 hinc hP
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    calc ‖χ (p : ZMod q)‖ * ‖∑ k ∈ Finset.Ioc (A0 / p) (B0 / p), (g k : ℂ) * F k‖
        ≤ 1 * ‖∑ k ∈ Finset.Ioc (A0 / p) (B0 / p), (g k : ℂ) * F k‖ :=
          mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖∑ k ∈ Finset.Ioc (A0 / p) (B0 / p), (g k : ℂ) * F k‖ := one_mul _
      _ ≤ 2 * g (B0 / p) * M := hAbel
      _ = 2 * (Real.log ((p1 : ℝ) * (p : ℝ) * ((B0 / p : ℕ) : ℝ)) / Real.log Y) *
            (C0 * ((B0 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by rw [hgdef, hMdef]
      _ ≤ 4 * (C0 * ((K / p1 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
          have h1 : (0 : ℝ) ≤ C0 * Real.log (2 * Y) ^ (-(A + 6)) :=
            mul_nonneg hC0 (Real.rpow_nonneg hlogX.le _)
          have h3 : (0 : ℝ) ≤ ((B0 / p : ℕ) : ℝ) := le_of_lt hposb
          nlinarith [hgb, h1, hbp, h3]
  · rw [Finset.Ioc_eq_empty_of_le (by omega : B0 / p ≤ A0 / p)]
    simp only [Finset.sum_empty, norm_zero, mul_zero]
    have hp' : (0 : ℝ) ≤ ((K / p1 / p : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ C0 * ((K / p1 / p : ℕ) : ℝ) := mul_nonneg hC0 hp'
    have h2 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
    linarith [mul_nonneg h1 h2]



set_option maxHeartbeats 20000000 in
/-- The `h` term of the self scaled upper coefficient at a fixed scale: the ladder decomposition turns
it into one fixed level rough character sum plus one sum of prime fibres, each a rough character sum
over an interval at a fixed level at least `(2 Y) ^ (c1/2)`, and the two reciprocal sums over `p1` and
`p` cost only logarithms. -/
private lemma upperH_self_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log Y ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ L K : ℕ, 1 ≤ L → (L : ℝ) ≤ Y → ⌊Y⌋₊ ≤ L → (K : ℝ) ≤ 2 * Y →
        ‖∑ m ∈ Finset.Ioc L K,
          ((Real.log (m : ℝ) / Real.log Y * upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
          C * Y * Real.log Y ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0pos, hC0⟩ :=
    Rough514.rough_character_interval (c := upperC1 ε / 2) (A := A + 6)
      (by linarith [upperC1_pos hε8]) (by linarith)
  refine ⟨max (96 * C0) 4, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  intro Y hY q hq hqA χ hχ L K hL hLY hLf hKY
  have hCl : (max (96 * C0) 4 : ℝ) ≤ Y := hY
  have hC4 : (4 : ℝ) ≤ Y := le_trans (le_max_right _ _) hCl
  have hY2 : 2 ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hC0Y : C0 ≤ 2 * Y := by
    have h1 : (0 : ℝ) ≤ C0 := hC0pos.le
    have h2 : C0 ≤ 96 * C0 := by nlinarith
    have h3 : 96 * C0 ≤ max (96 * C0) 4 := le_max_left _ _
    linarith
  have hlogY1 : (1 : ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc1le : upperC1 ε ≤ 1 := upperC1_le_one hε
  -- the fixed level and the top level of the ladder
  have hX : (2 * Y) ^ (upperC1 ε / 2) ≤ Y ^ upperC1 ε := level_ge hc1 hY2
  set z : ℕ := ⌈(2 * Y) ^ (upperC1 ε / 2)⌉₊ with hzdef
  set Pmax : ℕ := ⌈(K : ℝ) ^ upperC1 ε⌉₊ with hPdef
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ) := Nat.le_ceil _
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (2 * Y) ^ (upperC1 ε / 2) := by
      have h2 : (1 : ℝ) ≤ 2 * Y := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (upperC1 ε / 2) := (Real.one_rpow _).symm
        _ ≤ (2 * Y) ^ (upperC1 ε / 2) := Real.rpow_le_rpow (by norm_num) h2 (by positivity)
    have h2 : (1 : ℝ) ≤ (z : ℝ) := by
      rw [hzdef]
      exact le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  -- the modulus is within the log power the interval estimate asks for
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hqA' : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 6) := by
    have h1 : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
    have h3 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ (A + 6) := by
      have h4 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ A :=
        Real.rpow_le_rpow hlogY.le h1 hA.le
      have h5 : Real.log (2 * Y) ^ A ≤ Real.log (2 * Y) ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    linarith
  have hpre : ∀ (ζ a b : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) := by
    intro ζ a b hζ ha hb
    exact hC0 (2 * Y) hC0Y q hq hqA' χ hχ ζ hζ a b ha hb
  -- reindex the `h` term by its outer prime factor
  rw [upperH_weighted_reindex (Y := Y) χ]
  simp only [← Finset.sum_filter]
  refine le_trans (norm_sum_le _ _) ?_
  have hfibre : ∀ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ‖χ (p1 : ZMod q) *
          ∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
            (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
            ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
              upperRough n (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) +
          4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) *
            (1 + Real.log Pmax) := by
    intro p1 hp1mem
    obtain ⟨hp1K, hp1P⟩ := Finset.mem_filter.mp hp1mem
    have hp1le : p1 ≤ K := (Finset.mem_Icc.mp hp1K).2
    have hp1 : p1.Prime := hp1P
    have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
    have hmK : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε), p1 * n ≤ K := by
      intro n hn
      obtain ⟨hnI, -⟩ := Finset.mem_filter.mp hn
      have h1 : n ≤ K / p1 := (Finset.mem_Ioc.mp hnI).2
      calc p1 * n ≤ p1 * (K / p1) := Nat.mul_le_mul_left _ h1
        _ ≤ K := Nat.mul_div_le K p1
    have hmY : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε), Y ≤ (p1 : ℝ) * (n : ℝ) := by
      intro n hn
      obtain ⟨hnI, -⟩ := Finset.mem_filter.mp hn
      have h1 : L / p1 < n := (Finset.mem_Ioc.mp hnI).1
      have h2 : L < p1 * n := by
        have h3 : L / p1 + 1 ≤ n := by omega
        have h4 : p1 * (L / p1 + 1) ≤ p1 * n := Nat.mul_le_mul_left _ h3
        have h5 : L < p1 * (L / p1 + 1) := by
          have h6 := Nat.div_add_mod L p1
          have h7 : L % p1 < p1 := Nat.mod_lt _ (by omega : 0 < p1)
          have h8 : p1 * (L / p1 + 1) = p1 * (L / p1) + p1 := by ring
          omega
        omega
      have h6 : (L : ℝ) + 1 ≤ ((p1 * n : ℕ) : ℝ) := by
        have h7 : L + 1 ≤ p1 * n := by omega
        exact_mod_cast h7
      push_cast at h6
      have h7 : (Y : ℝ) < (L : ℝ) + 1 := by
        have h8 : (⌊Y⌋₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLf
        have h9 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
        linarith
      linarith
    have hS2 : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε), 2 ≤ n := by
      intro n hn
      exact window_ge_two hε hε8 hp1one (Finset.mem_filter.mp hn).2
    have hzS : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        z ≤ ⌈((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ := by
      intro n hn
      rw [hzdef]
      have h1 : (Y : ℝ) ^ upperC1 ε ≤ ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε :=
        Real.rpow_le_rpow hY0.le (hmY n hn) hc1.le
      exact Nat.ceil_le.mpr (le_trans (le_trans hX h1) (Nat.le_ceil _))
    have hPS : ∀ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
        (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
        ⌈((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ ≤ Pmax := by
      intro n hn
      rw [hPdef]
      have h1 : ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (K : ℝ) ^ upperC1 ε := by
        refine Real.rpow_le_rpow (by positivity) ?_ hc1.le
        have h2 : ((p1 * n : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hmK n hn)
        push_cast at h2 ⊢
        exact h2
      exact Nat.ceil_le.mpr (le_trans h1 (Nat.le_ceil _))
    have hAB := fibre_ladder_identity (Y := Y) χ hS2 hzS hPS
    rw [hAB]
    refine le_trans (norm_mul_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _)
      (norm_nonneg _)) ?_
    rw [one_mul]
    refine le_trans (norm_sub_le _ _) ?_
    refine add_le_add ?_ ?_
    · refine fibre_A_le hε hε8 χ hp1 (by linarith) hKY hz1 hC0pos.le ?_
      exact fun a b ha hb => hpre z a b hzX ha hb
    · refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun p =>
        (4 * (C0 * ((K / p1 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)))))
        (fun p hpI => ?_)) ?_
      · by_cases hpp : p.Prime
        · exact fibre_B_le (p := p) (z := z) hε hε8 χ hp1 hpp (Finset.mem_Ico.mp hpI).1
            (by linarith) hKY hzX hC0pos.le hpre
        · have hzero : (∑ n ∈ (Finset.Ioc (L / p1) (K / p1)).filter
              (fun n : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε),
              (if p.Prime ∧ (p : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
                ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                  Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
                else 0)) = 0 :=
            Finset.sum_eq_zero (fun n _ => if_neg (fun h => hpp h.1))
          rw [hzero, norm_zero]
          exact mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg hC0pos.le (by positivity)) (Real.rpow_nonneg hlogX.le _))
      · have h1 : ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p : ℕ) : ℝ) ≤
            ((K / p1 : ℕ) : ℝ) * (1 + Real.log Pmax) := by
          have h2 : ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p : ℕ) : ℝ) ≤
              ∑ p ∈ Finset.Ico z Pmax, ((K / p1 : ℕ) : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            simpa using Nat.cast_div_le (α := ℝ) (m := K / p1) (n := p)
          have h3 : ∑ p ∈ Finset.Ico z Pmax, ((K / p1 : ℕ) : ℝ) / (p : ℝ) =
              ((K / p1 : ℕ) : ℝ) * ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
          have h4 : ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log Pmax := by
            have hsub : Finset.Ico z Pmax ⊆ Finset.Icc 1 Pmax := by
              intro p hp
              obtain ⟨hzp, hpP⟩ := Finset.mem_Ico.mp hp
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => by positivity)) ?_
            have hh := harmonic_le_one_add_log Pmax
            rw [harmonic_eq_sum_Icc] at hh
            push_cast at hh
            simpa [one_div] using hh
          calc ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p : ℕ) : ℝ)
              ≤ ∑ p ∈ Finset.Ico z Pmax, ((K / p1 : ℕ) : ℝ) / (p : ℝ) := h2
            _ = ((K / p1 : ℕ) : ℝ) * ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) := h3
            _ ≤ ((K / p1 : ℕ) : ℝ) * (1 + Real.log Pmax) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
        calc ∑ p ∈ Finset.Ico z Pmax,
              4 * (C0 * ((K / p1 / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)))
            = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                (((K / p1 : ℕ) : ℝ) * (1 + Real.log Pmax)) := by
              refine mul_le_mul_of_nonneg_left h1 ?_
              exact mul_nonneg (mul_nonneg (by norm_num) hC0pos.le) (Real.rpow_nonneg hlogX.le _)
          _ = 4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) *
                (1 + Real.log Pmax) := by ring
  -- the outer sum over the prime factors
  refine le_trans (Finset.sum_le_sum hfibre) ?_
  have hLnn : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
  have hsum1 : ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ) ≤
      (K : ℝ) * (1 + Real.log (K : ℝ)) := by
    have h2 : ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ) ≤
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (K : ℝ) / (p1 : ℝ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      simpa using Nat.cast_div_le (α := ℝ) (m := K) (n := p)
    have h3 : ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (K : ℝ) / (p1 : ℝ) =
        (K : ℝ) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h4 : ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ) ≤
        1 + Real.log (K : ℝ) := prime_inv_sum_le K
    calc ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ)
        ≤ ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (K : ℝ) / (p1 : ℝ) := h2
      _ = (K : ℝ) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ) := h3
      _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hlogK0 : (0 : ℝ) ≤ Real.log (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log Y := by
    have h1 : Real.log (K : ℝ) ≤ Real.log (2 * Y) := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hpos) hKY
    have h2 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h3 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      linarith
    linarith
  have hlogP0 : (0 : ℝ) ≤ Real.log (Pmax : ℝ) := by
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogP : Real.log (Pmax : ℝ) ≤ 2 * Real.log Y := by
    have hKc1 : (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) := by
      rcases Nat.lt_or_ge K 2 with h | h
      · interval_cases K
        · rw [Nat.cast_zero, Real.zero_rpow hc1.ne']
        · rw [Nat.cast_one, Real.one_rpow]
      · have h2 : (1 : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) h)
        calc (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2 hc1le
          _ = (K : ℝ) := Real.rpow_one _
    have h1 : (Pmax : ℝ) ≤ (K : ℝ) := by
      rw [hPdef]
      have h2 : ⌈(K : ℝ) ^ upperC1 ε⌉₊ ≤ K := Nat.ceil_le.mpr hKc1
      exact_mod_cast h2
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · exact le_trans (Real.log_le_log (by exact_mod_cast hpos) h1) hlogK
  -- combine
  have hstep : ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      (4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) +
        4 * (C0 * ((K / p1 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) * (1 + Real.log Pmax))
      = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log Pmax) *
          ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hstep]
  -- the logarithms
  have hlogXge : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
  have hLXle : Real.log (2 * Y) ^ (-(A + 6)) ≤ Real.log Y ^ (-(A + 6)) :=
    Real.rpow_le_rpow_of_nonpos hlogY hlogXge (by linarith)
  have hpow : Real.log Y ^ (-(A + 6)) * (Real.log Y * Real.log Y) = Real.log Y ^ (-(A + 4)) := by
    rw [show Real.log Y * Real.log Y = Real.log Y ^ (2 : ℝ) from by rw [Real.rpow_two]; ring]
    rw [← Real.rpow_add hlogY]
    congr 1
    ring
  have hlY : (0 : ℝ) ≤ Real.log Y ^ (-A) := Real.rpow_nonneg hlogY.le _
  have hl4 : Real.log Y ^ (-(A + 4)) ≤ Real.log Y ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlogY1 (by linarith)
  have hYnn : (0 : ℝ) ≤ Y := hY0.le
  have h1 : (2 + Real.log Pmax) ≤ 4 * Real.log Y := by linarith
  have h2 : (1 + Real.log (K : ℝ)) ≤ 3 * Real.log Y := by linarith
  have hp2 : (0 : ℝ) ≤ 2 + Real.log Pmax := by linarith
  have hp3 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
  have hprod : (2 + Real.log Pmax) * ((K : ℝ) * (1 + Real.log (K : ℝ))) ≤
      (4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y)) := by
    refine mul_le_mul h1 (mul_le_mul hKY h2 hp3 (by linarith)) (by nlinarith [hp2, hp3])
      (by nlinarith [hlogY1])
  have hW : Real.log (2 * Y) ^ (-(A + 6)) * ((4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y)))
      ≤ 24 * Y * Real.log Y ^ (-A) := by
    have hWy : (0 : ℝ) ≤ 4 * Real.log Y * ((2 * Y) * (3 * Real.log Y)) := by
      have h3 : (0 : ℝ) ≤ Real.log Y := hlogY.le
      nlinarith [h3, hYnn]
    have hsplit : Real.log (2 * Y) ^ (-(A + 6)) * ((4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y)))
        = 24 * Y * (Real.log (2 * Y) ^ (-(A + 6)) * (Real.log Y * Real.log Y)) := by ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right hLXle (by positivity)) ?_
    rw [hpow]
    exact hl4
  calc 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log Pmax) *
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ)
      ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
          ((2 + Real.log Pmax) * ((K : ℝ) * (1 + Real.log (K : ℝ)))) := by
        have hnn : (0 : ℝ) ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) := by positivity
        have hstep2 := mul_le_mul_of_nonneg_left hsum1 hp2
        calc 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log Pmax) *
              ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K / p1 : ℕ) : ℝ)
            = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                ((2 + Real.log Pmax) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
                  ((K / p1 : ℕ) : ℝ)) := by ring
          _ ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                ((2 + Real.log Pmax) * ((K : ℝ) * (1 + Real.log (K : ℝ)))) :=
              mul_le_mul_of_nonneg_left hstep2 hnn
    _ ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
          ((4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y))) := by
        refine mul_le_mul_of_nonneg_left hprod ?_
        positivity
    _ = 4 * C0 * (Real.log (2 * Y) ^ (-(A + 6)) * ((4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y)))) := by
        ring
    _ ≤ 4 * C0 * (24 * Y * Real.log Y ^ (-A)) := by
        refine mul_le_mul_of_nonneg_left hW ?_
        exact mul_nonneg (by norm_num) hC0pos.le
    _ = 96 * C0 * Y * Real.log Y ^ (-A) := by ring
    _ ≤ max (96 * C0) 4 * Y * Real.log Y ^ (-A) := by
        have h4 : 96 * C0 ≤ max (96 * C0) 4 := le_max_left _ _
        have h6 : (0 : ℝ) ≤ Y * Real.log Y ^ (-A) := mul_nonneg hYnn hlY
        calc 96 * C0 * Y * Real.log Y ^ (-A) = (96 * C0) * (Y * Real.log Y ^ (-A)) := by ring
          _ ≤ max (96 * C0) 4 * (Y * Real.log Y ^ (-A)) := mul_le_mul_of_nonneg_right h4 h6
          _ = max (96 * C0) 4 * Y * Real.log Y ^ (-A) := by ring


/-- The `j` term of one outer prime factor, reindexed by the cofactor: the inner `p2`-sum is carried
along, and after `m = p1 * n` its window is the window at the level `p1 * n` with the fixed upper end
`p2 < p1`. -/
private lemma upperJ_fibre_reindex {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q)
    {L K p1 : ℕ} (hp1 : 1 ≤ p1) :
    ∑ m ∈ Finset.Ioc L K,
        (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
          ((Real.log (m : ℝ) / Real.log Y *
            (∑ p2 ∈ (m / p1).primeFactors.filter
              (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
              upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
          else 0)
      = χ (p1 : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
            (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
              then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                (∑ p2 ∈ n.primeFactors.filter
                  (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                    (p2 : ℝ) < (p1 : ℝ)),
                  upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
                χ (n : ZMod q)
              else 0) := by
  have hp1pos : 0 < p1 := by omega
  have hsplit : ∀ m : ℕ,
      (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
        ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
        else 0)
      = (if p1 ∣ m then
          (if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
            ((Real.log (m : ℝ) / Real.log Y *
              (∑ p2 ∈ (m / p1).primeFactors.filter
                (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
                upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0)
          else 0) := by
    intro m
    by_cases h : p1 ∣ m <;>
      by_cases h2 : ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) <;>
      simp [h, h2]
  rw [Finset.sum_congr rfl (fun m _ => hsplit m)]
  rw [Rough514.sum_dvd_reindex hp1 L K
    (fun m => if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
        ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
        else 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdiv : (p1 * n) / p1 = n := Nat.mul_div_cancel_left n hp1pos
  have hcast : (((p1 * n : ℕ)) : ℝ) = (p1 : ℝ) * (n : ℝ) := by push_cast; ring
  have hchi : χ (((p1 * n : ℕ)) : ZMod q) = χ (p1 : ZMod q) * χ (n : ZMod q) := by
    push_cast
    rw [map_mul]
  have hsum : (∑ p2 ∈ ((p1 * n) / p1).primeFactors.filter
        (fun p2 : ℕ => (((p1 * n : ℕ)) : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        upperRough ((p1 * n) / p1 / p2) ((((p1 * n : ℕ)) : ℝ) ^ upperC1 ε))
      = ∑ p2 ∈ n.primeFactors.filter
        (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) := by
    rw [hdiv, hcast]
  rw [hsum, hchi, hcast]
  by_cases hw : ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
      (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε
  · rw [if_pos hw, if_pos hw]
    ring
  · rw [if_neg hw, if_neg hw]
    ring

/-- The `j` term reindexed by its outer prime factor, with the recentring factor inside the double
sum and the inner `p2`-sum carried along. -/
private lemma upperJ_weighted_reindex {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L K : ℕ} :
    ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperJ ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                  (∑ p2 ∈ n.primeFactors.filter
                    (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                      (p2 : ℝ) < (p1 : ℝ)),
                    upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
                  χ (n : ZMod q)
                else 0) := by
  have hper : ∀ m ∈ Finset.Ioc L K,
      ((Real.log (m : ℝ) / Real.log Y * upperJ ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
              (∑ p2 ∈ (m / p1).primeFactors.filter
                (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
                upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := by
    intro m hm
    obtain ⟨hmL, hmK⟩ := Finset.mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hset : m.primeFactors.filter
          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε)
        = ((Finset.Icc 2 K).filter Nat.Prime).filter
            (fun p1 => p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hm0 hpd).trans hmK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    have hinner : upperJ ε (m : ℝ) m =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then (∑ p2 ∈ (m / p1).primeFactors.filter
              (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
              upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) else 0) := by
      unfold upperJ
      rw [hset, Finset.sum_filter]
    rw [hinner, Finset.mul_sum]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    by_cases h : (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  calc ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperJ ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ Finset.Ioc L K, ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
              (∑ p2 ∈ (m / p1).primeFactors.filter
                (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
                upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := Finset.sum_congr rfl hper
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ m ∈ Finset.Ioc L K,
            (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
              then ((Real.log (m : ℝ) / Real.log Y *
                (∑ p2 ∈ (m / p1).primeFactors.filter
                  (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
                  upperRough (m / p1 / p2) ((m : ℝ) ^ upperC1 ε)) : ℝ) : ℂ) * χ (m : ZMod q)
              else 0) := Finset.sum_comm
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                  (∑ p2 ∈ n.primeFactors.filter
                    (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                      (p2 : ℝ) < (p1 : ℝ)),
                    upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
                  χ (n : ZMod q)
                else 0) := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        exact upperJ_fibre_reindex (Y := Y) χ (le_trans (by norm_num) (Finset.mem_filter.mp hp1).2.two_le)

/-- Peeling the second prime factor of the `j` term: for a fixed outer prime `p1` the inner sum over the
prime factors of the cofactor in the window `[(p1 n)^c1, p1)` becomes a sum over the fixed prime set,
the two sums are interchanged, and the multiples of `p2` are reindexed by `n = p2 * k`. What remains is
a condition on `k` plus the fixed ordering `p2 < p1`. -/
private lemma upperJ_inner_peel {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L' K' p1 : ℕ}
    (hp1 : 1 ≤ p1) :
    ∑ n ∈ Finset.Ioc L' K',
        (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            (∑ p2 ∈ n.primeFactors.filter
              (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                (p2 : ℝ) < (p1 : ℝ)),
              upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
            χ (n : ZMod q)
          else 0)
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then
            χ (p2 : ZMod q) *
              ∑ k ∈ Finset.Ioc (L' / p2) (K' / p2),
                (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                    (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
                  then ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                    upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                    χ (k : ZMod q)
                  else 0)
            else 0) := by
  have hone : ∀ n ∈ Finset.Ioc L' K',
      (∑ p2 ∈ n.primeFactors.filter
        (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε))
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < (p1 : ℝ))) then
            upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) else 0) := by
    intro n hn
    obtain ⟨hnL, hnK⟩ := Finset.mem_Ioc.mp hn
    have hn0 : 0 < n := by omega
    have hset : n.primeFactors.filter
          (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))
        = ((Finset.Icc 2 K').filter Nat.Prime).filter
            (fun p2 => p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hn0 hpd).trans hnK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    rw [hset, Finset.sum_filter]
  have hper : ∀ n ∈ Finset.Ioc L' K',
      (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          (∑ p2 ∈ n.primeFactors.filter
            (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ)),
            upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
          χ (n : ZMod q)
        else 0)
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
              p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                (p2 : ℝ) < (p1 : ℝ))) then
            ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
              upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
              χ (n : ZMod q)
            else 0) := by
    intro n hn
    rw [hone n hn]
    by_cases hA : (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
    · rw [if_pos hA, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      by_cases hB : (p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < (p1 : ℝ)))
      · rw [if_pos hB, if_pos ⟨hA, hB⟩]
      · rw [if_neg hB, if_neg (fun h => hB h.2)]
        simp
    · rw [if_neg hA]
      refine (Finset.sum_eq_zero fun p2 _ => ?_).symm
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hA h1
  rw [Finset.sum_congr rfl hper, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 hp2 => ?_
  have hp2P : p2.Prime := (Finset.mem_filter.mp hp2).2
  have hp2pos : 0 < p2 := hp2P.pos
  by_cases hlt : (p2 : ℝ) < (p1 : ℝ)
  · rw [if_pos hlt]
    have hsplit : ∀ n : ℕ,
        (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
            p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ))) then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
            χ (n : ZMod q)
          else 0)
        = (if p2 ∣ n then
            (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
                (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ))) then
              ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                χ (n : ZMod q)
              else 0)
            else 0) := by
      intro n
      by_cases h : p2 ∣ n <;>
        by_cases h2 : ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
            (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))) <;>
        simp [h, h2]
    rw [Finset.sum_congr rfl (fun n _ => hsplit n)]
    rw [Rough514.sum_dvd_reindex (le_trans (by norm_num) hp2P.two_le) L' K'
      (fun n => if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
          (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))) then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (n : ZMod q)
        else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv : (p2 * k) / p2 = k := Nat.mul_div_cancel_left k hp2pos
    have hchi : χ (((p2 * k : ℕ)) : ZMod q) = χ (p2 : ZMod q) * χ (k : ZMod q) := by
      push_cast
      rw [map_mul]
    have harg : ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) = ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ) := by
      push_cast; ring
    have hrough : upperRough ((p2 * k) / p2) (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC1 ε)
        = upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) := by
      rw [hdiv, harg]
    have hlogeq : Real.log ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) / Real.log Y =
        Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y := by rw [harg]
    have hcond : ((((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC4 ε) ∧
          (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)))
        ↔ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
          (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) := by
      rw [harg]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, hlt⟩⟩
    rw [hrough, hlogeq, hchi]
    by_cases hc : ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
        (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      ring
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
      ring
  · rw [if_neg hlt]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg]
    rintro ⟨-, -, -, h4⟩
    exact hlt h4

/-- The level ladder summed over an arbitrary index set: for any `S` of integers above one the self
scaled rough sum of the cofactor is the fixed level rough sum minus the sums of the least prime factor
fibres. Generalises `fibre_ladder_identity`, which is this statement for the window filtered interval
of one prime factor, to the index sets that the `j` and `kept` fibres produce. -/
private lemma ladder_identity_general {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {Y : ℝ}
    {d Pmax z : ℕ} {S : Finset ℕ}
    (hS2 : ∀ n ∈ S, 2 ≤ n)
    (hzS : ∀ n ∈ S, z ≤ ⌈((d : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊)
    (hPS : ∀ n ∈ S, ⌈((d : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ ≤ Pmax) :
    ∑ n ∈ S, ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
        upperRough n (((d : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q)
      = ∑ n ∈ S, ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
          Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q) -
        ∑ p ∈ Finset.Ico z Pmax,
          ∑ n ∈ S,
            (if p.Prime ∧ (p : ℝ) < ((d : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
              ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
                Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
              else 0) := by
  set F : ℕ → ℂ := fun n =>
    ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
      upperRough n (((d : ℝ) * (n : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) * χ (n : ZMod q) with hF
  set G : ℕ → ℂ := fun n =>
    ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
      Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q) with hG
  set H : ℕ → ℕ → ℂ := fun p n =>
    (if p.Prime ∧ (p : ℝ) < ((d : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n then
      ((Real.log ((d : ℝ) * (n : ℝ)) / Real.log Y *
        Task308.roughIndicator n p : ℝ) : ℂ) * χ (n : ZMod q)
      else 0) with hH
  have key : ∀ n ∈ S, F n = G n - ∑ p ∈ Finset.Ico z Pmax, H p n := by
    intro n hn
    simp only [hF, hG, hH]
    rw [rough_level_decomp_fibre (hn := hS2 n hn) (hz := hzS n hn) (hP := hPS n hn)]
    rw [mul_sub, Complex.ofReal_sub, sub_mul]
    congr 1
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : (p.Prime ∧ (p : ℝ) < ((d : ℝ) * (n : ℝ)) ^ upperC1 ε ∧ p ∣ n)
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      simp
  calc ∑ n ∈ S, F n
      = ∑ n ∈ S, (G n - ∑ p ∈ Finset.Ico z Pmax, H p n) := Finset.sum_congr rfl key
    _ = ∑ n ∈ S, G n - ∑ n ∈ S, ∑ p ∈ Finset.Ico z Pmax, H p n := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ n ∈ S, G n - ∑ p ∈ Finset.Ico z Pmax, ∑ n ∈ S, H p n := by rw [Finset.sum_comm]

/-- The fixed level part of one fibre over a plain interval: Abel summation against the monotone
recentring factor `log (d k)/log Y` with the prefix bound of the rough character sum. This is
`fibre_A_le` without the window conversion, for the interval index sets that the `j` and `kept`
fibres produce. -/
private lemma interval_A_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {d K z a b : ℕ} {C0 A : ℝ}
    (hd : 1 ≤ d) (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y) (hz1 : 1 ≤ z)
    (hab : a ≤ b) (ha1 : 1 ≤ a) (hdbK : d * b ≤ K) (hC0 : 0 ≤ C0)
    (hpre : ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n z : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ k ∈ Finset.Ioc a b,
        ((Real.log ((d : ℝ) * (k : ℝ)) / Real.log Y *
          Task308.roughIndicator k z : ℝ) : ℂ) * χ (k : ZMod q)‖ ≤
      4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hb1 : 1 ≤ b := le_trans ha1 hab
  have hposb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbX : (b : ℝ) ≤ 2 * Y := by
    have h1 : ((d * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdbK
    push_cast at h1
    nlinarith
  have hdb2 : (d : ℝ) * (b : ℝ) ≤ 2 * Y := by
    have h1 : ((d * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdbK
    push_cast at h1
    linarith
  -- the recentring factor at the top of the interval is at most two
  have hgb : Real.log ((d : ℝ) * (b : ℝ)) / Real.log Y ≤ 2 := by
    rw [div_le_iff₀ hlogY]
    have h2 : Real.log ((d : ℝ) * (b : ℝ)) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by positivity) hdb2
    have h6 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h7 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      linarith
    linarith
  have hM0 : (0 : ℝ) ≤ C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) :=
    mul_nonneg (mul_nonneg hC0 hposb.le) (Real.rpow_nonneg hlogX.le _)
  have hterm : ∀ k : ℕ,
      ((Real.log ((d : ℝ) * (k : ℝ)) / Real.log Y *
        Task308.roughIndicator k z : ℝ) : ℂ) * χ (k : ZMod q) =
      ((Real.log ((d : ℝ) * (k : ℝ)) / Real.log Y : ℝ) : ℂ) *
        (((Task308.roughIndicator k z : ℝ) : ℂ) * χ (k : ZMod q)) := by
    intro k; push_cast; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  refine le_trans (sum_mono_mul_le_of_prefix
    (f := fun k : ℕ => ((Task308.roughIndicator k z : ℝ) : ℂ) * χ (k : ZMod q))
    (g := fun k : ℕ => Real.log ((d : ℝ) * (k : ℝ)) / Real.log Y)
    (A := a) (B := b) hab hM0 ?_ ?_ ?_ ?_) ?_
  · -- nonnegativity at the left end
    refine div_nonneg (Real.log_nonneg ?_) hlogY.le
    have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      have h2 : (1 : ℕ) ≤ a + 1 := by omega
      exact_mod_cast h2
    have h3 : (1 : ℝ) ≤ (d : ℝ) := hdR
    nlinarith
  · -- nonnegativity at the right end
    refine div_nonneg (Real.log_nonneg ?_) hlogY.le
    have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    nlinarith [hdR, hb1R]
  · -- monotonicity
    intro m hm
    refine div_le_div_of_nonneg_right ?_ hlogY.le
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmp : (0 : ℝ) < (d : ℝ) * (m : ℝ) := by nlinarith
    refine Real.log_le_log hmp ?_
    push_cast
    nlinarith
  · -- the prefix bound
    intro k hk1 hk2
    have hkX : (k : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hk2) hbX
    have hb := hpre a k ha1 hkX
    refine le_trans hb ?_
    have hL : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
    have hk : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hk2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC0) hL
  · -- the arithmetic
    have h3 : (0 : ℝ) ≤ (b : ℝ) := hposb.le
    have h4 : (2 : ℝ) * (Real.log ((d : ℝ) * (b : ℝ)) / Real.log Y) *
        (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) ≤
        4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
      have h1 : (0 : ℝ) ≤ C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) := hM0
      nlinarith [hgb, h1]
    linarith

/-- Sharper rational bounds on the two frozen exponents, used by the two-prime threshold argument:
`c1` lies in `[31/250, 1/8]` and `c4` is at most `133/500`. -/
private lemma upperC1_bounds {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC1 ε ≤ 1 / 8 ∧ 31 / 250 ≤ upperC1 ε := by
  have h2 : (7 * (2 * (1 / 16 - 1 / 10 ^ 5)) : ℝ) = 7 * (1 / 8 - 1 / 50000) := by norm_num
  constructor
  · unfold upperC1; rw [h2]; nlinarith [hε.le, hε8]
  · unfold upperC1; rw [h2]; linarith

/-- The fourth frozen exponent is at most `133/500`. -/
private lemma upperC4_le_133_500 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC4 ε ≤ 133 / 500 := by
  have h2 : (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) = 1 / 8 - 1 / 50000 := by norm_num
  unfold upperC4; rw [h2]; nlinarith [hε.le, hε8]

/-- The exponent comparison of the two-prime threshold: `2 ≤ (1/c4 - 2)(1/c1 - 1)`. -/
private lemma exponent_pair_ge_two {c1 c4 : ℝ} (h1 : 0 < c1) (h1hi : c1 ≤ 1 / 8)
    (h4 : 0 < c4) (h4hi : c4 ≤ 133 / 500) :
    2 ≤ (1 / c4 - 2) * (1 / c1 - 1) := by
  have h4' : (500 : ℝ) / 133 ≤ 1 / c4 := by rw [le_div_iff₀ h4]; nlinarith
  have h1' : (8 : ℝ) ≤ 1 / c1 := by rw [le_div_iff₀ h1]; nlinarith
  have e4 : (234 : ℝ) / 133 ≤ 1 / c4 - 2 := by linarith
  have e1 : (7 : ℝ) ≤ 1 / c1 - 1 := by linarith
  have e0 : (0 : ℝ) ≤ 1 / c4 - 2 := by linarith
  calc (2 : ℝ) ≤ 7 * (234 / 133) := by norm_num
    _ = (234 / 133) * 7 := by ring
    _ ≤ (1 / c4 - 2) * (1 / c1 - 1) := mul_le_mul e4 e1 (by norm_num) e0

/-- The two-prime threshold: if the index interval's low end is at least the pair window's floor
`p1 ^ (1/c4) / (p1 p2)` and below `p`, then `p ≤ p ^ (1/c1) / (p1 p2)`, so the prime fibre's level
condition forces the cofactor above one. Since `p2 < p1`, the floor hypothesis gives
`p > p1 ^ (1/c4 - 2)`, and `p1 ^ ((1/c4 - 2)(1/c1 - 1)) ≥ p1 ^ 2 > p1 p2` closes the argument. -/
private lemma thr_ge_of_gt_pair {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {p1 p2 p : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p2 < p1) (hp : p.Prime)
    {A0 : ℕ} (hA0 : ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ≤ A0)
    (hpA : A0 < p) :
    (p : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  obtain ⟨hc1hi, hc1lo⟩ := upperC1_bounds hε hε8
  have hc4hi : upperC4 ε ≤ 133 / 500 := upperC4_le_133_500 hε hε8
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := by
    exact_mod_cast (le_trans (by norm_num) hp1.two_le)
  have hdR : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := by positivity
  -- the interval's low end is below `p`, so the pair window's floor is below `p`
  have hx : (p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)) < (p : ℝ) := by
    have hnat : ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ + 1 ≤ p := by omega
    have h1 : (((⌊(p1 : ℝ) ^ (1 / upperC4 ε) /
        ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ)) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast hnat
    have h2 := Nat.lt_floor_add_one ((p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)))
    linarith
  have h2 : (p1 : ℝ) ^ (1 / upperC4 ε) < (p : ℝ) * ((p1 : ℝ) * (p2 : ℝ)) := by
    have h3 := mul_lt_mul_of_pos_right hx hdR
    rwa [div_mul_cancel₀ _ hdR.ne'] at h3
  -- hence `p1 ^ (1/c4 - 2) < p`
  have hsplit : (p1 : ℝ) ^ (1 / upperC4 ε) = (p1 : ℝ) ^ (1 / upperC4 ε - 1) * (p1 : ℝ) := by
    nth_rewrite 1 [show 1 / upperC4 ε = (1 / upperC4 ε - 1) + 1 by ring]
    rw [Real.rpow_add hp1pos, Real.rpow_one]
  have h3 : (p1 : ℝ) ^ (1 / upperC4 ε - 1) < (p : ℝ) * (p2 : ℝ) := by
    rw [hsplit] at h2
    have h2' : (p1 : ℝ) ^ (1 / upperC4 ε - 1) * (p1 : ℝ) < ((p : ℝ) * (p2 : ℝ)) * (p1 : ℝ) := by
      nlinarith [h2]
    exact lt_of_mul_lt_mul_right h2' hp1pos.le
  have h4 : (p1 : ℝ) ^ (1 / upperC4 ε - 2) < (p : ℝ) := by
    have h5 : (p1 : ℝ) ^ (1 / upperC4 ε - 1) / (p2 : ℝ) < (p : ℝ) := by
      rw [div_lt_iff₀ hp2R]
      linarith
    have h6 : (p1 : ℝ) ^ (1 / upperC4 ε - 2) ≤ (p1 : ℝ) ^ (1 / upperC4 ε - 1) / (p2 : ℝ) := by
      have h9 : (p1 : ℝ) ^ (1 / upperC4 ε - 2) = (p1 : ℝ) ^ (1 / upperC4 ε - 1) / (p1 : ℝ) := by
        have hsub : 1 / upperC4 ε - 2 = (1 / upperC4 ε - 1) - 1 := by ring
        rw [hsub, Real.rpow_sub hp1pos, Real.rpow_one]
      rw [h9]
      refine div_le_div_of_nonneg_left (Real.rpow_nonneg hp1pos.le _) hp2R ?_
      exact_mod_cast le_of_lt hlt
    linarith
  -- raise to `1/c1 - 1` and compare exponents
  have hexp : (0 : ℝ) < 1 / upperC1 ε - 1 := by
    rw [sub_pos, lt_div_iff₀ hc1]; linarith
  have hprod : 2 ≤ (1 / upperC4 ε - 2) * (1 / upperC1 ε - 1) :=
    exponent_pair_ge_two hc1 hc1hi hc4 hc4hi
  have h5 : ((p1 : ℝ) ^ (1 / upperC4 ε - 2)) ^ (1 / upperC1 ε - 1) <
      (p : ℝ) ^ (1 / upperC1 ε - 1) :=
    Real.rpow_lt_rpow (by positivity) h4 hexp
  rw [← Real.rpow_mul hp1pos.le] at h5
  have h6 : (p1 : ℝ) ^ (2 : ℝ) ≤ (p1 : ℝ) ^ ((1 / upperC4 ε - 2) * (1 / upperC1 ε - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hp1R hprod
  have h7 : (p1 : ℝ) * (p2 : ℝ) < (p1 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h8 : (p2 : ℝ) < (p1 : ℝ) := by exact_mod_cast hlt
    nlinarith
  have h8 : (p1 : ℝ) * (p2 : ℝ) < (p : ℝ) ^ (1 / upperC1 ε - 1) := by
    calc (p1 : ℝ) * (p2 : ℝ) < (p1 : ℝ) ^ (2 : ℝ) := h7
      _ ≤ (p1 : ℝ) ^ ((1 / upperC4 ε - 2) * (1 / upperC1 ε - 1)) := h6
      _ < (p : ℝ) ^ (1 / upperC1 ε - 1) := h5
  -- conclude
  rw [le_div_iff₀ hdR]
  calc (p : ℝ) * ((p1 : ℝ) * (p2 : ℝ)) ≤ (p : ℝ) ^ (1 / upperC1 ε - 1) * (p : ℝ) := by
        nlinarith [h8, hpR]
    _ = (p : ℝ) ^ (1 / upperC1 ε) := by
        rw [show (1 : ℝ) / upperC1 ε = (1 / upperC1 ε - 1) + 1 by ring,
          Real.rpow_add hpR, Real.rpow_one]
        ring

/-- The prime fibre of the ladder over a plain interval: the level condition is a lower bound on the
index, the multiples of `p` are reindexed by `k = p m`, and the cofactor interval starts at one because
the two-prime threshold puts its low end above `p`. Abel summation then gives the same bound as
`fibre_B_le`, with `d = p1 p2` as the multiplier of the recentring factor. -/
private lemma interval_B_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {K p1 p2 z p a b : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p2 < p1) (hp : p.Prime) (hpz : z ≤ p)
    (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y) (hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ))
    (hdbK : p1 * p2 * b ≤ K) (hab : a ≤ b)
    (hwlo : ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ≤ a)
    (hC0 : 0 ≤ C0)
    (hpre : ∀ (ζ a' b' : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a' → (b' : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a' b', ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b' : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ k ∈ Finset.Ioc a b,
        (if p.Prime ∧ (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k then
          ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
            Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q)
          else 0)‖ ≤
      4 * (C0 * ((b / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hp0 : 0 < p := hp.pos
  have hp2le : 2 ≤ p := hp.two_le
  have hdR : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := by
    have h1 : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
    have h2 : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
    positivity
  -- (i) the level condition as a lower bound on the index
  have hlevel : ∀ k : ℕ,
      (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ↔
        ⌊(p : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ < k := by
    intro k
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have hz : (((p1 : ℝ) * (p2 : ℝ)) * ((0 : ℕ) : ℝ)) ^ upperC1 ε = 0 := by
        rw [Nat.cast_zero, mul_zero, Real.zero_rpow hc1.ne']
      rw [hz]
      have h0' : (0 : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      constructor
      · intro h
        have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
        linarith
      · intro h
        exact absurd h (by omega)
    · have hd : 1 ≤ p1 * p2 := by
        have h1 : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
        have h2 : 1 ≤ p2 := le_trans (by norm_num) hp2.two_le
        calc 1 = 1 * 1 := by ring
          _ ≤ p1 * p2 := Nat.mul_le_mul h1 h2
      have hiff := peel_level_iff (c := upperC1 ε) hc1 (d := p1 * p2) (p := p) (n := k) hd hpos
      have hcast : (((p1 * p2 : ℕ)) : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by push_cast; ring
      rw [hcast] at hiff
      have h0' : (0 : ℝ) ≤ (p : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      rw [hiff]
      exact ⟨fun h => (Nat.floor_lt h0').mpr h, fun h => (Nat.floor_lt h0').mp h⟩
  set thr : ℝ := (p : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) with hthrdef
  -- (ii) the low end of the index interval is at least `p`
  have hpA0 : p ≤ max a ⌊thr⌋₊ := by
    by_cases hpa : p ≤ a
    · exact le_trans hpa (le_max_left _ _)
    · push_neg at hpa
      have hthr : (p : ℝ) ≤ thr :=
        thr_ge_of_gt_pair hε hε8 hp1 hp2 hlt hp hwlo hpa
      have hfl : p ≤ ⌊thr⌋₊ := Nat.le_floor hthr
      exact le_trans hfl (le_max_right _ _)
  -- (iii) the support is the multiples of `p` in the interval `(max a ⌊thr⌋, b]`
  have hif : ∀ k : ℕ,
      (if p.Prime ∧ (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k then
        ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
          Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q)
        else 0)
      = (if ⌊thr⌋₊ < k ∧ p ∣ k then
        ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
          Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q)
        else 0) := by
    intro k
    rw [← hthrdef] at *
    by_cases h : ⌊thr⌋₊ < k ∧ p ∣ k
    · rw [if_pos ⟨hp, (hlevel k).mpr h.1, h.2⟩, if_pos h]
    · rw [if_neg, if_neg h]
      rintro ⟨-, hlev, hdvd⟩
      exact h ⟨(hlevel k).mp hlev, hdvd⟩
  rw [Finset.sum_congr rfl (fun k _ => hif k)]
  have hset : (Finset.Ioc a b).filter (fun k => ⌊thr⌋₊ < k ∧ p ∣ k)
      = (Finset.Ioc (max a ⌊thr⌋₊) b).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by omega, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      exact ⟨⟨by omega, h2⟩, by omega, h4⟩
  rw [← Finset.sum_filter, hset, Finset.sum_filter]
  -- (iv) reindex the multiples of `p`
  rw [Rough514.sum_dvd_reindex (le_trans (by norm_num) hp2le) _ _
    (fun m => ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (m : ℝ)) / Real.log Y *
      Task308.roughIndicator m p : ℝ) : ℂ) * χ (m : ZMod q))]
  -- (v) Abel on the cofactor interval
  have hlow1 : 1 ≤ max a ⌊thr⌋₊ / p := Nat.one_le_div_iff hp0 |>.mpr hpA0
  have hterm : ∀ m : ℕ,
      ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * ((p * m : ℕ) : ℝ)) / Real.log Y *
        Task308.roughIndicator (p * m) p : ℝ) : ℂ) * χ (((p * m : ℕ)) : ZMod q)
      = χ (p : ZMod q) * (((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * (m : ℝ)) / Real.log Y : ℝ) : ℂ) *
        (((Task308.roughIndicator m p : ℝ) : ℂ) * χ (m : ZMod q))) := by
    intro m
    have hrough : Task308.roughIndicator (p * m) p = Task308.roughIndicator m p := by
      rw [Rough514.rough_prime_mul hp, if_pos (le_refl p)]
    have harg : (((p1 : ℝ) * (p2 : ℝ)) * (((p * m : ℕ)) : ℝ)) =
        ((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * (m : ℝ) := by push_cast; ring
    have hchi : χ (((p * m : ℕ)) : ZMod q) = χ (p : ZMod q) * χ (m : ZMod q) := by
      push_cast; rw [map_mul]
    rw [hrough, harg, hchi]
    have hcast : ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * (m : ℝ)) / Real.log Y *
        Task308.roughIndicator m p : ℝ) : ℂ)
        = ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * (m : ℝ)) / Real.log Y : ℝ) : ℂ) *
          ((Task308.roughIndicator m p : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  rw [← Finset.mul_sum, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)) ?_
  rw [one_mul]
  by_cases hbA : max a ⌊thr⌋₊ / p ≤ b / p
  · -- the cofactor interval is not empty
    have hbX : ((b / p : ℕ) : ℝ) ≤ 2 * Y := by
      have h1 : ((b / p : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.div_le_self b p
      have h3 : (1 : ℕ) ≤ p1 * p2 := by
        have h4 : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
        have h5 : 1 ≤ p2 := le_trans (by norm_num) hp2.two_le
        calc 1 = 1 * 1 := by ring
          _ ≤ p1 * p2 := Nat.mul_le_mul h4 h5
      have h2 : ((p1 * p2 * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdbK
      have h4 : (b : ℝ) ≤ ((p1 * p2 * b : ℕ) : ℝ) := by
        have h5 : b ≤ p1 * p2 * b := by
          calc b = 1 * b := by ring
            _ ≤ p1 * p2 * b := Nat.mul_le_mul_right b h3
        exact_mod_cast h5
      push_cast at h2 h4
      linarith
    have hdb2 : ((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * ((b / p : ℕ) : ℝ) ≤ 2 * Y := by
      have h1 : (p : ℝ) * ((b / p : ℕ) : ℝ) ≤ (b : ℝ) := by
        have h2 : p * (b / p) ≤ b := Nat.mul_div_le b p
        exact_mod_cast h2
      have h3 : (p1 : ℝ) * (p2 : ℝ) * (p : ℝ) * ((b / p : ℕ) : ℝ)
          = (p1 : ℝ) * (p2 : ℝ) * ((p : ℝ) * ((b / p : ℕ) : ℝ)) := by ring
      rw [h3]
      have h4 : (p1 : ℝ) * (p2 : ℝ) * (b : ℝ) ≤ (K : ℝ) := by
        have h5 : ((p1 * p2 * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdbK
        push_cast at h5
        linarith
      have h5 : (p1 : ℝ) * (p2 : ℝ) * (b : ℝ) ≤ 2 * Y := le_trans h4 hKY
      have hp1R : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
      have hp2R : (0 : ℝ) ≤ (p2 : ℝ) := by positivity
      nlinarith [h1, h5, hp1R, hp2R]
    have hbpos : (0 : ℝ) < ((b / p : ℕ) : ℝ) := by
      have h1 : 1 ≤ b / p := le_trans hlow1 hbA
      exact_mod_cast (by omega : 0 < b / p)
    have hgb : Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * ((b / p : ℕ) : ℝ)) / Real.log Y ≤ 2 := by
      rw [div_le_iff₀ hlogY]
      have h2 : Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * ((b / p : ℕ) : ℝ)) ≤ Real.log (2 * Y) :=
        Real.log_le_log (by positivity) hdb2
      have h6 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
        rw [Real.log_mul (by norm_num) hY0.ne']
        have h7 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
        linarith
      linarith
    have hM0 : (0 : ℝ) ≤ C0 * ((b / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) :=
      mul_nonneg (mul_nonneg hC0 hbpos.le) (Real.rpow_nonneg hlogX.le _)
    refine le_trans (sum_mono_mul_le_of_prefix
      (f := fun m : ℕ => ((Task308.roughIndicator m p : ℝ) : ℂ) * χ (m : ZMod q))
      (g := fun m : ℕ => Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * (m : ℝ)) / Real.log Y)
      (A := max a ⌊thr⌋₊ / p) (B := b / p) hbA hM0 ?_ ?_ ?_ ?_) ?_
    · -- nonnegativity at the left end
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h1 : (1 : ℝ) ≤ ((max a ⌊thr⌋₊ / p + 1 : ℕ) : ℝ) := by
        have h2 : (1 : ℕ) ≤ max a ⌊thr⌋₊ / p + 1 := by omega
        exact_mod_cast h2
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) * (p2 : ℝ) * (p : ℝ) := by
        have h4 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp1.two_le)
        have h5 : (1 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp2.two_le)
        have h6 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        nlinarith
      nlinarith
    · -- nonnegativity at the right end
      refine div_nonneg (Real.log_nonneg ?_) hlogY.le
      have h3 : (1 : ℝ) ≤ (p1 : ℝ) * (p2 : ℝ) * (p : ℝ) := by
        have h4 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp1.two_le)
        have h5 : (1 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp2.two_le)
        have h6 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        nlinarith
      have h4 : (1 : ℝ) ≤ ((b / p : ℕ) : ℝ) := by
        have h5 : 1 ≤ b / p := le_trans hlow1 hbA
        exact_mod_cast h5
      nlinarith
    · -- monotonicity
      intro m hm
      refine div_le_div_of_nonneg_right ?_ hlogY.le
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp hm).1
        omega
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h3 : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) * (p : ℝ) := by
        have h4 : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
        have h5 : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
        have h6 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
        positivity
      refine Real.log_le_log (by nlinarith) ?_
      push_cast
      nlinarith
    · -- the prefix bound
      intro k hk1 hk2
      have hkX : (k : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hk2) hbX
      have hlev : (2 * Y) ^ (upperC1 ε / 2) ≤ (p : ℝ) := le_trans hzX (by exact_mod_cast hpz)
      have hb := hpre p (max a ⌊thr⌋₊ / p) k hlev hlow1 hkX
      refine le_trans hb ?_
      have hL : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
      have hk : (k : ℝ) ≤ ((b / p : ℕ) : ℝ) := by exact_mod_cast hk2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC0) hL
    · -- the arithmetic
      have h3 : (0 : ℝ) ≤ ((b / p : ℕ) : ℝ) := hbpos.le
      have h4 : (2 : ℝ) * (Real.log (((p1 : ℝ) * (p2 : ℝ) * (p : ℝ)) * ((b / p : ℕ) : ℝ)) /
          Real.log Y) * (C0 * ((b / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)))
          ≤ 4 * (C0 * ((b / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
        nlinarith [hgb, hM0, h3]
      linarith
  · -- the cofactor interval is empty
    rw [Finset.Ioc_eq_empty_of_le (by omega : b / p ≤ max a ⌊thr⌋₊ / p)]
    simp only [Finset.sum_empty, norm_zero]
    have h1 : (0 : ℝ) ≤ C0 * ((b / p : ℕ) : ℝ) :=
      mul_nonneg hC0 (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
    linarith [mul_nonneg h1 h2]

/-- The two prime windows of the `j` term read as an interval in the cofactor `k` of the pair
`p1 p2`: the three tests `((p1 p2) k)^c1 ≤ p1`, `p1 < ((p1 p2) k)^c4` and `((p1 p2) k)^c1 ≤ p2` are the
two ends of one integer interval, and the middle test against `p1` plus the upper test against `p2`
give the upper end, because `p2 < p1` makes `((p1 p2) k)^c1 ≤ p2` imply `((p1 p2) k)^c1 ≤ p1`. -/
private lemma filter_window_pair_eq_Ioc {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) {p1 p2 a b : ℕ}
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hlt : p2 ≤ p1) :
    (Finset.Ioc a b).filter
        (fun k : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
          (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) =
      Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
        (min b ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊) := by
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (by omega : 0 < p1)
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (by omega : 0 < p2)
  have hdR : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := by positivity
  have hd : 1 ≤ p1 * p2 := by
    calc 1 = 1 * 1 := by ring
      _ ≤ p1 * p2 := Nat.mul_le_mul hp1 hp2
  have hpred : ∀ k : ℕ,
      ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
          (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) ↔
        (k ≤ ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ∧
          ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ < k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have hdcast : (((p1 * p2 : ℕ)) : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by push_cast; ring
      have hz : (((p1 : ℝ) * (p2 : ℝ)) * ((0 : ℕ) : ℝ)) ^ upperC4 ε = 0 := by
        rw [Nat.cast_zero, mul_zero, Real.zero_rpow hc4.ne']
      have hz1 : (((p1 : ℝ) * (p2 : ℝ)) * ((0 : ℕ) : ℝ)) ^ upperC1 ε = 0 := by
        rw [Nat.cast_zero, mul_zero, Real.zero_rpow hc1.ne']
      rw [hz, hz1]
      have hq0 : (0 : ℝ) ≤ (p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      have hp0 : (0 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      constructor
      · rintro ⟨-, h2, -⟩
        have h3 : (0 : ℝ) ≤ (p1 : ℝ) := hp1R.le
        linarith
      · rintro ⟨-, h2⟩
        exact absurd h2 (by omega)
    · have hiff4 := peel_level_iff (c := upperC4 ε) hc4 (d := p1 * p2) (p := p1) (n := k) hd hpos
      have hiff1 := peel_level_iff (c := upperC1 ε) hc1 (d := p1 * p2) (p := p2) (n := k) hd hpos
      have hcast : (((p1 * p2 : ℕ)) : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by push_cast; ring
      rw [hcast] at hiff4 hiff1
      have hA : (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ↔
          k ≤ (p1 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
        have h1 := rpow_self_le_iff (cc := upperC1 ε) hc1
          (x := ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) (p := (p1 : ℝ)) (by positivity) (by positivity)
        rw [h1, le_div_iff₀ hdR]
        constructor <;> intro h <;> nlinarith
      have hC : (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ↔
          k ≤ (p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
        have h1 := rpow_self_le_iff (cc := upperC1 ε) hc1
          (x := ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) (p := (p2 : ℝ)) (by positivity) (by positivity)
        rw [h1, le_div_iff₀ hdR]
        constructor <;> intro h <;> nlinarith
      have hq0 : (0 : ℝ) ≤ (p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      have hp0 : (0 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
      constructor
      · rintro ⟨hA', hB', hC'⟩
        exact ⟨(Nat.le_floor_iff hq0).mpr (hC.mp hC'), (Nat.floor_lt hp0).mpr (hiff4.mp hB')⟩
      · rintro ⟨hq, hp⟩
        refine ⟨hA.mpr ?_, hiff4.mpr ((Nat.floor_lt hp0).mp hp), hC.mpr ((Nat.le_floor_iff hq0).mp hq)⟩
        -- `k ≤ p2^{1/c1}/d ≤ p1^{1/c1}/d`
        have h1 : (p2 : ℝ) ^ (1 / upperC1 ε) ≤ (p1 : ℝ) ^ (1 / upperC1 ε) :=
          Real.rpow_le_rpow hp2R.le (by exact_mod_cast hlt) (le_of_lt (by positivity))
        have h2 : (p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) ≤
            (p1 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
          exact div_le_div_of_nonneg_right h1 hdR.le
        have h3 : (k : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ)) :=
          le_trans ((Nat.le_floor_iff hq0).mp hq) h2
        exact h3
  calc (Finset.Ioc a b).filter
        (fun k : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
          (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
      = (Finset.Ioc a b).filter
          (fun k : ℕ => k ≤ ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ∧
            ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ < k) := by
        refine Finset.filter_congr fun k _ => ?_
        exact hpred k
    _ = Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
          (min b ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊) := filter_window_Ioc

/-! ### The `j` term: one fibre per pair of primes -/

/-- One term of the `j` fibre, with the prime pair collected into a single natural number. -/
private lemma j_cast_term {ε : ℝ} (p1 p2 k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {Y : ℝ} :
    ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
        upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
        χ (k : ZMod q)
      = ((Real.log (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) / Real.log Y *
        upperRough k ((((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
        χ (k : ZMod q) := by
  have h : (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) = ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ) := by
    push_cast
    ring
  rw [h]

/-- The same collapse of the prime pair for a term carrying the page 53 indicator at `p`. -/
private lemma j_cast_term_indicator {ε : ℝ} (p1 p2 p k : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} :
    ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
        Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q)
      = ((Real.log (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) / Real.log Y *
        Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) := by
  have h : (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) = ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ) := by
    push_cast
    ring
  rw [h]

/-- The lower floor of the pair window is at least one, so the cofactor interval of a `j` fibre
starts above zero. -/
private lemma pair_floor_ge_one {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p2 < p1) :
    1 ≤ ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ := by
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hc4hi : upperC4 ε ≤ 133 / 500 := upperC4_le_133_500 hε hε8
  have hexp : (2 : ℝ) ≤ 1 / upperC4 ε := by
    rw [le_div_iff₀ hc4]
    nlinarith
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := by
    exact_mod_cast (le_trans (by norm_num) hp1.two_le)
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by linarith
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by
    exact_mod_cast hp2.pos
  have hp2lt : (p2 : ℝ) ≤ (p1 : ℝ) := by
    exact_mod_cast le_of_lt hlt
  have hsq : (p1 : ℝ) ^ (2 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1R hexp
  have h2 : ((p1 : ℝ) ^ (2 : ℝ)) = (p1 : ℝ) * (p1 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hdR : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := by positivity
  have hge : (p1 : ℝ) * (p2 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) := by
    rw [h2] at hsq
    calc (p1 : ℝ) * (p2 : ℝ) ≤ (p1 : ℝ) * (p1 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hp2lt hp1pos.le
      _ ≤ (p1 : ℝ) ^ (1 / upperC4 ε) := hsq
  have hx : (1 : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
    rw [le_div_iff₀ hdR, one_mul]
    exact hge
  have hx' : ((1 : ℕ) : ℝ) ≤ (p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ)) := by
    push_cast
    exact hx
  exact (Nat.le_floor_iff (by positivity)).mpr hx'

/-- The `j` fibre over one pair of primes: after the ladder decomposition of the cofactor's rough
indicator, the Abel bound applies to the fixed level part and to each prime fibre at the fixed level
of its own prime. -/
private lemma j_pair_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {K p1 p2 a b z Pmax : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hlt : p2 < p1)
    (hab : a ≤ b) (hdbK : p1 * p2 * b ≤ K)
    (hwlo : ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ≤ a)
    (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y) (hz1 : 1 ≤ z)
    (hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ))
    (hS2 : ∀ n ∈ Finset.Ioc a b, 2 ≤ n)
    (hzS : ∀ n ∈ Finset.Ioc a b, z ≤ ⌈((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊)
    (hPS : ∀ n ∈ Finset.Ioc a b, ⌈((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ ≤ Pmax)
    (hC0 : 0 ≤ C0)
    (hpre : ∀ (ζ a' b' : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a' → (b' : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a' b', ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b' : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ k ∈ Finset.Ioc a b,
        ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
          upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (k : ZMod q)‖ ≤
      4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) +
        ∑ p ∈ Finset.Ico z Pmax,
          4 * (C0 * ((b / p : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have ha1 : 1 ≤ a := le_trans (pair_floor_ge_one hε hε8 hp1 hp2 hlt) hwlo
  have hd : 1 ≤ p1 * p2 := by
    have h : 2 * 2 ≤ p1 * p2 := Nat.mul_le_mul hp1.two_le hp2.two_le
    omega
  have hcast : ∀ n : ℕ,
      (((p1 * p2 : ℕ) : ℝ) * (n : ℝ)) = ((p1 : ℝ) * (p2 : ℝ)) * (n : ℝ) := by
    intro n
    push_cast
    ring
  -- collect the prime pair into a single multiplier
  have hnorm : ‖∑ k ∈ Finset.Ioc a b,
        ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
          upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (k : ZMod q)‖
      = ‖∑ k ∈ Finset.Ioc a b,
        ((Real.log (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) / Real.log Y *
          upperRough k ((((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
          χ (k : ZMod q)‖ := by
    rw [Finset.sum_congr rfl fun k _ => j_cast_term p1 p2 k χ (Y := Y)]
  rw [hnorm]
  have hAB := ladder_identity_general (ε := ε) (Y := Y) (d := p1 * p2) (Pmax := Pmax)
    (z := z) (S := Finset.Ioc a b) χ (fun n hn => hS2 n hn)
    (fun n hn => by rw [hcast n]; exact hzS n hn)
    (fun n hn => by rw [hcast n]; exact hPS n hn)
  rw [hAB]
  refine le_trans (norm_sub_le _ _) ?_
  refine add_le_add ?_ ?_
  · exact interval_A_le (d := p1 * p2) hε hε8 χ hd hY2 hKY hz1 hab ha1 hdbK hC0
      (fun a' b' ha' hb' => hpre z a' b' hzX ha' hb')
  · refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun p hpI => ?_
    have hzp : z ≤ p := (Finset.mem_Ico.mp hpI).1
    have hconv : (∑ k ∈ Finset.Ioc a b,
          (if p.Prime ∧ (p : ℝ) < (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k then
            ((Real.log (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) / Real.log Y *
              Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) else 0))
        = (∑ k ∈ Finset.Ioc a b,
          (if p.Prime ∧ (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k then
            ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
              Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (p.Prime ∧ (p : ℝ) < (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k) ↔
          (p.Prime ∧ (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k) := by
        rw [hcast k]
      have hterm : ((Real.log (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) / Real.log Y *
            Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q)
          = ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
            Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) := by
        rw [hcast k]
      by_cases hc : (p.Prime ∧ (p : ℝ) < (((p1 * p2 : ℕ) : ℝ) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k)
      · rw [if_pos hc, if_pos (hiff.mp hc), hterm]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
    rw [hconv]
    by_cases hpp : p.Prime
    · exact interval_B_le (p := p) (z := z) hε hε8 χ hp1 hp2 hlt hpp hzp hY2 hKY hzX hdbK hab
        hwlo hC0 hpre
    · have hzero : (∑ k ∈ Finset.Ioc a b,
          (if p.Prime ∧ (p : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ∧ p ∣ k then
            ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
              Task308.roughIndicator k p : ℝ) : ℂ) * χ (k : ZMod q) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (fun h => hpp h.1)
      rw [hzero, norm_zero]
      exact mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hC0 (by positivity)) (Real.rpow_nonneg hlogX.le _))

/-- The double reciprocal sum over a decreasing pair of primes costs two logarithms. -/
private lemma pair_inv_sum_le (K : ℕ) :
    ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := by
  have hlogK : (0 : ℝ) ≤ Real.log (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  -- the inner sum over the second prime
  have hinner : ∀ p1 : ℕ,
      (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
      ≤ ((K : ℝ) / (p1 : ℝ)) * (1 + Real.log (K : ℝ)) := by
    intro p1
    have h1 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
        ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, ((K / p1 / p2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p2 _ => ?_
      by_cases hc : (p2 : ℝ) < (p1 : ℝ)
      · rw [if_pos hc]
      · rw [if_neg hc]
        exact Nat.cast_nonneg _
    have h2 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, ((K / p1 / p2 : ℕ) : ℝ))
        ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            ((K : ℝ) / (p1 : ℝ)) / (p2 : ℝ) := by
      refine Finset.sum_le_sum fun p2 _ => ?_
      exact le_trans (Nat.cast_div_le (α := ℝ) (m := K / p1) (n := p2))
        (div_le_div_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := K) (n := p1)) (by positivity))
    have h3 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        ((K : ℝ) / (p1 : ℝ)) / (p2 : ℝ))
        = ((K : ℝ) / (p1 : ℝ)) *
            ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ) := by
      rw [Finset.mul_sum]
      try refine Finset.sum_congr rfl fun p2 _ => by ring
    have h4 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ))
        ≤ 1 + Real.log (K : ℝ) := by
      have hsub : (Finset.Icc 2 (K / p1)).filter Nat.Prime ⊆ (Finset.Icc 2 K).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp hpI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hp2, le_trans hpk (Nat.div_le_self K p1)⟩, hpP⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
      exact prime_inv_sum_le K
    calc (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
        ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, ((K / p1 / p2 : ℕ) : ℝ) := h1
      _ ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            ((K : ℝ) / (p1 : ℝ)) / (p2 : ℝ) := h2
      _ = ((K : ℝ) / (p1 : ℝ)) *
            ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ) := h3
      _ ≤ ((K : ℝ) / (p1 : ℝ)) * (1 + Real.log (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_left h4 ?_
          positivity
  -- the outer sum
  refine le_trans (Finset.sum_le_sum fun p1 _ => hinner p1) ?_
  have h5 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ((K : ℝ) / (p1 : ℝ)) * (1 + Real.log (K : ℝ)))
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := by
    have h6 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K : ℝ) / (p1 : ℝ)))
        = (K : ℝ) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ) := by
      rw [Finset.mul_sum]
      try refine Finset.sum_congr rfl fun p1 _ => by ring
    have h7 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ))
        ≤ 1 + Real.log (K : ℝ) := prime_inv_sum_le K
    calc (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
        ((K : ℝ) / (p1 : ℝ)) * (1 + Real.log (K : ℝ)))
        = (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, ((K : ℝ) / (p1 : ℝ))) *
            (1 + Real.log (K : ℝ)) := by
          rw [Finset.sum_mul]
      _ = (K : ℝ) * (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ)) *
            (1 + Real.log (K : ℝ)) := by rw [h6]
      _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := by
          have h8 : (0 : ℝ) ≤ (K : ℝ) := hK0
          have h9 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 h8) h9
  calc (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
        ((K : ℝ) / (p1 : ℝ)) * (1 + Real.log (K : ℝ)))
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := h5
    _ = (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := by ring


set_option maxHeartbeats 20000000 in
/-- The `j` term of the self scaled upper coefficient at a fixed scale: after the two prime peels the
index runs over the cofactor with two fixed prime multipliers, the ladder decomposition at the
product level splits each fibre, and the two reciprocal sums over the pair of primes cost two
logarithms. -/
private lemma upperJ_self_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log Y ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ L K : ℕ, 1 ≤ L → (L : ℝ) ≤ Y → ⌊Y⌋₊ ≤ L → (K : ℝ) ≤ 2 * Y →
        ‖∑ m ∈ Finset.Ioc L K,
          ((Real.log (m : ℝ) / Real.log Y * upperJ ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
          C * Y * Real.log Y ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0pos, hC0⟩ :=
    Rough514.rough_character_interval (c := upperC1 ε / 2) (A := A + 6)
      (by linarith [upperC1_pos hε8]) (by linarith)
  refine ⟨max (288 * C0) 4, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  intro Y hY q hq hqA χ hχ L K hL hLY hLf hKY
  have hCl : (max (288 * C0) 4 : ℝ) ≤ Y := hY
  have hC4 : (4 : ℝ) ≤ Y := le_trans (le_max_right _ _) hCl
  have hY2 : 2 ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hC0Y : C0 ≤ 2 * Y := by
    have h1 : (0 : ℝ) ≤ C0 := hC0pos.le
    have h2 : C0 ≤ 288 * C0 := by nlinarith
    have h3 : 288 * C0 ≤ max (288 * C0) 4 := le_max_left _ _
    linarith
  have hlogY1 : (1 : ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc1le : upperC1 ε ≤ 1 := upperC1_le_one hε
  have hX : (2 * Y) ^ (upperC1 ε / 2) ≤ Y ^ upperC1 ε := level_ge hc1 hY2
  set z : ℕ := ⌈(2 * Y) ^ (upperC1 ε / 2)⌉₊ with hzdef
  set Pmax : ℕ := ⌈(K : ℝ) ^ upperC1 ε⌉₊ with hPdef
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ) := Nat.le_ceil _
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (2 * Y) ^ (upperC1 ε / 2) := by
      have h2 : (1 : ℝ) ≤ 2 * Y := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (upperC1 ε / 2) := (Real.one_rpow _).symm
        _ ≤ (2 * Y) ^ (upperC1 ε / 2) := Real.rpow_le_rpow (by norm_num) h2 (by positivity)
    have h2 : (1 : ℝ) ≤ (z : ℝ) := by
      rw [hzdef]
      exact le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hqA' : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 6) := by
    have h1 : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
    have h3 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ (A + 6) := by
      have h4 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ A :=
        Real.rpow_le_rpow hlogY.le h1 hA.le
      have h5 : Real.log (2 * Y) ^ A ≤ Real.log (2 * Y) ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    linarith
  have hpre : ∀ (ζ a b : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) := by
    intro ζ a b hζ ha hb
    exact hC0 (2 * Y) hC0Y q hq hqA' χ hχ ζ hζ a b ha hb
  -- the three logarithms that the two reciprocal sums cost
  have hlogK0 : (0 : ℝ) ≤ Real.log (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log Y := by
    have h1 : Real.log (K : ℝ) ≤ Real.log (2 * Y) := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hpos) hKY
    have h2 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h3 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      linarith
    linarith
  have hlogP0 : (0 : ℝ) ≤ Real.log (Pmax : ℝ) := by
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogP : Real.log (Pmax : ℝ) ≤ 2 * Real.log Y := by
    have hKc1 : (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) := by
      rcases Nat.lt_or_ge K 2 with h | h
      · interval_cases K
        · rw [Nat.cast_zero, Real.zero_rpow hc1.ne']
        · rw [Nat.cast_one, Real.one_rpow]
      · have h2 : (1 : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) h)
        calc (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2 hc1le
          _ = (K : ℝ) := Real.rpow_one _
    have h1 : (Pmax : ℝ) ≤ (K : ℝ) := by
      rw [hPdef]
      have h2 : ⌈(K : ℝ) ^ upperC1 ε⌉₊ ≤ K := Nat.ceil_le.mpr hKc1
      exact_mod_cast h2
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · exact le_trans (Real.log_le_log (by exact_mod_cast hpos) h1) hlogK
  rw [upperJ_weighted_reindex (Y := Y) χ]
  refine le_trans (norm_sum_le _ _) ?_
  have hinner : ∀ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ‖χ (p1 : ZMod q) *
        ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
          (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
            ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
              (∑ p2 ∈ n.primeFactors.filter
                (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ)),
                upperRough (n / p2) (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε)) : ℝ) : ℂ) *
              χ (n : ZMod q)
          else 0)‖ ≤
      4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
        ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0) := by
    intro p1 hp1mem
    obtain ⟨hp1K, hp1P⟩ := Finset.mem_filter.mp hp1mem
    have hp1 : p1.Prime := hp1P
    have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
    refine le_trans (norm_mul_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (p1 : ZMod q))
      (norm_nonneg _)) ?_
    rw [one_mul]
    rw [upperJ_inner_peel (Y := Y) (L' := L / p1) (K' := K / p1) χ hp1one]
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
          (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
        = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
          ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]

    have hper : ∀ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        ‖if (p2 : ℝ) < (p1 : ℝ) then
            χ (p2 : ZMod q) *
              ∑ k ∈ Finset.Ioc ((L / p1) / p2) ((K / p1) / p2),
                (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                    (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
                  then ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                    upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                    χ (k : ZMod q)
                  else 0)
            else 0‖ ≤
          4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
            (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0) := by
      intro p2 hp2
      by_cases hlt : (p2 : ℝ) < (p1 : ℝ)
      · have hp2P : p2.Prime := (Finset.mem_filter.mp hp2).2
        have hltn : p2 < p1 := by exact_mod_cast hlt
        have hp2one : 1 ≤ p2 := le_trans (by norm_num) hp2P.two_le
        rw [if_pos hlt, if_pos hlt]
        refine le_trans (norm_mul_le _ _) ?_
        refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (p2 : ZMod q))
          (norm_nonneg _)) ?_
        rw [one_mul]
        -- the cofactor interval of the pair window
        have hS : (∑ k ∈ Finset.Ioc ((L / p1) / p2) ((K / p1) / p2),
              (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                  (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                  (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) then
                ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                  upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                  χ (k : ZMod q)
                else 0))
            = ∑ k ∈ Finset.Ioc
                (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
                (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊),
                ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                  upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                  χ (k : ZMod q) := by
          rw [← Finset.sum_filter]
          rw [filter_window_pair_eq_Ioc hε8 hp1one hp2one (le_of_lt hltn)]
        rw [hS]
        by_cases hab : max ((L / p1) / p2)
            ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ≤
          min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊
        · -- the pair fibre
          have hbK : p1 * p2 *
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊) ≤ K := by
            have h1 : min ((K / p1) / p2)
                ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ ≤ (K / p1) / p2 :=
              min_le_left _ _
            have h2 : p2 * ((K / p1) / p2) ≤ K / p1 := Nat.mul_div_le _ _
            have h3 : p1 * (p2 * ((K / p1) / p2)) ≤ p1 * (K / p1) := Nat.mul_le_mul_left _ h2
            have h4 : p1 * (K / p1) ≤ K := Nat.mul_div_le _ _
            calc p1 * p2 * (min ((K / p1) / p2)
                  ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
                ≤ p1 * p2 * ((K / p1) / p2) := Nat.mul_le_mul_left _ h1
              _ = p1 * (p2 * ((K / p1) / p2)) := by ring
              _ ≤ K := le_trans h3 h4
          have hS2 : ∀ n ∈ Finset.Ioc
              (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊), 2 ≤ n := by
            intro n hn
            have h1 : max ((L / p1) / p2)
                ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ < n :=
              (Finset.mem_Ioc.mp hn).1
            have h2 : 1 ≤ ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ :=
              pair_floor_ge_one hε hε8 hp1 hp2P hltn
            have h3 : 1 ≤ max ((L / p1) / p2)
                ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ := le_trans h2 (le_max_right _ _)
            omega
          have hmY : ∀ n ∈ Finset.Ioc
              (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊),
              (Y : ℝ) ≤ ((p1 : ℝ) * (p2 : ℝ)) * (n : ℝ) := by
            intro n hn
            have h1 : (L / p1) / p2 < n := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hn).1
            have h2 : L / p1 < p2 * n := by
              have h3 : (L / p1) / p2 + 1 ≤ n := by omega
              have h4 : p2 * ((L / p1) / p2 + 1) ≤ p2 * n := Nat.mul_le_mul_left _ h3
              have h5 : L / p1 < p2 * ((L / p1) / p2 + 1) := by
                have h6 : p2 * ((L / p1) / p2) + (L / p1) % p2 = L / p1 :=
                  Nat.div_add_mod _ _
                have h7 : (L / p1) % p2 < p2 := Nat.mod_lt _ hp2P.pos
                have h8 : p2 * ((L / p1) / p2 + 1) = p2 * ((L / p1) / p2) + p2 := by ring
                omega
              omega
            have h6 : L < p1 * (p2 * n) := by
              have h7 : L / p1 + 1 ≤ p2 * n := by omega
              have h8 : p1 * (L / p1 + 1) ≤ p1 * (p2 * n) := Nat.mul_le_mul_left _ h7
              have h9 : p1 * (L / p1) + L % p1 = L := Nat.div_add_mod _ _
              have h10 : L % p1 < p1 := Nat.mod_lt _ hp1.pos
              have h9' : p1 * (L / p1 + 1) = p1 * (L / p1) + p1 := by ring
              omega
            have h11 : (L : ℝ) + 1 ≤ ((p1 * (p2 * n) : ℕ) : ℝ) := by
              have h12 : L + 1 ≤ p1 * (p2 * n) := by omega
              exact_mod_cast h12
            push_cast at h11
            have h13 : (Y : ℝ) < (L : ℝ) + 1 := by
              have h14 : (⌊Y⌋₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLf
              have h15 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
              linarith
            linarith
          have hzSn : ∀ n ∈ Finset.Ioc
              (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊),
              z ≤ ⌈((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ := by
            intro n hn
            rw [hzdef]
            have h1 : (Y : ℝ) ^ upperC1 ε ≤ ((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε :=
              Real.rpow_le_rpow hY0.le (hmY n hn) hc1.le
            exact Nat.ceil_le.mpr (le_trans (le_trans hX h1) (Nat.le_ceil _))
          have hPSn : ∀ n ∈ Finset.Ioc
              (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊),
              ⌈((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε⌉₊ ≤ Pmax := by
            intro n hn
            rw [hPdef]
            have h1 : ((p1 : ℝ) * (p2 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (K : ℝ) ^ upperC1 ε := by
              refine Real.rpow_le_rpow (by positivity) ?_ hc1.le
              have h2 : p1 * (p2 * n) ≤ K := by
                have h3 : n ≤ min ((K / p1) / p2)
                    ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ :=
                  (Finset.mem_Ioc.mp hn).2
                have h4 : n ≤ (K / p1) / p2 := le_trans h3 (min_le_left _ _)
                have h5 : p2 * n ≤ K / p1 := by
                  have h6 : p2 * n ≤ p2 * ((K / p1) / p2) := Nat.mul_le_mul_left _ h4
                  exact le_trans h6 (Nat.mul_div_le _ _)
                exact le_trans (Nat.mul_le_mul_left _ h5) (Nat.mul_div_le _ _)
              have h7 : ((p1 * (p2 * n) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2
              have h7' : (p1 : ℝ) * (p2 : ℝ) * (n : ℝ) ≤ (K : ℝ) := by
                have h8 : ((p1 * (p2 * n) : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (n : ℝ) := by
                  push_cast
                  ring
                rw [h8] at h7
                exact h7
              exact h7'
            exact Nat.ceil_le.mpr (le_trans h1 (Nat.le_ceil _))
          have hbnd := j_pair_le (p1 := p1) (p2 := p2) (K := K) (a := max ((L / p1) / p2)
              ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
            (b := min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
            (z := z) (Pmax := Pmax) (C0 := C0) (A := A) hε hε8 χ hp1 hp2P hltn hab hbK
            (le_max_right _ _) hY2 hKY hz1 hzX hS2 hzSn hPSn hC0pos.le hpre
          -- the constant bookkeeping of the pair
          have hb1 : ((min ((K / p1) / p2)
              ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ) : ℝ) ≤
              ((K / p1 / p2 : ℕ) : ℝ) := by
            exact_mod_cast min_le_left _ _
          have hfib : (∑ p ∈ Finset.Ico z Pmax,
              ((min ((K / p1) / p2)
                ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ))
              ≤ ((K / p1 / p2 : ℕ) : ℝ) * (1 + Real.log (Pmax : ℝ)) := by
            have h2 : ∑ p ∈ Finset.Ico z Pmax,
                ((min ((K / p1) / p2)
                  ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ) ≤
                ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p2 : ℕ) : ℝ) / (p : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              refine le_trans (Nat.cast_div_le (α := ℝ)
                (m := min ((K / p1) / p2)
                  ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊) (n := p)) ?_
              exact div_le_div_of_nonneg_right hb1 (by positivity)
            have h3 : ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p2 : ℕ) : ℝ) / (p : ℝ) =
                ((K / p1 / p2 : ℕ) : ℝ) * ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
            have h4 : ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (Pmax : ℝ) := by
              have hsub : Finset.Ico z Pmax ⊆ Finset.Icc 1 Pmax := by
                intro p hp
                obtain ⟨hzp, hpP⟩ := Finset.mem_Ico.mp hp
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => by positivity)) ?_
              have hh := harmonic_le_one_add_log Pmax
              rw [harmonic_eq_sum_Icc] at hh
              push_cast at hh
              simpa [one_div] using hh
            calc ∑ p ∈ Finset.Ico z Pmax,
                ((min ((K / p1) / p2)
                  ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ)
                ≤ ∑ p ∈ Finset.Ico z Pmax, ((K / p1 / p2 : ℕ) : ℝ) / (p : ℝ) := h2
              _ = ((K / p1 / p2 : ℕ) : ℝ) * ∑ p ∈ Finset.Ico z Pmax, (1 : ℝ) / (p : ℝ) := h3
              _ ≤ ((K / p1 / p2 : ℕ) : ℝ) * (1 + Real.log (Pmax : ℝ)) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
          have hL6 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
          have hk0 : (0 : ℝ) ≤ ((K / p1 / p2 : ℕ) : ℝ) := by positivity
          have hlogP0 : (0 : ℝ) ≤ Real.log (Pmax : ℝ) := by
            rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
            · rw [h0]; simp
            · exact Real.log_nonneg (by exact_mod_cast hpos)
          calc ‖∑ k ∈ Finset.Ioc
                (max ((L / p1) / p2) ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
                (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊),
                ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                  upperRough k ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε) : ℝ) : ℂ) *
                  χ (k : ZMod q)‖
              ≤ 4 * (C0 * ((min ((K / p1) / p2)
                    ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ) : ℝ) *
                    Real.log (2 * Y) ^ (-(A + 6))) +
                  ∑ p ∈ Finset.Ico z Pmax,
                    4 * (C0 * ((min ((K / p1) / p2)
                      ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ) *
                      Real.log (2 * Y) ^ (-(A + 6))) := hbnd
            _ ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
                  ((K / p1 / p2 : ℕ) : ℝ) := by
                have h1 : 4 * (C0 * ((min ((K / p1) / p2)
                      ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ) : ℝ) *
                      Real.log (2 * Y) ^ (-(A + 6))) ≤
                    4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((K / p1 / p2 : ℕ) : ℝ) := by
                  have h2 : C0 * ((min ((K / p1) / p2)
                        ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ) : ℝ) ≤
                      C0 * ((K / p1 / p2 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hb1 hC0pos.le
                  have h3 : C0 * ((min ((K / p1) / p2)
                        ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ : ℕ) : ℝ) *
                        Real.log (2 * Y) ^ (-(A + 6)) ≤
                      C0 * ((K / p1 / p2 : ℕ) : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) :=
                    mul_le_mul_of_nonneg_right h2 hL6
                  linarith [h3]
                have h2 : (∑ p ∈ Finset.Ico z Pmax,
                    4 * (C0 * ((min ((K / p1) / p2)
                      ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ) *
                      Real.log (2 * Y) ^ (-(A + 6)))) =
                    4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                      ∑ p ∈ Finset.Ico z Pmax,
                        ((min ((K / p1) / p2)
                          ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => by ring
                have h3 : 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                      ∑ p ∈ Finset.Ico z Pmax,
                        ((min ((K / p1) / p2)
                          ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ)
                    ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((K / p1 / p2 : ℕ) : ℝ) *
                      (1 + Real.log (Pmax : ℝ)) := by
                  have h4 : (0 : ℝ) ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) := by positivity
                  calc 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                        ∑ p ∈ Finset.Ico z Pmax,
                          ((min ((K / p1) / p2)
                            ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊ / p : ℕ) : ℝ)
                      ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
                          (((K / p1 / p2 : ℕ) : ℝ) * (1 + Real.log (Pmax : ℝ))) :=
                        mul_le_mul_of_nonneg_left hfib h4
                    _ = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((K / p1 / p2 : ℕ) : ℝ) *
                          (1 + Real.log (Pmax : ℝ)) := by ring
                linarith [h1, h2, h3]
        · -- the pair window is empty
          have hemp : Finset.Ioc (max ((L / p1) / p2)
              ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊)
              (min ((K / p1) / p2) ⌊(p2 : ℝ) ^ (1 / upperC1 ε) / ((p1 : ℝ) * (p2 : ℝ))⌋₊) = ∅ :=
            Finset.Ioc_eq_empty_of_le (le_of_lt (not_le.mp hab))
          rw [hemp]
          simp only [Finset.sum_empty, norm_zero]
          have h1 : (0 : ℝ) ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) := by positivity
          have h2 : (0 : ℝ) ≤ 2 + Real.log (Pmax : ℝ) := by linarith
          exact mul_nonneg (mul_nonneg h1 h2) (by positivity)
      · rw [if_neg hlt, if_neg hlt, norm_zero]
        simp

    exact le_trans (Finset.sum_le_sum hper) (le_of_eq hstep)
  refine le_trans (Finset.sum_le_sum fun p1 hp1 => hinner p1 hp1) ?_
  have hpair := pair_inv_sum_le K
  have hstep2 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
        ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
      = 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0) := by
    rw [← Finset.mul_sum]
  rw [hstep2]
  -- the logarithm arithmetic
  have h1 : (2 + Real.log (Pmax : ℝ)) ≤ 4 * Real.log Y := by linarith
  have h2 : (1 + Real.log (K : ℝ)) ≤ 3 * Real.log Y := by linarith
  have hp2 : (0 : ℝ) ≤ 2 + Real.log (Pmax : ℝ) := by linarith
  have hp3 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
  have hsq : (1 + Real.log (K : ℝ)) ^ 2 ≤ (3 * Real.log Y) ^ 2 := by
    nlinarith [hp3, h2]
  have hprod : (2 + Real.log (Pmax : ℝ)) * ((K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2) ≤
      (4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y) ^ 2) := by
    refine mul_le_mul h1 (mul_le_mul hKY hsq (by positivity) (by linarith)) ?_ (by linarith)
    nlinarith [hp2, hp3]
  have hlogXge : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
  have hLXle : Real.log (2 * Y) ^ (-(A + 6)) ≤ Real.log Y ^ (-(A + 6)) :=
    Real.rpow_le_rpow_of_nonpos hlogY hlogXge (by linarith)
  have hcube : Real.log Y * Real.log Y * Real.log Y = Real.log Y ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hcomb : Real.log Y ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ) = Real.log Y ^ (-(A + 3)) := by
    rw [← Real.rpow_add hlogY]
    congr 1
    ring
  have hlA3 : Real.log Y ^ (-(A + 3)) ≤ Real.log Y ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlogY1 (by linarith)
  have hL6 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := Real.rpow_nonneg hlogX.le _
  have hcube0 : (0 : ℝ) ≤ Real.log Y * Real.log Y * Real.log Y := by positivity
  have hpw : Real.log (2 * Y) ^ (-(A + 6)) * (Real.log Y * Real.log Y * Real.log Y) ≤
      Real.log Y ^ (-A) := by
    rw [hcube]
    calc Real.log (2 * Y) ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ)
        ≤ Real.log Y ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_right hLXle (by positivity)
      _ = Real.log Y ^ (-(A + 3)) := hcomb
      _ ≤ Real.log Y ^ (-A) := hlA3
  have hYnn : (0 : ℝ) ≤ Y := hY0.le
  have hlY : (0 : ℝ) ≤ Real.log Y ^ (-A) := Real.rpow_nonneg hlogY.le _
  have hl6nonneg : (0 : ℝ) ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) *
      (2 + Real.log (Pmax : ℝ)) := by
    have h3 : (0 : ℝ) ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) := by positivity
    exact mul_nonneg h3 hp2
  calc 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
        (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then ((K / p1 / p2 : ℕ) : ℝ) else 0))
      ≤ 4 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (2 + Real.log (Pmax : ℝ)) *
          ((K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hpair hl6nonneg
    _ = 4 * C0 * (Real.log (2 * Y) ^ (-(A + 6)) *
          ((2 + Real.log (Pmax : ℝ)) * ((K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2))) := by ring
    _ ≤ 4 * C0 * (Real.log (2 * Y) ^ (-(A + 6)) *
          ((4 * Real.log Y) * ((2 * Y) * (3 * Real.log Y) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hprod hL6
    _ = 4 * C0 * (72 * Y * (Real.log (2 * Y) ^ (-(A + 6)) *
          (Real.log Y * Real.log Y * Real.log Y))) := by ring
    _ ≤ 4 * C0 * (72 * Y * Real.log Y ^ (-A)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hpw (by positivity)
    _ = 288 * C0 * Y * Real.log Y ^ (-A) := by ring
    _ ≤ max (288 * C0) 4 * Y * Real.log Y ^ (-A) := by
        have h4 : 288 * C0 ≤ max (288 * C0) 4 := le_max_left _ _
        have h6 : (0 : ℝ) ≤ Y * Real.log Y ^ (-A) := mul_nonneg hYnn hlY
        calc 288 * C0 * Y * Real.log Y ^ (-A) = (288 * C0) * (Y * Real.log Y ^ (-A)) := by ring
          _ ≤ max (288 * C0) 4 * (Y * Real.log Y ^ (-A)) := mul_le_mul_of_nonneg_right h4 h6
          _ = max (288 * C0) 4 * Y * Real.log Y ^ (-A) := by ring


/-! ### The `kept` term: one fibre per triple of primes -/

/-- A term of the `kept` fibre with the prime triple collected into a single natural number. -/
private lemma kept_cast_term {ε : ℝ} (p1 p2 p3 j : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y : ℝ} {c : Prop} [Decidable c] :
    (if c then ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
        upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q) else 0)
      = (if c then ((Real.log (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) / Real.log Y *
        upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q) else 0) := by
  have h : (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) =
      ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ) := by
    push_cast
    ring
  rw [h]

/-- The `kept` fibre over one triple of primes: the sifted level of the cofactor is the third prime
itself, so the Abel bound of the fixed level rough character sum applies directly, and the covering
indicator is bounded by one. -/
private lemma kept_triple_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {K p1 p2 p3 a b : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hlt : p3 < p2)
    (hab : a ≤ b) (ha1 : 1 ≤ a) (hdbK : p1 * p2 * p3 * b ≤ K)
    (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y)
    (hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (p3 : ℝ))
    (hC0 : 0 ≤ C0)
    (hpre : ∀ (ζ a' b' : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a' → (b' : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a' b', ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b' : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ j ∈ Finset.Ioc a b,
        (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log Y)
            (Real.log (p2 : ℝ) / Real.log Y) (Real.log (p3 : ℝ) / Real.log Y) then
          ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
            upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
          else 0)‖ ≤
      4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  have hp3pos : 1 ≤ p3 := le_trans (by norm_num) hp3.two_le
  have hd : 1 ≤ p1 * p2 * p3 := by
    have h : 2 * 2 * 2 ≤ p1 * p2 * p3 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
    omega
  -- the sifted indicator at the third prime is the lab's fixed level indicator
  have hR : ∀ j ∈ Finset.Ioc a b, upperRough j (p3 : ℝ) = Task308.roughIndicator j p3 := by
    intro j hj
    have hj2 : 2 ≤ j := by
      have h1 : a < j := (Finset.mem_Ioc.mp hj).1
      omega
    rw [upperRough_eq_roughIndicator_ceil hj2 (p3 : ℝ)]
    norm_num
  by_cases hc : upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log Y)
      (Real.log (p2 : ℝ) / Real.log Y) (Real.log (p3 : ℝ) / Real.log Y)
  · simp only [if_pos hc]
    have hstep : (∑ j ∈ Finset.Ioc a b,
        ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
          upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q))
        = (∑ j ∈ Finset.Ioc a b,
        ((Real.log (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) / Real.log Y *
          upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) =
          ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ) := by
        push_cast
        ring
      rw [h1]
    rw [hstep]
    have hstep2 : (∑ j ∈ Finset.Ioc a b,
        ((Real.log (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) / Real.log Y *
          upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q))
        = (∑ j ∈ Finset.Ioc a b,
        ((Real.log (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) / Real.log Y *
          Task308.roughIndicator j p3 : ℝ) : ℂ) * χ (j : ZMod q)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hR j hj]
    rw [hstep2]
    exact interval_A_le (d := p1 * p2 * p3) (z := p3) hε hε8 χ hd hY2 hKY hp3pos hab ha1
      hdbK hC0
      (fun a' b' ha' hb' => hpre p3 a' b' hzX ha' hb')
  · have hzero : (∑ j ∈ Finset.Ioc a b,
        (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log Y)
            (Real.log (p2 : ℝ) / Real.log Y) (Real.log (p3 : ℝ) / Real.log Y) then
          ((Real.log (((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
            upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
          else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg hc
    rw [hzero, norm_zero]
    have hL6 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) :=
      Real.rpow_nonneg (le_of_lt (Real.log_pos (by linarith))) (-(A + 6))
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC0 (by positivity)) hL6)


/-- The page 53 window of one `kept` triple, read as an integer interval in the cofactor: the level
`(d k) ^ c1` against the third prime gives the upper end, and the middle test against the first prime
gives the lower end, the level test against the first prime being implied because `p3 ≤ p1`. -/
private lemma filter_window_general {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) {d plo phi a b : ℕ}
    (hd : 1 ≤ d) (hphi : 1 ≤ phi) (hle : phi ≤ plo) :
    (Finset.Ioc a b).filter
        (fun k : ℕ => ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (plo : ℝ) ∧
          (plo : ℝ) < ((d : ℝ) * (k : ℝ)) ^ upperC4 ε ∧
          ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (phi : ℝ)) =
      Finset.Ioc (max a ⌊(plo : ℝ) ^ (1 / upperC4 ε) / (d : ℝ)⌋₊)
        (min b ⌊(phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ)⌋₊) := by
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hphiR : (0 : ℝ) < (phi : ℝ) := by exact_mod_cast (by omega : 0 < phi)
  have hpred : ∀ k : ℕ,
      (((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (plo : ℝ) ∧
          (plo : ℝ) < ((d : ℝ) * (k : ℝ)) ^ upperC4 ε ∧
          ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (phi : ℝ)) ↔
        (k ≤ ⌊(phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ)⌋₊ ∧
          ⌊(plo : ℝ) ^ (1 / upperC4 ε) / (d : ℝ)⌋₊ < k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have hz : ((d : ℝ) * ((0 : ℕ) : ℝ)) = 0 := by
        rw [Nat.cast_zero, mul_zero]
      have hzc4 : ((d : ℝ) * ((0 : ℕ) : ℝ)) ^ upperC4 ε = 0 := by
        rw [hz, Real.zero_rpow hc4.ne']
      have hzc1 : ((d : ℝ) * ((0 : ℕ) : ℝ)) ^ upperC1 ε = 0 := by
        rw [hz, Real.zero_rpow hc1.ne']
      constructor
      · rintro ⟨-, h2, -⟩
        rw [hzc4] at h2
        exact absurd h2 (by linarith)
      · rintro ⟨-, h2⟩
        rw [hzc1] at *
        exact absurd h2 (by omega)
    · have hiff4 := peel_level_iff (c := upperC4 ε) hc4 (d := d) (p := plo) (n := k) hd hpos
      have hC : ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (phi : ℝ) ↔
          k ≤ (phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ) := by
        have h1 := rpow_self_le_iff (cc := upperC1 ε) hc1
          (x := (d : ℝ) * (k : ℝ)) (p := (phi : ℝ)) (by positivity) (by positivity)
        rw [h1, le_div_iff₀ hdR]
        constructor <;> intro h <;> nlinarith
      have hq0 : (0 : ℝ) ≤ (phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ) := by positivity
      have hp0 : (0 : ℝ) ≤ (plo : ℝ) ^ (1 / upperC4 ε) / (d : ℝ) := by positivity
      constructor
      · rintro ⟨-, hB', hC'⟩
        exact ⟨(Nat.le_floor_iff hq0).mpr (hC.mp hC'), (Nat.floor_lt hp0).mpr (hiff4.mp hB')⟩
      · rintro ⟨hq, hp⟩
        have hC' : ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (phi : ℝ) :=
          hC.mpr ((Nat.le_floor_iff hq0).mp hq)
        exact ⟨le_trans hC' (by exact_mod_cast hle),
          hiff4.mpr ((Nat.floor_lt hp0).mp hp), hC'⟩
  calc (Finset.Ioc a b).filter
        (fun k : ℕ => ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (plo : ℝ) ∧
          (plo : ℝ) < ((d : ℝ) * (k : ℝ)) ^ upperC4 ε ∧
          ((d : ℝ) * (k : ℝ)) ^ upperC1 ε ≤ (phi : ℝ))
      = (Finset.Ioc a b).filter
          (fun k : ℕ => k ≤ ⌊(phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ)⌋₊ ∧
            ⌊(plo : ℝ) ^ (1 / upperC4 ε) / (d : ℝ)⌋₊ < k) := by
        refine Finset.filter_congr fun k _ => ?_
        exact hpred k
    _ = Finset.Ioc (max a ⌊(plo : ℝ) ^ (1 / upperC4 ε) / (d : ℝ)⌋₊)
          (min b ⌊(phi : ℝ) ^ (1 / upperC1 ε) / (d : ℝ)⌋₊) := filter_window_Ioc

/-- Page 48 Lemma 33's region, with the two exponents written as `A/u` and `B/u` for a positive
level `u`, is a conjunction of threshold conditions on `u` alone: the order `B ≤ A`, the two frozen
exponent bounds, and one of the three paper alternatives.  This is the form in which the covering
weight of the `kept` term becomes a function of the ambient level that changes only at finitely many
thresholds. -/
private lemma pair_region_iff {ε A B u : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    upperPairRegion ε (A / u) (B / u) ↔
      (B ≤ A ∧ 2 * A ≤ u ∧ u ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) ∧
        B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u ∧
        (((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u ∧
            A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u) ∨
          ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u ∧
            u ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ∨
          ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u ∧
            u ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))))) := by
  have hth : (0:ℝ) < 2 * (1 / 16 - 1 / 10 ^ 5) := by norm_num
  have hc1 : (0:ℝ) < (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε := by nlinarith
  have hc2 : (0:ℝ) < (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε := by nlinarith
  have hd : (0:ℝ) < 2 * (1 / 16 - 1 / 10 ^ 5) - ε := by nlinarith
  have hd2 : (0:ℝ) < 2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by nlinarith
  have hd2' : (0:ℝ) < 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by nlinarith
  have hSA : (0:ℝ) < 4 * A + 3 * B := by linarith
  have hSB : (0:ℝ) < 4 * A + B := by linarith
  -- the eight clause reductions
  have e1 : (B / u ≤ A / u) ↔ (B ≤ A) := by
    rw [div_le_div_iff_of_pos_right hu]
  have e2 : (A / u ≤ 1 / 2) ↔ (2 * A ≤ u) := by
    rw [div_le_iff₀ hu]; constructor <;> intro h <;> linarith
  have e3 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ B / u) ↔
      (u ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)) := by
    rw [le_div_iff₀ hu, le_div_iff₀ hc1]; constructor <;> intro h <;> nlinarith
  have e4 : (B / u ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u) := by
    rw [div_le_iff₀ hu, div_le_iff₀ hc2]; constructor <;> intro h <;> nlinarith
  have e6 : (A / u ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u) := by
    rw [div_le_iff₀ hu, div_le_iff₀ hc2]; constructor <;> intro h <;> nlinarith
  have e5 : (2 * (B / u) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ A / u) ↔
      ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u) := by
    have hkey : 2 * (B / u) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε =
        (2 * B - (2 * (1 / 16 - 1 / 10 ^ 5) - ε) * u) / u := by
      field_simp; try ring
    rw [hkey, div_le_div_iff_of_pos_right hu, div_le_iff₀ hd]
    constructor <;> intro h <;> linarith
  have e7 : (|4 * (A / u) + 3 * (B / u) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u ∧
        u ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    have hkey : 4 * (A / u) + 3 * (B / u) - 2 =
        (4 * A + 3 * B - 2 * u) / u := by
      field_simp; try ring
    rw [hkey, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ hu] at h1
      rw [div_le_iff₀ hu] at h2
      constructor
      · rw [div_le_iff₀ hd2']; nlinarith
      · rw [le_div_iff₀ hd2]; nlinarith
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hd2'] at h1
      rw [le_div_iff₀ hd2] at h2
      constructor
      · rw [le_div_iff₀ hu]; nlinarith
      · rw [div_le_iff₀ hu]; nlinarith
  have e8 : (|4 * (A / u) + (B / u) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u ∧
        u ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    have hkey : 4 * (A / u) + (B / u) - 2 = (4 * A + B - 2 * u) / u := by
      field_simp; try ring
    rw [hkey, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ hu] at h1
      rw [div_le_iff₀ hu] at h2
      constructor
      · rw [div_le_iff₀ hd2']; nlinarith
      · rw [le_div_iff₀ hd2]; nlinarith
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hd2'] at h1
      rw [le_div_iff₀ hd2] at h2
      constructor
      · rw [le_div_iff₀ hu]; nlinarith
      · rw [div_le_iff₀ hu]; nlinarith
  unfold upperPairRegion
  rw [e1, e2, e3, e4, e5, e6, e7, e8]



/-- Summation by parts on `range`: the weighted sum is the top weight times the full sum minus the
increments of the weight against the prefix sums. -/
private lemma abel_range (w : ℕ → ℂ) (g : ℕ → ℂ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), w i * g i)
      = w n * (∑ i ∈ Finset.range (n + 1), g i)
        - ∑ i ∈ Finset.range n, (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : (∑ i ∈ Finset.range (n + 1 + 1), w i * g i)
        = (∑ i ∈ Finset.range (n + 1), w i * g i) + w (n + 1) * g (n + 1) := by
      rw [Finset.sum_range_succ]
    have hG : (∑ i ∈ Finset.range (n + 1 + 1), g i)
        = (∑ i ∈ Finset.range (n + 1), g i) + g (n + 1) := by
      rw [Finset.sum_range_succ]
    have hD : (∑ i ∈ Finset.range (n + 1),
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j))
        = (∑ i ∈ Finset.range n, (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j))
          + (w (n + 1) - w n) * (∑ j ∈ Finset.range (n + 1), g j) := by
      rw [Finset.sum_range_succ]
    rw [hL, hG, hD, ih]
    ring

/-- A `{0,1}` valued weight that only changes at the members of `C` has total variation at most the
cardinality of `C`. -/
private lemma variation_le {w : ℕ → ℂ} {C : Finset ℕ} (a b : ℕ)
    (hw : ∀ j, w j = 0 ∨ w j = 1)
    (hchange : ∀ j, a ≤ j → j + 1 ≤ b → w (j + 1) ≠ w j → (j + 1) ∈ C) :
    ∑ j ∈ Finset.Ioc a (b - 1), ‖w (j + 1) - w j‖ ≤ (C.card : ℝ) := by
  have hstep : ∀ j ∈ Finset.Ioc a (b - 1), ‖w (j + 1) - w j‖ ≤ (if (j + 1) ∈ C then (1:ℝ) else 0) := by
    intro j hj
    obtain ⟨haj, hjb⟩ := Finset.mem_Ioc.mp hj
    by_cases hmem : (j + 1) ∈ C
    · rw [if_pos hmem]
      have h1 : w (j + 1) = 0 ∨ w (j + 1) = 1 := hw (j + 1)
      have h2 : w j = 0 ∨ w j = 1 := hw j
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    · rw [if_neg hmem]
      have heq : w (j + 1) = w j := by
        by_contra hne
        exact hmem (hchange j (le_of_lt haj) (by omega) hne)
      simp [heq]
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_boole]
  have hinj : ∀ j ∈ (Finset.Ioc a (b - 1)).filter (fun j => (j + 1) ∈ C),
      ∀ k ∈ (Finset.Ioc a (b - 1)).filter (fun j => (j + 1) ∈ C), j + 1 = k + 1 → j = k := by
    intro j _ k _ h; omega
  have hcard := Finset.card_le_card_of_injOn
    (s := (Finset.Ioc a (b - 1)).filter (fun j => (j + 1) ∈ C))
    (t := C) (f := fun j : ℕ => j + 1) (fun j hj => (Finset.mem_filter.mp hj).2) hinj
  exact_mod_cast hcard


/-- An integer interval sum is a `range` sum of the shifted sequence. -/
private lemma sum_Ioc_shift {β : Type*} [AddCommMonoid β] (f : ℕ → β) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, f j = ∑ i ∈ Finset.range (b - a), f (a + 1 + i) := by
  have hset : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have h1 : b + 1 - (a + 1) = b - a := by omega
  rw [h1]

/-- Summation by parts on an integer interval for a `{0,1}` weight: if every prefix sum of `g` over
the interval is bounded by `M` and the total variation of `w` is at most `V`, then the weighted sum is
bounded by `(V + 1) M`. -/
private lemma abel_Ioc_bound {w g : ℕ → ℂ} {a b : ℕ} (hab : a ≤ b) {M V : ℝ}
    (hM0 : 0 ≤ M) (hw : ∀ j, w j = 0 ∨ w j = 1)
    (hM : ∀ k, a ≤ k → k ≤ b → ‖∑ j ∈ Finset.Ioc a k, g j‖ ≤ M)
    (hvar : ∑ j ∈ Finset.Ioc a (b - 1), ‖w (j + 1) - w j‖ ≤ V) :
    ‖∑ j ∈ Finset.Ioc a b, w j * g j‖ ≤ (V + 1) * M := by
  set n : ℕ := b - a with hn
  have hbn : b = a + n := by omega
  have ha1 : a ≤ a + 1 := by omega
  set W : ℕ → ℂ := fun i => w (a + 1 + i) with hW
  set G : ℕ → ℂ := fun i => g (a + 1 + i) with hG
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := by
    intro j
    rcases hw j with h | h <;> simp [h]
  have hpre_eq : ∀ i, (∑ j ∈ Finset.range (i + 1), G j) = ∑ j ∈ Finset.Ioc a (a + 1 + i), g j := by
    intro i
    have h := sum_Ioc_shift (fun j => g j) (a := a) (b := a + 1 + i) (by omega)
    rw [h]
    have hidx : a + 1 + i - a = i + 1 := by omega
    rw [hidx]
    try rfl
  have hpre_bound : ∀ i, i < n → ‖∑ j ∈ Finset.range (i + 1), G j‖ ≤ M := by
    intro i hi
    rw [hpre_eq i]
    exact hM (a + 1 + i) (by omega) (by omega)
  have hfull_bound : ‖∑ i ∈ Finset.range n, G i‖ ≤ M := by
    have h2 : (∑ i ∈ Finset.range n, G i) = ∑ j ∈ Finset.Ioc a (a + n), g j := by
      have h := sum_Ioc_shift (fun j => g j) (a := a) (b := a + n) (by omega)
      rw [h]
      have hidx : a + n - a = n := by omega
      rw [hidx]
      try rfl
    rw [h2, ← hbn]
    exact hM b (by omega) (le_refl b)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hb : b = a := by omega
    have hsum0 : (∑ j ∈ Finset.Ioc a a, w j * g j) = 0 := by simp
    rw [hb, hsum0, norm_zero]
    have hemp : Finset.Ioc a (a - 1) = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    have hV : (0:ℝ) ≤ V := by
      have h := hvar
      rw [hb, hemp] at h
      simpa using h
    nlinarith
  · have hn1 : n - 1 + 1 = n := by omega
    have habel := abel_range W G (n - 1)
    rw [hn1] at habel
    have hWdiff2 : (∑ i ∈ Finset.range (n - 1), ‖W (i + 1) - W i‖)
        = ∑ i ∈ Finset.range (n - 1), ‖w (a + 1 + i + 1) - w (a + 1 + i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : W (i + 1) = w (a + 1 + i + 1) := by
        simp only [hW]
        try congr 1
        try omega
      rw [e1]
      try rfl
    have hvar_eq : (∑ i ∈ Finset.range (n - 1), ‖w ((a + 1 + i) + 1) - w (a + 1 + i)‖)
        = ∑ j ∈ Finset.Ioc a (b - 1), ‖w (j + 1) - w j‖ := by
      have h := sum_Ioc_shift (fun j : ℕ => ‖w (j + 1) - w j‖) (a := a) (b := b - 1) (by omega)
      have hidx : b - 1 - a = n - 1 := by omega
      rw [h, hidx]
    have hL : (∑ j ∈ Finset.Ioc a b, w j * g j) = ∑ i ∈ Finset.range n, W i * G i := by
      rw [show (∑ j ∈ Finset.Ioc a b, w j * g j) =
        ∑ i ∈ Finset.range (b - a), (fun j => w j * g j) (a + 1 + i) from sum_Ioc_shift _ hab]
      try simp only [hW, hG, hn]
    rw [hL, habel]
    have hterm : ‖W (n - 1) * (∑ i ∈ Finset.range n, G i)‖ ≤ M := by
      rw [norm_mul]
      calc ‖W (n - 1)‖ * ‖∑ i ∈ Finset.range n, G i‖ ≤ 1 * M := by
            refine mul_le_mul ?_ hfull_bound (norm_nonneg _) (by norm_num)
            rcases hw (a + 1 + (n - 1)) with h | h <;> simp [hW, h]
        _ = M := by ring
    have hrest : ‖∑ i ∈ Finset.range (n - 1),
        (W (i + 1) - W i) * (∑ j ∈ Finset.range (i + 1), G j)‖ ≤ V * M := by
      refine le_trans (norm_sum_le _ _) ?_
      have hb1 : ∀ i ∈ Finset.range (n - 1),
          ‖(W (i + 1) - W i) * (∑ j ∈ Finset.range (i + 1), G j)‖ ≤ ‖W (i + 1) - W i‖ * M := by
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpre_bound i (by have := Finset.mem_range.mp hi; omega))
          (norm_nonneg _)
      refine le_trans (Finset.sum_le_sum hb1) ?_
      rw [← Finset.sum_mul]
      rw [hWdiff2, show (∑ i ∈ Finset.range (n - 1), ‖w (a + 1 + i + 1) - w (a + 1 + i)‖)
        = ∑ i ∈ Finset.range (n - 1), ‖w ((a + 1 + i) + 1) - w (a + 1 + i)‖ from rfl,
        hvar_eq]
      exact mul_le_mul_of_nonneg_right hvar hM0
    calc ‖W (n - 1) * (∑ i ∈ Finset.range n, G i) -
          ∑ i ∈ Finset.range (n - 1), (W (i + 1) - W i) * (∑ j ∈ Finset.range (i + 1), G j)‖
        ≤ ‖W (n - 1) * (∑ i ∈ Finset.range n, G i)‖ +
            ‖∑ i ∈ Finset.range (n - 1),
              (W (i + 1) - W i) * (∑ j ∈ Finset.range (i + 1), G j)‖ := norm_sub_le _ _
      _ ≤ M + V * M := add_le_add hterm hrest
      _ = (V + 1) * M := by ring

/-- The total variation of a monotone `[0,1]`-valued sequence over an integer interval is at most one. -/
private lemma var_le_one_of_mono {f : ℕ → ℝ} {a b : ℕ}
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (hmono : ∀ j, f j ≤ f (j + 1)) :
    ∑ j ∈ Finset.Ioc a (b - 1), |f (j + 1) - f j| ≤ 1 := by
  rcases Nat.lt_or_ge a b with hab | hba
  · have hab' : a ≤ b - 1 := by omega
    have hterm : ∀ j ∈ Finset.Ioc a (b - 1), |f (j + 1) - f j| = f (j + 1) - f j := by
      intro j _
      rw [abs_of_nonneg]
      linarith [hmono j]
    rw [Finset.sum_congr rfl hterm]
    have hshift := sum_Ioc_shift (fun j => f (j + 1) - f j) (a := a) (b := b - 1) hab'
    rw [hshift]
    have htele : (∑ i ∈ Finset.range (b - 1 - a), (f (a + 1 + i + 1) - f (a + 1 + i)))
        = f (a + 1 + (b - 1 - a)) - f (a + 1 + 0) := by
      have := Finset.sum_range_sub (fun i => f (a + 1 + i)) (b - 1 - a)
      simpa only [add_assoc] using this
    rw [htele]
    have e1 : a + 1 + (b - 1 - a) = b := by omega
    rw [e1]
    have h2 : 0 ≤ f (a + 1 + 0) := h0 _
    have h3 : f b ≤ 1 := h1 _
    linarith
  · have hemp : Finset.Ioc a (b - 1) = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num


/-- The total variation of an antitone `[0,1]`-valued sequence over an integer interval is at most
one: its complement is monotone and has the same differences. -/
private lemma var_le_one_of_anti {f : ℕ → ℝ} {a b : ℕ}
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (hanti : ∀ j, f (j + 1) ≤ f j) :
    ∑ j ∈ Finset.Ioc a (b - 1), |f (j + 1) - f j| ≤ 1 := by
  have key := var_le_one_of_mono (f := fun j => 1 - f j) (a := a) (b := b)
    (fun j => by linarith [h1 j]) (fun j => by linarith [h0 j])
    (fun j => by linarith [hanti j])
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (1 - f (j + 1)) - (1 - f j) = -(f (j + 1) - f j) by ring, abs_neg]

/-- A real threshold on the ambient level is a threshold on the cofactor: `e` is at most the
logarithm of `d j` exactly when the cofactor reaches the ceiling of `exp e / d`. -/
private lemma le_log_iff {d j : ℕ} (hd : 0 < d) (hj : 1 ≤ j) (e : ℝ) :
    (e ≤ Real.log ((d : ℝ) * (j : ℝ))) ↔ (⌈Real.exp e / (d : ℝ)⌉₊ ≤ j) := by
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hjpos : (0:ℝ) < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have step1 : (e ≤ Real.log ((d:ℝ) * (j:ℝ))) ↔ (Real.exp e ≤ (d:ℝ) * (j:ℝ)) :=
    Real.le_log_iff_exp_le (by positivity)
  have step2 : (Real.exp e ≤ (d:ℝ) * (j:ℝ)) ↔ (Real.exp e / (d:ℝ) ≤ (j:ℝ)) := by
    rw [div_le_iff₀ hdpos]; constructor <;> intro h <;> linarith
  rw [step1, step2, Nat.ceil_le]

/-- The mirror image: the logarithm of `d j` is at most `e` exactly when the cofactor is at most the
floor of `exp e / d`. -/
private lemma log_le_iff {d j : ℕ} (hd : 0 < d) (hj : 1 ≤ j) (e : ℝ) :
    (Real.log ((d : ℝ) * (j : ℝ)) ≤ e) ↔ (j ≤ ⌊Real.exp e / (d : ℝ)⌋₊) := by
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hjpos : (0:ℝ) < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have step1 : (Real.log ((d:ℝ) * (j:ℝ)) ≤ e) ↔ ((d:ℝ) * (j:ℝ) ≤ Real.exp e) :=
    Real.log_le_iff_le_exp (by positivity)
  have step2 : ((d:ℝ) * (j:ℝ) ≤ Real.exp e) ↔ ((j:ℝ) ≤ Real.exp e / (d:ℝ)) := by
    rw [le_div_iff₀ hdpos]; constructor <;> intro h <;> linarith
  rw [step1, step2]
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have h1 : Real.exp e / (d:ℝ) < ((⌊Real.exp e / (d:ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊Real.exp e / (d:ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by
      have h3 : ⌊Real.exp e / (d:ℝ)⌋₊ + 1 ≤ j := by omega
      exact_mod_cast h3
    linarith
  · intro h
    have h1 : ((⌊Real.exp e / (d:ℝ)⌋₊ : ℕ) : ℝ) ≤ Real.exp e / (d:ℝ) := Nat.floor_le (by positivity)
    have h2 : (j : ℝ) ≤ ((⌊Real.exp e / (d:ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
    linarith

/-- The covering predicate of the `kept` term, read at the ambient level, is constant between two
consecutive members of the cut set: every one of its thresholds separates the two cofactors, and each
threshold of the level is a member of the cut set through its ceiling or its floor. -/
private lemma atom_cell {d : ℕ} (hd : 0 < d) {E : Finset ℝ} {C : Finset ℕ} {j j' : ℕ}
    (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hC1 : ∀ e ∈ E, ⌈Real.exp e / (d : ℝ)⌉₊ ∈ C)
    (hC2 : ∀ e ∈ E, ⌊Real.exp e / (d : ℝ)⌋₊ + 1 ∈ C)
    (hcut : ∀ c ∈ C, c ≤ j ↔ c ≤ j') :
    ∀ e ∈ E, (e ≤ Real.log ((d : ℝ) * (j : ℝ)) ↔ e ≤ Real.log ((d : ℝ) * (j' : ℝ))) ∧
      (Real.log ((d : ℝ) * (j : ℝ)) ≤ e ↔ Real.log ((d : ℝ) * (j' : ℝ)) ≤ e) := by
  intro e he
  refine ⟨?_, ?_⟩
  · rw [le_log_iff hd hj e, le_log_iff hd hj' e]
    exact hcut _ (hC1 e he)
  · rw [log_le_iff hd hj e, log_le_iff hd hj' e]
    have hF := hcut (⌊Real.exp e / (d : ℝ)⌋₊ + 1) (hC2 e he)
    constructor
    · intro h
      by_contra hcon
      have h2 : ⌊Real.exp e / (d : ℝ)⌋₊ + 1 ≤ j' := by omega
      rw [← hF] at h2
      omega
    · intro h
      by_contra hcon
      have h2 : ⌊Real.exp e / (d : ℝ)⌋₊ + 1 ≤ j := by omega
      rw [hF] at h2
      omega



/-- Two `{0,1}` indicators whose propositions differ differ by one in absolute value. -/
private lemma ind_diff_eq_one {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ↔ Q)) :
    |(if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0)| = 1 := by
  by_cases hP : P
  · have hQ : ¬ Q := fun hq => h ⟨fun _ => hq, fun _ => hP⟩
    rw [if_pos hP, if_neg hQ]; norm_num
  · have hQ : Q := by
      by_contra hq
      exact h ⟨fun hp => absurd hp hP, fun hq' => absurd hq' hq⟩
    rw [if_neg hP, if_pos hQ]; norm_num

/-- Two `{0,1}` indicators whose propositions agree are equal. -/
private lemma ind_diff_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0) = 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]; norm_num
  · rw [if_neg hP, if_neg (fun hq => hP (h.mpr hq))]; norm_num

/-- The complex norm of the difference of two `{0,1}` indicators is the real absolute value of the
corresponding difference. -/
private lemma norm_ind_sub (P Q : Prop) [Decidable P] [Decidable Q] :
    ‖(if P then (1 : ℂ) else 0) - (if Q then (1 : ℂ) else 0)‖ =
      |(if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0)| := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

/-- A `{0,1}`-valued complex indicator takes one of two values. -/
private lemma ind_val (P : Prop) [Decidable P] :
    (if P then (1 : ℂ) else 0) = 0 ∨ (if P then (1 : ℂ) else 0) = 1 := by
  by_cases h : P <;> simp [h]

/-- An indicator times a factor is the factor restricted to the proposition. -/
private lemma ind_mul (P : Prop) [Decidable P] (X : ℂ) :
    (if P then X else 0) = (if P then (1 : ℂ) else 0) * X := by
  by_cases h : P <;> simp [h]

set_option maxHeartbeats 30000000 in
/-- The total variation of one region of Lemma 33, read as a function of the ambient level along the
monotone ray `u j`, is at most nine: the region is a boolean function of nine threshold comparisons,
each monotone or antitone and therefore of variation at most one. -/
private lemma var_region_le {ε A B : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hA : 0 < A) (hB : 0 < B) {u : ℕ → ℝ} (hupos : ∀ j, 1 ≤ j → 0 < u j)
    (hmono : ∀ j j', j ≤ j' → u j ≤ u j') {a b : ℕ} :
    ∑ j ∈ Finset.Ioc a (b - 1),
      |(if upperPairRegion ε (A / u (j + 1)) (B / u (j + 1)) then (1 : ℝ) else 0) -
        (if upperPairRegion ε (A / u j) (B / u j) then (1 : ℝ) else 0)| ≤ 9 := by
  have e1 : (∑ j ∈ Finset.Ioc a (b - 1), |(if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if 2 * A ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : 2 * A ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e2 : (∑ j ∈ Finset.Ioc a (b - 1), |(if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_anti (f := fun j => (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : u (j + 1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)
        · rw [if_pos h, if_pos (le_trans (hmono j (j + 1) (by omega)) h)]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e3 : (∑ j ∈ Finset.Ioc a (b - 1), |(if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e4 : (∑ j ∈ Finset.Ioc a (b - 1), |(if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e5 : (∑ j ∈ Finset.Ioc a (b - 1), |(if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e6 : (∑ j ∈ Finset.Ioc a (b - 1), |(if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e7 : (∑ j ∈ Finset.Ioc a (b - 1), |(if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_anti (f := fun j => (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : u (j + 1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))
        · rw [if_pos h, if_pos (le_trans (hmono j (j + 1) (by omega)) h)]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e8 : (∑ j ∈ Finset.Ioc a (b - 1), |(if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_mono (f := fun j => (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j
        · rw [if_pos h, if_pos (le_trans h (hmono j (j + 1) (by omega)))]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have e9 : (∑ j ∈ Finset.Ioc a (b - 1), |(if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)|) ≤ 1 :=
    var_le_one_of_anti (f := fun j => (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))
      (fun j => by positivity)
      (fun j => by split_ifs <;> norm_num)
      (fun j => by
        by_cases h : u (j + 1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))
        · rw [if_pos h, if_pos (le_trans (hmono j (j + 1) (by omega)) h)]
        · rw [if_neg h]; split_ifs with h2 <;> norm_num)
  have key : ∀ j, 1 ≤ j → ((2 * A ≤ u (j + 1)) ↔ (2 * A ≤ u j)) →
      ((u (j + 1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)) ↔ (u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) →
      ((B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) →
      (((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j + 1)) ↔ ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j)) →
      ((A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) →
      (((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) →
      ((u (j + 1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) →
      (((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) →
      ((u (j + 1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) →
      (upperPairRegion ε (A / u (j + 1)) (B / u (j + 1)) ↔
        upperPairRegion ε (A / u j) (B / u j)) := by
    intro j hj i1 i2 i3 i4 i5 i6 i7 i8 i9
    rw [pair_region_iff hε hε8 hA hB (hupos (j + 1) (by omega)), pair_region_iff hε hε8 hA hB (hupos j hj)]
    simp only [i1, i2, i3, i4, i5, i6, i7, i8, i9]
  have hpt : ∀ j, 1 ≤ j →
      |(if upperPairRegion ε (A / u (j + 1)) (B / u (j + 1)) then (1:ℝ) else 0) -
        (if upperPairRegion ε (A / u j) (B / u j) then (1:ℝ) else 0)| ≤ |(if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)| + |(if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)| + |(if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)| + |(if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)| + |(if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)| + |(if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)| + |(if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)| + |(if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)| + |(if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)| := by
    intro j hj
    by_cases hR : upperPairRegion ε (A / u (j + 1)) (B / u (j + 1)) ↔
        upperPairRegion ε (A / u j) (B / u j)
    · rw [ind_diff_eq_zero hR, abs_zero]
      linarith [abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
    · rw [ind_diff_eq_one hR]
      have hnot : ¬ (((2 * A ≤ u (j + 1)) ↔ (2 * A ≤ u j)) ∧
        ((u (j + 1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)) ↔ (u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) ∧
        ((B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) ∧
        (((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j + 1)) ↔ ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j)) ∧
        ((A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) ∧
        (((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) ∧
        ((u (j + 1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) ∧
        (((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) ∧
        ((u (j + 1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))))) := by
        intro h
        exact hR (key j hj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2)
      have hor : ¬((2 * A ≤ u (j + 1)) ↔ (2 * A ≤ u j)) ∨
        ¬((u (j + 1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)) ↔ (u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) ∨
        ¬((B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) ∨
        ¬(((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j + 1)) ↔ ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j)) ∨
        ¬((A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1)) ↔ (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) ∨
        ¬(((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) ∨
        ¬((u (j + 1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) ∨
        ¬(((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1)) ↔ ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) ∨
        ¬((u (j + 1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) ↔ (u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) := by tauto
      rcases hor with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · have hk := ind_diff_eq_one (P := (2 * A ≤ u (j + 1))) (Q := (2 * A ≤ u j)) h1
        linarith [hk, abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (u (j + 1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) (Q := (u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) h2
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1))) (Q := (B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) h3
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j + 1))) (Q := ((2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j)) h4
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j + 1))) (Q := (A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j)) h5
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1))) (Q := ((4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) h6
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (u (j + 1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) (Q := (u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) h7
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j + 1))) (Q := ((4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j)) h8
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (u (j + 1) ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) (Q := (u j ≤ (4 * A + B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)))) h9
        linarith [hk, abs_nonneg ((if 2 * A ≤ u (j+1) then (1:ℝ) else 0) - (if 2 * A ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0) - (if u j ≤ B / ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) then (1:ℝ) else 0)), abs_nonneg ((if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if B / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if (2 * B - A) / (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u (j+1) then (1:ℝ) else 0) - (if A / ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + 3 * B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0)), abs_nonneg ((if u (j+1) ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0) - (if u j ≤ (4 * A + 3 * B) / (2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) then (1:ℝ) else 0)), abs_nonneg ((if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u (j+1) then (1:ℝ) else 0) - (if (4 * A + B) / (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ u j then (1:ℝ) else 0))]
  refine le_trans (Finset.sum_le_sum fun j hj => hpt j (by have h := (Finset.mem_Ioc.mp hj).1; omega)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [e1, e2, e3, e4, e5, e6, e7, e8, e9]

set_option maxHeartbeats 20000000 in
/-- The total variation of the covering predicate of the `kept` term, read at the ambient level along
the monotone ray `u j`, is at most `108`: it is the disjunction of the twelve regions of Lemma 33 and
each region contributes at most nine. -/
private lemma var_cov_le {ε la lb lc : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc) {u : ℕ → ℝ} (hupos : ∀ j, 1 ≤ j → 0 < u j)
    (hmono : ∀ j j', j ≤ j' → u j ≤ u j') {a b : ℕ} :
    ∑ j ∈ Finset.Ioc a (b - 1),
      |(if upperPrimeCovered ε (la / u (j + 1)) (lb / u (j + 1)) (lc / u (j + 1)) then (1 : ℝ)
          else 0) -
        (if upperPrimeCovered ε (la / u j) (lb / u j) (lc / u j) then (1 : ℝ) else 0)| ≤ 108 := by
  have v1 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := la) (B := lb) hε hε8 (hla) (hlb) hupos hmono
  have v2 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lb) (B := la) hε hε8 (hlb) (hla) hupos hmono
  have v3 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (la / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := la) (B := lc) hε hε8 (hla) (hlc) hupos hmono
  have v4 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lc) (B := la) hε hε8 (hlc) (hla) hupos hmono
  have v5 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lb / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lb) (B := lc) hε hε8 (hlb) (hlc) hupos hmono
  have v6 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lc / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lc) (B := lb) hε hε8 (hlc) (hlb) hupos hmono
  have v7 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (la / u (j + 1) + lb / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := la + lb) (B := lc) hε hε8 (by linarith [hla, hlb, hlc]) (hlc) hupos hmono
  have v8 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1) + lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lc) (B := la + lb) hε hε8 (hlc) (by linarith [hla, hlb, hlc]) hupos hmono
  have v9 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (la / u (j + 1) + lc / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := la + lc) (B := lb) hε hε8 (by linarith [hla, hlb, hlc]) (hlb) hupos hmono
  have v10 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1) + lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lb) (B := la + lc) hε hε8 (hlb) (by linarith [hla, hlb, hlc]) hupos hmono
  have v11 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (lb / u (j + 1) + lc / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := lb + lc) (B := la) hε hε8 (by linarith [hla, hlb, hlc]) (hla) hupos hmono
  have v12 : (∑ j ∈ Finset.Ioc a (b - 1), |(if upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1) + lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0)|) ≤ 9 := by
    simpa only [add_div] using
      var_region_le (A := la) (B := lb + lc) hε hε8 (hla) (by linarith [hla, hlb, hlc]) hupos hmono
  have hpt : ∀ j, 1 ≤ j →
      |(if upperPrimeCovered ε (la / u (j + 1)) (lb / u (j + 1)) (lc / u (j + 1)) then (1 : ℝ)
          else 0) -
        (if upperPrimeCovered ε (la / u j) (lb / u j) (lc / u j) then (1 : ℝ) else 0)| ≤ |(if upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (la / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lb / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lc / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (la / u (j + 1) + lb / u (j + 1)) (lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1) + lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (la / u (j + 1) + lc / u (j + 1)) (lb / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1) + lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (lb / u (j + 1) + lc / u (j + 1)) (la / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)| + |(if upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1) + lc / u (j + 1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0)| := by
    intro j hj
    by_cases hR : upperPrimeCovered ε (la / u (j + 1)) (lb / u (j + 1)) (lc / u (j + 1)) ↔
        upperPrimeCovered ε (la / u j) (lb / u j) (lc / u j)
    · rw [ind_diff_eq_zero hR, abs_zero]
      linarith [abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
    · rw [ind_diff_eq_one hR]
      have hnot : ¬ (((upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lb / u j))) ∧
        ((upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (la / u j))) ∧
        ((upperPairRegion ε (la / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lc / u j))) ∧
        ((upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (la / u j))) ∧
        ((upperPairRegion ε (lb / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (lc / u j))) ∧
        ((upperPairRegion ε (lc / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (lb / u j))) ∧
        ((upperPairRegion ε (la / u (j + 1) + lb / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j + lb / u j) (lc / u j))) ∧
        ((upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1) + lb / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (la / u j + lb / u j))) ∧
        ((upperPairRegion ε (la / u (j + 1) + lc / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (la / u j + lc / u j) (lb / u j))) ∧
        ((upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1) + lc / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (la / u j + lc / u j))) ∧
        ((upperPairRegion ε (lb / u (j + 1) + lc / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lb / u j + lc / u j) (la / u j))) ∧
        ((upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1) + lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lb / u j + lc / u j)))) := by
        intro h
        apply hR
        unfold upperPrimeCovered
        simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2]
      have hor : ¬((upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lb / u j))) ∨
        ¬((upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (la / u j))) ∨
        ¬((upperPairRegion ε (la / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lc / u j))) ∨
        ¬((upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (la / u j))) ∨
        ¬((upperPairRegion ε (lb / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (lc / u j))) ∨
        ¬((upperPairRegion ε (lc / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (lb / u j))) ∨
        ¬((upperPairRegion ε (la / u (j + 1) + lb / u (j + 1)) (lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j + lb / u j) (lc / u j))) ∨
        ¬((upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1) + lb / u (j + 1))) ↔ (upperPairRegion ε (lc / u j) (la / u j + lb / u j))) ∨
        ¬((upperPairRegion ε (la / u (j + 1) + lc / u (j + 1)) (lb / u (j + 1))) ↔ (upperPairRegion ε (la / u j + lc / u j) (lb / u j))) ∨
        ¬((upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1) + lc / u (j + 1))) ↔ (upperPairRegion ε (lb / u j) (la / u j + lc / u j))) ∨
        ¬((upperPairRegion ε (lb / u (j + 1) + lc / u (j + 1)) (la / u (j + 1))) ↔ (upperPairRegion ε (lb / u j + lc / u j) (la / u j))) ∨
        ¬((upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1) + lc / u (j + 1))) ↔ (upperPairRegion ε (la / u j) (lb / u j + lc / u j))) := by
        by_contra hc
        push_neg at hc
        exact hnot hc
      rcases hor with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1)))) (Q := (upperPairRegion ε (la / u j) (lb / u j))) h1
        linarith [hk, abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1)))) (Q := (upperPairRegion ε (lb / u j) (la / u j))) h2
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (la / u (j + 1)) (lc / u (j + 1)))) (Q := (upperPairRegion ε (la / u j) (lc / u j))) h3
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1)))) (Q := (upperPairRegion ε (lc / u j) (la / u j))) h4
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lb / u (j + 1)) (lc / u (j + 1)))) (Q := (upperPairRegion ε (lb / u j) (lc / u j))) h5
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lc / u (j + 1)) (lb / u (j + 1)))) (Q := (upperPairRegion ε (lc / u j) (lb / u j))) h6
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (la / u (j + 1) + lb / u (j + 1)) (lc / u (j + 1)))) (Q := (upperPairRegion ε (la / u j + lb / u j) (lc / u j))) h7
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lc / u (j + 1)) (la / u (j + 1) + lb / u (j + 1)))) (Q := (upperPairRegion ε (lc / u j) (la / u j + lb / u j))) h8
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (la / u (j + 1) + lc / u (j + 1)) (lb / u (j + 1)))) (Q := (upperPairRegion ε (la / u j + lc / u j) (lb / u j))) h9
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lb / u (j + 1)) (la / u (j + 1) + lc / u (j + 1)))) (Q := (upperPairRegion ε (lb / u j) (la / u j + lc / u j))) h10
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (lb / u (j + 1) + lc / u (j + 1)) (la / u (j + 1)))) (Q := (upperPairRegion ε (lb / u j + lc / u j) (la / u j))) h11
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j + lc / u j) then (1:ℝ) else 0))]
      · have hk := ind_diff_eq_one (P := (upperPairRegion ε (la / u (j + 1)) (lb / u (j + 1) + lc / u (j + 1)))) (Q := (upperPairRegion ε (la / u j) (lb / u j + lc / u j))) h12
        linarith [hk, abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lb / u (j+1)) (lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lb / u j) (lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lc / u (j+1)) (la / u (j+1) + lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lc / u j) (la / u j + lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (la / u (j+1) + lc / u (j+1)) (lb / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (la / u j + lc / u j) (lb / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1)) (la / u (j+1) + lc / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j) (la / u j + lc / u j) then (1:ℝ) else 0)), abs_nonneg ((if upperPairRegion ε (lb / u (j+1) + lc / u (j+1)) (la / u (j+1)) then (1:ℝ) else 0) - (if upperPairRegion ε (lb / u j + lc / u j) (la / u j) then (1:ℝ) else 0))]
  refine le_trans (Finset.sum_le_sum fun j hj => hpt j (by have h := (Finset.mem_Ioc.mp hj).1; omega)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]

set_option maxHeartbeats 16000000 in
/-- The `kept` fibre over one triple of primes, with the covering predicate read at the **ambient**
level `p1 p2 p3 j`.  The window tests cut an integer interval out of the cofactor range, the sifted
level is the third prime, and the covering weight has total variation at most `108`
(`var_cov_le`), so summation by parts against the Abel bound of the fixed level character sum costs
only that constant. -/
private lemma kept_fibre_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Y : ℝ} {K p1 p2 p3 a b : ℕ} {C0 A : ℝ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hlt32 : p3 < p2) (hlt21 : p2 < p1)
    (hab : a ≤ b) (ha1 : 1 ≤ a)
    (hdbK : p1 * p2 * p3 * b ≤ K)
    (hY2 : 2 ≤ Y) (hKY : (K : ℝ) ≤ 2 * Y)
    (hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (p3 : ℝ))
    (hC0 : 0 ≤ C0)
    (hpre : ∀ (ζ a' b' : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a' → (b' : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a' b', ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b' : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) :
    ‖∑ j ∈ Finset.Ioc a b,
        (if ((((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) ^ upperC4 ε ∧
            (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ)) then
          (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then
            ((Real.log (((p1 * p2 * p3 : ℕ) : ℝ) * (j : ℝ)) / Real.log Y *
              upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
            else 0)
          else 0)‖ ≤
      436 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
  classical
  have hd1 : 1 ≤ p1 * p2 * p3 := by
    have h : 2 * 2 * 2 ≤ p1 * p2 * p3 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
    omega
  have hp31 : 1 ≤ p3 := le_trans (by norm_num) hp3.two_le
  have hle1 : p3 ≤ p1 := le_of_lt (lt_trans hlt32 hlt21)
  have hd0 : 0 < p1 * p2 * p3 := by omega
  have hd8 : (8 : ℝ) ≤ ((p1 * p2 * p3 : ℕ) : ℝ) := by
    have h : 8 ≤ p1 * p2 * p3 := by
      have h2 : 2 * 2 * 2 ≤ p1 * p2 * p3 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hp1.two_le hp2.two_le) hp3.two_le
      omega
    exact_mod_cast h
  rw [← Finset.sum_filter,
    filter_window_general (d := p1 * p2 * p3) (plo := p1) (phi := p3) hε8 hd1 hp31 hle1]
  have hlap : 0 < Real.log (p1 : ℝ) := Real.log_pos (by exact_mod_cast (by have h := hp1.two_le; omega : 1 < p1))
  have hlbn : 0 < Real.log (p2 : ℝ) := Real.log_pos (by exact_mod_cast (by have h := hp2.two_le; omega : 1 < p2))
  have hlcn : 0 < Real.log (p3 : ℝ) := Real.log_pos (by exact_mod_cast (by have h := hp3.two_le; omega : 1 < p3))
  have ha'1 : 1 ≤ (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) := le_trans ha1 (le_max_left _ _)
  have hL60 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  rcases le_or_gt ((max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊)) ((min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊)) with hAB | hAB
  · -- the sifted level is the third prime; the roughness is the fixed level indicator
    have hconv : (∑ j ∈ Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) (min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊),
          (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then
            ((Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) / Real.log Y * upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
          else 0))
        = (∑ j ∈ Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) (min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊),
          (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then
            ((Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) / Real.log Y * Task308.roughIndicator j p3 : ℝ) : ℂ) *
              χ (j : ZMod q)
          else 0)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j := by
        have h1 : (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) < j := (Finset.mem_Ioc.mp hj).1
        omega
      by_cases hc : upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)))
      · rw [if_pos hc, if_pos hc, upperRough_eq_roughIndicator_ceil hj2 (p3 : ℝ),
          Nat.ceil_natCast]
      · rw [if_neg hc, if_neg hc]
    rw [hconv]
    -- the ambient level is monotone along the cofactor, and positive from one onwards
    have humono : ∀ j j' : ℕ, j ≤ j' → Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) ≤ Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j' : ℝ)) := by
      intro j j' hjj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [Nat.cast_zero, mul_zero, Real.log_zero]
        rcases Nat.eq_zero_or_pos j' with h0' | hpos'
        · rw [h0', Nat.cast_zero, mul_zero, Real.log_zero]
        · refine Real.log_nonneg ?_
          have h1 : (1 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hpos'
          nlinarith
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpos
        have hjj' : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hjj
        have hj'1 : (1 : ℝ) ≤ (j' : ℝ) := le_trans hj1 hjj'
        refine Real.log_le_log (by positivity) ?_
        nlinarith
    have huposj : ∀ j : ℕ, 1 ≤ j → 0 < Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) := by
      intro j hj1
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      exact Real.log_pos (by nlinarith)
    have hvarR : (∑ j ∈ Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) ((min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) - 1),
        |(if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) then (1:ℝ) else 0) - (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then (1:ℝ) else 0)|) ≤ 108 :=
      var_cov_le (u := fun j : ℕ => Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) hε hε8 hlap hlbn hlcn huposj humono
    have hvar : (∑ j ∈ Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) ((min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) - 1),
        ‖(if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ))) then (1:ℂ) else 0) - (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then (1:ℂ) else 0)‖) ≤ 108 := by
      refine le_trans (le_of_eq ?_) hvarR
      refine Finset.sum_congr rfl fun j _ => ?_
      exact norm_ind_sub _ _
    -- the Abel bound of the fixed level character sum    -- the Abel bound of the fixed level character sum, uniformly over prefixes
    have hM : ∀ k, (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) ≤ k → k ≤ (min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) →
        ‖∑ j ∈ Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) k, ((Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) / Real.log Y *
        Task308.roughIndicator j p3 : ℝ) : ℂ) * χ (j : ZMod q)‖ ≤
          4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))) := by
      intro k hak hkb
      have hkb' : k ≤ b := le_trans hkb (min_le_left _ _)
      have hdbK' : p1 * p2 * p3 * k ≤ K := by
        calc p1 * p2 * p3 * k ≤ p1 * p2 * p3 * b := Nat.mul_le_mul_left _ hkb'
          _ = p1 * p2 * p3 * b := rfl
          _ ≤ K := hdbK
      have hcore := interval_A_le (d := p1 * p2 * p3) (K := K) (z := p3) (a := (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊)) (b := k)
        hε hε8 χ hd1 hY2 hKY hp31 hak ha'1 hdbK' hC0
        (fun a'' b'' ha'' hb'' => hpre p3 a'' b'' hzX ha'' hb'')
      refine le_trans hcore ?_
      have hkR : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb'
      have hL6 : (0 : ℝ) ≤ Real.log (2 * Y) ^ (-(A + 6)) := hL60
      have h2 : C0 * (k : ℝ) ≤ C0 * (b : ℝ) := mul_le_mul_of_nonneg_left hkR hC0
      have h3 : C0 * (k : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) ≤
          C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) :=
        mul_le_mul_of_nonneg_right h2 hL6
      linarith [h3]
    have hmain := abel_Ioc_bound
      (w := fun j : ℕ => (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) then (1:ℂ) else 0))
      (g := fun j : ℕ => ((Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)) / Real.log Y *
        Task308.roughIndicator j p3 : ℝ) : ℂ) * χ (j : ZMod q))
      (a := (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊)) (b := (min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊)) (M := 4 * (C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6))))
      (V := 108) hAB (by positivity)
      (fun j => ind_val _)
      hM hvar
    refine le_trans (le_of_eq ?_) (le_trans hmain ?_)
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ind_mul (upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p2 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ))) (Real.log (p3 : ℝ) / Real.log ((((p1 * p2 * p3 : ℕ) : ℝ)) * (j : ℝ)))) _
    · refine le_of_eq ?_
      rw [show ((108 : ℝ) + 1) = 109 by norm_num]
      ring
  · have hemp : Finset.Ioc (max a ⌊(p1 : ℝ) ^ (1 / upperC4 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) (min b ⌊(p3 : ℝ) ^ (1 / upperC1 ε) / (((p1 * p2 * p3 : ℕ) : ℝ))⌋₊) = ∅ :=
      Finset.Ioc_eq_empty_of_le (le_of_lt hAB)
    rw [hemp]
    simp only [Finset.sum_empty, norm_zero]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
    have hprod : (0 : ℝ) ≤ C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) :=
      mul_nonneg (mul_nonneg hC0 hb0) hL60
    nlinarith [hprod]



private lemma upperKept_fibre_reindex {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q)
    {L K p1 : ℕ} (hp1 : 1 ≤ p1) :
    ∑ m ∈ Finset.Ioc L K,
        (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
          ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
          else 0)
      = χ (p1 : ZMod q) *
          ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
            (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
              then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                (∑ p2 ∈ n.primeFactors.filter
                (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ)),
                ∑ p3 ∈ (n / p2).primeFactors.filter
                  (fun p3 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                    (p3 : ℝ) < (p2 : ℝ)),
                  if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                    (Real.log (p2 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ))) (Real.log (p3 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                  then upperRough (n / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                χ (n : ZMod q)
              else 0) := by
  have hp1pos : 0 < p1 := by omega
  have hsplit : ∀ m : ℕ,
      (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) then
        ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
        else 0)
      = (if p1 ∣ m then
          (if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
            ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0)
          else 0) := by
    intro m
    by_cases h : p1 ∣ m <;>
      by_cases h2 : ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) <;>
      simp [h, h2]
  rw [Finset.sum_congr rfl (fun m _ => hsplit m)]
  rw [Rough514.sum_dvd_reindex hp1 L K
    (fun m => if ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε) then
        ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
        else 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdiv : (p1 * n) / p1 = n := Nat.mul_div_cancel_left n hp1pos
  have hcast : (((p1 * n : ℕ)) : ℝ) = (p1 : ℝ) * (n : ℝ) := by push_cast; ring
  have hchi : χ (((p1 * n : ℕ)) : ZMod q) = χ (p1 : ZMod q) * χ (n : ZMod q) := by
    push_cast
    rw [map_mul]
  have hsum : (∑ p2 ∈ ((p1 * n) / p1).primeFactors.filter
        (fun p2 : ℕ => (((p1 * n : ℕ)) : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        ∑ p3 ∈ (((p1 * n) / p1) / p2).primeFactors.filter
          (fun p3 : ℕ => (((p1 * n : ℕ)) : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
          if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 * n : ℕ)) : ℝ))
              (Real.log (p2 : ℝ) / Real.log (((p1 * n : ℕ)) : ℝ))
              (Real.log (p3 : ℝ) / Real.log (((p1 * n : ℕ)) : ℝ))
            then upperRough (((p1 * n) / p1) / p2 / p3) (p3 : ℝ) else 0)
      = ∑ p2 ∈ n.primeFactors.filter
        (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        ∑ p3 ∈ (n / p2).primeFactors.filter
          (fun p3 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
          if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
              (Real.log (p2 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
              (Real.log (p3 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
            then upperRough (n / p2 / p3) (p3 : ℝ) else 0 := by
    rw [hdiv, hcast]
  rw [hsum, hchi, hcast]
  by_cases hw : (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
  · rw [if_pos hw, if_pos hw]
    ring
  · rw [if_neg hw, if_neg hw]
    ring

/-- The `kept` term reindexed by its outer prime factor, with the recentring factor inside the
triple sum. -/
private lemma upperKept_weighted_reindex {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L K : ℕ} :
    ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                (∑ p2 ∈ n.primeFactors.filter
                (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ)),
                ∑ p3 ∈ (n / p2).primeFactors.filter
                  (fun p3 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                    (p3 : ℝ) < (p2 : ℝ)),
                  if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                    (Real.log (p2 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ))) (Real.log (p3 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                  then upperRough (n / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                χ (n : ZMod q)
                else 0) := by
  have hper : ∀ m ∈ Finset.Ioc L K,
      ((Real.log (m : ℝ) / Real.log Y * upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := by
    intro m hm
    obtain ⟨hmL, hmK⟩ := Finset.mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hset : m.primeFactors.filter
          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε)
        = ((Finset.Icc 2 K).filter Nat.Prime).filter
            (fun p1 => p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hm0 hpd).trans hmK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    have hinner : upperKept ε (m : ℝ) m =
        ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) else 0) := by
      unfold upperKept
      rw [hset, Finset.sum_filter]
    rw [hinner, Finset.mul_sum]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    by_cases h : (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  calc ∑ m ∈ Finset.Ioc L K,
        ((Real.log (m : ℝ) / Real.log Y * upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ Finset.Ioc L K, ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
            then ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
            else 0) := Finset.sum_congr rfl hper
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ∑ m ∈ Finset.Ioc L K,
            (if (p1 ∣ m ∧ ((m : ℝ) ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < (m : ℝ) ^ upperC4 ε))
              then ((Real.log (m : ℝ) / Real.log Y *
          (∑ p2 ∈ (m / p1).primeFactors.filter
            (fun p2 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2).primeFactors.filter
              (fun p3 : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
                  (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ))
                then upperRough (m / p1 / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) * χ (m : ZMod q)
              else 0) := Finset.sum_comm
    _ = ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          χ (p1 : ZMod q) *
            ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
              (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
                then ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                (∑ p2 ∈ n.primeFactors.filter
                (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ)),
                ∑ p3 ∈ (n / p2).primeFactors.filter
                  (fun p3 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                    (p3 : ℝ) < (p2 : ℝ)),
                  if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                    (Real.log (p2 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ))) (Real.log (p3 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                  then upperRough (n / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                χ (n : ZMod q)
                else 0) := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        exact upperKept_fibre_reindex (Y := Y) χ
          (le_trans (by norm_num) (Finset.mem_filter.mp hp1).2.two_le)


private lemma kept_inner_peel {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L' K' p1 : ℕ}
    (hp1 : 1 ≤ p1) :
    ∑ n ∈ Finset.Ioc L' K',
        (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            (∑ p2 ∈ n.primeFactors.filter
              (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                (p2 : ℝ) < (p1 : ℝ)),
              (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0)) : ℝ) : ℂ) *
            χ (n : ZMod q)
          else 0)
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then
            χ (p2 : ZMod q) *
              ∑ k ∈ Finset.Ioc (L' / p2) (K' / p2),
                (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                    (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
                  then ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                    (∑ p3 ∈ (k).primeFactors.filter
              (fun p3 : ℕ => ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))) (Real.log (p3 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))))
                then upperRough ((k) / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                    χ (k : ZMod q)
                  else 0)
            else 0) := by
  have hone : ∀ n ∈ Finset.Ioc L' K',
      (∑ p2 ∈ n.primeFactors.filter
        (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)),
        (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0))
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < (p1 : ℝ))) then
            (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0) else 0) := by
    intro n hn
    obtain ⟨hnL, hnK⟩ := Finset.mem_Ioc.mp hn
    have hn0 : 0 < n := by omega
    have hset : n.primeFactors.filter
          (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))
        = ((Finset.Icc 2 K').filter Nat.Prime).filter
            (fun p2 => p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ))) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hn0 hpd).trans hnK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    rw [hset, Finset.sum_filter]
  have hper : ∀ n ∈ Finset.Ioc L' K',
      (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          (∑ p2 ∈ n.primeFactors.filter
            (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ)),
            (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0)) : ℝ) : ℂ) *
          χ (n : ZMod q)
        else 0)
      = ∑ p2 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
              p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                (p2 : ℝ) < (p1 : ℝ))) then
            ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
              (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
              χ (n : ZMod q)
            else 0) := by
    intro n hn
    rw [hone n hn]
    by_cases hA : (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε)
    · rw [if_pos hA, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      by_cases hB : (p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < (p1 : ℝ)))
      · rw [if_pos hB, if_pos ⟨hA, hB⟩]
      · rw [if_neg hB, if_neg (fun h => hB h.2)]
        simp
    · rw [if_neg hA]
      refine (Finset.sum_eq_zero fun p2 _ => ?_).symm
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hA h1
  rw [Finset.sum_congr rfl hper, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 hp2 => ?_
  have hp2P : p2.Prime := (Finset.mem_filter.mp hp2).2
  have hp2pos : 0 < p2 := hp2P.pos
  by_cases hlt : (p2 : ℝ) < (p1 : ℝ)
  · rw [if_pos hlt]
    have hsplit : ∀ n : ℕ,
        (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
            p2 ∣ n ∧ (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
              (p2 : ℝ) < (p1 : ℝ))) then
          ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
            (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
            χ (n : ZMod q)
          else 0)
        = (if p2 ∣ n then
            (if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
                (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ))) then
              ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
                (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                χ (n : ZMod q)
              else 0)
            else 0) := by
      intro n
      by_cases h : p2 ∣ n <;>
        by_cases h2 : ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
            (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))) <;>
        simp [h, h2]
    rw [Finset.sum_congr rfl (fun n _ => hsplit n)]
    rw [Rough514.sum_dvd_reindex (le_trans (by norm_num) hp2P.two_le) L' K'
      (fun n => if ((((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) ∧
          (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ))) then
        ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
          (∑ p3 ∈ ((n / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (n : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (n : ℝ))))
                then upperRough (((n / p2)) / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
          χ (n : ZMod q)
        else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv : (p2 * k) / p2 = k := Nat.mul_div_cancel_left k hp2pos
    have hchi : χ (((p2 * k : ℕ)) : ZMod q) = χ (p2 : ZMod q) * χ (k : ZMod q) := by
      push_cast
      rw [map_mul]
    have harg : ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) = ((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ) := by
      push_cast; ring
    have hrough : (∑ p3 ∈ (((p2 * k) / p2)).primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)))) (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ))))
                then upperRough ((((p2 * k) / p2)) / p3) (p3 : ℝ) else 0)
        = (∑ p3 ∈ (k).primeFactors.filter
              (fun p3 : ℕ => ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))))
                  (Real.log (p2 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))) (Real.log (p3 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ))))
                then upperRough ((k) / p3) (p3 : ℝ) else 0) := by
      rw [hdiv, harg]
    have hlogeq : Real.log ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) / Real.log Y =
        Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y := by rw [harg]
    have hcond : ((((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < ((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC4 ε) ∧
          (((p1 : ℝ) * (((p2 * k : ℕ)) : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ)))
        ↔ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
          (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) := by
      rw [harg]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, hlt⟩⟩
    rw [hrough, hlogeq, hchi]
    by_cases hc : ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
        (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      ring
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
      ring
  · rw [if_neg hlt]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg]
    rintro ⟨-, -, -, h4⟩
    exact hlt h4


/-- The first cofactor is never in the page 53 window: the product of three decreasing primes is at
most the cube of the first and `3 c4 ≤ 1`. This is what lets a `kept` fibre whose interval of
cofactors starts at zero be read as the same fibre starting at one. -/
private lemma kept_base_not_in_window {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {p1 p2 p3 : ℕ} (hp1 : 1 ≤ p1) (hp21 : p2 ≤ p1) (hp31 : p3 ≤ p1) :
    ¬ ((p1 : ℝ) < ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * ((1 : ℕ) : ℝ)) ^ upperC4 ε) := by
  have hc4 : 0 < upperC4 ε := upperC4_pos hε8
  have hc4hi : upperC4 ε ≤ 133 / 500 := upperC4_le_133_500 hε hε8
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1
  have hpos : (0 : ℝ) < (p1 : ℝ) := by linarith
  have hprod : ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * ((1 : ℕ) : ℝ)) ≤ (p1 : ℝ) ^ 3 := by
    have h2 : (p2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp21
    have h3 : (p3 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp31
    have h3' : (0 : ℝ) ≤ (p3 : ℝ) := by positivity
    have h4 : (p1 : ℝ) * (p2 : ℝ) ≤ (p1 : ℝ) * (p1 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ (p1 : ℝ) * (p1 : ℝ) * (p1 : ℝ) :=
      mul_le_mul h4 h3 h3' (by positivity)
    calc (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * ((1 : ℕ) : ℝ)
        = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by ring
      _ ≤ (p1 : ℝ) * (p1 : ℝ) * (p1 : ℝ) := h5
      _ = (p1 : ℝ) ^ 3 := by ring
  have h3c4 : 3 * upperC4 ε ≤ 1 := by nlinarith
  have h1 : ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * ((1 : ℕ) : ℝ)) ^ upperC4 ε ≤
      ((p1 : ℝ) ^ 3) ^ upperC4 ε := Real.rpow_le_rpow (by positivity) hprod hc4.le
  have h2 : ((p1 : ℝ) ^ 3) ^ upperC4 ε = (p1 : ℝ) ^ (3 * upperC4 ε) := by
    rw [show ((p1 : ℝ) ^ 3) = (p1 : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
      Real.rpow_mul hpos.le]
  have h3 : (p1 : ℝ) ^ (3 * upperC4 ε) ≤ (p1 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1R h3c4
  have h4 : ((p1 : ℝ) ^ (1 : ℝ)) = (p1 : ℝ) := Real.rpow_one _
  intro hcon
  rw [h2] at h1
  rw [h4] at h3
  linarith

/-- The triple reciprocal sum over a decreasing triple of primes costs three logarithms. -/
private lemma triple_inv_sum_le (K : ℕ) :
    ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0))
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 3 := by
  have hlogK : (0 : ℝ) ≤ Real.log (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hL1 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
  have hinn : ∀ p1 p2 : ℕ,
      (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
        (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0))
      ≤ (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) := by
    intro p1 p2
    have h1 : (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
        (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0))
        ≤ ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
            ((((K / p1) / p2) / p3 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p3 _ => ?_
      by_cases hc : (p3 : ℝ) < (p2 : ℝ)
      · rw [if_pos hc]
      · rw [if_neg hc]
        exact Nat.cast_nonneg _
    have h2 : (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
        ((((K / p1) / p2) / p3 : ℕ) : ℝ))
        ≤ ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
            (((K / p1) / p2 : ℕ) : ℝ) / (p3 : ℝ) := by
      refine Finset.sum_le_sum fun p3 _ => ?_
      exact Nat.cast_div_le (α := ℝ)
    have h3 : (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
        (((K / p1) / p2 : ℕ) : ℝ) / (p3 : ℝ))
        = (((K / p1) / p2 : ℕ) : ℝ) *
            ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime, (1 : ℝ) / (p3 : ℝ) := by
      rw [Finset.mul_sum]
      try refine Finset.sum_congr rfl fun p3 _ => by ring
    have h4 : (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime, (1 : ℝ) / (p3 : ℝ))
        ≤ 1 + Real.log (K : ℝ) := by
      have hsub : (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime ⊆
          (Finset.Icc 2 K).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp hpI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2,
          le_trans hpk (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))⟩, hpP⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
      exact prime_inv_sum_le K
    calc (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
          (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0))
        ≤ ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
            ((((K / p1) / p2) / p3 : ℕ) : ℝ) := h1
      _ ≤ ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
            (((K / p1) / p2 : ℕ) : ℝ) / (p3 : ℝ) := h2
      _ = (((K / p1) / p2 : ℕ) : ℝ) *
            ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime, (1 : ℝ) / (p3 : ℝ) := h3
      _ ≤ (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hmid : ∀ p1 : ℕ,
      (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0))
      ≤ ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := by
    intro p1
    have h1 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0))
        ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) := by
      refine Finset.sum_le_sum fun p2 _ => ?_
      by_cases hc : (p2 : ℝ) < (p1 : ℝ)
      · rw [if_pos hc]
        exact hinn p1 p2
      · rw [if_neg hc]
        positivity
    have h2 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)))
        ≤ ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := by
      have hdrop : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)))
          ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
              ((K / p1 : ℕ) : ℝ) / (p2 : ℝ) * (1 + Real.log (K : ℝ)) := by
        refine Finset.sum_le_sum fun p2 _ => ?_
        have h5 : (((K / p1) / p2 : ℕ) : ℝ) ≤ ((K / p1 : ℕ) : ℝ) / (p2 : ℝ) :=
          Nat.cast_div_le (α := ℝ)
        exact mul_le_mul_of_nonneg_right h5 hL1
      have h6 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          ((K / p1 : ℕ) : ℝ) / (p2 : ℝ) * (1 + Real.log (K : ℝ)))
          = ((K / p1 : ℕ) : ℝ) *
              (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ)) *
                (1 + Real.log (K : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p2 _ => by ring
      have h7 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ))
          ≤ 1 + Real.log (K : ℝ) := by
        have hsub : (Finset.Icc 2 (K / p1)).filter Nat.Prime ⊆
            (Finset.Icc 2 K).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp hpI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2,
            le_trans hpk (Nat.div_le_self _ _)⟩, hpP⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
        exact prime_inv_sum_le K
      calc (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)))
          ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
              ((K / p1 : ℕ) : ℝ) / (p2 : ℝ) * (1 + Real.log (K : ℝ)) := hdrop
        _ = ((K / p1 : ℕ) : ℝ) *
              (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, (1 : ℝ) / (p2 : ℝ)) *
                (1 + Real.log (K : ℝ)) := h6
        _ ≤ ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := by
            have h8 : (0 : ℝ) ≤ ((K / p1 : ℕ) : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 h8) hL1
    calc (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
          (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0))
        ≤ ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (((K / p1) / p2 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) := h1
      _ ≤ ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) := h2
      _ = ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := by ring
  refine le_trans (Finset.sum_le_sum fun p1 _ => hmid p1) ?_
  have h9 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2)
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 * (1 + Real.log (K : ℝ)) := by
    have hdrop : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
        ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2)
        ≤ ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
            (K : ℝ) / (p1 : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun p1 _ => ?_
      have h5 : ((K / p1 : ℕ) : ℝ) ≤ (K : ℝ) / (p1 : ℝ) := Nat.cast_div_le (α := ℝ)
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have h6 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
        (K : ℝ) / (p1 : ℝ) * (1 + Real.log (K : ℝ)) ^ 2)
        = (K : ℝ) * (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ)) *
            (1 + Real.log (K : ℝ)) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => by ring
    have h7 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ)) ≤ 1 + Real.log (K : ℝ) :=
      prime_inv_sum_le K
    calc (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
          ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2)
        ≤ ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
            (K : ℝ) / (p1 : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 := hdrop
      _ = (K : ℝ) * (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 : ℝ) / (p1 : ℝ)) *
            (1 + Real.log (K : ℝ)) ^ 2 := h6
      _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) * (1 + Real.log (K : ℝ)) ^ 2 := by
          have h8 : (0 : ℝ) ≤ (K : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 h8) (by positivity)
      _ = (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 * (1 + Real.log (K : ℝ)) := by ring
  calc (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ((K / p1 : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) ^ 2)
      ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 2 * (1 + Real.log (K : ℝ)) := h9
    _ = (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 3 := by ring

set_option maxHeartbeats 4000000 in
private lemma kept_third_peel {ε Y : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) {L' K' p1 p2 : ℕ}
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) :
    ∑ k ∈ Finset.Ioc L' K',
        (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
            (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) then
          ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
            (∑ p3 ∈ k.primeFactors.filter
              (fun p3 : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                (p3 : ℝ) < (p2 : ℝ)),
              if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                then upperRough (k / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
            χ (k : ZMod q)
          else 0)
      = ∑ p3 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p3 : ℝ) < (p2 : ℝ) then
            χ (p3 : ZMod q) *
              ∑ j ∈ Finset.Ioc (L' / p3) (K' / p3),
                (if ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC4 ε ∧
                    ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) then
                  (if upperPrimeCovered ε (Real.log (p1 : ℝ) /
                        Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                      (Real.log (p2 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                      (Real.log (p3 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                    then ((Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
                      upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
                    else 0)
                  else 0)
            else 0) := by
  have hone : ∀ k ∈ Finset.Ioc L' K',
      (∑ p3 ∈ k.primeFactors.filter
        (fun p3 : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
          (p3 : ℝ) < (p2 : ℝ)),
        if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
          then upperRough (k / p3) (p3 : ℝ) else 0)
      = ∑ p3 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if (p3 ∣ k ∧ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) then
            (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
              then upperRough (k / p3) (p3 : ℝ) else 0) else 0) := by
    intro k hk
    obtain ⟨hkL, hkK⟩ := Finset.mem_Ioc.mp hk
    have hk0 : 0 < k := by omega
    have hset : k.primeFactors.filter
          (fun p3 : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
            (p3 : ℝ) < (p2 : ℝ))
        = ((Finset.Icc 2 K').filter Nat.Prime).filter
            (fun p3 => p3 ∣ k ∧ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := by
      ext p3
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hpd, -⟩, hW⟩
        exact ⟨⟨⟨hpp.two_le, (Nat.le_of_dvd hk0 hpd).trans hkK⟩, hpp⟩, hpd, hW⟩
      · rintro ⟨⟨⟨h2p, hpK⟩, hpp⟩, hpd, hW⟩
        exact ⟨⟨hpp, hpd, by omega⟩, hW⟩
    rw [hset, Finset.sum_filter]
  have hper : ∀ k ∈ Finset.Ioc L' K',
      (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
            (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) then
        ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
          (∑ p3 ∈ k.primeFactors.filter
            (fun p3 : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
              (p3 : ℝ) < (p2 : ℝ)),
            if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
              then upperRough (k / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
          χ (k : ZMod q)
        else 0)
      = ∑ p3 ∈ (Finset.Icc 2 K').filter Nat.Prime,
          (if p3 ∣ k then
            (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) then
              (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                then ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                  upperRough (k / p3) (p3 : ℝ) : ℝ) : ℂ) * χ (k : ZMod q)
                else 0)
            else 0)
          else 0) := by
    intro k hk
    rw [hone k hk]
    by_cases hW : ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
            (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
            (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ))
    · rw [if_pos hW, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p3 _ => ?_
      by_cases hd : p3 ∣ k
      · rw [if_pos hd]
        by_cases hB : ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))
        · have hc1 : (p3 ∣ k ∧ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := ⟨hd, hB⟩
          have hc2 : ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := ⟨hW.1, hW.2.1, hW.2.2, hB.1, hB.2⟩
          rw [if_pos hc1, if_pos hc2]
          by_cases hcov : upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
          · rw [if_pos hcov, if_pos hcov]
            push_cast
            ring
          · rw [if_neg hcov, if_neg hcov]
            push_cast
            ring
        · have hc1 : ¬ (p3 ∣ k ∧ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := fun h => hB h.2
          have hc2 : ¬ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := fun h => hB h.2.2.2
          rw [if_neg hc1, if_neg hc2]
          push_cast
          ring
      · have hc1 : ¬ (p3 ∣ k ∧ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := fun h => hd h.1
        rw [if_neg hd, if_neg hc1]
        push_cast
        ring
    · rw [if_neg hW]
      refine (Finset.sum_eq_zero fun p3 _ => ?_).symm
      by_cases hd : p3 ∣ k
      · rw [if_pos hd]
        have hc2 : ¬ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) :=
          fun h => hW ⟨h.1, h.2.1, h.2.2.1⟩
        rw [if_neg hc2]
      · rw [if_neg hd]
  rw [Finset.sum_congr rfl hper, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p3 hp3 => ?_
  have hp3P : p3.Prime := (Finset.mem_filter.mp hp3).2
  have hp3one : 1 ≤ p3 := le_trans (by norm_num) hp3P.two_le
  have hp3pos : 0 < p3 := hp3P.pos
  by_cases hlt : (p3 : ℝ) < (p2 : ℝ)
  · rw [if_pos hlt]
    rw [Rough514.sum_dvd_reindex hp3one L' K'
      (fun k => if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) then
        (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                  (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
          then ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
            upperRough (k / p3) (p3 : ℝ) : ℝ) : ℂ) * χ (k : ZMod q)
          else 0)
        else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv : (p3 * j) / p3 = j := Nat.mul_div_cancel_left j hp3pos
    have harg : ((p1 : ℝ) * (p2 : ℝ)) * (((p3 * j : ℕ)) : ℝ) =
        (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ) := by
      push_cast
      ring
    have hchi : χ (((p3 * j : ℕ)) : ZMod q) = χ (p3 : ZMod q) * χ (j : ZMod q) := by
      push_cast
      rw [map_mul]
    rw [hdiv, harg, hchi]
    set D : ℝ := (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ) with hD
    have hcovD : upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log D)
        (Real.log (p2 : ℝ) / Real.log D) (Real.log (p3 : ℝ) / Real.log D)
        ↔ upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log D)
          (Real.log (p2 : ℝ) / Real.log D) (Real.log (p3 : ℝ) / Real.log D) := Iff.rfl
    by_cases hc3 : (D ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < D ^ upperC4 ε ∧
      D ^ upperC1 ε ≤ (p3 : ℝ))
    · have hL : (D ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < D ^ upperC4 ε ∧
          D ^ upperC1 ε ≤ (p2 : ℝ) ∧ (D ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) :=
        ⟨hc3.1, hc3.2.1, le_trans hc3.2.2 (le_of_lt hlt), hc3.2.2, hlt⟩
      rw [if_pos hL, if_pos hc3]
      by_cases hcov : upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log D)
          (Real.log (p2 : ℝ) / Real.log D) (Real.log (p3 : ℝ) / Real.log D)
      · rw [if_pos hcov, if_pos hcov]
        push_cast
        ring
      · rw [if_neg hcov, if_neg hcov]
        push_cast
        ring
    · have hL : ¬ (D ^ upperC1 ε ≤ (p1 : ℝ) ∧ (p1 : ℝ) < D ^ upperC4 ε ∧
          D ^ upperC1 ε ≤ (p2 : ℝ) ∧ (D ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) :=
        fun h => hc3 ⟨h.1, h.2.1, h.2.2.2.1⟩
      rw [if_neg hL, if_neg hc3]
      push_cast
      ring
  · rw [if_neg hlt]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hd : p3 ∣ k
    · rw [if_pos hd]
      have hc2 : ¬ ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ))) := fun h => hlt h.2.2.2.2
      rw [if_neg hc2]
    · rw [if_neg hd]


/-- A sum over the cofactors starting at zero is the sum starting at one, once the cofactor one does
not contribute. -/
private lemma sum_Ioc_zero_eq_one {b : ℕ} {f : ℕ → ℂ} (h1 : f 1 = 0) :
    ∑ j ∈ Finset.Ioc 0 b, f j = ∑ j ∈ Finset.Ioc 1 b, f j := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · rw [hb]
    simp
  · refine (Finset.sum_subset (s₁ := Finset.Ioc 1 b) (s₂ := Finset.Ioc 0 b) ?_ ?_).symm
    · intro x hx
      exact Finset.mem_Ioc.mpr
        ⟨lt_trans Nat.zero_lt_one (Finset.mem_Ioc.mp hx).1, (Finset.mem_Ioc.mp hx).2⟩
    · intro x hx hxs
      have hx1 : x = 1 := by
        have h1' : 0 < x := (Finset.mem_Ioc.mp hx).1
        have h2' : ¬ (1 < x) := fun h =>
          hxs (Finset.mem_Ioc.mpr ⟨h, (Finset.mem_Ioc.mp hx).2⟩)
        omega
      subst hx1
      exact h1

/-- A sum whose summand vanishes throughout has norm zero. -/
private lemma norm_sum_eq_zero_of_forall {s : Finset ℕ} {f : ℕ → ℂ}
    (h : ∀ x ∈ s, f x = 0) : ‖∑ x ∈ s, f x‖ = 0 := by
  rw [Finset.sum_eq_zero h, norm_zero]

/-- A cofactor of a `kept` triple window is large: the recentred product `p1 p2 p3 j` exceeds `Y`. -/
private lemma kept_cofactor_gt {Y : ℝ} {L p1 p2 p3 j b : ℕ} (hp1 : p1.Prime)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hLf : ⌊Y⌋₊ ≤ L)
    (hj : j ∈ Finset.Ioc (((L / p1) / p2) / p3) b) :
    (Y : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ) := by
  have h3 : L < p1 * (p2 * (p3 * j)) := by
    have h4 : (L / p1 / p2) / p3 + 1 ≤ j := (Finset.mem_Ioc.mp hj).1
    have h6 : L / p1 / p2 < p3 * (L / p1 / p2 / p3 + 1) := by
      have h7 : p3 * (L / p1 / p2 / p3) + (L / p1 / p2) % p3 = L / p1 / p2 :=
        Nat.div_add_mod _ _
      have h8 : (L / p1 / p2) % p3 < p3 := Nat.mod_lt _ hp3.pos
      have h9 : p3 * (L / p1 / p2 / p3 + 1) = p3 * (L / p1 / p2 / p3) + p3 := by ring
      omega
    have h10 : L / p1 / p2 < p3 * j := by
      have h5 : p3 * (L / p1 / p2 / p3 + 1) ≤ p3 * j := Nat.mul_le_mul_left _ h4
      omega
    have h12 : L / p1 < p2 * (L / p1 / p2 + 1) := by
      have h13 : p2 * (L / p1 / p2) + (L / p1) % p2 = L / p1 := Nat.div_add_mod _ _
      have h14 : (L / p1) % p2 < p2 := Nat.mod_lt _ hp2.pos
      have h15 : p2 * (L / p1 / p2 + 1) = p2 * (L / p1 / p2) + p2 := by ring
      omega
    have h16 : L / p1 < p2 * (p3 * j) := by
      have h11 : p2 * (L / p1 / p2 + 1) ≤ p2 * (p3 * j) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h18 : L < p1 * (L / p1 + 1) := by
      have h19 : p1 * (L / p1) + L % p1 = L := Nat.div_add_mod _ _
      have h20 : L % p1 < p1 := Nat.mod_lt _ hp1.pos
      have h21 : p1 * (L / p1 + 1) = p1 * (L / p1) + p1 := by ring
      omega
    have h17 : p1 * (L / p1 + 1) ≤ p1 * (p2 * (p3 * j)) := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_lt_of_le h18 h17
  have h22 : ((p1 * (p2 * (p3 * j)) : ℕ) : ℝ) = (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ) := by
    push_cast
    ring
  have h24 : (L : ℝ) < ((p1 * (p2 * (p3 * j)) : ℕ) : ℝ) := by exact_mod_cast h3
  rw [h22] at h24
  have h2 : (⌊Y⌋₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLf
  have h25 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
  have h26 : (L : ℝ) + 1 ≤ (((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ) := by
    have h27 : ((L + 1 : ℕ) : ℝ) ≤ ((p1 * (p2 * (p3 * j)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h3
    rw [h22] at h27
    push_cast at h27
    linarith
  linarith [h24, h26, h2, h25]

set_option maxHeartbeats 200000000 in
/-- The `kept` term of the self scaled upper coefficient at a fixed scale. The `p1` peel is
`upperKept_weighted_reindex`, the `p2` peel `kept_inner_peel`, the `p3` peel `kept_third_peel`. After
the three peels one fibre is one triple of primes, on which the covering indicator is constant and
the sifted level is the third prime itself, so the Abel bound `kept_fibre_le` of the fixed level rough
character sum applies with no ladder decomposition. The three reciprocal sums over the decreasing
primes cost three logarithms, which the `A + 6` shift absorbs. -/
private lemma upperKept_self_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, C ≤ Y → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log Y ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ L K : ℕ, 1 ≤ L → (L : ℝ) ≤ Y → ⌊Y⌋₊ ≤ L → (K : ℝ) ≤ 2 * Y →
        ‖∑ m ∈ Finset.Ioc L K,
          ((Real.log (m : ℝ) / Real.log Y * upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
          C * Y * Real.log Y ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0pos, hC0⟩ :=
    Rough514.rough_character_interval (c := upperC1 ε / 2) (A := A + 6)
      (by linarith [upperC1_pos hε8]) (by linarith)
  refine ⟨max (23544 * C0) 4, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  intro Y hY q hq hqA χ hχ L K hL hLY hLf hKY
  have hCl : (max (23544 * C0) 4 : ℝ) ≤ Y := hY
  have hC4 : (4 : ℝ) ≤ Y := le_trans (le_max_right _ _) hCl
  have hY2 : 2 ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hC0Y : C0 ≤ 2 * Y := by
    have h1 : (0 : ℝ) ≤ C0 := hC0pos.le
    have h2 : C0 ≤ 23544 * C0 := by nlinarith
    have h3 : 23544 * C0 ≤ max (23544 * C0) 4 := le_max_left _ _
    linarith
  have hlogY1 : (1 : ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hc1 : 0 < upperC1 ε := upperC1_pos hε8
  have hc1le : upperC1 ε ≤ 1 := upperC1_le_one hε
  have hX : (2 * Y) ^ (upperC1 ε / 2) ≤ Y ^ upperC1 ε := level_ge hc1 hY2
  set z : ℕ := ⌈(2 * Y) ^ (upperC1 ε / 2)⌉₊ with hzdef
  set Pmax : ℕ := ⌈(K : ℝ) ^ upperC1 ε⌉₊ with hPdef
  have hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (z : ℝ) := Nat.le_ceil _
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (2 * Y) ^ (upperC1 ε / 2) := by
      have h2 : (1 : ℝ) ≤ 2 * Y := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (upperC1 ε / 2) := (Real.one_rpow _).symm
        _ ≤ (2 * Y) ^ (upperC1 ε / 2) := Real.rpow_le_rpow (by norm_num) h2 (by positivity)
    have h2 : (1 : ℝ) ≤ (z : ℝ) := by
      rw [hzdef]
      exact le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hlogX : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hqA' : (q : ℝ) ≤ Real.log (2 * Y) ^ (A + 6) := by
    have h1 : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
    have h3 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ (A + 6) := by
      have h4 : Real.log Y ^ A ≤ Real.log (2 * Y) ^ A :=
        Real.rpow_le_rpow hlogY.le h1 hA.le
      have h5 : Real.log (2 * Y) ^ A ≤ Real.log (2 * Y) ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    linarith
  have hpre : ∀ (ζ a b : ℕ), (2 * Y) ^ (upperC1 ε / 2) ≤ (ζ : ℝ) → 1 ≤ a → (b : ℝ) ≤ 2 * Y →
      ‖∑ n ∈ Finset.Ioc a b, ((Task308.roughIndicator n ζ : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C0 * (b : ℝ) * Real.log (2 * Y) ^ (-(A + 6)) := by
    intro ζ a b hζ ha hb
    exact hC0 (2 * Y) hC0Y q hq hqA' χ hχ ζ hζ a b ha hb
  -- the three logarithms that the two reciprocal sums cost
  have hlogK0 : (0 : ℝ) ≤ Real.log (K : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log Y := by
    have h1 : Real.log (K : ℝ) ≤ Real.log (2 * Y) := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hpos) hKY
    have h2 : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h3 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      linarith
    linarith
  have hlogP0 : (0 : ℝ) ≤ Real.log (Pmax : ℝ) := by
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hlogP : Real.log (Pmax : ℝ) ≤ 2 * Real.log Y := by
    have hKc1 : (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) := by
      rcases Nat.lt_or_ge K 2 with h | h
      · interval_cases K
        · rw [Nat.cast_zero, Real.zero_rpow hc1.ne']
        · rw [Nat.cast_one, Real.one_rpow]
      · have h2 : (1 : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) h)
        calc (K : ℝ) ^ upperC1 ε ≤ (K : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2 hc1le
          _ = (K : ℝ) := Real.rpow_one _
    have h1 : (Pmax : ℝ) ≤ (K : ℝ) := by
      rw [hPdef]
      have h2 : ⌈(K : ℝ) ^ upperC1 ε⌉₊ ≤ K := Nat.ceil_le.mpr hKc1
      exact_mod_cast h2
    rcases Nat.eq_zero_or_pos Pmax with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · exact le_trans (Real.log_le_log (by exact_mod_cast hpos) h1) hlogK
  rw [upperKept_weighted_reindex (Y := Y) χ]
  refine le_trans (norm_sum_le _ _) ?_
  have hinner : ∀ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime,
      ‖χ (p1 : ZMod q) *
        ∑ n ∈ Finset.Ioc (L / p1) (K / p1),
          (if (((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
              (p1 : ℝ) < ((p1 : ℝ) * (n : ℝ)) ^ upperC4 ε) then
            ((Real.log ((p1 : ℝ) * (n : ℝ)) / Real.log Y *
              (∑ p2 ∈ n.primeFactors.filter
                (fun p2 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
                  (p2 : ℝ) < (p1 : ℝ)),
                ∑ p3 ∈ (n / p2).primeFactors.filter
                  (fun p3 : ℕ => ((p1 : ℝ) * (n : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                    (p3 : ℝ) < (p2 : ℝ)),
                  if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                    (Real.log (p2 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ))) (Real.log (p3 : ℝ) / Real.log ((p1 : ℝ) * (n : ℝ)))
                  then upperRough (n / p2 / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
              χ (n : ZMod q)
          else 0)‖ ≤ 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)) := by
    intro p1 hp1mem
    obtain ⟨hp1K, hp1P⟩ := Finset.mem_filter.mp hp1mem
    have hp1 : p1.Prime := hp1P
    have hp1one : 1 ≤ p1 := le_trans (by norm_num) hp1.two_le
    refine le_trans (norm_mul_le _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (p1 : ZMod q))
      (norm_nonneg _)) ?_
    rw [one_mul]
    rw [kept_inner_peel (Y := Y) (L' := L / p1) (K' := K / p1) χ hp1one]
    refine le_trans (norm_sum_le _ _) ?_
    have hper : ∀ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
        ‖(if (p2 : ℝ) < (p1 : ℝ) then
            χ (p2 : ZMod q) *
              ∑ k ∈ Finset.Ioc ((L / p1) / p2) ((K / p1) / p2),
                (if ((((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                    (p1 : ℝ) < (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC4 ε ∧
                    (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p2 : ℝ)) then
                  ((Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) / Real.log Y *
                    (∑ p3 ∈ k.primeFactors.filter
                      (fun p3 : ℕ => (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ) ∧
                        (p3 : ℝ) < (p2 : ℝ)),
                      if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                          (Real.log (p2 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                          (Real.log (p3 : ℝ) / Real.log (((p1 : ℝ) * (p2 : ℝ)) * (k : ℝ)))
                        then upperRough (k / p3) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                    χ (k : ZMod q)
                  else 0)
            else 0)‖ ≤ 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)) := by
      intro p2 hp2mem
      obtain ⟨hp2K, hp2P⟩ := Finset.mem_filter.mp hp2mem
      have hp2one : 1 ≤ p2 := le_trans (by norm_num) hp2P.two_le
      by_cases hlt21 : (p2 : ℝ) < (p1 : ℝ)
      · rw [if_pos hlt21, if_pos hlt21]
        refine le_trans (norm_mul_le _ _) ?_
        refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (p2 : ZMod q))
          (norm_nonneg _)) ?_
        rw [one_mul]
        rw [kept_third_peel (Y := Y) (L' := (L / p1) / p2) (K' := (K / p1) / p2) χ hp1one hp2one]
        refine le_trans (norm_sum_le _ _) ?_
        have hper3 : ∀ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
            ‖(if (p3 : ℝ) < (p2 : ℝ) then
                χ (p3 : ZMod q) *
                  ∑ j ∈ Finset.Ioc (((L / p1) / p2) / p3) (((K / p1) / p2) / p3),
                    (if (((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC1 ε ≤ (p1 : ℝ) ∧
                          (p1 : ℝ) < ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC4 ε ∧
                          ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC1 ε ≤ (p3 : ℝ)) then
                      (if upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                          (Real.log (p2 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                          (Real.log (p3 : ℝ) / Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)))
                        then ((Real.log ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) / Real.log Y *
                          upperRough j (p3 : ℝ) : ℝ) : ℂ) * χ (j : ZMod q)
                        else 0)
                      else 0)
              else 0)‖ ≤ 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)) := by
          intro p3 hp3mem
          obtain ⟨hp3K, hp3P⟩ := Finset.mem_filter.mp hp3mem
          have hp3one : 1 ≤ p3 := le_trans (by norm_num) hp3P.two_le
          have hle21 : p2 ≤ p1 := by exact_mod_cast le_of_lt hlt21
          by_cases hlt32 : (p3 : ℝ) < (p2 : ℝ)
          · rw [if_pos hlt32, if_pos hlt32]
            have hle31 : p3 ≤ p1 := by exact_mod_cast le_of_lt (lt_trans hlt32 hlt21)
            have hcastprod : (((p1 * p2 * p3 : ℕ)) : ℝ) =
                (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
              push_cast
              ring
            refine le_trans (norm_mul_le _ _) ?_
            refine le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one
              χ (p3 : ZMod q)) (norm_nonneg _)) ?_
            rw [one_mul]
            have hdbK : p1 * p2 * p3 * (((K / p1) / p2) / p3) ≤ K := by
              have h2 : p3 * (((K / p1) / p2) / p3) ≤ (K / p1) / p2 := Nat.mul_div_le _ _
              have h3 : p2 * (p3 * (((K / p1) / p2) / p3)) ≤ K / p1 :=
                le_trans (Nat.mul_le_mul_left _ h2) (Nat.mul_div_le _ _)
              have h4 : p1 * (p2 * (p3 * (((K / p1) / p2) / p3))) ≤ K :=
                le_trans (Nat.mul_le_mul_left _ h3) (Nat.mul_div_le _ _)
              calc p1 * p2 * p3 * (((K / p1) / p2) / p3)
                  = p1 * (p2 * (p3 * (((K / p1) / p2) / p3))) := by ring
                _ ≤ K := h4
            by_cases hab : (((L / p1) / p2) / p3) ≤ (((K / p1) / p2) / p3)
            · by_cases hzX : (2 * Y) ^ (upperC1 ε / 2) ≤ (p3 : ℝ)
              · by_cases ha1 : 1 ≤ ((L / p1) / p2) / p3
                · rw [← hcastprod]
                  refine le_trans (kept_fibre_le (K := K) (a := ((L / p1) / p2) / p3)
                    (b := ((K / p1) / p2) / p3) hε hε8 χ hp1 hp2P hp3P
                    (by exact_mod_cast hlt32) (by exact_mod_cast hlt21) hab ha1 hdbK hY2 hKY hzX hC0pos.le
                    hpre) ?_
                  exact le_of_eq (by ring)
                · have ha0 : ((L / p1) / p2) / p3 = 0 := by
                    by_contra hne
                    exact ha1 (Nat.pos_of_ne_zero hne)
                  rw [ha0]
                  rw [sum_Ioc_zero_eq_one (b := ((K / p1) / p2) / p3)]
                  · by_cases hb0 : ((K / p1) / p2) / p3 = 0
                    · rw [hb0, Finset.Ioc_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty,
                        norm_zero]
                      positivity
                    · have hb1 : 1 ≤ ((K / p1) / p2) / p3 := Nat.one_le_iff_ne_zero.mpr hb0
                      rw [← hcastprod]
                      refine le_trans (kept_fibre_le (K := K) (a := 1)
                        (b := ((K / p1) / p2) / p3) hε hε8 χ hp1 hp2P hp3P
                        (by exact_mod_cast hlt32) (by exact_mod_cast hlt21) hb1 (le_refl 1) hdbK hY2 hKY hzX hC0pos.le
                        hpre) ?_
                      exact le_of_eq (by ring)
                  · rw [if_neg]
                    exact fun hcon => kept_base_not_in_window hε hε8 hp1one hle21 hle31 hcon.2.1
              · refine le_trans (le_of_eq ?_) (mul_nonneg (by positivity) (Nat.cast_nonneg _))
                rw [norm_sum_eq_zero_of_forall]
                intro j hj
                rw [if_neg]
                intro hcon
                have hjY := kept_cofactor_gt hp1 hp2P hp3P hLf hj
                have hlev : (Y : ℝ) ^ upperC1 ε < ((((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ)) * (j : ℝ)) ^ upperC1 ε :=
                  Real.rpow_lt_rpow (by linarith) hjY (upperC1_pos hε8)
                have hYc : (2 * Y) ^ (upperC1 ε / 2) ≤ (Y : ℝ) ^ upperC1 ε :=
                  level_ge (upperC1_pos hε8) hY2
                linarith [hcon.2.2, hYc, hlev, not_le.mp hzX]
            · rw [Finset.Ioc_eq_empty_of_le (le_of_lt (not_le.mp hab)), Finset.sum_empty, norm_zero]
              exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
          · rw [if_neg hlt32, if_neg hlt32, norm_zero]
            exact mul_nonneg (by positivity) (by positivity)
        have hstep3 : (∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime, 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)))
            = 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime, ((if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          try refine Finset.sum_congr rfl fun p3 _ => by ring
        exact le_trans (Finset.sum_le_sum hper3) (le_of_eq hstep3)
      · rw [if_neg hlt21, if_neg hlt21, norm_zero]
        exact mul_nonneg (by positivity) (by positivity)
    have hstep2 : (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)))
        = 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime, ((if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)) := by
      rw [Finset.mul_sum]
      try refine Finset.sum_congr rfl fun p2 _ => by ring
    exact le_trans (Finset.sum_le_sum hper) (le_of_eq hstep2)
  have hstep1 : (∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)))
      = 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0)) := by
    rw [Finset.mul_sum]
    try refine Finset.sum_congr rfl fun p1 _ => by ring
  refine le_trans (Finset.sum_le_sum hinner) ?_
  rw [hstep1]
  have h2 : (1 + Real.log (K : ℝ)) ≤ 3 * Real.log Y := by linarith
  have hp3 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
  have hcube : (1 + Real.log (K : ℝ)) ^ 3 ≤ 27 * (Real.log Y * Real.log Y * Real.log Y) := by
    have h5 : (1 + Real.log (K : ℝ)) ^ 3 ≤ (3 * Real.log Y) ^ 3 :=
      pow_le_pow_left₀ hp3 h2 3
    calc (1 + Real.log (K : ℝ)) ^ 3 ≤ (3 * Real.log Y) ^ 3 := h5
      _ = 27 * (Real.log Y * Real.log Y * Real.log Y) := by ring
  have hlogXge : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY0 (by linarith)
  have hLXle : Real.log (2 * Y) ^ (-(A + 6)) ≤ Real.log Y ^ (-(A + 6)) :=
    Real.rpow_le_rpow_of_nonpos hlogY hlogXge (by linarith)
  have hcube' : Real.log Y * Real.log Y * Real.log Y = Real.log Y ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hcomb : Real.log Y ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ) = Real.log Y ^ (-(A + 3)) := by
    rw [← Real.rpow_add hlogY]
    congr 1
    ring
  have hlA3 : Real.log Y ^ (-(A + 3)) ≤ Real.log Y ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlogY1 (by linarith)
  have hpw : Real.log (2 * Y) ^ (-(A + 6)) * (Real.log Y * Real.log Y * Real.log Y) ≤ Real.log Y ^ (-A) := by
    rw [hcube']
    calc Real.log (2 * Y) ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ)
        ≤ Real.log Y ^ (-(A + 6)) * Real.log Y ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_right hLXle (by positivity)
      _ = Real.log Y ^ (-(A + 3)) := hcomb
      _ ≤ Real.log Y ^ (-A) := hlA3
  have hYnn : (0 : ℝ) ≤ Y := hY0.le
  calc 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ∑ p1 ∈ (Finset.Icc 2 K).filter Nat.Prime, (∑ p2 ∈ (Finset.Icc 2 (K / p1)).filter Nat.Prime,
            (if (p2 : ℝ) < (p1 : ℝ) then
              ∑ p3 ∈ (Finset.Icc 2 ((K / p1) / p2)).filter Nat.Prime,
                (if (p3 : ℝ) < (p2 : ℝ) then ((((K / p1) / p2) / p3 : ℕ) : ℝ) else 0)
              else 0))
      ≤ 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((K : ℝ) * (1 + Real.log (K : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (triple_inv_sum_le K) (by positivity)
    _ ≤ 436 * C0 * Real.log (2 * Y) ^ (-(A + 6)) * ((2 * Y) * (27 * (Real.log Y * Real.log Y * Real.log Y))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hKY hcube (by positivity) (by linarith)
    _ = 23544 * C0 * (Y * (Real.log (2 * Y) ^ (-(A + 6)) * (Real.log Y * Real.log Y * Real.log Y))) := by ring
    _ ≤ 23544 * C0 * (Y * Real.log Y ^ (-A)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hpw (by positivity)
    _ = 23544 * C0 * Y * Real.log Y ^ (-A) := by ring
    _ ≤ 23544 * C0 * Y * Real.log Y ^ (-A) := by
        have h1 : (23544 : ℝ) * C0 ≤ 23544 * C0 := by nlinarith [hC0pos.le]
        have h2 : (0 : ℝ) ≤ Y * Real.log Y ^ (-A) :=
          mul_nonneg hY0.le (Real.rpow_nonneg hlogY.le _)
        calc 23544 * C0 * Y * Real.log Y ^ (-A) = (23544 * C0) * (Y * Real.log Y ^ (-A)) := by ring
          _ ≤ (23544 * C0) * (Y * Real.log Y ^ (-A)) := mul_le_mul_of_nonneg_right h1 h2
          _ = 23544 * C0 * Y * Real.log Y ^ (-A) := by ring
    _ ≤ max (23544 * C0) 4 * Y * Real.log Y ^ (-A) := by
        have h4 : 23544 * C0 ≤ max (23544 * C0) 4 := le_max_left _ _
        have h6 : (0 : ℝ) ≤ Y * Real.log Y ^ (-A) :=
          mul_nonneg hY0.le (Real.rpow_nonneg hlogY.le _)
        calc 23544 * C0 * Y * Real.log Y ^ (-A) = (23544 * C0) * (Y * Real.log Y ^ (-A)) := by ring
          _ ≤ max (23544 * C0) 4 * (Y * Real.log Y ^ (-A)) := mul_le_mul_of_nonneg_right h4 h6
          _ = max (23544 * C0) 4 * Y * Real.log Y ^ (-A) := by ring

/-! ### The four terms of the identity, one at a time -/

set_option maxHeartbeats 4000000 in
/-- PROVED HELPER, transplanted verbatim from
`LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution`:  the `g` term of the identity. The first term of the page 53 raw weight, the sifted
indicator at the level `m ^ c4`, taken with the recentring factor `log m / log Y`, against a
non-principal character over the truncated right interval, is bounded by
`C x^(11/20+eps) (log x)^(-A)` with a constant depending only on `A`. This is one summand of the
target's sum, so it is strictly easier than the target; it is the term the prime numbers fall into,
and it is the place where the sifted count has to be distributed over the residue classes.
Non-vacuity: at `t = 0` the index set is empty and the sum is zero. -/
private theorem leaf_g_term_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperG ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have hcc : 0 < upperC1 ε := upperC1_pos hε8
  have hcc1 : upperC1 ε ≤ 1 := upperC1_le_one hε
  obtain ⟨C1, hC1pos, hrest⟩ :=
    self_rough_rest_bound (cc := upperC1 ε) hcc hcc1 (A := A + 4) (by linarith)
  obtain ⟨C2, hC2⟩ := Prime514.nonprincipal_prime_short hε hε8 A hA
  set beta : ℝ := (20 / 11 : ℝ) ^ ((A + 4) / 4) with hbetadef
  have hbeta1 : 1 ≤ beta := Real.one_le_rpow (by norm_num) (by linarith)
  have hbeta_ge : (20 / 11 : ℝ) ≤ beta := by
    have h1 : (1 : ℝ) ≤ (A + 4) / 4 := by linarith
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20 / 11) h1
    rwa [Real.rpow_one] at h2
  have hbeta0 : 0 < beta := lt_of_lt_of_le (by norm_num) hbeta_ge
  let P : ℝ := max C1 C2
  let Q : ℝ := max (Real.exp beta) 4
  let R2 : ℝ := max P Q
  let G2 : ℝ := max R2 (C1 ^ 2)
  let S : ℝ := 16 * C1 * (((11 / 20 : ℝ) ^ (A + 3))⁻¹) + 4 * C2
  let T : ℝ := max G2 S
  let Cc : ℝ := max T 1
  refine ⟨Cc, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hC1x : C1 ≤ x := by
    have a : C1 ≤ P := le_max_left _ _
    have b : P ≤ R2 := le_max_left _ _
    have c : R2 ≤ G2 := le_max_left _ _
    have d : G2 ≤ T := le_max_left _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans (le_trans a b) c) d) e) hx
  have hC2x : C2 ≤ x := by
    have a : C2 ≤ P := le_max_right _ _
    have b : P ≤ R2 := le_max_left _ _
    have c : R2 ≤ G2 := le_max_left _ _
    have d : G2 ≤ T := le_max_left _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans (le_trans a b) c) d) e) hx
  have hexpx : Real.exp beta ≤ x := by
    have a : Real.exp beta ≤ Q := le_max_left _ _
    have b : Q ≤ R2 := le_max_right _ _
    have c : R2 ≤ G2 := le_max_left _ _
    have d : G2 ≤ T := le_max_left _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans (le_trans a b) c) d) e) hx
  have h4x : (4 : ℝ) ≤ x := by
    have a : (4 : ℝ) ≤ Q := le_max_right _ _
    have b : Q ≤ R2 := le_max_right _ _
    have c : R2 ≤ G2 := le_max_left _ _
    have d : G2 ≤ T := le_max_left _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans (le_trans (le_trans (le_trans a b) c) d) e) hx
  have hCsq : C1 ^ 2 ≤ x := by
    have c : C1 ^ 2 ≤ G2 := le_max_right _ _
    have d : G2 ≤ T := le_max_left _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans (le_trans c d) e) hx
  have hSx : S ≤ x := by
    have d : S ≤ T := le_max_right _ _
    have e : T ≤ Cc := le_max_left _ _
    exact le_trans (le_trans d e) hx
  have h1x : (1 : ℝ) ≤ x := by
    have e : (1 : ℝ) ≤ Cc := le_max_right _ _
    exact le_trans e hx
  have hCc1 : (1 : ℝ) ≤ Cc := le_max_right _ _
  have hCc0 : (0 : ℝ) ≤ Cc := le_trans zero_le_one hCc1
  have hx0 : (0 : ℝ) < x := by linarith
  have hbeta_lx : beta ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hexpx
  have hlx1 : 1 ≤ Real.log x := le_trans hbeta1 hbeta_lx
  have hlx0 : 0 < Real.log x := by linarith
  have hlx_ge : (20 / 11 : ℝ) ≤ Real.log x := le_trans hbeta_ge hbeta_lx
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ Y := by rw [hYdef]; exact upper_Y_ge_two hε h4x
  have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := by
    rw [hYdef]; exact Real.log_rpow hx0 _
  have hlogY0 : 0 < Real.log Y := by rw [hlogY]; nlinarith
  set X : ℝ := 2 * Y with hXdef
  have hX0 : 0 < X := by rw [hXdef]; linarith
  have hYX : Y ≤ X := by rw [hXdef]; linarith
  have hlogXge : (11 / 20) * Real.log x ≤ Real.log X := by
    rw [hXdef, Real.log_mul (by norm_num) hY0.ne', hlogY]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hlogX0 : 0 < Real.log X := by linarith
  have hlogX1 : 1 ≤ Real.log X := by nlinarith
  have hR0 : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlx0.le _
  have hLX0 : (0 : ℝ) ≤ Real.log X ^ (-(A + 4)) := Real.rpow_nonneg hlogX0.le _
  -- the threshold also passes the scale `X`
  have hX1 : C1 ≤ X := by
    rcases le_or_gt (1 : ℝ) C1 with hC1ge | hC1lt
    · have hlogC1 : 0 ≤ Real.log C1 := Real.log_nonneg hC1ge
      have hlogx : 2 * Real.log C1 ≤ Real.log x := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < C1 ^ 2) hCsq
        rwa [Real.log_pow] at h
      have hlogYle : Real.log C1 ≤ Real.log Y := by rw [hlogY]; nlinarith
      exact le_trans (Real.log_le_log_iff hC1pos hY0 |>.mp hlogYle) hYX
    · exact le_trans hC1lt.le (by linarith)
  -- the modulus bound at the scale `X`
  have hqX : (q : ℝ) ≤ Real.log X ^ (A + 4) := by
    have hb1 : (0 : ℝ) < (11 / 20) * Real.log x := by positivity
    have hstep : Real.log x ^ A ≤ ((11 / 20) * Real.log x) ^ (A + 4) := by
      have hbase : (20 / 11 : ℝ) ^ (A / 4) ≤ (11 / 20) * Real.log x := by
        have e : (20 / 11 : ℝ) ^ (A / 4) = beta / (20 / 11) := by
          rw [hbetadef, show (A + 4) / 4 = A / 4 + 1 by ring, Real.rpow_add (by norm_num),
            Real.rpow_one]
          ring
        rw [e, div_le_iff₀ (by norm_num : (0 : ℝ) < 20 / 11)]
        nlinarith
      have h4 : (20 / 11 : ℝ) ^ A ≤ ((11 / 20) * Real.log x) ^ (4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 4 by norm_num)
        rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20 / 11), show A / 4 * 4 = A by ring]
          at h
      calc Real.log x ^ A = ((11 / 20) * Real.log x) ^ A * (20 / 11 : ℝ) ^ A := by
            rw [← Real.mul_rpow hb1.le (by norm_num : (0 : ℝ) ≤ 20 / 11)]
            congr 1
            ring
        _ ≤ ((11 / 20) * Real.log x) ^ A * ((11 / 20) * Real.log x) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ((11 / 20) * Real.log x) ^ (A + 4) := by
            rw [← Real.rpow_add hb1]
    calc (q : ℝ) ≤ Real.log x ^ A := hqA
      _ ≤ ((11 / 20) * Real.log x) ^ (A + 4) := hstep
      _ ≤ Real.log X ^ (A + 4) := Real.rpow_le_rpow (by positivity) hlogXge (by linarith)
  -- the integer scale
  have hL1 : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ Y)
  set L : ℕ := ⌊Y⌋₊ with hLdef
  set B : ℕ := ⌊2 * Y⌋₊ with hBdef
  set K : ℕ := min B ⌊t⌋₊ with hKdef
  have hYB : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ = Finset.Ioc L B := by
    rw [← hYdef, hLdef, hBdef]
  have hS : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc L K := by
    have h := filter_rightInterval (t := t) (A := L) (B := B) hL1
    rw [rightInterval, hYB]
    simpa [hKdef] using h
  rcases Nat.lt_or_ge L K with hLK | hLK
  · have hLpos : 1 ≤ L := hL1
    have hK1 : 1 ≤ K := le_trans hL1 hLK.le
    have hLY : (L : ℝ) ≤ Y := by rw [hLdef]; exact Nat.floor_le (by linarith)
    have hKB : K ≤ B := by rw [hKdef]; exact min_le_left _ _
    have hKY : (K : ℝ) ≤ 2 * Y := by
      rw [hKdef]
      exact le_trans (by exact_mod_cast min_le_left B ⌊t⌋₊) (Nat.floor_le (by linarith))
    have hKx : (K : ℝ) ≤ X := by rw [hXdef]; linarith
    -- the prime term on a prefix
    have hprime : ∀ k : ℕ, L ≤ k → k ≤ K →
        ‖∑ m ∈ Finset.Ioc L k, ((primeWeight m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
          C2 * Y * Real.log x ^ (-A) := by
      intro k hLk hkK
      have hkB : k ≤ B := le_trans hkK hKB
      have hkt : (k : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
        rw [← hYdef]
        exact le_trans (by exact_mod_cast hkB) (Nat.floor_le (by linarith))
      have hkeq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ (k : ℝ)) =
          Finset.Ioc L k := by
        have h := filter_rightInterval (t := (k : ℝ)) (A := L) (B := B) hL1
        rw [rightInterval, hYB]
        simpa [Nat.floor_natCast, min_eq_right hkB] using h
      have hmain2 := hC2 x hC2x q hq hqA χ hχ (k : ℝ) hkt
      rwa [hkeq] at hmain2
    -- the prefix bound for the self scaled rough sum
    have hprefix : ∀ k : ℕ, L ≤ k → k ≤ K →
        ‖∑ m ∈ Finset.Ioc L k, ((upperRough m ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) *
            χ (m : ZMod q)‖ ≤
          C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log K) +
            C2 * Y * Real.log x ^ (-A) := by
      intro k hLk hkK
      have hkY : (k : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hkK) hKY
      have hk1 : 1 ≤ k := le_trans hLpos hLk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hkK' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hsplit := self_rough_sum_split (cc := upperC1 ε) hcc hcc1 (χ := χ) (Y := Y)
        (L := L) (k := k) hLY le_rfl hkY hLpos
      rw [hsplit]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ (hprime k hLk hkK))
      refine le_trans (hrest X hX1 q hq hqX χ hχ Y hXdef hY2 L k hLY le_rfl hkY) ?_
      have hlk : Real.log (k : ℝ) ≤ Real.log (K : ℝ) :=
        Real.log_le_log hk0 hkK'
      have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have h1 : C1 * (k : ℝ) ≤ C1 * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hkK' hC1pos.le
      have h2 : C1 * (k : ℝ) * Real.log X ^ (-(A + 4)) ≤
          C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) :=
        mul_le_mul_of_nonneg_right h1 hLX0
      have h3 : (1 + Real.log (k : ℝ)) ≤ (1 + Real.log (K : ℝ)) := by linarith
      have h4 : (0 : ℝ) ≤ 1 + Real.log (k : ℝ) := by linarith
      exact mul_le_mul h2 h3 h4 (by positivity)
    -- partial summation against the recentring factor
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hlogK0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
    have hM0 : 0 ≤ C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log K) +
        C2 * Y * Real.log x ^ (-A) := by
      have h1 : (0 : ℝ) ≤ C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log K) := by positivity
      have h2 : (0 : ℝ) ≤ C2 * Y * Real.log x ^ (-A) := by
        rcases le_or_gt 0 C2 with h | h
        · exact mul_nonneg (mul_nonneg h hY0.le) hR0
        · have h3 := hC2 x hC2x q hq hqA χ hχ (0 : ℝ) (by linarith)
          have h4 : (0 : ℝ) ≤ Y * Real.log x ^ (-A) := mul_nonneg hY0.le hR0
          nlinarith [norm_nonneg (∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => (m : ℝ) ≤ (0 : ℝ)),
            ((primeWeight m : ℝ) : ℂ) * χ (m : ZMod q))]
      linarith
    have hginc : ∀ m ∈ Finset.Ioc L (K - 1),
        Real.log (m : ℝ) / Real.log Y ≤ Real.log ((m + 1 : ℕ) : ℝ) / Real.log Y := by
      intro m hm
      obtain ⟨hm1, -⟩ := Finset.mem_Ioc.mp hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have hmono : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        push_cast
        exact Real.log_le_log hm0 (by linarith)
      exact div_le_div_of_nonneg_right hmono hlogY0.le
    have habel := sum_mono_mul_le_of_prefix
      (f := fun m : ℕ => ((upperRough m ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q))
      (g := fun m : ℕ => Real.log (m : ℝ) / Real.log Y) (A := L) (B := K) hLK.le
      (M := C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log K) +
        C2 * Y * Real.log x ^ (-A)) hM0 ?_ ?_ hginc hprefix
    · rw [hS]
      have hpt : ∀ m : ℕ, ((Real.log (m : ℝ) / Real.log Y * upperG ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q) =
          ((Real.log (m : ℝ) / Real.log Y : ℝ) : ℂ) *
            (((upperRough m ((m : ℝ) ^ upperC1 ε) : ℝ) : ℂ) * χ (m : ZMod q)) := by
        intro m
        rw [show upperG ε (m : ℝ) m = upperRough m ((m : ℝ) ^ upperC1 ε) from rfl]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun m _ => hpt m)]
      set M : ℝ := C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log K) +
        C2 * Y * Real.log x ^ (-A) with hMdef
      -- the factor at the top
      have hwK : Real.log (K : ℝ) / Real.log Y ≤ 2 := by
        rw [div_le_iff₀ hlogY0]
        have h1 : Real.log (K : ℝ) ≤ Real.log (2 * Y) :=
          Real.log_le_log (by exact_mod_cast hK1) hKY
        have h2 : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
          Real.log_mul (by norm_num) hY0.ne'
        have h3 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
        nlinarith
      have hM0' : (0 : ℝ) ≤ M := by rw [hMdef]; exact hM0
      have hs1 : 2 * (Real.log (K : ℝ) / Real.log Y) * M ≤ 4 * M := by nlinarith [hwK, hM0']
      have hlogKle : Real.log (K : ℝ) ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast hK1) hKx
      have h1log : 1 + Real.log (K : ℝ) ≤ 2 * Real.log X := by linarith
      have hs2a : C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) * (1 + Real.log (K : ℝ)) ≤
          C1 * (2 * Y) * Real.log X ^ (-(A + 4)) * (2 * Real.log X) := by
        have hK2' : C1 * (K : ℝ) * Real.log X ^ (-(A + 4)) ≤
            C1 * (2 * Y) * Real.log X ^ (-(A + 4)) := by
          have h1 : C1 * (K : ℝ) ≤ C1 * (2 * Y) := mul_le_mul_of_nonneg_left hKY hC1pos.le
          exact mul_le_mul_of_nonneg_right h1 hLX0
        have h19 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by linarith
        exact mul_le_mul hK2' h1log h19 (by positivity)
      have hs2 : M ≤ C1 * (2 * Y) * Real.log X ^ (-(A + 4)) * (2 * Real.log X) +
          C2 * Y * Real.log x ^ (-A) := by rw [hMdef]; linarith
      have hs3 : C1 * (2 * Y) * Real.log X ^ (-(A + 4)) * (2 * Real.log X) =
          4 * C1 * Y * (Real.log X ^ (-(A + 4)) * Real.log X) := by ring
      have hs4 : Real.log X ^ (-(A + 4)) * Real.log X = Real.log X ^ (-(A + 3)) := by
        nth_rewrite 2 [show Real.log X = Real.log X ^ (1 : ℝ) from (Real.rpow_one _).symm]
        rw [← Real.rpow_add hlogX0]
        congr 1
        ring
      have hs5 : Real.log X ^ (-(A + 3)) ≤
          (((11 / 20 : ℝ) ^ (A + 3))⁻¹) * Real.log x ^ (-A) :=
        log_scale_transfer hA hlx1 hlogXge
      have hs6 : 4 * C1 * Y * Real.log X ^ (-(A + 3)) ≤
          4 * C1 * Y * ((((11 / 20 : ℝ) ^ (A + 3))⁻¹) * Real.log x ^ (-A)) := by
        exact mul_le_mul_of_nonneg_left hs5 (by positivity : (0 : ℝ) ≤ 4 * C1 * Y)
      have hs7 : 4 * (4 * C1 * Y * ((((11 / 20 : ℝ) ^ (A + 3))⁻¹) * Real.log x ^ (-A)) +
          C2 * Y * Real.log x ^ (-A)) =
          (16 * C1 * (((11 / 20 : ℝ) ^ (A + 3))⁻¹) + 4 * C2) * (Y * Real.log x ^ (-A)) := by ring
      have hs8 : (16 * C1 * (((11 / 20 : ℝ) ^ (A + 3))⁻¹) + 4 * C2) ≤ Cc := by
        have a : S ≤ T := le_max_right _ _
        have b : T ≤ Cc := le_max_left _ _
        exact le_trans a b
      have hs9 : (16 * C1 * (((11 / 20 : ℝ) ^ (A + 3))⁻¹) + 4 * C2) * (Y * Real.log x ^ (-A)) ≤
          Cc * (Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hs8 (mul_nonneg hY0.le hR0)
      have hs10 : Cc * (Y * Real.log x ^ (-A)) = Cc * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        rw [← hYdef]; ring
      refine le_trans habel ?_
      calc 2 * (Real.log (K : ℝ) / Real.log Y) * M ≤ 4 * M := hs1
        _ ≤ 4 * (C1 * (2 * Y) * Real.log X ^ (-(A + 4)) * (2 * Real.log X) +
              C2 * Y * Real.log x ^ (-A)) := by linarith [hs2]
        _ = 4 * (4 * C1 * Y * (Real.log X ^ (-(A + 4)) * Real.log X) +
              C2 * Y * Real.log x ^ (-A)) := by rw [hs3]
        _ = 4 * (4 * C1 * Y * Real.log X ^ (-(A + 3)) +
              C2 * Y * Real.log x ^ (-A)) := by rw [hs4]
        _ ≤ 4 * (4 * C1 * Y * ((((11 / 20 : ℝ) ^ (A + 3))⁻¹) * Real.log x ^ (-A)) +
              C2 * Y * Real.log x ^ (-A)) := by linarith [hs6]
        _ = (16 * C1 * (((11 / 20 : ℝ) ^ (A + 3))⁻¹) + 4 * C2) * (Y * Real.log x ^ (-A)) := hs7
        _ ≤ Cc * (Y * Real.log x ^ (-A)) := hs9
        _ = Cc * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hs10
    · have h1 : 1 ≤ L + 1 := by omega
      have h2 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) hlogY0.le
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hK1)) hlogY0.le
  · rw [hS, Finset.Ioc_eq_empty_of_le hLK, Finset.sum_empty, norm_zero]
    refine mul_nonneg (mul_nonneg hCc0 (Real.rpow_nonneg hx0.le _)) ?_
    exact Real.rpow_nonneg hlx0.le _

/-- PROVED HELPER, transplanted verbatim from
`LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution`:  the `h` term of the identity. The second term of the page 53 raw weight, the sum over one
prime factor at a level between `m ^ c1` and `m ^ c4` of the sifted indicator of the cofactor,
again with the recentring factor and against a non-principal character over the truncated right
interval, is bounded by `C x^(11/20+eps) (log x)^(-A)` with a constant depending only on `A`.
One summand of the target's sum and strictly easier than the target. Non-vacuity: at `t = 0` the
index set is empty and the sum is zero. -/
private theorem leaf_h_term_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperH ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨CH, hCHpos, hCH⟩ := upperH_self_bound hε hε8 (A + 1) (by linarith)
  set b : ℝ := 11 / 20 + ε with hbdef
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hb1 : b ≤ 1 := by rw [hbdef]; linarith
  refine ⟨max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
    (CH * (20 / 11 : ℝ) ^ (A + 1))) 4, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  -- the threshold reaches every part of the constant
  have hexpb : Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hbase_le : max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr hexpb
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hbase_le
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogx_big : (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x := by
    have h1 : (20 / 11 : ℝ) ^ (A + 1) ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_right (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  have hlogCHbase : Real.log CH / b + 1 ≤ Real.log x := by
    have h1 : Real.log CH / b + 1 ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_left (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  set Y : ℝ := x ^ b with hYdef
  have hY0 : (0 : ℝ) < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYdef]; exact Real.one_le_rpow hx1 hb0.le
  have hlogY : Real.log Y = b * Real.log x := by rw [hYdef]; exact Real.log_rpow hx0 _
  have hlogY0 : 0 < Real.log Y := by rw [hlogY]; nlinarith
  have hCHY : CH ≤ Y := by
    have hdiv : Real.log CH / b ≤ Real.log x - 1 := by linarith
    have h2 : Real.log CH ≤ Real.log x * b := by
      rw [div_le_iff₀ hb0] at hdiv
      nlinarith [hdiv, hb0]
    have h3 : CH = Real.exp (Real.log CH) := (Real.exp_log hCHpos).symm
    have h4 : x ^ b = Real.exp (Real.log x * b) := Real.rpow_def_of_pos hx0 b
    rw [hYdef, h3, h4]
    exact Real.exp_le_exp.mpr h2
  -- the modulus bound at the core's exponent
  have hqY : (q : ℝ) ≤ Real.log Y ^ (A + 1) := by
    have hbm : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm (by linarith)
    have hbx : (b * (20 / 11 : ℝ)) ^ (A + 1) =
        b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := Real.mul_rpow hb0.le (by norm_num)
    have hone' : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      rw [← hbx]; exact hone
    have hA0 : (0 : ℝ) ≤ Real.log x ^ A := Real.rpow_nonneg hlogx0.le _
    have hsplit : Real.log x ^ (A + 1) = Real.log x ^ A * Real.log x := by
      rw [show (A + 1 : ℝ) = A + 1 by ring, Real.rpow_add hlogx0, Real.rpow_one]
    have hstep : Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x ^ A * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx_big hA0
    have hkey : Real.log x ^ A ≤ b ^ (A + 1) * Real.log x ^ (A + 1) := by
      rw [hsplit]
      have hbA : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
      calc Real.log x ^ A = 1 * Real.log x ^ A := by ring
        _ ≤ (b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1)) * Real.log x ^ A :=
            mul_le_mul_of_nonneg_right hone' hA0
        _ = b ^ (A + 1) * (Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1)) := by ring
        _ ≤ b ^ (A + 1) * (Real.log x ^ A * Real.log x) :=
            mul_le_mul_of_nonneg_left hstep hbA.le
    rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    linarith
  have hLpos : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY1
  set L : ℕ := ⌊Y⌋₊ with hLdef
  set B : ℕ := ⌊2 * Y⌋₊ with hBdef
  set K : ℕ := min B ⌊t⌋₊ with hKdef
  have hYB : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ = Finset.Ioc L B := by
    rw [← hbdef, ← hYdef, hLdef, hBdef]
  have hS : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc L K := by
    have h := filter_rightInterval (t := t) (A := L) (B := B) hLpos
    rw [rightInterval, hYB]
    simpa [hKdef] using h
  rw [hS]
  rcases Nat.lt_or_ge L K with hLK | hLK
  · have hLY : (L : ℝ) ≤ Y := by rw [hLdef]; exact Nat.floor_le (by linarith)
    have hLf : ⌊Y⌋₊ ≤ L := by rw [hLdef]
    have hKY : (K : ℝ) ≤ 2 * Y := by
      rw [hKdef]
      exact le_trans (by exact_mod_cast min_le_left B ⌊t⌋₊) (Nat.floor_le (by linarith))
    have hcore := hCH Y hCHY q hq hqY χ hχ L K hLpos hLY hLf hKY
    refine le_trans hcore ?_
    -- `log Y` is `b log x` and the exponent shift costs `(20/11)^(A+1)`
    have hpow : Real.log Y ^ (-(A + 1)) = b ^ (-(A + 1)) * Real.log x ^ (-(A + 1)) := by
      rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    have hbm1 : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      have h2 : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm1 (by linarith)
      rwa [Real.mul_rpow hb0.le (by norm_num)] at h2
    have hbp : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
    have hstep : b ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ (A + 1) := by
      rw [Real.rpow_neg hb0.le, inv_eq_one_div, div_le_iff₀ hbp]
      simpa [mul_comm] using hone
    have hlxn : (0 : ℝ) ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlogx0.le _
    have hYnn : (0 : ℝ) ≤ Y := hY0.le
    have hmid : CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) ≤
        CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := by
      have h0 : (0 : ℝ) ≤ CH * Y := mul_nonneg hCHpos.le hYnn
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep hlxn) h0
    have hexp2 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
    have htail : Y * Real.log x ^ (-(A + 1)) ≤ Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hexp2 hYnn
    have hfin : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) ≤
        max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := by
      have hC : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 ≤ x := hx
      have h1 : CH * (20 / 11 : ℝ) ^ (A + 1) ≤
          max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ Y * Real.log x ^ (-A) :=
        mul_nonneg hYnn (Real.rpow_nonneg hlogx0.le _)
      have heq : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1)))
          = (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1))) := by ring
      have heq2 : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A)
          = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) := by ring
      rw [heq, heq2]
      calc (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1)))
          ≤ (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
              (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_right h1 h2
    calc CH * Y * Real.log Y ^ (-(A + 1))
        = CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) := by rw [hpow]
      _ ≤ CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := hmid
      _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := hfin
      _ = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          rw [← hbdef, hYdef]
  · rw [Finset.Ioc_eq_empty_of_le hLK, Finset.sum_empty, norm_zero]
    have h1 : (0 : ℝ) ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
        (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
      have h2 : (0 : ℝ) < Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) :=
        Real.exp_pos _
      exact le_trans (le_trans h2.le (le_max_left _ _)) (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by positivity
    exact mul_nonneg (mul_nonneg h1 h3) (Real.rpow_nonneg hlogx0.le _)

/-- PROVED HELPER, transplanted verbatim from
`LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution`:  the `j` term of the identity. The third term of the page 53 raw weight, the sum over two
decreasing prime factors at levels between `m ^ c1` and `m ^ c4` of the sifted indicator of the
cofactor, with the recentring factor and against a non-principal character over the truncated right
interval, is bounded by `C x^(11/20+eps) (log x)^(-A)` with a constant depending only on `A`. One
summand of the target's sum and strictly easier than the target. Non-vacuity: at `t = 0` the index
set is empty and the sum is zero. -/
private theorem leaf_j_term_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperJ ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨CH, hCHpos, hCH⟩ := upperJ_self_bound hε hε8 (A + 1) (by linarith)
  set b : ℝ := 11 / 20 + ε with hbdef
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hb1 : b ≤ 1 := by rw [hbdef]; linarith
  refine ⟨max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
    (CH * (20 / 11 : ℝ) ^ (A + 1))) 4, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  -- the threshold reaches every part of the constant
  have hexpb : Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hbase_le : max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr hexpb
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hbase_le
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogx_big : (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x := by
    have h1 : (20 / 11 : ℝ) ^ (A + 1) ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_right (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  have hlogCHbase : Real.log CH / b + 1 ≤ Real.log x := by
    have h1 : Real.log CH / b + 1 ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_left (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  set Y : ℝ := x ^ b with hYdef
  have hY0 : (0 : ℝ) < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYdef]; exact Real.one_le_rpow hx1 hb0.le
  have hlogY : Real.log Y = b * Real.log x := by rw [hYdef]; exact Real.log_rpow hx0 _
  have hlogY0 : 0 < Real.log Y := by rw [hlogY]; nlinarith
  have hCHY : CH ≤ Y := by
    have hdiv : Real.log CH / b ≤ Real.log x - 1 := by linarith
    have h2 : Real.log CH ≤ Real.log x * b := by
      rw [div_le_iff₀ hb0] at hdiv
      nlinarith [hdiv, hb0]
    have h3 : CH = Real.exp (Real.log CH) := (Real.exp_log hCHpos).symm
    have h4 : x ^ b = Real.exp (Real.log x * b) := Real.rpow_def_of_pos hx0 b
    rw [hYdef, h3, h4]
    exact Real.exp_le_exp.mpr h2
  -- the modulus bound at the core's exponent
  have hqY : (q : ℝ) ≤ Real.log Y ^ (A + 1) := by
    have hbm : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm (by linarith)
    have hbx : (b * (20 / 11 : ℝ)) ^ (A + 1) =
        b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := Real.mul_rpow hb0.le (by norm_num)
    have hone' : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      rw [← hbx]; exact hone
    have hA0 : (0 : ℝ) ≤ Real.log x ^ A := Real.rpow_nonneg hlogx0.le _
    have hsplit : Real.log x ^ (A + 1) = Real.log x ^ A * Real.log x := by
      rw [show (A + 1 : ℝ) = A + 1 by ring, Real.rpow_add hlogx0, Real.rpow_one]
    have hstep : Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x ^ A * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx_big hA0
    have hkey : Real.log x ^ A ≤ b ^ (A + 1) * Real.log x ^ (A + 1) := by
      rw [hsplit]
      have hbA : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
      calc Real.log x ^ A = 1 * Real.log x ^ A := by ring
        _ ≤ (b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1)) * Real.log x ^ A :=
            mul_le_mul_of_nonneg_right hone' hA0
        _ = b ^ (A + 1) * (Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1)) := by ring
        _ ≤ b ^ (A + 1) * (Real.log x ^ A * Real.log x) :=
            mul_le_mul_of_nonneg_left hstep hbA.le
    rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    linarith
  have hLpos : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY1
  set L : ℕ := ⌊Y⌋₊ with hLdef
  set B : ℕ := ⌊2 * Y⌋₊ with hBdef
  set K : ℕ := min B ⌊t⌋₊ with hKdef
  have hYB : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ = Finset.Ioc L B := by
    rw [← hbdef, ← hYdef, hLdef, hBdef]
  have hS : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc L K := by
    have h := filter_rightInterval (t := t) (A := L) (B := B) hLpos
    rw [rightInterval, hYB]
    simpa [hKdef] using h
  rw [hS]
  rcases Nat.lt_or_ge L K with hLK | hLK
  · have hLY : (L : ℝ) ≤ Y := by rw [hLdef]; exact Nat.floor_le (by linarith)
    have hLf : ⌊Y⌋₊ ≤ L := by rw [hLdef]
    have hKY : (K : ℝ) ≤ 2 * Y := by
      rw [hKdef]
      exact le_trans (by exact_mod_cast min_le_left B ⌊t⌋₊) (Nat.floor_le (by linarith))
    have hcore := hCH Y hCHY q hq hqY χ hχ L K hLpos hLY hLf hKY
    refine le_trans hcore ?_
    -- `log Y` is `b log x` and the exponent shift costs `(20/11)^(A+1)`
    have hpow : Real.log Y ^ (-(A + 1)) = b ^ (-(A + 1)) * Real.log x ^ (-(A + 1)) := by
      rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    have hbm1 : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      have h2 : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm1 (by linarith)
      rwa [Real.mul_rpow hb0.le (by norm_num)] at h2
    have hbp : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
    have hstep : b ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ (A + 1) := by
      rw [Real.rpow_neg hb0.le, inv_eq_one_div, div_le_iff₀ hbp]
      simpa [mul_comm] using hone
    have hlxn : (0 : ℝ) ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlogx0.le _
    have hYnn : (0 : ℝ) ≤ Y := hY0.le
    have hmid : CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) ≤
        CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := by
      have h0 : (0 : ℝ) ≤ CH * Y := mul_nonneg hCHpos.le hYnn
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep hlxn) h0
    have hexp2 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
    have htail : Y * Real.log x ^ (-(A + 1)) ≤ Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hexp2 hYnn
    have hfin : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) ≤
        max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := by
      have hC : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 ≤ x := hx
      have h1 : CH * (20 / 11 : ℝ) ^ (A + 1) ≤
          max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ Y * Real.log x ^ (-A) :=
        mul_nonneg hYnn (Real.rpow_nonneg hlogx0.le _)
      have heq : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1)))
          = (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1))) := by ring
      have heq2 : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A)
          = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) := by ring
      rw [heq, heq2]
      calc (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1)))
          ≤ (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
              (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_right h1 h2
    calc CH * Y * Real.log Y ^ (-(A + 1))
        = CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) := by rw [hpow]
      _ ≤ CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := hmid
      _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := hfin
      _ = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          rw [← hbdef, hYdef]
  · rw [Finset.Ioc_eq_empty_of_le hLK, Finset.sum_empty, norm_zero]
    have h1 : (0 : ℝ) ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
        (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
      have h2 : (0 : ℝ) < Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) :=
        Real.exp_pos _
      exact le_trans (le_trans h2.le (le_max_left _ _)) (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by positivity
    exact mul_nonneg (mul_nonneg h1 h3) (Real.rpow_nonneg hlogx0.le _)

/-- PROVED HELPER, transplanted verbatim from
`LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution`:  the kept part of the `k` term of the identity. The fourth term of the page 53 raw weight,
the part of the three prime sum on which the covering lemma applies to an arrangement of the three
exponents, with the recentring factor and against a non-principal character over the truncated
right interval, is bounded by `C x^(11/20+eps) (log x)^(-A)` with a constant depending only on `A`.
One summand of the target's sum and strictly easier than the target: it is at most the `k` term
itself, since the deleted terms are removed rather than added. Non-vacuity: at `t = 0` the index
set is empty and the sum is zero. -/
private theorem leaf_kept_term_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨CH, hCHpos, hCH⟩ := upperKept_self_bound hε hε8 (A + 1) (by linarith)
  set b : ℝ := 11 / 20 + ε with hbdef
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hb1 : b ≤ 1 := by rw [hbdef]; linarith
  refine ⟨max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
    (CH * (20 / 11 : ℝ) ^ (A + 1))) 4, fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  -- the threshold reaches every part of the constant
  have hexpb : Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hbase_le : max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr hexpb
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hbase_le
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogx_big : (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x := by
    have h1 : (20 / 11 : ℝ) ^ (A + 1) ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_right (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  have hlogCHbase : Real.log CH / b + 1 ≤ Real.log x := by
    have h1 : Real.log CH / b + 1 ≤
        max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1 :=
      le_trans (le_max_left (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1)))
        (le_max_left _ 1)
    linarith
  set Y : ℝ := x ^ b with hYdef
  have hY0 : (0 : ℝ) < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYdef]; exact Real.one_le_rpow hx1 hb0.le
  have hlogY : Real.log Y = b * Real.log x := by rw [hYdef]; exact Real.log_rpow hx0 _
  have hlogY0 : 0 < Real.log Y := by rw [hlogY]; nlinarith
  have hCHY : CH ≤ Y := by
    have hdiv : Real.log CH / b ≤ Real.log x - 1 := by linarith
    have h2 : Real.log CH ≤ Real.log x * b := by
      rw [div_le_iff₀ hb0] at hdiv
      nlinarith [hdiv, hb0]
    have h3 : CH = Real.exp (Real.log CH) := (Real.exp_log hCHpos).symm
    have h4 : x ^ b = Real.exp (Real.log x * b) := Real.rpow_def_of_pos hx0 b
    rw [hYdef, h3, h4]
    exact Real.exp_le_exp.mpr h2
  -- the modulus bound at the core's exponent
  have hqY : (q : ℝ) ≤ Real.log Y ^ (A + 1) := by
    have hbm : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm (by linarith)
    have hbx : (b * (20 / 11 : ℝ)) ^ (A + 1) =
        b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := Real.mul_rpow hb0.le (by norm_num)
    have hone' : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      rw [← hbx]; exact hone
    have hA0 : (0 : ℝ) ≤ Real.log x ^ A := Real.rpow_nonneg hlogx0.le _
    have hsplit : Real.log x ^ (A + 1) = Real.log x ^ A * Real.log x := by
      rw [show (A + 1 : ℝ) = A + 1 by ring, Real.rpow_add hlogx0, Real.rpow_one]
    have hstep : Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1) ≤ Real.log x ^ A * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx_big hA0
    have hkey : Real.log x ^ A ≤ b ^ (A + 1) * Real.log x ^ (A + 1) := by
      rw [hsplit]
      have hbA : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
      calc Real.log x ^ A = 1 * Real.log x ^ A := by ring
        _ ≤ (b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1)) * Real.log x ^ A :=
            mul_le_mul_of_nonneg_right hone' hA0
        _ = b ^ (A + 1) * (Real.log x ^ A * (20 / 11 : ℝ) ^ (A + 1)) := by ring
        _ ≤ b ^ (A + 1) * (Real.log x ^ A * Real.log x) :=
            mul_le_mul_of_nonneg_left hstep hbA.le
    rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    linarith
  have hLpos : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY1
  set L : ℕ := ⌊Y⌋₊ with hLdef
  set B : ℕ := ⌊2 * Y⌋₊ with hBdef
  set K : ℕ := min B ⌊t⌋₊ with hKdef
  have hYB : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ = Finset.Ioc L B := by
    rw [← hbdef, ← hYdef, hLdef, hBdef]
  have hS : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc L K := by
    have h := filter_rightInterval (t := t) (A := L) (B := B) hLpos
    rw [rightInterval, hYB]
    simpa [hKdef] using h
  rw [hS]
  rcases Nat.lt_or_ge L K with hLK | hLK
  · have hLY : (L : ℝ) ≤ Y := by rw [hLdef]; exact Nat.floor_le (by linarith)
    have hLf : ⌊Y⌋₊ ≤ L := by rw [hLdef]
    have hKY : (K : ℝ) ≤ 2 * Y := by
      rw [hKdef]
      exact le_trans (by exact_mod_cast min_le_left B ⌊t⌋₊) (Nat.floor_le (by linarith))
    have hcore := hCH Y hCHY q hq hqY χ hχ L K hLpos hLY hLf hKY
    refine le_trans hcore ?_
    -- `log Y` is `b log x` and the exponent shift costs `(20/11)^(A+1)`
    have hpow : Real.log Y ^ (-(A + 1)) = b ^ (-(A + 1)) * Real.log x ^ (-(A + 1)) := by
      rw [hlogY, Real.mul_rpow hb0.le hlogx0.le]
    have hbm1 : (1 : ℝ) ≤ b * (20 / 11 : ℝ) := by rw [hbdef]; nlinarith
    have hone : (1 : ℝ) ≤ b ^ (A + 1) * (20 / 11 : ℝ) ^ (A + 1) := by
      have h2 : (1 : ℝ) ≤ (b * (20 / 11 : ℝ)) ^ (A + 1) := Real.one_le_rpow hbm1 (by linarith)
      rwa [Real.mul_rpow hb0.le (by norm_num)] at h2
    have hbp : (0 : ℝ) < b ^ (A + 1) := Real.rpow_pos_of_pos hb0 _
    have hstep : b ^ (-(A + 1)) ≤ (20 / 11 : ℝ) ^ (A + 1) := by
      rw [Real.rpow_neg hb0.le, inv_eq_one_div, div_le_iff₀ hbp]
      simpa [mul_comm] using hone
    have hlxn : (0 : ℝ) ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlogx0.le _
    have hYnn : (0 : ℝ) ≤ Y := hY0.le
    have hmid : CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) ≤
        CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := by
      have h0 : (0 : ℝ) ≤ CH * Y := mul_nonneg hCHpos.le hYnn
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep hlxn) h0
    have hexp2 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
    have htail : Y * Real.log x ^ (-(A + 1)) ≤ Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hexp2 hYnn
    have hfin : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) ≤
        max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := by
      have hC : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
          (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 ≤ x := hx
      have h1 : CH * (20 / 11 : ℝ) ^ (A + 1) ≤
          max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ Y * Real.log x ^ (-A) :=
        mul_nonneg hYnn (Real.rpow_nonneg hlogx0.le _)
      have heq : CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1)))
          = (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1))) := by ring
      have heq2 : max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A)
          = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) := by ring
      rw [heq, heq2]
      calc (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-(A + 1)))
          ≤ (CH * (20 / 11 : ℝ) ^ (A + 1)) * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
              (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * (Y * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_right h1 h2
    calc CH * Y * Real.log Y ^ (-(A + 1))
        = CH * Y * (b ^ (-(A + 1)) * Real.log x ^ (-(A + 1))) := by rw [hpow]
      _ ≤ CH * Y * ((20 / 11 : ℝ) ^ (A + 1) * Real.log x ^ (-(A + 1))) := hmid
      _ ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * Y * Real.log x ^ (-A) := hfin
      _ = max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
            (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          rw [← hbdef, hYdef]
  · rw [Finset.Ioc_eq_empty_of_le hLK, Finset.sum_empty, norm_zero]
    have h1 : (0 : ℝ) ≤ max (max (Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1))
        (CH * (20 / 11 : ℝ) ^ (A + 1))) 4 := by
      have h2 : (0 : ℝ) < Real.exp (max (max (Real.log CH / b + 1) ((20 / 11 : ℝ) ^ (A + 1))) 1) :=
        Real.exp_pos _
      exact le_trans (le_trans h2.le (le_max_left _ _)) (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by positivity
    exact mul_nonneg (mul_nonneg h1 h3) (Real.rpow_nonneg hlogx0.le _)

/-! ### Assembly -/

/-- The target `upper_self_scaled_nonprincipal_distribution` of
SPLIT_upper_self_scaled_conditions, verbatim, assembled from the four leaves. For each power of the
logarithm the four leaves give four constants; the largest of them raised to at least four serves
as the single constant of the statement, both as the threshold beyond which `x` is passed to the
leaves and as the multiplier of `x^(11/20+eps) (log x)^(-A)`. On the index set the coefficient is
the recentring factor times `g - h + j - kept`, by the four term identity at the level `m`, so the
sum splits into the four sums of the leaves and subadditivity of the norm gives the bound. No step
uses the sealed target. -/
private theorem upper_self_scaled_nonprincipal_distribution_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hb : ∀ x m, b1 x m = if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperRawWeight ε (m : ℝ) m else 0) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b1 x m : ℂ) * χ (m : ZMod q))‖ ≤
              C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cg, hCg⟩ := leaf_g_term_nonprincipal h4 h9 hω hz hε hε8 A hA
  obtain ⟨Ch, hCh⟩ := leaf_h_term_nonprincipal h4 h9 hω hz hε hε8 A hA
  obtain ⟨Cj, hCj⟩ := leaf_j_term_nonprincipal h4 h9 hω hz hε hε8 A hA
  obtain ⟨Ck, hCk⟩ := leaf_kept_term_nonprincipal h4 h9 hω hz hε hε8 A hA
  refine ⟨max (4 * max (max Cg Ch) (max (max Cj Ck) 1)) 4,
    fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hCgK : Cg ≤ max (max Cg Ch) (max (max Cj Ck) 1) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hChK : Ch ≤ max (max Cg Ch) (max (max Cj Ck) 1) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hCjK : Cj ≤ max (max Cg Ch) (max (max Cj Ck) 1) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hCkK : Ck ≤ max (max Cg Ch) (max (max Cj Ck) 1) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hK1 : (1 : ℝ) ≤ max (max Cg Ch) (max (max Cj Ck) 1) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hKM : max (max Cg Ch) (max (max Cj Ck) 1) ≤
      max (4 * max (max Cg Ch) (max (max Cj Ck) 1)) 4 := by
    have h0 : (0 : ℝ) ≤ max (max Cg Ch) (max (max Cj Ck) 1) := le_trans (by norm_num) hK1
    have h4' : max (max Cg Ch) (max (max Cj Ck) 1) ≤
        4 * max (max Cg Ch) (max (max Cj Ck) 1) := by nlinarith
    exact le_trans h4' (le_max_left _ _)
  have hxg : Cg ≤ x := le_trans (le_trans hCgK hKM) hx
  have hxh : Ch ≤ x := le_trans (le_trans hChK hKM) hx
  have hxj : Cj ≤ x := le_trans (le_trans hCjK hKM) hx
  have hxk : Ck ≤ x := le_trans (le_trans hCkK hKM) hx
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL0 : (0 : ℝ) ≤ Real.log x ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hYL : (0 : ℝ) ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0 hL0
  have hY2 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := upper_Y_ge_two hε hx4
  have hpt : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((b1 x m : ℂ) * χ (m : ZMod q)) =
        ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperG ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q) -
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperH ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q) +
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperJ ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q) -
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperKept ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q) := by
    intro m hm
    have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    have hmY : (⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) < m := (Finset.mem_Ioc.mp hmI).1
    have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hmY
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hmpos
    have hraw4 : upperRawWeight ε (m : ℝ) m =
        upperG ε (m : ℝ) m - upperH ε (m : ℝ) m + upperJ ε (m : ℝ) m -
          upperKept ε (m : ℝ) m := by
      rw [upper_raw_eq_rough_add_deleted ε (Y := (m : ℝ)) hm1 m,
        upper_rough_four_term ε (Y := (m : ℝ)) hm1 m]
      unfold upperDeletedSum
      ring
    rw [hb x m, if_pos ⟨hY2, hmI⟩, hraw4]
    exact ofReal_mul_four _ _ _ _ _ _
  have hsum : ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((b1 x m : ℂ) * χ (m : ZMod q)) =
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperG ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperH ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) +
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperJ ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
            upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)) := by
    rw [show ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((b1 x m : ℂ) * χ (m : ZMod q)) =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperG ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q) -
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperH ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q) +
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperJ ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q) -
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q))
      from Finset.sum_congr rfl hpt]
    exact sum_four_sub _ _ _ _ _
  have hG := hCg x hxg q hq hqA χ hχ t ht
  have hH := hCh x hxh q hq hqA χ hχ t ht
  have hJ := hCj x hxj q hq hqA χ hχ t ht
  have hK := hCk x hxk q hq hqA χ hχ t ht
  rw [hsum]
  calc ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperG ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperH ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) +
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperJ ε (m : ℝ) m : ℝ) : ℂ) *
            χ (m : ZMod q)) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
            upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q))‖
      ≤ ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperG ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q)‖ +
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperH ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q)‖ +
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperJ ε (m : ℝ) m : ℝ) : ℂ) *
              χ (m : ZMod q)‖ +
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperKept ε (m : ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ :=
        norm_sub_add_sub_le _ _ _ _
    _ ≤ Cg * x ^ (11 / 20 + ε) * Real.log x ^ (-A) + Ch * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
        Cj * x ^ (11 / 20 + ε) * Real.log x ^ (-A) + Ck * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          linarith [hG, hH, hJ, hK]
    _ = (Cg + Ch + Cj + Ck) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (4 * max (max Cg Ch) (max (max Cj Ck) 1)) *
          (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
          apply mul_le_mul_of_nonneg_right _ hYL
          nlinarith [hCgK, hChK, hCjK, hCkK]
    _ ≤ max (4 * max (max Cg Ch) (max (max Cj Ck) 1)) 4 *
          (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hYL
    _ = max (4 * max (max Cg Ch) (max (max Cj Ck) 1)) 4 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by ring


/-! ## The leaves of this file -/

/-! ### Private helpers for `d512_upper_self_scaled_deleted_repeated_prime_bound` -/

private lemma d512_upperC1_eq (ε : ℝ) : upperC1 ε = 93743 / 750000 - ε := by
  unfold upperC1
  norm_num

private lemma d512_upperC1_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  rw [d512_upperC1_eq]
  have h1 : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have h2 : (0 : ℝ) < 93743 / 750000 := by norm_num
  linarith

private lemma d512_upperC1_ge_ninth {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (1 : ℝ) / 9 ≤ upperC1 ε := by
  rw [d512_upperC1_eq]
  have h1 : (1 : ℝ) / 9 ≤ 93743 / 750000 - 1 / 10 ^ 8 := by norm_num
  linarith

private lemma d512_upperC1_le_eighth {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC1 ε ≤ 1 / 8 := by
  rw [d512_upperC1_eq]
  have h2 : (0 : ℝ) < ε := hε
  linarith

/-- A set of distinct primes, each at least `M ^ c` and each dividing `n ≤ M`, has at most `1 / c`
elements. -/
private lemma d512_card_primeFactors_le_inv {n M : ℕ} (hM : 2 ≤ M) (hnM : n ≤ M) {c : ℝ} (hc : 0 < c)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (hge : ∀ p ∈ s, (M : ℝ) ^ c ≤ (p : ℝ)) :
    (s.card : ℝ) ≤ 1 / c := by
  by_cases hn2 : 2 ≤ n
  · have hpr : ∀ p ∈ s, Prime p := fun p hp =>
      Nat.prime_iff.mp (Nat.mem_primeFactors.mp (hs hp)).1
    have hdvd : ∀ p ∈ s, p ∣ n := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).2.1
    have hprod_dvd : ∏ p ∈ s, p ∣ n := Finset.prod_primes_dvd n hpr hdvd
    have hprod_le : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h := Nat.le_of_dvd (by omega : 0 < n) hprod_dvd
      exact_mod_cast h
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0:ℝ) < (n:ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hp0 : ∀ p ∈ s, (0:ℝ) < (p : ℝ) := by
      intro p hp
      have h2 : 0 < p := by
        have := (Nat.mem_primeFactors.mp (hs hp)).1.two_le
        omega
      exact_mod_cast h2
    have hlow : ∀ p ∈ s, (n : ℝ) ^ c ≤ (p : ℝ) := by
      intro p hp
      calc (n : ℝ) ^ c ≤ (M : ℝ) ^ c :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnM) hc.le
        _ ≤ (p : ℝ) := hge p hp
    have hlogp : ∀ p ∈ s, c * Real.log (n:ℝ) ≤ Real.log (p:ℝ) := by
      intro p hp
      have h1 : Real.log ((n:ℝ)^c) ≤ Real.log (p:ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hn0 c) (hlow p hp)
      rwa [Real.log_rpow hn0] at h1
    have hlogprod : Real.log (∏ p ∈ s, (p:ℝ)) = ∑ p ∈ s, Real.log (p:ℝ) :=
      Real.log_prod (fun p hp => ne_of_gt (hp0 p hp))
    have hcast : (∏ p ∈ s, ((p : ℕ) : ℝ)) = ((∏ p ∈ s, p : ℕ) : ℝ) := by push_cast; ring
    have hprod_le' : (∏ p ∈ s, (p:ℝ)) ≤ (n:ℝ) := by
      rw [hcast]; exact hprod_le
    have hsumge : (s.card : ℝ) * (c * Real.log (n:ℝ)) ≤ ∑ p ∈ s, Real.log (p:ℝ) := by
      have h1 : ∑ p ∈ s, (c * Real.log (n:ℝ)) ≤ ∑ p ∈ s, Real.log (p:ℝ) :=
        Finset.sum_le_sum hlogp
      rwa [Finset.sum_const, nsmul_eq_mul] at h1
    have hpos_prod : (0:ℝ) < ∏ p ∈ s, (p:ℝ) := Finset.prod_pos (fun p hp => hp0 p hp)
    have hupper : ∑ p ∈ s, Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
      rw [← hlogprod]
      exact Real.log_le_log hpos_prod hprod_le'
    have hmain : (s.card : ℝ) * (c * Real.log (n:ℝ)) ≤ Real.log (n:ℝ) := le_trans hsumge hupper
    have hcle : (s.card : ℝ) * c ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have hmul := mul_lt_mul_of_pos_right hcon hlogn
      nlinarith [hmain, hmul]
    rw [le_div_iff₀ hc]
    linarith [hcle]
  · have hs0 : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have hmem : p ∈ n.primeFactors := hs hp
      interval_cases n <;> simp at hmem
    rw [hs0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma d512_upperRough_le_one (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

private lemma d512_four_rpow_ge_two : (2 : ℝ) ≤ (4 : ℝ) ^ (11 / 20 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2:ℝ) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (11 / 20)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h2

private lemma d512_upperK_nonneg (ε Y : ℝ) (m : ℕ) : 0 ≤ upperK ε Y m := by
  unfold upperK
  exact Finset.sum_nonneg (fun p1 _ =>
    Finset.sum_nonneg (fun p2 _ => Finset.sum_nonneg (fun p3 _ => upperRough_nonneg _ _)))

private lemma d512_upperKept_le_upperK (ε Y : ℝ) (m : ℕ) : upperKept ε Y m ≤ upperK ε Y m := by
  unfold upperKept upperK
  exact Finset.sum_le_sum (fun p1 _ => Finset.sum_le_sum (fun p2 _ => Finset.sum_le_sum (fun p3 _ => by
    split_ifs with h
    · exact le_rfl
    · exact upperRough_nonneg _ _)))

private lemma d512_upperKept_nonneg (ε Y : ℝ) (m : ℕ) : 0 ≤ upperKept ε Y m := by
  unfold upperKept
  exact Finset.sum_nonneg (fun p1 _ =>
    Finset.sum_nonneg (fun p2 _ => Finset.sum_nonneg (fun p3 _ => by
      split_ifs with h
      · exact upperRough_nonneg _ _
      · exact le_rfl)))

/-- A sum of `upperRough` over primes of `n` that are all at least `M ^ c`, where `n ≤ M`, has at
most `1 / c` terms. -/
private lemma d512_sum_rough_filter_le {ε : ℝ} (hc : 0 < upperC1 ε) {M : ℕ} (hM : 2 ≤ M) {n : ℕ}
    (hn : n ≤ M) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p ∈ n.primeFactors, P p → (M : ℝ) ^ upperC1 ε ≤ (p : ℝ)) (g : ℕ → ℕ) :
    (∑ p ∈ n.primeFactors.filter P, upperRough (g p) (p : ℝ)) ≤ 1 / upperC1 ε := by
  calc ∑ p ∈ n.primeFactors.filter P, upperRough (g p) (p : ℝ)
      ≤ ∑ p ∈ n.primeFactors.filter P, (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => d512_upperRough_le_one _ _)
    _ = ((n.primeFactors.filter P).card : ℝ) := by simp
    _ ≤ 1 / upperC1 ε :=
        d512_card_primeFactors_le_inv hM hn hc (Finset.filter_subset _ _)
          (fun p hp => hP p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)

set_option maxHeartbeats 1000000 in
/-- The deleted weight at the self scale is a bounded multiple of `(1/c1)^3`. -/
private lemma d512_upperK_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {m : ℕ} (hm : 2 ≤ m) :
    upperK ε (m : ℝ) m ≤ (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
  classical
  have hc : 0 < upperC1 ε := d512_upperC1_pos hε hε8
  have hcn : (0:ℝ) < 1 / upperC1 ε := by positivity
  unfold upperK
  set F1 : Finset ℕ := m.primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε) with hF1
  set F2 : ℕ → Finset ℕ := fun p1 => (m / p1).primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) with hF2
  set F3 : ℕ → ℕ → Finset ℕ := fun p1 p2 => (m / p1 / p2).primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) with hF3
  have h3 : ∀ p1 ∈ F1, ∀ p2 ∈ F2 p1,
      (∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ)) ≤ 1 / upperC1 ε := by
    intro p1 hp1 p2 hp2
    calc (∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ))
        ≤ ∑ p3 ∈ F3 p1 p2, (1:ℝ) := Finset.sum_le_sum (fun p3 _ => d512_upperRough_le_one _ _)
      _ = ((F3 p1 p2).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 / upperC1 ε := by
          rw [hF3]
          exact d512_card_primeFactors_le_inv hm (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
            hc (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.1)
  calc (∑ p1 ∈ F1, ∑ p2 ∈ F2 p1, ∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ))
      ≤ ∑ p1 ∈ F1, ∑ p2 ∈ F2 p1, (1 / upperC1 ε) :=
        Finset.sum_le_sum (fun p1 hp1 => Finset.sum_le_sum (fun p2 hp2 => h3 p1 hp1 p2 hp2))
    _ = ∑ p1 ∈ F1, ((F2 p1).card : ℝ) * (1 / upperC1 ε) := by
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p1 ∈ F1, (1 / upperC1 ε) * (1 / upperC1 ε) := by
        refine Finset.sum_le_sum (fun p1 hp1 => ?_)
        apply mul_le_mul_of_nonneg_right _ hcn.le
        rw [hF2]
        exact d512_card_primeFactors_le_inv hm (Nat.div_le_self _ _) hc (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2.1)
    _ = (F1.card : ℝ) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hF1]
        exact d512_card_primeFactors_le_inv hm (le_refl m) hc (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2.1)

set_option maxHeartbeats 1000000 in
/-- The deleted density weight at the self scale is bounded, P0069 page 53. -/
private lemma d512_priv_weight_bounded {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 4 ≤ x → ∀ m ∈ rightInterval ε x,
      |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
          (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)| ≤ B := by
  have hc : 0 < upperC1 ε := d512_upperC1_pos hε hε8
  have hcn : (0:ℝ) < 1 / upperC1 ε := by positivity
  have hc9 : 1 / 9 ≤ upperC1 ε := d512_upperC1_ge_ninth hε hε8
  have h9 : (1 / upperC1 ε) ≤ 9 := by
    rw [div_le_iff₀ hc]; nlinarith
  have hcube : (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) ≤ 729 := by
    nlinarith [h9, hcn.le, mul_nonneg hcn.le hcn.le]
  refine ⟨1458, by norm_num, fun x hx4 m hm => ?_⟩
  have hY2 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
    have h1 : (4 : ℝ) ^ (11 / 20 : ℝ) ≤ (4:ℝ) ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4 : ℝ) ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow (by norm_num) hx4 (by linarith)
    exact le_trans d512_four_rpow_ge_two (le_trans h1 h2)
  have hY0 : (0:ℝ) < x ^ (11 / 20 + ε) := by linarith
  have hlogY : (0:ℝ) < Real.log (x ^ (11 / 20 + ε)) := Real.log_pos (by linarith)
  have hmem := Finset.mem_Ioc.mp (by simpa [rightInterval] using hm)
  have hm1 : 1 ≤ m := by
    have : (0:ℕ) ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.zero_le _
    omega
  have hm2 : 2 ≤ m := by
    have h2 : 2 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
    omega
  have hmR : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by positivity))
  have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (x ^ (11 / 20 + ε)) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log (2 * x ^ (11 / 20 + ε)) :=
      Real.log_le_log (by exact_mod_cast hm1) hmR
    rw [Real.log_mul (by norm_num) (ne_of_gt hY0)] at h1
    have h2 : Real.log 2 ≤ Real.log (x ^ (11 / 20 + ε)) := Real.log_le_log (by norm_num) hY2
    linarith
  have hratio0 : 0 ≤ Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) hlogY.le
  have hratio2 : Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤ 2 := by
    rw [div_le_iff₀ hlogY]; linarith
  have hKe := d512_upperKept_le_upperK ε (m : ℝ) m
  have hK0 := d512_upperK_nonneg ε (m : ℝ) m
  have hKle := d512_upperK_le hε hε8 hm2
  have hd1 : 0 ≤ upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m := by linarith
  have hd2 : upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m ≤ 729 := by
    have h1 : upperK ε (m : ℝ) m ≤ 729 := le_trans hKle hcube
    have h2 : 0 ≤ upperKept ε (m : ℝ) m := d512_upperKept_nonneg _ _ _
    linarith [h1, hKe, h2]
  have hrat : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))| ≤ 2 := by
    rw [abs_of_nonneg hratio0]; exact hratio2
  have hdabs : |upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m| ≤ 729 := by
    rw [abs_of_nonneg hd1]; exact hd2
  calc |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
        (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)|
      = |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))| *
        |upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m| := abs_mul _ _
    _ ≤ 2 * 729 := mul_le_mul hrat hdabs (abs_nonneg _) (by norm_num)
    _ = 1458 := by norm_num

private lemma d512_two_div_floor_add_one_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 4 / (N : ℝ) ^ c := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hNc0 : (0:ℝ) < (N:ℝ) ^ c := Real.rpow_pos_of_pos hNpos c
  have hNc1 : (1:ℝ) ≤ (N:ℝ) ^ c := Real.one_le_rpow hN1 hc.le
  by_cases h2 : (2:ℝ) ≤ (N:ℝ) ^ c
  · have hPge : (N:ℝ) ^ c / 2 ≤ (⌊(N : ℝ) ^ c⌋₊ : ℝ) := by
      have h1 : (N:ℝ)^c < (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    calc 2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 2 / ((N:ℝ) ^ c / 2) := by
          gcongr
          linarith
      _ = 4 / (N:ℝ) ^ c := by
          field_simp
          ring
  · have hNc2 : (N:ℝ) ^ c ≤ 2 := le_of_lt (lt_of_not_ge h2)
    have hP1 : 1 ≤ ⌊(N : ℝ) ^ c⌋₊ := Nat.le_floor (by exact_mod_cast hNc1)
    have hP1' : (1:ℝ) ≤ (⌊(N : ℝ) ^ c⌋₊ : ℝ) := by exact_mod_cast hP1
    have hleft : 2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hright : (1:ℝ) ≤ 4 / (N:ℝ) ^ c := by
      rw [le_div_iff₀ hNc0]
      linarith
    linarith

set_option maxHeartbeats 2000000 in
private lemma d512_count_repeated_prime_Icc {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
      ≤ 5 * (N : ℝ) ^ (1 - upperC1 ε) := by
  classical
  set c := upperC1 ε with hcdef
  have hc : 0 < c := d512_upperC1_pos hε hε8
  have hc1 : c ≤ 1 := by
    have := d512_upperC1_le_eighth hε hε8; linarith
  set α : ℝ := 1 / c - 2 with hαdef
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    have hge2 : (2:ℝ) ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      have h2 : c ≤ 1/2 := by
        have h := d512_upperC1_le_eighth hε hε8
        rw [← hcdef] at h
        linarith
      linarith
    linarith
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  set P : ℕ := ⌊(N : ℝ) ^ c⌋₊ with hPdef
  have hNc1 : (1:ℝ) ≤ (N : ℝ) ^ c := Real.one_le_rpow hN1 hc.le
  have hP1 : 1 ≤ P := Nat.le_floor (by exact_mod_cast hNc1)
  have hPle : (P : ℝ) ≤ (N : ℝ) ^ c := Nat.floor_le (by positivity)
  have hPN : P ≤ N := by
    have h1 : (N : ℝ) ^ c ≤ (N : ℝ) := by
      calc (N:ℝ)^c ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hc1
        _ = (N:ℝ) := Real.rpow_one _
    exact_mod_cast le_trans hPle h1
  set Kf : ℕ → ℕ := fun p => min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ with hKf
  set g : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ 2 * x.2 with hg
  set pairs : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun p => Finset.Icc 1 (Kf p))
    with hpairs
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun m : ℕ =>
      ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c) with hS
  have hex : ∀ m ∈ S, ∃ p : ℕ, p ∈ m.primeFactors ∧ p ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (p : ℝ) := by
    intro m hm
    rw [hS] at hm
    have hp := (Finset.mem_filter.mp hm).2
    push_neg at hp
    exact hp
  let pw : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, p ∈ m.primeFactors ∧ p ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (p : ℝ)
      then Classical.choose h else 0
  have hpw : ∀ m ∈ S, pw m ∈ m.primeFactors ∧ (pw m) ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (pw m : ℝ) := by
    intro m hm
    have h := hex m hm
    have he : pw m = Classical.choose h := by
      unfold pw
      rw [dif_pos h]
    rw [he]
    exact Classical.choose_spec h
  have hmem : ∀ m ∈ S, ∃ x ∈ pairs, g x = m := by
    intro m hm
    obtain ⟨hp1, hp2, hp3⟩ := hpw m hm
    rw [hS] at hm
    have hmI : m ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hm).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmI).2
    have hpprime : (pw m).Prime := (Nat.mem_primeFactors.mp hp1).1
    have hpdvd : pw m ∣ m := (Nat.mem_primeFactors.mp hp1).2.1
    have hp0 : 0 < pw m := by have := hpprime.two_le; omega
    have hpN : pw m ≤ N := le_trans (Nat.le_of_dvd (by omega) hpdvd) hmN
    have hpge1 : 1 ≤ pw m := by omega
    set k : ℕ := m / (pw m) ^ 2 with hk
    have hkeq : (pw m) ^ 2 * k = m := by rw [hk]; exact Nat.mul_div_cancel' hp2
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hkeq; omega
      · exact h
    have hkN : k ≤ N / (pw m) ^ 2 := by rw [hk]; exact Nat.div_le_div_right hmN
    have hkα : k ≤ ⌊(pw m : ℝ) ^ α⌋₊ := by
      apply Nat.le_floor
      have hpR : (0:ℝ) < (pw m : ℝ) := by exact_mod_cast hp0
      have hmle : (m : ℝ) ≤ (pw m : ℝ) ^ (1 / c) := by
        have h1 : ((m : ℝ) ^ c) ^ (1 / c) ≤ ((pw m : ℝ)) ^ (1 / c) :=
          Real.rpow_le_rpow (by positivity) hp3 (by positivity)
        have h2 : ((m : ℝ) ^ c) ^ (1 / c) = (m : ℝ) := by
          rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (m:ℝ))]
          have h3 : c * (1 / c) = 1 := by field_simp
          rw [h3, Real.rpow_one]
        rwa [h2] at h1
      have hkR : ((k : ℕ) : ℝ) = (m : ℝ) / ((pw m : ℝ)) ^ (2:ℝ) := by
        rw [hk, eq_div_iff (by positivity)]
        have h : ((pw m : ℝ)) ^ 2 * (k:ℝ) = (m:ℝ) := by exact_mod_cast hkeq
        have h2 : ((pw m : ℝ)) ^ (2:ℝ) = ((pw m : ℝ)) ^ 2 := Real.rpow_natCast _ 2
        rw [h2]; linarith [h]
      rw [hkR]
      calc (m : ℝ) / ((pw m : ℝ)) ^ (2:ℝ) ≤ ((pw m : ℝ)) ^ (1 / c) / ((pw m : ℝ)) ^ (2:ℝ) := by
            gcongr
        _ = ((pw m : ℝ)) ^ (1 / c - 2) := by
            rw [Real.rpow_sub hpR]
        _ = ((pw m : ℝ)) ^ α := by rw [hαdef]
    refine ⟨⟨pw m, k⟩, ?_, ?_⟩
    · rw [hpairs]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpge1, hpN⟩, ?_⟩
      rw [hKf]
      exact Finset.mem_Icc.mpr ⟨hk1, le_min hkN hkα⟩
    · rw [hg]
      exact hkeq
  have hcard1 : S.card ≤ pairs.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := pairs) (f := g))
    intro m hm
    obtain ⟨x, hx, hgx⟩ := hmem m hm
    exact Finset.mem_image.mpr ⟨x, hx, hgx⟩
  have hcard2 : (pairs.card : ℝ) = ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) := by
    rw [hpairs, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp [hKf]
  have hpart1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
      ≤ (N:ℝ)^(1-c) := by
    have hsub : (Finset.Icc 1 N).filter (fun p => p ≤ P) ⊆ Finset.Icc 1 P := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
    have hKle : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ) ≤ (p:ℝ)^α := by
      intro p hp
      rw [hKf]
      beta_reduce
      have h1 : ((min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ ((⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (min_le_right (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊)
      exact le_trans h1 (Nat.floor_le (by positivity))
    calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (p:ℝ)^α := Finset.sum_le_sum hKle
      _ ≤ ∑ p ∈ Finset.Icc 1 P, (p:ℝ)^α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Real.rpow_nonneg (by positivity) _)
      _ ≤ ∑ p ∈ Finset.Icc 1 P, (P:ℝ)^α := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hp).2) hα0
      _ = (P:ℝ) * (P:ℝ)^α := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ = (P:ℝ)^(α+1) := by
          have hPpos : (0:ℝ) < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
          rw [Real.rpow_add hPpos, Real.rpow_one]; ring
      _ ≤ ((N:ℝ)^c)^(α+1) := Real.rpow_le_rpow (by positivity) hPle (by linarith)
      _ = (N:ℝ)^(1-c) := by
          rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (N:ℝ))]
          have hexp : c * (α + 1) = 1 - c := by
            rw [hαdef]; field_simp; ring
          rw [hexp]
  have hpart2 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ)
      ≤ 4 * (N:ℝ)^(1-c) := by
    have hKle : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P),
        (Kf p : ℝ) ≤ (N:ℝ) * ((p:ℝ)^2)⁻¹ := by
      intro p hp
      rw [hKf]
      beta_reduce
      have h1 : ((min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (((N / p ^ 2 : ℕ)) : ℝ) :=
        Nat.cast_le.mpr (min_le_left (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊)
      refine le_trans h1 (le_trans Nat.cast_div_le ?_)
      rw [div_eq_mul_inv]
      push_cast
      rfl
    calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (N:ℝ) * ((p:ℝ)^2)⁻¹ :=
          Finset.sum_le_sum hKle
      _ = (N:ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), ((p:ℝ)^2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (N:ℝ) * ∑ p ∈ Finset.Ioo P (N+1), ((p:ℝ)^2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => by positivity)
          intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          have hpN : p ≤ N := (Finset.mem_Icc.mp h1).2
          have hpP : P < p := by omega
          exact Finset.mem_Ioo.mpr ⟨hpP, by omega⟩
      _ ≤ (N:ℝ) * (2 / ((P:ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_Ioo_inv_sq_le (α := ℝ) P (N+1)
      _ ≤ 4 * (N:ℝ)^(1-c) := by
          have h2 : 2 / ((P:ℝ) + 1) ≤ 4 / (N:ℝ)^c := by
            have h := d512_two_div_floor_add_one_le hN hc hc1
            rw [← hPdef] at h
            exact h
          calc (N:ℝ) * (2 / ((P:ℝ)+1)) ≤ (N:ℝ) * (4 / (N:ℝ)^c) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 4 * (N:ℝ)^(1-c) := by
                rw [Real.rpow_sub hNpos, Real.rpow_one]
                field_simp
  have hsum : ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) ≤ 5 * (N:ℝ)^(1-c) := by
    have hsplit : ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
          + ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ) := by
      rw [eq_comm]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hsplit]
    linarith [hpart1, hpart2]
  calc (S.card : ℝ) ≤ (pairs.card : ℝ) := by exact_mod_cast hcard1
    _ = ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) := hcard2
    _ ≤ 5 * (N:ℝ)^(1-c) := hsum

set_option maxHeartbeats 1000000 in
private lemma d512_priv_repeated_prime_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      (((rightInterval ε x).filter (fun m : ℕ =>
          ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
        ≤ C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
  classical
  have hc : 0 < upperC1 ε := d512_upperC1_pos hε hε8
  have hc1 : upperC1 ε ≤ 1 := by
    have := d512_upperC1_le_eighth hε hε8; linarith
  refine ⟨16, fun x hx4 => ?_⟩
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY2 : (2:ℝ) ≤ Y := by
    rw [hY]
    have h1 : (4 : ℝ) ^ (11 / 20 : ℝ) ≤ (4:ℝ) ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4 : ℝ) ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow (by norm_num) hx4 (by linarith)
    exact le_trans d512_four_rpow_ge_two (le_trans h1 h2)
  have hY0 : (0:ℝ) < Y := by linarith
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have hYp1 : (1:ℝ) ≤ Y ^ (1 - upperC1 ε) := Real.one_le_rpow hY1 (by linarith)
  have hN1 : 1 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNle : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hsub : (rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
      ⊆ (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
    have hmm := Finset.mem_Ioc.mp (by rw [rightInterval] at h1; exact h1)
    have hm1 : 1 ≤ m := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by rw [hY]; exact hmm.2⟩, h2⟩
  have hNpow : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε) ≤ 2 * Y ^ (1 - upperC1 ε) := by
    calc ((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε) ≤ (2 * Y) ^ (1 - upperC1 ε) :=
          Real.rpow_le_rpow (by positivity) hNle (by linarith)
      _ = (2:ℝ) ^ (1 - upperC1 ε) * Y ^ (1 - upperC1 ε) := Real.mul_rpow (by norm_num) hY0.le
      _ ≤ 2 * Y ^ (1 - upperC1 ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          calc (2:ℝ) ^ (1 - upperC1 ε) ≤ (2:ℝ) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hbound := d512_count_repeated_prime_Icc hε hε8 ⌊2 * Y⌋₊ hN1
  have hfinal : (((rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
      ≤ 16 * Y ^ (1 - upperC1 ε) := by
    have h1 : (((rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
        ≤ (((Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : 5 * (((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε)) ≤ 10 * Y ^ (1 - upperC1 ε) := by
      nlinarith [hNpow]
    linarith [h1, hbound, h2]
  calc _ ≤ 16 * Y ^ (1 - upperC1 ε) := hfinal
    _ = 16 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by rw [hY]

private lemma d512_atom_le_iff {x k u η : ℝ} (hk0 : 0 ≤ k) (hk3 : k ≤ 3) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : 100 * η < |x - k|) : (x / u ≤ k ↔ x ≤ k) ∧ (x / u < k ↔ x < k) ∧ (k ≤ x / u ↔ k ≤ x) ∧ (k < x / u ↔ k < x) := by
  have hupos : 0 < u := (by linarith); have hkδ : k * (u - 1) ≤ 100 * η := (by have h0 : 0 ≤ u - 1 := (by linarith); nlinarith [hk0, hk3, h0, hδ]); refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h; rw [div_le_iff₀ hupos] at h; by_contra hx; push_neg at hx; have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k ≤ k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
  · intro h
    rw [div_le_iff₀ hupos]; by_cases hx0 : 0 ≤ x
    · nlinarith [hx0, hk0, h, hu]
    · have hxneg : x < 0 := lt_of_not_ge hx0; nlinarith [hxneg, hk0, hu]
  · intro h
    rw [div_lt_iff₀ hupos] at h; by_contra hx; push_neg at hx; rcases lt_or_eq_of_le hx with hlt | heq
    · have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k < k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
    · subst heq; simp only [sub_self, abs_zero] at hfar; linarith
  · intro h
    rw [div_lt_iff₀ hupos]; by_cases hx0 : 0 ≤ x
    · nlinarith [hx0, hk0, h, hu]
    · have hxneg : x < 0 := lt_of_not_ge hx0; nlinarith [hxneg, hk0, hu]
  · intro h; rw [le_div_iff₀ hupos] at h; nlinarith [h, hk0, hu]
  · intro h
    by_contra hx; push_neg at hx; rw [div_lt_iff₀ hupos] at hx; rcases lt_or_eq_of_le h with hlt | heq
    · have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k < k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
    · subst heq; simp only [sub_self, abs_zero] at hfar; linarith
  · intro h; rw [lt_div_iff₀ hupos] at h; nlinarith [h, hk0, hu]
  · intro h; by_contra hx; push_neg at hx; rw [div_le_iff₀ hupos] at hx; have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k ≤ k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
set_option maxHeartbeats 2000000 in
private lemma d512_pairRegion_scale_iff {ε x y u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (h2 : 100 * η < |x - 1/2|) (h3 : 100 * η < |y - ((1+7*(2*(1/16-1/10^5)))/15 - ε)|) (h4 : 100 * η < |y - ((36*(2*(1/16-1/10^5))-2)/11 - ε)|) (h5 : 100 * η < |(2*y - x) - (2*(1/16-1/10^5) - ε)|) (h6 : 100 * η < |x - ((36*(2*(1/16-1/10^5))-2)/11 - ε)|) (h7 : 100 * η < |(4*x + 3*y) - (2 + (2*(1/16-1/10^5) - ε))|) (h8 : 100 * η < |(4*x + 3*y) - (2 - (2*(1/16-1/10^5) - ε))|) (h9 : 100 * η < |(4*x + y) - (2 + (2*(1/16-1/10^5) - ε))|) (h10 : 100 * η < |(4*x + y) - (2 - (2*(1/16-1/10^5) - ε))|) : upperPairRegion ε (x/u) (y/u) ↔ upperPairRegion ε x y := by
  have hupos : 0 < u := (by linarith); have hT0 : (0 : ℝ) ≤ 2*(1/16-1/10^5) := (by norm_num); have hc1 : 0 ≤ (1+7*(2*(1/16-1/10^5)))/15 - ε := (by norm_num; linarith [hε8]); have hc1' : (1+7*(2*(1/16-1/10^5)))/15 - ε ≤ 3 := (by norm_num; linarith [hε]); have hc2 : 0 ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε := (by norm_num; linarith [hε8]); have hc2' : (36*(2*(1/16-1/10^5))-2)/11 - ε ≤ 3 := (by norm_num; linarith [hε]); have hτ : 0 ≤ 2*(1/16-1/10^5) - ε := (by norm_num; linarith [hε8]); have hτ' : 2*(1/16-1/10^5) - ε ≤ 3 := (by norm_num; linarith [hε]); have h2p : 0 ≤ 2 + (2*(1/16-1/10^5) - ε) := (by norm_num; linarith [hε8]); have h2p' : 2 + (2*(1/16-1/10^5) - ε) ≤ 3 := (by norm_num; linarith [hε]); have h2m : 0 ≤ 2 - (2*(1/16-1/10^5) - ε) := (by norm_num; linarith [hε8]); have h2m' : 2 - (2*(1/16-1/10^5) - ε) ≤ 3 := (by norm_num; linarith [hε]); have hh := d512_atom_le_iff (x := x) (k := 1/2) (u := u) (η := η) (by norm_num) (by norm_num) hu hη0 hδ h2; have h3a := d512_atom_le_iff (x := y) (k := (1+7*(2*(1/16-1/10^5)))/15 - ε) (u := u) (η := η) hc1 hc1' hu hη0 hδ h3; have h4a := d512_atom_le_iff (x := y) (k := (36*(2*(1/16-1/10^5))-2)/11 - ε) (u := u) (η := η) hc2 hc2' hu hη0 hδ h4; have h5a := d512_atom_le_iff (x := 2*y - x) (k := 2*(1/16-1/10^5) - ε) (u := u) (η := η) hτ hτ' hu hη0 hδ h5; have h6a := d512_atom_le_iff (x := x) (k := (36*(2*(1/16-1/10^5))-2)/11 - ε) (u := u) (η := η) hc2 hc2' hu hη0 hδ h6; have h7a := d512_atom_le_iff (x := 4*x + 3*y) (k := 2 + (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2p h2p' hu hη0 hδ h7; have h8a := d512_atom_le_iff (x := 4*x + 3*y) (k := 2 - (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2m h2m' hu hη0 hδ h8; have h9a := d512_atom_le_iff (x := 4*x + y) (k := 2 + (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2p h2p' hu hη0 hδ h9; have h10a := d512_atom_le_iff (x := 4*x + y) (k := 2 - (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2m h2m' hu hη0 hδ h10; have h1a : (y / u ≤ x / u) ↔ (y ≤ x) := (by rw [div_le_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e2 : (x / u ≤ 1/2) ↔ (x ≤ 1/2) := hh.1
  have e3 : ((1+7*(2*(1/16-1/10^5)))/15 - ε ≤ y / u) ↔ ((1+7*(2*(1/16-1/10^5)))/15 - ε ≤ y) := by
    have := h3a.2.2.1; exact this
  have e4 : (y / u ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) ↔ (y ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) := h4a.1
  have e5 : (2 * (y / u) - 2*(1/16-1/10^5) + ε ≤ x / u) ↔ (2 * y - 2*(1/16-1/10^5) + ε ≤ x) := by
    have hiff1 : (2 * (y/u) - 2*(1/16-1/10^5) + ε ≤ x/u) ↔ ((2*y - x)/u ≤ 2*(1/16-1/10^5) - ε) := by
      have heq : 2 * (y/u) - 2*(1/16-1/10^5) + ε - x/u = (2*y - x)/u - (2*(1/16-1/10^5) - ε) := (by field_simp; ring)
      constructor <;> intro h <;> linarith [heq]
    have hiff2 : ((2*y - x) ≤ 2*(1/16-1/10^5) - ε) ↔ (2 * y - 2*(1/16-1/10^5) + ε ≤ x) := by
      constructor <;> intro h <;> linarith
    exact hiff1.trans (h5a.1.trans hiff2)
  have e6 : (x / u ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) ↔ (x ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) := h6a.1
  have e7 : (|4 * (x / u) + 3 * (y / u) - 2| ≤ 2*(1/16-1/10^5) - ε) ↔ (|4 * x + 3 * y - 2| ≤ 2*(1/16-1/10^5) - ε) := by
    have hL : |4 * (x / u) + 3 * (y / u) - 2| = |(4*x + 3*y)/u - 2| := (by congr 1; field_simp)
    rw [hL, abs_le, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ 4*x + 3*y := h8a.2.2.1.mp (by linarith)
      have h2 : 4*x + 3*y ≤ 2 + (2*(1/16-1/10^5) - ε) := h7a.1.mp (by linarith)
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ (4*x + 3*y)/u := h8a.2.2.1.mpr (by linarith)
      have h2 : (4*x + 3*y)/u ≤ 2 + (2*(1/16-1/10^5) - ε) := h7a.1.mpr (by linarith)
      constructor <;> linarith
  have e8 : (|4 * (x / u) + (y / u) - 2| ≤ 2*(1/16-1/10^5) - ε) ↔ (|4 * x + y - 2| ≤ 2*(1/16-1/10^5) - ε) := by
    have hL : |4 * (x / u) + (y / u) - 2| = |(4*x + y)/u - 2| := (by congr 1; field_simp)
    rw [hL, abs_le, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ 4*x + y := h10a.2.2.1.mp (by linarith)
      have h2 : 4*x + y ≤ 2 + (2*(1/16-1/10^5) - ε) := h9a.1.mp (by linarith)
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ (4*x + y)/u := h10a.2.2.1.mpr (by linarith)
      have h2 : (4*x + y)/u ≤ 2 + (2*(1/16-1/10^5) - ε) := h9a.1.mpr (by linarith)
      constructor <;> linarith
  unfold upperPairRegion; constructor
  · rintro ⟨h1, h2', h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h1a.mp h1
    · exact e2.mp h2'
    · exact e3.mp h3'
    · exact e4.mp h4'
    · rcases h5' with ⟨ha, hb⟩ | h | h
      · left; exact ⟨e5.mp ha, e6.mp hb⟩
      · right; left; exact e7.mp h
      · right; right; exact e8.mp h
  · rintro ⟨h1, h2', h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h1a.mpr h1
    · exact e2.mpr h2'
    · exact e3.mpr h3'
    · exact e4.mpr h4'
    · rcases h5' with ⟨ha, hb⟩ | h | h
      · left; exact ⟨e5.mpr ha, e6.mpr hb⟩
      · right; left; exact e7.mpr h
      · right; right; exact e8.mpr h
set_option maxHeartbeats 2000000 in
private lemma d512_upperPrimeCovered_scale_iff {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : upperPrimeCovered ε (a / u) (b / u) (c / u) ↔ upperPrimeCovered ε a b c := by
  unfold upperPrimeCovered; have p1 : upperPairRegion ε ((a/u)) ((b/u)) ↔ upperPairRegion ε (a) (b) := (by have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := a) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p2 : upperPairRegion ε ((b/u)) ((a/u)) ↔ upperPairRegion ε (b) (a) := (by have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := b) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p3 : upperPairRegion ε ((a/u)) ((c/u)) ↔ upperPairRegion ε (a) (c) := (by have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (0) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := a) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p4 : upperPairRegion ε ((c/u)) ((a/u)) ↔ upperPairRegion ε (c) (a) := (by have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (0) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := c) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p5 : upperPairRegion ε ((b/u)) ((c/u)) ↔ upperPairRegion ε (b) (c) := (by have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (0) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := b) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p6 : upperPairRegion ε ((c/u)) ((b/u)) ↔ upperPairRegion ε (c) (b) := (by have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (0) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := c) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p7 : upperPairRegion ε ((a/u) + (b/u)) ((c/u)) ↔ upperPairRegion ε (a + b) (c) := (by simp only [← add_div]; have h2 : 100 * η < |a + b - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (a + b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a + b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a + b) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a + b) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a + b) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a + b) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := a + b) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p8 : upperPairRegion ε ((c/u)) ((a/u) + (b/u)) ↔ upperPairRegion ε (c) (a + b) := (by simp only [← add_div]; have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a + b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a + b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a + b) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (a + b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (a + b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (a + b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (a + b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := c) (y := a + b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p9 : upperPairRegion ε ((a/u) + (c/u)) ((b/u)) ↔ upperPairRegion ε (a + c) (b) := (by simp only [← add_div]; have h2 : 100 * η < |a + c - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (a + c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a + c) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a + c) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a + c) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a + c) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := a + c) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p10 : upperPairRegion ε ((b/u)) ((a/u) + (c/u)) ↔ upperPairRegion ε (b) (a + c) := (by simp only [← add_div]; have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a + c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a + c) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (a + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (a + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (a + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (a + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := b) (y := a + c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p11 : upperPairRegion ε ((b/u) + (c/u)) ((a/u)) ↔ upperPairRegion ε (b + c) (a) := (by simp only [← add_div]; have h2 : 100 * η < |b + c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (b + c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b + c) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b + c) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b + c) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b + c) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := b + c) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p12 : upperPairRegion ε ((a/u)) ((b/u) + (c/u)) ↔ upperPairRegion ε (a) (b + c) := (by simp only [← add_div]; have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b + c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b + c) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (b + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (b + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (b + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (b + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact d512_pairRegion_scale_iff (ε := ε) (x := a) (y := b + c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
private lemma d512_upperC1_expr (ε : ℝ) : upperC1 ε = ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by unfold upperC1; norm_num)
private lemma d512_upperC4_expr (ε : ℝ) : upperC4 ε = (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by unfold upperC4; norm_num)
private lemma d512_deletedCond_scale_iff {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (Hcov : ∀ (ε' a' b' c' u' η' : ℝ), 0 < ε' → ε' ≤ 1 / 10 ^ 8 → 1 ≤ u' → 0 ≤ η' → u' - 1 ≤ η' → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε') ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε') ∨ k = ((2*(1/16-1/10^5)) - ε') ∨ k = 2 + ((2*(1/16-1/10^5)) - ε') ∨ k = 2 - ((2*(1/16-1/10^5)) - ε') ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε')) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η' < |(l1:ℝ) * a' + (l2:ℝ) * b' + (l3:ℝ) * c' - k|) → (upperPrimeCovered ε' (a' / u') (b' / u') (c' / u') ↔ upperPrimeCovered ε' a' b' c')) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := by
  have hupos : 0 < u := (by linarith); have hc1n : 0 ≤ ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by norm_num; linarith [hε8]); have hc1u : ((1+7*(2*(1/16-1/10^5)))/15 - ε) ≤ 3 := (by norm_num; linarith [hε]); have hc2n : 0 ≤ ((36*(2*(1/16-1/10^5))-2)/11 - ε) := (by norm_num; linarith [hε8]); have hc2u : ((36*(2*(1/16-1/10^5))-2)/11 - ε) ≤ 3 := (by norm_num; linarith [hε]); have hc4n : 0 ≤ (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by norm_num; linarith [hε8]); have hc4u : (1/4 + (2*(1/16-1/10^5))/8 - ε) ≤ 3 := (by norm_num; linarith [hε])
  have e1 : (upperC1 ε ≤ c / u) ↔ (upperC1 ε ≤ c) := by
    rw [d512_upperC1_expr]; have h := d512_atom_le_iff (x := c) (k := ((1+7*(2*(1/16-1/10^5)))/15 - ε)) (u := u) (η := η) hc1n hc1u hu hη0 hδ ?_
    · exact h.2.2.1
    · have hh := hfar ((1+7*(2*(1/16-1/10^5)))/15 - ε) (by simp) 0 0 1 (by norm_num) (by norm_num) (by norm_num); convert hh using 2 <;> ring
  have e4 : (a / u < upperC4 ε) ↔ (a < upperC4 ε) := by
    rw [d512_upperC4_expr]; have h := d512_atom_le_iff (x := a) (k := (1/4 + (2*(1/16-1/10^5))/8 - ε)) (u := u) (η := η) hc4n hc4u hu hη0 hδ ?_
    · exact h.2.1
    · have hh := hfar (1/4 + (2*(1/16-1/10^5))/8 - ε) (by simp) 1 0 0 (by norm_num) (by norm_num) (by norm_num); convert hh using 2 <;> ring
  have e2 : (c / u < b / u) ↔ (c < b) := (by rw [div_lt_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e3 : (b / u < a / u) ↔ (b < a) := (by rw [div_lt_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e5 : (¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ ¬ upperPrimeCovered ε a b c := (by exact not_congr (Hcov ε a b c u η hε hε8 hu hη0 hδ hfar)); constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨e1.mp h1, e2.mp h2, e3.mp h3, e4.mp h4, e5.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3, e4.mpr h4, e5.mpr h5⟩
private lemma d512_bad_cond_strip {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (Hcov : ∀ (ε' a' b' c' u' η' : ℝ), 0 < ε' → ε' ≤ 1 / 10 ^ 8 → 1 ≤ u' → 0 ≤ η' → u' - 1 ≤ η' → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε') ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε') ∨ k = ((2*(1/16-1/10^5)) - ε') ∨ k = 2 + ((2*(1/16-1/10^5)) - ε') ∨ k = 2 - ((2*(1/16-1/10^5)) - ε') ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε')) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η' < |(l1:ℝ) * a' + (l2:ℝ) * b' + (l3:ℝ) * c' - k|) → (upperPrimeCovered ε' (a' / u') (b' / u') (c' / u') ↔ upperPrimeCovered ε' a' b' c')) : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) → ∃ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) ∧ ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| ≤ 100 * η := by
  intro hbad; by_contra hno; simp only [not_exists, not_and, not_le] at hno
  have hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| := by
    intro k hk l1 l2 l3 h1 h2 h3
    exact hno k hk l1 l2 l3 h1 h2 h3
  exact hbad (propext (d512_deletedCond_scale_iff hε hε8 hu hη0 hδ Hcov hfar))
private lemma d512_inv_sum_Ioc_le_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) : ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  have h := AntitoneOn.sum_le_integral_Ico (a := A) (b := B) (f := fun x : ℝ => x⁻¹) hAB (inv_antitoneOn_Icc_right (by exact_mod_cast hA))
  have hsum : ∑ i ∈ Finset.Ico A B, ((i + 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_bij (fun i hi => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Ioc]; omega
    · intro i1 h1 i2 h2 h; omega
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi; simp only [one_div]
  rw [← hsum]; refine h.trans ?_; have h0 : (0 : ℝ) ∉ Set.uIcc (A : ℝ) (B : ℝ) := (by rw [Set.uIcc_of_le (by exact_mod_cast hAB)]; intro hmem; have := hmem.1; have hApos : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast hA); linarith); rw [integral_inv h0]; rw [Real.log_div (by exact_mod_cast (show B ≠ 0 by omega)) (by exact_mod_cast (show A ≠ 0 by omega))]
private lemma d512_inv_sum_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) : ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (k : ℝ) ≤ 1 / (A : ℝ) + (Real.log (B : ℝ) - Real.log (A : ℝ)) := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hAB]; gcongr; exact d512_inv_sum_Ioc_le_log hA hAB
private lemma d512_inv_sum_Icc_head (X : ℕ) : ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  by_cases hX : X = 0
  · simp [hX]
  · have h1 : 1 ≤ X := (by omega); have h := d512_inv_sum_Icc_le (A := 1) (B := X) le_rfl h1; simpa using h
private lemma d512_one_dim_count {lo hi : ℝ} (hlo : lo ≤ hi) (hΔ : hi - lo ≤ 2) (X : ℕ) : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
      ≤ 2 * (X : ℝ) * (hi - lo) + 1 := by
  by_cases hX0 : X = 0
  · simp [hX0]
  have hX1 : 1 ≤ X := (by omega); have hXpos : (0 : ℝ) < (X : ℝ) := (by exact_mod_cast hX1); by_cases hloX : Real.exp lo ≤ (X : ℝ)
  · set A : ℕ := max 1 ⌈Real.exp lo⌉₊
    set B : ℕ := min X ⌊Real.exp hi⌋₊
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) ⊆ Finset.Icc A B := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnX⟩, hnlo, hnhi⟩ := hn
      have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1)
      have h1 : Real.exp lo ≤ (n : ℝ) := (Real.le_log_iff_exp_le hnpos).mp hnlo
      have h2 : (n : ℝ) ≤ Real.exp hi := (Real.log_le_iff_le_exp hnpos).mp hnhi
      have hceil : ⌈Real.exp lo⌉₊ ≤ n := Nat.ceil_le.mpr h1
      have hfloor : n ≤ ⌊Real.exp hi⌋₊ := Nat.le_floor h2
      exact ⟨max_le hn1 hceil, le_min hnX hfloor⟩
    by_cases hAB : A ≤ B
    · have hcard : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
          ≤ (B : ℝ) + 1 - A := by
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; have hc' : ((B + 1 - A : ℕ) : ℝ) = (B : ℝ) + 1 - A := (by rw [Nat.cast_sub (by omega : A ≤ B + 1)]; push_cast; ring)
        have hc2 : ((((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℕ) : ℝ)
            ≤ ((B + 1 - A : ℕ) : ℝ) := (by exact_mod_cast hc)
        rw [hc'] at hc2; exact hc2
      have hAexp : Real.exp lo ≤ (A : ℝ) := (by have h1 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _; have h2 : (⌈Real.exp lo⌉₊ : ℝ) ≤ (A : ℝ) := (by exact_mod_cast (le_max_right 1 ⌈Real.exp lo⌉₊)); linarith); have hBexp : (B : ℝ) ≤ Real.exp hi := (by have h1 : (B : ℝ) ≤ (⌊Real.exp hi⌋₊ : ℝ) := (by exact_mod_cast (min_le_right X ⌊Real.exp hi⌋₊)); have h2 : (⌊Real.exp hi⌋₊ : ℝ) ≤ Real.exp hi := Nat.floor_le (Real.exp_pos hi).le; linarith); have hΔ0 : 0 ≤ hi - lo := (by linarith); by_cases hΔ1 : hi - lo ≤ 1
      · have hexp : Real.exp (hi - lo) - 1 ≤ 2 * (hi - lo) := by
          have habs := Real.abs_exp_sub_one_sub_id_le (x := hi - lo) (by rw [abs_of_nonneg hΔ0]; linarith); rw [abs_le] at habs; have hsq : (hi - lo) ^ 2 ≤ (hi - lo) := (by nlinarith [hΔ0, hΔ1]); linarith [habs.2, hsq]
        have hratio : Real.exp hi - Real.exp lo = Real.exp lo * (Real.exp (hi - lo) - 1) := (by rw [Real.exp_sub, mul_sub, mul_div_cancel₀ _ (Real.exp_ne_zero lo), mul_one]); have hge1 : 1 ≤ Real.exp (hi - lo) := (by simpa using Real.exp_le_exp.mpr hΔ0); have hexp0 : 0 ≤ Real.exp (hi - lo) - 1 := (by linarith)
        have h1 : Real.exp hi - Real.exp lo ≤ 2 * (X : ℝ) * (hi - lo) := by
          rw [hratio]
          calc Real.exp lo * (Real.exp (hi - lo) - 1)
              ≤ (X : ℝ) * (Real.exp (hi - lo) - 1) := mul_le_mul_of_nonneg_right hloX hexp0
            _ ≤ (X : ℝ) * (2 * (hi - lo)) := mul_le_mul_of_nonneg_left hexp hXpos.le
            _ = 2 * (X : ℝ) * (hi - lo) := (by ring)
        have hfinal : (B : ℝ) + 1 - A ≤ Real.exp hi - Real.exp lo + 1 := (by linarith); linarith
      · push_neg at hΔ1
        have hcardle : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
            ≤ (X : ℝ) := by
          have h1 := Finset.card_le_card (Finset.filter_subset (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) (Finset.Icc 1 X))
          have h2 : (Finset.Icc 1 X).card = X := (by rw [Nat.card_Icc]; omega)
          rw [h2] at h1
          exact_mod_cast h1
        have h1 : (X : ℝ) ≤ 2 * (X : ℝ) * (hi - lo) := (by have h2 : (1 : ℝ) ≤ 2 * (hi - lo) := (by linarith); nlinarith [hXpos]); linarith
    · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro n hn; have hmem := hsub hn; have := (Finset.mem_Icc.mp hmem).1; have := (Finset.mem_Icc.mp hmem).2; omega
      rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have hΔ0 : 0 ≤ hi - lo := (by linarith); have : 0 ≤ 2 * (X : ℝ) * (hi - lo) := (by positivity); linarith
  · push_neg at hloX; have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn; obtain ⟨⟨hn1, hnX⟩, hnlo, -⟩ := hn; have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1); have h1 : (n : ℝ) ≤ (X : ℝ) := (by exact_mod_cast hnX); have h2 : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hnpos h1; have h3 : Real.log (X : ℝ) < lo := (by have := Real.log_lt_log hXpos hloX; rwa [Real.log_exp] at this); linarith); rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have : 0 ≤ 2 * (X : ℝ) * (hi - lo) := (by have : 0 ≤ hi - lo := (by linarith); positivity); linarith
private lemma d512_one_dim_harmonic {P X : ℕ} (hP : 1 ≤ P) {lo hi : ℝ} (hlo : lo ≤ hi) (hΔ : hi - lo ≤ 2) : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi), (1 : ℝ) / (k : ℝ) ≤ 1 / (P : ℝ) + (hi - lo) := by
  set A : ℕ := max P ⌈Real.exp lo⌉₊; set B : ℕ := min X ⌊Real.exp hi⌋₊
  have hsub2 : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) ⊆ Finset.Icc A B := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkX⟩, hkP, hklo, hkhi⟩ := hk
    have hkpos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast hk1)
    have h1 : Real.exp lo ≤ (k : ℝ) := (Real.le_log_iff_exp_le hkpos).mp hklo
    have h2 : (k : ℝ) ≤ Real.exp hi := (Real.log_le_iff_le_exp hkpos).mp hkhi
    exact ⟨max_le hkP (Nat.ceil_le.mpr h1), le_min hkX (Nat.le_floor h2)⟩
  by_cases hAB : A ≤ B
  · have h1 : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi),
        (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun k _ _ => by positivity)
    have hApos : 1 ≤ A := le_trans hP (le_max_left P ⌈Real.exp lo⌉₊); have h2 := d512_inv_sum_Icc_le hApos hAB; have hAexp : Real.exp lo ≤ (A : ℝ) := (by have h1 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _; have h2 : (⌈Real.exp lo⌉₊ : ℝ) ≤ (A : ℝ) := (by exact_mod_cast (le_max_right P ⌈Real.exp lo⌉₊)); linarith); have hBexp : (B : ℝ) ≤ Real.exp hi := (by have h1 : (B : ℝ) ≤ (⌊Real.exp hi⌋₊ : ℝ) := (by exact_mod_cast (min_le_right X ⌊Real.exp hi⌋₊)); have h2 : (⌊Real.exp hi⌋₊ : ℝ) ≤ Real.exp hi := Nat.floor_le (Real.exp_pos hi).le; linarith); have hA0 : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast hApos); have hB0 : (0 : ℝ) < (B : ℝ) := (by have : 1 ≤ B := le_trans hApos hAB; exact_mod_cast this); have hlog : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ hi - lo := (by have hdiv : (B : ℝ) / (A : ℝ) ≤ Real.exp (hi - lo) := (by rw [Real.exp_sub]; exact div_le_div₀ (Real.exp_pos hi).le hBexp (by positivity) hAexp); have := Real.log_le_log (by positivity : (0 : ℝ) < (B : ℝ) / (A : ℝ)) hdiv; rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at this; linarith); have hPA : 1 / (A : ℝ) ≤ 1 / (P : ℝ) := (by apply one_div_le_one_div_of_le (by exact_mod_cast hP); exact_mod_cast (le_max_left P ⌈Real.exp lo⌉₊)); linarith
  · push_neg at hAB; have hemp : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro k hk; have h1 := (Finset.mem_Icc.mp (hsub2 hk)).1; have h2 := (Finset.mem_Icc.mp (hsub2 hk)).2; omega); rw [hemp]; simp only [Finset.sum_empty]; have h1 : 0 < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have h2 : 0 ≤ hi - lo := (by linarith); linarith
private lemma d512_fibre_count_le {a : ℤ} (ha : a ≠ 0) {c μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (X : ℕ) : (((Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ)).card : ℝ)
      ≤ 10 * (μ * (X : ℝ) + 1) := by
  have haR : (a : ℝ) ≠ 0 := (by exact_mod_cast ha); have hApos : 0 < |(a : ℝ)| := abs_pos.mpr haR; have hA1 : 1 ≤ |(a : ℝ)| := (by have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha; have h2 : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := (by exact_mod_cast this); rw [Int.cast_abs] at h2; exact h2); set A : ℝ := |(a : ℝ)| with hA; set lo : ℝ := c / (a : ℝ) - μ / A; set hi : ℝ := c / (a : ℝ) + μ / A
  have hsub : (Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k : ℕ => lo ≤ Real.log k ∧ Real.log k ≤ hi) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 : |Real.log (k : ℝ) - c / (a : ℝ)| ≤ μ / A := (by rw [le_div_iff₀ hApos]; have hkey : |(a:ℝ) * Real.log (k:ℝ) - c| = |(a:ℝ)| * |Real.log (k:ℝ) - c / (a:ℝ)| := (by rw [← abs_mul]; congr 1; field_simp [haR]); rw [← hA] at hkey; rw [hkey] at hk; rw [mul_comm]; exact hk.2)
    rw [abs_le] at h1
    constructor
    · linarith [h1.1]
    · linarith [h1.2]
  have hcard : (((Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ)).card : ℝ)
      ≤ (((Finset.Icc 1 X).filter (fun k : ℕ => lo ≤ Real.log k ∧ Real.log k ≤ hi)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hΔ : hi - lo ≤ 2 := (by have h1 : hi - lo = 2 * (μ / A) := (by rw [show hi = c/(a:ℝ) + μ/A from rfl]; ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith); have hlo_le : lo ≤ hi := (by have : 0 ≤ μ / A := div_nonneg hμ0 hApos.le; dsimp only [lo, hi]; linarith); have h := d512_one_dim_count hlo_le hΔ X; refine hcard.trans (h.trans ?_); have h2 : 2 * (X : ℝ) * (hi - lo) + 1 ≤ 10 * (μ * (X : ℝ) + 1) := (by have hΔ' : hi - lo ≤ 2 * μ := (by have h1 : hi - lo = 2 * (μ / A) := (by ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith); have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; nlinarith [hμ0, hΔ', hX0]); exact h2
private lemma d512_strip_count {a1 a2 a3 : ℤ} (hnot : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) (ha1 : |a1| ≤ 4) (ha2 : |a2| ≤ 4) (ha3 : |a3| ≤ 4) {M X P : ℕ} (hM : 2 ≤ M) (hX : 1 ≤ X) (hP : 1 ≤ P) {k0 μ : ℝ} (hk0 : 0 ≤ k0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
      ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
  classical
  have hXr : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; have hcardX : (Finset.Icc 1 X).card = X := (by rw [Nat.card_Icc]; omega); by_cases h3 : a3 ≠ 0
  · have hinner : ∀ i ∈ Finset.Icc 1 X, ∀ j ∈ Finset.Icc 1 X,
        ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ 10 * (μ * (X : ℝ) + 1) := by
      intro i hi j hj; set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ) - (a2:ℝ) * Real.log (j:ℝ)
      have hsub : (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k3 : ℕ => |(a3:ℝ) * Real.log k3 - c| ≤ μ) := by
        intro k3 hk3
        simp only [Finset.mem_filter] at hk3 ⊢
        refine ⟨hk3.1, ?_⟩
        have := hk3.2.2.2.2
        have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
            = (a3:ℝ) * Real.log (k3:ℝ) - c := by
          simp only [c]; ring
        rwa [heq] at this
      have hle := Finset.card_le_card hsub; have hfib := d512_fibre_count_le h3 (c := c) hμ0 hμ1 X
      have hsum_eq : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          = (((Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsum_eq]
      have hle' : (((Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ)).card : ℝ)
          ≤ (((Finset.Icc 1 X).filter (fun k3 : ℕ => |(a3:ℝ) * Real.log k3 - c| ≤ μ)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
          (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
        ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, (10 * (μ * (X : ℝ) + 1)) := (by refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hinner i hi j hj)
      _ = (X : ℝ) * ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := (by simp only [Finset.sum_const, hcardX, nsmul_eq_mul])
      _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
  · have h3' : a3 = 0 := not_not.mp h3
    by_cases h2 : a2 ≠ 0
    · have hinner : ∀ i ∈ Finset.Icc 1 X,
          ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ (X : ℝ) * (10 * (μ * (X : ℝ) + 1)) := by
        intro i hi; set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ)
        have hsub : (Finset.Icc 1 X).filter (fun j : ℕ => ∃ k3 : ℕ, k3 ∈ Finset.Icc 1 X ∧ P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun j : ℕ => |(a2:ℝ) * Real.log j - c| ≤ μ) := by
          intro j hj
          simp only [Finset.mem_filter] at hj ⊢
          obtain ⟨hj1, k3, hk3mem, -, -, -, hcond⟩ := hj
          refine ⟨hj1, ?_⟩
          have := hcond
          rw [h3'] at this
          have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
              = (a2:ℝ) * Real.log (j:ℝ) - c := by
            simp only [c]; ring
          rwa [heq] at this
        have hfib := d512_fibre_count_le h2 (c := c) hμ0 hμ1 X; have hcardle := Finset.card_le_card hsub
        have hjk : ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if |(a2:ℝ) * Real.log j - c| ≤ μ then (X : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hjc : |(a2:ℝ) * Real.log j - c| ≤ μ
          · rw [if_pos hjc]
            have h1 : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ (X : ℝ) := by
              calc _ ≤ ∑ k3 ∈ Finset.Icc 1 X, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun k3 hk3 => ?_; split_ifs <;> norm_num
                _ = (X : ℝ) := (by rw [Finset.sum_const, hcardX, nsmul_eq_mul]; norm_num)
            linarith
          · rw [if_neg hjc]
            have hzero : ∀ k3 ∈ Finset.Icc 1 X, ¬(P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
              intro k3 hk3 hc
              apply hjc
              have := hc.2.2.2
              rw [h3'] at this
              have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
                  = (a2:ℝ) * Real.log (j:ℝ) - c := (by simp only [c]; ring)
              rwa [heq] at this
            rw [Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero k3 hk3)])]
        calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
              (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if |(a2:ℝ) * Real.log j - c| ≤ μ then (X : ℝ) else 0) := hjk
          _ = (X : ℝ) * (((Finset.Icc 1 X).filter (fun j : ℕ => |(a2:ℝ) * Real.log j - c| ≤ μ)).card : ℝ) := (by congr 1; rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_; split_ifs <;> ring)
          _ ≤ (X : ℝ) * (10 * (μ * (X : ℝ) + 1)) := (by apply mul_le_mul_of_nonneg_left hfib hXr)
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (X : ℝ) * ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := (by simp only [Finset.sum_const, hcardX, nsmul_eq_mul])
        _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
    · have h2' : a2 = 0 := not_not.mp h2
      have h1' : a1 ≠ 0 := by
        rcases hnot with h | h | h
        · exact h
        · exact absurd h h2
        · exact absurd h h3
      set c : ℝ := k0 * Real.log (M:ℝ); have hfib := d512_fibre_count_le h1' (c := c) hμ0 hμ1 X
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k3 hk3 => ?_
            by_cases hc : |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ
            · rw [if_pos hc]; split_ifs <;> norm_num
            · rw [if_neg hc]
              have hfalse : ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
                intro hcon
                apply hc
                have := hcon.2.2.2
                rw [h2', h3'] at this
                simpa only [c, Int.cast_zero, zero_mul, add_zero] using this
              rw [if_neg hfalse]
        _ = (X : ℝ) ^ 2 * (((Finset.Icc 1 X).filter (fun i : ℕ => |(a1:ℝ) * Real.log i - c| ≤ μ)).card : ℝ) := by
            have hstep : ∀ i : ℕ, (∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0))
                = (X : ℝ) ^ 2 * (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0) := by
              intro i
              simp only [Finset.sum_const, hcardX, nsmul_eq_mul]
              ring
            simp only [hstep]
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.card_filter]
            push_cast
            rfl
        _ ≤ (X : ℝ) ^ 2 * (10 * (μ * (X : ℝ) + 1)) := (by apply mul_le_mul_of_nonneg_left hfib (by positivity))
        _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
private lemma d512_strip_sum {a1 a2 a3 : ℤ} (hnot : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) (ha1 : |a1| ≤ 4) (ha2 : |a2| ≤ 4) (ha3 : |a3| ≤ 4) {M X P : ℕ} (hM : 2 ≤ M) (hX : 1 ≤ X) (hP : 1 ≤ P) {k0 μ : ℝ} (hk0 : 0 ≤ k0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
      ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
  classical
  have hXr : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; have hPr : (1 : ℝ) ≤ (P : ℝ) := (by exact_mod_cast hP); have hPpos : (0 : ℝ) < (P : ℝ) := (by linarith); have hPinv : 0 ≤ 1 / (P : ℝ) := (by positivity); have hlX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX); have hhead := d512_inv_sum_Icc_head X; have hhead0 : 0 ≤ 1 + Real.log (X : ℝ) := (by linarith)
  have hfibre : ∀ (a : ℤ), a ≠ 0 → ∀ (c : ℝ), ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ), (1 : ℝ) / (k : ℝ) ≤ 1 / (P : ℝ) + 2 * μ := by
    intro a ha c
    have haR : (a : ℝ) ≠ 0 := (by exact_mod_cast ha)
    have hApos : 0 < |(a : ℝ)| := abs_pos.mpr haR
    have hA1 : 1 ≤ |(a : ℝ)| := (by have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha; have h2 : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := (by exact_mod_cast this); rwa [Int.cast_abs] at h2)
    set A : ℝ := |(a : ℝ)| with hA
    set lo : ℝ := c / (a : ℝ) - μ / A
    set hi : ℝ := c / (a : ℝ) + μ / A
    have hsub : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) := by
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, hk.2.1, ?_⟩
      have h1 : |Real.log (k : ℝ) - c / (a : ℝ)| ≤ μ / A := (by rw [le_div_iff₀ hApos]; have hkey : |(a:ℝ) * Real.log (k:ℝ) - c| = |(a:ℝ)| * |Real.log (k:ℝ) - c / (a:ℝ)| := (by rw [← abs_mul]; congr 1; field_simp [haR]); rw [← hA] at hkey; rw [hkey] at hk; rw [mul_comm]; exact hk.2.2)
      rw [abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    have hΔ : hi - lo ≤ 2 := (by have h1 : hi - lo = 2 * (μ / A) := (by ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith)
    have hlo_le : lo ≤ hi := (by have : 0 ≤ μ / A := div_nonneg hμ0 hApos.le; dsimp only [lo, hi]; linarith)
    have h1 := d512_one_dim_harmonic (P := P) (X := X) hP hlo_le hΔ
    have h2 : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have h3 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1])
    have h4 : hi - lo = 2 * (μ / A) := (by ring)
    have h5 : 1 / (P : ℝ) + (hi - lo) ≤ 1 / (P : ℝ) + 2 * μ := (by rw [h4]; linarith)
    linarith
  by_cases h3 : a3 ≠ 0
  ·
    have hinner : ∀ i ∈ Finset.Icc 1 X, ∀ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (1 / ((i:ℝ) * (j:ℝ))) * (1 / (P : ℝ) + 2 * μ) := by
      intro i hi j hj
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hi0 : (0 : ℝ) < (i:ℝ) := (by exact_mod_cast hi1)
      have hj0 : (0 : ℝ) < (j:ℝ) := (by exact_mod_cast hj1)
      set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ) - (a2:ℝ) * Real.log (j:ℝ)
      have hfac : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          = (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k3 hk3 => ?_
        split_ifs
        · field_simp
        · ring
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub : (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ |(a3:ℝ) * Real.log k3 - c| ≤ μ) := by
        intro k3 hk3
        simp only [Finset.mem_filter] at hk3 ⊢
        refine ⟨hk3.1, hk3.2.1, ?_⟩
        have := hk3.2.2.2.2
        have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
            = (a3:ℝ) * Real.log (k3:ℝ) - c := (by simp only [c]; ring)
        rwa [heq] at this
      have hle : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0)
          = ∑ k3 ∈ (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ), (1 : ℝ) / (k3:ℝ) := by
        rw [Finset.sum_filter]
      rw [hle]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans (hfibre a3 h3 c)
    calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
          (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
        ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ((1 / ((i:ℝ) * (j:ℝ))) * (1 / (P : ℝ) + 2 * μ)) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hinner i hi j hj
      _ = (∑ i ∈ Finset.Icc 1 X, (1 : ℝ) / (i:ℝ)) * (∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ)) * (1 / (P : ℝ) + 2 * μ) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          ring
      _ ≤ (1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ) := by
          have hq : 0 ≤ 1 / (P : ℝ) + 2 * μ := (by positivity)
          have hS0 : 0 ≤ ∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hhead hhead hS0 hhead0) hq
      _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
          have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
          calc (1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)
              = (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by ring)
            _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
            _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
  · have h3' : a3 = 0 := not_not.mp h3
    by_cases h2 : a2 ≠ 0
    ·
      have hinner : ∀ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi0 : (0 : ℝ) < (i:ℝ) := (by exact_mod_cast hi1)
        set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ)
        have hstep : ∀ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
            ≤ (if P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ then (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) else 0) := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj0 : (0 : ℝ) < (j:ℝ) := (by exact_mod_cast hj1)
          by_cases hjc : P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ
          · rw [if_pos hjc]
            have hfac : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
                = (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k3 hk3 => ?_
              split_ifs <;> field_simp <;> ring
            rw [hfac]
            have hsumk : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) ≤ 1 + Real.log (X:ℝ) := by
              have h1 : ∀ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) ≤ (1 : ℝ) / (k3:ℝ) := by
                intro k3 hk3; split_ifs <;> [exact le_rfl; positivity]
              exact (Finset.sum_le_sum h1).trans hhead
            have h2 := mul_le_mul_of_nonneg_left hsumk (by positivity : (0:ℝ) ≤ 1 / ((i:ℝ) * (j:ℝ)))
            calc (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X,
                    (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0)
                ≤ (1 / ((i:ℝ) * (j:ℝ))) * (1 + Real.log (X:ℝ)) := h2
              _ = (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) := (by ring)
          · rw [if_neg hjc]
            have hzero : ∀ k3 ∈ Finset.Icc 1 X, ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
              intro k3 hk3 hc
              apply hjc
              constructor
              · exact le_trans hc.1 hc.2.1
              · have := hc.2.2.2
                rw [h3'] at this
                have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
                    = (a2:ℝ) * Real.log (j:ℝ) - c := (by simp only [c]; ring)
                rwa [heq] at this
            rw [Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero k3 hk3)])]
        calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
              (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ then (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) else 0) := Finset.sum_le_sum fun j hj => hstep j hj
          _ = (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * ∑ j ∈ (Finset.Icc 1 X).filter (fun j : ℕ => P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ), (1 : ℝ) / (j:ℝ)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hj => ?_
              by_cases hjc : P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ
              · rw [if_pos hjc, if_pos hjc]; field_simp
              · rw [if_neg hjc, if_neg hjc]
          _ ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := by
              apply mul_le_mul_of_nonneg_left
              · exact mul_le_mul_of_nonneg_left (hfibre a2 h2 c) (by linarith)
              · positivity
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (∑ i ∈ Finset.Icc 1 X, (1 : ℝ) / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := (by rw [Finset.sum_mul])
        _ ≤ (1 + Real.log (X:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := (by exact mul_le_mul_of_nonneg_right hhead (by positivity))
        _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
            have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
            calc (1 + Real.log (X:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ))
                = (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by ring)
              _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
              _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
    ·
      have h2' : a2 = 0 := not_not.mp h2
      have h1' : a1 ≠ 0 := by
        rcases hnot with h | h | h
        · exact h
        · exact absurd h h2
        · exact absurd h h3
      set c : ℝ := k0 * Real.log (M:ℝ)
      have hinner : ∀ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (if P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ then (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 else 0) := by
        intro i hi
        by_cases hic : P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ
        · rw [if_pos hic]
          have hijk : ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
              ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := by
            calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
                  (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
                ≤ ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (1 / (i:ℝ)) * ((1 : ℝ) / (j:ℝ)) * ((1 : ℝ) / (k3:ℝ)) := by
                  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k3 hk3 => ?_
                  split_ifs
                  · field_simp; exact le_rfl
                  · positivity
              _ = (1 / (i:ℝ)) * ((∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ)) * (∑ k3 ∈ Finset.Icc 1 X, (1 : ℝ) / (k3:ℝ))) := by
                  rw [Finset.sum_mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k3 hk3 => ?_
                  ring
              _ ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact mul_le_mul hhead hhead (Finset.sum_nonneg (fun j _ => by positivity)) hhead0)
          calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
                (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
              ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := hijk
            _ = (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 := (by ring)
        · rw [if_neg hic]
          have hzero : ∀ j ∈ Finset.Icc 1 X, ∀ k3 ∈ Finset.Icc 1 X, ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
            intro j hj k3 hk3 hc
            apply hic
            constructor
            · exact le_trans hc.1 (le_trans hc.2.1 hc.2.2.1)
            · have := hc.2.2.2; rw [h2', h3'] at this; simpa only [c, Int.cast_zero, zero_mul, add_zero] using this
          rw [Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero j hj k3 hk3)]))]
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, (if P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ then (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 else 0) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (1 + Real.log (X:ℝ)) ^ 2 * ∑ i ∈ (Finset.Icc 1 X).filter (fun i : ℕ => P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ), (1 : ℝ) / (i:ℝ) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i hi => ?_
            by_cases hic : P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ
            · rw [if_pos hic, if_pos hic]; ring
            · rw [if_neg hic, if_neg hic]
        _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by apply mul_le_mul_of_nonneg_left (hfibre a1 h1' c) (by positivity))
        _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
            have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
            calc (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ)
                ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
              _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
set_option maxHeartbeats 2000000 in
private lemma d512_sum7_swap (I : Finset ℕ) (Ks : Finset ℝ) (C : Finset ℤ) (F : ℕ → ℕ → ℕ → ℝ → ℤ → ℤ → ℤ → ℝ) : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3)
    = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := by
  calc (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3)
    _ = (∑ i ∈ I, ∑ j ∈ I, ∑ k0 ∈ Ks, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ i ∈ I, ∑ k0 ∈ Ks, ∑ j ∈ I, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ j ∈ I, ∑ l1 ∈ C, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ l1 ∈ C, ∑ j ∈ I, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ l2 ∈ C, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ l2 ∈ C, ∑ j ∈ I, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ l3 ∈ C, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ l3 ∈ C, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; exact Finset.sum_comm)
set_option maxHeartbeats 4000000 in
private lemma d512_strip_union_count {M N P : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hP : 1 ≤ P) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hMbig : 20 * μ < Real.log (M : ℝ)) (Ks : Finset ℝ) (hKs_card : Ks.card ≤ 7) (hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3) : ((∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0))
      ≤ 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := by
  classical
  let C : Finset ℤ := Finset.Icc (-4) 4; have hCcard : C.card = 9 := (by simp [C]); have hCmem : ∀ l : ℤ, |l| ≤ 4 → l ∈ C := (by intro l hl; simp only [C, Finset.mem_Icc]; rw [abs_le] at hl; exact hl); have hCbound : ∀ l ∈ C, |l| ≤ 4 := (by intro l hl; simp only [C, Finset.mem_Icc] at hl; rw [abs_le]; exact hl)
  let strip : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  let stripO : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ strip k0 l1 l2 l3 i j k
  have hpoint : ∀ i j k : ℕ, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := by
    intro i j k
    by_cases hc : ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k
    · rw [if_pos hc]
      obtain ⟨k0, hk0, l1, l2, l3, h1, h2, h3, hs⟩ := hc; have hs1 := hCmem l1 h1; have hs2 := hCmem l2 h2; have hs3 := hCmem l3 h3
      have hsingle1 : (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) ≤ ∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l3' => if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0) (fun l3' hl3' => by split_ifs <;> norm_num) hs3
      have hsingle2 : (∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0)) ≤ ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l2' => ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0)) (fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hs2
      have hsingle3 : (∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0)) ≤ ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l1' => ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0)) (fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hs1
      have hsingle4 : (∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0)) ≤ ∑ k0' ∈ Ks, ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := Ks) (f := fun k0' => ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then (1 : ℝ) else 0)) (fun k0' hk0' => Finset.sum_nonneg fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hk0
      have hsingle0 : ((1 : ℝ)) ≤ (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := (by rw [if_pos hs]); linarith
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun k0 _ => Finset.sum_nonneg fun l1 _ => Finset.sum_nonneg fun l2 _ => Finset.sum_nonneg fun l3 _ => by split_ifs <;> norm_num
  have hswap : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := by
    calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
        ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpoint i j k
      _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)) := d512_sum7_swap (Finset.Icc 1 N) Ks C (fun i j k k0 l1 l2 l3 => if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)
  have htuple : ∀ k0 ∈ Ks, ∀ l1 ∈ C, ∀ l2 ∈ C, ∀ l3 ∈ C, (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
        ≤ 10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := by
    intro k0 hk0 l1 hl1 l2 hl2 l3 hl3
    have hb := hKs_bounds k0 hk0
    by_cases hzero : l1 = 0 ∧ l2 = 0 ∧ l3 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hzero
      have hfalse : ∀ i j k : ℕ, ¬ strip k0 0 0 0 i j k := by
        intro i j k hs; simp only [strip, Int.cast_zero, zero_mul, add_zero, zero_sub, abs_neg] at hs; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (show 1 ≤ M by omega)); have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1; have hnonneg : 0 ≤ k0 * Real.log (M : ℝ) := mul_nonneg (by linarith [hb.1]) hlog; have habs : k0 * Real.log (M : ℝ) ≤ μ := (by simpa [abs_of_nonneg hnonneg] using hs)
        have h1 : (1 / 20 : ℝ) * Real.log (M : ℝ) ≤ k0 * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hb.1 hlog
        linarith [hMbig, habs, h1]
      have hfalseO : ∀ i j k : ℕ, ¬ stripO k0 0 0 0 i j k := fun i j k h => hfalse i j k h.2.2.2
      have hsum0 : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 0 0 0 i j k then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
        rw [if_neg (hfalseO i j k)]
      rw [hsum0]; have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; positivity
    · have hnot : l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0 := (by tauto); have h1 := hCbound l1 hl1; have h2 := hCbound l2 hl2; have h3 := hCbound l3 hl3; simpa only [stripO, strip] using d512_strip_count hnot h1 h2 h3 hM hN hP (le_trans (by norm_num) hb.1) hμ0 hμ1
  calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
      = (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        have hiff : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k) ↔ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k := by
          constructor
          · rintro ⟨h1, h2, h3, k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨k0, hk0, l1, l2, l3, a, b, c, h1, h2, h3, hs⟩
          · rintro ⟨k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1, k0, hk0, l1, l2, l3, a, b, c, hs.2.2.2⟩
        by_cases h : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k)
        · have h' := hiff.mp h; simp only [if_pos h, if_pos h']
        · have h' : ¬ (∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧
               stripO k0 l1 l2 l3 i j k) := fun hh => h (hiff.mpr hh)
          simp only [if_neg h, if_neg h']
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := hswap
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k0 hk0 => Finset.sum_le_sum fun l1 hl1 => Finset.sum_le_sum fun l2 hl2 => Finset.sum_le_sum fun l3 hl3 => htuple k0 hk0 l1 hl1 l2 hl2 l3 hl3
    _ = (((Ks.card * C.card) * C.card) * C.card : ℕ) * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := (by simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring)
    _ ≤ 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := by
        have hc : (((Ks.card * C.card) * C.card) * C.card : ℕ) ≤ 6000 := (by rw [hCcard]; nlinarith [hKs_card]); have hcR : ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) ≤ 6000 := (by exact_mod_cast hc); have hcoef : 0 ≤ (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := (by have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; positivity)
        calc ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2))
            ≤ 6000 * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcR hcoef
          _ = 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := (by ring)
set_option maxHeartbeats 4000000 in
private lemma d512_strip_union_sum {M N P : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hP : 1 ≤ P) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hMbig : 20 * μ < Real.log (M : ℝ)) (Ks : Finset ℝ) (hKs_card : Ks.card ≤ 7) (hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3) : ((∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := by
  classical
  let C : Finset ℤ := Finset.Icc (-4) 4; have hCcard : C.card = 9 := (by simp [C]); have hCmem : ∀ l : ℤ, |l| ≤ 4 → l ∈ C := (by intro l hl; simp only [C, Finset.mem_Icc]; rw [abs_le] at hl; exact hl); have hCbound : ∀ l ∈ C, |l| ≤ 4 := (by intro l hl; simp only [C, Finset.mem_Icc] at hl; rw [abs_le]; exact hl)
  let strip : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  let stripO : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ strip k0 l1 l2 l3 i j k
  have hpoint : ∀ i j k : ℕ, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
    intro i j k
    by_cases hc : ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k
    · rw [if_pos hc]
      obtain ⟨k0, hk0, l1, l2, l3, h1, h2, h3, hs⟩ := hc; have hs1 := hCmem l1 h1; have hs2 := hCmem l2 h2; have hs3 := hCmem l3 h3
      have hsingle1 : (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) ≤ ∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l3' => if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) (fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs3
      have hsingle2 : (∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l2' => ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs2
      have hsingle3 : (∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l1' => ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs1
      have hsingle4 : (∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ k0' ∈ Ks, ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := Ks) (f := fun k0' => ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun k0' hk0' => Finset.sum_nonneg fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hk0
      have hsingle0 : (1 / ((i:ℝ) * (j:ℝ) * (k:ℝ))) ≤ (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
        rw [if_pos hs]
      linarith
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun k0 _ => Finset.sum_nonneg fun l1 _ => Finset.sum_nonneg fun l2 _ => Finset.sum_nonneg fun l3 _ => by split_ifs <;> [positivity; exact le_rfl]
  have hswap : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
    calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
        ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpoint i j k
      _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) := d512_sum7_swap (Finset.Icc 1 N) Ks C (fun i j k k0 l1 l2 l3 => if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)
  have htuple : ∀ k0 ∈ Ks, ∀ l1 ∈ C, ∀ l2 ∈ C, ∀ l3 ∈ C, (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
        ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
    intro k0 hk0 l1 hl1 l2 hl2 l3 hl3
    have hb := hKs_bounds k0 hk0
    by_cases hzero : l1 = 0 ∧ l2 = 0 ∧ l3 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hzero
      have hfalse : ∀ i j k : ℕ, ¬ strip k0 0 0 0 i j k := by
        intro i j k hs; simp only [strip, Int.cast_zero, zero_mul, add_zero, zero_sub, abs_neg] at hs; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (show 1 ≤ M by omega)); have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1; have hnonneg : 0 ≤ k0 * Real.log (M : ℝ) := mul_nonneg (by linarith [hb.1]) hlog; have habs : k0 * Real.log (M : ℝ) ≤ μ := (by simpa [abs_of_nonneg hnonneg] using hs)
        have h1 : (1 / 20 : ℝ) * Real.log (M : ℝ) ≤ k0 * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hb.1 hlog
        linarith [hMbig, habs, h1]
      have hfalseO : ∀ i j k : ℕ, ¬ stripO k0 0 0 0 i j k := fun i j k h => hfalse i j k h.2.2.2
      have hsum0 : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 0 0 0 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
        rw [if_neg (hfalseO i j k)]
      rw [hsum0]; have hPpos : (0 : ℝ) < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); positivity
    · have hnot : l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0 := (by tauto); have h1 := hCbound l1 hl1; have h2 := hCbound l2 hl2; have h3 := hCbound l3 hl3; simpa only [stripO, strip] using d512_strip_sum hnot h1 h2 h3 hM hN hP (le_trans (by norm_num) hb.1) hμ0 hμ1
  calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      = (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        have hiff : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k) ↔ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k := by
          constructor
          · rintro ⟨h1, h2, h3, k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨k0, hk0, l1, l2, l3, a, b, c, h1, h2, h3, hs⟩
          · rintro ⟨k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1, k0, hk0, l1, l2, l3, a, b, c, hs.2.2.2⟩
        by_cases h : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k)
        · have h' := hiff.mp h; simp only [if_pos h, if_pos h']
        · have h' : ¬ (∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧
               stripO k0 l1 l2 l3 i j k) := fun hh => h (hiff.mpr hh)
          simp only [if_neg h, if_neg h']
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := hswap
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun k0 hk0 => Finset.sum_le_sum fun l1 hl1 => Finset.sum_le_sum fun l2 hl2 => Finset.sum_le_sum fun l3 hl3 => htuple k0 hk0 l1 hl1 l2 hl2 l3 hl3
    _ = (((Ks.card * C.card) * C.card) * C.card : ℕ) * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := (by simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring)
    _ ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
        have hc : (((Ks.card * C.card) * C.card) * C.card : ℕ) ≤ 6000 := (by rw [hCcard]; nlinarith [hKs_card]); have hcR : ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) ≤ 6000 := (by exact_mod_cast hc); have hcoef : 0 ≤ (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := (by have hPpos : (0 : ℝ) < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); positivity)
        calc ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2)
            ≤ 6000 * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hcR hcoef
          _ = 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := (by ring)
private lemma d512_upperC1_eq_512 (ε : ℝ) : upperC1 ε = ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by unfold upperC1; norm_num)
private lemma d512_upperC4_eq_512 (ε : ℝ) : upperC4 ε = (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by unfold upperC4; norm_num)
private lemma d512_upperC1_pos_512 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  rw [d512_upperC1_eq_512]; norm_num; linarith [hε8]
private lemma d512_upperC1_le_one_512 {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 := by
  rw [d512_upperC1_eq_512]; norm_num; linarith [hε]
private lemma d512_upperC4_le_one_512 {ε : ℝ} (hε : 0 < ε) : upperC4 ε ≤ 1 := by
  rw [d512_upperC4_eq_512]; norm_num; linarith [hε]
private lemma d512_roughIndicator_bounds_512 (n z : ℕ) : 0 ≤ Task308.roughIndicator n z ∧ Task308.roughIndicator n z ≤ 1 := by
  unfold Task308.roughIndicator; split_ifs <;> norm_num
private lemma d512_Hcov_proof : ∀ (ε a b c u η : ℝ), 0 < ε → ε ≤ 1 / 10 ^ 8 → 1 ≤ u → 0 ≤ η → u - 1 ≤ η → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) → (upperPrimeCovered ε (a / u) (b / u) (c / u) ↔ upperPrimeCovered ε a b c) := by
  intro ε a b c u η hε hε8 hu hη0 hδ hfar; exact d512_upperPrimeCovered_scale_iff (ε := ε) (a := a) (b := b) (c := c) (u := u) (η := η) hε hε8 hu hη0 hδ hfar
private lemma d512_deletedCond_scale_iff_512 {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := d512_deletedCond_scale_iff hε hε8 hu hη0 hδ d512_Hcov_proof hfar
private lemma d512_bad_cond_strip_512 {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) → ∃ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) ∧ ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| ≤ 100 * η := d512_bad_cond_strip hε hε8 hu hη0 hδ d512_Hcov_proof
private lemma d512_hcut_self_512 {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) : ∀ p : ℕ, (p : ℝ) < (m : ℝ) ^ upperC4 ε → p ≤ m := by
  intro p hp; have hc4 := d512_upperC4_le_one_512 hε; have hmR : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm)
  have hpow : (m : ℝ) ^ upperC4 ε ≤ (m : ℝ) := by
    calc (m : ℝ) ^ upperC4 ε ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmR hc4
      _ = (m : ℝ) := Real.rpow_one _
  exact le_of_lt (by exact_mod_cast lt_of_lt_of_le hp hpow)
private lemma d512_hcut_ext_512 {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) : ∀ p : ℕ, (p : ℝ) < (M : ℝ) ^ upperC4 ε → p ≤ M := by
  intro p hp; have hc4 := d512_upperC4_le_one_512 hε; have hMR : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM)
  have hpow : (M : ℝ) ^ upperC4 ε ≤ (M : ℝ) := by
    calc (M : ℝ) ^ upperC4 ε ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMR hc4
      _ = (M : ℝ) := Real.rpow_one _
  exact le_of_lt (by exact_mod_cast lt_of_lt_of_le hp hpow)
private lemma d512_upperDeletedTriples_eq_ambient_512 {ε W : ℝ} {N' N : ℕ} (hWN' : W ≤ (N':ℝ)) (hN'N : N' ≤ N) (hWc4 : W ^ upperC4 ε ≤ W) : upperDeletedTriples ε W N' = (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N))).filter (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ W ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < W ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log W) (Real.log p.2.1 / Real.log W) (Real.log p.2.2 / Real.log W))) := by
  classical
  ext p; simp only [upperDeletedTriples, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]; constructor
  · rintro ⟨⟨hp1, hp2, hp3⟩, hcond⟩
    exact ⟨⟨⟨hp1.1, le_trans hp1.2 hN'N⟩, ⟨hp2.1, le_trans hp2.2 hN'N⟩, ⟨hp3.1, le_trans hp3.2 hN'N⟩⟩, hcond⟩
  · rintro ⟨⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩, ⟨hp3a, hp3b⟩⟩, hcond⟩
    rcases hcond with ⟨hpr1, hpr2, hpr3, hge, h32, h21, hlt, hnc⟩; have hq1 : p.1 ≤ N' := (by have hle : (p.1 : ℝ) ≤ (N' : ℝ) := le_trans (le_of_lt hlt) (le_trans hWc4 hWN'); exact_mod_cast hle); have hq2 : p.2.1 ≤ N' := le_trans (le_of_lt h21) hq1; have hq3 : p.2.2 ≤ N' := le_trans (le_of_lt h32) hq2
    exact ⟨⟨⟨hp1a, hq1⟩, ⟨hp2a, hq2⟩, ⟨hp3a, hq3⟩⟩, ⟨hpr1, hpr2, hpr3, hge, h32, h21, hlt, hnc⟩⟩
private lemma d512_weight_self_eq_sum_512 {ε : ℝ} (hε : 0 < ε) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m = ∑ p ∈ (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N)))), (if p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ (m:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < (m:ℝ) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log (m:ℝ)) (Real.log p.2.1 / Real.log (m:ℝ)) (Real.log p.2.2 / Real.log (m:ℝ)) then (if p.1 * p.2.1 * p.2.2 ∣ m then Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0) else 0) := by
  classical
  have hm0 : m ≠ 0 := (by omega); have hm1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm); have hcut := d512_hcut_self_512 hε hm; rw [upper_deleted_eq_rough_family ε (m:ℝ) hm0 hcut]; have hc4 := d512_upperC4_le_one_512 hε
  have hpow : (m:ℝ) ^ upperC4 ε ≤ (m:ℝ) := by
    calc (m:ℝ) ^ upperC4 ε ≤ (m:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hc4
      _ = (m:ℝ) := Real.rpow_one _
  rw [d512_upperDeletedTriples_eq_ambient_512 le_rfl hmN hpow, Finset.sum_filter]
private lemma d512_weight_ext_eq_sum_512 {ε : ℝ} (hε : 0 < ε) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (m : ℕ) (hm : 1 ≤ m) : upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m = ∑ p ∈ (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N)))), (if p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ (M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < (M:ℝ) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log (M:ℝ)) (Real.log p.2.1 / Real.log (M:ℝ)) (Real.log p.2.2 / Real.log (M:ℝ)) then (if p.1 * p.2.1 * p.2.2 ∣ m then Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0) else 0) := by
  classical
  have hcut := d512_hcut_ext_512 hε hM; rw [upper_deleted_eq_rough_family ε (M:ℝ) (by omega : m ≠ 0) hcut]; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); have hc4 := d512_upperC4_le_one_512 hε
  have hpow : (M:ℝ) ^ upperC4 ε ≤ (M:ℝ) := by
    calc (M:ℝ) ^ upperC4 ε ≤ (M:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hc4
      _ = (M:ℝ) := Real.rpow_one _
  rw [d512_upperDeletedTriples_eq_ambient_512 le_rfl hMN hpow, Finset.sum_filter]
private lemma d512_card_multiples_Ioc_le_512 (M N d : ℕ) (hd : 0 < d) : ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℝ) ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) + 1) := by
  classical
  by_cases hMN : M ≤ N
  · have hc : ((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card ≤
        (Finset.Ioc (M / d) (N / d)).card := by
      refine Finset.card_le_card_of_injOn (fun m : ℕ => m / d) ?_ ?_
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢; refine ⟨?_, Nat.div_le_div_right hm.1.2⟩; have hdm : d * (m / d) = m := Nat.mul_div_cancel' hm.2; have hle : d * (M / d) ≤ M := (by rw [mul_comm]; exact Nat.div_mul_le_self M d); have hlt : d * (M / d) < d * (m / d) := (by rw [hdm]; exact lt_of_le_of_lt hle hm.1.1); exact Nat.lt_of_mul_lt_mul_left hlt
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hm1 hm2; have h1 : d * (m1 / d) = m1 := Nat.mul_div_cancel' hm1.2; have h2 : d * (m2 / d) = m2 := Nat.mul_div_cancel' hm2.2; rw [← h1, ← h2]; exact congrArg (fun x => d * x) heq
    rw [Nat.card_Ioc] at hc
    have hsub : (N / d - M / d : ℕ) ≤ (N - M) / d + 1 := by
      have h := Nat.add_div_le_div_add_div_add_one M (N - M) d; have hMN' : M + (N - M) = N := (by omega); rw [hMN'] at h; by_cases hle : N / d ≤ M / d
      · have hzero : N / d - M / d = 0 := Nat.sub_eq_zero_of_le hle; rw [hzero]; exact Nat.zero_le _
      · have hlt : M / d ≤ N / d := le_of_not_ge hle; omega
    have hleR : ((N / d - M / d : ℕ) : ℝ) ≤ (((N - M) / d + 1 : ℕ) : ℝ) := (by exact_mod_cast hsub); have hdiv : (((N - M) / d : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := (by rw [le_div_iff₀ (by exact_mod_cast hd)]; have hmul : ((N - M) / d) * d ≤ N - M := Nat.div_mul_le_self (N - M) d; exact_mod_cast hmul); have h4 : (((N - M) / d + 1 : ℕ) : ℝ) = (((N - M) / d : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [h4] at hleR
    have hcR : ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℕ) : ℝ) ≤ ((N / d - M / d : ℕ) : ℝ) := (by exact_mod_cast hc)
    linarith
  · push_neg at hMN
    have hemp : (Finset.Ioc M N).filter (fun m : ℕ => d ∣ m) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro m hm; have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; omega); rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have hdR : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast hd); have hnonneg : 0 ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := (by positivity)
    linarith [show (0:ℝ) ≤ 1 by norm_num]
private lemma d512_rpow_le_iff_log_div_512 {W c x : ℝ} (hW : 1 < W) (hx : 0 < x) : W ^ c ≤ x ↔ c ≤ Real.log x / Real.log W := by
  have hlogW : 0 < Real.log W := Real.log_pos hW; have hWpos : 0 < W := (by linarith)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hWpos c) hx, Real.log_rpow hWpos, le_div_iff₀ hlogW]
private lemma d512_lt_rpow_iff_log_div_512 {W c x : ℝ} (hW : 1 < W) (hx : 0 < x) : x < W ^ c ↔ Real.log x / Real.log W < c := by
  have hlogW : 0 < Real.log W := Real.log_pos hW; have hWpos : 0 < W := (by linarith)
  rw [← Real.log_lt_log_iff hx (Real.rpow_pos_of_pos hWpos c), Real.log_rpow hWpos, div_lt_iff₀ hlogW]
private lemma d512_logdiv_lt_logdiv_iff_512 {x y W : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : 0 < Real.log W) : x < y ↔ Real.log x / Real.log W < Real.log y / Real.log W := by
  rw [div_lt_div_iff₀ hW hW]; constructor
  · intro h; have := Real.log_lt_log hx h; nlinarith
  · intro h; by_contra hge; push_neg at hge; have := Real.log_le_log hy hge; nlinarith
set_option maxHeartbeats 16000000 in
private lemma d512_weight_diff_window_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {η : ℝ} (hη0 : 0 ≤ η) (hηupper : ∀ m ∈ Finset.Ioc M N, Real.log (m:ℝ) / Real.log (M:ℝ) ≤ 1 + η) (hη2 : 100 * η * Real.log (M:ℝ) ≤ 1) (hη3 : 20 * (100 * η * Real.log (M:ℝ)) < Real.log (M:ℝ)) :
    let X := ⌊(N:ℝ) ^ upperC4 ε⌋₊
    let P := ⌊(M:ℝ) ^ upperC1 ε⌋₊
    let μ := 100 * η * Real.log (M:ℝ)
    (∑ m ∈ Finset.Ioc M N, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
      ≤ ((N - M : ℕ) : ℝ) * (60000 * (1 / (P:ℝ) + μ) * (1 + Real.log (N:ℝ)) ^ 2) + 60000 * (μ * (X:ℝ) ^ 3 + (X:ℝ) ^ 2) := by
  intro X P μ
  classical
  have hN1 : 1 ≤ N := (by omega); have hM1 : 1 ≤ M := (by omega); have hM1R : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM1); have hM2R : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith); have hc1pos : 0 < upperC1 ε := d512_upperC1_pos_512 hε hε8; have hc4le : upperC4 ε ≤ 1 := d512_upperC4_le_one_512 hε; have hc4pos : 0 < upperC4 ε := (by unfold upperC4; norm_num; linarith [hε]); have hc4third : upperC4 ε ≤ 1 / 3 := (by unfold upperC4; norm_num; linarith [hε]); have hNposR : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega)); have hX1 : 1 ≤ X := (by apply Nat.le_floor; have h2 : (1 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN1); simpa using Real.one_le_rpow h2 hc4pos.le)
  have hXleN : X ≤ N := by
    have hXr : (X : ℝ) ≤ (N : ℝ) ^ upperC4 ε := Nat.floor_le (Real.rpow_pos_of_pos hNposR _).le
    have hpow : (N : ℝ) ^ upperC4 ε ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hc4le
    rw [Real.rpow_one] at hpow; exact_mod_cast le_trans hXr hpow
  have hP1 : 1 ≤ P := (by apply Nat.le_floor; simpa using Real.one_le_rpow hM1R hc1pos.le); have hμ0 : 0 ≤ μ := (by have : 0 ≤ 100 * η := (by norm_num; linarith); exact mul_nonneg this hlogM.le); have hμ1 : μ ≤ 1 := hη2; let c1e : ℝ := (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε; let c2e : ℝ := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε; let te : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε; let c4e : ℝ := 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε; let Ks : Finset ℝ := ([1/2, c1e, c2e, te, 2 + te, 2 - te, c4e] : List ℝ).toFinset; have hKs_card : Ks.card ≤ 7 := (by have h := List.toFinset_card_le ([1/2, c1e, c2e, te, 2 + te, 2 - te, c4e] : List ℝ); simpa [Ks] using h); have hc1e : c1e = ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) := rfl; have hc2e : c2e = ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) := rfl; have hte : te = (2 * (1 / 16 - 1 / 10 ^ 5) - ε) := rfl; have hc4e : c4e = (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) := rfl
  have hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3 := by
    have h12 : (1 : ℝ) / 20 ≤ (1/2 : ℝ) ∧ (1/2 : ℝ) ≤ 3 := (by norm_num); have hb0 : ∀ x : ℝ, 1 / 20 + 1 / 10 ^ 8 ≤ x ∧ x ≤ 3 → (1 : ℝ) / 20 ≤ x - ε ∧ x - ε ≤ 3 := (by intro x hx; constructor <;> linarith [hx.1, hx.2, hε, hε8])
    have hc1b : (1 : ℝ) / 20 ≤ c1e ∧ c1e ≤ 3 := by
      have h := hb0 ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 ≤ 3 := (by norm_num); linarith)
      simpa [c1e] using h
    have hc2b : (1 : ℝ) / 20 ≤ c2e ∧ c2e ≤ 3 := by
      have h := hb0 ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 ≤ 3 := (by norm_num); linarith)
      simpa [c2e] using h
    have hteb : (1 : ℝ) / 20 ≤ te ∧ te ≤ 3 := by
      have h := hb0 (2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      simpa [te] using h
    have h2pb : (1 : ℝ) / 20 ≤ 2 + te ∧ 2 + te ≤ 3 := by
      have h := hb0 (2 + 2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 + 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 + 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      dsimp only [te]; constructor <;> linarith [h.1, h.2]
    have h2mb : (1 : ℝ) / 20 ≤ 2 - te ∧ 2 - te ≤ 3 := by
      have h := hb0 (2 - 2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 - 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 - 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      dsimp only [te]; constructor <;> linarith [h.1, h.2]
    have hc4b : (1 : ℝ) / 20 ≤ c4e ∧ c4e ≤ 3 := by
      have h := hb0 (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 ≤ 3 := (by norm_num); linarith)
      simpa [c4e] using h
    intro k hk; simp only [Ks, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h12
    · exact hc1b
    · exact hc2b
    · exact hteb
    · exact h2pb
    · exact h2mb
    · exact hc4b
  let amb : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N))
  let Cond : ℝ → (Σ _ : ℕ, Σ _ : ℕ, ℕ) → Prop := fun W p => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ W ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < W ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log W) (Real.log p.2.1 / Real.log W) (Real.log p.2.2 / Real.log W)
  let d : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let B : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → Prop := fun p => P ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ X ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  have hbad_subset : ∀ m ∈ Finset.Ioc M N, ∀ p ∈ amb, Cond (m:ℝ) p ≠ Cond (M:ℝ) p → B p := by
    intro m hm p hp hne
    have hMltm : M < m := (Finset.mem_Ioc.mp hm).1
    have hmp : (M:ℝ) < (m:ℝ) := (by exact_mod_cast hMltm)
    have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hWm : 1 < (m : ℝ) := (by linarith)
    have hWM : 1 < (M : ℝ) := (by linarith)
    have hu1 : 1 ≤ Real.log (m:ℝ) / Real.log (M:ℝ) := (by rw [le_div_iff₀ hlogM]; simpa using Real.log_le_log (by linarith : (0:ℝ) < M) hmp.le)
    have hδ : Real.log (m:ℝ) / Real.log (M:ℝ) - 1 ≤ η := (by have := hηupper m hm; linarith)
    have hor : Cond (m:ℝ) p ∨ Cond (M:ℝ) p := (by by_contra h; push_neg at h; exact hne (propext ⟨fun a => absurd a h.1, fun a => absurd a h.2⟩))
    have hprimes : p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime := by
      rcases hor with h | h
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hp1pos : (0 : ℝ) < (p.1 : ℝ) := (by have := hprimes.1.two_le; exact_mod_cast (show (0:ℕ) < p.1 by omega))
    have hp2pos : (0 : ℝ) < (p.2.1 : ℝ) := (by have := hprimes.2.1.two_le; exact_mod_cast (show (0:ℕ) < p.2.1 by omega))
    have hp3pos : (0 : ℝ) < (p.2.2 : ℝ) := (by have := hprimes.2.2.two_le; exact_mod_cast (show (0:ℕ) < p.2.2 by omega))
    have hlogp1 : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.1 by exact hprimes.1.one_lt))
    have hlogp2 : 0 < Real.log (p.2.1 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.2.1 by exact hprimes.2.1.one_lt))
    have hlogp3 : 0 < Real.log (p.2.2 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.2.2 by exact hprimes.2.2.one_lt))
    let a : ℝ := Real.log (p.1 : ℝ) / Real.log (M : ℝ)
    let b : ℝ := Real.log (p.2.1 : ℝ) / Real.log (M : ℝ)
    let c : ℝ := Real.log (p.2.2 : ℝ) / Real.log (M : ℝ)
    let u : ℝ := Real.log (m : ℝ) / Real.log (M : ℝ)
    have habc_div : ∀ x : ℝ, 0 < x → Real.log x / Real.log (m : ℝ) = (Real.log x / Real.log (M : ℝ)) / u := by
      intro x hx
      simp only [u]
      field_simp [hlogM.ne', hmlog.ne']
    have hm_iff : Cond (m:ℝ) p ↔ (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) := by
      have hlog1 : Real.log (p.1 : ℝ) / Real.log (m:ℝ) = a / u := habc_div (p.1:ℝ) hp1pos
      have hlog2 : Real.log (p.2.1 : ℝ) / Real.log (m:ℝ) = b / u := habc_div (p.2.1:ℝ) hp2pos
      have hlog3 : Real.log (p.2.2 : ℝ) / Real.log (m:ℝ) = c / u := habc_div (p.2.2:ℝ) hp3pos
      have hge : ((m:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ)) ↔ upperC1 ε ≤ c / u := (by rw [d512_rpow_le_iff_log_div_512 hWm hp3pos, hlog3])
      have hlt1 : ((p.1 : ℝ) < (m:ℝ) ^ upperC4 ε) ↔ a / u < upperC4 ε := (by rw [d512_lt_rpow_iff_log_div_512 hWm hp1pos, hlog1])
      have ho1 : (p.2.2 < p.2.1) ↔ (c / u < b / u) := (by have h1 : ((p.2.2 : ℝ) < (p.2.1 : ℝ)) ↔ p.2.2 < p.2.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h1, d512_logdiv_lt_logdiv_iff_512 hp3pos hp2pos hmlog, hlog3, hlog2])
      have ho2 : (p.2.1 < p.1) ↔ (b / u < a / u) := (by have h2 : ((p.2.1 : ℝ) < (p.1 : ℝ)) ↔ p.2.1 < p.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, d512_logdiv_lt_logdiv_iff_512 hp2pos hp1pos hmlog, hlog2, hlog1])
      have hcov : (¬ upperPrimeCovered ε (Real.log p.1 / Real.log (m:ℝ)) (Real.log p.2.1 / Real.log (m:ℝ)) (Real.log p.2.2 / Real.log (m:ℝ))) ↔ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u) := by
        rw [hlog1, hlog2, hlog3]
      simp only [Cond]
      rw [hge, ho1, ho2, hlt1, hcov]
      exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, fun h => ⟨hprimes.1, hprimes.2.1, hprimes.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    have hM_iff : Cond (M:ℝ) p ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := by
      have hge : ((M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ)) ↔ upperC1 ε ≤ c := (by rw [d512_rpow_le_iff_log_div_512 hWM hp3pos])
      have hlt1 : ((p.1 : ℝ) < (M:ℝ) ^ upperC4 ε) ↔ a < upperC4 ε := (by rw [d512_lt_rpow_iff_log_div_512 hWM hp1pos])
      have ho1 : (p.2.2 < p.2.1) ↔ c < b := (by have h2 : ((p.2.2 : ℝ) < (p.2.1 : ℝ)) ↔ p.2.2 < p.2.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, d512_logdiv_lt_logdiv_iff_512 hp3pos hp2pos hlogM])
      have ho2 : (p.2.1 < p.1) ↔ b < a := (by have h2 : ((p.2.1 : ℝ) < (p.1 : ℝ)) ↔ p.2.1 < p.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, d512_logdiv_lt_logdiv_iff_512 hp2pos hp1pos hlogM])
      simp only [Cond]
      rw [hge, ho1, ho2, hlt1]
      exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, fun h => ⟨hprimes.1, hprimes.2.1, hprimes.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    have hne_log : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) := by
      intro heq
      apply hne
      rw [hm_iff, hM_iff, heq]
    have hstrip := d512_bad_cond_strip_512 hε hε8 hu1 hη0 hδ hne_log
    obtain ⟨k0, hk0, l1, l2, l3, hl1, hl2, hl3, hb⟩ := hstrip
    have hgeM : (M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) := by
      rcases hor with h | h
      · have := h.2.2.2.1
        have hr : (M:ℝ) ^ upperC1 ε ≤ (m:ℝ) ^ upperC1 ε := Real.rpow_le_rpow (by linarith) hmp.le hc1pos.le
        linarith
      · exact h.2.2.2.1
    have hPle : P ≤ p.2.2 := (by have h := le_trans (Nat.floor_le (by positivity : (0:ℝ) ≤ (M:ℝ) ^ upperC1 ε)) hgeM; simpa using (Nat.le_floor h))
    have ho32 : p.2.2 ≤ p.2.1 := by
      rcases hor with h | h
      · exact le_of_lt h.2.2.2.2.1
      · exact le_of_lt h.2.2.2.2.1
    have ho21 : p.2.1 ≤ p.1 := by
      rcases hor with h | h
      · exact le_of_lt h.2.2.2.2.2.1
      · exact le_of_lt h.2.2.2.2.2.1
    have hp1leX : p.1 ≤ X := by
      rcases hor with h | h
      · have hlt : (p.1:ℝ) < (m:ℝ) ^ upperC4 ε := h.2.2.2.2.2.2.1
        have hmN : (m:ℝ) ≤ (N:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2)
        have hpow : (m:ℝ) ^ upperC4 ε ≤ (N:ℝ) ^ upperC4 ε := Real.rpow_le_rpow (by linarith) hmN hc4pos.le
        exact Nat.le_floor (le_of_lt (lt_of_lt_of_le hlt hpow))
      · have hlt : (p.1:ℝ) < (M:ℝ) ^ upperC4 ε := h.2.2.2.2.2.2.1
        have hMN' : (M:ℝ) ≤ (N:ℝ) := (by exact_mod_cast hMN)
        have hpow : (M:ℝ) ^ upperC4 ε ≤ (N:ℝ) ^ upperC4 ε := Real.rpow_le_rpow (by linarith) hMN' hc4pos.le
        exact Nat.le_floor (le_of_lt (lt_of_lt_of_le hlt hpow))
    refine ⟨hPle, ho32, ho21, hp1leX, ?_⟩
    have hbM : |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ := by
      simp only [a, b, c] at hb
      have hmul := mul_le_mul_of_nonneg_right hb hlogM.le
      have hB : (l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)
          = ((l1:ℝ) * (Real.log (p.1:ℝ) / Real.log (M:ℝ)) + (l2:ℝ) * (Real.log (p.2.1:ℝ) / Real.log (M:ℝ)) + (l3:ℝ) * (Real.log (p.2.2:ℝ) / Real.log (M:ℝ)) - k0) * Real.log (M:ℝ) := by
        field_simp [hlogM.ne']
      have heq : |(l1:ℝ) * (Real.log (p.1:ℝ) / Real.log (M:ℝ)) + (l2:ℝ) * (Real.log (p.2.1:ℝ) / Real.log (M:ℝ)) + (l3:ℝ) * (Real.log (p.2.2:ℝ) / Real.log (M:ℝ)) - k0| * Real.log (M:ℝ)
          = |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| := by
        rw [hB, abs_mul, abs_of_pos hlogM]
      rw [heq] at hmul
      simpa [μ] using hmul
    have hk0mem : k0 ∈ Ks := (by simp only [Ks, c1e, c2e, te, c4e, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; exact hk0)
    exact ⟨k0, hk0mem, l1, l2, l3, hl1, hl2, hl3, hbM⟩
  have hdiff : ∀ m ∈ Finset.Ioc M N, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|
      ≤ ∑ p ∈ amb, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (by have := (Finset.mem_Ioc.mp hm).1; omega)
    have hmN : m ≤ N := (Finset.mem_Ioc.mp hm).2
    rw [d512_weight_self_eq_sum_512 hε hm1 hmN, d512_weight_ext_eq_sum_512 hε hM1 hMN m hm1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    by_cases hc : Cond (m:ℝ) p = Cond (M:ℝ) p
    · rw [if_neg (not_not.mpr hc)]
      have hpc : Cond (m:ℝ) p ↔ Cond (M:ℝ) p := Iff.of_eq hc; by_cases hA : Cond (m:ℝ) p
      · have hB : Cond (M:ℝ) p := hpc.mp hA; rw [if_pos hA, if_pos hB, sub_self, abs_zero]
      · have hB : ¬ Cond (M:ℝ) p := fun h => hA (hpc.mpr h); rw [if_neg hA, if_neg hB, sub_self, abs_zero]
    · rw [if_pos hc]
      by_cases hdm : d p ∣ m
      · have hratio : (if d p ∣ m then (1:ℝ) else 0) = 1 := if_pos hdm
        have hAb : (if Cond (m:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) ∈ Set.Icc (0:ℝ) 1 := by
          by_cases hA : Cond (m:ℝ) p
          · rw [if_pos hA, if_pos hdm]; exact d512_roughIndicator_bounds_512 _ _
          · rw [if_neg hA]; norm_num
        have hBb : (if Cond (M:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) ∈ Set.Icc (0:ℝ) 1 := by
          by_cases hB : Cond (M:ℝ) p
          · rw [if_pos hB, if_pos hdm]; exact d512_roughIndicator_bounds_512 _ _
          · rw [if_neg hB]; norm_num
        rw [hratio, abs_le]; constructor <;> linarith [hAb.1, hAb.2, hBb.1, hBb.2]
      · have hratio : (if d p ∣ m then (1:ℝ) else 0) = 0 := if_neg hdm
        have hA0 : (if Cond (m:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) = 0 := by
          by_cases hA : Cond (m:ℝ) p
          · rw [if_pos hA, if_neg hdm]
          · rw [if_neg hA]
        have hB0 : (if Cond (M:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) = 0 := by
          by_cases hB : Cond (M:ℝ) p
          · rw [if_pos hB, if_neg hdm]
          · rw [if_neg hB]
        rw [hratio, hA0, hB0, sub_self, abs_zero]
  calc ∑ m ∈ Finset.Ioc M N,
        |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|
      ≤ ∑ m ∈ Finset.Ioc M N, ∑ p ∈ amb, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := Finset.sum_le_sum hdiff
    _ = ∑ p ∈ amb, ∑ m ∈ Finset.Ioc M N, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ amb, (if B p then ∑ m ∈ Finset.Ioc M N, (if d p ∣ m then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hB : B p
        · rw [if_pos hB]
          refine Finset.sum_le_sum fun m hm => ?_; by_cases hc : Cond (m:ℝ) p ≠ Cond (M:ℝ) p
          · rw [if_pos hc]
          · rw [if_neg hc]; split_ifs <;> norm_num
        · rw [if_neg hB]
          have hz : (∑ m ∈ Finset.Ioc M N, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1:ℝ) else 0) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hnc : ¬ (Cond (m:ℝ) p ≠ Cond (M:ℝ) p) := fun hc => hB (hbad_subset m hm p hp hc)
            rw [if_neg hnc]
          rw [hz]
    _ = ∑ p ∈ amb, (if B p then (((Finset.Ioc M N).filter (fun m : ℕ => d p ∣ m)).card : ℝ) else 0) := (by refine Finset.sum_congr rfl fun p hp => ?_; congr 1; rw [Finset.sum_boole])
    _ ≤ ∑ p ∈ amb, (if B p then (((N - M : ℕ) : ℝ) / (d p : ℝ) + 1) else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_; by_cases hB : B p
        · rw [if_pos hB, if_pos hB]; apply d512_card_multiples_Ioc_le_512; have hp' : p ∈ amb := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp'; have h1 : 1 ≤ p.1 := (by rcases hp' with ⟨hp1, -⟩; exact hp1.1); have h2 : 1 ≤ p.2.1 := (by rcases hp' with ⟨-, hp2, -⟩; exact hp2.1); have h3 : 1 ≤ p.2.2 := (by rcases hp' with ⟨-, -, hp3⟩; exact hp3.1); exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        · rw [if_neg hB, if_neg hB]
    _ = ((N - M : ℕ) : ℝ) * (∑ p ∈ amb, (if B p then (1 / (d p : ℝ)) else 0)) + ∑ p ∈ amb, (if B p then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hB : B p <;> simp [hB] <;> ring
    _ ≤ ((N - M : ℕ) : ℝ) * (60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) + 60000 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
        have hHnonneg : 0 ≤ ((N - M : ℕ) : ℝ) := Nat.cast_nonneg _
        have hbig : 20 * μ < Real.log (M : ℝ) := hη3
        have hsubX : ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) ⊆ amb := by
          intro p hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1, le_trans hp.1.2 hXleN⟩, ⟨hp.2.1.1, le_trans hp.2.1.2 hXleN⟩, ⟨hp.2.2.1, le_trans hp.2.2.2 hXleN⟩⟩
        have hlogXle : Real.log (X : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hX1) (by exact_mod_cast hXleN)
        have hsum1 : (∑ p ∈ amb, (if B p then (1 / (d p : ℝ)) else 0))
            ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have hfilter : ∀ p ∈ amb, p ∉ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) → (if B p then (1 / (d p : ℝ)) else 0) = 0 := by
            intro p hp hpn
            have hnotB : ¬ B p := by
              intro hB; apply hpn; have hp' := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp' ⊢
              exact ⟨⟨hp'.1.1, hB.2.2.2.1⟩, ⟨hp'.2.1.1, le_trans hB.2.2.1 hB.2.2.2.1⟩, ⟨hp'.2.2.1, le_trans hB.2.1 (le_trans hB.2.2.1 hB.2.2.2.1)⟩⟩
            simp [hnotB]
          rw [← Finset.sum_subset hsubX hfilter]
          have hstep : (∑ p ∈ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))), (if B p then (1 / (d p : ℝ)) else 0))
              = ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 X, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun j hj => ?_
            refine Finset.sum_congr rfl fun k hk => ?_
            have hiX : i ≤ X := (Finset.mem_Icc.mp hi).2
            simp only [B, d, hiX, and_true, true_and]
            split_ifs with hh
            · push_cast; ring
            · rfl
          rw [hstep]
          have hstrip := d512_strip_union_sum hM hX1 hP1 hμ0 hμ1 hbig Ks hKs_card hKs_bounds
          have hcoef : 0 ≤ 60000 * (1 / (P : ℝ) + μ) := (by have : 0 ≤ 1 / (P : ℝ) := (by positivity); positivity)
          have hsq : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 := (by have h0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1); nlinarith only [hlogXle, h0])
          exact le_trans hstrip (mul_le_mul_of_nonneg_left hsq hcoef)
        have hsum2 : (∑ p ∈ amb, (if B p then (1 : ℝ) else 0))
            ≤ 60000 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
          have hfilter : ∀ p ∈ amb, p ∉ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) → (if B p then (1 : ℝ) else 0) = 0 := by
            intro p hp hpn
            have hnotB : ¬ B p := by
              intro hB; apply hpn; have hp' := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp' ⊢
              exact ⟨⟨hp'.1.1, hB.2.2.2.1⟩, ⟨hp'.2.1.1, le_trans hB.2.2.1 hB.2.2.2.1⟩, ⟨hp'.2.2.1, le_trans hB.2.1 (le_trans hB.2.2.1 hB.2.2.2.1)⟩⟩
            simp [hnotB]
          rw [← Finset.sum_subset hsubX hfilter]
          have hstep : (∑ p ∈ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))), (if B p then (1 : ℝ) else 0))
              = ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 X, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun j hj => ?_
            refine Finset.sum_congr rfl fun k hk => ?_
            have hiX : i ≤ X := (Finset.mem_Icc.mp hi).2
            simp [B, hiX]
          rw [hstep]
          exact d512_strip_union_count hM hX1 hP1 hμ0 hμ1 hbig Ks hKs_card hKs_bounds
        nlinarith only [mul_le_mul_of_nonneg_left hsum1 hHnonneg, hsum2]

private lemma d512_upperC1_le_one_asm {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 := by
  unfold upperC1; norm_num; linarith [hε]
private lemma d512_upperC4_pos_asm {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4; norm_num; linarith [hε8]
private lemma d512_upperC4_le_one_asm {ε : ℝ} (hε : 0 < ε) : upperC4 ε ≤ 1 := by
  unfold upperC4; norm_num; linarith [hε]
private lemma d512_three_mul_upperC4_le_asm {ε : ℝ} (hε : 0 < ε) : 3 * upperC4 ε ≤ 1 - upperC1 ε := by
  unfold upperC4 upperC1; norm_num; linarith [hε]
private lemma d512_abs_sum_Ioc_le_blocks (f : ℕ → ℝ) (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : |∑ m ∈ Finset.Ioc Y0 T, f m|
      ≤ ∑ i ∈ Finset.range K, |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) T), f m| := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsplit := Finset.Ioc_union_Ioc_eq_Ioc hY0MK (le_of_lt hlastK)
      have hdisj : Disjoint (Finset.Ioc Y0 (Mfun K)) (Finset.Ioc (Mfun K) T) := Finset.Ioc_disjoint_Ioc_of_le le_rfl
      rw [← hsplit, Finset.sum_union hdisj]
      calc |(∑ m ∈ Finset.Ioc Y0 (Mfun K), f m) + ∑ m ∈ Finset.Ioc (Mfun K) T, f m|
          ≤ |∑ m ∈ Finset.Ioc Y0 (Mfun K), f m| + |∑ m ∈ Finset.Ioc (Mfun K) T, f m| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.range K, |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) (Mfun K)), f m|) + |∑ m ∈ Finset.Ioc (Mfun K) T, f m| := add_le_add hih le_rfl
        _ = ∑ i ∈ Finset.range (K+1), |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) T), f m| := by
            rw [Finset.sum_range_succ]; congr 1
            · refine Finset.sum_congr rfl fun i hi => ?_; have hiK : i < K := Finset.mem_range.mp hi; have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl; have hltT : Mfun (i+1) < T := hmin (i+1) (by omega); rw [min_eq_left hle, min_eq_left (le_of_lt hltT)]
            · have hlast' : T ≤ Mfun (K+1) := hlast; rw [min_eq_right hlast']
private lemma d512_sum_blocks_eq_card (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : ∑ i ∈ Finset.range K, (min (Mfun (i+1)) T - Mfun i) = T - Y0 := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsum_eq : ∑ i ∈ Finset.range K, (min (Mfun (i+1)) T - Mfun i)
          = ∑ i ∈ Finset.range K, (min (Mfun (i+1)) (Mfun K) - Mfun i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiK : i < K := Finset.mem_range.mp hi
        have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl
        have hltT : Mfun (i+1) < T := hmin (i+1) (by omega)
        rw [min_eq_left (le_of_lt hltT), min_eq_left hle]
      have hlast' : T ≤ Mfun (K+1) := hlast
      rw [Finset.sum_range_succ, min_eq_right hlast', hsum_eq, hih]
      omega
private lemma d512_sum_blocks_card_filter (P : ℕ → Prop) [DecidablePred P] (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter P).card)
      = (((Finset.Ioc Y0 T).filter P).card) := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsum_eq : ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter P).card)
          = ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) (Mfun K))).filter P).card) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiK : i < K := Finset.mem_range.mp hi
        have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl
        have hltT : Mfun (i+1) < T := hmin (i+1) (by omega)
        rw [min_eq_left (le_of_lt hltT), min_eq_left hle]
      have hlast' : T ≤ Mfun (K+1) := hlast
      have hdisj0 : Disjoint (Finset.Ioc Y0 (Mfun K)) (Finset.Ioc (Mfun K) T) := Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hunion : (Finset.Ioc Y0 T).filter P
          = ((Finset.Ioc Y0 (Mfun K)).filter P) ∪ ((Finset.Ioc (Mfun K) T).filter P) := by
        rw [← Finset.Ioc_union_Ioc_eq_Ioc hY0MK (le_of_lt hlastK), Finset.filter_union]
      have hdisj : Disjoint ((Finset.Ioc Y0 (Mfun K)).filter P) ((Finset.Ioc (Mfun K) T).filter P) := Finset.disjoint_filter_filter hdisj0
      rw [Finset.sum_range_succ, min_eq_right hlast', hsum_eq, hih]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
private lemma d512_log_le_sqrt_asm {u : ℝ} (hu : 0 ≤ u) : Real.log u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := (by rw [← hsq, Real.log_pow]; norm_num)
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    linarith
private lemma d512_power_saving_asm {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (A : ℝ) (hA : 0 < A) (C1 : ℝ) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → C1 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  set s : ℝ := 11 / 20 + ε with hs; set c : ℝ := upperC1 ε with hc; have hc0 : 0 < c := (by rw [hc]; unfold upperC1; norm_num; linarith); have hs0 : 0 < s := (by rw [hs]; linarith); have hlo := (isLittleO_log_rpow_rpow_atTop A (mul_pos hs0 hc0)).bound (c := 1) one_pos; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlo; refine ⟨max (max N 2) |C1|, fun x hx => ?_⟩; have hx2 : (2:ℝ) ≤ x := le_trans (le_trans (le_max_right N 2) (le_max_left _ _)) hx; have hxN : N ≤ x := le_trans (le_trans (le_max_left N 2) (le_max_left _ _)) hx; have hC1 : |C1| ≤ max (max N 2) |C1| := le_max_right _ _; have hx0 : 0 < x := (by linarith); have hl0 : 0 < Real.log x := Real.log_pos (by linarith); have hb := hN x hxN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hb
  have hlA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hl0 A; have key : x ^ (-(s * c)) ≤ Real.log x ^ (-A) := (by rw [Real.rpow_neg hx0.le, Real.rpow_neg hl0.le]; exact inv_anti₀ hlA hb); have hpow : (x ^ s) ^ (1 - c) = x ^ s * x ^ (-(s * c)) := (by rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; ring_nf); have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _; rw [hpow]
  calc C1 * (x ^ s * x ^ (-(s * c))) ≤ |C1| * (x ^ s * x ^ (-(s * c))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C1| * (x ^ s * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hxs) (abs_nonneg _)
    _ ≤ max (max N 2) |C1| * (x ^ s * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = _ := (by ring)
private lemma d512_sum_filter_eq_Ioc_asm (ε x t : ℝ) (hx0 : 0 ≤ x) (hYt : x ^ (11 / 20 + ε) ≤ t) (ht2Y : t ≤ 2 * x ^ (11 / 20 + ε)) : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
      = Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊ := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _; have ht0 : 0 ≤ t := le_trans hY0 hYt; ext m; simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc]; rw [Nat.le_floor_iff ht0]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; refine ⟨⟨h1, ?_⟩, h2⟩; exact Nat.le_floor (le_trans h2 ht2Y)
set_option maxHeartbeats 16000000 in
private theorem d512_main_asm (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA; set s : ℝ := 11 / 20 + ε with hs; have hs_pos : 0 < s := (by rw [hs]; linarith); have hs_half : (1 / 2 : ℝ) < s := (by rw [hs]; linarith); have hs_le_one : s ≤ 1 := (by rw [hs]; linarith); set A' : ℝ := 2 * A + 10 with hA'def; have hA' : 0 < A' := (by rw [hA'def]; linarith); obtain ⟨C_prof_raw, hC_prof_raw⟩ := upslack_deleted_profile_prefix hω hz hε hε8 A' hA'; obtain ⟨K_lip, hK_lip0, hK_lip⟩ := upslack_deleted_profile_lipschitz hω hz hε hε8; obtain ⟨B_w, hB_w0, hB_w⟩ := d512_priv_weight_bounded hε hε8; obtain ⟨C_cnt_raw, hC_cnt_raw⟩ := d512_priv_repeated_prime_count hε hε8; set C_prof : ℝ := max C_prof_raw 0 with hC_profdef; set C_cnt : ℝ := max C_cnt_raw 0 with hC_ntdef; have hC_prof_nonneg : 0 ≤ C_prof := le_max_right _ _; have hC_cnt_nonneg : 0 ≤ C_cnt := le_max_right _ _; have hC_prof0_ge : C_prof_raw ≤ C_prof := le_max_left _ _; have hC_cnt0_ge : C_cnt_raw ≤ C_cnt := le_max_left _ _; set d : ℝ := upperDeletedIntegral ω ε with hddef; let C1_coef : ℝ := 20000000000000 + B_w * C_cnt + 100000000; let C2_coef : ℝ := 20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 100; have hC1_nonneg : 0 ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg]); have hC2_nonneg : 0 ≤ C2_coef := (by dsimp only [C2_coef]; have h2A : (0:ℝ) ≤ (2 : ℝ) ^ A' := Real.rpow_nonneg (by norm_num) _; nlinarith only [hK_lip0, hC_prof_nonneg, h2A]); obtain ⟨C_ps_raw, hC_ps_raw⟩ := d512_power_saving_asm hε hε8 (2 * A + 3) (by linarith) C1_coef; set C_ps : ℝ := max C_ps_raw 0 with hC_psdef; have hC_ps_ge : C_ps_raw ≤ C_ps := le_max_left _ _; have hC_ps_nonneg : 0 ≤ C_ps := le_max_right _ _
  let C_final : ℝ := max (Real.exp (20000 * (A + 2) ^ 2)) (max (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)))
  refine ⟨C_final, fun x hx t htx htt => ?_⟩; have hx_exp : Real.exp (20000 * (A + 2) ^ 2) ≤ x := le_trans (le_max_left _ _) hx; have hx_4C : 4 * C_prof + 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_ps : C_ps + 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx_fin : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hCfinal_ge : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 1 ≤ C_final := by
    have h4 : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2 ≤ C_final := by
      have h1 := le_max_right (Real.exp (20000 * (A + 2) ^ 2)) (max (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)))
      have h2 := le_max_right (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2))
      have h3 := le_max_right (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)
      have h5 := le_max_right (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)
      dsimp only [C_final]; linarith
    linarith
  have hx4 : (4 : ℝ) ≤ x := (by have h1000 : (20000 * (A + 2) ^ 2) ≥ 0 := (by positivity); have h1 : (1 : ℝ) ≤ Real.exp (20000 * (A + 2) ^ 2) := Real.one_le_exp h1000; linarith); have hx1 : (1 : ℝ) ≤ x := (by linarith); have hxpos : (0 : ℝ) < x := (by linarith)
  have hxlog_big : 20000 * (A + 2) ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx_exp
  have hxlog : 1000 ≤ Real.log x := (by have hA2 : (1:ℝ) ≤ (A + 2) ^ 2 := (by nlinarith only [hA]); nlinarith only [hA2, hxlog_big]); set Y : ℝ := x ^ s with hYdef; have hYpos : 0 < Y := (by rw [hYdef]; positivity); have hY1 : (1 : ℝ) ≤ Y := (by rw [hYdef]; exact Real.one_le_rpow hx1 hs_pos.le)
  have hY2 : (2 : ℝ) ≤ Y := by
    rw [hYdef]; have h1 : (1/2 : ℝ) ≤ s := (by linarith); have h2 : x ^ (1/2 : ℝ) ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 h1
    have h3 : (2 : ℝ) ≤ x ^ (1/2 : ℝ) := by
      rw [show (x : ℝ) ^ (1/2 : ℝ) = Real.sqrt x by rw [Real.sqrt_eq_rpow]]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (2 : ℝ) = Real.sqrt 4 := h4.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    linarith
  set L : ℝ := Real.log Y with hLdef; have hL_eq : L = s * Real.log x := (by rw [hLdef, hYdef, Real.log_rpow hxpos]); have hLpos : 0 < L := (by rw [hLdef]; exact Real.log_pos (by linarith)); have hL_ge : 500 ≤ L := (by rw [hL_eq]; have : (1/2 : ℝ) * 1000 ≤ s * Real.log x := (by apply mul_le_mul hs_half.le hxlog (by norm_num) (by linarith)); linarith); have hL1 : (1 : ℝ) ≤ L := (by linarith); have hLlogx : L ≤ Real.log x := (by rw [hL_eq]; nlinarith only [hs_le_one, hxlog]); have hlog2_le : Real.log 2 ≤ L := (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith); set ρ : ℝ := L ^ (-(A + 2)) / 100000 with hρdef; have hLpow_pos : 0 < L ^ (-(A + 2)) := Real.rpow_pos_of_pos hLpos _; have hρ_pos : 0 < ρ := (by rw [hρdef]; positivity)
  have hLpow_le1 : L ^ (-(A + 2)) ≤ 1 := by
    calc L ^ (-(A + 2)) ≤ L ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 := Real.rpow_zero L
  have hρ_le : ρ ≤ 1 / 100000 := (by rw [hρdef]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hLpow_le1]); have hρ_le_one : ρ ≤ 1 := (by linarith)
  have hY0rho : 2 ≤ Y * ρ := by
    have hLbig : 10000 * (A + 2) ^ 2 ≤ L := (by rw [hL_eq]; have h := mul_le_mul hs_half.le hxlog_big (by positivity) (by linarith); linarith); have hA2pos : (0:ℝ) < A + 2 := (by linarith); have hsqrt_ge : 100 * (A + 2) ≤ Real.sqrt L := (by have h1 : (100 * (A + 2)) ^ 2 ≤ L := (by have : (100 * (A + 2)) ^ 2 = 10000 * (A + 2) ^ 2 := (by ring); linarith); have h2 : (100 * (A + 2)) ≤ Real.sqrt ((100 * (A + 2)) ^ 2) := (by rw [Real.sqrt_sq (by positivity)]); exact le_trans h2 (Real.sqrt_le_sqrt h1)); have hlogL : Real.log L ≤ 2 * Real.sqrt L := d512_log_le_sqrt_asm hLpos.le; have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L; have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
    have hgap : 20 ≤ L - (A + 2) * Real.log L := by
      have h1 : (A + 2) * Real.log L ≤ (A + 2) * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hA2pos.le
      have hbound : (A + 2) * (2 * Real.sqrt L) ≤ L / 50 := by
        have h2A' : 2 * (A + 2) ≤ Real.sqrt L / 50 := (by linarith [hsqrt_ge])
        calc (A + 2) * (2 * Real.sqrt L) = (2 * (A + 2)) * Real.sqrt L := (by ring)
          _ ≤ (Real.sqrt L / 50) * Real.sqrt L := mul_le_mul_of_nonneg_right h2A' hsqrt_nonneg
          _ = L / 50 := (by rw [div_mul_eq_mul_div, ← sq, hsqL])
      have hLge : 20 ≤ L - L / 50 := (by nlinarith [hLbig, hA2pos]); linarith
    have hYeq : Y = Real.exp L := (by rw [hLdef, Real.exp_log hYpos]); have hrho_eq : ρ = Real.exp (-((A + 2) * Real.log L)) / 100000 := (by rw [hρdef]; congr 1; rw [Real.rpow_def_of_pos hLpos]; congr 1; ring); have hexp20 : 100000 * 2 ≤ Real.exp 20 := (by have h3 : (2:ℝ) ≤ Real.exp 1 := (by have := Real.add_one_le_exp (1:ℝ); norm_num at this; linarith); have h4 : (2:ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h3 20; have h5 : (Real.exp 1) ^ 20 = Real.exp 20 := (by rw [← Real.exp_nat_mul]; norm_num); have h6 : (2:ℝ)^20 = 1048576 := (by norm_num); linarith); have hYe : Y * ρ = Real.exp (L - (A + 2) * Real.log L) / 100000 := (by rw [hYeq, hrho_eq, Real.exp_sub]; field_simp; rw [← Real.exp_add]; norm_num); rw [hYe, le_div_iff₀ (by norm_num)]; have : Real.exp 20 ≤ Real.exp (L - (A + 2) * Real.log L) := Real.exp_le_exp.mpr hgap; linarith
  set Q : ℝ := 1 + ρ with hQdef; have hQ1 : 1 < Q := (by rw [hQdef]; linarith); have hQpos : 0 < Q := (by linarith); have hQ_le_two : Q ≤ 2 := (by rw [hQdef]; linarith); have hlogQ_ge : ρ / 2 ≤ Real.log Q := (by rw [hQdef]; have h := Real.le_log_one_add_of_nonneg hρ_pos.le; have h2 : 2 * ρ / (ρ + 2) ≥ ρ / 2 := (by rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith only [hρ_pos, hρ_le_one]); linarith); have hlogQ_pos : 0 < Real.log Q := (by linarith); set Y0 : ℕ := ⌊Y⌋₊ with hY0def; set T : ℕ := ⌊t⌋₊ with hTdef; have hY0_le_T : Y0 ≤ T := (by rw [hY0def, hTdef]; exact Nat.le_floor (le_trans (Nat.floor_le hYpos.le) htx)); have hY0_2 : 2 ≤ Y0 := (by rw [hY0def]; exact Nat.le_floor (by exact_mod_cast hY2)); have hY0_pos : 0 < Y0 := (by omega); have hY0_ge : Y / 2 ≤ (Y0 : ℝ) := (by have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le; have h2 : Y - 1 < (Y0 : ℝ) := (by rw [hY0def]; linarith [Nat.lt_floor_add_one Y]); linarith); have htt' : t ≤ 2 * Y := (by simpa [hs, hYdef] using htt); have ht0 : 0 ≤ t := le_trans hYpos.le htx; have hT_le_2Y : (T : ℝ) ≤ 2 * Y := (by rw [hTdef]; exact le_trans (Nat.floor_le ht0) htt'); have hTle2Ynat : T ≤ ⌊2 * Y⌋₊ := (by rw [hTdef]; exact Nat.le_floor (by exact_mod_cast hT_le_2Y)); set Mfun : ℕ → ℕ := fun i => ⌊(Y0 : ℝ) * Q ^ i⌋₊ with hMfundef; set K : ℕ := ⌈Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q⌉₊ with hKdef; have hM0 : Mfun 0 = Y0 := (by rw [hMfundef]; simp); have hMge_Y0 : ∀ i, Y0 ≤ Mfun i := (by intro i; rw [hMfundef]; apply Nat.le_floor; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0R : (0:ℝ) ≤ (Y0:ℝ) := (by positivity); nlinarith only [hq, hY0R]); have hTY0_pos : 0 < (T : ℝ) / (Y0 : ℝ) := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTR : (1:ℝ) ≤ (T:ℝ) := (by exact_mod_cast (show 1 ≤ T by omega)); exact div_pos (by linarith) hY0R); have hTY_le4 : (T : ℝ) / (Y0 : ℝ) ≤ 4 := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); rw [div_le_iff₀ hY0R]; nlinarith only [hT_le_2Y, hY0_ge]); have hK_ge : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ (K : ℝ) := (by rw [hKdef]; exact Nat.le_ceil _)
  have hK_le : (K : ℝ) ≤ 10 / ρ := by
    have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTY_ge1 : 1 ≤ (T : ℝ) / (Y0 : ℝ) := (by rw [le_div_iff₀ hY0R, one_mul]; exact_mod_cast hY0_le_T)
    have hz0 : 0 ≤ Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := div_nonneg (Real.log_nonneg hTY_ge1) hlogQ_pos.le
    have h1 : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ 6 / ρ := by
      rw [div_le_div_iff₀ hlogQ_pos (by positivity)]
      have hlog_le : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ 3 := by
        calc Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (T : ℝ) / (Y0 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos hTY0_pos
          _ ≤ 3 := (by linarith)
      nlinarith only [hρ_pos, hlog_le, hlogQ_ge]
    have h2 : (K : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q + 1 := Nat.ceil_lt_add_one hz0
    have h3 : (1:ℝ) ≤ 4 / ρ := (by rw [le_div_iff₀ hρ_pos]; linarith); have hsum : (6:ℝ) / ρ + 1 ≤ 10 / ρ := (by have heq : (10:ℝ) / ρ = 6 / ρ + 4 / ρ := (by field_simp; ring); linarith); linarith
  have hMK : T ≤ Mfun K := (by have hz_mul : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (K : ℝ) * Real.log Q := (by have := (div_le_iff₀ hlogQ_pos).mp hK_ge; linarith); have hexp_le : (T : ℝ) / (Y0 : ℝ) ≤ Q ^ K := (by have h1 : (T : ℝ) / (Y0 : ℝ) ≤ Real.exp ((K : ℝ) * Real.log Q) := (by rw [← Real.log_le_iff_le_exp hTY0_pos]; exact hz_mul); have h2 : Real.exp ((K : ℝ) * Real.log Q) = Q ^ K := (by rw [Real.exp_nat_mul (Real.log Q) K, Real.exp_log hQpos]); linarith [h1, h2]); rw [hMfundef]; apply Nat.le_floor; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have := (div_le_iff₀ hY0R).mp hexp_le; simpa [mul_comm] using this)
  have hmin : ∀ i < K, Mfun i < T := by
    intro i hi; have hiz : (i : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := (by by_contra hge; rw [not_lt] at hge; have := (Nat.ceil_le).mpr hge; rw [← hKdef] at this; omega); have hmul : (i : ℝ) * Real.log Q < Real.log ((T : ℝ) / (Y0 : ℝ)) := (by rw [lt_div_iff₀ hlogQ_pos] at hiz; linarith); have hexp_lt : Q ^ i < (T : ℝ) / (Y0 : ℝ) := (by have h1 : Real.exp ((i : ℝ) * Real.log Q) < (T : ℝ) / (Y0 : ℝ) := (by rw [← Real.lt_log_iff_exp_lt hTY0_pos]; exact hmul); have h2 : Real.exp ((i : ℝ) * Real.log Q) = Q ^ i := (by rw [Real.exp_nat_mul (Real.log Q) i, Real.exp_log hQpos]); linarith [h1, h2]); have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hprod : (Y0:ℝ) * Q ^ i < (T:ℝ) := (by have h := mul_lt_mul_of_pos_left hexp_lt hY0R; have hsimp : (Y0:ℝ) * ((T:ℝ)/(Y0:ℝ)) = (T:ℝ) := (by field_simp); linarith [h, hsimp])
    have hfloor_le : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ i := Nat.floor_le (by positivity)
    have hfloor_lt : ⌊(Y0:ℝ) * Q ^ i⌋₊ < T := (by have hltR : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) < (T:ℝ) := lt_of_le_of_lt hfloor_le hprod; exact_mod_cast hltR); simpa [hMfundef] using hfloor_lt
  have hmono : ∀ i < K, Mfun i < Mfun (i+1) := (by intro i hi; rw [hMfundef]; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hz1 : 1 ≤ (Y0:ℝ) * Q ^ i := (by have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0r : 1 ≤ (Y0:ℝ) := (by exact_mod_cast hY0_pos); nlinarith only [hq, hY0r]); have hstep : (Y0:ℝ) * Q ^ i + 1 ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [pow_succ]; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hρY0 : 1 ≤ ρ * (Y0:ℝ) := (by nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hQeq : Q = 1 + ρ := hQdef; nlinarith only [hY0R, hρY0, hq, hQeq, hρ_pos]); have h1 : ((⌊(Y0:ℝ) * Q ^ i⌋₊ + 1 : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ (Y0:ℝ) * Q ^ i); push_cast; linarith [hfl, hstep]); exact Nat.lt_of_succ_le (Nat.le_floor h1))
  have hratio : ∀ i < K, ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
    intro i hi
    have h1 : (Mfun (i+1) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
      have hfl : (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [hMfundef]; exact Nat.floor_le (by positivity)); have hlt : (Y0:ℝ) * Q ^ i < (Mfun i : ℝ) + 1 := (by rw [hMfundef]; exact Nat.lt_floor_add_one _); have hMi_ge : 1 / ρ ≤ (Mfun i : ℝ) := (by have hY0R : (1/ρ : ℝ) ≤ (Y0:ℝ) := (by rw [div_le_iff₀ hρ_pos]; nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hmi : (Y0:ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith); have hz_le : (Y0:ℝ) * Q ^ i ≤ (Mfun i : ℝ) * (1 + ρ) := (by have hρMi : 1 ≤ (Mfun i : ℝ) * ρ := (div_le_iff₀ hρ_pos).mp hMi_ge; nlinarith only [hlt, hρMi]); have hstep : (Y0:ℝ) * Q ^ (i+1) = Q * ((Y0:ℝ) * Q ^ i) := (by rw [pow_succ]; ring)
      calc (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := hfl
        _ = Q * ((Y0:ℝ) * Q ^ i) := hstep
        _ ≤ (1 + ρ) * ((Mfun i : ℝ) * (1 + ρ)) := (by apply mul_le_mul (le_of_eq hQdef) hz_le (by positivity) hQpos.le)
        _ = (1 + ρ)^2 * (Mfun i : ℝ) := (by ring)
        _ ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := (by apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); nlinarith only [hρ_pos, hρ_le_one])
    have h2 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (Mfun (i+1) : ℝ) := (by exact_mod_cast Nat.min_le_left (Mfun (i+1)) T); linarith
  let E1 : ℕ → ℕ → ℝ := fun M Nb => ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2
  let E2 : ℕ → ℝ := fun M => 1800000 * (M : ℝ) ^ (3 * upperC4 ε)
  let E3 : ℕ → ℕ → ℝ := fun M Nb => B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℕ) : ℝ)
  let E4 : ℕ → ℝ := fun M => 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2; let E5 : ℕ → ℝ := fun M => 2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A'); let E6 : ℕ → ℕ → ℝ := fun M Nb => 2187 * ρ * ((Nb - M : ℕ) : ℝ) / L; have hY4 : 4 ≤ Y0 := (by rw [hY0def]; apply Nat.le_floor; have hY8 : (4 : ℝ) ≤ Y := (by have h1 : (4 : ℝ) ≤ Real.exp 500 := (by have := Real.add_one_le_exp (500 : ℝ); norm_num at this ⊢; linarith); have h2 : Real.exp 500 ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge; have h3 : Real.exp L = Y := (by rw [hLdef, Real.exp_log hYpos]); linarith); exact_mod_cast hY8)
  have hblock : ∀ (M Nb : ℕ), 4 ≤ M → Y0 ≤ M → M ≤ Nb → (Nb : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ) → Y / 2 ≤ (M : ℝ) → (Nb : ℝ) ≤ 2 * Y → (Nb : ℝ) ≤ (T : ℝ) → |∑ m ∈ Finset.Ioc M Nb, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
        ≤ E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb := by
    intro M Nb hM4 hMY0 hMNb hNbM hMY hNb2Y hNbT
    have hM2 : 2 ≤ M := (by omega)
    have hM4R : (4 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM4)
    have hMNbR : (M : ℝ) ≤ (Nb : ℝ) := (by exact_mod_cast hMNb)
    have hMpos : (0 : ℝ) < (M : ℝ) := (by linarith)
    have hNbpos : (0 : ℝ) < (Nb : ℝ) := (by linarith)
    have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hlogM_ge : L / 2 ≤ Real.log (M : ℝ) := (by have h1 : Real.log (Y / 2) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMY; have h2 : Real.log (Y / 2) = L - Real.log 2 := (by rw [Real.log_div hYpos.ne' (by norm_num), hLdef]); have hlog2_le1 : Real.log 2 ≤ 1 := (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith); have hlog2half : Real.log 2 ≤ L / 2 := (by linarith [hlog2_le1, hL_ge]); linarith)
    have hlogMleL : Real.log (M : ℝ) ≤ 2 * L := (by have h1 : (M : ℝ) ≤ 2 * Y := (by have hmT : (M : ℝ) ≤ (T : ℝ) := (by exact_mod_cast (le_trans hMNb (by exact_mod_cast hNbT))); linarith [hT_le_2Y]); have h2 : Real.log (M : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hMpos h1; rw [Real.log_mul (by norm_num) hYpos.ne'] at h2; linarith)
    let g : ℕ → ℝ := fun m => Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L
    let Um : ℕ → ℝ := fun m => upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m
    let Vm : ℕ → ℝ := fun m => upperK ε (M : ℝ) m - upperKept ε (M : ℝ) m
    let η : ℝ := Real.log (Nb : ℝ) / Real.log (M : ℝ) - 1
    have hη0 : 0 ≤ η := (by dsimp only [η]; rw [sub_nonneg, le_div_iff₀ hlogMpos]; have h := Real.log_le_log hMpos (by exact_mod_cast hMNb : (M:ℝ) ≤ (Nb:ℝ)); have h0 := Real.log_pos (by linarith [hM4R]); linarith)
    have hηupper : ∀ m ∈ Finset.Ioc M Nb, Real.log (m : ℝ) / Real.log (M : ℝ) ≤ 1 + η := by
      intro m hm; have hmle : (m : ℝ) ≤ (Nb : ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); have hmpos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have h1 : Real.log (m : ℝ) ≤ Real.log (Nb : ℝ) := Real.log_le_log hmpos hmle; dsimp only [η]
      rw [show (1 : ℝ) + (Real.log (Nb : ℝ) / Real.log (M : ℝ) - 1) = Real.log (Nb : ℝ) / Real.log (M : ℝ) by ring]
      exact div_le_div_of_nonneg_right h1 hlogMpos.le
    have hμ_le : 100 * η * Real.log (M : ℝ) ≤ 300 * ρ := by
      have h1 : η * Real.log (M : ℝ) = Real.log ((Nb : ℝ) / (M : ℝ)) := (by rw [Real.log_div hNbpos.ne' hMpos.ne']; dsimp only [η]; field_simp [hlogMpos.ne'])
      have h2 : Real.log ((Nb : ℝ) / (M : ℝ)) ≤ 3 * ρ := by
        have hpos : 0 < (Nb : ℝ) / (M : ℝ) := (by positivity)
        calc Real.log ((Nb : ℝ) / (M : ℝ)) ≤ (Nb : ℝ) / (M : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos hpos
          _ ≤ 3 * ρ := (by rw [div_sub_one hMpos.ne']; rw [div_le_iff₀ hMpos]; nlinarith only [hNbM])
      calc 100 * η * Real.log (M : ℝ) = 100 * (η * Real.log (M : ℝ)) := (by ring)
        _ = 100 * Real.log ((Nb : ℝ) / (M : ℝ)) := (by rw [h1])
        _ ≤ 100 * (3 * ρ) := (by linarith)
        _ = 300 * ρ := (by ring)
    have hη2 : 100 * η * Real.log (M : ℝ) ≤ 1 := (by have : 300 * ρ ≤ 1 := (by linarith [hρ_le]); linarith)
    have hη3 : 20 * (100 * η * Real.log (M : ℝ)) < Real.log (M : ℝ) := (by have h1 : 20 * (100 * η * Real.log (M : ℝ)) ≤ 6000 * ρ := (by linarith [hμ_le]); have h2 : 6000 * ρ ≤ 1 := (by linarith [hρ_le]); linarith [hlogM_ge, hL_ge])
    have hwd := d512_weight_diff_window_bound hε hε8 hM2 hMNb hη0 hηupper hη2 hη3
    dsimp only at hwd
    set X : ℕ := ⌊(Nb : ℝ) ^ upperC4 ε⌋₊ with hXdef
    set Pm : ℕ := ⌊(M : ℝ) ^ upperC1 ε⌋₊ with hPmdef
    have hc1pos : 0 < upperC1 ε := d512_upperC1_pos hε hε8
    have hc1le1 : upperC1 ε ≤ 1 := d512_upperC1_le_one_asm hε
    have hc4pos : 0 < upperC4 ε := d512_upperC4_pos_asm hε hε8
    have hc4le1 : upperC4 ε ≤ 1 := d512_upperC4_le_one_asm hε
    have hPm1 : 1 ≤ Pm := (by rw [hPmdef]; have hM1R : (1:ℝ) ≤ (M:ℝ) := (by linarith [hM4R]); exact Nat.le_floor (by simpa using Real.one_le_rpow hM1R hc1pos.le))
    have hPm_pos : (0 : ℝ) < (Pm : ℝ) := (by exact_mod_cast hPm1)
    have hinvP : 1 / (Pm : ℝ) ≤ 4 / (M : ℝ) ^ upperC1 ε := (by have h2 := d512_two_div_floor_add_one_le (N := M) (by omega) hc1pos hc1le1; rw [← hPmdef] at h2; have hPm1R : (1 : ℝ) ≤ (Pm : ℝ) := (by exact_mod_cast hPm1); have h1 : (1 : ℝ) / (Pm : ℝ) ≤ 2 / ((Pm : ℝ) + 1) := (by rw [div_le_div_iff₀ hPm_pos (by positivity)]; nlinarith only [hPm_pos, hPm1R]); linarith)
    have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hX_le : (X : ℝ) ≤ 2 * (M : ℝ) ^ upperC4 ε := by
      have h1 : (X : ℝ) ≤ (Nb : ℝ) ^ upperC4 ε := (by rw [hXdef]; exact Nat.floor_le (Real.rpow_pos_of_pos hNbpos _).le); have hfac : 1 + 3 * ρ ≤ 2 := (by linarith [hρ_le_one]); have hle2M : (Nb : ℝ) ≤ 2 * (M : ℝ) := (by nlinarith only [hNbM, hfac, hMpos])
      have h2 : (Nb : ℝ) ^ upperC4 ε ≤ (2 * (M : ℝ)) ^ upperC4 ε := Real.rpow_le_rpow hNbpos.le hle2M hc4pos.le
      have h3 : (2 * (M : ℝ)) ^ upperC4 ε = (2 : ℝ) ^ upperC4 ε * (M : ℝ) ^ upperC4 ε := Real.mul_rpow (by norm_num) hMpos.le
      have h4 : (2 : ℝ) ^ upperC4 ε ≤ 2 := by
        calc (2 : ℝ) ^ upperC4 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc4le1
          _ = 2 := Real.rpow_one 2
      have h5 : 0 ≤ (M : ℝ) ^ upperC4 ε := Real.rpow_nonneg hMpos.le _; nlinarith only [h1, h2, h3, h4, h5]
    have hX3 : (X : ℝ) ^ 3 ≤ 8 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h1 : (X : ℝ) ^ 3 ≤ (2 * (M : ℝ) ^ upperC4 ε) ^ 3 := pow_le_pow_left₀ hX_nonneg hX_le 3
      have h2 : (2 * (M : ℝ) ^ upperC4 ε) ^ 3 = 8 * ((M : ℝ) ^ upperC4 ε) ^ 3 := (by ring); have h3 : ((M : ℝ) ^ upperC4 ε) ^ 3 = (M : ℝ) ^ (3 * upperC4 ε) := (by rw [← Real.rpow_natCast ((M : ℝ) ^ upperC4 ε) 3, ← Real.rpow_mul hMpos.le]; congr 1; ring); linarith [h1, h2, h3]
    have hX2 : (X : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h1 : (X : ℝ) ^ 2 ≤ (2 * (M : ℝ) ^ upperC4 ε) ^ 2 := pow_le_pow_left₀ hX_nonneg hX_le 2
      have h2 : (2 * (M : ℝ) ^ upperC4 ε) ^ 2 = 4 * ((M : ℝ) ^ upperC4 ε) ^ 2 := (by ring); have hbase : (1:ℝ) ≤ (M : ℝ) ^ upperC4 ε := Real.one_le_rpow (by linarith) hc4pos.le; have h3 : ((M : ℝ) ^ upperC4 ε) ^ 2 ≤ ((M : ℝ) ^ upperC4 ε) ^ 3 := (by nlinarith only [pow_nonneg (by linarith : (0:ℝ) ≤ (M : ℝ) ^ upperC4 ε) 2, hbase]); have h4 : ((M : ℝ) ^ upperC4 ε) ^ 3 = (M : ℝ) ^ (3 * upperC4 ε) := (by rw [← Real.rpow_natCast ((M : ℝ) ^ upperC4 ε) 3, ← Real.rpow_mul hMpos.le]; congr 1; ring); nlinarith only [h1, h2, h3, h4, Real.rpow_nonneg hMpos.le (3 * upperC4 ε)]
    have hsq_le : (1 + Real.log (Nb : ℝ)) ^ 2 ≤ 9 * L ^ 2 := (by have h1 : Real.log (Nb : ℝ) ≤ 2 * L := (by have := Real.log_le_log hNbpos hNb2Y; rw [Real.log_mul (by norm_num) hYpos.ne'] at this; linarith); have h2 : 0 ≤ Real.log (Nb : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega)); nlinarith [h1, h2, hL_ge])
    have hwdbound : (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
        ≤ ((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have hXterm : 100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2
          ≤ 300 * ρ * (8 * (M : ℝ) ^ (3 * upperC4 ε)) + 4 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have h1 : 100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 ≤ (300 * ρ) * (8 * (M : ℝ) ^ (3 * upperC4 ε)) := mul_le_mul hμ_le hX3 (by positivity) (by positivity)
        linarith [h1, hX2]
      have hXterm2 : 300 * ρ * (8 * (M : ℝ) ^ (3 * upperC4 ε)) + 4 * (M : ℝ) ^ (3 * upperC4 ε)
          ≤ 5 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have hMpow : 0 ≤ (M : ℝ) ^ (3 * upperC4 ε) := Real.rpow_nonneg hMpos.le _
        nlinarith only [hMpow, hρ_le]
      have hfirst : ((Nb - M : ℕ) : ℝ) * (60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) * (1 + Real.log (Nb : ℝ)) ^ 2)
          ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) * (9 * L ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h1 : 1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ) ≤ 4 / (M : ℝ) ^ upperC1 ε + 300 * ρ := (by linarith [hinvP, hμ_le])
        have h2 : 60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) ≤ 60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) := by
          nlinarith only [h1]
        have hBnonneg : 0 ≤ 60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) := (by positivity)
        exact mul_le_mul h2 hsq_le (by positivity) hBnonneg
      have hsecond : 60000 * (100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2)
          ≤ 300000 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have h := le_trans hXterm hXterm2
        nlinarith only [h]
      calc (∑ m ∈ Finset.Ioc M Nb,
            |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) * (1 + Real.log (Nb : ℝ)) ^ 2) + 60000 * (100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := hwd
        _ ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) * (9 * L ^ 2)) + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := add_le_add hfirst hsecond
        _ = ((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := (by ring)
    have hW6 : 6 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
        ≤ ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2 + 1800000 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h : 6 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ 6 * (((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε)) := (by linarith [hwdbound])
      have h2 : 0 ≤ ((Nb - M : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ (M : ℝ) ^ (3 * upperC4 ε) := Real.rpow_nonneg hMpos.le _
      have h4 : 0 ≤ L ^ 2 := (by positivity)
      have h1 : 0 ≤ (1 / (M : ℝ) ^ upperC1 ε) := (by positivity)
      calc 6 * (∑ m ∈ Finset.Ioc M Nb,
            |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ 6 * (((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε)) := h
        _ ≤ ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2 + 1800000 * (M : ℝ) ^ (3 * upperC4 ε) := (by have hρ0 : 0 ≤ ρ := hρ_pos.le; have hA : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 := mul_nonneg h2 h4; have hB : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 * (1 / (M : ℝ) ^ upperC1 ε) := mul_nonneg hA h1; have hC : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 * ρ := mul_nonneg hA hρ0; nlinarith only [h2, h3, h4, hρ_pos, h1, hA, hB, hC])
    have hx'ge : C_prof ≤ (M : ℝ) ^ (1 / s) := by
      have hpow : C_prof ^ s ≤ Y / 2 := by
        have hx4C : 4 * C_prof ≤ x := (by linarith); have h1 : (4 * C_prof) ^ s ≤ Y := (by rw [hYdef]; exact Real.rpow_le_rpow (by positivity) hx4C hs_pos.le)
        have h4s : (2 : ℝ) ≤ (4 : ℝ) ^ s := by
          have h4eq : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
            congr 1
          have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (by linarith)
          linarith [h4eq]
        have h2 : (4 * C_prof) ^ s = (4 : ℝ) ^ s * C_prof ^ s := Real.mul_rpow (by norm_num) hC_prof_nonneg
        have h3 : 2 * C_prof ^ s ≤ (4 : ℝ) ^ s * C_prof ^ s := mul_le_mul_of_nonneg_right h4s (Real.rpow_nonneg hC_prof_nonneg s)
        linarith
      have h1 : (C_prof ^ s) ^ (1 / s) ≤ (Y / 2) ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg hC_prof_nonneg s) hpow (by positivity)
      have h2 : (C_prof ^ s) ^ (1 / s) = C_prof := (by rw [← Real.rpow_mul hC_prof_nonneg]; have : s * (1 / s) = 1 := (by field_simp [hs_pos.ne']); rw [this, Real.rpow_one])
      have h3 : (Y / 2) ^ (1 / s) ≤ (M : ℝ) ^ (1 / s) := Real.rpow_le_rpow (by positivity) hMY (by positivity)
      linarith [h1, h2, h3]
    have hMpow : ((M : ℝ) ^ (1 / s)) ^ s = (M : ℝ) := (by rw [← Real.rpow_mul hMpos.le]; have : (1 / s) * s = 1 := (by field_simp [hs_pos.ne']); rw [this, Real.rpow_one])
    have hNb2M : (Nb : ℝ) ≤ 2 * (M : ℝ) := (by nlinarith only [hNbM, hρ_le, hMpos])
    have hprof := hC_prof_raw ((M : ℝ) ^ (1 / s)) (le_trans hC_prof0_ge hx'ge) (Nb : ℝ) (by rw [← hs, hMpow]; exact hNb2M)
    rw [← hs, hMpow] at hprof
    have hxeq : ((M : ℝ) ^ (1 / s)) ^ (11 / 20 + ε) = (M : ℝ) := (by rw [← hs]; exact hMpow)
    have hfilter_prof : (rightInterval ε ((M : ℝ) ^ (1 / s))).filter (fun m : ℕ => (m : ℝ) ≤ (Nb : ℝ))
        = Finset.Ioc M Nb := by
      have h1 := d512_sum_filter_eq_Ioc_asm ε ((M : ℝ) ^ (1 / s)) (Nb : ℝ) (by positivity) (by rw [hxeq]; exact_mod_cast hMNb) (by rw [hxeq]; exact hNb2M)
      refine h1.trans ?_
      simp only [hxeq, Nat.floor_natCast]
    rw [hfilter_prof] at hprof
    have hlogx' : L / 2 ≤ Real.log ((M : ℝ) ^ (1 / s)) := (by rw [Real.log_rpow hMpos]; have h1 : (1 : ℝ) ≤ 1 / s := (by rw [le_div_iff₀ hs_pos]; linarith); have h2 : 0 ≤ Real.log (M : ℝ) := hlogMpos.le; nlinarith only [hlogM_ge, h1, h2])
    have hLhalfpos : (0 : ℝ) < L / 2 := (by linarith)
    have hpow_neg : (Real.log ((M : ℝ) ^ (1 / s))) ^ (-A') ≤ ((2 : ℝ) ^ A') * L ^ (-A') := by
      have h1 : (Real.log ((M : ℝ) ^ (1 / s))) ^ (-A') ≤ (L / 2) ^ (-A') := Real.rpow_le_rpow_of_nonpos hLhalfpos hlogx' (by linarith)
      have h2 : (L / 2) ^ (-A') = ((2 : ℝ) ^ A') * L ^ (-A') := by
        rw [show L / 2 = L * (1 / 2) by ring, Real.mul_rpow hLpos.le (by norm_num : (0:ℝ) ≤ 1/2)]
        have hhalf : ((1 / 2 : ℝ) ^ (-A')) = (2 : ℝ) ^ A' := by
          have h2 : (0:ℝ) ≤ 2 := (by norm_num)
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow h2 (-A'), Real.rpow_neg h2 A', inv_inv]
        rw [hhalf]; ring
      linarith [h1, h2]
    have hprof_bound : |∑ m ∈ Finset.Ioc M Nb, ((upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m) - upperDeletedProfile ω ε (Real.log (m:ℝ) / Real.log (M:ℝ)) / Real.log (M:ℝ))|
        ≤ C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := by
      refine le_trans hprof ?_
      have hpow_nonneg : 0 ≤ Real.log ((M : ℝ) ^ (1 / s)) ^ (-A') := Real.rpow_nonneg (by have := hlogx' ; linarith) _
      have hMnonneg : 0 ≤ (M : ℝ) := hMpos.le
      calc C_prof_raw * (M : ℝ) * Real.log ((M : ℝ) ^ (1 / s)) ^ (-A')
          ≤ C_prof * (M : ℝ) * Real.log ((M : ℝ) ^ (1 / s)) ^ (-A') := (by apply mul_le_mul_of_nonneg_right _ hpow_nonneg; exact mul_le_mul_of_nonneg_right hC_prof0_ge hMnonneg)
        _ ≤ C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := (by exact mul_le_mul_of_nonneg_left hpow_neg (mul_nonneg hC_prof_nonneg hMnonneg))
    let Prf : ℕ → ℝ := fun m => upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (M : ℝ)) / Real.log (M : ℝ)
    let T1 : ℕ → ℝ := fun m => (Real.log (m:ℝ) / L) * ((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))
    let T2 : ℕ → ℝ := fun m => (Real.log (M:ℝ) / L) * (Vm m - Prf m)
    let T3 : ℕ → ℝ := fun m => - (Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))
    let T4 : ℕ → ℝ := fun m => (1/L) * (upperDeletedProfile ω ε (Real.log (m:ℝ) / Real.log (M:ℝ)) - d)
    let T5 : ℕ → ℝ := fun m => ((Real.log (m:ℝ) - Real.log (M:ℝ)) / L) * Vm m
    have hg_eq : ∀ m ∈ Finset.Ioc M Nb, g m = T1 m + T2 m + T3 m + T4 m + T5 m := by
      intro m hm
      have hP : (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1)
          = 1 - (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0) := by
        by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
        · rw [if_pos h, if_pos h]; norm_num
        · rw [if_neg h, if_neg h]; norm_num
      simp only [g, T1, T2, T3, T4, T5, Um, Vm, Prf]; rw [hP]; have hlogMne : Real.log (M:ℝ) ≠ 0 := hlogMpos.ne'; have hLne : L ≠ 0 := hLpos.ne'; field_simp [hlogMne, hLne]; ring
    have hmlog_nonneg : ∀ m ∈ Finset.Ioc M Nb, 0 ≤ Real.log (m:ℝ) / L := (by intro m hm; have hm1 : (1:ℝ) ≤ (m:ℝ) := (by exact_mod_cast (show 1 ≤ m by have := (Finset.mem_Ioc.mp hm).1; omega)); exact div_nonneg (Real.log_nonneg hm1) hLpos.le)
    have hmlog_le2 : ∀ m ∈ Finset.Ioc M Nb, Real.log (m:ℝ) / L ≤ 2 := (by intro m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hmle : (m:ℝ) ≤ 2 * Y := (by have : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); linarith [hNb2Y]); have h1 : Real.log (m:ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hmpos hmle; rw [Real.log_mul (by norm_num) hYpos.ne'] at h1; rw [div_le_iff₀ hLpos]; linarith [h1, hlog2_le])
    have hright_eq : rightInterval ε x = Finset.Ioc Y0 ⌊2 * Y⌋₊ := (by rw [rightInterval, ← hs, ← hYdef, ← hY0def])
    have hU_le : ∀ m ∈ Finset.Ioc M Nb, |Um m| ≤ 729 := (by intro m hm; have hm2 : 2 ≤ m := (by have := (Finset.mem_Ioc.mp hm).1; omega); have hUle := d512_upperK_le hε hε8 hm2; have hc1p := d512_upperC1_pos hε hε8; have hc1g := d512_upperC1_ge_ninth hε hε8; have hinv : 1 / upperC1 ε ≤ 9 := (by rw [div_le_iff₀ hc1p]; nlinarith only [hc1g]); have hcube : (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) ≤ 729 := (by have h1 : 0 ≤ 1 / upperC1 ε := (by positivity); nlinarith only [h1, hinv]); have hUK : upperK ε (m:ℝ) m ≤ 729 := le_trans hUle hcube; have hkept : 0 ≤ upperKept ε (m:ℝ) m := d512_upperKept_nonneg _ _ _; have hkle : upperKept ε (m:ℝ) m ≤ upperK ε (m:ℝ) m := d512_upperKept_le_upperK _ _ _; have h0 : 0 ≤ Um m := (by dsimp only [Um]; linarith); have hle : Um m ≤ 729 := (by dsimp only [Um]; linarith); rw [abs_of_nonneg h0]; exact hle)
    have hT1sum : |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ 2 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|) := by
      calc |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T1 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, 2 * |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)| := by
            refine Finset.sum_le_sum fun m hm => ?_; have h1 := hmlog_nonneg m hm; have h2 := hmlog_le2 m hm
            have h3 : |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0)| ≤ 1 := by
              by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
              · rw [if_pos h]; norm_num
              · rw [if_neg h]; norm_num
            have h4 : |Um m - Vm m| = |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)| := rfl; rw [← h4]; dsimp only [T1]
            calc |Real.log (m:ℝ) / L * ((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))|
                = |Real.log (m:ℝ) / L| * |((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))| := abs_mul _ _
              _ = |Real.log (m:ℝ) / L| * (|Um m - Vm m| * |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0)|) := (by rw [abs_mul])
              _ ≤ 2 * (|Um m - Vm m| * 1) := (by rw [abs_of_nonneg h1]; exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (by positivity) (by norm_num))
              _ = 2 * |Um m - Vm m| := (by ring)
        _ = 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by rw [Finset.mul_sum])
    have hT2sum : |∑ m ∈ Finset.Ioc M Nb, T2 m| ≤ 2 * C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := by
      have h1 : ∑ m ∈ Finset.Ioc M Nb, T2 m = (Real.log (M:ℝ) / L) * ∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m) := (by rw [Finset.mul_sum]); rw [h1, abs_mul, abs_of_nonneg (div_nonneg hlogMpos.le hLpos.le)]; have hle2 : Real.log (M:ℝ) / L ≤ 2 := (by rw [div_le_iff₀ hLpos]; linarith [hlogMleL]); have h2 : 0 ≤ |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)| := abs_nonneg _
      have hprof' : |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)|
          ≤ C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A')) := by
        simpa only [Vm, Prf] using hprof_bound
      calc Real.log (M:ℝ) / L * |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)|
          ≤ 2 * |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)| := (by apply mul_le_mul_of_nonneg_right hle2 h2)
        _ ≤ 2 * (C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A'))) := (by linarith [hprof'])
        _ = 2 * C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A')) := (by ring)
    have hT3sum : |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T3 m| ≤ B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| := by
        intro m hm
        have h1 := hmlog_nonneg m hm
        have h2 := hmlog_le2 m hm
        have hmY0 : Y0 < m := lt_of_le_of_lt hMY0 (Finset.mem_Ioc.mp hm).1
        have hmT : m ≤ T := le_trans (Finset.mem_Ioc.mp hm).2 (by exact_mod_cast hNbT)
        have hmright : m ∈ rightInterval ε x := (by rw [hright_eq]; exact Finset.mem_Ioc.mpr ⟨hmY0, le_trans hmT hTle2Ynat⟩)
        have hBm : (Real.log (m:ℝ)/L) * |Um m| ≤ B_w := (by have hb := hB_w x hx4 m hmright; have hb' : |Real.log (m:ℝ) / L * (upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m)| ≤ B_w := (by simpa [hYdef] using hb); have habs : |Real.log (m:ℝ) / L * Um m| = (Real.log (m:ℝ)/L) * |Um m| := (by rw [abs_mul, abs_of_nonneg h1]); rwa [habs] at hb')
        have hVle : |Vm m| ≤ |Um m| + |Um m - Vm m| := (by have hthis : Vm m = Um m - (Um m - Vm m) := (by dsimp only [Um, Vm]; ring); rw [show |Vm m| = |Um m - (Um m - Vm m)| from congrArg abs hthis]; exact abs_sub _ _)
        have hqdef : |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1)|
            = (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := by
          by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h, if_neg (not_not.mpr h)]; norm_num
          · rw [if_neg h, if_pos h]; norm_num
        have hqle : (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) ≤ 1 := by
          by_cases h : ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h]
          · rw [if_neg h]; norm_num
        have hqnonneg : 0 ≤ (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := by
          by_cases h : ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h]; norm_num
          · rw [if_neg h]
        dsimp only [T3]
        have hT3eq : - (Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))
            = - ((Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))) := (by ring)
        rw [hT3eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg h1, hqdef]
        have hVprod : (Real.log (m:ℝ) / L) * |Vm m| ≤ B_w + 2 * |Um m - Vm m| := by
          calc (Real.log (m:ℝ) / L) * |Vm m|
              ≤ (Real.log (m:ℝ) / L) * (|Um m| + |Um m - Vm m|) := (by apply mul_le_mul_of_nonneg_left hVle h1)
            _ = (Real.log (m:ℝ)/L) * |Um m| + (Real.log (m:ℝ)/L) * |Um m - Vm m| := (by ring)
            _ ≤ B_w + 2 * |Um m - Vm m| := by
                have h3 : (Real.log (m:ℝ)/L) * |Um m - Vm m| ≤ 2 * |Um m - Vm m| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
                linarith [hBm, h3]
        have hqexpr : (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0)
            = (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := rfl
        calc (Real.log (m:ℝ)/L) * (|Vm m| * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0))
            = ((Real.log (m:ℝ)/L) * |Vm m|) * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := (by ring)
          _ ≤ (B_w + 2 * |Um m - Vm m|) * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := mul_le_mul_of_nonneg_right hVprod hqnonneg
          _ = B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := (by ring)
          _ ≤ B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| := (by have := mul_le_mul_of_nonneg_left hqle (by positivity : 0 ≤ 2 * |Um m - Vm m|); linarith [this])
      calc |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T3 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, (B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m|) := Finset.sum_le_sum hpt
        _ = B_w * (∑ m ∈ Finset.Ioc M Nb, (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0)) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum])
        _ = B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
            congr 1
            rw [Finset.sum_boole]
    have hT4sum : |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T4 m| ≤ (K_lip / L) * (6 * ρ / L) := by
        intro m hm; have h1 := hmlog_nonneg m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hm_gt_M : (M:ℝ) < (m:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).1); have hu_ge1 : (1:ℝ) ≤ Real.log (m:ℝ) / Real.log (M:ℝ) := (by rw [le_div_iff₀ hlogMpos]; simpa using Real.log_le_log hMpos hm_gt_M.le); have hmle : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2)
        have hu_le2 : Real.log (m:ℝ) / Real.log (M:ℝ) ≤ 2 := by
          have h1 : Real.log (m:ℝ) ≤ Real.log (Nb:ℝ) := Real.log_le_log hmpos hmle
          have h2 : Real.log (Nb:ℝ) ≤ Real.log (M:ℝ) + 3 * ρ := by
            have hratio : (Nb:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; linarith); have hlog := Real.log_le_log (by positivity : (0:ℝ) < (Nb:ℝ)/(M:ℝ)) hratio; rw [Real.log_div hNbpos.ne' hMpos.ne'] at hlog
            have hlog1 : Real.log (1 + 3*ρ) ≤ 3*ρ := by
              calc Real.log (1 + 3*ρ) ≤ (1 + 3*ρ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
                _ = 3*ρ := (by ring)
            linarith
          rw [div_le_iff₀ hlogMpos]; nlinarith only [h1, h2, hlogM_ge, hρ_le_one, hL_ge]
        have hliple := hK_lip (Real.log (m:ℝ)/Real.log (M:ℝ)) hu_ge1 hu_le2 1 le_rfl (by norm_num); have hd1 : upperDeletedProfile ω ε 1 = d := (by rw [upperDeletedProfile_one])
        have hdiff : |upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d|
            ≤ K_lip * |Real.log (m:ℝ)/Real.log (M:ℝ) - 1| := by
          rw [← hd1]; exact hliple
        have hub : |Real.log (m:ℝ)/Real.log (M:ℝ) - 1| ≤ 6 * ρ / L := (by have hnnu : 0 ≤ Real.log (m:ℝ)/Real.log (M:ℝ) - 1 := (by linarith); rw [abs_of_nonneg hnnu]; have heq : Real.log (m:ℝ)/Real.log (M:ℝ) - 1 = (Real.log (m:ℝ) - Real.log (M:ℝ))/Real.log (M:ℝ) := (by field_simp); rw [heq, div_le_div_iff₀ hlogMpos (by positivity)]; have hratio : (m:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; nlinarith only [hNbM, hmle]); have hlog := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(M:ℝ) by positivity); have hlog2 : Real.log (m:ℝ) - Real.log (M:ℝ) ≤ 3*ρ := (by have hlog' := hlog; rw [Real.log_div hmpos.ne' hMpos.ne'] at hlog'; have hsub : (m:ℝ)/(M:ℝ) - 1 ≤ 3*ρ := (by linarith [hratio]); linarith); have hlogMge := hlogM_ge; nlinarith only [hlog2, hlogMge, hρ_pos, hLpos]); have hT4eq : T4 m = (1/L) * (upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d) := rfl; rw [hT4eq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/L)]; have hLpos' : 0 < L := hLpos; have h1' : 0 ≤ 1 / L := (by positivity)
        calc (1/L) * |upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d|
            ≤ (1/L) * (K_lip * |Real.log (m:ℝ)/Real.log (M:ℝ) - 1|) := mul_le_mul_of_nonneg_left hdiff h1'
          _ ≤ (1/L) * (K_lip * (6 * ρ / L)) := (by apply mul_le_mul_of_nonneg_left _ h1'; exact mul_le_mul_of_nonneg_left hub hK_lip0)
          _ = (K_lip / L) * (6 * ρ / L) := (by ring)
      have hNM_eq : ((Nb - M : ℕ) : ℝ) = (Nb:ℝ) - (M:ℝ) := (by rw [Nat.cast_sub hMNb]); have hNM_le : ((Nb - M : ℕ) : ℝ) ≤ 3 * ρ * (M:ℝ) := (by rw [hNM_eq]; linarith)
      calc |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T4 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, (K_lip / L) * (6 * ρ / L) := Finset.sum_le_sum hpt
        _ = ((Nb - M : ℕ) : ℝ) * ((K_lip / L) * (6 * ρ / L)) := (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc])
        _ ≤ 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := by
              have hcoef : 0 ≤ (K_lip / L) * (6 * ρ / L) := (by positivity); have := mul_le_mul_of_nonneg_right hNM_le hcoef
              calc ((Nb - M : ℕ) : ℝ) * ((K_lip / L) * (6 * ρ / L))
                  ≤ (3 * ρ * (M:ℝ)) * ((K_lip / L) * (6 * ρ / L)) := this
                _ = 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := (by field_simp; ring)
    have hT5sum : |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ E6 M Nb + (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T5 m| ≤ (3*ρ/L) * (729 + |Um m - Vm m|) := by
        intro m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hmle : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); have hm_gt_M : (M:ℝ) < (m:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).1); have h1 : |Real.log (m:ℝ) - Real.log (M:ℝ)| ≤ 3*ρ := (by have hpos : 0 < (m:ℝ)/(M:ℝ) := div_pos (by linarith) hMpos; have hratio : (m:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; nlinarith only [hNbM, hmle]); have hlog := Real.log_le_sub_one_of_pos hpos; have hlog2 : Real.log ((m:ℝ)/(M:ℝ)) ≤ 3*ρ := (by linarith); rw [Real.log_div hmpos.ne' hMpos.ne'] at hlog2; have hnn : 0 ≤ Real.log (m:ℝ) - Real.log (M:ℝ) := (by have := Real.log_le_log hMpos hm_gt_M.le; linarith); rw [abs_of_nonneg hnn]; exact hlog2); have hUle := hU_le m hm
        have hVle : |Vm m| ≤ 729 + |Um m - Vm m| := by
          have hthis : Vm m = Um m - (Um m - Vm m) := (by dsimp only [Um, Vm]; ring)
          calc |Vm m| = |Um m - (Um m - Vm m)| := congrArg abs hthis
            _ ≤ |Um m| + |Um m - Vm m| := abs_sub _ _
            _ ≤ 729 + |Um m - Vm m| := (by linarith [hUle])
        dsimp only [T5]
        calc |((Real.log (m:ℝ) - Real.log (M:ℝ)) / L) * Vm m|
            = |(Real.log (m:ℝ) - Real.log (M:ℝ)) / L| * |Vm m| := abs_mul _ _
          _ = (|Real.log (m:ℝ) - Real.log (M:ℝ)| / L) * |Vm m| := (by rw [abs_div, abs_of_pos hLpos])
          _ ≤ (3*ρ / L) * (729 + |Um m - Vm m|) := (by apply mul_le_mul (div_le_div_of_nonneg_right h1 hLpos.le) hVle (abs_nonneg _) (by positivity))
      calc |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T5 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, ((3*ρ/L) * (729 + |Um m - Vm m|)) := Finset.sum_le_sum hpt
        _ = (3*ρ/L) * ∑ m ∈ Finset.Ioc M Nb, (729 + |Um m - Vm m|) := (by rw [Finset.mul_sum])
        _ = (3*ρ/L) * (729 * ((Nb - M : ℕ) : ℝ) + ∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by congr 1; rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc]; push_cast; ring)
        _ = E6 M Nb + (3*ρ/L) * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by dsimp only [E6]; field_simp; ring)
        _ ≤ E6 M Nb + (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by have hWn : 0 ≤ ∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m| := Finset.sum_nonneg fun _ _ => abs_nonneg _; have h3 : 3*ρ/L ≤ 1 := (by rw [div_le_one hLpos]; linarith [hρ_le_one, hL1]); nlinarith only [mul_le_mul_of_nonneg_right h3 hWn])
    have hsplit : |∑ m ∈ Finset.Ioc M Nb, g m|
        ≤ |∑ m ∈ Finset.Ioc M Nb, T1 m| + |∑ m ∈ Finset.Ioc M Nb, T2 m| + |∑ m ∈ Finset.Ioc M Nb, T3 m| + |∑ m ∈ Finset.Ioc M Nb, T4 m| + |∑ m ∈ Finset.Ioc M Nb, T5 m| := by
      have hsum_eq2 : ∑ m ∈ Finset.Ioc M Nb, g m
          = (∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m) + (∑ m ∈ Finset.Ioc M Nb, T4 m) + (∑ m ∈ Finset.Ioc M Nb, T5 m) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm => hg_eq m hm
      rw [hsum_eq2]
      have a1 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m) + (∑ m ∈ Finset.Ioc M Nb, T4 m)) (∑ m ∈ Finset.Ioc M Nb, T5 m)
      have a2 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m)) (∑ m ∈ Finset.Ioc M Nb, T4 m)
      have a3 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m)) (∑ m ∈ Finset.Ioc M Nb, T3 m)
      have a4 := abs_add_le (∑ m ∈ Finset.Ioc M Nb, T1 m) (∑ m ∈ Finset.Ioc M Nb, T2 m)
      linarith
    have hE1n : 0 ≤ E1 M Nb := (by dsimp only [E1]; have h2 : 0 ≤ ((Nb - M : ℕ) : ℝ) := Nat.cast_nonneg _; have h3 : 0 ≤ 1 / (M : ℝ) ^ upperC1 ε := (by positivity); positivity)
    have hE2n : 0 ≤ E2 M := (by dsimp only [E2]; positivity)
    have hE3n : 0 ≤ E3 M Nb := (by dsimp only [E3]; positivity)
    have hE4n : 0 ≤ E4 M := (by dsimp only [E4]; positivity)
    have hE5n : 0 ≤ E5 M := (by dsimp only [E5]; positivity)
    have hE6n : 0 ≤ E6 M Nb := (by dsimp only [E6]; positivity)
    have hT1_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ 2 * (E1 M Nb + E2 M) := (by dsimp only [E1, E2]; have h1 := hT1sum; nlinarith only [h1, hW6])
    have hT3_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ 6 * E3 M Nb + 2 * (E1 M Nb + E2 M) := (by dsimp only [E3, E1, E2]; have h1 := hT3sum; nlinarith only [h1, hW6])
    have hT5_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ 6 * E6 M Nb + (E1 M Nb + E2 M) := (by dsimp only [E6, E1, E2]; have h1 := hT5sum; nlinarith only [h1, hW6])
    have hT2_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m| ≤ 6 * E5 M := by
      have h1 := hT2sum; have e5 : E5 M = 2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A') := rfl; rw [e5]
      calc 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m|
          ≤ 6 * (2 * C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A'))) := (by linarith [h1])
        _ = 6 * (2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A')) := (by ring)
    have hT4_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ 6 * E4 M := (by have h1 := hT4sum; have e4 : E4 M = 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := rfl; rw [e4]; linarith)
    have h6 : 6 * |∑ m ∈ Finset.Ioc M Nb, g m| ≤ 6 * (E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb) := by
      have := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0:ℝ) ≤ 6)
      have hsplit6 : 6 * |∑ m ∈ Finset.Ioc M Nb, g m|
          ≤ 6 * |∑ m ∈ Finset.Ioc M Nb, T1 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T3 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T4 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T5 m| := by
        have := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0:ℝ) ≤ 6)
        linarith
      linarith [hsplit6, hT1_6, hT2_6, hT3_6, hT4_6, hT5_6]
    have hnonneg : 0 ≤ E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb := (by linarith [hE1n, hE2n, hE3n, hE4n, hE5n, hE6n])
    nlinarith only [h6, hnonneg]
  have hpart := d512_abs_sum_Ioc_le_blocks (f := fun m => Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L) (Mfun := Mfun) (T := T) (Y0 := Y0) (K := K) hM0 hmono hY0_le_T hmin hMK
  have hblocksum : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T)) := by
    refine le_trans hpart (Finset.sum_le_sum fun i hi => ?_)
    have hiK : i < K := Finset.mem_range.mp hi
    have hM4 : 4 ≤ Mfun i := le_trans hY4 (hMge_Y0 i)
    have hMNb : Mfun i ≤ min (Mfun (i+1)) T := (by have h1 : Mfun i ≤ Mfun (i+1) := le_of_lt (hmono i hiK); have h2 : Mfun i ≤ T := le_of_lt (hmin i hiK); exact le_min h1 h2)
    have hNbM : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := hratio i hiK
    have hMYi : Y / 2 ≤ (Mfun i : ℝ) := (by have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith [hY0_ge])
    have hNb2Y : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ 2 * Y := (by have h1 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := (by exact_mod_cast Nat.min_le_right (Mfun (i+1)) T); linarith [hT_le_2Y])
    have hNbT : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := (by exact_mod_cast Nat.min_le_right (Mfun (i+1)) T)
    exact hblock (Mfun i) (min (Mfun (i+1)) T) hM4 (hMge_Y0 i) hMNb hNbM hMYi hNb2Y hNbT
  have hsumE1 : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
      ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 + 20000 * Y * L ^ (-A) := by
    have hcard := d512_sum_blocks_eq_card Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
    have hcardR : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) = (T : ℝ) - (Y0 : ℝ) := (by have := congrArg (fun n : ℕ => (n : ℝ)) hcard; simpa [Nat.cast_sum, Nat.cast_sub hY0_le_T] using this)
    have hsumNM_le : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) ≤ 2 * Y := (by rw [hcardR]; have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le; have h2 : (T : ℝ) ≤ 2 * Y := hT_le_2Y; have h0 : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _; linarith)
    have hsumNM_nonneg : ∀ i ∈ Finset.range K, 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) := fun i _ => Nat.cast_nonneg _
    have hE1split : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
        = ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2) + ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [E1]; ring
    have hpartA : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
        ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 := by
      have hminv : ∀ i, 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 2 * Y ^ (-(upperC1 ε)) := by
        intro i; have hMY : Y / 2 ≤ (Mfun i : ℝ) := (by have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith [hY0_ge]); have hpos : 0 < (Mfun i : ℝ) := (by linarith)
        have h1 : ((Y / 2) : ℝ) ^ upperC1 ε ≤ (Mfun i : ℝ) ^ upperC1 ε := Real.rpow_le_rpow (by positivity) hMY (d512_upperC1_pos hε hε8).le
        have h2 : 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 1 / ((Y / 2) ^ upperC1 ε) := (by rw [one_div, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1)
        have h3 : 1 / ((Y / 2) ^ upperC1 ε) = 2 ^ upperC1 ε * Y ^ (-(upperC1 ε)) := by
          rw [show (Y / 2 : ℝ) = Y * (1/2) by ring, Real.mul_rpow hYpos.le (by norm_num : (0:ℝ) ≤ 1/2)]
          rw [Real.rpow_neg hYpos.le]
          have hhalf : ((1/2 : ℝ) ^ upperC1 ε)⁻¹ = (2 : ℝ) ^ upperC1 ε := by
            have h2 : (0:ℝ) ≤ 2 := (by norm_num)
            rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow h2 (upperC1 ε), inv_inv]
          rw [div_eq_mul_inv, mul_inv, hhalf]; ring
        have h4 : (2 : ℝ) ^ upperC1 ε ≤ 2 := by
          calc (2 : ℝ) ^ upperC1 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (d512_upperC1_le_one_asm hε)
            _ = 2 := Real.rpow_one 2
        have h5 : 0 ≤ Y ^ (-(upperC1 ε)) := Real.rpow_nonneg hYpos.le _
        calc 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 2 ^ upperC1 ε * Y ^ (-(upperC1 ε)) := (by linarith [h2, h3])
          _ ≤ 2 * Y ^ (-(upperC1 ε)) := (by exact mul_le_mul_of_nonneg_right h4 h5)
      have hterm : ∀ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
          ≤ (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := by
        intro i hi
        have h1 := hminv i
        have h2 : 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ L ^ 2 := (by positivity)
        have h23 : 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * L ^ 2 := mul_nonneg h2 h3
        nlinarith only [h1, h2, h3, h23]
      calc ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
          ≤ ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (2 * Y) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := by
            have hcoef : 0 ≤ (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := (by positivity); have hsum_le := mul_le_mul_of_nonneg_right hsumNM_le hcoef
            have hlhs : (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2
                = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * ((13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := (by ring)
            have hrhs : (2 * Y) * ((13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2)
                = (2 * Y) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := (by ring)
            rw [hlhs, ← hrhs]; exact hsum_le
        _ = 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 := by
            rw [show Y ^ (1 - upperC1 ε) = Y * Y ^ (-(upperC1 ε)) by
              rw [show Y ^ (1 - (upperC1 ε)) = Y ^ ((1:ℝ) + (-(upperC1 ε))) by ring]
              rw [Real.rpow_add hYpos]; rw [Real.rpow_one]]
            ring
    have hpartB : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2)
        ≤ 20000 * Y * L ^ (-A) := by
      have h1 : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2)
          = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (1000000000 * ρ) * L ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      have h2 : (1000000000 * ρ) * L ^ 2 = 10000 * L ^ (-A) := by
        rw [hρdef]
        rw [show L ^ (-(A + 2)) = L ^ (-A) * L ^ (-2 : ℝ) by
          rw [← Real.rpow_add hLpos (-A) (-2)]; congr 1; ring]
        have hL2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := (by rw [Real.rpow_neg hLpos.le]; norm_cast); rw [hL2]; field_simp; ring
      calc ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (1000000000 * ρ) * L ^ 2)
          = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (1000000000 * ρ) * L ^ 2 := h1
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * ((1000000000 * ρ) * L ^ 2) := (by ring)
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (10000 * L ^ (-A)) := (by rw [h2])
        _ ≤ (2 * Y) * (10000 * L ^ (-A)) := (by apply mul_le_mul_of_nonneg_right hsumNM_le (by positivity))
        _ = 20000 * Y * L ^ (-A) := (by ring)
    rw [hE1split]
    linarith [hpartA, hpartB]
  have hQK_le8 : Q ^ K ≤ 8 := by
    have hQKexp : Q ^ K = Real.exp ((K:ℝ) * Real.log Q) := (by rw [Real.exp_nat_mul (Real.log Q) K, Real.exp_log hQpos]); rw [hQKexp]; have hTY_ge1' : 1 ≤ (T : ℝ) / (Y0 : ℝ) := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); rw [le_div_iff₀ hY0R, one_mul]; exact_mod_cast hY0_le_T); have h2 := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hTY_ge1') hlogQ_pos.le)
    have h3 : (K:ℝ) * Real.log Q < (Real.log ((T:ℝ)/(Y0:ℝ)) / Real.log Q + 1) * Real.log Q := mul_lt_mul_of_pos_right h2 hlogQ_pos
    rw [add_mul, div_mul_cancel₀ _ hlogQ_pos.ne', one_mul] at h3
    have hexp_le : Real.exp ((K:ℝ) * Real.log Q) ≤ Real.exp (Real.log ((T:ℝ)/(Y0:ℝ)) + Real.log Q) := Real.exp_le_exp.mpr (by linarith)
    have hsimp : Real.exp (Real.log ((T:ℝ)/(Y0:ℝ)) + Real.log Q) = ((T:ℝ)/(Y0:ℝ)) * Q := (by rw [Real.exp_add, Real.exp_log hTY0_pos, Real.exp_log hQpos]); rw [hsimp] at hexp_le; nlinarith only [hexp_le, hTY_le4, hQ_le_two, hQpos]
  have hMi_le8 : ∀ i < K, (Mfun i : ℝ) ≤ 8 * Y := (by intro i hi; have h1 : (Mfun i : ℝ) ≤ (Y0:ℝ) * Q ^ i := (by rw [hMfundef]; exact Nat.floor_le (by positivity)); have h2 : Q ^ i ≤ Q ^ K := pow_le_pow_right₀ hQ1.le (le_of_lt hi); have hY0le : (Y0:ℝ) ≤ Y := Nat.floor_le hYpos.le; nlinarith only [h1, h2, hQK_le8, hQpos, hY0le, hYpos]); have hcinv : 1 / ρ = 100000 * L ^ (A + 2) := (by rw [hρdef]; have hLne : L ^ (-(A + 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _); rw [one_div_div]; rw [Real.rpow_neg hLpos.le]; field_simp)
  have h3c4le : Y ^ (3 * upperC4 ε) ≤ Y ^ (1 - upperC1 ε) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [d512_three_mul_upperC4_le_asm hε])
  have hfilter_eq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc Y0 T := by
    have h := d512_sum_filter_eq_Ioc_asm ε x t hxpos.le (by simpa [hs, hYdef] using htx) (by simpa [hs, hYdef] using htt)
    simpa [hs, hYdef, hY0def, hTdef] using h
  have hsumE2 : ∑ i ∈ Finset.range K, E2 (Mfun i) ≤ 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
    have hterm : ∀ i ∈ Finset.range K, E2 (Mfun i) ≤ 14400000 * Y ^ (3 * upperC4 ε) := by
      intro i hi; have hiK := Finset.mem_range.mp hi; have hMi := hMi_le8 i hiK; have h0 : 0 ≤ (Mfun i : ℝ) := (by positivity)
      have h1 : (Mfun i : ℝ) ^ (3 * upperC4 ε) ≤ (8 * Y) ^ (3 * upperC4 ε) := Real.rpow_le_rpow h0 hMi (by have := d512_upperC4_pos_asm hε hε8; linarith)
      have h2 : (8 * Y) ^ (3 * upperC4 ε) = (8:ℝ) ^ (3 * upperC4 ε) * Y ^ (3 * upperC4 ε) := Real.mul_rpow (by norm_num) hYpos.le
      have h3 : (8:ℝ) ^ (3 * upperC4 ε) ≤ 8 := by
        calc (8:ℝ) ^ (3 * upperC4 ε) ≤ (8:ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [d512_three_mul_upperC4_le_asm hε, d512_upperC1_pos hε hε8])
          _ = 8 := Real.rpow_one 8
      have h4 : 0 ≤ Y ^ (3 * upperC4 ε) := Real.rpow_nonneg hYpos.le _; dsimp only [E2]; nlinarith only [h1, h2, h3, h4]
    calc ∑ i ∈ Finset.range K, E2 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (14400000 * Y ^ (3 * upperC4 ε)) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (14400000 * Y ^ (3 * upperC4 ε)) := (by simp)
      _ ≤ (10 / ρ) * (14400000 * Y ^ (3 * upperC4 ε)) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ ≤ (10 / ρ) * (14400000 * Y ^ (1 - upperC1 ε)) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact mul_le_mul_of_nonneg_left h3c4le (by positivity))
      _ = 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
          rw [show (10 / ρ) = 10 * (1 / ρ) by ring, hcinv]
          ring
  have hsumE3 : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
      ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) := by
    have hcard := d512_sum_blocks_card_filter (P := fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)) Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
    have hcardR : ∑ i ∈ Finset.range K, ((((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ)
        = (((Finset.Ioc Y0 T).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hcard
      simpa using this
    have hle_card : (((Finset.Ioc Y0 T).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ (((rightInterval ε x).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmright : m ∈ rightInterval ε x := (by have hmem : m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) := (by rw [hfilter_eq]; exact hm'.1); exact (Finset.mem_filter.mp hmem).1)
      exact Finset.mem_filter.mpr ⟨hmright, hm'.2⟩
    have hcnt := hC_cnt_raw x hx4
    have hcnt' : (((rightInterval ε x).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ C_cnt * Y ^ (1 - upperC1 ε) := by
      have h1 : C_cnt_raw ≤ C_cnt := hC_cnt0_ge
      have h2 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
      have := le_trans hcnt (mul_le_mul_of_nonneg_right h1 h2)
      have hYeq : (x ^ (11 / 20 + ε)) = Y := (by rw [← hs, hYdef])
      rwa [hYeq] at this
    have hE3eq : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
        = B_w * ∑ i ∈ Finset.range K, ((((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) := by
      simp only [E3, Finset.mul_sum]
    rw [hE3eq, hcardR]
    calc B_w * (((Finset.Ioc Y0 T).filter (fun m : ℕ =>
          ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ B_w * (C_cnt * Y ^ (1 - upperC1 ε)) := (by apply mul_le_mul_of_nonneg_left _ hB_w0; exact le_trans hle_card hcnt')
      _ = B_w * C_cnt * Y ^ (1 - upperC1 ε) := (by ring)
  have hsumE4 : ∑ i ∈ Finset.range K, E4 (Mfun i) ≤ K_lip * Y * L ^ (-A) := by
    have hterm : ∀ i ∈ Finset.range K, E4 (Mfun i) ≤ 18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2 := (by intro i hi; have hiK := Finset.mem_range.mp hi; have hMi := hMi_le8 i hiK; dsimp only [E4]; have hρ2 : 0 ≤ ρ ^ 2 := (by positivity); have hL2 : 0 ≤ L ^ 2 := (by positivity); have hK0 : 0 ≤ K_lip := hK_lip0; have h1 : 18 * K_lip * ρ ^ 2 * (Mfun i : ℝ) ≤ 18 * K_lip * ρ ^ 2 * (8 * Y) := (by apply mul_le_mul_of_nonneg_left hMi (by positivity)); exact div_le_div_of_nonneg_right h1 hL2); have hL4 : L ^ (-(A + 2)) / L ^ 2 = L ^ (-(A + 4)) := (by have hsplit : L ^ (-(A + 4)) = L ^ (-(A + 2)) * L ^ (-2 : ℝ) := (by rw [← Real.rpow_add hLpos]; congr 1; ring); rw [hsplit]; have hL2inv : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := (by rw [Real.rpow_neg hLpos.le]; norm_cast); rw [hL2inv, div_eq_mul_inv])
    calc ∑ i ∈ Finset.range K, E4 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := (by simp)
      _ ≤ (10 / ρ) * (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = 1440 * K_lip * Y * ((L ^ (-(A + 2)) / 100000) / L ^ 2) := (by rw [hρdef]; have hLpow_ne : L ^ (-(A + 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _); field_simp [hLpow_ne, hLpos.ne']; ring)
      _ = (1440 / 100000) * K_lip * Y * L ^ (-(A + 4)) := (by have hL4' : (L ^ (-(A + 2)) / 100000) / L ^ 2 = L ^ (-(A + 4)) / 100000 := (by rw [div_div, mul_comm (100000 : ℝ) (L ^ 2), ← div_div, hL4]); rw [hL4']; ring)
      _ ≤ K_lip * Y * L ^ (-A) := by
          have hratio : L ^ (-(A + 4)) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hKY : 0 ≤ K_lip * Y := mul_nonneg hK_lip0 hYpos.le
          have hstep : (1440 / 100000 : ℝ) * K_lip * Y * L ^ (-(A + 4)) ≤ K_lip * Y * L ^ (-A) := by
            have h1 : (1440 / 100000 : ℝ) * (K_lip * Y) ≤ 1 * (K_lip * Y) := mul_le_mul_of_nonneg_right (by norm_num) hKY
            calc (1440 / 100000 : ℝ) * K_lip * Y * L ^ (-(A + 4))
                = ((1440 / 100000 : ℝ) * (K_lip * Y)) * L ^ (-(A + 4)) := (by ring)
              _ ≤ (1 * (K_lip * Y)) * L ^ (-A) := mul_le_mul h1 hratio (Real.rpow_nonneg hLpos.le _) (by positivity)
              _ = K_lip * Y * L ^ (-A) := (by ring)
          linarith [hstep]
  have hsumE5 : ∑ i ∈ Finset.range K, E5 (Mfun i)
      ≤ 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) := by
    have hterm : ∀ i ∈ Finset.range K, E5 (Mfun i)
        ≤ 2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A') := by
      intro i hi
      have hiK := Finset.mem_range.mp hi
      have hMi := hMi_le8 i hiK
      dsimp only [E5]
      have h1 : 2 * C_prof * ((2 : ℝ) ^ A') * (Mfun i : ℝ) ≤ 2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) := (by apply mul_le_mul_of_nonneg_left hMi; positivity)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    have hLpow : L ^ (-A - 8) ≤ L ^ (-A) := (by apply Real.rpow_le_rpow_of_exponent_le hL1; linarith)
    calc ∑ i ∈ Finset.range K, E5 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := (by simp)
      _ ≤ (10 / ρ) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A - 8) := by
          rw [show (10 / ρ) = 10 * (1 / ρ) by ring, hcinv]
          have hLmul : L ^ (A + 2) * L ^ (-A') = L ^ (-A - 8) := (by rw [← Real.rpow_add hLpos]; congr 1; rw [hA'def]; ring)
          calc 10 * (100000 * L ^ (A + 2)) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A'))
              = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * (L ^ (A + 2) * L ^ (-A')) := (by ring)
            _ = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A - 8) := (by rw [hLmul])
      _ ≤ 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) := (by apply mul_le_mul_of_nonneg_left hLpow (by positivity))
  have hsumE6 : ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T) ≤ 1 * Y * L ^ (-A) := by
    have hcard := d512_sum_blocks_eq_card Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK; have hcardR : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) = (T : ℝ) - (Y0 : ℝ) := (by have := congrArg (fun n : ℕ => (n : ℝ)) hcard; simpa [Nat.cast_sum, Nat.cast_sub hY0_le_T] using this)
    have hE6eq : ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)
        = (2187 * ρ / L) * (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [E6]; ring
    have h1 : (T : ℝ) - (Y0 : ℝ) ≤ 2 * Y := (by have h0 : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _; linarith [hT_le_2Y]); have hnonneg : 0 ≤ 2187 * ρ / L := (by positivity)
    have h2 : (2187 * ρ / L) * ((T : ℝ) - (Y0 : ℝ)) ≤ (2187 * ρ / L) * (2 * Y) := mul_le_mul_of_nonneg_left h1 hnonneg
    have h3 : (2187 * ρ / L) * (2 * Y) = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := by
      rw [hρdef]; have hL3 : L ^ (-(A + 2)) / L = L ^ (-(A + 3)) := (by have hsplit : L ^ (-(A + 3)) = L ^ (-(A + 2)) * L ^ (-1 : ℝ) := (by rw [← Real.rpow_add hLpos]; congr 1; ring); rw [hsplit]; have hinv : L ^ (-1 : ℝ) = L⁻¹ := (by rw [Real.rpow_neg_one]); rw [hinv, div_eq_mul_inv]); have hL3' : (L ^ (-(A + 2)) / 100000) / L = L ^ (-(A + 3)) / 100000 := (by rw [div_div, mul_comm (100000 : ℝ) L, ← div_div, hL3])
      calc (2187 * (L ^ (-(A + 2)) / 100000) / L) * (2 * Y)
          = 4374 * Y * ((L ^ (-(A + 2))) / 100000 / L) := (by ring)
        _ = 4374 * Y * ((L ^ (-(A + 3))) / 100000) := (by rw [hL3'])
        _ = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := (by ring)
    have hpowle : L ^ (-(A + 3)) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hcoef : (4374 / 100000 : ℝ) ≤ 1 := (by norm_num)
    calc ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)
        = (2187 * ρ / L) * ((T : ℝ) - (Y0 : ℝ)) := (by rw [hE6eq, hcardR])
      _ ≤ (2187 * ρ / L) * (2 * Y) := h2
      _ = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := h3
      _ ≤ 1 * Y * L ^ (-A) := by
          have h1' : (4374 / 100000 : ℝ) * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right hcoef hYpos.le
          calc (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3))
              ≤ (1 * Y) * L ^ (-A) := mul_le_mul h1' hpowle (Real.rpow_nonneg hLpos.le _) (by positivity)
            _ = 1 * Y * L ^ (-A) := (by ring)
  have hsum_all : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + C2_coef * Y * L ^ (-A) := by
    have hsplit_sum : ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T))
        = (∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E2 (Mfun i)) + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E4 (Mfun i)) + (∑ i ∈ Finset.range K, E5 (Mfun i)) + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)) := by
      simp only [Finset.sum_add_distrib]
    have hsum_bound : ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T))
        ≤ (52000000 + 14400000000000 + B_w * C_cnt) * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + (20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1) * Y * L ^ (-A) := by
      rw [hsplit_sum]
      have h1 := hsumE1
      have h2 := hsumE2
      have h3 := hsumE3
      have h4 := hsumE4
      have h5 := hsumE5
      have h6 := hsumE6
      have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
      have hY0 : 0 ≤ Y := hYpos.le
      have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
      have hLA2 : 0 ≤ L ^ (A + 2) := Real.rpow_nonneg hLpos.le _
      have hL2le : L ^ 2 ≤ L ^ (A + 2) := (by have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (2:ℝ) ≤ A + 2); simpa [Real.rpow_two] using h)
      have h1' : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
          ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A) := by
        have hmul : 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2
            ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) :=
          mul_le_mul_of_nonneg_left hL2le (by positivity)
        linarith [h1, hmul]
      have hLge1 : (1:ℝ) ≤ L ^ (A + 2) := (by have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (0:ℝ) ≤ A + 2); simpa using h)
      have h3' : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
          ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
        have hnonneg : 0 ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) := mul_nonneg (mul_nonneg hB_w0 hC_cnt_nonneg) hYc1
        have h := mul_le_mul_of_nonneg_left hLge1 hnonneg
        rw [mul_one] at h
        exact le_trans h3 h
      have hsum_le : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T) + (∑ i ∈ Finset.range K, E2 (Mfun i)) + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E4 (Mfun i)) + (∑ i ∈ Finset.range K, E5 (Mfun i)) + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T))
          ≤ (52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A)) + 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + K_lip * Y * L ^ (-A) + 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) + 1 * Y * L ^ (-A) := by
        linarith [h1', h2, h3', h4, h5, h6]
      calc ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
          + (∑ i ∈ Finset.range K, E2 (Mfun i))
          + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T))
          + (∑ i ∈ Finset.range K, E4 (Mfun i))
          + (∑ i ∈ Finset.range K, E5 (Mfun i))
          + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T))
          ≤ (52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A)) + 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + K_lip * Y * L ^ (-A) + 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) + 1 * Y * L ^ (-A) := hsum_le
        _ = (52000000 + 14400000000000 + B_w * C_cnt) * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + (20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1) * Y * L ^ (-A) := (by ring)
    refine le_trans hblocksum ?_
    refine le_trans hsum_bound ?_
    have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
    have hY0 : 0 ≤ Y := hYpos.le
    have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
    have hLA2 : 0 ≤ L ^ (A + 2) := Real.rpow_nonneg hLpos.le _
    have hC1 : 52000000 + 14400000000000 + B_w * C_cnt ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg])
    have hC2 : 20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1 ≤ C2_coef := (by dsimp only [C2_coef]; nlinarith only [hK_lip0, hC_prof_nonneg, Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) A'])
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hYc1) hLA2
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hY0) hLA
    linarith [e1, e2]
  have hcomplex_eq : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s)))
      = ((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← hYdef, ← hLdef]
    push_cast
    ring
  have hnorm : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s))‖
      = |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)| := by
    rw [hcomplex_eq, Complex.norm_real, Real.norm_eq_abs, hfilter_eq]
  have hxps : C_ps_raw ≤ x := le_trans hC_ps_ge (le_trans (by linarith : C_ps ≤ C_ps + 2) hx_ps)
  have hps_raw := hC_ps_raw x hxps; have hps : Y ^ (1 - upperC1 ε) ≤ C_ps * Y * Real.log x ^ (-(2 * A + 3)) := (by have h1 := hps_raw; rw [← hs, ← hYdef] at h1; have hcoef1 : (1 : ℝ) ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg]); have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _; have h2 : C1_coef * Y ^ (1 - upperC1 ε) ≤ C_ps_raw * Y * Real.log x ^ (-(2 * A + 3)) := (by simpa [mul_assoc] using h1); have h3 : Y ^ (1 - upperC1 ε) ≤ C1_coef * Y ^ (1 - upperC1 ε) := (by nlinarith only [hcoef1, hYc1]); have hRHSn : 0 ≤ Y * Real.log x ^ (-(2 * A + 3)) := (by positivity); have h4 : C_ps_raw * Y * Real.log x ^ (-(2 * A + 3)) ≤ C_ps * Y * Real.log x ^ (-(2 * A + 3)) := (by apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ps_ge hYpos.le) (Real.rpow_nonneg (by linarith) _)); linarith)
  have hC1final : C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2)
      ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) := by
    have h1 : C1_coef * Y ^ (1 - upperC1 ε) ≤ C1_coef * (C_ps * Y * Real.log x ^ (-(2 * A + 3))) := mul_le_mul_of_nonneg_left hps hC1_nonneg
    have h2 : L ^ (A + 2) ≤ Real.log x ^ (A + 2) := Real.rpow_le_rpow (by linarith) hLlogx (by linarith)
    have hlx1 : (1 : ℝ) ≤ Real.log x := (by linarith)
    have hpos1 : 0 ≤ C1_coef * Y ^ (1 - upperC1 ε) := (by positivity)
    calc C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2)
        ≤ (C1_coef * (C_ps * Y * Real.log x ^ (-(2 * A + 3)))) * Real.log x ^ (A + 2) := mul_le_mul h1 h2 (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = (C_ps * C1_coef) * Y * (Real.log x ^ (-(2 * A + 3)) * Real.log x ^ (A + 2)) := (by ring)
      _ = (C_ps * C1_coef) * Y * Real.log x ^ (-(A + 1)) := (by rw [← Real.rpow_add (by linarith : 0 < Real.log x)]; congr 2; ring)
      _ ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact Real.rpow_le_rpow_of_exponent_le hlx1 (by linarith))
  have hC2final : C2_coef * Y * L ^ (-A) ≤ (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := by
    have h1 : L ^ (-A) ≤ ((2 : ℝ) ^ A) * Real.log x ^ (-A) := by
      have hL2 : (1 / 2) * Real.log x ≤ L := (by rw [hL_eq]; nlinarith only [hs_half, hxlog]); have h0 : (0 : ℝ) < (1 / 2) * Real.log x := (by linarith)
      have h2 : L ^ (-A) ≤ ((1 / 2) * Real.log x) ^ (-A) := Real.rpow_le_rpow_of_nonpos h0 hL2 (by linarith)
      have h3 : ((1 / 2) * Real.log x) ^ (-A) = ((2 : ℝ) ^ A) * Real.log x ^ (-A) := by
        rw [show (1 / 2) * Real.log x = Real.log x / 2 by ring, Real.div_rpow (by linarith) (by norm_num) (-A)]
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; rw [div_eq_mul_inv, inv_inv]; ring
      linarith [h2, h3]
    calc C2_coef * Y * L ^ (-A) ≤ C2_coef * Y * (((2 : ℝ) ^ A) * Real.log x ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := (by ring)
  have hfinal : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ C_final * Y * Real.log x ^ (-A) := by
    calc _ ≤ C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + C2_coef * Y * L ^ (-A) := hsum_all
      _ ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) + (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := add_le_add hC1final hC2final
      _ ≤ C_final * Y * Real.log x ^ (-A) := (by have hnonneg : 0 ≤ Y * Real.log x ^ (-A) := (by positivity); nlinarith only [hCfinal_ge, hnonneg])
  calc ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s))‖
      = |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)| := hnorm
    _ ≤ C_final * Y * Real.log x ^ (-A) := hfinal
    _ = C_final * x ^ s * Real.log x ^ (-A) := (by rw [hYdef])

/-- LEAF: repeated prime factors in the deleted part of k_m, P0069 page 53. MEDIUM, for Open
Math OS: on J, the terms with p^2 ∣ m for a prime p ≥ m^c1, weighted by log m over log Y, have mass
at most C Y^(1-c1). Bounded weight, at most (1/c1)^3 triples, and at most 2Y Σ_{p ≥ Y^c1} p^(-2)
plus (2Y)^(1/2) such m, with c1 about 1/8. Easier than the parent: a counting bound, no density.
Non-vacuity: m = q^2 r in J with q a prime near Y^c1. -/
private theorem d512_upper_self_scaled_deleted_repeated_prime_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 0 else 1)) : ℝ) : ℂ))‖ ≤
          C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
  obtain ⟨B, hB0, hB⟩ := d512_priv_weight_bounded hε hε8
  obtain ⟨C, hC⟩ := d512_priv_repeated_prime_count hε hε8
  refine ⟨max (max C 4) 0 + |B| * |C| + 1, fun x hx t _ _ => ?_⟩
  have hbase : (max (max C 4) 0 : ℝ) ≤ max (max C 4) 0 + |B| * |C| + 1 := by
    have : (0:ℝ) ≤ |B| * |C| + 1 := by positivity
    linarith
  have hx4 : (4:ℝ) ≤ x :=
    le_trans (le_trans (le_max_right C 4) (le_max_left _ 0)) (le_trans hbase hx)
  have hxC : C ≤ x :=
    le_trans (le_trans (le_max_left C 4) (le_max_left _ 0)) (le_trans hbase hx)
  set P : ℕ → Prop := fun m => ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
  set S := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
  set T := (rightInterval ε x).filter (fun m : ℕ => ¬ P m)
  set w : ℕ → ℝ := fun m => Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
          (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)
  have hY : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by positivity
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if P m then 0 else 1)) : ℝ) : ℂ))) =
      (((∑ m ∈ S, w m * (if P m then 0 else 1) : ℝ)) : ℂ) := by
    push_cast [w]; refine Finset.sum_congr rfl (fun m _ => ?_); ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ m ∈ S, |w m * (if P m then 0 else 1)| ≤
      |B| * (if P m then 0 else 1) := by
    intro m hm
    have hmJ : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    by_cases h : P m
    · simp [h]
    · simp only [h, if_false, mul_one]
      exact le_trans (hB x hx4 m hmJ) (le_abs_self B)
  calc |∑ m ∈ S, w m * (if P m then 0 else 1)|
      ≤ ∑ m ∈ S, |w m * (if P m then 0 else 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, |B| * (if P m then 0 else 1) := Finset.sum_le_sum hterm
    _ = |B| * ((S.filter (fun m => ¬ P m)).card : ℝ) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
    _ ≤ |B| * (T.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact_mod_cast Finset.card_le_card (fun m hm => by
          simp only [S, T, Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩)
    _ ≤ |B| * (C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε)) :=
        mul_le_mul_of_nonneg_left (hC x hx4) (abs_nonneg _)
    _ ≤ |B| * (|C| * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hY) (abs_nonneg _)
    _ ≤ (max (max C 4) 0 + |B| * |C| + 1) * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
        have h1 : (0:ℝ) ≤ (max (max C 4) 0) := le_max_right _ _
        have h2 : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := hY
        have h3 : (0:ℝ) ≤ |B| * |C| + 1 := by positivity
        nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h2, mul_nonneg (abs_nonneg B) (abs_nonneg C)]



/-- LEAF: the main part of the deleted density of P0069 page 53, the set E not covered by
Lemma 33. HARD, for Codex: k_m minus its kept part at the self scale, restricted to m with no
repeated prime factor p ≥ m^c1 and weighted by log m over log Y, has on each segment from Y to t,
Y ≤ t ≤ 2Y, mass upperDeletedIntegral over log Y per element up to C Y (log x)^(-A). The prime
number theorem with de la Vallee Poussin error for p1, p2, p3 and the Buchstab asymptotic for the
cofactor n4, then partial summation to the triple integral over E. Easier than the parent: the
repeated prime terms are removed. Non-vacuity: at t = 2Y the segment is the whole interval. -/
private theorem d512_upper_self_scaled_deleted_squarefree_centred_prefix_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  exact d512_main_asm h4 h9 hω hz hε hε8 A hA

/-- Proved: the power saving Y^(1-c1) beats every power of log. -/
private theorem d512_upper_self_scaled_power_saving {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) (hA : 0 < A) (C1 : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      C1 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  set s : ℝ := 11 / 20 + ε with hs
  set c : ℝ := upperC1 ε with hc
  have hc0 : 0 < c := by rw [hc]; unfold upperC1; norm_num; linarith
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlo := (isLittleO_log_rpow_rpow_atTop A (mul_pos hs0 hc0)).bound (c := 1) one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max N 2) |C1|, fun x hx => ?_⟩
  have hx2 : (2:ℝ) ≤ x := le_trans (le_trans (le_max_right N 2) (le_max_left _ _)) hx
  have hxN : N ≤ x := le_trans (le_trans (le_max_left N 2) (le_max_left _ _)) hx
  have hC1 : |C1| ≤ max (max N 2) |C1| := le_max_right _ _
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hb := hN x hxN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hb
  have hlA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hl0 A
  have key : x ^ (-(s * c)) ≤ Real.log x ^ (-A) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hl0.le]
    exact inv_anti₀ hlA hb
  have hpow : (x ^ s) ^ (1 - c) = x ^ s * x ^ (-(s * c)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; ring_nf
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  rw [hpow]
  calc C1 * (x ^ s * x ^ (-(s * c))) ≤ |C1| * (x ^ s * x ^ (-(s * c))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C1| * (x ^ s * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hxs) (abs_nonneg _)
    _ ≤ max (max N 2) |C1| * (x ^ s * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_centred_prefix_bound` of the imported file,
verbatim, assembled from the two leaves and the proved power saving lemma: the deleted part splits
as the repeated prime part plus the main part, and the triangle inequality adds the bounds. -/
private theorem d512_upper_self_scaled_deleted_centred_prefix_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := d512_upper_self_scaled_deleted_repeated_prime_bound hε hε8
  obtain ⟨C2, hC2⟩ :=
    d512_upper_self_scaled_deleted_squarefree_centred_prefix_bound h4 h9 hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ := d512_upper_self_scaled_power_saving hε hε8 A hA C1
  refine ⟨max (max (max C1 C2) C3) 1 + |C2| + |C3|, fun x hx t htl htu => ?_⟩
  have hab : 0 ≤ |C2| + |C3| := by positivity
  have hmx : max (max (max C1 C2) C3) 1 ≤ x := by linarith
  have hx1 : C1 ≤ x := le_trans (le_trans (le_trans (le_max_left C1 C2) (le_max_left _ C3))
    (le_max_left _ 1)) hmx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_trans (le_max_right C1 C2) (le_max_left _ C3))
    (le_max_left _ 1)) hmx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ C3) (le_max_left _ 1)) hmx
  have hxo : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hmx
  set L : ℝ := Real.log (x ^ (11 / 20 + ε)) with hL
  set d : ℝ := upperDeletedIntegral ω ε with hd
  set S := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) with hS
  have hsum : ∀ m ∈ S, ((((Real.log (m : ℝ) / L *
              (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ))) =
      ((((Real.log (m : ℝ) / L *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 0 else 1)) : ℝ) : ℂ))
      + (((Real.log (m : ℝ) / L *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ))) := by
    intro m _
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hxo) _)
  refine le_trans (norm_add_le _ _) ?_
  have e1 := hC1 x hx1 t htl htu
  have e2 := hC2 x hx2 t htl htu
  have e3 := hC3 x hx3
  have hc : C3 + C2 ≤ max (max (max C1 C2) C3) 1 + |C2| + |C3| := by
    have : (0:ℝ) ≤ max (max (max C1 C2) C3) 1 := le_trans (by norm_num) (le_max_right _ 1)
    linarith [le_abs_self C2, le_abs_self C3]
  calc _ ≤ C3 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
        C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add (le_trans e1 e3) e2
    _ = (C3 + C2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (max (max (max C1 C2) C3) 1 + |C2| + |C3|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hc hYL
    _ = _ := by ring


/-! ### Elementary facts for the self scaled rough prefix bound -/

private lemma rgh_c4_bounds {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (1 / 4 : ℝ) ≤ upperC4 ε ∧ upperC4 ε ≤ 1 / 2 := by
  unfold upperC4
  have h2 : (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 = (1 : ℝ) / 64 - 1 / 400000 := by norm_num
  rw [h2]
  constructor <;> nlinarith only [hε.le, hε8]

private lemma rgh_forall_primeFactors_le_iff {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    (∀ p ∈ m.primeFactors, w ≤ (p : ℝ)) ↔ w ≤ (m.minFac : ℝ) := by
  constructor
  · intro h
    exact h _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩)
  · intro h p hp
    obtain ⟨hpq, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact h.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpq.two_le hpdvd)

private lemma rgh_upperRough_eq_minFac {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    upperRough m w = if w ≤ (m.minFac : ℝ) then 1 else 0 := by
  unfold upperRough
  by_cases h : ∀ p ∈ m.primeFactors, w ≤ (p : ℝ)
  · rw [if_pos h, if_pos ((rgh_forall_primeFactors_le_iff hm w).1 h)]
  · rw [if_neg h, if_neg (fun hw => h ((rgh_forall_primeFactors_le_iff hm w).2 hw))]

private lemma rgh_roughIndicator_eq_minFac {n : ℕ} (hn : 2 ≤ n) (z : ℕ) :
    Task308.roughIndicator n z = if z ≤ n.minFac then 1 else 0 := by
  unfold Task308.roughIndicator
  by_cases h : z ≤ n.minFac
  · rw [if_pos (Or.inr h), if_pos h]
  · rw [if_neg (fun hh => hh.elim (by omega) h), if_neg h]

private lemma rgh_upperRough_eq_roughIndicator_ceil {n : ℕ} (hn : 2 ≤ n) (L : ℝ) :
    upperRough n L = Task308.roughIndicator n ⌈L⌉₊ := by
  rw [rgh_upperRough_eq_minFac hn, rgh_roughIndicator_eq_minFac hn]
  have key : L ≤ (n.minFac : ℝ) ↔ ⌈L⌉₊ ≤ n.minFac := by
    constructor
    · intro h
      exact Nat.ceil_le.mpr h
    · intro h
      exact le_trans (Nat.le_ceil L) (by exact_mod_cast h)
  by_cases h : L ≤ (n.minFac : ℝ)
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun hc => h (key.mpr hc))]

private lemma rgh_roughIndicator_le_one (n z : ℕ) : Task308.roughIndicator n z ≤ 1 := by
  unfold Task308.roughIndicator
  split_ifs <;> norm_num

private lemma rgh_roughIndicator_le_of_le {n z z' : ℕ} (h : z ≤ z') :
    Task308.roughIndicator n z' ≤ Task308.roughIndicator n z := by
  have h01 : Task308.roughIndicator n z = 0 ∨ Task308.roughIndicator n z = 1 := by
    unfold Task308.roughIndicator
    split_ifs <;> simp
  have key : Task308.roughIndicator n z = 0 → Task308.roughIndicator n z' = 0 := by
    intro h0
    unfold Task308.roughIndicator at h0 ⊢
    by_cases hh : n = 1 ∨ z' ≤ n.minFac
    · have h2 : n = 1 ∨ z ≤ n.minFac := hh.elim Or.inl (fun h3 => Or.inr (le_trans h h3))
      rw [if_pos h2] at h0
      exact absurd h0 (by norm_num)
    · rw [if_neg hh]
  rcases h01 with h0 | h1
  · rw [h0, key h0]
  · rw [h1]; exact rgh_roughIndicator_le_one n z'

private lemma rgh_roughIndicator_eq_sub_minFac {n z M : ℕ} (hn : 2 ≤ n) (hzM : z ≤ M) :
    Task308.roughIndicator n M =
      Task308.roughIndicator n z -
        (if z ≤ n.minFac ∧ n.minFac < M then (1 : ℝ) else 0) := by
  unfold Task308.roughIndicator
  by_cases hz : z ≤ n.minFac
  · by_cases hM : n.minFac < M
    · rw [if_neg (by omega : ¬ (n = 1 ∨ M ≤ n.minFac)),
          if_pos (by omega : n = 1 ∨ z ≤ n.minFac),
          if_pos (by omega : z ≤ n.minFac ∧ n.minFac < M)]
      norm_num
    · rw [if_pos (by omega : n = 1 ∨ M ≤ n.minFac),
          if_pos (by omega : n = 1 ∨ z ≤ n.minFac),
          if_neg (by omega : ¬ (z ≤ n.minFac ∧ n.minFac < M))]
      norm_num
  · rw [if_neg (by omega : ¬ (n = 1 ∨ M ≤ n.minFac)),
        if_neg (by omega : ¬ (n = 1 ∨ z ≤ n.minFac)),
        if_neg (by omega : ¬ (z ≤ n.minFac ∧ n.minFac < M))]
    norm_num

private lemma rgh_mem_primeFactors_div {m p r : ℕ} (hp : p ∈ m.primeFactors)
    (hr : r ∈ m.primeFactors) (hpr : p ≠ r) : p ∈ (m / r).primeFactors := by
  obtain ⟨hpp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hrp, hrm, -⟩ := Nat.mem_primeFactors.mp hr
  have hmr : m / r ≠ 0 := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrm
    exact (Nat.div_pos this hrp.pos).ne'
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hmr⟩
  have hm : m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
  rw [hm] at hpm
  rcases (Nat.Prime.dvd_mul hpp).mp hpm with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hrp).mp h) hpr
  · exact h

private lemma rgh_rough_eq_zero {n p : ℕ} {w : ℝ} (hp : p ∈ n.primeFactors)
    (hpw : (p : ℝ) < w) : upperRough n w = 0 := by
  unfold upperRough
  rw [if_neg]
  intro h
  exact absurd (h p hp) (not_le.mpr hpw)

private lemma rgh_raw_eq_zero_of_small_prime {ε Y : ℝ} {m p : ℕ}
    (hp : p ∈ m.primeFactors) (hpY : (p : ℝ) < Y ^ upperC1 ε) :
    upperRawWeight ε Y m = 0 := by
  have hne : ∀ r : ℕ, Y ^ upperC1 ε ≤ (r : ℝ) → p ≠ r := by
    intro r hr h; subst h; linarith
  have hg : upperG ε Y m = 0 := rgh_rough_eq_zero hp hpY
  have hh : upperH ε Y m = 0 := by
    unfold upperH
    refine Finset.sum_eq_zero fun p1 hp1 => ?_
    obtain ⟨hp1m, hp1Y, -⟩ := Finset.mem_filter.mp hp1
    exact rgh_rough_eq_zero (rgh_mem_primeFactors_div hp hp1m (hne p1 hp1Y)) hpY
  have hj : upperJ ε Y m = 0 := by
    unfold upperJ
    refine Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 => ?_
    obtain ⟨hp1m, hp1Y, -⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2m, hp2Y, -⟩ := Finset.mem_filter.mp hp2
    have h1 := rgh_mem_primeFactors_div hp hp1m (hne p1 hp1Y)
    exact rgh_rough_eq_zero (rgh_mem_primeFactors_div h1 hp2m (hne p2 hp2Y)) hpY
  have hk : upperKept ε Y m = 0 := by
    unfold upperKept
    refine Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 =>
      Finset.sum_eq_zero fun p3 hp3 => ?_
    obtain ⟨hp1m, hp1Y, -⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2m, hp2Y, -⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hp3m, hp3Y, -⟩ := Finset.mem_filter.mp hp3
    have h1 := rgh_mem_primeFactors_div hp hp1m (hne p1 hp1Y)
    have h2 := rgh_mem_primeFactors_div h1 hp2m (hne p2 hp2Y)
    have h3 := rgh_mem_primeFactors_div h2 hp3m (hne p3 hp3Y)
    split_ifs
    · exact rgh_rough_eq_zero h3 (lt_of_lt_of_le hpY hp3Y)
    · rfl
  unfold upperRawWeight
  rw [hg, hh, hj, hk]; ring

private lemma rgh_raw_weight_self_eq_rough_add_deleted (ε : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    upperRawWeight ε (m : ℝ) m =
      upperRough m ((m : ℝ) ^ (1/4+(2*(1/16-1/10^5))/8-ε)) +
        (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) := by
  have h := upper_rough_four_term ε (Y := (m : ℝ)) (by exact_mod_cast hm) m
  unfold upperC4 at h
  rw [h]
  unfold upperRawWeight
  ring

private lemma rgh_inv_sum_Ioc_le_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  have h := AntitoneOn.sum_le_integral_Ico (a := A) (b := B) (f := fun x : ℝ => x⁻¹) hAB
    (inv_antitoneOn_Icc_right (by exact_mod_cast hA))
  have hsum : ∑ i ∈ Finset.Ico A B, ((i + 1 : ℕ) : ℝ)⁻¹ =
      ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_bij (fun i hi => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Ioc]; omega
    · intro i1 h1 i2 h2 h; omega
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi; simp only [one_div]
  rw [← hsum]; refine h.trans ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc (A : ℝ) (B : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hAB)]
    intro hmem
    have := hmem.1
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    linarith
  rw [integral_inv h0]
  rw [Real.log_div (by exact_mod_cast (show B ≠ 0 by omega))
    (by exact_mod_cast (show A ≠ 0 by omega))]

private lemma rgh_inv_sum_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (k : ℝ) ≤
      1 / (A : ℝ) + (Real.log (B : ℝ) - Real.log (A : ℝ)) := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hAB]
  gcongr
  exact rgh_inv_sum_Ioc_le_log hA hAB

private lemma rgh_card_multiples_Ioc_le (M N d : ℕ) (hd : 0 < d) :
    ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℝ) ≤
      ((N - M : ℕ) : ℝ) / (d : ℝ) + 1) := by
  classical
  by_cases hMN : M ≤ N
  · have hc : ((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card ≤
        (Finset.Ioc (M / d) (N / d)).card := by
      refine Finset.card_le_card_of_injOn (fun m : ℕ => m / d) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
        refine ⟨?_, Nat.div_le_div_right hm.1.2⟩
        have hdm : d * (m / d) = m := Nat.mul_div_cancel' hm.2
        have hle : d * (M / d) ≤ M := by
          rw [mul_comm]; exact Nat.div_mul_le_self M d
        have hlt : d * (M / d) < d * (m / d) := by
          rw [hdm]; exact lt_of_le_of_lt hle hm.1.1
        exact Nat.lt_of_mul_lt_mul_left hlt
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm1 hm2
        have h1 : d * (m1 / d) = m1 := Nat.mul_div_cancel' hm1.2
        have h2 : d * (m2 / d) = m2 := Nat.mul_div_cancel' hm2.2
        rw [← h1, ← h2]; exact congrArg (fun x => d * x) heq
    rw [Nat.card_Ioc] at hc
    have hsub : (N / d - M / d : ℕ) ≤ (N - M) / d + 1 := by
      have h := Nat.add_div_le_div_add_div_add_one M (N - M) d
      have hMN' : M + (N - M) = N := by omega
      rw [hMN'] at h
      by_cases hle : N / d ≤ M / d
      · have hzero : N / d - M / d = 0 := Nat.sub_eq_zero_of_le hle
        rw [hzero]; exact Nat.zero_le _
      · have hlt : M / d ≤ N / d := le_of_not_ge hle
        omega
    have hleR : ((N / d - M / d : ℕ) : ℝ) ≤ (((N - M) / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsub
    have hdiv : (((N - M) / d : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd)]
      have hmul : ((N - M) / d) * d ≤ N - M := Nat.div_mul_le_self (N - M) d
      exact_mod_cast hmul
    have h4 : (((N - M) / d + 1 : ℕ) : ℝ) = (((N - M) / d : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [h4] at hleR
    have hcR : ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℕ) : ℝ) ≤
        ((N / d - M / d : ℕ) : ℝ) := by exact_mod_cast hc
    linarith
  · push_neg at hMN
    have hemp : (Finset.Ioc M N).filter (fun m : ℕ => d ∣ m) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro m hm
      have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      omega
    rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hnonneg : 0 ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := by positivity
    linarith [show (0 : ℝ) ≤ 1 by norm_num]

private lemma rgh_log_pow_le_rpow {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ Y : ℝ, X ≤ Y → Real.log Y ^ A ≤ Y ^ c := by
  set δ : ℝ := c / (4 * A) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδA : δ * A = c / 4 := by rw [hδdef]; field_simp
  refine ⟨max 1 ((1 / δ) ^ (4 * A / c)), le_max_left _ _, fun Y hY => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlog := Real.log_le_rpow_div hY0.le hδpos
  have hstep1 : Real.log Y ^ A ≤ (Y ^ δ / δ) ^ A := Real.rpow_le_rpow hlog0 hlog hA.le
  have hstep2 : (Y ^ δ / δ) ^ A = Y ^ (c / 4) / δ ^ A := by
    rw [Real.div_rpow (Real.rpow_nonneg hY0.le δ) hδpos.le, ← Real.rpow_mul hY0.le, hδA]
  have hYbig : (1 / δ) ^ (4 * A / c) ≤ Y := le_trans (le_max_right _ _) hY
  have hpow : (1 / δ) ^ A ≤ Y ^ (c / 4) := by
    have hexp : (4 * A / c) * (c / 4) = A := by field_simp
    calc (1 / δ) ^ A = ((1 / δ) ^ (4 * A / c)) ^ (c / 4) := by
          rw [← Real.rpow_mul (by positivity), hexp]
      _ ≤ Y ^ (c / 4) := Real.rpow_le_rpow (by positivity) hYbig (by positivity)
  have hdelta : (1 : ℝ) / δ ^ A = (1 / δ) ^ A := by
    rw [one_div, one_div, Real.inv_rpow hδpos.le]
  have hfinal : Y ^ (c / 4) / δ ^ A ≤ Y ^ c := by
    have hre : Y ^ (c / 4) / δ ^ A = Y ^ (c / 4) * (1 / δ ^ A) := by ring
    rw [hre, hdelta]
    calc Y ^ (c / 4) * (1 / δ) ^ A ≤ Y ^ (c / 4) * Y ^ (c / 4) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (c / 4 + c / 4) := (Real.rpow_add hY0 _ _).symm
      _ = Y ^ (c / 2) := by ring_nf
      _ ≤ Y ^ c := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  calc Real.log Y ^ A ≤ (Y ^ δ / δ) ^ A := hstep1
    _ = Y ^ (c / 4) / δ ^ A := hstep2
    _ ≤ Y ^ c := hfinal

private lemma rgh_card_minFac_window_le {M Nb z Zb : ℕ} (hM4 : 4 ≤ M) (hMNb : M ≤ Nb)
    (hz1 : 1 ≤ z) (hzZb : z ≤ Zb) :
    (((Finset.Ioc M Nb).filter (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)).card : ℝ)
      ≤ ((Nb - M : ℕ) : ℝ) * ((1 : ℝ) / (z : ℝ) + (Real.log (Zb : ℝ) - Real.log (z : ℝ)))
        + ((Zb - z : ℕ) : ℝ) := by
  classical
  let S := (Finset.Ioc M Nb).filter (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)
  have hSsub : S ⊆ Finset.Ioc M Nb := Finset.filter_subset _ _
  have hpt : ∀ m ∈ S, (1 : ℝ) ≤
      ∑ p ∈ Finset.Ico z Zb, (if p ∣ m then (1 : ℝ) else 0) := by
    intro m hm
    obtain ⟨hmI, hle, hlt⟩ := Finset.mem_filter.mp hm
    have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hmI).1; omega
    have hminmem : m.minFac ∈ Finset.Ico z Zb := Finset.mem_Ico.mpr ⟨hle, hlt⟩
    have hdiv : m.minFac ∣ m := Nat.minFac_dvd m
    have hle_sum : (if m.minFac ∣ m then (1 : ℝ) else 0) ≤
        ∑ p ∈ Finset.Ico z Zb, (if p ∣ m then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun p => if p ∣ m then (1 : ℝ) else 0)
        (fun p hp => by split_ifs <;> norm_num) hminmem
    simpa [hdiv] using hle_sum
  have hcardR : (S.card : ℝ) ≤
      ∑ m ∈ S, ∑ p ∈ Finset.Ico z Zb, (if p ∣ m then (1 : ℝ) else 0) := by
    calc (S.card : ℝ) = ∑ m ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hpt
  have hinner : ∀ p : ℕ,
      ∑ m ∈ S, (if p ∣ m then (1 : ℝ) else 0)
        ≤ (((Finset.Ioc M Nb).filter (fun m : ℕ => p ∣ m)).card : ℝ) := by
    intro p
    rw [show ∑ m ∈ S, (if p ∣ m then (1 : ℝ) else 0)
          = ((S.filter (fun m : ℕ => p ∣ m)).card : ℝ) from by
        rw [Finset.natCast_card_filter]]
    exact_mod_cast Finset.card_le_card (fun m hm => by
      obtain ⟨hmS, hdvd⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hSsub hmS, hdvd⟩)
  calc (S.card : ℝ)
      ≤ ∑ m ∈ S, ∑ p ∈ Finset.Ico z Zb, (if p ∣ m then (1 : ℝ) else 0) := hcardR
    _ = ∑ p ∈ Finset.Ico z Zb, ∑ m ∈ S, (if p ∣ m then (1 : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ Finset.Ico z Zb,
          (((Finset.Ioc M Nb).filter (fun m : ℕ => p ∣ m)).card : ℝ) :=
        Finset.sum_le_sum (fun p _ => hinner p)
    _ ≤ ∑ p ∈ Finset.Ico z Zb, (((Nb - M : ℕ) : ℝ) / (p : ℝ) + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : 0 < p := by have := (Finset.mem_Ico.mp hp).1; omega
        exact rgh_card_multiples_Ioc_le M Nb p hp1
    _ = ((Nb - M : ℕ) : ℝ) * (∑ p ∈ Finset.Ico z Zb, (1 : ℝ) / (p : ℝ))
          + ((Zb - z : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p hp => by ring
        · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    _ ≤ ((Nb - M : ℕ) : ℝ) * ((1 : ℝ) / (z : ℝ) + (Real.log (Zb : ℝ) - Real.log (z : ℝ)))
          + ((Zb - z : ℕ) : ℝ) := by
        have hsum : ∑ p ∈ Finset.Ico z Zb, (1 : ℝ) / (p : ℝ) ≤
            1 / (z : ℝ) + (Real.log (Zb : ℝ) - Real.log (z : ℝ)) := by
          have hsub : Finset.Ico z Zb ⊆ Finset.Icc z Zb := by
            intro p hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hp).1, le_of_lt (Finset.mem_Ico.mp hp).2⟩
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => by positivity)) (rgh_inv_sum_Icc_le hz1 hzZb)
        have h' := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (Nb - M) : (0 : ℝ) ≤ ((Nb - M : ℕ) : ℝ))
        linarith

set_option maxHeartbeats 1000000 in
private lemma rgh_profile_difference_le
    {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε x L ρ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hLdef : L = Real.log (x ^ (11 / 20 + ε)))
    (hxpos : 0 < x) (hxlog : 100 ≤ Real.log x)
    {M Nb : ℕ} (hM4 : 4 ≤ M) (hMNb : M ≤ Nb)
    (hNbM : (Nb : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ))
    (hMY : x ^ (11 / 20 + ε) / 2 ≤ (M : ℝ))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {m : ℕ} (hm : m ∈ Finset.Ioc M Nb) :
    |Real.log (m : ℝ) / L *
        (ω (Real.log (m : ℝ) / Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ)) /
          Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ))
      - (ω (1 / upperC4 ε) / upperC4 ε) / L|
    ≤ 500 * (ρ + (M : ℝ) ^ (-(upperC4 ε))) / L ^ 2 := by
  set c4 : ℝ := upperC4 ε with hc4def
  have hc4b := rgh_c4_bounds hε hε8
  have hc4pos : 0 < c4 := by rw [hc4def]; linarith [hc4b.1]
  have hc4le : c4 ≤ 1 / 2 := by rw [hc4def]; exact hc4b.2
  set z : ℕ := ⌈(M : ℝ) ^ c4⌉₊ with hzdef
  set Lz : ℝ := Real.log (z : ℝ) with hLzdef
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hMpowpos : (0 : ℝ) < (M : ℝ) ^ c4 := Real.rpow_pos_of_pos hMpos _
  have hz_ge : (M : ℝ) ^ c4 ≤ (z : ℝ) := Nat.le_ceil _
  have hz_lt : (z : ℝ) < (M : ℝ) ^ c4 + 1 := by
    rw [hzdef]; exact Nat.ceil_lt_add_one hMpowpos.le
  have hzpos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hMpowpos hz_ge
  have hz_gt1 : (1 : ℝ) < (z : ℝ) := lt_of_lt_of_le (Real.one_lt_rpow hM1 hc4pos) hz_ge
  have hLzpos : 0 < Lz := by rw [hLzdef]; exact Real.log_pos hz_gt1
  have hs : (1 / 2 : ℝ) ≤ 11 / 20 + ε := by linarith
  have hL_eq : L = (11 / 20 + ε) * Real.log x := by
    rw [hLdef, Real.log_rpow hxpos]
  have hLge50 : 50 ≤ L := by
    rw [hL_eq]; nlinarith only [hxlog, hs]
  have hLpos : 0 < L := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := by rw [hYdef]; positivity
  have hMY' : Y / 2 ≤ (M : ℝ) := by simpa [Y] using hMY
  have hlog2le : Real.log 2 ≤ L / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hLm_ge : L / 2 ≤ Real.log (M : ℝ) := by
    have h1 : Real.log (Y / 2) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by linarith) hMY'
    rw [Real.log_div hYpos.ne' (by norm_num)] at h1
    have h2 : Real.log Y = L := by rw [hLdef, hYdef]
    linarith
  set Lm : ℝ := Real.log (M : ℝ) with hLmdef
  set lm : ℝ := Real.log (m : ℝ) with hlmdef
  have hmM : M < m := (Finset.mem_Ioc.mp hm).1
  have hmNb : m ≤ Nb := (Finset.mem_Ioc.mp hm).2
  have hlogm_ge : Lm ≤ lm := by
    rw [hLmdef, hlmdef]
    exact Real.log_le_log hMpos (by exact_mod_cast hmM.le)
  have hlogm_le : lm ≤ Lm + 3 * ρ := by
    rw [hlmdef, hLmdef]
    have h1 : (m : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ) :=
      le_trans (by exact_mod_cast hmNb) hNbM
    have h2 : Real.log (m : ℝ) ≤ Real.log ((1 + 3 * ρ) * (M : ℝ)) :=
      Real.log_le_log (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (show 0 < m by omega)) h1
    rw [Real.log_mul (by linarith) hMpos.ne'] at h2
    have h3 : Real.log (1 + 3 * ρ) ≤ 3 * ρ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * ρ by linarith)
      linarith
    linarith
  have hratio_pos : 0 < (z : ℝ) / (M : ℝ) ^ c4 := div_pos hzpos hMpowpos
  have hlog_ratio_le : Real.log ((z : ℝ) / (M : ℝ) ^ c4) ≤ 1 / (M : ℝ) ^ c4 := by
    have h := Real.log_le_sub_one_of_pos hratio_pos
    have hsub : (z : ℝ) / (M : ℝ) ^ c4 - 1 ≤ 1 / (M : ℝ) ^ c4 := by
      have hzdiv : (z : ℝ) / (M : ℝ) ^ c4 ≤ 1 + 1 / (M : ℝ) ^ c4 := by
        rw [div_le_iff₀ hMpowpos]
        have hmul : (1 + 1 / (M : ℝ) ^ c4) * (M : ℝ) ^ c4 = (M : ℝ) ^ c4 + 1 := by
          field_simp [ne_of_gt hMpowpos] <;> ring
        linarith [hz_lt, hmul]
      linarith
    linarith
  have hlog_ratio_nonneg : 0 ≤ Real.log ((z : ℝ) / (M : ℝ) ^ c4) :=
    Real.log_nonneg (by rw [one_le_div hMpowpos]; exact hz_ge)
  have hLz_eq : Lz = c4 * Lm + Real.log ((z : ℝ) / (M : ℝ) ^ c4) := by
    have h1 : Real.log ((z : ℝ) / (M : ℝ) ^ c4) = Lz - c4 * Lm := by
      rw [Real.log_div hzpos.ne' hMpowpos.ne', Real.log_rpow hMpos, hLzdef, hLmdef]
    linarith
  have hLz_bound_abs : |Lz - c4 * Lm| ≤ 1 / (M : ℝ) ^ c4 := by
    rw [abs_of_nonneg (by linarith [hLz_eq, hlog_ratio_nonneg])]
    linarith [hLz_eq, hlog_ratio_le]
  have hneg : (M : ℝ) ^ (-c4) = 1 / (M : ℝ) ^ c4 := by
    rw [Real.rpow_neg hMpos.le, one_div]
  set u : ℝ := lm / Lz with hudef
  have hu_diff : |u - 1 / c4| ≤ 100 * (ρ + 1 / (M : ℝ) ^ c4) / L := by
    have hu_eq : u - 1 / c4 = (c4 * lm - Lz) / (c4 * Lz) := by
      rw [hudef]; field_simp [hc4pos.ne', hLzpos.ne']
    have hnum_bound : |c4 * lm - Lz| ≤ 3 * ρ + 1 / (M : ℝ) ^ c4 := by
      have hsplit : c4 * lm - Lz = c4 * (lm - Lm) - (Lz - c4 * Lm) := by ring
      rw [hsplit]
      have h1 : |c4 * (lm - Lm)| = c4 * (lm - Lm) := by
        rw [abs_of_nonneg (by nlinarith only [hlogm_ge, hc4pos])]
      calc |c4 * (lm - Lm) - (Lz - c4 * Lm)|
          ≤ |c4 * (lm - Lm)| + |Lz - c4 * Lm| := abs_sub _ _
        _ = c4 * (lm - Lm) + |Lz - c4 * Lm| := by rw [h1]
        _ ≤ c4 * (3 * ρ) + 1 / (M : ℝ) ^ c4 := by
            have h4 : c4 * (lm - Lm) ≤ c4 * (3 * ρ) :=
              mul_le_mul_of_nonneg_left (by linarith) hc4pos.le
            linarith [hLz_bound_abs]
        _ ≤ 3 * ρ + 1 / (M : ℝ) ^ c4 := by
            have hc4le1 : c4 ≤ 1 := by linarith [hc4le]
            have h3 : c4 * (3 * ρ) ≤ 3 * ρ := by
              calc c4 * (3 * ρ) ≤ 1 * (3 * ρ) :=
                    mul_le_mul_of_nonneg_right hc4le1 (by positivity)
                _ = 3 * ρ := by ring
            linarith
    have hden : L / 32 ≤ c4 * Lz := by
      have h1 : c4 * (c4 * Lm) ≤ c4 * Lz := by
        have h2 : c4 * Lm ≤ Lz := by linarith [hLz_eq, hlog_ratio_nonneg]
        exact mul_le_mul_of_nonneg_left h2 hc4pos.le
      have hc4ge : (1 / 4 : ℝ) ≤ c4 := by rw [hc4def]; exact hc4b.1
      have h3 : (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (L / 2)) ≤ c4 * (c4 * Lm) :=
        mul_le_mul hc4ge (mul_le_mul hc4ge hLm_ge (by positivity) hc4pos.le)
          (by positivity) hc4pos.le
      linarith
    have hdenpos : 0 < c4 * Lz := mul_pos hc4pos hLzpos
    have h32pos : 0 < L / 32 := by positivity
    rw [hu_eq, abs_div, abs_of_pos hdenpos]
    have hstep : |c4 * lm - Lz| / (c4 * Lz) ≤ (3 * ρ + 1 / (M : ℝ) ^ c4) / (L / 32) := by
      rw [div_le_div_iff₀ hdenpos h32pos]
      have hnon : 0 ≤ 3 * ρ + 1 / (M : ℝ) ^ c4 := by positivity
      exact mul_le_mul hnum_bound hden h32pos.le hnon
    refine le_trans hstep ?_
    have h32 : 32 * (3 * ρ + 1 / (M : ℝ) ^ c4) ≤ 100 * (ρ + 1 / (M : ℝ) ^ c4) := by
      nlinarith only [hρ0.le, hρ1, show 0 ≤ 1 / (M : ℝ) ^ c4 by positivity]
    calc (3 * ρ + 1 / (M : ℝ) ^ c4) / (L / 32)
        = 32 * (3 * ρ + 1 / (M : ℝ) ^ c4) / L := by field_simp
      _ ≤ 100 * (ρ + 1 / (M : ℝ) ^ c4) / L := by gcongr
  have hu_ge1 : 1 ≤ u := by
    rw [hudef, le_div_iff₀ hLzpos, one_mul]
    have h1 : Lz ≤ c4 * Lm + 1 / (M : ℝ) ^ c4 := by linarith [hLz_eq, hlog_ratio_le]
    have hMpow1 : (1 : ℝ) ≤ (M : ℝ) ^ c4 := le_of_lt (Real.one_lt_rpow hM1 hc4pos)
    have hinv_le1 : 1 / (M : ℝ) ^ c4 ≤ 1 := by
      rw [div_le_one hMpowpos]; exact hMpow1
    have h2 : c4 * Lm + 1 / (M : ℝ) ^ c4 ≤ Lm := by
      nlinarith only [hc4le, hLm_ge, hLpos, hLge50, hinv_le1]
    linarith [hlogm_ge, h1]
  have hu0_ge1 : (1 : ℝ) ≤ 1 / c4 := by
    rw [le_div_iff₀ hc4pos]; nlinarith only [hc4le]
  have hlip := LeanLab.BHP1997.LowerShortC165.buchstab_lipschitz_abs hω hz
    (u := u) (v := 1 / c4) hu_ge1 hu0_ge1
  have hbnd := LeanLab.BHP1997.LowerShortC165.abs_buchstab_le_one hω hz u
  have huomega : |u * ω u - (1 / c4) * ω (1 / c4)| ≤ 5 * |u - 1 / c4| := by
    have hsplit : u * ω u - (1 / c4) * ω (1 / c4) =
        (u - 1 / c4) * ω u + (1 / c4) * (ω u - ω (1 / c4)) := by ring
    rw [hsplit]
    calc |(u - 1 / c4) * ω u + (1 / c4) * (ω u - ω (1 / c4))|
        ≤ |(u - 1 / c4) * ω u| + |(1 / c4) * (ω u - ω (1 / c4))| := abs_add_le _ _
      _ = |u - 1 / c4| * |ω u| + (1 / c4) * |ω u - ω (1 / c4)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / c4)]
      _ ≤ |u - 1 / c4| * 1 + (1 / c4) * |u - 1 / c4| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = (1 + 1 / c4) * |u - 1 / c4| := by ring
      _ ≤ 5 * |u - 1 / c4| := by
          have h1c : 1 / c4 ≤ 4 := by
            rw [div_le_iff₀ hc4pos]; nlinarith only [hc4b.1]
          have hnn : 0 ≤ |u - 1 / c4| := abs_nonneg _
          nlinarith
  have hrewrite : Real.log (m : ℝ) / L *
        (ω (Real.log (m : ℝ) / Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ)) /
          Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ))
      - (ω (1 / upperC4 ε) / upperC4 ε) / L
      = (1 / L) * (u * ω u - (1 / c4) * ω (1 / c4)) := by
    rw [← hlmdef, ← hzdef, ← hLzdef, ← hc4def, hudef]
    field_simp [hLpos.ne', hLzpos.ne', hc4pos.ne'] <;> ring
  have hrewrite' : Real.log (m : ℝ) / L *
        (ω (Real.log (m : ℝ) / Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ)) /
          Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ))
      - (ω (1 / upperC4 ε) / upperC4 ε) / L
      = (1 / L) * (u * ω u - (1 / c4) * ω (1 / c4)) := hrewrite
  calc |Real.log (m : ℝ) / L *
        (ω (Real.log (m : ℝ) / Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ)) /
          Real.log (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ))
      - (ω (1 / upperC4 ε) / upperC4 ε) / L|
      = |(1 / L) * (u * ω u - (1 / c4) * ω (1 / c4))| := by rw [hrewrite]
    _ = (1 / L) * |u * ω u - (1 / c4) * ω (1 / c4)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
    _ ≤ (1 / L) * (5 * |u - 1 / c4|) := by
        exact mul_le_mul_of_nonneg_left huomega (by positivity)
    _ ≤ (1 / L) * (5 * (100 * (ρ + 1 / (M : ℝ) ^ c4) / L)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hu_diff (by norm_num)
    _ = 500 * (ρ + 1 / (M : ℝ) ^ c4) / L ^ 2 := by ring
    _ = 500 * (ρ + (M : ℝ) ^ (-c4)) / L ^ 2 := by rw [hneg]
    _ = 500 * (ρ + (M : ℝ) ^ (-(upperC4 ε))) / L ^ 2 := by rw [hc4def]

set_option maxHeartbeats 2000000 in
private lemma rgh_block_bound
    {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {A' C_rd : ℝ} (hA' : 0 < A') (hC_rd : 0 < C_rd)
    (hRd : ∀ (X : ℝ), C_rd ≤ X → ∀ z : ℕ, X ^ (upperC4 ε / 2) ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Finset.Ioc a b,
          (Task308.roughIndicator n z - ω (Real.log (n : ℝ) / Real.log (z : ℝ)) /
            Real.log (z : ℝ))| ≤ C_rd * (b : ℝ) * Real.log X ^ (-A'))
    {x L ρ : ℝ} (hLdef : L = Real.log (x ^ (11 / 20 + ε)))
    (hxpos : 0 < x) (hxlog : 100 ≤ Real.log x)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 1000)
    {M Nb : ℕ} (hM4 : 4 ≤ M) (hMNb : M ≤ Nb)
    (hNbM : (Nb : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ))
    (hMY : x ^ (11 / 20 + ε) / 2 ≤ (M : ℝ))
    (hNb2Y : (Nb : ℝ) ≤ 2 * x ^ (11 / 20 + ε))
    (hCrd : C_rd ≤ (Nb : ℝ))
    (hzX : (Nb : ℝ) ^ (upperC4 ε / 2) ≤ (⌈(M : ℝ) ^ upperC4 ε⌉₊ : ℝ)) :
    |∑ m ∈ Finset.Ioc M Nb,
        (Real.log (m : ℝ) / L * upperRough m ((m : ℝ) ^ upperC4 ε)
          - (ω (1 / upperC4 ε) / upperC4 ε) / L)|
      ≤ 4 * C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A')
        + 2 * (((Nb - M : ℕ) : ℝ) * (3 * ρ + 3 / (M : ℝ) ^ upperC4 ε)
            + (3 * ρ * (M : ℝ) ^ upperC4 ε + 1))
        + ((Nb - M : ℕ) : ℝ) * (500 * (ρ + (M : ℝ) ^ (-(upperC4 ε))) / L ^ 2) := by
  set c4 : ℝ := upperC4 ε with hc4def
  have hc4b := rgh_c4_bounds hε hε8
  have hc4pos : 0 < c4 := by rw [hc4def]; linarith [hc4b.1]
  have hc4le : c4 ≤ 1 / 2 := by rw [hc4def]; exact hc4b.2
  have hs : (1 / 2 : ℝ) ≤ 11 / 20 + ε := by linarith
  have hL_eq : L = (11 / 20 + ε) * Real.log x := by rw [hLdef, Real.log_rpow hxpos]
  have hLge50 : 50 ≤ L := by rw [hL_eq]; nlinarith only [hxlog, hs]
  have hLpos : 0 < L := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := by rw [hYdef]; positivity
  have hNbpos : (0 : ℝ) < (Nb : ℝ) := by exact_mod_cast (show 0 < Nb by omega)
  have hlogNb_pos : 0 < Real.log (Nb : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Nb by omega))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set z : ℕ := ⌈(M : ℝ) ^ c4⌉₊ with hzdef
  set Zb : ℕ := ⌈(Nb : ℝ) ^ c4⌉₊ with hZbdef
  have hz_ge : (M : ℝ) ^ c4 ≤ (z : ℝ) := Nat.le_ceil _
  have hz_lt : (z : ℝ) < (M : ℝ) ^ c4 + 1 := by
    rw [hzdef]; exact Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hMpos _).le
  have hZb_ge : (Nb : ℝ) ^ c4 ≤ (Zb : ℝ) := Nat.le_ceil _
  have hZb_lt : (Zb : ℝ) < (Nb : ℝ) ^ c4 + 1 := by
    rw [hZbdef]; exact Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hNbpos _).le
  have hz1 : 1 ≤ z := by
    have hMpow1 : (1 : ℝ) ≤ (M : ℝ) ^ c4 :=
      le_of_lt (Real.one_lt_rpow (by exact_mod_cast (show 1 < M by omega)) hc4pos)
    exact_mod_cast (le_trans hMpow1 hz_ge)
  have hzZb : z ≤ Zb := by
    rw [hzdef, hZbdef]
    apply Nat.ceil_mono
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMNb) hc4pos.le
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hZbpos : (0 : ℝ) < (Zb : ℝ) := by exact_mod_cast (show 0 < Zb by omega)
  have hMpowpos : (0 : ℝ) < (M : ℝ) ^ c4 := Real.rpow_pos_of_pos hMpos _
  let A : ℕ → ℝ := fun n => Task308.roughIndicator n z -
    ω (Real.log (n : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ)
  let w : ℕ → ℝ := fun n => Real.log (n : ℝ) / L
  have hRd_app := hRd (Nb : ℝ) hCrd z hzX M Nb (by omega) le_rfl
  have hvar : ∑ i ∈ Finset.Ico M Nb, |w (i + 1) - w i| ≤ 1 := by
    have hstep : ∀ i ∈ Finset.Ico M Nb, |w (i + 1) - w i| = w (i + 1) - w i := by
      intro i hi
      have hipos : (0 : ℝ) < (i : ℝ) := by
        have := (Finset.mem_Ico.mp hi).1
        exact_mod_cast (show 0 < i by omega)
      have h1 : (0 : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) := by
        apply sub_nonneg.mpr
        exact Real.log_le_log hipos (by push_cast; linarith)
      have hwdef : w (i + 1) - w i = (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) / L := by
        simp only [w]; ring
      rw [hwdef, abs_of_nonneg (div_nonneg h1 hLpos.le)]
    have htel : ∑ i ∈ Finset.Ico M Nb, (w (i + 1) - w i) = w Nb - w M :=
      Finset.sum_Ico_sub (f := w) hMNb
    calc ∑ i ∈ Finset.Ico M Nb, |w (i + 1) - w i|
        = ∑ i ∈ Finset.Ico M Nb, (w (i + 1) - w i) := Finset.sum_congr rfl hstep
      _ = w Nb - w M := htel
      _ ≤ 1 := by
          simp only [w]
          rw [← sub_div]
          have hdiff : Real.log (Nb : ℝ) - Real.log (M : ℝ) ≤ 3 * ρ := by
            have h1 : Real.log (Nb : ℝ) ≤ Real.log ((1 + 3 * ρ) * (M : ℝ)) :=
              Real.log_le_log hNbpos hNbM
            rw [Real.log_mul (by linarith) hMpos.ne'] at h1
            have h2 : Real.log (1 + 3 * ρ) ≤ 3 * ρ := by
              have := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * ρ by linarith)
              linarith
            linarith
          have hdiv : (Real.log (Nb : ℝ) - Real.log (M : ℝ)) / L ≤ 3 * ρ / L :=
            div_le_div_of_nonneg_right hdiff hLpos.le
          have h3ρL1 : 3 * ρ / L ≤ 1 := by
            rw [div_le_one hLpos]; nlinarith only [hρ1, hLge50]
          calc (Real.log (Nb : ℝ) - Real.log (M : ℝ)) / L
              ≤ 3 * ρ / L := hdiv
            _ ≤ 1 := h3ρL1
  have hwNb : |w Nb| ≤ 2 := by
    simp only [w]
    have hNb2Y' : (Nb : ℝ) ≤ 2 * Y := by simpa [Y] using hNb2Y
    have h1 : Real.log (Nb : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hNbpos hNb2Y'
    rw [Real.log_mul (by norm_num) hYpos.ne'] at h1
    have hYeq : Real.log Y = L := by rw [hLdef, hYdef]
    have hlog2 : Real.log 2 ≤ L / 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      linarith
    have hnon : 0 ≤ Real.log (Nb : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega))
    rw [abs_of_nonneg (div_nonneg hnon hLpos.le), div_le_iff₀ hLpos]
    linarith
  have hw_bounds : ∀ m ∈ Finset.Ioc M Nb, 0 ≤ w m ∧ w m ≤ 2 := by
    intro m hm
    have hmn : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmNb : m ≤ Nb := (Finset.mem_Ioc.mp hm).2
    have h1 : Real.log (m : ℝ) ≤ Real.log (Nb : ℝ) :=
      Real.log_le_log hmp (by exact_mod_cast hmNb)
    have h2 : Real.log (Nb : ℝ) ≤ 2 * L := by
      have hNb2Y' : (Nb : ℝ) ≤ 2 * Y := by simpa [Y] using hNb2Y
      have h := Real.log_le_log hNbpos hNb2Y'
      rw [Real.log_mul (by norm_num) hYpos.ne'] at h
      have hYeq : Real.log Y = L := by rw [hLdef, hYdef]
      have hlog2 : Real.log 2 ≤ L := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h; linarith
      linarith
    have hnon : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hmn)
    constructor
    · exact div_nonneg hnon hLpos.le
    · rw [div_le_iff₀ hLpos]
      linarith
  have hAbel : |∑ m ∈ Finset.Ioc M Nb, w m * A m|
      ≤ 3 * (C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A')) := by
    have hR : ∀ i : ℕ, M ≤ i → i ≤ Nb →
        |∑ n ∈ Finset.Ioc M i, A n| ≤ C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A') := by
      intro i hMi hiNb
      by_cases hieq : i = Nb
      · subst hieq; exact hRd_app
      · have hi1 : 1 ≤ i := by omega
        have h := hRd (Nb : ℝ) hCrd z hzX M i (by omega)
          (by exact_mod_cast hiNb)
        have hle : (i : ℝ) ≤ (Nb : ℝ) := by exact_mod_cast hiNb
        have hlogA_nonneg : 0 ≤ Real.log (Nb : ℝ) ^ (-A') := Real.rpow_nonneg hlogNb_pos.le _
        have hb : C_rd * (i : ℝ) * Real.log (Nb : ℝ) ^ (-A')
            ≤ C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC_rd.le) hlogA_nonneg
        linarith
    have hbound := LeanLab.BHP1997.LowerShortC165.abel_Ioc_bound w A hMNb
      (R := C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A')) hR
    have hRnn : 0 ≤ C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A') := by positivity
    have hcoef : |w Nb| + ∑ i ∈ Finset.Ico M Nb, |w (i + 1) - w i| ≤ 3 := by linarith
    calc |∑ m ∈ Finset.Ioc M Nb, w m * A m|
        ≤ (|w Nb| + ∑ i ∈ Finset.Ico M Nb, |w (i + 1) - w i|) *
            (C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A')) := hbound
      _ ≤ 3 * (C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A')) :=
          mul_le_mul_of_nonneg_right hcoef hRnn
  have hceil_le_Zb : ∀ m ∈ Finset.Ioc M Nb, ⌈(m : ℝ) ^ c4⌉₊ ≤ Zb := by
    intro m hm
    rw [hZbdef]
    apply Nat.ceil_mono
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Finset.mem_Ioc.mp hm).2) hc4pos.le
  have hDpt : ∀ m ∈ Finset.Ioc M Nb,
      Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4)
        = if z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊ then (1 : ℝ) else 0 := by
    intro m hm
    have h2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hzM : z ≤ ⌈(m : ℝ) ^ c4⌉₊ := by
      rw [hzdef]
      apply Nat.ceil_mono
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show M ≤ m by exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hm).1)) hc4pos.le
    rw [rgh_upperRough_eq_roughIndicator_ceil h2 ((m : ℝ) ^ c4)]
    rw [rgh_roughIndicator_eq_sub_minFac h2 hzM]
    ring
  have hcard_bound : (((Finset.Ioc M Nb).filter
        (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)).card : ℝ)
      ≤ ((Nb - M : ℕ) : ℝ) * (3 * ρ + 3 / (M : ℝ) ^ c4)
        + (3 * ρ * (M : ℝ) ^ c4 + 1) := by
    refine le_trans (rgh_card_minFac_window_le hM4 hMNb hz1 hzZb) ?_
    have hZb_le : (Zb : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ) ^ c4 + 1 := by
      have h1 : (Nb : ℝ) ^ c4 ≤ ((1 + 3 * ρ) * (M : ℝ)) ^ c4 :=
        Real.rpow_le_rpow (by positivity) hNbM hc4pos.le
      have h2 : ((1 + 3 * ρ) * (M : ℝ)) ^ c4 = (1 + 3 * ρ) ^ c4 * (M : ℝ) ^ c4 :=
        Real.mul_rpow (by linarith) hMpos.le
      have h3 : (1 + 3 * ρ) ^ c4 ≤ 1 + 3 * ρ := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + 3 * ρ)
          (by linarith : c4 ≤ 1)
        simpa using this
      have h4 : (1 + 3 * ρ) ^ c4 * (M : ℝ) ^ c4 ≤ (1 + 3 * ρ) * (M : ℝ) ^ c4 :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hMpos.le _)
      linarith [hZb_lt]
    have hratio_le : (Zb : ℝ) / (z : ℝ) ≤ 1 + 3 * ρ + 1 / (M : ℝ) ^ c4 := by
      rw [div_le_iff₀ hzpos]
      have h1 : (1 + 3 * ρ) * (M : ℝ) ^ c4 ≤ (1 + 3 * ρ) * (z : ℝ) :=
        mul_le_mul_of_nonneg_left hz_ge (by linarith)
      have h2 : (1 : ℝ) ≤ (z : ℝ) / (M : ℝ) ^ c4 := by
        rw [one_le_div hMpowpos]; exact hz_ge
      have h3 : (1 / (M : ℝ) ^ c4) * (z : ℝ) = (z : ℝ) / (M : ℝ) ^ c4 := by ring
      nlinarith only [hZb_le, h1, h2, h3]
    have hlog_ratio_le : Real.log ((Zb : ℝ) / (z : ℝ)) ≤ 3 * ρ + 1 / (M : ℝ) ^ c4 := by
      have hrpos : 0 < (Zb : ℝ) / (z : ℝ) := div_pos hZbpos hzpos
      have h := Real.log_le_sub_one_of_pos hrpos
      have hsub : (Zb : ℝ) / (z : ℝ) - 1 ≤ 3 * ρ + 1 / (M : ℝ) ^ c4 := by
        linarith [hratio_le]
      linarith
    have hinvz : 1 / (z : ℝ) ≤ 1 / (M : ℝ) ^ c4 := by
      rw [one_div, one_div]
      exact inv_anti₀ hMpowpos hz_ge
    have hsum_inv_log : 1 / (z : ℝ) + (Real.log (Zb : ℝ) - Real.log (z : ℝ))
        ≤ 3 * ρ + 3 / (M : ℝ) ^ c4 := by
      have hlog_div : Real.log (Zb : ℝ) - Real.log (z : ℝ) =
          Real.log ((Zb : ℝ) / (z : ℝ)) := by
        rw [Real.log_div hZbpos.ne' hzpos.ne']
      rw [hlog_div]
      have hnn : 0 ≤ 1 / (M : ℝ) ^ c4 := by positivity
      have hsum := add_le_add hinvz hlog_ratio_le
      have h2 : 1 / (M : ℝ) ^ c4 + (3 * ρ + 1 / (M : ℝ) ^ c4)
          ≤ 3 * ρ + 3 / (M : ℝ) ^ c4 := by
        have h3 : 3 / (M : ℝ) ^ c4 = 1 / (M : ℝ) ^ c4 + 2 * (1 / (M : ℝ) ^ c4) := by ring
        rw [h3]
        linarith [hnn]
      exact le_trans hsum h2
    have hZbdiff : ((Zb - z : ℕ) : ℝ) ≤ 3 * ρ * (M : ℝ) ^ c4 + 1 := by
      have hcast : ((Zb - z : ℕ) : ℝ) = (Zb : ℝ) - (z : ℝ) := by
        rw [Nat.cast_sub hzZb]
      have h1 : (Zb : ℝ) - (z : ℝ) ≤ ((1 + 3 * ρ) * (M : ℝ) ^ c4 + 1) - (M : ℝ) ^ c4 := by
        linarith [hZb_le, hz_ge]
      rw [hcast]
      linarith [h1]
    have h1 := mul_le_mul_of_nonneg_left hsum_inv_log
      (Nat.cast_nonneg (Nb - M) : (0 : ℝ) ≤ ((Nb - M : ℕ) : ℝ))
    linarith [h1, hZbdiff]
  have hDsum_le : ∑ m ∈ Finset.Ioc M Nb,
        w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))
      ≤ 2 * (((Finset.Ioc M Nb).filter
        (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ioc M Nb,
        w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))
          ≤ 2 * (if z ≤ m.minFac ∧ m.minFac < Zb then (1 : ℝ) else 0) := by
      intro m hm
      rw [hDpt m hm]
      obtain ⟨hw0, hw2⟩ := hw_bounds m hm
      by_cases hZbc : z ≤ m.minFac ∧ m.minFac < Zb
      · rw [if_pos hZbc]
        have hDle1 : (if z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊ then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        calc w m * (if z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊ then (1 : ℝ) else 0)
            ≤ w m * 1 := mul_le_mul_of_nonneg_left hDle1 hw0
          _ = w m := by ring
          _ ≤ 2 := hw2
          _ = 2 * 1 := by ring
      · rw [if_neg hZbc, mul_zero]
        have hD0 : (if z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊ then (1 : ℝ) else 0) = 0 := by
          by_contra hne
          have hC : z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊ := by
            by_contra hnc
            rw [if_neg hnc] at hne
            norm_num at hne
          exact hZbc ⟨hC.1, lt_of_lt_of_le hC.2 (hceil_le_Zb m hm)⟩
        rw [hD0, mul_zero]
    have hsum_ind : ∑ m ∈ Finset.Ioc M Nb,
        (if z ≤ m.minFac ∧ m.minFac < Zb then (1 : ℝ) else 0)
        = (((Finset.Ioc M Nb).filter
          (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)).card : ℝ) :=
      (Finset.natCast_card_filter _ _).symm
    calc ∑ m ∈ Finset.Ioc M Nb,
          w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))
        ≤ ∑ m ∈ Finset.Ioc M Nb,
            2 * (if z ≤ m.minFac ∧ m.minFac < Zb then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = 2 * (((Finset.Ioc M Nb).filter
          (fun m : ℕ => z ≤ m.minFac ∧ m.minFac < Zb)).card : ℝ) := by
          rw [← Finset.mul_sum, hsum_ind]
  have hprof_sum : |∑ m ∈ Finset.Ioc M Nb,
        (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
          - (ω (1 / c4) / c4) / L)|
      ≤ ((Nb - M : ℕ) : ℝ) * (500 * (ρ + (M : ℝ) ^ (-c4)) / L ^ 2) := by
    have hpt : ∀ m ∈ Finset.Ioc M Nb,
        |w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
          - (ω (1 / c4) / c4) / L|
          ≤ 500 * (ρ + (M : ℝ) ^ (-c4)) / L ^ 2 := by
      intro m hm
      have h := rgh_profile_difference_le hω hz hε hε8 hLdef hxpos hxlog hM4 hMNb hNbM hMY
        hρ0 (by linarith [hρ1]) (m := m) hm
      -- h has upperC4 ε; rewrite hc4def
      have hzdef' : ⌈(M : ℝ) ^ upperC4 ε⌉₊ = z := by rw [hzdef, hc4def]
      have hc4' : upperC4 ε = c4 := hc4def.symm
      simpa only [w, hzdef', hc4'] using h
    calc |∑ m ∈ Finset.Ioc M Nb,
          (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L)|
        ≤ ∑ m ∈ Finset.Ioc M Nb,
          |w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Ioc M Nb, (500 * (ρ + (M : ℝ) ^ (-c4)) / L ^ 2) :=
          Finset.sum_le_sum hpt
      _ = ((Nb - M : ℕ) : ℝ) * (500 * (ρ + (M : ℝ) ^ (-c4)) / L ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hpoint : ∀ m ∈ Finset.Ioc M Nb,
      Real.log (m : ℝ) / L * upperRough m ((m : ℝ) ^ c4)
        - (ω (1 / c4) / c4) / L
      = w m * A m
        + (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L)
        - w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4)) := by
    intro m hm
    simp only [w, A]
    ring
  have hsum_eq : ∑ m ∈ Finset.Ioc M Nb,
        (Real.log (m : ℝ) / L * upperRough m ((m : ℝ) ^ c4)
          - (ω (1 / c4) / c4) / L)
      = (∑ m ∈ Finset.Ioc M Nb, w m * A m)
        + (∑ m ∈ Finset.Ioc M Nb,
          (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L))
        - (∑ m ∈ Finset.Ioc M Nb,
          w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hpoint
  have hDsum_nonneg : 0 ≤ ∑ m ∈ Finset.Ioc M Nb,
      w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4)) := by
    refine Finset.sum_nonneg fun m hm => ?_
    rw [hDpt m hm]
    have hw0 := (hw_bounds m hm).1
    by_cases hc : z ≤ m.minFac ∧ m.minFac < ⌈(m : ℝ) ^ c4⌉₊
    · rw [if_pos hc]
      simpa using hw0
    · rw [if_neg hc, mul_zero]
  have hDsum_bound : ∑ m ∈ Finset.Ioc M Nb,
      w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))
      ≤ 2 * (((Nb - M : ℕ) : ℝ) * (3 * ρ + 3 / (M : ℝ) ^ c4)
            + (3 * ρ * (M : ℝ) ^ c4 + 1)) := by
    exact le_trans hDsum_le (by linarith only [hcard_bound])
  rw [hsum_eq]
  have h1 := abs_add_le (∑ m ∈ Finset.Ioc M Nb, w m * A m)
    (∑ m ∈ Finset.Ioc M Nb,
      (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
        - (ω (1 / c4) / c4) / L))
  have h2 : |(∑ m ∈ Finset.Ioc M Nb, w m * A m)
      + (∑ m ∈ Finset.Ioc M Nb,
          (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L))
      - (∑ m ∈ Finset.Ioc M Nb,
          w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4)))|
      ≤ |(∑ m ∈ Finset.Ioc M Nb, w m * A m)
          + (∑ m ∈ Finset.Ioc M Nb,
            (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
              - (ω (1 / c4) / c4) / L))|
        + |∑ m ∈ Finset.Ioc M Nb,
            w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))| :=
    abs_sub _ _
  have h3 : |(∑ m ∈ Finset.Ioc M Nb, w m * A m)
      + (∑ m ∈ Finset.Ioc M Nb,
        (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
          - (ω (1 / c4) / c4) / L))|
      ≤ |∑ m ∈ Finset.Ioc M Nb, w m * A m|
        + |∑ m ∈ Finset.Ioc M Nb,
          (w m * (ω (Real.log (m : ℝ) / Real.log (z : ℝ)) / Real.log (z : ℝ))
            - (ω (1 / c4) / c4) / L)| :=
    abs_add_le _ _
  have hDabs : |∑ m ∈ Finset.Ioc M Nb,
      w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4))|
      = ∑ m ∈ Finset.Ioc M Nb,
        w m * (Task308.roughIndicator m z - upperRough m ((m : ℝ) ^ c4)) :=
    abs_of_nonneg hDsum_nonneg
  have hRnn : 0 ≤ C_rd * (Nb : ℝ) * Real.log (Nb : ℝ) ^ (-A') := by positivity
  linarith only [h2, h3, hAbel, hprof_sum, hDsum_bound, hDabs, hRnn]

private lemma rgh_log_le_sqrt_asm {u : ℝ} (hu : 0 ≤ u) : Real.log u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [← hsq, Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    linarith

private lemma rgh_nb_pow_le_ceil {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {Y M Nb : ℝ} (hM : Y / 2 ≤ M) (hNb : Nb ≤ 2 * Y) (hNb0 : 0 ≤ Nb) (hY8 : 8 ≤ Y) :
    Nb ^ (upperC4 ε / 2) ≤ (⌈M ^ upperC4 ε⌉₊ : ℝ) := by
  have hc4b := rgh_c4_bounds hε hε8
  have hc4pos : 0 < upperC4 ε := by linarith [hc4b.1]
  have hMpos : 0 < M := by linarith
  have hYpos : 0 < Y := by linarith
  have h1 : Nb ^ (upperC4 ε / 2) ≤ (2 * Y) ^ (upperC4 ε / 2) :=
    Real.rpow_le_rpow hNb0 hNb (by positivity)
  have h2 : (2 * Y) ^ (upperC4 ε / 2) ≤ (Y / 2) ^ upperC4 ε := by
    have hmul : (2 * Y) ^ (upperC4 ε / 2) =
        (2 : ℝ) ^ (upperC4 ε / 2) * Y ^ (upperC4 ε / 2) :=
      Real.mul_rpow (by norm_num) hYpos.le
    have hdiv : (Y / 2) ^ upperC4 ε = Y ^ upperC4 ε / (2 : ℝ) ^ upperC4 ε :=
      Real.div_rpow hYpos.le (by norm_num : (0 : ℝ) ≤ 2) (upperC4 ε)
    have h8 : (8 : ℝ) ^ (upperC4 ε / 2) ≤ Y ^ (upperC4 ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hY8 (by positivity)
    have h8eq : (8 : ℝ) ^ (upperC4 ε / 2) = (2 : ℝ) ^ (3 * upperC4 ε / 2) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hpow : (2 : ℝ) ^ (upperC4 ε / 2) * (2 : ℝ) ^ upperC4 ε ≤ Y ^ (upperC4 ε / 2) := by
      have heq : (2 : ℝ) ^ (upperC4 ε / 2) * (2 : ℝ) ^ upperC4 ε =
          (2 : ℝ) ^ (3 * upperC4 ε / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [heq, ← h8eq]
      exact h8
    rw [hmul, hdiv, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have hYsq : Y ^ upperC4 ε = Y ^ (upperC4 ε / 2) * Y ^ (upperC4 ε / 2) := by
      rw [← Real.rpow_add hYpos]; congr 1; ring
    rw [hYsq]
    calc (2 : ℝ) ^ (upperC4 ε / 2) * Y ^ (upperC4 ε / 2) * (2 : ℝ) ^ upperC4 ε
        = ((2 : ℝ) ^ (upperC4 ε / 2) * (2 : ℝ) ^ upperC4 ε) * Y ^ (upperC4 ε / 2) := by ring
      _ ≤ Y ^ (upperC4 ε / 2) * Y ^ (upperC4 ε / 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hYpos.le _)
  have h3 : (Y / 2) ^ upperC4 ε ≤ M ^ upperC4 ε :=
    Real.rpow_le_rpow (by positivity) hM hc4pos.le
  have h4 : M ^ upperC4 ε ≤ (⌈M ^ upperC4 ε⌉₊ : ℝ) := Nat.le_ceil _
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

private lemma rgh_log_pow_lt_rough_level {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ A < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hc1 := upperC1_ge hε8
  have hb : 0 < (11 / 20 + ε) * upperC1 ε := mul_pos (by linarith) (by linarith)
  have h := (isLittleO_log_rpow_rpow_atTop A hb).bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at h
  obtain ⟨X, hX⟩ := h
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  rw [← Real.rpow_mul (by linarith)]
  have hpos : 0 < x ^ ((11 / 20 + ε) * upperC1 ε) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at h1
  calc Real.log x ^ A ≤ |Real.log x ^ A| := le_abs_self _
    _ ≤ 1 / 2 * x ^ ((11 / 20 + ε) * upperC1 ε) := h1
    _ < x ^ ((11 / 20 + ε) * upperC1 ε) := by linarith

private lemma rgh_coprime_of_lt {m q : ℕ} (hm0 : 0 < m) (hq : 1 ≤ q) {B : ℝ}
    (hqB : (q : ℝ) < B)
    (hprime : ∀ p ∈ m.primeFactors, B ≤ (p : ℝ)) : Nat.Coprime m q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hg1 : Nat.gcd m q ≠ 1 := hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_left m q)
  have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right m q)
  have hpmem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
  have hBle : B ≤ (p : ℝ) := hprime p hpmem
  have hple : p ≤ q := Nat.le_of_dvd (by omega) hpq
  have hpleR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hple
  linarith

set_option maxHeartbeats 16000000 in
private theorem rgh_self_scaled_rough_centred_prefix_bound
    {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperRough m ((m : ℝ) ^ upperC4 ε)
            - (ω (1 / upperC4 ε) / upperC4 ε) /
              Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  set s : ℝ := 11 / 20 + ε with hs
  have hs_pos : 0 < s := by rw [hs]; linarith
  have hs_half : (1 / 2 : ℝ) < s := by rw [hs]; linarith
  have hs_le_one : s ≤ 1 := by rw [hs]; linarith
  have hc4b := rgh_c4_bounds hε hε8
  have hc4pos : 0 < upperC4 ε := by linarith [hc4b.1]
  have hc4le1 : upperC4 ε ≤ 1 := by linarith [hc4b.2]
  set A' : ℝ := 2 * A + 20 with hA'def
  have hA' : 0 < A' := by rw [hA'def]; linarith
  obtain ⟨C_rd, hC_rdpos, hRd⟩ :=
    LeanLab.BHP1997.LowerShortC165.rough_interval_density ω hω hz
      (c := upperC4 ε / 2) (by linarith) A' hA'
  obtain ⟨Xlog, hXlog1, hXlog⟩ :=
    rgh_log_pow_le_rpow (c := 1 / 2) (A := 2 * A + 10) (by norm_num) (by linarith)
  obtain ⟨Xp1, hXp1_1, hXp1⟩ :=
    rgh_log_pow_le_rpow (c := upperC4 ε) (A := A) hc4pos hA
  obtain ⟨Xp2, hXp2_1, hXp2⟩ :=
    rgh_log_pow_le_rpow (c := 1 - upperC4 ε) (A := A) (by linarith [hc4le1]) hA
  let K_big : ℝ := 10 ^ 9 * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50)
  have hK_big_pos : 0 < K_big := by dsimp [K_big]; positivity
  let C_big : ℝ := 4 * K_big
  have hC_big_pos : 0 < C_big := by dsimp [C_big]; positivity
  let C_final : ℝ := Real.exp (20000 * (A + 2) ^ 2) + Xlog + Xp1 + Xp2
    + Xlog ^ 2 + Xp1 ^ 2 + Xp2 ^ 2 + (2 * C_rd + 1) ^ 2 + C_big * (2 : ℝ) ^ A + 100
  have hpow2_nonneg : 0 ≤ (2 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) A
  have hsq_nonneg : 0 ≤ (2 * C_rd + 1) ^ 2 := sq_nonneg _
  have hCbig_prod_nonneg : 0 ≤ C_big * (2 : ℝ) ^ A := mul_nonneg hC_big_pos.le hpow2_nonneg
  have hexp_nonneg : 0 ≤ Real.exp (20000 * (A + 2) ^ 2) := (Real.exp_pos _).le
  have hXlog_sq_nonneg : 0 ≤ Xlog ^ 2 := sq_nonneg _
  have hXp1_sq_nonneg : 0 ≤ Xp1 ^ 2 := sq_nonneg _
  have hXp2_sq_nonneg : 0 ≤ Xp2 ^ 2 := sq_nonneg _
  have hXlog_nonneg : 0 ≤ Xlog := by linarith [hXlog1]
  have hXp1_nonneg : 0 ≤ Xp1 := by linarith [hXp1_1]
  have hXp2_nonneg : 0 ≤ Xp2 := by linarith [hXp2_1]
  have hCfinal_ge_exp : Real.exp (20000 * (A + 2) ^ 2) ≤ C_final := by
    dsimp [C_final]
    linarith [hXlog1, hXp1_1, hXp2_1, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xlog : Xlog ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXp1_1, hXp2_1, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xlog2 : Xlog ^ 2 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog_nonneg, hXp1_1, hXp2_1, hsq_nonneg, hCbig_prod_nonneg,
      hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xp1 : Xp1 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp2_1, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xp12 : Xp1 ^ 2 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp1_nonneg, hXp2_1, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xp2 : Xp2 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp1_1, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Xp22 : Xp2 ^ 2 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp1_1, hXp2_nonneg, hsq_nonneg, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg]
  have hCfinal_ge_sq : (2 * C_rd + 1) ^ 2 ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp1_1, hXp2_1, hCbig_prod_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  have hCfinal_ge_Cbig : C_big * (2 : ℝ) ^ A ≤ C_final := by
    dsimp [C_final]
    linarith [hexp_nonneg, hXlog1, hXp1_1, hXp2_1, hsq_nonneg,
      hXlog_sq_nonneg, hXp1_sq_nonneg, hXp2_sq_nonneg]
  refine ⟨C_final, fun x hx t htx htt => ?_⟩
  have hx_exp : Real.exp (20000 * (A + 2) ^ 2) ≤ x := le_trans hCfinal_ge_exp hx
  have hx_Xlog : Xlog ≤ x := le_trans hCfinal_ge_Xlog hx
  have hx_Xlog2 : Xlog ^ 2 ≤ x := le_trans hCfinal_ge_Xlog2 hx
  have hx_Xp1 : Xp1 ≤ x := le_trans hCfinal_ge_Xp1 hx
  have hx_Xp12 : Xp1 ^ 2 ≤ x := le_trans hCfinal_ge_Xp12 hx
  have hx_Xp2 : Xp2 ≤ x := le_trans hCfinal_ge_Xp2 hx
  have hx_Xp22 : Xp2 ^ 2 ≤ x := le_trans hCfinal_ge_Xp22 hx
  have hx_sq : (2 * C_rd + 1) ^ 2 ≤ x := le_trans hCfinal_ge_sq hx
  have hx_Cbig : C_big * (2 : ℝ) ^ A ≤ x := le_trans hCfinal_ge_Cbig hx

  have hx4 : (4 : ℝ) ≤ x := (by have h1000 : (20000 * (A + 2) ^ 2) ≥ 0 := (by positivity); have h1 : (1 : ℝ) ≤ Real.exp (20000 * (A + 2) ^ 2) := Real.one_le_exp h1000; linarith); have hx1 : (1 : ℝ) ≤ x := (by linarith); have hxpos : (0 : ℝ) < x := (by linarith)
  have hxlog_big : 20000 * (A + 2) ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx_exp
  have hxlog : 1000 ≤ Real.log x := (by have hA2 : (1:ℝ) ≤ (A + 2) ^ 2 := (by nlinarith only [hA]); nlinarith only [hA2, hxlog_big]); set Y : ℝ := x ^ s with hYdef; have hYpos : 0 < Y := (by rw [hYdef]; positivity); have hY1 : (1 : ℝ) ≤ Y := (by rw [hYdef]; exact Real.one_le_rpow hx1 hs_pos.le)
  have hY2 : (2 : ℝ) ≤ Y := by
    rw [hYdef]; have h1 : (1/2 : ℝ) ≤ s := (by linarith); have h2 : x ^ (1/2 : ℝ) ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 h1
    have h3 : (2 : ℝ) ≤ x ^ (1/2 : ℝ) := by
      rw [show (x : ℝ) ^ (1/2 : ℝ) = Real.sqrt x by rw [Real.sqrt_eq_rpow]]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (2 : ℝ) = Real.sqrt 4 := h4.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    linarith
  set L : ℝ := Real.log Y with hLdef; have hL_eq : L = s * Real.log x := (by rw [hLdef, hYdef, Real.log_rpow hxpos]); have hLpos : 0 < L := (by rw [hLdef]; exact Real.log_pos (by linarith)); have hL_ge : 500 ≤ L := (by rw [hL_eq]; have : (1/2 : ℝ) * 1000 ≤ s * Real.log x := (by apply mul_le_mul hs_half.le hxlog (by norm_num) (by linarith)); linarith); have hL1 : (1 : ℝ) ≤ L := (by linarith); have hLlogx : L ≤ Real.log x := (by rw [hL_eq]; nlinarith only [hs_le_one, hxlog]); have hlog2_le : Real.log 2 ≤ L := (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith); set ρ : ℝ := L ^ (-(A + 2)) / 100000 with hρdef; have hLpow_pos : 0 < L ^ (-(A + 2)) := Real.rpow_pos_of_pos hLpos _; have hρ_pos : 0 < ρ := (by rw [hρdef]; positivity)
  have hLpow_le1 : L ^ (-(A + 2)) ≤ 1 := by
    calc L ^ (-(A + 2)) ≤ L ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 := Real.rpow_zero L
  have hρ_le : ρ ≤ 1 / 100000 := (by rw [hρdef]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hLpow_le1]); have hρ_le_one : ρ ≤ 1 := (by linarith)
  have hY0rho : 2 ≤ Y * ρ := by
    have hLbig : 10000 * (A + 2) ^ 2 ≤ L := (by rw [hL_eq]; have h := mul_le_mul hs_half.le hxlog_big (by positivity) (by linarith); linarith); have hA2pos : (0:ℝ) < A + 2 := (by linarith); have hsqrt_ge : 100 * (A + 2) ≤ Real.sqrt L := (by have h1 : (100 * (A + 2)) ^ 2 ≤ L := (by have : (100 * (A + 2)) ^ 2 = 10000 * (A + 2) ^ 2 := (by ring); linarith); have h2 : (100 * (A + 2)) ≤ Real.sqrt ((100 * (A + 2)) ^ 2) := (by rw [Real.sqrt_sq (by positivity)]); exact le_trans h2 (Real.sqrt_le_sqrt h1)); have hlogL : Real.log L ≤ 2 * Real.sqrt L := rgh_log_le_sqrt_asm hLpos.le; have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L; have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
    have hgap : 20 ≤ L - (A + 2) * Real.log L := by
      have h1 : (A + 2) * Real.log L ≤ (A + 2) * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hA2pos.le
      have hbound : (A + 2) * (2 * Real.sqrt L) ≤ L / 50 := by
        have h2A' : 2 * (A + 2) ≤ Real.sqrt L / 50 := (by linarith [hsqrt_ge])
        calc (A + 2) * (2 * Real.sqrt L) = (2 * (A + 2)) * Real.sqrt L := (by ring)
          _ ≤ (Real.sqrt L / 50) * Real.sqrt L := mul_le_mul_of_nonneg_right h2A' hsqrt_nonneg
          _ = L / 50 := (by rw [div_mul_eq_mul_div, ← sq, hsqL])
      have hLge : 20 ≤ L - L / 50 := by
        have hA2sq : (1 : ℝ) ≤ (A + 2) ^ 2 := by nlinarith only [hA]
        linarith [hLbig, hA2sq]
      linarith [h1, hbound, hLge]
    have hYeq : Y = Real.exp L := (by rw [hLdef, Real.exp_log hYpos]); have hrho_eq : ρ = Real.exp (-((A + 2) * Real.log L)) / 100000 := (by rw [hρdef]; congr 1; rw [Real.rpow_def_of_pos hLpos]; congr 1; ring); have hexp20 : 100000 * 2 ≤ Real.exp 20 := (by have h3 : (2:ℝ) ≤ Real.exp 1 := (by have := Real.add_one_le_exp (1:ℝ); norm_num at this; linarith); have h4 : (2:ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h3 20; have h5 : (Real.exp 1) ^ 20 = Real.exp 20 := (by rw [← Real.exp_nat_mul]; norm_num); have h6 : (2:ℝ)^20 = 1048576 := (by norm_num); linarith); have hYe : Y * ρ = Real.exp (L - (A + 2) * Real.log L) / 100000 := (by rw [hYeq, hrho_eq, Real.exp_sub]; field_simp; rw [← Real.exp_add]; norm_num); rw [hYe, le_div_iff₀ (by norm_num)]; have : Real.exp 20 ≤ Real.exp (L - (A + 2) * Real.log L) := Real.exp_le_exp.mpr hgap; linarith
  set Q : ℝ := 1 + ρ with hQdef; have hQ1 : 1 < Q := (by rw [hQdef]; linarith); have hQpos : 0 < Q := (by linarith); have hQ_le_two : Q ≤ 2 := (by rw [hQdef]; linarith); have hlogQ_ge : ρ / 2 ≤ Real.log Q := (by rw [hQdef]; have h := Real.le_log_one_add_of_nonneg hρ_pos.le; have h2 : 2 * ρ / (ρ + 2) ≥ ρ / 2 := (by rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith only [hρ_pos, hρ_le_one]); linarith); have hlogQ_pos : 0 < Real.log Q := (by linarith); set Y0 : ℕ := ⌊Y⌋₊ with hY0def; set T : ℕ := ⌊t⌋₊ with hTdef; have hY0_le_T : Y0 ≤ T := (by rw [hY0def, hTdef]; exact Nat.le_floor (le_trans (Nat.floor_le hYpos.le) htx)); have hY0_2 : 2 ≤ Y0 := (by rw [hY0def]; exact Nat.le_floor (by exact_mod_cast hY2)); have hY0_pos : 0 < Y0 := (by omega); have hY0_ge : Y / 2 ≤ (Y0 : ℝ) := (by have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le; have h2 : Y - 1 < (Y0 : ℝ) := (by rw [hY0def]; linarith [Nat.lt_floor_add_one Y]); linarith); have htt' : t ≤ 2 * Y := (by simpa [hs, hYdef] using htt); have ht0 : 0 ≤ t := le_trans hYpos.le htx; have hT_le_2Y : (T : ℝ) ≤ 2 * Y := (by rw [hTdef]; exact le_trans (Nat.floor_le ht0) htt'); have hTle2Ynat : T ≤ ⌊2 * Y⌋₊ := (by rw [hTdef]; exact Nat.le_floor (by exact_mod_cast hT_le_2Y)); set Mfun : ℕ → ℕ := fun i => ⌊(Y0 : ℝ) * Q ^ i⌋₊ with hMfundef; set K : ℕ := ⌈Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q⌉₊ with hKdef; have hM0 : Mfun 0 = Y0 := (by rw [hMfundef]; simp); have hMge_Y0 : ∀ i, Y0 ≤ Mfun i := (by intro i; rw [hMfundef]; apply Nat.le_floor; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0R : (0:ℝ) ≤ (Y0:ℝ) := (by positivity); nlinarith only [hq, hY0R]); have hTY0_pos : 0 < (T : ℝ) / (Y0 : ℝ) := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTR : (1:ℝ) ≤ (T:ℝ) := (by exact_mod_cast (show 1 ≤ T by omega)); exact div_pos (by linarith) hY0R); have hTY_le4 : (T : ℝ) / (Y0 : ℝ) ≤ 4 := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); rw [div_le_iff₀ hY0R]; nlinarith only [hT_le_2Y, hY0_ge]); have hK_ge : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ (K : ℝ) := (by rw [hKdef]; exact Nat.le_ceil _)
  have hK_le : (K : ℝ) ≤ 10 / ρ := by
    have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTY_ge1 : 1 ≤ (T : ℝ) / (Y0 : ℝ) := (by rw [le_div_iff₀ hY0R, one_mul]; exact_mod_cast hY0_le_T)
    have hz0 : 0 ≤ Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := div_nonneg (Real.log_nonneg hTY_ge1) hlogQ_pos.le
    have h1 : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ 6 / ρ := by
      rw [div_le_div_iff₀ hlogQ_pos (by positivity)]
      have hlog_le : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ 3 := by
        calc Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (T : ℝ) / (Y0 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos hTY0_pos
          _ ≤ 3 := (by linarith)
      nlinarith only [hρ_pos, hlog_le, hlogQ_ge]
    have h2 : (K : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q + 1 := Nat.ceil_lt_add_one hz0
    have h3 : (1:ℝ) ≤ 4 / ρ := (by rw [le_div_iff₀ hρ_pos]; linarith); have hsum : (6:ℝ) / ρ + 1 ≤ 10 / ρ := (by have heq : (10:ℝ) / ρ = 6 / ρ + 4 / ρ := (by field_simp; ring); linarith); linarith
  have hMK : T ≤ Mfun K := (by have hz_mul : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (K : ℝ) * Real.log Q := (by have := (div_le_iff₀ hlogQ_pos).mp hK_ge; linarith); have hexp_le : (T : ℝ) / (Y0 : ℝ) ≤ Q ^ K := (by have h1 : (T : ℝ) / (Y0 : ℝ) ≤ Real.exp ((K : ℝ) * Real.log Q) := (by rw [← Real.log_le_iff_le_exp hTY0_pos]; exact hz_mul); have h2 : Real.exp ((K : ℝ) * Real.log Q) = Q ^ K := (by rw [Real.exp_nat_mul (Real.log Q) K, Real.exp_log hQpos]); linarith [h1, h2]); rw [hMfundef]; apply Nat.le_floor; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have := (div_le_iff₀ hY0R).mp hexp_le; simpa [mul_comm] using this)
  have hmin : ∀ i < K, Mfun i < T := by
    intro i hi; have hiz : (i : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := (by by_contra hge; rw [not_lt] at hge; have := (Nat.ceil_le).mpr hge; rw [← hKdef] at this; omega); have hmul : (i : ℝ) * Real.log Q < Real.log ((T : ℝ) / (Y0 : ℝ)) := (by rw [lt_div_iff₀ hlogQ_pos] at hiz; linarith); have hexp_lt : Q ^ i < (T : ℝ) / (Y0 : ℝ) := (by have h1 : Real.exp ((i : ℝ) * Real.log Q) < (T : ℝ) / (Y0 : ℝ) := (by rw [← Real.lt_log_iff_exp_lt hTY0_pos]; exact hmul); have h2 : Real.exp ((i : ℝ) * Real.log Q) = Q ^ i := (by rw [Real.exp_nat_mul (Real.log Q) i, Real.exp_log hQpos]); linarith [h1, h2]); have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hprod : (Y0:ℝ) * Q ^ i < (T:ℝ) := (by have h := mul_lt_mul_of_pos_left hexp_lt hY0R; have hsimp : (Y0:ℝ) * ((T:ℝ)/(Y0:ℝ)) = (T:ℝ) := (by field_simp); linarith [h, hsimp])
    have hfloor_le : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ i := Nat.floor_le (by positivity)
    have hfloor_lt : ⌊(Y0:ℝ) * Q ^ i⌋₊ < T := (by have hltR : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) < (T:ℝ) := lt_of_le_of_lt hfloor_le hprod; exact_mod_cast hltR); simpa [hMfundef] using hfloor_lt
  have hmono : ∀ i < K, Mfun i < Mfun (i+1) := (by intro i hi; rw [hMfundef]; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hz1 : 1 ≤ (Y0:ℝ) * Q ^ i := (by have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0r : 1 ≤ (Y0:ℝ) := (by exact_mod_cast hY0_pos); nlinarith only [hq, hY0r]); have hstep : (Y0:ℝ) * Q ^ i + 1 ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [pow_succ]; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hρY0 : 1 ≤ ρ * (Y0:ℝ) := (by nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hQeq : Q = 1 + ρ := hQdef; nlinarith only [hY0R, hρY0, hq, hQeq, hρ_pos]); have h1 : ((⌊(Y0:ℝ) * Q ^ i⌋₊ + 1 : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ (Y0:ℝ) * Q ^ i); push_cast; linarith [hfl, hstep]); exact Nat.lt_of_succ_le (Nat.le_floor h1))
  have hratio : ∀ i < K, ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
    intro i hi
    have h1 : (Mfun (i+1) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
      have hfl : (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [hMfundef]; exact Nat.floor_le (by positivity)); have hlt : (Y0:ℝ) * Q ^ i < (Mfun i : ℝ) + 1 := (by rw [hMfundef]; exact Nat.lt_floor_add_one _); have hMi_ge : 1 / ρ ≤ (Mfun i : ℝ) := (by have hY0R : (1/ρ : ℝ) ≤ (Y0:ℝ) := (by rw [div_le_iff₀ hρ_pos]; nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hmi : (Y0:ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith); have hz_le : (Y0:ℝ) * Q ^ i ≤ (Mfun i : ℝ) * (1 + ρ) := (by have hρMi : 1 ≤ (Mfun i : ℝ) * ρ := (div_le_iff₀ hρ_pos).mp hMi_ge; nlinarith only [hlt, hρMi]); have hstep : (Y0:ℝ) * Q ^ (i+1) = Q * ((Y0:ℝ) * Q ^ i) := (by rw [pow_succ]; ring)
      calc (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := hfl
        _ = Q * ((Y0:ℝ) * Q ^ i) := hstep
        _ ≤ (1 + ρ) * ((Mfun i : ℝ) * (1 + ρ)) := (by apply mul_le_mul (le_of_eq hQdef) hz_le (by positivity) hQpos.le)
        _ = (1 + ρ)^2 * (Mfun i : ℝ) := (by ring)
        _ ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := (by apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); nlinarith only [hρ_pos, hρ_le_one])
    have h2 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (Mfun (i+1) : ℝ) := (by exact_mod_cast Nat.min_le_left (Mfun (i+1)) T); linarith
  have hYeq : Y = x ^ (11 / 20 + ε) := by rw [hYdef, hs]
  have htx' : x ^ (11 / 20 + ε) ≤ t := by simpa [hs] using htx
  have htt' : t ≤ 2 * x ^ (11 / 20 + ε) := by simpa [hs] using htt
  have hLdef' : L = Real.log (x ^ (11 / 20 + ε)) := by rw [hLdef, hYeq]
  have hxlog100 : 100 ≤ Real.log x := by linarith [hxlog]
  have hxpos' : 0 < x := by linarith [hx1]
  have hY8 : (8 : ℝ) ≤ Y := by
    have h1 : (8 : ℝ) ≤ Real.exp 500 := by
      have := Real.add_one_le_exp (500 : ℝ)
      norm_num at this ⊢; linarith
    have h2 : Real.exp 500 ≤ Y := by
      have h := Real.exp_le_exp.mpr hL_ge
      rwa [hLdef, Real.exp_log hYpos] at h
    linarith
  have hsqrt_le_Y : Real.sqrt x ≤ Y := by
    rw [Real.sqrt_eq_rpow, hYdef, hs]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hCrdY : C_rd ≤ Y / 2 := by
    have hCrdnn : 0 ≤ C_rd := hC_rdpos.le
    have hsqrt_ge : 2 * C_rd + 1 ≤ Real.sqrt x := by
      have h2 : (2 * C_rd + 1) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt hxpos'.le]; exact hx_sq
      have h3 : 0 ≤ 2 * C_rd + 1 := by linarith
      nlinarith only [Real.sqrt_nonneg x, h2, h3]
    linarith
  have hY_ge_Xlog : Xlog ≤ Y := by
    have h := Real.sqrt_le_sqrt hx_Xlog2
    have h1 : Real.sqrt (Xlog ^ 2) = Xlog := Real.sqrt_sq hXlog_nonneg
    rw [h1] at h; linarith
  have hY_ge_Xp1 : Xp1 ≤ Y := by
    have h := Real.sqrt_le_sqrt hx_Xp12
    have h1 : Real.sqrt (Xp1 ^ 2) = Xp1 := Real.sqrt_sq hXp1_nonneg
    rw [h1] at h; linarith
  have hY_ge_Xp2 : Xp2 ≤ Y := by
    have h := Real.sqrt_le_sqrt hx_Xp22
    have h1 : Real.sqrt (Xp2 ^ 2) = Xp2 := Real.sqrt_sq hXp2_nonneg
    rw [h1] at h; linarith
  have hXlogY : L ^ (2 * A + 10) ≤ Y ^ (1 / 2 : ℝ) := by
    have h := hXlog Y hY_ge_Xlog
    simpa [hLdef] using h
  have hXp1Y : L ^ A ≤ Y ^ upperC4 ε := by
    have h := hXp1 Y hY_ge_Xp1
    simpa [hLdef] using h
  have hXp2Y : L ^ A ≤ Y ^ (1 - upperC4 ε) := by
    have h := hXp2 Y hY_ge_Xp2
    simpa [hLdef] using h
  have hYpow1 : Y ^ (1 - upperC4 ε) ≤ Y * L ^ (-A) := by
    have hdenpos : 0 < Y ^ upperC4 ε := Real.rpow_pos_of_pos hYpos _
    have hposLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : Y ^ (1 - upperC4 ε) = Y / Y ^ upperC4 ε := by
      have hprod : Y ^ (1 - upperC4 ε) * Y ^ upperC4 ε = Y := by
        rw [← Real.rpow_add hYpos]; ring_nf; rw [Real.rpow_one]
      rw [eq_div_iff hdenpos.ne']; linarith
    rw [h1]
    calc Y / Y ^ upperC4 ε ≤ Y / L ^ A :=
        (div_le_div_iff₀ hdenpos hposLA).mpr (by nlinarith only [hXp1Y, hYpos])
      _ = Y * L ^ (-A) := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hYpow2 : Y ^ upperC4 ε ≤ Y * L ^ (-A) := by
    have hdenpos : 0 < Y ^ (1 - upperC4 ε) := Real.rpow_pos_of_pos hYpos _
    have hposLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : Y ^ upperC4 ε = Y / Y ^ (1 - upperC4 ε) := by
      have hprod : Y ^ upperC4 ε * Y ^ (1 - upperC4 ε) = Y := by
        rw [← Real.rpow_add hYpos]; ring_nf; rw [Real.rpow_one]
      rw [eq_div_iff hdenpos.ne']; linarith
    rw [h1]
    calc Y / Y ^ (1 - upperC4 ε) ≤ Y / L ^ A :=
        (div_le_div_iff₀ hdenpos hposLA).mpr (by nlinarith only [hXp2Y, hYpos])
      _ = Y * L ^ (-A) := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hinvρ : 1 / ρ = 100000 * L ^ (A + 2) := by
    rw [hρdef]
    have hLp : L ^ (A + 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    rw [Real.rpow_neg hLpos.le]
    field_simp [hLp] <;> ring
  have hYhalf_le : Y ^ (1 / 2 : ℝ) ≤ Y * L ^ (-A) := by
    have hLA_le : L ^ A ≤ Y ^ (1 / 2 : ℝ) := by
      have h1 : L ^ A ≤ L ^ (2 * A + 10) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hA])
      exact le_trans h1 hXlogY
    have hpos : 0 < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have hposLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : Y ^ (1 / 2 : ℝ) = Y / Y ^ (1 / 2 : ℝ) := by
      have hprod : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
        rw [← Real.rpow_add hYpos]; norm_num
      rw [eq_div_iff hpos.ne']; linarith
    rw [h1]
    calc Y / Y ^ (1 / 2 : ℝ) ≤ Y / L ^ A :=
        (div_le_div_iff₀ hpos hposLA).mpr (by nlinarith only [hLA_le, hYpos])
      _ = Y * L ^ (-A) := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hinvρ_le : 1 / ρ ≤ 100000 * (Y * L ^ (-A)) := by
    rw [hinvρ]
    have h1 : L ^ (A + 2) ≤ Y ^ (1 / 2 : ℝ) := by
      have h2 : L ^ (A + 2) ≤ L ^ (2 * A + 10) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hA])
      exact le_trans h2 hXlogY
    calc 100000 * L ^ (A + 2) ≤ 100000 * Y ^ (1 / 2 : ℝ) := by
          gcongr
      _ ≤ 100000 * (Y * L ^ (-A)) := by gcongr
  have hρ_le_L : ρ ≤ L ^ (-A) := by
    rw [hρdef]
    have h1 : L ^ (-(A + 2)) ≤ L ^ (-A) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    calc L ^ (-(A + 2)) / 100000 ≤ L ^ (-(A + 2)) :=
          div_le_self (Real.rpow_nonneg hLpos.le _) (by norm_num)
      _ ≤ L ^ (-A) := h1
  have hYmulneg : Y * Y ^ (-(upperC4 ε)) = Y ^ (1 - upperC4 ε) := by
    calc Y * Y ^ (-(upperC4 ε))
        = Y ^ (1 : ℝ) * Y ^ (-(upperC4 ε)) := by rw [Real.rpow_one]
      _ = Y ^ ((1 : ℝ) + -(upperC4 ε)) := by rw [Real.rpow_add hYpos]
      _ = Y ^ (1 - upperC4 ε) := by congr 1 <;> ring
  have hrho_le1 : ρ ≤ 1 / 1000 := by linarith [hρ_le]
  let f : ℕ → ℝ := fun m => Real.log (m : ℝ) / L * upperRough m ((m : ℝ) ^ upperC4 ε)
    - (ω (1 / upperC4 ε) / upperC4 ε) / L
  have hblock : ∀ i < K,
      |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) T), f m|
      ≤ 4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
            Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
        + 2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε)
            + (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
        + ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2) := by
    intro i hi
    have hY0_4 : 4 ≤ Y0 := by
      have h : (4 : ℝ) ≤ (Y0 : ℝ) := by linarith [hY0_ge, hY8]
      exact_mod_cast h
    have hM4i : 4 ≤ Mfun i := le_trans hY0_4 (hMge_Y0 i)
    have hMNbi : Mfun i ≤ min (Mfun (i+1)) T := by
      exact le_min (le_of_lt (hmono i hi)) (le_of_lt (hmin i hi))
    have hMYi : x ^ (11 / 20 + ε) / 2 ≤ (Mfun i : ℝ) := by
      have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
      have h2 : Y / 2 ≤ Y0 := hY0_ge
      rw [hYeq] at h2
      linarith [h2, h1]
    have hNb2Yi : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast Nat.min_le_right (Mfun (i+1)) T
      rw [← hYeq]
      linarith [hT_le_2Y]
    have hCrdi : C_rd ≤ ((min (Mfun (i+1)) T : ℕ) : ℝ) := by
      have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
      have h2 : (Mfun i : ℝ) ≤ ((min (Mfun (i+1)) T : ℕ) : ℝ) := by exact_mod_cast hMNbi
      linarith [hCrdY, h1, h2, hY0_ge]
    have hzXi : ((min (Mfun (i+1)) T : ℕ) : ℝ) ^ (upperC4 ε / 2) ≤
        (⌈(Mfun i : ℝ) ^ upperC4 ε⌉₊ : ℝ) := by
      have hMY' : Y / 2 ≤ (Mfun i : ℝ) := by
        have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
        linarith [hY0_ge, h1]
      have hNb' : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ 2 * Y := by
        have h1 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast Nat.min_le_right (Mfun (i+1)) T
        linarith [hT_le_2Y]
      exact rgh_nb_pow_le_ceil hε hε8 hMY' hNb' (Nat.cast_nonneg _) hY8
    have hb := rgh_block_bound hω hz hε hε8 hA' hC_rdpos hRd hLdef' hxpos'
      hxlog100 hρ_pos hrho_le1 hM4i hMNbi (hratio i hi) hMYi hNb2Yi hCrdi hzXi
    simpa only [f, Nat.cast_min] using hb
  have hblocks := d512_abs_sum_Ioc_le_blocks f Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
  have hsum_blocks : |∑ m ∈ Finset.Ioc Y0 T, f m|
      ≤ ∑ i ∈ Finset.range K,
         (4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
              Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
          + 2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
                (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε)
              + (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
          + ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2)) := by
    exact le_trans hblocks (Finset.sum_le_sum (fun i hi => hblock i (Finset.mem_range.mp hi)))
  have hcard_sum : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)
      = (T : ℝ) - (Y0 : ℝ) := by
    have hcard := d512_sum_blocks_eq_card Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
    have := congrArg (fun n : ℕ => (n : ℝ)) hcard
    simpa [Nat.cast_sum, Nat.cast_sub hY0_le_T] using this
  have hcard_le : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)
      ≤ 2 * Y := by
    rw [hcard_sum]
    have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le
    linarith [hT_le_2Y]
  have hNb_le_2Y : ∀ i ∈ Finset.range K,
      ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ 2 * Y := by
    intro i hi
    have h1 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.min_le_right (Mfun (i+1)) T
    linarith [hT_le_2Y]
  have hlogNb_ge : ∀ i ∈ Finset.range K,
      L / 2 ≤ Real.log ((min (Mfun (i+1)) T : ℕ) : ℝ) := by
    intro i hi
    have hiK := Finset.mem_range.mp hi
    have hMge : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
    have hMleNb : (Mfun i : ℝ) ≤ ((min (Mfun (i+1)) T : ℕ) : ℝ) := by
      exact_mod_cast le_min (le_of_lt (hmono i hiK)) (le_of_lt (hmin i hiK))
    have hlog_ge : Real.log (Y / 2) ≤ Real.log ((min (Mfun (i+1)) T : ℕ) : ℝ) := by
      apply Real.log_le_log (by linarith [hYpos])
      linarith [hY0_ge, hMge, hMleNb]
    rw [Real.log_div hYpos.ne' (by norm_num)] at hlog_ge
    have hlog2 : Real.log 2 ≤ L / 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; linarith
    have hlogY : Real.log Y = L := rfl
    linarith [hlog_ge, hlog2, hlogY]
  have hYpow1_nn : 0 ≤ Y ^ (1 - upperC4 ε) := Real.rpow_nonneg hYpos.le _
  have hYpow2_nn : 0 ≤ Y ^ upperC4 ε := Real.rpow_nonneg hYpos.le _
  have hLpow_nn : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hYL_nn : 0 ≤ Y * L ^ (-A) := mul_nonneg hYpos.le hLpow_nn
  -- each of the four pieces is bounded by K_big * Y * L^{-A}
  have hT1 : ∑ i ∈ Finset.range K,
        4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
          Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
      ≤ K_big * (Y * L ^ (-A)) := by
    have hterm : ∀ i ∈ Finset.range K,
        4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
          Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
        ≤ 4 * C_rd * (2 * Y) * (L / 2) ^ (-A') := by
      intro i hi
      have hNb : (min (Mfun (i+1)) T : ℝ) ≤ 2 * Y := by
        simpa only [Nat.cast_min] using hNb_le_2Y i hi
      have hlg : L / 2 ≤ Real.log (min (Mfun (i+1)) T : ℝ) := by
        simpa only [Nat.cast_min] using hlogNb_ge i hi
      have hle : Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
          ≤ (L / 2) ^ (-A') :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hLpos]) hlg (by linarith [hA'])
      have hcoef1 : 0 ≤ 4 * C_rd * (min (Mfun (i+1)) T : ℝ) := by positivity
      calc 4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
            Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
          ≤ 4 * C_rd * (min (Mfun (i+1)) T : ℝ) * (L / 2) ^ (-A') :=
            mul_le_mul_of_nonneg_left hle hcoef1
        _ ≤ 4 * C_rd * (2 * Y) * (L / 2) ^ (-A') := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left hNb (by positivity)
    have hsum1 := Finset.sum_le_sum hterm
    have hKsum : ∑ i ∈ Finset.range K, (4 * C_rd * (2 * Y) * (L / 2) ^ (-A'))
        = (K : ℝ) * (4 * C_rd * (2 * Y) * (L / 2) ^ (-A')) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLdiv : (L / 2) ^ (-A') = (2 : ℝ) ^ A' * L ^ (-A') := by
      rw [Real.div_rpow hLpos.le (by norm_num : (0 : ℝ) ≤ 2) (-A')]
      rw [Real.rpow_neg (x := L) hLpos.le A', Real.rpow_neg (x := 2) (by norm_num) A']
      have hposL : 0 < L ^ A' := Real.rpow_pos_of_pos hLpos _
      have hpos2 : 0 < (2 : ℝ) ^ A' := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [ne_of_gt hposL, ne_of_gt hpos2] <;> ring
    have hKbound : (K : ℝ) ≤ 10 * (100000 * L ^ (A + 2)) := by
      calc (K : ℝ) ≤ 10 / ρ := hK_le
        _ = 10 * (1 / ρ) := by ring
        _ = 10 * (100000 * L ^ (A + 2)) := by rw [hinvρ]
    have hexp_le : L ^ (A + 2) * L ^ (-A') ≤ L ^ (-A) := by
      rw [← Real.rpow_add hLpos]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [hA'def]; linarith
    have hCrdnn : 0 ≤ C_rd := hC_rdpos.le
    have hcoef_nonneg : 0 ≤ 4 * C_rd * (2 * Y) * ((2 : ℝ) ^ A' * L ^ (-A')) := by
      have h2A : 0 ≤ (2 : ℝ) ^ A' := Real.rpow_nonneg (by norm_num) _
      have hLA : 0 ≤ L ^ (-A') := Real.rpow_nonneg hLpos.le _
      exact mul_nonneg (by positivity) (mul_nonneg h2A hLA)
    calc ∑ i ∈ Finset.range K,
          4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
            Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
        ≤ ∑ i ∈ Finset.range K, (4 * C_rd * (2 * Y) * (L / 2) ^ (-A')) := hsum1
      _ = (K : ℝ) * (4 * C_rd * (2 * Y) * ((2 : ℝ) ^ A' * L ^ (-A'))) := by
          rw [hKsum, hLdiv]
      _ ≤ (10 * (100000 * L ^ (A + 2))) *
            (4 * C_rd * (2 * Y) * ((2 : ℝ) ^ A' * L ^ (-A'))) :=
          mul_le_mul_of_nonneg_right hKbound hcoef_nonneg
      _ = 8000000 * C_rd * (2 : ℝ) ^ A' * Y * (L ^ (A + 2) * L ^ (-A')) := by ring
      _ ≤ 8000000 * C_rd * (2 : ℝ) ^ A' * Y * L ^ (-A) := by
          apply mul_le_mul_of_nonneg_left hexp_le
          positivity
      _ = (8000000 * C_rd * (2 : ℝ) ^ (2 * A + 20)) * (Y * L ^ (-A)) := by
          rw [← hA'def]; ring
      _ ≤ K_big * (Y * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_right _ hYL_nn
          dsimp only [K_big]
          have hp : (2 : ℝ) ^ (2 * A + 20) ≤ (2 : ℝ) ^ (6 * A + 50) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hA])
          have hCrd1 : 8000000 * C_rd ≤ 10 ^ 9 * (C_rd + 1) := by nlinarith only [hC_rdpos]
          calc 8000000 * C_rd * (2 : ℝ) ^ (2 * A + 20)
              ≤ (10 ^ 9 * (C_rd + 1)) * (2 : ℝ) ^ (6 * A + 50) :=
                mul_le_mul hCrd1 hp (Real.rpow_nonneg (by norm_num) _)
                  (by positivity)
            _ = 10 ^ 9 * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by ring
  have hT2a : ∑ i ∈ Finset.range K,
        2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε))
      ≤ K_big * (Y * L ^ (-A)) := by
    have hMbound : ∀ i ∈ Finset.range K,
        3 / (Mfun i : ℝ) ^ upperC4 ε ≤ 6 * Y ^ (-(upperC4 ε)) := by
      intro i hi
      have hiK := Finset.mem_range.mp hi
      have hMge : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
      have hMY : Y / 2 ≤ (Mfun i : ℝ) := by linarith [hY0_ge, hMge]
      have hpow_le : (Y / 2) ^ upperC4 ε ≤ (Mfun i : ℝ) ^ upperC4 ε :=
        Real.rpow_le_rpow (by positivity) hMY hc4pos.le
      have hinv : 1 / (Mfun i : ℝ) ^ upperC4 ε ≤ 1 / (Y / 2) ^ upperC4 ε := by
        rw [one_div, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hYpos]) _) hpow_le
      have h2pow : (2 : ℝ) ^ upperC4 ε ≤ 2 := by
        calc (2 : ℝ) ^ upperC4 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc4le1
          _ = 2 := Real.rpow_one 2
      have hdiv : 1 / (Y / 2) ^ upperC4 ε = (2 : ℝ) ^ upperC4 ε * Y ^ (-(upperC4 ε)) := by
        rw [Real.div_rpow hYpos.le (by norm_num : (0 : ℝ) ≤ 2) (upperC4 ε), Real.rpow_neg hYpos.le]
        field_simp <;> ring
      rw [hdiv] at hinv
      calc 3 / (Mfun i : ℝ) ^ upperC4 ε
          = 3 * (1 / (Mfun i : ℝ) ^ upperC4 ε) := by ring
        _ ≤ 3 * ((2 : ℝ) ^ upperC4 ε * Y ^ (-(upperC4 ε))) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ ≤ 3 * (2 * Y ^ (-(upperC4 ε))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            nlinarith only [h2pow, Real.rpow_nonneg hYpos.le (-(upperC4 ε))]
        _ = 6 * Y ^ (-(upperC4 ε)) := by ring
    have hterm : ∀ i ∈ Finset.range K,
        2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε))
        ≤ 2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (3 * ρ + 6 * Y ^ (-(upperC4 ε)))) := by
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [hMbound i hi]
    have hsum2 := Finset.sum_le_sum hterm
    have hsumlen : ∑ i ∈ Finset.range K,
        ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (3 * ρ + 6 * Y ^ (-(upperC4 ε)))
        = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) *
          (3 * ρ + 6 * Y ^ (-(upperC4 ε))) := by
      rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range K,
          2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε))
        ≤ 2 * (∑ i ∈ Finset.range K,
            ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (3 * ρ + 6 * Y ^ (-(upperC4 ε)))) := by
            rw [Finset.mul_sum]
            exact hsum2
      _ = 2 * ((∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) *
            (3 * ρ + 6 * Y ^ (-(upperC4 ε)))) := by rw [hsumlen]
      _ ≤ 2 * ((2 * Y) * (3 * ρ + 6 * Y ^ (-(upperC4 ε)))) := by
            gcongr
      _ = 12 * ρ * Y + 24 * (Y * Y ^ (-(upperC4 ε))) := by ring
      _ = 12 * ρ * Y + 24 * Y ^ (1 - upperC4 ε) := by rw [hYmulneg]
      _ ≤ 12 * (Y * L ^ (-A)) + 24 * (Y * L ^ (-A)) := by
            apply add_le_add
            · have h := mul_le_mul_of_nonneg_right hρ_le_L hYpos.le
              nlinarith only [h]
            · gcongr
      _ = 36 * (Y * L ^ (-A)) := by ring
      _ ≤ K_big * (Y * L ^ (-A)) := by
            apply mul_le_mul_of_nonneg_right _ hYL_nn
            dsimp only [K_big]
            have h1 : 1 ≤ (C_rd + 1) := by linarith [hC_rdpos]
            have h2 : 1 ≤ (2 : ℝ) ^ (6 * A + 50) := Real.one_le_rpow (by norm_num) (by linarith)
            have h3 : (1 : ℝ) ≤ 10 ^ 9 * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
              calc (1 : ℝ) ≤ 1 * 1 * 1 := by norm_num
                _ ≤ (10 ^ 9) * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
                    gcongr <;> norm_num
            nlinarith only [h1, h2]
  have hT2b : ∑ i ∈ Finset.range K,
        2 * (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1)
      ≤ K_big * (Y * L ^ (-A)) := by
    have hMi_le : ∀ i ∈ Finset.range K,
        (Mfun i : ℝ) ^ upperC4 ε ≤ 2 * Y ^ upperC4 ε := by
      intro i hi
      have hiK := Finset.mem_range.mp hi
      have hMleT : Mfun i ≤ T := le_of_lt (hmin i hiK)
      have hMle2Y : (Mfun i : ℝ) ≤ 2 * Y := by
        have h1 : (Mfun i : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMleT
        linarith [hT_le_2Y]
      have hposM : 0 ≤ (Mfun i : ℝ) := Nat.cast_nonneg _
      have h1 : (Mfun i : ℝ) ^ upperC4 ε ≤ (2 * Y) ^ upperC4 ε :=
        Real.rpow_le_rpow hposM hMle2Y hc4pos.le
      have h2 : (2 * Y) ^ upperC4 ε = (2 : ℝ) ^ upperC4 ε * Y ^ upperC4 ε :=
        Real.mul_rpow (by norm_num) hYpos.le
      have h3 : (2 : ℝ) ^ upperC4 ε ≤ 2 := by
        calc (2 : ℝ) ^ upperC4 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc4le1
          _ = 2 := Real.rpow_one 2
      have h4 : (2 : ℝ) ^ upperC4 ε * Y ^ upperC4 ε ≤ 2 * Y ^ upperC4 ε := by
        nlinarith only [h3, hYpow2_nn]
      linarith
    have hterm : ∀ i ∈ Finset.range K,
        2 * (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1)
          ≤ 2 * (6 * ρ * Y ^ upperC4 ε + 1) := by
      intro i hi
      have h := hMi_le i hi
      have hρnn : 0 ≤ ρ := hρ_pos.le
      nlinarith only [h, hρnn]
    have hsum3 := Finset.sum_le_sum hterm
    have hKsum3 : ∑ i ∈ Finset.range K, (2 * (6 * ρ * Y ^ upperC4 ε + 1))
        = (K : ℝ) * (2 * (6 * ρ * Y ^ upperC4 ε + 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hKbound : (K : ℝ) ≤ 10 / ρ := hK_le
    calc ∑ i ∈ Finset.range K, (2 * (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
        ≤ ∑ i ∈ Finset.range K, (2 * (6 * ρ * Y ^ upperC4 ε + 1)) := hsum3
      _ = (K : ℝ) * (2 * (6 * ρ * Y ^ upperC4 ε + 1)) := hKsum3
      _ ≤ (10 / ρ) * (2 * (6 * ρ * Y ^ upperC4 ε + 1)) := by
          apply mul_le_mul_of_nonneg_right hKbound
          positivity
      _ = 120 * Y ^ upperC4 ε + 20 * (1 / ρ) := by
          field_simp [ne_of_gt hρ_pos] <;> ring
      _ ≤ 120 * (Y * L ^ (-A)) + 20 * (100000 * (Y * L ^ (-A))) := by
          apply add_le_add
          · gcongr
          · gcongr
      _ = 2000120 * (Y * L ^ (-A)) := by ring
      _ ≤ K_big * (Y * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_right _ hYL_nn
          dsimp only [K_big]
          have h1 : 1 ≤ (C_rd + 1) := by linarith [hC_rdpos]
          have h2 : 1 ≤ (2 : ℝ) ^ (6 * A + 50) := Real.one_le_rpow (by norm_num) (by linarith)
          have h3 : (1 : ℝ) ≤ 10 ^ 9 * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
            calc (1 : ℝ) ≤ 1 * 1 * 1 := by norm_num
              _ ≤ (10 ^ 9) * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
                  gcongr <;> norm_num
          nlinarith only [h1, h2]
  have hT3 : ∑ i ∈ Finset.range K,
        ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2)
      ≤ K_big * (Y * L ^ (-A)) := by
    have hMbound : ∀ i ∈ Finset.range K,
        (Mfun i : ℝ) ^ (-(upperC4 ε)) ≤ 2 * Y ^ (-(upperC4 ε)) := by
      intro i hi
      have hiK := Finset.mem_range.mp hi
      have hMge : (Y0 : ℝ) ≤ (Mfun i : ℝ) := by exact_mod_cast hMge_Y0 i
      have hMY : Y / 2 ≤ (Mfun i : ℝ) := by linarith [hY0_ge, hMge]
      have hposM : 0 < (Mfun i : ℝ) := by linarith [hYpos]
      have hpow_le : (Y / 2) ^ upperC4 ε ≤ (Mfun i : ℝ) ^ upperC4 ε :=
        Real.rpow_le_rpow (by positivity) hMY hc4pos.le
      have hinv : 1 / (Mfun i : ℝ) ^ upperC4 ε ≤ 1 / (Y / 2) ^ upperC4 ε := by
        rw [one_div, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hYpos]) _) hpow_le
      have h2pow : (2 : ℝ) ^ upperC4 ε ≤ 2 := by
        calc (2 : ℝ) ^ upperC4 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc4le1
          _ = 2 := Real.rpow_one 2
      have hdiv : 1 / (Y / 2) ^ upperC4 ε = (2 : ℝ) ^ upperC4 ε * Y ^ (-(upperC4 ε)) := by
        rw [Real.div_rpow hYpos.le (by norm_num : (0 : ℝ) ≤ 2) (upperC4 ε), Real.rpow_neg hYpos.le]
        field_simp <;> ring
      rw [hdiv] at hinv
      calc (Mfun i : ℝ) ^ (-(upperC4 ε))
          = 1 / (Mfun i : ℝ) ^ upperC4 ε := by rw [Real.rpow_neg hposM.le, one_div]
        _ ≤ (2 : ℝ) ^ upperC4 ε * Y ^ (-(upperC4 ε)) := hinv
        _ ≤ 2 * Y ^ (-(upperC4 ε)) := by
            nlinarith only [h2pow, Real.rpow_nonneg hYpos.le (-(upperC4 ε))]
    have hterm : ∀ i ∈ Finset.range K,
        ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2)
        ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2) := by
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      gcongr
      exact hMbound i hi
    have hsum4 := Finset.sum_le_sum hterm
    have hsumlen : ∑ i ∈ Finset.range K,
        ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
          (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2)
        = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) *
          (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2) := by
      rw [Finset.sum_mul]
    have hL2ge1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    calc ∑ i ∈ Finset.range K,
          ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2)
        ≤ ∑ i ∈ Finset.range K,
            ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2) := hsum4
      _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) *
            (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2) := hsumlen
      _ ≤ (2 * Y) * (500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2) := by
          apply mul_le_mul_of_nonneg_right hcard_le
          positivity
      _ ≤ (2 * Y) * (500 * (ρ + 2 * Y ^ (-(upperC4 ε)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc 500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / L ^ 2
              ≤ 500 * (ρ + 2 * Y ^ (-(upperC4 ε))) / 1 := by
                apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hL2ge1
            _ = 500 * (ρ + 2 * Y ^ (-(upperC4 ε))) := by ring
      _ = 1000 * ρ * Y + 2000 * (Y * Y ^ (-(upperC4 ε))) := by ring
      _ = 1000 * ρ * Y + 2000 * Y ^ (1 - upperC4 ε) := by rw [hYmulneg]
      _ ≤ 1000 * (Y * L ^ (-A)) + 2000 * (Y * L ^ (-A)) := by
          apply add_le_add
          · have h := mul_le_mul_of_nonneg_right hρ_le_L hYpos.le
            nlinarith only [h]
          · gcongr
      _ = 3000 * (Y * L ^ (-A)) := by ring
      _ ≤ K_big * (Y * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_right _ hYL_nn
          dsimp only [K_big]
          have h1 : 1 ≤ (C_rd + 1) := by linarith [hC_rdpos]
          have h2 : 1 ≤ (2 : ℝ) ^ (6 * A + 50) := Real.one_le_rpow (by norm_num) (by linarith)
          have h3 : (1 : ℝ) ≤ 10 ^ 9 * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
            calc (1 : ℝ) ≤ 1 * 1 * 1 := by norm_num
              _ ≤ (10 ^ 9) * (C_rd + 1) * (2 : ℝ) ^ (6 * A + 50) := by
                  gcongr <;> norm_num
          nlinarith only [h1, h2]
  have hsum_bound : ∑ i ∈ Finset.range K,
         (4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
              Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
          + 2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
                (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε)
              + (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
          + ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2))
      ≤ C_big * (Y * L ^ (-A)) := by
    have hsplit : ∑ i ∈ Finset.range K,
         (4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
              Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A')
          + 2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
                (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε)
              + (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
          + ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2))
        = (∑ i ∈ Finset.range K,
            4 * C_rd * (min (Mfun (i+1)) T : ℝ) *
              Real.log (min (Mfun (i+1)) T : ℝ) ^ (-A'))
          + (∑ i ∈ Finset.range K,
            2 * (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
                (3 * ρ + 3 / (Mfun i : ℝ) ^ upperC4 ε)))
          + (∑ i ∈ Finset.range K,
            2 * (3 * ρ * (Mfun i : ℝ) ^ upperC4 ε + 1))
          + (∑ i ∈ Finset.range K,
            ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
              (500 * (ρ + (Mfun i : ℝ) ^ (-(upperC4 ε))) / L ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      ring
    rw [hsplit]
    dsimp only [C_big]
    linarith [hT1, hT2a, hT2b, hT3]
  -- finish
  have hfilter := d512_sum_filter_eq_Ioc_asm ε x t hxpos'.le htx' htt'
  have hsum_eq_filter : ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m
      = ∑ m ∈ Finset.Ioc Y0 T, f m := by
    rw [hfilter]
  have hbound_sum : |∑ m ∈ Finset.Ioc Y0 T, f m| ≤ C_big * (Y * L ^ (-A)) :=
    le_trans hsum_blocks hsum_bound
  have hL_logx : (1 / 2) * Real.log x ≤ L := by
    rw [hL_eq]; nlinarith only [hs_half, hxlog]
  have hlogx_pos : 0 < Real.log x := by linarith [hxlog]
  have hLpow_le : L ^ (-A) ≤ (2 : ℝ) ^ A * (Real.log x) ^ (-A) := by
    have h1 : L ^ (-A) ≤ ((1 / 2) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hL_logx (by linarith [hA])
    have h2 : ((1 / 2) * Real.log x) ^ (-A) =
        (2 : ℝ) ^ A * (Real.log x) ^ (-A) := by
      rw [Real.mul_rpow (by norm_num) hlogx_pos.le]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) (-A),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    linarith
  have hfinal : C_big * (Y * L ^ (-A)) ≤ C_final * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hYeq' : Y = x ^ (11 / 20 + ε) := hYeq
    have h1 : C_big * (Y * L ^ (-A)) ≤ C_big * (Y * ((2 : ℝ) ^ A * (Real.log x) ^ (-A))) := by
      apply mul_le_mul_of_nonneg_left _ hC_big_pos.le
      exact mul_le_mul_of_nonneg_left hLpow_le hYpos.le
    have h2 : C_big * (Y * ((2 : ℝ) ^ A * (Real.log x) ^ (-A)))
        = (C_big * (2 : ℝ) ^ A) * Y * (Real.log x) ^ (-A) := by ring
    have h3 : (C_big * (2 : ℝ) ^ A) * Y * (Real.log x) ^ (-A)
        ≤ C_final * Y * (Real.log x) ^ (-A) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogx_pos.le _)
      exact mul_le_mul_of_nonneg_right hCfinal_ge_Cbig hYpos.le
    rw [← hYeq']
    linarith
  rw [hsum_eq_filter]
  exact le_trans hbound_sum hfinal

/-- LEAF: condition iii, principal character. The short interval sums of the self scaled upper
coefficient against the trivial character obey the paper density statement, at the frozen level
constant plus the deleted integral, with every power of the logarithm saved. There is no mean
square clause and no non-principal character, so this is strictly easier than the target. The
factor `(1 : DirichletCharacter ℂ q) (m : ZMod q)` is kept in the summand so that the assembly is
a substitution. Non-vacuity: the index set is empty at `t = 0`, and `b1` is pinned by `hb`. -/
theorem upper_self_scaled_principal_distribution
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hb : ∀ x m, b1 x m = if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperRawWeight ε (m : ℝ) m else 0) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((b1 x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
              upperDeletedIntegral ω ε : ℝ) : ℂ) /
              Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cr, hCr⟩ := rgh_self_scaled_rough_centred_prefix_bound hω hz hε hε8 A hA
  obtain ⟨Cd, hCd⟩ :=
    d512_upper_self_scaled_deleted_centred_prefix_bound_split h4 h9 hω hz hε hε8 A hA
  obtain ⟨Xsupp, hXsupp⟩ := rgh_log_pow_lt_rough_level hε hε8 A
  let vR : ℝ := ω (1 / upperC4 ε) / upperC4 ε
  let vD : ℝ := upperDeletedIntegral ω ε
  let C : ℝ := |Cr| + |Cd| + |Xsupp| + 100
  have hCnn : 0 ≤ C := by
    dsimp [C]; have := abs_nonneg Cr; have := abs_nonneg Cd; have := abs_nonneg Xsupp; linarith
  have hCge4 : (4 : ℝ) ≤ C := by
    dsimp [C]; have := abs_nonneg Cr; have := abs_nonneg Cd; have := abs_nonneg Xsupp
    have := le_abs_self Cr; have := le_abs_self Cd; have := le_abs_self Xsupp; linarith
  have hCrC : Cr ≤ C := by
    dsimp [C]; have := le_abs_self Cr; have := abs_nonneg Cd; have := abs_nonneg Xsupp; linarith
  have hCdC : Cd ≤ C := by
    dsimp [C]; have := le_abs_self Cd; have := abs_nonneg Cr; have := abs_nonneg Xsupp; linarith
  have hXsuppC : Xsupp ≤ C := by
    dsimp [C]; have := le_abs_self Xsupp; have := abs_nonneg Cr; have := abs_nonneg Cd; linarith
  have hCrCdC : Cr + Cd ≤ C := by
    dsimp [C]; have := le_abs_self Cr; have := le_abs_self Cd; have := abs_nonneg Xsupp; linarith
  refine ⟨C, fun x hx q hq hqA t ht => ?_⟩
  have hxCr : Cr ≤ x := le_trans hCrC hx
  have hxCd : Cd ≤ x := le_trans hCdC hx
  have hxXsupp : Xsupp ≤ x := le_trans hXsuppC hx
  have hx4 : (4 : ℝ) ≤ x := le_trans hCge4 hx
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hLnn : (0 : ℝ) ≤ Real.log x ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hscale : (0 : ℝ) ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg hYpos.le hLnn
  by_cases htY : t ≤ x ^ (11 / 20 + ε)
  · have hemp : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hmem hle
      rw [rightInterval, Finset.mem_Ioc] at hmem
      have hfloor : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hmem.1
      have hgap := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
      have hmY : x ^ (11 / 20 + ε) < (m : ℝ) := by linarith
      exact absurd hle (not_le.mpr (lt_of_le_of_lt htY hmY))
    rw [hemp, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg hCnn hYpos.le) hLnn
  · have htge : x ^ (11 / 20 + ε) ≤ t := le_of_lt (not_le.mp htY)
    have hY2 : 2 ≤ x ^ (11 / 20 + ε) := upper_Y_ge_two hε hx4
    have hLpos : 0 < Real.log (x ^ (11 / 20 + ε)) := Real.log_pos (by linarith)
    have hc1pos : 0 < upperC1 ε := by
      have h := upperC1_ge hε8; linarith
    -- rewrite the summand in the split form
    have hsym : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((b1 x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          ((ω (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
              (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
              upperDeletedIntegral ω ε : ℝ) : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))
        = (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              upperRough m ((m : ℝ) ^ upperC4 ε) -
            vR / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) +
          ((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) -
            vD / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) := by
      intro m hm
      have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
      have hmI' := hmI
      rw [rightInterval, Finset.mem_Ioc] at hmI
      have hm_gt_floor : ⌊x ^ (11 / 20 + ε)⌋₊ < m := hmI.1
      have hfl2 : 2 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
      have hm1 : 1 ≤ m := by omega
      have hmY : x ^ (11 / 20 + ε) < (m : ℝ) := by
        have hcast : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast hm_gt_floor
        have hgap := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
        linarith
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
      have hLne : Real.log (x ^ (11 / 20 + ε)) ≠ 0 := hLpos.ne'
      have hlogmpos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hbval := hb x m
      rw [if_pos ⟨hY2, hmI'⟩] at hbval
      have hchi_mul : (b1 x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)
          = (b1 x m : ℂ) := by
        by_cases hb0 : b1 x m = 0
        · rw [hb0]; simp
        · have hrawne : upperRawWeight ε (m : ℝ) m ≠ 0 := by
            intro hr
            apply hb0
            rw [hbval, hr]
            ring
          have hsupp : ∀ p ∈ m.primeFactors, (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) := by
            intro p hp
            by_contra hlt
            push_neg at hlt
            exact hrawne (rgh_raw_eq_zero_of_small_prime (ε := ε) (Y := (m : ℝ)) hp hlt)
          have hq_lt_Yc1 : (q : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε :=
            lt_of_le_of_lt hqA (hXsupp x hxXsupp)
          have hYc1_lt : (x ^ (11 / 20 + ε)) ^ upperC1 ε < (m : ℝ) ^ upperC1 ε :=
            Real.rpow_lt_rpow hYpos.le hmY hc1pos
          have hq_lt_mc1 : (q : ℝ) < (m : ℝ) ^ upperC1 ε := lt_trans hq_lt_Yc1 hYc1_lt
          have hcop : Nat.Coprime m q :=
            rgh_coprime_of_lt (by omega) hq hq_lt_mc1 hsupp
          have hchi : (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
            rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr hcop)]
          rw [hchi, mul_one]
      have hLneC : (Real.log (x ^ (11 / 20 + ε)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hLne
      have hc4pos' : (0 : ℝ) < 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε := by
        have h := (rgh_c4_bounds hε hε8).1
        unfold upperC4 at h
        linarith
      have hc4neC : ((1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hc4pos'.ne'
      rw [hchi_mul, hbval, rgh_raw_weight_self_eq_rough_add_deleted ε hm1]
      dsimp only [vR, vD]
      unfold upperC4
      push_cast
      field_simp [hLneC, hc4neC]
      try ring
    have hsplit_sum :
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b1 x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              ((ω (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
                  (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
                  upperDeletedIntegral ω ε : ℝ) : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))
        = (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                upperRough m ((m : ℝ) ^ upperC4 ε) -
              vR / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)))
          + (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) -
              vD / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsym
    rw [hsplit_sum]
    refine le_trans (norm_add_le _ _) ?_
    have hrough_norm :
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                upperRough m ((m : ℝ) ^ upperC4 ε) -
              vR / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖
        = |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                upperRough m ((m : ℝ) ^ upperC4 ε) -
              vR / Real.log (x ^ (11 / 20 + ε)))| := by
      rw [← Complex.ofReal_sum, Complex.norm_real]
      rfl
    have hdel_eq :
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) -
              vD / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
        = ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) -
              ((upperDeletedIntegral ω ε : ℝ) : ℂ) /
                Real.log (x ^ (11 / 20 + ε))) := by
      apply Finset.sum_congr rfl
      intro m hm
      dsimp only [vD]
      push_cast
      try ring
    have hb_rough := hCr x hxCr t htge ht
    have hb_del := hCd x hxCd t htge ht
    have hsum_bound :
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                upperRough m ((m : ℝ) ^ upperC4 ε) -
              vR / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖
          + ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) -
              vD / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖
        ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      rw [hrough_norm]
      rw [hdel_eq]
      have h1 : |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                upperRough m ((m : ℝ) ^ upperC4 ε) -
              vR / Real.log (x ^ (11 / 20 + ε)))|
          ≤ Cr * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        simpa [vR] using hb_rough
      have h2 : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
                (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) -
              ((upperDeletedIntegral ω ε : ℝ) : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖
          ≤ Cd * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hb_del
      calc _ ≤ Cr * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
              Cd * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add h1 h2
        _ = (Cr + Cd) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
        _ ≤ C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
            apply mul_le_mul_of_nonneg_right _ hscale
            exact hCrCdC
        _ = C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
    exact hsum_bound


/-- PROVED here: condition iii, non-principal characters. The delta factor vanishes off the
principal character, so the claim is only that the short character sums of the self scaled
coefficient at level `x ^ (11/20 + eps)` save any power of the logarithm, uniformly in `q` up to
`log x ^ A` and in `chi` other than the trivial character. No mean square clause and no principal
character, so this is strictly easier than the target. Proved from the transplanted private
helpers above, the page 53 four term identity and the `g`, `h`, `j` and kept `k` character sums,
which are the development of `LeanLab.BHP1997.SPLIT_upper_self_scaled_nonprincipal_distribution`
(sorry-free, but it imports this file so it cannot be imported back), together with the single
added import `LeanLab.BHP1997.RoughFamily514`, display 5.17 of page 51. -/
theorem upper_self_scaled_nonprincipal_distribution
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hb : ∀ x m, b1 x m = if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperRawWeight ε (m : ℝ) m else 0) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((b1 x m : ℂ) * χ (m : ZMod q))‖ ≤
              C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact upper_self_scaled_nonprincipal_distribution_split (ω := ω) (ε := ε) (b1 := b1)
    h4 h9 hω hz hε hε8 hb

/-- LEAF: condition iii yields condition iv. Given the divisor bound for `b1` at exponent two and
the short interval distribution clause at the paper density, the averaged square of the centred
short character sums over the complement of an exceptional set obeys the short interval mean square
clause at the same density, the exceptional characters being the ones whose windowed sum is
atypically large. The distribution clause is a hypothesis here and the mean square clause is not,
so this is strictly easier than the target. Non-vacuity: the divisor bound holds for the `b1`
fixed by `hb`, so both hypotheses are satisfiable. -/
theorem upper_self_scaled_mean_square_of_distribution
    {ω : ℝ → ℝ} {ε : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) b1) :
    Task308.ShortMeanSquare ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) b1 := by
  -- The empty exceptional set discharges the cardinality ledger; the averaged square bound
  -- over the whole character group is the analytic content (single-character and
  -- many-character moment leaves of the split), not closed in this run.
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  sorry

/-- The target `upper_self_scaled_conditions` of Upper312RouteSelfScaled, verbatim, assembled from
the three leaves. For each power of the logarithm the two character leaves give the two constants;
the maximum of them and one is the constant of the distribution clause, whose principal case is the
first leaf after evaluating the delta factor and whose non-principal case is the second leaf after
evaluating the delta factor to zero. The divisor bound of the target's coefficient, proved in the
imported file, and the distribution clause just obtained feed the third leaf, which returns the
mean square clause at the same density. No step uses the sealed target. -/
theorem upper_self_scaled_conditions_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hb : ∀ x m, b1 x m = if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * upperRawWeight ε (m : ℝ) m else 0) :
    Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1 ∧
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1 := by
  have hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
    upper_self_scaled_divisor_bound (B := 2) (by norm_num) hε8 hb
  have hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) b1 := by
    intro A hA
    obtain ⟨C1, hC1⟩ :=
      upper_self_scaled_principal_distribution h4 h9 hω hz hε hε8 hb A hA
    obtain ⟨C2, hC2⟩ :=
      upper_self_scaled_nonprincipal_distribution h4 h9 hω hz hε hε8 hb A hA
    refine ⟨max (max C1 C2) 1, fun x hx q hq hqA χ t ht => ?_⟩
    have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxone : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hscale : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (Real.log_nonneg hxone) _)
    by_cases hχ : χ = 1
    · subst hχ
      have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
      rw [hd, one_mul]
      calc _ ≤ C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hC1 x hx1 q hq hqA t ht
        _ ≤ max (max C1 C2) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_left _ _)) hscale
    · have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
      rw [hd, zero_mul, zero_div]
      simp only [sub_zero]
      calc _ ≤ C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hC2 x hx2 q hq hqA χ hχ t ht
        _ ≤ max (max C1 C2) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_left _ _)) hscale
  exact ⟨hdist, upper_self_scaled_mean_square_of_distribution hdiv hdist⟩

end LeanLab.BHP1997.Upper312Route
