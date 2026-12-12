/-
Kumchev and Liu 2007, P0088, page 5 hypothesis A1.2 for the primes, in the true form, and
page 15 first paragraph of Section 4.

This file splits the leaf leaf_D1a_prime_character_short of SPLIT_low_theta_termD_leaves.lean
into two smaller leaves and a proved twin of the old leaf. The twin has the exact statement
of the old leaf and is proved from the two new leaves with no further input.

The split is by the character. For a character chi that is not the principal character of
modulus q the smooth correction vanishes in the statement and the summand is the prime
indicator times chi. That is leaf one, the short interval Siegel Walfisz step. For the
principal character of modulus q the summand differs from the level one summand, the prime
indicator minus 1 over log m, only at the primes of the window that divide q, where chi of m
is zero. There are at most q of them, because each divides q. That is handled in the glue by
the bound q at most P and P to the sixth at most Y, where P is log X to the power B and Y is
the window length, valid for large X since Y is at least X to the power 7 over 12. The level
one prime count is leaf two, the short interval prime number theorem step.

Truth check of the two leaves.
Leaf one. Fix chi nonprincipal modulo q with q at most log X to the power B and a window of
length X to the power 7 over 12 plus eps over 2, with eps in the open interval from 0 to 5
over 6. Write the sum over primes p in a subinterval of chi of p as a difference of two
values of the twisted Chebyshev function, up to the primes dividing q, at most q of them,
with partial summation removing the logarithm. The explicit formula for the L function of the
primitive character inducing chi, together with Huxley type zero density in short intervals
and Siegel's theorem for the real zero, which is excluded to within 1 over log X to the power
B times a constant by Siegel at this size of q, bounds the twisted Chebyshev sum over the
window by Y times exp of minus c times the square root of log X, uniformly in q. This is below
Y times log X to the power minus 5B for large X. At eps equal to 5 over 6 the window is the
interval from 0 to X and the statement is the ordinary Siegel Walfisz theorem, where the
subinterval from u to v is a difference of two initial segments. Subintervals with u and v
arbitrary reals are covered since the sum only sees the integers of the window inside the
subinterval. The leaf is true as stated and is the cited estimate of page 15 in the case of a
nonprincipal character. It is not trivial and not the whole of the step, since it excludes
the principal character and the smooth weight.
Leaf two. The number of primes in the subinterval minus the sum of 1 over log m over the
integers of the window in the subinterval. For the window of length at least X to the power 7
over 12 plus a positive power, Huxley's prime number theorem in short intervals gives the
prime count equal to the integral of dt over log t up to Y times exp of minus c times the
square root of log X, and the sum of 1 over log m differs from the same integral by at most
a bounded amount plus 1 over log of the lower endpoint, which for the integers 0 and 1 is
zero by the convention log 0 equals log 1 equals 0, and for all other integers at the lower
end of the window is below one over log 2. Thus the difference is far below Y over log X to
the power 5B. At eps equal to 5 over 6 this is the prime number theorem with the error term of
de la Vallee Poussin. The leaf is true as stated. It is not trivial, it is the level one case
only and has no character.
Glue. The twin is checked termwise. For the principal character chi of m is 1 when m is
coprime to q and 0 otherwise, including q equal to 1 where every integer is coprime.

The leaf statements here do not reuse the leaves of SPLIT_prime_short_interval_character.lean,
which cover only eps at most 11 over 36 and restrict u and v to the window.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termD_leaves

namespace LeanLab.KumchevLiu2007.Task768n

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 5 hypothesis A1.2 and page 15 first paragraph of Section 4, the
nonprincipal case, short interval Siegel Walfisz, for every eps in the interval from 0 to
5 over 6 and arbitrary reals u at most v. Class HARD. -/
theorem leaf_D1a_nonprincipal_prime_character_sum :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ, u ≤ v →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
              (if m.Prime then χ m else 0)‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- LEAF: P0088 page 15 first paragraph of Section 4, the level one prime count, short
interval prime number theorem for the window, for every eps in the interval from 0 to
5 over 6 and arbitrary reals u at most v. Class HARD. -/
theorem leaf_D1a_level_one_prime_count :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ u v : ℝ, u ≤ v →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
              ((if m.Prime then (1 : ℂ) else 0) - ((1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- PROVED glue: the twin of leaf_D1a_prime_character_short, with the exact statement of the
old leaf, proved from the two leaves above. For the principal character the summand is the
level one summand minus the indicator of the primes dividing q, at most q of them, and q is
at most the bound for large X. -/
theorem twin_D1a_prime_character_short :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, u ≤ v →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
              ((if m.Prime then χ m else 0) -
                (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, hX1, h1⟩ := leaf_D1a_nonprincipal_prime_character_sum B hB ε hε hε'
  obtain ⟨C2, X2, hC2, hX2, h2⟩ := leaf_D1a_level_one_prime_count B hB ε hε hε'
  have hev : ∀ᶠ X : ℝ in Filter.atTop, Real.log X ^ (6 * B) ≤ X ^ (7 / 12 : ℝ) := by
    have hb := (isLittleO_log_rpow_rpow_atTop (6 * B)
      (by norm_num : (0 : ℝ) < 7 / 12)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, Filter.eventually_gt_atTop 1] with X hX hX1
    have hl : 0 < Real.log X := Real.log_pos hX1
    have h0 : 0 ≤ X ^ (7 / 12 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h00 : 0 ≤ Real.log X ^ (6 * B) := Real.rpow_nonneg hl.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h00, abs_of_nonneg h0, one_mul] at hX
    exact hX
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C1 + C2 + 1, max X1 (max X2 X3), by positivity, ?_⟩
  intro X hX q hq hqB χ u v huv
  have hX1' : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2' : X2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX3' : X3 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX0 : 2 ≤ X := le_trans hX1 hX1'
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  set P : ℝ := Real.log X ^ B with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL B
  have hZ : 0 < P ^ (-5 : ℤ) := zpow_pos hPpos _
  have hqY : (q : ℝ) ≤ windowY X ε * P ^ (-5 : ℤ) := by
    have h6 : P ^ 6 ≤ windowY X ε := by
      have e1 : P ^ 6 = Real.log X ^ (6 * B) := by
        rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        congr 1
        push_cast
        ring
      have e2 : X ^ (7 / 12 : ℝ) ≤ windowY X ε := by
        unfold windowY
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        linarith
      rw [e1]
      exact le_trans (hX3 X hX3') e2
    have h5 : 0 < P ^ 5 := pow_pos hPpos 5
    have : windowY X ε * P ^ (-5 : ℤ) = windowY X ε / P ^ 5 := by
      rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
    rw [this, le_div_iff₀ h5]
    calc (q : ℝ) * P ^ 5 ≤ P * P ^ 5 := by gcongr
      _ = P ^ 6 := by ring
      _ ≤ windowY X ε := h6
  have hbig : ∀ a : ℝ, a ≤ C1 + C2 + 1 →
      a * windowY X ε * P ^ (-5 : ℤ) ≤ (C1 + C2 + 1) * windowY X ε * P ^ (-5 : ℤ) := by
    intro a ha
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hY.le) hZ.le
  by_cases hχ : χ = 1
  · subst hχ
    have hone_above : ∀ m : ℕ,
        (1 : DirichletCharacter ℂ q) ((m : ℕ) : ZMod q) = if m.Coprime q then 1 else 0 := by
      intro m
      by_cases hu' : IsUnit ((m : ZMod q))
      · rw [if_pos ((ZMod.isUnit_iff_coprime m q).mp hu'), MulChar.one_apply hu']
      · rw [if_neg (fun hc => hu' ((ZMod.isUnit_iff_coprime m q).mpr hc)),
          MulChar.map_nonunit _ hu']
    set F := (primeWindow X (windowY X ε)).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) with hF
    have hterm : ∀ m : ℕ,
        ((if m.Prime then (1 : DirichletCharacter ℂ q) ((m : ℕ) : ZMod q) else 0) -
            (if (1 : DirichletCharacter ℂ q) = 1 then
              ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) =
          (((if m.Prime then (1 : ℂ) else 0) - ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) -
            (if m.Prime ∧ ¬ m.Coprime q then (1 : ℂ) else 0)) := by
      intro m
      by_cases hp : m.Prime <;> by_cases hc : m.Coprime q <;>
        simp [hp, hc, hone_above m]
    have hsum : ∑ m ∈ F,
        ((if m.Prime then (1 : DirichletCharacter ℂ q) ((m : ℕ) : ZMod q) else 0) -
            (if (1 : DirichletCharacter ℂ q) = 1 then
              ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) =
        ∑ m ∈ F, ((if m.Prime then (1 : ℂ) else 0) - ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) -
          ((F.filter (fun m : ℕ => m.Prime ∧ ¬ m.Coprime q)).card : ℂ) := by
      rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_sub_distrib,
        Finset.sum_boole]
    have hcard : (F.filter (fun m : ℕ => m.Prime ∧ ¬ m.Coprime q)).card ≤ q := by
      have hsub : F.filter (fun m : ℕ => m.Prime ∧ ¬ m.Coprime q) ⊆ q.divisors := by
        intro m hm
        obtain ⟨_, hp, hc⟩ := Finset.mem_filter.mp hm
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        by_contra hnd
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      exact (Finset.card_le_card hsub).trans (Nat.card_divisors_le_self q)
    rw [hsum]
    have hnorm : ‖((F.filter (fun m : ℕ => m.Prime ∧ ¬ m.Coprime q)).card : ℂ)‖ ≤
        windowY X ε * P ^ (-5 : ℤ) := by
      rw [Complex.norm_natCast]
      exact le_trans (by exact_mod_cast hcard) hqY
    have h2' := h2 X hX2' u v huv
    calc _ ≤ ‖∑ m ∈ F, ((if m.Prime then (1 : ℂ) else 0) -
              ((1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ +
            ‖((F.filter (fun m : ℕ => m.Prime ∧ ¬ m.Coprime q)).card : ℂ)‖ := norm_sub_le _ _
      _ ≤ C2 * windowY X ε * P ^ (-5 : ℤ) + windowY X ε * P ^ (-5 : ℤ) := add_le_add h2' hnorm
      _ ≤ (C1 + C2 + 1) * windowY X ε * P ^ (-5 : ℤ) := by
        have := hbig (C2 + 1) (by linarith)
        have h' : (C2 + 1) * windowY X ε * P ^ (-5 : ℤ) =
            C2 * windowY X ε * P ^ (-5 : ℤ) + windowY X ε * P ^ (-5 : ℤ) := by ring
        linarith
  · have hd : ∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((if m.Prime then χ m else 0) -
            (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) =
        ∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), (if m.Prime then χ m else 0) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [if_neg hχ, sub_zero]
    rw [hd]
    exact (h1 X hX1' q hq hqB χ hχ u v huv).trans (hbig C1 (by linarith))

/-- Check that the twin has the statement of the old leaf. -/
example : type_of% LeanLab.KumchevLiu2007.Task768d.leaf_D1a_prime_character_short :=
  twin_D1a_prime_character_short

#print axioms twin_D1a_prime_character_short

end LeanLab.KumchevLiu2007.Task768n
