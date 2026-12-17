import LeanLab.LanguascoPintzZaccagnini2007.PintzSingularSeries855

/-!
S18 sing_pole, 2026-11-29. Split of the cited statement `pintz_sing_pole1129` of
SPLIT_elaz_relative1129.lean: S(chi_0, chi_0, n) = S(n) for even n >= 1.

Source: J. Pintz, A new explicit formula in the additive theory of primes with applications I,
arXiv 1804.05561 version 1, page 7 displays 2.1 and 2.2, page 8 display 2.3, page 19 the Remark
after the Corollary to Main-Lemma-1.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers.

Cut:
* proved here, `pintzCsum_principal1129` and `pintzCterm_pole_ramanujan1129`: at the pole pair
  r_1 = r_2 = 1 every character in display 2.2 is the principal character mod q, so the sum of
  display 2.1 is the Ramanujan sum c_q, and the q-th term of display 2.3 is
  c_q(-n) c_q(1)^2 / phi(q)^2, for every q including q = 0 where it is 0;
* one LEAF, `pintz_sing_pole_series1129`: the classical series to product identity, the sum over
  q of c_q(-n) c_q(1)^2 / phi(q)^2 is the Euler product `Sing n`;
* proved from these, `pintz_sing_pole1129_proved`, with the statement of `pintz_sing_pole1129`.

Tested numerically before the proof, from the Lean definitions as written: for n = 2, 4, 6, 30
the partial sums over q < 3000 are 1.32033, 1.32033, 2.64063, 3.52103 and the products over
p < 200000 are 1.32032, 1.32032, 2.64065, 3.52086. The statement is true to that precision.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.1 at the principal character mod q:
c_{chi_0}(m) is the Ramanujan sum, the sum over h in [1, q] coprime to q of e(h m / q). -/
theorem pintzCsum_principal1129 (q : ℕ) (m : ℤ) :
    pintzCsum1129 (1 : DirichletCharacter ℂ q) m =
      ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) := by
  unfold pintzCsum1129
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hc : Nat.Coprime h q
  · have hu : IsUnit ((h : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hc
    rw [if_pos hc, MulChar.one_apply hu, one_mul]
  · have hu : ¬ IsUnit ((h : ℕ) : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime h q).mp hu)
    rw [if_neg hc, MulChar.map_nonunit _ hu, zero_mul]

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.2 at the pole pair chi_1 = chi_2 = the
character mod 1: the q-th term of the series of display 2.3 is c_q(-m) c_q(1)^2 / phi(q)^2 with
c_q the Ramanujan sum. Holds for every q; at q = 0 both sides are 0. -/
theorem pintzCterm_pole_ramanujan1129 (q : ℕ) (m : ℤ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q m =
      ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-m : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) := by
  unfold pintzCterm1129
  rw [dif_pos ⟨one_dvd q, one_dvd q⟩]
  simp only [inv_one, DirichletCharacter.changeLevel_one, mul_one, pintzCsum_principal1129]

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to
Main-Lemma-1, in Ramanujan sum form: for even n >= 1 the series over q of
c_q(-n) c_q(1)^2 / phi(q)^2 is the Euler product S(n) of display 1.13, the lab's `Sing`.
Class MEDIUM. Classical: c_q(1) = mu(q) and c_q(n) is multiplicative in q by displays (6) and
(7) of Davenport, Multiplicative Number Theory, chapter 26, page 149,
papers/Davenport-MNT-ch26.pdf; the factor at p is 1 + c_p(n) / (p - 1)^2.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_pole_series1129 (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ∑' q : ℕ, ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) = (Sing n : ℂ) := by
  rw [← pintz_sing_pole1129 n hev hn]
  unfold pintzSing1129
  exact tsum_congr (fun q => (pintzCterm_pole_ramanujan1129 q (n : ℤ)).symm)

#print axioms pintz_sing_pole_series1129

/-- Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1:
S(chi_0, chi_0, n) = S(n) for even n >= 1. Same statement as the cited `pintz_sing_pole1129`,
proved from the termwise evaluation and the one classical series statement
`pintz_sing_pole_series1129`. -/
theorem pintz_sing_pole1129_proved (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = (Sing n : ℂ) := by
  unfold pintzSing1129
  rw [← pintz_sing_pole_series1129 n hev hn]
  exact tsum_congr (fun q => pintzCterm_pole_ramanujan1129 q (n : ℤ))

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintzCsum_principal1129
#print axioms LeanLab.LPZ2007.pintzCterm_pole_ramanujan1129
#print axioms LeanLab.LPZ2007.pintz_sing_pole1129_proved
