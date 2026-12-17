import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_relative1129
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129

/-!
Pintz 2018 page 19. The series at the pole pair equals the classical singular series.
The termwise evaluation is in PintzSeriesBasics1129.
The sum uses the Euler product identity in SPLIT_elaz_sing_series1129.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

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
  exact pintz_sing_pole_series1129_proved n hev hn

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
