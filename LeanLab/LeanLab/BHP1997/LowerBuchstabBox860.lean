/-
P0069 pages 24, 26, 27 and 32. Height and band estimates
for a small depth-two Buchstab box.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.LowerBuchstab860
import LeanLab.BHP1997.Section4SecondOrder860

namespace LeanLab.BHP1997.LowerSupply795
open Classical Filter DecompC165b Decomp312c

/-- A depth-two dyadic Buchstab box with the Lemma 12 cutoffs and
small outer exponents supplies the height integral and both divisor
band estimates. P0069 pages 24, 26 and 27, displays 4.1 and 4.7
through 4.13, and page 32, display 4.25. -/
theorem lower_buchstab_box_analytic_bounds {ε m n : ℝ}
    (hε : 0 < ε) (hεu : ε < 1 / 10) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hsize : m + n < 13 / 40 + 11 * ε / 12)
    (u v : ℝ → ℕ → ℝ) :
    let R (x : ℝ) (r : Fin 3 → ℕ) :=
      x ^ m < (r 0 : ℝ) ∧ (r 0 : ℝ) ≤ 2 * x ^ m ∧
      x ^ n < (r 1 : ℝ) ∧ (r 1 : ℝ) ≤ 2 * x ^ n
    let z (x : ℝ) (r : Fin 3 → ℕ) :=
      ![u x (r 0), v x (r 1), Real.exp (Real.log x ^ (9 / 10 : ℝ))]
    let trunc := buchstabPiece 2 R z
      (fun x k t => Decomp528a.truncatedRough k t (x ^ (ε / 12)))
    let band := buchstabPiece 2 R z
      (fun x k t => Decomp528a.roughBand k t (x ^ (ε / 12)))
    MeanValue41 ε (Decomp528a.tapered trunc) ∧
      (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ leftInterval ε x, band x k) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
      (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, band x k) ≤
          C * referenceWidth x * Real.log x ^ (-A)) := by
  intro R z trunc band
  let a (x : ℝ) (k : ℕ) := siftedWeight k ⌈u x k⌉₊
  let b (x : ℝ) (k : ℕ) := siftedWeight k ⌈v x k⌉₊
  have hab (w : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
      |siftedWeight k ⌈w x k⌉₊| ≤ (k.divisors.card : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    unfold siftedWeight
    split_ifs <;> norm_num
  have heq : Decomp528a.tapered trunc = Decomp528a.section4Block ε m n a b := by
    funext x k
    unfold Decomp528a.section4Block Decomp528a.auxiliaryConvolution Decomp528a.tapered
    exact congrArg (fun c : ℝ => Decomp528a.taper x k * c)
      (buchstabPiece_eq_finiteConvolution_of_box (x ^ m) (x ^ n) (u x) (v x)
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
        (fun y l t => Decomp528a.truncatedRough l t (y ^ (ε / 12))) x k)
  have hcut : ∀ᶠ x : ℝ in atTop, ∀ r, R x r →
      z x r (Fin.last 2) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Filter.Eventually.of_forall fun x r _ => by
      simp [z, show Fin.last 2 = (2 : Fin 3) by decide]
  refine ⟨?_, leaf_buchstab_piece_short_band 2 R z hε hεu hcut,
    leaf_buchstab_piece_reference_band 2 R z hε hεu hcut⟩
  rw [heq]
  exact section4Block_second_order_meanValue41 hε hεu hm hn hsize 0 a b
    (hab u) (hab v)

end LeanLab.BHP1997.LowerSupply795
