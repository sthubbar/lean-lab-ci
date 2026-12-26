/- Job B1 unit 41: proof of leaf_kernel_double_integral_transpose561. AI wrote the Lean code. -/
/-
The target statement is false. This file states its negation with the exact
target type written out and closes it with the existing lab refutation
Task795.crossed_kernel_transpose_false: at epsilon 9/20, D 0, x 2 and all
coefficients one, the kernel is constant on the period, the left side is the
fourth moment six times the height and the right side is the squared second
moment four times the height. Goldbach is open.
-/
import LeanLab.BHP1997.Task795KernelFalse

set_option autoImplicit false

namespace LeanLab.BHP1997.Decomp561e
open Classical Complex Thm2 MeasureTheory Set Decomp561d

theorem leaf_kernel_double_integral_transpose561_b1_false :
    ¬ ∀ (ε D x : ℝ) (a b : ℕ → ℂ),
    (∫ t in minor512 ε D x, ∫ s in minor512 ε D x,
        ‖polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) a t‖ ^ 2 *
          ‖polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b t‖ ^ 2 *
            kernelWeight561 (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))) (t - s)) =
      (∫ t in minor512 ε D x, ∫ s in minor512 ε D x,
        ‖polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) a t‖ ^ 2 *
          ‖polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b s‖ ^ 2 *
            kernelWeight561 (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))) (t - s)) :=
  Task795.crossed_kernel_transpose_false

end LeanLab.BHP1997.Decomp561e
