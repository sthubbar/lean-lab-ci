/-
L28, claude/prove-L28: core only checker for the kernel certificate of `θ x < x` on (10^4, 10^6].
No Mathlib, so the window modules stay light. AI-written Lean code, Claude. Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

def fac : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fac k

/-- One window. Fuel `k`, last processed integer `n`, log state `L` (≥ D·log n), sum state `S`
(≥ D·(θ n − θ a)). At each survivor `n+1`, gcd(F, n+1) = 1, it checks `V + (S + L') < (n+1)·D`. -/
def run (F D V Lf Sf : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, L, S => Nat.beq L Lf && Nat.beq S Sf
  | k + 1, n, L, S =>
    cond (Nat.beq (Nat.gcd F (n + 1)) 1)
      (Nat.ble (V + (S + (L + (D + n - 1) / n)) + 1) ((n + 1) * D) &&
        run F D V Lf Sf k (n + 1) (L + (D + n - 1) / n) (S + (L + (D + n - 1) / n)))
      (run F D V Lf Sf k (n + 1) (L + (D + n - 1) / n) S)

end LeanLab.HelfgottMajor.ThetaCert6528Defs
