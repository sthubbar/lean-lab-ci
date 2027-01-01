/-
Direct kernel sieve window for the range from 4 through 10^6, with small prime
q among the first 280 primes, used as the lower base of the finite range.
-/
import LeanLab.DtRS1998.Shift

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab.Verifications.Top50.Bits LeanLab.DtRS1998 LeanLab.Saouter1998

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem goldbach_direct_1e6_k7q2 : GoldbachOn 4 1000000 := by
  have h := goldbach_of_wcheck2 (lo := 2) (W := 999998) (A := 4) (B := 1000000)
    (Q := LeanLab.Verifications.Top50.P10k.take 280)
    (by decide) (by norm_num [B2]) (by decide)
    (LeanLab.Verifications.Top50.Bits.take_prime 280) (by decide +kernel)
  intro n h4 hle he
  obtain ⟨k, hk⟩ := he
  refine h n h4 hle ?_
  refine ⟨k - 2, ?_⟩
  omega

end LeanLab.Ramare1995.Decomp369a
