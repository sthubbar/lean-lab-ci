/-
Split of row230_qN_prime into a Pocklington certificate.

The predecessor of the target is 2 ^ 2 * 3 ^ 3 * 5 * 167 * 2978323 times one
219-digit cofactor. The product of those prime powers is the whole predecessor,
so it clears the square-size test. Witness base 2 satisfies the power identity
and every gcd identity. The five small primes are decided in the helper. The
cofactor remains as a minFac identity, a shorter integer than the target.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2EndpointLeaves
import LeanLab.DtRS1998.Pock

namespace LeanLab.DtRS1998.Table2EndpointLeaves

open LeanLab.DtRS1998.Big
open LeanLab.Verifications.Pratt

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF: lower bound of the certificate. The target integer is at least 2. -/
theorem leaf_two_le : 2 ≤ 10 ^ 230 + 999634941 := by
  decide +kernel

/-- LEAF: fuel inequality. The target integer is strictly below 2 ^ 765, so every exponent below the target is inside fuel 765. -/
theorem leaf_fuel : 10 ^ 230 + 999634941 < 2 ^ 765 := by
  decide +kernel

/-- LEAF: divisibility identity. One less than the target is 0 modulo the product of the prime powers 2 ^ 2, 3 ^ 3, 5, 167, 2978323 and the cofactor. -/
theorem leaf_div :
    (10 ^ 230 + 999634941 - 1) %
      ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)].map
        fun x => x.1 ^ x.2).prod = 0 := by
  decide +kernel

/-- LEAF: size inequality. The target is strictly below the square of one plus that product. -/
theorem leaf_bound :
    10 ^ 230 + 999634941 <
      (([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)].map
        fun x => x.1 ^ x.2).prod + 1) ^ 2 := by
  decide +kernel

/-- LEAF: Fermat identity for witness base 2. The binary power of 2 to the predecessor, modulo the target, with fuel 765, equals 1 modulo the target. -/
theorem leaf_pow :
    pm 765 2 (10 ^ 230 + 999634941 - 1) (10 ^ 230 + 999634941) =
      1 % (10 ^ 230 + 999634941) := by
  decide +kernel

/-- LEAF: gcd identity for the five small prime factors 2, 3, 5, 167 and 2978323. For each such prime the witness power at the predecessor divided by that prime is coprime to the target. -/
theorem leaf_gcd_smooth :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1)] : List (ℕ × ℕ)),
      Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / x.1) (10 ^ 230 + 999634941) +
        (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- LEAF: gcd identity for the cofactor entry. The witness power at the predecessor divided by the cofactor is coprime to the target. -/
theorem leaf_gcd_cofactor :
    Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621) (10 ^ 230 + 999634941) +
      (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  decide +kernel

/-- LEAF: minFac identity for the cofactor. The least prime factor of this cofactor equals the cofactor. The cofactor is the quotient of the predecessor by 2 ^ 2 * 3 ^ 3 * 5 * 167 * 2978323, and it is shorter than the target. -/
theorem leaf_cofactor_minFac :
    Nat.minFac 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 = 372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621 := by
  sorry

theorem row230_listed_primes :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)] : List (ℕ × ℕ)),
      x.1.Prime := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact (Nat.prime_def_minFac).2 ⟨by decide, leaf_cofactor_minFac⟩

theorem row230_gcd_all :
    ∀ x ∈ ([(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)] : List (ℕ × ℕ)),
      Nat.gcd ((pm 765 2 ((10 ^ 230 + 999634941 - 1) / x.1) (10 ^ 230 + 999634941) +
        (10 ^ 230 + 999634941) - 1) % (10 ^ 230 + 999634941)) (10 ^ 230 + 999634941) = 1 := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf_gcd_smooth (2, 2) (by decide)
  · exact leaf_gcd_smooth (3, 3) (by decide)
  · exact leaf_gcd_smooth (5, 1) (by decide)
  · exact leaf_gcd_smooth (167, 1) (by decide)
  · exact leaf_gcd_smooth (2978323, 1) (by decide)
  · exact leaf_gcd_cofactor

theorem row230_qN_prime_F6850 : (10 ^ 230 + 999634941).Prime := by
  exact pock (10 ^ 230 + 999634941) 2 765
    [(2, 2), (3, 3), (5, 1), (167, 1), (2978323, 1), (372321378326725052197441121143213101923596040607486390741248620609702443117192748199680986300943698863773006851486970571628229746372472196632443577343995030923824861656785602427793092655469966339445090700159910922473621, 1)]
    leaf_two_le leaf_fuel leaf_div leaf_bound row230_listed_primes leaf_pow row230_gcd_all

end LeanLab.DtRS1998.Table2EndpointLeaves
