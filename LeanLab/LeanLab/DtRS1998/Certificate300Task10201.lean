/-
AI wrote this Lean code for FREE-gh-copilot task10201.
P0037 Section 5.2 page 212 separates probable-prime screening from certification.
This is supporting certificate data for the alternative fixed list, not a
primality proof of its 300 digit entries. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Pock

namespace LeanLab.DtRS1998.Certificate300Task10201

open LeanLab.Verifications.Pratt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every prime divisor of the candidate at offset 32771 is one modulo the
displayed 84 digit divisor of its predecessor. This does not certify the
candidate prime. Supporting data for P0037 Section 5.2 page 212. -/
theorem offset32771_prime_divisor (q : ℕ) (hq : q.Prime)
    (hqn : q ∣ 10 ^ 300 - 32771) :
    401691668003374754069564666999627140426599932293587792633727683776573762952608080772 ∣
      q - 1 := by
  let n : ℕ := 10 ^ 300 - 32771
  let L : List (ℕ × ℕ) :=
    [(2, 2), (17, 1), (83, 1), (7243, 1), (11243, 1), (4740419, 1),
      (1090502857, 1), (5156211097, 1), (179231226793439, 1),
      (7486282481543633, 1), (24437175494068751, 1)]
  let S : List Big.Cert :=
    [(4740419, 2, [(2, 1), (317, 1), (7477, 1)]),
      (1090502857, 7, [(2, 3), (3, 2), (61, 1), (248293, 1)]),
      (71614043, 2, [(2, 1), (23, 1), (173, 1), (8999, 1)]),
      (5156211097, 5, [(2, 3), (3, 2), (71614043, 1)]),
      (30092549831, 7, [(2, 1), (5, 1), (7, 2), (17, 2), (41, 1)]),
      (89615613396719, 7, [(2, 1), (1489, 1), (30092549831, 1)]),
      (179231226793439, 7, [(2, 1), (89615613396719, 1)]),
      (7486282481543633, 3, [(2, 4), (13, 1), (103, 1), (33613, 1)]),
      (5758391869, 2, [(2, 2), (3, 1), (17477, 1)]),
      (24437175494068751, 7, [(2, 1), (5, 5), (7, 1), (97, 1), (5758391869, 1)])]
  have hS : Big.chainP [] S = true := by decide +kernel
  have hknown : ∀ k ∈ S.map Prod.fst, k.Prime := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    exact Big.chainP_sound S [] (by simp) hS c hc
  have hL : L.all (fun x => (S.map Prod.fst).contains x.1 || LeanLab.primeB x.1) =
      true := by decide +kernel
  have hprimes : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    have h : x.1 ∈ S.map Prod.fst ∨ LeanLab.primeB x.1 = true := by
      simpa only [Bool.or_eq_true, List.contains_iff_mem] using List.all_eq_true.mp hL x hx
    rcases h with h | h
    · exact hknown x.1 h
    · exact LeanLab.primeB_sound h
  have h2 : 2 ≤ n := by decide +kernel
  have hbound : n < 2 ^ 1000 := by decide +kernel
  have hFd : (L.map fun x => x.1 ^ x.2).prod ∣ n - 1 := by decide +kernel
  have hpow : pm 1000 2 (n - 1) n = 1 := by decide +kernel
  have hg : ∀ x ∈ L, Nat.gcd ((pm 1000 2 ((n - 1) / x.1) n + n - 1) % n) n =
      1 := by decide +kernel
  let _ : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := 2
  have hz1 : z ^ (n - 1) = 1 := by
    have h := Big.pm_cast_dvd 1000 2 (n - 1) n q hqn (by omega)
    rw [hpow] at h
    simpa [z] using h.symm
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n - 1 ≠ 0)] at hz1
    exact zero_ne_one hz1
  have ho : orderOf z ∣ n - 1 := orderOf_dvd_of_pow_eq_one hz1
  have horder : (L.map fun x => x.1 ^ x.2).prod ∣ orderOf z := by
    apply Big.dvd_of_order (orderOf z) (n - 1) _ (by omega) ho hFd
    intro r hr hrF hod
    obtain ⟨y, hy, hyd⟩ := (Nat.prime_iff.mp hr).dvd_prod_iff.mp hrF
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    have hre : r = e.1 :=
      (Nat.prime_dvd_prime_iff_eq hr (hprimes e he)).mp (hr.dvd_of_dvd_pow hyd)
    subst hre
    have hz : z ^ ((n - 1) / e.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hod
    have hlt : (n - 1) / e.1 < 2 ^ 1000 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hc := Big.pm_cast_dvd 1000 2 ((n - 1) / e.1) n q hqn hlt
    change ((pm 1000 2 ((n - 1) / e.1) n : ℕ) : ZMod q) = z ^ _ at hc
    rw [hz] at hc
    let t := pm 1000 2 ((n - 1) / e.1) n
    have hzero : (((t + n - 1) % n : ℕ) : ZMod q) = 0 := by
      have hm : (t + n - 1) % n % q = (t + n - 1) % q :=
        Nat.mod_mod_of_dvd _ hqn
      rw [(ZMod.natCast_eq_natCast_iff' _ _ q).mpr hm]
      have hn0 : ((n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
      have ht : t + n - 1 = t + (n - 1) := by omega
      rw [ht, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), hn0, hc]
      simp
    have hqd : q ∣ (t + n - 1) % n := (ZMod.natCast_eq_zero_iff _ q).mp hzero
    have hq1 : q ∣ 1 := by
      rw [← hg e he]
      exact Nat.dvd_gcd hqd hqn
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq1)
  change (L.map fun x => x.1 ^ x.2).prod ∣ q - 1
  exact horder.trans (ZMod.orderOf_dvd_card_sub_one hz0)

/-- The least prime divisor is larger than the certified predecessor divisor.
This instantiates the preceding lemma without assuming candidate primality. -/
theorem offset32771_minFac_lower :
    401691668003374754069564666999627140426599932293587792633727683776573762952608080773 ≤
      (10 ^ 300 - 32771).minFac := by
  have hp := Nat.minFac_prime (by decide +kernel : 10 ^ 300 - 32771 ≠ 1)
  have hd := offset32771_prime_divisor _ hp (Nat.minFac_dvd _)
  have hpos : 0 < (10 ^ 300 - 32771).minFac - 1 := by
    have := hp.two_le
    omega
  have := Nat.le_of_dvd hpos hd
  omega

/-- The known factored part is too small even for the cubic BLS size test.
This is a certificate gap, not evidence that the candidate is composite. -/
theorem offset32771_certificate_gap :
    let F : ℕ :=
      401691668003374754069564666999627140426599932293587792633727683776573762952608080772
    (10 ^ 300 - 32771 - 1) % F = 0 ∧ (F + 1) ^ 3 < 10 ^ 300 - 32771 := by
  decide +kernel

#print axioms offset32771_prime_divisor
#print axioms offset32771_minFac_lower
#print axioms offset32771_certificate_gap

end LeanLab.DtRS1998.Certificate300Task10201
