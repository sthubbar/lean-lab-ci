import LeanLab.OpenProblems.ReciprocalCertificate
import LeanLab.OpenProblems.P2M_leaf_candidate_count_small

/-!
# Count eligible moduli in the middle and upper Erdős 273 windows

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

The factor certificate uses the divisor count of the remaining cofactor. If the cofactor
is coprime to three, each of its divisors allows one of two reduced subsets of core
divisors. Only the remaining exact cases need the full prime-predecessor test.
-/

namespace LeanLab.OpenProblems.WindowDivisorCount

open Finset
open scoped Pointwise
open LeanLab.OpenProblems.ReciprocalCertificate
open LeanLab.P2M.LeafCandidateCountSmall.LL_Erdos273Count_Work

private def admittedDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => 2 ≤ d ∧ (2 * d + 1).Prime)

private theorem possible_mod_three {d : ℕ} (hd : 2 ≤ d) (hp : (2 * d + 1).Prime) :
    d % 3 ≠ 1 := by
  intro h
  have hdiv : 3 ∣ 2 * d + 1 := by omega
  have := (hp.eq_one_or_self_of_dvd 3 hdiv).resolve_left (by decide)
  omega

private theorem card_admitted_mul_le {c r K : ℕ} (hr : r ≠ 0)
    (hK : ∀ b ∈ r.divisors.erase 1,
      (c.divisors.filter (fun a => (a * b) % 3 ≠ 1)).card ≤ K) :
    (admittedDivisors (c * r)).card ≤ (admittedDivisors c).card + (r.divisors.card - 1) * K := by
  let remaining := (r.divisors.erase 1).biUnion fun b =>
    (c.divisors.filter fun a => (a * b) % 3 ≠ 1).image (· * b)
  have hsub : admittedDivisors (c * r) ⊆ admittedDivisors c ∪ remaining := by
    intro d hd
    obtain ⟨hDiv, hmin, hprime⟩ := Finset.mem_filter.mp hd
    have hpos := Nat.ne_zero_of_mem_divisors hDiv
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hDiv)
    have hc : c ≠ 0 := fun hc => hpos (by simp [hc])
    by_cases hb1 : b = 1
    · subst b
      apply Finset.mem_union_left
      simpa [admittedDivisors, Nat.mem_divisors, hc] using ⟨ha, by simpa using hmin, by simpa using hprime⟩
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr
        ⟨hb1, Nat.mem_divisors.mpr ⟨hb, hr⟩⟩, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hc⟩, possible_mod_three hmin hprime⟩
  have hremaining : remaining.card ≤ (r.divisors.card - 1) * K := by
    calc
      _ ≤ ∑ b ∈ r.divisors.erase 1,
          ((c.divisors.filter fun a => (a * b) % 3 ≠ 1).image (· * b)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ r.divisors.erase 1, K := Finset.sum_le_sum fun b hb =>
        Finset.card_image_le.trans (hK b hb)
      _ = _ := by simp [Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hr)]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hremaining _))

private theorem card_admitted_le_list {n : ℕ} {ds : List ℕ}
    (hds : ∀ d : ℕ, d ∣ n → d ∈ ds) :
    (admittedDivisors n).card ≤ (ds.filter passesPrimeTest).length := by
  have hsub : admittedDivisors n ⊆ (ds.filter passesPrimeTest).toFinset := by
    intro d hd
    obtain ⟨hdvd, hmin, hprime⟩ := Finset.mem_filter.mp hd
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hds d (Nat.dvd_of_mem_divisors hdvd), passesPrimeTest_of_prime hmin hprime⟩)
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private def tailCapacity (p : ℕ) (ds : List ℕ) : ℕ :=
  if 3 < p then max ((ds.filter fun d => d % 3 != 1).length)
    ((ds.filter fun d => d % 3 != 2).length)
  else ds.length

private theorem card_tail_pool_le {c r p b : ℕ} {ds : List ℕ}
    (hds : ∀ d : ℕ, d ∣ c → d ∈ ds) (hrough : ∀ q, q.Prime → q ∣ r → p ≤ q)
    (hb : b ∈ r.divisors.erase 1) :
    (c.divisors.filter (fun a => (a * b) % 3 ≠ 1)).card ≤ tailCapacity p ds := by
  have hcard : ∀ f : ℕ → Bool,
      (c.divisors.filter (fun a => f a = true)).card ≤ (ds.filter f).length := by
    intro f
    have hsub : c.divisors.filter (fun a => f a = true) ⊆ (ds.filter f).toFinset := by
      intro a ha
      obtain ⟨had, haf⟩ := Finset.mem_filter.mp ha
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hds a (Nat.dvd_of_mem_divisors had), haf⟩)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  unfold tailCapacity
  split
  · rename_i hp
    have hbdiv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hb).2
    have hnzero : b % 3 ≠ 0 := by
      intro h
      exact (not_le_of_gt hp) (hrough 3 Nat.prime_three ((Nat.dvd_of_mod_eq_zero h).trans hbdiv))
    have hbr : b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hbr with hb1 | hb2
    · have hsub : c.divisors.filter (fun a => (a * b) % 3 ≠ 1) ⊆
          c.divisors.filter (fun a => (a % 3 != 1) = true) := by
        intro a ha
        obtain ⟨ha, hres⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨ha, ?_⟩
        simp
        intro h
        apply hres
        rw [Nat.mul_mod, h, hb1]
      exact ((Finset.card_le_card hsub).trans (hcard _)).trans (le_max_left _ _)
    · have hsub : c.divisors.filter (fun a => (a * b) % 3 ≠ 1) ⊆
          c.divisors.filter (fun a => (a % 3 != 2) = true) := by
        intro a ha
        obtain ⟨ha, hres⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨ha, ?_⟩
        simp
        intro h
        apply hres
        rw [Nat.mul_mod, h, hb2]
      exact ((Finset.card_le_card hsub).trans (hcard _)).trans (le_max_right _ _)
  · have hsub : c.divisors ⊆ ds.toFinset :=
      fun a ha => List.mem_toFinset.mpr (hds _ (Nat.dvd_of_mem_divisors ha))
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card hsub).trans (List.toFinset_card_le _))

-- The wider sieve only runs when the small-prime test counts too many divisors.
private def wideSieveProduct : ℕ :=
  86878428259462719879381782829509313194022411314242151977445231082994109008233757315537353896515484228244035156483935865368609418332144698624378712255000533554077701972390218285050145198448417144752999643692785601805808591956815409483599675853062530878965062080568671903270491468710903318404568281604739205292006856681944950679616960972331953670866786489016216935152659229140085089525224987463890428038604446590168048943246599047441816641257560883165706814449443351088882011719911630

private theorem wideSieveProduct_dvd : wideSieveProduct ∣ (1151 : ℕ).factorial := by
  decide +kernel

private def passesWidePrimeTest (d : ℕ) : Bool :=
  if 2 * d + 1 ≤ 1151 then passesPrimeTest d
  else decide (2 ≤ d) && (Nat.gcd (2 * d + 1) wideSieveProduct == 1)

private theorem passesWidePrimeTest_of_prime {d : ℕ} (hd : 2 ≤ d) (hp : (2 * d + 1).Prime) :
    passesWidePrimeTest d = true := by
  unfold passesWidePrimeTest
  split
  · exact passesPrimeTest_of_prime hd hp
  · rename_i h
    simp only [hd, decide_true, Bool.true_and, beq_iff_eq]
    exact hp.coprime_iff_not_dvd.mpr (fun hdiv =>
      h (hp.dvd_factorial.mp (hdiv.trans wideSieveProduct_dvd)))

private def divisorProducts (r : ℕ) (ds : List ℕ) : List ℕ :=
  let tails := (List.range' 1 r).filter (fun b => r % b == 0)
  tails.flatMap (fun b => ds.map (· * b))

private def checkCountAt (exceptions : List ℕ) (c r : ℕ) (ds : List ℕ) : Bool :=
  let pool := divisorProducts r ds
  exceptions.contains (2 * (c * r)) ||
    decide ((pool.filter passesPrimeTest).length ≤ 99) ||
    decide ((pool.filter passesWidePrimeTest).length ≤ 99)

private theorem checkCountAt_sound {exceptions ds : List ℕ} {c r : ℕ}
    (hr : 0 < r) (hds : ∀ d : ℕ, d ∣ c → d ∈ ds)
    (h : checkCountAt exceptions c r ds = true) :
    (admittedDivisors (c * r)).card < 100 ∨ 2 * (c * r) ∈ exceptions := by
  have hall : ∀ d : ℕ, d ∣ c * r → d ∈ divisorProducts r ds := by
    intro d hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    have hb0 := ne_zero_of_dvd_ne_zero hr.ne' hb
    have hbr := Nat.le_of_dvd hr hb
    refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨?_, ?_⟩,
      List.mem_map.mpr ⟨a, hds a ha, rfl⟩⟩
    · exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
    · simp [Nat.mod_eq_zero_of_dvd hb]
  simp only [checkCountAt, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hmem | hcoarse) | hexact
  · exact Or.inr (List.contains_iff_mem.mp hmem)
  · exact Or.inl (Nat.lt_succ_of_le ((card_admitted_le_list hall).trans hcoarse))
  · let pool := (divisorProducts r ds).filter passesWidePrimeTest
    have hsub : admittedDivisors (c * r) ⊆ pool.toFinset := by
      intro d hd
      obtain ⟨hdvd, hmin, hprime⟩ := Finset.mem_filter.mp hd
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hall d (Nat.dvd_of_mem_divisors hdvd), passesWidePrimeTest_of_prime hmin hprime⟩)
    exact Or.inl (Nat.lt_succ_of_le (((Finset.card_le_card hsub).trans
      (List.toFinset_card_le pool)).trans hexact))

private def tailsInWindow (c : ℕ) : List ℕ :=
  let lo := (982800 + c - 1) / c
  let hi := 3999999 / c
  if lo ≤ hi then List.range' lo (hi - lo + 1) else []

def checkWindowTree (exceptions : List ℕ) : List ℕ → List ℕ → ℕ → List ℕ → Bool
  | [], _, _, _ => false
  | p :: ps, prev, c, ds =>
    let B := 3999999 / c
    let k := Nat.log p B
    decide (ds.length * 2 ^ k ≤ 99) ||
    decide ((ds.filter passesPrimeTest).length + tailCapacity p ds * (2 ^ k - 1) ≤ 99) ||
    (decide (B + 1 - ((982800 + c - 1) / c) ≤ exceptions.length) &&
      (tailsInWindow c).all (fun r => exceptions.contains (2 * (c * r)))) ||
    (if B ≤ 60 ∨ 97 ≤ p then
      (tailsInWindow c).all fun r => !(prev.all (fun q => r % q != 0)) ||
        checkCountAt exceptions c r ds
    else
      (List.range (k + 1)).all fun e =>
        checkWindowTree exceptions ps (p :: prev) (c * p ^ e) (extendDivisors p e ds))

private theorem extend_divisor_mem {p e c d : ℕ} {ds : List ℕ} (hp : p.Prime)
    (hds : ∀ d : ℕ, d ∣ c → d ∈ ds) (hd : d ∣ c * p ^ e) :
    d ∈ extendDivisors p e ds := by
  by_cases he : e = 0
  · simpa [extendDivisors, he] using hds d (by simpa [he] using hd)
  · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
    simp only [extendDivisors, he, ite_false, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨a, hds a ha, rfl⟩⟩

theorem checkWindowTree_of_children {exceptions ps prev ds : List ℕ} {p c : ℕ}
    (hB : 60 < 3999999 / c) (hp : p < 97)
    (h : ∀ e < Nat.log p (3999999 / c) + 1,
      checkWindowTree exceptions ps (p :: prev) (c * p ^ e) (extendDivisors p e ds) = true) :
    checkWindowTree exceptions (p :: ps) prev c ds = true := by
  have hnot : ¬ (3999999 / c ≤ 60 ∨ 97 ≤ p) := by omega
  simp only [checkWindowTree, Bool.or_eq_true, hnot, ite_false]
  exact Or.inr (List.all_eq_true.mpr fun e he => h e (List.mem_range.mp he))

private theorem checkWindowTree_sound {exceptions ps prev ds : List ℕ} {c r : ℕ}
    (hPrimes : ∀ q ∈ ps, q.Prime ∧ q ≤ 251) (horder : ps.Pairwise (· < ·))
    (hc : 0 < c) (hr : 0 < r) (hlo : 982800 ≤ c * r) (hhi : c * r ≤ 3999999)
    (hfactors : ∀ q, q.Prime → q ∣ r → q ∈ ps ∨ 251 ≤ q)
    (hdiv : ∀ q ∈ prev, ¬ q ∣ r) (hds : ∀ d : ℕ, d ∣ c → d ∈ ds)
    (hcheck : checkWindowTree exceptions ps prev c ds = true) :
    (admittedDivisors (c * r)).card < 100 ∨ 2 * (c * r) ∈ exceptions := by
  induction ps generalizing prev c r ds with
  | nil => simp [checkWindowTree] at hcheck
  | cons p ps ih =>
    obtain ⟨hp, hple⟩ := hPrimes p (by simp)
    have hrough : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q := by
      intro q hq hd
      rcases hfactors q hq hd with hmem | hlarge
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact le_rfl
        · exact ((List.pairwise_cons.mp horder).1 q htail).le
      · exact hple.trans hlarge
    have hrdiv : r ≤ 3999999 / c :=
      (Nat.le_div_iff_mul_le hc).mpr (by simpa [mul_comm] using hhi)
    have hmin : (982800 + c - 1) / c ≤ r := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      rw [Nat.succ_mul, Nat.mul_comm r c]
      omega
    have hmemTail : r ∈ tailsInWindow c := by
      simp only [tailsInWindow, ite_eq_left (hmin.trans hrdiv), List.mem_range'_1]
      omega
    obtain ⟨k, hpk, htau⟩ := exists_pow_and_divisors_le r hr hrough
    have hlog := Nat.le_log_of_pow_le hp.one_lt (hpk.trans hrdiv)
    have hR : r.divisors.card ≤ 2 ^ Nat.log p (3999999 / c) :=
      htau.trans (Nat.pow_le_pow_right (by decide) hlog)
    simp only [checkWindowTree, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ((hcount | hfiltered) | hall) | hbranch
    · have hsub : c.divisors ⊆ ds.toFinset := fun d hd =>
        List.mem_toFinset.mpr (hds d (Nat.dvd_of_mem_divisors hd))
      have hC : c.divisors.card ≤ ds.length :=
        (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      have hmul : (c * r).divisors.card ≤ c.divisors.card * r.divisors.card := by
        rw [Nat.divisors_mul, Finset.mul_def, ← Finset.card_product]
        exact Finset.card_image_le
      exact Or.inl (Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans
        (hmul.trans ((Nat.mul_le_mul hC hR).trans hcount))))
    · have hmul := card_admitted_mul_le hr.ne' (fun _ hb => card_tail_pool_le hds hrough hb)
      rw [Nat.mul_comm (r.divisors.card - 1)] at hmul
      have hadd := Nat.add_le_add (card_admitted_le_list hds)
        (Nat.mul_le_mul_left (tailCapacity p ds) (Nat.sub_le_sub_right hR 1))
      exact Or.inl (Nat.lt_succ_of_le (hmul.trans (hadd.trans hfiltered)))
    · rw [Bool.and_eq_true] at hall
      exact Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp hall.2 r hmemTail))
    · split at hbranch
      · have hfiltered : prev.all (fun q => r % q != 0) = true := by
          apply List.all_eq_true.mpr
          intro q hq
          exact bne_iff_ne.mpr (fun h => hdiv q hq (Nat.dvd_of_mod_eq_zero h))
        have hok := List.all_eq_true.mp hbranch r hmemTail
        simp only [hfiltered, Bool.not_true, Bool.false_or] at hok
        exact checkCountAt_sound hr hds hok
      · obtain ⟨e, u, hnot, hru⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr.ne' p hp.ne_one
        have hu : 0 < u := by
          by_contra h
          have hz : u = 0 := by omega
          simp [hz, hr.ne'] at hru
        have hpow : p ^ e ≤ r := by rw [hru]; exact Nat.le_mul_of_pos_right _ hu
        have he : e ∈ List.range (Nat.log p (3999999 / c) + 1) :=
          List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hrdiv)))
        have hudiv : u ∣ r := by rw [hru]; exact dvd_mul_left _ _
        have hChild := List.all_eq_true.mp hbranch e he
        have hcu : c * p ^ e * u = c * r := by rw [hru, mul_assoc]
        rw [← hcu] at hlo hhi ⊢
        apply ih (fun q hq => hPrimes q (by simp [hq])) (List.pairwise_cons.mp horder).2
          (Nat.mul_pos hc (pow_pos hp.pos _)) hu hlo hhi ?_ ?_
          (fun _ hd => extend_divisor_mem hp hds hd) hChild
        · intro q hq hqu
          rcases hfactors q hq (hqu.trans hudiv) with hqmem | hqge
          · rcases List.mem_cons.mp hqmem with rfl | hqmem
            · exact (hnot hqu).elim
            · exact Or.inl hqmem
          · exact Or.inr hqge
        · intro q hq hqu
          rcases List.mem_cons.mp hq with rfl | hqmem
          · exact hnot hqu
          · exact hdiv q hqmem (hqu.trans hudiv)

theorem count_window_of_check {exceptions : List ℕ}
    (hcheck : checkWindowTree exceptions smallPrimes [] 1 [1] = true)
    (L : ℕ) (hlo : 1965600 ≤ L) (hhi : L < 8000000) (hnot : L ∉ exceptions)
    (T : Finset ℕ) (hdvd : ∀ d ∈ T, d ∣ L)
    (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 := by
  have heven : ∀ d ∈ T, 2 ∣ d := by
    intro d hd
    obtain ⟨p, hp, h5, rfl⟩ := hform d hd
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  by_cases hL : 2 ∣ L
  · obtain ⟨n, rfl⟩ := hL
    have hPrimes : ∀ q ∈ smallPrimes, q.Prime ∧ q ≤ 251 := by decide +kernel
    have horder : smallPrimes.Pairwise (· < ·) := by decide +kernel
    have hfactors : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ smallPrimes ∨ 251 ≤ q := by
      intro q hq _
      by_cases h : q < 252
      · have mem : ∀ i : Fin 252, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel
        exact Or.inl (mem ⟨q, h⟩ hq)
      · exact Or.inr (by omega)
    have hds : ∀ d : ℕ, d ∣ 1 → d ∈ ([1] : List ℕ) := by simp
    have hcount := checkWindowTree_sound hPrimes horder (by decide : 0 < 1) (by omega)
      (by omega) (by omega) hfactors (by simp) hds hcheck
    have hlt : (admittedDivisors n).card < 100 := by
      simpa only [one_mul, or_iff_left hnot] using hcount
    have hinj : Set.InjOn (fun d : ℕ => d / 2) (T : Set ℕ) := by
      intro a ha b hb hab
      have ha2 := heven a ha
      have hb2 := heven b hb
      change a / 2 = b / 2 at hab
      omega
    have hsub : T.image (fun d => d / 2) ⊆ admittedDivisors n := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨p, hp, h5, hdp⟩ := hform d hd
      have hd2 := heven d hd
      have hdd : 2 * (d / 2) = d := by omega
      have hdv : d / 2 ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (hdd.symm ▸ hdvd d hd)
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdv, by omega⟩, by omega, (by omega : 2 * (d / 2) + 1 = p).symm ▸ hp⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans_lt hlt
  · have hempty : T = ∅ := Finset.eq_empty_of_forall_notMem fun d hd =>
      hL ((heven d hd).trans (hdvd d hd))
    simp [hempty]

end LeanLab.OpenProblems.WindowDivisorCount
