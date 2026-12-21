/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Legendre's counting recurrence for the small prime count blocks used with
Schoenfeld 1976 p. 340. https://doi.org/10.1090/S0025-5718-1976-0457374-X -/
import LeanLab.BS2022GRH.SchoenfeldCountCert883
import Mathlib

namespace LeanLab.BS2022GRH.SchoenfeldCount883

open Finset

private noncomputable def rough (ps : List ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)

private theorem rough_mod (p x : ℕ) (ps : List ℕ) (hp : p.Prime)
    (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p) :
    (rough ps x).card = (rough (p :: ps) x).card + (rough ps (x / p)).card := by
  classical
  have hfirst : (rough ps x).filter (fun n => ¬ p ∣ n) = rough (p :: ps) x := by
    ext t
    simp only [rough, mem_filter, List.mem_cons, forall_eq_or_imp]
    tauto
  have hsecond : (rough ps (x / p)).card = ((rough ps x).filter (fun n => p ∣ n)).card := by
    have hnodvd (q : ℕ) (hq : q ∈ ps) : ¬ q ∣ p := by
      rcases hps q hq with ⟨hq', hne⟩
      exact fun h => (Nat.dvd_prime hp).mp h |>.elim hq'.ne_one hne
    apply card_bij (fun t _ => p * t)
    · intro t ht
      obtain ⟨hI, hgood⟩ := mem_filter.mp ht
      obtain ⟨ht1, htx⟩ := mem_Icc.mp hI
      have hm1 : 1 ≤ p * t := Nat.mul_pos hp.pos (by omega)
      have hmx : p * t ≤ x := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp htx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmx⟩, ?_⟩, dvd_mul_right p t⟩
      intro q hq hd
      exact ((hps q hq).1.dvd_mul.mp hd).elim (hnodvd q hq) (hgood q hq)
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro t ht
      obtain ⟨ht', hdiv⟩ := mem_filter.mp ht
      obtain ⟨htI, hgood⟩ := mem_filter.mp ht'
      obtain ⟨q, rfl⟩ := hdiv
      obtain ⟨h1, h2⟩ := mem_Icc.mp htI
      have hq1 : 1 ≤ q := by
        by_contra! hn
        have hq0 : q = 0 := by omega
        simp [hq0] at h1
      have hqx : q ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using h2)
      refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, hqx⟩, ?_⟩, rfl⟩
      intro r hr hd
      exact hgood r hr (dvd_mul_of_dvd_right hd p)
  have h := card_filter_add_card_filter_not (s := rough ps x) (p := fun n => ¬ p ∣ n)
  simpa only [hfirst, not_not, ← hsecond] using h.symm

private theorem rough_count_correct (ps : List ℕ) (x : ℕ)
    (horder : ps.Pairwise (· > ·)) (hprime : ∀ p ∈ ps, p.Prime)
    (hcover : ∀ p ∈ ps, ∀ q, q.Prime → q ≤ p → q ∈ ps) :
    roughCount ps x = (rough ps x).card := by
  classical
  induction ps generalizing x with
  | nil => simp [roughCount, rough, Nat.card_Icc]
  | cons p ps ih =>
    rw [roughCount]
    split_ifs with hx hx
    · subst x
      simp [rough]
    · have hone : rough (p :: ps) x = {1} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩, ?_⟩
        · intro r hr hd
          exact (hprime r hr).ne_one (Nat.dvd_one.mp hd)
        · intro r hr
          by_contra hn
          obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
          obtain ⟨hI, hgood⟩ := mem_filter.mp hr
          obtain ⟨hr1, hrx⟩ := mem_Icc.mp hI
          have hqr := Nat.le_of_dvd (by omega : 0 < r) hd
          exact hgood q (hcover p List.mem_cons_self q hq (hqr.trans (hrx.trans hx))) hd
      simp [hone]
    · obtain ⟨hlt, horder'⟩ := List.pairwise_cons.mp horder
      have hp : p.Prime := hprime p List.mem_cons_self
      have hpr (q : ℕ) (hq : q ∈ ps) : q.Prime := hprime q (List.mem_cons_of_mem p hq)
      have hcov (q : ℕ) (hq : q ∈ ps) (r : ℕ) (hr : r.Prime) (hrq : r ≤ q) : r ∈ ps := by
        have hmem := hcover q (List.mem_cons_of_mem p hq) r hr hrq
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim ((not_le_of_gt (hlt q hq)) hrq)
        · exact h
      rw [ih _ horder' hpr hcov, ih _ horder' hpr hcov]
      have h := rough_mod p x ps hp (fun q hq => ⟨hpr q hq, (hlt q hq).ne⟩)
      omega

private theorem primeCounting_eq_rough (x : ℕ) (ps : List ℕ) (hx : 1 ≤ x)
    (hset : ps.toFinset = x.sqrt.primesLE) (horder : ps.Pairwise (· > ·)) :
    x.primeCounting = roughCount ps x + ps.length - 1 := by
  classical
  have hmem (p : ℕ) : p ∈ ps ↔ p ≤ x.sqrt ∧ p.Prime := by
    rw [← List.mem_toFinset, hset, Nat.mem_primesLE]
  have hp (p : ℕ) (hm : p ∈ ps) : p.Prime := ((hmem p).mp hm).2
  have hcov (p : ℕ) (hm : p ∈ ps) (q : ℕ) (hq : q.Prime) (hqp : q ≤ p) : q ∈ ps :=
    (hmem q).mpr ⟨hqp.trans ((hmem p).mp hm).1, hq⟩
  have hsubset : ps.toFinset ⊆ x.primesLE :=
    fun p hm => Nat.mem_primesLE.mpr ⟨(((hmem p).mp (List.mem_toFinset.mp hm)).1).trans
      (Nat.sqrt_le_self x), hp p (List.mem_toFinset.mp hm)⟩
  have hR : rough ps x = insert 1 (x.primesLE \ ps.toFinset) := by
    ext t
    simp only [rough, mem_filter, mem_Icc, Finset.mem_insert, Finset.mem_sdiff, Nat.mem_primesLE,
      List.mem_toFinset]
    constructor
    · rintro ⟨⟨ht1, htx⟩, ht⟩
      by_cases h1 : t = 1
      · exact Or.inl h1
      · have htprime : t.Prime := by
          by_contra hnot
          have hs := (Nat.le_sqrt').mpr ((Nat.minFac_sq_le_self (by omega) hnot).trans htx)
          exact ht t.minFac ((hmem _).mpr ⟨hs, Nat.minFac_prime h1⟩) (Nat.minFac_dvd _)
        exact Or.inr ⟨⟨htx, htprime⟩, fun ht' => ht t ht' dvd_rfl⟩
    · rintro (rfl | ⟨⟨htx, ht⟩, htn⟩)
      · exact ⟨⟨le_rfl, hx⟩, fun p hp' h => (hp p hp').ne_one (Nat.dvd_one.mp h)⟩
      · refine ⟨⟨ht.one_lt.le, htx⟩, ?_⟩
        intro p hp' hd
        exact ((Nat.dvd_prime ht).mp hd).elim (hp p hp').ne_one (fun h => htn (h ▸ hp'))
  have hnot : 1 ∉ x.primesLE \ ps.toFinset := by
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Nat.not_prime_one, and_false, false_and, not_false_eq_true]
  have hnodup : ps.Nodup := horder.imp (fun h => h.ne.symm)
  rw [rough_count_correct ps x horder hp hcov, hR, card_insert_of_notMem hnot,
    card_sdiff_of_subset hsubset, Nat.primesLE_card_eq_primeCounting, List.toFinset_card_of_nodup hnodup]
  have hc := card_le_card hsubset
  rw [Nat.primesLE_card_eq_primeCounting, List.toFinset_card_of_nodup hnodup] at hc
  omega

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 48).all (fun d => decide (¬ (2 ≤ d ∧ d < n ∧ d ∣ n)))

private theorem trialPrime_correct {n : ℕ} (hn : n ≤ 2236) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn2, ht⟩
    by_contra hp
    have hs := (Nat.minFac_sq_le_self (by omega : 0 < n) hp).trans hn
    have hl : n.minFac < 48 := by
      by_contra! h
      have he := (Nat.pow_le_pow_left h 2).trans hs
      norm_num at he
    have hm := Nat.minFac_prime (by omega : n ≠ 1)
    have hlt : n.minFac < n := by
      have hn' : n.minFac ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
      exact lt_of_le_of_ne hn' (fun he => hp (he ▸ hm))
    exact ht n.minFac hl ⟨hm.two_le, hlt, Nat.minFac_dvd n⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d _ hd
    exact ((Nat.dvd_prime hp).mp hd.2.2).elim (by omega) (by omega)

private def primesDescending (bound : ℕ) : List ℕ :=
  ((List.range (bound + 1)).filter trialPrime).reverse

private theorem primeCounting_computation (x : ℕ) (hx : 1 ≤ x) (hb : x.sqrt ≤ 2236) :
    x.primeCounting =
      roughCount (primesDescending x.sqrt) x + (primesDescending x.sqrt).length - 1 := by
  apply primeCounting_eq_rough x _ hx
  · ext p
    simp only [primesDescending, List.mem_toFinset, List.mem_reverse, List.mem_filter,
      List.mem_range, Nat.mem_primesLE, Nat.lt_add_one_iff]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨h, (trialPrime_correct (h.trans hb)).mp hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨h, (trialPrime_correct (h.trans hb)).mpr hp⟩
  · rw [primesDescending, List.pairwise_reverse]
    exact List.Pairwise.filter _ List.pairwise_lt_range

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primesThrough999_correct :
    primesDescending (Nat.sqrt 999999) = primesThrough999 := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primesThrough1414_correct :
    primesDescending (Nat.sqrt 1999999) = primesThrough1414 := by
  decide +kernel

theorem primeCounting_lt_million : Nat.primeCounting 999999 = 78498 := by
  calc
    _ = _ := primeCounting_computation 999999 (by decide) (by decide +kernel)
    _ = roughCount primesThrough999 999999 + primesThrough999.length - 1 :=
      congrArg (fun l => roughCount l 999999 + l.length - 1) primesThrough999_correct
    _ = _ := roughCount_999_certificate

theorem primeCounting_lt_two_million : Nat.primeCounting 1999999 = 148933 := by
  calc
    _ = _ := primeCounting_computation 1999999 (by decide) (by decide +kernel)
    _ = roughCount primesThrough1414 1999999 + primesThrough1414.length - 1 :=
      congrArg (fun l => roughCount l 1999999 + l.length - 1) primesThrough1414_correct
    _ = _ := roughCount_1414_certificate

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primesThrough1732_correct :
    primesDescending (Nat.sqrt 2999999) = primesThrough1732 := by
  decide +kernel

theorem primeCounting_lt_three_million : Nat.primeCounting 2999999 = 216816 := by
  calc
    _ = _ := primeCounting_computation 2999999 (by decide) (by decide +kernel)
    _ = roughCount primesThrough1732 2999999 + primesThrough1732.length - 1 :=
      congrArg (fun l => roughCount l 2999999 + l.length - 1) primesThrough1732_correct
    _ = _ := roughCount_1732_certificate

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primesThrough1999_correct :
    primesDescending (Nat.sqrt 3999999) = primesThrough1999 := by
  decide +kernel

theorem primeCounting_lt_four_million : Nat.primeCounting 3999999 = 283146 := by
  calc
    _ = _ := primeCounting_computation 3999999 (by decide) (by decide +kernel)
    _ = roughCount primesThrough1999 3999999 + primesThrough1999.length - 1 :=
      congrArg (fun l => roughCount l 3999999 + l.length - 1) primesThrough1999_correct
    _ = _ := roughCount_1999_certificate

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primesThrough2236_correct :
    primesDescending (Nat.sqrt 4999999) = primesThrough2236 := by
  decide +kernel

theorem primeCounting_lt_five_million : Nat.primeCounting 4999999 = 348513 := by
  calc
    _ = _ := primeCounting_computation 4999999 (by decide) (by decide +kernel)
    _ = roughCount primesThrough2236 4999999 + primesThrough2236.length - 1 :=
      congrArg (fun l => roughCount l 4999999 + l.length - 1) primesThrough2236_correct
    _ = _ := roughCount_2236_certificate

#print axioms rough_mod
#print axioms rough_count_correct
#print axioms primeCounting_eq_rough
#print axioms trialPrime_correct
#print axioms primeCounting_computation
#print axioms primesThrough999_correct
#print axioms primesThrough1414_correct
#print axioms primeCounting_lt_million
#print axioms primeCounting_lt_two_million

#print axioms primesThrough1732_correct
#print axioms primeCounting_lt_three_million
#print axioms primesThrough1999_correct
#print axioms primeCounting_lt_four_million
#print axioms primesThrough2236_correct
#print axioms primeCounting_lt_five_million
end LeanLab.BS2022GRH.SchoenfeldCount883
