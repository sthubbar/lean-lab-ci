import Mathlib
import LeanLab.OpenProblems.LeafCandidateCountCertificate
import LeanLab.OpenProblems.PrimeCheck

/-!
# Reciprocal divisor certificate for Erdős problem 273

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The certificate bounds the reciprocal contribution of divisors with an unprocessed prime factor.
The candidate criterion is from the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Erdos273Reciprocal

open LeanLab.OpenProblems.Novelty1615
open scoped Pointwise

private def smallFactorial : ℕ := 100078405584080821221303894971344736599047761241456431563720437191558734323562679929991407036696693556694737848195477238497746661367777918006944650646265409257583733981874437495228286501182991424477395086576066353467353335798727837835328694280439305522603073118823862831864630209655642361092292378406702568679608855350476800000000000000000000000000000000000000000000000

private theorem smallFactorial_eq : smallFactorial = Nat.factorial 197 := by decide +kernel

/-- A necessary primality test using the prime factors of 197 factorial. -/
def primeScreen (n : ℕ) : Bool :=
  if n ≤ 197 then LeanLab.OpenProblems.primeB 15 n
  else Nat.gcd n smallFactorial == 1

/-- Every prime passes the coprimality sieve. -/
theorem primeScreen_of_prime {n : ℕ} (hp : n.Prime) : primeScreen n = true := by
  unfold primeScreen
  split
  · exact (LeanLab.OpenProblems.primeB_iff (B := 15) (by omega)).2 hp
  · rw [smallFactorial_eq]
    exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt (by omega))

private def allowed (d : ℕ) : Bool :=
  decide (2 ≤ d) && primeScreen (2 * d + 1)

private theorem allowed_of_prime (d : ℕ) (hd : 2 ≤ d) (hp : (2 * d + 1).Prime) :
    allowed d = true := by
  simp [allowed, hd, primeScreen_of_prime hp]

private def reciprocal (test : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors.filter (fun d => test d = true), (1 : ℚ) / d

private def weight (test : ℕ → Bool) (ps : List ℕ) : ℕ :=
  (((candidateDivisorList ps).filter test).map (ps.prod / ·)).sum

private theorem divisors_nodup (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    (candidateDivisorList ps).Nodup := by
  induction ps with
  | nil => simp [candidateDivisorList]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hn := ih htail
    rw [candidateDivisorList, List.nodup_append]
    refine ⟨hn, (hn.filter _).map ?_, ?_⟩
    · intro x y heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro d hd d' hd'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
      have hmod : ps.prod % (p * e) ≠ 0 := by
        simpa using (List.mem_filter.mp he).2
      intro heq
      subst d
      have hdvd : p * e ∣ ps.prod := by
        have hh := List.mem_toFinset.mpr hd
        rw [candidateDivisorList_eq _ htail] at hh
        exact (Nat.mem_divisors.mp hh).1
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem prod_pos (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) : 0 < ps.prod := by
  exact Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 => (hps 0 h0).ne_zero rfl)

private theorem weight_eq (test : ℕ → Bool) (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    (weight test ps : ℚ) = (ps.prod : ℚ) * reciprocal test ps.prod := by
  have hfin : ((candidateDivisorList ps).filter test).toFinset =
      ps.prod.divisors.filter (fun d => test d = true) := by
    rw [List.toFinset_filter, candidateDivisorList_eq _ hps]
  unfold weight reciprocal
  rw [← List.sum_toFinset _ ((divisors_nodup ps hps).filter test), hfin,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hmem := (Finset.mem_filter.mp hd).1
  have hdvd := (Nat.mem_divisors.mp hmem).1
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hmem).ne'
  have heq : ((ps.prod / d : ℕ) : ℚ) * (d : ℚ) = (ps.prod : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [mul_one_div]
  exact (eq_div_iff hd0).2 heq

private theorem reciprocal_nonneg (test : ℕ → Bool) (n : ℕ) :
    0 ≤ reciprocal test n := by
  unfold reciprocal
  positivity

private theorem sum_image_mul_le (A B : Finset ℕ) :
    (∑ d ∈ (A ×ˢ B).image (fun pair => pair.1 * pair.2), (1 : ℚ) / d) ≤
      (∑ a ∈ A, (1 : ℚ) / a) * ∑ b ∈ B, (1 : ℚ) / b := by
  refine (Finset.sum_image_le_of_nonneg (s := A ×ˢ B)
    (g := fun pair : ℕ × ℕ => pair.1 * pair.2) (f := fun d : ℕ => (1 : ℚ) / d)
    (fun _ _ => by positivity)).trans ?_
  apply le_of_eq
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Nat.cast_mul, one_div, mul_comm]

private theorem reciprocal_mul_le (a b : ℕ) :
    reciprocal (fun _ => true) (a * b) ≤
      reciprocal (fun _ => true) a * reciprocal (fun _ => true) b := by
  simpa only [reciprocal, Finset.filter_true, Finset.mul_def] using
    (Nat.divisors_mul a b).symm ▸ sum_image_mul_le a.divisors b.divisors

private theorem allowed_mul_le (a b : ℕ) (hb : b ≠ 0) :
    reciprocal allowed (a * b) ≤ reciprocal allowed a +
      reciprocal (fun _ => true) a * (reciprocal (fun _ => true) b - 1) := by
  let A := a.divisors.filter (fun d => allowed d = true)
  let B := (a.divisors ×ˢ b.divisors.erase 1).image (fun pair => pair.1 * pair.2)
  have hsub : ((a * b).divisors.filter (fun d => allowed d = true)) ⊆ A ∪ B := by
    intro d hd
    obtain ⟨hdv, htest⟩ := Finset.mem_filter.mp hd
    rw [Nat.divisors_mul, Finset.mul_def] at hdv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hdv
    have hxy' := Finset.mem_product.mp hxy
    by_cases hy : y = 1
    · subst y
      simp only [mul_one] at htest ⊢
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxy'.1, htest⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨hxy'.1, Finset.mem_erase.mpr ⟨hy, hxy'.2⟩⟩, rfl⟩)
  have hB : (∑ d ∈ b.divisors.erase 1, (1 : ℚ) / d) =
      reciprocal (fun _ => true) b - 1 := by
    have he := Finset.sum_erase_add b.divisors (fun d : ℕ => (1 : ℚ) / d)
      (Nat.mem_divisors.mpr ⟨one_dvd b, hb⟩)
    simp only [Nat.cast_one, div_one] at he
    simpa [reciprocal] using eq_sub_of_add_eq he
  calc
    _ ≤ ∑ d ∈ A ∪ B, (1 : ℚ) / d := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)
    _ ≤ (∑ d ∈ A, (1 : ℚ) / d) + ∑ d ∈ B, (1 : ℚ) / d :=
      by
        have he := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun d : ℕ => (1 : ℚ) / d)
        have hnonneg : 0 ≤ ∑ d ∈ A ∩ B, (1 : ℚ) / d := by positivity
        linarith
    _ ≤ _ := by
      apply add_le_add_right
      simpa only [B, hB, reciprocal, Finset.filter_true] using
        sum_image_mul_le a.divisors (b.divisors.erase 1)

private theorem all_reciprocal_bound (ps : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hps : ∀ p ∈ ps, p.Prime ∧ q ≤ p) :
    reciprocal (fun _ => true) ps.prod ≤ (1 + (1 : ℚ) / q) ^ ps.length := by
  induction ps with
  | nil => simp [reciprocal]
  | cons p ps ih =>
    have ⟨hp, hqp⟩ := hps p (by simp)
    have htail := ih fun r hr => hps r (by simp [hr])
    have hhead : reciprocal (fun _ => true) p ≤ 1 + (1 : ℚ) / q := by
      have hq' : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
      unfold reciprocal
      have hne : 1 ∉ ({p} : Finset ℕ) := by simpa using hp.ne_one.symm
      simp only [Finset.filter_true, hp.divisors, Finset.sum_insert hne,
        Finset.sum_singleton, Nat.cast_one, div_one]
      exact add_le_add_right (one_div_le_one_div_of_le hq' hqp') _
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact (reciprocal_mul_le p ps.prod).trans
      (mul_le_mul hhead htail (reciprocal_nonneg _ _) (by positivity))


private def belowTwo (limit q : ℕ) (ps : List ℕ) : Bool :=
  let a := ps.prod
  let k := Nat.log q (limit / a)
  let c := q ^ k
  let d := (q + 1) ^ k
  decide (weight allowed ps * c + weight (fun _ => true) ps * (d - c) < 2 * a * c)

private theorem belowTwo_sound (limit q : ℕ) (ps tail : List ℕ) (hq : 2 ≤ q)
    (hps : ∀ p ∈ ps, p.Prime) (htail : ∀ p ∈ tail, p.Prime ∧ q ≤ p)
    (hlimit : ps.prod * tail.prod ≤ limit) (h : belowTwo limit q ps = true) :
    reciprocal allowed (ps.prod * tail.prod) < 2 := by
  let a := ps.prod
  let k := Nat.log q (limit / a)
  let c := q ^ k
  let d := (q + 1) ^ k
  have ha : 0 < a := prod_pos _ hps
  have hc : 0 < c := pow_pos (by omega) _
  have hcd : c ≤ d := Nat.pow_le_pow_left (by omega) _
  have hlen : tail.length ≤ k := by
    apply Nat.le_log_of_pow_le (by omega : 1 < q)
    have hprod : q ^ tail.length ≤ tail.prod := by
      simpa using (List.prod_le_prod (l := tail) (f := fun _ => q) (g := id)
        (fun p hp => (htail p hp).2))
    exact hprod.trans ((Nat.le_div_iff_mul_le ha).2 (by simpa [a, mul_comm] using hlimit))
  have hq' : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hcd' : (↑(d - c) : ℚ) = (d : ℚ) - c := Nat.cast_sub hcd
  have hbase : (1 : ℚ) ≤ 1 + (1 : ℚ) / q := le_add_of_nonneg_right (by positivity)
  have hpow : (1 + (1 : ℚ) / q) ^ k = (d : ℚ) / c := by
    have he : (1 + (1 : ℚ) / q) = ((q : ℚ) + 1) / q := by
      field_simp
    rw [he, div_pow]
    simp [c, d]
  have htailBound := (all_reciprocal_bound _ _ hq htail).trans
    (pow_le_pow_right₀ hbase hlen)
  rw [hpow] at htailBound
  have hupper := (allowed_mul_le a tail.prod
    (prod_pos _ fun p hp => (htail p hp).1).ne').trans
    (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right htailBound 1)
        (reciprocal_nonneg _ _)) _)
  have hnum : weight allowed ps * c + weight (fun _ => true) ps * (d - c) < 2 * a * c :=
    of_decide_eq_true h
  have hnum' :
      (weight allowed ps : ℚ) * c + (weight (fun _ => true) ps : ℚ) * (↑(d - c) : ℚ) <
        2 * (a : ℚ) * c := by
    exact_mod_cast hnum
  rw [weight_eq _ _ hps, weight_eq _ _ hps, hcd'] at hnum'
  change (a : ℚ) * reciprocal allowed a * c +
    (a : ℚ) * reciprocal (fun _ => true) a * ((d : ℚ) - c) < _ at hnum'
  apply hupper.trans_lt
  apply (mul_lt_mul_iff_right₀ (mul_pos ha' hc')).mp
  convert hnum' using 1 <;> field_simp

private def acceptsMultiples (limit : ℕ) (accepted : ℕ → Bool) (a : ℕ) : Bool :=
  (List.range (limit / a)).all fun i => accepted (2 * (a * (i + 1)))

private theorem acceptsMultiples_sound {limit a b : ℕ} {accepted : ℕ → Bool}
    (ha : 0 < a) (hb : 0 < b) (hlimit : a * b ≤ limit)
    (h : acceptsMultiples limit accepted a = true) : accepted (2 * (a * b)) = true := by
  have hle : b ≤ limit / a := (Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using hlimit)
  have hmem : b - 1 ∈ List.range (limit / a) := List.mem_range.mpr (by omega)
  simpa [Nat.sub_add_cancel hb] using List.all_eq_true.mp h _ hmem

private def check (limit : ℕ) (accepted : ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], ps => belowTwo limit 257 ps || acceptsMultiples limit accepted ps.prod
  | q :: qs, ps =>
    let a := ps.prod
    if belowTwo limit q ps then true
    else if 2 * a ≤ weight allowed ps then acceptsMultiples limit accepted a
    else (List.range (Nat.log q (limit / a) + 1)).all fun e =>
      check limit accepted qs (List.replicate e q ++ ps)

private theorem check_sound (limit : ℕ) (accepted : ℕ → Bool) (qs ps tail : List ℕ)
    (hqsort : qs.Pairwise (· ≤ ·)) (hqpr : ∀ q ∈ qs, q.Prime ∧ q ≤ 257)
    (hps : ∀ p ∈ ps, p.Prime)
    (htail : ∀ p ∈ tail, p.Prime ∧ (p ∈ qs ∨ 257 ≤ p))
    (hlimit : ps.prod * tail.prod ≤ limit) (h : check limit accepted qs ps = true) :
    reciprocal allowed (ps.prod * tail.prod) < 2 ∨
      accepted (2 * (ps.prod * tail.prod)) = true := by
  induction qs generalizing ps tail with
  | nil =>
    simp only [check, Bool.or_eq_true] at h
    have htail' : ∀ p ∈ tail, p.Prime ∧ 257 ≤ p := by simpa using htail
    exact h.imp (belowTwo_sound _ _ ps tail (by decide) hps htail' hlimit)
      (acceptsMultiples_sound (prod_pos _ hps) (prod_pos _ (fun p hp => (htail p hp).1)) hlimit)
  | cons q qs ih =>
    have ⟨hq, hq257⟩ := hqpr q (by simp)
    have hsorted := List.pairwise_cons.mp hqsort
    have htail' : ∀ p ∈ tail, p.Prime ∧ q ≤ p := by
      intro p hp
      obtain ⟨hprime, hsmall | hlarge⟩ := htail p hp
      exact ⟨hprime, (List.mem_cons.mp hsmall).elim (fun he => he ▸ le_rfl) (hsorted.1 p)⟩
      exact ⟨hprime, hq257.trans hlarge⟩
    simp only [check] at h
    split at h
    · rename_i hbound
      exact Or.inl (belowTwo_sound _ _ ps tail hq.two_le hps htail' hlimit hbound)
    split at h
    · exact Or.inr (acceptsMultiples_sound (prod_pos _ hps)
        (prod_pos _ (fun p hp => (htail p hp).1)) hlimit h)
    let eqs := tail.filter (fun p => decide (p = q))
    let rest := tail.filter (fun p => decide (p ≠ q))
    let e := eqs.length
    have hrest : ∀ p ∈ rest, p.Prime ∧ (p ∈ qs ∨ 257 ≤ p) := by
      intro p hp
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hp
      obtain ⟨hprime, hcases⟩ := htail p hm
      refine ⟨hprime, hcases.imp_left ?_⟩
      exact fun hm => (List.mem_cons.mp hm).resolve_left (by simpa using hne)
    have heq : eqs = List.replicate e q := by
      apply List.eq_replicate_of_mem
      intro p hp
      simpa using (List.mem_filter.mp hp).2
    have hsplit : tail.prod = q ^ e * rest.prod := by
      have hp : eqs.prod * rest.prod = tail.prod := by
        simpa [eqs, rest] using
          List.prod_map_filter_mul_prod_map_filter_not (fun p : ℕ => p = q) (fun p => p) tail
      rw [heq, List.prod_replicate] at hp
      exact hp.symm
    have hnew : (List.replicate e q ++ ps).prod = q ^ e * ps.prod := by
      simp [List.prod_replicate]
    have htrans : ps.prod * tail.prod = (List.replicate e q ++ ps).prod * rest.prod := by
      rw [hsplit, hnew]
      ac_rfl
    have helim : e ≤ Nat.log q (limit / ps.prod) := by
      apply Nat.le_log_of_pow_le hq.one_lt
      apply (Nat.le_div_iff_mul_le (prod_pos _ hps)).2
      have hpos := prod_pos _ (fun p hp => (hrest p hp).1)
      calc
        q ^ e * ps.prod ≤ q ^ e * ps.prod * rest.prod := Nat.le_mul_of_pos_right _ hpos
        _ = ps.prod * tail.prod := by rw [htrans, hnew]
        _ ≤ limit := hlimit
    have hchecked := List.all_eq_true.mp h e (List.mem_range.mpr (Nat.lt_succ_of_le helim))
    rw [htrans]
    apply ih _ _ hsorted.2 (fun p hp => hqpr p (by simp [hp])) _ hrest (htrans ▸ hlimit) hchecked
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have he : p = q := (List.mem_replicate.mp hp).2
      exact he.symm ▸ hq
    · exact hps p hp

private theorem split_factors (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ∃ e f : ℕ, ∃ tail : List ℕ,
      ps.prod = 2 ^ e * 3 ^ f * tail.prod ∧ ∀ p ∈ tail, p.Prime ∧ 5 ≤ p := by
  induction ps with
  | nil => exact ⟨0, 0, [], by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨e, f, tail, hprod, htail⟩ := ih (fun r hr => hps r (by simp [hr]))
    have hp := hps p (by simp)
    by_cases h2 : p = 2
    · subst p
      exact ⟨e + 1, f, tail, by simp only [List.prod_cons, hprod, pow_succ]; ac_rfl, htail⟩
    by_cases h3 : p = 3
    · subst p
      exact ⟨e, f + 1, tail, by simp only [List.prod_cons, hprod, pow_succ]; ac_rfl, htail⟩
    have h5 : 5 ≤ p := by
      by_contra! hlt
      have hp2 := hp.two_le
      have hp4 : p = 4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (hp4 ▸ hp)
    exact ⟨e, f, p :: tail, by simp only [List.prod_cons, hprod]; ac_rfl,
      fun r hr => (List.mem_cons.mp hr).elim (fun he => he.symm ▸ ⟨hp, h5⟩) (htail r)⟩

private def smallPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private theorem smallPrimes_sorted : smallPrimes.Pairwise (· ≤ ·) := by decide +kernel

private theorem smallPrimes_spec : ∀ q ∈ smallPrimes, q.Prime ∧ q ≤ 257 := by decide +kernel

private theorem smallPrimes_complete (q : ℕ) (h5 : 5 ≤ q) (hq : q < 257) (hp : q.Prime) :
    q ∈ smallPrimes := by
  have hall : ∀ i : Fin 257, 5 ≤ i.val → i.val.Prime → i.val ∈ smallPrimes := by decide +kernel
  exact hall ⟨q, hq⟩ h5 hp

/-- Check the reciprocal classification for fixed exponents of two and three. -/
def certificateSlice (accepted : ℕ → Bool) (e f : ℕ) : Bool :=
  if 2 ^ e * 3 ^ f ≤ 3999999 then
    check 3999999 accepted smallPrimes (List.replicate e 2 ++ List.replicate f 3)
  else true

private theorem admissible_even {d : ℕ} (hp : (d + 1).Prime) (hd : 4 ≤ d) : 2 ∣ d := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem half_reciprocal_le (n : ℕ) :
    (∑ d ∈ (Nat.divisors (2 * n)).filter (fun d => (d + 1).Prime ∧ 4 ≤ d),
      (1 : ℚ) / d) * 2 ≤ reciprocal allowed n := by
  let A := n.divisors.filter (fun d => allowed d = true)
  have hsub : (Nat.divisors (2 * n)).filter (fun d => (d + 1).Prime ∧ 4 ≤ d) ⊆
      A.image (2 * ·) := by
    intro d hd
    have ⟨⟨hdvd, hne⟩, hprime, hd⟩ := (Finset.mem_filter.mp hd).imp_left Nat.mem_divisors.mp
    obtain ⟨e, rfl⟩ := admissible_even hprime hd
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨?_, allowed_of_prime _ (by omega)
      hprime⟩, rfl⟩
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).1 hdvd, by omega⟩
  have hle : (∑ d ∈ (Nat.divisors (2 * n)).filter (fun d => (d + 1).Prime ∧ 4 ≤ d),
      (1 : ℚ) / d) ≤ ∑ d ∈ A.image (fun e : ℕ => 2 * e), (1 : ℚ) / (d : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  apply (mul_le_mul_of_nonneg_right hle (by norm_num)).trans
  rw [Finset.sum_image (g := (2 * ·))
    (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by decide) hab), Finset.sum_mul]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∈ n.divisors := (Finset.mem_filter.mp hd).1
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hdn).ne'
  push_cast
  field_simp

/-- An accepted certificate bounds the reciprocal sum at every rejected LCM below eight million. -/
theorem reciprocal_lt_one_of_certificate (accepted : ℕ → Bool)
    (hcertificate : ∀ e < 22, ∀ f < 14, certificateSlice accepted e f = true) (L : ℕ) (hL : L < 8000000)
    (hRejected : accepted L = false) :
    (∑ d ∈ (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 := by
  by_cases hL0 : L = 0
  · simp [hL0]
  by_cases hEV : 2 ∣ L
  · obtain ⟨n, rfl⟩ := hEV
    have hn : n ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hn
    obtain ⟨e, f, tail, heq, htail⟩ := split_factors n.primeFactorsList
      (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
    rw [hprod] at heq
    let ps := List.replicate e 2 ++ List.replicate f 3
    have hps : ∀ p ∈ ps, p.Prime := by
      intro p hp
      simp only [ps, List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hprod' : ps.prod = 2 ^ e * 3 ^ f := by
      simp [ps, List.prod_replicate]
    have hlim : ps.prod * tail.prod ≤ 3999999 := by
      rw [hprod', ← heq]
      omega
    have hlow : 2 ^ e * 3 ^ f ≤ 3999999 := by
      rw [← hprod']
      exact (Nat.le_mul_of_pos_right _ (prod_pos _ fun p hp => (htail p hp).1)).trans hlim
    have he : e < 22 := by
      have he' := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.le_mul_of_pos_right (2 ^ e) (by positivity : 0 < 3 ^ f)).trans hlow)
      rw [show Nat.log 2 3999999 = 21 by decide] at he'
      omega
    have hf : f < 14 := by
      have hf' := Nat.le_log_of_pow_le (by decide : 1 < 3)
        ((Nat.le_mul_of_pos_left (3 ^ f) (by positivity : 0 < 2 ^ e)).trans hlow)
      rw [show Nat.log 3 3999999 = 13 by decide] at hf'
      omega
    have hcheck : check 3999999 accepted smallPrimes ps = true := by
      simpa [certificateSlice, hlow, ps] using hcertificate e he f hf
    have htail' : ∀ p ∈ tail, p.Prime ∧ (p ∈ smallPrimes ∨ 257 ≤ p) := by
      intro p hp
      obtain ⟨hprime, h5⟩ := htail p hp
      exact ⟨hprime, (lt_or_ge p 257).imp_left fun hl => smallPrimes_complete p h5 hl hprime⟩
    have h := check_sound 3999999 accepted smallPrimes ps tail smallPrimes_sorted
      smallPrimes_spec hps htail' hlim hcheck
    rw [hprod', ← heq] at h
    simp only [hRejected, Bool.false_eq_true, or_false] at h
    have hlt := (half_reciprocal_le n).trans_lt h
    linarith
  · have hf : (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdiv, hp, h4⟩ := Finset.mem_filter.mp hd
      exact hEV ((admissible_even hp h4).trans (Nat.mem_divisors.mp hdiv).1)
    simp [hf]

#print axioms primeScreen_of_prime
#print axioms reciprocal_lt_one_of_certificate

end LeanLab.OpenProblems.Erdos273Reciprocal
