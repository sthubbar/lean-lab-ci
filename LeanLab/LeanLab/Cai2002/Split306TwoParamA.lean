/-
Split306TwoParamA: BJS Lemma 11 with display 29 at every upper end, split into the recursion of
Nathanson Lemma 9.8, PROVED here, and one LEAF, the Stieltjes comparison of Nathanson Theorem 9.5.
ROUTE BURST S4 burst-20261208, units S4-01 leaf306_T_even_bound and S4-02 leaf306_T_odd_bound.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, Lemma 11, pages 10 to 13,
which is Lemma 2.7 of the journal version, papers/P0009-journal.pdf, pages 2508 to 2511.
The induction of Lemma 11 applies the lemma at z' = p for primes p below z, as in Nathanson
Theorem 9.5, so it needs display 29 for every upper end w at most z; with the single upper end z
of the printed display 29 the lemma is false at n = 3, see Refute1127Lemma11Printed.lean.
Existing statements are not changed; the two parameter form is stated as new declarations.
* rosserT306_rec_tp306, PROVED: T_n(D, z) is the sum over primes p of g(p) T_(n-1)(D / p, p);
* leaf306_stieltjes_tp, the LEAF: the sum over p of g(p) V(p) (f_(n-1) + h_(n-1))(s_p) is at most
  V(z) (f_n(s) + h_n(s)), displays 34 to 39 of BJS with Lemmas 9 and 10;
* leaf306_lemma11_tp, PROVED by strong induction from the recursion, the base case
  leaf306_lemma11_base and that LEAF: the induction hypothesis applies to every p of the sum,
  since p ^ 3 < D for odd n and D at least z ^ 2 for even n give the thresholds s_p at least 2 and 1.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306Theorem6

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Membership in the primes of P below z. Helper for rosserT306_rec_tp306. -/
theorem mem_S_tp306 {P : Set ℕ} {z : ℝ} {p : ℕ} : p ∈ LeanLab.ChenExplicit.primesBelowIn P z ↔ (p:ℝ) < z ∧ p ∈ P := by
  classical
  simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]

/-- Monotonicity of the primes of P below z. Helper. -/
theorem S_mono_tp306 {P : Set ℕ} {z w : ℝ} (h : w ≤ z) : LeanLab.ChenExplicit.primesBelowIn P w ⊆ LeanLab.ChenExplicit.primesBelowIn P z := by
  intro p hp; rw [mem_S_tp306] at *; exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩

/-- The product of the primes of P below z is squarefree. Helper. -/
theorem sqfree_N_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (z : ℝ) :
    Squarefree (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (hP p (mem_S_tp306.mp hp).2).squarefree
  simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hP p (mem_S_tp306.mp hp).2) (hP q (mem_S_tp306.mp hq).2)).mpr hpq

/-- Prime factors of a divisor of the product lie in the primes of P below z. Helper. -/
theorem pf_sub_S_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℝ} {d : ℕ}
    (hd : d ∈ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p).divisors) : d.primeFactors ⊆ LeanLab.ChenExplicit.primesBelowIn P z := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hdvd := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hdvd
  rw [(Nat.prime_dvd_prime_iff_eq hqp (hP r (mem_S_tp306.mp hr).2)).mp hqr]
  exact hr

/-- The product is nonzero. Helper. -/
theorem N_ne_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (z : ℝ) : (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hP p (mem_S_tp306.mp hp).2).ne_zero

/-- d' dividing the product below p, with p in P below z, gives p * d' dividing the product below z. -/
theorem mul_mem_div_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℝ} {p d' : ℕ}
    (hp : p ∈ LeanLab.ChenExplicit.primesBelowIn P z)
    (hd' : d' ∈ (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), q).divisors) :
    p * d' ∈ (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, q).divisors := by
  refine Nat.mem_divisors.mpr ⟨?_, N_ne_tp306 hP z⟩
  have hpn : p ∉ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ) := fun h => lt_irrefl _ (mem_S_tp306.mp h).1
  have hsub : insert p (LeanLab.ChenExplicit.primesBelowIn P (p : ℝ)) ⊆ LeanLab.ChenExplicit.primesBelowIn P z := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact S_mono_tp306 (mem_S_tp306.mp hp).1.le hq
  have h1 : p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), q ∣ ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, q := by
    have e : ∏ q ∈ insert p (LeanLab.ChenExplicit.primesBelowIn P (p : ℝ)), q = p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), q :=
      Finset.prod_insert hpn
    rw [← e]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact (mul_dvd_mul_left p (Nat.mem_divisors.mp hd').1).trans h1


/-- Prime factors of p * d. Helper. -/
theorem pf_mul_tp306 {p d' : ℕ} (hp : p.Prime) (hd0 : d' ≠ 0) :
    (p * d').primeFactors = insert p d'.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hd0, hp.primeFactors]
  ext x; simp [Finset.mem_insert, Finset.mem_union]

/-- The least prime factor of p * d when every prime factor of d is below p. Helper. -/
theorem minFac_mul_lt_tp306 {p d' : ℕ} (hp : p.Prime) (hd0 : d' ≠ 0) (hd1 : d' ≠ 1)
    (hlt : ∀ q ∈ d'.primeFactors, q < p) : (p * d').minFac = d'.minFac := by
  have hm : d'.minFac ∈ d'.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d', hd0⟩
  have hmp : d'.minFac < p := hlt _ hm
  have hne1 : p * d' ≠ 1 := by
    intro h; exact hd1 (Nat.eq_one_of_mul_eq_one_left h)
  have hpr := Nat.minFac_prime hne1
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd (Nat.minFac_prime hd1).two_le
      (dvd_mul_of_dvd_right (Nat.minFac_dvd d') p)
  · rcases (Nat.Prime.dvd_mul hpr).mp (Nat.minFac_dvd _) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp h]; exact hmp.le
    · exact Nat.minFac_le_of_dvd hpr.two_le h

/-- The conditions of rosserT306 for d = p * d' split as the condition at the largest prime p
and the conditions of rosserT306 for d' at level D / p with n - 1 primes. The step of Nathanson
Lemma 9.8 that peels the largest prime, used in BJS Lemma 11, page 11. -/
theorem cond_iff_tp306 {p d' : ℕ} {D : ℝ} {n : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd0 : d' ≠ 0)
    (hd1 : d' ≠ 1) (hlt : ∀ q ∈ d'.primeFactors, q < p) :
    ((p * d').primeFactors.card = n ∧ D ≤ ((p * d' : ℕ) : ℝ) * ((p * d').minFac : ℝ) ^ 2 ∧
      ∀ q ∈ (p * d').primeFactors,
        ((p * d').primeFactors.filter (fun r => q ≤ r)).card < n →
        ((p * d').primeFactors.filter (fun r => q ≤ r)).card % 2 = n % 2 →
          ((∏ r ∈ (p * d').primeFactors.filter (fun r => q < r), r : ℕ) : ℝ) * (q : ℝ) ^ 3 < D) ↔
    ((Odd n → (p : ℝ) ^ 3 < D) ∧
      (d'.primeFactors.card = n - 1 ∧ D / (p : ℝ) ≤ (d' : ℝ) * (d'.minFac : ℝ) ^ 2 ∧
      ∀ q ∈ d'.primeFactors,
        (d'.primeFactors.filter (fun r => q ≤ r)).card < n - 1 →
        (d'.primeFactors.filter (fun r => q ≤ r)).card % 2 = (n - 1) % 2 →
          ((∏ r ∈ d'.primeFactors.filter (fun r => q < r), r : ℕ) : ℝ) * (q : ℝ) ^ 3 < D / (p : ℝ))) := by
  classical
  have hpn : p ∉ d'.primeFactors := fun h => lt_irrefl _ (hlt p h)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [pf_mul_tp306 hp hd0, minFac_mul_lt_tp306 hp hd0 hd1 hlt, Finset.card_insert_of_notMem hpn,
    Finset.forall_mem_insert]
  have hcast : (((p * d' : ℕ)) : ℝ) = (p : ℝ) * d' := by push_cast; ring
  have hlow : D ≤ ((p * d' : ℕ) : ℝ) * (d'.minFac : ℝ) ^ 2 ↔
      D / (p : ℝ) ≤ (d' : ℝ) * (d'.minFac : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpos, hcast]
    constructor <;> intro h <;> nlinarith [h]
  have f1 : ((insert p d'.primeFactors).filter (fun r => p ≤ r)) = {p} := by
    rw [Finset.filter_insert, if_pos le_rfl]
    have : d'.primeFactors.filter (fun r => p ≤ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq; exact not_le.mpr (hlt q hq)
    rw [this]; rfl
  have f2 : ((insert p d'.primeFactors).filter (fun r => p < r)) = ∅ := by
    rw [Finset.filter_insert, if_neg (lt_irrefl p), Finset.filter_eq_empty_iff]
    intro q hq; exact not_lt.mpr (hlt q hq).le
  have hq : ∀ q ∈ d'.primeFactors,
      (((insert p d'.primeFactors).filter (fun r => q ≤ r)).card < n →
        ((insert p d'.primeFactors).filter (fun r => q ≤ r)).card % 2 = n % 2 →
          ((∏ r ∈ (insert p d'.primeFactors).filter (fun r => q < r), r : ℕ) : ℝ) * (q : ℝ) ^ 3 < D) ↔
      ((d'.primeFactors.filter (fun r => q ≤ r)).card < n - 1 →
        (d'.primeFactors.filter (fun r => q ≤ r)).card % 2 = (n - 1) % 2 →
          ((∏ r ∈ d'.primeFactors.filter (fun r => q < r), r : ℕ) : ℝ) * (q : ℝ) ^ 3 < D / (p : ℝ)) := by
    intro q hqm
    have hqp : q < p := hlt q hqm
    have g1 : (insert p d'.primeFactors).filter (fun r => q ≤ r) =
        insert p (d'.primeFactors.filter (fun r => q ≤ r)) := by
      rw [Finset.filter_insert, if_pos hqp.le]
    have g2 : (insert p d'.primeFactors).filter (fun r => q < r) =
        insert p (d'.primeFactors.filter (fun r => q < r)) := by
      rw [Finset.filter_insert, if_pos hqp]
    have hn1 : p ∉ d'.primeFactors.filter (fun r => q ≤ r) := fun h => hpn (Finset.mem_filter.mp h).1
    have hn2 : p ∉ d'.primeFactors.filter (fun r => q < r) := fun h => hpn (Finset.mem_filter.mp h).1
    rw [g1, g2, Finset.card_insert_of_notMem hn1, Finset.prod_insert hn2]
    have e : (((p * ∏ r ∈ d'.primeFactors.filter (fun r => q < r), r : ℕ)) : ℝ) * (q : ℝ) ^ 3 < D ↔
        ((∏ r ∈ d'.primeFactors.filter (fun r => q < r), r : ℕ) : ℝ) * (q : ℝ) ^ 3 < D / (p : ℝ) := by
      rw [lt_div_iff₀ hpos]; push_cast
      constructor <;> intro h <;> nlinarith [h]
    rw [e]
    constructor
    · intro h h1 h2; exact h (by omega) (by omega)
    · intro h h1 h2; exact h (by omega) (by omega)
  constructor
  · rintro ⟨hc, hl, hp1, hrest⟩
    refine ⟨?_, by omega, hlow.mp hl, fun q hqm => (hq q hqm).mp (hrest q hqm)⟩
    intro hodd
    have := hp1 (by rw [f1]; simp; omega) (by rw [f1]; simp; rcases hodd with ⟨k, hk⟩; omega)
    rw [f2] at this; simpa using this
  · rintro ⟨h1, hc, hl, hrest⟩
    refine ⟨by omega, hlow.mpr hl, ?_, fun q hqm => (hq q hqm).mpr (hrest q hqm)⟩
    intro hlt' hmod
    rw [f1] at hlt' hmod; rw [f2]
    simp at hlt' hmod ⊢
    have hodd : Odd n := by rcases Nat.even_or_odd n with he | ho
                            · obtain ⟨k, hk⟩ := he; omega
                            · exact ho
    simpa using h1 hodd


/-- Prime factors of a divisor of the product below p are below p. Helper. -/
theorem lt_of_mem_div_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {p d' : ℕ}
    (hd' : d' ∈ (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), q).divisors) : ∀ q ∈ d'.primeFactors, q < p := by
  intro q hq
  have := (mem_S_tp306.mp (pf_sub_S_tp306 hP hd' hq)).1
  exact_mod_cast this

/-- A divisor of the product is nonzero. Helper. -/
theorem ne_zero_of_mem_div_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℝ} {d : ℕ}
    (hd : d ∈ (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, q).divisors) : d ≠ 0 := by
  intro h; subst h
  exact N_ne_tp306 hP z (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)

open Classical in
/-- Nathanson Lemma 9.8, the recursion behind BJS Lemma 11, page 11: for n at least 2,
T_n(D, z) is the sum over the primes p of P below z, with p ^ 3 < D when n is odd, of
g(p) T_(n-1)(D / p, p). Peeling the largest prime p_1 of d = p_1 ... p_n: the condition
p_1 ... p_(m-1) p_m ^ 3 < D at index m reads p_2 ... p_(m-1) p_m ^ 3 < D / p_1 at index m - 1,
and D ≤ d p_n ^ 2 reads D / p_1 ≤ d' p_n ^ 2. PROVED. -/
theorem rosserT306_rec_tp306 {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ArithmeticFunction ℝ}
    (hg : g.IsMultiplicative) {n : ℕ} (hn : 2 ≤ n) (z D : ℝ) :
    rosserT306 P g z D n =
      ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
        g p * rosserT306 P g (p : ℝ) (D / (p : ℝ)) (n - 1) := by
  unfold rosserT306
  rw [Finset.sum_congr rfl (fun p _ => Finset.mul_sum _ _ _), Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · -- maps to
    rintro ⟨p, d'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter] at hx
    obtain ⟨⟨hpS, hodd⟩, hd'm, hcard, hlow, hrest⟩ := hx
    have hpp : p.Prime := hP p (mem_S_tp306.mp hpS).2
    have hd0 := ne_zero_of_mem_div_tp306 hP (Nat.mem_divisors.mpr (Nat.mem_divisors.mp hd'm))
    have hd1 : d' ≠ 1 := by
      rintro rfl; simp at hcard; omega
    have hlt := lt_of_mem_div_tp306 hP hd'm
    simp only [Finset.mem_filter]
    exact ⟨mul_mem_div_tp306 hP hpS hd'm, (cond_iff_tp306 hn hpp hd0 hd1 hlt).mpr ⟨hodd, hcard, hlow, hrest⟩⟩
  · -- injective
    rintro ⟨p, d'⟩ hx ⟨q, e'⟩ hy hxy
    simp only [Finset.mem_sigma, Finset.mem_filter] at hx hy
    have hpp : p.Prime := hP p (mem_S_tp306.mp hx.1.1).2
    have hqp : q.Prime := hP q (mem_S_tp306.mp hy.1.1).2
    have hd0 := ne_zero_of_mem_div_tp306 hP hx.2.1
    have he0 := ne_zero_of_mem_div_tp306 hP hy.2.1
    have hltd := lt_of_mem_div_tp306 hP hx.2.1
    have hlte := lt_of_mem_div_tp306 hP hy.2.1
    simp only at hxy
    have hpf := congrArg Nat.primeFactors hxy
    rw [pf_mul_tp306 hpp hd0, pf_mul_tp306 hqp he0] at hpf
    have hpq : p = q := by
      have h1 : p ∈ insert q e'.primeFactors := hpf ▸ Finset.mem_insert_self _ _
      have h2 : q ∈ insert p d'.primeFactors := hpf ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h1 with h | h
      · exact h
      · rcases Finset.mem_insert.mp h2 with h' | h'
        · exact h'.symm
        · exact absurd (lt_trans (hlte p h) (hltd q h')) (lt_irrefl _)
    subst hpq
    have : d' = e' := Nat.eq_of_mul_eq_mul_left hpp.pos hxy
    subst this; rfl
  · -- surjective
    intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨hdm, hcard, hlow, hrest⟩ := hd
    have hd0 := ne_zero_of_mem_div_tp306 hP hdm
    have hsq : Squarefree d := (sqfree_N_tp306 hP z).squarefree_of_dvd (Nat.mem_divisors.mp hdm).1
    have hne : d.primeFactors.Nonempty := by
      rw [← Finset.card_pos]; omega
    set p := d.primeFactors.max' hne with hpdef
    have hpm : p ∈ d.primeFactors := Finset.max'_mem _ _
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hpm
    obtain ⟨d', hdd⟩ := hpd
    have hd'0 : d' ≠ 0 := by rintro rfl; simp at hdd; exact hd0 hdd
    have hpf : d.primeFactors = insert p d'.primeFactors := by rw [hdd]; exact pf_mul_tp306 hpp hd'0
    have hcop : Nat.Coprime p d' := ((Nat.squarefree_mul_iff.mp (hdd ▸ hsq))).1
    have hpn : p ∉ d'.primeFactors := fun h =>
      (Nat.Prime.coprime_iff_not_dvd hpp).mp hcop (Nat.dvd_of_mem_primeFactors h)
    have hlt : ∀ q ∈ d'.primeFactors, q < p := by
      intro q hq
      have hqd : q ∈ d.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hq
      exact lt_of_le_of_ne (Finset.le_max' _ _ hqd) (fun h => hpn (h ▸ hq))
    have hd1 : d' ≠ 1 := by
      rintro rfl
      rw [hdd] at hcard; simp [hpp.primeFactors] at hcard; omega
    have hpS : p ∈ LeanLab.ChenExplicit.primesBelowIn P z := pf_sub_S_tp306 hP hdm hpm
    have hsqd' : Squarefree d' := hsq.squarefree_of_dvd (Dvd.intro_left p hdd.symm)
    have hd'S : d' ∈ (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), q).divisors := by
      refine Nat.mem_divisors.mpr ⟨?_, N_ne_tp306 hP _⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsqd']
      refine Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => ?_)
      have hqd : q ∈ d.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hq
      have hqS := pf_sub_S_tp306 hP hdm hqd
      rw [mem_S_tp306] at hqS ⊢
      exact ⟨by exact_mod_cast hlt q hq, hqS.2⟩
    rw [hdd] at hcard hlow hrest
    have hc := (cond_iff_tp306 hn hpp hd'0 hd1 hlt).mp ⟨hcard, hlow, hrest⟩
    refine ⟨⟨p, d'⟩, ?_, hdd.symm⟩
    simp only [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨⟨hpS, hc.1⟩, hd'S, hc.2⟩
  · -- weights
    rintro ⟨p, d'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter] at hx
    obtain ⟨⟨hpS, hodd⟩, hd'm, hcard, hlow, hrest⟩ := hx
    have hpp : p.Prime := hP p (mem_S_tp306.mp hpS).2
    have hd0 := ne_zero_of_mem_div_tp306 hP hd'm
    have hd1 : d' ≠ 1 := by
      rintro rfl; simp at hcard; omega
    have hlt := lt_of_mem_div_tp306 hP hd'm
    have hpn : p ∉ d'.primeFactors := fun h => lt_irrefl _ (hlt p h)
    have hcop : Nat.Coprime p d' := (Nat.Prime.coprime_iff_not_dvd hpp).mpr
      (fun h => hpn (Nat.mem_primeFactors.mpr ⟨hpp, h, hd0⟩))
    simp only
    rw [minFac_mul_lt_tp306 hpp hd0 hd1 hlt, hg.map_mul_of_coprime hcop]
    ring


open Classical in
/-- LEAF: BJS Lemma 11 for n at least 2, pages 11 to 13, displays 34 to 39, Nathanson
Theorem 9.5. If T_(n-1)(D / p, p) ≤ V(p)(f_(n-1) + ε τ_(n-1) e ^ 2 h)(s_p) with
s_p = log (D / p) / log p, then the sum over primes p below z, p ^ 3 < D for odd n, of
g(p) V(p) times that bracket is at most V(z)(f_n(s) + ε τ_n e ^ 2 h(s)).
Class HARD: Stieltjes sum against V under display 29 at every upper end, then the cases of
page 12. QUESTION: Lemma 9 misprint, gamma is e ^ (s0 - 1.8), not corrected in bjsTau306. -/
theorem leaf306_stieltjes_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  sorry

open Classical in
/-- BJS Lemma 11, pages 10 to 13, with display 29 at every upper end w at most z, so that the
induction at z' = p is available. The conclusion is that of leaf306_lemma11, verbatim. PROVED
by strong induction on n from the PROVED leaf306_lemma11_base, the PROVED recursion
rosserT306_rec_tp306 and the LEAF leaf306_stieltjes_tp; the thresholds of the induction
hypothesis at p are s_p ≥ 2 from p ^ 3 < D for odd n, and s_p ≥ 1 from D ≥ z ^ 2 for even n. -/
theorem leaf306_lemma11_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz : 2 ≤ z)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  have key : ∀ n : ℕ, 1 ≤ n → ∀ z : ℝ, 2 ≤ z →
      (∀ w u : ℝ, 1 < u → u < w → w ≤ z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
          (1 - g p)⁻¹ ≤ K * (log w / log u)) →
      ∀ D : ℝ, 0 < D →
      ((Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) →
      rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn z hz h29 D hD0 hs
      rcases Nat.lt_or_ge n 2 with h1 | h2
      · have hn1 : n = 1 := by omega
        subst hn1
        have hs1 : 1 ≤ log D / log z := by
          rcases hs with h | h
          · exact h.2
          · exact absurd h.1 (by decide)
        have := leaf306_lemma11_base P hP z hz g hg hgp ε hε K hK1 hKε
          (fun u hu1 huz => h29 z u hu1 huz le_rfl) D hD0 hs1
        simpa [bjsTau306] using this
      · rw [rosserT306_rec_tp306 hP hg h2 z D]
        have hlogz : 0 < log z := log_pos (by linarith)
        have hsum : ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
              (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
            g p * rosserT306 P g (p : ℝ) (D / (p : ℝ)) (n - 1) ≤
            ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
              (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
            g p * ((∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
              (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                ε * bjsTau306 c ε (n - 1) * exp 2 *
                  LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ)))) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_filter] at hp
          obtain ⟨hpS, hodd'⟩ := hp
          have hpp : p.Prime := hP p (mem_S_tp306.mp hpS).2
          have hpz : (p : ℝ) < z := (mem_S_tp306.mp hpS).1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (0 : ℝ) < p := by linarith
          have hlogp : 0 < log (p : ℝ) := log_pos (by linarith)
          have hD'0 : 0 < D / (p : ℝ) := div_pos hD0 hp0
          have hs' : (Odd (n - 1) ∧ 1 ≤ log (D / (p : ℝ)) / log (p : ℝ)) ∨
              (Even (n - 1) ∧ 2 ≤ log (D / (p : ℝ)) / log (p : ℝ)) := by
            rcases hs with ⟨hodd, h1⟩ | ⟨hev, h2'⟩
            · right
              refine ⟨?_, ?_⟩
              · obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
              · rw [le_div_iff₀ hlogp, Real.log_div hD0.ne' hp0.ne']
                have h3 : log ((p : ℝ) ^ 3) ≤ log D :=
                  log_le_log (by positivity) (hodd' hodd).le
                rw [Real.log_pow] at h3; push_cast at h3; linarith
            · left
              refine ⟨?_, ?_⟩
              · obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
              · rw [le_div_iff₀ hlogp, one_mul]
                have h3 : log (z ^ 2) ≤ log D := by
                  rw [Real.log_pow]; push_cast
                  rw [le_div_iff₀ hlogz] at h2'; linarith
                have h4 : z ^ 2 ≤ D := (Real.log_le_log_iff (by positivity) hD0).mp h3
                have h5 : (p : ℝ) ≤ D / (p : ℝ) := by
                  rw [le_div_iff₀ hp0]; nlinarith
                exact log_le_log hp0 h5
          have := ih (n - 1) (by omega) (by omega) (p : ℝ) (by linarith)
            (fun w u hu hw hwp => h29 w u hu hw (hwp.trans hpz.le)) (D / (p : ℝ)) hD'0 hs'
          exact mul_le_mul_of_nonneg_left this (hgp p (mem_S_tp306.mp hpS).2).1
        refine hsum.trans ?_
        calc ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
                (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
              g p * ((∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
                (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                  ε * bjsTau306 c ε (n - 1) * exp 2 *
                    LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))))
              = ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
                (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
              g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
                (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                  ε * bjsTau306 c ε (n - 1) * exp 2 *
                    LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) :=
              Finset.sum_congr rfl (fun p _ => by ring)
            _ ≤ _ := leaf306_stieltjes_tp P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18 n h2 D hD0 hs
  exact key n hn z hz h29 D hD0 hs

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.rosserT306_rec_tp306
#print axioms LeanLab.Cai2002.leaf306_lemma11_tp
