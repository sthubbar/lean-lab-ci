import LeanLab.GoldbachAverage.BSPDecomp82

/-!
P0050 pages 4 and 5, the primorial progression argument for large G values.
The progression estimate and the finite averaging are separate OPEN leaves.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp287c
open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- The von Mangoldt mass in one residue class in the window x less than n at most two x.
P0050 page 5, the character window before the display defining S. -/
def progressionMass (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc x (2 * x)).filter (fun n => n % q = a), Λ n

/-- The finite primorial construction on P0050 page 5.
The prime premise is explicit in the scope of the divisor equivalence. -/
theorem finite_primorial (h : ℝ) (q₁ : ℕ) :
  ∃ q : ℕ, q > 0 ∧ (∀ p : ℕ, Nat.Prime p → (p ∣ q ↔ p < h ∧ p ≠ q₁)) := by
  let S := (range ⌈h⌉₊).filter (fun p => Nat.Prime p ∧ p ≠ q₁)
  refine ⟨∏ p ∈ S, p, Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos), ?_⟩
  intro p hp
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r, hr, hpr⟩
    obtain ⟨hrange, hrprime, hrne⟩ := mem_filter.mp hr
    have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrprime).mp hpr
    subst r
    exact ⟨Nat.lt_ceil.mp (mem_range.mp hrange), hrne⟩
  · rintro ⟨hph, hpne⟩
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hph), hp, hpne⟩, dvd_rfl⟩

/-- A source encoding check for the old primorial_exists declaration.
At h zero and excluded index zero its unparenthesized implication makes it false.
This is a Lean statement mismatch, not an assertion that the paper is wrong. -/
theorem old_primorial_zero_impossible :
    ¬ ∃ q : ℕ, q > 0 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ q ↔ (p : ℝ) < 0 ∧ p ≠ 0) := by
  rintro ⟨q, _, hq⟩
  have hzero := (hq 0).mp (fun hp => (Nat.not_prime_zero hp).elim)
  norm_num at hzero

/-- LEAF. P0050 pages 4 and 5, Gallagher Theorem 7 and the primorial construction.
The exceptional prime is omitted from q. Mertens gives q over phi q of log log size.
Choose x a fixed sufficiently large power of q so the character estimate applies.
The window estimate is weakened to one half of its main term. -/
theorem primorial_progression_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ x q : ℕ,
      B ≤ x ∧ 2 ≤ x ∧ 0 < q ∧ q ≤ x ∧
      c * Real.log (Real.log (4 * (x : ℝ))) ≤ (q : ℝ) / Nat.totient q ∧
      ∀ a : ℕ, a < q → Nat.Coprime a q →
        (x : ℝ) / (2 * Nat.totient q) ≤ progressionMass x q a := by
  sorry

/-- LEAF. P0050 page 5, the pair count and averaging displays following S.
Pairs in complementary coprime residue classes sum to a multiple of q.
There are at most a constant times x over q such multiples in the pair window.
The constant sixteen leaves room for all integer endpoint terms. -/
theorem progression_pair_average (x q : ℕ) (hx : 2 ≤ x) (hq : 0 < q) (hqx : q ≤ x)
    (hAP : ∀ a : ℕ, a < q → Nat.Coprime a q →
      (x : ℝ) / (2 * Nat.totient q) ≤ progressionMass x q a) :
    ∃ N : ℕ, 2 * x < N ∧ N ≤ 4 * x ∧
      (x : ℝ) * q / (16 * Nat.totient q) ≤ G N := by
  classical
  have ht : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let S := (range q).filter (fun a => Nat.Coprime a q)
  let W : ℕ → Finset ℕ := fun a => (Ioc x (2 * x)).filter (fun n => n % q = a)
  let RPM : ℝ := ∑ a ∈ S, progressionMass x q a * progressionMass x q ((q - a) % q)
  let PW : Finset ℕ := (Ioc (2 * x) (4 * x)).filter (fun n => q ∣ n)
  have hc : S.card = Nat.totient q := by
    simp only [S, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hPW_card : PW.card ≤ 4 * x / q := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro n hn
    dsimp [PW] at hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    have hb := mem_Ioc.mp hn'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb.2⟩, hd⟩
  have hlow : (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) ≤ RPM := by
    have hp : ∀ a ∈ S, ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 ≤
        progressionMass x q a * progressionMass x q ((q - a) % q) := by
      intro a ha
      obtain ⟨haq, hac⟩ := mem_filter.mp ha
      have hal : a < q := mem_range.mp haq
      have hcomp : Nat.Coprime ((q - a) % q) q := by
        rw [ZMod.coprime_mod_iff_coprime]
        exact (Nat.coprime_self_sub_left hal.le).mpr hac
      have h1 := hAP a hal hac
      have h2 := hAP ((q - a) % q) (Nat.mod_lt _ hq) hcomp
      calc ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 =
          ((x : ℝ) / (2 * (Nat.totient q : ℝ))) *
            ((x : ℝ) / (2 * (Nat.totient q : ℝ))) := by ring
        _ ≤ progressionMass x q a * progressionMass x q ((q - a) % q) :=
          mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    have hs := sum_le_sum hp
    rw [sum_const, nsmul_eq_mul, hc] at hs
    have he : (Nat.totient q : ℝ) * ((x : ℝ) / (2 * (Nat.totient q : ℝ))) ^ 2 =
        (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by
      field_simp [ht.ne']; ring
    rw [he] at hs
    simpa [RPM] using hs
  have hconv : RPM ≤ ∑ n ∈ PW, G n := by
    classical
    let src := S.sigma (fun a => (W a).product (W ((q - a) % q)))
    let dst := PW.sigma (fun n => antidiagonal n)
    let e : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
      fun z => ⟨z.2.1 + z.2.2, z.2⟩
    have hr (z : Σ _ : ℕ, ℕ × ℕ) (hz : z ∈ src) : z.2.1 % q = z.1 := by
      dsimp [src] at hz
      have hp := (mem_sigma.mp hz).2
      exact (mem_filter.mp (mem_product.mp hp).1).2
    have hinj : Set.InjOn e src := by
      intro z hz w hw he
      have hp : z.2 = w.2 := by
        simpa only [e] using (congrArg (fun t : Σ _ : ℕ, ℕ × ℕ => t.2) he)
      have ha : z.1 = w.1 := by rw [← hr z hz, ← hr w hw, hp]
      exact Sigma.ext ha (heq_of_eq hp)
    have hmap (z : Σ _ : ℕ, ℕ × ℕ) (hz : z ∈ src) : e z ∈ dst := by
      dsimp [src] at hz
      obtain ⟨hs, hp⟩ := mem_sigma.mp hz
      obtain ⟨hn, hm⟩ := mem_product.mp hp
      obtain ⟨hnw, hnr⟩ := mem_filter.mp hn
      obtain ⟨hmw, hmr⟩ := mem_filter.mp hm
      have hal : z.1 < q := mem_range.mp (mem_filter.mp hs).1
      have hnwin := mem_Ioc.mp hnw
      have hmwin := mem_Ioc.mp hmw
      have hdiv : q ∣ z.2.1 + z.2.2 := by
        apply Nat.dvd_of_mod_eq_zero
        calc (z.2.1 + z.2.2) % q = (z.2.1 % q + z.2.2 % q) % q := Nat.add_mod _ _ _
          _ = (z.1 + (q - z.1) % q) % q := by rw [hnr, hmr]
          _ = (z.1 + (q - z.1)) % q := by
            rw [Nat.add_mod z.1 (q - z.1) q, Nat.mod_eq_of_lt hal]
          _ = 0 := by rw [Nat.add_sub_of_le hal.le, Nat.mod_self]
      apply mem_sigma.mpr
      constructor
      · dsimp [dst, PW, e]
        apply mem_filter.mpr
        exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hdiv⟩
      · exact mem_antidiagonal.mpr rfl
    have hs : (∑ z ∈ src, (Λ z.2.1 : ℝ) * Λ z.2.2) ≤
        ∑ z ∈ dst, (Λ z.2.1 : ℝ) * Λ z.2.2 := by
      apply sum_le_sum_of_injOn e hinj
      · intro j hj
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
        exact hmap z hz
      · intro z _
        exact le_rfl
      · intro z _ _
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
    have hsrc : RPM = ∑ z ∈ src, (Λ z.2.1 : ℝ) * Λ z.2.2 := by
      simp only [RPM, src, S, W, sum_sigma, progressionMass]
      apply sum_congr rfl
      intro a ha
      simp only [Finset.product_eq_sprod]
      rw [sum_product]
      rw [sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [mul_sum]
    have hdst : (∑ z ∈ dst, (Λ z.2.1 : ℝ) * Λ z.2.2) = ∑ n ∈ PW, G n := by
      simp only [dst, sum_sigma, G]
    rw [← hsrc, hdst] at hs
    exact hs
  have hsumlow : (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) ≤ ∑ n ∈ PW, G n :=
    hlow.trans hconv
  have hne : PW.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hsumlow
    have hp : (0 : ℝ) < (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by positivity
    linarith
  have hex : ∃ N ∈ PW, (x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ)) ≤ G N := by
    by_contra! hn
    obtain ⟨n, hnmem⟩ := hne
    have hs := sum_lt_sum (fun n hnmem => (hn n hnmem).le)
      ⟨n, hnmem, hn n hnmem⟩
    rw [sum_const, nsmul_eq_mul] at hs
    have hcard_real : (PW.card : ℝ) ≤ 4 * (x : ℝ) / q := by
      have hmul : PW.card * q ≤ 4 * x :=
        (Nat.mul_le_mul_right q hPW_card).trans (Nat.div_mul_le_self _ _)
      apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
      exact_mod_cast hmul
    have hcard_mul := mul_le_mul_of_nonneg_right hcard_real
      (show 0 ≤ (x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ)) by positivity)
    have he : (4 * (x : ℝ) / q) * ((x : ℝ) * (q : ℝ) / (16 * (Nat.totient q : ℝ))) =
        (x : ℝ) ^ 2 / (4 * (Nat.totient q : ℝ)) := by
      field_simp [hq0.ne', ht.ne']; ring
    rw [he] at hcard_mul
    linarith
  obtain ⟨N, hN, hGN⟩ := hex
  have hN' := hN
  dsimp [PW] at hN'
  have hwin := mem_Ioc.mp (mem_filter.mp hN').1
  exact ⟨N, hwin.1, hwin.2, hGN⟩

/-- The exact large_G statement follows from the progression supply and finite averaging.
CONDITIONAL ON primorial_progression_supply and progression_pair_average. -/
theorem large_G_assembled : ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    c * N * Real.log (Real.log N) ≤ G N := by
  obtain ⟨c, hc, hs⟩ := primorial_progression_supply
  refine ⟨c / 64, by positivity, ?_⟩
  intro B
  obtain ⟨x, q, hBx, hx, hq, hqx, hratio, hAP⟩ := hs B
  obtain ⟨N, hNlo, hNhi, hGN⟩ := progression_pair_average x q hx hq hqx hAP
  refine ⟨N, by omega, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNx : (N : ℝ) ≤ 4 * x := by exact_mod_cast hNhi
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogs : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (4 * (x : ℝ))) :=
    Real.log_le_log hlogN (Real.log_le_log hNpos hNx)
  have hratioN : c * Real.log (Real.log (N : ℝ)) ≤ (q : ℝ) / Nat.totient q :=
    (mul_le_mul_of_nonneg_left hlogs hc.le).trans hratio
  have hR : 0 ≤ (q : ℝ) / Nat.totient q := by positivity
  calc c / 64 * N * Real.log (Real.log N) =
        (N : ℝ) * (c * Real.log (Real.log N)) / 64 := by ring
    _ ≤ (N : ℝ) * ((q : ℝ) / Nat.totient q) / 64 := by gcongr
    _ ≤ (4 * (x : ℝ)) * ((q : ℝ) / Nat.totient q) / 64 := by gcongr
    _ = (x : ℝ) * q / (16 * Nat.totient q) := by ring
    _ ≤ G N := hGN

example : type_of% BSPDecomp82.large_G = type_of% large_G_assembled := rfl

end LeanLab.GoldbachAverage.Decomp287c
