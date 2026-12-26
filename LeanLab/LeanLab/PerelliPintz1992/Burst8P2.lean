/- P0070. A. Perelli and J. Pintz, On the exceptional set for the 2k-twin primes problem, Compositio Math. 82, 1992, pp. 355 to 372.
ROUTE BURST session 8, part 2, 2026-11-12. The Section 4 leaf `Burst4Split.major_arcs_estimate6`
split further along pp. 359 to 362:
* `siegel_walfisz_uniform`, proved from PNTPort, display 16, p. 361: the Siegel and Walfisz theorem, Davenport, Multiplicative Number Theory, Ch. 22, eqs 2 and 3, in residue class form.
* `shiu_d2`, LEAF, CITED: Theorem 2 of reference 12, P. Shiu, J. reine angew. Math. 313, 1980, as used on p. 362 for the first term of display 20.
* PROVED here: the window form of the Siegel and Walfisz input `hAP_of_SW`, the bound
  `R ≪ N L^{-D}` of display 18 from `Decomp1519.R_bound`, the bound on `E19`, that is
  `R₁ + R₂ + R₃` of display 12, the Shiu sum over the block, the overhang `N < 2k ≤ N + 2H`
  of the wide range, `overhang_estimate6`, through `T_orth_high`, `arc_integral_bound_high`, `eq19_high` and `S2k_le_divisors`, and the asymptotic assembly `estimate6Wide_of_split` of
  `Estimate6Wide` from `Decomp1519.estimate6_explicit`. So display 6 is CONDITIONAL ON
  the cited Shiu theorem only.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/ import LeanLab.PerelliPintz1992.Burst4Split
import LeanLab.PerelliPintz1992.Decomp544b
import LeanLab.PerelliPintz1992.Decomp1519
import LeanLab.VanDerCorput1939.Totient
import LeanLab.PerelliPintz1992.DivisorBound
import LeanLab.PNTSieve.SelbergBounds
import LeanLab.PNTSieve.MertensUpper
namespace LeanLab.PerelliPintz1992.Burst8P2
open Real ArithmeticFunction MeasureTheory Set Filter Topology
open LeanLab.PerelliPintz1992 LeanLab.PerelliPintz1992.Decomp1519
noncomputable section
/-! ### Cited inputs -/
/-- `ψ(x; q, b) = Σ_{n ≤ x, n ≡ b mod q} Λ(n)`, for a residue `b < q`. -/
def psiAP (x q b : ℕ) : ℝ := ∑ n ∈ Finset.Ioc 0 x, if n % q = b then Λ n else 0
/-- Display 16, p. 361, the Siegel and Walfisz theorem, Davenport, Multiplicative Number
Theory, Ch. 22, eqs 2 and 3: for every `D, A' > 0`, `ψ(x; q, b) = x/φ(q) + O(x exp(-c √log x))` uniformly for `q ≤ (log x)^D`, `(b, q) = 1`.
Read here in the standard uniform form `|ψ(x; q, b) - x/φ(q)| ≤ C Y (log Y)^{-A'}` for every
`x ≤ Y` and `q ≤ (log Y)^D`: the proof uses the existing PNTPort theorem and an elementary uniform cutoff conversion.
The small cutoff branch uses the finite bound psi at most x log Y. -/
theorem siegel_walfisz_uniform : ∀ D A' : ℝ, 0 < D → 0 < A' → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 2 ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L Y ^ D → ∀ b : ℕ, b < q → Nat.Coprime b q → ∀ x : ℕ, x ≤ Y →
        |psiAP x q b - x / (Nat.totient q : ℝ)| ≤ C * Y / L Y ^ A' := by
  intro D A hD hA; obtain ⟨C, hC, hbound⟩ := Decomp544b.siegel_walfisz_uniform D A hD hA; refine ⟨C, hC, ?_⟩
  intro Y hY q hq hqY b hb hcop x hx; have heq : psiAP x q b = LeanLab.HeathBrown1985.psi x q b := by
    classical
    unfold psiAP LeanLab.HeathBrown1985.psi; simp only [Nat.floor_natCast, Nat.mod_eq_of_lt hb, Finset.sum_filter]; apply Finset.sum_congr
    · ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    · intro n hn; rfl
  rw [heq]; exact hbound Y hY q hq hqY b hb hcop x hx
/-! ### Helpers for the proof of shiu_d2 -/
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.omega Classical
set_option maxHeartbeats 8000000
private lemma dvd_card_sq_mul_z8w3q {m n : ℕ} (h : m.Coprime n) :
    (((m * n).divisors.card : ℝ)) ^ 2 = (((m.divisors.card : ℝ)) ^ 2) * (((n.divisors.card : ℝ)) ^ 2) := by
  rw [Nat.Coprime.card_divisors_mul h]; push_cast; ring
private lemma dvd_card_sq_prime_pow_le_z8w3q {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (((p ^ e).divisors.card : ℝ)) ^ 2 ≤ (4 : ℝ) ^ e := by
  have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
  rw [hcard]; have h2 : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
    intro e; induction e with
    | zero => norm_num
    | succ e ih =>
      rw [pow_succ]; have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e; push_cast
      calc (e : ℝ) + 1 + 1 ≤ 2 * ((e : ℝ) + 1) := by linarith
        _ ≤ 2 * (2 : ℝ) ^ e := by gcongr
        _ = (2 : ℝ) ^ e * 2 := by ring
  calc ((e : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ e) ^ 2 := pow_le_pow_left₀ (by positivity) (h2 e) 2
    _ = (4 : ℝ) ^ e := by
      rw [← pow_mul]; have : e * 2 = 2 * e := by ring
      rw [this, pow_mul]; norm_num
private lemma exists_dvd_card_sq_le_rpow_z8w3q :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → (((n.divisors.card : ℝ)) ^ 2) ≤ K * (n : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := LeanLab.PerelliPintz1992.Section6.divisors_card_le_rpow (1 / 2000 : ℝ) (by norm_num); refine ⟨K ^ 2, by positivity, fun n hn => ?_⟩
  have h1 := hb n (by omega); have h1sq : (((n.divisors.card : ℝ)) ^ 2) ≤ (K * (n : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  calc (((n.divisors.card : ℝ)) ^ 2) ≤ (K * (n : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := h1sq
    _ = K ^ 2 * ((n : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := by ring
    _ = K ^ 2 * (n : ℝ) ^ (1 / 1000 : ℝ) := by congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
private lemma card_divisors_mul_le_aux_z8w3q (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le
private lemma divisor_pow_succ_le_aux_z8w3q (r n : ℕ) :
    (n.divisors.card : ℝ) ^ (r + 1) ≤ ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro d hd; have hdn := Nat.dvd_of_mem_divisors hd; have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := card_divisors_mul_le_aux_z8w3q d (n / d)
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by exact_mod_cast hτ
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r
private lemma divisor_harmonic_recurrence_aux_z8w3q (r M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors); let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M); let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2); have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by intro p hp; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he; have hd : p.2 = q.2 := congrArg Prod.fst he; have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he; have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1; have hd := (Finset.mem_sigma.mp hp).2; have hqpos : 1 ≤ p.1 / p.2 := by apply Nat.one_le_iff_ne_zero.mpr; intro he; have hh := hmul p hp; rw [he, mul_zero] at hh; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩, Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤ ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp; dsimp only [e]; rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn; positivity
  calc
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n)
        ≤ ∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
      apply Finset.sum_le_sum; intro n hn; exact div_le_div_of_nonneg_right (divisor_pow_succ_le_aux_z8w3q r n) (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by simp_rw [Finset.sum_div]; exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
private lemma divisor_harmonic_base_z8w3q (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 0 / n) ≤ (1 + Real.log M) ^ (2 ^ 0) := by
  simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log M
private lemma divisor_harmonic_log_bound_z8w3q (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ≤ (1 + Real.log M) ^ 4 := by
  have h1 := divisor_harmonic_recurrence_aux_z8w3q 1 M; have h0 := divisor_harmonic_base_z8w3q M; have hsq : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n) ≤ (1 + Real.log M) ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n)
        ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 0 / n) ^ 2 := by simpa using divisor_harmonic_recurrence_aux_z8w3q 0 M
      _ ≤ ((1 + Real.log M) ^ 1) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          simpa using h0
      _ = (1 + Real.log M) ^ 2 := by ring
  calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n)
      ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 1 / n) ^ 2 := by simpa using h1
    _ ≤ ((1 + Real.log M) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
    _ = (1 + Real.log M) ^ 4 := by ring
private lemma primeCounting_le_self_z8w3q (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]; have h : n.primesLE ⊆ Finset.Icc 1 n := by intro p hp; exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩
  exact (Finset.card_le_card h).trans (by simp)
private lemma primeCounting_le_const_z8w3q :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (Nat.primeCounting n : ℝ) ≤ C * (n : ℝ) / Real.log n := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos; rw [Filter.eventually_atTop] at hev; obtain ⟨X, hX⟩ := hev; let X' : ℝ := max X 2; let C : ℝ := max (Real.log 4 + 1) (Real.log X') + 1; refine ⟨C, by
    have h0 : 0 ≤ max (Real.log 4 + 1) (Real.log X') := le_trans (by positivity) (le_max_left _ _); linarith, fun n hn => ?_⟩
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hcase : X' ≤ (n : ℝ)
  · have hXle : X ≤ (n : ℝ) := (le_max_left X 2).trans hcase
    have h1 := hX (n : ℝ) hXle; rw [Nat.floor_natCast] at h1
    calc (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log n := h1
      _ ≤ C * (n : ℝ) / Real.log n := by gcongr; linarith [le_max_left (Real.log 4 + 1) (Real.log X')]
  · have hlt : (n : ℝ) < X' := by linarith
    have hloglt : Real.log n ≤ Real.log X' := Real.log_le_log (by positivity) hlt.le; have hpin : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by exact_mod_cast primeCounting_le_self_z8w3q n
    have hlogC : Real.log X' ≤ C := by have : Real.log X' ≤ max (Real.log 4 + 1) (Real.log X') := le_max_right _ _; linarith
    have hmul : (Nat.primeCounting n : ℝ) * Real.log n ≤ C * (n : ℝ) := by
      calc (Nat.primeCounting n : ℝ) * Real.log n ≤ (n : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hpin hlogpos.le
        _ ≤ (n : ℝ) * Real.log X' := mul_le_mul_of_nonneg_left hloglt (by positivity)
        _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_left hlogC (by positivity)
        _ = C * (n : ℝ) := by ring
    exact (le_div_iff₀ hlogpos).mpr hmul
private lemma prime_sum_dyadic_z8w3q (g B : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (hB : ∀ j, 0 ≤ B j)
    (hblock : ∀ j, ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, g p ≤ B j) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range (Nat.log2 N + 1), B j := by
  have key : ∀ K : ℕ, ∀ M : ℕ, 1 ≤ M → M ≤ 2 ^ K → ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range K, B j := by
    intro K; induction K with
    | zero =>
      intro M hM1 hMle; have hM : M = 1 := by omega
      subst M; have hfilter : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx; have hx1 : x = 1 := by omega
        subst x; exact hx.2.ne_one (by omega)
      rw [hfilter]; simp
    | succ K ih =>
      intro M hM1 hMle
      by_cases hsmall : M ≤ 2 ^ K
      · refine (ih M hM1 hsmall).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.le_succ K)) (fun _ _ _ => hB _)
      · have hbig : 2 ^ K < M := lt_of_not_ge hsmall
        have hdisj : Disjoint ((Finset.Icc 1 (2 ^ K)).filter Nat.Prime)
            ((Finset.Ioc (2 ^ K) M).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
        have hsplit : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, g p = (∑ p ∈ (Finset.Icc 1 (2 ^ K)).filter Nat.Prime, g p) + (∑ p ∈ (Finset.Ioc (2 ^ K) M).filter Nat.Prime, g p) := by
          rw [← Finset.sum_union hdisj]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ 2 ^ K
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, le_of_lt (lt_of_le_of_lt h2 hbig)⟩, hp⟩
            · have hle1 : 1 ≤ 2 ^ K := by
                have := pow_pos (by norm_num : 0 < 2) K; omega
              exact ⟨⟨by omega, h2⟩, hp⟩
        have hfirst : ∑ p ∈ (Finset.Icc 1 (2 ^ K)).filter Nat.Prime, g p ≤ ∑ j ∈ Finset.range K, B j := ih (2 ^ K) (by have := pow_pos (by norm_num : 0 < 2) K; omega) le_rfl; have hsecond : ∑ p ∈ (Finset.Ioc (2 ^ K) M).filter Nat.Prime, g p ≤ B K := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hblock K)
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.trans hMle⟩, hp.2⟩
          · intro p hp _; exact hg p (Finset.mem_filter.mp hp).2
        rw [hsplit, Finset.sum_range_succ]; linarith
  have hNK : N ≤ 2 ^ (Nat.log2 N + 1) := by have h := Nat.lt_pow_succ_log_self (b := 2) one_lt_two N; exact le_of_lt (by simpa [Nat.log2_eq_log_two] using h)
  exact key (Nat.log2 N + 1) N hN hNK
private lemma log2_add_one_le_z8w3q (N : ℕ) (hN : 2 ≤ N) :
    ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have hpow : 2 ^ Nat.log2 N ≤ N := by have := Nat.pow_log_le_self 2 (by omega : N ≠ 0); simpa [Nat.log2_eq_log_two] using this
  have hpowR : ((2 : ℝ) ^ Nat.log2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 N := by positivity
  have hlog := Real.log_le_log hpos hpowR; rw [Real.log_pow] at hlog; have hlogN2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN); have hdiv : (Nat.log2 N : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2pos]; simpa [mul_comm] using hlog
  have h1le : (1 : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2pos]; linarith
  have heq : (Real.log N / Real.log 2) + 1 ≤ (2 / Real.log 2) * Real.log N := by field_simp; nlinarith
  push_cast; linarith
private lemma list_prod_ge_pow_length_z8w3q (q : ℕ) (l : List ℕ) (hq : 2 ≤ q)
    (hl : ∀ p ∈ l, q ≤ p) : q ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : q ≤ a := hl a (by simp); have ht : ∀ p ∈ t, q ≤ p := fun p hp => hl p (by simp [hp]); have ih' := ih ht
    calc q ^ (t.length + 1) = q ^ t.length * q := pow_succ _ _
      _ ≤ t.prod * a := Nat.mul_le_mul ih' ha
      _ = a * t.prod := Nat.mul_comm _ _
      _ = (a :: t).prod := by simp
private lemma factorlist_prod_ge_pow_z8w3q {q n : ℕ} (hq : 2 ≤ q) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → q ≤ p) : q ^ n.primeFactorsList.length ≤ n := by
  have hmain := list_prod_ge_pow_length_z8w3q q n.primeFactorsList hq
    (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  simpa [Nat.prod_primeFactorsList hn] using hmain
private lemma not_dvd_quot_factor_z8w3q {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (he : e = n.factorization p) : ¬ p ∣ n / p ^ e := by
  intro hpm; subst he; have hpe : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl; have hfac := Nat.factorization_div hpe; have hqef : (p ^ n.factorization p).factorization = Finsupp.single p (n.factorization p) := hp.factorization_pow; have hquotpos : n / p ^ n.factorization p ≠ 0 := by intro h0; have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpe; have hmul := Nat.mul_div_cancel' hpe; rw [h0, mul_zero] at hmul; omega
  have hmfac : (n / p ^ n.factorization p).factorization p = 0 := by rw [hfac, hqef]; simp
  have hdvd := (hp.dvd_iff_one_le_factorization hquotpos).mp hpm; rw [hmfac] at hdvd; omega
private lemma coprime_prime_pow_quot_z8w3q {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (he : e = n.factorization p) : Nat.Coprime (p ^ e) (n / p ^ e) := by
  by_contra hnot; have hg1 : Nat.gcd (p ^ e) (n / p ^ e) ≠ 1 := by intro hg; exact hnot (Nat.coprime_iff_gcd_eq_one.mpr hg)
  obtain ⟨q, hqprime, hqg⟩ := Nat.exists_prime_and_dvd hg1; have hq1 : q ∣ p ^ e := hqg.trans (Nat.gcd_dvd_left _ _); have hq2 : q ∣ n / p ^ e := hqg.trans (Nat.gcd_dvd_right _ _); have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow hq1); subst hqp; exact not_dvd_quot_factor_z8w3q hp hn he hq2
private lemma card_divisors_sq_le_four_pow_length_z8w3q (n : ℕ) :
    (((n.divisors.card : ℝ)) ^ 2) ≤ (4 : ℝ) ^ n.primeFactorsList.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst n; norm_num [Nat.divisors_zero]
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst n; norm_num [Nat.divisors_one]
    · let p := Nat.minFac n
      have hpprime : p.Prime := Nat.minFac_prime (by omega); have hpdvd : p ∣ n := Nat.minFac_dvd n; have hn0' : n ≠ 0 := by omega
      let e := n.factorization p; have he1 : 1 ≤ e := hpprime.factorization_pos_of_dvd hn0' hpdvd; have hpe_dvd : p ^ e ∣ n := (hpprime.pow_dvd_iff_le_factorization hn0').mpr le_rfl; let m := n / p ^ e; have hmn : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd; have hqe_pos : 0 < p ^ e := pow_pos hpprime.pos e; have hmne : m ≠ 0 := by
        intro hm0; have : n = 0 := by rw [← hmn, hm0, mul_zero]
        omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hmne; have hqe2 : 2 ≤ p ^ e := by
        have hp2 : 2 ≤ p := hpprime.two_le
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hpprime.pos he1
      have hmltn : m < n := by
        have hcast : (((p ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
        have hqeR : (2 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hqe2
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have : (m : ℝ) < (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hcop : Nat.Coprime (p ^ e) m := coprime_prime_pow_quot_z8w3q hpprime hn0' rfl; have hlen : n.primeFactorsList.length = e + m.primeFactorsList.length := by
        have hperm := Nat.perm_primeFactorsList_mul (a := p ^ e) (b := m)
          (Nat.ne_of_gt hqe_pos) hmne
        rw [hmn] at hperm; have hlen_perm := hperm.length_eq; rw [List.length_append, hpprime.primeFactorsList_pow, List.length_replicate] at hlen_perm; exact hlen_perm
      have hfn : (((n.divisors.card : ℝ)) ^ 2) = ((((p ^ e).divisors.card : ℝ)) ^ 2) * (((m.divisors.card : ℝ)) ^ 2) := by rw [← hmn]; exact dvd_card_sq_mul_z8w3q hcop
      calc (((n.divisors.card : ℝ)) ^ 2)
          = ((((p ^ e).divisors.card : ℝ)) ^ 2) * (((m.divisors.card : ℝ)) ^ 2) := hfn
        _ ≤ (4 : ℝ) ^ e * (4 : ℝ) ^ m.primeFactorsList.length := mul_le_mul (dvd_card_sq_prime_pow_le_z8w3q hpprime e) (ih m hmltn) (by positivity) (by positivity)
        _ = (4 : ℝ) ^ (e + m.primeFactorsList.length) := (pow_add 4 e _).symm
        _ = (4 : ℝ) ^ n.primeFactorsList.length := by rw [hlen]
private lemma sum_prime_rpow_neg_third_le_z8w3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ C * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C0, hC01, hC0⟩ := primeCounting_le_const_z8w3q; have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); let Kc : ℝ := 2 * C0 / Real.log 2; have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨2 * Kc / Real.log 2, by positivity, fun N hN => ?_⟩
  have hblock : ∀ j : ℕ, ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := by
    intro j; have hle : ∀ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := by
      intro p hp; have hmem := Finset.mem_filter.mp hp; have hlt : (2 : ℕ) ^ j < p := (Finset.mem_Ioc.mp hmem.1).1; have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmem.2.ne_zero)
      have hpow : ((2 : ℝ) ^ j) < (p : ℝ) := by
        have hcast : ((2 ^ j : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hlt
        simpa using hcast
      have h1 : ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpow.le (by norm_num); exact inv_anti₀ (by positivity) h1
    have hsum := Finset.sum_le_sum hle; have hsum2 : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ = (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hneg : (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ = ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [Real.rpow_neg (by positivity)]
    have hcard : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) := by
      have h1 : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) := by
        rw [← Nat.primesLE_card_eq_primeCounting]; have hsub : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
            (2 ^ (j + 1)).primesLE := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.2, hp.2⟩
        exact_mod_cast Finset.card_le_card hsub
      refine h1.trans ?_
      have h2le : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hC0 (2 ^ (j + 1)) h2le
    calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ))⁻¹ := hsum
      _ = (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [hsum2, hneg]
      _ ≤ (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ))) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by
          have hlogge : Real.log 2 ≤ Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) := by
            apply Real.log_le_log (by norm_num); have h2le : (2 : ℕ) ≤ 2 ^ (j + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast h2le
          have ha : 0 ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
          have hden : C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log (((2 ^ (j + 1) : ℕ) : ℝ)) ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2 := div_le_div_of_nonneg_left ha hlog2pos hlogge; exact mul_le_mul_of_nonneg_right hden (by positivity)
      _ ≤ Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := by
          have hcast2 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by rw [Nat.cast_pow]; push_cast; rw [pow_succ]; ring
          have hcombine : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            calc (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)
                = ((2 : ℝ) ^ j) ^ (1 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ) := by rw [Real.rpow_one]
              _ = ((2 : ℝ) ^ j) ^ ((1 : ℝ) + -(1 / 3)) := by rw [Real.rpow_add hpos]
              _ = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by norm_num
          exact le_of_eq (by
            calc (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log 2) * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)
                = (2 * C0 / Real.log 2) * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 / 3) : ℝ)) := by rw [hcast2]; field_simp
              _ = Kc * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by rw [hcombine])
  have hsum := prime_sum_dyadic_z8w3q (fun p : ℕ => ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)
    (fun j : ℕ => Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ))) N (by omega)
    (fun p hp => by positivity) (fun j => by positivity) hblock
  set K := Nat.log2 N + 1 with hKdef; have hKbound : ∀ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) ≤ Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by
    intro j hj; have hjle : j ≤ Nat.log2 N := by rw [Finset.mem_range] at hj; omega
    have hpowle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Nat.log2 N) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjle; have hNle : (2 : ℝ) ^ (Nat.log2 N) ≤ (N : ℝ) := by
      have h2 := Nat.pow_log_le_self 2 (by omega : N ≠ 0); have h3 : 2 ^ Nat.log2 N ≤ N := by simpa [Nat.log2_eq_log_two] using h2
      have hcast : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
      simpa using hcast
    have h1 : ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ (Nat.log2 N)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpowle (by norm_num); have h2 : ((2 : ℝ) ^ (Nat.log2 N)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hNle (by norm_num); exact mul_le_mul_of_nonneg_left (h1.trans h2) hKc0
  have hsum2 : ∑ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) ≤ ∑ j ∈ Finset.range K, Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := Finset.sum_le_sum hKbound; have hsum3 : ∑ j ∈ Finset.range K, Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) = (K : ℝ) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hKle := log2_add_one_le_z8w3q N (by omega); have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hNK0 : (0 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
      ≤ ∑ j ∈ Finset.range K, Kc * (((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) := hsum
    _ ≤ (K : ℝ) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := hsum2.trans_eq hsum3
    _ ≤ ((2 / Real.log 2) * Real.log N) * Kc * ((N : ℝ) ^ (2 / 3 : ℝ)) := by have := mul_le_mul_of_nonneg_right hKle (by positivity : 0 ≤ Kc * ((N : ℝ) ^ (2 / 3 : ℝ))); nlinarith
    _ = (2 * Kc / Real.log 2) * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
private lemma exists_split_z8w3q :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (z : ℝ) (_hz : 1 ≤ z), z < (n : ℝ) → ∃ b d : ℕ, b * d = n ∧ 1 ≤ b ∧ 2 ≤ d ∧ (b : ℝ) ≤ z ∧ (Nat.minFac d).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ b → p < Nat.minFac d) ∧ z < (b : ℝ) * (((Nat.minFac d : ℕ) : ℝ) ^ d.factorization (Nat.minFac d)) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn z hz hzn; have hn1 : n ≠ 1 := by intro h1; subst n; push_cast at hzn; linarith
    have hn0 : n ≠ 0 := by omega
    have hn2 : 2 ≤ n := by omega
    let q := Nat.minFac n; have hqprime : q.Prime := Nat.minFac_prime hn1; have hqdvd : q ∣ n := Nat.minFac_dvd n; have hq2 : 2 ≤ q := hqprime.two_le; let e := n.factorization q; have he1 : 1 ≤ e := hqprime.factorization_pos_of_dvd hn0 hqdvd; have hqepow : q ^ e ∣ n := (hqprime.pow_dvd_iff_le_factorization hn0).mpr le_rfl; let m := n / q ^ e; have hmn : q ^ e * m = n := Nat.mul_div_cancel' hqepow; have hqe_pos : 0 < q ^ e := pow_pos hqprime.pos e; have hmne : m ≠ 0 := by
      intro hm0; have : n = 0 := by rw [← hmn, hm0, mul_zero]
      omega
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hmne; have hqnotm : ¬ q ∣ m := by
      intro hqm; have hfac := Nat.factorization_div hqepow; have hqe_fac : (q ^ e).factorization = Finsupp.single q e := hqprime.factorization_pow; have hmfac : m.factorization q = 0 := by rw [show m = n / q ^ e from rfl, hfac, hqe_fac]; simp [e]
      have hdvd := (hqprime.dvd_iff_one_le_factorization hmne).mp hqm; rw [hmfac] at hdvd; omega
    have hmgreater : ∀ p : ℕ, p.Prime → p ∣ m → q < p := by
      intro p hp hpm; have hpdvdn : p ∣ n := by rw [← hmn]; exact dvd_trans hpm ⟨q ^ e, by ring⟩
      have hle : q ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvdn; have hne : p ≠ q := by intro hpq; subst p; exact hqnotm hpm
      omega
    have hqe2 : 2 ≤ q ^ e := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega : 0 < q) he1
    have hmltn : m < n := by
      have hcast : (((q ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
      have hqeR : (2 : ℝ) ≤ ((q ^ e : ℕ) : ℝ) := by exact_mod_cast hqe2
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : (m : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast this
    by_cases hcase : ((q ^ e : ℕ) : ℝ) ≤ z
    · let t := z / ((q ^ e : ℕ) : ℝ)
      have hqeRpos : (0 : ℝ) < ((q ^ e : ℕ) : ℝ) := by exact_mod_cast hqe_pos
      have ht1 : 1 ≤ t := by simp only [t]; rw [le_div_iff₀ hqeRpos]; simpa using hcase
      have htn : t < (m : ℝ) := by
        have hcast : (((q ^ e : ℕ) : ℝ)) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
        have hzq : z < ((q ^ e : ℕ) : ℝ) * (m : ℝ) := by rw [hcast]; exact hzn
        simp only [t]; rw [div_lt_iff₀ hqeRpos, mul_comm]; exact hzq
      obtain ⟨b', d', hbd', hb'1, hd'2, hb'z, hq'prime, hq'gt, hcross'⟩ := ih m hmltn hm1 t ht1 htn; refine ⟨q ^ e * b', d', ?_, ?_, hd'2, ?_, hq'prime, ?_, ?_⟩
      · rw [mul_assoc, hbd']; exact hmn
      · exact Nat.succ_le_of_lt (Nat.mul_pos hqe_pos (by omega : 0 < b'))
      · have htq : t * ((q ^ e : ℕ) : ℝ) = z := by
          simp only [t]; field_simp
        have hmul := mul_le_mul_of_nonneg_right hb'z hqeRpos.le; rw [htq] at hmul; have hprod : ((q ^ e * b' : ℕ) : ℝ) = ((q ^ e : ℕ) : ℝ) * (b' : ℝ) := by push_cast; ring
        rw [hprod, mul_comm]; exact hmul
      · intro p hp hpb
        have hdvds := hp.dvd_mul.mp hpb; rcases hdvds with hpqe | hpb'
        · have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hpqe
          have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpdvdq; subst p; have hq'dvdm : Nat.minFac d' ∣ m := by have hd'dvd : d' ∣ m := ⟨b', by rw [mul_comm d' b']; exact hbd'.symm⟩; exact (Nat.minFac_dvd d').trans hd'dvd
          exact hmgreater (Nat.minFac d') hq'prime hq'dvdm
        · exact hq'gt p hp hpb'
      · have : t < ((b' : ℝ) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d'))) := hcross'
        have hlt := mul_lt_mul_of_pos_right this hqeRpos; have htz : t * ((q ^ e : ℕ) : ℝ) = z := by simp only [t]; field_simp
        rw [htz] at hlt; have hprod : ((q ^ e * b' : ℕ) : ℝ) = ((q ^ e : ℕ) : ℝ) * (b' : ℝ) := by push_cast; ring
        rw [hprod]
        calc z < ((b' : ℝ) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d'))) * ((q ^ e : ℕ) : ℝ) := hlt
          _ = (((q ^ e : ℕ) : ℝ) * (b' : ℝ)) * (((Nat.minFac d' : ℕ) : ℝ) ^ d'.factorization (Nat.minFac d')) := by ring
    · push Not at hcase
      refine ⟨1, n, by simp, by omega, hn2, by simpa using hz, by simpa [q] using hqprime, ?_, ?_⟩
      · intro p hp hpb; have hp1 : p = 1 := Nat.dvd_one.mp (by simpa using hpb); subst p; exact absurd rfl hp.ne_one
      · have hcrossn : z < ((q ^ e : ℕ) : ℝ) := hcase
        have hmin : Nat.minFac n = q := rfl; have hfac : n.factorization (Nat.minFac n) = e := by simp [q, e]
        rw [hmin, hfac]; simpa [q, e] using hcrossn
private lemma card_multiples_Ioc_z8w3q (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    ((Finset.Ioc A B).filter (fun n => d ∣ n)).card = B / d - A / d := by
  have hIoc : Finset.Ioc A B = Finset.Ioc 0 B \ Finset.Ioc 0 A := by ext n; simp only [Finset.mem_Ioc, Finset.mem_sdiff]; omega
  have hsubset : ((Finset.Ioc 0 A).filter (fun n => d ∣ n)) ⊆
      ((Finset.Ioc 0 B).filter (fun n => d ∣ n)) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢; exact ⟨⟨hn.1.1, hn.1.2.trans hAB⟩, hn.2⟩
  have hset : ((Finset.Ioc 0 B) \ Finset.Ioc 0 A).filter (fun n => d ∣ n) = ((Finset.Ioc 0 B).filter (fun n => d ∣ n)) \
        ((Finset.Ioc 0 A).filter (fun n => d ∣ n)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hIoc, hset]; have hcard : (((Finset.Ioc 0 B).filter (fun n => d ∣ n)) \
      ((Finset.Ioc 0 A).filter (fun n => d ∣ n))).card = ((Finset.Ioc 0 B).filter (fun n => d ∣ n)).card - ((Finset.Ioc 0 A).filter (fun n => d ∣ n)).card := Finset.card_sdiff_of_subset hsubset
  have hmul : ∀ M : ℕ, ((Finset.Ioc 0 M).filter (fun n => d ∣ n)).card = M / d := by
    intro M; rw [← Nat.card_multiples' M d]; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]; constructor
    · rintro ⟨⟨h1, h2⟩, hdiv⟩
      exact ⟨by omega, by omega, hdiv⟩
    · rintro ⟨hlt, hne, hdiv⟩
      exact ⟨⟨Nat.pos_of_ne_zero hne, Nat.lt_succ_iff.mp hlt⟩, hdiv⟩
  rw [hcard, hmul B, hmul A]
private lemma abs_multiples_sub_div_le_one_z8w3q (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |((B / d - A / d : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqB0 : (0 : ℝ) ≤ (B / d : ℕ) := Nat.cast_nonneg _; have hqA0 : (0 : ℝ) ≤ (A / d : ℕ) := Nat.cast_nonneg _; have hB_le : (B / d : ℕ) ≤ B := by exact Nat.div_le_self B d
  have hA_le : (A / d : ℕ) ≤ A := Nat.div_le_self A d
  -- bounds q ≤ X/d < q+1 for numerator X
  have hqB_upper : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self B d
  have hqA_upper : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self A d
  have hqB_lower : (B : ℝ) / (d : ℝ) < ((B / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]; have hBmod := Nat.mod_lt B hd; have hBeq : d * (B / d) + B % d = B := Nat.div_add_mod B d; have hlt : B < ((B / d : ℕ) + 1) * d := by
      calc B = d * (B / d) + B % d := hBeq.symm
        _ < d * (B / d) + d := Nat.add_lt_add_left hBmod _
        _ = ((B / d : ℕ) + 1) * d := by ring
    have hltR : (B : ℝ) < (((B / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have hcast : (B : ℝ) < (((B / d : ℕ) + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
      simpa using hcast
    exact hltR
  have hqA_lower : (A : ℝ) / (d : ℝ) < ((A / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]; have hAmod := Nat.mod_lt A hd; have hAeq : d * (A / d) + A % d = A := Nat.div_add_mod A d; have hlt : A < ((A / d : ℕ) + 1) * d := by
      calc A = d * (A / d) + A % d := hAeq.symm
        _ < d * (A / d) + d := Nat.add_lt_add_left hAmod _
        _ = ((A / d : ℕ) + 1) * d := by ring
    have hltR : (A : ℝ) < (((A / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have hcast : (A : ℝ) < (((A / d : ℕ) + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
      simpa using hcast
    exact hltR
  have hsubcast : ((B / d - A / d : ℕ) : ℝ) = (B / d : ℕ) - (A / d : ℕ) := by rw [Nat.cast_sub (Nat.div_le_div_right hAB)]
  have hBAcast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := by rw [Nat.cast_sub hAB]
  rw [hsubcast, hBAcast]; have hdiff : ((B : ℝ) - (A : ℝ)) / (d : ℝ) = ((B : ℝ) / (d : ℝ)) - ((A : ℝ) / (d : ℝ)) := by field_simp
  rw [hdiff]; have h1 : -1 < (B / d : ℕ) - (B : ℝ) / (d : ℝ) := by linarith
  have h2 : (B / d : ℕ) - (B : ℝ) / (d : ℝ) ≤ 0 := by linarith
  have h3 : -1 < (A / d : ℕ) - (A : ℝ) / (d : ℝ) := by linarith
  have h4 : (A / d : ℕ) - (A : ℝ) / (d : ℝ) ≤ 0 := by linarith
  have hrewrite : ((B / d : ℕ) - (A / d : ℕ)) - ((B : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ)) = (((B / d : ℕ) : ℝ) - (B : ℝ) / (d : ℝ)) - (((A / d : ℕ) : ℝ) - (A : ℝ) / (d : ℝ)) := by ring
  rw [hrewrite]; rw [abs_le]; constructor <;> linarith
private lemma rough_count_le_z8w3q (A B : ℕ) (hAB : A ≤ B) {U : ℝ} (hU : 2 ≤ U) :
    (((Finset.Ioc A B).filter (fun n => ∀ p : ℕ, p.Prime → p ≤ U → ¬ p ∣ n)).card : ℝ) ≤ 2 * ((B - A : ℕ) : ℝ) / Real.log U + U * (1 + Real.log U) ^ 3 := by
  classical
  let s : SelbergSieve := {
    support := Finset.Ioc A B
    prodPrimes := primorial (Nat.floor U)
    prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.primorial_squarefree _
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := ((Finset.Ioc A B).card : ℝ)
    nu := ((ζ : ArithmeticFunction ℝ)).pdiv ArithmeticFunction.id
    nu_mult := by arith_mult
    nu_pos_of_prime := fun p hp _ => by
      have hnu : ((ζ : ArithmeticFunction ℝ)).pdiv ArithmeticFunction.id p = 1 / (p : ℝ) := by simp [ArithmeticFunction.pdiv_apply, hp.ne_zero]
      rw [hnu]; exact one_div_pos.mpr (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp _ => by simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one, ArithmeticFunction.id_apply, one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    level := U
    one_le_level := by linarith
  }
  have hnu : s.nu = ((ζ : ArithmeticFunction ℝ)).pdiv .id := rfl; have hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes := by intro p hp hple; rw [show s.prodPrimes = primorial (Nat.floor U) from rfl]; rw [LeanLab.PNTSieve.Sieve.prime_dvd_primorial_iff (Nat.floor U) p hp]; exact Nat.le_floor (by exact_mod_cast hple)
  have hS := LeanLab.PNTSieve.Sieve.boundingSum_ge_log s hnu hP; have hlogU : 0 < Real.log U := Real.log_pos (by linarith); have hsifted := LeanLab.PNTSieve.Sieve.siftedSum_eq s (fun i hi => rfl) U (by linarith) rfl; have hbound := LeanLab.PNTSieve.SelbergSieve.selberg_bound_simple s; have hrem : ∀ d > 0, |BoundingSieve.rem (s := s.toBoundingSieve) d| ≤ 1 := by
    intro d hd; have hmult : BoundingSieve.multSum (s := s.toBoundingSieve) d = ((((Finset.Ioc A B).filter (fun n => d ∣ n)).card : ℕ) : ℝ) := by simp only [BoundingSieve.multSum, s, BoundingSieve.support, BoundingSieve.weights]; rw [← Finset.sum_filter]; simp
    have hnu_d : s.nu d = 1 / (d : ℝ) := by simp [s, ArithmeticFunction.pdiv_apply, hd.ne']
    have htot : s.totalMass = ((Finset.Ioc A B).card : ℝ) := rfl; have hcardIoc : (Finset.Ioc A B).card = B - A := by simp
    have hcard : (Finset.Ioc A B).card = B - A := by simp
    have hcardmul : (((Finset.Ioc A B).filter (fun n => d ∣ n)).card : ℕ) = B / d - A / d := card_multiples_Ioc_z8w3q A B d hAB hd; rw [BoundingSieve.rem, hmult, hnu_d, htot, hcardIoc, hcardmul]
    -- goal: |↑(B/d - A/d) - 1/d * ↑(B - A)| ≤ 1
    have hrewrite : (1 / (d : ℝ)) * ((B - A : ℕ) : ℝ) = ((B - A : ℕ) : ℝ) / (d : ℝ) := by ring
    rw [hrewrite]; exact abs_multiples_sub_div_le_one_z8w3q A B d hAB hd
  have herr := LeanLab.PNTSieve.Sieve.rem_sum_le_of_const s 1 hrem; have hSpos : 0 < LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum_pos s; have hmain : s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ 2 * ((Finset.Ioc A B).card : ℝ) / Real.log U := by
    have hSge : Real.log U / 2 ≤ LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := hS; have hnonneg : 0 ≤ s.totalMass := by positivity
    have h1 : s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤ s.totalMass / (Real.log U / 2) := by apply div_le_div_of_nonneg_left hnonneg (by positivity) hSge
    have h2 : s.totalMass / (Real.log U / 2) = 2 * ((Finset.Ioc A B).card : ℝ) / Real.log U := by rw [show s.totalMass = ((Finset.Ioc A B).card : ℝ) from rfl]; field_simp
    linarith
  have hsum := hbound.trans (add_le_add_right herr _)
  -- hsum : siftedSum ≤ X/S + U*(1+log U)^3
  have hsift_eq : BoundingSieve.siftedSum (s := s.toBoundingSieve) = (((Finset.Ioc A B).filter
        (fun n => ∀ p : ℕ, p.Prime → p ≤ U → ¬ p ∣ n)).card : ℝ) := by
    rw [hsifted]
  rw [← hsift_eq]; refine hsum.trans ?_
  have hcardIoc : ((Finset.Ioc A B).card : ℝ) = ((B - A : ℕ) : ℝ) := by simp
  rw [hcardIoc] at hmain; linarith
private lemma sum_subset_smooth_le_tsum_z8w3q (Ns : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n : ℕ, n ∈ Ns.smoothNumbers → 0 ≤ f n)
    (hsum : Summable (fun m : Ns.smoothNumbers => f m.1))
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ Ns.smoothNumbers) :
    ∑ n ∈ S, f n ≤ ∑' m : Ns.smoothNumbers, f m.1 := by
  classical
  let e : {x // x ∈ S} → Ns.smoothNumbers := fun x => ⟨x.1, hS x.1 x.2⟩; have hsumT : ∑ n ∈ S, f n = ∑ y ∈ S.attach.image e, f y.1 := by rw [← Finset.sum_attach S (fun n => f n)]; rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext (congrArg (fun z : Ns.smoothNumbers => z.1) h)
  rw [hsumT]; exact hsum.sum_le_tsum (S.attach.image e) (fun y _ => hf0 y.1 y.2)
private lemma tsum_sq_add_two_mul_add_one_z8w3q {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' e : ℕ, ((e : ℝ) + 1) ^ 2 * q ^ e = (1 + q) / (1 - q) ^ 3 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hA := hasSum_sq_mul_geometric_of_norm_lt_one hnorm; have hB := hasSum_coe_mul_geometric_of_norm_lt_one hnorm; have hC := hasSum_geometric_of_norm_lt_one hnorm; have hcomb : HasSum (fun e : ℕ => (e : ℝ) ^ 2 * q ^ e + 2 * ((e : ℝ) * q ^ e) + q ^ e)
      (q * (1 + q) / (1 - q) ^ 3 + 2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹) := by
    exact ((hA.add (hB.mul_left 2)).add hC)
  have hfun : (fun e : ℕ => (e : ℝ) ^ 2 * q ^ e + 2 * ((e : ℝ) * q ^ e) + q ^ e) = (fun e : ℕ => ((e : ℝ) + 1) ^ 2 * q ^ e) := by funext e; ring
  have hval : q * (1 + q) / (1 - q) ^ 3 + 2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹ = (1 + q) / (1 - q) ^ 3 := by
    have hne : (1 - q) ≠ 0 := by linarith
    field_simp; ring
  rw [hfun, hval] at hcomb; exact hcomb.tsum_eq
private lemma log_factor_le_z8w3q {q : ℝ} (hq0 : 0 ≤ q) (hq34 : q ≤ 3 / 4) :
    Real.log ((1 + q) / (1 - q) ^ 3) ≤ 4 * q + 2000 * q ^ 2 := by
  have hqlt1 : q < 1 := by linarith
  have hdenpos : 0 < (1 - q) ^ 3 := by
    have : 0 < 1 - q := by linarith
    positivity
  have hxpos : 0 < (1 + q) / (1 - q) ^ 3 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hxpos
  by_cases hq14 : q ≤ 1 / 4
  · have hden_ge : (1 / 4 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num); linarith
    have hnum : (1 + q) / (1 - q) ^ 3 - 1 - 4 * q = (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3 := by field_simp; ring
    have hnum_le : 9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4 ≤ 9 * q ^ 2 := by
      have hq3 : 0 ≤ q ^ 3 := by positivity
      have hq4 : 0 ≤ q ^ 4 := by positivity
      have hle : 4 * q ^ 4 ≤ q ^ 3 := by
        have : 4 * q ≤ 1 := by linarith
        nlinarith [pow_nonneg hq0 3]
      nlinarith
    have hbound : (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3 ≤ 2000 * q ^ 2 := by
      calc (9 * q ^ 2 - 11 * q ^ 3 + 4 * q ^ 4) / (1 - q) ^ 3
          ≤ (9 * q ^ 2) / (1 - q) ^ 3 := div_le_div_of_nonneg_right hnum_le hdenpos.le
        _ ≤ (9 * q ^ 2) / ((1 / 4 : ℝ) ^ 3) := by apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 576 * q ^ 2 := by norm_num; ring
        _ ≤ 2000 * q ^ 2 := by have hq2 : 0 ≤ q ^ 2 := sq_nonneg q; nlinarith
    nlinarith
  · push Not at hq14
    have hq16 : (1 / 16 : ℝ) ≤ q ^ 2 := by nlinarith
    have hden_ge : (1 / 4 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := by apply pow_le_pow_left₀ (by norm_num); linarith
    have hnum_le : 1 + q ≤ 7 / 4 := by linarith
    have hxle : (1 + q) / (1 - q) ^ 3 ≤ 112 := by
      calc (1 + q) / (1 - q) ^ 3 ≤ (7 / 4) / ((1 / 4 : ℝ) ^ 3) := by
            rw [div_le_div_iff₀ hdenpos (by positivity)]; nlinarith [hden_ge]
        _ = 112 := by norm_num
    nlinarith
private lemma rpow_quarter_log_error_bound_z8w3q (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ r * Real.log r / 40 + B := by
  let R0 : ℝ := (40 * C1 + 8) ^ 4; have hbase8 : 8 ≤ 40 * C1 + 8 := by linarith
  have hR0pos : 0 < R0 := by
    have : 0 < 40 * C1 + 8 := by linarith
    positivity
  have hlogR0 : 0 ≤ Real.log R0 := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ 40 * C1 + 8 := by linarith
      have : (1 : ℝ) ≤ R0 := by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 4; simpa [R0] using this
      linarith)
  refine ⟨C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ), by positivity, fun r hr => ?_⟩
  by_cases hlarge : R0 ≤ r
  · have hrpos : 0 < r := by linarith
    have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith); have hr14pos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hrpos _; have hR0le : 40 * C1 + 8 ≤ r ^ (3 / 4 : ℝ) := by
      have hp : (40 * C1 + 8) ^ (4 : ℕ) ≤ r ^ 3 := by
        have h0 : (0 : ℝ) ≤ 40 * C1 + 8 := by linarith
        have hb1 : (1 : ℝ) ≤ 40 * C1 + 8 := by linarith
        have hr0 : (40 * C1 + 8) ^ (4 : ℕ) ≤ r := by simpa [R0] using hlarge
        have hpow12 : (40 * C1 + 8) ^ (4 : ℕ) ≤ (40 * C1 + 8) ^ 12 := by
          calc (40 * C1 + 8) ^ (4 : ℕ) = (40 * C1 + 8) ^ 4 * 1 := by ring
            _ ≤ (40 * C1 + 8) ^ 4 * (40 * C1 + 8) ^ 8 := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact one_le_pow₀ hb1
            _ = (40 * C1 + 8) ^ 12 := by ring
        have h12 : (40 * C1 + 8) ^ 12 ≤ r ^ 3 := by
          calc (40 * C1 + 8) ^ 12 = ((40 * C1 + 8) ^ 4) ^ 3 := by ring
            _ ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr0 3
        exact hpow12.trans h12
      have h2 : ((40 * C1 + 8) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (r ^ 3) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num); have hlhs : ((40 * C1 + 8) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 40 * C1 + 8 := by rw [← Real.rpow_natCast (40 * C1 + 8) 4, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 40 * C1 + 8)]; norm_num
      have hrhs : (r ^ 3) ^ (1 / 4 : ℝ) = r ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hrpos.le]; norm_num
      rw [hlhs, hrhs] at h2; exact h2
    have hqC : C1 * r ^ (1 / 4 : ℝ) ≤ r / 40 := by
      have h1 : 40 * C1 ≤ r ^ (3 / 4 : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hr14pos.le; have hprod : r ^ (3 / 4 : ℝ) * r ^ (1 / 4 : ℝ) = r := by rw [← Real.rpow_add hrpos]; norm_num
      rw [hprod] at hmul; rw [show C1 * r ^ (1 / 4 : ℝ) = (40 * C1 * r ^ (1 / 4 : ℝ)) / 40 by ring]; exact div_le_div_of_nonneg_right hmul (by norm_num)
    calc C1 * Real.log r * r ^ (1 / 4 : ℝ) = (C1 * r ^ (1 / 4 : ℝ)) * Real.log r := by ring
      _ ≤ (r / 40) * Real.log r := mul_le_mul_of_nonneg_right hqC hlogr0
      _ = r * Real.log r / 40 := by ring
      _ ≤ r * Real.log r / 40 + C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by
          have hB0 : 0 ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by positivity
          linarith
  · push Not at hlarge
    have hrpos : 0 < r := by linarith
    have hlogr_le : Real.log r ≤ Real.log R0 := Real.log_le_log hrpos hlarge.le; have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith); have hr14_le : r ^ (1 / 4 : ℝ) ≤ R0 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hrpos.le hlarge.le (by norm_num); have hmul : C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by
      have h1 : C1 * Real.log r ≤ C1 * Real.log R0 := by nlinarith [hC1, hlogr_le, hlogr_nonneg]
      have h3 : 0 ≤ R0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR0pos.le _
      calc C1 * Real.log r * r ^ (1 / 4 : ℝ) ≤ C1 * Real.log R0 * r ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrpos.le _)
        _ ≤ C1 * Real.log R0 * R0 ^ (1 / 4 : ℝ) := by apply mul_le_mul_of_nonneg_left hr14_le; nlinarith [hC1, hlogr_le, hlogr_nonneg]
    have hrhs : 0 ≤ r * Real.log r / 40 := by positivity
    linarith
private lemma rpow_nat_pow_neg_z8w3q (p e : ℕ) (d : ℝ) (hp : 0 ≤ (p : ℝ)) :
    (((p ^ e : ℕ) : ℝ) ^ (-d)) = ((p : ℝ) ^ (-d)) ^ e := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp]; rw [show (e : ℝ) * (-d) = (-d) * (e : ℝ) by ring]; rw [Real.rpow_mul hp, Real.rpow_natCast]
private lemma rankin_smooth_sum_le_z8w3q :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ z : ℝ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log z / Real.log (Real.log z) → (∑ b ∈ (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
          (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ))), (((b.divisors.card : ℝ)) ^ 2) / (b : ℝ)) ≤ C0 * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
  obtain ⟨Berr, hBerr0, hBerr⟩ := rpow_quarter_log_error_bound_z8w3q 8 (by norm_num); let Csq : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹; have hCsq0 : 0 ≤ Csq := by apply tsum_nonneg; intro n; positivity
  have hsummable_sq : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2); let C0 := Real.exp (Berr + 2000 * Csq); have hC0pos : 0 < C0 := Real.exp_pos _; have hlogtop : Tendsto (fun z : ℝ => Real.log z) atTop atTop := Real.tendsto_log_atTop; have hloglogtop : Tendsto (fun z : ℝ => Real.log (Real.log z)) atTop atTop := hlogtop.comp hlogtop; have hev : ∀ᶠ z : ℝ in atTop, 2 ≤ z ∧ 256 ≤ Real.log z ∧ 1 ≤ Real.log (Real.log z) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hlogtop.eventually_ge_atTop 256, hloglogtop.eventually_ge_atTop 1] with z hz hlogz hloglogz
    exact ⟨hz, hlogz, hloglogz⟩
  refine ⟨C0, hC0pos, ?_⟩
  filter_upwards [hev] with z ⟨hz2, hlogz256, hloglogz1⟩
  intro r hr1 hrle; set s := Real.log (Real.log z) with hsdef; have hzpos : 0 < z := by linarith
  have hlogzpos : 0 < Real.log z := by linarith
  have hspos : 0 < s := by linarith
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr1); have hlogr_le_s : Real.log r ≤ s := by
    have hrle' : (r : ℝ) ≤ Real.log z / s := by simpa [s] using hrle
    have hvalpos : 0 < Real.log z / s := by positivity
    have : Real.log r ≤ Real.log (Real.log z / s) := by apply Real.log_le_log hrpos; exact hrle'
    have hcalc : Real.log (Real.log z / s) ≤ s := by rw [Real.log_div hlogzpos.ne' hspos.ne']; have : Real.log s ≥ 0 := Real.log_nonneg hloglogz1; linarith
    linarith
  have hrlogr_le : (r : ℝ) * Real.log r ≤ Real.log z := by
    have hrle' : (r : ℝ) ≤ Real.log z / s := by simpa [s] using hrle
    calc (r : ℝ) * Real.log r ≤ (Real.log z / s) * s := mul_le_mul hrle' hlogr_le_s hlogr_nonneg (by positivity)
      _ = Real.log z := by field_simp
  set δ := 1 - ((r : ℝ) * Real.log r) / (4 * Real.log z) with hδdef; have hδ_le1 : δ ≤ 1 := by
    rw [hδdef]; have hnonneg : 0 ≤ ((r : ℝ) * Real.log r) / (4 * Real.log z) := by positivity
    linarith
  have hδ_ge34 : 3 / 4 ≤ δ := by
    rw [hδdef]; have hdiv : ((r : ℝ) * Real.log r) / (4 * Real.log z) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hrlogr_le]
    linarith
  have hδpos : 0 < δ := by linarith
  set y := z ^ (1 / (r : ℝ)) with hydef; have hypos : 0 < y := by positivity
  set Ns := Nat.floor y + 1 with hNsdef; set S := (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
      (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ y) with hSdef
  let F : ℕ → ℝ := fun n => if n = 0 then 0 else (((n.divisors.card : ℝ)) ^ 2) / ((n : ℝ) ^ δ); have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst m
      have hn : n = 1 := by simpa [Nat.Coprime] using hcop
      subst n; simp [F]
    · by_cases hn : n = 0
      · subst n
        have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
        subst m; simp [F]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [F, hm, hn, hmn, ↓reduceIte]; rw [dvd_card_sq_mul_z8w3q hcop, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; field_simp
  have hFsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := by
    intro p hp; have hp0 : p ≠ 0 := hp.ne_zero; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    let q : ℝ := (p : ℝ) ^ (-δ); have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hqeq : q = ((p : ℝ) ^ δ)⁻¹ := by simp only [q]; rw [Real.rpow_neg (by positivity)]
      rw [hqeq]; exact inv_lt_one_of_one_lt₀ hpd
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hA : Summable (fun e : ℕ => (e : ℝ) ^ 2 * q ^ e) := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm; have hB : Summable (fun e : ℕ => (e : ℝ) * q ^ e) := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hC : Summable (fun e : ℕ => q ^ e) := summable_geometric_of_norm_lt_one hnorm; have hcomb : Summable (fun e : ℕ => (e : ℝ) ^ 2 * q ^ e + 2 * ((e : ℝ) * q ^ e) + q ^ e) := (hA.add (hB.mul_left 2)).add hC; refine hcomb.congr ?_
    intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring
    have hFval : F (p ^ e) = ((e : ℝ) + 1) ^ 2 * q ^ e := by
      have hFdef : F (p ^ e) = (((p ^ e).divisors.card : ℝ)) ^ 2 / (((p ^ e : ℕ) : ℝ) ^ δ) := by simp only [F]; rw [if_neg hpe]
      rw [hFdef, hcard, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ))]; rw [rpow_nat_pow_neg_z8w3q p e δ (by positivity)]
    have hFnonneg : 0 ≤ F (p ^ e) := by rw [hFval]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hFnonneg, hFval]; ring
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F) hF1 hFmul hFsum Ns
  have hTsum := hEP.2.tsum_eq; have hSsub : ∀ n ∈ S, n ∈ Ns.smoothNumbers := by intro n hn; rw [Nat.mem_smoothNumbers']; intro p hp hpn; have hple : (p : ℝ) ≤ y := (Finset.mem_filter.mp hn).2 p hp hpn; have hfloor : p ≤ Nat.floor y := Nat.le_floor hple; omega
  have hFnonnegS : ∀ b : ℕ, b ∈ Ns.smoothNumbers → 0 ≤ F b := by intro b hb; have hb0 : b ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hb; simp only [F, hb0, ↓reduceIte]; positivity
  have hSboundF : ∑ b ∈ S, F b ≤ ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    have hsumF : Summable (fun m : Ns.smoothNumbers => F m.1) := by
      refine hEP.1.congr ?_
      intro m; rw [Real.norm_eq_abs, abs_of_nonneg (hFnonnegS m.1 m.2)]
    have h1 : ∑ b ∈ S, F b ≤ ∑' m : Ns.smoothNumbers, F m.1 := sum_subset_smooth_le_tsum_z8w3q Ns F hFnonnegS hsumF S hSsub
    rwa [hTsum] at h1
  have hsqrtpos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos; have hsum_b_before : ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 2) / (b : ℝ) ≤ (Real.sqrt z) ^ (δ - 1) * ∑ b ∈ S, F b := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro b hb; have hbmem := Finset.mem_filter.mp hb; have hbne : b ≠ 0 := by have h1 : Nat.floor (Real.sqrt z) < b := (Finset.mem_Ioc.mp hbmem.1).1; have h0 : 0 ≤ Nat.floor (Real.sqrt z) := Nat.zero_le _; omega
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hbne
    have hbge : Real.sqrt z < (b : ℝ) := by
      have h1 : Nat.floor (Real.sqrt z) < b := (Finset.mem_Ioc.mp hbmem.1).1; have h2 : (Nat.floor (Real.sqrt z) : ℝ) + 1 ≤ (b : ℝ) := by have : Nat.floor (Real.sqrt z) + 1 ≤ b := h1; exact_mod_cast this
      have h3 : Real.sqrt z < (Nat.floor (Real.sqrt z) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Real.sqrt z); have hcast : Real.sqrt z < ((Nat.floor (Real.sqrt z) + 1 : ℕ) : ℝ) := by exact_mod_cast this
        simpa using hcast
      linarith
    have hFval : F b = (((b.divisors.card : ℝ)) ^ 2) / ((b : ℝ) ^ δ) := by simp [F, hbne]
    have hpowb : (b : ℝ) ^ (δ - 1) ≤ (Real.sqrt z) ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hsqrtpos hbge.le (by linarith); have hbδ : (b : ℝ) ^ δ = (b : ℝ) * (b : ℝ) ^ (δ - 1) := by
      calc (b : ℝ) ^ δ = (b : ℝ) ^ ((δ - 1) + 1) := by congr 1; ring
        _ = (b : ℝ) ^ (δ - 1) * (b : ℝ) ^ (1 : ℝ) := Real.rpow_add hbpos _ _
        _ = (b : ℝ) * (b : ℝ) ^ (δ - 1) := by rw [Real.rpow_one]; ring
    have heq : (((b.divisors.card : ℝ)) ^ 2) / (b : ℝ) = F b * (b : ℝ) ^ (δ - 1) := by rw [hFval, hbδ]; have hb0R : (b : ℝ) ≠ 0 := hbpos.ne'; have hbpow : (b : ℝ) ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hbpos _).ne'; field_simp [hb0R, hbpow]
    rw [heq]; have hFb0 : 0 ≤ F b := by rw [hFval]; positivity
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hpowb hFb0
  have hsqrtpow : (Real.sqrt z) ^ (δ - 1) = Real.exp (-((r : ℝ) * Real.log r) / 8) := by rw [Real.rpow_def_of_pos hsqrtpos]; congr 1; rw [Real.log_sqrt hzpos.le, hδdef]; field_simp; ring
  have hTsum_eq : ∑' m : Ns.smoothNumbers, F m.1 = ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := hTsum; have hNsprimes : Ns.primesBelow = (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime := by change Nat.primesLE (Nat.floor y) = _; rw [Nat.primesLE_eq_filter_Icc_one]
  have hFfactor : ∀ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) = (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := by
    intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp0 : p ≠ 0 := hpp.ne_zero; have hpeq : ∀ e : ℕ, F (p ^ e) = ((e : ℝ) + 1) ^ 2 * (((p : ℝ) ^ (-δ)) ^ e) := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hcard : ((p ^ e).divisors.card : ℝ) = (e : ℝ) + 1 := by rw [Nat.divisors_prime_pow hpp, Finset.card_map, Finset.card_range]; push_cast; ring
      have hFdef : F (p ^ e) = (((p ^ e).divisors.card : ℝ)) ^ 2 / (((p ^ e : ℕ) : ℝ) ^ δ) := by simp only [F]; rw [if_neg hpe]
      rw [hFdef, hcard, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ))]; rw [rpow_nat_pow_neg_z8w3q p e δ (by positivity)]
    have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hq1 : (p : ℝ) ^ (-δ) < 1 := by rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpd
    have hcongr : (fun e : ℕ => F (p ^ e)) = fun e : ℕ => ((e : ℝ) + 1) ^ 2 * (((p : ℝ) ^ (-δ)) ^ e) := by funext e; exact hpeq e
    rw [hcongr]; exact tsum_sq_add_two_mul_add_one_z8w3q hq0 hq1
  have hprod_log_bound : Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) ≤ 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 8 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) + 2000 * Csq := by
    have hprod_eq : (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) = ∏ p ∈ Ns.primesBelow, (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := by apply Finset.prod_congr rfl; exact hFfactor
    have hfactor_pos : ∀ p ∈ Ns.primesBelow, 0 < (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := by
      intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
      have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hq1 : (p : ℝ) ^ (-δ) < 1 := by rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpd
      have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; apply div_pos (by linarith); apply pow_pos; linarith
    have hlogprod : Real.log (∏ p ∈ Ns.primesBelow, (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) = ∑ p ∈ Ns.primesBelow, Real.log ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) := by rw [Real.log_prod]; intro p hp; exact (hfactor_pos p hp).ne'
    rw [hprod_eq, hlogprod]; have hterm : ∀ p ∈ Ns.primesBelow, Real.log ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3) ≤ 4 * (p : ℝ) ^ (-δ) + 2000 * ((p : ℝ) ^ (-δ)) ^ 2 := by
      intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp2 : 2 ≤ p := hpp.two_le; have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; have hq34 : (p : ℝ) ^ (-δ) ≤ 3 / 4 := by
        have hbase : (p : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) := by have h1 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hδpos.le; have h2 : ((p : ℝ) ^ δ)⁻¹ ≤ ((2 : ℝ) ^ δ)⁻¹ := inv_anti₀ (by positivity) h1; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact h2
        have hexp : (2 : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith); have hpow2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have h43 : (4 / 3 : ℝ) ^ 4 ≤ 8 := by norm_num
        have hle : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
          by_contra hnot; push Not at hnot; have hpos : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
          have h1 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hpos (le_of_lt hnot) 4; rw [hpow2] at h1; linarith
        have hnum : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; rw [inv_eq_one_div]; rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      exact log_factor_le_z8w3q hq0 hq34
    have hstep1 := Finset.sum_le_sum hterm
    -- bound sum 4q + 2000q^2
    have hsplit4 : ∑ p ∈ Ns.primesBelow, 4 * (p : ℝ) ^ (-δ) ≤ 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 8 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by
      have hdiff : ∀ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) ≤ (1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ)) := by
        intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp0 : p ≠ 0 := hpp.ne_zero; have hp2 : 2 ≤ p := hpp.two_le; have hpRpos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)); have hpyle : (p : ℝ) ≤ y := by
          have hpNs : p ≤ Nat.floor y := by have hmem := Nat.mem_primesBelow.mp hp; omega
          have hpNsR : (p : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hpNs
          exact hpNsR.trans (Nat.floor_le hypos.le)
        set α := ((r : ℝ) * Real.log r) / (4 * Real.log z) with hαdef; have hα0 : 0 ≤ α := by rw [hαdef]; positivity
        have hα14 : α ≤ 1 / 4 := by rw [hαdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hrlogr_le]
        have hpδeq : (p : ℝ) ^ (-δ) = (1 : ℝ) / (p : ℝ) * (p : ℝ) ^ α := by
          have hinv : (1 : ℝ) / (p : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg hpRpos.le, Real.rpow_one]
          rw [hinv, ← Real.rpow_add hpRpos]; congr 1; rw [hδdef, hαdef]; ring
        rw [hpδeq]; have hpα_le : (p : ℝ) ^ α ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
          have hlogy : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
          have hlogp_le : Real.log p ≤ Real.log y := Real.log_le_log hpRpos hpyle; have hαlog_y : α * Real.log y = Real.log r / 4 := by rw [hlogy, hαdef]; field_simp
          have hle : α * Real.log p ≤ Real.log r / 4 := by have := mul_le_mul_of_nonneg_left hlogp_le hα0; linarith
          have h1 : (p : ℝ) ^ α = Real.exp (α * Real.log p) := by rw [Real.rpow_def_of_pos hpRpos, mul_comm]
          have h2 : (r : ℝ) ^ (1 / 4 : ℝ) = Real.exp (Real.log r / 4) := by rw [Real.rpow_def_of_pos hrpos]; ring_nf
          rw [h1, h2]; apply Real.exp_le_exp.mpr; linarith
        have hdiff_bound : ((p : ℝ) ^ α - 1) ≤ α * Real.log p * (r : ℝ) ^ (1 / 4 : ℝ) := by
          have hx0 : 0 ≤ α * Real.log p := mul_nonneg hα0 hlogp; have hexp_ub : Real.exp (α * Real.log p) - 1 ≤ α * Real.log p * Real.exp (α * Real.log p) := by
            have := Real.add_one_le_exp (-(α * Real.log p)); have hpos : 0 < Real.exp (-(α * Real.log p)) := Real.exp_pos _
            -- 1 - x ≤ exp(-x) => 1 - exp(-x) ≤ x; multiply by exp x
            have h1 : 1 - Real.exp (-(α * Real.log p)) ≤ α * Real.log p := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * Real.log p)).le; have h3 : (1 - Real.exp (-(α * Real.log p))) * Real.exp (α * Real.log p) = Real.exp (α * Real.log p) - 1 := by
              rw [sub_mul, one_mul]; have hprod : Real.exp (-(α * Real.log p)) * Real.exp (α * Real.log p) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              rw [hprod]
            nlinarith
          have hpα_eq : (p : ℝ) ^ α = Real.exp (α * Real.log p) := by rw [Real.rpow_def_of_pos hpRpos, mul_comm]
          rw [hpα_eq]; have := mul_le_mul_of_nonneg_left hpα_le hx0; nlinarith
        have hfin : (1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ)) = (1 : ℝ) / (p : ℝ) * (1 + α * Real.log p * (r : ℝ) ^ (1 / 4 : ℝ)) := by rw [hαdef]; field_simp
        rw [hfin]; have hmul := mul_le_mul_of_nonneg_left hdiff_bound (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ)); linarith
      have hsumdiff := Finset.sum_le_sum hdiff; have hsum1 : ∑ p ∈ Ns.primesBelow, (1 : ℝ) / (p : ℝ) = ∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by rw [hNsprimes]
      have hfloor2 : 2 ≤ Nat.floor y := by
        have hlogy1 : Real.log y ≥ 1 := by
          have hlogy : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
          have hr_le_logz : (r : ℝ) ≤ Real.log z := by
            have h1 : (r : ℝ) * s ≤ Real.log z := by
              have h2 := mul_le_mul_of_nonneg_right (by simpa [s] using hrle) hspos.le
              rwa [div_mul_cancel₀ _ hspos.ne'] at h2
            have h2 : (r : ℝ) ≤ (r : ℝ) * s := by nlinarith [hrpos, hloglogz1]
            linarith
          rw [hlogy]; have hgoal : (1 : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos]; simpa using hr_le_logz
          exact hgoal
        have hye : Real.exp 1 ≤ y := by rw [← Real.le_log_iff_exp_le hypos]; exact hlogy1
        have : (2 : ℝ) ≤ y := le_trans (by linarith [Real.exp_one_gt_two]) hye; exact Nat.le_floor this
      have hsumlog : ∑ p ∈ Ns.primesBelow, Real.log p / (p : ℝ) ≤ Real.log (Nat.floor y) + 7 := by
        rw [hNsprimes]; have heq : (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, Real.log p / (p : ℝ))
            = LeanLab.PNTSieve.Mertens.C (Nat.floor y) := by
          rw [LeanLab.PNTSieve.Mertens.C_eq, Nat.primesLE_eq_filter_Icc_one]
        rw [heq]; exact LeanLab.PNTSieve.Mertens.C_le (Nat.floor y) (by omega)
      have hsum2 : ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) ≤ (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7) := by
        calc ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ)
            ≤ ∑ p ∈ Ns.primesBelow, ((1 : ℝ) / (p : ℝ) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log p / (p : ℝ))) := Finset.sum_le_sum hdiff
          _ = (∑ p ∈ Ns.primesBelow, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (∑ p ∈ Ns.primesBelow, Real.log p / (p : ℝ)) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by
              rw [hsum1]; have hc0 : 0 ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) := by positivity
              linarith [mul_le_mul_of_nonneg_left hsumlog hc0]
      have hlogy_main : Real.log y = Real.log z / (r : ℝ) := by rw [hydef, Real.log_rpow hzpos]; ring
      have hr_le_logz_main : (r : ℝ) ≤ Real.log z := by
        have h1 : (r : ℝ) * s ≤ Real.log z := by
          have h2 := mul_le_mul_of_nonneg_right (by simpa [s] using hrle) hspos.le
          rwa [div_mul_cancel₀ _ hspos.ne'] at h2
        have h2 : (r : ℝ) ≤ (r : ℝ) * s := by nlinarith [hrpos, hloglogz1]
        linarith
      have hlogy_ge1 : 1 ≤ Real.log y := by
        rw [hlogy_main]; have hgoal : (1 : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos]; simpa using hr_le_logz_main
        exact hgoal
      have herror : ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7) ≤ 2 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by
        have hlogfloor_le : Real.log (Nat.floor y) ≤ Real.log y := by apply Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.floor y)); exact Nat.floor_le hypos.le
        have hinner : Real.log (Nat.floor y) + 7 ≤ 8 * Real.log y := by linarith
        have hcoef0 : 0 ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) := by positivity
        calc ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7)
            ≤ ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (8 * Real.log y) := mul_le_mul_of_nonneg_left hinner hcoef0
          _ = 2 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by rw [hlogy_main]; field_simp; ring
      calc ∑ p ∈ Ns.primesBelow, 4 * (p : ℝ) ^ (-δ)
          = 4 * ∑ p ∈ Ns.primesBelow, (p : ℝ) ^ (-δ) := by rw [Finset.mul_sum]
        _ ≤ 4 * ((∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + ((r : ℝ) * Real.log r / (4 * Real.log z)) * (r : ℝ) ^ (1 / 4 : ℝ) * (Real.log (Nat.floor y) + 7)) := mul_le_mul_of_nonneg_left hsum2 (by norm_num)
        _ ≤ 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 8 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) := by nlinarith [herror]
    have hsum_q2 : ∑ p ∈ Ns.primesBelow, 2000 * ((p : ℝ) ^ (-δ)) ^ 2 ≤ 2000 * Csq := by
      have hterm2 : ∀ p ∈ Ns.primesBelow, 2000 * ((p : ℝ) ^ (-δ)) ^ 2 ≤ 2000 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
        have hexp : (3 / 2 : ℝ) ≤ 2 * δ := by linarith
        have hq2le : ((p : ℝ) ^ (-δ)) ^ 2 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_natCast ((p : ℝ) ^ (-δ)) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (-δ) * (2 : ℕ) = -(2 * δ) by push_cast; ring]; rw [Real.rpow_neg (by positivity)]; exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hp1 hexp)
        nlinarith
      calc ∑ p ∈ Ns.primesBelow, 2000 * ((p : ℝ) ^ (-δ)) ^ 2
          ≤ ∑ p ∈ Ns.primesBelow, 2000 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm2
        _ = 2000 * ∑ p ∈ Ns.primesBelow, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
        _ ≤ 2000 * Csq := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact hsummable_sq.sum_le_tsum (Ns.primesBelow) (fun n _ => by positivity)
        _ = 2000 * Csq := by ring
    calc ∑ p ∈ Ns.primesBelow, Real.log ((1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3)
        ≤ ∑ p ∈ Ns.primesBelow, (4 * (p : ℝ) ^ (-δ) + 2000 * ((p : ℝ) ^ (-δ)) ^ 2) := hstep1
      _ = (∑ p ∈ Ns.primesBelow, 4 * (p : ℝ) ^ (-δ)) + ∑ p ∈ Ns.primesBelow, 2000 * ((p : ℝ) ^ (-δ)) ^ 2 := Finset.sum_add_distrib
      _ ≤ (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 8 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ)) + 2000 * Csq := add_le_add hsplit4 hsum_q2
      _ = _ := by ring
  have hprod_pos : 0 < ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    have hprod_eq : (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)) = ∏ p ∈ Ns.primesBelow, (1 + (p : ℝ) ^ (-δ)) / (1 - (p : ℝ) ^ (-δ)) ^ 3 := by apply Finset.prod_congr rfl; exact hFfactor
    rw [hprod_eq]; apply Finset.prod_pos; intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hpd : 1 < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδpos; have hq1 : (p : ℝ) ^ (-δ) < 1 := by rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpd
    have hq0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _; apply div_pos (by linarith); apply pow_pos; linarith
  have hsumF_le_exp : ∑ b ∈ S, F b ≤ Real.exp (Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := by rw [Real.exp_log hprod_pos]; exact hSboundF
  have hfinal : ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 2) / (b : ℝ) ≤ C0 * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
    calc ∑ b ∈ S, (((b.divisors.card : ℝ)) ^ 2) / (b : ℝ)
        ≤ (Real.sqrt z) ^ (δ - 1) * ∑ b ∈ S, F b := hsum_b_before
      _ ≤ (Real.sqrt z) ^ (δ - 1) * Real.exp (Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := mul_le_mul_of_nonneg_left hsumF_le_exp (by positivity)
      _ = Real.exp (-((r : ℝ) * Real.log r) / 8 + Real.log (∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e))) := by rw [hsqrtpow, ← Real.exp_add]
      _ ≤ Real.exp (-((r : ℝ) * Real.log r) / 8 + (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 8 * Real.log r * (r : ℝ) ^ (1 / 4 : ℝ) + 2000 * Csq)) := Real.exp_le_exp.mpr (by linarith [hprod_log_bound])
      _ ≤ Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ) + (Berr + 2000 * Csq)) := by apply Real.exp_le_exp.mpr; have hB := hBerr (r : ℝ) (by exact_mod_cast hr1); nlinarith
      _ = Real.exp (Berr + 2000 * Csq) * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = C0 * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by simp only [C0, hydef]
  exact hfinal
private lemma rankin_smooth_count_le_z8w3q :
    ∃ C : ℝ, 0 < C ∧ ∀ N U : ℕ, 1 ≤ N → 2 ≤ U → (((Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ)
        ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by
  refine ⟨1, by norm_num, fun N U hN hU => ?_⟩
  let Ns : ℕ := U + 1; let F : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst m
      have hn : n = 1 := by simpa [Nat.Coprime] using hcop
      subst n; simp [F]
    · by_cases hn : n = 0
      · subst n
        have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
        subst m; simp [F]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [F, hm, hn, hmn, ↓reduceIte]; rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_inv]
  have hFsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := by
    intro p hp; have hp0 : p ≠ 0 := hp.ne_zero; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    let q : ℝ := ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by have hroot : 1 < (p : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow hp1 (by norm_num); exact inv_lt_one_of_one_lt₀ hroot
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hterm : ∀ e : ℕ, F (p ^ e) = q ^ e := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hp0; have hbase : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by push_cast; ring
      have hroot : ((p ^ e : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ e := by rw [hbase, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (e : ℝ) * (1 / 3 : ℝ) = (1 / 3 : ℝ) * e by ring]; rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)), Real.rpow_natCast]
      simp only [F, hpe, ↓reduceIte]; rw [hroot, inv_pow]
    have hnonneg : ∀ e : ℕ, 0 ≤ F (p ^ e) := by intro e; rw [hterm e]; positivity
    have hcongr : (fun e : ℕ => ‖F (p ^ e)‖) = fun e : ℕ => q ^ e := by funext e; rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg e), hterm e]
    rw [hcongr]; exact summable_geometric_of_norm_lt_one hnorm
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F) hF1 hFmul hFsum Ns
  have hTsum := hEP.2.tsum_eq; set S := (Finset.Icc 1 N).filter
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U) with hSdef
  have hSsub : ∀ n ∈ S, n ∈ Ns.smoothNumbers := by intro n hn; rw [Nat.mem_smoothNumbers']; intro p hp hpn; have hple := (Finset.mem_filter.mp hn).2 p hp hpn; have : Ns = U + 1 := rfl; omega
  have hFnonnegS : ∀ b : ℕ, b ∈ Ns.smoothNumbers → 0 ≤ F b := by intro b hb; have hb0 : b ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hb; simp only [F, hb0, ↓reduceIte]; positivity
  have hSboundF : ∑ b ∈ S, F b ≤ ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) := by
    have hsumF : Summable (fun m : Ns.smoothNumbers => F m.1) := by
      refine hEP.1.congr ?_
      intro m; rw [Real.norm_eq_abs, abs_of_nonneg (hFnonnegS m.1 m.2)]
    have h1 := sum_subset_smooth_le_tsum_z8w3q Ns F hFnonnegS hsumF S hSsub
    rwa [hTsum] at h1
  have hNsprimes : Ns.primesBelow = (Finset.Icc 1 U).filter Nat.Prime := by change Nat.primesLE U = _; rw [Nat.primesLE_eq_filter_Icc_one]
  have hgeosum : ∀ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) ≤ Real.exp (5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by
    intro p hp; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    let q : ℝ := ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹; have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by have hroot : 1 < (p : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow hp1 (by norm_num); exact inv_lt_one_of_one_lt₀ hroot
    have hq45 : q ≤ 4 / 5 := by
      have hbase : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num); have hinv : q ≤ ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ (by positivity) hbase; have hroot2 : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
        by_contra hnot; push Not at hnot; have hpoweq : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2 := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hpos : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _; have h34 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((5 / 4 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hpos (le_of_lt hnot) 3; rw [hpoweq] at h34; norm_num at h34
      have hinv2 : ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 4 / 5 := by rw [inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; nlinarith [hroot2]
      exact hinv.trans hinv2
    have hterm : ∀ e : ℕ, F (p ^ e) = q ^ e := by
      intro e; have hpe : p ^ e ≠ 0 := pow_ne_zero e hpp.ne_zero; have hbase : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by push_cast; ring
      have hroot : ((p ^ e : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ e := by rw [hbase, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]; rw [show (e : ℝ) * (1 / 3 : ℝ) = (1 / 3 : ℝ) * e by ring]; rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)), Real.rpow_natCast]
      simp only [F, hpe, ↓reduceIte]; rw [hroot, inv_pow]
    have htsum_eq : ∑' e : ℕ, F (p ^ e) = (1 - q)⁻¹ := by
      have hcongr : (fun e : ℕ => F (p ^ e)) = fun e : ℕ => q ^ e := funext hterm; rw [hcongr]; have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
      simpa using tsum_geometric_of_norm_lt_one hnorm
    rw [htsum_eq]; have hposden : 0 < 1 - q := by linarith
    have hlogbound : Real.log ((1 - q)⁻¹) ≤ 5 * q := by
      have h1 : Real.log ((1 - q)⁻¹) ≤ (1 - q)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hposden); have h2 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp; ring
      have h3 : q / (1 - q) ≤ 5 * q := by rw [div_le_iff₀ hposden]; nlinarith [hq0]
      linarith
    calc (1 - q)⁻¹ = Real.exp (Real.log ((1 - q)⁻¹)) := (Real.exp_log (inv_pos.mpr hposden)).symm
      _ ≤ Real.exp (5 * q) := Real.exp_le_exp.mpr hlogbound
  have hprod_bound : ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e) ≤ Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by
    have hnonneg_tsum : ∀ p ∈ Ns.primesBelow, 0 ≤ ∑' e : ℕ, F (p ^ e) := by intro p hp; apply tsum_nonneg; intro e; have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp; have hpe : p ^ e ≠ 0 := pow_ne_zero e hpp.ne_zero; simp only [F, hpe, ↓reduceIte]; positivity
    calc ∏ p ∈ Ns.primesBelow, ∑' e : ℕ, F (p ^ e)
        ≤ ∏ p ∈ Ns.primesBelow, Real.exp (5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := Finset.prod_le_prod₀ hnonneg_tsum (fun p hp => hgeosum p hp)
      _ = Real.exp (∑ p ∈ Ns.primesBelow, 5 * ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by rw [Real.exp_sum]
      _ = Real.exp (5 * (∑ p ∈ Ns.primesBelow, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by congr 1; rw [Finset.mul_sum]
      _ = Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by rw [hNsprimes]
  have hS_bound : ∑ n ∈ S, F n ≤ Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := hSboundF.trans hprod_bound; have hpoint : ∀ n ∈ S, (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * F n := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hIcc := Finset.mem_Icc.mp hmem.1; have hn1 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : (1 : ℝ) ≤ (N : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hnR]; simpa using (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hIcc.2)
    have hroot : (1 : ℝ) ≤ ((N : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ) := Real.one_le_rpow hle (by norm_num); have hFval : F n = ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by simp [F, Nat.ne_of_gt hn1]
    have hdiv : ((N : ℝ) / (n : ℝ)) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
    rw [hFval, ← hdiv]; exact hroot
  have hcardeq : (((Finset.Icc 1 N).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ) = ∑ n ∈ S, (1 : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]; rw [hSdef]
  rw [hcardeq]
  calc ∑ n ∈ S, (1 : ℝ) ≤ ∑ n ∈ S, (N : ℝ) ^ (1 / 3 : ℝ) * F n := Finset.sum_le_sum hpoint
    _ = (N : ℝ) ^ (1 / 3 : ℝ) * ∑ n ∈ S, F n := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = 1 * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) := by ring
private lemma eventually_log_le_mul_rpow_z8w3q {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, Real.log X ≤ c * X ^ r := by
  let T : ℝ := max 1 ((2 / (r * c)) ^ (2 / r)); have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _); have hTnat : (0 : ℕ) < Nat.ceil T := by have : 0 < Nat.ceil T := Nat.ceil_pos.mpr hTpos; exact this
  filter_upwards [eventually_ge_atTop (Nat.ceil T : ℝ)] with X hX
  have hTle : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T; have hXT : T ≤ X := le_trans hTle hX; have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXT; have hXpos : 0 < X := by linarith
  have hXr1pos : 0 < X ^ (r / 2) := Real.rpow_pos_of_pos hXpos _; have hlogeq : Real.log X = (2 / r) * Real.log (X ^ (r / 2)) := by rw [Real.log_rpow hXpos]; field_simp
  have hlogle : Real.log (X ^ (r / 2)) ≤ X ^ (r / 2) := by have hpos : 0 < X ^ (r / 2) := hXr1pos; have h1 := Real.log_le_sub_one_of_pos hpos; have h2 : 1 ≤ X ^ (r / 2) := Real.one_le_rpow hX1 (by positivity); linarith
  have hlog_le : Real.log X ≤ (2 / r) * X ^ (r / 2) := by rw [hlogeq]; exact mul_le_mul_of_nonneg_left hlogle (by positivity)
  have hXhalf_ge : 2 / (r * c) ≤ X ^ (r / 2) := by
    have h1 : (2 / (r * c)) ^ (2 / r) ≤ X := le_trans (le_max_right _ _) hXT; have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ r / 2); have h3 : ((2 / (r * c)) ^ (2 / r)) ^ (r / 2) = 2 / (r * c) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / (r * c))]; have h4 : (2 / r) * (r / 2) = 1 := by field_simp
      rw [h4, Real.rpow_one]
    rwa [h3] at h2
  have hgoal : (2 / r) * X ^ (r / 2) ≤ c * X ^ r := by
    have hXpow : X ^ r = X ^ (r / 2) * X ^ (r / 2) := by
      calc X ^ r = X ^ (r / 2 + r / 2) := by congr 1; ring
        _ = X ^ (r / 2) * X ^ (r / 2) := Real.rpow_add hXpos _ _
    rw [hXpow]; have hcross : (2 / r) ≤ c * X ^ (r / 2) := by rw [div_le_iff₀ hr]; have h := (div_le_iff₀ (by positivity : (0 : ℝ) < r * c)).mp hXhalf_ge; nlinarith [h]
    calc (2 / r) * X ^ (r / 2) ≤ (c * X ^ (r / 2)) * X ^ (r / 2) := mul_le_mul_of_nonneg_right hcross hXr1pos.le
      _ = c * (X ^ (r / 2) * X ^ (r / 2)) := by ring
  exact hlog_le.trans hgoal
private lemma eventually_log_pow_le_z8w3q (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ k ≤ X ^ e := by
  by_cases hk : k = 0
  · subst k
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    simp only [pow_zero]; exact Real.one_le_rpow hX he.le
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    let r : ℝ := e / ((k : ℝ) + 1); have hr : 0 < r := by positivity
    have hlog := eventually_log_le_mul_rpow_z8w3q hr (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1; have hX' : Real.log X ≤ X ^ r := by simpa using hX
    have hpow1 : (Real.log X) ^ k ≤ (X ^ r) ^ k := pow_le_pow_left₀ hlog0 hX' k; have hpow2 : (X ^ r) ^ k = X ^ (r * k) := by rw [← Real.rpow_natCast (X ^ r) k, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X)]
    have hexp : r * (k : ℝ) ≤ e := by
      simp only [r]; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hk1]; nlinarith [hkR, he]
    have hpow3 : X ^ (r * k) ≤ X ^ e := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ X by linarith) hexp; exact (hpow1.trans_eq hpow2).trans hpow3
private lemma sum_f_div_le_z8w3q (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 2 / (n : ℝ)) ≤ (1 + Real.log M) ^ 4 := divisor_harmonic_log_bound_z8w3q M
private lemma sum_f_Icc_le_z8w3q (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 2) ≤ (M : ℝ) * (1 + Real.log M) ^ 4 := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 2
      = ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * (((n.divisors.card : ℝ)) ^ 2 / (n : ℝ)) := by
        apply Finset.sum_congr rfl; intro n hn; have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1; have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        field_simp
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * (((n.divisors.card : ℝ)) ^ 2 / (n : ℝ)) := by apply Finset.sum_le_sum; intro n hn; apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast (Finset.mem_Icc.mp hn).2
    _ = (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ)) ^ 2 / (n : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 4 := mul_le_mul_of_nonneg_left (sum_f_div_le_z8w3q M) hM0
private lemma sum_inv_sq_tail_le_z8w3q (M N : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hterm : ∀ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
    intro n hn; have hn1 : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1; have hnR : (2 : ℝ) ≤ n := by
      have : 2 ≤ M + 1 := by omega
      exact_mod_cast (le_trans this hn1)
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hnm1.ne' hnpos.ne']; field_simp; ring
    rw [h1, show ((n : ℝ) ^ 2)⁻¹ = 1 / (n : ℝ) ^ 2 by rw [inv_eq_one_div]]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  calc ∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Icc (M + 1) N, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) := Finset.sum_le_sum hterm
    _ ≤ ((M : ℝ))⁻¹ := by
      by_cases hMN : N < M + 1
      · have hIcc : Finset.Icc (M + 1) N = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; simp only [Finset.mem_Icc] at hn; omega
        rw [hIcc]; simp only [Finset.sum_empty]; have hpos : (0 : ℝ) < (M : ℝ) := hMpos; positivity
      · push Not at hMN
        have htele : ∀ K : ℕ, M ≤ K → ∑ n ∈ Finset.Icc (M + 1) K, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = ((M : ℝ))⁻¹ - (K : ℝ)⁻¹ := by
          intro K hK; induction K, hK using Nat.le_induction with
          | base => simp
          | succ K hK ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [show ((K : ℝ) + 1 - 1) = (K : ℝ) by ring]; ring
        rw [htele N (by omega)]; have hN0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
        linarith
    _ = 1 / (M : ℝ) := by rw [inv_eq_one_div]
private lemma card_dvd_window_le_z8w3q (x y b : ℕ) (hyx : y ≤ x) (hb : 0 < b) :
    (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
  have h := abs_multiples_sub_div_le_one_z8w3q (x - y) x b (by omega) hb; rw [show x - (x - y) = y by omega] at h; rw [card_multiples_Ioc_z8w3q (x - y) x b (by omega) hb]; rw [abs_le] at h; linarith [h.2]
private lemma mem_Ioc_div_iff_mul_mem_Ioc_z8w3q {x y b d : ℕ} (hb : 0 < b) :
    ((x - y) / b < d ∧ d ≤ x / b) ↔ (x - y < b * d ∧ b * d ≤ x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x - y < d * b := (Nat.div_lt_iff_lt_mul hb).mp h1; have h2' : d * b ≤ x := (Nat.le_div_iff_mul_le hb).mp h2; exact ⟨by simpa [mul_comm] using h1', by simpa [mul_comm] using h2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using h1), (Nat.le_div_iff_mul_le hb).mpr (by simpa [mul_comm] using h2)⟩
private lemma rankin_weight_sum_le_z8w3q (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, ∑ r ∈ Finset.Icc 2 R, A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r)
        ≤ C := by
  classical
  by_cases hA0 : A = 0
  · refine ⟨0, le_rfl, fun R => ?_⟩
    have hzero : ∀ r ∈ Finset.Icc 2 R, A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) = 0 := by intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; rw [hA0]; have : (0 : ℝ) ^ r = 0 := zero_pow (by omega); rw [this, zero_mul, zero_mul]
    rw [Finset.sum_eq_zero hzero]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let R0 : ℕ := Nat.ceil (Real.exp (10 * (Real.log A + 10))) + 2; have hR0pos : 0 < R0 := by omega
    let M : ℝ := (A + 1) ^ R0 * ((R0 : ℝ) + 1); have hM0 : 0 ≤ M := by positivity
    refine ⟨(R0 : ℝ) * M + 2, by positivity, fun R => ?_⟩
    let f : ℕ → ℝ := fun r => A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r); have hsplit : ∑ r ∈ Finset.Icc 2 R, f r = ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r + ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r := by rw [Finset.sum_filter_add_sum_filter_not]
    have hinit : ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r ≤ (R0 : ℝ) * M := by
      have hle : ∀ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r ≤ M := by
        intro r hr; have hrmem := Finset.mem_filter.mp hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrmem.1).1; have hrR0 : r < R0 := hrmem.2; have hrle : r ≤ R0 := le_of_lt hrR0; have hAr : A ^ r ≤ (A + 1) ^ R0 := by
          calc A ^ r ≤ (A + 1) ^ r := pow_le_pow_left₀ hA (by linarith) r
            _ ≤ (A + 1) ^ R0 := pow_le_pow_right₀ (by linarith) hrle
        have hlin : (r : ℝ) + 1 ≤ (R0 : ℝ) + 1 := by have : r ≤ R0 := le_of_lt hrR0; exact_mod_cast (by omega : r + 1 ≤ R0 + 1)
        have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r)); have hexp : Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ 1 := by apply Real.exp_le_one_iff.mpr; nlinarith [hlogr, (show (0 : ℝ) ≤ (r : ℝ) by positivity)]
        have hcmp : f r ≤ (A + 1) ^ R0 * ((R0 : ℝ) + 1) * 1 := by unfold f; apply mul_le_mul (mul_le_mul hAr hlin (by positivity) (by positivity)) hexp (by positivity) (by positivity)
        simpa [M, mul_one] using hcmp
      calc ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r
          ≤ ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), M := Finset.sum_le_sum hle
        _ = (((Finset.Icc 2 R).filter (fun r => r < R0)).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R0 : ℝ) * M := by
            apply mul_le_mul_of_nonneg_right _ hM0; have hsub : (Finset.Icc 2 R).filter (fun r => r < R0) ⊆ Finset.range R0 := by intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
            have hcard : ((Finset.Icc 2 R).filter (fun r => r < R0)).card ≤ R0 := (Finset.card_le_card hsub).trans (by simp); exact_mod_cast hcard
    have hgeo : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((1 : ℝ) / 2) ^ r ≤ 2 := by
      intro n; rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]; have hpow0 : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
      have heq : (((1 : ℝ) / 2) ^ n - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ n := by field_simp; ring
      rw [heq]; linarith
    have htail : ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r ≤ ∑ r ∈ Finset.range (R + 1), ((1 : ℝ) / 2) ^ r := by
      have hle : ∀ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r ≤ ((1 : ℝ) / 2) ^ r := by
        intro r hr; have hrmem := Finset.mem_filter.mp hr; have hrI := Finset.mem_Icc.mp hrmem.1; have hr2 : 2 ≤ r := hrI.1; have hrR0 : R0 ≤ r := by have := hrmem.2; omega
        have hceil : Real.exp (10 * (Real.log A + 10)) ≤ (R0 : ℝ) := by
          have h1 := Nat.le_ceil (Real.exp (10 * (Real.log A + 10))); have h2 : (Nat.ceil (Real.exp (10 * (Real.log A + 10))) : ℝ) ≤ (R0 : ℝ) := by
            have : (Nat.ceil (Real.exp (10 * (Real.log A + 10))) : ℕ) ≤ R0 := by omega
            exact_mod_cast this
          exact h1.trans h2
        have hrexp : Real.exp (10 * (Real.log A + 10)) ≤ (r : ℝ) := hceil.trans (by exact_mod_cast hrR0); have hlogr : 10 * (Real.log A + 10) ≤ Real.log r := by
          have hpos : 0 < Real.exp (10 * (Real.log A + 10)) := Real.exp_pos _
          calc 10 * (Real.log A + 10) = Real.log (Real.exp (10 * (Real.log A + 10))) := by
                rw [Real.log_exp]
            _ ≤ Real.log r := Real.log_le_log hpos hrexp
        have hAr : A ^ r = Real.exp ((r : ℝ) * Real.log A) := by rw [← Real.exp_log (pow_pos hApos r), Real.log_pow]
        have hexp_le : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ Real.exp (-10 * (r : ℝ)) := by
          rw [hAr, ← Real.exp_add]; apply Real.exp_le_exp.mpr; have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          nlinarith [hlogr]
        have hlin : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
          have hnat : ∀ r : ℕ, r + 1 ≤ 2 ^ r := by
            intro r; induction r with
            | zero => norm_num
            | succ r ih =>
              calc r + 2 ≤ 2 * (r + 1) := by omega
                _ ≤ 2 * 2 ^ r := by nlinarith [show (0 : ℕ) ≤ r by omega]
                _ = 2 ^ (r + 1) := by ring
          exact_mod_cast hnat r
        have hexp10' : Real.exp (-10 * (r : ℝ)) ≤ ((1 : ℝ) / 4) ^ r := by
          have h4 : (4 : ℝ) ≤ Real.exp 10 := by have h := Real.add_one_le_exp (10 : ℝ); linarith
          have hneg : Real.exp (-10) ≤ 1 / 4 := by rw [Real.exp_neg]; have h1 : (Real.exp 10)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4; simpa using h1
          have harg : -10 * (r : ℝ) = (r : ℝ) * (-10) := by ring
          calc Real.exp (-10 * (r : ℝ)) = Real.exp ((r : ℝ) * (-10)) := by rw [harg]
            _ = (Real.exp (-10)) ^ r := Real.exp_nat_mul (-10) r
            _ ≤ (1 / 4) ^ r := pow_le_pow_left₀ (by positivity) hneg r
        have hprod_le : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) * ((r : ℝ) + 1) ≤ ((1 : ℝ) / 4) ^ r * (2 : ℝ) ^ r := by have h1 : A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) ≤ ((1 : ℝ) / 4) ^ r := hexp_le.trans hexp10'; have h2 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := hlin; have hmul := mul_le_mul h1 h2 (by positivity) (by positivity); simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        calc f r = A ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) := rfl
          _ = A ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log r) * ((r : ℝ) + 1) := by ring
          _ ≤ ((1 : ℝ) / 4) ^ r * (2 : ℝ) ^ r := hprod_le
          _ = ((1 : ℝ) / 2) ^ r := by rw [← mul_pow]; norm_num
      calc ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r
          ≤ ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), ((1 : ℝ) / 2) ^ r := Finset.sum_le_sum hle
        _ ≤ ∑ r ∈ Finset.range (R + 1), ((1 : ℝ) / 2) ^ r := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; have hR := hr.1.2; omega
            · intro r hr _; exact pow_nonneg (by norm_num) _
    calc ∑ r ∈ Finset.Icc 2 R, f r
        = ∑ r ∈ (Finset.Icc 2 R).filter (fun r => r < R0), f r + ∑ r ∈ (Finset.Icc 2 R).filter (fun r => ¬ r < R0), f r := hsplit
      _ ≤ (R0 : ℝ) * M + 2 := by have h1 := hinit; have h2 := htail.trans (hgeo (R + 1)); linarith
private lemma classI_bound_z8w3q
    (x y : ℕ) (z sqz : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x)
    (hsqzdef : sqz = z ^ (1 / 2 : ℝ))
    (hz1 : 1 ≤ z) (hsqz2 : 2 ≤ sqz)
    (hlogz1 : 1 ≤ Real.log z)
    (hlogzle : Real.log z ≤ Real.log x)
    (hlogx : Real.log x ≤ 30 * Real.log z)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ z)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hcop : ∀ n ∈ S, Nat.Coprime (B n) (D n))
    (hq : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) > sqz)
    (hD2 : ∀ n ∈ S, 2 ≤ D n)
    (hcut : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 ≤ (y : ℝ)) :
    ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2
      ≤ ((4 : ℝ) ^ 60 * 1024) * (y : ℝ) * (Real.log x) ^ 3 := by
  classical
  have hzpos : 0 < z := by linarith
  have hsqzpos : 0 < sqz := by rw [hsqzdef]; exact Real.rpow_pos_of_pos hzpos _
  have hsqzlog : Real.log sqz = Real.log z / 2 := by rw [hsqzdef, Real.log_rpow hzpos]; norm_num; ring
  have hsqzge1 : 1 ≤ sqz := by linarith
  have hlogsqz1 : (1 : ℝ) / 2 ≤ Real.log sqz := by rw [hsqzlog]; linarith
  -- bound f(D n) ≤ 4^60
  have hfD : ∀ n ∈ S, ((D n).divisors.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ 60 := by
    intro n hn; have hqgt : sqz < (Nat.minFac (D n) : ℝ) := hq n hn; have hD2n : 2 ≤ D n := hD2 n hn; have hb1n : 1 ≤ B n := hb1 n hn; have hqprime : (Nat.minFac (D n)).Prime := Nat.minFac_prime (by have := hD2n; omega); have hq2 : 2 ≤ Nat.minFac (D n) := hqprime.two_le; have hDne : D n ≠ 0 := by omega
    have hDpos : 0 < D n := by omega
    have hDle : D n ≤ x := by have hmem := Finset.mem_Ioc.mp (hS n hn); have : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by omega); rw [hbd n hn] at this; omega
    have hxD : (D n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hDle
    have hxle : (x : ℝ) ≤ z ^ 30 := by
      have hxpos : 0 < (x : ℝ) := by
        have := Finset.mem_Ioc.mp (hS n hn)
        -- n ≤ x and n ≥ 1 since x - y ≤ x
        have hxn : n ≤ x := this.2; have hn1 : 1 ≤ n := by have h0 : 0 ≤ x - y := Nat.zero_le _; omega
        have : 1 ≤ x := le_trans hn1 hxn; exact_mod_cast (by omega : 0 < x)
      rw [← Real.log_le_log_iff hxpos (by positivity)]; rw [Real.log_pow]
      calc Real.log (x : ℝ) ≤ 30 * Real.log z := hlogx
        _ = 30 * Real.log z := rfl
    have hq60 : (D n : ℝ) < ((Nat.minFac (D n) : ℝ)) ^ 60 := by
      have hsqzpow : (sqz : ℝ) ^ 60 = z ^ 30 := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 60, ← Real.rpow_mul hzpos.le, ← Real.rpow_natCast z 30]; congr 1; norm_num
      have h1 : sqz ^ 60 < ((Nat.minFac (D n) : ℝ)) ^ 60 := pow_lt_pow_left₀ hqgt hsqzpos.le (by norm_num)
      calc (D n : ℝ) ≤ z ^ 30 := hxD.trans hxle
        _ = sqz ^ 60 := hsqzpow.symm
        _ < ((Nat.minFac (D n) : ℝ)) ^ 60 := h1
    have hall : ∀ p : ℕ, p.Prime → p ∣ D n → Nat.minFac (D n) ≤ p := by intro p hp hpd; exact Nat.minFac_le_of_dvd hp.two_le hpd
    have hpowlen := factorlist_prod_ge_pow_z8w3q hq2 hDne hall; have hlenlt : (D n).primeFactorsList.length < 60 := by
      have hq1 : 1 < Nat.minFac (D n) := by omega
      by_contra hnot; have hge : 60 ≤ (D n).primeFactorsList.length := by omega
      have hqpowle : ((Nat.minFac (D n) : ℝ)) ^ 60 ≤ ((Nat.minFac (D n) : ℝ)) ^ (D n).primeFactorsList.length := by
        have hbase : (1 : ℝ) ≤ (Nat.minFac (D n) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.minFac (D n))
        exact pow_le_pow_right₀ hbase hge
      have hcast : ((Nat.minFac (D n) : ℝ)) ^ (D n).primeFactorsList.length ≤ (D n : ℝ) := by exact_mod_cast hpowlen
      linarith
    calc ((D n).divisors.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ (D n).primeFactorsList.length := card_divisors_sq_le_four_pow_length_z8w3q (D n)
      _ ≤ (4 : ℝ) ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfn : ∀ n ∈ S, ((n.divisors.card : ℝ)) ^ 2 ≤ (((B n).divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 := by
    intro n hn
    calc ((n.divisors.card : ℝ)) ^ 2 = (((B n * D n).divisors.card : ℝ)) ^ 2 := by rw [hbd n hn]
      _ = (((B n).divisors.card : ℝ)) ^ 2 * (((D n).divisors.card : ℝ)) ^ 2 := dvd_card_sq_mul_z8w3q (hcop n hn)
      _ ≤ (((B n).divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 := by
          have hB0 : 0 ≤ (((B n).divisors.card : ℝ)) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (hfD n hn) hB0
  let Tfun : ℕ → Finset ℕ := fun b =>
    (Finset.Ioc ((x - y) / b) (x / b)).filter
      (fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ sqz → ¬ p ∣ d)
  let T : Finset (Σ _ : ℕ, ℕ) := Finset.sigma (Finset.Icc 1 (Nat.floor z)) Tfun; let e : ℕ → (Σ _ : ℕ, ℕ) := fun n => ⟨B n, D n⟩; have hmap : Set.MapsTo e (S : Set ℕ) (T : Finset (Σ _ : ℕ, ℕ)) := by
    intro n hn; have hb1n := hb1 n hn; have hbzR : (B n : ℝ) ≤ z := hbz n hn; have hbfloor : B n ≤ Nat.floor z := Nat.le_floor hbzR; have hmem := Finset.mem_Ioc.mp (hS n hn); have hbdn := hbd n hn; have hbdIoc : x - y < B n * D n ∧ B n * D n ≤ x := by
      constructor
      · rw [hbdn]; exact hmem.1
      · rw [hbdn]; exact hmem.2
    have hBpos : 0 < B n := by have := hb1 n hn; omega
    have hwin := (mem_Ioc_div_iff_mul_mem_Ioc_z8w3q (x := x) (y := y) (b := B n)
      (d := D n) hBpos).mpr hbdIoc
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hb1n, hbfloor⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hwin, ?_⟩
      intro p hp hpsqz hpd; have hle : Nat.minFac (D n) ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd; have hleR : (Nat.minFac (D n) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      linarith [hq n hn]
  have hmapimg : Finset.image e S ⊆ T := by intro q hq; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq; exact hmap hn
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq; have hB : B n1 = B n2 := congrArg Sigma.fst heq; have hD : D n1 = D n2 := congrArg Sigma.snd heq
    calc n1 = B n1 * D n1 := (hbd n1 hn1).symm
      _ = B n2 * D n2 := by rw [hB, hD]
      _ = n2 := hbd n2 hn2
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun q => (((q.1).divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60; have hsum1 : ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2 ≤ ∑ q ∈ T, g q := by
    apply Finset.sum_le_sum_of_injOn e hinj hmapimg
    · intro n hn; exact hfn n hn
    · intro q hq _; positivity
  have hsigma : ∑ q ∈ T, g q = ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (((Tfun b).card : ℕ) : ℝ)) := by
    dsimp only [T, g]; rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro b hb; have hconst : ∀ s ∈ Tfun b, g (Sigma.mk b s) = ((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 := by intro s hs; dsimp only [g]
    calc ∑ x ∈ Tfun b, g (Sigma.mk b x) = ∑ x ∈ Tfun b, ((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 := Finset.sum_congr rfl (by intro s hs; exact hconst s hs)
      _ = ((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * ((Tfun b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbound : ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (((Tfun b).card : ℕ) : ℝ)) ≤ ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) := by
    apply Finset.sum_le_sum; intro b hb; have hb1b : 1 ≤ b := (Finset.mem_Icc.mp hb).1; have hbpos : 0 < b := by omega
    have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
    have hAB : (x - y) / b ≤ x / b := Nat.div_le_div_right (Nat.sub_le x y); have hroug := rough_count_le_z8w3q ((x - y) / b) (x / b) hAB hsqz2; have hcardeq : (((Finset.Ioc ((x - y) / b) (x / b)).card : ℕ) : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by simp
    have hleT : ((Tfun b).card : ℝ) ≤ 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3 := by simpa only [Tfun] using hroug
    have hdiff : ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      have hmult := card_dvd_window_le_z8w3q x y b hyx hbpos; have hcardmul : (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by rw [card_multiples_Ioc_z8w3q (x - y) x b (by omega) hbpos]
      rwa [← hcardmul]
    have hlogpos : 0 < Real.log sqz := by linarith
    have hle2 : 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log sqz ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz := by apply div_le_div_of_nonneg_right _ hlogpos.le; linarith
    have hcardle : ((Tfun b).card : ℝ) ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3 := by linarith
    apply mul_le_mul_of_nonneg_left hcardle; positivity
  -- now bound the b-sum
  set Zf : ℕ := Nat.floor z with hZfdef; have hZf_pos : 1 ≤ Zf := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hz0 : z < 1 := by have := Nat.floor_eq_zero.mp h0; exact this
    linarith)
  have hZf_le : (Zf : ℝ) ≤ z := Nat.floor_le hzpos.le; have hlogZ : Real.log Zf ≤ Real.log z := Real.log_le_log (by exact_mod_cast hZf_pos) hZf_le; have hsumdiv := sum_f_div_le_z8w3q Zf; have hsumI := sum_f_Icc_le_z8w3q Zf; have hdivbound : ∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ) ≤ (1 + Real.log z) ^ 4 := by
    refine hsumdiv.trans ?_
    have h1 : 0 ≤ 1 + Real.log Zf := by have : 0 ≤ Real.log Zf := Real.log_nonneg (by exact_mod_cast hZf_pos); linarith
    exact pow_le_pow_left₀ h1 (by linarith [hlogZ]) 4
  have hsumIbound : ∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 ≤ z * (1 + Real.log z) ^ 4 := by
    refine hsumI.trans ?_
    have h1 : 0 ≤ 1 + Real.log Zf := by have : 0 ≤ Real.log Zf := Real.log_nonneg (by exact_mod_cast hZf_pos); linarith
    have h2 : (1 + Real.log Zf) ^ 4 ≤ (1 + Real.log z) ^ 4 := pow_le_pow_left₀ h1 (by linarith [hlogZ]) 4; exact mul_le_mul hZf_le h2 (by positivity) hzpos.le
  -- split the sum into main / rest
  have hsplit : ∑ b ∈ Finset.Icc 1 Zf, (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) = (4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) + (4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) := by
    have h1 : (4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) = ∑ b ∈ Finset.Icc 1 Zf, ((4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + ((b.divisors.card : ℝ)) ^ 2)) := by rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; ring
    have h2 : (4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) = ∑ b ∈ Finset.Icc 1 Zf, ((4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * ((b.divisors.card : ℝ)) ^ 2) := by rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; ring
  have hlogsqz_le : Real.log sqz ≤ Real.log z := by rw [hsqzlog]; linarith
  have hA : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) ≤ (1 + Real.log z) ^ 4 := hdivbound; have hB : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) ≤ z * (1 + Real.log z) ^ 4 := hsumIbound; have hz_le_z32 : z ≤ z ^ (3 / 2 : ℝ) := by
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have h1logz : 1 ≤ (1 + Real.log z) ^ 7 := by
    have h0 : 1 ≤ 1 + Real.log z := by linarith
    calc (1 : ℝ) = 1 ^ 7 := by norm_num
      _ ≤ (1 + Real.log z) ^ 7 := pow_le_pow_left₀ (by norm_num) h0 7
  have hz_le_y : z ≤ (y : ℝ) := by
    have h1 : z ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 := by
      calc z ≤ z ^ (3 / 2 : ℝ) := hz_le_z32
        _ = z ^ (3 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 := mul_le_mul_of_nonneg_left h1logz (by positivity)
    exact h1.trans hcut
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hlogzpos : 0 < Real.log z := by linarith
  have hmain : (4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) ≤ (4 : ℝ) ^ 60 * 256 * (y : ℝ) * (Real.log z) ^ 3 := by
    have hlogsqzpos : 0 < Real.log sqz := by linarith
    have hL : (2 : ℝ) / Real.log sqz ≤ 4 / Real.log z := by rw [div_le_div_iff₀ hlogsqzpos hlogzpos]; nlinarith [hsqzlog]
    have hlarge : (y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) ≤ ((y : ℝ) + z) * (1 + Real.log z) ^ 4 := by have h1 := mul_le_mul_of_nonneg_left hA hy0; nlinarith [hB, hy0]
    have hc0 : 0 ≤ (4 : ℝ) ^ 60 := by positivity
    have h12 : (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) ≤ (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 4) := by exact mul_le_mul hL hlarge (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h12 hc0; have h4 : (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 4) ≤ 128 * (y : ℝ) * (Real.log z) ^ 3 := by
      have hlog1 : 1 ≤ Real.log z := hlogz1; have hsum_zy : (y : ℝ) + z ≤ 2 * (y : ℝ) := by linarith
      have hpower : (1 + Real.log z) ^ 4 ≤ 16 * (Real.log z) ^ 4 := by
        have h1 : 1 + Real.log z ≤ 2 * Real.log z := by linarith
        have h2 : (1 + Real.log z) ^ 4 ≤ (2 * Real.log z) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
        calc (1 + Real.log z) ^ 4 ≤ (2 * Real.log z) ^ 4 := h2
          _ = 16 * (Real.log z) ^ 4 := by ring
      have hprod : ((y : ℝ) + z) * (1 + Real.log z) ^ 4 ≤ 32 * (y : ℝ) * (Real.log z) ^ 4 := by have h1 := mul_le_mul hsum_zy hpower (by positivity) (by positivity); nlinarith [hy0]
      calc (4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 4)
          ≤ (4 / Real.log z) * (32 * (y : ℝ) * (Real.log z) ^ 4) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 128 * (y : ℝ) * (Real.log z) ^ 3 := by field_simp; ring
    calc (4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2))
        = (4 : ℝ) ^ 60 * ((2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2))) := by ring
      _ ≤ (4 : ℝ) ^ 60 * ((4 / Real.log z) * (((y : ℝ) + z) * (1 + Real.log z) ^ 4)) := mul_le_mul_of_nonneg_left h12 hc0
      _ ≤ (4 : ℝ) ^ 60 * (128 * (y : ℝ) * (Real.log z) ^ 3) := mul_le_mul_of_nonneg_left h4 hc0
      _ ≤ (4 : ℝ) ^ 60 * 256 * (y : ℝ) * (Real.log z) ^ 3 := by
            have h : 0 ≤ (4 : ℝ) ^ 60 * (y : ℝ) * (Real.log z) ^ 3 := by positivity
            nlinarith
  have herr : (4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) ≤ (4 : ℝ) ^ 60 * (y : ℝ) * (Real.log x) ^ 3 := by
    have hsqz_le_z : sqz ≤ z := by
      have h1 : sqz ^ 2 = z := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hzpos.le]; norm_num
      have h2 : sqz ≤ sqz ^ 2 := by nlinarith [hsqzge1]
      linarith
    have hlogsqz_le : Real.log sqz ≤ Real.log z := by rw [hsqzlog]; linarith
    have h1sqz : 1 + Real.log sqz ≤ 1 + Real.log z := by linarith
    have hpowle : (1 + Real.log sqz) ^ 3 ≤ (1 + Real.log z) ^ 3 := pow_le_pow_left₀ (by linarith) h1sqz 3; have hprod : (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) ≤ z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 := by
      have h1 : sqz * (1 + Real.log sqz) ^ 3 ≤ z ^ (1 / 2 : ℝ) * (1 + Real.log z) ^ 3 := by rw [← hsqzdef]; exact mul_le_mul_of_nonneg_left hpowle hsqzpos.le
      have h2 : (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) ≤ z * (1 + Real.log z) ^ 4 := hB
      calc (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)
          ≤ (z ^ (1 / 2 : ℝ) * (1 + Real.log z) ^ 3) * (z * (1 + Real.log z) ^ 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 := by
            have hzexp : z ^ (3 / 2 : ℝ) = z ^ (1 / 2 : ℝ) * z := by rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hzpos, Real.rpow_one]
            rw [hzexp]; ring
    have hcutL : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 ≤ (y : ℝ) := hcut; have hL1 : 1 ≤ (Real.log x) ^ 3 := by
      have : 1 ≤ Real.log x := le_trans hlogz1 hlogzle
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ (Real.log x) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
    calc (4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)
        = (4 : ℝ) ^ 60 * ((sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) := by ring
      _ ≤ (4 : ℝ) ^ 60 * (y : ℝ) := by apply mul_le_mul_of_nonneg_left (hprod.trans hcutL) (by positivity)
      _ ≤ (4 : ℝ) ^ 60 * (y : ℝ) * (Real.log x) ^ 3 := by
            have hpos : 0 ≤ (4 : ℝ) ^ 60 * (y : ℝ) := by positivity
            have := mul_le_mul_of_nonneg_left hL1 hpos; nlinarith [this]
  have hfinal1 : (4 : ℝ) ^ 60 * 256 * (y : ℝ) * (Real.log z) ^ 3 ≤ (4 : ℝ) ^ 60 * 256 * (y : ℝ) * (Real.log x) ^ 3 := by
    have hpowle : (Real.log z) ^ 3 ≤ (Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) hlogzle 3; have hpos : 0 ≤ (4 : ℝ) ^ 60 * 256 * (y : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hpowle hpos
  calc ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2
      ≤ ∑ q ∈ T, g q := hsum1
    _ = ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (((Tfun b).card : ℕ) : ℝ)) := hsigma
    _ ≤ ∑ b ∈ Finset.Icc 1 (Nat.floor z), (((b.divisors.card : ℝ)) ^ 2 * (4 : ℝ) ^ 60 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log sqz + sqz * (1 + Real.log sqz) ^ 3)) := hbound
    _ = (4 : ℝ) ^ 60 * (2 / Real.log sqz) * ((y : ℝ) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2 / (b : ℝ)) + (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2)) + (4 : ℝ) ^ 60 * (sqz * (1 + Real.log sqz) ^ 3) * (∑ b ∈ Finset.Icc 1 Zf, ((b.divisors.card : ℝ)) ^ 2) := hsplit
    _ ≤ (4 : ℝ) ^ 60 * 256 * (y : ℝ) * (Real.log x) ^ 3 + (4 : ℝ) ^ 60 * (y : ℝ) * (Real.log x) ^ 3 := add_le_add (hmain.trans hfinal1) herr
    _ ≤ (4 : ℝ) ^ 60 * 1024 * (y : ℝ) * (Real.log x) ^ 3 := by
        have hpos : 0 ≤ (4 : ℝ) ^ 60 * (y : ℝ) * (Real.log x) ^ 3 := by positivity
        nlinarith
private lemma classII_count_le_z8w3q
    (x y : ℕ) (z sqz : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x) (hx2 : 2 ≤ x)
    (hzsqz : z = sqz ^ 2) (hsqz2 : 2 ≤ sqz)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ sqz)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hqprime : ∀ n ∈ S, (Nat.minFac (D n)).Prime)
    (hqhi : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) ≤ sqz)
    (hcross : ∀ n ∈ S, z < (B n : ℝ) * ((Nat.minFac (D n) : ℝ) ^ (D n).factorization (Nat.minFac (D n)))) :
    ((S.card : ℕ) : ℝ) ≤ (((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by
  classical
  have hzpos : 0 < z := by rw [hzsqz]; positivity
  have hsqzpos : 0 < sqz := by linarith
  have hsqzsq : sqz ^ 2 = z := by rw [hzsqz]
  let Pset : Finset ℕ := (Finset.Icc 1 (Nat.floor sqz)).filter Nat.Prime; let Srange : Finset ℕ := Finset.Icc 1 (Nat.log2 x + 1); let pairF : ℕ → ℕ × ℕ := fun n =>
    (Nat.minFac (D n), (D n).factorization (Nat.minFac (D n)))
  have hMaps : (S : Set ℕ).MapsTo pairF (↑(Pset ×ˢ Srange) : Set (ℕ × ℕ)) := by
    intro n hn; have hpp : (Nat.minFac (D n)).Prime := hqprime n hn; have hpd : Nat.minFac (D n) ∣ D n := Nat.minFac_dvd (D n); have hDne : D n ≠ 0 := by
      intro h0; have hmem := Finset.mem_Ioc.mp (hS n hn); have hBpos : 0 < B n := by have := hb1 n hn; omega
      have hprod : B n * D n = n := hbd n hn; rw [h0, mul_zero] at hprod; have h0le : 0 ≤ x - y := Nat.zero_le _; omega
    have hlefloor : Nat.minFac (D n) ≤ Nat.floor sqz := Nat.le_floor (hqhi n hn); have hs1 : 1 ≤ (D n).factorization (Nat.minFac (D n)) := hpp.factorization_pos_of_dvd hDne hpd; have hDle : D n ≤ x := by have hmem := Finset.mem_Ioc.mp (hS n hn); have : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by have := hb1 n hn; omega); rw [hbd n hn] at this; omega
    have hmem := Finset.mem_Ioc.mp (hS n hn); have hslog : (D n).factorization (Nat.minFac (D n)) ≤ Nat.log2 x := by
      have hpsle : (Nat.minFac (D n)) ^ ((D n).factorization (Nat.minFac (D n))) ≤ D n := Nat.le_of_dvd (Nat.pos_of_ne_zero hDne)
          ((hpp.pow_dvd_iff_le_factorization hDne).mpr le_rfl)
      have h2sle : 2 ^ ((D n).factorization (Nat.minFac (D n))) ≤ x := by have h1 : 2 ^ ((D n).factorization (Nat.minFac (D n))) ≤ (Nat.minFac (D n)) ^ ((D n).factorization (Nat.minFac (D n))) := Nat.pow_le_pow_left hpp.two_le _; omega
      rw [Nat.log2_eq_log_two]; have hx0 : x ≠ 0 := by omega
      exact (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr h2sle
    have hmemprod : pairF n ∈ (Pset ×ˢ Srange : Finset (ℕ × ℕ)) := by
      rw [Finset.mem_product]; constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hlefloor⟩, hpp⟩
      · dsimp only [pairF]; exact Finset.mem_Icc.mpr ⟨hs1, by omega⟩
    exact Finset.mem_coe.mpr hmemprod
  have hcardeq := Finset.card_eq_sum_card_fiberwise hMaps; have hterm : ∀ p ∈ Pset, ∀ s ∈ Srange, (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) ≤ if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0 := by
    intro p hp s hs
    by_cases hcond : sqz < (p : ℝ) ^ s
    · rw [if_pos hcond]
      have hpP := Finset.mem_filter.mp hp; have hpp : p.Prime := hpP.2; have hp2 : 2 ≤ p := hpp.two_le; have hp0 : p ≠ 0 := hpp.ne_zero; have hsub : S.filter (fun n => pairF n = (p, s)) ⊆
          (Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n) := by
        intro n hn; have hnf := Finset.mem_filter.mp hn; have hpair := hnf.2; have hp_eq : Nat.minFac (D n) = p := congrArg Prod.fst hpair; have hs_eq : (D n).factorization (Nat.minFac (D n)) = s := congrArg Prod.snd hpair; have hpD : p ∣ D n := by rw [← hp_eq]; exact Nat.minFac_dvd (D n)
        have hDne : D n ≠ 0 := by
          intro h0; have hmemS := hS n hnf.1; have hBpos : 0 < B n := by have := hb1 n hnf.1; omega
          have hbdn := hbd n hnf.1; rw [h0, mul_zero] at hbdn; have h0le : 0 ≤ x - y := Nat.zero_le _; have hI := Finset.mem_Ioc.mp hmemS; omega
        have hpsdvdD : p ^ s ∣ D n := by rw [← hp_eq, ← hs_eq]; exact ((hqprime n hnf.1).pow_dvd_iff_le_factorization hDne).mpr le_rfl
        have hdn : p ^ s ∣ n := by rw [← hbd n hnf.1]; exact dvd_mul_of_dvd_right hpsdvdD (B n)
        exact Finset.mem_filter.mpr ⟨hS n hnf.1, hdn⟩
      have hcardle : ((S.filter (fun n => pairF n = (p, s))).card : ℕ) ≤ ((Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n)).card := Finset.card_le_card hsub; have hcastle : (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) ≤ (((Finset.Ioc (x - y) x).filter (fun n => p ^ s ∣ n)).card : ℝ) := by exact_mod_cast hcardle
      have hpspos : 0 < p ^ s := pow_pos hpp.pos s; have hbound := card_dvd_window_le_z8w3q x y (p ^ s) hyx hpspos; have hcastps : ((p ^ s : ℕ) : ℝ) = (p : ℝ) ^ s := by push_cast; ring
      rw [hcastps] at hbound; exact hcastle.trans hbound
    · rw [if_neg hcond]
      have hempty : S.filter (fun n => pairF n = (p, s)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; have hnf := Finset.mem_filter.mp hn; have hp_eq : Nat.minFac (D n) = p := congrArg Prod.fst hnf.2; have hs_eq : (D n).factorization (Nat.minFac (D n)) = s := congrArg Prod.snd hnf.2; have hcrossn := hcross n hnf.1; have hbzn := hbz n hnf.1; have hBpos : (0 : ℝ) < (B n : ℝ) := by exact_mod_cast (by have := hb1 n hnf.1; omega : 0 < B n)
        have hpsgt : sqz < (p : ℝ) ^ s := by
          have hcrossn' : z < (B n : ℝ) * (p : ℝ) ^ s := by
            have h := hcrossn; rw [hp_eq] at h; have hs_eq' : (D n).factorization p = s := by rw [← hp_eq]; exact hs_eq
            rw [hs_eq'] at h; simpa using h
          by_contra hle; push Not at hle; have hprodle : (B n : ℝ) * (p : ℝ) ^ s ≤ sqz * sqz := mul_le_mul hbzn hle (by positivity) hsqzpos.le; have hsq2 : sqz * sqz = z := by rw [hzsqz]; ring
          linarith [hcrossn', hprodle, hsq2]
        exact hcond hpsgt
      rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hsum_le : (((S.card : ℕ) : ℝ)) ≤ ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := by
    calc (((S.card : ℕ) : ℝ)) = ∑ x ∈ (Pset ×ˢ Srange : Finset (ℕ × ℕ)), (((S.filter (fun n => pairF n = x)).card : ℕ) : ℝ) := by
          have h := congrArg (fun z : ℕ => (z : ℝ)) (Finset.card_eq_sum_card_fiberwise hMaps); simpa using h
      _ = ∑ p ∈ Pset, ∑ s ∈ Srange, (((S.filter (fun n => pairF n = (p, s))).card : ℕ) : ℝ) := by rw [Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun s hs => hterm p hp s hs))
  -- split Pset into small and large
  let Psmall : Finset ℕ := Pset.filter (fun p => (p : ℝ) ^ 2 ≤ sqz); let Plarge : Finset ℕ := Pset.filter (fun p => ¬ (p : ℝ) ^ 2 ≤ sqz); have hsplit : ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) = ∑ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) + ∑ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := by rw [Finset.sum_filter_add_sum_filter_not Pset (fun p => (p : ℝ) ^ 2 ≤ sqz)]
  have hlenS : (Srange.card : ℝ) = ((Nat.log2 x + 1 : ℕ) : ℝ) := by simp [Srange]
  have hPsmall : ∑ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) := by
    have hinner : ∀ p ∈ Psmall, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1) := by
      intro p hp; have htermle : ∀ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((y : ℝ) / sqz + 1) := by
        intro s hs
        by_cases hc : sqz < (p : ℝ) ^ s
        · rw [if_pos hc]
          have hpspos : 0 < (p : ℝ) ^ s := by have := Finset.mem_filter.mp hp; have hpp : p.Prime := (Finset.mem_filter.mp this.1).2; exact pow_pos (by exact_mod_cast hpp.pos) s
          have hinv : ((p : ℝ) ^ s)⁻¹ ≤ sqz⁻¹ := inv_anti₀ hsqzpos hc.le; have h1 : (y : ℝ) / (p : ℝ) ^ s ≤ (y : ℝ) / sqz := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg y)
          linarith
        · rw [if_neg hc]; have h1 : (0 : ℝ) ≤ (y : ℝ) / sqz := div_nonneg (Nat.cast_nonneg y) hsqzpos.le; linarith
      calc ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0)
          ≤ ∑ s ∈ Srange, ((y : ℝ) / sqz + 1) := Finset.sum_le_sum htermle
        _ = ((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ p ∈ Psmall, ∑ s ∈ Srange, _ ≤ ∑ p ∈ Psmall, ((Srange.card : ℝ) * ((y : ℝ) / sqz + 1)) := Finset.sum_le_sum hinner
      _ = (Psmall.card : ℝ) * (((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (sqz ^ (1 / 2 : ℝ)) * (((Srange.card : ℝ)) * ((y : ℝ) / sqz + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); have hsub : Psmall ⊆ Finset.Icc 1 (Nat.floor (sqz ^ (1 / 2 : ℝ))) := by
            intro p hp; have hmem := Finset.mem_filter.mp hp; have hpP := Finset.mem_filter.mp hmem.1; have hsq : (p : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; have hsqdef : sqz ^ (1 / 2 : ℝ) = Real.sqrt sqz := Real.sqrt_eq_rpow sqz ▸ rfl; rw [hsqdef, Real.le_sqrt hp0 hsqzpos.le]; exact hmem.2
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpP.1).1, Nat.le_floor hsq⟩
          have hcard : Psmall.card ≤ Nat.floor (sqz ^ (1 / 2 : ℝ)) := by
            refine (Finset.card_le_card hsub).trans ?_
            simp
          have hcardR : (Psmall.card : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by
            have hcard' : ((Psmall.card : ℕ) : ℝ) ≤ ((Nat.floor (sqz ^ (1 / 2 : ℝ)) : ℕ) : ℝ) := by exact_mod_cast hcard
            exact hcard'.trans (Nat.floor_le (by positivity : (0 : ℝ) ≤ sqz ^ (1 / 2 : ℝ)))
          exact hcardR
      _ = ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) := by ring
  have hPlarge : ∑ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by
    have hinner : ∀ p ∈ Plarge, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by
      intro p hp; have hpP := Finset.mem_filter.mp hp; have hpp : p.Prime := (Finset.mem_filter.mp hpP.1).2; have hp2 : 2 ≤ p := hpp.two_le; have hppos : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
      have hpsqz : (p : ℝ) ≤ sqz := by have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP.1).1).2; exact_mod_cast (Nat.le_floor_iff hsqzpos.le |>.mp hle)
      have hnot2 : ¬ (p : ℝ) ^ 2 ≤ sqz := hpP.2; have htermle : ∀ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) ≤ ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by
        intro s hs
        by_cases hc : sqz < (p : ℝ) ^ s
        · rw [if_pos hc]
          have hs2 : 2 ≤ s := by
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1; by_contra hlt; have hs_eq1 : s = 1 := by omega
            subst s; simp only [pow_one] at hc; linarith [hpsqz, hc]
          have hp1R : (1 : ℝ) ≤ (p : ℝ) := by
            have h1 : (1 : ℕ) ≤ p := by omega
            exact_mod_cast h1
          have hpowle : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp1R hs2; have h1 : ((p : ℝ) ^ 2)⁻¹ ≥ ((p : ℝ) ^ s)⁻¹ := inv_anti₀ (pow_pos hppos 2) hpowle; have h2 : (y : ℝ) / (p : ℝ) ^ s ≤ (y : ℝ) / (p : ℝ) ^ 2 := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg y)
          linarith
        · rw [if_neg hc]; have h1 : (0 : ℝ) ≤ (y : ℝ) / (p : ℝ) ^ 2 := div_nonneg (Nat.cast_nonneg y) (pow_nonneg hppos.le 2); linarith
      calc ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0)
          ≤ ∑ s ∈ Srange, ((y : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum htermle
        _ = ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ p ∈ Plarge, ∑ s ∈ Srange, _ ≤ ∑ p ∈ Plarge, ((Srange.card : ℝ) * ((y : ℝ) / (p : ℝ) ^ 2 + 1)) := Finset.sum_le_sum hinner
      _ = ((Srange.card : ℝ)) * ((y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ)) := by
          have hsum : ∑ p ∈ Plarge, ((y : ℝ) / (p : ℝ) ^ 2 + 1) = (y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ) := by
            rw [Finset.sum_add_distrib]; congr 1
            · rw [show ∑ x ∈ Plarge, (y : ℝ) / (x : ℝ) ^ 2 = ∑ x ∈ Plarge, (y : ℝ) * ((x : ℝ) ^ 2)⁻¹ by
                apply Finset.sum_congr rfl; intro x hx; rw [div_eq_mul_inv]]
              rw [← Finset.mul_sum]
            · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          calc ∑ p ∈ Plarge, ((Srange.card : ℝ)) * ((y : ℝ) / (p : ℝ) ^ 2 + 1)
              = ((Srange.card : ℝ)) * ∑ p ∈ Plarge, ((y : ℝ) / (p : ℝ) ^ 2 + 1) := by rw [Finset.mul_sum]
            _ = ((Srange.card : ℝ)) * ((y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ)) := by rw [hsum]
      _ ≤ ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); set M : ℕ := Nat.floor (sqz ^ (1 / 2 : ℝ)) with hM; have hM1 : 1 ≤ M := by
            have h1 : (1 : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by
              have : (1 : ℝ) ≤ sqz := by linarith
              exact Real.one_le_rpow this (by norm_num)
            have h1' : ((1 : ℕ) : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := by simpa using h1
            exact Nat.le_floor h1'
          have hsqrpos : 0 < sqz ^ (1 / 2 : ℝ) := by positivity
          have hPlarge_sub : Plarge ⊆ Finset.Icc (M + 1) (Nat.floor sqz) := by
            intro p hp; have hpP := Finset.mem_filter.mp hp; have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hpP.1).1; have hpgt : (sqz ^ (1 / 2 : ℝ)) < (p : ℝ) := by
              by_contra hle; push Not at hle; have h2 : (p : ℝ) ^ 2 ≤ (sqz ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2; have h3 : (sqz ^ (1 / 2 : ℝ)) ^ 2 = sqz := by rw [← Real.rpow_natCast (sqz ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hsqzpos.le]; norm_num
              exact hpP.2 (by linarith)
            have hpgtM : M < p := by by_contra hle; push Not at hle; have hMle : (M : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := Nat.floor_le hsqrpos.le; have hpR : (p : ℝ) ≤ sqz ^ (1 / 2 : ℝ) := le_trans (by exact_mod_cast hle) hMle; linarith
            exact Finset.mem_Icc.mpr ⟨by omega, hpIcc.2⟩
          have hsumtail : ∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) := by
            have h1 : ∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Icc (M + 1) (Nat.floor sqz), ((n : ℝ) ^ 2)⁻¹ := by apply Finset.sum_le_sum_of_subset_of_nonneg hPlarge_sub; intro n hn _; positivity
            exact h1.trans (sum_inv_sq_tail_le_z8w3q M (Nat.floor sqz) hM1)
          have hMge : (sqz ^ (1 / 2 : ℝ)) / 2 ≤ (M : ℝ) := by
            by_cases h2 : (2 : ℝ) ≤ sqz ^ (1 / 2 : ℝ)
            · have hlt := Nat.lt_floor_add_one (sqz ^ (1 / 2 : ℝ)); have hMcast : (sqz ^ (1 / 2 : ℝ)) < (M : ℝ) + 1 := hlt; linarith
            · push Not at h2
              have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
              linarith
          have hMinv : 1 / (M : ℝ) ≤ 2 * (sqz ^ (1 / 2 : ℝ))⁻¹ := by
            have hpos : 0 < (sqz ^ (1 / 2 : ℝ)) / 2 := by positivity
            have h1 := one_div_le_one_div_of_le hpos hMge; have h2 : 1 / ((sqz ^ (1 / 2 : ℝ)) / 2) = 2 * (sqz ^ (1 / 2 : ℝ))⁻¹ := by rw [one_div_div]; ring
            rwa [h2] at h1
          have hPcard : ((Plarge.card : ℕ) : ℝ) ≤ sqz := by
            have hsub : Plarge ⊆ Finset.Icc 1 (Nat.floor sqz) := by intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hcard : Plarge.card ≤ Nat.floor sqz := by exact (Finset.card_le_card hsub).trans (by simp)
            have hcard' : ((Plarge.card : ℕ) : ℝ) ≤ ((Nat.floor sqz : ℕ) : ℝ) := by exact_mod_cast hcard
            exact hcard'.trans (Nat.floor_le hsqzpos.le)
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have h1 := mul_le_mul_of_nonneg_left (hsumtail.trans hMinv) hy0; have h2 : (y : ℝ) * (∑ p ∈ Plarge, ((p : ℝ) ^ 2)⁻¹) + (Plarge.card : ℝ) ≤ 2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz := by linarith
          exact h2
  have hpow : (sqz : ℝ) ^ (1 / 2 : ℝ) / sqz = sqz ^ (-(1 / 2) : ℝ) := by rw [div_eq_mul_inv, ← Real.rpow_neg_one sqz, ← Real.rpow_add hsqzpos]; congr 1; norm_num
  have hPsmall' : ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) = ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) := by
    congr 1
    calc sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)
        = sqz ^ (1 / 2 : ℝ) * (y : ℝ) / sqz + sqz ^ (1 / 2 : ℝ) := by ring
      _ = (sqz ^ (1 / 2 : ℝ) / sqz) * (y : ℝ) + sqz ^ (1 / 2 : ℝ) := by ring
      _ = sqz ^ (-(1 / 2) : ℝ) * (y : ℝ) + sqz ^ (1 / 2 : ℝ) := by rw [hpow]
      _ = (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ) := by ring
  have hexpand : ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) ≤ ((Srange.card : ℝ)) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by
    have hsqrt_inv : (sqz ^ (1 / 2 : ℝ))⁻¹ = sqz ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_neg hsqzpos.le]
    have hsqrt_le : sqz ^ (1 / 2 : ℝ) ≤ sqz := by
      have h1 : (1 : ℝ) ≤ sqz := by linarith
      calc sqz ^ (1 / 2 : ℝ) ≤ sqz ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = sqz := Real.rpow_one sqz
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hsq0 : 0 ≤ sqz ^ (-(1 / 2) : ℝ) := by positivity
    have hlen0 : (0 : ℝ) ≤ (Srange.card : ℝ) := by positivity
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hlen0; have hA : (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ) + (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) ≤ 4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz := by rw [hsqrt_inv]; nlinarith [hy0, hsq0, hsqrt_le]
    exact hA
  calc (((S.card : ℕ) : ℝ)) ≤ ∑ p ∈ Pset, ∑ s ∈ Srange, (if sqz < (p : ℝ) ^ s then (y : ℝ) / (p : ℝ) ^ s + 1 else 0) := hsum_le
    _ = ∑ p ∈ Psmall, _ + ∑ p ∈ Plarge, _ := hsplit
    _ ≤ ((Srange.card : ℝ)) * (sqz ^ (1 / 2 : ℝ) * ((y : ℝ) / sqz + 1)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := add_le_add hPsmall hPlarge
    _ = ((Srange.card : ℝ)) * ((y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + sqz ^ (1 / 2 : ℝ)) + ((Srange.card : ℝ)) * (2 * (y : ℝ) * (sqz ^ (1 / 2 : ℝ))⁻¹ + sqz) := by rw [hPsmall']
    _ ≤ ((Srange.card : ℝ)) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := hexpand
    _ = (((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) := by rw [hlenS]
private lemma sigma_rough_bound_z8w3q
    (x y : ℕ) (u : ℝ) (hu2 : 2 ≤ u) (hyx : y ≤ x)
    (Kd : ℝ) (hKd0 : 0 ≤ Kd)
    (B D : ℕ → ℕ) (S Bset : Finset ℕ)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbB : ∀ n ∈ S, B n ∈ Bset)
    (hbB1 : ∀ b ∈ Bset, 1 ≤ b)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hcop : ∀ n ∈ S, Nat.Coprime (B n) (D n))
    (hD2 : ∀ n ∈ S, 2 ≤ D n)
    (hDrough : ∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ D n)
    (hfD : ∀ n ∈ S, ((D n).divisors.card : ℝ) ^ 2 ≤ Kd) :
    ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2 ≤ Kd * ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2) * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := by
  classical
  have hu1 : 1 < u := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos hu1; have hfn : ∀ n ∈ S, ((n.divisors.card : ℝ)) ^ 2 ≤ (((B n).divisors.card : ℝ)) ^ 2 * Kd := by
    intro n hn
    calc ((n.divisors.card : ℝ)) ^ 2 = (((B n * D n).divisors.card : ℝ)) ^ 2 := by rw [hbd n hn]
      _ = (((B n).divisors.card : ℝ)) ^ 2 * (((D n).divisors.card : ℝ)) ^ 2 := dvd_card_sq_mul_z8w3q (hcop n hn)
      _ ≤ (((B n).divisors.card : ℝ)) ^ 2 * Kd := by
          have hB0 : 0 ≤ (((B n).divisors.card : ℝ)) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (hfD n hn) hB0
  let Tfun : ℕ → Finset ℕ := fun b =>
    (Finset.Ioc ((x - y) / b) (x / b)).filter
      (fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ d)
  let T : Finset (Σ _ : ℕ, ℕ) := Finset.sigma Bset Tfun; let e : ℕ → (Σ _ : ℕ, ℕ) := fun n => ⟨B n, D n⟩; have hmap : Set.MapsTo e (S : Set ℕ) (T : Finset (Σ _ : ℕ, ℕ)) := by
    intro n hn; have hmem := Finset.mem_Ioc.mp (hS n hn); have hbdIoc : x - y < B n * D n ∧ B n * D n ≤ x := by
      constructor
      · rw [hbd n hn]; exact hmem.1
      · rw [hbd n hn]; exact hmem.2
    have hwin := (mem_Ioc_div_iff_mul_mem_Ioc_z8w3q (x := x) (y := y) (b := B n)
      (d := D n) (by have := hb1 n hn; omega)).mpr hbdIoc
    refine Finset.mem_sigma.mpr ⟨hbB n hn, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hwin, hDrough n hn⟩
  have hmapimg : Finset.image e S ⊆ T := by intro q hq; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq; exact hmap hn
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq; have hB : B n1 = B n2 := congrArg Sigma.fst heq; have hD : D n1 = D n2 := congrArg Sigma.snd heq
    calc n1 = B n1 * D n1 := (hbd n1 hn1).symm
      _ = B n2 * D n2 := by rw [hB, hD]
      _ = n2 := hbd n2 hn2
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun q => (((q.1).divisors.card : ℝ)) ^ 2 * Kd; have hsum1 : ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2 ≤ ∑ q ∈ T, g q := by
    apply Finset.sum_le_sum_of_injOn e hinj hmapimg
    · intro n hn; exact hfn n hn
    · intro q hq _; positivity
  have hsigma : ∑ q ∈ T, g q = ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (Kd * (((Tfun b).card : ℕ) : ℝ))) := by
    dsimp only [T, g]; rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro b hb; have hconst : ∀ s ∈ Tfun b, g (Sigma.mk b s) = ((b.divisors.card : ℝ)) ^ 2 * Kd := by intro s hs; dsimp only [g]
    calc ∑ x ∈ Tfun b, g (Sigma.mk b x) = ∑ x ∈ Tfun b, ((b.divisors.card : ℝ)) ^ 2 * Kd := Finset.sum_congr rfl (by intro s hs; exact hconst s hs)
      _ = ((b.divisors.card : ℝ)) ^ 2 * Kd * ((Tfun b).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ((b.divisors.card : ℝ)) ^ 2 * (Kd * ((Tfun b).card : ℝ)) := by ring
  have hbound : ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (Kd * (((Tfun b).card : ℕ) : ℝ))) ≤ ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3))) := by
    apply Finset.sum_le_sum; intro b hb; have hbpos : 0 < b := by have := hbB1 b hb; omega
    have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
    have hAB : (x - y) / b ≤ x / b := Nat.div_le_div_right (Nat.sub_le x y); have hroug := rough_count_le_z8w3q ((x - y) / b) (x / b) hAB hu2; have hleT : ((Tfun b).card : ℝ) ≤ 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log u + u * (1 + Real.log u) ^ 3 := by simpa only [Tfun] using hroug
    have hdiff : ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      have hmult := card_dvd_window_le_z8w3q x y b hyx hbpos; have hcardmul : (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) = (((x / b) - ((x - y) / b) : ℕ) : ℝ) := by rw [card_multiples_Ioc_z8w3q (x - y) x b (by omega) hbpos]
      rwa [← hcardmul]
    have hle2 : 2 * ((((x / b) - ((x - y) / b) : ℕ)) : ℝ) / Real.log u ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u := by apply div_le_div_of_nonneg_right _ hlogu.le; linarith
    have hcardle : ((Tfun b).card : ℝ) ≤ 2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3 := by linarith
    calc (((b.divisors.card : ℝ)) ^ 2 * (Kd * (((Tfun b).card : ℕ) : ℝ)))
        = (((b.divisors.card : ℝ)) ^ 2 * Kd) * ((Tfun b).card : ℝ) := by ring
      _ ≤ (((b.divisors.card : ℝ)) ^ 2 * Kd) * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := mul_le_mul_of_nonneg_left hcardle (by positivity)
      _ = (((b.divisors.card : ℝ)) ^ 2) * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3)) := by ring
  calc ∑ n ∈ S, ((n.divisors.card : ℝ)) ^ 2
      ≤ ∑ q ∈ T, g q := hsum1
    _ = ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (Kd * (((Tfun b).card : ℕ) : ℝ))) := hsigma
    _ ≤ ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (Kd * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3))) := hbound
    _ = Kd * ∑ b ∈ Bset, (((b.divisors.card : ℝ)) ^ 2 * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb; ring
private lemma classIII_count_le_z8w3q
    (x y : ℕ) (z sqz w : ℝ) (B D : ℕ → ℕ) (S : Finset ℕ)
    (hyx : y ≤ x)
    (hzsqz : z = sqz ^ 2)
    (hsqz1 : 1 ≤ sqz)
    (hlogz1 : 1 ≤ Real.log z)
    (hwlog : 2 ≤ Real.log w)
    (hS : ∀ n ∈ S, n ∈ Finset.Ioc (x - y) x)
    (hb1 : ∀ n ∈ S, 1 ≤ B n)
    (hbz : ∀ n ∈ S, (B n : ℝ) ≤ z)
    (hbd : ∀ n ∈ S, B n * D n = n)
    (hbgt : ∀ n ∈ S, sqz < (B n : ℝ))
    (hqlo : ∀ n ∈ S, 1 ≤ Nat.minFac (D n)) -- unused placeholder
    (hqle : ∀ n ∈ S, (Nat.minFac (D n) : ℝ) ≤ w)
    (hqprime : ∀ n ∈ S, (Nat.minFac (D n)).Prime)
    (hallpr : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ B n → p < Nat.minFac (D n))
    (Csm Crp : ℝ) (hCsm0 : 0 ≤ Csm) (hCrp0 : 0 ≤ Crp)
    (hsmooth : ∀ N U : ℕ, 1 ≤ N → 2 ≤ U → (((Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ U)).card : ℝ)
        ≤ Csm * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)))
    (hrpows : ∀ N : ℕ, 2 ≤ N → ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹
        ≤ Crp * (Real.log N * (N : ℝ) ^ (2 / 3 : ℝ)))
    (hfloorw2 : 2 ≤ Nat.floor w)
    (hfloorz1 : 1 ≤ Nat.floor z)
    (hsmall : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ Real.log z / 24) :
    ((S.card : ℕ) : ℝ) ≤ 2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)) := by
  classical
  have hzpos : 0 < z := by rw [hzsqz]; positivity
  have hsqzpos : 0 < sqz := by linarith
  have hwpos : 0 < w := by by_contra hw; push Not at hw; rw [Nat.floor_of_nonpos hw] at hfloorw2; omega
  let Bset : Finset ℕ := (Finset.Ioc (Nat.floor sqz) (Nat.floor z)).filter
    (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ w)
  have hBsetCard : ((Bset.card : ℕ) : ℝ) ≤ Csm * z ^ (3 / 8 : ℝ) := by
    have hsubcard : ((Bset.card : ℕ) : ℝ) ≤ (((Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w)).card : ℝ) := by
      have hsub : Bset ⊆ (Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w) := by
        intro b hb; have hmem := Finset.mem_filter.mp hb; have hI := Finset.mem_Ioc.mp hmem.1; refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hI.2⟩, ?_⟩
        intro p hp hpb; exact Nat.le_floor (hmem.2 p hp hpb)
      exact_mod_cast Finset.card_le_card hsub
    have hs := hsmooth (Nat.floor z) (Nat.floor w) hfloorz1 hfloorw2; have hlogw_le : Real.log (Nat.floor w : ℝ) ≤ Real.log w := Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.floor w)) (Nat.floor_le hwpos.le); have hflo2 : (0 : ℝ) ≤ Real.log (Nat.floor w : ℝ) := by apply Real.log_nonneg; exact_mod_cast (by omega : 1 ≤ Nat.floor w)
    have hfl_ge2 : 2 ≤ Nat.floor w := hfloorw2; have hsum1 : ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ := le_rfl; have hflpow : (Real.log (Nat.floor w : ℝ)) * ((Nat.floor w : ℝ) ^ (2 / 3 : ℝ)) ≤ Real.log w * w ^ (2 / 3 : ℝ) := by have h1 : (Real.log (Nat.floor w : ℝ)) ≤ Real.log w := hlogw_le; have h2 : ((Nat.floor w : ℝ) ^ (2 / 3 : ℝ)) ≤ w ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (Nat.floor_le hwpos.le) (by norm_num); exact mul_le_mul h1 h2 (by positivity) (by linarith)
    have hrp := hrpows (Nat.floor w) hfloorw2; have hsumle : ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ Crp * (Real.log w * w ^ (2 / 3 : ℝ)) := hrp.trans (mul_le_mul_of_nonneg_left hflpow hCrp0); have hexp_le : Real.exp (5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)) ≤ z ^ (1 / 24 : ℝ) := by
      have h1 : 5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹) ≤ Real.log z / 24 := by have := mul_le_mul_of_nonneg_left hsumle (by norm_num : (0 : ℝ) ≤ 5); linarith [hsmall]
      calc Real.exp (5 * ∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹)
          ≤ Real.exp (Real.log z / 24) := Real.exp_le_exp.mpr h1
        _ = z ^ (1 / 24 : ℝ) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
    have hN : ((Nat.floor z : ℕ) : ℝ) ≤ z := Nat.floor_le hzpos.le; have hNpow : ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ z ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by norm_num); have h2 : ((Finset.Icc 1 (Nat.floor z)).filter
          (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.floor w)).card ≤ Csm * z ^ (3 / 8 : ℝ) := by
      refine (hs.trans ?_)
      have hposC : (0 : ℝ) ≤ Csm := hCsm0
      calc Csm * ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) * Real.exp (5 * (∑ p ∈ (Finset.Icc 1 (Nat.floor w)).filter Nat.Prime, ((p : ℝ) ^ (1 / 3 : ℝ))⁻¹))
          ≤ Csm * ((Nat.floor z : ℕ) : ℝ) ^ (1 / 3 : ℝ) * z ^ (1 / 24 : ℝ) := by apply mul_le_mul_of_nonneg_left hexp_le; positivity
        _ ≤ Csm * z ^ (1 / 3 : ℝ) * z ^ (1 / 24 : ℝ) := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_left hNpow hCsm0
        _ = Csm * z ^ (3 / 8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hzpos]; congr 2; norm_num
    exact_mod_cast hsubcard.trans (by exact_mod_cast h2)
  have hcount : ((S.card : ℕ) : ℝ) ≤ ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := by
    let bmap : ℕ → ℕ := fun n => B n; have hmaps : (S : Set ℕ).MapsTo bmap Bset := by
      intro n hn; have hI := Finset.mem_Ioc.mp (hS n hn); have hbgt := hbgt n hn; have hbzR := hbz n hn; have hbfloor : B n ≤ Nat.floor z := Nat.le_floor hbzR; have hbfloor_gt : Nat.floor sqz < B n := by
        have hle : sqz < (B n : ℝ) := hbgt; by_contra hnot; push Not at hnot; have : (B n : ℝ) ≤ (Nat.floor sqz : ℝ) := by exact_mod_cast hnot
        have hfl : (Nat.floor sqz : ℝ) ≤ sqz := Nat.floor_le hsqzpos.le; linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbfloor_gt, hbfloor⟩, ?_⟩
      intro p hp hpb; have hle := hallpr n hn p hp hpb; have hleR : (p : ℝ) ≤ (Nat.minFac (D n) : ℝ) := by exact_mod_cast (le_of_lt hle)
      exact hleR.trans (hqle n hn)
    have hcardfiber := Finset.card_eq_sum_card_fiberwise hmaps; have hcastCard : ((S.card : ℕ) : ℝ) = ∑ b ∈ Bset, ((((S.filter (fun n => bmap n = b)).card : ℕ)) : ℝ) := by rw [hcardfiber]; simp only [Nat.cast_sum]
    have hfib : ∀ b ∈ Bset, (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) ≤ (y : ℝ) / (b : ℝ) + 1 := by
      intro b hb; have hbpos : 0 < b := by have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; omega
      have hsub : S.filter (fun n => bmap n = b) ⊆
          (Finset.Ioc (x - y) x).filter (fun n => b ∣ n) := by
        intro n hn; have hnf := Finset.mem_filter.mp hn; have hbn : B n = b := hnf.2; refine Finset.mem_filter.mpr ⟨hS n hnf.1, ?_⟩
        rw [← hbd n hnf.1, hbn]; exact dvd_mul_right b (D n)
      have hcardle : ((S.filter (fun n => bmap n = b)).card : ℕ) ≤ ((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card := Finset.card_le_card hsub; have hcast : (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) ≤ (((Finset.Ioc (x - y) x).filter (fun n => b ∣ n)).card : ℝ) := by exact_mod_cast hcardle
      exact hcast.trans (card_dvd_window_le_z8w3q x y b hyx hbpos)
    calc ((S.card : ℕ) : ℝ) = ∑ b ∈ Bset, (((S.filter (fun n => bmap n = b)).card : ℕ) : ℝ) := hcastCard
      _ ≤ ∑ b ∈ Bset, ((y : ℝ) / (b : ℝ) + 1) := Finset.sum_le_sum hfib
      _ ≤ ∑ b ∈ Bset, ((y : ℝ) / sqz + 1) := by
          apply Finset.sum_le_sum; intro b hb; have hbgt : sqz < (b : ℝ) := by
            have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; have hle : (Nat.floor sqz : ℝ) < (b : ℝ) := by exact_mod_cast hI.1
            have hle2 : (Nat.floor sqz : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : Nat.floor sqz + 1 ≤ b)
            have hfl : sqz < (Nat.floor sqz : ℝ) + 1 := Nat.lt_floor_add_one sqz; linarith
          have hbpos : (0 : ℝ) < b := by linarith
          have hdiv : (y : ℝ) / (b : ℝ) ≤ (y : ℝ) / sqz := by rw [div_eq_mul_inv, div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg y); exact inv_anti₀ hsqzpos hbgt.le
          linarith
      _ = ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsqeq : sqz = z ^ (1 / 2 : ℝ) := by rw [hzsqz]; rw [← Real.rpow_natCast sqz 2, ← Real.rpow_mul hsqzpos.le]; norm_num
  have hsqinv : sqz⁻¹ = z ^ (-(1 / 2) : ℝ) := by rw [hsqeq, ← Real.rpow_neg hzpos.le]
  have hpowcomb : z ^ (3 / 8 : ℝ) * sqz⁻¹ = z ^ (-(1 / 8) : ℝ) := by rw [hsqinv, ← Real.rpow_add hzpos]; congr 1; norm_num
  have hcount' : ((S.card : ℕ) : ℝ) ≤ Csm * (y : ℝ) * z ^ (-(1 / 8) : ℝ) + Csm * z ^ (3 / 8 : ℝ) := by
    have h1 := hcount; have h2 := hBsetCard; have hsqpos : 0 < sqz := hsqzpos; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hposB : 0 ≤ ((y : ℝ) / sqz + 1) := by positivity
    calc ((S.card : ℕ) : ℝ) ≤ ((Bset.card : ℕ) : ℝ) * ((y : ℝ) / sqz + 1) := hcount
      _ ≤ (Csm * z ^ (3 / 8 : ℝ)) * ((y : ℝ) / sqz + 1) := mul_le_mul_of_nonneg_right hBsetCard hposB
      _ = Csm * ((z ^ (3 / 8 : ℝ) * (y : ℝ)) * sqz⁻¹ + z ^ (3 / 8 : ℝ)) := by field_simp
      _ = Csm * ((y : ℝ) * (z ^ (3 / 8 : ℝ) * sqz⁻¹) + z ^ (3 / 8 : ℝ)) := by ring
      _ = Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)) := by rw [hpowcomb]
      _ = Csm * (y : ℝ) * z ^ (-(1 / 8) : ℝ) + Csm * z ^ (3 / 8 : ℝ) := by ring
  have hz38 : 0 ≤ z ^ (3 / 8 : ℝ) := by positivity
  have hz18 : 0 ≤ z ^ (-(1 / 8) : ℝ) := by positivity
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; linarith [hcount']
private lemma eventually_const_mul_log_pow_le_rpow_z8w3q (k : ℕ) {c e : ℝ}
    (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, c * (1 + Real.log X) ^ k ≤ X ^ e := by
  let e1 : ℝ := e / 4; have he1 : 0 < e1 := by positivity
  have hpow := eventually_log_pow_le_z8w3q k he1; have hlog1 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X := Real.tendsto_log_atTop.eventually_ge_atTop 1; have hrge : ∀ᶠ X : ℝ in atTop, c * (2 : ℝ) ^ k ≤ X ^ (e - e1) := by have htop : Tendsto (fun X : ℝ => X ^ (e - e1)) atTop atTop := tendsto_rpow_atTop (by simp only [e1]; linarith); exact htop.eventually_ge_atTop (c * (2 : ℝ) ^ k)
  filter_upwards [hpow, hlog1, hrge, eventually_ge_atTop (1 : ℝ)] with X hX1 hX2 hX3 hX4
  have hlog0 : 0 ≤ Real.log X := by linarith
  have habs : (1 + Real.log X) ^ k ≤ (2 * Real.log X) ^ k := by apply pow_le_pow_left₀ (by linarith); linarith
  have h2 : (2 * Real.log X) ^ k = (2 : ℝ) ^ k * (Real.log X) ^ k := by rw [mul_pow]
  have hstep : c * (1 + Real.log X) ^ k ≤ c * ((2 : ℝ) ^ k * X ^ e1) := by
    have h1 : (1 + Real.log X) ^ k ≤ (2 : ℝ) ^ k * X ^ e1 := by
      calc (1 + Real.log X) ^ k ≤ (2 * Real.log X) ^ k := habs
        _ = (2 : ℝ) ^ k * (Real.log X) ^ k := h2
        _ ≤ (2 : ℝ) ^ k * X ^ e1 := by apply mul_le_mul_of_nonneg_left hX1 (by positivity)
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have hXe : X ^ e = X ^ (e - e1) * X ^ e1 := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < X)]; congr 1; ring
  calc c * (1 + Real.log X) ^ k ≤ c * ((2 : ℝ) ^ k * X ^ e1) := hstep
    _ = (c * (2 : ℝ) ^ k) * X ^ e1 := by ring
    _ ≤ X ^ (e - e1) * X ^ e1 := by apply mul_le_mul_of_nonneg_right hX3 (by positivity)
    _ = X ^ e := hXe.symm
private lemma eventual_wcond_z8w3q (Crp : ℝ) (hCrp0 : 0 ≤ Crp) :
    ∀ᶠ x : ℕ in atTop, let L := Real.log (x : ℝ); let w := L * Real.log L
      5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ L / 720 := by
  have hlognat : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hlogL_le : ∀ᶠ x : ℕ in atTop, Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ (1 / 100 : ℝ) := by
    simpa only [one_mul] using
      (hlognat.eventually (eventually_log_le_mul_rpow_z8w3q (r := 1 / 100) (c := 1)
        (by norm_num) (by norm_num)))
  have hLbig : ∀ᶠ x : ℕ in atTop, 256 ≤ Real.log (x : ℝ) := hlognat.eventually_ge_atTop 256; have hlogLbig : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (Real.log (x : ℝ)) := by have hcomp : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := Real.tendsto_log_atTop.comp hlognat; exact hcomp.eventually_ge_atTop 2
  have hpowbig : ∀ᶠ x : ℕ in atTop, 720 * (5 * Crp * (101 / 100 : ℝ)) ≤ (Real.log (x : ℝ)) ^ (19 / 60 : ℝ) := by have htop : Tendsto (fun X : ℝ => X ^ (19 / 60 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num); exact hlognat.eventually (htop.eventually_ge_atTop (720 * (5 * Crp * (101 / 100 : ℝ))))
  filter_upwards [hlogL_le, hLbig, hlogLbig, hpowbig, eventually_ge_atTop (2 : ℕ)] with x h1 h2 h3 h4 hx2
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hlogLpos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hL1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hpowpos : 0 < (Real.log (x : ℝ)) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hLpos _; set L := Real.log (x : ℝ) with hLdef; set L' := Real.log L with hL'def; set w := L * L' with hwdef; have hwpos : 0 < w := mul_pos hLpos hlogLpos; have hwle : w ≤ L ^ (101 / 100 : ℝ) := by
    have hL'le := h1; have hL1r : L ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]
    calc w = L * L' := rfl
      _ ≤ L * L ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hL'le hLpos.le
      _ = L ^ (1 : ℝ) * L ^ (1 / 100 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ ((1 : ℝ) + 1 / 100) := (Real.rpow_add hLpos _ _).symm
      _ = L ^ (101 / 100 : ℝ) := by norm_num
  have hwle_pos : 0 < L ^ (101 / 100 : ℝ) := Real.rpow_pos_of_pos hLpos _; have hlogw_le : Real.log w ≤ Real.log (L ^ (101 / 100 : ℝ)) := Real.log_le_log hwpos hwle; have hlogw_eq : Real.log (L ^ (101 / 100 : ℝ)) = (101 / 100 : ℝ) * L' := by rw [Real.log_rpow hLpos]
  have hw23_le : w ^ (2 / 3 : ℝ) ≤ (L ^ (101 / 100 : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hwpos.le hwle (by norm_num); have hw23_eq : (L ^ (101 / 100 : ℝ)) ^ (2 / 3 : ℝ) = L ^ (101 / 150 : ℝ) := by rw [← Real.rpow_mul hLpos.le]; norm_num
  have hlogw_le' : Real.log w ≤ (101 / 100 : ℝ) * L ^ (1 / 100 : ℝ) := by rw [hlogw_eq] at hlogw_le; exact hlogw_le.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hprod : Real.log w * w ^ (2 / 3 : ℝ) ≤ (101 / 100 : ℝ) * L ^ (41 / 60 : ℝ) := by
    have hw1 : 1 ≤ w := by
      have : 1 ≤ L := hL1; have : 1 ≤ L' := by linarith
      rw [hwdef]; nlinarith
    have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg hw1
    calc Real.log w * w ^ (2 / 3 : ℝ)
        ≤ ((101 / 100 : ℝ) * L ^ (1 / 100 : ℝ)) * (L ^ (101 / 150 : ℝ)) := by apply mul_le_mul hlogw_le' (hw23_le.trans_eq hw23_eq) (by positivity); positivity
      _ = (101 / 100 : ℝ) * (L ^ (1 / 100 : ℝ) * L ^ (101 / 150 : ℝ)) := by ring
      _ = (101 / 100 : ℝ) * L ^ ((1 / 100 : ℝ) + 101 / 150) := by rw [Real.rpow_add hLpos]
      _ = (101 / 100 : ℝ) * L ^ (41 / 60 : ℝ) := by norm_num
  have h5 : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ)) := by apply mul_le_mul_of_nonneg_left hprod (by positivity)
  have hLsplit : L = L ^ (41 / 60 : ℝ) * L ^ (19 / 60 : ℝ) := by
    rw [← Real.rpow_add hLpos]; have : (41 / 60 : ℝ) + 19 / 60 = 1 := by norm_num
    rw [this, Real.rpow_one]
  have hbound : 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ)) ≤ L / 720 := by
    have h121 : 720 * (5 * Crp * (101 / 100 : ℝ)) ≤ L ^ (19 / 60 : ℝ) := h4
    calc 5 * Crp * ((101 / 100 : ℝ) * L ^ (41 / 60 : ℝ))
        = (5 * Crp * (101 / 100 : ℝ)) * L ^ (41 / 60 : ℝ) := by ring
      _ = (1 / 720 : ℝ) * (720 * (5 * Crp * (101 / 100 : ℝ))) * L ^ (41 / 60 : ℝ) := by ring
      _ ≤ (1 / 720 : ℝ) * L ^ (19 / 60 : ℝ) * L ^ (41 / 60 : ℝ) := by apply mul_le_mul_of_nonneg_right _ (by positivity); apply mul_le_mul_of_nonneg_left h121 (by norm_num)
      _ = L / 720 := by
          rw [mul_assoc, ← Real.rpow_add hLpos]; have : (19 / 60 : ℝ) + 41 / 60 = 1 := by norm_num
          rw [this, Real.rpow_one]; ring
  exact h5.trans hbound
private lemma shiu_main_ev_z8w3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, y ≤ x → x ≤ y ^ 3 → ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2
        ≤ C * (y : ℝ) * (Real.log x) ^ 3 := by
  obtain ⟨K, hK0, hKf⟩ := exists_dvd_card_sq_le_rpow_z8w3q; obtain ⟨Cran, hCranpos, hRanE⟩ := rankin_smooth_sum_le_z8w3q; obtain ⟨Csm, hCsmpos, hSmooth⟩ := rankin_smooth_count_le_z8w3q; obtain ⟨Crp, hCrp0, hRpow⟩ := sum_prime_rpow_neg_third_le_z8w3q; obtain ⟨Cv8, hCv80, hV8⟩ := rankin_weight_sum_le_z8w3q ((4 : ℝ) ^ 45) (by positivity); rw [Filter.eventually_atTop] at hRanE; obtain ⟨Z1, hZ1⟩ := hRanE; let cI : ℝ := (4 : ℝ) ^ 60 * 1024; let cII : ℝ := (K + 1) ^ 2 * (100 / Real.log 2); let cIII : ℝ := 100 * (K + 1) * (Csm + 1); let cIV : ℝ := Cran * Real.exp 48 * (Cv8 + 1) * 1000; let cSm : ℝ := 1000; let Cmain : ℝ := cI + cII + cIII + cIV + cSm + 1; have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hcI0 : 0 ≤ cI := by positivity
  have hcII0 : 0 ≤ cII := by positivity
  have hcIII0 : 0 ≤ cIII := by positivity
  have hcIV0 : 0 ≤ cIV := by positivity
  have hcSm0 : 0 ≤ cSm := by positivity
  have hCmain0 : 0 ≤ Cmain := by positivity
  refine ⟨Cmain, hCmain0, ?_⟩
  have hlognat : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hloglog : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := Real.tendsto_log_atTop.comp hlognat; have e1 : ∀ᶠ x : ℕ in atTop, 2 ≤ x := eventually_ge_atTop 2; have e2 : ∀ᶠ x : ℕ in atTop, 256 ≤ Real.log (x : ℝ) := hlognat.eventually_ge_atTop 256; have e3 : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (Real.log (x : ℝ)) := hloglog.eventually_ge_atTop 2; have e4 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 7 ≤ (x : ℝ) ^ (17 / 60 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_z8w3q (c := 1) 7
          (by norm_num : (0 : ℝ) < 17 / 60) (by norm_num)))
  have e5 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 7 ≤ (x : ℝ) ^ (13 / 45 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_z8w3q (c := 1) 7
          (by norm_num : (0 : ℝ) < 13 / 45) (by norm_num)))
  have e6 : ∀ᶠ x : ℕ in atTop, (1 + Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) ^ (1 / 6 : ℝ) := by
    simpa only [one_mul] using
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_const_mul_log_pow_le_rpow_z8w3q (c := 1) 4
          (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)))
  have e7 : ∀ᶠ x : ℕ in atTop, 5 * Crp * (Real.log (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) * (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (2 / 3 : ℝ)) ≤ Real.log (x : ℝ) / 720 := by simpa only using eventual_wcond_z8w3q Crp hCrp0
  have e8 : ∀ᶠ x : ℕ in atTop, max (2 : ℝ) (Z1 ^ 30) ≤ (x : ℝ) := by
    have hev := eventually_ge_atTop (Nat.ceil (max (2 : ℝ) (Z1 ^ 30)) : ℕ)
    filter_upwards [hev] with x hx
    have hceil : max (2 : ℝ) (Z1 ^ 30) ≤ (Nat.ceil (max (2 : ℝ) (Z1 ^ 30)) : ℝ) := Nat.le_ceil _; have hx' : (Nat.ceil (max (2 : ℝ) (Z1 ^ 30)) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact hceil.trans hx'
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with x hx2 hL256 hLL2 hcut17 hcut13 hsmall4 hwcond hZx
  intro y hyx hxy
  classical
  have hy2 : 2 ≤ y := by
    by_contra hnot; push Not at hnot; have : y ^ 3 ≤ 1 := by have := Nat.pow_le_pow_left (by omega : y ≤ 1) 3; simpa using this
    omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hxRpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hyRpos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hxR2 : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hZx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hZx; have hZx30 : Z1 ^ 30 ≤ (x : ℝ) := le_trans (le_max_right _ _) hZx; set Lx : ℝ := Real.log (x : ℝ) with hLxdef; have hLxpos : 0 < Lx := by linarith
  have hlogLpos : 0 < Real.log Lx := by linarith
  have hlogL2 : 2 ≤ Real.log Lx := hLL2; set z : ℝ := (y : ℝ) ^ (1 / 10 : ℝ) with hzdef; set sqz : ℝ := z ^ (1 / 2 : ℝ) with hsqzdef; have hzpos : 0 < z := Real.rpow_pos_of_pos hyRpos _; have hsqzpos : 0 < sqz := by rw [hsqzdef]; exact Real.rpow_pos_of_pos hzpos _
  have hy_le_xR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hlogy_le : Real.log (y : ℝ) ≤ Lx := Real.log_le_log hyRpos hy_le_xR; have hlogy_ge : Lx / 3 ≤ Real.log (y : ℝ) := by
    have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hxy
    have : Real.log (x : ℝ) ≤ Real.log ((y : ℝ) ^ 3) := Real.log_le_log hxRpos hxyR; rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogz_eq : Real.log z = Real.log (y : ℝ) / 10 := by rw [hzdef, Real.log_rpow hyRpos]; ring
  have hlogz_low : Lx / 30 ≤ Real.log z := by rw [hlogz_eq]; linarith
  have hlogz_high : Real.log z ≤ Lx / 10 := by rw [hlogz_eq]; linarith
  have hlogz_pos : 0 < Real.log z := by linarith
  have hlogz1 : 1 ≤ Real.log z := by linarith
  have hlogz_le : Real.log z ≤ Lx := by linarith
  have hz1 : 1 ≤ z := by
    have hexp : Real.exp 1 ≤ z := (Real.le_log_iff_exp_le hzpos).mp hlogz1; have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
    exact le_trans h1 hexp
  have hlogsqz_eq : Real.log sqz = Real.log z / 2 := by rw [hsqzdef, Real.log_rpow hzpos]; ring
  have hsqz2 : 2 ≤ sqz := by
    have hlogsqz_ge1 : (1 : ℝ) ≤ Real.log sqz := by rw [hlogsqz_eq]; linarith
    have hexp : Real.exp 1 ≤ sqz := (Real.le_log_iff_exp_le hsqzpos).mp hlogsqz_ge1; have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two; exact le_trans h2 hexp
  have hsqz1 : 1 ≤ sqz := by linarith
  have hsqz_sq : z = sqz ^ 2 := by rw [hsqzdef, ← Real.rpow_natCast (z ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hzpos.le]; norm_num
  have hlogx30 : Lx ≤ 30 * Real.log z := by linarith
  have hy_ge : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
    have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hxy
    calc (x : ℝ) ^ (1 / 3 : ℝ) ≤ ((y : ℝ) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg x) hxyR (by norm_num)
      _ = (y : ℝ) := by rw [← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_mul hyRpos.le]; norm_num
  have hZ1z : Z1 ≤ z := by
    by_cases hZneg : Z1 ≤ 0
    · linarith
    push Not at hZneg; have hx30 : Z1 ≤ (x : ℝ) ^ (1 / 30 : ℝ) := by
      have h1 : (Z1 ^ 30) ^ (1 / 30 : ℝ) ≤ (x : ℝ) ^ (1 / 30 : ℝ) := Real.rpow_le_rpow (by positivity) hZx30 (by norm_num); have h2 : (Z1 ^ 30) ^ (1 / 30 : ℝ) = Z1 := by have hZpos : 0 < Z1 := hZneg; rw [← Real.rpow_natCast Z1 30, ← Real.rpow_mul hZpos.le]; norm_num
      linarith
    have hx30z : (x : ℝ) ^ (1 / 30 : ℝ) ≤ z := by
      calc (x : ℝ) ^ (1 / 30 : ℝ) ≤ ((y : ℝ) ^ 3) ^ (1 / 30 : ℝ) := by
            have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hxy
            exact Real.rpow_le_rpow (Nat.cast_nonneg x) hxyR (by norm_num)
        _ = z := by rw [hzdef, ← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
    exact hx30.trans hx30z
  have hz_le_y : z ≤ (y : ℝ) := by have h1 : z = Real.exp (Real.log z) := (Real.exp_log hzpos).symm; have h2 : (y : ℝ) = Real.exp (Real.log (y : ℝ)) := (Real.exp_log hyRpos).symm; rw [h1, h2]; apply Real.exp_le_exp.mpr; rw [hlogz_eq]; linarith
  have hlogz_le_ly : Real.log z ≤ Real.log (y : ℝ) := by rw [hlogz_eq]; linarith
  have hz32 : z ^ (3 / 2 : ℝ) = (y : ℝ) ^ (3 / 20 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
  have hz43 : z ^ (4 / 3 : ℝ) = (y : ℝ) ^ (2 / 15 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
  have hpow17 : (1 + Real.log z) ^ 7 ≤ (y : ℝ) ^ (17 / 20 : ℝ) := by
    have h1 : (1 + Real.log z) ^ 7 ≤ (1 + Lx) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7; have h2 : (1 + Lx) ^ 7 ≤ (x : ℝ) ^ (17 / 60 : ℝ) := hcut17; have h3 : (x : ℝ) ^ (17 / 60 : ℝ) ≤ (y : ℝ) ^ (17 / 20 : ℝ) := by
      have hbase : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (17 / 20 : ℝ) ≤ (y : ℝ) ^ (17 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num); have hxe : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (17 / 20 : ℝ) = (x : ℝ) ^ (17 / 60 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg x)]; norm_num
      rwa [hxe] at hbase
    exact h1.trans (h2.trans h3)
  have hpow13 : (1 + Real.log z) ^ 7 ≤ (y : ℝ) ^ (13 / 15 : ℝ) := by
    have h1 : (1 + Real.log z) ^ 7 ≤ (1 + Lx) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7; have h2 : (1 + Lx) ^ 7 ≤ (x : ℝ) ^ (13 / 45 : ℝ) := hcut13; have h3 : (x : ℝ) ^ (13 / 45 : ℝ) ≤ (y : ℝ) ^ (13 / 15 : ℝ) := by
      have hbase : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (13 / 15 : ℝ) ≤ (y : ℝ) ^ (13 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num); have hxe : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (13 / 15 : ℝ) = (x : ℝ) ^ (13 / 45 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg x)]; norm_num
      rwa [hxe] at hbase
    exact h1.trans (h2.trans h3)
  have hpow4 : (1 + Real.log z) ^ 4 ≤ (y : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (1 + Real.log z) ^ 4 ≤ (1 + Lx) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4; have h2 : (1 + Lx) ^ 4 ≤ (x : ℝ) ^ (1 / 6 : ℝ) := hsmall4; have h3 : (x : ℝ) ^ (1 / 6 : ℝ) ≤ (y : ℝ) ^ (1 / 2 : ℝ) := by
      have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hxy
      calc (x : ℝ) ^ (1 / 6 : ℝ) ≤ ((y : ℝ) ^ 3) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg x) hxyR (by norm_num)
        _ = (y : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_mul hyRpos.le]; norm_num
    exact h1.trans (h2.trans h3)
  have hcutI : z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7 ≤ (y : ℝ) := by
    calc z ^ (3 / 2 : ℝ) * (1 + Real.log z) ^ 7
        ≤ (y : ℝ) ^ (3 / 20 : ℝ) * (y : ℝ) ^ (17 / 20 : ℝ) := by rw [hz32]; exact mul_le_mul_of_nonneg_left hpow17 (by positivity)
      _ = (y : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
  have hcutIV : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 7 ≤ (y : ℝ) := by
    calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 7
        ≤ (y : ℝ) ^ (2 / 15 : ℝ) * (y : ℝ) ^ (13 / 15 : ℝ) := by rw [hz43]; exact mul_le_mul_of_nonneg_left hpow13 (by positivity)
      _ = (y : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
  have hsmallZ : z * (1 + Real.log z) ^ 4 ≤ (y : ℝ) := by
    calc z * (1 + Real.log z) ^ 4 ≤ (y : ℝ) ^ (1 / 10 : ℝ) * (y : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hzdef]; exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = (y : ℝ) ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hyRpos]; norm_num
      _ ≤ (y : ℝ) := by have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ y by linarith) (by norm_num : (3 / 5 : ℝ) ≤ 1); simpa using this
  -- w and conditions
  set w : ℝ := Lx * Real.log Lx with hwdef; have hw4 : 4 ≤ w := by
    have h1 : (0 : ℝ) ≤ Real.log Lx := by linarith
    dsimp only [w, hLxdef] at *
    nlinarith
  have hwpos : 0 < w := by linarith
  have hlogw_eq : Real.log w = Real.log Lx + Real.log (Real.log Lx) := by rw [hwdef, Real.log_mul (by linarith) (ne_of_gt hlogLpos)]
  have hlogw2 : 2 ≤ Real.log w := by have hloglogL0 : 0 ≤ Real.log (Real.log Lx) := Real.log_nonneg (by linarith); rw [hlogw_eq]; linarith
  have hfloorz1 : 1 ≤ Nat.floor z := Nat.le_floor (by simpa using hz1); have hfloorw2 : 2 ≤ Nat.floor w := Nat.le_floor (by simpa using le_trans (by norm_num : (2 : ℝ) ≤ 4) hw4); have hsmallClassIII : 5 * Crp * (Real.log w * w ^ (2 / 3 : ℝ)) ≤ Real.log z / 24 := by have h := hwcond; linarith [h, hlogz_low]
  -- split small/large
  set F0 : ℕ → ℝ := fun n => ((n.divisors.card : ℝ)) ^ 2 with hF0def; let Ssmall : Finset ℕ := (Finset.Ioc (x - y) x).filter (fun n => n ≤ Nat.floor z); let Slarge : Finset ℕ := (Finset.Ioc (x - y) x).filter (fun n => ¬ n ≤ Nat.floor z); have hslarge_z : ∀ n ∈ Slarge, z < (n : ℝ) := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hgt : Nat.floor z < n := by have := hmem.2; omega
    have hlt : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z; have hge : (Nat.floor z : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.floor z + 1 ≤ n)
    linarith
  have hdec : ∀ n, n ∈ Slarge → ∃ b d : ℕ, b * d = n ∧ 1 ≤ b ∧ 2 ≤ d ∧ (b : ℝ) ≤ z ∧ (Nat.minFac d).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ b → p < Nat.minFac d) ∧ z < (b : ℝ) * (((Nat.minFac d : ℕ) : ℝ) ^ d.factorization (Nat.minFac d)) := by
    intro n hn; have hmem := Finset.mem_filter.mp hn; have hI := Finset.mem_Ioc.mp hmem.1; have hn1 : 1 ≤ n := by omega
    exact exists_split_z8w3q n hn1 z hz1 (hslarge_z n hn)
  let B : ℕ → ℕ := fun n => if h : n ∈ Slarge then Classical.choose (hdec n h) else 1; let D : ℕ → ℕ := fun n => if h : n ∈ Slarge then Classical.choose (Classical.choose_spec (hdec n h)) else 1; have hspec : ∀ n (hn : n ∈ Slarge), B n * D n = n ∧ 1 ≤ B n ∧ 2 ≤ D n ∧ (B n : ℝ) ≤ z ∧ (Nat.minFac (D n)).Prime ∧ (∀ p : ℕ, p.Prime → p ∣ B n → p < Nat.minFac (D n)) ∧ z < (B n : ℝ) * (((Nat.minFac (D n) : ℕ) : ℝ) ^ (D n).factorization (Nat.minFac (D n))) := by intro n hn; simp only [B, D]; rw [dif_pos hn, dif_pos hn]; exact Classical.choose_spec (Classical.choose_spec (hdec n hn))
  have hcop : ∀ n (hn : n ∈ Slarge), Nat.Coprime (B n) (D n) := by
    intro n hn; by_contra hnot; have hB1 := (hspec n hn).2.1; have hD2 := (hspec n hn).2.2.1; have hg1 : Nat.gcd (B n) (D n) ≠ 1 := by intro hg; exact hnot (Nat.coprime_iff_gcd_eq_one.mpr hg)
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1; have hpd : p ∣ D n := hpg.trans (Nat.gcd_dvd_right _ _); have hpb : p ∣ B n := hpg.trans (Nat.gcd_dvd_left _ _); have hlt := (hspec n hn).2.2.2.2.2.1 p hp hpb; have hle := Nat.minFac_le_of_dvd hp.two_le hpd; omega
  let SI : Finset ℕ := Slarge.filter (fun n => sqz < (Nat.minFac (D n) : ℝ)); let R1s : Finset ℕ := Slarge.filter (fun n => ¬ sqz < (Nat.minFac (D n) : ℝ)); let SII : Finset ℕ := R1s.filter (fun n => (B n : ℝ) ≤ sqz); let R2s : Finset ℕ := R1s.filter (fun n => ¬ (B n : ℝ) ≤ sqz); let SIII : Finset ℕ := R2s.filter (fun n => (Nat.minFac (D n) : ℝ) ≤ w); let SIV : Finset ℕ := R2s.filter (fun n => ¬ (Nat.minFac (D n) : ℝ) ≤ w); have hsubIoc : ∀ {S0 : Finset ℕ}, S0 ⊆ Slarge → ∀ n ∈ S0, n ∈ Finset.Ioc (x - y) x := by intro S0 hS0 n hn; exact (Finset.mem_filter.mp (hS0 hn)).1
  have hsubsetSI : SI ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp hn).1
  have hsubsetSII : SII ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hsubsetSIII : SIII ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  have hsubsetSIV : SIV ⊆ Slarge := by intro n hn; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  -- Class I
  have hBoundI : ∑ n ∈ SI, F0 n ≤ cI * (y : ℝ) * Lx ^ 3 := by
    have hBd := classI_bound_z8w3q x y z sqz B D SI hyx hsqzdef hz1 hsqz2 hlogz1 hlogz_le
      hlogx30 (hsubIoc hsubsetSI) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine hBd.trans ?_
      have h1 : (4 : ℝ) ^ 60 * 1024 * (y : ℝ) * (Real.log x) ^ 3 = cI * (y : ℝ) * Lx ^ 3 := by rw [hLxdef]
      exact le_of_eq h1
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.1
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.2.2.1
    · intro n hn; exact hspec n (hsubsetSI hn) |>.1
    · intro n hn; exact hcop n (hsubsetSI hn)
    · intro n hn; exact (Finset.mem_filter.mp hn).2
    · intro n hn; exact (hspec n (hsubsetSI hn)).2.2.1
    · exact hcutI
  -- Class II
  have hfSmallZ : ∀ n : ℕ, n ≤ x → 1 ≤ n → F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) := by
    intro n hnx hn1; have h1 : F0 n ≤ K * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [hF0def]; exact hKf n hn1
    have h2 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ z ^ (1 / 8 : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have hny : (n : ℝ) ≤ (y : ℝ) ^ 3 := by
        have : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnx
        exact this.trans (by exact_mod_cast hxy)
      have h3 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ ((y : ℝ) ^ 3) ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow hn0 hny (by norm_num); have h4 : ((y : ℝ) ^ 3) ^ (1 / 1000 : ℝ) = (y : ℝ) ^ (3 / 1000 : ℝ) := by rw [← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_mul hyRpos.le]; norm_num
      have h5 : (y : ℝ) ^ (3 / 1000 : ℝ) ≤ (y : ℝ) ^ (1 / 80 : ℝ) := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ y by linarith) (by norm_num); have h6 : (y : ℝ) ^ (1 / 80 : ℝ) = z ^ (1 / 8 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
      linarith
    have hK1 : (0 : ℝ) ≤ K := hK0
    calc F0 n ≤ K * (n : ℝ) ^ (1 / 1000 : ℝ) := h1
      _ ≤ K * z ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left h2 hK0
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) := by
        have hKle : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one; have hz0 : (0 : ℝ) ≤ z ^ (1 / 8 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hKle hz0
  have hBoundII : ∑ n ∈ SII, F0 n ≤ cII * (y : ℝ) * Lx ^ 3 := by
    have hcard := classII_count_le_z8w3q x y z sqz B D SII hyx hx2 hsqz_sq hsqz2
      (hsubIoc hsubsetSII)
      (fun n hn => (hspec n (hsubsetSII hn)).2.1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
      (fun n hn => (hspec n (hsubsetSII hn)).1)
      (fun n hn => (hspec n (hsubsetSII hn)).2.2.2.2.1)
      (fun n hn => by have hR1 : n ∈ R1s := (Finset.mem_filter.mp hn).1; have hnot : ¬ sqz < (Nat.minFac (D n) : ℝ) := (Finset.mem_filter.mp hR1).2; exact le_of_not_gt hnot)
      (fun n hn => (hspec n (hsubsetSII hn)).2.2.2.2.2.2)
    have hsumw : ∑ n ∈ SII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := by
      calc ∑ n ∈ SII, F0 n ≤ ∑ n ∈ SII, (K + 1) * z ^ (1 / 8 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; have hI := hsubIoc hsubsetSII n hn; have hI' := Finset.mem_Ioc.mp hI; exact hfSmallZ n hI'.2 (by omega)
        _ = (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlen : (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ (2 / Real.log 2) * Lx := by have := log2_add_one_le_z8w3q x (by omega); rw [hLxdef]; exact this
    have hsqinv : sqz ^ (-(1 / 2) : ℝ) = z ^ (-(1 / 4) : ℝ) := by rw [hsqzdef, ← Real.rpow_mul hzpos.le]; congr 1; norm_num
    have hcomb1 : z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [hsqinv, ← Real.rpow_add hzpos]; have hneg : (1 / 8 : ℝ) + -(1 / 4) = -(1 / 8) := by norm_num
      rw [hneg, Real.rpow_neg hzpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 (by norm_num))
    have hcomb2 : z ^ (1 / 8 : ℝ) * sqz ≤ (y : ℝ) := by
      have h1 : z ^ (1 / 8 : ℝ) * sqz = z ^ (5 / 8 : ℝ) := by rw [hsqzdef, ← Real.rpow_add hzpos]; congr 1; norm_num
      rw [h1]; have h2 : z ^ (5 / 8 : ℝ) = (y : ℝ) ^ (1 / 16 : ℝ) := by rw [hzdef, ← Real.rpow_mul hyRpos.le]; congr 1; norm_num
      rw [h2]; have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ y by linarith) (by norm_num : (1 / 16 : ℝ) ≤ 1); simpa using this
    have hmainII : (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) ≤ (K + 1) * z ^ (1 / 8 : ℝ) * ((((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact hcard
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hLx1 : 1 ≤ Lx := by linarith
    have hLx3 : Lx ≤ Lx ^ 3 := by
      calc Lx = Lx ^ 1 := (pow_one Lx).symm
        _ ≤ Lx ^ 3 := pow_le_pow_right₀ hLx1 (by norm_num)
    have hA1 : (K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ (K + 1) * (6 * (y : ℝ)) := by
      have hp : z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) + 2 * (z ^ (1 / 8 : ℝ) * sqz) := by ring_nf; exact le_rfl
      have hb1 : 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) ≤ 4 * (y : ℝ) := by have := mul_le_mul_of_nonneg_left hcomb1 hy0; linarith
      have hb2 : 2 * (z ^ (1 / 8 : ℝ) * sqz) ≤ 2 * (y : ℝ) := by linarith [hcomb2]
      have htot : z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz) ≤ 6 * (y : ℝ) := by
        calc z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)
            = 4 * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * sqz ^ (-(1 / 2) : ℝ))) + 2 * (z ^ (1 / 8 : ℝ) * sqz) := by ring
          _ ≤ 6 * (y : ℝ) := by linarith
      calc (K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)
          = (K + 1) * (z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := by ring
        _ ≤ (K + 1) * (6 * (y : ℝ)) := by apply mul_le_mul_of_nonneg_left htot (by positivity)
    have hcoef : (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ cII * (y : ℝ) * Lx ^ 3 := by
      have hlen' := hlen; have hlen_nonneg : (0 : ℝ) ≤ (((Nat.log2 x + 1 : ℕ)) : ℝ) := by positivity
      have hstep : (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) ≤ (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx) := mul_le_mul_of_nonneg_left hlen' (by positivity); have hstep2 : (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx) ≤ cII * (y : ℝ) * Lx ^ 3 := by
        have hc : (K + 1) * (12 / Real.log 2) ≤ cII := by
          dsimp only [cII]; have hK1ge : (1 : ℝ) ≤ K + 1 := by linarith
          have hKsq : K + 1 ≤ (K + 1) ^ 2 := by
            have h0 : (0 : ℝ) ≤ K + 1 := by linarith
            calc K + 1 = (K + 1) * 1 := (mul_one _).symm
              _ ≤ (K + 1) * (K + 1) := mul_le_mul_of_nonneg_left hK1ge h0
              _ = (K + 1) ^ 2 := by ring
          have h12 : (K + 1) * (12 / Real.log 2) ≤ (K + 1) * (100 / Real.log 2) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 100) hlog2pos.le
          refine h12.trans ?_
          exact mul_le_mul_of_nonneg_right hKsq (by positivity)
        have hLx_nonneg : (0 : ℝ) ≤ Lx := by linarith
        calc (K + 1) * (6 * (y : ℝ)) * ((2 / Real.log 2) * Lx)
            = ((K + 1) * (12 / Real.log 2) * (y : ℝ)) * Lx := by ring
          _ ≤ (cII * (y : ℝ)) * Lx := by apply mul_le_mul_of_nonneg_right _ hLx_nonneg; apply mul_le_mul_of_nonneg_right hc hy0
          _ ≤ (cII * (y : ℝ)) * Lx ^ 3 := by apply mul_le_mul_of_nonneg_left (by simpa using hLx3) (by positivity)
      exact hstep.trans hstep2
    calc ∑ n ∈ SII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SII.card : ℝ) := hsumw
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) * ((((Nat.log2 x + 1 : ℕ)) : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) := hmainII
      _ = (((K + 1) * z ^ (1 / 8 : ℝ) * (4 * (y : ℝ) * sqz ^ (-(1 / 2) : ℝ) + 2 * sqz)) * (((Nat.log2 x + 1 : ℕ)) : ℝ)) := by ring
      _ ≤ ((K + 1) * (6 * (y : ℝ))) * ((((Nat.log2 x + 1 : ℕ)) : ℝ)) := by apply mul_le_mul_of_nonneg_right hA1 (by positivity)
      _ ≤ cII * (y : ℝ) * Lx ^ 3 := by
          calc ((K + 1) * (6 * (y : ℝ))) * ((((Nat.log2 x + 1 : ℕ)) : ℝ)) = (K + 1) * (6 * (y : ℝ)) * (((Nat.log2 x + 1 : ℕ)) : ℝ) := by ring
            _ ≤ cII * (y : ℝ) * Lx ^ 3 := hcoef
  -- Class III
  have hBoundIII : ∑ n ∈ SIII, F0 n ≤ cIII * (y : ℝ) * Lx ^ 3 := by
    have hcard := classIII_count_le_z8w3q x y z sqz w B D SIII hyx hsqz_sq hsqz1 hlogz1 hlogw2
      (hsubIoc hsubsetSIII)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).1)
      (fun n hn => by
        have hR2 : n ∈ R2s := Finset.mem_filter.mp hn |>.1
        have hnotB : ¬ (B n : ℝ) ≤ sqz := (Finset.mem_filter.mp hR2).2; exact lt_of_not_ge hnotB)
      (fun n hn => by have hq := (hspec n (hsubsetSIII hn)).2.2.2.2.1; exact hq.one_le)
      (fun n hn => (Finset.mem_filter.mp hn).2)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.2.1)
      (fun n hn => (hspec n (hsubsetSIII hn)).2.2.2.2.2.1)
      Csm Crp hCsmpos.le hCrp0 hSmooth hRpow hfloorw2 hfloorz1 hsmallClassIII
    have hsumw : ∑ n ∈ SIII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := by
      calc ∑ n ∈ SIII, F0 n ≤ ∑ n ∈ SIII, (K + 1) * z ^ (1 / 8 : ℝ) := by
            apply Finset.sum_le_sum; intro n hn; have hI := hsubIoc hsubsetSIII n hn; have hI' := Finset.mem_Ioc.mp hI; exact hfSmallZ n hI'.2 (by omega)
        _ = (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hz_pow_comb : z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ) ≤ (y : ℝ) := by
      rw [← Real.rpow_add hzpos]; have h1 : (1 / 8 : ℝ) + 3 / 8 = 1 / 2 := by norm_num
      rw [h1]; have h2 : z ^ (1 / 2 : ℝ) = sqz := hsqzdef.symm; rw [h2]; have h3 : sqz ≤ z := by have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ z by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1); simpa [hsqzdef] using this
      linarith [hz_le_y]
    have hz_inv_le1 : z ^ (-(1 / 8) : ℝ) ≤ 1 := by rw [Real.rpow_neg hzpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 (by norm_num))
    have hstep : (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact hcard
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hz18pos : 0 ≤ z ^ (1 / 8 : ℝ) := by positivity
    have hz38pos : 0 ≤ z ^ (3 / 8 : ℝ) := by positivity
    have hz_inv_pos : 0 ≤ z ^ (-(1 / 8) : ℝ) := by positivity
    have hmain : z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) ≤ 4 * Csm * (y : ℝ) := by
      have h1 : z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) = 2 * Csm * ((y : ℝ) * (z ^ (1 / 8 : ℝ) * z ^ (-(1 / 8) : ℝ)) + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ)) := by ring
      rw [h1]; have h2 : z ^ (1 / 8 : ℝ) * z ^ (-(1 / 8) : ℝ) = 1 := by rw [← Real.rpow_add hzpos]; norm_num
      rw [h2]; have hsumle : (y : ℝ) * 1 + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ) ≤ 2 * (y : ℝ) := by have h0 := add_le_add_left hz_pow_comb (y : ℝ); simpa [two_mul] using h0
      calc 2 * Csm * ((y : ℝ) * 1 + z ^ (1 / 8 : ℝ) * z ^ (3 / 8 : ℝ))
          ≤ 2 * Csm * (2 * (y : ℝ)) := mul_le_mul_of_nonneg_left hsumle (by positivity)
        _ = 4 * Csm * (y : ℝ) := by ring
    have hLx1 : 1 ≤ Lx := by linarith
    have hLx3_ge : Lx ≤ Lx ^ 3 := by
      calc Lx = Lx ^ 1 := (pow_one Lx).symm
        _ ≤ Lx ^ 3 := pow_le_pow_right₀ hLx1 (by norm_num)
    calc ∑ n ∈ SIII, F0 n ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (SIII.card : ℝ) := hsumw
      _ ≤ (K + 1) * z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ))) := hstep
      _ = (K + 1) * (z ^ (1 / 8 : ℝ) * (2 * Csm * ((y : ℝ) * z ^ (-(1 / 8) : ℝ) + z ^ (3 / 8 : ℝ)))) := by ring
      _ ≤ (K + 1) * (4 * Csm * (y : ℝ)) := by apply mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ cIII * (y : ℝ) * Lx ^ 3 := by
          have hc : (K + 1) * (4 * Csm * (y : ℝ)) ≤ (K + 1) * (4 * Csm * (y : ℝ)) * Lx ^ 3 := by
            have : (1 : ℝ) ≤ Lx ^ 3 := by
              calc (1 : ℝ) = 1 ^ 3 := by norm_num
                _ ≤ Lx ^ 3 := pow_le_pow_left₀ (by norm_num) hLx1 3
            have hy1 : 0 ≤ (K + 1) * (4 * Csm * (y : ℝ)) := by positivity
            simpa using (mul_le_mul_of_nonneg_left this hy1)
          refine hc.trans ?_
          have hcoef : (K + 1) * (4 * Csm) ≤ cIII := by
            dsimp only [cIII]; have h1 : 4 * Csm ≤ 100 * (Csm + 1) := by have hb : 4 * Csm ≤ 100 * Csm := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 100) hCsmpos.le; have hc : 100 * Csm ≤ 100 * (Csm + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num); exact hb.trans hc
            have h2 : (K + 1) * (4 * Csm) ≤ (K + 1) * (100 * (Csm + 1)) := mul_le_mul_of_nonneg_left h1 (by linarith); simpa [mul_assoc, mul_left_comm, mul_comm] using h2
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
          calc (K + 1) * (4 * Csm * (y : ℝ)) * Lx ^ 3
              = ((K + 1) * (4 * Csm)) * ((y : ℝ) * Lx ^ 3) := by ring
            _ ≤ cIII * ((y : ℝ) * Lx ^ 3) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = cIII * (y : ℝ) * Lx ^ 3 := by ring
  -- Class IV
  have hBoundIV : ∑ n ∈ SIV, F0 n ≤ cIV * (y : ℝ) * Lx ^ 3 := by
    by_cases hwle : w ≤ sqz
    · let r0 : ℕ := Nat.floor (Real.log z / Real.log w)
      let rfun : ℕ → ℕ := fun n => Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)); have hlogwpos : 0 < Real.log w := by linarith
      have hlograt1 : 1 ≤ Real.log z / Real.log w := by rw [le_div_iff₀ hlogwpos, one_mul]; have h1 : Real.log w ≤ Real.log sqz := Real.log_le_log hwpos hwle; rw [hlogsqz_eq] at h1; have h2 : Real.log z / 2 ≤ Real.log z := div_le_self hlogz_pos.le (by norm_num); exact h1.trans h2
      have hqgtw : ∀ n ∈ SIV, w < (Nat.minFac (D n) : ℝ) := by intro n hn; have hnot : ¬ (Nat.minFac (D n) : ℝ) ≤ w := (Finset.mem_filter.mp hn).2; exact lt_of_not_ge hnot
      have hqlesqz : ∀ n ∈ SIV, (Nat.minFac (D n) : ℝ) ≤ sqz := by
        intro n hn; have hR2 : n ∈ R2s := Finset.mem_filter.mp hn |>.1
        have hR1 : n ∈ R1s := Finset.mem_filter.mp hR2 |>.1
        have hnot : ¬ sqz < (Nat.minFac (D n) : ℝ) := (Finset.mem_filter.mp hR1).2; exact le_of_not_gt hnot
      have hlogqpos : ∀ n ∈ SIV, 0 < Real.log (Nat.minFac (D n) : ℝ) := by
        intro n hn; have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have hprime := (hspec n (hsubsetSIV hn)).2.2.2.2.1; exact_mod_cast hprime.pos
        have hgt : w < (Nat.minFac (D n) : ℝ) := hqgtw n hn; exact Real.log_pos (by linarith)
      have hrmaps : (SIV : Set ℕ).MapsTo rfun (Finset.Icc 2 r0) := by
        intro n hn; have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have hprime := (hspec n (hsubsetSIV hn)).2.2.2.2.1; exact_mod_cast hprime.pos
        have hlogq := hlogqpos n hn; have hqle := hqlesqz n hn; have hqgt := hqgtw n hn; have hlogq_le : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log sqz := Real.log_le_log hqpos hqle; have hlogq_ge : Real.log w < Real.log (Nat.minFac (D n) : ℝ) := Real.log_lt_log hwpos hqgt; have hlogq_le2 : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / 2 := by rw [← hlogsqz_eq]; exact hlogq_le
        have hratio2 : 2 ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) := by
          rw [le_div_iff₀ hlogq]
          calc 2 * Real.log (Nat.minFac (D n) : ℝ) ≤ 2 * (Real.log z / 2) := mul_le_mul_of_nonneg_left hlogq_le2 (by norm_num)
            _ = Real.log z := by ring
        have hratiole : Real.log z / Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / Real.log w := by rw [div_le_div_iff₀ hlogq hlogwpos]; have hle : Real.log w ≤ Real.log (Nat.minFac (D n) : ℝ) := le_of_lt hlogq_ge; exact mul_le_mul_of_nonneg_left hle hlogz_pos.le
        have hfl := Nat.floor_mono hratiole; exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using hratio2), hfl⟩
      have hsumIVfiber : ∑ n ∈ SIV, F0 n = ∑ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n := by
        let hfib := Finset.sum_fiberwise_eq_sum_filter (s := SIV) (t := Finset.Icc 2 r0)
          (g := rfun) (f := F0)
        calc ∑ n ∈ SIV, F0 n = ∑ n ∈ SIV.filter (fun n => rfun n ∈ Finset.Icc 2 r0), F0 n := by
              congr 1; ext n; simp only [Finset.mem_filter]; constructor
              · intro hn; exact ⟨hn, hrmaps hn⟩
              · intro hn; exact hn.1
          _ = ∑ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n := hfib.symm
      have hfiber_bound : ∀ r ∈ Finset.Icc 2 r0, ∑ n ∈ SIV.filter (fun n => rfun n = r), F0 n ≤ (4 : ℝ) ^ (45 * r) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3) := by
        intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; have hrle_r0 : r ≤ r0 := (Finset.mem_Icc.mp hr).2; have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hrle_rat : (r : ℝ) ≤ Real.log z / Real.log w := by
          have h1 : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrle_r0
          have h2 : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); exact h1.trans h2
        have hrp1_cross : ((r : ℝ) + 1) * Real.log w ≤ 2 * Real.log z := by
          have h1 : (r : ℝ) + 1 ≤ (r0 : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ r0 + 1)
          have h2 : (r0 : ℝ) + 1 ≤ 2 * (Real.log z / Real.log w) := by have h3 : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); have := add_le_add h3 hlograt1; simpa [two_mul] using this
          have h4 : (r : ℝ) + 1 ≤ 2 * (Real.log z / Real.log w) := h1.trans h2; have h5 := mul_le_mul_of_nonneg_right h4 hlogwpos.le; have h6 : 2 * (Real.log z / Real.log w) * Real.log w = 2 * Real.log z := by have hne : Real.log w ≠ 0 := hlogwpos.ne'; field_simp
          rw [h6] at h5; exact h5
        set u : ℝ := z ^ (1 / ((r : ℝ) + 1) : ℝ) with hudef; have hupos : 0 < u := Real.rpow_pos_of_pos hzpos _; have hlogu_eq : Real.log u = Real.log z / ((r : ℝ) + 1) := by rw [hudef, Real.log_rpow hzpos]; ring
        have hlogu_ge1 : 1 ≤ Real.log u := by
          rw [hlogu_eq]; have h1 : Real.log w / 2 ≤ Real.log z / ((r : ℝ) + 1) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; simpa [mul_comm] using hrp1_cross
          linarith
        have hu2 : 2 ≤ u := by
          have hlog2u : Real.log 2 ≤ Real.log u := le_trans hlog2le1 hlogu_ge1
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hlog2u
            _ = u := Real.exp_log hupos
        have hlogu_le : Real.log u ≤ Real.log z := by
          rw [hlogu_eq]; rw [div_le_iff₀ (by positivity)]; have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
          calc Real.log z = Real.log z * 1 := (mul_one _).symm
            _ ≤ Real.log z * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hr1 hlogz_pos.le
        -- fiber conditions
        let Sfr : Finset ℕ := SIV.filter (fun n => rfun n = r); let Bsetr : Finset ℕ := (Finset.Ioc (Nat.floor sqz) (Nat.floor z)).filter
          (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ)))
        have hsubsetSfr : Sfr ⊆ Slarge := by intro n hn; exact hsubsetSIV (Finset.mem_filter.mp hn).1
        have hSfr_rough : ∀ n ∈ Sfr, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ u → ¬ p ∣ D n := by
          intro n hn p hp hpu hpd; have hmem := Finset.mem_filter.mp hn; have hrf : rfun n = r := hmem.2; have hnIV := hmem.1; have hqprime := (hspec n (hsubsetSIV hnIV)).2.2.2.2.1; have hminle : Nat.minFac (D n) ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd; have hminleR : (Nat.minFac (D n) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hminle
          have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by exact_mod_cast hqprime.pos
          have hlogq := hlogqpos n hnIV; have hrat_lt : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (r : ℝ) + 1 := by
            have h1 : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _; have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
            rwa [hrf'] at h1
          have hlogq_gt_u : Real.log u < Real.log (Nat.minFac (D n) : ℝ) := by rw [hlogu_eq, div_lt_iff₀ (by positivity)]; have hlt := (div_lt_iff₀ hlogq).mp hrat_lt; simpa [mul_comm] using hlt
          have hu_lt_q : u < (Nat.minFac (D n) : ℝ) := by
            have := Real.exp_lt_exp.mpr hlogq_gt_u
            rwa [Real.exp_log hupos, Real.exp_log hqpos] at this
          linarith
        have hfD : ∀ n ∈ Sfr, ((D n).divisors.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ (45 * r) := by
          intro n hn; have hmem := Finset.mem_filter.mp hn; have hrf : rfun n = r := hmem.2; have hnIV := hmem.1; have hqprime := (hspec n (hsubsetSIV hnIV)).2.2.2.2.1; have hq2 : 2 ≤ Nat.minFac (D n) := hqprime.two_le; have hqgt : u < (Nat.minFac (D n) : ℝ) := by
            -- from rfun = r gives ratio < r+1 hence log u < log q
            have hrat_lt : Real.log z / Real.log (Nat.minFac (D n) : ℝ) < (r : ℝ) + 1 := by
              have h1 := Nat.lt_floor_add_one (Real.log z / Real.log (Nat.minFac (D n) : ℝ)); have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
              rwa [hrf'] at h1
            have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by exact_mod_cast hqprime.pos
            have hlogq := hlogqpos n hnIV; have h1 : Real.log u < Real.log (Nat.minFac (D n) : ℝ) := by rw [hlogu_eq, div_lt_iff₀ (by positivity)]; have hlt := (div_lt_iff₀ hlogq).mp hrat_lt; simpa [mul_comm] using hlt
            have h2 := Real.exp_lt_exp.mpr h1
            rwa [Real.exp_log hupos, Real.exp_log hqpos] at h2
          have hDk := hspec n (hsubsetSIV hnIV); have hDle : D n ≤ x := by have hI := hsubIoc hsubsetSIV n hnIV; have hI' := Finset.mem_Ioc.mp hI; have h1 : D n ≤ B n * D n := Nat.le_mul_of_pos_left _ (by have := hDk.2.1; omega); rw [hDk.1] at h1; omega
          have hDleR : (D n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hDle
          have hz30 : z ^ 30 = (y : ℝ) ^ 3 := by rw [hzdef]; rw [← Real.rpow_natCast ((y : ℝ) ^ (1 / 10 : ℝ)) 30, ← Real.rpow_mul hyRpos.le]; norm_num
          have hqpow_gt : z ^ 30 < ((Nat.minFac (D n) : ℝ)) ^ (30 * (r + 1)) := by
            have h1 : u ^ (r + 1) = z := by
              rw [hudef, ← Real.rpow_natCast (z ^ (1 / ((r : ℝ) + 1) : ℝ)) (r + 1), ← Real.rpow_mul hzpos.le]; push_cast; have h2 : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by rw [div_mul_eq_mul_div, one_mul, div_self (by positivity)]
              rw [h2, Real.rpow_one]
            have h2 : u ^ (r + 1) < ((Nat.minFac (D n) : ℝ)) ^ (r + 1) := by exact pow_lt_pow_left₀ hqgt hupos.le (by omega)
            rw [h1] at h2; have h3 : z ^ 30 < (((Nat.minFac (D n) : ℝ)) ^ (r + 1)) ^ 30 := pow_lt_pow_left₀ h2 hzpos.le (by norm_num : 30 ≠ 0); have h5 : (((Nat.minFac (D n) : ℝ)) ^ (r + 1)) ^ 30 = ((Nat.minFac (D n) : ℝ)) ^ (30 * (r + 1)) := by rw [← pow_mul]; congr 1; ring
            exact h3.trans_eq h5
          have hDlt : D n < (Nat.minFac (D n)) ^ (45 * r) := by
            have hxyR : (x : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hxy
            have hDltR : (D n : ℝ) < ((Nat.minFac (D n) : ℝ)) ^ (45 * r) := by
              have hxle : (D n : ℝ) ≤ (y : ℝ) ^ 3 := hDleR.trans hxyR; have hpowle : ((Nat.minFac (D n) : ℝ)) ^ (30 * (r + 1)) ≤ ((Nat.minFac (D n) : ℝ)) ^ (45 * r) := by
                apply pow_le_pow_right₀
                · exact_mod_cast (by omega : 1 ≤ Nat.minFac (D n))
                · omega
              have hxle' : (D n : ℝ) ≤ z ^ 30 := by rw [hz30]; exact hxle
              linarith [hxle', hqpow_gt, hpowle]
            exact_mod_cast hDltR
          have hDne : D n ≠ 0 := by have := hDk.2.2.1; omega
          have hall : ∀ p : ℕ, p.Prime → p ∣ D n → Nat.minFac (D n) ≤ p := by intro p hp hpd; exact Nat.minFac_le_of_dvd hp.two_le hpd
          have hprodlen := factorlist_prod_ge_pow_z8w3q hq2 hDne hall; have hlenlt : (D n).primeFactorsList.length < 45 * r := by
            by_contra hnot; push Not at hnot; have hge : 45 * r ≤ (D n).primeFactorsList.length := by omega
            have h1 : (Nat.minFac (D n)) ^ (45 * r) ≤ (Nat.minFac (D n)) ^ (D n).primeFactorsList.length := Nat.pow_le_pow_right (by omega : 0 < Nat.minFac (D n)) hge; have hle := h1.trans hprodlen; omega
          calc ((D n).divisors.card : ℝ) ^ 2
              ≤ (4 : ℝ) ^ (D n).primeFactorsList.length := card_divisors_sq_le_four_pow_length_z8w3q (D n)
            _ ≤ (4 : ℝ) ^ (45 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hBset_mem : ∀ n ∈ Sfr, B n ∈ Bsetr := by
          intro n hn; have hmem := Finset.mem_filter.mp hn; have hnIV := hmem.1; have hspecn := hspec n (hsubsetSIV hnIV); have hBzR : (B n : ℝ) ≤ z := hspecn.2.2.2.1; have hBfloor : B n ≤ Nat.floor z := Nat.le_floor hBzR; have hR2 : n ∈ R2s := Finset.mem_filter.mp hnIV |>.1
          have hnotB : ¬ (B n : ℝ) ≤ sqz := (Finset.mem_filter.mp hR2).2; have hBgt : sqz < (B n : ℝ) := lt_of_not_ge hnotB; have hBgtFloor : Nat.floor sqz < B n := by
            by_contra hnot; push Not at hnot; have hleR : (B n : ℝ) ≤ (Nat.floor sqz : ℝ) := by exact_mod_cast hnot
            have hfl : (Nat.floor sqz : ℝ) ≤ sqz := Nat.floor_le hsqzpos.le; linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBgtFloor, hBfloor⟩, ?_⟩
          intro p hp hpb; have hlt := hspecn.2.2.2.2.2.1 p hp hpb; have hq_le_zir : (Nat.minFac (D n) : ℝ) ≤ z ^ (1 / (r : ℝ)) := by
            have hrf : rfun n = r := hmem.2; have hrat_ge : (r : ℝ) ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) := by
              have h1 := Nat.floor_le (show (0 : ℝ) ≤ Real.log z / Real.log (Nat.minFac (D n) : ℝ) by positivity); have hrf' : Nat.floor (Real.log z / Real.log (Nat.minFac (D n) : ℝ)) = r := hrf
              rwa [hrf'] at h1
            have hqpos : 0 < (Nat.minFac (D n) : ℝ) := by have := hspecn.2.2.2.2.1; exact_mod_cast this.pos
            have hlogq := hlogqpos n hnIV; have hrpos2 : (0 : ℝ) < (r : ℝ) := hrpos; have h1 : (r : ℝ) * Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z := (le_div_iff₀ hlogq).mp hrat_ge; have h2 : Real.log (Nat.minFac (D n) : ℝ) ≤ Real.log z / (r : ℝ) := by rw [le_div_iff₀ hrpos2]; simpa [mul_comm] using h1
            have h3 : (Nat.minFac (D n) : ℝ) = Real.exp (Real.log (Nat.minFac (D n) : ℝ)) := (Real.exp_log hqpos).symm; have h4 : z ^ (1 / (r : ℝ)) = Real.exp (Real.log z / (r : ℝ)) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
            rw [h3, h4]; exact Real.exp_le_exp.mpr h2
          exact le_trans (by exact_mod_cast (le_of_lt hlt)) hq_le_zir
        have hbp1 : ∀ b ∈ Bsetr, 1 ≤ b := by intro b hb; have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; have hfl : 1 ≤ Nat.floor sqz := Nat.le_floor (by simpa using hsqz1); omega
        have hsigma := sigma_rough_bound_z8w3q x y u hu2 hyx ((4 : ℝ) ^ (45 * r)) (by positivity)
          B D Sfr Bsetr (hsubIoc hsubsetSfr)
          (fun n hn => (hspec n (hsubsetSfr hn)).2.1) hBset_mem hbp1
          (fun n hn => (hspec n (hsubsetSfr hn)).1)
          (fun n hn => hcop n (hsubsetSfr hn))
          (fun n hn => (hspec n (hsubsetSfr hn)).2.2.1)
          hSfr_rough (fun n hn => hfD n hn)
        -- bounds for Bsetr sums
        have hlogw_ge_loglogz : Real.log (Real.log z) ≤ Real.log w := by
          have h1 : Real.log (Real.log z) ≤ Real.log Lx := Real.log_le_log hlogz_pos hlogz_le; have h2 : Real.log Lx ≤ Real.log w := by rw [hlogw_eq]; have : 0 ≤ Real.log (Real.log Lx) := Real.log_nonneg (by linarith); linarith
          exact h1.trans h2
        have hloglogz_pos : 0 < Real.log (Real.log z) := by
          apply Real.log_pos; have : 8 ≤ Real.log z := by have := hlogz_low; linarith
          linarith [Real.exp_one_gt_two]
        have hrle_loglog : (r : ℝ) ≤ Real.log z / Real.log (Real.log z) := by
          have h1 : (r : ℝ) ≤ Real.log z / Real.log w := hrle_rat; have h2 : Real.log z / Real.log w ≤ Real.log z / Real.log (Real.log z) := by rw [div_le_div_iff₀ hlogwpos hloglogz_pos]; exact mul_le_mul_of_nonneg_left hlogw_ge_loglogz hlogz_pos.le
          exact h1.trans h2
        have hran_r := hZ1 z hZ1z r (by omega) hrle_loglog; have hRansum : ∑ b ∈ Bsetr, F0 b / (b : ℝ) ≤ Cran * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
          have hfilt : Bsetr = (Finset.Ioc (Nat.floor (Real.sqrt z)) (Nat.floor z)).filter
              (fun b => ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z ^ (1 / (r : ℝ))) := by
            dsimp only [Bsetr]; rw [show Real.sqrt z = sqz by rw [hsqzdef, Real.sqrt_eq_rpow]]
          rw [hfilt]; simpa [hF0def] using hran_r
        have hN2 : 2 ≤ Nat.floor (z ^ (1 / (r : ℝ))) := by
          have hr0ge2 : 2 ≤ r0 := le_trans hr2 hrle_r0; have hr0pos : (0 : ℕ) < r0 := by omega
          have hr0posR : (0 : ℝ) < r0 := by exact_mod_cast hr0pos
          have hr0le : (r0 : ℝ) ≤ Real.log z / Real.log w := Nat.floor_le (by positivity); have hcross : (r0 : ℝ) * Real.log w ≤ Real.log z := (le_div_iff₀ hlogwpos).mp hr0le; have hlog_ge : Real.log w ≤ Real.log z / (r0 : ℝ) := by rw [le_div_iff₀ hr0posR]; simpa [mul_comm] using hcross
          have hlogzr0_ge2 : 2 ≤ Real.log z / (r0 : ℝ) := le_trans hlogw2 hlog_ge; have hzr0_ge2 : 2 ≤ z ^ (1 / (r0 : ℝ)) := by
            have hpos : 0 < z ^ (1 / (r0 : ℝ)) := Real.rpow_pos_of_pos hzpos _
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (Real.log z / (r0 : ℝ)) := Real.exp_le_exp.mpr (le_trans hlog2le1 (le_trans (by norm_num : (1 : ℝ) ≤ 2) hlogzr0_ge2))
              _ = z ^ (1 / (r0 : ℝ)) := by rw [Real.rpow_def_of_pos hzpos]; ring_nf
          have hzr_ge : z ^ (1 / (r0 : ℝ)) ≤ z ^ (1 / (r : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hz1; have hrr : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrle_r0
            exact one_div_le_one_div_of_le hrpos hrr
          exact Nat.le_floor (le_trans hzr0_ge2 hzr_ge)
        have hsumM : ∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log z) + 12 := by
          have hM := LeanLab.PNTSieve.Mertens.sum_inv_primes_le (Nat.floor (z ^ (1 / (r : ℝ)))) hN2; have hNle : ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ z := by
            have h1 : ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ z ^ (1 / (r : ℝ)) := Nat.floor_le (by positivity); have h2 : z ^ (1 / (r : ℝ)) ≤ z := by
              calc z ^ (1 / (r : ℝ)) ≤ z ^ (1 : ℝ) := by
                    apply Real.rpow_le_rpow_of_exponent_le hz1; rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
                _ = z := Real.rpow_one z
            exact h1.trans h2
          have hNpos : 0 < Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.floor (z ^ (1 / (r : ℝ))))); have hlogle : Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ) ≤ Real.log z := Real.log_le_log (by positivity) hNle; have hloglogle : Real.log (Real.log ((Nat.floor (z ^ (1 / (r : ℝ)))) : ℝ)) ≤ Real.log (Real.log z) := Real.log_le_log hNpos hlogle; linarith
        have hExpM : Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) ≤ Real.exp 48 * (Real.log z) ^ 4 := by
          have h1 : 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 4 * (Real.log (Real.log z) + 12) := mul_le_mul_of_nonneg_left hsumM (by norm_num); have hexp4 : Real.exp (4 * Real.log (Real.log z)) = (Real.log z) ^ 4 := by rw [← Real.rpow_natCast (Real.log z) 4, Real.rpow_def_of_pos hlogz_pos]; ring_nf
          calc Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)))
              ≤ Real.exp (4 * (Real.log (Real.log z) + 12)) := Real.exp_le_exp.mpr h1
            _ = Real.exp (4 * Real.log (Real.log z) + 48) := by congr 1; ring
            _ = Real.exp (4 * Real.log (Real.log z)) * Real.exp 48 := Real.exp_add _ _
            _ = Real.exp 48 * (Real.log z) ^ 4 := by rw [hexp4]; ring
        have hSval : ∑ b ∈ Bsetr, F0 b / (b : ℝ) ≤ Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
          calc ∑ b ∈ Bsetr, F0 b / (b : ℝ)
              ≤ Cran * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := hRansum
            _ = Cran * Real.exp (4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by
                have harg : 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (1 / 10) * (r : ℝ) * Real.log (r : ℝ) = 4 * (∑ p ∈ (Finset.Icc 1 (Nat.floor (z ^ (1 / (r : ℝ))))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by ring
                rw [harg, Real.exp_add]; ring
            _ ≤ Cran * (Real.exp 48 * (Real.log z) ^ 4) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_left hExpM hCranpos.le
            _ = Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by ring
        have hSsum : ∑ b ∈ Bsetr, F0 b ≤ z * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
          have hterm : ∀ b ∈ Bsetr, F0 b ≤ z * (F0 b / (b : ℝ)) := by
            intro b hb; have hb1 : 1 ≤ b := hbp1 b hb; have hbz : (b : ℝ) ≤ z := by have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1; exact le_trans (by exact_mod_cast hI.2) (Nat.floor_le hzpos.le)
            have hF0val : F0 b = (b : ℝ) * (F0 b / (b : ℝ)) := by
              have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
              exact (mul_div_cancel₀ (F0 b) hb0).symm
            have hF0nn : 0 ≤ F0 b := by rw [hF0def]; exact sq_nonneg _
            have hbpos : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
            calc F0 b = (b : ℝ) * (F0 b / (b : ℝ)) := hF0val
              _ ≤ z * (F0 b / (b : ℝ)) := mul_le_mul_of_nonneg_right hbz (div_nonneg hF0nn hbpos.le)
          calc ∑ b ∈ Bsetr, F0 b ≤ ∑ b ∈ Bsetr, z * (F0 b / (b : ℝ)) := Finset.sum_le_sum hterm
            _ = z * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) := by rw [Finset.mul_sum]
            _ ≤ z * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by apply mul_le_mul_of_nonneg_left hSval hzpos.le
        -- bound the bracket in sigma bound
        have hlogu_pos : 0 < Real.log u := by linarith
        have hu_le_z13 : u ≤ z ^ (1 / 3 : ℝ) := by
          rw [hudef]; apply Real.rpow_le_rpow_of_exponent_le hz1; have hr3 : (3 : ℝ) ≤ (r : ℝ) + 1 := by
            have h : (3 : ℕ) ≤ r + 1 := by omega
            exact_mod_cast h
          exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hr3
        have hbracket : ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) ≤ (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
          have hexpand : ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) = (2 / Real.log u) * ((y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)) + u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b) := by
            symm
            rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b hb; have hb0 : (b : ℝ) ≠ 0 := by have hb1 := hbp1 b hb; exact_mod_cast (by omega : b ≠ 0)
            have hlu0 : Real.log u ≠ 0 := ne_of_gt hlogu_pos; field_simp
            try ring
          rw [hexpand]; have h1 : 2 / Real.log u = 2 * (((r : ℝ) + 1) / Real.log z) := by rw [hlogu_eq]; field_simp; try ring
          have h2 : u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b) ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
            have hu_le : u ≤ z ^ (1 / 3 : ℝ) := hu_le_z13; have hlogu_le' : Real.log u ≤ Real.log z := hlogu_le; have hpow : (1 + Real.log u) ^ 3 ≤ (1 + Real.log z) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3; have hS := hSsum; have hz1' : (1 : ℝ) ≤ z := hz1; have hprod : u * z ≤ z ^ (4 / 3 : ℝ) := by
              have hz13 : z ^ (1 / 3 : ℝ) * z = z ^ (4 / 3 : ℝ) := by rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hzpos, Real.rpow_one]
              rw [← hz13]; exact mul_le_mul_of_nonneg_right hu_le hzpos.le
            calc u * (1 + Real.log u) ^ 3 * (∑ b ∈ Bsetr, F0 b)
                ≤ u * (1 + Real.log z) ^ 3 * (z * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
                  have hu0 : (0 : ℝ) ≤ u := le_trans (by norm_num : (0 : ℝ) ≤ 2) hu2; have hpowz0 : 0 ≤ (1 + Real.log z) ^ 3 := pow_nonneg (by linarith [hlogz_pos]) 3; have hmul1 : u * (1 + Real.log u) ^ 3 ≤ u * (1 + Real.log z) ^ 3 := mul_le_mul_of_nonneg_left hpow hu0; have hS0 : 0 ≤ ∑ b ∈ Bsetr, F0 b := by apply Finset.sum_nonneg; intro b hb; rw [hF0def]; exact sq_nonneg _
                  exact mul_le_mul hmul1 hS hS0 (mul_nonneg hu0 hpowz0)
              _ = (u * z) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by ring
              _ ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by apply mul_le_mul_of_nonneg_right _ (by positivity); apply mul_le_mul_of_nonneg_right hprod (by positivity)
          have h3 : (2 / Real.log u) * ((y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)) ≤ 2 * (((r : ℝ) + 1) / Real.log z) * (((y : ℝ) + z) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
            rw [h1]; have hsumY : (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b) ≤ ((y : ℝ) + z) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by
              have hA : (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) ≤ (y : ℝ) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := mul_le_mul_of_nonneg_left hSval (Nat.cast_nonneg y)
              calc (y : ℝ) * (∑ b ∈ Bsetr, F0 b / (b : ℝ)) + (∑ b ∈ Bsetr, F0 b)
                  ≤ (y : ℝ) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := add_le_add hA hSsum
                _ = ((y : ℝ) + z) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) := by ring
            have hcoefpos : 0 ≤ 2 * (((r : ℝ) + 1) / Real.log z) := by positivity
            exact mul_le_mul_of_nonneg_left hsumY hcoefpos
          have h4 := add_le_add h3 h2; exact h4.trans_eq (by ring)
        have hsig := hsigma; have hsig2 : ∑ n ∈ Sfr, F0 n ≤ (4 : ℝ) ^ (45 * r) * ∑ b ∈ Bsetr, F0 b * (2 * ((y : ℝ) / (b : ℝ) + 1) / Real.log u + u * (1 + Real.log u) ^ 3) := hsig; have hbound1 := hsig2.trans (mul_le_mul_of_nonneg_left hbracket (by positivity)); simpa [mul_assoc, mul_comm, mul_left_comm] using hbound1
      have hsumIVbound : ∑ n ∈ SIV, F0 n ≤ ∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ (45 * r) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) := by rw [hsumIVfiber]; apply Finset.sum_le_sum; intro r hr; exact hfiber_bound r hr
      -- sum over r using hV8
      have hV8a := hV8 r0; have hV8b : ∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ 45) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) ≤ Cv8 := by
        refine le_trans ?_ hV8a
        apply Finset.sum_le_sum; intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1; have hE0 : 0 ≤ Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)) := by positivity
        have hA0 : 0 ≤ ((4 : ℝ) ^ 45) ^ r := by positivity
        have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by simpa using add_le_add_right (Nat.cast_nonneg r) 1
        have hA1 : ((4 : ℝ) ^ 45) ^ r ≤ ((4 : ℝ) ^ 45) ^ r * ((r : ℝ) + 1) := by simpa using mul_le_mul_of_nonneg_left hr1 hA0
        exact mul_le_mul_of_nonneg_right hA1 hE0
      have hsumIValg : ∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ (45 * r) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) ≤ cIV * (y : ℝ) * Lx ^ 3 := by
        have hfac : ∀ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ (45 * r) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3)) ≤ (Cran * Real.exp 48 * (Real.log z) ^ 4) * (2 * ((y : ℝ) + z) / Real.log z * (((4 : ℝ) ^ 45) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (((4 : ℝ) ^ 45) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
          intro r hr; have hKdb : (4 : ℝ) ^ (45 * r) = ((4 : ℝ) ^ 45) ^ r := by rw [pow_mul]
          rw [hKdb]; ring_nf; exact le_rfl
        have hsum1 : ∑ r ∈ Finset.Icc 2 r0, (((4 : ℝ) ^ 45) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) ≤ Cv8 := hV8a
        calc ∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ (45 * r) * (Cran * Real.exp 48 * (Real.log z) ^ 4 * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) * (2 * ((y : ℝ) + z) * (((r : ℝ) + 1) / Real.log z) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3))
            ≤ ∑ r ∈ Finset.Icc 2 r0, (Cran * Real.exp 48 * (Real.log z) ^ 4) * (2 * ((y : ℝ) + z) / Real.log z * (((4 : ℝ) ^ 45) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (((4 : ℝ) ^ 45) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := Finset.sum_le_sum hfac
          _ = (Cran * Real.exp 48 * (Real.log z) ^ 4) * (2 * ((y : ℝ) + z) / Real.log z * (∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ 45) ^ r * ((r : ℝ) + 1) * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ))) + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * (∑ r ∈ Finset.Icc 2 r0, ((4 : ℝ) ^ 45) ^ r * Real.exp (-(1 / 10) * (r : ℝ) * Real.log (r : ℝ)))) := by
              conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r hr; ring
          _ ≤ (Cran * Real.exp 48 * (Real.log z) ^ 4) * (2 * ((y : ℝ) + z) / Real.log z * Cv8 + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); have hpos1 : 0 ≤ 2 * ((y : ℝ) + z) / Real.log z := by positivity
              have hpos2 : 0 ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hpos1)
                (mul_le_mul_of_nonneg_left hV8b hpos2)
          _ ≤ cIV * (y : ℝ) * Lx ^ 3 := by
              have hlogz_pow : Real.log z ^ 4 ≤ Lx ^ 4 := pow_le_pow_left₀ hlogz_pos.le hlogz_le 4; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hz0 : (0 : ℝ) ≤ z := hzpos.le; have hLx1 : 1 ≤ Lx := by linarith
              have hLx3 : Lx ≤ Lx ^ 3 := by
                calc Lx = Lx ^ 1 := (pow_one Lx).symm
                  _ ≤ Lx ^ 3 := pow_le_pow_right₀ hLx1 (by norm_num)
              have hlogz3 : Real.log z ^ 3 ≤ Lx ^ 3 := pow_le_pow_left₀ hlogz_pos.le hlogz_le 3; have hpart1 : 2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 4 ≤ 4 * (y : ℝ) * Cv8 * Lx ^ 3 := by
                have h1 : (y : ℝ) + z ≤ 2 * (y : ℝ) := by linarith [hz_le_y]
                have h2 : 2 * ((y : ℝ) + z) / Real.log z * Real.log z ^ 4 = 2 * ((y : ℝ) + z) * Real.log z ^ 3 := by have hne : Real.log z ≠ 0 := ne_of_gt hlogz_pos; field_simp
                have h3 : 2 * ((y : ℝ) + z) ≤ 4 * (y : ℝ) := by linarith
                have h4 : 2 * ((y : ℝ) + z) * Real.log z ^ 3 ≤ 4 * (y : ℝ) * Lx ^ 3 := by apply mul_le_mul h3 hlogz3 (by positivity) (by positivity)
                calc 2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 4
                    = (2 * ((y : ℝ) + z) / Real.log z * Real.log z ^ 4) * Cv8 := by ring
                  _ = (2 * ((y : ℝ) + z) * Real.log z ^ 3) * Cv8 := by rw [h2]
                  _ = (2 * ((y : ℝ) + z) * Real.log z ^ 3) * Cv8 := by ring
                  _ ≤ (4 * (y : ℝ) * Lx ^ 3) * Cv8 := mul_le_mul_of_nonneg_right h4 hCv80
                  _ = 4 * (y : ℝ) * Cv8 * Lx ^ 3 := by ring
              have hpart2 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 4 ≤ Cv8 * (y : ℝ) * Lx ^ 3 := by
                have h1 : Real.log z ^ 4 ≤ (1 + Real.log z) ^ 4 := by apply pow_le_pow_left₀ hlogz_pos.le; linarith
                have h2 : (1 + Real.log z) ^ 3 * Real.log z ^ 4 ≤ (1 + Real.log z) ^ 7 := by
                  calc (1 + Real.log z) ^ 3 * Real.log z ^ 4
                      ≤ (1 + Real.log z) ^ 3 * (1 + Real.log z) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = (1 + Real.log z) ^ 7 := by ring
                have h3 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 7 ≤ (y : ℝ) := hcutIV; have h4 : z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 4 ≤ (y : ℝ) := by
                  calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 4
                      = z ^ (4 / 3 : ℝ) * ((1 + Real.log z) ^ 3 * Real.log z ^ 4) := by ring
                    _ ≤ z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 7 := by apply mul_le_mul_of_nonneg_left h2 (by positivity)
                    _ ≤ (y : ℝ) := h3
                have h5 : 0 ≤ (y : ℝ) := hy0
                calc z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 4
                    = Cv8 * (z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Real.log z ^ 4) := by ring
                  _ ≤ Cv8 * (y : ℝ) := mul_le_mul_of_nonneg_left h4 hCv80
                  _ ≤ Cv8 * (y : ℝ) * Lx ^ 3 := by
                      have hL3 : 1 ≤ Lx ^ 3 := by
                        calc (1 : ℝ) = 1 ^ 3 := by norm_num
                          _ ≤ Lx ^ 3 := pow_le_pow_left₀ (by norm_num) hLx1 3
                      have hpos : 0 ≤ Cv8 * (y : ℝ) := mul_nonneg hCv80 hy0; simpa using mul_le_mul_of_nonneg_left hL3 hpos
              calc (Cran * Real.exp 48 * (Real.log z) ^ 4) * (2 * ((y : ℝ) + z) / Real.log z * Cv8 + z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8)
                  = Cran * Real.exp 48 * ((2 * ((y : ℝ) + z) / Real.log z * Cv8 * Real.log z ^ 4) + (z ^ (4 / 3 : ℝ) * (1 + Real.log z) ^ 3 * Cv8 * Real.log z ^ 4)) := by ring
                _ ≤ Cran * Real.exp 48 * (4 * (y : ℝ) * Cv8 * Lx ^ 3 + Cv8 * (y : ℝ) * Lx ^ 3) := by apply mul_le_mul_of_nonneg_left _ (by positivity); exact add_le_add hpart1 hpart2
                _ = 5 * Cran * Real.exp 48 * Cv8 * (y : ℝ) * Lx ^ 3 := by ring
                _ ≤ cIV * (y : ℝ) * Lx ^ 3 := by
                    have hExp48 : 0 < Real.exp 48 := Real.exp_pos 48; have hposL : (0 : ℝ) ≤ (y : ℝ) * Lx ^ 3 := by positivity
                    have hcoef : 5 * Cran * Real.exp 48 * Cv8 ≤ cIV := by
                      dsimp only [cIV]; have h1 : 5 * Cv8 ≤ 1000 * (Cv8 + 1) := by have hb : 5 * Cv8 ≤ 1000 * Cv8 := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 1000) hCv80; have hc : 1000 * Cv8 ≤ 1000 * (Cv8 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num); exact hb.trans hc
                      have h2 : Cran * Real.exp 48 * (5 * Cv8) ≤ Cran * Real.exp 48 * (1000 * (Cv8 + 1)) := by apply mul_le_mul_of_nonneg_left h1 (by positivity)
                      simpa [mul_assoc, mul_left_comm, mul_comm] using h2
                    calc 5 * Cran * Real.exp 48 * Cv8 * (y : ℝ) * Lx ^ 3
                        = (5 * Cran * Real.exp 48 * Cv8) * ((y : ℝ) * Lx ^ 3) := by ring
                      _ ≤ cIV * ((y : ℝ) * Lx ^ 3) := mul_le_mul_of_nonneg_right hcoef hposL
                      _ = cIV * (y : ℝ) * Lx ^ 3 := by ring
      exact hsumIVbound.trans hsumIValg
    · push Not at hwle
      have hempty : SIV = ∅ := by apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn; have hR2 : n ∈ R2s := (Finset.mem_filter.mp hn).1; have hR1 : n ∈ R1s := (Finset.mem_filter.mp hR2).1; have hqgt : w < (Nat.minFac (D n) : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hn).2; have hqle : (Nat.minFac (D n) : ℝ) ≤ sqz := le_of_not_gt (Finset.mem_filter.mp hR1).2; linarith
      rw [hempty]; simp only [Finset.sum_empty]; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hL3 : (0 : ℝ) ≤ Lx ^ 3 := by positivity
      exact mul_nonneg (mul_nonneg hcIV0 hy0) hL3
  -- small numbers
  have hBoundSmall : ∑ n ∈ Ssmall, F0 n ≤ cSm * (y : ℝ) * Lx ^ 3 := by
    have hsub : Ssmall ⊆ Finset.Icc 1 (Nat.floor z) := by intro n hn; have hmem := Finset.mem_filter.mp hn; have hI := Finset.mem_Ioc.mp hmem.1; exact Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩
    have hsum1 : ∑ n ∈ Ssmall, F0 n ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by rw [hF0def]; exact sq_nonneg _); have hsum2 : ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n ≤ (Nat.floor z : ℝ) * (1 + Real.log (Nat.floor z)) ^ 4 := by simpa [hF0def] using sum_f_Icc_le_z8w3q (Nat.floor z)
    have hfz : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hzpos.le; have hflpos : 0 < (Nat.floor z : ℝ) := by exact_mod_cast (by omega : 0 < Nat.floor z)
    have hlogfl : Real.log (Nat.floor z : ℝ) ≤ Real.log z := Real.log_le_log hflpos hfz; have hflog0 : 0 ≤ Real.log (Nat.floor z : ℝ) := Real.log_nonneg (by exact_mod_cast hfloorz1); have hpow1 : (1 + Real.log (Nat.floor z : ℝ)) ^ 4 ≤ (1 + Real.log z) ^ 4 := pow_le_pow_left₀ (add_nonneg zero_le_one hflog0) (add_le_add_right hlogfl 1) 4; have hLx1 : 1 ≤ Lx := by linarith
    have hLx3 : 1 ≤ Lx ^ 3 := by
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ Lx ^ 3 := pow_le_pow_left₀ (by norm_num) hLx1 3
    calc ∑ n ∈ Ssmall, F0 n ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor z), F0 n := hsum1
      _ ≤ (Nat.floor z : ℝ) * (1 + Real.log (Nat.floor z)) ^ 4 := hsum2
      _ ≤ z * (1 + Real.log z) ^ 4 := by apply mul_le_mul hfz hpow1 (by positivity) hzpos.le
      _ ≤ (y : ℝ) := hsmallZ
      _ ≤ cSm * (y : ℝ) * Lx ^ 3 := by
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hc : (1 : ℝ) ≤ cSm := by dsimp only [cSm]; norm_num
          have h1 : (y : ℝ) ≤ cSm * (y : ℝ) := by
            calc (y : ℝ) = 1 * (y : ℝ) := (one_mul _).symm
              _ ≤ cSm * (y : ℝ) := mul_le_mul_of_nonneg_right hc hy0
          have h2 : cSm * (y : ℝ) ≤ cSm * (y : ℝ) * Lx ^ 3 := by have hpos : 0 ≤ cSm * (y : ℝ) := mul_nonneg hcSm0 hy0; simpa using mul_le_mul_of_nonneg_left hLx3 hpos
          linarith
  -- combine
  have hspIoc : ∑ n ∈ Finset.Ioc (x - y) x, F0 n = ∑ n ∈ Ssmall, F0 n + ∑ n ∈ Slarge, F0 n := by
    simpa only [Ssmall, Slarge] using
      (Finset.sum_filter_add_sum_filter_not (Finset.Ioc (x - y) x) (fun n => n ≤ Nat.floor z)
        (fun n => F0 n)).symm
  have hspSlarge1 : ∑ n ∈ Slarge, F0 n = ∑ n ∈ SI, F0 n + ∑ n ∈ R1s, F0 n := by
    simpa only [SI, R1s] using
      (Finset.sum_filter_add_sum_filter_not Slarge (fun n => sqz < (Nat.minFac (D n) : ℝ))
        (fun n => F0 n)).symm
  have hspR1 : ∑ n ∈ R1s, F0 n = ∑ n ∈ SII, F0 n + ∑ n ∈ R2s, F0 n := by
    simpa only [SII, R2s] using
      (Finset.sum_filter_add_sum_filter_not R1s (fun n => (B n : ℝ) ≤ sqz)
        (fun n => F0 n)).symm
  have hspR2 : ∑ n ∈ R2s, F0 n = ∑ n ∈ SIII, F0 n + ∑ n ∈ SIV, F0 n := by
    simpa only [SIII, SIV] using
      (Finset.sum_filter_add_sum_filter_not R2s (fun n => (Nat.minFac (D n) : ℝ) ≤ w)
        (fun n => F0 n)).symm
  have hsumFinal : ∑ n ∈ Finset.Ioc (x - y) x, F0 n ≤ Cmain * (y : ℝ) * Lx ^ 3 := by
    rw [hspIoc, hspSlarge1, hspR1, hspR2]; have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hLx3n : 0 ≤ Lx ^ 3 := by positivity
    have h1 := hBoundSmall; have h2 := hBoundI; have h3 := hBoundII; have h4 := hBoundIII; have h5 := hBoundIV; have hs : cSm + cI + cII + cIII + cIV ≤ Cmain := by dsimp only [Cmain]; linarith
    have hsum := add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 h5)))
    calc ∑ n ∈ Ssmall, F0 n + (∑ n ∈ SI, F0 n + (∑ n ∈ SII, F0 n + (∑ n ∈ SIII, F0 n + ∑ n ∈ SIV, F0 n)))
        ≤ (cSm + cI + cII + cIII + cIV) * (y : ℝ) * Lx ^ 3 := by
          have eq : (cSm + cI + cII + cIII + cIV) * (y : ℝ) * Lx ^ 3 = cSm * (y : ℝ) * Lx ^ 3 + (cI * (y : ℝ) * Lx ^ 3 + (cII * (y : ℝ) * Lx ^ 3 + (cIII * (y : ℝ) * Lx ^ 3 + cIV * (y : ℝ) * Lx ^ 3))) := by ring
          rw [eq]; exact hsum
      _ ≤ Cmain * (y : ℝ) * Lx ^ 3 := by apply mul_le_mul_of_nonneg_right _ (by positivity); exact mul_le_mul_of_nonneg_right hs hy0
  simpa [hF0def, hLxdef] using hsumFinal
private lemma shiu_d2_final_z8w3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → x ≤ y ^ 3 → ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2
        ≤ C * (y : ℝ) * Real.log x ^ 3 := by
  obtain ⟨Cmain, hCmain0, hEv⟩ := shiu_main_ev_z8w3q; rw [Filter.eventually_atTop] at hEv; obtain ⟨X0, hX0⟩ := hEv; let Xm : ℕ := max X0 2; let Msmall : ℝ := (Xm : ℝ) * (1 + Real.log (Xm : ℝ)) ^ 4 + 1; have hMsmall0 : 0 ≤ Msmall := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num); let Csmall : ℝ := Msmall / (Real.log 2) ^ 3; have hCsmall0 : 0 ≤ Csmall := by positivity
  let C : ℝ := max Cmain Csmall; have hC0 : 0 ≤ C := le_trans hCmain0 (le_max_left _ _); refine ⟨C, hC0, fun x y hx2 hxy => ?_⟩
  have hy1 : 1 ≤ y := by
    by_contra hnot; push Not at hnot; have : y ^ 3 ≤ 1 := by have := Nat.pow_le_pow_left (by omega : y ≤ 1) 3; simpa using this
    omega
  have hyR0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y; have hlogx_ge : Real.log 2 ≤ Real.log x := by apply Real.log_le_log (by norm_num); exact_mod_cast hx2
  have hLx0 : 0 ≤ Real.log x := le_trans hlog2pos.le hlogx_ge; have hLx3pos : 0 ≤ Real.log x ^ 3 := by positivity
  by_cases hxX : X0 ≤ x
  · by_cases hyx : y ≤ x
    · have h1 := hX0 x hxX y hyx hxy
      refine h1.trans ?_
      have hCmainle : Cmain ≤ C := le_max_left _ _; have hy0 : (0 : ℝ) ≤ y := hyR0; have hL3p : 0 ≤ Real.log x ^ 3 := hLx3pos; have ha : Cmain * (y : ℝ) ≤ C * (y : ℝ) := mul_le_mul_of_nonneg_right hCmainle hy0; have hb : Cmain * (y : ℝ) * Real.log x ^ 3 ≤ C * (y : ℝ) * Real.log x ^ 3 := mul_le_mul_of_nonneg_right ha hL3p; exact hb
    · push Not at hyx
      have hxy0 : x - y = 0 := by omega
      have hIoc : Finset.Ioc (x - y) x = Finset.Ioc (x - x) x := by rw [hxy0, Nat.sub_self]
      have hx3 : x ≤ x ^ 3 := by
        have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
        have hx3R : (x : ℝ) ≤ (x : ℝ) ^ 3 := by nlinarith [hx1, sq_nonneg (x : ℝ)]
        exact_mod_cast hx3R
      have h1 := hX0 x hxX x le_rfl hx3; have h2 : ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2 = ∑ n ∈ Finset.Ioc (x - x) x, ((n.divisors.card : ℝ)) ^ 2 := by rw [hIoc]
      rw [h2]; refine h1.trans ?_
      have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast (le_of_lt hyx)
      have hprod : Cmain * (x : ℝ) * Real.log x ^ 3 ≤ Cmain * (y : ℝ) * Real.log x ^ 3 := by have h1' : Cmain * (x : ℝ) ≤ Cmain * (y : ℝ) := mul_le_mul_of_nonneg_left hxyR hCmain0; exact mul_le_mul_of_nonneg_right h1' hLx3pos
      refine hprod.trans ?_
      have hCmainle : Cmain ≤ C := le_max_left _ _; have ha : Cmain * (y : ℝ) ≤ C * (y : ℝ) := mul_le_mul_of_nonneg_right hCmainle hyR0; exact mul_le_mul_of_nonneg_right ha hLx3pos
  · have hxle : x ≤ Xm := by
      have hxlt : x < X0 := by omega
      exact le_trans (le_of_lt hxlt) (le_max_left _ _)
    have hsub : Finset.Ioc (x - y) x ⊆ Finset.Icc 1 x := by intro n hn; have hI := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    have hsum1 : ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 x, ((n.divisors.card : ℝ)) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity); have hsum2 := sum_f_Icc_le_z8w3q x; have hxRpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxleR : (x : ℝ) ≤ (Xm : ℝ) := by exact_mod_cast hxle
    have hXmpos : (0 : ℝ) < Xm := by
      have : 2 ≤ Xm := le_max_right _ _; have : 0 < Xm := by omega
      exact_mod_cast this
    have hlogx_le : Real.log x ≤ Real.log (Xm : ℝ) := Real.log_le_log hxRpos hxleR; have hbase : (x : ℝ) * (1 + Real.log x) ^ 4 ≤ Msmall := by
      have h1 : (x : ℝ) * (1 + Real.log x) ^ 4 ≤ (Xm : ℝ) * (1 + Real.log (Xm : ℝ)) ^ 4 := by apply mul_le_mul hxleR _ (by positivity) (by positivity); exact pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith [hMsmall0]
    have hsumle : ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2 ≤ Msmall := by
      refine hsum1.trans (hsum2.trans ?_)
      exact hbase
    refine hsumle.trans ?_
    have h1 : Msmall = Csmall * (Real.log 2) ^ 3 := by dsimp only [Csmall]; have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos; field_simp
    have h2 : Csmall * (Real.log 2) ^ 3 ≤ Csmall * (Real.log x) ^ 3 := by apply mul_le_mul_of_nonneg_left _ hCsmall0; exact pow_le_pow_left₀ hlog2pos.le hlogx_ge 3
    have h3 : Csmall * (Real.log x) ^ 3 ≤ C * (y : ℝ) * (Real.log x) ^ 3 := by
      have hCsmallle : Csmall ≤ C := le_max_right _ _; have h1 : Csmall * (Real.log x) ^ 3 ≤ C * (Real.log x) ^ 3 := mul_le_mul_of_nonneg_right hCsmallle hLx3pos; have hy1R : (1 : ℝ) ≤ y := by exact_mod_cast hy1
      have h2 : C * (Real.log x) ^ 3 ≤ C * (y : ℝ) * (Real.log x) ^ 3 := by
        have hCy : C ≤ C * (y : ℝ) := by
          calc C = C * 1 := (mul_one C).symm
            _ ≤ C * (y : ℝ) := mul_le_mul_of_nonneg_left hy1R hC0
        exact mul_le_mul_of_nonneg_right hCy hLx3pos
      exact h1.trans h2
    have h4 : Msmall ≤ C * (y : ℝ) * (Real.log x) ^ 3 := by rw [h1]; exact h2.trans h3
    exact h4
/-- LEAF: p. 362, first term of display 20, CITED, Theorem 2 of reference 12, P. Shiu, A
Brun-Titchmarsh theorem for multiplicative functions, J. reine angew. Math. 313, 1980, pp. 161 to 170, for `f = d²`, so that `Σ_p f(p)/p = 4 log log x + O(1)`, with `β = 1/3`:
`Σ_{x-y < n ≤ x} d(n)² ≪ y (log x)³` for `x^{1/3} ≤ y`; for `y > x` the interval is cut at 0.
Not proved here. -/
theorem shiu_d2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → x ≤ y ^ 3 → ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2 ≤ C * y * Real.log x ^ 3 := by exact shiu_d2_final_z8w3q
/-! ### The window form of display 16, PROVED -/
/-- From the uniform Siegel and Walfisz bound at `Y = 2N`, the hypothesis `hAP` of
`Decomp1519.R_bound` holds with `E = 4 C N / L^{A'}`: the window `[N, N + t]` is a difference
of two values of `ψ(x; q, b) - x/φ(q)`. p. 361, displays 15 and 16. PROVED. -/
theorem hAP_of_SW {D A' C : ℝ}
    (hSW : ∀ Y : ℕ, 2 ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L Y ^ D → ∀ b : ℕ, b < q → Nat.Coprime b q → ∀ x : ℕ, x ≤ Y →
        |psiAP x q b - x / (Nat.totient q : ℝ)| ≤ C * Y / L Y ^ A')
    (hC : 0 ≤ C) (hA' : 0 ≤ A') {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q)
    (hqD : (q : ℝ) ≤ L ((2 * N : ℕ) : ℝ) ^ D) :
    ∀ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), ∀ t ≤ N, ‖∑ n ∈ Finset.Icc N (N + t), (((if n % q = b then Λ n else 0 : ℝ) : ℂ) - ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ))‖ ≤ 4 * C * N / L N ^ A' := by
  intro b hb t ht; rw [Finset.mem_filter, Finset.mem_range] at hb; obtain ⟨hbq, hcop⟩ := hb; set f : ℕ → ℝ := fun n => (if n % q = b then Λ n else 0) - 1 / (Nat.totient q : ℝ) with hf; have hcast : ∑ n ∈ Finset.Icc N (N + t), (((if n % q = b then Λ n else 0 : ℝ) : ℂ) - ((1 / (Nat.totient q : ℝ) : ℝ) : ℂ)) = ((∑ n ∈ Finset.Icc N (N + t), f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, Complex.ofReal_sub]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]; have hIcc : Finset.Icc N (N + t) = Finset.Ioc (N - 1) (N + t) := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : ∑ n ∈ Finset.Ioc (N - 1) (N + t), f n = ∑ n ∈ Finset.Ioc 0 (N + t), f n - ∑ n ∈ Finset.Ioc 0 (N - 1), f n := by rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (N - 1)) (by omega : N - 1 ≤ N + t)]; ring
  have hpsi : ∀ x : ℕ, ∑ n ∈ Finset.Ioc 0 x, f n = psiAP x q b - x / (Nat.totient q : ℝ) := by intro x; simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, psiAP, nsmul_eq_mul, Nat.sub_zero]; ring
  rw [hIcc, hsplit, hpsi, hpsi]; have hY : 2 ≤ 2 * N := by omega
  have h1 := hSW (2 * N) hY q hq hqD b hbq hcop (N + t) (by omega); have h2 := hSW (2 * N) hY q hq hqD b hbq hcop (N - 1) (by omega); have hL := L_pos hN; have hLle : L N ≤ L ((2 * N : ℕ) : ℝ) := by
    unfold L; have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact Real.log_le_log this (by push_cast; linarith)
  have hpow : L N ^ A' ≤ L ((2 * N : ℕ) : ℝ) ^ A' := Real.rpow_le_rpow hL.le hLle hA'; have hpos : 0 < L N ^ A' := Real.rpow_pos_of_pos hL _; have hmono : C * ((2 * N : ℕ) : ℝ) / L ((2 * N : ℕ) : ℝ) ^ A' ≤ C * ((2 * N : ℕ) : ℝ) / L N ^ A' := div_le_div_of_nonneg_left (by positivity) hpos hpow; have hcast2 : C * ((2 * N : ℕ) : ℝ) / L N ^ A' = 2 * C * N / L N ^ A' := by push_cast; ring
  calc |psiAP (N + t) q b - ((N + t : ℕ) : ℝ) / (Nat.totient q : ℝ) - (psiAP (N - 1) q b - ((N - 1 : ℕ) : ℝ) / (Nat.totient q : ℝ))|
      ≤ |psiAP (N + t) q b - ((N + t : ℕ) : ℝ) / (Nat.totient q : ℝ)| +
        |psiAP (N - 1) q b - ((N - 1 : ℕ) : ℝ) / (Nat.totient q : ℝ)| := abs_sub _ _
    _ ≤ 2 * C * N / L N ^ A' + 2 * C * N / L N ^ A' := by rw [← hcast2]; exact add_le_add (h1.trans hmono) (h2.trans hmono)
    _ = 4 * C * N / L N ^ A' := by ring
/-! ### Display 18, PROVED: `R ≪ N L^{-D}` on the major arcs -/
/-- The algebra of display 18: with `φ ≤ q ≤ P ≤ v`, `q |η| N ≤ v`, `E = 4 C N/(u v ℓ)`,
`log 2N ≤ 2ℓ`, `128 C ≤ ℓ` and `16 P ℓ² u ≤ N`, the bound of `R_bound` is at most `N/u`.
PROVED. -/
theorem rho_alg {φ q P v u ℓ C N η lg : ℝ} (hφ0 : 0 ≤ φ) (hφq : φ ≤ q) (hqP : q ≤ P)
    (hPv : P ≤ v) (hq0 : 0 ≤ q) (hηv : q * (|η| * N) ≤ v) (hu : 0 < u) (hv : 0 < v)
    (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hN : 0 ≤ N) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 2 * ℓ)
    (hCℓ : 128 * C ≤ ℓ) (hbig : 16 * P * ℓ ^ 2 * u ≤ N) :
    φ * ((1 + 2 * π * |η| * N) * (4 * C * N / (u * v * ℓ))) + 2 * q * lg ^ 2 ≤ N / u := by
  have hηN : 0 ≤ |η| * N := mul_nonneg (abs_nonneg _) hN
  have hπ : π < 4 := Real.pi_lt_four; have h1 : φ * (1 + 2 * π * |η| * N) ≤ 9 * v := by
    have : φ * (1 + 2 * π * |η| * N) ≤ q * (1 + 2 * π * |η| * N) := mul_le_mul_of_nonneg_right hφq (by positivity)
    have h2 : q * (1 + 2 * π * |η| * N) = q + 2 * π * (q * (|η| * N)) := by ring
    nlinarith [Real.pi_pos]
  have hE0 : 0 ≤ 4 * C * N / (u * v * ℓ) := by positivity
  have hA : φ * ((1 + 2 * π * |η| * N) * (4 * C * N / (u * v * ℓ))) ≤ N / (2 * u) := by
    rw [← mul_assoc]
    calc φ * (1 + 2 * π * |η| * N) * (4 * C * N / (u * v * ℓ))
        ≤ 9 * v * (4 * C * N / (u * v * ℓ)) := mul_le_mul_of_nonneg_right h1 hE0
      _ = 36 * C * N / (u * ℓ) := by field_simp; ring
      _ ≤ N / (2 * u) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; have h3 := mul_le_mul_of_nonneg_left hCℓ (mul_nonneg hN hu.le); have h4 := mul_nonneg (mul_nonneg hC hN) hu.le; nlinarith
  have hB : 2 * q * lg ^ 2 ≤ N / (2 * u) := by
    have hlg2 : lg ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    have : 2 * q * lg ^ 2 ≤ 8 * P * ℓ ^ 2 := by have := mul_le_mul hqP hlg2 (sq_nonneg _) (by linarith); linarith
    refine this.trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have : N / (2 * u) + N / (2 * u) = N / u := by field_simp; ring
  linarith
/-- `ℓ^{(B/4) n} = (ℓ^{B/4})^n`. -/
lemma rpow_quarter {ℓ : ℝ} (hℓ : 0 < ℓ) (B : ℝ) (n : ℕ) :
    ℓ ^ (B / 4 * n) = (ℓ ^ (B / 4)) ^ n := Real.rpow_mul_natCast hℓ.le _ _
lemma rpow_half_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (B : ℝ) : ℓ ^ (B / 2) = (ℓ ^ (B / 4)) ^ 2 := by rw [← rpow_quarter hℓ]; congr 1; push_cast; ring
lemma rpow_full_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (B : ℝ) : ℓ ^ B = (ℓ ^ (B / 4)) ^ 4 := by rw [← rpow_quarter hℓ]; congr 1; push_cast; ring
/-- Display 18, p. 362: from the uniform Siegel and Walfisz bound with `D = B/2` and
`A' = 7B/4 + B + 1`, `|R(η, q, a)| ≤ N L^{-7B/4}` on every major arc, once `ℓ = L ≥ 128 C`
and `16 L^{9B/4 + 2} ≤ N`. From `Decomp1519.R_bound`, `hAP_of_SW` and `rho_alg`. PROVED. -/
theorem R_small {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hSW : ∀ Y : ℕ, 2 ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L Y ^ (Bexp A / 2) → ∀ b : ℕ, b < q → Nat.Coprime b q → ∀ x : ℕ, x ≤ Y →
        |psiAP x q b - x / (Nat.totient q : ℝ)| ≤ C * Y / L Y ^ (7 * (Bexp A / 4) + Bexp A + 1))
    {N : ℕ} (hN : 3 ≤ N) (hℓ1 : 1 ≤ L N) (hCℓ : 128 * C ≤ L N)
    (hbig : 16 * (L N ^ (Bexp A / 4)) ^ 2 * L N ^ 2 * (L N ^ (Bexp A / 4)) ^ 7 ≤ N) :
    ∀ q ∈ Qs N A, ∀ a ∈ As q, ∀ η ∈ Ioo (-wq N A q) (wq N A q), ‖R N q a η‖ ≤ N / (L N ^ (Bexp A / 4)) ^ 7 := by
  intro q hq a ha η hη; have hB : 0 < Bexp A := by unfold Bexp; linarith
  have hℓ : 0 < L N := by linarith
  set ℓ := L N with hℓdef; set r := ℓ ^ (Bexp A / 4) with hr; have hr1 : 1 ≤ r := Real.one_le_rpow hℓ1 (by linarith); have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; have hqQ : (q : ℝ) ≤ r ^ 2 := by
    have h := (Finset.mem_Icc.mp hq).2; have h2 : (q : ℝ) ≤ ℓ ^ (Bexp A / 2) := (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg hℓ.le _))
    rwa [rpow_half_eq hℓ] at h2
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2; have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hqD : (q : ℝ) ≤ L ((2 * N : ℕ) : ℝ) ^ (Bexp A / 2) := by
    have h1 : ℓ ≤ L ((2 * N : ℕ) : ℝ) := by simp only [hℓdef, L]; exact Real.log_le_log hNpos (by push_cast; linarith)
    have h2 : ℓ ^ (Bexp A / 2) ≤ L ((2 * N : ℕ) : ℝ) ^ (Bexp A / 2) := Real.rpow_le_rpow hℓ.le h1 (by linarith); rw [rpow_half_eq hℓ] at h2; exact hqQ.trans h2
  have hAP := hAP_of_SW hSW hC (by linarith) (by omega : 2 ≤ N) hq1 hqD; have hR := R_bound N q a (by omega) hq1 hcop η _ hAP; refine hR.trans ?_
  have hpowA : L N ^ (7 * (Bexp A / 4) + Bexp A + 1) = r ^ 7 * r ^ 4 * ℓ := by rw [Real.rpow_add hℓ, Real.rpow_add hℓ, Real.rpow_one, show 7 * (Bexp A / 4) = Bexp A / 4 * ((7 : ℕ) : ℝ) by push_cast; ring, rpow_quarter hℓ (Bexp A) 7, rpow_full_eq hℓ (Bexp A)]
  rw [hpowA]; have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hw : wq N A q = r ^ 4 / (q * N) := by unfold wq; rw [rpow_full_eq hℓ]
  have hηv : (q : ℝ) * (|η| * N) ≤ r ^ 4 := by have h := abs_lt.mpr ⟨hη.1, hη.2⟩; rw [hw, lt_div_iff₀ (by positivity)] at h; nlinarith [abs_nonneg η]
  have hlg : Real.log (2 * N) ≤ 2 * ℓ := by simp only [hℓdef, L]; rw [Real.log_mul (by norm_num) hNpos.ne']; have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N)); linarith
  have hlg0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]); have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hPv : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num); have := rho_alg (φ := (Nat.totient q : ℝ)) (q := q) (P := r ^ 2) (v := r ^ 4) (u := r ^ 7)
    (ℓ := ℓ) (C := C) (N := N) (η := η) (lg := Real.log (2 * N)) (by positivity) hφq hqQ hPv
    hq0.le hηv (by positivity) (by positivity) hℓ hC hNpos.le hlg0 hlg hCℓ hbig
  convert this using 3
/-! ### Display 12, PROVED: `R₁ + R₂ + R₃ ≪ N L^{-B/4}` -/
/-- The per modulus algebra of `E19`: with `c ≤ q`, `m φ² ≤ 1`, `q³ ≤ 16 φ⁴`, `q ≤ r²`,
`ρ ≤ N r^{-7}`, the term of modulus `q` is at most `10 N r^{-3}`. PROVED. -/
theorem term_alg {c m μa q φ N r ρ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ q) (hm0 : 0 ≤ m)
    (hm : m * φ ^ 2 ≤ 1) (hμa0 : 0 ≤ μa) (hμa : μa ≤ 1) (hq1 : 1 ≤ q) (hφ1 : 1 ≤ φ)
    (hcube : q ^ 3 ≤ 16 * φ ^ 4) (hqr : q ≤ r ^ 2) (hr : 1 ≤ r) (hN : 2 ≤ N)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ N / r ^ 7) :
    c * (m / (2 * (r ^ 4 / (q * N))) + 2 * (r ^ 4 / (q * N)) * (ρ ^ 2 + 2 * μa * (N + 1) * ρ))
      ≤ 10 * N / r ^ 3 := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  have hφ0 : 0 < φ := by linarith
  -- the first term
  have hqm : q ^ 2 * m ≤ 4 * r := by
    have h1 : (q ^ 2 * m) ^ 2 * φ ^ 4 ≤ q ^ 4 := by
      have hmm : (m * φ ^ 2) ^ 2 ≤ 1 := by
        have : 0 ≤ m * φ ^ 2 := by positivity
        nlinarith
      calc (q ^ 2 * m) ^ 2 * φ ^ 4 = q ^ 4 * (m * φ ^ 2) ^ 2 := by ring
        _ ≤ q ^ 4 := mul_le_of_le_one_right (by positivity) hmm
    have h2 : q ^ 4 ≤ 16 * q * φ ^ 4 := by have := mul_le_mul_of_nonneg_left hcube hq0.le; nlinarith
    have h3 : (q ^ 2 * m) ^ 2 ≤ 16 * q := by
      have h4 : (q ^ 2 * m) ^ 2 * φ ^ 4 ≤ (16 * q) * φ ^ 4 := by linarith
      exact le_of_mul_le_mul_right h4 (by positivity)
    have h5 : (q ^ 2 * m) ^ 2 ≤ (4 * r) ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h5
  have hT1 : c * (m / (2 * (r ^ 4 / (q * N)))) ≤ 2 * N / r ^ 3 := by
    have he : c * (m / (2 * (r ^ 4 / (q * N)))) = (c * q * m) * N / (2 * r ^ 4) := by field_simp
    rw [he]; have hcqm : c * q * m ≤ 4 * r := by
      have : c * q * m ≤ q * q * m := by have := mul_le_mul_of_nonneg_right hc (mul_nonneg hq0.le hm0); nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; have := mul_le_mul_of_nonneg_right hcqm (mul_nonneg hN0.le (pow_nonneg hr0.le 3)); nlinarith
  -- the second term
  have hρN : ρ ≤ N := by
    refine hρ.trans ?_
    rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) ≤ r ^ 7 := one_le_pow₀ hr; nlinarith
  have hX : ρ ^ 2 + 2 * μa * (N + 1) * ρ ≤ 4 * N * ρ := by
    have h1 : ρ ^ 2 ≤ N * ρ := by nlinarith
    have h2 : 2 * μa * (N + 1) * ρ ≤ 2 * (N + 1) * ρ := by have := mul_le_mul_of_nonneg_right hμa (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (N + 1)) hρ0); nlinarith
    nlinarith
  have hT2 : c * (2 * (r ^ 4 / (q * N)) * (ρ ^ 2 + 2 * μa * (N + 1) * ρ)) ≤ 8 * N / r ^ 3 := by
    set X := ρ ^ 2 + 2 * μa * (N + 1) * ρ; have hX0 : 0 ≤ X := by positivity
    have he : c * (2 * (r ^ 4 / (q * N)) * X) = (c / q) * (2 * r ^ 4 * X / N) := by field_simp
    rw [he]; have hcq : c / q ≤ 1 := (div_le_one hq0).mpr hc; have h1 : (c / q) * (2 * r ^ 4 * X / N) ≤ 2 * r ^ 4 * X / N := mul_le_of_le_one_left (by positivity) hcq; refine h1.trans ?_
    have h2 : 2 * r ^ 4 * X / N ≤ 8 * r ^ 4 * ρ := by rw [div_le_iff₀ hN0]; have := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * r ^ 4); nlinarith
    refine h2.trans ?_
    have h3 : 8 * r ^ 4 * ρ ≤ 8 * r ^ 4 * (N / r ^ 7) := mul_le_mul_of_nonneg_left hρ (by positivity); refine h3.trans (le_of_eq ?_)
    field_simp
  calc _ = c * (m / (2 * (r ^ 4 / (q * N)))) + c * (2 * (r ^ 4 / (q * N)) * (ρ ^ 2 + 2 * μa * (N + 1) * ρ)) := by ring
    _ ≤ 2 * N / r ^ 3 + 8 * N / r ^ 3 := add_le_add hT1 hT2
    _ = 10 * N / r ^ 3 := by ring
/-- Display 12, p. 360, in explicit form: `E19 = R₁ + R₂ + R₃` bound, `E19 ≤ 10 N/r` with
`r = L^{B/4}`, for `|R| ≤ ρ ≤ N r^{-7}`. Uses van der Corput's `q³ ≤ 16 φ(q)⁴`, `VanDerCorput1939.cube_le_totient_pow4`, in place of `Σ_q μ²/φ ≪ L^{B/2}`. PROVED. -/
theorem E19_le {N : ℕ} {A ρ : ℝ} (hN : 2 ≤ N) (hℓ1 : 1 ≤ L N) (hA : 0 < A)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ N / (L N ^ (Bexp A / 4)) ^ 7) :
    E19 N A ρ ≤ 10 * N / L N ^ (Bexp A / 4) := by
  have hB : 0 < Bexp A := by unfold Bexp; linarith
  have hℓ : 0 < L N := by linarith
  set r := L N ^ (Bexp A / 4) with hr; have hr1 : 1 ≤ r := Real.one_le_rpow hℓ1 (by linarith); have hr0 : 0 < r := by linarith
  set Q0 := ⌊L N ^ (Bexp A / 2)⌋₊ with hQ0; have hQr : (Q0 : ℝ) ≤ r ^ 2 := by rw [← rpow_half_eq hℓ]; exact Nat.floor_le (Real.rpow_nonneg hℓ.le _)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold E19; have hper : ∀ q ∈ Qs N A, ((As q).card : ℝ) * errB N A ρ q ≤ 10 * N / r ^ 3 := by
    intro q hq; have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; have hqQ : (q : ℝ) ≤ r ^ 2 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hQr; have hw : wq N A q = r ^ 4 / (q * N) := by unfold wq; rw [rpow_full_eq hℓ]
    unfold errB; rw [hw]; have hφ1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hcard : ((As q).card : ℝ) ≤ q := by have : (As q).card ≤ q := (Finset.card_filter_le _ _).trans (by simp); exact_mod_cast this
    have hm : muφ q ^ 2 * (Nat.totient q : ℝ) ^ 2 ≤ 1 := by have h := muφ_sq_le (q := q); rw [le_div_iff₀ (by positivity)] at h; linarith
    have hμa : |muφ q| ≤ 1 := by have h := muφ_sq_le_one hq1; rw [← sq_abs] at h; nlinarith [abs_nonneg (muφ q)]
    have hcube : (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := by exact_mod_cast LeanLab.VanDerCorput1939.cube_le_totient_pow4 q (by omega)
    exact term_alg (by positivity) hcard (sq_nonneg _) hm (abs_nonneg _) hμa
      (by exact_mod_cast hq1) hφ1 hcube hqQ hr1 hNr hρ0 hρ
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Qs N A).card : ℝ) = Q0 := by unfold Qs; rw [Nat.card_Icc]; simp [hQ0]
  rw [hcard]
  calc (Q0 : ℝ) * (10 * N / r ^ 3) ≤ r ^ 2 * (10 * N / r ^ 3) := mul_le_mul_of_nonneg_right hQr (by positivity)
    _ = 10 * N / r := by field_simp
lemma E19_nonneg {N : ℕ} {A ρ : ℝ} (hN : 2 ≤ N) (hρ0 : 0 ≤ ρ) : 0 ≤ E19 N A ρ := by
  unfold E19; refine Finset.sum_nonneg fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; have hw := wq_pos (A := A) hN hq1; unfold errB; positivity
/-! ### The Shiu sum over a block, PROVED from `shiu_d2` -/
/-- p. 362, first term of display 20: `Σ_{k ∈ K} d(2k)² ≤ C (2H + 1) 8 L³` for `K` inside the
block `[V, V + H]`, `V < N/2`, `H ≤ N`, `√N ≤ 2H + 1`. PROVED from `shiu_d2`. -/
theorem shiu_block {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ x y : ℕ, 2 ≤ x → x ≤ y ^ 3 → ∑ n ∈ Finset.Ioc (x - y) x, ((n.divisors.card : ℝ)) ^ 2 ≤ C * y * Real.log x ^ 3)
    {N V H : ℕ} (hN : 9 ≤ N) (hV : (V : ℝ) < N / 2) (hH : (H : ℝ) ≤ N)
    (hHs : √(N : ℝ) ≤ 2 * H + 1) (K : Finset ℕ)
    (hK : K ⊆ (Finset.Icc V (V + H)).filter (1 ≤ ·)) :
    ∑ k ∈ K, (((2 * k).divisors.card : ℝ)) ^ 2 ≤ C * (2 * H + 1) * (8 * L N ^ 3) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq3 : (3 : ℝ) ≤ √(N : ℝ) := by rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt hNr
  have hH1 : 1 ≤ H := by
    by_contra h; have : H = 0 := by omega
    subst this; simp at hHs; linarith
  set x := 2 * (V + H) with hx; set y := 2 * H + 1 with hy; have hx2 : 2 ≤ x := by omega
  have hxr : (x : ℝ) ≤ 3 * N := by simp only [hx]; push_cast; linarith
  have hxy : x ≤ y ^ 3 := by
    have hyr : √(N : ℝ) ≤ (y : ℝ) := by simp only [hy]; push_cast; linarith
    have h1 : (N : ℝ) * √(N : ℝ) ≤ (y : ℝ) ^ 3 := by have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ N by positivity); have h0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _; have : (√(N : ℝ)) ^ 3 ≤ (y : ℝ) ^ 3 := pow_le_pow_left₀ h0 hyr 3; nlinarith
    have h2 : (x : ℝ) ≤ (y : ℝ) ^ 3 := by nlinarith
    exact_mod_cast h2
  have hsum := hS x y hx2 hxy; have himg : ∑ k ∈ K, (((2 * k).divisors.card : ℝ)) ^ 2 = ∑ n ∈ K.image (fun k => 2 * k), ((n.divisors.card : ℝ)) ^ 2 := by rw [Finset.sum_image]; intro a _ b _ h; simp only at h; omega
  rw [himg]; have hsub : K.image (fun k => 2 * k) ⊆ Finset.Ioc (x - y) x := by intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn; have := hK hk; simp only [Finset.mem_filter, Finset.mem_Icc] at this; simp only [Finset.mem_Ioc, hx, hy]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
    (hsum.trans ?_)
  have hlog : Real.log x ≤ 2 * L N := by
    unfold L; have hNpos : (0 : ℝ) < N := by linarith
    have h1 : Real.log x ≤ Real.log (3 * N) := Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) hxr; have h2 : Real.log (3 * N) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith); rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)); have h3 : Real.log x ^ 3 ≤ 8 * L N ^ 3 := by have := pow_le_pow_left₀ hlog0 hlog 3; nlinarith
  have hy0 : (0 : ℝ) ≤ C * y := by positivity
  calc C * (y : ℝ) * Real.log x ^ 3 ≤ C * y * (8 * L N ^ 3) := mul_le_mul_of_nonneg_left h3 hy0
    _ = C * (2 * H + 1) * (8 * L N ^ 3) := by simp only [hy]; push_cast; ring
/-! ### The overhang `N < 2k`, split along display 9, p. 360 -/
/-- Display 9, p. 360, the full integral for `N < 2k`: `∫_{-1/2}^{1/2} |T(η)|² e(-2kη) dη = 0`,
since no `N ≤ m, n ≤ 2N` has `n - m = 2k`. The companion of `Decomp1519.T_orth`. PROVED. -/
theorem T_orth_high {N k : ℕ} (hk : N < 2 * k) :
    (∫ η in Ioc (-(1 / 2 : ℝ)) (1 / 2), ((‖T N η‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η))) = 0 := by
  have hexpand : ∀ η : ℝ, ((‖T N η‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η)) = ∑ m ∈ Finset.Icc N (2 * N), ∑ n ∈ Finset.Icc N (2 * N), e ((((m : ℤ) - n - 2 * k : ℤ) : ℝ) * η) := by
    intro η; rw [Complex.ofReal_pow, ← Complex.mul_conj', T, map_sum, Finset.sum_mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [conj_e, ← e_add, ← e_add]; congr 1; push_cast; ring
  have horth : ∀ j : ℤ, (∫ η in (-(1/2 : ℝ))..(1/2), e ((j : ℝ) * η)) = if j = 0 then 1 else 0 := by
    intro j; have hi : e (j : ℝ) = 1 := by unfold e; convert Complex.exp_int_mul_two_pi_mul_I j using 1 <;> push_cast <;> ring
    have hp : Function.Periodic (fun η : ℝ => e ((j : ℝ) * η)) 1 := by intro η; dsimp only; rw [mul_add, e_add, mul_one, hi, mul_one]
    have hs := hp.intervalIntegral_add_eq (-(1/2 : ℝ)) 0; norm_num at hs; rw [hs]; exact LeanLab.CircleOrth.integral_ee_int j
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]; simp_rw [hexpand]; rw [intervalIntegral.integral_finsetSum (fun m _ => by apply Continuous.intervalIntegrable; exact continuous_finsetSum _ fun n _ => continuous_e.comp (continuous_const.mul continuous_id))]; have hci : ∀ j : ℤ, IntervalIntegrable (fun η : ℝ => e ((j : ℝ) * η)) volume (-(1/2 : ℝ)) (1/2) := fun j => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _; refine Finset.sum_eq_zero fun m hm => ?_
  rw [intervalIntegral.integral_finsetSum (fun (n : ℕ) _ => hci ((m : ℤ)-(n : ℤ)-2*k))]; refine Finset.sum_eq_zero fun n hn => ?_
  rw [horth, if_neg]; simp only [Finset.mem_Icc] at hm hn; omega
/-- Display 9 with 10, p. 360, for `N < 2k`: the arc integral has main term 0,
`|∫_{-w}^{w} |S(a/q+η)|² e(-2kη) dη| ≤ μ²/φ²/(2w) + 2w (ρ² + 2 |μ/φ| (N+1) ρ)`.
The companion of `Decomp1519.arc_integral_bound`, same proof with `T_orth_high`. PROVED. -/
theorem arc_integral_bound_high (N k q a : ℕ) (hk : N < 2 * k) {w ρ : ℝ} (hw : 0 < w)
    (hw2 : w ≤ 1 / 2) (hρ : ∀ η ∈ Ioo (-w) w, ‖R N q a η‖ ≤ ρ) :
    ‖∫ η in Ioo (-w) w, ((‖S N ((a : ℝ) / q + η)‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η))‖ ≤ muφ q ^ 2 / (2 * w) + 2 * w * (ρ ^ 2 + 2 * |muφ q| * (N + 1) * ρ) := by
  set m := muφ q; set U : Set ℝ := Ioc (-(1 / 2 : ℝ)) (1 / 2); set W : Set ℝ := Ioo (-w) w; have hWU : W ⊆ U := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩; set g : ℝ → ℂ := fun η => ((‖S N ((a : ℝ) / q + η)‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η)); set h : ℝ → ℂ := fun η => ((‖T N η‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η)); have hce : Continuous fun η : ℝ => e (-(2 * k * η)) := continuous_e.comp (continuous_const.mul continuous_id).neg; have hg : Continuous g := by
    refine Continuous.mul ?_ hce
    exact Complex.continuous_ofReal.comp
      (((continuous_S N).comp (continuous_const.add continuous_id)).norm.pow 2)
  have hh : Continuous h := by
    refine Continuous.mul ?_ hce
    exact Complex.continuous_ofReal.comp ((continuous_T N).norm.pow 2)
  have hWfin : volume W < ⊤ := by simp [W]
  have hhU : IntegrableOn h U volume := hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self; have hhW : IntegrableOn h W volume := hhU.mono_set hWU; have hgW : IntegrableOn g W volume := (hg.integrableOn_Icc (a := -w) (b := w)).mono_set Ioo_subset_Icc_self; have hsplit : (∫ η in U, h η) = (∫ η in W, h η) + ∫ η in U \ W, h η := by
    rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff measurableSet_Ioo)
      hhW (hhU.mono_set sdiff_subset), union_sdiff_cancel hWU]
  have horth : (∫ η in U, h η) = 0 := T_orth_high hk; have htail : ‖∫ η in U \ W, h η‖ ≤ 1 / (2 * w) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have : ∀ η, ‖h η‖ = ‖T N η‖ ^ 2 := fun η => by simp only [h]; rw [norm_ofReal_mul_e, abs_of_nonneg (sq_nonneg _)]
    simp_rw [this]; exact T_tail N hw hw2
  have hdiff : ‖∫ η in W, (g η - ((m ^ 2 : ℝ) : ℂ) * h η)‖ ≤ (ρ ^ 2 + 2 * |m| * (N + 1) * ρ) * volume.real W := by
    refine norm_setIntegral_le_of_norm_le_const hWfin fun η hη => ?_
    have hR := hρ η hη; have e1 : g η - ((m ^ 2 : ℝ) : ℂ) * h η = ((‖S N ((a : ℝ) / q + η)‖ ^ 2 - m ^ 2 * ‖T N η‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * η)) := by simp only [g, h]; push_cast; ring
    rw [e1, norm_ofReal_mul_e]; refine (normSq_S_sub_le N q a η).trans ?_
    have hT := norm_T_le N η; have hR0 := norm_nonneg (R N q a η); have h1 : ‖R N q a η‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hR0 hR 2; have h2 : 2 * |m| * ‖T N η‖ * ‖R N q a η‖ ≤ 2 * |m| * (N + 1) * ρ := by have := mul_le_mul hT hR hR0 (by positivity); nlinarith [abs_nonneg m]
    linarith
  have hvol : volume.real W = 2 * w := by simp only [W, Measure.real, Real.volume_Ioo]; rw [ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hvol] at hdiff; have hgsplit : (∫ η in W, g η) = (∫ η in W, (g η - ((m ^ 2 : ℝ) : ℂ) * h η)) + ((m ^ 2 : ℝ) : ℂ) * ∫ η in W, h η := by rw [integral_sub hgW (hhW.const_mul _), integral_const_mul]; ring
  have hkey : (∫ η in W, g η) = (∫ η in W, (g η - ((m ^ 2 : ℝ) : ℂ) * h η)) - ((m ^ 2 : ℝ) : ℂ) * ∫ η in U \ W, h η := by
    rw [hgsplit]; have : (∫ η in W, h η) = 0 - ∫ η in U \ W, h η := by rw [← horth, hsplit]; ring
    rw [this]; ring
  show ‖∫ η in W, g η‖ ≤ _; rw [hkey]; refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m)]; have hm2 : 0 ≤ m ^ 2 := sq_nonneg m; have := mul_le_mul_of_nonneg_left htail hm2; have e2 : m ^ 2 * (1 / (2 * w)) = m ^ 2 / (2 * w) := by ring
  linarith
/-- Display 11 for `N < 2k`, p. 360: `|∫_𝔐 |S|² e(-2kα) dα| ≤ E19`. The companion of
`Decomp1519.eq19_explicit` with main term 0. PROVED. -/
theorem eq19_high (N k : ℕ) {A ρ : ℝ} (hA : 0 < A) (hN : 2 ≤ N)
    (hbig : 2 * L N ^ (3 * Bexp A / 2) < N) (hk : N < 2 * k)
    (hw2 : ∀ q ∈ Qs N A, wq N A q ≤ 1 / 2)
    (hρ : ∀ q ∈ Qs N A, ∀ a ∈ As q, ∀ η ∈ Ioo (-wq N A q) (wq N A q), ‖R N q a η‖ ≤ ρ) :
    ‖∫ α in majorArcs N A, ((‖S N α‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * α))‖ ≤ E19 N A ρ := by
  rw [eq8 k hA hN hbig]; refine (norm_sum_le _ _).trans ?_
  unfold E19; refine Finset.sum_le_sum fun q hq => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, norm_e, one_mul]; have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; exact arc_integral_bound_high N k q a hk (wq_pos hN hq1) (hw2 q hq) (hρ q hq a ha)
/-- `𝔖(2k) ≤ 2 C₂ d(k)` for `k ≥ 1`: each factor `(p-1)/(p-2) ≤ 2` and `2^{ω(k)} ≤ d(k)`.
PROVED. -/
theorem S2k_le_divisors {k : ℕ} (hk : 1 ≤ k) :
    S2k k ≤ 2 * twinC * (k.divisors.card : ℝ) := by
  unfold S2k; have ht := twinC_nonneg; have h1 : ∏ p ∈ k.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ∏ p ∈ k.primeFactors.filter (2 < ·), (2 : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : ∏ p ∈ k.primeFactors.filter (2 < ·), (2 : ℝ) ≤ ∏ p ∈ k.primeFactors, (2 : ℝ) := by rw [Finset.prod_const, Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
  have h3 : ∏ p ∈ k.primeFactors, (2 : ℝ) ≤ (k.divisors.card : ℝ) := by
    rw [Nat.card_divisors (by omega)]; push_cast; apply Finset.prod_le_prod₀ (fun _ _ => by norm_num); intro p hp; have : 1 ≤ k.factorization p := (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by omega)
        (Nat.dvd_of_mem_primeFactors hp))
    have : (1 : ℝ) ≤ k.factorization p := by exact_mod_cast this
    linarith
  have := h1.trans (h2.trans h3); have h0 : 0 ≤ 2 * twinC := by positivity
  calc 2 * twinC * ∏ p ∈ k.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
      ≤ 2 * twinC * (k.divisors.card : ℝ) := mul_le_mul_of_nonneg_left this h0
lemma logpow_le_quarter (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, L N ^ A ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).def
    (by norm_num : (0 : ℝ) < 1)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1] with N hN hN1
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl : 0 ≤ Real.log N := Real.log_nonneg hx; simp only [Real.norm_eq_abs] at hN; rw [abs_of_nonneg (Real.rpow_nonneg hl _), abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hN; exact hN
set_option maxHeartbeats 1000000 in
/-- p. 360, display 9 with its error `O(H)`: the shifts `N < 2k ≤ N + 2H` of the wide range,
`H = N^{1/2+ε}`. There `∫_{-1/2}^{1/2} |T(η)|² e(-2kη) dη = 0`, `T_orth_high`, so the major arcs
give `|∫_𝔐| ≤ E19 ≪ N L^{-B/4}`, `eq19_high` with `E19_le`, while the main term
`𝔖(2k)(N - 2k)` has size `≤ 2 C₂ d(k) 2H ≪ N^{7/8}`, `S2k_le_divisors` with the divisor bound
`Section6.divisors_card_le_rpow`. So each term is `≪ N² L^{-A}`. The Siegel and Walfisz input is now proved above
through its independent cutoff conversion. -/
theorem overhang_estimate6 : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ A : ℝ, 0 < A → ∃ C N0 : ℝ, ∀ N : ℕ, N0 ≤ N → ∀ k : ℕ, N < 2 * k → (k : ℝ) ≤ N / 2 + (N : ℝ) ^ (1 / 2 + ε) → ‖(∫ α in majorArcs N A, ((‖S N α‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * α))) - (S2k k * ((N : ℝ) - 2 * k) : ℝ)‖ ^ 2 ≤ C * N ^ 2 / L N ^ A := by
  intro ε hε hε4 A hA; have hB : 0 < Bexp A := by unfold Bexp; linarith
  obtain ⟨CW, hCW0, hSW⟩ := siegel_walfisz_uniform (Bexp A / 2) (7 * (Bexp A / 4) + Bexp A + 1)
    (by positivity) (by positivity)
  obtain ⟨Kd, hKd0, hKd⟩ := LeanLab.PerelliPintz1992.Section6.divisors_card_le_rpow (1 / 16)
    (by norm_num)
  have hLtop : Tendsto (fun N : ℕ => L N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hev : ∀ᶠ N : ℕ in atTop, (2 ≤ N ∧ 2 * L N ^ (3 * Bexp A / 2) < N ∧ (∀ q ∈ Qs N A, wq N A q ≤ 1 / 2) ∧ 1 ≤ L N ^ (Bexp A / 2)) ∧ 16 ≤ N ∧ 128 * CW + 2 ≤ L N ∧ L N ^ (9 * (Bexp A / 4) + 2) ≤ √(N : ℝ) / 4 ∧ L N ^ A ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [estimate6_hyps_vacuity hA, eventually_ge_atTop 16, hLtop.eventually_ge_atTop (128 * CW + 2), logpow_le_sqrt_div4 (9 * (Bexp A / 4) + 2), logpow_le_quarter A] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev; set t := twinC with ht; have ht0 : 0 ≤ t := twinC_nonneg; refine ⟨200 + 32 * t ^ 2 * Kd ^ 2, N1, fun N hN k hk hkP => ?_⟩
  have hNN1 : N1 ≤ N := by exact_mod_cast hN
  obtain ⟨⟨hN2, hbig, hw2, hL1⟩, hN16, hℓC, hP1, hAq⟩ := hN1 N hNN1; have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hNpos : (0 : ℝ) < N := by linarith
  set ℓ := L N with hℓdef; have hℓ0 : 0 < ℓ := by linarith
  set r := ℓ ^ (Bexp A / 4) with hrdef; have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith) (by linarith); have hr0 : 0 < r := by linarith
  have hsqrt4 : (4 : ℝ) ≤ √(N : ℝ) := by rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt hNr
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le; have hbigR : 16 * r ^ 2 * ℓ ^ 2 * r ^ 7 ≤ N := by
    have he : ℓ ^ (9 * (Bexp A / 4) + 2) = r ^ 9 * ℓ ^ 2 := by rw [Real.rpow_add hℓ0, show 9 * (Bexp A / 4) = Bexp A / 4 * ((9 : ℕ) : ℝ) by push_cast; ring, rpow_quarter hℓ0 (Bexp A) 9, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [he] at hP1; nlinarith
  set ρ : ℝ := N / r ^ 7 with hρdef; have hρ0 : 0 ≤ ρ := by positivity
  have hR := R_small hA hCW0 hSW (by omega) (by linarith) (by linarith) hbigR; have hI := eq19_high N k hA hN2 hbig hk hw2 hR; have hE := E19_le hN2 (by linarith) hA hρ0 le_rfl
  -- powers of `s = N^{1/16}`
  set s := (N : ℝ) ^ (1 / 16 : ℝ) with hsdef; have hs0 : 0 ≤ s := by positivity
  have hspow : ∀ n : ℕ, s ^ n = (N : ℝ) ^ ((1 / 16 : ℝ) * n) := fun n =>
    (Real.rpow_mul_natCast hNpos.le _ _).symm
  have hs16 : s ^ 16 = N := by rw [hspow]; norm_num
  have hs4 : (N : ℝ) ^ (1 / 4 : ℝ) = s ^ 4 := by rw [hspow]; norm_num
  have hP12 : (N : ℝ) ^ (1 / 2 + ε) ≤ s ^ 12 := by rw [hspow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  -- the singular series
  have hk1 : 1 ≤ k := by omega
  have hkr : (k : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (N : ℝ) ^ (1 / 2 + ε) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
        (by linarith : 1 / 2 + ε ≤ 1)
      rw [Real.rpow_one] at this; exact this
    nlinarith
  have hS0 : 0 ≤ S2k k := le_trans (by positivity) (S2k_ge k); have hSd : S2k k ≤ 2 * t * (Kd * s ^ 2) := by
    refine (S2k_le_divisors hk1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (hKd k (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hKd0.le)
    have h1 : (k : ℝ) ^ (1 / 16 : ℝ) ≤ ((N : ℝ) ^ 2) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hkr (by norm_num); rw [← Real.rpow_natCast_mul hNpos.le] at h1; rw [hspow]; convert h1 using 2; push_cast; ring
  have hgap : (2 * k : ℝ) - N ≤ 2 * s ^ 12 := by linarith
  have hgap0 : 0 ≤ (2 * k : ℝ) - N := by
    have : (N : ℝ) < 2 * k := by exact_mod_cast hk
    linarith
  -- the bound
  set I := ∫ α in majorArcs N A, ((‖S N α‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * α)); have hmain : ‖I - ((S2k k * ((N : ℝ) - 2 * k) : ℝ) : ℂ)‖ ≤ 10 * N / r + 4 * t * Kd * s ^ 14 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hS0, abs_of_nonpos (by linarith : (N : ℝ) - 2 * k ≤ 0)]; have h2 : S2k k * (-((N : ℝ) - 2 * k)) ≤ 2 * t * (Kd * s ^ 2) * (2 * s ^ 12) := mul_le_mul hSd (by linarith) (by linarith) (by positivity); have h3 : 2 * t * (Kd * s ^ 2) * (2 * s ^ 12) = 4 * t * Kd * s ^ 14 := by ring
    linarith [hI.trans hE]
  have hA0 : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _; have hrA : ℓ ^ A ≤ r ^ 2 := by rw [← rpow_half_eq hℓ0]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Bexp; linarith)
  have hX : (10 * (N : ℝ) / r) ^ 2 ≤ 100 * ((N : ℝ) ^ 2 / ℓ ^ A) := by
    calc (10 * (N : ℝ) / r) ^ 2 = 100 * ((N : ℝ) ^ 2 / r ^ 2) := by ring
      _ ≤ 100 * ((N : ℝ) ^ 2 / ℓ ^ A) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hA0 hrA)
          (by norm_num)
  have hY : (4 * t * Kd * s ^ 14) ^ 2 ≤ 16 * t ^ 2 * Kd ^ 2 * ((N : ℝ) ^ 2 / ℓ ^ A) := by
    rw [hs4] at hAq; have h1 : s ^ 28 * ℓ ^ A ≤ s ^ 28 * s ^ 4 := mul_le_mul_of_nonneg_left hAq (by positivity); have h2 : s ^ 28 ≤ (N : ℝ) ^ 2 / ℓ ^ A := by
      rw [le_div_iff₀ hA0, ← hs16]
      calc s ^ 28 * ℓ ^ A ≤ s ^ 28 * s ^ 4 := h1
        _ = (s ^ 16) ^ 2 := by ring
    calc (4 * t * Kd * s ^ 14) ^ 2 = 16 * t ^ 2 * Kd ^ 2 * s ^ 28 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsq : ‖I - ((S2k k * ((N : ℝ) - 2 * k) : ℝ) : ℂ)‖ ^ 2 ≤ (10 * N / r + 4 * t * Kd * s ^ 14) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmain 2; have hab : (10 * N / r + 4 * t * Kd * s ^ 14) ^ 2 ≤ 2 * (10 * N / r) ^ 2 + 2 * (4 * t * Kd * s ^ 14) ^ 2 := by nlinarith [sq_nonneg (10 * N / r - 4 * t * Kd * s ^ 14)]
  calc _ ≤ _ := hsq
    _ ≤ _ := hab
    _ ≤ 2 * (100 * ((N : ℝ) ^ 2 / ℓ ^ A)) + 2 * (16 * t ^ 2 * Kd ^ 2 * ((N : ℝ) ^ 2 / ℓ ^ A)) := by linarith
    _ = (200 + 32 * t ^ 2 * Kd ^ 2) * N ^ 2 / L N ^ A := by ring
/-! ### The assembly of 6, PROVED from the cited inputs -/
/-- The final algebra of display 20 with display 12. PROVED. -/
theorem final_alg {kl kh h P z E Q0 r ℓ a C6 CS Co D Sl Sh N : ℝ}
    (hkl0 : 0 ≤ kl) (hkl : kl ≤ h + 1) (hkh0 : 0 ≤ kh) (hkh : kh ≤ h + 1) (hh0 : 0 ≤ h)
    (hhP : h + 1 ≤ 2 * P) (hz : z = N ^ 2 / a) (ha : 0 < a) (hE0 : 0 ≤ E)
    (hE : E ^ 2 ≤ 100 * z) (hQ0 : 0 ≤ Q0) (hQr : r ^ 2 / 2 ≤ Q0) (hr : 1 ≤ r)
    (hQ4 : Q0 ^ 4 ≤ z) (hℓa : ℓ ^ 3 * a ≤ r ^ 2) (hℓ : 0 ≤ ℓ) (hCS : 0 ≤ CS) (hD0 : 0 ≤ D)
    (hD : D ≤ CS * (2 * h + 1) * (8 * ℓ ^ 3))
    (hSl : Sl ≤ 3 * kl * E ^ 2 + 3 * N ^ 2 * (C6 ^ 2 / Q0) * D + 3 * kl * Q0 ^ 4)
    (hSh : Sh ≤ kh * (Co * z)) :
    Sl + Sh ≤ 2 * (303 + 96 * C6 ^ 2 * CS + max Co 0) * P * z := by
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hr0 : 0 < r := by linarith
  have hQpos : 0 < Q0 := by nlinarith
  have t1 : 3 * kl * E ^ 2 ≤ 3 * (h + 1) * (100 * z) := mul_le_mul (by linarith) hE (sq_nonneg _) (by linarith); have t3 : 3 * kl * Q0 ^ 4 ≤ 3 * (h + 1) * z := mul_le_mul (by linarith) hQ4 (by positivity) (by linarith); have hCQ : C6 ^ 2 / Q0 ≤ 2 * C6 ^ 2 / r ^ 2 := by rw [div_le_div_iff₀ hQpos (by positivity)]; nlinarith [sq_nonneg C6]
  have hℓr : ℓ ^ 3 / r ^ 2 ≤ 1 / a := by rw [div_le_div_iff₀ (by positivity) ha]; linarith
  have t2 : 3 * N ^ 2 * (C6 ^ 2 / Q0) * D ≤ 96 * C6 ^ 2 * CS * (h + 1) * z := by
    have hN2 : 0 ≤ 3 * N ^ 2 := by positivity
    calc 3 * N ^ 2 * (C6 ^ 2 / Q0) * D ≤ 3 * N ^ 2 * (2 * C6 ^ 2 / r ^ 2) * (CS * (2 * h + 1) * (8 * ℓ ^ 3)) := mul_le_mul (mul_le_mul_of_nonneg_left hCQ hN2) hD hD0 (by positivity)
      _ = 48 * C6 ^ 2 * CS * (2 * h + 1) * N ^ 2 * (ℓ ^ 3 / r ^ 2) := by ring
      _ ≤ 48 * C6 ^ 2 * CS * (2 * h + 1) * N ^ 2 * (1 / a) := mul_le_mul_of_nonneg_left hℓr (by positivity)
      _ = 48 * C6 ^ 2 * CS * (2 * h + 1) * z := by rw [hz]; ring
      _ ≤ 96 * C6 ^ 2 * CS * (h + 1) * z := by
          have : 0 ≤ C6 ^ 2 * CS * z := by positivity
          nlinarith
  have t4 : kh * (Co * z) ≤ (h + 1) * (max Co 0 * z) := by
    have h1 : Co * z ≤ max Co 0 * z := mul_le_mul_of_nonneg_right (le_max_left _ _) hz0; have h2 : 0 ≤ max Co 0 * z := mul_nonneg (le_max_right _ _) hz0
    calc kh * (Co * z) ≤ kh * (max Co 0 * z) := mul_le_mul_of_nonneg_left h1 hkh0
      _ ≤ (h + 1) * (max Co 0 * z) := mul_le_mul_of_nonneg_right hkh h2
  have hM : 0 ≤ 303 + 96 * C6 ^ 2 * CS + max Co 0 := by have := le_max_right Co 0; positivity
  calc Sl + Sh ≤ (h + 1) * ((303 + 96 * C6 ^ 2 * CS + max Co 0) * z) := by
        nlinarith
    _ ≤ (2 * P) * ((303 + 96 * C6 ^ 2 * CS + max Co 0) * z) := mul_le_mul_of_nonneg_right hhP (by positivity)
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
/-- **Display 6, p. 359, in the wide form**, from the explicit form
`Decomp1519.estimate6_explicit`, the window Siegel and Walfisz bound `R_small`, the bound
`E19_le`, the Shiu block sum `shiu_block` and the overhang leaf. Same type as the burst 4 leaf
`Burst4Split.major_arcs_estimate6`. CONDITIONAL ON `shiu_d2`. The Siegel and Walfisz input and overhang bound are proved. -/
theorem estimate6Wide_of_split : Estimate6Wide := by
  refine ⟨1 / 4, by norm_num, fun ε hε hε4 A hA => ?_⟩
  have hB : 0 < Bexp A := by unfold Bexp; linarith
  obtain ⟨C6, -, h6⟩ := estimate6_explicit; obtain ⟨CW, hCW0, hSW⟩ := siegel_walfisz_uniform (Bexp A / 2) (7 * (Bexp A / 4) + Bexp A + 1)
    (by positivity) (by positivity)
  obtain ⟨CS, hCS0, hS⟩ := shiu_d2; obtain ⟨Co, No, hO⟩ := overhang_estimate6 ε hε hε4 A hA; have hLtop : Tendsto (fun N : ℕ => L N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop; have hev : ∀ᶠ N : ℕ in atTop, (2 ≤ N ∧ 2 * L N ^ (3 * Bexp A / 2) < N ∧ (∀ q ∈ Qs N A, wq N A q ≤ 1 / 2) ∧ 1 ≤ L N ^ (Bexp A / 2)) ∧ 16 ≤ N ∧ 128 * CW + 2 ≤ L N ∧ L N ^ (9 * (Bexp A / 4) + 2) ≤ √(N : ℝ) / 4 ∧ L N ^ (Bexp A / 4 * ((8 : ℕ) : ℝ) + A) ≤ √(N : ℝ) / 4 ∧ No ≤ N := by
    filter_upwards [estimate6_hyps_vacuity hA, eventually_ge_atTop 16, hLtop.eventually_ge_atTop (128 * CW + 2), logpow_le_sqrt_div4 (9 * (Bexp A / 4) + 2), logpow_le_sqrt_div4 (Bexp A / 4 * ((8 : ℕ) : ℝ) + A), tendsto_natCast_atTop_atTop.eventually_ge_atTop No] with N h1 h2 h3 h4 h5 h6'
    exact ⟨h1, h2, h3, h4, h5, h6'⟩
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev; refine ⟨2 * (303 + 96 * C6 ^ 2 * CS + max Co 0), N1, fun N V hN hV => ?_⟩
  have hNN1 : N1 ≤ N := by exact_mod_cast hN
  obtain ⟨⟨hN2, hbig, hw2, hL1⟩, hN16, hℓC, hP1, hP2, hNo⟩ := hN1 N hNN1; have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hNpos : (0 : ℝ) < N := by linarith
  set ℓ := L N with hℓdef; have hℓ2 : 2 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  set r := ℓ ^ (Bexp A / 4) with hrdef; have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith) (by linarith); have hr0 : 0 < r := by linarith
  -- the square root of N
  have hsqrt4 : (4 : ℝ) ≤ √(N : ℝ) := by rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt hNr
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le; have hsN : √(N : ℝ) / 4 ≤ N / 16 := by nlinarith
  have hbigR : 16 * r ^ 2 * ℓ ^ 2 * r ^ 7 ≤ N := by
    have he : ℓ ^ (9 * (Bexp A / 4) + 2) = r ^ 9 * ℓ ^ 2 := by rw [Real.rpow_add hℓ0, show 9 * (Bexp A / 4) = Bexp A / 4 * ((9 : ℕ) : ℝ) by push_cast; ring, rpow_quarter hℓ0 (Bexp A) 9, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [he] at hP1; nlinarith
  have hz8 : r ^ 8 * ℓ ^ A ≤ (N : ℝ) ^ 2 := by
    have he : ℓ ^ (Bexp A / 4 * ((8 : ℕ) : ℝ) + A) = r ^ 8 * ℓ ^ A := by rw [Real.rpow_add hℓ0, rpow_quarter hℓ0 (Bexp A) 8]
    rw [he] at hP2; nlinarith
  set ρ : ℝ := N / r ^ 7 with hρdef; have hρ0 : 0 ≤ ρ := by positivity
  have hR := R_small hA hCW0 hSW (by omega) (by linarith) (by linarith) hbigR
  -- the block
  set H' := ⌊(N : ℝ) ^ (1 / 2 + ε)⌋₊ with hH'; set P := (N : ℝ) ^ (1 / 2 + ε) with hPdef; have hP0 : 0 ≤ P := by positivity
  have hHP : (H' : ℝ) ≤ P := Nat.floor_le hP0; have hPlt : P < H' + 1 := Nat.lt_floor_add_one P; have hP1' : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith); have hPN : P ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
      (by linarith : 1 / 2 + ε ≤ 1)
    rw [Real.rpow_one] at this; exact this
  have hsP : √(N : ℝ) ≤ P := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set K := (Finset.Icc V (V + H')).filter (1 ≤ ·) with hK; have hKcard : (K.card : ℝ) ≤ H' + 1 := by have : K.card ≤ H' + 1 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega); exact_mod_cast this
  change ∑ k ∈ K, _ ≤ _; rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 2 * k ≤ N)]; set Kl := K.filter (fun k => 2 * k ≤ N) with hKl; set Kh := K.filter (fun k => ¬ 2 * k ≤ N) with hKh; have hKlK : Kl ⊆ K := Finset.filter_subset _ _; have hKhK : Kh ⊆ K := Finset.filter_subset _ _
  -- the low range, by the explicit form
  have hKl : ∀ k ∈ Kl, 1 ≤ k ∧ 2 * k ≤ N := by intro k hk; rw [hKl, Finset.mem_filter] at hk; exact ⟨(Finset.mem_filter.mp hk.1).2, hk.2⟩
  have hlow := h6 N A ρ Kl hA hN2 hbig hw2 hL1 hKl hR; have hE := E19_le hN2 (by linarith) hA hρ0 le_rfl; have hE0 := E19_nonneg (A := A) hN2 hρ0; have hQeq : (⌊L N ^ (Bexp A / 2)⌋₊ : ℝ) = (⌊r ^ 2⌋₊ : ℝ) := by rw [rpow_half_eq hℓ0]
  have hr2ℓ : ℓ ≤ r ^ 2 := by
    rw [← rpow_half_eq hℓ0]
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
      _ ≤ ℓ ^ (Bexp A / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Bexp; linarith)
  have hQr : r ^ 2 / 2 ≤ (⌊r ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (r ^ 2); have h1 : (1 : ℝ) ≤ ⌊r ^ 2⌋₊ := by have : 1 ≤ ⌊r ^ 2⌋₊ := Nat.le_floor (by push_cast; linarith); exact_mod_cast this
    linarith
  have hQle : (⌊r ^ 2⌋₊ : ℝ) ≤ r ^ 2 := Nat.floor_le (by positivity); have hQ4 : (⌊r ^ 2⌋₊ : ℝ) ^ 4 ≤ N ^ 2 / ℓ ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hℓ0 _)]; have h1 : (⌊r ^ 2⌋₊ : ℝ) ^ 4 ≤ r ^ 8 := by have := pow_le_pow_left₀ (by positivity) hQle 4; rw [← pow_mul] at this; exact this
    have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hℓ0.le A); linarith
  have hℓa : ℓ ^ 3 * ℓ ^ A ≤ r ^ 2 := by rw [← rpow_half_eq hℓ0, show ℓ ^ 3 = ℓ ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_add hℓ0]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Bexp; push_cast; linarith)
  have hEsq : E19 N A ρ ^ 2 ≤ 100 * (N ^ 2 / ℓ ^ A) := by
    have h1 : E19 N A ρ ^ 2 ≤ (10 * N / r) ^ 2 := pow_le_pow_left₀ hE0 hE 2; have hrA : ℓ ^ A ≤ r ^ 2 := by rw [← rpow_half_eq hℓ0]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Bexp; linarith)
    refine h1.trans ?_
    have hA0 : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _
    calc (10 * (N : ℝ) / r) ^ 2 = 100 * ((N : ℝ) ^ 2 / r ^ 2) := by ring
      _ ≤ 100 * ((N : ℝ) ^ 2 / ℓ ^ A) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hA0 hrA)
          (by norm_num)
  have hD := shiu_block hCS0 hS (by omega) hV (hHP.trans hPN) (by linarith) Kl
    (hKlK.trans (le_of_eq rfl))
  -- the high range, by the overhang leaf
  have hhigh : ∑ k ∈ Kh, ‖(∫ α in majorArcs N A, ((‖S N α‖ ^ 2 : ℝ) : ℂ) * e (-(2 * k * α))) - ((S2k k * ((N : ℝ) - 2 * k) : ℝ) : ℂ)‖ ^ 2 ≤ (Kh.card : ℝ) * (Co * (N ^ 2 / ℓ ^ A)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun k hk => ?_
    rw [hKh, Finset.mem_filter] at hk; have hk1 := Finset.mem_filter.mp hk.1; have hkV := (Finset.mem_Icc.mp hk1.1).2; have hkr : (k : ℝ) ≤ N / 2 + P := by
      have : (k : ℝ) ≤ V + H' := by exact_mod_cast hkV
      linarith
    have := hO N hNo k (by omega) hkr; rw [mul_div_assoc] at this; exact this
  rw [hQeq] at hlow; have hfin := final_alg (kl := (Kl.card : ℝ)) (kh := (Kh.card : ℝ)) (h := (H' : ℝ)) (P := P)
    (z := N ^ 2 / ℓ ^ A) (E := E19 N A ρ) (Q0 := (⌊r ^ 2⌋₊ : ℝ)) (r := r) (ℓ := ℓ) (a := ℓ ^ A)
    (C6 := C6) (CS := CS) (Co := Co)
    (D := ∑ k ∈ Kl, (((2 * k).divisors.card : ℝ)) ^ 2) (N := N)
    (by positivity) ((Nat.cast_le.mpr (Finset.card_le_card hKlK)).trans hKcard)
    (by positivity) ((Nat.cast_le.mpr (Finset.card_le_card hKhK)).trans hKcard)
    (by positivity) (by linarith) rfl (Real.rpow_pos_of_pos hℓ0 _) hE0 hEsq (by positivity) hQr
    hr1 hQ4 hℓa hℓ0.le hCS0 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hD hlow hhigh
  refine hfin.trans (le_of_eq ?_)
  ring
end
end LeanLab.PerelliPintz1992.Burst8P2
