/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 12, the two primes adjacent to the crossing.
For factors e and f, the order cut compares the largest prime of f with
the smallest prime of e. The crossing cut uses that same largest prime.
The cutoff condition forces e into the lower end of the Type II range. -/
theorem case_three_prime_cuts (e f : ℕ) (hf0 : f ≠ 0)
    (P V z : ℝ) (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V) :
    let q := f.primeFactors.sup id
    ((∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
        (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
        (∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r)) ↔
      (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) < z) ∧
      (∀ p : ℕ, p.Prime → p ∣ f → (p : ℝ) < z) ∧
      P ≤ (e : ℝ) ∧ 1 < f ∧ q < e.minFac ∧ V ≤ (e : ℝ) * q := by
  let q := f.primeFactors.sup id
  have hq (r : ℕ) (hr : r.Prime) (hrf : r ∣ f) : r ≤ q :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hr, hrf, hf0⟩)
  have hf (h : 1 < f) : q.Prime ∧ q ∣ f := by
    have hn : f.primeFactors.Nonempty :=
      ⟨f.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hf0⟩⟩
    obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup f.primeFactors hn id
    rw [show q = p from heq]
    exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hOrder (he : 1 < e) (hf1 : 1 < f) :
      (∀ p r : ℕ, p.Prime → r.Prime → p ∣ e → r ∣ f → r < p) ↔ q < e.minFac := by
    constructor
    · intro h
      exact h _ _ (Nat.minFac_prime (by omega)) (hf hf1).1 (Nat.minFac_dvd _) (hf hf1).2
    · intro h p r hp hr hpe hrf
      exact lt_of_le_of_lt (hq r hr hrf) (h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpe))
  constructor
  · rintro ⟨hpz, ho, r, hr, hrf, hrv⟩
    have hf1 : 1 < f := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) hrf)
    have hrz : (r : ℝ) < z := hpz r hr (hrf.trans (dvd_mul_left f e))
    have heP : P ≤ (e : ℝ) := by
      have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
      have h := hPV.trans (hrv.trans (mul_le_mul_of_nonneg_left hrz.le he0))
      exact le_of_mul_le_mul_right h hz
    have he1 : 1 < e := by exact_mod_cast hP.trans_le heP
    refine ⟨fun p hp hpe => hpz p hp (hpe.trans (dvd_mul_right e f)),
      fun p hp hpf => hpz p hp (hpf.trans (dvd_mul_left f e)),
      heP, hf1, (hOrder he1 hf1).mp ho, ?_⟩
    exact hrv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq r hr hrf) (Nat.cast_nonneg _))
  · rintro ⟨hez, hfz, heP, hf1, ho, hv⟩
    have he1 : 1 < e := by exact_mod_cast hP.trans_le heP
    refine ⟨fun p hp hpd => ?_, (hOrder he1 hf1).mpr ho, q, (hf hf1).1, (hf hf1).2, hv⟩
    rcases hp.dvd_mul.mp hpd with h | h
    · exact hez p hp h
    · exact hfz p hp h

end LeanLab.KumchevLiu2007.BlockSplit628
