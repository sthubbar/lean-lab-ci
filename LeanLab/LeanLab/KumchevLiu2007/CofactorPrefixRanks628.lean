/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorCase3628

namespace LeanLab.KumchevLiu2007.BlockSplit628

attribute [local instance] Classical.propDecidable

/-- P0088 page 12 Case 3. The order of the primes, the two product
bounds, and the crossing condition are four comparisons of finite ranks.
Clipping a threshold above the largest possible rank keeps the strict
comparison exact. -/
theorem cofactor_prefix_cut_ranks (N : ℕ) (D V : ℝ) :
    ∃ cuts : List ((ℕ → ℕ) × (ℕ → ℕ)), cuts.length = 4 ∧
      (∀ c ∈ cuts, ∀ n : ℕ, n < N → c.1 n ≤ N ∧ c.2 n ≤ N) ∧
      ∀ e f : ℕ, e ≠ 0 → f ≠ 0 → e < N → f < N → f.primeFactors.Nonempty →
        ((∀ c ∈ cuts, c.1 e < c.2 f) ↔
          (∀ r s : ℕ, r.Prime → s.Prime → r ∣ e → s ∣ f → s < r) ∧
          D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
          ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r) := by
  let lo (e : ℕ) : ℕ := if he : e.primeFactors.Nonempty then e.primeFactors.min' he else N
  let hi (f : ℕ) : ℕ := if hf : f.primeFactors.Nonempty then f.primeFactors.max' hf else 0
  let cap (U : ℝ) (e : ℕ) : ℕ := min N ⌈U / (e : ℝ)⌉₊
  let cuts : List ((ℕ → ℕ) × (ℕ → ℕ)) :=
    [(fun e => N - lo e, fun f => N - hi f),
      (cap D, fun f => f + 1),
      (fun e => N - cap (2 * D) e, fun f => N - f),
      (cap V, fun f => hi f + 1)]
  have hlo (n : ℕ) (hn : n < N) : lo n ≤ N := by
    dsimp only [lo]
    split_ifs with hh
    · have hp := Nat.mem_primeFactors.mp (Finset.min'_mem _ hh)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1).trans hn.le
    · exact le_rfl
  have hhi (n : ℕ) (hn : n < N) : hi n < N := by
    dsimp only [hi]
    split_ifs with hh
    · have hp := Nat.mem_primeFactors.mp (Finset.max'_mem _ hh)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1).trans_lt hn
    · omega
  refine ⟨cuts, rfl, ?_, ?_⟩
  · intro c hc n hn
    change c ∈ [(fun e => N - lo e, fun f => N - hi f), (cap D, fun f => f + 1),
      (fun e => N - cap (2 * D) e, fun f => N - f), (cap V, fun f => hi f + 1)] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨Nat.sub_le .., Nat.sub_le ..⟩
    · exact ⟨min_le_left .., hn⟩
    · exact ⟨Nat.sub_le .., Nat.sub_le ..⟩
    · exact ⟨min_le_left .., hhi n hn⟩
  · intro e f he hf heN hfN hfactors
    have he0 : 0 < (e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hmax := Finset.max'_mem f.primeFactors hfactors
    have hmax' := Nat.mem_primeFactors.mp hmax
    have hhi' : hi f < N := hhi f hfN
    have heLo := hlo e heN
    have hhiEq : hi f = f.primeFactors.max' hfactors := dite_eq_left hfactors
    have horder :
        (N - lo e < N - hi f) ↔
          (∀ r s : ℕ, r.Prime → s.Prime → r ∣ e → s ∣ f → s < r) := by
      have hsub : N - lo e < N - hi f ↔ hi f < lo e := by omega
      rw [hsub, hhiEq]
      by_cases hen : e.primeFactors.Nonempty
      · have hloEq : lo e = e.primeFactors.min' hen := dite_eq_left hen
        rw [hloEq]
        constructor
        · intro h r s hr hs hre hsf
          have hrm := Nat.mem_primeFactors.mpr ⟨hr, hre, he⟩
          have hsm := Nat.mem_primeFactors.mpr ⟨hs, hsf, hf⟩
          exact ((Finset.le_max' _ _ hsm).trans_lt h).trans_le (Finset.min'_le _ _ hrm)
        · intro h
          have hmin := Nat.mem_primeFactors.mp (Finset.min'_mem _ hen)
          exact h _ _ hmin.1 hmax'.1 hmin.2.1 hmax'.2.1
      · have hloEq : lo e = N := dite_eq_right hen
        rw [hloEq]
        have hh : f.primeFactors.max' hfactors < N := hhiEq ▸ hhi'
        refine ⟨fun _ r _ hr _ hre _ => ?_, fun _ => hh⟩
        exact (hen ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hre, he⟩⟩).elim
    have hlower : cap D e < f + 1 ↔ D ≤ ((e * f : ℕ) : ℝ) := by
      rw [Nat.lt_succ_iff]
      change min N ⌈D / (e : ℝ)⌉₊ ≤ f ↔ _
      rw [min_le_iff, or_iff_right (not_le_of_gt hfN), Nat.ceil_le, div_le_iff₀ he0,
        Nat.cast_mul, mul_comm]
    have hupper : N - cap (2 * D) e < N - f ↔ ((e * f : ℕ) : ℝ) < 2 * D := by
      have hh : cap (2 * D) e ≤ N := min_le_left _ _
      have hsub : N - cap (2 * D) e < N - f ↔ f < cap (2 * D) e := by omega
      rw [hsub]
      change f < min N ⌈2 * D / (e : ℝ)⌉₊ ↔ _
      rw [lt_min_iff, and_iff_right hfN, Nat.lt_ceil, lt_div_iff₀ he0, Nat.cast_mul, mul_comm]
    have hcross : cap V e < hi f + 1 ↔
        ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r := by
      rw [Nat.lt_succ_iff]
      change min N ⌈V / (e : ℝ)⌉₊ ≤ hi f ↔ _
      rw [min_le_iff, or_iff_right (not_le_of_gt hhi'), Nat.ceil_le, div_le_iff₀ he0, mul_comm, hhiEq]
      constructor
      · intro h
        exact ⟨_, hmax'.1, hmax'.2.1, h⟩
      · rintro ⟨r, hr, hrf, hV⟩
        have hrm := Nat.mem_primeFactors.mpr ⟨hr, hrf, hf⟩
        have hrl : (r : ℝ) ≤ f.primeFactors.max' hfactors := by
          exact_mod_cast Finset.le_max' _ _ hrm
        exact hV.trans (mul_le_mul_of_nonneg_left hrl he0.le)
    simp only [cuts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, horder, hlower, hupper, hcross]

end LeanLab.KumchevLiu2007.BlockSplit628
