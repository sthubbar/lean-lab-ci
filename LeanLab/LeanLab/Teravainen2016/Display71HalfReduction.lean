/-
Teräväinen, page 11 and Section 7, pages 29 to 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.WeightedPrimeSplit

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The residue slice of the half interval in display 7.1 reindexes under
the map n = Qm + c. The strict upper endpoint is kept. -/
theorem sum_half_residue_reindex {M : Type*} [AddCommMonoid M]
    {N Q c : ℕ} (hQ : 0 < Q) (hc : c < Q) (f : ℕ → M) :
    ∑ n ∈ (half N).filter (fun n => n % Q = c), f n =
      ∑ m ∈ (range N).filter (fun m =>
        (N : ℝ) / 3 < (Q * m + c : ℕ) ∧ ((Q * m + c : ℕ) : ℝ) < (N : ℝ) / 2),
        f (Q * m + c) := by
  symm
  refine Finset.sum_nbij (fun m => Q * m + c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
    have hn : Q * m + c < N := by
      exact_mod_cast (show ((Q * m + c : ℕ) : ℝ) < (N : ℝ) by linarith)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hn, hlo, hhi⟩, by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hc]⟩
  · intro m _ m' _ heq
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel heq)
  · intro n hn
    obtain ⟨hhalf, hmod⟩ := mem_filter.mp hn
    obtain ⟨hnN, hlo, hhi⟩ := mem_filter.mp hhalf
    have hdecomp : Q * (n / Q) + c = n := by
      rw [← hmod]
      exact Nat.div_add_mod n Q
    have hmN : n / Q < N := (Nat.div_le_self n Q).trans_lt (mem_range.mp hnN)
    exact ⟨n / Q, mem_filter.mpr ⟨mem_range.mpr hmN, by simpa only [hdecomp] using And.intro hlo hhi⟩, hdecomp⟩

/-- At scale N over 4Q, the reindexed half interval lies inside the sieve
dyad. The condition 12Q at most N absorbs the residue shift at the lower endpoint. -/
theorem half_residue_reindex_bounds {N Q c m : ℕ}
    (hQ : 0 < Q) (hc : c < Q) (hN : 12 * Q ≤ N)
    (hlo : (N : ℝ) / 3 < ((Q * m + c : ℕ) : ℝ))
    (hhi : ((Q * m + c : ℕ) : ℝ) < (N : ℝ) / 2) :
    (N : ℝ) / (4 * Q) < m ∧ (m : ℝ) < 2 * ((N : ℝ) / (4 * Q)) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : (c : ℝ) < Q := by exact_mod_cast hc
  have hNr : 12 * (Q : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hlo hhi
  have hclo : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  constructor
  · rw [div_lt_iff₀ (by positivity : 0 < 4 * (Q : ℝ))]
    linarith
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 4 * (Q : ℝ))]
    linarith


/-- The residue slice is an interval of consecutive quotient indices.
The minus one in the upper endpoint accounts for the strict inequality
at N over two. -/
theorem half_residue_reindex_eq_Ioc {N Q c : ℕ} (hQ : 0 < Q) (hc : c < Q)
    (hN : 3 * Q ≤ N) :
    (range N).filter (fun m =>
      (N : ℝ) / 3 < ((Q * m + c : ℕ) : ℝ) ∧ ((Q * m + c : ℕ) : ℝ) < (N : ℝ) / 2) =
      Ioc ((N - 3 * c) / (3 * Q)) ((N - 1 - 2 * c) / (2 * Q)) := by
  have hQ₃ : 0 < 3 * Q := by omega
  have hQ₂ : 0 < 2 * Q := by omega
  ext m
  simp only [mem_filter, mem_range, mem_Ioc, Nat.div_lt_iff_lt_mul hQ₃,
    Nat.le_div_iff_mul_le hQ₂]
  have h₃ : m * (3 * Q) + 3 * c = 3 * (Q * m + c) := by ring
  have h₂ : m * (2 * Q) + 2 * c = 2 * (Q * m + c) := by ring
  constructor
  · rintro ⟨_, hleft, hright⟩
    have hleft' : N < 3 * (Q * m + c) := by
      exact_mod_cast (show (N : ℝ) < 3 * ((Q * m + c : ℕ) : ℝ) by linarith)
    have hright' : 2 * (Q * m + c) < N := by
      exact_mod_cast (show 2 * ((Q * m + c : ℕ) : ℝ) < (N : ℝ) by linarith)
    exact ⟨by omega, by omega⟩
  · rintro ⟨hleft, hright⟩
    have hleft' : N < 3 * (Q * m + c) := by omega
    have hright' : 2 * (Q * m + c) < N := by omega
    have hm : m ≤ Q * m := Nat.le_mul_of_pos_left m hQ
    have hleftR : (N : ℝ) < 3 * ((Q * m + c : ℕ) : ℝ) := by exact_mod_cast hleft'
    have hrightR : 2 * ((Q * m + c : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hright'
    exact ⟨by omega, by linarith, by linarith⟩


/-- At a polylogarithmic modulus, the half interval reindexing applies
eventually. Any fixed power of the logarithm is also absorbed by the
square root of the residue scale. -/
theorem half_residue_eventual_scale (B E : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 0 < Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      12 * Q ≤ N ∧ Real.log N ^ E ≤ c * Real.sqrt ((N : ℝ) / Q) := by
  obtain ⟨N₁, h₁⟩ := eventually_log_rpow_le_sqrt 12 (B : ℝ)
  obtain ⟨N₂, h₂⟩ := eventually_log_rpow_le_sqrt (1 / c ^ 2) ((E * 2 : ℕ) : ℝ)
  refine ⟨max 1 (max N₁ N₂), fun N hN Q hQ hlog => ?_⟩
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN₀ : (0 : ℝ) ≤ N := by positivity
  have hN₁' := h₁ N ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hN))
  rw [Real.rpow_natCast] at hN₁'
  have hQsqrt : 12 * (Q : ℝ) ≤ Real.sqrt N := by linarith
  have hsq : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN₀
  have hs₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hNr
  have hQN : 12 * (Q : ℝ) ≤ N := hQsqrt.trans (by nlinarith)
  refine ⟨by exact_mod_cast hQN, ?_⟩
  have hscale : Real.sqrt N ≤ (N : ℝ) / Q := by
    apply (le_div_iff₀ hQr).mpr
    calc
      _ ≤ Real.sqrt (N : ℝ) * Real.sqrt N :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hN₀
  have hN₂' := h₂ N ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hN))
  rw [Real.rpow_natCast, pow_mul, one_div, ← div_eq_inv_mul] at hN₂'
  have hpower := (div_le_iff₀ (sq_pos_of_pos hc)).mp hN₂'
  have hprod : (c * Real.sqrt ((N : ℝ) / Q)) ^ 2 = c ^ 2 * ((N : ℝ) / Q) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hprod]
  calc
    _ ≤ Real.sqrt (N : ℝ) * c ^ 2 := hpower
    _ ≤ ((N : ℝ) / Q) * c ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = _ := mul_comm _ _

#print axioms half_residue_eventual_scale
#print axioms half_residue_reindex_eq_Ioc
#print axioms sum_half_residue_reindex
#print axioms half_residue_reindex_bounds

end LeanLab.Teravainen2016
