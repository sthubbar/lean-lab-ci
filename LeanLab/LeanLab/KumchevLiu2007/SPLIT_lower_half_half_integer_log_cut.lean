/-
Kumchev and Liu 2007, arXiv 0801.0130.
Kumchev 2006, DOI 10.1307/mmj/1156345592.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma33PerronGap1122

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 10 Lemma 3.3 and page 12 Case 3.
For a positive integer k, a cut at a real threshold r is equivalent
to a logarithmic cut at the shifted natural ceiling. The half-integer
shift supplies a gap for truncated Perron. -/
theorem half_integer_log_cut (r : ℝ) (hr : 1 ≤ r) (k K : ℕ)
    (hk : 1 ≤ k) (hkK : k < 2 * K) :
    let b := (⌈r⌉₊ : ℝ) - 1 / 2
    (Real.log (k : ℝ) < Real.log b ↔ (k : ℝ) < r) ∧
    (Real.log b < Real.log (k : ℝ) ↔ r ≤ (k : ℝ)) ∧
    1 / (4 * (K : ℝ)) ≤ |Real.log (k : ℝ) - Real.log b| := by
  let M := ⌈r⌉₊
  let m := M - 1
  let b := (M : ℝ) - 1 / 2
  have hM : 1 ≤ M := by simpa [M] using Nat.ceil_mono hr
  have hM' : m + 1 = M := by dsimp [m]; omega
  have hb : b = (m : ℝ) + 1 / 2 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hM'
    push_cast at h
    dsimp [b]
    linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlt : (k : ℝ) < b ↔ k < M := by
    rw [hb, ← hM']
    constructor
    · intro h
      have hh : (k : ℝ) < (m : ℝ) + 1 := by linarith
      exact_mod_cast hh
    · intro h
      have hh : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
      linarith
  have hgt : b < (k : ℝ) ↔ M ≤ k := by
    rw [hb, ← hM']
    constructor
    · intro h
      have hh : m < k := by exact_mod_cast (show (m : ℝ) < k by linarith)
      exact Nat.succ_le_of_lt hh
    · intro h
      have hh : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
  refine ⟨(Real.log_lt_log_iff hk0 hb0).trans (hlt.trans Nat.lt_ceil), ?_, ?_⟩
  · exact (Real.log_lt_log_iff hb0 hk0).trans (hgt.trans Nat.ceil_le)
  · have h := Lemma33Perron1122.log_gap m k K hk hkK
    rw [Real.log_div hk0.ne' (by positivity)] at h
    change 1 / (4 * (K : ℝ)) ≤ |Real.log (k : ℝ) - Real.log b|
    rw [hb]
    exact h

end LeanLab.KumchevLiu2007.BlockSplit628
