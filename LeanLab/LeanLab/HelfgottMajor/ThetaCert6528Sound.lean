/-
L28, claude/prove-L28: soundness of the checker `run` from `ThetaCert6528Defs`.
If `run F D V Lf Sf k n L S = true` from a state with D·log n ≤ L, D·(θ n − θ a) ≤ S and
V + S ≤ n·D, then D·(θ m − θ a) + V < m·D for every n < m ≤ n + k, and the end state again
satisfies the invariant. AI-written Lean code, Claude. Binary Goldbach is OPEN.
-/
import Mathlib.NumberTheory.Chebyshev
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Sound
open LeanLab.HelfgottMajor.ThetaCert6528Defs

lemma fac_eq (m : ℕ) : fac m = m.factorial := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]; rfl

lemma gcd_fac_prime {m p : ℕ} (hp : p.Prime) (h : m < p) : Nat.gcd (fac m) p = 1 := by
  rw [fac_eq]
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
    (fun hd => by have := (Nat.Prime.dvd_factorial hp).1 hd; omega))

lemma theta_succ (n : ℕ) :
    Chebyshev.theta ((n + 1 : ℕ) : ℝ) = Chebyshev.theta (n : ℝ) +
      (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_succ]
  split_ifs with hp
  · rw [Finset.sum_insert]
    · ring
    · exact Nat.notMem_primesBelow (n + 1)
  · simp

lemma log_succ_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
  rw [Real.log_div (by push_cast; positivity) hn0.ne'] at h
  have : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by push_cast; field_simp; ring
  linarith

lemma div_le_ceilDiv (D n : ℕ) (hn : 1 ≤ n) :
    (D : ℝ) / (n : ℝ) ≤ (((D + n - 1) / n : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  have h1 := Nat.div_add_mod (D + n - 1) n
  have h2 := Nat.mod_lt (D + n - 1) (show 0 < n by omega)
  generalize (D + n - 1) / n = q at *
  generalize (D + n - 1) % n = r at *
  have h3 : D ≤ n * q := by omega
  have : (D : ℝ) ≤ ((n * q : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at this
  linarith

def Jinv (a D V n L S : ℕ) : Prop :=
  a ≤ n ∧ 1 ≤ n ∧ (D : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) ∧
    (D : ℝ) * (Chebyshev.theta (n : ℝ) - Chebyshev.theta (a : ℝ)) ≤ (S : ℝ) ∧ V + S ≤ n * D

def Aprop (a D V n k : ℕ) : Prop :=
  ∀ m : ℕ, n < m → m ≤ n + k →
    (D : ℝ) * (Chebyshev.theta (m : ℝ) - Chebyshev.theta (a : ℝ)) + (V : ℝ) < (m : ℝ) * D

theorem run_sound (a F D V Lf Sf : ℕ) (hD : 0 < D)
    (hF : ∀ p : ℕ, p.Prime → a < p → Nat.gcd F p = 1) :
    ∀ k n L S : ℕ, Jinv a D V n L S → run F D V Lf Sf k n L S = true →
      Aprop a D V n k ∧ Jinv a D V (n + k) Lf Sf := by
  intro k
  induction k with
  | zero =>
    intro n L S hJ hrun
    simp only [run, Bool.and_eq_true] at hrun
    have e1 : L = Lf := Nat.eq_of_beq_eq_true hrun.1
    have e2 : S = Sf := Nat.eq_of_beq_eq_true hrun.2
    subst e1; subst e2
    exact ⟨fun m h1 h2 => by omega, hJ⟩
  | succ k ih =>
    intro n L S hJ hrun
    obtain ⟨ha, hn, hL, hS, hV⟩ := hJ
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set c := (D + n - 1) / n with hc
    have hlog : (D : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ ((L + c : ℕ) : ℝ) := by
      have h1 := log_succ_le n hn
      have h2 := div_le_ceilDiv D n hn
      rw [← hc] at h2
      have h3 : (D : ℝ) * (1 / n) = D / n := by ring
      have h4 := mul_le_mul_of_nonneg_left h1 hD'.le
      push_cast at h4 ⊢
      nlinarith
    have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have hts := theta_succ n
    have e : n + (k + 1) = n + 1 + k := by omega
    by_cases hg : Nat.gcd F (n + 1) = 1
    · have hb : Nat.beq (Nat.gcd F (n + 1)) 1 = true := by rw [hg]; rfl
      simp only [run, hb, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq] at hrun
      obtain ⟨hchk, hrest⟩ := hrun
      have hJ' : Jinv a D V (n + 1) (L + c) (S + (L + c)) := by
        refine ⟨by omega, by omega, by exact_mod_cast hlog, ?_, ?_⟩
        · have : Chebyshev.theta ((n + 1 : ℕ) : ℝ) ≤ Chebyshev.theta (n : ℝ) +
              Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [hts]; split_ifs <;> linarith
          push_cast at hlog this ⊢
          nlinarith
        · omega
      obtain ⟨ihA, ihJ⟩ := ih (n + 1) (L + c) (S + (L + c)) hJ' hrest
      refine ⟨?_, by rw [e]; exact ihJ⟩
      intro m hm1 hm2
      by_cases hm : m = n + 1
      · subst hm
        obtain ⟨-, -, -, hS', -⟩ := hJ'
        have : ((V + (S + (L + c)) + 1 : ℕ) : ℝ) ≤ (((n + 1) * D : ℕ) : ℝ) := by exact_mod_cast hchk
        push_cast at hS' this ⊢
        linarith
      · exact ihA m (by omega) (by omega)
    · have hnp : ¬ (n + 1).Prime := fun hp => hg (hF _ hp (by omega))
      have hb : Nat.beq (Nat.gcd F (n + 1)) 1 = false := by
        by_contra h
        exact hg (Nat.eq_of_beq_eq_true (by simpa using h))
      simp only [run, hb, Bool.cond_false] at hrun
      have hts' : Chebyshev.theta ((n + 1 : ℕ) : ℝ) = Chebyshev.theta (n : ℝ) := by
        rw [hts, if_neg hnp, add_zero]
      have hJ' : Jinv a D V (n + 1) (L + c) S := by
        refine ⟨by omega, by omega, by exact_mod_cast hlog, ?_, ?_⟩
        · rw [hts']; exact hS
        · have : n * D ≤ (n + 1) * D := Nat.mul_le_mul_right D (by omega)
          omega
      obtain ⟨ihA, ihJ⟩ := ih (n + 1) (L + c) S hJ' hrun
      refine ⟨?_, by rw [e]; exact ihJ⟩
      intro m hm1 hm2
      by_cases hm : m = n + 1
      · subst hm
        rw [hts']
        have : ((V + S : ℕ) : ℝ) ≤ ((n * D : ℕ) : ℝ) := by exact_mod_cast hV
        push_cast at this ⊢
        nlinarith
      · exact ihA m (by omega) (by omega)

end LeanLab.HelfgottMajor.ThetaCert6528Sound
