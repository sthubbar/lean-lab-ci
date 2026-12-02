/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
Reindex a product of two positive integers by its value and one divisor.
Terms outside the common finite range vanish. -/
theorem upper_half_divisor_reindex {E : Type*} [AddCommMonoid E]
    (N : ℕ) (F : ℕ → ℕ → E)
    (hF : ∀ e ∈ Finset.Icc 1 N, ∀ n ∉ Finset.Icc 1 N, F e n = 0) :
    (∑ e ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, F e (e * k)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ n.divisors, F e n := by
  classical
  let S := Finset.Icc 1 N
  have hInner (e : ℕ) (he : e ∈ S) :
      (∑ k ∈ S, F e (e * k)) = ∑ n ∈ S.filter (fun n => e ∣ n), F e n := by
    have he0 : 0 < e := (Finset.mem_Icc.mp he).1
    calc
      _ = ∑ k ∈ S.filter (fun k => e * k ∈ S), F e (e * k) := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk =>
          hF e he (e * k) (fun h => hk (Finset.mem_filter.mpr ⟨‹k ∈ S›, h⟩)))
      _ = _ := by
        refine Finset.sum_nbij' (fun k => e * k) (fun n => n / e) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, dvd_mul_right _ _⟩
        · intro n hn
          obtain ⟨hnS, hdvd⟩ := Finset.mem_filter.mp hn
          have hn0 : 0 < n := (Finset.mem_Icc.mp hnS).1
          have hkn : e * (n / e) = n := Nat.mul_div_cancel' hdvd
          have hk0 : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) he0
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0,
            (Nat.div_le_self n e).trans (Finset.mem_Icc.mp hnS).2⟩, by simpa only [hkn] using hnS⟩
        · intro k _
          exact Nat.mul_div_cancel_left k he0
        · intro n hn
          exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
        · intro k _
          rfl
  rw [Finset.sum_congr rfl hInner]
  refine Finset.sum_comm' fun e n => ?_
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hn, hdvd⟩
    exact ⟨⟨hdvd, Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩, hn⟩
  · rintro ⟨⟨hdvd, hn0⟩, hn⟩
    refine ⟨Finset.mem_Icc.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans
      (Finset.mem_Icc.mp hn).2⟩, hn, hdvd⟩
    exact Nat.pos_of_ne_zero (fun he0 => hn0 (Nat.eq_zero_of_zero_dvd (he0 ▸ hdvd)))

/-- LEAF. Class EASY. P0088 page 12, Case 3 of Lemma 3.4.
In the Möbius block, changing to the three positive factors e, f and k
gives the same weight at their product. -/
theorem upper_half_triple_divisor_reindex {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (N : ℕ) (c : ℕ → ℕ → ℂ) (G : ℕ → E)
    (hG : ∀ n ∉ Finset.Icc 1 N, G n = 0) :
    (∑ e ∈ Finset.Icc 1 N, ∑ f ∈ Finset.Icc 1 N,
      c e f • (∑ k ∈ Finset.Icc 1 N, G (e * f * k))) =
      ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, c e f • G n := by
  classical
  let S := Finset.Icc 1 N
  calc
    _ = ∑ e ∈ S, ∑ u ∈ S, ∑ f ∈ u.divisors, c e f • G (e * u) := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.smul_sum, mul_assoc]
      refine upper_half_divisor_reindex N (fun f u => c e f • G (e * u)) (fun f _ u hu => ?_)
      rw [hG (e * u) (fun h => hu (Finset.mem_Icc.mpr ⟨?_, ?_⟩)), smul_zero]
      · have hpos : 0 < e * u := (Finset.mem_Icc.mp h).1
        exact Nat.pos_of_ne_zero (fun hu0 => by simp [hu0] at hpos)
      · exact (Nat.le_mul_of_pos_left u (Finset.mem_Icc.mp he).1).trans (Finset.mem_Icc.mp h).2
    _ = _ := by
      let F e n := ∑ f ∈ (n / e).divisors, c e f • G n
      have hF (e : ℕ) (_he : e ∈ S) (n : ℕ) (hn : n ∉ S) : F e n = 0 := by
        simp [F, hG n hn]
      rw [← upper_half_divisor_reindex N F hF]
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun u _ => ?_
      simp [F, Nat.mul_div_cancel_left u (Finset.mem_Icc.mp he).1]

end LeanLab.KumchevLiu2007.BlockSplit628
