import LeanLab.Teravainen2016.EnvelopingWeights

open Finset Real
open scoped Classical
namespace LeanLab.Teravainen2016

/-- A finite prime power tail used in the explicit residue count on page 17. -/
theorem prime_log_square_tail (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log (p:ℝ) / (p:ℝ)^2 ≤ 4 := by
  by_cases hN : N < 2
  · have : Nat.primesLE N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h1,hp⟩ := Nat.mem_primesLE.mp hp
      have := hp.two_le
      omega
    simp [this]
  have h1 : 1 ≤ N := by omega
  let f : ℝ → ℝ := fun x => x ^ (-(3:ℝ)/2)
  have ha : AntitoneOn f (Set.Icc (1:ℝ) N) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have hI := AntitoneOn.sum_le_integral_Ico (f:=f) h1 (by simpa using ha)
  have hInt : (∫ x in (1:ℝ)..N, f x) ≤ 2 := by
    dsimp [f]
    rw [integral_rpow (Or.inr ⟨by norm_num,by
      rw [Set.uIcc_of_le (by exact_mod_cast h1)]
      simp⟩)]
    norm_num
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-(1:ℝ)/2)]
  have hshift : ∑ p ∈ Icc 2 N, f p = ∑ n ∈ Ico 1 N, f ↑(n+1) := by
    apply sum_nbij' (·-1) (·+1)
    · intro p hp
      simp only [mem_Icc,mem_Ico] at *
      omega
    · intro p hp
      simp only [mem_Icc,mem_Ico] at *
      omega
    · intro p hp
      simp only [mem_Icc] at hp
      omega
    · intro p _; omega
    · intro p hp
      have hp1 : p-1+1=p := by have := (mem_Icc.mp hp).1; omega
      rw [hp1]
  have hsum : ∑ p ∈ Nat.primesLE N, f p ≤ 2 := by
    calc _ ≤ ∑ p ∈ Icc 2 N, f p := sum_le_sum_of_subset_of_nonneg
              (fun p hp => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩)
              (fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
         _ ≤ _ := hshift.trans_le (hI.trans (by simpa using hInt))
  calc _ ≤ ∑ p ∈ Nat.primesLE N, 2*f p := by
          apply sum_le_sum
          intro p hp
          have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
          have hl := Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/2)
          apply (div_le_iff₀ (by positivity)).mpr
          have he : f p * (p:ℝ)^2 = (p:ℝ)^(1/2:ℝ) := by
            dsimp [f]; rw [← Real.rpow_natCast,← Real.rpow_add hp0]; norm_num
          rw [mul_assoc,he]
          linarith
       _ ≤ _ := by rw [← mul_sum]; linarith

#print axioms prime_log_square_tail
end LeanLab.Teravainen2016
