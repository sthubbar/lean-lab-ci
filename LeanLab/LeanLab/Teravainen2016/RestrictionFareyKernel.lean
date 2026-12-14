import LeanLab.PNTPort.LargeSieve.Farey
import Mathlib

open Finset
open scoped Classical
open LeanLab.PNTPort.LargeSieve
namespace LeanLab.Teravainen2016

/-- Off the nearest reduced fraction, spacing bounds every kernel by Q squared over M.
Above T a single nearest fraction costs at most T to the power s minus one. -/
theorem large_denominator_kernel (M Q T : ℕ) (hM : 0 < M) (hQ : 0 < Q) (hT : 0 < T)
    (s θ : ℝ) (hs : s ≤ 1) :
    ∑ q ∈ Ioc T Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (q : ℝ) ^ (s - 1) * (1 / max 1 (2 * M * dist0 (θ - a / q))) ≤
        (T : ℝ) ^ (s - 1) + (Q : ℝ) ^ 4 / M := by
  let F := (Ioc T Q).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))
  let x (j : Σ _ : ℕ, ℕ) := (j.2 : ℝ) / j.1
  let d (j : Σ _ : ℕ, ℕ) := dist0 (θ - x j)
  let w (j : Σ _ : ℕ, ℕ) := (j.1 : ℝ) ^ (s - 1)
  let K (j : Σ _ : ℕ, ℕ) := 1 / max 1 (2 * M * d j)
  let near (j : Σ _ : ℕ, ℕ) := 2 * (Q : ℝ)^2 * d j < 1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hj {j : Σ _ : ℕ, ℕ} (h : j ∈ F) : T < j.1 ∧ j.1 ≤ Q ∧ j.2 < j.1 ∧ Nat.Coprime j.2 j.1 := by
    have h' := mem_sigma.mp h
    exact ⟨(mem_Ioc.mp h'.1).1, (mem_Ioc.mp h'.1).2, mem_range.mp (mem_filter.mp h'.2).1,
      (mem_filter.mp h'.2).2⟩
  have hfarey {j : Σ _ : ℕ, ℕ} (h : j ∈ F) : (j.1,j.2) ∈ farey Q :=
    mem_farey.mpr ⟨by have := (hj h).1; omega, (hj h).2⟩
  have hcount : (F.filter near).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj'
    obtain ⟨hiF, hi⟩ := mem_filter.mp hi
    obtain ⟨hjF, hjn⟩ := mem_filter.mp hj'
    by_contra hne
    have hsep := farey_spaced Q _ (hfarey hiF) _ (hfarey hjF) (by
      intro he
      cases i; cases j
      simp_all)
    change 1 / (Q : ℝ)^2 ≤ dist0 (x i - x j) at hsep
    have htri : dist0 (x i - x j) ≤ d i + d j := by
      apply (dist0_le_abs_sub_int _ (round (θ - x j) - round (θ - x i))).trans
      have he : x i - x j - ((round (θ - x j) - round (θ - x i) : ℤ) : ℝ) =
          (θ - x j - round (θ - x j)) - (θ - x i - round (θ - x i)) := by
        push_cast; ring
      rw [he, add_comm]
      exact abs_sub _ _
    have h := (div_le_iff₀ (sq_pos_of_pos hQr)).mp (hsep.trans htri)
    dsimp only [near] at hi hjn
    nlinarith
  have hcard : F.card ≤ Q^2 := by
    change ((Ioc T Q).sigma _).card ≤ Q^2
    rw [card_sigma]
    calc _ ≤ ∑ _q ∈ Ioc T Q, Q := by
              apply sum_le_sum
              intro q hq
              exact ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Ioc.mp hq).2
         _ ≤ _ := by simp [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hnear : ∑ j ∈ F.filter near, w j * K j ≤ (T : ℝ) ^ (s-1) := by
    calc _ ≤ ∑ _j ∈ F.filter near, (T : ℝ) ^ (s-1) := by
          apply sum_le_sum
          intro j h
          have htq : (T : ℝ) ≤ j.1 := by exact_mod_cast (hj (mem_filter.mp h).1).1.le
          have hw := Real.rpow_le_rpow_of_nonpos hTr htq (by linarith : s-1 ≤ 0)
          have hK : K j ≤ 1 := by
            dsimp [K]
            exact (div_le_one (one_pos.trans_le (le_max_left _ _))).mpr (le_max_left _ _)
          exact (mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK).trans hw
         _ ≤ _ := by
           simp only [sum_const, nsmul_eq_mul]
           simpa using mul_le_mul_of_nonneg_right (show ((F.filter near).card : ℝ) ≤ 1 by exact_mod_cast hcount)
             (Real.rpow_nonneg hTr.le (s-1))
  have hfar : ∑ j ∈ F.filter (fun j => ¬near j), w j * K j ≤ (Q : ℝ)^4 / M := by
    calc _ ≤ ∑ _j ∈ F.filter (fun j => ¬near j), (Q : ℝ)^2 / M := by
          apply sum_le_sum
          intro j h
          obtain ⟨hF, hf⟩ := mem_filter.mp h
          have h1 : 1 ≤ 2 * (Q : ℝ)^2 * d j := le_of_not_gt hf
          have hdpos : 0 < d j := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Q:ℝ)) h]
          have hden : 0 < max 1 (2 * (M : ℝ) * d j) := one_pos.trans_le (le_max_left _ _)
          have hw : w j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (show 1 ≤ j.1 by have := (hj hF).1; omega)) (by linarith)
          have hK : K j ≤ (Q : ℝ)^2 / M := by
            dsimp only [K]
            rw [div_le_div_iff₀ hden hMr]
            calc 1 * (M : ℝ) ≤ (Q : ℝ)^2 * (2 * M * d j) := by nlinarith [mul_le_mul_of_nonneg_right h1 hMr.le]
                 _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right hw (one_div_nonneg.mpr hden.le)).trans (by simpa only [one_mul] using hK)
         _ ≤ _ := by
           simp only [sum_const, nsmul_eq_mul]
           have hc : ((F.filter (fun j => ¬near j)).card : ℝ) ≤ (Q : ℝ)^2 := by
             exact_mod_cast (card_filter_le _ _).trans hcard
           calc _ ≤ (Q : ℝ)^2 * ((Q : ℝ)^2 / M) := mul_le_mul_of_nonneg_right hc (by positivity)
                _ = _ := by ring
  change ∑ q ∈ Ioc T Q, ∑ a ∈ _, w ⟨q,a⟩ * K ⟨q,a⟩ ≤ _
  rw [sum_sigma']
  change ∑ j ∈ F, w j * K j ≤ _
  rw [← sum_filter_add_sum_filter_not F near]
  exact add_le_add hnear hfar

#print axioms large_denominator_kernel
end LeanLab.Teravainen2016
