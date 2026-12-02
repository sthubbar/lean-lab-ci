/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIGap628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 382. For a fixed second-factor gap and lower
index, take the sum over the first factor with the exact overlap. -/
noncomputable def cofactorTypeIIRow (Q : ℕ) (x H α R : ℝ) (r n : ℕ) : ℂ :=
  ∑ m ∈ (cofactorTypeIIBlock R).filter (fun m => m * (n + r) < Q),
    quadraticOverlap H x (2 * x) (m * (n + r)) (m * n) •
      e (α * (((m * (n + r) : ℕ) : ℝ) ^ 2 - ((m * n : ℕ) : ℝ) ^ 2))

/-- Liu and Zhan 1997 page 382 before the second Cauchy Schwarz step.
Group the fixed-factor off-diagonal pairs by their second-factor gap
and lower index. The resulting phase rows have no divisor coefficients. -/
theorem cofactor_typeII_rows_reindex (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (d : ℕ → ℂ) :
    let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
    (∑ m ∈ cofactorTypeIIBlock R,
      quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)) =
    2 * (∑ r ∈ Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊,
        (d (n + r) * (starRingEnd ℂ) (d n)) * cofactorTypeIIRow N x H α R r n).re := by
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let M := cofactorTypeIIBlock R
  let D := Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊
  let W (r n : ℕ) := quadraticOverlap H x (2 * x) (n + r) n
  let F (m r n : ℕ) : ℂ := W r n •
    (cofactorTypeIIFactor m d (n + r) * (starRingEnd ℂ) (cofactorTypeIIFactor m d n) *
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))
  let G (m r n : ℕ) : ℂ := (d (n + r) * (starRingEnd ℂ) (d n)) *
    (quadraticOverlap H x (2 * x) (m * (n + r)) (m * n) •
      e (α * (((m * (n + r) : ℕ) : ℝ) ^ 2 - ((m * n : ℕ) : ℝ) ^ 2)))
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hs := Real.sqrt_pos.2 hx
  have hcoeff (m : ℕ) (hm : m ∈ M) : R ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hm0 (m : ℕ) (hm : m ∈ M) : 0 < m := by
    exact_mod_cast hRp.trans_le (hcoeff m hm)
  have hsplit (m : ℕ) (hm : m ∈ M) :
      (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F m r n) =
        ∑ r ∈ D, ∑ n ∈ U, if m * (n + r) < N then G m r n else 0 := by
    have hmpos := hm0 m hm
    let S : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 N) ×ˢ Finset.range N).filter (fun p => p.2 + p.1 < N)
    let T := S.filter (fun p => m ∣ p.1 ∧ m ∣ p.2 ∧ 0 < W p.1 p.2)
    let V := (D ×ˢ U).filter (fun p => m * (p.2 + p.1) < N ∧ 0 < W (m * p.1) (m * p.2))
    have hT (p : ℕ × ℕ) (hp : p ∈ T) :
        0 < p.1 ∧ p.2 + p.1 < N ∧ m ∣ p.1 ∧ m ∣ p.2 ∧ 0 < W p.1 p.2 := by
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp hp''.1).1).1, hp''.2, hp'.2⟩
    have hV (p : ℕ × ℕ) (hp : p ∈ V) :
        p.1 ∈ D ∧ p.2 ∈ U ∧ m * (p.2 + p.1) < N ∧ 0 < W (m * p.1) (m * p.2) := by
      have hp' := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_product.mp hp'.1).1, (Finset.mem_product.mp hp'.1).2, hp'.2⟩
    have hS : (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F m r n) =
        ∑ p ∈ S, F m p.1 p.2 := by
      simp only [S, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have he : Finset.range (N - r) = (Finset.range N).filter (fun n => n + r < N) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [he, Finset.sum_filter]
    have hST : (∑ p ∈ S, F m p.1 p.2) = ∑ p ∈ T, F m p.1 p.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      rintro ⟨r, n⟩ hp hmiss
      by_cases hW : 0 < W r n
      · have hbad : ¬ (m ∣ r ∧ m ∣ n) := fun he => hmiss
          (Finset.mem_filter.mpr ⟨hp, he.1, he.2, hW⟩)
        by_cases hn : m ∣ n
        · have hrn : ¬ m ∣ n + r := fun h => hbad
            ⟨by simpa using Nat.dvd_sub h hn, hn⟩
          simp [F, cofactorTypeIIFactor, hrn]
        · simp [F, cofactorTypeIIFactor, hn]
      · have he : W r n = 0 := le_antisymm (le_of_not_gt hW) (le_max_left _ _)
        simp [F, he]
    have hTV : (∑ p ∈ T, F m p.1 p.2) = ∑ q ∈ V, G m q.1 q.2 := by
      refine Finset.sum_nbij' (fun p => (p.1 / m, p.2 / m)) (fun q => (m * q.1, m * q.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hr, hQ, hdr, hdn, hW⟩ := hT p hp
        have hpr : m * (p.1 / m) = p.1 := Nat.mul_div_cancel' hdr
        have hpn : m * (p.2 / m) = p.2 := Nat.mul_div_cancel' hdn
        have hn0 : 0 < p.2 := by
          by_contra! hn
          have hh := ((cofactor_overlap_gap_positive hx p.2 p.1).1 hW).1
          have hn' : p.2 = 0 := by omega
          simp [hn', hx.not_gt] at hh
        have hqr : 1 ≤ p.1 / m := by
          by_contra! hb
          have hb' : p.1 / m = 0 := Nat.lt_one_iff.mp hb
          exact hr.ne' (by simpa [hb'] using hpr.symm)
        have hqn : 1 ≤ p.2 / m := by
          by_contra! hb
          have hb' : p.2 / m = 0 := Nat.lt_one_iff.mp hb
          exact hn0.ne' (by simpa [hb'] using hpn.symm)
        have hR' : ((p.1 / m : ℕ) : ℝ) ≤ H / (2 * Real.sqrt x * R) := by
          have hh := (cofactor_overlap_gap_support hx hW).2.2
          have hmpr : (m : ℝ) * ((p.1 / m : ℕ) : ℝ) = p.1 := by exact_mod_cast hpr
          apply (le_div_iff₀ (show 0 < 2 * Real.sqrt x * R by positivity)).2
          have hcorr := mul_le_mul_of_nonneg_right (hcoeff m hm) (Nat.cast_nonneg (p.1 / m))
          have hprod := (le_div_iff₀ (show 0 < 2 * Real.sqrt x by positivity)).1 hh
          nlinarith [mul_le_mul_of_nonneg_left hcorr (show 0 ≤ 2 * Real.sqrt x by positivity)]
        have hU' : ((p.2 / m : ℕ) : ℝ) ≤ Real.sqrt (3 * x) / R := by
          have hN : (p.2 : ℝ) ≤ Real.sqrt (3 * x) := by
            apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).1
            dsimp [N] at hQ
            omega
          have hmpn : (m : ℝ) * ((p.2 / m : ℕ) : ℝ) = p.2 := by exact_mod_cast hpn
          apply (le_div_iff₀ hRp).2
          linarith [mul_le_mul_of_nonneg_right (hcoeff m hm) (Nat.cast_nonneg (α := ℝ) (p.2 / m))]
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqr, (Nat.le_floor_iff (by positivity)).2 hR'⟩,
          Finset.mem_Icc.mpr ⟨hqn, (Nat.le_floor_iff (by positivity)).2 hU'⟩⟩, ?_⟩
        simpa only [Nat.mul_add, hpn, hpr] using And.intro hQ hW
      · intro q hq
        obtain ⟨hr, hn, hQ, hW⟩ := hV q hq
        have hp : 1 ≤ m * q.1 := Nat.mul_pos hmpos (Finset.mem_Icc.mp hr).1
        rw [Nat.mul_add] at hQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp, by omega⟩, Finset.mem_range.mpr (by omega)⟩, hQ⟩,
          dvd_mul_right _ _, dvd_mul_right _ _, hW⟩
      · intro p hp
        obtain ⟨_, _, hd1, hd2, _⟩ := hT p hp
        exact Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)
      · intro q _
        exact Prod.ext (Nat.mul_div_cancel_left _ hmpos) (Nat.mul_div_cancel_left _ hmpos)
      · intro p hp
        obtain ⟨hr, _, hdr, hdn, hW⟩ := hT p hp
        have hpr : m * (p.1 / m) = p.1 := Nat.mul_div_cancel' hdr
        have hpn : m * (p.2 / m) = p.2 := Nat.mul_div_cancel' hdn
        have hn0 : p.2 ≠ 0 := by
          intro hn
          have hh := ((cofactor_overlap_gap_positive hx p.2 p.1).1 hW).1
          simp [hn, hx.not_gt] at hh
        have hsum : (p.2 + p.1) / m = p.2 / m + p.1 / m := by
          have he : p.2 + p.1 = m * (p.2 / m + p.1 / m) := by rw [Nat.mul_add, hpn, hpr]
          rw [he, Nat.mul_div_cancel_left _ hmpos]
        have hnon : p.2 + p.1 ≠ 0 := by omega
        simp only [F, G, W, cofactorTypeIIFactor, Nat.mul_add, hpn, hpr, hsum,
          Nat.dvd_add hdn hdr, hdn, true_and, Complex.real_smul]
        rw [ite_eq_left hnon, ite_eq_left hn0]
        ring
    have hEnd : (∑ q ∈ V, G m q.1 q.2) =
        ∑ r ∈ D, ∑ n ∈ U, if m * (n + r) < N then G m r n else 0 := by
      simp only [V, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun n _ => ?_))
      by_cases hw : 0 < W (m * r) (m * n)
      · simp [hw]
      · have he : quadraticOverlap H x (2 * x) (m * (n + r)) (m * n) = 0 := by
          rw [Nat.mul_add]
          exact le_antisymm (le_of_not_gt hw) (le_max_left _ _)
        simp [hw, G, he]
    exact hS.trans (hST.trans (hTV.trans hEnd))
  change (∑ m ∈ M, quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)) = _
  simp only [cofactor_offDiagonal_by_gap, ← Finset.mul_sum, ← Complex.re_sum]
  congr 1
  have he : (∑ m ∈ M, ∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F m r n) =
      ∑ m ∈ M, ∑ r ∈ D, ∑ n ∈ U, if m * (n + r) < N then G m r n else 0 :=
    Finset.sum_congr rfl hsplit
  rw [he, Finset.sum_comm]
  refine congrArg Complex.re (Finset.sum_congr rfl (fun r _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [cofactorTypeIIRow, Finset.mul_sum, Finset.sum_filter]

end LeanLab.KumchevLiu2007.BlockSplit628
