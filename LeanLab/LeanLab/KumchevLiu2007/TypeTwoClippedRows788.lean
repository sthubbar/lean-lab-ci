/-
Liu and Zhan 1997 pages 382 and 383 with the clipped square support of P0088
page 2 display 5. The argument follows the cofactor row proofs on main.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIFiniteBound628
import LeanLab.KumchevLiu2007.CofactorTypeIISecondCauchy628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 382 before the second Cauchy Schwarz step.
Group the fixed-factor off-diagonal pairs by their second-factor gap
and lower index. The resulting phase rows have no divisor coefficients. -/
theorem cofactor_typeII_clipped_rows_reindex (N : ℕ) (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hcap : ∀ n : ℕ, n < N → (n : ℝ) ≤ 2 * Real.sqrt x) (d : ℕ → ℂ) :
    (∑ m ∈ cofactorTypeIIBlock R,
      quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)) =
    2 * (∑ r ∈ Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊,
        (d (n + r) * (starRingEnd ℂ) (d n)) * cofactorTypeIIRow N x H α R r n).re := by
  let M := cofactorTypeIIBlock R
  let D := Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let U := Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊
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
        have hqh (j : ℕ) (hj : j < N) (hjdiv : m * (j / m) = j) :
            ((j / m : ℕ) : ℝ) ≤ 2 * Real.sqrt x / R := by
          have hmj : (m : ℝ) * ((j / m : ℕ) : ℝ) = j := by exact_mod_cast hjdiv
          apply (le_div_iff₀ hRp).2
          linarith [hcap j hj,
            mul_le_mul_of_nonneg_right (hcoeff m hm) (Nat.cast_nonneg (α := ℝ) (j / m))]
        have hU' := hqh p.2 (by omega) hpn
        have hD' := le_min hR' (hqh p.1 (by omega) hpr)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqr, (Nat.le_floor_iff (by positivity)).2 hD'⟩,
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

/-- Liu and Zhan 1997 page 382, second Cauchy Schwarz step. After
grouping by the second-factor gap, only the coefficient mass and the
squared norm of the unweighted phase rows remain. -/
theorem cofactor_typeII_clipped_rows_cauchy (N : ℕ) (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hcap : ∀ n : ℕ, n < N → (n : ℝ) ≤ 2 * Real.sqrt x) (d : ℕ → ℂ) :
    let D := Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
    let U := Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊
    (∑ m ∈ cofactorTypeIIBlock R,
        quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)) ^ 2 ≤
      4 * (∑ r ∈ D, ∑ n ∈ U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) *
        ∑ r ∈ D, ∑ n ∈ U, ‖cofactorTypeIIRow N x H α R r n‖ ^ 2 := by
  dsimp only
  rw [cofactor_typeII_clipped_rows_reindex N x H α R hx hH hR hcap d, mul_pow]
  let D := Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let U := Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊
  let c (p : ℕ × ℕ) := d (p.2 + p.1) * (starRingEnd ℂ) (d p.2)
  let f (p : ℕ × ℕ) := cofactorTypeIIRow N x H α R p.1 p.2
  have hn : ‖∑ p ∈ D ×ˢ U, c p * f p‖ ≤ ∑ p ∈ D ×ˢ U, ‖c p‖ * ‖f p‖ := by
    simpa only [norm_mul] using norm_sum_le (D ×ˢ U) (fun p => c p * f p)
  have hc : ((∑ p ∈ D ×ˢ U, c p * f p).re) ^ 2 ≤
      (∑ p ∈ D ×ˢ U, ‖c p‖ ^ 2) * ∑ p ∈ D ×ˢ U, ‖f p‖ ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hn) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ (fun p => ‖c p‖) (fun p => ‖f p‖))
  simp only [Finset.sum_product, c, f] at hc
  nlinarith [hc]

/-- Liu and Zhan 1997 pages 382 and 383. Square the coefficient-free rows,
bound the equal first factors and group the unequal factors by the
product of the gap and difference of squares. -/
theorem cofactor_typeII_clipped_rows_finite_bound (Q : ℕ) (x H α R : ℝ)
    (hx : 0 < x) (hH : 0 ≤ H) (hR : 1 ≤ R) :
    (∑ r ∈ Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤
      3 * H ^ 3 / R + 14 * H ^ 2 *
        ∑ j ∈ Finset.Icc 1 ⌊4 * R ^ 2 * min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊,
          (j.divisors.card : ℝ) ^ 2 * G (4 * H / j) (α * (2 * j)) := by
  let D := ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let U := ⌊2 * Real.sqrt x / R⌋₊
  let T := ⌊4 * R ^ 2 * min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  let M := cofactorTypeIIBlock R
  let f (r n m : ℕ) := cofactorTypeIIRowTerm Q x H α m r n
  let F (r a b : ℕ) := ∑ n ∈ Finset.Icc 1 U, (f r n b * (starRingEnd ℂ) (f r n a)).re
  let p (r a b : ℕ) := r * (b - a) * (b + a)
  let g (n : ℕ) := G (4 * H / n) (α * (2 * n))
  have hs := Real.sqrt_pos.2 hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmin : 0 ≤ min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R) := by
    exact le_min (by positivity) (by positivity)
  have hDmin : (D : ℝ) ≤ min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R) :=
    Nat.floor_le hmin
  have hD := hDmin.trans (min_le_left _ _)
  have hT : (T : ℝ) ≤ 2 * H * R / Real.sqrt x := by
    refine (Nat.floor_le (mul_nonneg (by positivity) hmin)).trans ?_
    calc
      _ ≤ 4 * R ^ 2 * (H / (2 * Real.sqrt x * R)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = _ := by field_simp; ring
  have hU : (U : ℝ) ≤ 2 * Real.sqrt x / R := Nat.floor_le (by positivity)
  have hMup (b : ℕ) (hb : b ∈ M) : (b : ℝ) < 2 * R := (Finset.mem_filter.mp hb).2.2
  have hM : (M.card : ℝ) ≤ 3 * R := by
    have hc : M.card ≤ ⌊2 * R⌋₊ + 1 := by
      simpa [M, cofactorTypeIIBlock] using (Finset.card_filter_le (Finset.range (⌊2 * R⌋₊ + 1))
        (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R))
    have hc' : (M.card : ℝ) ≤ (⌊2 * R⌋₊ : ℕ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)]
  have hfreq (r : ℕ) (hr : r ∈ Finset.Icc 1 D) (a b : ℕ) (hb : b ∈ M) (hab : a < b) : p r a b ≤ T := by
    apply (Nat.le_floor_iff (mul_nonneg (by positivity) hmin)).2
    have hDiff : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg b) (hMup b hb).le 2, sq_nonneg (a : ℝ)]
    have hrD : (r : ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.mp hr).2
    calc
      (p r a b : ℝ) = (r : ℝ) * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
        dsimp [p]
        push_cast [Nat.cast_sub hab.le]
        ring
      _ ≤ min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R) * (4 * R ^ 2) :=
        mul_le_mul (hrD.trans hDmin) hDiff
          (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab.le) 2)) hmin
      _ = _ := mul_comm _ _
  have hdif (r : ℕ) (hr : r ∈ Finset.Icc 1 D) (a b : ℕ) (hb : b ∈ M) (hab : a < b) :
      F r a b ≤ 7 * H ^ 2 * g (p r a b) := by
    have hp : 0 < p r a b := Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hr).1 (Nat.sub_pos_of_lt hab)) (by omega)
    have hpr : (p r a b : ℝ) ≤ T := by exact_mod_cast hfreq r hr a b hb hab
    have hUp : (U : ℝ) ≤ 4 * H / (p r a b : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hp)).2
      calc
        _ ≤ (2 * Real.sqrt x / R) * (2 * H * R / Real.sqrt x) :=
          mul_le_mul hU (hpr.trans hT) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have hpair := cofactor_typeII_pair_sum_le Q a b r U x H α hH hab.le
    unfold F
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans (hpair.trans ?_)
    exact mul_le_mul_of_nonneg_left (G_mono hUp _) (by positivity)
  have hdiag (r a : ℕ) : F r a a ≤ (U : ℝ) * H ^ 2 := by
    have hpoint (n : ℕ) : (f r n a * (starRingEnd ℂ) (f r n a)).re ≤ H ^ 2 := by
      obtain ⟨hw, _⟩ := cofactor_typeII_overlap_variation Q a r n 0 x H hH
      have hwa := hw 0
      simp only [Nat.add_zero] at hwa
      rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [f, cofactorTypeIIRowTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hwa.1,
        LeanLab.PNTPort.LargeSieve.norm_e] using hwa.2
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 U, H ^ 2 := Finset.sum_le_sum (fun n _ => hpoint n)
      _ = _ := by simp [nsmul_eq_mul, Nat.card_Icc]
  have hsym (r a b : ℕ) : F r a b = F r b a := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsplit (r : ℕ) : (∑ a ∈ M, ∑ b ∈ M, F r a b) =
      (∑ a ∈ M, F r a a) + 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), F r a b) := by
    have hd (a b : ℕ) : F r a b =
        (if a = b then F r a a else 0) + (if a < b then F r a b else 0) + (if b < a then F r b a else 0) := by
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, not_lt_of_ge h.le]
      · subst b
        simp
      · simp [h, h.ne.symm, not_lt_of_ge h.le, hsym r a b]
    have hSwap : (∑ a ∈ M, ∑ b ∈ M, if b < a then F r b a else 0) =
        ∑ a ∈ M, ∑ b ∈ M, if a < b then F r a b else 0 := Finset.sum_comm
    have he : (∑ a ∈ M, ∑ b ∈ M, F r a b) =
        ∑ a ∈ M, ∑ b ∈ M, ((if a = b then F r a a else 0) + (if a < b then F r a b else 0) +
          (if b < a then F r b a else 0)) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hd a b))
    rw [he]
    simp only [Finset.sum_filter, Finset.sum_add_distrib]
    rw [hSwap]
    have hDiag : (∑ a ∈ M, ∑ b ∈ M, if a = b then F r a a else 0) = ∑ a ∈ M, F r a a := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp [ha]
    rw [hDiag]
    ring
  have hrow (r : ℕ) : (∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) =
      ∑ a ∈ M, ∑ b ∈ M, F r a b := by
    have hpoint (n : ℕ) : ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2 =
        ∑ a ∈ M, ∑ b ∈ M, (f r n b * (starRingEnd ℂ) (f r n a)).re := by
      rw [cofactor_typeII_row_eq_sum, Complex.sq_norm]
      change Complex.normSq (∑ a ∈ M, f r n a) = _
      have hh := congrArg Complex.re (Complex.mul_conj (∑ a ∈ M, f r n a))
      simp only [Complex.ofReal_re] at hh
      rw [← hh]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have hper (r : ℕ) (hr : r ∈ Finset.Icc 1 D) :
      (∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤
        (M.card : ℝ) * ((U : ℝ) * H ^ 2) + 14 * H ^ 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), g (p r a b)) := by
    rw [hrow, hsplit]
    apply add_le_add
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun a _ => hdiag r a)
    · have he : (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), F r a b) ≤
          7 * H ^ 2 * (∑ a ∈ M, ∑ b ∈ M.filter (a < ·), g (p r a b)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b hb =>
          hdif r hr a b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2))
      exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hmass : (D : ℝ) * ((M.card : ℝ) * ((U : ℝ) * H ^ 2)) ≤ 3 * H ^ 3 / R := by
    calc
      _ ≤ (H / (2 * Real.sqrt x * R)) * (3 * R * ((2 * Real.sqrt x / R) * H ^ 2)) := by
        gcongr
      _ = _ := by field_simp
  have hc := cofactor_typeII_frequency_multiplicity M D T g (fun _ => G_nonneg (by positivity) _)
    (fun r hr a _ b hb hab => hfreq r hr a b hb hab)
  change (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 U, ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤ _
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ← Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  exact add_le_add hmass (mul_le_mul_of_nonneg_left hc (by positivity))

end LeanLab.KumchevLiu2007.BlockSplit628
