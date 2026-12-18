import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.T131PrincipalKernel1208
import LeanLab.BHP1997.T131PrimeLogMass1208

/-!
P0069 page 42. The exact normalized six prime count in logarithmic coordinates.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131SixPrimeCountKernel1208
open Classical MeasureTheory Set Decomp312c
open T131PrimeLogMass1208 T131PrincipalKernel1208
open scoped ENNReal
set_option quotPrecheck false

local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

local notation "sixCount(" D "," x "," k ")" =>
  (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => (k : ℕ).divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ))

/-- P0069 page 42. On the product of the logarithmic prime measures, the
normalized kernel integrates to the six prime count divided by x. -/
theorem sixPrime_count_eq_kernel (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) {x : ℝ} (hx : 3 ≤ x) :
    (∫ z, windowKernel D (Real.log x)
        (-Real.log (1 - referenceWidth x / x) / Real.log x) z
        ∂Measure.pi (fun _ : Fin 6 => logPrimeMeasure x)) =
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, sixCount(D, x, k)) / x := by
  classical
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by positivity
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hw : referenceWidth x < x := (referenceWidth_lt_half_x hx).trans (by linarith)
  have hl0 : 0 < x - referenceWidth x := by linarith
  let η := -Real.log (1 - referenceWidth x / x) / Real.log x
  let I := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  let P := (Finset.Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime
  let F := Fintype.piFinset (fun _ : Fin 6 => P)
  let a (n : Fin 6 → ℕ) (i : Fin 6) : ℝ := Real.log (n i : ℝ) / Real.log x
  let G (n : Fin 6 → ℕ) : Prop :=
    D (fun i : Fin 5 => a n i.castSucc) ∧ n 4 ≤ n 5 ∧ (∏ i, n i) ∈ I
  have hlogleft : 1 - η = Real.log (x - referenceWidth x) / Real.log x := by
    have he : x - referenceWidth x = x * (1 - referenceWidth x / x) := by field_simp
    have hpos : 0 < 1 - referenceWidth x / x := sub_pos.mpr ((div_lt_one hx0).mpr hw)
    rw [he, Real.log_mul hx0.ne' hpos.ne']
    dsimp [η]
    field_simp <;> ring
  have hpowpos : 0 < x ^ (1 / 10 : ℝ) := by positivity
  have hpoint (n : Fin 6 → ℕ) (hn : n ∈ F) :
      (∏ i, Real.log (n i : ℝ) / (n i : ℝ) / Real.log x) *
        windowKernel D (Real.log x) η (a n) = if G n then 1 / x else 0 := by
    have hn' : ∀ i, n i ∈ P := Fintype.mem_piFinset.mp hn
    have hp (i : Fin 6) : (n i).Prime := (Finset.mem_filter.mp (hn' i)).2
    have hp0 (i : Fin 6) : (0 : ℝ) < n i := by exact_mod_cast (hp i).pos
    have hB (i : Fin 6) : a n i ∈ Set.Icc (1 / 10) 1 := by
      obtain ⟨hi, hj⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hn' i)).1
      refine ⟨(le_div_iff₀ hL).mpr ?_, (div_le_one hL).mpr ?_⟩
      · rw [← Real.log_rpow hx0]
        exact Real.log_le_log hpowpos ((Nat.floor_lt hpowpos.le).mp hi).le
      · exact Real.log_le_log (hp0 i) ((Nat.le_floor_iff hx0.le).mp hj)
    have hnp : (0 : ℝ) < (∏ i, n i : ℕ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => (hp i).pos)
    have hlog : (∑ i, a n i) = Real.log ((∏ i, n i : ℕ) : ℝ) / Real.log x := by
      rw [Nat.cast_prod, Real.log_prod (fun i _ => (hp0 i).ne')]
      exact (Finset.sum_div _ _ _).symm
    have ho : a n 4 ≤ a n 5 ↔ n 4 ≤ n 5 := by
      change Real.log (n 4 : ℝ) / Real.log x ≤ Real.log (n 5 : ℝ) / Real.log x ↔ _
      rw [div_le_div_iff_of_pos_right hL, Real.log_le_log_iff (hp0 4) (hp0 5), Nat.cast_le]
    have hwmem : ((∀ i, (a n) i ∈ Set.Icc (1 / 10 : ℝ) 1) ∧
        D (fun j : Fin 5 => (a n) j.castSucc) ∧ (a n) 4 ≤ (a n) 5 ∧
        1 - η < ∑ i, (a n) i ∧ ∑ i, (a n) i ≤ 1) ↔ G n := by
      rw [hlogleft, hlog, ho, div_lt_div_iff_of_pos_right hL, div_le_one hL,
        Real.log_lt_log_iff hl0 hnp, Real.log_le_log_iff hnp hx0]
      rw [and_iff_right hB]
      simp only [G, I, Finset.mem_Ioc, Nat.floor_lt hl0.le, Nat.le_floor_iff hx0.le]
    have hm : a n ∈ {z : Fin 6 → ℝ | (∀ i, z i ∈ Set.Icc (1 / 10 : ℝ) 1) ∧
        D (fun j : Fin 5 => z j.castSucc) ∧ z 4 ≤ z 5 ∧
        1 - η < ∑ i, z i ∧ ∑ i, z i ≤ 1} ↔ G n := hwmem
    by_cases hg : G n
    · rw [ite_eq_left hg, windowKernel, Set.indicator_of_mem (hm.mpr hg)]
      have hE : Real.exp (Real.log x * ((∑ i, a n i) - 1)) =
          (∏ i, n i : ℝ) / x := by
        rw [hlog, ← Nat.cast_prod, show Real.log x *
            (Real.log ((∏ i, n i : ℕ) : ℝ) / Real.log x - 1) =
          Real.log ((∏ i, n i : ℕ) : ℝ) - Real.log x by field_simp <;> ring]
        rw [Real.exp_sub, Real.exp_log hnp, Real.exp_log hx0]
      rw [hE, show (∏ i, Real.log (n i : ℝ) / (n i : ℝ) / Real.log x) =
          (∏ i, a n i) / ∏ i, (n i : ℝ) by
        simp only [a, ← Finset.prod_div_distrib, div_right_comm]]
      have ha0 : (∏ i, a n i) ≠ 0 :=
        (Finset.prod_pos (fun i _ => lt_of_lt_of_le (by norm_num) (hB i).1)).ne'
      have hp0' : (∏ i, (n i : ℝ)) ≠ 0 := by
        rw [← Nat.cast_prod]
        exact hnp.ne'
      field_simp
    · rw [ite_eq_right hg, windowKernel, Set.indicator_of_notMem (fun hw => hg (hm.mp hw)), mul_zero]
  rw [show (∫ z, windowKernel D (Real.log x) η z ∂Measure.pi (fun _ : Fin 6 => logPrimeMeasure x)) =
      ∑ n ∈ F, (∏ i, Real.log (n i : ℝ) / (n i : ℝ) / Real.log x) *
        windowKernel D (Real.log x) η (a n) from
    T131PrimeMeasure1208.integral_pi_finset_atoms P (fun p => Real.log (p : ℝ) / Real.log x)
      (fun p => Real.log (p : ℝ) / (p : ℝ) / Real.log x)
      (fun p _ => div_nonneg (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) hL.le) _]
  rw [Finset.sum_congr rfl hpoint, ← Finset.sum_filter, Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun n _ => ⟨∏ i, n i, n⟩) (fun kn _ => kn.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn, hd, h45, hI⟩ := Finset.mem_filter.mp hn
    have hp (i : Fin 6) : (n i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hn i)).2
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
    refine ⟨hI, fun i => ⟨Finset.dvd_prod_of_mem n (Finset.mem_univ i), ?_⟩, trivial, hd, hp, h45⟩
    exact (Finset.prod_pos (fun j _ => (hp j).pos)).ne'
  · rintro ⟨k, n⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors] at hk
    obtain ⟨hI, hdvd, hprod, hd, hp, h45⟩ := hk
    have hr := (region42_bounds (hD _ hd)).1
    have horder : a n 4 ≤ a n 5 := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (hp 4).pos) (by exact_mod_cast h45)) hL.le
    have hlow (i : Fin 6) : 1 / 10 < a n i := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (hr j).1
      · exact ((hr 4).1).trans_le horder
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hd, h45, hprod ▸ hI⟩
    have hl := (lt_div_iff₀ hL).mp (hlow i)
    rw [← Real.log_rpow hx0] at hl
    have hi := (Real.log_lt_log_iff hpowpos (by exact_mod_cast (hp i).pos)).mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hpowpos.le).mpr hi,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hdvd i).2) (hdvd i).1).trans (Finset.mem_Ioc.mp hI).2⟩,
      hp i⟩
  · intro n _
    rfl
  · rintro ⟨k, n⟩ hk
    obtain ⟨_, h⟩ := Finset.mem_sigma.mp hk
    have hn := (Finset.mem_filter.mp h).2.1
    rw [hn]

end LeanLab.BHP1997.T131SixPrimeCountKernel1208
