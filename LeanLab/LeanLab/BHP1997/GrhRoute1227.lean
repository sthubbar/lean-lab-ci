/-
A second route to BHP1997 Theorem 1 from Dirichlet GRH.
Sources: Kaczorowski, Perelli and Pintz 1993, its 1995 corrigendum,
and Languasco and Perelli 1996 Section 5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.Thm2Sing
import LeanLab.DERZ1997.Statements
import LeanLab.ExceptionalSet.PrimePowers385
import LeanLab.ExceptionalSet.Counting385
import LeanLab.PNTPort.Gallagher.Basic

namespace LeanLab.BHP1997.GrhRoute1227

open ArithmeticFunction Classical Filter Finset MeasureTheory
open LeanLab.ExceptionalSet.BG2026
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

private def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private def principal {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then 1 else 0

private def smoothedWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (X h t : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)

private def smoothedFourierError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X η : ℝ) : ℂ :=
  (∑' n : ℕ, (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
    (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) -
      principal χ / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))

private def evenWindow (X H : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter Even

private def correctedError (X : ℝ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) / X) * (r2 m - (m : ℝ) * Thm2.sing (m / 2)) + F m

private lemma phase_zero_r8f3w : phase 0 = 1 := by
  simp [phase]

private lemma phase_add_r8f3w (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_neg_r8f3w (x : ℝ) : phase (-x) = (starRingEnd ℂ) (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma norm_phase_r8f3w (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

private lemma phase_int_r8f3w (n : ℤ) : phase (n : ℝ) = 1 := by
  unfold phase
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma conj_phase_neg_r8f3w (x : ℝ) :
    (starRingEnd ℂ) (phase (-x)) = phase x := by
  rw [phase_neg_r8f3w, starRingEnd_self_apply]

private lemma phase_neg_neg_r8f3w (x : ℝ) :
    phase (-(-x)) = phase x := by ring_nf

private lemma norm_phase_sub_r8f3w (x y : ℝ) :
    ‖phase (x - y)‖ = 1 := norm_phase_r8f3w _

private lemma continuous_phase_r8f3w : Continuous phase := by
  unfold phase
  fun_prop

private lemma phase_eq_e_r8f3w (x : ℝ) : phase x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold phase LeanLab.PNTPort.LargeSieve.e
  congr 1
  push_cast
  ring

private lemma round_mem_Icc_of_abs_le_one_r8f3w {x : ℝ} (hx : |x| ≤ 1) :
    round x ∈ Finset.Icc (-1 : ℤ) 1 := by
  have h := abs_le.mp hx
  have hnear := abs_le.mp (abs_sub_round x)
  have h1R : -(3 / 2 : ℝ) ≤ (round x : ℝ) := by linarith only [h.1, hnear.2]
  have h2R : (round x : ℝ) ≤ 3 / 2 := by linarith only [h.2, hnear.1]
  have h1 : (-1 : ℤ) ≤ round x := by
    by_contra hlt
    have hle : round x ≤ -2 := by omega
    have hleR : (round x : ℝ) ≤ -2 := by exact_mod_cast hle
    linarith only [h1R, hleR]
  have h2 : round x ≤ (1 : ℤ) := by
    by_contra hlt
    have hge : (2 : ℤ) ≤ round x := by omega
    have hgeR : (2 : ℝ) ≤ (round x : ℝ) := by exact_mod_cast hge
    linarith only [h2R, hgeR]
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

private lemma phase_fejer_grid_r8f3w (L : ℕ) (hL : 0 < L) (d : ℝ) (hd : |d| ≤ 1) :
    ∃ j ∈ Finset.Icc (-2 : ℤ) 2, ∃ k ∈ Finset.Icc (-(L : ℤ) - 2) ((L : ℤ) + 2),
      d ∈ Set.Ioc ((j : ℝ) + (k : ℝ) / (L : ℝ))
        ((j : ℝ) + ((k : ℝ) + 1) / L) ∧
      ‖∑ n ∈ Finset.range (2 * L), phase ((n : ℝ) * d)‖ ^ 2 ≤
        4 * (L : ℝ) ^ 2 * (1 / |(k : ℝ) + 1 / 2| ^ 2) := by
  let j : ℤ := round d
  let t : ℝ := (L : ℝ) * (d - j)
  let k : ℤ := ⌈t⌉ - 1
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnear : |d - (j : ℝ)| ≤ 1 / 2 := abs_sub_round d
  have ht : |t| ≤ (L : ℝ) / 2 := by
    change |(L : ℝ) * (d - (j : ℝ))| ≤ _
    rw [abs_mul, abs_of_pos hLR, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hnear hLR.le
  have hj : j ∈ Finset.Icc (-2 : ℤ) 2 := by
    have hd' := abs_le.mp hd
    have hnear' := abs_le.mp hnear
    have h₁ : (-2 : ℝ) ≤ j := by linarith only [hd'.1, hnear'.2]
    have h₂ : (j : ℝ) ≤ 2 := by linarith only [hd'.2, hnear'.1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have htk : (k : ℝ) < t := by
    change ((⌈t⌉ - 1 : ℤ) : ℝ) < t
    exact Int.lt_ceil.mp (show ⌈t⌉ - 1 < ⌈t⌉ by omega)
  have hkt : t ≤ (k : ℝ) + 1 := by
    have h := Int.le_ceil t
    change t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1
    push_cast
    linarith only [h]
  have hk : k ∈ Finset.Icc (-(L : ℤ) - 2) ((L : ℤ) + 2) := by
    have h₁ : -(L : ℝ) - 2 ≤ k := by linarith only [(abs_le.mp ht).1, hkt, hLR]
    have h₂ : (k : ℝ) ≤ L + 2 := by linarith only [(abs_le.mp ht).2, htk, hLR]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  refine ⟨j, hj, k, hk, ⟨?_, ?_⟩, ?_⟩
  · have h := (div_lt_iff₀ hLR).mpr (by simpa only [t, mul_comm] using htk :
        (k : ℝ) < (d - (j : ℝ)) * L)
    linarith only [h]
  · have h := (le_div_iff₀ hLR).mpr (by simpa only [t, mul_comm] using hkt :
        (d - (j : ℝ)) * L ≤ (k : ℝ) + 1)
    linarith only [h]
  let g := ‖∑ n ∈ Finset.range (2 * L), phase ((n : ℝ) * d)‖
  let w : ℝ := |(k : ℝ) + 1 / 2|
  have hw : 0 < w := by
    apply abs_pos.mpr
    intro h
    have he : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h]
    have he' : 2 * k + 1 = 0 := by exact_mod_cast he
    omega
  have hwt : w ≤ (L : ℝ) * |d - (j : ℝ)| + 1 / 2 := by
    have habs : |(k : ℝ) + 1 / 2 - t| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hkt], by linarith only [htk]⟩
    have ht' : |t| = (L : ℝ) * |d - (j : ℝ)| := by
      change |(L : ℝ) * (d - (j : ℝ))| = _
      rw [abs_mul, abs_of_pos hLR]
    calc
      w = |t + ((k : ℝ) + 1 / 2 - t)| := by
        change |(k : ℝ) + 1 / 2| = _
        congr 1
        ring
      _ ≤ |t| + |(k : ℝ) + 1 / 2 - t| := abs_add_le _ _
      _ ≤ _ := add_le_add ht'.le habs
  have hgn : 0 ≤ g := norm_nonneg _
  have htriv : g ≤ 2 * (L : ℝ) := by
    calc
      g ≤ ∑ n ∈ Finset.range (2 * L), ‖phase ((n : ℝ) * d)‖ := norm_sum_le _ _
      _ = _ := by simp [norm_phase_r8f3w]
  have hgeom (h : 0 < |d - (j : ℝ)|) : g ≤ 1 / (2 * |d - (j : ℝ)|) := by
    have hperp (x : ℝ) : phase x = LeanLab.PNTPort.LargeSieve.e x := by
      rw [phase_eq_e_r8f3w]
    simp only [g, hperp]
    exact LeanLab.PNTPort.LargeSieve.norm_geom_le (2 * L) h
  have hprod : g * w ≤ 2 * (L : ℝ) := by
    by_cases hc : (L : ℝ) * |d - (j : ℝ)| ≤ 1 / 2
    · have hw1 : w ≤ 1 := by linarith only [hwt, hc]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hw1 hgn).trans
        (show g * 1 ≤ 2 * (L : ℝ) by simpa using htriv)
    · have hac : 0 < |d - (j : ℝ)| := by
        refine lt_of_le_of_ne (abs_nonneg _) ?_
        intro he
        apply hc
        rw [← he, mul_zero]
        norm_num
      have hw2 : w ≤ (2 * (L : ℝ)) * |d - (j : ℝ)| := by
        linarith only [hwt, lt_of_not_ge hc]
      have hden : (0 : ℝ) < 2 * |d - (j : ℝ)| := by positivity
      calc
        g * w ≤ (1 / (2 * |d - (j : ℝ)|)) * ((2 * (L : ℝ)) * |d - (j : ℝ)|) :=
          mul_le_mul (hgeom hac) hw2 hw.le (by positivity)
        _ = (L : ℝ) := by field_simp
        _ ≤ 2 * (L : ℝ) := by linarith only [hLR]
  have hsq := pow_le_pow_left₀ hgn ((le_div_iff₀ hw).mpr hprod) 2
  change g ^ 2 ≤ 4 * (L : ℝ) ^ 2 * (1 / w ^ 2)
  convert hsq using 1
  rw [div_pow]
  ring

private lemma phase_scaled_grid_r8f3w (L : ℕ) (hL : 0 < L) (d : ℝ) (hd : |d| ≤ 1) :
    ∃ j ∈ Finset.Icc (-4 : ℤ) 4, ∃ k ∈ Finset.Icc (-(L : ℤ) - 2) ((L : ℤ) + 2),
      d ∈ Set.Ioc ((j : ℝ) / 2 + (k : ℝ) / (2 * (L : ℝ)))
        ((j : ℝ) / 2 + ((k : ℝ) + 1) / (2 * L)) ∧
      ‖∑ n ∈ Finset.range (2 * L), phase (((2 * n : ℕ) : ℝ) * d)‖ ^ 2 ≤
        4 * (L : ℝ) ^ 2 * (1 / |(k : ℝ) + 1 / 2| ^ 2) := by
  let n0 : ℤ := round d
  let u : ℝ := d - n0
  have hu : |u| ≤ 1 / 2 := abs_sub_round d
  let v : ℝ := 2 * u
  have hv : |v| ≤ 1 := by
    change |2 * u| ≤ 1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hu]
  obtain ⟨j0, hj0, k, hk, hmem, hbound⟩ :=
    phase_fejer_grid_r8f3w L hL v hv
  let j : ℤ := 2 * n0 + j0
  have hj : j ∈ Finset.Icc (-4 : ℤ) 4 := by
    have hn0 := Finset.mem_Icc.mp (round_mem_Icc_of_abs_le_one_r8f3w hd)
    have hj0' := Finset.mem_Icc.mp hj0
    have h1 : (-4 : ℤ) ≤ j := by
      change (-4 : ℤ) ≤ 2 * n0 + j0
      omega
    have h2 : j ≤ (4 : ℤ) := by
      change 2 * n0 + j0 ≤ (4 : ℤ)
      omega
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  refine ⟨j, hj, k, hk, ?_, ?_⟩
  · have hv' : v ∈ Set.Ioc ((j0 : ℝ) + (k : ℝ) / (L : ℝ))
        ((j0 : ℝ) + ((k : ℝ) + 1) / L) := hmem
    have : d = (n0 : ℝ) + v / 2 := by
      change d = (n0 : ℝ) + (2 * (d - n0)) / 2
      ring
    constructor
    · have h := hv'.1
      rw [this]
      have hcalc : (n0 : ℝ) + v / 2 >
          (j : ℝ) / 2 + (k : ℝ) / (2 * (L : ℝ)) := by
        have h2 : v / 2 > ((j0 : ℝ) + (k : ℝ) / (L : ℝ)) / 2 := by linarith
        have hjval : (j : ℝ) = 2 * (n0 : ℝ) + (j0 : ℝ) := by
          change ((2 * n0 + j0 : ℤ) : ℝ) = _
          push_cast
          ring
        rw [hjval]
        have hkcalc : (k : ℝ) / (2 * (L : ℝ)) = ((k : ℝ) / (L : ℝ)) / 2 := by
          field_simp
        rw [hkcalc]
        linarith
      exact hcalc
    · have h := hv'.2
      rw [this]
      have hcalc : (n0 : ℝ) + v / 2 ≤
          (j : ℝ) / 2 + ((k : ℝ) + 1) / (2 * (L : ℝ)) := by
        have h2 : v / 2 ≤ ((j0 : ℝ) + ((k : ℝ) + 1) / (L : ℝ)) / 2 := by linarith
        have hjval : (j : ℝ) = 2 * (n0 : ℝ) + (j0 : ℝ) := by
          change ((2 * n0 + j0 : ℤ) : ℝ) = _
          push_cast
          ring
        rw [hjval]
        have hkcalc : ((k : ℝ) + 1) / (2 * (L : ℝ)) =
            (((k : ℝ) + 1) / (L : ℝ)) / 2 := by
          field_simp
        rw [hkcalc]
        linarith
      exact hcalc
  · have hphase : ∀ n ∈ Finset.range (2 * L),
        phase (((2 * n : ℕ) : ℝ) * d) = phase ((n : ℝ) * v) := by
      intro n hn
      have hd_eq : d = (n0 : ℝ) + v / 2 := by
        change d = (n0 : ℝ) + (2 * (d - n0)) / 2
        ring
      rw [hd_eq]
      have harg : (((2 * n : ℕ) : ℝ) * ((n0 : ℝ) + v / 2)) =
          (n : ℝ) * v + ((2 * n * n0 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [harg, phase_add_r8f3w, phase_int_r8f3w, mul_one]
    rw [Finset.sum_congr rfl hphase]
    exact hbound


private lemma phase_pair_kernel_r8f3w (L M0 : ℕ) (d : ℝ) :
    ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
      phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) * d)‖ =
      ‖∑ n ∈ Finset.range (2 * L), phase (((2 * n : ℕ) : ℝ) * d)‖ ^ 2 := by
  classical
  let I : ℂ := ∑ n ∈ Finset.range (2 * L), phase (((2 * n : ℕ) : ℝ) * d)
  let A : ℂ := phase ((-(2 * (M0 : ℝ))) * d)
  have hterm (i j : ℕ) :
      phase (((-(2 * (M0 : ℤ) + 2 * (i : ℤ) - 2 * (j : ℤ)) : ℤ) : ℝ) * d) =
        A * (starRingEnd ℂ) (phase (((2 * i : ℕ) : ℝ) * d)) *
          phase (((2 * j : ℕ) : ℝ) * d) := by
    have harg : (((-(2 * (M0 : ℤ) + 2 * (i : ℤ) - 2 * (j : ℤ)) : ℤ) : ℝ) * d) =
        (-(2 * (M0 : ℝ))) * d + (-(((2 * i : ℕ) : ℝ) * d)) +
          (((2 * j : ℕ) : ℝ) * d) := by
      push_cast
      ring
    rw [harg, phase_add_r8f3w, phase_add_r8f3w, phase_neg_r8f3w]
  have hsum :
      (∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) * d)) =
        A * (starRingEnd ℂ) I * I := by
    rw [Finset.sum_product]
    have h1 : (∑ i ∈ Finset.range (2 * L), ∑ j ∈ Finset.range (2 * L),
        phase (((-(2 * (M0 : ℤ) + 2 * (i : ℤ) - 2 * (j : ℤ)) : ℤ) : ℝ) * d)) =
        ∑ i ∈ Finset.range (2 * L), ∑ j ∈ Finset.range (2 * L),
          A * (starRingEnd ℂ) (phase (((2 * i : ℕ) : ℝ) * d)) *
            phase (((2 * j : ℕ) : ℝ) * d) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm i j
    rw [h1]
    have h2 : (∑ i ∈ Finset.range (2 * L), ∑ j ∈ Finset.range (2 * L),
        A * (starRingEnd ℂ) (phase (((2 * i : ℕ) : ℝ) * d)) *
          phase (((2 * j : ℕ) : ℝ) * d)) =
        ∑ i ∈ Finset.range (2 * L),
          (A * (starRingEnd ℂ) (phase (((2 * i : ℕ) : ℝ) * d))) *
            (∑ j ∈ Finset.range (2 * L), phase (((2 * j : ℕ) : ℝ) * d)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [h2]
    rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    have hconjI : (∑ i ∈ Finset.range (2 * L),
        (starRingEnd ℂ) (phase (((2 * i : ℕ) : ℝ) * d))) =
        (starRingEnd ℂ) I := by
      dsimp only [I]
      exact (map_sum (starRingEnd ℂ)
        (fun n : ℕ => phase (((2 * n : ℕ) : ℝ) * d))
        (Finset.range (2 * L))).symm
    rw [hconjI]
  rw [hsum]
  have hmul : (starRingEnd ℂ) I * I = ((‖I‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc A ((starRingEnd ℂ) I) I, hmul]
  have hA : ‖A‖ = 1 := norm_phase_r8f3w _
  rw [norm_mul, hA, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

private lemma norm_sum_phase_eq_neg_r8f3w {ι : Type*} [DecidableEq ι]
    (v : Finset ι) (q : ι → ℤ) (d : ℝ) :
    ‖∑ i ∈ v, phase (((q i : ℤ) : ℝ) * d)‖ =
      ‖∑ i ∈ v, phase (((((-q i : ℤ) : ℤ) : ℝ) * d))‖ := by
  have hconj : (∑ i ∈ v, phase (((((-q i : ℤ) : ℤ) : ℝ) * d))) =
      (starRingEnd ℂ) (∑ i ∈ v, phase (((q i : ℤ) : ℝ) * d)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have harg : (((((-q i : ℤ) : ℤ) : ℝ) * d)) = -(((q i : ℤ) : ℝ) * d) := by
      push_cast
      ring
    rw [harg, phase_neg_r8f3w]
  rw [hconj, RCLike.norm_conj]

private lemma periodic_integrableOn_Ioc_r8f3w {f : ℝ → ℂ} (hper : Function.Periodic f 1)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1)) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn f (Set.Ioc a b) := by
  have hInt0 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hper.intervalIntegrable₀ (by norm_num : (1 : ℝ) ≠ 0) hInt0 a b)

private lemma interval_norm_le_of_local_r8f3w {f : ℝ → ℂ}
    (hper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    {H M a b : ℝ} (ha : 0 < H) (hab : a ≤ b)
    (hwin : ∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M)
    (hlen : b - a ≤ 2 / H) :
    (∫ t in a..b, ‖f t‖) ≤ M := by
  let c : ℝ := (a + b) / 2
  have hca : c - 1 / H ≤ a := by
    have h1 : b - a ≤ 2 / H := hlen
    have h2 : (b - a) / 2 ≤ 1 / H := by
      calc
        (b - a) / 2 ≤ (2 / H) / 2 :=
          div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)
        _ = 1 / H := by field_simp
    dsimp [c]
    linarith
  have hbd : b ≤ c + 1 / H := by
    have h2 : (b - a) / 2 ≤ 1 / H := by
      calc
        (b - a) / 2 ≤ (2 / H) / 2 :=
          div_le_div_of_nonneg_right hlen (by norm_num : (0 : ℝ) ≤ 2)
        _ = 1 / H := by field_simp
    dsimp [c]
    linarith
  have hcd : c - 1 / H ≤ c + 1 / H := by
    have : (0 : ℝ) < 1 / H := by positivity
    linarith
  have hfiBase : IntegrableOn f (Set.Ioc (c - 1 / H) (c + 1 / H)) :=
    periodic_integrableOn_Ioc_r8f3w hper hf hcd
  have hfi : IntervalIntegrable (fun t : ℝ => ‖f t‖) volume (c - 1 / H) (c + 1 / H) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hfiBase.norm
  have hle := intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall fun t : ℝ => norm_nonneg (f t)) hfi
  exact hle.trans (hwin c)

private lemma phase_weighted_window_le_r8f3w
    (L : ℕ) (hL : 0 < L) (H M : ℝ) (hH : 2 ≤ H) (hM : 0 ≤ M)
    (M0 : ℕ)
    (f : ℝ → ℂ) (hper : Function.Periodic f 1)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hwin : ∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M)
    (hLH : H ≤ 4 * (L : ℝ)) (ξ : ℝ) (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ α in Set.Ioc (0 : ℝ) 1,
      ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖) ≤
      (36 * (∑' k : ℤ, 1 / |(k : ℝ) + 1 / 2| ^ 2)) * (L : ℝ) ^ 2 * M := by
  classical
  let s : Set ℝ := Set.Ioc (0 : ℝ) 1
  let Jset : Finset ℤ := Finset.Icc (-4 : ℤ) 4
  let Kset : Finset ℤ := Finset.Icc (-(L : ℤ) - 2) ((L : ℤ) + 2)
  let w : ℤ → ℝ := fun k => 1 / |(k : ℝ) + 1 / 2| ^ 2
  let W : ℝ := ∑' k : ℤ, w k
  have hws : Summable w := by
    simpa only [w, Real.rpow_two] using
      (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hw0 (k : ℤ) : 0 ≤ w k := by dsimp [w]; positivity
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let Lr : ℝ := (L : ℝ)
  have hLr : 0 < Lr := by dsimp [Lr]; exact_mod_cast hL
  let B : ℤ → ℤ → Set ℝ := fun j k =>
    Set.Ioc (ξ + (j : ℝ) / 2 + (k : ℝ) / (2 * Lr))
      (ξ + (j : ℝ) / 2 + ((k : ℝ) + 1) / (2 * Lr))
  let Hfun : ℤ × ℤ → ℝ → ℝ := fun p α =>
    (4 * Lr ^ 2 * w p.2) * ((B p.1 p.2).indicator (fun β => ‖f β‖) α)
  have hB_le (j k : ℤ) : ξ + (j : ℝ) / 2 + (k : ℝ) / (2 * Lr) ≤
      ξ + (j : ℝ) / 2 + ((k : ℝ) + 1) / (2 * Lr) := by
    have h : (k : ℝ) / (2 * Lr) ≤ ((k : ℝ) + 1) / (2 * Lr) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    linarith
  have hB_length (j k : ℤ) :
      (ξ + (j : ℝ) / 2 + ((k : ℝ) + 1) / (2 * Lr)) -
        (ξ + (j : ℝ) / 2 + (k : ℝ) / (2 * Lr)) = 1 / (2 * Lr) := by
    field_simp
    ring
  have hB_mass (j k : ℤ) : (∫ α in B j k, ‖f α‖) ≤ M := by
    dsimp [B]
    rw [← intervalIntegral.integral_of_le (hB_le j k)]
    apply interval_norm_le_of_local_r8f3w hper hf (H := H) (M := M)
      (by linarith) (hB_le j k) hwin
    rw [hB_length j k]
    have h2L : (0 : ℝ) < 2 * Lr := by positivity
    rw [div_le_div_iff₀ h2L (by positivity : (0 : ℝ) < H)]
    have hHpos : (0 : ℝ) < H := by linarith
    nlinarith only [hLH, hLr, hHpos]
  have hH_nonneg (p : ℤ × ℤ) (α : ℝ) : 0 ≤ Hfun p α := by
    dsimp [Hfun]
    apply mul_nonneg (by positivity)
    exact Set.indicator_nonneg (fun y _ => norm_nonneg (f y)) α
  have hHint : ∀ p : ℤ × ℤ, IntegrableOn (Hfun p) s := by
    intro p
    have hBint : IntegrableOn (fun β => ‖f β‖) (B p.1 p.2) := by
      exact periodic_integrableOn_Ioc_r8f3w hper hf (hB_le p.1 p.2) |> fun h => h.norm
    have hind_global : Integrable ((B p.1 p.2).indicator (fun β => ‖f β‖)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hBint
    have hrest : Integrable ((B p.1 p.2).indicator (fun β => ‖f β‖))
        (volume.restrict s) := hind_global.integrableOn
    dsimp [Hfun]
    exact hrest.const_mul (4 * Lr ^ 2 * w p.2)
  have hKfunc : Continuous (fun α : ℝ =>
      ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖) := by
    apply Continuous.norm
    apply continuous_finsetSum
    intro p hp
    exact continuous_phase_r8f3w.comp (by fun_prop : Continuous fun α : ℝ =>
      (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) * (α - ξ)))
  have hKbound (α : ℝ) :
      ‖‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖‖ ≤ 4 * Lr ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc
      ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
          phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
            (α - ξ))‖
          ≤ ∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
              ‖phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
                (α - ξ))‖ := norm_sum_le _ _
      _ = (((Finset.range (2 * L)) ×ˢ (Finset.range (2 * L))).card : ℝ) := by
        simp [norm_phase_r8f3w]
      _ = 4 * Lr ^ 2 := by
        rw [Finset.card_product, Finset.card_range]
        dsimp [Lr]
        push_cast
        ring
  have hfs : IntegrableOn f s :=
    periodic_integrableOn_Ioc_r8f3w hper hf (by norm_num : (0 : ℝ) ≤ 1)
  have hg_int : IntegrableOn (fun α : ℝ =>
      ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖) s := by
    exact (hfs.norm).mul_bdd hKfunc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => hKbound α)
  have hgrid_point : ∀ α ∈ s,
      ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖ ≤ ∑ p ∈ Jset ×ˢ Kset, Hfun p α := by
    intro α hα
    have hξ' := Set.mem_Ioc.mp hξ
    have hα' := Set.mem_Ioc.mp hα
    have hdabs : |α - ξ| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hα'.1, hξ'.2], by linarith only [hα'.2, hξ'.1]⟩
    obtain ⟨j, hj, k, hk, hmem, hbound⟩ :=
      phase_scaled_grid_r8f3w L hL (α - ξ) hdabs
    have hmemB : α ∈ B j k := by
      have h1 := hmem.1
      have h2 := hmem.2
      dsimp [B, Lr]
      constructor <;> linarith only [h1, h2]
    have hKern : ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖ =
        ‖∑ n ∈ Finset.range (2 * L),
          phase (((2 * n : ℕ) : ℝ) * (α - ξ))‖ ^ 2 :=
      phase_pair_kernel_r8f3w L M0 (α - ξ)
    calc
      ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
          phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
            (α - ξ))‖
          = ‖f α‖ * ‖∑ n ∈ Finset.range (2 * L),
              phase (((2 * n : ℕ) : ℝ) * (α - ξ))‖ ^ 2 := by rw [hKern]
      _ ≤ ‖f α‖ * (4 * Lr ^ 2 * w k) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hb := hbound
        dsimp [w, Lr]
        simpa [mul_assoc] using hb
      _ = Hfun (j, k) α := by
        dsimp [Hfun]
        rw [Set.indicator_of_mem hmemB (fun β => ‖f β‖)]
        ring
      _ ≤ ∑ p ∈ Jset ×ˢ Kset, Hfun p α :=
        Finset.single_le_sum (fun p hp => hH_nonneg p α)
          (Finset.mem_product.mpr ⟨hj, hk⟩)
  have hsum_int : Integrable (fun α : ℝ => ∑ p ∈ Jset ×ˢ Kset, Hfun p α)
      (volume.restrict s) :=
    integrable_finsetSum _ fun p hp => hHint p
  have hmono :
      (∫ α in s, ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖) ≤
      ∫ α in s, ∑ p ∈ Jset ×ˢ Kset, Hfun p α := by
    apply setIntegral_mono_on hg_int hsum_int measurableSet_Ioc
    intro α hα
    exact hgrid_point α hα
  have hsum_eval :
      (∫ α in s, ∑ p ∈ Jset ×ˢ Kset, Hfun p α) =
        ∑ p ∈ Jset ×ˢ Kset, ∫ α in s, Hfun p α := by
    exact integral_finsetSum _ fun p hp => hHint p
  have hHterm (p : ℤ × ℤ) :
      (∫ α in s, Hfun p α) ≤ (4 * Lr ^ 2 * w p.2) * M := by
    have hconst : (∫ α in s, Hfun p α) =
        (4 * Lr ^ 2 * w p.2) *
          (∫ α in s, (B p.1 p.2).indicator (fun β => ‖f β‖) α) := by
      dsimp [Hfun]
      rw [integral_const_mul]
    rw [hconst]
    have hind_eq : (∫ α in s, (B p.1 p.2).indicator (fun β => ‖f β‖) α) =
        ∫ α in s ∩ B p.1 p.2, ‖f α‖ := by
      rw [setIntegral_indicator measurableSet_Ioc]
    rw [hind_eq]
    have hBmeas : MeasurableSet (B p.1 p.2) := measurableSet_Ioc
    have hBint : IntegrableOn (fun β => ‖f β‖) (B p.1 p.2) :=
      (periodic_integrableOn_Ioc_r8f3w hper hf (hB_le p.1 p.2)).norm
    have hsub : s ∩ B p.1 p.2 ⊆ B p.1 p.2 := Set.inter_subset_right
    have hle1 : (∫ α in s ∩ B p.1 p.2, ‖f α‖) ≤ ∫ α in B p.1 p.2, ‖f α‖ :=
      setIntegral_mono_set hBint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun x hx => hsub hx)
    have hle2 : (∫ α in B p.1 p.2, ‖f α‖) ≤ M := hB_mass p.1 p.2
    exact mul_le_mul_of_nonneg_left (hle1.trans hle2)
      (by positivity)
  calc
    (∫ α in Set.Ioc (0 : ℝ) 1,
      ‖f α‖ * ‖∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        phase (((-(2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) : ℤ) : ℝ) *
          (α - ξ))‖)
        ≤ ∫ α in s, ∑ p ∈ Jset ×ˢ Kset, Hfun p α := hmono
    _ = ∑ p ∈ Jset ×ˢ Kset, ∫ α in s, Hfun p α := hsum_eval
    _ ≤ ∑ p ∈ Jset ×ˢ Kset, (4 * Lr ^ 2 * w p.2) * M :=
      Finset.sum_le_sum fun p hp => hHterm p
    _ = 36 * Lr ^ 2 * M * (∑ k ∈ Kset, w k) := by
      rw [Finset.sum_product]
      have hinner (j : ℤ) :
          (∑ k ∈ Kset, (4 * Lr ^ 2 * w k) * M) =
            4 * Lr ^ 2 * M * ∑ k ∈ Kset, w k := by
        calc
          (∑ k ∈ Kset, (4 * Lr ^ 2 * w k) * M) =
              ∑ k ∈ Kset, (4 * Lr ^ 2 * M) * w k := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
          _ = 4 * Lr ^ 2 * M * ∑ k ∈ Kset, w k := by
            rw [Finset.mul_sum]
      have hcong := Finset.sum_congr rfl (fun j (hj : j ∈ Jset) => hinner j)
      rw [hcong]
      have hcardJ : Jset.card = 9 := by
        dsimp [Jset]
        decide
      rw [Finset.sum_const, hcardJ, nsmul_eq_mul]
      norm_num
      ring
    _ ≤ 36 * Lr ^ 2 * M * W := by
      have hsumK : (∑ k ∈ Kset, w k) ≤ W := hws.sum_le_tsum Kset (fun k _ => hw0 k)
      have hcoef : 0 ≤ 36 * Lr ^ 2 * M := by positivity
      exact mul_le_mul_of_nonneg_left hsumK hcoef
    _ = (36 * (∑' k : ℤ, 1 / |(k : ℝ) + 1 / 2| ^ 2)) * (L : ℝ) ^ 2 * M := by
      dsimp [W, w, Lr]
      ring

private lemma phase_duplication_sum_r8f3w (L : ℕ) (hL : 0 < L) (V : Finset ℕ)
    (hVne : V.Nonempty)
    (hVlt : ∀ k ∈ V, k - V.min' hVne < L)
    (f : ℝ → ℂ) :
    (L : ℝ) * (∑ k ∈ V, ‖∫ α in Set.Ioc (0 : ℝ) 1,
      f α * phase (-((((2 * k : ℕ) : ℝ)) * α))‖ ^ 2) ≤
    ∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
      ‖∫ α in Set.Ioc (0 : ℝ) 1,
        f α * phase (-((((2 * (V.min' hVne : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ) : ℤ) : ℝ)) * α))‖ ^ 2 := by
  classical
  let M0 : ℕ := V.min' hVne
  let emb : ℕ × ℕ → ℕ × ℕ := fun kj => (kj.2 + (kj.1 - M0), kj.2)
  let qfreq : ℕ × ℕ → ℤ := fun p => 2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)
  let coef : ℤ → ℂ := fun n =>
    ∫ α in Set.Ioc (0 : ℝ) 1, f α * phase (-((n : ℝ) * α))
  have hcoef2 (k : ℕ) : coef (2 * (k : ℤ)) =
      ∫ α in Set.Ioc (0 : ℝ) 1,
        f α * phase (-((((2 * k : ℕ) : ℝ)) * α)) := by
    dsimp only [coef]
    apply integral_congr_ae
    filter_upwards with α
    have hcast : (((2 * (k : ℤ) : ℤ) : ℝ)) = ((2 * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
  have hcoefq (p : ℕ × ℕ) : coef (qfreq p) =
      ∫ α in Set.Ioc (0 : ℝ) 1,
        f α * phase (-((((2 * (V.min' hVne : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ) : ℤ) : ℝ)) * α)) := by
    dsimp [coef, qfreq, M0]
  have hinj : Set.InjOn emb ↑(V ×ˢ Finset.range L) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_product] at ha hb
    have ha1 : a.2 + (a.1 - M0) = b.2 + (b.1 - M0) ∧ a.2 = b.2 := by
      injection hab with h1 h2
      exact ⟨h1, h2⟩
    have ha2 : a.2 = b.2 := ha1.2
    have ha3 : a.1 - M0 = b.1 - M0 := by omega
    have hale : M0 ≤ a.1 := Finset.min'_le V a.1 ha.1
    have hble : M0 ≤ b.1 := Finset.min'_le V b.1 hb.1
    ext
    · omega
    · exact ha2
  have hqemb (k j : ℕ) (hk : k ∈ V) :
      qfreq (emb (k, j)) = 2 * (k : ℤ) := by
    have hle : M0 ≤ k := Finset.min'_le V k hk
    have hsub : ((k - M0 : ℕ) : ℤ) = (k : ℤ) - (M0 : ℤ) := by omega
    dsimp [qfreq, emb]
    rw [hsub]
    ring
  have hembmem : ∀ kj ∈ V ×ˢ Finset.range L,
      emb kj ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)) := by
    intro kj hkj
    simp only [Finset.mem_product, Finset.mem_range] at hkj ⊢
    obtain ⟨hk, hj⟩ := hkj
    have hr : kj.1 - M0 < L := hVlt kj.1 hk
    constructor <;> dsimp [emb] <;> omega
  have hstep1 :
      (L : ℝ) * (∑ k ∈ V, ‖∫ α in Set.Ioc (0 : ℝ) 1,
        f α * phase (-((((2 * k : ℕ) : ℝ)) * α))‖ ^ 2) =
      ∑ kj ∈ V ×ˢ Finset.range L, ‖coef (2 * (kj.1 : ℤ))‖ ^ 2 := by
    rw [Finset.sum_product]
    have hsumj (k : ℕ) :
        (∑ j ∈ Finset.range L, ‖coef (2 * (k : ℤ))‖ ^ 2) =
          (L : ℝ) * ‖coef (2 * (k : ℤ))‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hsumj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoef2 k]
  have hstep2 :
      (∑ kj ∈ V ×ˢ Finset.range L, ‖coef (2 * (kj.1 : ℤ))‖ ^ 2) =
      ∑ p ∈ (V ×ˢ Finset.range L).image emb, ‖coef (qfreq p)‖ ^ 2 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro kj hkj
      simp only [Finset.mem_product] at hkj
      have hq := hqemb kj.1 kj.2 hkj.1
      rw [hq]
    · exact hinj
  have hstep3 :
      (∑ p ∈ (V ×ˢ Finset.range L).image emb, ‖coef (qfreq p)‖ ^ 2) ≤
      ∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
        ‖coef (qfreq p)‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨kj, hkj, rfl⟩ := Finset.mem_image.mp hp
      exact hembmem kj hkj
    · intro p hp hpnot
      exact sq_nonneg _
  calc
    _ = ∑ kj ∈ V ×ˢ Finset.range L, ‖coef (2 * (kj.1 : ℤ))‖ ^ 2 := hstep1
    _ = ∑ p ∈ (V ×ˢ Finset.range L).image emb, ‖coef (qfreq p)‖ ^ 2 := hstep2
    _ ≤ ∑ p ∈ (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L)),
          ‖coef (qfreq p)‖ ^ 2 := hstep3
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hcoefq p]

private lemma phase_quadratic_le_r8f3w
    {ι : Type*} [DecidableEq ι] (v : Finset ι) (freq : ι → ℤ)
    (f : ℝ → ℂ) (hf : IntegrableOn f (Set.Ioc (0 : ℝ) 1))
    (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1,
      (∫ α in Set.Ioc (0 : ℝ) 1,
        ‖f α‖ * ‖∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))‖) ≤ U) :
    (∑ n ∈ v,
      ‖∫ α in Set.Ioc (0 : ℝ) 1, f α * phase (-((freq n : ℝ) * α))‖ ^ 2) ≤
      (∫ ξ in Set.Ioc (0 : ℝ) 1, ‖f ξ‖) * U := by
  classical
  let s : Set ℝ := Set.Ioc (0 : ℝ) 1
  let z : ι → ℂ := fun n =>
    ∫ α in s, f α * phase (-((freq n : ℝ) * α))
  have hs : MeasurableSet s := measurableSet_Ioc
  have hfconj : IntegrableOn (fun α => (starRingEnd ℂ) (f α)) s :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hint (n : ι) :
      IntegrableOn (fun α => f α * phase (-((freq n : ℝ) * α))) s := by
    apply hf.mul_bdd
    · exact (continuous_phase_r8f3w.comp
        ((continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · filter_upwards with α
      rw [norm_phase_r8f3w]
  have hphase (n : ι) (α ξ : ℝ) :
      phase ((freq n : ℝ) * (α - ξ)) =
        phase (-((freq n : ℝ) * ξ)) *
          (starRingEnd ℂ) (phase (-((freq n : ℝ) * α))) := by
    calc
      phase ((freq n : ℝ) * (α - ξ)) =
          phase (((freq n : ℝ) * α) + (-((freq n : ℝ) * ξ))) := by
        congr 1
        ring
      _ = phase ((freq n : ℝ) * α) * phase (-((freq n : ℝ) * ξ)) :=
        phase_add_r8f3w _ _
      _ = phase (-((freq n : ℝ) * ξ)) *
            (starRingEnd ℂ) (phase (-((freq n : ℝ) * α))) := by
        rw [conj_phase_neg_r8f3w ((freq n : ℝ) * α), mul_comm]
  have hinner (ξ : ℝ) :
      (∫ α in s, (starRingEnd ℂ) (f α) *
        ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))) =
      ∑ n ∈ v, phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      simp_rw [hphase n]
      have heq (α : ℝ) :
          (starRingEnd ℂ) (f α) *
            (phase (-((freq n : ℝ) * ξ)) *
              (starRingEnd ℂ) (phase (-((freq n : ℝ) * α)))) =
          phase (-((freq n : ℝ) * ξ)) *
            (starRingEnd ℂ) (f α * phase (-((freq n : ℝ) * α))) := by
        rw [map_mul]
        ring
      simp_rw [heq]
      rw [integral_const_mul, integral_conj]
    · intro n hn
      apply hfconj.mul_bdd
      · exact (continuous_phase_r8f3w.comp
          (by fun_prop : Continuous fun α : ℝ =>
            (freq n : ℝ) * (α - ξ))).aestronglyMeasurable
      · filter_upwards with α
        rw [norm_phase_r8f3w]
  have hid :
      (∫ ξ in s, f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))) =
        ∑ n ∈ v, ((‖z n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ∫ ξ in s, f ξ *
          (∑ n ∈ v, phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)) := by
        simp_rw [hinner]
      _ = ∫ ξ in s, ∑ n ∈ v,
          f ξ * (phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)) := by
        simp_rw [Finset.mul_sum]
      _ = ∑ n ∈ v, ∫ ξ in s,
          f ξ * (phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)) := by
        rw [integral_finsetSum]
        intro n hn
        apply hf.mul_bdd
        · exact (continuous_phase_r8f3w.comp
            (by fun_prop : Continuous fun ξ : ℝ =>
              -((freq n : ℝ) * ξ))).mul continuous_const |>.aestronglyMeasurable
        · filter_upwards with ξ
          rw [norm_mul, norm_phase_r8f3w, one_mul]
      _ = ∑ n ∈ v, ((‖z n‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro n hn
        have heq (ξ : ℝ) :
            f ξ * (phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)) =
              (f ξ * phase (-((freq n : ℝ) * ξ))) * (starRingEnd ℂ) (z n) := by
          ring
        simp_rw [heq]
        rw [integral_mul_const]
        have hz : (∫ ξ in s, f ξ * phase (-((freq n : ℝ) * ξ))) = z n := rfl
        rw [hz, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm : ‖∑ n ∈ v, ((‖z n‖ ^ 2 : ℝ) : ℂ)‖ =
      ∑ n ∈ v, ‖z n‖ ^ 2 := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hUbound (ξ : ℝ) (hξ : ξ ∈ s) :
      ‖∫ α in s, (starRingEnd ℂ) (f α) *
        ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))‖ ≤ U := by
    calc
      ‖∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))‖
          ≤ ∫ α in s, ‖(starRingEnd ℂ) (f α) *
              ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ α in s, ‖f α‖ *
            ‖∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ))‖ := by
          apply integral_congr_ae
          filter_upwards with α
          simp only [norm_mul, RCLike.norm_conj]
      _ ≤ U := hbound ξ hξ
  have houter_int :
      IntegrableOn (fun ξ => f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))) s := by
    have hrew : (fun ξ => f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))) =
        fun ξ => f ξ *
          (∑ n ∈ v, phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)) := by
      funext ξ
      rw [hinner ξ]
    rw [hrew]
    apply hf.mul_bdd
    · exact (continuous_finsetSum _ fun n hn =>
        (continuous_phase_r8f3w.comp
          (by fun_prop : Continuous fun ξ : ℝ => -((freq n : ℝ) * ξ))).mul
            continuous_const).aestronglyMeasurable
    · filter_upwards with ξ
      calc
        ‖∑ n ∈ v, phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)‖
            ≤ ∑ n ∈ v, ‖phase (-((freq n : ℝ) * ξ)) * (starRingEnd ℂ) (z n)‖ :=
          norm_sum_le _ _
        _ = ∑ n ∈ v, ‖z n‖ := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [norm_mul, norm_phase_r8f3w, one_mul, RCLike.norm_conj]
  have hnormouter :
      IntegrableOn (fun ξ => ‖f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))‖) s := houter_int.norm
  have hrealint : IntegrableOn (fun ξ => ‖f ξ‖ * U) s :=
    (hf.norm).mul_const U
  have hdiff :
      ‖∫ ξ in s, f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))‖ ≤
        ∫ ξ in s, ‖f ξ‖ * U := by
    calc
      _ ≤ ∫ ξ in s, ‖f ξ *
          (∫ α in s, (starRingEnd ℂ) (f α) *
            ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in s, ‖f ξ‖ * U := by
        apply setIntegral_mono_on hnormouter hrealint hs
        intro ξ hξ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hUbound ξ hξ) (norm_nonneg _)
  calc
    (∑ n ∈ v, ‖z n‖ ^ 2) =
        ‖∑ n ∈ v, ((‖z n‖ ^ 2 : ℝ) : ℂ)‖ := hnorm.symm
    _ = ‖∫ ξ in s, f ξ *
        (∫ α in s, (starRingEnd ℂ) (f α) *
          ∑ n ∈ v, phase ((freq n : ℝ) * (α - ξ)))‖ := by
      rw [hid]
    _ ≤ ∫ ξ in s, ‖f ξ‖ * U := hdiff
    _ = (∫ ξ in s, ‖f ξ‖) * U := by
      rw [integral_mul_const]

/-! Helpers for `leaf_selberg_smoothed`. Names carry the task tag `t13671`. -/

private def windowCoeff_t13671 {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (n : ℕ) : ℂ :=
  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
    (Real.exp (-(n : ℝ) / X) : ℂ)

private lemma smoothedWindow_eq_coeff_t13671 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X h t : ℝ) :
    smoothedWindow χ X h t = ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, windowCoeff_t13671 χ X n :=
  rfl

private lemma mem_window_Ioc_iff_t13671 {h t : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 0 < n) :
    n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊ ↔ ((n : ℝ) - h ≤ t ∧ t < n) := by
  constructor
  · intro hnI
    have hnI' := mem_Ioc.mp hnI
    have hle : (n : ℝ) ≤ t + h :=
      (Nat.cast_le.mpr hnI'.2).trans (Nat.floor_le (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith))
    have hlow : t < n := by
      by_cases ht : 0 ≤ t
      · exact (Nat.floor_lt ht).mp hnI'.1
      · have : t < 0 := lt_of_not_ge ht
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
    exact ⟨by linarith, hlow⟩
  · intro ⟨h1, h2⟩
    have ht_add : 0 ≤ t + h := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine mem_Ioc.mpr ⟨?_, (Nat.le_floor_iff ht_add).mpr (by linarith)⟩
    by_cases ht : 0 ≤ t
    · exact (Nat.floor_lt ht).mpr h2
    · have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge ht)
      rw [hfl]
      exact hn

private lemma window_card_le_t13671 {h t : ℝ} (hh : 0 ≤ h) :
    ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) ≤ h + 1 := by
  have hab : ⌊t⌋₊ ≤ ⌊t + h⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub hab]
  by_cases ht : 0 ≤ t + h
  · have hb : (⌊t + h⌋₊ : ℝ) ≤ t + h := Nat.floor_le ht
    by_cases ht0 : 0 ≤ t
    · have ha : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    · have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge ht0)
      rw [hfl, Nat.cast_zero]
      have : t + h ≤ h := by linarith
      linarith
  · have hb0 : ⌊t + h⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge ht)
    have ha0 : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [hb0, ha0]
    simp
    linarith

private lemma windowCoeff_norm_le_t13671 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (n : ℕ) :
    ‖windowCoeff_t13671 χ X n‖ ≤ (Λ n + 1) * Real.exp (-(n : ℝ) / X) := by
  have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hΛ0 : 0 ≤ Λ n := vonMangoldt_nonneg
  have hpr : ‖principal χ‖ ≤ 1 := by
    unfold principal
    split_ifs <;> norm_num
  have hcoef : ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖ ≤ Λ n + 1 := by
    calc
      ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖
          ≤ ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q))‖ + ‖principal χ‖ :=
            norm_sub_le _ _
      _ = Λ n * ‖χ (n : ZMod q)‖ + ‖principal χ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
      _ ≤ Λ n * 1 + 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hχ hΛ0) hpr
      _ = Λ n + 1 := by ring
  calc
    ‖windowCoeff_t13671 χ X n‖
        = ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖ *
            Real.exp (-(n : ℝ) / X) := by
          unfold windowCoeff_t13671
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ (Λ n + 1) * Real.exp (-(n : ℝ) / X) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

private lemma one_sub_exp_neg_ge_t13671 {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a / 2 ≤ 1 - Real.exp (-a) := by
  have h : Real.exp (-a) ≤ 1 / (1 + a) := by
    have hexp : 1 + a ≤ Real.exp a := by
      simpa [add_comm] using Real.add_one_le_exp a
    have hpos : 0 < 1 + a := by linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hexp
  have : 1 - 1 / (1 + a) ≤ 1 - Real.exp (-a) := by linarith
  have hfrac : a / 2 ≤ 1 - 1 / (1 + a) := by
    have h1a : 0 < 1 + a := by linarith
    field_simp
    nlinarith
  linarith

private lemma summable_exp_nat_t13671 {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => Real.exp (-a * n) := by
  simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)

private lemma tsum_exp_nat_le_t13671 {X : ℝ} (hX : 2 ≤ X) :
    ∑' n : ℕ, Real.exp (-(2 / X) * n) ≤ X := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < 2 / X := by positivity
  have ha1 : 2 / X ≤ 1 := by
    rw [div_le_one hX0]
    linarith
  have hr0 : 0 ≤ Real.exp (-(2 / X)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 / X)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeo : ∑' n : ℕ, Real.exp (-(2 / X) * n) =
      (1 - Real.exp (-(2 / X)))⁻¹ := by
    have : (fun n : ℕ => Real.exp (-(2 / X) * n)) =
        fun n : ℕ => Real.exp (-(2 / X)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [this, tsum_geometric_of_lt_one hr0 hr1]
  rw [hgeo]
  have hden : (1 / X) ≤ 1 - Real.exp (-(2 / X)) := by
    have := one_sub_exp_neg_ge_t13671 ha ha1
    have : (2 / X) / 2 = 1 / X := by field_simp
    linarith
  have hpos : 0 < 1 - Real.exp (-(2 / X)) :=
    sub_pos.mpr hr1
  have : (1 - Real.exp (-(2 / X)))⁻¹ ≤ (1 / X)⁻¹ :=
    inv_anti₀ (by positivity) hden
  have hXinv : (1 / X)⁻¹ = X := by field_simp
  linarith

private lemma vonMangoldt_add_one_sq_le_t13671 {n : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hΛ : Λ n ≤ L) :
    (Λ n + 1) ^ 2 ≤ 2 * L * Λ n + 2 := by
  have hΛ0 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith [sq_nonneg (Λ n - 1), mul_le_mul_of_nonneg_right hΛ hΛ0]

private lemma log_nat_le_of_le_t13671 {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    Real.log n ≤ Real.log N :=
  Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hN)

private lemma sum_vonMangoldt_Icc_le_psi_t13671 (N : ℕ) :
    ∑ n ∈ Icc 1 N, Λ n ≤ Chebyshev.psi N := by
  have hψ := Chebyshev.psi_eq_sum_Icc (N : ℝ)
  have hfl : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  rw [hψ, hfl]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [mem_Icc] at hn ⊢
    exact ⟨Nat.zero_le _, hn.2⟩
  · intro n _ _
    exact vonMangoldt_nonneg

private lemma sq_le_two_exp_t13671 {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ 2 * Real.exp u := by
  have h := Real.quadratic_le_exp_of_nonneg hu
  nlinarith [Real.exp_pos u]

private lemma log_add_one_le_self_t13671 {n : ℕ} (hn : 1 ≤ n) :
    Real.log n + 1 ≤ n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n ≤ (n : ℝ) - 1 := by
    have := Real.log_le_sub_one_of_pos hnpos
    linarith
  linarith

private def massTerm_t13671 (X : ℝ) (n : ℕ) : ℝ :=
  (Λ n + 1) ^ 2 * Real.exp (-(2 / X) * n)

private lemma massTerm_nonneg_t13671 (X : ℝ) (n : ℕ) : 0 ≤ massTerm_t13671 X n := by
  unfold massTerm_t13671
  positivity

private lemma windowCoeff_sq_le_mass_t13671 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (n : ℕ) :
    ‖windowCoeff_t13671 χ X n‖ ^ 2 ≤ massTerm_t13671 X n := by
  have h := windowCoeff_norm_le_t13671 χ hX n
  have h0 : 0 ≤ ‖windowCoeff_t13671 χ X n‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 h 2
  have hexp : Real.exp (-(n : ℝ) / X) ^ 2 = Real.exp (-(2 / X) * n) := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    ‖windowCoeff_t13671 χ X n‖ ^ 2
        ≤ ((Λ n + 1) * Real.exp (-(n : ℝ) / X)) ^ 2 := hsq
    _ = (Λ n + 1) ^ 2 * Real.exp (-(n : ℝ) / X) ^ 2 := by ring
    _ = massTerm_t13671 X n := by
          unfold massTerm_t13671
          rw [hexp]

private lemma mass_head_le_t13671 {X : ℝ} (hX : 2 ≤ X) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, massTerm_t13671 X n ≤
      (2 * Real.log N * (Real.log 4 + 4) + 2) * N := by
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpt : ∀ n ∈ Icc 1 N, massTerm_t13671 X n ≤ 2 * Real.log N * Λ n + 2 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hΛ : Λ n ≤ Real.log N :=
      vonMangoldt_le_log.trans (log_nat_le_of_le_t13671 hn1 hnN)
    have hsq := vonMangoldt_add_one_sq_le_t13671 hL0 hΛ
    have hexp : Real.exp (-(2 / X) * n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (2 / X) * n := by positivity
        linarith)
    unfold massTerm_t13671
    calc
      (Λ n + 1) ^ 2 * Real.exp (-(2 / X) * n)
          ≤ (Λ n + 1) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = (Λ n + 1) ^ 2 := by ring
      _ ≤ 2 * Real.log N * Λ n + 2 := hsq
  have hsum := sum_le_sum hpt
  have hψ := sum_vonMangoldt_Icc_le_psi_t13671 N
  have hψle : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hcard : ((Icc 1 N).card : ℝ) = N := by
    rw [Nat.card_Icc]
    simp
  calc
    ∑ n ∈ Icc 1 N, massTerm_t13671 X n
        ≤ ∑ n ∈ Icc 1 N, (2 * Real.log N * Λ n + 2) := hsum
    _ = 2 * Real.log N * ∑ n ∈ Icc 1 N, Λ n + 2 * (Icc 1 N).card := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          ring
    _ ≤ 2 * Real.log N * Chebyshev.psi N + 2 * N := by
          rw [hcard]
          gcongr
    _ ≤ 2 * Real.log N * ((Real.log 4 + 4) * N) + 2 * N := by
          gcongr
    _ = (2 * Real.log N * (Real.log 4 + 4) + 2) * N := by ring

private lemma mass_tail_term_le_t13671 {X : ℝ} (hX : 2 ≤ X) {n : ℕ} (hn : 1 ≤ n) :
    massTerm_t13671 X n ≤ 2 * X ^ 2 * Real.exp (-(1 / X) * n) := by
  have hX0 : 0 < X := by linarith
  have hΛ : Λ n + 1 ≤ (n : ℝ) := by
    have := log_add_one_le_self_t13671 hn
    have hΛlog : Λ n ≤ Real.log n := vonMangoldt_le_log
    linarith
  have hsq : (Λ n + 1) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hΛ 2
  have hu : 0 ≤ (n : ℝ) / X := by positivity
  have hn2 : (n : ℝ) ^ 2 ≤ 2 * X ^ 2 * Real.exp ((n : ℝ) / X) := by
    have := sq_le_two_exp_t13671 hu
    have hmul := mul_le_mul_of_nonneg_left this (sq_nonneg X)
    have : X ^ 2 * ((n : ℝ) / X) ^ 2 = (n : ℝ) ^ 2 := by
      field_simp
    nlinarith
  have hexp : Real.exp ((n : ℝ) / X) * Real.exp (-(2 / X) * n) =
      Real.exp (-(1 / X) * n) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold massTerm_t13671
  calc
    (Λ n + 1) ^ 2 * Real.exp (-(2 / X) * n)
        ≤ (n : ℝ) ^ 2 * Real.exp (-(2 / X) * n) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ ≤ (2 * X ^ 2 * Real.exp ((n : ℝ) / X)) * Real.exp (-(2 / X) * n) :=
          mul_le_mul_of_nonneg_right hn2 (Real.exp_pos _).le
    _ = 2 * X ^ 2 * Real.exp (-(1 / X) * n) := by
          rw [mul_assoc, hexp]

private lemma window_norm_sq_le_mass_sum_t13671 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h t : ℝ} (hX : 0 < X) (hh : 0 ≤ h) :
    ‖smoothedWindow χ X h t‖ ^ 2 ≤
      (h + 1) * ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n := by
  have hcard := window_card_le_t13671 (h := h) (t := t) hh
  have hnorm : ‖smoothedWindow χ X h t‖ ≤
      ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ := by
    rw [smoothedWindow_eq_coeff_t13671]
    exact norm_sum_le _ _
  have hsq : ‖smoothedWindow χ X h t‖ ^ 2 ≤
      ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) *
        ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Ioc ⌊t⌋₊ ⌊t + h⌋₊)
      (f := fun n => ‖windowCoeff_t13671 χ X n‖)
    have hnn : 0 ≤ ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ :=
      sum_nonneg fun _ _ => norm_nonneg _
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact hpow.trans this
  have hmass : ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ ^ 2 ≤
      ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n :=
    sum_le_sum fun n _ => windowCoeff_sq_le_mass_t13671 χ hX n
  have hmass0 : 0 ≤ ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n :=
    sum_nonneg fun n _ => massTerm_nonneg_t13671 X n
  calc
    ‖smoothedWindow χ X h t‖ ^ 2
        ≤ ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) *
            ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ ^ 2 := hsq
    _ ≤ (h + 1) * ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n := by
          apply mul_le_mul hcard hmass
          · exact sum_nonneg fun _ _ => sq_nonneg _
          · linarith

private lemma measurable_smoothedWindow_t13671 {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X h : ℝ) (hh : 0 ≤ h) :
    Measurable fun t : ℝ => smoothedWindow χ X h t := by
  let c : ℕ → ℂ := windowCoeff_t13671 χ X
  let P : ℕ → ℂ := fun m => ∑ n ∈ Finset.range (m + 1), c n
  have hPmeas : Measurable P := measurable_of_countable P
  have hW_eq : (fun t : ℝ => smoothedWindow χ X h t) =
      fun t => P ⌊t + h⌋₊ - P ⌊t⌋₊ := by
    funext t
    have hab : ⌊t⌋₊ ≤ ⌊t + h⌋₊ := Nat.floor_mono (by linarith)
    have hIoc : Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊ =
        Finset.range (⌊t + h⌋₊ + 1) \ Finset.range (⌊t⌋₊ + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hsub : Finset.range (⌊t⌋₊ + 1) ⊆ Finset.range (⌊t + h⌋₊ + 1) :=
      Finset.range_mono (by omega)
    dsimp only [smoothedWindow, P, c, windowCoeff_t13671]
    rw [hIoc]
    have hsdiff := Finset.sum_sdiff hsub (f := windowCoeff_t13671 χ X)
    rw [← hsdiff, add_sub_cancel_right]
  rw [hW_eq]
  exact (hPmeas.comp ((measurable_id.add measurable_const).nat_floor)).sub
    (hPmeas.comp measurable_id.nat_floor)

private lemma integrable_smoothedWindow_sq_t13671 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h : ℝ} (hX : 0 < X) (hh : 0 ≤ h) :
    Integrable (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2) := by
  have hWmeas := measurable_smoothedWindow_t13671 χ X h hh
  have hmeas_sq : AEStronglyMeasurable (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      volume := (hWmeas.norm.pow_const 2).aestronglyMeasurable
  let E : ℝ → ℝ := fun t => Real.exp (-(2 / X) * t)
  have hb : 0 < 2 / X := by positivity
  have hm0 : IntegrableOn (fun t : ℝ => E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_zero, Real.rpow_one]
    ring
  have hm1 : IntegrableOn (fun t : ℝ => t * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one]
  have hm2 : IntegrableOn (fun t : ℝ => t ^ 2 * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one, ← Real.rpow_natCast]
    norm_num
  have hcomb : IntegrableOn (fun t : ℝ =>
      (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * E t + 2 * (t * E t) + E t)
        (Set.Ioi 0) := (hm2.add (hm1.const_mul 2)).add hm0
    exact h1.const_mul ((h + 1) ^ 4)
  have hbound_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖‖smoothedWindow χ X h t‖ ^ 2‖ ≤
        (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hcard := window_card_le_t13671 (h := h) (t := t) hh
    have hterm : ∀ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
        ‖windowCoeff_t13671 χ X n‖ ≤ (t + h + 1) * Real.exp (-t / X) := by
      intro n hn
      have hnI := mem_Ioc.mp hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp (Nat.succ_le_of_lt hnI.1)
      have hmem := (mem_window_Ioc_iff_t13671 hh hnpos).mp hn
      have hnt : t < (n : ℝ) := hmem.2
      have hnle : (n : ℝ) ≤ t + h := by linarith [hmem.1]
      have hΛn : Λ n + 1 ≤ t + h + 1 := by
        have : Λ n ≤ (n : ℝ) :=
          vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
        linarith
      have hexp : Real.exp (-(n : ℝ) / X) ≤ Real.exp (-t / X) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (le_of_lt hnt) hX.le
      calc
        ‖windowCoeff_t13671 χ X n‖
            ≤ (Λ n + 1) * Real.exp (-(n : ℝ) / X) :=
              windowCoeff_norm_le_t13671 χ hX n
        _ ≤ (t + h + 1) * Real.exp (-t / X) :=
              mul_le_mul hΛn hexp (Real.exp_pos _).le (by linarith)
    have hnorm : ‖smoothedWindow χ X h t‖ ≤
        (h + 1) * (t + h + 1) * Real.exp (-t / X) := by
      calc
        ‖smoothedWindow χ X h t‖
            ≤ ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ := by
              rw [smoothedWindow_eq_coeff_t13671]
              exact norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              ((t + h + 1) * Real.exp (-t / X)) :=
              sum_le_sum hterm
        _ = ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) *
              ((t + h + 1) * Real.exp (-t / X)) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ (h + 1) * ((t + h + 1) * Real.exp (-t / X)) := by
              apply mul_le_mul_of_nonneg_right hcard
              positivity
        _ = (h + 1) * (t + h + 1) * Real.exp (-t / X) := by ring
    have hh1 : 0 ≤ h + 1 := by linarith
    have hle_lin : t + h + 1 ≤ (h + 1) * (t + 1) := by nlinarith [ht0, hh]
    have h1' : ‖smoothedWindow χ X h t‖ ≤
        (h + 1) ^ 2 * (t + 1) * Real.exp (-t / X) := by
      calc
        ‖smoothedWindow χ X h t‖ ≤
            (h + 1) * (t + h + 1) * Real.exp (-t / X) := hnorm
        _ ≤ (h + 1) * ((h + 1) * (t + 1)) * Real.exp (-t / X) := by
          apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_lin hh1) (Real.exp_pos _).le
        _ = (h + 1) ^ 2 * (t + 1) * Real.exp (-t / X) := by ring
    have heqexp : Real.exp (-t / X) * Real.exp (-t / X) = E t := by
      dsimp only [E]
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hsq : ‖smoothedWindow χ X h t‖ ^ 2 ≤
        ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := by
      calc
        ‖smoothedWindow χ X h t‖ ^ 2 ≤
            ((h + 1) ^ 2 * (t + 1) * Real.exp (-t / X)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1' 2
        _ = ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := by
          rw [mul_pow, mul_pow]
          have hsqexp : Real.exp (-t / X) ^ 2 =
              Real.exp (-t / X) * Real.exp (-t / X) := by ring
          rw [hsqexp, heqexp]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hring : ((h + 1) ^ 2 * (t + 1)) ^ 2 =
        (h + 1) ^ 4 * (t + 1) ^ 2 := by ring
    calc
      ‖smoothedWindow χ X h t‖ ^ 2 ≤
          ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := hsq
      _ = (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by
        rw [hring]
        ring
  have hIntPos : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Ioi 0) := by
    apply Integrable.mono' hcomb (hmeas_sq.restrict)
    change ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖‖smoothedWindow χ X h t‖ ^ 2‖ ≤
        (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t)
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    exact hbound_pos t ht
  have hzero_neg : ∀ t : ℝ, t < 1 - h → smoothedWindow χ X h t = 0 := by
    intro t ht
    have hfloor : ⌊t + h⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hempty : Finset.Ioc ⌊t⌋₊ 0 = ∅ :=
      Finset.Ioc_eq_empty_of_le (Nat.zero_le _)
    dsimp only [smoothedWindow]
    rw [hfloor, hempty]
    simp
  have hIntNegTail : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Iio (1 - h)) := by
    have hEq : (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2) =ᵐ[
        volume.restrict (Set.Iio (1 - h))] fun _ => (0 : ℝ) := by
      change ∀ᵐ t ∂(volume.restrict (Set.Iio (1 - h))),
        ‖smoothedWindow χ X h t‖ ^ 2 = (0 : ℝ)
      rw [ae_restrict_iff' measurableSet_Iio]
      filter_upwards with t ht
      rw [hzero_neg t ht]
      simp
    exact MeasureTheory.integrableOn_zero.congr_fun_ae hEq.symm
  have hIntMid : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Icc (1 - h) 0) := by
    apply IntegrableOn.of_bound (by simp) hmeas_sq.restrict
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcard := window_card_le_t13671 (h := h) (t := t) hh
    have hbnd : ‖smoothedWindow χ X h t‖ ≤ (h + 1) ^ 2 := by
      have hterm : ∀ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
          ‖windowCoeff_t13671 χ X n‖ ≤ h + 1 := by
        intro n hn
        have hnI := mem_Ioc.mp hn
        have hnpos : 0 < n := Nat.succ_le_iff.mp (Nat.succ_le_of_lt hnI.1)
        have hmem := (mem_window_Ioc_iff_t13671 hh hnpos).mp hn
        have hnle : (n : ℝ) ≤ h := by linarith [hmem.1, ht.2]
        have hΛn : Λ n + 1 ≤ h + 1 := by
          have : Λ n ≤ (n : ℝ) :=
            vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
          linarith
        have hexp : Real.exp (-(n : ℝ) / X) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) hX.le)
        calc
          ‖windowCoeff_t13671 χ X n‖
              ≤ (Λ n + 1) * Real.exp (-(n : ℝ) / X) :=
                windowCoeff_norm_le_t13671 χ hX n
          _ ≤ (h + 1) * 1 :=
                mul_le_mul hΛn hexp (Real.exp_pos _).le (by linarith)
          _ = h + 1 := by ring
      calc
        ‖smoothedWindow χ X h t‖
            ≤ ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, ‖windowCoeff_t13671 χ X n‖ := by
              rw [smoothedWindow_eq_coeff_t13671]
              exact norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, (h + 1) := sum_le_sum hterm
        _ = ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) * (h + 1) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ (h + 1) * (h + 1) :=
              mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = (h + 1) ^ 2 := by ring
    calc
      ‖smoothedWindow χ X h t‖ ^ 2 ≤ ((h + 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbnd 2
      _ = (h + 1) ^ 4 := by ring
  have hIic : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Iic 0) := by
    by_cases hle : 1 - h ≤ 0
    · have hunion : Set.Iio (1 - h) ∪ Set.Icc (1 - h) 0 = Set.Iic 0 := by
        ext t
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact le_trans (le_of_lt h1) hle
          · exact h2
        · intro ht
          by_cases hc : t < 1 - h
          · exact Or.inl hc
          · exact Or.inr ⟨le_of_not_gt hc, ht⟩
      rw [← hunion]
      exact hIntNegTail.union hIntMid
    · push_neg at hle
      apply hIntNegTail.mono_set
      intro t ht
      simp only [Set.mem_Iic] at ht
      simp only [Set.mem_Iio]
      linarith
  have huniv : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.univ : Set ℝ) := by
    have hset : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← hset]
    exact hIic.union hIntPos
  exact integrableOn_univ.mp huniv

private def massCut_t13671 (X : ℝ) : ℕ :=
  Nat.ceil (X * (24 + 10 * Real.log (X + 2)))

private lemma one_le_massCut_t13671 {X : ℝ} (hX : 2 ≤ X) : 1 ≤ massCut_t13671 X := by
  have hpos : 0 < X * (24 + 10 * Real.log (X + 2)) := by
    have : 0 < Real.log (X + 2) := Real.log_pos (by linarith)
    positivity
  have : (1 : ℝ) ≤ (massCut_t13671 X : ℝ) :=
    le_trans (by
      have : (1 : ℝ) ≤ X * (24 + 10 * Real.log (X + 2)) := by
        have hL : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
        nlinarith
      exact this) (Nat.le_ceil _)
  exact_mod_cast this

private lemma massCut_le_t13671 {X : ℝ} (hX : 2 ≤ X) :
    (massCut_t13671 X : ℝ) ≤ 36 * X * Real.log (X + 2) := by
  have hL : 1 ≤ Real.log (X + 2) := by
    have : Real.log 4 ≤ Real.log (X + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans this
  have harg0 : 0 ≤ X * (24 + 10 * Real.log (X + 2)) := by positivity
  have hceil := Nat.ceil_lt_add_one harg0
  have h1 : (massCut_t13671 X : ℝ) ≤ X * (24 + 10 * Real.log (X + 2)) + 1 :=
    le_of_lt hceil
  have h2 : 24 + 10 * Real.log (X + 2) ≤ 35 * Real.log (X + 2) := by nlinarith
  have h3 : X * (24 + 10 * Real.log (X + 2)) + 1 ≤
      36 * X * Real.log (X + 2) := by
    have : (1 : ℝ) ≤ X * Real.log (X + 2) := by nlinarith
    nlinarith
  linarith

private lemma log_massCut_le_t13671 {X : ℝ} (hX : 2 ≤ X) :
    Real.log (massCut_t13671 X) ≤ 6 * Real.log (X + 2) := by
  have hN1 : 1 ≤ massCut_t13671 X := one_le_massCut_t13671 hX
  have hNpos : (0 : ℝ) < massCut_t13671 X := by exact_mod_cast hN1
  have hle := massCut_le_t13671 hX
  have hL : 1 ≤ Real.log (X + 2) := by
    have : Real.log 4 ≤ Real.log (X + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans this
  have hlog := Real.log_le_log hNpos hle
  have h36 : Real.log (36 * X * Real.log (X + 2)) =
      Real.log 36 + Real.log X + Real.log (Real.log (X + 2)) := by
    have hX0 : 0 < X := by linarith
    have hL0 : 0 < Real.log (X + 2) := by linarith
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by norm_num) hX0.ne']
  have hlogX : Real.log X ≤ Real.log (X + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogL : Real.log (Real.log (X + 2)) ≤ Real.log (X + 2) :=
    Real.log_le_self (by linarith)
  have hlog36 : Real.log 36 ≤ 4 := by
    have : (36 : ℝ) ≤ Real.exp 4 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  linarith

private lemma summable_mass_t13671 {X : ℝ} (hX : 2 ≤ X) :
    Summable fun n : ℕ => massTerm_t13671 X n := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < 1 / X := by positivity
  have hgeo := summable_exp_nat_t13671 ha
  have htail : Summable fun n : ℕ => 2 * X ^ 2 * Real.exp (-(1 / X) * n) :=
    hgeo.mul_left _
  refine Summable.of_norm_bounded (g := fun n =>
      2 * X ^ 2 * Real.exp (-(1 / X) * n)) htail ?_
  intro n
  have hnn := massTerm_nonneg_t13671 X n
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hn : 1 ≤ n
  · exact mass_tail_term_le_t13671 hX hn
  · have hn0 : n = 0 := by omega
    subst hn0
    have hX2 : (1 : ℝ) ≤ 2 * X ^ 2 := by nlinarith
    simpa [massTerm_t13671, vonMangoldt_apply] using hX2

private lemma tsum_exp_shift_le_t13671 {X : ℝ} (hX : 2 ≤ X) (N : ℕ) :
    ∑' k : ℕ, Real.exp (-(1 / X) * (k + N + 1)) ≤
      2 * X * Real.exp (-(1 / X) * N) := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < 1 / X := by positivity
  have ha1 : 1 / X ≤ 1 := by
    rw [div_le_one hX0]
    linarith
  have hr0 : 0 ≤ Real.exp (-(1 / X)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / X)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hfun : (fun k : ℕ => Real.exp (-(1 / X) * (k + N + 1))) =
      fun k : ℕ => Real.exp (-(1 / X) * (N + 1)) * Real.exp (-(1 / X)) ^ k := by
    funext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hden : (1 / (2 * X)) ≤ 1 - Real.exp (-(1 / X)) := by
    have := one_sub_exp_neg_ge_t13671 ha ha1
    have : (1 / X) / 2 = 1 / (2 * X) := by field_simp
    linarith
  have hinv : (1 - Real.exp (-(1 / X)))⁻¹ ≤ 2 * X := by
    have hpos : 0 < 1 - Real.exp (-(1 / X)) := sub_pos.mpr hr1
    have := inv_anti₀ (by positivity) hden
    have : (1 / (2 * X))⁻¹ = 2 * X := by field_simp
    linarith
  have hexp : Real.exp (-(1 / X) * (N + 1)) ≤ Real.exp (-(1 / X) * N) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 1 / X := ha.le
    nlinarith
  have hmul := mul_le_mul hexp hinv (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
    (Real.exp_pos _).le
  have : Real.exp (-(1 / X) * (N + 1)) * (1 - Real.exp (-(1 / X)))⁻¹ ≤
      Real.exp (-(1 / X) * N) * (2 * X) := hmul
  linarith

private lemma mass_tail_tsum_le_t13671 {X : ℝ} (hX : 2 ≤ X) :
    ∑' k : ℕ, massTerm_t13671 X (k + massCut_t13671 X + 1) ≤ 8 := by
  have hX0 : 0 < X := by linarith
  set N := massCut_t13671 X
  have hle : ∀ k : ℕ, massTerm_t13671 X (k + N + 1) ≤
      2 * X ^ 2 * Real.exp (-(1 / X) * (k + N + 1)) := by
    intro k
    exact mass_tail_term_le_t13671 hX (by omega)
  have hsumL := (summable_mass_t13671 hX).comp_injective
    (fun a b h => by omega : Function.Injective fun k : ℕ => k + N + 1)
  have ha : 0 < 1 / X := by positivity
  have hsumR : Summable fun k : ℕ =>
      2 * X ^ 2 * Real.exp (-(1 / X) * (k + N + 1)) := by
    have hgeo := summable_exp_nat_t13671 ha
    have : Summable fun k : ℕ => Real.exp (-(1 / X) * (k + N + 1)) := by
      have hfun : (fun k : ℕ => Real.exp (-(1 / X) * (k + N + 1))) =
          fun k : ℕ => Real.exp (-(1 / X) * (N + 1)) * Real.exp (-(1 / X) * k) := by
        funext k; rw [← Real.exp_add]; congr 1; ring
      rw [hfun]
      exact hgeo.mul_left _
    exact this.mul_left _
  have htsum := Summable.tsum_le_tsum hle hsumL hsumR
  have hmul : ∑' k : ℕ, 2 * X ^ 2 * Real.exp (-(1 / X) * (k + N + 1)) =
      2 * X ^ 2 * ∑' k : ℕ, Real.exp (-(1 / X) * (k + N + 1)) :=
    tsum_mul_left
  have hshift := tsum_exp_shift_le_t13671 hX N
  have hNge : X * (24 + 10 * Real.log (X + 2)) ≤ (N : ℝ) := Nat.le_ceil _
  have hexpN : Real.exp (-(1 / X) * N) ≤
      Real.exp (-(24 + 10 * Real.log (X + 2))) := by
    apply Real.exp_le_exp.mpr
    have : (N : ℝ) / X ≥ 24 + 10 * Real.log (X + 2) := by
      rw [ge_iff_le, le_div_iff₀ hX0]
      linarith
    have : -(1 / X) * N ≤ -(24 + 10 * Real.log (X + 2)) := by
      have : N / X = (1 / X) * N := by ring
      linarith
    linarith
  have hpow : Real.exp (-(24 + 10 * Real.log (X + 2))) =
      Real.exp (-24) * (X + 2) ^ (-(10 : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos (by linarith : 0 < X + 2)]
    congr 1
    ring
  have hsmall : 2 * X ^ 2 * (2 * X * Real.exp (-(1 / X) * N)) ≤ 8 := by
    have hcmp : Real.exp (-(1 / X) * N) ≤ Real.exp (-24) / (X + 2) ^ 10 := by
      have := hexpN
      rw [hpow] at this
      have hr : (X + 2) ^ (-(10 : ℝ)) = 1 / (X + 2) ^ 10 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
        field_simp
      rw [hr] at this
      convert this using 1
      field_simp
    have hX2 : X + 2 ≤ 2 * X := by linarith
    have hden : (X + 2) ^ 10 ≥ X ^ 3 * (X + 2) ^ 7 := by
      have : (X + 2) ^ 10 = (X + 2) ^ 3 * (X + 2) ^ 7 := by ring
      rw [this]
      gcongr
      linarith
    have hexp24 : Real.exp (-24) ≤ 1 / 1000 := by
      have : (1000 : ℝ) ≤ Real.exp 24 := by
        have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)
        nlinarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) this
    have : 4 * X ^ 3 * Real.exp (-(1 / X) * N) ≤
        4 * X ^ 3 * (Real.exp (-24) / (X + 2) ^ 10) := by
      gcongr
    have hfrac : 4 * X ^ 3 / (X + 2) ^ 10 ≤ 4 / (X + 2) ^ 7 := by
      have hpos : 0 < (X + 2) ^ 10 := by positivity
      rw [div_le_div_iff₀ hpos (by positivity)]
      have : X ^ 3 ≤ (X + 2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      nlinarith [pow_pos (by linarith : 0 < X + 2) 7]
    have h47 : 4 / (X + 2) ^ 7 ≤ 4 := by
      have : (1 : ℝ) ≤ (X + 2) ^ 7 := one_le_pow₀ (by linarith)
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    nlinarith [Real.exp_pos (-(1 / X) * N)]
  calc
    ∑' k : ℕ, massTerm_t13671 X (k + N + 1)
        ≤ ∑' k : ℕ, 2 * X ^ 2 * Real.exp (-(1 / X) * (k + N + 1)) := htsum
    _ = 2 * X ^ 2 * ∑' k : ℕ, Real.exp (-(1 / X) * (k + N + 1)) := hmul
    _ ≤ 2 * X ^ 2 * (2 * X * Real.exp (-(1 / X) * N)) := by
          gcongr
    _ ≤ 8 := hsmall

private lemma tsum_mass_le_t13671 {X : ℝ} (hX : 2 ≤ X) :
    ∑' n : ℕ, massTerm_t13671 X n ≤ 4000 * X * Real.log (X + 2) ^ 2 := by
  have hsum := summable_mass_t13671 hX
  set N := massCut_t13671 X
  have hN1 : 1 ≤ N := one_le_massCut_t13671 hX
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hrange : ∑ n ∈ range (N + 1), massTerm_t13671 X n =
      massTerm_t13671 X 0 + ∑ n ∈ Icc 1 N, massTerm_t13671 X n := by
    have h0 : 0 ∈ range (N + 1) := mem_range.mpr (Nat.succ_pos _)
    have hset : range (N + 1) = insert 0 (Icc 1 N) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hset, sum_insert]
    · simp [mem_Icc]
  have h0 : massTerm_t13671 X 0 = 1 := by
    unfold massTerm_t13671
    simp [vonMangoldt_apply]
  have hhead := mass_head_le_t13671 hX hN1
  have hlogN := log_massCut_le_t13671 hX
  have hNle := massCut_le_t13671 hX
  have hL : 1 ≤ Real.log (X + 2) := by
    have : Real.log 4 ≤ Real.log (X + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans this
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    have : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      linarith [Real.log_two_lt_d9]
    linarith
  have hhead' : ∑ n ∈ Icc 1 N, massTerm_t13671 X n ≤
      3000 * X * Real.log (X + 2) ^ 2 := by
    have hcoef : 2 * Real.log N * (Real.log 4 + 4) + 2 ≤ 80 * Real.log (X + 2) := by
      have : Real.log N ≤ 6 * Real.log (X + 2) := hlogN
      nlinarith
    have : (2 * Real.log N * (Real.log 4 + 4) + 2) * N ≤
        80 * Real.log (X + 2) * (36 * X * Real.log (X + 2)) := by
      apply mul_le_mul hcoef hNle
      · exact Nat.cast_nonneg _
      · nlinarith
    nlinarith
  have htail : ∑' k : ℕ, massTerm_t13671 X (k + (N + 1)) ≤ 8 := by
    simpa [add_assoc, add_comm, add_left_comm] using mass_tail_tsum_le_t13671 hX
  have hXL : 1 ≤ X * Real.log (X + 2) ^ 2 := by nlinarith
  calc
    ∑' n : ℕ, massTerm_t13671 X n
        = ∑ n ∈ range (N + 1), massTerm_t13671 X n +
            ∑' k : ℕ, massTerm_t13671 X (k + (N + 1)) := hsplit.symm
    _ = 1 + ∑ n ∈ Icc 1 N, massTerm_t13671 X n +
            ∑' k : ℕ, massTerm_t13671 X (k + (N + 1)) := by
          rw [hrange, h0]
          ring
    _ ≤ 1 + 3000 * X * Real.log (X + 2) ^ 2 + 8 := by
          gcongr
    _ ≤ 4000 * X * Real.log (X + 2) ^ 2 := by nlinarith

private def windowMass_t13671 (X h t : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n

private def massInd_t13671 (X h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < n ∧ (n : ℝ) - h ≤ t ∧ t < n then massTerm_t13671 X n else 0

private lemma windowMass_eq_tsum_t13671 {X h t : ℝ} (hh : 0 ≤ h) :
    windowMass_t13671 X h t = ∑' n : ℕ, massInd_t13671 X h n t := by
  have hfin : ∀ n, n ∉ Ioc ⌊t⌋₊ ⌊t + h⌋₊ → massInd_t13671 X h n t = 0 := by
    intro n hn
    unfold massInd_t13671
    split_ifs with hcond
    · have hnpos : 0 < n := hcond.1
      exact (hn ((mem_window_Ioc_iff_t13671 hh hnpos).2 ⟨hcond.2.1, hcond.2.2⟩)).elim
    · rfl
  have hmem : ∀ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massInd_t13671 X h n t = massTerm_t13671 X n := by
    intro n hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp (Nat.succ_le_of_lt (mem_Ioc.mp hn).1)
    have := (mem_window_Ioc_iff_t13671 hh hnpos).1 hn
    unfold massInd_t13671
    simp [hnpos, this.1, this.2]
  have hsupp : (Function.support fun n => massInd_t13671 X h n t) ⊆
      (Ioc ⌊t⌋₊ ⌊t + h⌋₊ : Set ℕ) := by
    intro n hn
    by_contra hnot
    exact hn (hfin n hnot)
  unfold windowMass_t13671
  rw [← tsum_eq_sum (s := Ioc ⌊t⌋₊ ⌊t + h⌋₊) (fun n hn => hfin n hn)]
  exact sum_congr rfl fun n hn => (hmem n hn).symm

private lemma massInd_eq_indicator_t13671 {X h : ℝ} {n : ℕ} (hn : 0 < n) :
    (fun t : ℝ => massInd_t13671 X h n t) =
      (Set.Ico ((n : ℝ) - h) n).indicator fun _ => massTerm_t13671 X n := by
  funext t
  unfold massInd_t13671
  by_cases ht : t ∈ Set.Ico ((n : ℝ) - h) n
  · have : (n : ℝ) - h ≤ t ∧ t < n := ht
    simp [hn, this.1, this.2, Set.indicator_of_mem ht]
  · have : ¬ ((n : ℝ) - h ≤ t ∧ t < n) := ht
    simp [Set.indicator_of_notMem ht]
    intro h1 h2
    exact (this ⟨h1, h2⟩).elim

private lemma integrable_massInd_t13671 {X h : ℝ} (n : ℕ) :
    Integrable fun t : ℝ => massInd_t13671 X h n t := by
  by_cases hn : 0 < n
  · rw [massInd_eq_indicator_t13671 hn]
    have hmeas : MeasurableSet (Set.Ico ((n : ℝ) - h) n) := measurableSet_Ico
    refine (integrable_indicator_iff hmeas).2 ?_
    exact integrableOn_const (by simp [Real.volume_Ico])
  · have : (fun t : ℝ => massInd_t13671 X h n t) = fun _ => (0 : ℝ) := by
      funext t
      unfold massInd_t13671
      simp [hn]
    rw [this]
    exact integrable_zero _ _ _

private lemma integral_massInd_t13671 {X h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 0 < n) :
    ∫ t : ℝ, massInd_t13671 X h n t = h * massTerm_t13671 X n := by
  rw [massInd_eq_indicator_t13671 hn, integral_indicator measurableSet_Ico,
    setIntegral_const]
  have hvol : (volume (Set.Ico ((n : ℝ) - h) n)).toReal = h := by
    rw [Real.volume_Ico]
    have : n - ((n : ℝ) - h) = h := by ring
    rw [this, ENNReal.toReal_ofReal hh]
  rw [hvol]
  simp [mul_comm]

private lemma windowMass_nonneg_t13671 (X h t : ℝ) : 0 ≤ windowMass_t13671 X h t :=
  sum_nonneg fun n _ => massTerm_nonneg_t13671 X n

private lemma windowMass_le_of_nonpos_t13671 {X h t : ℝ} (hX : 0 < X) (hh : 0 ≤ h)
    (ht : t ≤ 0) :
    windowMass_t13671 X h t ≤ (h + 1) ^ 3 := by
  have hcard := window_card_le_t13671 (h := h) (t := t) hh
  have hterm : ∀ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, massTerm_t13671 X n ≤ (h + 1) ^ 2 := by
    intro n hn
    have hnI := mem_Ioc.mp hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp (Nat.succ_le_of_lt hnI.1)
    have hmem := (mem_window_Ioc_iff_t13671 hh hnpos).mp hn
    have hnle : (n : ℝ) ≤ h := by linarith [hmem.1, ht]
    have hΛ : Λ n + 1 ≤ h + 1 := by
      have : Λ n ≤ (n : ℝ) :=
        vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
      linarith
    have hexp : Real.exp (-(2 / X) * n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (2 / X) * n := by positivity
        linarith)
    unfold massTerm_t13671
    have hsq : (Λ n + 1) ^ 2 ≤ (h + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΛ 2
    calc
      (Λ n + 1) ^ 2 * Real.exp (-(2 / X) * n)
          ≤ (h + 1) ^ 2 * 1 := mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _)
      _ = (h + 1) ^ 2 := by ring
  calc
    windowMass_t13671 X h t
        ≤ ∑ _n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊, (h + 1) ^ 2 := sum_le_sum hterm
    _ = ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) * (h + 1) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (h + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (h + 1) ^ 3 := by ring

private lemma windowMass_le_of_pos_t13671 {X h t : ℝ} (hX : 0 < X) (hh : 0 ≤ h)
    (ht : 0 < t) :
    windowMass_t13671 X h t ≤
      (h + 1) * (t + h + 1) ^ 2 * Real.exp (-(2 / X) * t) := by
  have hcard := window_card_le_t13671 (h := h) (t := t) hh
  have hterm : ∀ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
      massTerm_t13671 X n ≤ (t + h + 1) ^ 2 * Real.exp (-(2 / X) * t) := by
    intro n hn
    have hnI := mem_Ioc.mp hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp (Nat.succ_le_of_lt hnI.1)
    have hmem := (mem_window_Ioc_iff_t13671 hh hnpos).mp hn
    have hnt : t < (n : ℝ) := hmem.2
    have hnle : (n : ℝ) ≤ t + h := by linarith [hmem.1]
    have hΛ : Λ n + 1 ≤ t + h + 1 := by
      have : Λ n ≤ (n : ℝ) :=
        vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
      linarith
    have hsq : (Λ n + 1) ^ 2 ≤ (t + h + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΛ 2
    have hexp : Real.exp (-(2 / X) * n) ≤ Real.exp (-(2 / X) * t) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ 2 / X := by positivity
      nlinarith
    unfold massTerm_t13671
    exact mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _)
  calc
    windowMass_t13671 X h t
        ≤ ∑ _n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            ((t + h + 1) ^ 2 * Real.exp (-(2 / X) * t)) :=
          sum_le_sum hterm
    _ = ((Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) *
          ((t + h + 1) ^ 2 * Real.exp (-(2 / X) * t)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * ((t + h + 1) ^ 2 * Real.exp (-(2 / X) * t)) := by
          apply mul_le_mul_of_nonneg_right hcard
          positivity
    _ = (h + 1) * (t + h + 1) ^ 2 * Real.exp (-(2 / X) * t) := by ring

private lemma integrable_windowMass_t13671 {X h : ℝ} (hX : 0 < X) (hh : 0 ≤ h) :
    Integrable fun t : ℝ => windowMass_t13671 X h t := by
  have hmeas : Measurable fun t : ℝ => windowMass_t13671 X h t := by
    have : (fun t : ℝ => windowMass_t13671 X h t) =
        fun t => ∑' n : ℕ, massInd_t13671 X h n t :=
      funext fun t => windowMass_eq_tsum_t13671 hh
    rw [this]
    exact Measurable.tsum fun n => by
      by_cases hn : 0 < n
      · rw [massInd_eq_indicator_t13671 hn]
        exact (measurable_const.indicator measurableSet_Ico)
      · have : (fun t : ℝ => massInd_t13671 X h n t) = fun _ => (0 : ℝ) := by
          funext t; unfold massInd_t13671; simp [hn]
        rw [this]
        exact measurable_const
  let E : ℝ → ℝ := fun t => Real.exp (-(2 / X) * t)
  have hb : 0 < 2 / X := by positivity
  have hm0 : IntegrableOn (fun t : ℝ => E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_zero, Real.rpow_one]
    ring
  have hm1 : IntegrableOn (fun t : ℝ => t * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one]
  have hm2 : IntegrableOn (fun t : ℝ => t ^ 2 * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one, ← Real.rpow_natCast]
    norm_num
  have hcomb : IntegrableOn (fun t : ℝ =>
      (h + 1) ^ 3 * (t ^ 2 * E t + 2 * (t * E t) + E t)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * E t + 2 * (t * E t) + E t)
        (Set.Ioi 0) := (hm2.add (hm1.const_mul 2)).add hm0
    exact h1.const_mul ((h + 1) ^ 3)
  have hIntPos : IntegrableOn (fun t : ℝ => windowMass_t13671 X h t) (Set.Ioi 0) := by
    apply Integrable.mono' hcomb hmeas.aestronglyMeasurable.restrict
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := ht
    have hle := windowMass_le_of_pos_t13671 hX hh ht0
    have hlin : t + h + 1 ≤ (h + 1) * (t + 1) := by nlinarith [hh, le_of_lt ht0]
    have hsq : (t + h + 1) ^ 2 ≤ (h + 1) ^ 2 * (t + 1) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ t + h + 1) hlin 2
      convert this using 1
      ring
    have hbound : windowMass_t13671 X h t ≤
        (h + 1) ^ 3 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by
      calc
        windowMass_t13671 X h t
            ≤ (h + 1) * (t + h + 1) ^ 2 * E t := hle
        _ ≤ (h + 1) * ((h + 1) ^ 2 * (t + 1) ^ 2) * E t := by
              gcongr
        _ = (h + 1) ^ 3 * ((t + 1) ^ 2 * E t) := by ring
        _ = (h + 1) ^ 3 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by ring
    rwa [Real.norm_eq_abs, abs_of_nonneg (windowMass_nonneg_t13671 X h t)]
  have hzero : ∀ t : ℝ, t < 1 - h → windowMass_t13671 X h t = 0 := by
    intro t ht
    have hfloor : ⌊t + h⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hempty : Ioc ⌊t⌋₊ 0 = ∅ := Ioc_eq_empty_of_le (Nat.zero_le _)
    unfold windowMass_t13671
    rw [hfloor, hempty]
    simp
  have hIntNeg : IntegrableOn (fun t : ℝ => windowMass_t13671 X h t) (Set.Iio (1 - h)) := by
    have hEq : (fun t : ℝ => windowMass_t13671 X h t) =ᵐ[
        volume.restrict (Set.Iio (1 - h))] fun _ => (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Iio]
      filter_upwards with t ht
      exact hzero t ht
    exact integrableOn_zero.congr_fun_ae hEq.symm
  have hIntMid : IntegrableOn (fun t : ℝ => windowMass_t13671 X h t)
      (Set.Icc (1 - h) 0) := by
    apply IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable.restrict
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (windowMass_nonneg_t13671 X h t)]
    exact windowMass_le_of_nonpos_t13671 hX hh ht.2
  have hIic : IntegrableOn (fun t : ℝ => windowMass_t13671 X h t) (Set.Iic 0) := by
    by_cases hle : 1 - h ≤ 0
    · have hunion : Set.Iio (1 - h) ∪ Set.Icc (1 - h) 0 = Set.Iic 0 := by
        ext t
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
        constructor
        · rintro (h1 | ⟨_, h2⟩)
          · exact le_trans (le_of_lt h1) hle
          · exact h2
        · intro ht
          by_cases hc : t < 1 - h
          · exact Or.inl hc
          · exact Or.inr ⟨le_of_not_gt hc, ht⟩
      rw [← hunion]
      exact hIntNeg.union hIntMid
    · push_neg at hle
      apply hIntNeg.mono_set
      intro t ht
      simp only [Set.mem_Iic] at ht
      simp only [Set.mem_Iio]
      linarith
  have huniv : IntegrableOn (fun t : ℝ => windowMass_t13671 X h t)
      (Set.univ : Set ℝ) := by
    have hset : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← hset]
    exact hIic.union hIntPos
  exact integrableOn_univ.mp huniv

private lemma integral_windowMass_t13671 {X h : ℝ} (hX : 2 ≤ X) (hh : 0 ≤ h) :
    ∫ t : ℝ, windowMass_t13671 X h t =
      h * ∑' n : ℕ, massTerm_t13671 X n := by
  have hX0 : 0 < X := by linarith
  have hint : ∀ n, Integrable fun t : ℝ => massInd_t13671 X h n t :=
    fun n => integrable_massInd_t13671 n
  have hsum_int : Summable fun n : ℕ =>
      ∫ t : ℝ, ‖massInd_t13671 X h n t‖ := by
    have hmass := summable_mass_t13671 hX
    refine (hmass.mul_left h).of_norm_bounded_eventually ?_
    refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hnpos : 0 < n := hn
    have heq : (fun t : ℝ => ‖massInd_t13671 X h n t‖) =
        fun t => massInd_t13671 X h n t := by
      funext t
      have : 0 ≤ massInd_t13671 X h n t := by
        unfold massInd_t13671
        split_ifs <;> simp [massTerm_nonneg_t13671]
      rw [Real.norm_eq_abs, abs_of_nonneg this]
    rw [heq, integral_massInd_t13671 hh hnpos]
    have : 0 ≤ h * massTerm_t13671 X n :=
      mul_nonneg hh (massTerm_nonneg_t13671 X n)
    rw [Real.norm_eq_abs, abs_of_nonneg this]
  have hswap := integral_tsum_of_summable_integral_norm hint hsum_int
  have heq : (fun t : ℝ => ∑' n : ℕ, massInd_t13671 X h n t) =
      fun t => windowMass_t13671 X h t :=
    funext fun t => (windowMass_eq_tsum_t13671 hh).symm
  have hint0 : ∫ t : ℝ, massInd_t13671 X h 0 t = 0 := by
    have : (fun t : ℝ => massInd_t13671 X h 0 t) = fun _ => (0 : ℝ) := by
      funext t; unfold massInd_t13671; simp
    rw [this]
    simp
  calc
    ∫ t : ℝ, windowMass_t13671 X h t
        = ∫ t : ℝ, ∑' n : ℕ, massInd_t13671 X h n t := by rw [heq]
    _ = ∑' n : ℕ, ∫ t : ℝ, massInd_t13671 X h n t := hswap.symm
    _ = ∑' n : ℕ, h * massTerm_t13671 X n := by
          refine tsum_congr fun n => ?_
          by_cases hn : 0 < n
          · exact integral_massInd_t13671 hh hn
          · have : n = 0 := Nat.eq_zero_of_not_pos hn
            subst this
            simp [hint0]
    _ = h * ∑' n : ℕ, massTerm_t13671 X n := tsum_mul_left

private lemma integral_smoothed_sq_le_small_t13671 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h : ℝ} (hX : 2 ≤ X) (hh : 1 / 2 ≤ h)
    (hsmall : h ≤ 2) :
    (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
      12000 * X * h * Real.log (X + 2) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hintW := integrable_smoothedWindow_sq_t13671 χ hX0 hh0
  have hintM := integrable_windowMass_t13671 hX0 hh0
  have hpt : ∀ t, ‖smoothedWindow χ X h t‖ ^ 2 ≤
      (h + 1) * windowMass_t13671 X h t := by
    intro t
    simpa [windowMass_t13671] using
      window_norm_sq_le_mass_sum_t13671 χ hX0 hh0
  have hmono : (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
      ∫ t : ℝ, (h + 1) * windowMass_t13671 X h t :=
    integral_mono hintW (hintM.const_mul _) hpt
  have hmul : (∫ t : ℝ, (h + 1) * windowMass_t13671 X h t) =
      (h + 1) * ∫ t : ℝ, windowMass_t13671 X h t :=
    integral_const_mul _ _
  have hintEq := integral_windowMass_t13671 hX hh0
  have hmass := tsum_mass_le_t13671 hX
  have hh1 : h + 1 ≤ 3 := by linarith
  have hmass0 : 0 ≤ ∑' n : ℕ, massTerm_t13671 X n :=
    tsum_nonneg fun n => massTerm_nonneg_t13671 X n
  calc
    (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2)
        ≤ ∫ t : ℝ, (h + 1) * windowMass_t13671 X h t := hmono
    _ = (h + 1) * ∫ t : ℝ, windowMass_t13671 X h t := hmul
    _ = (h + 1) * (h * ∑' n : ℕ, massTerm_t13671 X n) := by rw [hintEq]
    _ ≤ 3 * (h * (4000 * X * Real.log (X + 2) ^ 2)) := by
          gcongr
    _ = 12000 * X * h * Real.log (X + 2) ^ 2 := by ring

/-- LEAF: HARD. Kaczorowski, Perelli and Pintz 1993 page 278 display 7,
with the exponential weight from Languasco and Perelli 1996 pages 359 and 360.
The Selberg integral of the centered character window runs over the real line.
CONDITIONAL on Dirichlet GRH. -/
theorem leaf_selberg_smoothed (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          C * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  refine ⟨12000, by norm_num, ?_⟩
  intro X h hX hh hhX q _ hq χ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hlog : Real.log (X + 2) ≤ Real.log (2 * (q : ℝ) * X) := by
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlog0 : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
  have hsq : Real.log (X + 2) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  by_cases hsmall : h ≤ 2
  · have hbd := integral_smoothed_sq_le_small_t13671 χ hX hh hsmall
    have hXh : 0 ≤ 12000 * X * h := by positivity
    calc
      (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2)
          ≤ 12000 * X * h * Real.log (X + 2) ^ 2 := hbd
      _ ≤ 12000 * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hXh
  · -- Large windows need the GRH mean square of Saffari-Vaughan Lemma 6.
    -- Pointwise GRH and the Cauchy mass bound lose a factor h or extra logs.
    have _ := hG
    have _ := hhX
    have _ := hq
    sorry

private lemma norm_window_term_le_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℝ) (n : ℕ) :
    ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ)‖ ≤
      ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) := by
  have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hΛ0 : 0 ≤ Λ n := vonMangoldt_nonneg
  have hΛ : Λ n ≤ (n : ℝ) :=
    vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  have hpr : ‖principal χ‖ ≤ 1 := by
    unfold principal
    split_ifs <;> norm_num
  have hcoef : ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖ ≤
      (n : ℝ) + 1 := by
    calc
      ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖
          ≤ ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q))‖ + ‖principal χ‖ :=
            norm_sub_le _ _
      _ = (Λ n) * ‖χ (n : ZMod q)‖ + ‖principal χ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
      _ ≤ (n : ℝ) * 1 + 1 := by
            exact add_le_add (mul_le_mul hΛ hχ (norm_nonneg _) (Nat.cast_nonneg n)) hpr
      _ = (n : ℝ) + 1 := by ring
  calc
    ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ)‖
        = ‖(((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ)‖ *
            Real.exp (-(n : ℝ) / X) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
    _ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

private lemma norm_smoothedWindow_le_nonneg_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h t : ℝ} (hX : 0 < X) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖smoothedWindow χ X h t‖ ≤
      (h + 1) * (t + h + 1) * Real.exp (-t / X) := by
  classical
  let a : ℕ := ⌊t⌋₊
  let b : ℕ := ⌊t + h⌋₊
  let c : ℕ → ℂ := fun n =>
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have ha_le : (a : ℝ) ≤ t := Nat.floor_le ht
  have hb_le : (b : ℝ) ≤ t + h := Nat.floor_le (by linarith)
  have ht_lt_a : t < (a : ℝ) + 1 := Nat.lt_floor_add_one t
  have hcard_real : ((b - a : ℕ) : ℝ) ≤ h + 1 := by
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub hab]
    linarith
  have hsum_eq : smoothedWindow χ X h t = ∑ n ∈ Finset.Ioc a b, c n := rfl
  have hcard : ((Finset.Ioc a b).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc]
    exact hcard_real
  calc
    ‖smoothedWindow χ X h t‖
        = ‖∑ n ∈ Finset.Ioc a b, c n‖ := by rw [hsum_eq]
    _ ≤ ∑ n ∈ Finset.Ioc a b, ‖c n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc a b,
          (((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X)) := by
        apply Finset.sum_le_sum
        intro n hn
        exact norm_window_term_le_r8f3w χ X n
    _ ≤ ∑ n ∈ Finset.Ioc a b,
          ((t + h + 1) * Real.exp (-t / X)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnI := Finset.mem_Ioc.mp hn
        have hna : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnI.1
        have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnI.2
        have hnt : t < (n : ℝ) := lt_of_lt_of_le ht_lt_a hna
        have hnle : (n : ℝ) ≤ t + h := le_trans hnb hb_le
        have hexp : Real.exp (-(n : ℝ) / X) ≤ Real.exp (-t / X) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (le_of_lt hnt) hX.le
        apply mul_le_mul
        · linarith
        · exact hexp
        · exact (Real.exp_pos _).le
        · have : 0 ≤ t + h + 1 := by linarith
          exact this
    _ = ((Finset.Ioc a b).card : ℝ) *
          ((t + h + 1) * Real.exp (-t / X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * ((t + h + 1) * Real.exp (-t / X)) := by
        apply mul_le_mul_of_nonneg_right hcard
        have h1 : 0 ≤ t + h + 1 := by linarith
        positivity
    _ = (h + 1) * (t + h + 1) * Real.exp (-t / X) := by ring

private lemma norm_smoothedWindow_le_nonpos_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h t : ℝ} (hX : 0 < X) (hh : 0 ≤ h) (ht : t ≤ 0) :
    ‖smoothedWindow χ X h t‖ ≤ (h + 1) ^ 2 := by
  classical
  let a : ℕ := ⌊t⌋₊
  let b : ℕ := ⌊t + h⌋₊
  let c : ℕ → ℂ := fun n =>
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)
  have ha0 : a = 0 := by
    apply Nat.floor_eq_zero.mpr
    linarith
  have hbh : (b : ℝ) ≤ h := by
    by_cases hth : 0 ≤ t + h
    · have h1 : (b : ℝ) ≤ t + h := Nat.floor_le hth
      have h2 : t + h ≤ h := by linarith
      linarith
    · push_neg at hth
      have hb0 : b = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hb0]
      simpa using hh
  have hsum_eq : smoothedWindow χ X h t = ∑ n ∈ Finset.Ioc a b, c n := rfl
  have hcard : ((Finset.Ioc a b).card : ℝ) ≤ h := by
    rw [Nat.card_Ioc]
    have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ b)]
    rw [hba, ha0]
    simpa using hbh
  have hterm_bound (n : ℕ) (hn : n ∈ Finset.Ioc a b) :
      ‖c n‖ ≤ h + 1 := by
    have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have h1 : (n : ℝ) + 1 ≤ h + 1 := by linarith
    have hexp : Real.exp (-(n : ℝ) / X) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have : -(n : ℝ) / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hX.le
      exact this
    calc
      ‖c n‖ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) :=
        norm_window_term_le_r8f3w χ X n
      _ ≤ ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ h + 1 := by simpa using h1
  have hnorm : ‖smoothedWindow χ X h t‖ ≤
      ∑ n ∈ Finset.Ioc a b, ‖c n‖ := by
    calc
      ‖smoothedWindow χ X h t‖ = ‖∑ n ∈ Finset.Ioc a b, c n‖ := by rw [hsum_eq]
      _ ≤ ∑ n ∈ Finset.Ioc a b, ‖c n‖ := norm_sum_le _ _
  calc
    ‖smoothedWindow χ X h t‖ ≤ ∑ n ∈ Finset.Ioc a b, ‖c n‖ := hnorm
    _ ≤ ∑ _n ∈ Finset.Ioc a b, (h + 1) :=
      Finset.sum_le_sum (fun n hn => hterm_bound n hn)
    _ = ((Finset.Ioc a b).card : ℝ) * (h + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ h * (h + 1) := by
      apply mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ (h + 1) ^ 2 := by nlinarith [hh]

private lemma integrable_smoothedWindow_sq_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h : ℝ} (hX : 0 < X) (hh : 0 ≤ h) :
    Integrable (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2) := by
  classical
  let c : ℕ → ℂ := fun n =>
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)
  let P : ℕ → ℂ := fun m => ∑ n ∈ Finset.range (m + 1), c n
  have hPmeas : Measurable P := measurable_of_countable P
  have hW_eq : (fun t : ℝ => smoothedWindow χ X h t) =
      fun t => P ⌊t + h⌋₊ - P ⌊t⌋₊ := by
    funext t
    have hab : ⌊t⌋₊ ≤ ⌊t + h⌋₊ := Nat.floor_mono (by linarith)
    have hIoc : Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊ =
        Finset.range (⌊t + h⌋₊ + 1) \ Finset.range (⌊t⌋₊ + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hsub : Finset.range (⌊t⌋₊ + 1) ⊆ Finset.range (⌊t + h⌋₊ + 1) :=
      Finset.range_mono (by omega)
    dsimp only [smoothedWindow, P]
    rw [hIoc]
    have hsdiff := Finset.sum_sdiff hsub (f := c)
    rw [← hsdiff, add_sub_cancel_right]
  have hWmeas : Measurable (fun t : ℝ => smoothedWindow χ X h t) := by
    rw [hW_eq]
    exact (hPmeas.comp ((measurable_id.add measurable_const).nat_floor)).sub
      (hPmeas.comp measurable_id.nat_floor)
  have hmeas_sq : AEStronglyMeasurable (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      volume := (hWmeas.norm.pow_const 2).aestronglyMeasurable
  let E : ℝ → ℝ := fun t => Real.exp (-(2 / X) * t)
  have hEpos : ∀ t : ℝ, 0 ≤ E t := fun t => (Real.exp_pos _).le
  have hb : 0 < 2 / X := by positivity
  have hm0 : IntegrableOn (fun t : ℝ => E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_zero, Real.rpow_one]
    ring
  have hm1 : IntegrableOn (fun t : ℝ => t * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one]
  have hm2 : IntegrableOn (fun t : ℝ => t ^ 2 * E t) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 2 / X)
      (by norm_num) (by norm_num) hb
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [E]
    rw [Real.rpow_one, ← Real.rpow_natCast]
    norm_num
  have hcomb : IntegrableOn (fun t : ℝ =>
      (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * E t + 2 * (t * E t) + E t)
        (Set.Ioi 0) := by
      exact (hm2.add (hm1.const_mul 2)).add hm0
    exact h1.const_mul ((h + 1) ^ 4)
  have hbound_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖‖smoothedWindow χ X h t‖ ^ 2‖ ≤
        (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have h1 := norm_smoothedWindow_le_nonneg_r8f3w χ hX hh ht0
    have hh1 : 0 ≤ h + 1 := by linarith
    have hle_lin : t + h + 1 ≤ (h + 1) * (t + 1) := by nlinarith [ht0, hh]
    have h1' : ‖smoothedWindow χ X h t‖ ≤
        (h + 1) ^ 2 * (t + 1) * Real.exp (-t / X) := by
      calc
        ‖smoothedWindow χ X h t‖ ≤
            (h + 1) * (t + h + 1) * Real.exp (-t / X) := h1
        _ ≤ (h + 1) * ((h + 1) * (t + 1)) * Real.exp (-t / X) := by
          apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_lin hh1) (Real.exp_pos _).le
        _ = (h + 1) ^ 2 * (t + 1) * Real.exp (-t / X) := by ring
    have heqexp : Real.exp (-t / X) * Real.exp (-t / X) = E t := by
      dsimp only [E]
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hsq : ‖smoothedWindow χ X h t‖ ^ 2 ≤
        ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := by
      calc
        ‖smoothedWindow χ X h t‖ ^ 2 ≤
            ((h + 1) ^ 2 * (t + 1) * Real.exp (-t / X)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1' 2
        _ = ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := by
          rw [mul_pow, mul_pow]
          have hsqexp : Real.exp (-t / X) ^ 2 =
              Real.exp (-t / X) * Real.exp (-t / X) := by ring
          rw [hsqexp, heqexp]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hring : ((h + 1) ^ 2 * (t + 1)) ^ 2 =
        (h + 1) ^ 4 * (t + 1) ^ 2 := by ring
    calc
      ‖smoothedWindow χ X h t‖ ^ 2 ≤
          ((h + 1) ^ 2 * (t + 1)) ^ 2 * E t := hsq
      _ = (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t) := by
        rw [hring]
        ring
  have hIntPos : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Ioi 0) := by
    apply Integrable.mono' hcomb (hmeas_sq.restrict)
    change ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖‖smoothedWindow χ X h t‖ ^ 2‖ ≤
        (h + 1) ^ 4 * (t ^ 2 * E t + 2 * (t * E t) + E t)
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    exact hbound_pos t ht
  have hzero_neg : ∀ t : ℝ, t < 1 - h → smoothedWindow χ X h t = 0 := by
    intro t ht
    have hfloor : ⌊t + h⌋₊ = 0 := by
      apply Nat.floor_eq_zero.mpr
      linarith
    have hempty : Finset.Ioc ⌊t⌋₊ 0 = ∅ :=
      Finset.Ioc_eq_empty_of_le (Nat.zero_le _)
    dsimp only [smoothedWindow]
    rw [hfloor, hempty]
    simp
  have hIntNegTail : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Iio (1 - h)) := by
    have hEq : (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2) =ᵐ[
        volume.restrict (Set.Iio (1 - h))] fun _ => (0 : ℝ) := by
      change ∀ᵐ t ∂(volume.restrict (Set.Iio (1 - h))),
        ‖smoothedWindow χ X h t‖ ^ 2 = (0 : ℝ)
      rw [ae_restrict_iff' measurableSet_Iio]
      filter_upwards with t ht
      rw [hzero_neg t ht]
      simp
    exact MeasureTheory.integrableOn_zero.congr_fun_ae hEq.symm
  have hIntMid : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Icc (1 - h) 0) := by
    apply IntegrableOn.of_bound (by simp) hmeas_sq.restrict
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbnd := norm_smoothedWindow_le_nonpos_r8f3w χ hX hh ht.2
    calc
      ‖smoothedWindow χ X h t‖ ^ 2 ≤ ((h + 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbnd 2
      _ = (h + 1) ^ 4 := by ring
  have hIic : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.Iic 0) := by
    by_cases hle : 1 - h ≤ 0
    · have hunion : Set.Iio (1 - h) ∪ Set.Icc (1 - h) 0 = Set.Iic 0 := by
        ext t
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact le_trans (le_of_lt h1) hle
          · exact h2
        · intro ht
          by_cases hc : t < 1 - h
          · exact Or.inl hc
          · exact Or.inr ⟨le_of_not_gt hc, ht⟩
      rw [← hunion]
      exact hIntNegTail.union hIntMid
    · push_neg at hle
      apply hIntNegTail.mono_set
      intro t ht
      simp only [Set.mem_Iic] at ht
      simp only [Set.mem_Iio]
      linarith
  have huniv : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X h t‖ ^ 2)
      (Set.univ : Set ℝ) := by
    have hset : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← hset]
    exact hIic.union hIntPos
  exact integrableOn_univ.mp huniv

private lemma norm_inv_exp_sub_one_sub_inv_le_r8f3w {s : ℂ}
    (hsre : 0 < s.re) (hsim : |s.im| ≤ Real.pi) :
    ‖(Complex.exp s - 1)⁻¹ - s⁻¹‖ ≤ 10 := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp at hsre
  by_cases hsmall : ‖s‖ ≤ 1 / 2
  · have hsub := Complex.norm_exp_sub_one_sub_id_le
      (le_trans hsmall (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have htri : ‖s‖ ≤ ‖Complex.exp s - 1‖ + ‖s‖ ^ 2 := by
      calc
        ‖s‖ = ‖(Complex.exp s - 1) - (Complex.exp s - 1 - s)‖ := by ring_nf
        _ ≤ ‖Complex.exp s - 1‖ + ‖Complex.exp s - 1 - s‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp s - 1‖ + ‖s‖ ^ 2 := add_le_add_right hsub _
    have hsqle : ‖s‖ ^ 2 ≤ ‖s‖ / 2 := by
      have hn := norm_nonneg s
      nlinarith [hn, hsmall]
    have hlow : ‖s‖ / 2 ≤ ‖Complex.exp s - 1‖ := by linarith
    have hpos_s : 0 < ‖s‖ := norm_pos_iff.mpr hsne
    have hlowpos : 0 < ‖Complex.exp s - 1‖ := by linarith
    have hne1 : Complex.exp s - 1 ≠ 0 := norm_pos_iff.mp hlowpos
    have hdiff : (Complex.exp s - 1)⁻¹ - s⁻¹ =
        (s - (Complex.exp s - 1)) / ((Complex.exp s - 1) * s) := by
      field_simp [hne1, hsne]
    rw [hdiff, norm_div, norm_mul]
    have hnum : ‖s - (Complex.exp s - 1)‖ ≤ ‖s‖ ^ 2 := by
      have h1 : s - (Complex.exp s - 1) = -(Complex.exp s - 1 - s) := by ring
      rw [h1, norm_neg]
      exact hsub
    have hdenpos : 0 < ‖Complex.exp s - 1‖ * ‖s‖ := mul_pos hlowpos hpos_s
    have hmidpos : 0 < (‖s‖ / 2) * ‖s‖ := by positivity
    calc
      ‖s - (Complex.exp s - 1)‖ / (‖Complex.exp s - 1‖ * ‖s‖)
          ≤ ‖s‖ ^ 2 / ((‖s‖ / 2) * ‖s‖) := by
        apply div_le_div₀ (sq_nonneg _) hnum hmidpos
        nlinarith [hlow, hpos_s]
      _ = 2 := by
        have hs0 : ‖s‖ ≠ 0 := ne_of_gt hpos_s
        field_simp [hs0]
      _ ≤ 10 := by norm_num
  · have hlarge : (1 / 2 : ℝ) < ‖s‖ := lt_of_not_ge hsmall
    have hlowE : (1 / 8 : ℝ) ≤ ‖Complex.exp s - 1‖ := by
      by_cases hb : |s.im| < 1 / 4
      · have hnormSq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        have hb2 : s.im ^ 2 < (1 / 16 : ℝ) := by
          have h := abs_lt.mp hb
          nlinarith [h.1, h.2]
        have hl2 : (1 / 4 : ℝ) < ‖s‖ ^ 2 := by
          have hn := norm_nonneg s
          nlinarith [hlarge, hn]
        have ha2 : (3 / 16 : ℝ) < s.re ^ 2 := by linarith
        have ha_gt : (1 / 3 : ℝ) < s.re := by
          by_contra hle
          push_neg at hle
          have hsq : s.re ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
            nlinarith [hsre.le, hle]
          norm_num at hsq
          linarith
        have htri : ‖Complex.exp s‖ - 1 ≤ ‖Complex.exp s - 1‖ := by
          simpa using norm_sub_norm_le (Complex.exp s) (1 : ℂ)
        have hexpnorm : ‖Complex.exp s‖ = Real.exp s.re := Complex.norm_exp s
        have hexpge : s.re + 1 ≤ Real.exp s.re := Real.add_one_le_exp s.re
        linarith
      · have hb4 : (1 / 4 : ℝ) ≤ |s.im| := le_of_not_gt hb
        by_cases hbigb : Real.pi / 2 ≤ |s.im|
        · have hcosabs : Real.cos |s.im| ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hbigb (by linarith [hsim])
          have hcos : Real.cos s.im ≤ 0 := by
            have h := Real.cos_abs s.im
            rwa [← h]
          have hre_eq : (Complex.exp s - 1).re =
              Real.exp s.re * Real.cos s.im - 1 := by
            rw [Complex.sub_re, Complex.one_re, Complex.exp_re]
          have hre_le : (Complex.exp s - 1).re ≤ -1 := by
            rw [hre_eq]
            have hprod : Real.exp s.re * Real.cos s.im ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
            linarith
          have hre_nonpos : (Complex.exp s - 1).re ≤ 0 := by linarith
          have habsre : 1 ≤ |(Complex.exp s - 1).re| := by
            rw [abs_of_nonpos hre_nonpos]
            linarith
          calc
            (1 / 8 : ℝ) ≤ 1 := by norm_num
            _ ≤ |(Complex.exp s - 1).re| := habsre
            _ ≤ ‖Complex.exp s - 1‖ := Complex.abs_re_le_norm _
        · have hblt : |s.im| < Real.pi / 2 := lt_of_not_ge hbigb
          have hsinabs : |Real.sin s.im| = Real.sin |s.im| :=
            Real.abs_sin_eq_sin_abs_of_abs_le_pi hsim
          have hsin_low : 1 / (2 * Real.pi) ≤ Real.sin |s.im| := by
            have hmul := Real.mul_le_sin (x := |s.im|) (abs_nonneg _) (le_of_lt hblt)
            have hstep : (2 / Real.pi) * (1 / 4) ≤ (2 / Real.pi) * |s.im| :=
              mul_le_mul_of_nonneg_left hb4 (by positivity)
            have hcalc : (2 / Real.pi) * (1 / 4) = 1 / (2 * Real.pi) := by
              field_simp
              ring
            linarith
          have hquad : (1 / 8 : ℝ) ≤ 1 / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [Real.pi_pos, Real.pi_le_four]
          have hsinabs2 : (1 / 8 : ℝ) ≤ |Real.sin s.im| := by
            rw [hsinabs]
            exact le_trans hquad hsin_low
          have him_eq : (Complex.exp s - 1).im =
              Real.exp s.re * Real.sin s.im := by
            rw [Complex.sub_im, Complex.one_im, Complex.exp_im, sub_zero]
          have himabs : (1 / 8 : ℝ) ≤ |(Complex.exp s - 1).im| := by
            rw [him_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp1 : (1 : ℝ) ≤ Real.exp s.re := Real.one_le_exp hsre.le
            calc
              (1 / 8 : ℝ) = 1 * (1 / 8) := by ring
              _ ≤ Real.exp s.re * |Real.sin s.im| :=
                mul_le_mul hexp1 hsinabs2 (by positivity) (by positivity)
          exact le_trans himabs (Complex.abs_im_le_norm _)
    have hne1 : Complex.exp s - 1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hlowE)
    have hinv1 : ‖(Complex.exp s - 1)⁻¹‖ ≤ 8 := by
      rw [norm_inv]
      have hEpos : 0 < ‖Complex.exp s - 1‖ :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hlowE
      rw [show ‖Complex.exp s - 1‖⁻¹ = 1 / ‖Complex.exp s - 1‖ by rw [one_div]]
      exact (div_le_iff₀ hEpos).mpr (by linarith)
    have hinv2 : ‖s⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hsne
      rw [show ‖s‖⁻¹ = 1 / ‖s‖ by rw [one_div]]
      exact (div_le_iff₀ hsnorm).mpr (by linarith)
    calc
      ‖(Complex.exp s - 1)⁻¹ - s⁻¹‖
          ≤ ‖(Complex.exp s - 1)⁻¹‖ + ‖s⁻¹‖ := norm_sub_le _ _
      _ ≤ 8 + 2 := add_le_add hinv1 hinv2
      _ = 10 := by norm_num

private lemma phase_nat_mul_r8f3w (n : ℕ) (x : ℝ) :
    phase ((n : ℝ) * x) = phase x ^ n := by
  induction n with
  | zero => simp [phase_zero_r8f3w]
  | succ n ih =>
    have hcast : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have harg : ((n : ℝ) + 1) * x = (n : ℝ) * x + x := by ring
    rw [harg, phase_add_r8f3w, ih, pow_succ]

private lemma phase_nat_int_r8f3w (n : ℕ) : phase (n : ℝ) = 1 := by
  have h : ((n : ℕ) : ℝ) = ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h]
  exact phase_int_r8f3w (n : ℤ)

private lemma principal_mass_le_r8f3w {X ξ : ℝ} (hX : 0 < X) (hξ : 0 ≤ ξ) :
    (∫ η in (-ξ)..ξ,
      ‖1 / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))‖ ^ 2) ≤ X := by
  have hn : X⁻¹ ≠ 0 := inv_ne_zero hX.ne'
  have he (η : ℝ) :
      ‖1 / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))‖ ^ 2 =
        ((X⁻¹) ^ 2 + (2 * Real.pi * η) ^ 2)⁻¹ := by
    rw [one_div, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => ((X⁻¹) ^ 2 + t ^ 2)⁻¹)
    (c := 2 * Real.pi) (by positivity)]
  rw [integral_inv_sq_add_sq hn]
  simp only [smul_eq_mul, inv_inv]
  have ha := Real.arctan_lt_pi_div_two (2 * Real.pi * ξ / X⁻¹)
  have hb := Real.neg_pi_div_two_lt_arctan (2 * Real.pi * -ξ / X⁻¹)
  have hscale : 0 < (2 * Real.pi)⁻¹ * X := by positivity
  have hh := mul_le_mul_of_nonneg_left (show
      Real.arctan (2 * Real.pi * ξ / X⁻¹) -
        Real.arctan (2 * Real.pi * -ξ / X⁻¹) ≤ Real.pi by linarith) hscale.le
  have hp : (2 * Real.pi)⁻¹ * X * Real.pi = X / 2 := by field_simp
  nlinarith

private lemma phase_eq_cos_sin_r8f3w (x : ℝ) :
    phase x = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
  unfold phase
  rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
  have hre : (2 * Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  have him : (2 * Real.pi * Complex.I * (x : ℂ)).im = 2 * Real.pi * x := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, him]
  simp

private lemma exp_laplace_mul_geom_r8f3w {X η : ℝ} (hX : 0 < X) :
    Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) *
      ((Real.exp (-1 / X) : ℂ) * phase η) = 1 := by
  let s : ℂ := (X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)
  have hre : s.re = X⁻¹ := by
    dsimp [s]
    simp [Complex.mul_re, Complex.mul_im]
  have him : s.im = -(2 * Real.pi * η) := by
    dsimp [s]
    simp [Complex.mul_re, Complex.mul_im]
  have h_exp_s : Complex.exp s =
      ((Real.exp X⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (phase η) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
    rw [hre, him]
    have h1 : Complex.exp ((X⁻¹ : ℝ) : ℂ) = ((Real.exp X⁻¹ : ℝ) : ℂ) := by
      exact (Complex.ofReal_exp X⁻¹).symm
    rw [h1]
    have harg : ((-(2 * Real.pi * η) : ℝ) : ℂ) = -((2 * Real.pi * η : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hphase := phase_eq_cos_sin_r8f3w η
    rw [hphase, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  dsimp [s] at h_exp_s
  rw [h_exp_s]
  have hphase_abs : (starRingEnd ℂ) (phase η) * phase η = 1 := by
    have h := Complex.mul_conj (phase η)
    rw [Complex.normSq_eq_norm_sq, norm_phase_r8f3w] at h
    simpa [mul_comm] using h
  have hr : Real.exp X⁻¹ * Real.exp (-1 / X) = 1 := by
    rw [← Real.exp_add]
    have : X⁻¹ + -1 / X = 0 := by field_simp [hX.ne']; ring
    rw [this, Real.exp_zero]
  calc
    ((Real.exp X⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (phase η) *
        ((Real.exp (-1 / X) : ℂ) * phase η)
        = (((Real.exp X⁻¹ * Real.exp (-1 / X) : ℝ) : ℂ) *
            ((starRingEnd ℂ) (phase η) * phase η)) := by
          push_cast
          ring
    _ = 1 := by rw [hr, hphase_abs]; norm_num

private lemma try_tsum_exp_phase_eq_r8f3w {X η : ℝ} (hX : 0 < X) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else
      (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) =
      (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ := by
  let r : ℝ := Real.exp (-1 / X)
  let z : ℂ := (r : ℂ) * phase η
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_phase_r8f3w, mul_one]
  have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; exact hr1
  have hsumz : Summable (fun n : ℕ => z ^ n) :=
    summable_geometric_of_norm_lt_one hz_lt
  let d : ℕ → ℂ := fun n => if n = 0 then 0 else
      (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)
  have hd_eq : ∀ n : ℕ, d n = z ^ n - (if n = 0 then (1 : ℂ) else 0) := by
    intro n
    cases n with
    | zero => simp [d]
    | succ m =>
      simp only [d, Nat.succ_ne_zero, if_false, sub_zero]
      have hexp : Real.exp ((-(((m + 1 : ℕ) : ℝ)) / X)) = r ^ (m + 1) := by
        dsimp [r]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      have hexpC : ((Real.exp ((-(((m + 1 : ℕ) : ℝ)) / X)) : ℝ) : ℂ) =
          ((r ^ (m + 1) : ℝ) : ℂ) := by rw [hexp]
      have hphase := phase_nat_mul_r8f3w (m + 1) η
      rw [hexpC, hphase]
      dsimp [z]
      rw [mul_pow, Complex.ofReal_pow]
  let delta0 : ℕ → ℂ := fun n => if n = 0 then (1 : ℂ) else 0
  have hdelta_sum : Summable delta0 := (hasSum_ite_eq 0 (1 : ℂ)).summable
  have hd_sum : Summable d := by
    have heqfun : d = fun n => z ^ n - delta0 n := funext hd_eq
    rw [heqfun]
    exact hsumz.sub hdelta_sum
  have htsum_d :
      (∑' n : ℕ, d n) = (1 - z)⁻¹ - 1 := by
    have heqfun : d = fun n => z ^ n - delta0 n := funext hd_eq
    rw [heqfun, hsumz.tsum_sub hdelta_sum, tsum_geometric_of_norm_lt_one hz_lt]
    have hdelta_tsum : (∑' n : ℕ, delta0 n) = (1 : ℂ) := by
      simpa [delta0] using (tsum_ite_eq (alpha := ℕ) 0 (fun _ => (1 : ℂ)))
    rw [hdelta_tsum]
  have hez := exp_laplace_mul_geom_r8f3w (η := η) hX
  change Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) * z = 1 at hez
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero] at hez
    norm_num at hez
  have hez1 : Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) ≠ 1 := by
    intro he1
    have hn := congrArg norm he1
    rw [Complex.norm_exp] at hn
    have hre : (((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))).re = X⁻¹ := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre] at hn
    have hgt : (1 : ℝ) < Real.exp X⁻¹ := Real.one_lt_exp_iff.mpr (inv_pos.mpr hX)
    simp at hn
    linarith
  have hz_ne1 : 1 - z ≠ 0 := by
    intro h1
    have hzeq : z = 1 := by linear_combination -h1
    rw [hzeq, mul_one] at hez
    exact hez1 hez
  have hene1 : Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1 ≠ 0 := by
    intro h0
    exact hez1 (sub_eq_zero.mp h0)
  have hprod : (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1) * z =
      1 - z := by
    rw [sub_mul, hez, one_mul]
  have hgoal_alg :
      (1 - z)⁻¹ - 1 =
        (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ := by
    have h1 : (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ =
        z * (1 - z)⁻¹ := by
      have hstep : z =
          (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ *
            (1 - z) := by
        calc
          z = ((Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ *
                (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)) * z := by
              rw [inv_mul_cancel₀ hene1, one_mul]
          _ = (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ *
                ((Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1) * z) := by
              ring
          _ = (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ *
                (1 - z) := by rw [hprod]
      calc
        (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ =
            ((Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ *
              (1 - z)) * (1 - z)⁻¹ := by
              field_simp [hz_ne1]
        _ = z * (1 - z)⁻¹ := by rw [← hstep]
    rw [h1]
    field_simp [hz_ne1]
    ring
  exact htsum_d.trans hgoal_alg

private lemma summable_centered_terms_r8f3w {X : ℝ} (hX : 0 < X)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (η : ℝ) :
    Summable (fun n : ℕ =>
      (if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) := by
  let r : ℝ := Real.exp (-1 / X)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have hg1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
    simpa using h
  have hg0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hg : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
    simpa [add_mul, one_mul] using hg1.add hg0
  apply Summable.of_norm_bounded hg
  intro n
  have hexp : Real.exp (-(n : ℝ) / X) = r ^ n := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  by_cases hn : n = 0
  · subst n
    simp
  · have hterm := norm_window_term_le_r8f3w χ X n
    have hphase : ‖phase ((n : ℝ) * η)‖ = 1 := norm_phase_r8f3w _
    simp only [hn, if_false]
    calc
      ‖((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ)) * phase ((n : ℝ) * η)‖
          = ‖((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ := by
            rw [norm_mul, hphase, mul_one]
      _ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) := hterm
      _ = ((n : ℝ) + 1) * r ^ n := by rw [hexp]

private lemma win_eq_smoothedWindow_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℝ) (L N m : ℕ) (hL : 0 < L) (hm : m < N) :
    LeanLab.PNTPort.Gallagher.win
      (fun n => if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ)))
      N L m = smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)) := by
  classical
  let c : ℕ → ℂ := fun n =>
    ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ))
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else c n
  let t : ℝ := (m : ℝ) - (L : ℝ)
  have hfloor_sub : ⌊t⌋₊ = m - L := by
    dsimp [t]
    rcases le_or_gt L m with hLm | hmL
    · have hcast : (m : ℝ) - (L : ℝ) = ((m - L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hLm]
      rw [hcast, Nat.floor_natCast]
    · have hlt1 : (m : ℝ) - (L : ℝ) < 1 := by
        have : (m : ℝ) < (L : ℝ) := by exact_mod_cast hmL
        linarith
      rw [Nat.floor_eq_zero.mpr hlt1]
      omega
  have hfloor_plus : ⌊t + (L : ℝ)⌋₊ = m := by
    have htL : t + (L : ℝ) = (m : ℝ) := by dsimp [t]; ring
    rw [htL, Nat.floor_natCast]
  rw [smoothedWindow, hfloor_sub, hfloor_plus]
  change LeanLab.PNTPort.Gallagher.win a N L m = ∑ n ∈ Finset.Ioc (m - L) m, c n
  rw [LeanLab.PNTPort.Gallagher.win, Finset.sum_filter]
  have hNsub : Finset.range (m + 1) ⊆ Finset.range N :=
    Finset.range_mono (by omega)
  have hLHS_ext :
      (∑ n ∈ Finset.range N, if n ≤ m ∧ m < n + L then a n else 0) =
        ∑ n ∈ Finset.range (m + 1), if n ≤ m ∧ m < n + L then a n else 0 := by
    symm
    apply Finset.sum_subset hNsub
    intro n hnN hnnot
    have hnge : m + 1 ≤ n := by
      rw [Finset.mem_range] at hnnot
      omega
    have hnc : ¬ n ≤ m := by omega
    simp [hnc]
  have hRHS_ext :
      (∑ n ∈ Finset.Ioc (m - L) m, c n) =
        ∑ n ∈ Finset.range (m + 1),
          if m - L < n ∧ n ≤ m then c n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_le h2, h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [hLHS_ext, hRHS_ext]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    have hnot : ¬ (m - L < 0 ∧ 0 ≤ m) := by omega
    simp [a, hnot]
  · have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hiff : (n ≤ m ∧ m < n + L) ↔ (m - L < n ∧ n ≤ m) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by omega⟩
    simp only [hn0, if_false, a]
    by_cases hP : n ≤ m ∧ m < n + L
    · have hQ : m - L < n ∧ n ≤ m := hiff.mp hP
      simp [hP, hQ]
    · have hQ : ¬ (m - L < n ∧ n ≤ m) := fun h => hP (hiff.mpr h)
      simp [hP, hQ]

private lemma smoothedWindow_unit_value_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℝ) (L m : ℕ) {t : ℝ}
    (ht1 : (m : ℝ) - (L : ℝ) < t) (ht2 : t < (m : ℝ) - (L : ℝ) + 1) :
    smoothedWindow χ X (L : ℝ) t =
      smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)) := by
  unfold smoothedWindow
  have hf1 : ⌊t⌋₊ = ⌊(m : ℝ) - (L : ℝ)⌋₊ := by
    rcases le_or_gt L m with hLm | hmL
    · have hbase : (m : ℝ) - (L : ℝ) = ((m - L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hLm]
      rw [hbase] at ht1 ht2 ⊢
      have h0 : 0 ≤ t := le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg _) ht1)
      have hfl := (Nat.floor_eq_iff h0).mpr ⟨le_of_lt ht1, ht2⟩
      rw [hfl, Nat.floor_natCast]
    · have hneg : ⌊(m : ℝ) - (L : ℝ)⌋₊ = 0 := by
        apply Nat.floor_eq_zero.mpr
        have : (m : ℝ) < (L : ℝ) := by exact_mod_cast hmL
        linarith
      rw [hneg]
      apply Nat.floor_eq_zero.mpr
      have : (m : ℝ) < (L : ℝ) := by exact_mod_cast hmL
      linarith
  have hf2 : ⌊t + (L : ℝ)⌋₊ = ⌊(m : ℝ) - (L : ℝ) + (L : ℝ)⌋₊ := by
    have hbasepoint : (m : ℝ) - (L : ℝ) + (L : ℝ) = (m : ℝ) := by ring
    rw [hbasepoint, Nat.floor_natCast]
    have htlo : (m : ℝ) < t + (L : ℝ) := by linarith
    have hthi : t + (L : ℝ) < (m : ℝ) + 1 := by linarith
    have h0 : 0 ≤ t + (L : ℝ) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact (Nat.floor_eq_iff h0).mpr ⟨le_of_lt htlo, hthi⟩
  rw [hf1, hf2]

private lemma sum_range_smoothedWindow_sq_eq_integral_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (L N : ℕ) :
    (∑ m ∈ Finset.range (N + L),
      ‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ^ 2) =
      ∫ t in (-(L : ℝ))..(N : ℝ), ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2 := by
  classical
  let W : ℝ → ℂ := fun t => smoothedWindow χ X (L : ℝ) t
  have hhL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hInt : Integrable (fun t : ℝ => ‖W t‖ ^ 2) volume :=
    integrable_smoothedWindow_sq_r8f3w χ hX hhL
  have hinter : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => ‖W t‖ ^ 2) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact hInt.integrableOn
  have hunit (m : ℕ) :
      (∫ t in ((m : ℝ) - (L : ℝ))..((m : ℝ) - (L : ℝ) + 1), ‖W t‖ ^ 2) =
        ‖W ((m : ℝ) - (L : ℝ))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hEq : (fun t : ℝ => ‖W t‖ ^ 2) =ᵐ[
        volume.restrict (Set.Ioc ((m : ℝ) - (L : ℝ)) ((m : ℝ) - (L : ℝ) + 1))]
        fun _ => ‖W ((m : ℝ) - (L : ℝ))‖ ^ 2 := by
      change ∀ᵐ t ∂(volume.restrict (Set.Ioc ((m : ℝ) - (L : ℝ))
          ((m : ℝ) - (L : ℝ) + 1))),
        ‖W t‖ ^ 2 = ‖W ((m : ℝ) - (L : ℝ))‖ ^ 2
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ ((m : ℝ) - (L : ℝ)) + 1 := by
        simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne] with t ht_ne ht_mem
      have ht1 : (m : ℝ) - (L : ℝ) < t := (Set.mem_Ioc.mp ht_mem).1
      have ht2 : t < (m : ℝ) - (L : ℝ) + 1 :=
        lt_of_le_of_ne (Set.mem_Ioc.mp ht_mem).2 ht_ne
      dsimp only [W]
      rw [smoothedWindow_unit_value_r8f3w χ X L m ht1 ht2]
    rw [integral_congr_ae hEq]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hvol : volume.real
        (Set.Ioc ((m : ℝ) - (L : ℝ)) ((m : ℝ) - (L : ℝ) + 1)) = 1 := by
      rw [MeasureTheory.measureReal_def, Real.volume_Ioc]
      have hdiff : ((m : ℝ) - (L : ℝ) + 1) - ((m : ℝ) - (L : ℝ)) = 1 := by ring
      rw [hdiff, ENNReal.toReal_ofReal (by norm_num)]
    rw [hvol, one_mul]
  let a : ℕ → ℝ := fun k => (k : ℝ) - (L : ℝ)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t : ℝ => ‖W t‖ ^ 2) (a := a) (n := N + L)
    (hint := fun k hk => hinter _ _)
  calc
    (∑ m ∈ Finset.range (N + L),
      ‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ^ 2)
        = ∑ m ∈ Finset.range (N + L),
            ∫ t in ((m : ℝ) - (L : ℝ))..((m : ℝ) - (L : ℝ) + 1), ‖W t‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [hunit m]
    _ = ∫ t in a 0..a (N + L), ‖W t‖ ^ 2 := by
          rw [← hsum]
          apply Finset.sum_congr rfl
          intro m hm
          have hup : a (m + 1) = (m : ℝ) - (L : ℝ) + 1 := by
            dsimp [a]
            push_cast
            ring
          rw [hup]
    _ = ∫ t in -(L : ℝ)..(N : ℝ), ‖W t‖ ^ 2 := by
          congr 1
          · simp [a]
          · dsimp [a]
            push_cast
            ring

private lemma sum_win_sq_le_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X)
    (L N : ℕ) (hL : 0 < L)
    (hTail : ∀ m ∈ Finset.Ico N (N + L),
      ‖LeanLab.PNTPort.Gallagher.win
        (fun n => if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) N L m
        - smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ≤ 1) :
    (∑ m ∈ Finset.range (N + L),
      ‖LeanLab.PNTPort.Gallagher.win
        (fun n => if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) N L m‖ ^ 2) ≤
      2 * (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) + 2 * (L : ℝ) := by
  classical
  let a : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
    ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ))
  let W : ℕ → ℝ := fun m =>
    ‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ^ 2
  have hsplit := Finset.sum_range_add_sum_Ico
    (f := fun m => ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2)
    (by omega : N ≤ N + L)
  have hfirst :
      (∑ m ∈ Finset.range N, ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2) =
        ∑ m ∈ Finset.range N, W m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [win_eq_smoothedWindow_r8f3w χ X L N m hL (Finset.mem_range.mp hm)]
  have hsecond :
      (∑ m ∈ Finset.Ico N (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2) ≤
        ∑ m ∈ Finset.Ico N (N + L), (2 * W m + 2) := by
    apply Finset.sum_le_sum
    intro m hm
    have hb := hTail m hm
    have htri : ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ≤
        ‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ + 1 := by
      have h1 : LeanLab.PNTPort.Gallagher.win a N L m =
          (LeanLab.PNTPort.Gallagher.win a N L m -
            smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))) +
            smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)) := by ring
      rw [h1]
      exact (norm_add_le _ _).trans (by linarith)
    have hsq : ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2 ≤
        (‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ + 1) ^ 2 ≤
        2 * W m + 2 := by
      have hn := norm_nonneg (smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)))
      dsimp [W]
      nlinarith [sq_nonneg (‖smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ - 1)]
    exact hsq.trans hquad
  have hcard : (Finset.Ico N (N + L)).card = L := by
    rw [Nat.card_Ico]
    omega
  have hsplitW := Finset.sum_range_add_sum_Ico (f := W) (by omega : N ≤ N + L)
  have hsum2 :
      (∑ m ∈ Finset.range (N + L), W m) =
        (∑ m ∈ Finset.range N, W m) + ∑ m ∈ Finset.Ico N (N + L), W m :=
    hsplitW.symm
  have hWnonneg : ∀ m, 0 ≤ W m := fun m => sq_nonneg _
  have hstep :
      (∑ m ∈ Finset.range N, W m) + ∑ m ∈ Finset.Ico N (N + L), (2 * W m + 2) ≤
        2 * (∑ m ∈ Finset.range (N + L), W m) + 2 * (L : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have h2 : (∑ m ∈ Finset.Ico N (N + L), 2 * W m) =
        2 * ∑ m ∈ Finset.Ico N (N + L), W m := by
      rw [Finset.mul_sum]
    rw [h2, hsum2]
    have hNnonneg : 0 ≤ ∑ m ∈ Finset.range N, W m :=
      Finset.sum_nonneg (fun m hm => hWnonneg m)
    have hInonneg : 0 ≤ ∑ m ∈ Finset.Ico N (N + L), W m :=
      Finset.sum_nonneg (fun m hm => hWnonneg m)
    push_cast
    linarith
  have hbound :
      (∑ m ∈ Finset.range (N + L),
        ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2) ≤
        2 * (∑ m ∈ Finset.range (N + L), W m) + 2 * (L : ℝ) := by
    rw [← hsplit]
    rw [hfirst]
    calc
      (∑ m ∈ Finset.range N, W m) +
          ∑ m ∈ Finset.Ico N (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2
          ≤ (∑ m ∈ Finset.range N, W m) +
              ∑ m ∈ Finset.Ico N (N + L), (2 * W m + 2) :=
            add_le_add (le_refl _) hsecond
      _ ≤ 2 * (∑ m ∈ Finset.range (N + L), W m) + 2 * (L : ℝ) := hstep
  have hint_eq :
      (∑ m ∈ Finset.range (N + L), W m) =
        ∫ t in (-(L : ℝ))..(N : ℝ), ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2 :=
    sum_range_smoothedWindow_sq_eq_integral_r8f3w χ hX L N
  have hIntAll : IntegrableOn (fun t : ℝ => ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2)
      Set.univ volume :=
    (integrable_smoothedWindow_sq_r8f3w χ hX (Nat.cast_nonneg L)).integrableOn
  have hle :
      (∫ t in (-(L : ℝ))..(N : ℝ), ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) ≤
        (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le
      (by linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) N])]
    have hsub := setIntegral_mono_set
      (s := Set.Ioc (-(L : ℝ)) (N : ℝ)) (t := Set.univ) hIntAll
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun x _ => Set.mem_univ x)
    simpa using hsub
  calc
    (∑ m ∈ Finset.range (N + L),
      ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2)
        ≤ 2 * (∑ m ∈ Finset.range (N + L), W m) + 2 * (L : ℝ) := hbound
    _ = 2 * (∫ t in (-(L : ℝ))..(N : ℝ), ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) +
          2 * (L : ℝ) := by rw [hint_eq]
    _ ≤ 2 * (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) + 2 * (L : ℝ) := by
          gcongr

private lemma win_sub_smoothedWindow_le_one_r8f3w {X : ℝ} (hX : 2 ≤ X)
    (L : ℕ) (hL : 0 < L) (hLX : (L : ℝ) ≤ X) (m : ℕ)
    (hmN : Nat.ceil (100 * X ^ 3) + 1 ≤ m)
    (hmM : m < Nat.ceil (100 * X ^ 3) + 1 + L)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖LeanLab.PNTPort.Gallagher.win
      (fun n => if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ)))
      (Nat.ceil (100 * X ^ 3) + 1) L m
      - smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ≤ 1 := by
  classical
  let N : ℕ := Nat.ceil (100 * X ^ 3) + 1
  let c : ℕ → ℂ := fun n =>
    ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ))
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else c n
  have hXpos : 0 < X := by linarith
  have hNge : 100 * X ^ 3 ≤ (N : ℝ) := by
    dsimp [N]
    have h := Nat.le_ceil (100 * X ^ 3)
    push_cast at h ⊢
    linarith
  have hNle : (N : ℝ) ≤ 100 * X ^ 3 + 2 := by
    dsimp [N]
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * X ^ 3 by positivity)
    push_cast at h ⊢
    linarith
  have hNgeL : (L : ℝ) ≤ (N : ℝ) := by
    have h1 : X ≤ 100 * X ^ 3 := by
      have h2 : (1 : ℝ) ≤ X ^ 2 := by nlinarith
      nlinarith [hXpos, h2, mul_pos hXpos (by linarith : (0 : ℝ) < X ^ 2)]
    linarith
  have hLleN : L ≤ N := by exact_mod_cast hNgeL
  have hLle_m : L ≤ m := le_trans hLleN hmN
  have hfloor1 : ⌊(m : ℝ) - (L : ℝ)⌋₊ = m - L := by
    have hcast : (m : ℝ) - (L : ℝ) = ((m - L : ℕ) : ℝ) := by
      rw [Nat.cast_sub hLle_m]
    rw [hcast, Nat.floor_natCast]
  have hfloor2 : ⌊(m : ℝ) - (L : ℝ) + (L : ℝ)⌋₊ = m := by
    have ht : (m : ℝ) - (L : ℝ) + (L : ℝ) = (m : ℝ) := by ring
    rw [ht, Nat.floor_natCast]
  let S : Finset ℕ := Finset.Ioc (m - L) m
  have hW_eq : smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)) =
      ∑ n ∈ S, c n := by
    dsimp only [smoothedWindow, S]
    rw [hfloor1, hfloor2]
  have hwin_eq : LeanLab.PNTPort.Gallagher.win a N L m =
      ∑ n ∈ S.filter (fun n => n < N), c n := by
    rw [LeanLab.PNTPort.Gallagher.win]
    have hset : (Finset.range N).filter (fun n => n ≤ m ∧ m < n + L) =
        S.filter (fun n => n < N) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_Ioc]
      constructor
      · rintro ⟨hnN, hnm, hmnL⟩
        exact ⟨⟨by omega, hnm⟩, hnN⟩
      · rintro ⟨⟨hlo, hhi⟩, hnN⟩
        exact ⟨hnN, hhi, by omega⟩
    rw [hset]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_filter.mp hn).1
      dsimp [S] at this
      have := (Finset.mem_Ioc.mp this).1
      omega
    simp [a, hn0]
  let U : Finset ℕ := S.filter (fun n => N ≤ n)
  have hT_sub : S.filter (fun n => n < N) ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint (S.filter (fun n => n < N)) U := by
    rw [Finset.disjoint_left]
    intro n hnT hnU
    have h1 := (Finset.mem_filter.mp hnT).2
    have h2 := (Finset.mem_filter.mp hnU).2
    omega
  have hS_union : S = S.filter (fun n => n < N) ∪ U := by
    ext n
    simp only [U, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      by_cases h : n < N
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, by omega⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdiff_eq :
      LeanLab.PNTPort.Gallagher.win a N L m -
        smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ)) =
        -∑ n ∈ U, c n := by
    have hsumS : (∑ n ∈ S, c n) =
        (∑ n ∈ S.filter (fun n => n < N), c n) + ∑ n ∈ U, c n := by
      conv_lhs => rw [hS_union]
      rw [Finset.sum_union hdisj]
    rw [hwin_eq, hW_eq, hsumS]
    ring
  rw [hdiff_eq, norm_neg]
  have hcardU : (U.card : ℝ) ≤ (L : ℝ) := by
    have hsubU : U ⊆ S := Finset.filter_subset _ _
    have hleS := Finset.card_le_card hsubU
    have hcardS : S.card = L := by
      dsimp [S]
      rw [Nat.card_Ioc]
      omega
    rw [← hcardS]
    exact_mod_cast hleS
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by dsimp [N]; omega
    exact_mod_cast this
  have hterm (n : ℕ) (hn : n ∈ U) :
      ‖c n‖ ≤ (2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X) := by
    have hnU := Finset.mem_filter.mp hn
    have hnS := Finset.mem_Ioc.mp hnU.1
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnU.2
    have hnm : n ≤ m := hnS.2
    have hnm2N : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have hle : (m : ℝ) ≤ (N : ℝ) + (L : ℝ) - 1 := by
        have hmNat : m < N + L := hmM
        have hmNatLe : m ≤ N + L - 1 := by omega
        have hNL : 1 ≤ N + L := by omega
        have hcast : ((N + L - 1 : ℕ) : ℝ) = (N : ℝ) + (L : ℝ) - 1 := by
          rw [Nat.cast_sub hNL]
          push_cast
          ring
        have hle_real : (m : ℝ) ≤ ((N + L - 1 : ℕ) : ℝ) := by exact_mod_cast hmNatLe
        linarith
      have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      have hLleN' : (L : ℝ) ≤ (N : ℝ) := hNgeL
      linarith
    have hexp : Real.exp (-(n : ℝ) / X) ≤ Real.exp (-(N : ℝ) / X) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hnN hXpos.le
    calc
      ‖c n‖ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) :=
        norm_window_term_le_r8f3w χ X n
      _ ≤ (2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X) := by
        apply mul_le_mul hnm2N hexp (Real.exp_pos _).le (by positivity)
  have hsum_bound :
      ‖∑ n ∈ U, c n‖ ≤ (L : ℝ) * ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X)) := by
    calc
      ‖∑ n ∈ U, c n‖ ≤ ∑ n ∈ U, ‖c n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ U, ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X)) :=
        Finset.sum_le_sum hterm
      _ = (U.card : ℝ) * ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X)) :=
        mul_le_mul_of_nonneg_right hcardU
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hlog_le : Real.log X ≤ X := by
    have := Real.log_le_sub_one_of_pos hXpos
    linarith
  have hNbig : 100 * X * Real.log X ≤ (N : ℝ) := by
    have hX1 : 1 ≤ X := by linarith
    have h1 : X * Real.log X ≤ X * X := mul_le_mul_of_nonneg_left hlog_le hXpos.le
    have h2 : 100 * X * Real.log X ≤ 100 * (X * X) := by nlinarith [h1]
    have hpow : X * X ≤ X ^ 3 := by
      have hnn : 0 ≤ X ^ 2 * (X - 1) := mul_nonneg (sq_nonneg X) (by linarith)
      nlinarith [hnn, sq_nonneg X]
    have h3 : 100 * (X * X) ≤ 100 * X ^ 3 := by nlinarith [hpow]
    linarith [h2, h3, hNge]
  have hexp_bound : Real.exp (-(N : ℝ) / X) ≤ (X ^ 100)⁻¹ := by
    have harg : -(N : ℝ) / X ≤ -(100 * Real.log X) := by
      rw [neg_div, neg_le_neg_iff]
      have hdiv : (100 * X * Real.log X) / X ≤ (N : ℝ) / X :=
        div_le_div_of_nonneg_right hNbig hXpos.le
      have hsimp : (100 * X * Real.log X) / X = 100 * Real.log X := by
        field_simp [hXpos.ne']
      rwa [hsimp] at hdiv
    have hpow : Real.exp (-(100 * Real.log X)) = (X ^ 100)⁻¹ := by
      rw [Real.exp_neg]
      have hmul : Real.exp (100 * Real.log X) = X ^ 100 := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log hXpos]
      rw [hmul]
    calc
      Real.exp (-(N : ℝ) / X) ≤ Real.exp (-(100 * Real.log X)) :=
        Real.exp_le_exp.mpr harg
      _ = (X ^ 100)⁻¹ := hpow
  have hN_bound : 2 * (N : ℝ) ≤ 200 * X ^ 3 + 4 := by linarith
  have hL_bound : (L : ℝ) ≤ X := hLX
  have hprod_bound :
      (L : ℝ) * ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X)) ≤ 205 * X ^ 4 * (X ^ 100)⁻¹ := by
    have h1 : (L : ℝ) * (2 * (N : ℝ)) ≤ X * (200 * X ^ 3 + 4) := by
      apply mul_le_mul hL_bound hN_bound (by positivity) hXpos.le
    have h2 : X * (200 * X ^ 3 + 4) ≤ 205 * X ^ 4 := by
      have hX1 : 1 ≤ X := by linarith
      nlinarith [hX1, pow_nonneg hXpos.le 1, pow_nonneg hXpos.le 2, pow_nonneg hXpos.le 3]
    have hexpnonneg := Real.exp_pos (-(N : ℝ) / X)
    have hXinv_nonneg : 0 ≤ (X ^ 100)⁻¹ := by positivity
    have h12 : (L : ℝ) * (2 * (N : ℝ)) ≤ 205 * X ^ 4 := le_trans h1 h2
    calc
      (L : ℝ) * ((2 * (N : ℝ)) * Real.exp (-(N : ℝ) / X))
          = ((L : ℝ) * (2 * (N : ℝ))) * Real.exp (-(N : ℝ) / X) := by ring
      _ ≤ (205 * X ^ 4) * (X ^ 100)⁻¹ :=
        mul_le_mul h12 hexp_bound (Real.exp_pos _).le (by positivity)
  have hfinal_mul : 205 * X ^ 4 * (X ^ 100)⁻¹ ≤ 1 := by
    have hX1 : 1 ≤ X := by linarith
    have hpow96 : (205 : ℝ) ≤ X ^ 96 := by
      have h2 : (2 : ℝ) ^ 96 ≤ X ^ 96 := pow_le_pow_left₀ (by norm_num) hX 96
      have h3 : (205 : ℝ) ≤ (2 : ℝ) ^ 96 := by norm_num
      linarith
    have hpow100pos : 0 < X ^ 100 := pow_pos hXpos 100
    rw [← div_eq_mul_inv, div_le_one hpow100pos]
    calc
      (205 : ℝ) * X ^ 4 ≤ X ^ 96 * X ^ 4 := by
        apply mul_le_mul_of_nonneg_right hpow96 (by positivity)
      _ = X ^ 100 := by ring
  exact hsum_bound.trans (le_trans hprod_bound hfinal_mul)


private lemma summable_geom_centered_r8f3w {X η : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) := by
  classical
  let r : ℝ := Real.exp (-1 / X)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have hg : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  apply Summable.of_norm_bounded hg
  intro n
  have hexp : Real.exp (-(n : ℝ) / X) = r ^ n := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, if_false]
    rw [norm_mul, norm_phase_r8f3w, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp]

private lemma smoothedFourierError_eq_split_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (η : ℝ) :
    smoothedFourierError χ X η =
      (∑' n : ℕ, (if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) +
      principal χ *
        ((Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ -
          ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹) := by
  classical
  let f : ℕ → ℂ := fun n =>
    (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)
  let g : ℕ → ℂ := fun n =>
    principal χ * (if n = 0 then (0 : ℂ) else
      (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η))
  have hf : Summable f := summable_centered_terms_r8f3w hX χ η
  have hgeom := summable_geom_centered_r8f3w (X := X) (η := η) hX
  have hg : Summable g := hgeom.mul_left (principal χ)
  have hfg : (fun n => f n + g n) =
      (fun n : ℕ => (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
        (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [f, g, vonMangoldt_apply]
    · simp only [f, g, hn, if_false]
      ring
  have hsum := hf.tsum_add hg
  have hT : (∑' n : ℕ, (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
        (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) =
      (∑' n : ℕ, f n) + principal χ *
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) := by
    rw [← hfg, hsum, tsum_mul_left]
  have hH := try_tsum_exp_phase_eq_r8f3w (X := X) (η := η) hX
  unfold smoothedFourierError
  rw [hT, hH, div_eq_mul_inv]
  ring


private lemma one_sub_exp_neg_inv_le_r8f3w {X : ℝ} (_hX : 0 < X) :
    1 - Real.exp (-1 / X) ≤ 1 / X := by
  have h := Real.add_one_le_exp (-1 / X)
  have h' : (1 : ℝ) - 1 / X ≤ Real.exp (-1 / X) := by
    have heq : (-1 / X : ℝ) = -(1 / X) := by ring
    have harg : (-(1 / X) : ℝ) = -1 / X := by ring
    rw [heq, harg] at h
    linarith
  linarith

private lemma one_sub_exp_neg_inv_ge_r8f3w {X : ℝ} (hX : 2 ≤ X) :
    (1 / (2 * X) : ℝ) ≤ 1 - Real.exp (-1 / X) := by
  let t : ℝ := 1 / X
  have hXpos : 0 < X := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one hXpos]
    linarith
  have hposR : 0 < 1 - t / 2 := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hnonneg : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hR : 1 ≤ (1 - t / 2) * Real.exp t := by
    have h1 : (1 - t / 2) * (1 + t) = 1 + t / 2 - t ^ 2 / 2 := by ring
    have hge : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hmul : (1 - t / 2) * (1 + t) ≤ (1 - t / 2) * Real.exp t :=
      mul_le_mul_of_nonneg_left hge hposR.le
    nlinarith [hmul, h1, hnonneg]
  have hle : Real.exp (-t) ≤ 1 - t / 2 := by
    have hstep : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [hstep]
    calc
      (Real.exp t)⁻¹ = 1 * (Real.exp t)⁻¹ := by rw [one_mul]
      _ ≤ ((1 - t / 2) * Real.exp t) * (Real.exp t)⁻¹ := by
        exact mul_le_mul_of_nonneg_right hR (inv_nonneg.mpr hexp_pos.le)
      _ = 1 - t / 2 := by field_simp [hexp_pos.ne']
  have hrew : Real.exp (-1 / X) = Real.exp (-t) := by
    dsimp [t]
    congr 1
    ring
  have hgoal : (1 / (2 * X) : ℝ) = t / 2 := by
    dsimp [t]
    field_simp
  rw [hgoal, hrew]
  linarith

private lemma H_eq_div_r8f3w {X : ℝ} (hX : 0 < X) (η : ℝ) :
    (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ =
      ((Real.exp (-1 / X) : ℂ) * phase η) /
        (1 - (Real.exp (-1 / X) : ℂ) * phase η) := by
  let z : ℂ := (Real.exp (-1 / X) : ℂ) * phase η
  have hz_norm : ‖z‖ = Real.exp (-1 / X) := by
    dsimp [z]
    rw [norm_mul, norm_phase_r8f3w, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hrlt : Real.exp (-1 / X) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have hz_ne : z ≠ 0 := by
    intro h
    have hnorm : ‖z‖ = 0 := by simp [h]
    rw [hz_norm] at hnorm
    have hpos := Real.exp_pos (-1 / X)
    linarith
  have h1z_ne : 1 - z ≠ 0 := by
    intro h
    have hzeq : z = 1 := by
      have := sub_eq_zero.mp h
      simpa [eq_comm] using this
    have hnorm1 : ‖z‖ = 1 := by rw [hzeq, norm_one]
    rw [hz_norm] at hnorm1
    linarith
  have hexpz : Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) * z = 1 := by
    dsimp [z]
    exact exp_laplace_mul_geom_r8f3w (X := X) (η := η) hX
  have hexp_eq : Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) = z⁻¹ := by
    have h := congrArg (fun w : ℂ => w * z⁻¹) hexpz
    simpa [mul_assoc, hz_ne] using h
  change (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ = z / (1 - z)
  rw [hexp_eq]
  have h1 : z⁻¹ - 1 = (1 - z) / z := by
    field_simp [hz_ne]
  rw [h1, inv_div]

private lemma norm_H_le_two_mul_X_r8f3w {X η : ℝ} (hX : 2 ≤ X) :
    ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ≤ 2 * X := by
  have hXpos : 0 < X := by linarith
  let z : ℂ := (Real.exp (-1 / X) : ℂ) * phase η
  let r : ℝ := Real.exp (-1 / X)
  have hH := H_eq_div_r8f3w hXpos η
  have hz_norm : ‖z‖ = r := by
    dsimp [z, r]
    rw [norm_mul, norm_phase_r8f3w, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hrlt : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hXpos
  have hlow := one_sub_exp_neg_inv_ge_r8f3w hX
  have hdenpos : 0 < 1 - r := by
    have h2X : (0 : ℝ) < 1 / (2 * X) := by positivity
    linarith
  have h1z : 1 - r ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    simpa [norm_one, hz_norm] using h
  have hnorm_eq :
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ =
        r / ‖1 - z‖ := by
    rw [hH]
    change ‖z / (1 - z)‖ = r / ‖1 - z‖
    rw [norm_div, hz_norm]
  rw [hnorm_eq]
  have hstep1 : r / ‖1 - z‖ ≤ 1 / ‖1 - z‖ := by
    exact div_le_div_of_nonneg_right (le_of_lt hrlt) (norm_nonneg _)
  have hstep2 : 1 / ‖1 - z‖ ≤ 1 / (1 - r) :=
    one_div_le_one_div_of_le hdenpos h1z
  have hle2 : 1 / (1 - r) ≤ 2 * X := by
    have h2X : (0 : ℝ) < 2 * X := by linarith
    have hmul : 1 ≤ (2 * X) * (1 - r) := by
      have h := mul_le_mul_of_nonneg_left hlow h2X.le
      have hcalc : (2 * X) * (1 / (2 * X)) = 1 := by field_simp
      linarith
    exact (div_le_iff₀ hdenpos).mpr hmul
  exact hstep1.trans (hstep2.trans hle2)

private lemma norm_H_sq_le_inv_sq_r8f3w {X η : ℝ} (hX : 2 ≤ X)
    (hlo : 2 / X ≤ |η|) (hhi : |η| ≤ 1 / 2) :
    ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ^ 2 ≤
      1 / η ^ 2 := by
  have hXpos : 0 < X := by linarith
  let z : ℂ := (Real.exp (-1 / X) : ℂ) * phase η
  let r : ℝ := Real.exp (-1 / X)
  have hH := H_eq_div_r8f3w hXpos η
  have hηpos : 0 < |η| := lt_of_lt_of_le (by positivity) hlo
  have hηne : η ≠ 0 := abs_pos.mp hηpos
  have hz_norm : ‖z‖ = r := by
    dsimp [z, r]
    rw [norm_mul, norm_phase_r8f3w, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hrlt : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hXpos
  have hsin : ‖1 - phase η‖ = 2 * |Real.sin (Real.pi * η)| := by
    have h1 : ‖phase η - 1‖ = 2 * |Real.sin (Real.pi * η)| := by
      rw [phase_eq_e_r8f3w η]
      exact LeanLab.PNTPort.Gallagher.norm_e_sub_one η
    have h2 : 1 - phase η = -(phase η - 1) := by ring
    rw [h2, norm_neg]
    exact h1
  have hsin_ge : 4 * |η| ≤ ‖1 - phase η‖ := by
    have h := LeanLab.PNTPort.LargeSieve.two_abs_le_abs_sin hhi
    rw [hsin]
    linarith
  have h1Xle : (1 / X : ℝ) ≤ |η| / 2 := by
    have hlo' : 2 * X⁻¹ ≤ |η| := by simpa [div_eq_mul_inv] using hlo
    have hhalf := mul_le_mul_of_nonneg_left hlo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq1 : (1 / 2 : ℝ) * (2 * X⁻¹) = 1 / X := by field_simp
    have heq2 : (1 / 2 : ℝ) * |η| = |η| / 2 := by ring
    linarith
  have hr_upper : 1 - r ≤ 1 / X := by
    dsimp [r]
    exact one_sub_exp_neg_inv_le_r8f3w hXpos
  have hnorm_piece : ‖((1 - r : ℝ) : ℂ) * phase η‖ = 1 - r := by
    have hnonneg : 0 ≤ 1 - r := by linarith
    rw [norm_mul, norm_phase_r8f3w, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
  have htri : ‖1 - phase η‖ ≤ ‖1 - z‖ + (1 - r) := by
    have hdecomp : 1 - phase η = (1 - z) - ((1 - r : ℝ) : ℂ) * phase η := by
      have hz_def : z = (Real.exp (-1 / X) : ℂ) * phase η := rfl
      have hr_def : ((1 - r : ℝ) : ℂ) = 1 - (Real.exp (-1 / X) : ℂ) := by
        dsimp [r]
        push_cast
        ring
      rw [hz_def, hr_def]
      ring
    rw [hdecomp]
    calc
      ‖(1 - z) - ((1 - r : ℝ) : ℂ) * phase η‖
          ≤ ‖1 - z‖ + ‖((1 - r : ℝ) : ℂ) * phase η‖ := norm_sub_le _ _
      _ = ‖1 - z‖ + (1 - r) := by rw [hnorm_piece]
  have hden_lower : 7 / 2 * |η| ≤ ‖1 - z‖ := by
    linarith [htri, hsin_ge, h1Xle, hr_upper]
  have hnorm_eq :
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ =
        r / ‖1 - z‖ := by
    rw [hH]
    change ‖z / (1 - z)‖ = r / ‖1 - z‖
    rw [norm_div, hz_norm]
  have hden_pos : 0 < 7 / 2 * |η| := by positivity
  have hnorm_le :
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ≤
        1 / (7 / 2 * |η|) := by
    rw [hnorm_eq]
    have h1 : r / ‖1 - z‖ ≤ 1 / ‖1 - z‖ :=
      div_le_div_of_nonneg_right (le_of_lt hrlt) (norm_nonneg _)
    have h2 : 1 / ‖1 - z‖ ≤ 1 / (7 / 2 * |η|) :=
      one_div_le_one_div_of_le hden_pos hden_lower
    exact h1.trans h2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcalc : (1 / (7 / 2 * |η|)) ^ 2 ≤ 1 / η ^ 2 := by
    have habs2 : |η| ^ 2 = η ^ 2 := sq_abs η
    have hsqden : η ^ 2 ≤ (7 / 2 * |η|) ^ 2 := by
      rw [← habs2]
      have hpos : (0 : ℝ) ≤ |η| := abs_nonneg η
      nlinarith [sq_nonneg |η|, hpos]
    have hposη : 0 < η ^ 2 := by
      rw [← habs2]
      positivity
    have hinv : 1 / (7 / 2 * |η|) ^ 2 ≤ 1 / η ^ 2 :=
      one_div_le_one_div_of_le hposη hsqden
    rw [div_pow, one_pow]
    exact hinv
  exact hsq.trans hcalc


private lemma norm_tsum_centered_tail_le_one_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X)
    {N : ℕ} (hNpos : 0 < N) (hNge : 100 * X ^ 3 ≤ (N : ℝ)) (η : ℝ) :
    ‖∑' i : ℕ,
      (if i + N = 0 then (0 : ℂ) else
        ((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
          (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))) *
        phase (((i + N : ℕ) : ℝ) * η)‖ ≤ 1 := by
  classical
  have hXpos : 0 < X := by linarith
  let ρ : ℝ := Real.exp (-1 / (2 * X))
  have hρpos : 0 < ρ := Real.exp_pos _
  have hρlt : ρ < 1 := by
    dsimp [ρ]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by positivity : (0 : ℝ) < 2 * X)
  have hgeom : HasSum (fun i : ℕ => ρ ^ i) (1 - ρ)⁻¹ :=
    hasSum_geometric_of_lt_one hρpos.le hρlt
  have hsum : HasSum (fun i : ℕ => ρ ^ (i + N)) (ρ ^ N * (1 - ρ)⁻¹) := by
    have hm := hgeom.mul_left (ρ ^ N)
    convert hm using 1
    · ext i
      rw [pow_add]
      ring
  have htsum_le :
      ‖∑' i : ℕ,
        (if i + N = 0 then (0 : ℂ) else
          ((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
            (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))) *
          phase (((i + N : ℕ) : ℝ) * η)‖ ≤ ρ ^ N * (1 - ρ)⁻¹ := by
    apply tsum_of_norm_bounded hsum
    intro i
    let n : ℕ := i + N
    have hn0 : i + N ≠ 0 := by omega
    have hn_ge : 100 * X ^ 3 ≤ (n : ℝ) := by
      dsimp [n]
      have hNle : (N : ℝ) ≤ ((i + N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ i + N)
      linarith
    have hn1 : (1 : ℝ) ≤ n := by
      have hX3ge1 : (1 : ℝ) ≤ 100 * X ^ 3 := by
        have h2 : (2 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
        norm_num at h2 ⊢
        linarith
      linarith
    have hterm_le :
        ‖(if i + N = 0 then (0 : ℂ) else
          ((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
            (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))) *
          phase (((i + N : ℕ) : ℝ) * η)‖ ≤
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) := by
      simp only [hn0, if_false]
      have hnorm_phase := norm_phase_r8f3w (((i + N : ℕ) : ℝ) * η)
      have h1 :
          ‖((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
            (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ)) *
            phase (((i + N : ℕ) : ℝ) * η)‖ =
          ‖((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
            (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))‖ := by
        rw [norm_mul, hnorm_phase, mul_one]
      rw [h1]
      have hw := norm_window_term_le_r8f3w χ X (i + N)
      simpa [n] using hw
    have hle_exp : (n : ℝ) + 1 ≤ Real.exp ((n : ℝ) / (2 * X)) := by
      let t : ℝ := (n : ℝ) / (2 * X)
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      have hexp_t : t ^ 2 / 2 ≤ Real.exp t := by
        have := Real.pow_div_factorial_le_exp t ht0 2
        simpa using this
      have h16 : 16 * X ^ 2 * (n : ℝ) ≤ 100 * X ^ 3 * (n : ℝ) := by
        have hcoef : 16 * X ^ 2 ≤ 100 * X ^ 3 := by
          have hX1 : (1 : ℝ) ≤ X := by linarith
          nlinarith [hX, sq_nonneg X, pow_nonneg hXpos.le 2]
        exact mul_le_mul_of_nonneg_right hcoef (by linarith)
      have h8 : 8 * X ^ 2 * ((n : ℝ) + 1) ≤ 16 * X ^ 2 * (n : ℝ) := by
        have hXX : 0 ≤ X ^ 2 := by positivity
        nlinarith [hXX, hn1]
      have hNsq_ge : 100 * X ^ 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnnonneg : 0 ≤ (n : ℝ) := by linarith
        have h100 : 100 * X ^ 3 ≤ (n : ℝ) := hn_ge
        have hm := mul_le_mul_of_nonneg_right h100 hnnonneg
        nlinarith [hm]
      have hbase : 8 * X ^ 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := h8.trans (h16.trans hNsq_ge)
      have hdiv : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 / (8 * X ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * X ^ 2)]
        nlinarith [hbase]
      have heq : (n : ℝ) ^ 2 / (8 * X ^ 2) = t ^ 2 / 2 := by
        dsimp [t]
        field_simp
        ring
      linarith
    have hρpow : ρ ^ n = Real.exp (-(n : ℝ) / (2 * X)) := by
      dsimp [ρ]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have hsplit_exp : Real.exp (-(n : ℝ) / X) =
        Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hdomin : ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) ≤ ρ ^ n := by
      have hApos : 0 ≤ Real.exp (-(n : ℝ) / (2 * X)) := (Real.exp_pos _).le
      have h1 : ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / (2 * X)) ≤
          Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) :=
        mul_le_mul_of_nonneg_right hle_exp hApos
      have h2 : (((n : ℝ) + 1) * Real.exp (-(n : ℝ) / (2 * X))) *
            Real.exp (-(n : ℝ) / (2 * X)) ≤
          (Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) *
            Real.exp (-(n : ℝ) / (2 * X)) :=
        mul_le_mul_of_nonneg_right h1 hApos
      have hone : Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) = 1 := by
        rw [← Real.exp_add]
        have harg : (n : ℝ) / (2 * X) + -(n : ℝ) / (2 * X) = 0 := by ring
        rw [harg, Real.exp_zero]
      calc
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X)
            = (((n : ℝ) + 1) * Real.exp (-(n : ℝ) / (2 * X))) *
                Real.exp (-(n : ℝ) / (2 * X)) := by rw [hsplit_exp]; ring
        _ ≤ (Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) *
                Real.exp (-(n : ℝ) / (2 * X)) := h2
        _ = ρ ^ n := by rw [hone, hρpow]; ring
    have hfirst := hterm_le.trans hdomin
    simpa [n] using hfirst
  have hlow : (1 / (4 * X) : ℝ) ≤ 1 - ρ := by
    have h := one_sub_exp_neg_inv_ge_r8f3w (X := 2 * X) (by linarith)
    have hlhs : (1 / (2 * (2 * X)) : ℝ) = 1 / (4 * X) := by ring
    have hrhs : Real.exp (-1 / (2 * X)) = ρ := rfl
    rw [hlhs, hrhs] at h
    exact h
  have hdenpos : 0 < 1 - ρ := by
    have : (0 : ℝ) < 1 / (4 * X) := by positivity
    linarith
  have hinv_le : (1 - ρ)⁻¹ ≤ 4 * X := by
    have h' : 1 / (1 - ρ) ≤ 4 * X := by
      rw [div_le_iff₀ hdenpos]
      have h4X : (0 : ℝ) < 4 * X := by positivity
      have hm := mul_le_mul_of_nonneg_left hlow h4X.le
      have hcalc : (4 * X) * (1 / (4 * X)) = 1 := by field_simp
      linarith
    simpa [one_div] using h'
  have hρN : ρ ^ N = Real.exp (-(N : ℝ) / (2 * X)) := by
    dsimp [ρ]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4X : 4 * X * ρ ^ N ≤ 1 := by
    rw [hρN]
    let t : ℝ := (N : ℝ) / (2 * X)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have hexp_t : t ^ 2 / 2 ≤ Real.exp t := by
      have := Real.pow_div_factorial_le_exp t ht0 2
      simpa using this
    have ht_ge : 4 * X ≤ t ^ 2 / 2 := by
      have hNnonneg : 0 ≤ (N : ℝ) := by
        have : (0 : ℝ) ≤ 100 * X ^ 3 := by positivity
        linarith
      have hNsq : (100 * X ^ 3) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hNge 2
      have hNsq' : 10000 * X ^ 6 ≤ (N : ℝ) ^ 2 := by
        have hcalc : (100 * X ^ 3) ^ 2 = 10000 * X ^ 6 := by ring
        linarith
      have hX3nonneg : 0 ≤ X ^ 3 := by positivity
      have hX3ge1 : (1 : ℝ) ≤ X ^ 3 := by
        have h2 : (2 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
        norm_num at h2 ⊢
        linarith
      have h32 : 32 * X ^ 3 ≤ 10000 * X ^ 6 := by
        have h1 : 32 * X ^ 3 ≤ 10000 * X ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (32 : ℝ) ≤ 10000 by norm_num) hX3nonneg
          linarith
        have h2 : 10000 * X ^ 3 ≤ 10000 * X ^ 3 * X ^ 3 := by
          have := mul_le_mul_of_nonneg_left hX3ge1 (by positivity : (0 : ℝ) ≤ 10000 * X ^ 3)
          linarith
        have h3 : 10000 * X ^ 3 * X ^ 3 = 10000 * X ^ 6 := by ring
        linarith
      have h32' : 32 * X ^ 3 ≤ (N : ℝ) ^ 2 := h32.trans hNsq'
      have hcalc : t ^ 2 / 2 = (N : ℝ) ^ 2 / (8 * X ^ 2) := by
        dsimp [t]
        field_simp
        ring
      rw [hcalc]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * X ^ 2)]
      have h32X : 4 * X * (8 * X ^ 2) = 32 * X ^ 3 := by ring
      rw [h32X]
      exact h32'
    have hexp_ge : 4 * X ≤ Real.exp t := ht_ge.trans hexp_t
    have hpos_inv : 0 < Real.exp (-t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hpos_inv.le
    have hone : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      have harg : t + -t = 0 := by ring
      rw [harg, Real.exp_zero]
    have htarg : -(N : ℝ) / (2 * X) = -t := by dsimp [t]; ring
    rw [htarg]
    calc
      4 * X * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) := hmul
      _ = 1 := hone
  have hρN_le : ρ ^ N * (1 - ρ)⁻¹ ≤ 1 := by
    have hstep : ρ ^ N * (1 - ρ)⁻¹ ≤ ρ ^ N * (4 * X) :=
      mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hρpos.le N)
    have hrew : ρ ^ N * (4 * X) = 4 * X * ρ ^ N := by ring
    linarith [h4X, hstep, hrew]
  exact htsum_le.trans hρN_le


private lemma intervalIntegrable_one_div_sq_r8f3w {a b : ℝ}
    (hno : (0 : ℝ) ∉ Set.uIcc a b) :
    IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x ^ 2) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / x ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx hden
    have hx0 : x = 0 := by
      rw [pow_two] at hden
      exact (mul_eq_zero.mp hden).elim id id
    exact hno (by simpa [hx0] using hx)
  exact hcont.intervalIntegrable

private lemma integral_one_div_sq_r8f3w {a b : ℝ}
    (hno : (0 : ℝ) ∉ Set.uIcc a b) :
    (∫ x in a..b, (1 : ℝ) / x ^ 2) = 1 / a - 1 / b := by
  have hz : ∀ x : ℝ, (1 : ℝ) / x ^ 2 = x ^ (-2 : ℤ) := by
    intro x
    simp [one_div, zpow_neg, zpow_natCast]
  simp_rw [hz]
  rw [integral_zpow (Or.inr ⟨by norm_num, hno⟩)]
  have hstep : (-2 : ℤ) + 1 = (-1 : ℤ) := by norm_num
  rw [hstep]
  norm_num [zpow_neg_one]
  ring

private lemma continuous_H_r8f3w {X : ℝ} (hX : 0 < X) :
    Continuous (fun η : ℝ =>
      (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹) := by
  have hcont : Continuous (fun η : ℝ =>
      Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1) := by
    fun_prop
  refine hcont.inv₀ ?_
  intro η h0
  have hexp_eq : Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) = 1 := by
    have := sub_eq_zero.mp h0
    exact this
  have hre : ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)).re = X⁻¹ := by
    simp [Complex.mul_re, Complex.mul_im]
  have hnorm := congrArg norm hexp_eq
  rw [Complex.norm_exp, hre, norm_one] at hnorm
  have hzero : X⁻¹ = 0 := by
    have h := congrArg Real.log hnorm
    simpa using h
  exact inv_ne_zero hX.ne' hzero

private lemma H_periodic_r8f3w (X : ℝ) :
    Function.Periodic (fun η : ℝ =>
      (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹) 1 := by
  intro η
  have harg : (X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * ((η + 1 : ℝ) : ℂ) =
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) +
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  dsimp only
  rw [harg, Complex.exp_add]
  have hone : Complex.exp (((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_int_mul_two_pi_mul_I (-1)
  rw [hone, mul_one]

private lemma integral_H_sq_half_le_r8f3w {X : ℝ} (hX : 2 ≤ X) :
    (∫ η in (-(1 / 2 : ℝ))..(1 / 2),
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ^ 2) ≤
      17 * X := by
  let f : ℝ → ℝ := fun η =>
    ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ^ 2
  have hXpos : 0 < X := by linarith
  have hcontH := continuous_H_r8f3w hXpos
  have hcontf : Continuous f := by
    dsimp [f]
    exact (hcontH.norm).pow 2
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    hcontf.intervalIntegrable a b
  have hpoint_all : ∀ η : ℝ, f η ≤ 4 * X ^ 2 := by
    intro η
    have hle := norm_H_le_two_mul_X_r8f3w (X := X) (η := η) hX
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hcalc : (2 * X) ^ 2 = 4 * X ^ 2 := by ring
    dsimp [f]
    linarith
  rcases le_or_gt (1 / 2 : ℝ) (2 / X) with hcase | hcase
  · have hXle4 : X ≤ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcase (by positivity : (0 : ℝ) ≤ 2 * X)
      have h1 : (1 / 2 : ℝ) * (2 * X) = X := by ring
      have h2 : (2 / X) * (2 * X) = 4 := by
        field_simp [hXpos.ne']
        norm_num
      linarith
    have hmono :
        (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) ≤
          ∫ η in (-(1 / 2 : ℝ))..(1 / 2), (4 * X ^ 2 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
        (hint _ _) intervalIntegrable_const
      intro η hη
      exact hpoint_all η
    have hconst : (∫ _ in (-(1 / 2 : ℝ))..(1 / 2), (4 * X ^ 2 : ℝ)) = 4 * X ^ 2 := by
      rw [intervalIntegral.integral_const]
      norm_num
    have hbound : (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) ≤ 4 * X ^ 2 := by
      rw [← hconst]
      exact hmono
    have hfin : 4 * X ^ 2 ≤ 17 * X := by nlinarith [hX, hXle4]
    exact hbound.trans hfin
  · let a : ℝ := 2 / X
    have hapos : 0 < a := by dsimp [a]; positivity
    have ha_le_half : a ≤ 1 / 2 := le_of_lt (by simpa [a] using hcase)
    have hnoL : (0 : ℝ) ∉ Set.uIcc (-(1 / 2 : ℝ)) (-a) := by
      rw [Set.mem_uIcc]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    have hnoR : (0 : ℝ) ∉ Set.uIcc a (1 / 2 : ℝ) := by
      rw [Set.mem_uIcc]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    have hintG_L := intervalIntegrable_one_div_sq_r8f3w hnoL
    have hintG_R := intervalIntegrable_one_div_sq_r8f3w hnoR
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
      (f := f) (a := -(1 / 2 : ℝ)) (b := a) (c := (1 / 2 : ℝ))
      (hint (-(1 / 2 : ℝ)) a) (hint a (1 / 2 : ℝ))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (f := f) (a := -(1 / 2 : ℝ)) (b := -a) (c := a)
      (hint (-(1 / 2 : ℝ)) (-a)) (hint (-a) a)
    have htotal :
        (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) =
          (∫ η in (-(1 / 2 : ℝ))..(-a), f η) +
          (∫ η in (-a)..a, f η) + (∫ η in a..(1 / 2), f η) := by
      rw [← hsplit0, ← hsplit1]
    have hsmall : (∫ η in (-a)..a, f η) ≤ 16 * X := by
      have hmono : (∫ η in (-a)..a, f η) ≤
          ∫ η in (-a)..a, (4 * X ^ 2 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
          (hint _ _) intervalIntegrable_const
        intro η hη
        exact hpoint_all η
      have hconst : (∫ _ in (-a)..a, (4 * X ^ 2 : ℝ)) = 16 * X := by
        rw [intervalIntegral.integral_const]
        rw [smul_eq_mul]
        have hsub : a - -a = 4 / X := by dsimp [a]; field_simp; ring
        rw [hsub]
        field_simp [hXpos.ne']
        ring
      exact hmono.trans (le_of_eq hconst)
    have hleft : (∫ η in (-(1 / 2 : ℝ))..(-a), f η) ≤ X / 2 := by
      have hmono :
          (∫ η in (-(1 / 2 : ℝ))..(-a), f η) ≤
            ∫ η in (-(1 / 2 : ℝ))..(-a), (1 : ℝ) / η ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (by linarith : -(1 / 2 : ℝ) ≤ -a) (hint _ _) hintG_L
        intro η hη
        have hηle0 : η ≤ 0 := by linarith [hη.2, hapos]
        have habs : |η| = -η := abs_of_nonpos hηle0
        have hlo : 2 / X ≤ |η| := by
          rw [habs]
          have ha : a = 2 / X := rfl
          linarith [hη.2, ha, hapos]
        have hhi : |η| ≤ 1 / 2 := by
          rw [habs]
          linarith [hη.1]
        exact norm_H_sq_le_inv_sq_r8f3w hX hlo hhi
      have heval := integral_one_div_sq_r8f3w (a := -(1 / 2 : ℝ)) (b := -a) hnoL
      have hval : (1 / (-(1 / 2 : ℝ)) - 1 / (-a)) = X / 2 - 2 := by
        dsimp [a]
        field_simp [hXpos.ne']
        ring
      have hbound :
          (∫ η in (-(1 / 2 : ℝ))..(-a), (1 : ℝ) / η ^ 2) ≤ X / 2 := by
        rw [heval, hval]
        linarith
      exact hmono.trans hbound
    have hright : (∫ η in a..(1 / 2), f η) ≤ X / 2 := by
      have hmono :
          (∫ η in a..(1 / 2), f η) ≤
            ∫ η in a..(1 / 2), (1 : ℝ) / η ^ 2 := by
        apply intervalIntegral.integral_mono_on ha_le_half (hint _ _) hintG_R
        intro η hη
        have hηge0 : 0 ≤ η := by linarith [hη.1, hapos]
        have habs : |η| = η := abs_of_nonneg hηge0
        have hlo : 2 / X ≤ |η| := by
          rw [habs]
          have ha : a = 2 / X := rfl
          linarith [hη.1, ha, hapos]
        have hhi : |η| ≤ 1 / 2 := by
          rw [habs]
          linarith [hη.2]
        exact norm_H_sq_le_inv_sq_r8f3w hX hlo hhi
      have heval := integral_one_div_sq_r8f3w (a := a) (b := (1 / 2 : ℝ)) hnoR
      have hval : (1 / a - 1 / (1 / 2 : ℝ)) = X / 2 - 2 := by
        dsimp [a]
        field_simp [hXpos.ne']
      have hbound :
          (∫ η in a..(1 / 2 : ℝ), (1 : ℝ) / η ^ 2) ≤ X / 2 := by
        rw [heval, hval]
        linarith
      exact hmono.trans hbound
    rw [htotal]
    linarith [hsmall, hleft, hright]

private lemma integral_H_sq_neg_one_one_le_r8f3w {X : ℝ} (hX : 2 ≤ X) :
    (∫ η in (-1 : ℝ)..1,
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ^ 2) ≤
      40 * X := by
  let f : ℝ → ℝ := fun η =>
    ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹‖ ^ 2
  have hXpos : 0 < X := by linarith
  have hcontH := continuous_H_r8f3w hXpos
  have hcontf : Continuous f := by
    dsimp [f]
    exact (hcontH.norm).pow 2
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    hcontf.intervalIntegrable a b
  have hper : Function.Periodic f 1 := by
    intro η
    dsimp only [f]
    exact congrArg (fun w : ℂ => ‖w‖ ^ 2) (H_periodic_r8f3w X η)
  have hz : (∫ η in (-1 : ℝ)..1, f η) = 2 * (∫ η in (-1 : ℝ)..0, f η) := by
    have h0 := hper.intervalIntegral_add_zsmul_eq (2 : ℤ) (-1 : ℝ) hint
    have hleft : (-1 : ℝ) + (2 : ℤ) • (1 : ℝ) = 1 := by norm_num
    have hright : (-1 : ℝ) + (1 : ℝ) = 0 := by norm_num
    rw [hleft, hright] at h0
    simpa using h0
  have heq0 : (∫ η in (-1 : ℝ)..0, f η) =
      (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) := by
    have h := hper.intervalIntegral_add_eq (-1 : ℝ) (-(1 / 2 : ℝ))
    have hL : (-1 : ℝ) + 1 = 0 := by norm_num
    have hR : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [hL, hR] at h
    exact h
  have hhalf_f : (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) ≤ 17 * X := by
    simpa [f] using integral_H_sq_half_le_r8f3w hX
  have hresult : (∫ η in (-1 : ℝ)..1, f η) ≤ 40 * X := by
    rw [hz, heq0]
    have h2 : 2 * (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) ≤ 2 * (17 * X) :=
      mul_le_mul_of_nonneg_left hhalf_f (by norm_num)
    linarith
  simpa [f] using hresult


private lemma log_two_mul_sq_le_r8f3w {q Q X : ℝ} (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (hq : 1 ≤ q) (hqQ : q * Q ≤ X) :
    Real.log (2 * q * X) ^ 2 ≤ 9 * Real.log X ^ 2 := by
  have hXpos : 0 < X := by linarith
  have hqpos : 0 < q := by linarith
  have hq_le_X : q ≤ X := by
    have hq_le_prod : q ≤ q * Q := by
      have hm := mul_le_mul_of_nonneg_left hQ hqpos.le
      simpa using hm
    linarith
  have h2qX_pos : 0 < 2 * q * X := by positivity
  have hle : 2 * q * X ≤ 2 * X ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hq_le_X (by positivity : (0 : ℝ) ≤ 2 * X)
    nlinarith [hm, hXpos]
  have hlog_le1 : Real.log (2 * q * X) ≤ Real.log (2 * X ^ 2) :=
    Real.log_le_log h2qX_pos hle
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlog_sq : Real.log (2 * X ^ 2) = Real.log 2 + 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    rw [Real.log_pow]
    norm_num
  have hlog_le2 : Real.log (2 * q * X) ≤ 3 * Real.log X := by
    have hX2 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * q * X) := by
    apply Real.log_nonneg
    nlinarith [hq, hX]
  have h3nonneg : 0 ≤ 3 * Real.log X := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)
    linarith
  have hsquare := pow_le_pow_left₀ hlog_nonneg hlog_le2 2
  nlinarith [hsquare]

private lemma centered_tsum_split_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (N : ℕ) (η : ℝ) :
    (∑' n : ℕ, (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) =
      (∑ n ∈ Finset.range N,
        (if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) +
      ∑' i : ℕ,
        (if i + N = 0 then (0 : ℂ) else
          ((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
            (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))) *
          phase (((i + N : ℕ) : ℝ) * η) := by
  classical
  let f : ℕ → ℂ := fun n =>
    (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)
  have hf := summable_centered_terms_r8f3w hX χ η
  have hsplit := hf.sum_add_tsum_nat_add N
  simpa [f] using hsplit.symm

private lemma continuous_centered_tsum_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) :
    Continuous (fun η : ℝ => ∑' n : ℕ,
      (if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) := by
  classical
  let r : ℝ := Real.exp (-1 / X)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have hg1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
    simpa using h
  have hg0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hu : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
    simpa [add_mul, one_mul] using hg1.add hg0
  refine continuous_tsum (u := fun n : ℕ => ((n : ℝ) + 1) * r ^ n) ?_ hu ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · simp only [hn, if_false]
      exact continuous_const.mul (continuous_phase_r8f3w.comp (by fun_prop))
  · intro n η
    have hexp : Real.exp (-(n : ℝ) / X) = r ^ n := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    by_cases hn : n = 0
    · subst n
      simp
    · have hw := norm_window_term_le_r8f3w χ X n
      simp only [hn, if_false]
      have hphase := norm_phase_r8f3w ((n : ℝ) * η)
      calc
        ‖((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ)) * phase ((n : ℝ) * η)‖
            = ‖((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ := by
              rw [norm_mul, hphase, mul_one]
        _ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / X) := hw
        _ = ((n : ℝ) + 1) * r ^ n := by rw [hexp]

private lemma continuous_smoothedFourierError_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) :
    Continuous (smoothedFourierError χ X) := by
  have hG := continuous_centered_tsum_r8f3w χ hX
  have hH := continuous_H_r8f3w hX
  have hlin : Continuous fun η : ℝ =>
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) := by
    fun_prop
  have hnonzero : ∀ η : ℝ,
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) ≠ 0 := by
    intro η h
    have hre : ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)).re = X⁻¹ := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h, Complex.zero_re] at hre
    exact inv_ne_zero hX.ne' hre.symm
  have hsinv : Continuous fun η : ℝ =>
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹ :=
    hlin.inv₀ hnonzero
  have hfun : (smoothedFourierError χ X) = fun η : ℝ =>
      (∑' n : ℕ, (if n = 0 then (0 : ℂ) else
        ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
          (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) +
      principal χ *
        ((Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ -
          ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹) := by
    funext η
    exact smoothedFourierError_eq_split_r8f3w χ hX η
  rw [hfun]
  exact hG.add (continuous_const.mul (hH.sub hsinv))

private lemma integral_centered_trunc_sq_le_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X CS β : ℝ} (hX : 2 ≤ X) (hCS : 0 < CS)
    {L : ℕ} (hL : 0 < L) (hLX : (L : ℝ) ≤ X)
    (hSel : ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          CS * X * h * Real.log (2 * (q : ℝ) * X) ^ 2)
    (hqX : (q : ℝ) ≤ X)
    (hLog : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ 9 * Real.log X ^ 2)
    (hβpos : 0 < β) (hβle : β ≤ 1 / (2 * (L : ℝ))) :
    (∫ η in (-β)..β,
      ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
        (if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2) ≤
      (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) /
        (2 * (L : ℝ)) := by
  classical
  let N : ℕ := Nat.ceil (100 * X ^ 3) + 1
  let a : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
    ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ))
  let S : ℝ → ℂ := fun η =>
    ∑ n ∈ Finset.range N, a n * phase ((n : ℝ) * η)
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  have hLhalf : (1 / 2 : ℝ) ≤ (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hScont : Continuous S := by
    dsimp [S]
    refine continuous_finsetSum _ ?_
    intro n hn
    exact continuous_const.mul (continuous_phase_r8f3w.comp (by fun_prop))
  have hcontnorm : Continuous fun η : ℝ => ‖S η‖ ^ 2 :=
    (hScont.norm).pow 2
  have hgall := LeanLab.PNTPort.Gallagher.gallagher a N L hL
  have hS_eq : ∀ η : ℝ, S η = ∑ n ∈ Finset.range N, a n *
      LeanLab.PNTPort.LargeSieve.e (n * η) := by
    intro η
    dsimp [S]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [phase_eq_e_r8f3w]
  have hgall' :
      (∫ β in -(1 / (2 * (L : ℝ)))..(1 / (2 * (L : ℝ))), ‖S β‖ ^ 2) ≤
        (Real.pi / (2 * (L : ℝ))) ^ 2 *
          ∑ m ∈ Finset.range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2 := by
    rw [show (∫ β in -(1 / (2 * (L : ℝ)))..(1 / (2 * (L : ℝ))), ‖S β‖ ^ 2) =
        ∫ β in -(1 / (2 * (L : ℝ)))..(1 / (2 * (L : ℝ))),
          ‖∑ n ∈ Finset.range N, a n * LeanLab.PNTPort.LargeSieve.e (n * β)‖ ^ 2 by
      apply intervalIntegral.integral_congr
      intro β hβ
      simpa [hS_eq β]]
    exact hgall
  have hinterval_le :
      (∫ η in (-β)..β, ‖S η‖ ^ 2) ≤
        ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖S η‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval
      (c := -(1 / (2 * (L : ℝ)))) (d := 1 / (2 * (L : ℝ)))
    · linarith [hβle]
    · linarith [hβpos]
    · linarith [hβle]
    · exact Filter.Eventually.of_forall (fun η => sq_nonneg _)
    · exact hcontnorm.intervalIntegrable _ _
  have htail : ∀ m ∈ Finset.Ico N (N + L),
      ‖LeanLab.PNTPort.Gallagher.win a N L m -
        smoothedWindow χ X (L : ℝ) ((m : ℝ) - (L : ℝ))‖ ≤ 1 := by
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    simpa [N, a] using
      win_sub_smoothedWindow_le_one_r8f3w hX L hL hLX m hm'.1 hm'.2 χ
  have hsum_le :
      (∑ m ∈ Finset.range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2) ≤
        2 * (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) + 2 * (L : ℝ) :=
    sum_win_sq_le_r8f3w χ hXpos L N hL htail
  have hsel := hSel X (L : ℝ) hX hLhalf hLX q hqX χ
  have hsel_bound :
      (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2) ≤
        CS * X * (L : ℝ) * (9 * Real.log X ^ 2) := by
    calc
      (∫ t : ℝ, ‖smoothedWindow χ X (L : ℝ) t‖ ^ 2)
          ≤ CS * X * (L : ℝ) * Real.log (2 * (q : ℝ) * X) ^ 2 := hsel
      _ ≤ CS * X * (L : ℝ) * (9 * Real.log X ^ 2) := by
        apply mul_le_mul_of_nonneg_left hLog
        positivity
  have hsum_bound :
      (∑ m ∈ Finset.range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2) ≤
        18 * CS * X * (L : ℝ) * Real.log X ^ 2 + 2 * (L : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hsel_bound (by norm_num : (0 : ℝ) ≤ 2)
    linarith [hsum_le, h2]
  have hfactor := mul_le_mul_of_nonneg_left hsum_bound
    (sq_nonneg (Real.pi / (2 * (L : ℝ))))
  have heq : (Real.pi / (2 * (L : ℝ))) ^ 2 *
      (18 * CS * X * (L : ℝ) * Real.log X ^ 2 + 2 * (L : ℝ)) =
      (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) /
        (2 * (L : ℝ)) := by
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    field_simp [hLne]
    ring
  have hres : (∫ η in (-β)..β, ‖S η‖ ^ 2) ≤
      (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) /
        (2 * (L : ℝ)) :=
    hinterval_le.trans (hgall'.trans (hfactor.trans (le_of_eq heq)))
  simpa [S, a, N] using hres


private lemma continuous_sinv_r8f3w {X : ℝ} (hX : 0 < X) :
    Continuous (fun η : ℝ =>
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹) := by
  have hlin : Continuous fun η : ℝ =>
      ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) := by
    fun_prop
  refine hlin.inv₀ ?_
  intro η h
  have hre : ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)).re = X⁻¹ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h, Complex.zero_re] at hre
  exact inv_ne_zero hX.ne' hre.symm

private lemma integral_neg_one_one_eq_two_half_of_periodic_r8f3w {f : ℝ → ℝ}
    (hper : Function.Periodic f 1)
    (hint : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in (-1 : ℝ)..1, f x) = 2 * (∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x) := by
  have hz := hper.intervalIntegral_add_zsmul_eq (2 : ℤ) (-1 : ℝ) hint
  have hleft : (-1 : ℝ) + (2 : ℤ) • (1 : ℝ) = 1 := by norm_num
  have hright : (-1 : ℝ) + (1 : ℝ) = 0 := by norm_num
  rw [hleft, hright] at hz
  have hz' : (∫ x in (-1 : ℝ)..1, f x) = 2 * (∫ x in (-1 : ℝ)..0, f x) := by
    simpa using hz
  have heq0 : (∫ x in (-1 : ℝ)..0, f x) =
      (∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x) := by
    have h := hper.intervalIntegral_add_eq (-1 : ℝ) (-(1 / 2 : ℝ))
    have hL : (-1 : ℝ) + 1 = 0 := by norm_num
    have hR : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [hL, hR] at h
    exact h
  rw [hz', heq0]

/-- LEAF: MEDIUM. Languasco and Perelli 1996 page 360 display 25,
restricted to the moduli and arc widths used in the circle method.
CONDITIONAL on the smoothed Selberg integral. -/
private lemma smoothedFourierError_sq_le_trunc_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 2 ≤ X)
    {N : ℕ} (hNpos : 0 < N) (hNge : 100 * X ^ 3 ≤ (N : ℝ)) (η : ℝ) :
    ‖smoothedFourierError χ X η‖ ^ 2 ≤
      4 * ‖∑ n ∈ Finset.range N,
        (if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2 + 4 +
      2 * ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ -
          ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹‖ ^ 2 := by
  have hXpos : 0 < X := by linarith
  let S : ℂ := ∑ n ∈ Finset.range N,
    (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)
  let TL : ℂ := ∑' i : ℕ,
    (if i + N = 0 then (0 : ℂ) else
      ((((Λ (i + N) : ℝ) : ℂ) * χ ((i + N : ℕ) : ZMod q) - principal χ) *
        (Real.exp (-((i + N : ℕ) : ℝ) / X) : ℂ))) *
      phase (((i + N : ℕ) : ℝ) * η)
  let Hloc : ℂ :=
    (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹
  let Sloc : ℂ := ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹
  have hG_eq : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)) = S + TL := by
    have h := centered_tsum_split_r8f3w χ hXpos N η
    simpa [S, TL] using h
  have hE_eq : smoothedFourierError χ X η = (S + TL) + principal χ * (Hloc - Sloc) := by
    rw [smoothedFourierError_eq_split_r8f3w χ hXpos η, ← hG_eq]
  have hprincipal_le : ‖principal χ‖ ≤ 1 := by
    unfold principal
    split_ifs <;> norm_num
  have hTLnorm : ‖TL‖ ≤ 1 := by
    simpa [TL] using norm_tsum_centered_tail_le_one_r8f3w χ hX hNpos hNge η
  have hE_norm_le : ‖smoothedFourierError χ X η‖ ≤ (‖S‖ + 1) + ‖Hloc - Sloc‖ := by
    rw [hE_eq]
    calc
      ‖(S + TL) + principal χ * (Hloc - Sloc)‖
          ≤ ‖S + TL‖ + ‖principal χ * (Hloc - Sloc)‖ := norm_add_le _ _
      _ ≤ (‖S‖ + ‖TL‖) + ‖principal χ‖ * ‖Hloc - Sloc‖ := by
            rw [norm_mul]
            linarith [norm_add_le S TL]
      _ ≤ (‖S‖ + 1) + 1 * ‖Hloc - Sloc‖ := by
            have h1 : ‖S‖ + ‖TL‖ ≤ ‖S‖ + 1 := by linarith
            have h2 : ‖principal χ‖ * ‖Hloc - Sloc‖ ≤ 1 * ‖Hloc - Sloc‖ :=
              mul_le_mul_of_nonneg_right hprincipal_le (norm_nonneg _)
            linarith
      _ = (‖S‖ + 1) + ‖Hloc - Sloc‖ := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hE_norm_le 2
  have ha := norm_nonneg S
  have hb := norm_nonneg (Hloc - Sloc)
  have hfinal : ‖smoothedFourierError χ X η‖ ^ 2 ≤
      4 * ‖S‖ ^ 2 + 4 + 2 * ‖Hloc - Sloc‖ ^ 2 := by
    nlinarith [hsq, sq_nonneg (3 * ‖S‖ - ‖Hloc - Sloc‖ - 1),
      sq_nonneg (‖Hloc - Sloc‖ - 2)]
  simpa [S, Hloc, Sloc] using hfinal

private lemma fourier_GN_large_bound_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X Q CS : ℝ}
    (hX : 2 ≤ X) (hCSpos : 0 < CS)
    (hSel : ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          CS * X * h * Real.log (2 * (q : ℝ) * X) ^ 2)
    (hqX : (q : ℝ) ≤ X)
    (hqQprod : (q : ℝ) * Q ≤ X)
    (hLog : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ 9 * Real.log X ^ 2)
    (hcase : (2 : ℝ) ≤ (q : ℝ) * Q)
    (hlog_sq_ge : (1 / 4 : ℝ) ≤ Real.log X ^ 2) :
    (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
      ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
        (if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2) ≤
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
        ((q : ℝ) * Q) := by
  classical
  have hXpos : 0 < X := by linarith
  have hprodpos : 0 < (q : ℝ) * Q := by linarith [hcase]
  let δ : ℝ := 1 / ((q : ℝ) * Q)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let L : ℕ := Nat.floor ((q : ℝ) * Q / 2)
  have hLpos : 0 < L := by
    have harg : ((1 : ℕ) : ℝ) ≤ (q : ℝ) * Q / 2 := by push_cast; linarith
    have hLge1 : 1 ≤ Nat.floor ((q : ℝ) * Q / 2) := Nat.le_floor harg
    dsimp [L]
    omega
  have hLX : (L : ℝ) ≤ X := by
    have hfloor : (L : ℝ) ≤ (q : ℝ) * Q / 2 := by
      dsimp [L]
      exact Nat.floor_le (by positivity)
    linarith
  have h2L_le : 2 * (L : ℝ) ≤ (q : ℝ) * Q := by
    have hfloor : (L : ℝ) ≤ (q : ℝ) * Q / 2 := by
      dsimp [L]
      exact Nat.floor_le (by positivity)
    linarith
  have hLquarter : (q : ℝ) * Q / 4 ≤ (L : ℝ) := by
    have hLgt : (q : ℝ) * Q / 2 - 1 < (L : ℝ) := by
      have h' : (q : ℝ) * Q / 2 < (L : ℝ) + 1 := by
        dsimp [L]
        exact Nat.lt_floor_add_one ((q : ℝ) * Q / 2)
      linarith
    rcases le_or_gt (4 : ℝ) ((q : ℝ) * Q) with h4 | h4
    · linarith
    · have hLge1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
      linarith
  have hδle : δ ≤ 1 / (2 * (L : ℝ)) := by
    dsimp [δ]
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hLpos
    have h2Lpos : 0 < 2 * (L : ℝ) := by positivity
    exact one_div_le_one_div_of_le h2Lpos h2L_le
  have htrunc := integral_centered_trunc_sq_le_r8f3w (q := q) (χ := χ)
    (X := X) (CS := CS) (β := δ) (L := L)
    hX hCSpos hLpos hLX hSel hqX hLog hδpos hδle
  have htrunc_step1 :
      (∫ η in (-δ)..δ,
        ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
          (if n = 0 then (0 : ℂ) else
            ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
              (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2) ≤
        ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) *
          (1 / (L : ℝ)) := by
    have hArew :
        (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / (2 * (L : ℝ)) =
          ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) *
            (1 / (L : ℝ)) := by
      have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hLpos
      field_simp [hLne] <;> ring
    simpa [hArew] using htrunc
  have hLinv : (1 / (L : ℝ)) ≤ 4 / ((q : ℝ) * Q) := by
    have hquarterpos : 0 < (q : ℝ) * Q / 4 := by positivity
    have h1 := one_div_le_one_div_of_le hquarterpos hLquarter
    have hrew : (1 / ((q : ℝ) * Q / 4) : ℝ) = 4 / ((q : ℝ) * Q) := by
      field_simp [hprodpos.ne'] <;> ring
    rwa [hrew] at h1
  have htrunc_step2 := mul_le_mul_of_nonneg_left hLinv
    (by positivity : (0 : ℝ) ≤
      (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2)
  have hmid_eq :
      ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) *
        (4 / ((q : ℝ) * Q)) =
        (18 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + 2 * Real.pi ^ 2) /
          ((q : ℝ) * Q) := by
    field_simp [hprodpos.ne'] <;> ring
  have hXlog_ge : (1 / 2 : ℝ) ≤ X * Real.log X ^ 2 := by
    nlinarith [hX, hlog_sq_ge, hXpos]
  have hnum :
      18 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + 2 * Real.pi ^ 2 ≤
        (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 := by
    have hpi2pos : 0 < Real.pi ^ 2 := by positivity
    nlinarith [hXlog_ge, hpi2pos, hCSpos, hXpos]
  have hres1 :
      (∫ η in (-δ)..δ,
        ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
          (if n = 0 then (0 : ℂ) else
            ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
              (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2) ≤
        (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
          ((q : ℝ) * Q) := by
    calc
      (∫ η in (-δ)..δ,
        ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
          (if n = 0 then (0 : ℂ) else
            ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
              (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2)
          ≤ ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) *
              (1 / (L : ℝ)) := htrunc_step1
      _ ≤ ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) *
              (4 / ((q : ℝ) * Q)) := htrunc_step2
      _ = (18 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + 2 * Real.pi ^ 2) /
            ((q : ℝ) * Q) := hmid_eq
      _ ≤ (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
            ((q : ℝ) * Q) := div_le_div_of_nonneg_right hnum hprodpos.le
  simpa [δ] using hres1

private lemma fourier_D_large_bound_r8f3w {den X : ℝ} (hX : 2 ≤ X)
    (hden : 2 ≤ den) (hlog_sq_ge : (1 / 4 : ℝ) ≤ Real.log X ^ 2) :
    (∫ η in (-(1 / den))..(1 / den),
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ -
        ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹‖ ^ 2) ≤
      656 * X * Real.log X ^ 2 / den := by
  have hXpos : 0 < X := by linarith
  have hdenpos : 0 < den := by linarith
  let δ : ℝ := 1 / den
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let Hloc : ℝ → ℂ := fun η =>
    (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹
  let Sloc : ℝ → ℂ := fun η =>
    ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹
  have hHcont : Continuous Hloc := by
    dsimp [Hloc]
    exact continuous_H_r8f3w hXpos
  have hScont : Continuous Sloc := by
    dsimp [Sloc]
    exact continuous_sinv_r8f3w hXpos
  have hDcont : Continuous fun η : ℝ => ‖Hloc η - Sloc η‖ ^ 2 :=
    ((hHcont.sub hScont).norm).pow 2
  have hD_point : ∀ η ∈ Set.Icc (-δ) δ, ‖Hloc η - Sloc η‖ ^ 2 ≤ 100 := by
    intro η hη
    have hηabs : |η| ≤ 1 / 2 := by
      have hηabsδ : |η| ≤ δ := abs_le.mpr hη
      have hδhalf : δ ≤ 1 / 2 := by
        dsimp [δ]
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden
      linarith
    let sη : ℂ := (X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)
    have hsre : 0 < sη.re := by
      have hre : sη.re = X⁻¹ := by
        dsimp [sη]
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      exact inv_pos.mpr hXpos
    have hsim : |sη.im| ≤ Real.pi := by
      have him : sη.im = -(2 * Real.pi * η) := by
        dsimp [sη]
        simp [Complex.mul_re, Complex.mul_im]
      rw [him, abs_neg]
      have hmul : |2 * Real.pi * η| = 2 * Real.pi * |η| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hmul]
      have hm := mul_le_mul_of_nonneg_left hηabs (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hcalc : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      linarith
    have hnorm := norm_inv_exp_sub_one_sub_inv_le_r8f3w (s := sη) hsre hsim
    have hHf_eq : Hloc η - Sloc η = (Complex.exp sη - 1)⁻¹ - sη⁻¹ := by
      dsimp [Hloc, Sloc, sη]
    rw [hHf_eq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h100 : ((10 : ℝ) ^ 2) = 100 := by norm_num
    linarith
  have hD_le_raw : (∫ η in (-δ)..δ, ‖Hloc η - Sloc η‖ ^ 2) ≤ 200 * δ := by
    have hIntD : IntervalIntegrable (fun η : ℝ => ‖Hloc η - Sloc η‖ ^ 2) volume (-δ) δ :=
      hDcont.intervalIntegrable _ _
    have hmono : (∫ η in (-δ)..δ, ‖Hloc η - Sloc η‖ ^ 2) ≤
        ∫ _ in (-δ)..δ, (100 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [hδpos]) hIntD
        intervalIntegrable_const
      intro η hη
      exact hD_point η hη
    have hconst : (∫ _ in (-δ)..δ, (100 : ℝ)) = 200 * δ := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring
    exact hmono.trans (le_of_eq hconst)
  have hXlog_ge : (1 / 2 : ℝ) ≤ X * Real.log X ^ 2 := by
    nlinarith [hX, hlog_sq_ge, hXpos]
  have h200 : (200 : ℝ) ≤ 656 * X * Real.log X ^ 2 := by nlinarith [hXlog_ge]
  have hbound : 200 * δ ≤ 656 * X * Real.log X ^ 2 / den := by
    dsimp [δ]
    have h1 : 200 * (1 / den) = 200 / den := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right h200 hdenpos.le
  simpa [δ, Hloc, Sloc, one_div] using hD_le_raw.trans hbound

private lemma fourier_GN_small_bound_r8f3w {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X Q CS : ℝ}
    (hX : 2 ≤ X) (hCSpos : 0 < CS)
    (hSel : ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          CS * X * h * Real.log (2 * (q : ℝ) * X) ^ 2)
    (hqX : (q : ℝ) ≤ X)
    (hLog : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ 9 * Real.log X ^ 2)
    (hprod_ge_one : (1 : ℝ) ≤ (q : ℝ) * Q)
    (hcase_lt : (q : ℝ) * Q < 2)
    (hlog_sq_ge : (1 / 4 : ℝ) ≤ Real.log X ^ 2) :
    (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
      ‖∑ n ∈ Finset.range (Nat.ceil (100 * X ^ 3) + 1),
        (if n = 0 then (0 : ℂ) else
          ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
            (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)‖ ^ 2) ≤
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
        ((q : ℝ) * Q) := by
  classical
  have hXpos : 0 < X := by linarith
  have hprodpos : 0 < (q : ℝ) * Q := by linarith [hprod_ge_one]
  let δ : ℝ := 1 / ((q : ℝ) * Q)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδle1 : δ ≤ 1 := by
    dsimp [δ]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hprod_ge_one
    simpa using h1
  let N : ℕ := Nat.ceil (100 * X ^ 3) + 1
  let GN : ℝ → ℂ := fun η => ∑ n ∈ Finset.range N,
    (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)
  have hGNcont : Continuous GN := by
    dsimp [GN]
    refine continuous_finsetSum _ ?_
    intro n hn
    exact continuous_const.mul (continuous_phase_r8f3w.comp (by fun_prop))
  have hLX1 : ((1 : ℕ) : ℝ) ≤ X := by push_cast; linarith
  have htrunc_half := integral_centered_trunc_sq_le_r8f3w (q := q) (χ := χ)
    (X := X) (CS := CS) (β := (1 / 2 : ℝ)) (L := 1)
    hX hCSpos (by norm_num) hLX1 hSel hqX hLog (by norm_num) (by norm_num)
  have htrunc_half_GN :
      (∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖GN η‖ ^ 2) ≤
        (9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2 := by
    simpa [GN, N] using htrunc_half
  have hGNper : Function.Periodic (fun η : ℝ => ‖GN η‖ ^ 2) 1 := by
    intro η
    have hGNη : GN (η + 1) = GN η := by
      dsimp [GN]
      apply Finset.sum_congr rfl
      intro n hn
      have harg : (n : ℝ) * (η + 1) = (n : ℝ) * η + (n : ℝ) := by ring
      rw [harg, phase_add_r8f3w, phase_nat_int_r8f3w, mul_one]
    dsimp only
    rw [hGNη]
  have hGNint : ∀ a b : ℝ,
      IntervalIntegrable (fun η : ℝ => ‖GN η‖ ^ 2) volume a b := fun a b =>
    ((hGNcont.norm).pow 2).intervalIntegrable a b
  have hGN_period := integral_neg_one_one_eq_two_half_of_periodic_r8f3w hGNper hGNint
  have hGN_sub : (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) ≤
      ∫ η in (-1 : ℝ)..1, ‖GN η‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval (c := (-1 : ℝ)) (d := (1 : ℝ))
    · linarith [hδle1]
    · linarith [hδpos]
    · linarith [hδle1]
    · exact Filter.Eventually.of_forall (fun η => sq_nonneg _)
    · exact hGNint (-1) 1
  have hGN_small : (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) ≤
      9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2 := by
    calc
      (∫ η in (-δ)..δ, ‖GN η‖ ^ 2)
          ≤ ∫ η in (-1 : ℝ)..1, ‖GN η‖ ^ 2 := hGN_sub
      _ = 2 * (∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖GN η‖ ^ 2) := hGN_period
      _ ≤ 2 * ((9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left htrunc_half_GN (by norm_num)
      _ = 9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2 := by ring
  let T : ℝ := X * Real.log X ^ 2 / ((q : ℝ) * Q)
  have hinv_ge_half : (1 / 2 : ℝ) ≤ 1 / ((q : ℝ) * Q) := by
    exact one_div_le_one_div_of_le hprodpos (le_of_lt hcase_lt)
  have hT_half : X * Real.log X ^ 2 / 2 ≤ T := by
    have hlogsq : 0 ≤ Real.log X ^ 2 := sq_nonneg _
    have hXlog_nonneg : 0 ≤ X * Real.log X ^ 2 := mul_nonneg hXpos.le hlogsq
    have hmul := mul_le_mul_of_nonneg_left hinv_ge_half hXlog_nonneg
    have h1 : X * Real.log X ^ 2 * (1 / 2) = X * Real.log X ^ 2 / 2 := by ring
    have h2 : X * Real.log X ^ 2 * (1 / ((q : ℝ) * Q)) = T := by
      dsimp [T]
      ring
    linarith [hmul, h1, h2]
  have hXlog_ge : (1 / 2 : ℝ) ≤ X * Real.log X ^ 2 := by
    nlinarith [hX, hlog_sq_ge, hXpos]
  have hmid : 9 * Real.pi ^ 2 * CS * X * Real.log X ^ 2 + Real.pi ^ 2 ≤
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 / 2 := by
    have hpi2pos : 0 < Real.pi ^ 2 := by positivity
    nlinarith [hXlog_ge, hpi2pos, hCSpos, hXpos]
  have hCnonneg : 0 ≤ 18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hT_half hCnonneg
  have hrew : (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) *
      (X * Real.log X ^ 2 / 2) =
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 / 2 := by ring
  have hTrew : (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * T =
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
        ((q : ℝ) * Q) := by
    dsimp [T]
    field_simp [hprodpos.ne'] <;> ring
  have hGN_mid : (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) ≤
      (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
        ((q : ℝ) * Q) := by
    rw [← hTrew]
    linarith [hGN_small, hmid, hmul, hrew]
  simpa [δ, GN, N] using hGN_mid

private lemma fourier_D_small_bound_r8f3w {den X : ℝ} (hX : 2 ≤ X)
    (hden_ge_one : (1 : ℝ) ≤ den) (hden_lt_two : den < 2)
    (hlog_sq_ge : (1 / 4 : ℝ) ≤ Real.log X ^ 2) :
    (∫ η in (-(1 / den))..(1 / den),
      ‖(Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹ -
        ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹‖ ^ 2) ≤
      656 * X * Real.log X ^ 2 / den := by
  have hXpos : 0 < X := by linarith
  have hdenpos : 0 < den := by linarith
  let δ : ℝ := 1 / den
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδle1 : δ ≤ 1 := by
    dsimp [δ]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden_ge_one
    simpa using h1
  let Hloc : ℝ → ℂ := fun η =>
    (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹
  let Sloc : ℝ → ℂ := fun η =>
    ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹
  have hHcont : Continuous Hloc := by
    dsimp [Hloc]
    exact continuous_H_r8f3w hXpos
  have hScont : Continuous Sloc := by
    dsimp [Sloc]
    exact continuous_sinv_r8f3w hXpos
  have hDcont : Continuous fun η : ℝ => ‖Hloc η - Sloc η‖ ^ 2 :=
    ((hHcont.sub hScont).norm).pow 2
  have hD_sub : (∫ η in (-δ)..δ, ‖Hloc η - Sloc η‖ ^ 2) ≤
      ∫ η in (-1 : ℝ)..1, ‖Hloc η - Sloc η‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval (c := (-1 : ℝ)) (d := (1 : ℝ))
    · linarith [hδle1]
    · linarith [hδpos]
    · linarith [hδle1]
    · exact Filter.Eventually.of_forall (fun η => sq_nonneg _)
    · exact hDcont.intervalIntegrable (-1) 1
  have hD_neg11 : (∫ η in (-1 : ℝ)..1, ‖Hloc η - Sloc η‖ ^ 2) ≤
      ∫ η in (-1 : ℝ)..1, (2 * ‖Hloc η‖ ^ 2 + 2 * ‖Sloc η‖ ^ 2) := by
    have hIntH : IntervalIntegrable (fun η : ℝ => ‖Hloc η‖ ^ 2) volume (-1) 1 :=
      ((hHcont.norm).pow 2).intervalIntegrable _ _
    have hIntS : IntervalIntegrable (fun η : ℝ => ‖Sloc η‖ ^ 2) volume (-1) 1 :=
      ((hScont.norm).pow 2).intervalIntegrable _ _
    have hIntHS : IntervalIntegrable
        (fun η : ℝ => 2 * ‖Hloc η‖ ^ 2 + 2 * ‖Sloc η‖ ^ 2) volume (-1) 1 :=
      ((continuous_const.mul ((hHcont.norm).pow 2)).add
        (continuous_const.mul ((hScont.norm).pow 2))).intervalIntegrable _ _
    apply intervalIntegral.integral_mono_on (by norm_num) (hDcont.intervalIntegrable _ _) hIntHS
    intro η hη
    have htri := norm_sub_le (Hloc η) (Sloc η)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have ha := norm_nonneg (Hloc η)
    have hb := norm_nonneg (Sloc η)
    nlinarith [hsq, sq_nonneg (‖Hloc η‖ - ‖Sloc η‖)]
  have hH_int_le : (∫ η in (-1 : ℝ)..1, ‖Hloc η‖ ^ 2) ≤ 40 * X := by
    simpa [Hloc] using integral_H_sq_neg_one_one_le_r8f3w hX
  have hS_int_le : (∫ η in (-1 : ℝ)..1, ‖Sloc η‖ ^ 2) ≤ X := by
    have hpm := principal_mass_le_r8f3w (X := X) (ξ := (1 : ℝ)) hXpos (by norm_num)
    simpa [Sloc, one_div] using hpm
  have hHS_split : (∫ η in (-1 : ℝ)..1, (2 * ‖Hloc η‖ ^ 2 + 2 * ‖Sloc η‖ ^ 2)) =
      2 * (∫ η in (-1 : ℝ)..1, ‖Hloc η‖ ^ 2) +
        2 * (∫ η in (-1 : ℝ)..1, ‖Sloc η‖ ^ 2) := by
    have hf : IntervalIntegrable (fun η : ℝ => 2 * ‖Hloc η‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul ((hHcont.norm).pow 2)).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun η : ℝ => 2 * ‖Sloc η‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul ((hScont.norm).pow 2)).intervalIntegrable _ _
    have h := intervalIntegral.integral_add (f := fun η : ℝ => 2 * ‖Hloc η‖ ^ 2)
      (g := fun η : ℝ => 2 * ‖Sloc η‖ ^ 2) (a := (-1 : ℝ)) (b := (1 : ℝ)) hf hg
    rw [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hD_neg11_le : (∫ η in (-1 : ℝ)..1, ‖Hloc η - Sloc η‖ ^ 2) ≤ 82 * X := by
    calc
      (∫ η in (-1 : ℝ)..1, ‖Hloc η - Sloc η‖ ^ 2)
          ≤ ∫ η in (-1 : ℝ)..1, (2 * ‖Hloc η‖ ^ 2 + 2 * ‖Sloc η‖ ^ 2) := hD_neg11
      _ = 2 * (∫ η in (-1 : ℝ)..1, ‖Hloc η‖ ^ 2) +
            2 * (∫ η in (-1 : ℝ)..1, ‖Sloc η‖ ^ 2) := hHS_split
      _ ≤ 2 * (40 * X) + 2 * X := by linarith [hH_int_le, hS_int_le]
      _ = 82 * X := by ring
  have hfinal_ineq : 82 * X ≤ 656 * X * Real.log X ^ 2 / den := by
    rw [le_div_iff₀ hdenpos]
    have h1 : 82 * X * den ≤ 82 * X * 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hden_lt_two) (by positivity)
    have h2 : 656 * X * (1 / 4) ≤ 656 * X * Real.log X ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_sq_ge (by positivity)
    norm_num at h1 h2
    linarith
  have hres : (∫ η in (-δ)..δ, ‖Hloc η - Sloc η‖ ^ 2) ≤
      656 * X * Real.log X ^ 2 / den :=
    hD_sub.trans (hD_neg11_le.trans hfinal_ineq)
  simpa [δ, Hloc, Sloc, one_div] using hres

theorem leaf_fourier_mean_square
    (hSelberg : ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          C * X * h * Real.log (2 * (q : ℝ) * X) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
  obtain ⟨CS, hCSpos, hSel⟩ := hSelberg
  refine ⟨10000 * (CS + 1), by positivity, ?_⟩
  intro X Q hX hQ q _ hqQ hqQprod χ
  have hXpos : 0 < X := by linarith
  have hqpos_nat : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos_nat
  have hprodpos : 0 < (q : ℝ) * Q := mul_pos (by linarith) (by linarith)
  let δ : ℝ := 1 / ((q : ℝ) * Q)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hqX : (q : ℝ) ≤ X := by
    have hm := mul_le_mul_of_nonneg_left hQ (show (0 : ℝ) ≤ (q : ℝ) by linarith)
    have hqle : (q : ℝ) ≤ (q : ℝ) * Q := by simpa using hm
    linarith
  have hlog_sq := log_two_mul_sq_le_r8f3w (q := (q : ℝ)) (Q := Q) (X := X) hX hQ hq hqQprod
  have hlogX_half : (1 / 2 : ℝ) ≤ Real.log X := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) hX)
  have hlog_sq_ge : (1 / 4 : ℝ) ≤ Real.log X ^ 2 := by nlinarith [hlogX_half]
  have hlog_sq_nonneg : 0 ≤ Real.log X ^ 2 := sq_nonneg _
  let T : ℝ := X * Real.log X ^ 2 / ((q : ℝ) * Q)
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    exact div_nonneg (mul_nonneg hXpos.le hlog_sq_nonneg) hprodpos.le
  let N : ℕ := Nat.ceil (100 * X ^ 3) + 1
  have hNpos : 0 < N := by dsimp [N]; omega
  have hNge : 100 * X ^ 3 ≤ (N : ℝ) := by
    dsimp [N]
    have h := Nat.le_ceil (100 * X ^ 3)
    push_cast
    linarith
  let GN : ℝ → ℂ := fun η => ∑ n ∈ Finset.range N,
    (if n = 0 then (0 : ℂ) else
      ((((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
        (Real.exp (-(n : ℝ) / X) : ℂ))) * phase ((n : ℝ) * η)
  let Hf : ℝ → ℂ := fun η =>
    (Complex.exp ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ)) - 1)⁻¹
  let Sf : ℝ → ℂ := fun η =>
    ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))⁻¹
  have hGNcont : Continuous GN := by
    dsimp [GN]
    refine continuous_finsetSum _ ?_
    intro n hn
    exact continuous_const.mul (continuous_phase_r8f3w.comp (by fun_prop))
  have hHfcont : Continuous Hf := by
    dsimp [Hf]
    exact continuous_H_r8f3w hXpos
  have hSfcont : Continuous Sf := by
    dsimp [Sf]
    exact continuous_sinv_r8f3w hXpos
  have hDcont : Continuous fun η : ℝ => ‖Hf η - Sf η‖ ^ 2 :=
    ((hHfcont.sub hSfcont).norm).pow 2
  have hpoint : ∀ η : ℝ, ‖smoothedFourierError χ X η‖ ^ 2 ≤
      4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2 := by
    intro η
    have hp := smoothedFourierError_sq_le_trunc_r8f3w χ hX hNpos hNge η
    simpa [GN, Hf, Sf] using hp
  have hEint : IntervalIntegrable
      (fun η : ℝ => ‖smoothedFourierError χ X η‖ ^ 2) volume (-δ) δ :=
    (((continuous_smoothedFourierError_r8f3w χ hXpos).norm).pow 2).intervalIntegrable _ _
  have hRcont : Continuous fun η : ℝ =>
      4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2 := by
    have h1 : Continuous fun η : ℝ => 4 * ‖GN η‖ ^ 2 :=
      continuous_const.mul ((hGNcont.norm).pow 2)
    have h2 : Continuous fun η : ℝ => 2 * ‖Hf η - Sf η‖ ^ 2 :=
      continuous_const.mul hDcont
    exact (h1.add continuous_const).add h2
  have hRint : IntervalIntegrable (fun η : ℝ =>
      4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2) volume (-δ) δ :=
    hRcont.intervalIntegrable _ _
  have hmonoE : (∫ η in (-δ)..δ, ‖smoothedFourierError χ X η‖ ^ 2) ≤
      ∫ η in (-δ)..δ, (4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith [hδpos]) hEint hRint
    intro η hη
    exact hpoint η
  have hIntGN2 : IntervalIntegrable (fun η : ℝ => ‖GN η‖ ^ 2) volume (-δ) δ :=
    ((hGNcont.norm).pow 2).intervalIntegrable _ _
  have hIntD2 : IntervalIntegrable (fun η : ℝ => ‖Hf η - Sf η‖ ^ 2) volume (-δ) δ :=
    hDcont.intervalIntegrable _ _
  have hRsplit : (∫ η in (-δ)..δ, (4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2)) =
      4 * (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) +
        (∫ _ in (-δ)..δ, (4 : ℝ)) +
        2 * (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) := by
    have h1 : IntervalIntegrable (fun η : ℝ => 4 * ‖GN η‖ ^ 2) volume (-δ) δ :=
      (continuous_const.mul ((hGNcont.norm).pow 2)).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun _ : ℝ => (4 : ℝ)) volume (-δ) δ :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun η : ℝ => 2 * ‖Hf η - Sf η‖ ^ 2) volume (-δ) δ :=
      (continuous_const.mul hDcont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (h1.add h4) h2,
      intervalIntegral.integral_add h1 h4,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hint4 : (∫ _ in (-δ)..δ, (4 : ℝ)) = 8 * δ := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  have hmain_bound : (∫ η in (-δ)..δ, ‖smoothedFourierError χ X η‖ ^ 2) ≤
      4 * (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) + 8 * δ +
        2 * (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) := by
    calc
      (∫ η in (-δ)..δ, ‖smoothedFourierError χ X η‖ ^ 2)
          ≤ ∫ η in (-δ)..δ, (4 * ‖GN η‖ ^ 2 + 4 + 2 * ‖Hf η - Sf η‖ ^ 2) := hmonoE
      _ = 4 * (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) +
            (∫ _ in (-δ)..δ, (4 : ℝ)) +
            2 * (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) := hRsplit
      _ = 4 * (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) + 8 * δ +
            2 * (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) := by rw [hint4]
  let A : ℝ := 18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2
  have hAcoef : 4 * A + 32 + 2 * 656 ≤ 10000 * (CS + 1) := by
    dsimp [A]
    have hpi2 : Real.pi ^ 2 ≤ 16 := by
      have hp := Real.pi_le_four
      have hp0 := Real.pi_pos
      nlinarith
    have hCSnonneg : 0 ≤ CS := le_of_lt hCSpos
    have hpi2CS : Real.pi ^ 2 * CS ≤ 16 * CS :=
      mul_le_mul_of_nonneg_right hpi2 hCSnonneg
    nlinarith [hpi2, hpi2CS, hCSnonneg, sq_nonneg Real.pi, Real.pi_pos]
  have hcombine : ∀ (g d c : ℝ),
      (∫ η in (-δ)..δ, ‖smoothedFourierError χ X η‖ ^ 2) ≤ 4 * g + c + 2 * d →
      g ≤ A * T → d ≤ 656 * T → c ≤ 32 * T →
      (∫ η in (-δ)..δ, ‖smoothedFourierError χ X η‖ ^ 2) ≤
        10000 * (CS + 1) * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
    intro g d c hE hg hd hc
    have h1 : 4 * g + c + 2 * d ≤ 4 * (A * T) + 32 * T + 2 * (656 * T) := by
      linarith [hg, hd, hc]
    have h2 : 4 * (A * T) + 32 * T + 2 * (656 * T) =
        (4 * A + 32 + 2 * 656) * T := by ring
    have h3 : (4 * A + 32 + 2 * 656) * T ≤ (10000 * (CS + 1)) * T :=
      mul_le_mul_of_nonneg_right hAcoef hT_nonneg
    have h4 : (10000 * (CS + 1)) * T =
        10000 * (CS + 1) * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
      dsimp [T]
      field_simp [hprodpos.ne'] <;> ring
    linarith [hE, h1, h2, h3, h4]
  have hT_lower_half : (1 / 2 : ℝ) / ((q : ℝ) * Q) ≤ T := by
    dsimp [T]
    have hXlog_ge : (1 / 2 : ℝ) ≤ X * Real.log X ^ 2 := by
      nlinarith [hX, hlog_sq_ge, hXpos]
    exact div_le_div_of_nonneg_right hXlog_ge hprodpos.le
  rcases le_or_gt (2 : ℝ) ((q : ℝ) * Q) with hcase | hcase
  · have hGN_bd0 := fourier_GN_large_bound_r8f3w χ hX hCSpos hSel hqX hqQprod hlog_sq hcase hlog_sq_ge
    have hGN_bd : (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) ≤ A * T := by
      have hAT : A * T =
          (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
            ((q : ℝ) * Q) := by
        dsimp [A, T]
        field_simp [hprodpos.ne'] <;> ring
      rw [hAT]
      simpa [δ, GN, N] using hGN_bd0
    have hD_bd0 := fourier_D_large_bound_r8f3w (den := (q : ℝ) * Q) (X := X)
      hX hcase hlog_sq_ge
    have hD_bd : (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) ≤ 656 * T := by
      have hTrew : 656 * T =
          656 * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
        dsimp [T]
        field_simp [hprodpos.ne'] <;> ring
      rw [hTrew]
      simpa [δ, Hf, Sf] using hD_bd0
    have hconst_bd : 8 * δ ≤ 32 * T := by
      have hm := mul_le_mul_of_nonneg_left hT_lower_half (by norm_num : (0 : ℝ) ≤ 32)
      have h1 : 32 * ((1 / 2 : ℝ) / ((q : ℝ) * Q)) =
          16 / ((q : ℝ) * Q) := by field_simp [hprodpos.ne'] <;> ring
      have h2 : 8 * δ = 8 / ((q : ℝ) * Q) := by dsimp [δ]; ring
      have hle : (8 : ℝ) / ((q : ℝ) * Q) ≤ 16 / ((q : ℝ) * Q) :=
        div_le_div_of_nonneg_right (by norm_num) hprodpos.le
      linarith [hm, h1, h2, hle]
    exact hcombine _ _ _ hmain_bound hGN_bd hD_bd hconst_bd
  · have hprod_ge_one : (1 : ℝ) ≤ (q : ℝ) * Q := by
      have hm := mul_le_mul_of_nonneg_right hq (by linarith : (0 : ℝ) ≤ Q)
      have hm' : (1 : ℝ) * Q ≤ (q : ℝ) * Q := by simpa using hm
      linarith
    have hGN_bd0 := fourier_GN_small_bound_r8f3w χ hX hCSpos hSel hqX hlog_sq
      hprod_ge_one hcase hlog_sq_ge
    have hGN_bd : (∫ η in (-δ)..δ, ‖GN η‖ ^ 2) ≤ A * T := by
      have hAT : A * T =
          (18 * Real.pi ^ 2 * CS + 4 * Real.pi ^ 2) * X * Real.log X ^ 2 /
            ((q : ℝ) * Q) := by
        dsimp [A, T]
        field_simp [hprodpos.ne'] <;> ring
      rw [hAT]
      simpa [δ, GN, N] using hGN_bd0
    have hD_bd0 := fourier_D_small_bound_r8f3w (den := (q : ℝ) * Q) (X := X)
      hX hprod_ge_one hcase hlog_sq_ge
    have hD_bd : (∫ η in (-δ)..δ, ‖Hf η - Sf η‖ ^ 2) ≤ 656 * T := by
      have hTrew : 656 * T =
          656 * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
        dsimp [T]
        field_simp [hprodpos.ne'] <;> ring
      rw [hTrew]
      simpa [δ, Hf, Sf] using hD_bd0
    have hδle1 : δ ≤ 1 := by
      dsimp [δ]
      have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hprod_ge_one
      simpa using h1
    have hT_ge_quarter : (1 / 4 : ℝ) ≤ T := by
      have hinv_ge_half : (1 / 2 : ℝ) ≤ 1 / ((q : ℝ) * Q) :=
        one_div_le_one_div_of_le hprodpos (le_of_lt hcase)
      have hXlog_ge : (1 / 2 : ℝ) ≤ X * Real.log X ^ 2 := by
        nlinarith [hX, hlog_sq_ge, hXpos]
      have hlogsq : 0 ≤ Real.log X ^ 2 := sq_nonneg _
      have hT_half : X * Real.log X ^ 2 / 2 ≤ T := by
        have hXlog_nonneg : 0 ≤ X * Real.log X ^ 2 := mul_nonneg hXpos.le hlogsq
        have hmul := mul_le_mul_of_nonneg_left hinv_ge_half hXlog_nonneg
        have h1 : X * Real.log X ^ 2 * (1 / 2) = X * Real.log X ^ 2 / 2 := by ring
        have h2 : X * Real.log X ^ 2 * (1 / ((q : ℝ) * Q)) = T := by dsimp [T]; ring
        linarith [hmul, h1, h2]
      nlinarith [hT_half, hX]
    have hconst_bd : 8 * δ ≤ 32 * T := by
      nlinarith [hδpos, hδle1, hT_ge_quarter]
    exact hcombine _ _ _ hmain_bound hGN_bd hD_bd hconst_bd

/-- LEAF: MEDIUM. The Fejer localization in the 1995 corrigendum pages 215 and 216,
display 18. The circle function includes the indicator of the minor arcs.
CONDITIONAL on integrability, periodicity and the local mass bound. -/
theorem leaf_fejer_localization :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
  classical
  let w : ℤ → ℝ := fun k => 1 / |(k : ℝ) + 1 / 2| ^ 2
  let W : ℝ := ∑' k : ℤ, w k
  have hws : Summable w := by
    simpa only [w, Real.rpow_two] using
      (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hw0 : ∀ k : ℤ, 0 ≤ w k := by
    intro k
    dsimp [w]
    positivity
  have hWpos : 0 < W := by
    have hle : w 0 ≤ W := by
      have h := hws.sum_le_tsum ({0} : Finset ℤ) (fun k hk => hw0 k)
      simpa using h
    have h0 : w 0 = 4 := by norm_num [w]
    linarith
  refine ⟨72 * W, by positivity, ?_⟩
  intro X H M f hX hH hM hper hf hwin
  let s : Set ℝ := Set.Ioc (0 : ℝ) 1
  let coef : ℤ → ℂ := fun n => ∫ ξ in s, f ξ * phase (-((n : ℝ) * ξ))
  let I : ℝ := ∫ ξ in s, ‖f ξ‖
  have hcoef_m (m : ℕ) :
      (∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)) = coef (m : ℤ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp only [coef, s]
    apply integral_congr_ae
    filter_upwards with t
    have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; ring
    rw [hcast]
    have harg : -(m : ℝ) * t = -((m : ℝ) * t) := by ring
    rw [harg]
  have hIeq : (∫ t in (0 : ℝ)..1, ‖f t‖) = I := by
    dsimp only [I, s]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hI_nonneg : 0 ≤ I := by
    dsimp only [I]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx => norm_nonneg _)
  let V : Finset ℕ := (evenWindow X H).image (fun m => m / 2)
  have htwodiv : ∀ m : ℕ, Even m → 2 * (m / 2) = m := by
    intro m hm
    have hmod : m % 2 = 0 := Nat.even_iff.mp hm
    omega
  have hinj : Set.InjOn (fun m : ℕ => m / 2) ↑(evenWindow X H) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    have hae := htwodiv a (Finset.mem_filter.mp ha).2
    have hbe := htwodiv b (Finset.mem_filter.mp hb).2
    simp only at hab
    omega
  have hsum_target :
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) =
        ∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2 := by
    calc
      (∑ m ∈ evenWindow X H,
          ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2)
          = ∑ m ∈ evenWindow X H, ‖coef (m : ℤ)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [hcoef_m m]
      _ = ∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2 := by
            dsimp only [V]
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro m hm
              have hm2 := htwodiv m (Finset.mem_filter.mp hm).2
              have hcast : 2 * ((m / 2 : ℕ) : ℤ) = (m : ℤ) := by
                push_cast
                exact_mod_cast hm2
              rw [hcast]
            · exact hinj
  by_cases hVempty : V = ∅
  · rw [hsum_target]
    have hzero : (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) = 0 := by
      simp [hVempty]
    rw [hzero, hIeq]
    have hHpos : 0 < H := by linarith
    have hCpos : 0 < 72 * W := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpos.le hHpos.le) hM) hI_nonneg
  · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
    let M0 : ℕ := V.min' hVne
    let Mmax : ℕ := V.max' hVne
    let L : ℕ := max (Nat.ceil (H / 2)) V.card
    have hV_eq : V = Finset.Icc M0 Mmax := by
      apply Finset.Subset.antisymm
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le V k hk, Finset.le_max' V k hk⟩
      · intro k hk
        obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
        have hM0mem : M0 ∈ V := Finset.min'_mem V hVne
        have hMmaxmem : Mmax ∈ V := Finset.max'_mem V hVne
        obtain ⟨m0, hm0ew, hm0div⟩ := Finset.mem_image.mp hM0mem
        obtain ⟨m1, hm1ew, hm1div⟩ := Finset.mem_image.mp hMmaxmem
        have hm0even : Even m0 := (Finset.mem_filter.mp hm0ew).2
        have hm1even : Even m1 := (Finset.mem_filter.mp hm1ew).2
        have h2M0 : 2 * M0 = m0 := by
          rw [← hm0div]
          exact htwodiv m0 hm0even
        have h2Mmax : 2 * Mmax = m1 := by
          rw [← hm1div]
          exact htwodiv m1 hm1even
        have hmem2 : 2 * k ∈ evenWindow X H := by
          apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_Icc.mpr
            have hb0 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm0ew).1
            have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm1ew).1
            constructor <;> omega
          · exact even_two_mul k
        refine Finset.mem_image.mpr ⟨2 * k, hmem2, ?_⟩
        exact Nat.mul_div_right k (by norm_num)
    have hcardV : V.card = Mmax + 1 - M0 := by
      rw [hV_eq, Nat.card_Icc]
    have hVcard_le_L : V.card ≤ L := le_max_right _ _
    have hVlt : ∀ k ∈ V, k - M0 < L := by
      intro k hk
      have hklo : M0 ≤ k := Finset.min'_le V k hk
      have hkmax : k ≤ Mmax := by
        rw [hV_eq] at hk
        exact (Finset.mem_Icc.mp hk).2
      have hM0leMmax : M0 ≤ Mmax :=
        Finset.min'_le V Mmax (Finset.max'_mem V hVne)
      omega
    have hceil_le_H : ((Nat.ceil (H / 2) : ℕ) : ℝ) ≤ H := by
      have hlt : ((Nat.ceil (H / 2) : ℕ) : ℝ) < H / 2 + 1 :=
        Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H / 2)
      linarith
    have hLge : ((Nat.ceil (H / 2) : ℕ) : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hLpos : 0 < L := by
      have h1R : (1 : ℝ) ≤ (Nat.ceil (H / 2) : ℝ) :=
        le_trans (by linarith : (1 : ℝ) ≤ H / 2) (Nat.le_ceil (H / 2))
      have h1N : 1 ≤ Nat.ceil (H / 2) := by exact_mod_cast h1R
      have hmax : Nat.ceil (H / 2) ≤ L := le_max_left _ _
      omega
    have hHle4L : H ≤ 4 * (L : ℝ) := by
      have h1 : H / 2 ≤ ((Nat.ceil (H / 2) : ℕ) : ℝ) := Nat.le_ceil _
      linarith
    have hVcard_eq_ew : V.card = (evenWindow X H).card := by
      dsimp only [V]
      exact Finset.card_image_of_injOn hinj
    have hVcardle : (V.card : ℝ) ≤ H + 1 := by
      rw [hVcard_eq_ew]
      calc
        ((evenWindow X H).card : ℝ)
            ≤ ((Finset.Icc ⌈X⌉₊ ⌊X + H⌋₊).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ H + 1 := by
          have hale : ⌈X⌉₊ ≤ ⌊X + H⌋₊ + 1 := by
            rw [Nat.ceil_le]
            push_cast
            have hfloor : (⌊X + H⌋₊ : ℝ) ≤ X + H :=
              Nat.floor_le (by linarith)
            have hlt : X + H < (⌊X + H⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one (X + H)
            linarith
          rw [Nat.card_Icc, Nat.cast_sub hale]
          push_cast
          have hfloor : (⌊X + H⌋₊ : ℝ) ≤ X + H :=
            Nat.floor_le (by linarith)
          have hceil : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
          linarith
    have hLle2H : (L : ℝ) ≤ 2 * H := by
      have h1 : ((Nat.ceil (H / 2) : ℕ) : ℝ) ≤ 2 * H := by linarith
      have h2 : (V.card : ℝ) ≤ 2 * H := by linarith
      dsimp only [L]
      rw [Nat.cast_max]
      exact max_le h1 h2
    have hfs : IntegrableOn f s :=
      periodic_integrableOn_Ioc_r8f3w hper hf (by norm_num : (0 : ℝ) ≤ 1)
    let P : Finset (ℕ × ℕ) := (Finset.range (2 * L)) ×ˢ (Finset.range (2 * L))
    let qfreq : ℕ × ℕ → ℤ := fun p =>
      2 * (M0 : ℤ) + 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)
    have hU0 : 0 ≤ 36 * W * (L : ℝ) ^ 2 * M := by
      have hW0 : 0 ≤ W := le_of_lt hWpos
      positivity
    have hkernel_bound : ∀ ξ ∈ s,
        (∫ α in s, ‖f α‖ *
          ‖∑ n ∈ P, phase (((qfreq n : ℤ) : ℝ) * (α - ξ))‖) ≤
          36 * W * (L : ℝ) ^ 2 * M := by
      intro ξ hξ
      have hneg := phase_weighted_window_le_r8f3w L hLpos H M hH hM M0 f
        hper hf hwin hHle4L ξ hξ
      have hbridge : ∀ α : ℝ,
          ‖∑ n ∈ P, phase (((qfreq n : ℤ) : ℝ) * (α - ξ))‖ =
            ‖∑ n ∈ P, phase ((((-qfreq n : ℤ) : ℝ) * (α - ξ)))‖ := by
        intro α
        exact norm_sum_phase_eq_neg_r8f3w P qfreq (α - ξ)
      simp_rw [hbridge]
      simpa only [P, qfreq] using hneg
    have hpair :
        (∑ n ∈ P, ‖coef (qfreq n)‖ ^ 2) ≤
          I * (36 * W * (L : ℝ) ^ 2 * M) := by
      have h := phase_quadratic_le_r8f3w (v := P) (freq := qfreq) (f := f) hfs
        (36 * W * (L : ℝ) ^ 2 * M) hU0 hkernel_bound
      simpa only [coef, I] using h
    have hcoef2eq (k : ℕ) :
        coef (2 * (k : ℤ)) =
          ∫ α in Set.Ioc (0 : ℝ) 1,
            f α * phase (-((((2 * k : ℕ) : ℝ)) * α)) := by
      dsimp only [coef, s]
      apply integral_congr_ae
      filter_upwards with α
      have hcast : (((2 * (k : ℤ) : ℤ) : ℝ)) = ((2 * k : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
    have hduplic_raw := phase_duplication_sum_r8f3w L hLpos V hVne hVlt f
    have hduplic :
        (L : ℝ) * (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) ≤
          ∑ p ∈ P, ‖coef (qfreq p)‖ ^ 2 := by
      have hLsum : (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) =
          ∑ k ∈ V, ‖∫ α in Set.Ioc (0 : ℝ) 1,
            f α * phase (-((((2 * k : ℕ) : ℝ)) * α))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hcoef2eq k]
      rw [hLsum]
      simp only [coef, P, qfreq, M0]
      exact hduplic_raw
    have hLrpos : 0 < (L : ℝ) := by exact_mod_cast hLpos
    have htarget_le :
        (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) ≤
          I * (36 * W * (L : ℝ) * M) := by
      have hmul : (L : ℝ) * (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) ≤
          (L : ℝ) * (I * (36 * W * (L : ℝ) * M)) := by
        calc
          (L : ℝ) * (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2)
              ≤ ∑ p ∈ P, ‖coef (qfreq p)‖ ^ 2 := hduplic
          _ ≤ I * (36 * W * (L : ℝ) ^ 2 * M) := hpair
          _ = (L : ℝ) * (I * (36 * W * (L : ℝ) * M)) := by ring
      by_contra hnot
      push_neg at hnot
      have hlt := mul_lt_mul_of_pos_left hnot hLrpos
      linarith
    have hfinal :
        (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) ≤
          (72 * W) * H * M * I := by
      have hcoef_nonneg : 0 ≤ 36 * W * M * I := by
        have hW0 : 0 ≤ W := le_of_lt hWpos
        positivity
      calc
        (∑ k ∈ V, ‖coef (2 * (k : ℤ))‖ ^ 2) ≤ I * (36 * W * (L : ℝ) * M) :=
          htarget_le
        _ = (36 * W * M * I) * (L : ℝ) := by ring
        _ ≤ (36 * W * M * I) * (2 * H) :=
          mul_le_mul_of_nonneg_left hLle2H hcoef_nonneg
        _ = (72 * W) * H * M * I := by ring
    rw [hsum_target, hIeq]
    exact hfinal

/-- LEAF: HARD. Languasco and Perelli 1996 page 360 display 26 and the bound below it.
The major arc and singular series estimates use Kaczorowski, Perelli and Pintz 1993
pages 277 to 281, including Lemma 2. The minor arc localization uses the 1995
corrigendum. Use the fixed power range with exponent strictly between zero and one.
CONDITIONAL on the smoothed Fourier mean square and Fejer localization. -/
theorem leaf_corrected_energy
    (hFourier : ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q))
    (hFejer : ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3 := by
  sorry

/-- LEAF: EASY. Languasco and Perelli 1996 display 26 and BHP1997 page 6.
The smoothed main term has a uniform positive linear lower bound on the window. -/
theorem leaf_main_term :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 < X → ∀ m : ℕ, X ≤ m → (m : ℝ) ≤ 2 * X →
      c * X ≤ Real.exp (-(m : ℝ) / X) * ((m : ℝ) * Thm2.sing (m / 2)) := by
  refine ⟨Real.exp (-2) * (2 * Thm2.C2), by have := Thm2.C2_pos; positivity, ?_⟩
  intro X hX m hlo hhi
  have hC2 := Thm2.C2_pos
  have hsing : 2 * Thm2.C2 ≤ Thm2.sing (m / 2) := by
    unfold Thm2.sing
    exact le_mul_of_one_le_right (by have := Thm2.C2_pos; positivity)
      (LeanLab.ChenExplicit.one_le_oddFactor _)
  have hexp : Real.exp (-2) ≤ Real.exp (-(m : ℝ) / X) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_iff₀ hX).mpr (by linarith)
  calc
    Real.exp (-2) * (2 * Thm2.C2) * X = Real.exp (-2) * (X * (2 * Thm2.C2)) := by ring
    _ ≤ Real.exp (-(m : ℝ) / X) * ((m : ℝ) * Thm2.sing (m / 2)) := by
      gcongr

/-- LEAF: EASY. Kaczorowski, Perelli and Pintz 1993 page 276, passage from the
weighted count to the corollary. At an exceptional index the proper prime powers
contribute less than any fixed positive multiple of the index, eventually. -/
theorem leaf_prime_powers :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ¬ IsGoldbachSum m → |r2 m| ≤ ε * m := by
  intro ε hε
  have hlo := isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num)
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlo.bound (show 0 < ε / 4 by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with m hsmall hm hbad
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hweight : 0 ≤ r2 m := sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hlog : Real.log (m : ℝ) ^ 2 ≤ ε / 4 * Real.sqrt m := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log (m : ℝ))), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg (m : ℝ))] using hsmall
  rw [abs_of_nonneg hweight]
  calc r2 m ≤ 4 * Real.sqrt m * Real.log m ^ 2 := r2_le_sqrt_log_sq hm hbad
    _ ≤ 4 * Real.sqrt m * (ε / 4 * Real.sqrt m) := by gcongr
    _ = ε * (Real.sqrt m) ^ 2 := by ring
    _ = ε * m := by rw [Real.sq_sqrt hm0]

/-- LEAF: EASY. Languasco and Perelli 1996 page 360 after display 26,
the finite Chebyshev count on the same closed interval.
CONDITIONAL on the pointwise margin and energy bound. -/
theorem leaf_count {X H a B : ℝ} {f : ℕ → ℝ} (ha : 0 < a)
    (hlarge : ∀ m ∈ evenWindow X H, ¬ IsGoldbachSum m → a ≤ |f m|)
    (henergy : ∑ m ∈ evenWindow X H, (f m) ^ 2 ≤ B) :
    (exceptions X H : ℝ) ≤ B / a ^ 2 := by
  unfold exceptions
  apply count_from_energy (f := f) ha _ _ henergy
  · intro m hm
    obtain ⟨hmem, heven, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hmem, heven⟩
  · intro m hm
    obtain ⟨hmem, heven, hbad⟩ := mem_filter.mp hm
    exact hlarge m (mem_filter.mpr ⟨hmem, heven⟩) hbad

/-- Kaczorowski, Perelli and Pintz 1993 page 276 Corollary, in the fixed power range.
Languasco and Perelli 1996 page 360 derives this count from the corrected moment.
CONDITIONAL on the displayed corrected moment and its pointwise correction bound. -/
theorem exception_count_of_corrected_energy {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      (exceptions X (X ^ δ) : ℝ) ≤ K * X ^ (δ / 2) * Real.log X ^ 3 := by
  obtain ⟨c, hc, hmain⟩ := leaf_main_term
  obtain ⟨N₀, hpow⟩ := eventually_atTop.mp (leaf_prime_powers (c / 8) (by positivity))
  obtain ⟨C, hC, henergy⟩ := hmoment
  let K : ℝ := C / (c / 2) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hcorrection := (isLittleO_log_rpow_atTop (r := δ / 8) (by positivity)).bound
    (show 0 < c / (4 * C) by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [henergy, hcorrection, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (N₀ : ℝ)] with X henergy hcorrection hX hN₀
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hshort : X ^ δ ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hδ1.le
  have hroot : Real.sqrt (Real.log X * Real.log (X ^ δ)) ≤ Real.log X := by
    calc
      _ ≤ Real.sqrt (Real.log X ^ 2) := by
        rw [Real.log_rpow hX0]
        apply Real.sqrt_le_sqrt
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hlog.le hδ1.le) hlog.le
      _ = _ := Real.sqrt_sq hlog.le
  have hxcor : 0 < X ^ (δ / 8) := by positivity
  have hclog : Real.log X ≤ c / (4 * C) * X ^ (δ / 8) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos hxcor] using hcorrection
  obtain ⟨F, hF, henergy⟩ := henergy
  have hpoint : ∀ m ∈ evenWindow X (X ^ δ), ¬ IsGoldbachSum m →
      c / 2 * X ≤ |correctedError X F m| := by
    intro m hm hbad
    have hbounds := mem_Icc.mp (mem_filter.mp hm).1
    have hlo : X ≤ (m : ℝ) := Nat.ceil_le.mp hbounds.1
    have hhi : (m : ℝ) ≤ 2 * X :=
      ((Nat.le_floor_iff (by positivity : 0 ≤ X + X ^ δ)).mp hbounds.2).trans
        (by linarith)
    have hmN : N₀ ≤ m := by exact_mod_cast hN₀.trans hlo
    have hr := (le_abs_self (r2 m)).trans (hpow m hmN hbad)
    have hexp0 : 0 ≤ Real.exp (-(m : ℝ) / X) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-(m : ℝ) / X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le)
    have hr' : Real.exp (-(m : ℝ) / X) * r2 m ≤ c / 4 * X := by
      calc
        _ ≤ Real.exp (-(m : ℝ) / X) * (c / 8 * m) :=
          mul_le_mul_of_nonneg_left hr hexp0
        _ ≤ 1 * (c / 8 * m) :=
          mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhi hc.le]
    have hF' : |F m| ≤ c / 4 * X := by
      calc
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ)) := hF m hm
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) * Real.log X := by gcongr
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) * (c / (4 * C) * X ^ (δ / 8)) := by
          gcongr
        _ = c / 4 * X := by
          rw [← Real.rpow_mul hX0.le, show δ * (-1 / 8) = -(δ / 8) by ring,
            Real.rpow_neg hX0.le]
          field_simp
    have hneg : correctedError X F m ≤ -(c / 2 * X) := by
      unfold correctedError
      rw [mul_sub]
      linarith [hmain X hX0 m hlo hhi, (le_abs_self (F m)).trans hF']
    exact (by simpa only [neg_neg] using neg_le_neg hneg :
      c / 2 * X ≤ -correctedError X F m).trans (neg_le_abs _)
  have hcount := leaf_count (a := c / 2 * X) (by positivity) hpoint henergy
  convert hcount using 1
  rw [← Real.rpow_mul hX0.le, show δ * (1 / 2) = δ / 2 by ring]
  dsimp only [K]
  field_simp

/-- BHP1997 pages 1 and 2 and Languasco and Perelli 1996 page 360.
CONDITIONAL on the corrected moment and its correction bound at one positive power. -/
theorem theorem1_of_corrected_energy {δ : ℝ} (hδ : 0 < δ) (hδmin : δ < 11 / 160)
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) : Theorem1 := by
  have hδ1 : δ < 1 := by linarith
  intro θ hθ
  apply Decomp132.cover_short_intervals hδ hδ1 (hδmin.trans_le hθ)
  intro A hA
  obtain ⟨K, hK, hcount⟩ := exception_count_of_corrected_energy hδ hδ1 hmoment
  have hlogs := (isLittleO_log_rpow_rpow_atTop (s := δ / 2) (A + 3)
    (by positivity)).bound (show 0 < 1 / (2 * K) by positivity)
  have hfinal : ∀ᶠ X : ℝ in atTop,
      (exceptions X (X ^ δ) : ℝ) < X ^ δ / Real.log X ^ A := by
    filter_upwards [hcount, hlogs, eventually_ge_atTop (2 : ℝ)] with X hcount hlogs hX
    have hX0 : 0 < X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    refine hcount.trans_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr ?_)
    have hxhalf : 0 < X ^ (δ / 2) := by positivity
    have hlogpow : Real.log X ^ (A + 3) ≤ 1 / (2 * K) * X ^ (δ / 2) := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
        abs_of_pos hxhalf] using hlogs
    have hmargin : K * Real.log X ^ (A + 3) < X ^ (δ / 2) := by
      have hh := mul_le_mul_of_nonneg_left hlogpow hK.le
      rw [← mul_assoc, show K * (1 / (2 * K)) = 1 / 2 by field_simp] at hh
      linarith
    have hstrict := mul_lt_mul_of_pos_right hmargin hxhalf
    rw [← Real.rpow_add hX0, show δ / 2 + δ / 2 = δ by ring] at hstrict
    rw [Real.rpow_add hlog, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hstrict
    convert hstrict using 1; ring
  exact eventually_atTop.mp hfinal

/-- BHP1997 page 1 Theorem 1, by the Languasco and Perelli 1996 repair.
CONDITIONAL on Dirichlet GRH and the four open analytic leaves above. -/
theorem theorem1_of_grh (hG : LeanLab.DERZ1997.GRH) : Theorem1 := by
  apply theorem1_of_corrected_energy (δ := 11 / 320) (by norm_num) (by norm_num)
  exact leaf_corrected_energy (leaf_fourier_mean_square (leaf_selberg_smoothed hG))
    leaf_fejer_localization (by norm_num) (by norm_num)

/-- BHP1997 page 1 display 1.2. The restricted convolution is the number of ordered
prime pairs in the two specified intervals whose sum is the target. -/
theorem display12_convolution_eq_card (I J : Finset ℕ) (N : ℕ) :
    Decomp132.convolution I J Decomp132.primeWeight Decomp132.primeWeight N =
      (((I ×ˢ J).filter fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N).card : ℝ) := by
  classical
  calc
    _ = ∑ p ∈ I ×ˢ J, if p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N then (1 : ℝ) else 0 := by
      rw [Finset.sum_product]
      unfold Decomp132.convolution
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      by_cases hsum : k + m = N
      · by_cases hk : k.Prime <;> by_cases hm : m.Prime <;>
          simp [Decomp132.primeWeight, hk, hm, hsum]
      · simp [hsum]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

end

end LeanLab.BHP1997.GrhRoute1227
