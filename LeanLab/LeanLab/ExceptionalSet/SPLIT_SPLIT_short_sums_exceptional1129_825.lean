import LeanLab.Linnik.ExplicitFormula.DensityLayer
import LeanLab.ExceptionalSet.Decomp1524c

/-!
Gallagher 1970 pages 336 to 338. Displays 28 and 30 use the conductor form of
Siegel and a multiplicity weighted count of primitive zeros. For display 27
the reductions end at Knapowski 1962 page 169 display 2.1. The scalar examples
test which inputs suffice for repulsion.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825

/-- LEAF. Class EASY. Gallagher 1970 page 336 display 27 and page 337 display 28.
If the exceptional gap is at least s/T, choosing the first strip constant so that
e c₁ ≤ s log 2 bounds the logarithmic factor in display 27 by log T.
AI wrote the Lean code. -/
theorem leaf_repulsion_log_cap825 {T δ s c₁ : ℝ}
    (hT : 2 ≤ T) (hs : 0 < s) (hc₁ : 0 < c₁)
    (hgap : s / T ≤ δ) (hscale : Real.exp 1 * c₁ ≤ s * Real.log 2) :
    Real.log (Real.exp 1 * c₁ / (δ * Real.log T)) ≤ Real.log T := by
  have hT0 : 0 < T := by linarith
  have hδ : 0 < δ := (div_pos hs hT0).trans_le hgap
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ (mul_pos hδ hlog)).2
  calc
    Real.exp 1 * c₁ ≤ s * Real.log 2 := hscale
    _ ≤ s * Real.log T := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hT) hs.le
    _ ≤ (δ * T) * Real.log T := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT0).1 hgap) hlog.le
    _ = T * (δ * Real.log T) := by ring

/-- LEAF. Class EASY. Gallagher 1970 page 336 display 27 and page 337 display 28.
Every real part at most one half satisfies display 27 if its width is bounded
using the exponent one case of display 28. -/
theorem leaf_repulsion_left_half825 {T δ s c₁ c₂ σ : ℝ}
    (hT : 2 ≤ T) (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hgap : s / T ≤ δ) (hscale : Real.exp 1 * c₁ ≤ s * Real.log 2)
    (hhalf : c₂ ≤ 1 / 2) (hσ : σ ≤ 1 / 2) :
    σ ≤ 1 - c₂ / Real.log T * Real.log (Real.exp 1 * c₁ / (δ * Real.log T)) := by
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hcap := leaf_repulsion_log_cap825 hT hs hc₁ hgap hscale
  have hwidth := mul_le_mul_of_nonneg_left hcap (div_nonneg hc₂ hlog.le)
  rw [div_mul_cancel₀ _ hlog.ne'] at hwidth
  linarith

open Finset

/-- LEAF. Class EASY. Gallagher 1970 page 338, partial summation after display 30.
Apply the finite density estimate with one index for each copy of a zero.
The multiplicities may be zero. -/
theorem leaf_weighted_layer825 {ι : Type*} (I : Finset ι) (β : ι → ℝ) (m : ι → ℕ)
    {η x Y A : ℝ} (hx : 1 < x) (hY : 0 < Y) (hYx : Y ≤ Real.sqrt x)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hβ : ∀ i ∈ I, 0 ≤ β i ∧ β i ≤ 1 - η)
    (hcount : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ I.filter (fun i => α ≤ β i), (m i : ℝ)) ≤ A * Y ^ (1 - α)) :
    ∑ i ∈ I, (m i : ℝ) * x ^ (β i - 1) ≤ 3 * A * x ^ (-η / 2) := by
  classical
  let J := I.sigma fun i => range (m i)
  let b := fun z : Σ _ : ι, ℕ => β z.1
  have hJ (z) (hz : z ∈ J) : 0 ≤ b z ∧ b z ≤ 1 - η :=
    hβ _ (mem_sigma.mp hz).1
  have hcnt (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
      ((J.filter (fun z => α ≤ b z)).card : ℝ) ≤ A * Y ^ (1 - α) := by
    have heq : J.filter (fun z => α ≤ b z) =
        (I.filter (fun i => α ≤ β i)).sigma (fun i => range (m i)) := by
      ext ⟨i, j⟩
      simp [J, b, and_left_comm, and_comm]
    simpa [heq, card_sigma] using hcount α hα
  have h := Decomp1524c.zero_sum_le J b hx hY hYx hA hη (by linarith) hJ hcnt
  simpa [J, b, sum_sigma, nsmul_eq_mul] using h

/-- LEAF. Class EASY. Gallagher 1970 page 338 after display 30.
With P = n^θ, T = P^10 and x = n/P^8, small θ gives T^K ≤ √x.
The factor x^(-η/2) then saves at least exp(-η log n/4). -/
theorem leaf_density_scale825 {n θ K : ℝ} (hn : 1 < n)
    (hθ : θ ≤ 1 / 16) (hK : 40 * K * θ ≤ 1) :
    let P := n ^ θ
    let T := P ^ 10
    let x := n / P ^ 8
    1 < x ∧ T ^ K ≤ Real.sqrt x ∧
      ∀ η : ℝ, 0 ≤ η → x ^ (-η / 2) ≤ Real.exp (-(1 / 4 : ℝ) * η * Real.log n) := by
  intro P T x
  have hn0 : 0 < n := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hn0 _
  have hT : 0 < T := pow_pos hP _
  have hx : 0 < x := div_pos hn0 (pow_pos hP _)
  have hL : 0 < Real.log n := Real.log_pos hn
  have hLP : Real.log P = θ * Real.log n := Real.log_rpow hn0 θ
  have hLT : Real.log T = 10 * (θ * Real.log n) := by
    rw [Real.log_pow, hLP]; norm_num
  have hlx : Real.log x = (1 - 8 * θ) * Real.log n := by
    rw [Real.log_div hn0.ne' (pow_pos hP 8).ne', Real.log_pow, hLP]
    push_cast
    ring
  have hcoeff : 1 / 2 ≤ 1 - 8 * θ := by linarith
  refine ⟨(Real.log_pos_iff hx.le).mp (hlx ▸ mul_pos (by linarith) hL), ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT, Real.rpow_def_of_pos hx,
      Real.exp_le_exp, hLT, hlx]
    have h := mul_le_mul_of_nonneg_right
      (show 10 * θ * K ≤ (1 - 8 * θ) / 2 by nlinarith) hL.le
    linarith
  · intro η hη
    rw [Real.rpow_def_of_pos hx, Real.exp_le_exp, hlx]
    have h := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hη hL.le)
    linarith

open LeanLab.Linnik.ExplicitFormula
open LeanLab.Linnik.Decomp1532b (zeroCount gallagher_density)
open scoped Classical

/-- LEAF. Class MEDIUM. Gallagher 1970 page 336 display 25 and page 338 after display 30.
At any horizontal cutoff in the critical strip, count a zero once for each
unit of multiplicity. A polynomial bound covers the lower cutoffs. -/
theorem leaf_family_density825 :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ T : ℝ, Real.exp 8 ≤ T →
    ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ,
      (∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        (∑ k ∈ range ⌊T⌋₊, ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)), ∑ ρ ∈ (S k χ).filter (σ ≤ ·.re),
          (mult χ ρ : ℝ)) ≤ D * T ^ (K * (1 - σ)) := by
  classical
  obtain ⟨A, hA, htotal⟩ := mult_total_le
  obtain ⟨B, hB, hlocal⟩ := mult_local
  obtain ⟨c, C, hc, hden⟩ := gallagher_density
  let K := max 40 (1 + c)
  let D := 1 + max (4 * A) (B * C)
  have hK : 40 ≤ K := le_max_left _ _
  have hD : 4 * A ≤ D := by dsimp [D]; linarith [le_max_left (4 * A) (B * C)]
  refine ⟨K, D, by linarith, by dsimp [D]; linarith [le_max_left (4 * A) (B * C)], ?_⟩
  intro T hT S hS σ hσ
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq {k : ℕ} (hk : k ∈ range ⌊T⌋₊) : ((k + 1 : ℕ) : ℝ) ≤ T :=
    (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hk))).trans (Nat.floor_le hT0.le)
  let F := fun k (χ : DirichletCharacter ℂ (k + 1)) => (S k χ).filter (σ ≤ ·.re)
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  by_cases hhigh : 7 / 8 ≤ σ
  · let W := B * T ^ (1 - σ)
    have hW : 0 ≤ W := mul_nonneg hB (Real.rpow_nonneg hT0.le _)
    have hp (k : ℕ) (hk : k ∈ range ⌊T⌋₊) (χ : DirichletCharacter ℂ (k + 1))
        (hχ : χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive))) : (∑ ρ ∈ F k χ, (mult χ ρ : ℝ)) ≤ W * zeroCount χ σ T := by
      have hpχ := (mem_filter.mp hχ).2
      have hm (ρ : ℂ) (hρ : ρ ∈ F k χ) : (mult χ ρ : ℝ) ≤ W := by
        obtain ⟨hmem, hcut⟩ := mem_filter.mp hρ
        obtain ⟨hz, _, h1, ht⟩ := hS k χ ρ hmem
        refine (hlocal T hT _ (hq hk) χ hpχ ρ hz (hhigh.trans hcut) h1 ht).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB
        rw [Real.rpow_def_of_pos hT0]
        apply le_trans _ (Real.add_one_le_exp _)
        nlinarith [mul_le_mul_of_nonneg_right hcut (Real.log_nonneg hT1)]
      have hcard : (F k χ).card ≤ zeroCount χ σ T := by
        rw [zeroCount, ← Set.ncard_coe_finset]
        apply Set.ncard_le_ncard _ (zeros_finite χ hpχ (by linarith) hT0.le)
        intro ρ hρ
        obtain ⟨hmem, hcut⟩ := mem_filter.mp hρ
        exact ⟨(hS k χ ρ hmem).1, hcut, (hS k χ ρ hmem).2.2.2⟩
      calc
        _ ≤ ∑ _ρ ∈ F k χ, W := sum_le_sum hm
        _ = W * (F k χ).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hW
    calc
      _ ≤ ∑ k ∈ range ⌊T⌋₊, ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)), W * zeroCount χ σ T :=
        sum_le_sum fun k hk => sum_le_sum (hp k hk)
      _ = W * ∑ k ∈ range ⌊T⌋₊, ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)), (zeroCount χ σ T : ℝ) := by
        simp only [mul_sum]
      _ ≤ W * (C * T ^ (c * (1 - σ))) :=
        mul_le_mul_of_nonneg_left (hden T hT2 σ (by linarith) hσ.2) hW
      _ = (B * C) * T ^ ((1 + c) * (1 - σ)) := by
        dsimp [W]
        rw [add_mul, one_mul, Real.rpow_add hT0]
        ring
      _ ≤ D * T ^ (K * (1 - σ)) := by
        apply mul_le_mul _ _ (Real.rpow_nonneg hT0.le _) (by linarith)
        · dsimp [D]; linarith [le_max_right (4 * A) (B * C)]
        · exact Real.rpow_le_rpow_of_exponent_le hT1
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hgap)
  · have hchi (k : ℕ) (hk : k ∈ range ⌊T⌋₊) (χ : DirichletCharacter ℂ (k + 1))
        (hχ : χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive))) : (∑ ρ ∈ F k χ, (mult χ ρ : ℝ)) ≤ 4 * A * T ^ 3 := by
      have hb := htotal (k + 1) χ (mem_filter.mp hχ).2 T hT0.le (F k χ)
        (fun ρ hρ => hS k χ ρ (mem_filter.mp hρ).1)
      have hlog : Real.log (((k + 1 : ℕ) : ℝ) * (T + 2)) ≤ 2 * T ^ 2 := by
        apply (Real.log_le_self (by positivity)).trans
        have h1 := mul_le_mul_of_nonneg_right (hq hk) (by linarith : 0 ≤ T + 2)
        nlinarith [mul_nonneg hT0.le (sub_nonneg.mpr hT2)]
      calc
        _ ≤ _ := hb
        _ ≤ A * ((2 * T) * (2 * T ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          have hnn : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) * (T + 2)) := by
            apply Real.log_nonneg
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
            nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ T + 2)]
          exact mul_le_mul (by linarith) hlog hnn (by positivity)
        _ = _ := by ring
    have hterm : 0 ≤ 4 * A * T ^ 3 := by positivity
    have hk (k : ℕ) (hk : k ∈ range ⌊T⌋₊) :
        (∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)), ∑ ρ ∈ F k χ, (mult χ ρ : ℝ)) ≤ T * (4 * A * T ^ 3) := by
      refine (sum_le_sum (hchi k hk)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((card_prim_le (k + 1)).trans (hq hk)) hterm
    calc
      _ ≤ ∑ _k ∈ range ⌊T⌋₊, T * (4 * A * T ^ 3) := sum_le_sum hk
      _ ≤ T * (T * (4 * A * T ^ 3)) := by
        rw [sum_const, nsmul_eq_mul, card_range]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le hT0.le) (by positivity)
      _ = 4 * A * T ^ (5 : ℝ) := by norm_num; ring
      _ ≤ D * T ^ (K * (1 - σ)) := by
        apply mul_le_mul hD _ (Real.rpow_nonneg hT0.le _) (by linarith)
        exact Real.rpow_le_rpow_of_exponent_le hT1
          (by nlinarith [mul_le_mul_of_nonneg_right hK hgap])

/-- LEAF. Class EASY. Gallagher 1970 page 337 display 28 and Davenport section 21.
Use the conductor form of Siegel's estimate at any common height T ≥ r.
The same positive constant works for every conductor and height. -/
theorem leaf_siegel_transfer825 {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hconductor : ∀ k : ℕ, ∀ χ : DirichletCharacter ℂ (k + 1),
      χ.IsPrimitive → χ ^ 2 = 1 → ∀ β : ℝ, χ.LFunction β = 0 →
        β ≤ 1 - c * ((k : ℝ) + 1) ^ (-ε))
    {T : ℝ} {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ)
    (hrT : (r : ℝ) ≤ T) (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1)
    (hz : χ.LFunction β = 0) : c * T ^ (-ε) ≤ 1 - β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have hbound := hconductor k χ hp hχ β hz
  have hkT : (k : ℝ) + 1 ≤ T := by simpa using hrT
  have hmono := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (k : ℝ) + 1)
    hkT (neg_nonpos.mpr hε.le)
  linarith [mul_le_mul_of_nonneg_left hmono hc]


/-- LEAF. Class EASY. Gallagher 1970 page 336 after display 26.
One absolute strip suffices for both the quadratic character condition and
simplicity of its real zero. -/
theorem leaf_page_real_simple825 :
    ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → 1 - b / Real.log T ≤ β →
      χ.LFunction (β : ℂ) = 0 → χ ^ 2 = 1 ∧ mult χ (β : ℂ) = 1 := by
  obtain ⟨a, ha, hreal⟩ := LeanLab.Linnik.Decomp1532b.page_real
  obtain ⟨s, hs, hsimple⟩ := LeanLab.Linnik.Decomp1532b.page_zero_simple
  refine ⟨min a s, lt_min ha hs, ?_⟩
  intro T hT r hr χ β hrT hp hβ hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.out
  let z : Σ k : ℕ, DirichletCharacter ℂ (k + 1) := ⟨k, χ⟩
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbox (u : ℝ) (hu : min a s ≤ u) : 1 - u / Real.log T ≤ (β : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith [div_le_div_of_nonneg_right hu hL]
  have ht : |(β : ℂ).im| ≤ T := by simp only [Complex.ofReal_im, abs_zero]; linarith
  have he (u : ℝ) (hu : min a s ≤ u) : z ∈ LeanLab.Linnik.Decomp1532b.excSet u T :=
    ⟨by simpa [z] using hrT, hp, (β : ℂ), hz, hbox u hu, ht⟩
  exact ⟨(hreal T hT z (he a (min_le_left _ _))).1,
    hsimple T hT z (he s (min_le_right _ _)) _ hz (hbox _ (min_le_right _ _)) ht⟩


/-- LEAF. Class MEDIUM. Gallagher 1970 pages 336 and 337, displays 27 and 28.
There is a uniform positive first strip constant below which every competitor
with real part at most one half satisfies the repulsion inequality.
This uses Siegel with exponent one. -/
theorem leaf_left_uniform825 :
    ∃ a : ℝ, 0 < a ∧ ∀ {T c₁ c₂ : ℝ}, 2 ≤ T → 0 < c₁ → c₁ ≤ a →
      0 ≤ c₂ → c₂ ≤ 1 / 2 →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        (r : ℝ) ≤ T → χ.IsPrimitive → χ ^ 2 = 1 → χ.LFunction β = 0 →
        ∀ σ : ℝ, σ ≤ 1 / 2 →
          σ ≤ 1 - c₂ / Real.log T * Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  obtain ⟨s, hs, hconductor⟩ := LeanLab.Linnik.Decomp1532b.siegel 1 one_pos
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨s * Real.log 2 / Real.exp 1, by positivity, ?_⟩
  intro T c₁ c₂ hT hc₁ hscale hc₂ hhalf r hr χ β hrT hp hχ hz σ hσ
  let : NeZero r := hr
  have h := leaf_siegel_transfer825 one_pos hs.le hconductor χ β hrT hp hχ hz
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at h
  exact leaf_repulsion_left_half825 hT hs hc₁ hc₂ h
    (by linarith [(le_div_iff₀ (Real.exp_pos 1)).1 hscale]) hhalf hσ


/-- LEAF. Class EASY. A scalar test for Gallagher 1970 page 337 display 28.
The model gap 1/L² satisfies every Siegel power bound at T = exp L,
with the same coefficient ε²/2 at every positive logarithmic height L. -/
theorem leaf_model_siegel825 {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ε ^ 2 / 2 * (Real.exp L) ^ (-ε) ≤ 1 / L ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (ε * L) (mul_nonneg hε.le hL.le) 2
  norm_num at h
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show L * -ε = -(ε * L) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hL)).2
  nlinarith


/-- LEAF. Class MEDIUM. Gallagher 1970 page 336 displays 26 and 27 and page 337 display 28.
The scalar fixed strip and all Siegel power bounds allow competitors to the
right of the proposed widened boundary at arbitrarily large heights.
The model specifies real numbers and makes no assertion about actual zeros. -/
theorem fixed_strip_and_siegel_insufficient825 {b c₁ c₂ : ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ < L ∧ 1 < L ∧
      let δ := 1 / L ^ 2
      let σ := 1 - b / L
      0 < δ ∧ δ * L < c₁ ∧
        (∀ ε : ℝ, 0 < ε → ε ^ 2 / 2 * (Real.exp L) ^ (-ε) ≤ δ) ∧
        1 / 2 < σ ∧ 1 - c₂ / L * Real.log (Real.exp 1 * c₁ / (δ * L)) < σ := by
  let M := Real.exp (b / c₂) / (Real.exp 1 * c₁)
  obtain ⟨L, h⟩ := exists_gt (max (max L₀ 1) (max (1 / c₁) (max (2 * b) M)))
  obtain ⟨hleft, hright⟩ := max_lt_iff.mp h
  obtain ⟨h₀, h₁⟩ := max_lt_iff.mp hleft
  obtain ⟨hsmall, hright⟩ := max_lt_iff.mp hright
  obtain ⟨hhalf, hM⟩ := max_lt_iff.mp hright
  have hL : 0 < L := by linarith
  have hm : Real.exp (b / c₂) < Real.exp 1 * c₁ * L := by
    have hh := (div_lt_iff₀ (mul_pos (Real.exp_pos _) hc₁)).1 hM
    linarith
  have heq : (1 / L ^ 2) * L = 1 / L := by field_simp
  have hlog : b / c₂ < Real.log (Real.exp 1 * c₁ * L) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 hm
  refine ⟨L, h₀, h₁, by positivity, ?_, fun ε hε => leaf_model_siegel825 hL hε, ?_, ?_⟩
  · rw [heq, div_lt_iff₀ hL]
    linarith [(div_lt_iff₀ hc₁).1 hsmall]
  · have := (div_lt_iff₀ hL).2 (show b < 1 / 2 * L by linarith)
    linarith
  · rw [heq, div_div_eq_mul_div, div_one]
    have hh := (div_lt_iff₀ hc₂).1 hlog
    have hh' := div_lt_div_of_pos_right hh hL
    linarith [show c₂ / L * Real.log (Real.exp 1 * c₁ * L) =
      Real.log (Real.exp 1 * c₁ * L) * c₂ / L by ring]


/-- LEAF. Class MEDIUM. Gallagher 1970 page 336 display 26.
Once the selected primitive character has a real zero in the Page strip,
every competing zero other than the selected pair lies left of that strip. -/
theorem leaf_other_zero_page825 :
    ∃ b : ℝ, 0 < b ∧ ∀ {T β : ℝ}, 2 ≤ T → 1 - b / Real.log T ≤ β →
      ∀ {r q : ℕ} [NeZero r] [NeZero q] (χ : DirichletCharacter ℂ r)
        (ψ : DirichletCharacter ℂ q), (r : ℝ) ≤ T → (q : ℝ) ≤ T →
        χ.IsPrimitive → ψ.IsPrimitive → χ.LFunction β = 0 →
        ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
        ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) → ρ.re < 1 - b / Real.log T := by
  obtain ⟨a, ha, hchar⟩ := LeanLab.Linnik.Decomp1532b.page_subsingleton
  obtain ⟨u, hu, hzero⟩ := LeanLab.Linnik.Decomp1532b.page_zero_unique
  refine ⟨min a u, lt_min ha hu, ?_⟩
  intro T β hT hβ r q hr hq χ ψ hrT hqT hχ hψ hzχ ρ hw ht hne
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.out
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.out
  have htβ : |(β : ℂ).im| ≤ T := by simp only [Complex.ofReal_im, abs_zero]; linarith
  by_contra! hρ
  have hmem {i : ℕ} (ξ : DirichletCharacter ℂ (i + 1)) (hi : ((i + 1 : ℕ) : ℝ) ≤ T)
      (hp : ξ.IsPrimitive) {z : ℂ} (hz : ξ.LFunction z = 0)
      (hright : 1 - min a u / Real.log T ≤ z.re) (htz : |z.im| ≤ T) :
      (⟨i, ξ⟩ : Σ v : ℕ, DirichletCharacter ℂ (v + 1)) ∈
        LeanLab.Linnik.Decomp1532b.excSet (min a u) T :=
    ⟨by simpa using hi, hp, z, hz, hright, htz⟩
  have ex := hmem χ hrT hχ hzχ (by simpa using hβ) htβ
  have ey := hmem ψ hqT hψ hw hρ ht
  have h := hchar T hT
    (LeanLab.Linnik.Decomp1532b.excSet_mono (min_le_left _ _) hT ey)
    (LeanLab.Linnik.Decomp1532b.excSet_mono (min_le_left _ _) hT ex)
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp h
  have heq := eq_of_heq he
  subst ψ
  have hdiv := div_le_div_of_nonneg_right (min_le_right a u) (Real.log_nonneg (by linarith : 1 ≤ T))
  apply hne
  refine ⟨rfl, HEq.rfl, ?_⟩
  apply hzero T hT _ (LeanLab.Linnik.Decomp1532b.excSet_mono (min_le_right _ _) hT ex)
    _ _ hw hzχ (by linarith) ht _ htβ
  simpa using (show 1 - u / Real.log T ≤ β by linarith)


/-- LEAF. Class EASY. Gallagher 1970 page 337 lines 1 to 5.
Inducing to the product modulus preserves the selected quadratic character
condition, nonprincipality and both vanishing statements. -/
theorem leaf_lift_product825 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ q)
    {β : ℝ} {ρ : ℂ} (hχ : χ ≠ 1) (hreal : χ ^ 2 = 1)
    (hz : χ.LFunction β = 0) (hρ : ρ ≠ 1) (hw : ψ.LFunction ρ = 0) :
    let X := DirichletCharacter.changeLevel (dvd_mul_right r q) χ
    let Y := DirichletCharacter.changeLevel (dvd_mul_left q r) ψ
    X ≠ 1 ∧ X ^ 2 = 1 ∧ X.LFunction β = 0 ∧ Y.LFunction ρ = 0 := by
  have : NeZero (r * q) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne q)⟩
  refine ⟨fun h => hχ ((DirichletCharacter.changeLevel_eq_one_iff _).mp h), ?_, ?_, ?_⟩
  · rw [← map_pow, hreal, map_one]
  · rw [DirichletCharacter.LFunction_changeLevel _ χ (Or.inl hχ), hz, zero_mul]
  · rw [DirichletCharacter.LFunction_changeLevel _ ψ (Or.inr hρ), hw, zero_mul]


/-- LEAF. Class EASY. Knapowski 1962 page 169 display 2.1 and Gallagher 1970
page 336 display 27. Taking logarithms at the product modulus gives the
widened boundary with two factors of two from log of the squared height. -/
theorem leaf_log_of_single_modulus825 {A K δ L c₁ c₂ σ : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hL : 0 < L)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hσ : σ ≤ 1)
    (hfirst : Real.exp 1 * c₁ ≤ A / 2) (hsecond : c₂ * (2 * K) ≤ 1)
    (hbound : A * Real.exp (-(K * (1 - σ) * (2 * L))) ≤ δ * (2 * L)) :
    σ ≤ 1 - c₂ / L * Real.log (Real.exp 1 * c₁ / (δ * L)) := by
  let z := K * (1 - σ) * (2 * L)
  have he : A ≤ δ * (2 * L) * Real.exp z := by
    change A * Real.exp (-z) ≤ _ at hbound
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hbound
    exact hbound
  have harg : Real.exp 1 * c₁ / (δ * L) ≤ Real.exp z := by
    apply (div_le_iff₀ (mul_pos hδ hL)).2
    nlinarith
  have hlog := (Real.log_le_iff_le_exp (by positivity : 0 < Real.exp 1 * c₁ / (δ * L))).2 harg
  have hwidth := mul_le_mul_of_nonneg_left hlog (div_nonneg hc₂ hL.le)
  have heq : c₂ / L * z = c₂ * (2 * K) * (1 - σ) := by dsimp [z]; field_simp
  rw [heq] at hwidth
  nlinarith [mul_le_mul_of_nonneg_right hsecond (sub_nonneg.mpr hσ)]


/-- LEAF. Class EASY. Gallagher 1970 page 336 displays 26 and 27.
The ordinary Page bound gives the widened bound throughout the outer half
of the selected strip. The logarithmic factor is at most two there. -/
theorem leaf_outer_half_gap825 {δ L b c₁ c₂ σ : ℝ}
    (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hgap : c₁ / 2 ≤ δ * L) (hscale : 2 * c₂ ≤ b)
    (hpage : σ ≤ 1 - b / L) :
    σ ≤ 1 - c₂ / L * Real.log (Real.exp 1 * c₁ / (δ * L)) := by
  have hp : 0 < δ * L := lt_of_lt_of_le (by positivity : 0 < c₁ / 2) hgap
  have harg : Real.exp 1 * c₁ / (δ * L) ≤ Real.exp 1 * 2 := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left hgap (Real.exp_pos 1).le]
  have hlog := Real.log_le_log (div_pos (mul_pos (Real.exp_pos _) hc₁) hp) harg
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
  have hcap : Real.log (Real.exp 1 * c₁ / (δ * L)) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw := mul_le_mul_of_nonneg_left hcap (div_nonneg hc₂ hL.le)
  have hscale' := div_le_div_of_nonneg_right hscale hL.le
  linarith [show c₂ / L * 2 = 2 * c₂ / L by ring]


/-- LEAF. Class MEDIUM. Gallagher 1970 pages 336 and 337, displays 26 to 28.
CONDITIONAL ON the uniform single modulus repulsion estimate from Knapowski
1962 pages 168 and 169, Theorem II and display 2.1. Only distinct points in
the open right half of the critical strip need this estimate. -/
theorem leaf_repulsion_of_single_modulus825
    (hcore : ∃ d A K : ℝ, 0 < d ∧ 0 < A ∧ 0 < K ∧
      ∀ H : ℝ, 2 ≤ H → ∀ (m : ℕ) (_ : NeZero m) (X Y : DirichletCharacter ℂ m),
        (m : ℝ) ≤ H → X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ,
        1 - d / Real.log H < β → β < 1 → X.LFunction β = 0 →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → |ρ.im| ≤ H → ρ ≠ (β : ℂ) →
        Y.LFunction ρ = 0 →
        A * Real.exp (-(K * (1 - ρ.re) * Real.log H)) ≤ (1 - β) * Real.log H) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  obtain ⟨d, A, K, hd, hA, hK, hcore⟩ := hcore
  obtain ⟨b, hb, hpage⟩ := leaf_page_real_simple825
  obtain ⟨u, hu, hother⟩ := leaf_other_zero_page825
  obtain ⟨a, ha, hleft⟩ := leaf_left_uniform825
  let c₁ := min (min b u) (min a (min (d / 2) (A / (2 * Real.exp 1))))
  let c₂ := min (min (1 / 2 : ℝ) (u / 2)) (1 / (2 * K))
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hbu : c₁ ≤ min b u := min_le_left _ _
  have hrest : c₁ ≤ min a (min (d / 2) (A / (2 * Real.exp 1))) := min_le_right _ _
  have hcut := hrest.trans (min_le_right _ _)
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro T hT r hr χ β hrT hp hχ hβ hβ₁ hz
  let : NeZero r := hr
  have hL := Real.log_pos (by linarith : 1 < T)
  have hstrip {v : ℝ} (hv : c₁ ≤ v) : 1 - v / Real.log T < β := by
    linarith [div_le_div_of_nonneg_right hv hL.le]
  obtain ⟨hsq, hs⟩ := hpage T hT r hr χ β hrT hp (hstrip (hbu.trans (min_le_left _ _))).le hz
  refine ⟨hs, ?_⟩
  intro q hq ψ hqT hψ ρ hw ht hexc
  let : NeZero q := hq
  by_cases hleftσ : ρ.re ≤ 1 / 2
  · exact hleft hT hc₁ (hrest.trans (min_le_left _ _)) hc₂.le ((min_le_left _ _).trans (min_le_left _ _))
      r hr χ β hrT hp hsq hz _ hleftσ
  have hbound := hother hT (hstrip (hbu.trans (min_le_right _ _))).le χ ψ hrT hqT hp hψ hz ρ hw ht hexc
  by_cases houter : c₁ / 2 ≤ (1 - β) * Real.log T
  · have hcu : c₂ ≤ u / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact leaf_outer_half_gap825 hL hc₁ hc₂.le houter (by linarith) hbound.le
  have hne : ρ ≠ (β : ℂ) := by
    rintro rfl
    exact (not_lt_of_ge (hstrip (hbu.trans (min_le_right _ _))).le) hbound
  have hσ := dl_re_lt_one_of_zero ψ hψ hw
  have hρ₁ : ρ ≠ 1 := by rintro rfl; simp at hσ
  have : NeZero (r * q) := ⟨mul_ne_zero hr.out hq.out⟩
  obtain ⟨hX, hXsq, hXz, hYz⟩ := leaf_lift_product825 χ ψ hχ hsq hz hρ₁ hw
  have hm : ((r * q : ℕ) : ℝ) ≤ T ^ 2 := by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hrT hqT (Nat.cast_nonneg q) (by linarith)
  have hlog : Real.log (T ^ 2) = 2 * Real.log T := by simp [Real.log_pow]
  have hβd : 1 - d / Real.log (T ^ 2) < β := by
    rw [hlog, show d / (2 * Real.log T) = (d / 2) / Real.log T by ring]
    exact hstrip (hcut.trans (min_le_left _ _))
  have hh := hcore (T ^ 2) (by nlinarith) (r * q) inferInstance
    (DirichletCharacter.changeLevel (dvd_mul_right r q) χ)
    (DirichletCharacter.changeLevel (dvd_mul_left q r) ψ) hm hX hXsq β hβd hβ₁ hXz
    ρ (lt_of_not_ge hleftσ) hσ (ht.trans (by nlinarith)) hne hYz
  rw [hlog] at hh
  apply leaf_log_of_single_modulus825 hK (by linarith : 0 < 1 - β) hL hc₁ hc₂.le hσ.le _ _ hh
  · have he := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).1 (hcut.trans (min_le_right _ _))
    linarith
  · exact (le_div_iff₀ (by positivity : 0 < 2 * K)).1 (min_le_right _ _)


/-- LEAF. Class MEDIUM. Knapowski 1962 pages 168 and 169, domain 1.3.
A zero left of the boundary gives an exponential lower bound for δg, the
exceptional gap times the native logarithmic height. The competing gap is 1 − σ. -/
theorem leaf_native_log_gap825 {d k δ g σ : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hg : 0 < g)
    (hleft : σ < 1 - k / g * Real.log (d * Real.exp 1 / (δ * g))) :
    d * Real.exp (-((1 - σ) * g / k)) ≤ δ * g := by
  let u := (1 - σ) * g / k
  have hlog : Real.log (d * Real.exp 1 / (δ * g)) ≤ u := by
    apply (le_div_iff₀ hk).2
    have heq : k / g * Real.log (d * Real.exp 1 / (δ * g)) * g =
        k * Real.log (d * Real.exp 1 / (δ * g)) := by field_simp
    have h := mul_le_mul_of_nonneg_right
      (by linarith : k / g * Real.log (d * Real.exp 1 / (δ * g)) ≤ 1 - σ) hg.le
    linarith
  have he := (Real.log_le_iff_le_exp (by positivity : 0 < d * Real.exp 1 / (δ * g))).1 hlog
  have hnum := (div_le_iff₀ (mul_pos hδ hg)).1 he
  change d * Real.exp (-u) ≤ _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  have hd' : d ≤ d * Real.exp 1 := le_mul_of_one_le_right hd.le (Real.one_le_exp (by norm_num))
  linarith


/-- LEAF. Class MEDIUM. Knapowski 1962 page 170 after display 2.2.
For bounded moduli a single positive constant excludes all selected zeros from
the ordinary strip. Inflating the modulus by eight allows the exponent one
case of Siegel to apply to imprimitive characters as well. -/
theorem leaf_bounded_moduli825 (M : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (m : ℕ) (_ : NeZero m), m ≤ M →
      ∀ (X : DirichletCharacter ℂ m) (β H : ℝ), X ≠ 1 → X ^ 2 = 1 →
      β < 1 → X.LFunction β = 0 → 2 ≤ H → b ≤ (1 - β) * Real.log H := by
  obtain ⟨s, hs, hS⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero 1 one_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨s / (8 * ((M : ℝ) + 1)) * Real.log 2, by positivity, ?_⟩
  intro m hm hM X β H hX hsq hβ hz hH
  let : NeZero m := hm
  have hmpos := Nat.pos_of_ne_zero hm.out
  have : NeZero (8 * m) := ⟨mul_ne_zero (by decide) hm.out⟩
  let X' := DirichletCharacter.changeLevel (dvd_mul_left m 8) X
  have hne : X' ≠ 1 := fun h => hX ((DirichletCharacter.changeLevel_eq_one_iff _).mp h)
  have hsq' : X' ^ 2 = 1 := by dsimp [X']; rw [← map_pow, hsq, map_one]
  have hz' : X'.LFunction β = 0 := by
    dsimp [X']; rw [DirichletCharacter.LFunction_changeLevel _ X (Or.inl hX), hz, zero_mul]
  have h := hS (8 * m) (by omega) X' hne hsq' β hβ.le hz'
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast hM
  have hgap : s / (8 * ((M : ℝ) + 1)) ≤ 1 - β := by
    have hh := div_le_div_of_nonneg_left hs.le (by positivity : 0 < 8 * (m : ℝ))
      (by linarith : 8 * (m : ℝ) ≤ 8 * ((M : ℝ) + 1))
    linarith
  exact mul_le_mul hgap (Real.log_le_log (by norm_num) hH) hlog.le (by linarith)


/-- LEAF. Class MEDIUM. Knapowski 1962 pages 168 and 169, Theorem II
and domain 1.3. CONDITIONAL ON this domain for large moduli and distinct zeros in the right half
of the strip. Pass from the native height m times one plus the absolute
ordinate to a common height H using log of the native height ≤ 3 log H. -/
theorem leaf_height_of_knapowski_region825
    (hregion : ∃ d c : ℝ, ∃ M : ℕ, 0 < d ∧ 0 < c ∧
      ∀ (m : ℕ) (_ : NeZero m), 3 ≤ m → M ≤ m → ∀ (X Y : DirichletCharacter ℂ m),
        X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ, 1 - d / Real.log m ≤ β → β < 1 →
        X.LFunction β = 0 → ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → ρ ≠ (β : ℂ) →
        let g := Real.log ((m : ℝ) * (1 + |ρ.im|))
        (1 - β) * g ≤ d → 1 - c / g * Real.log (d * Real.exp 1 / ((1 - β) * g)) ≤ ρ.re →
        Y.LFunction ρ ≠ 0) : ∃ d A K : ℝ, 0 < d ∧ 0 < A ∧ 0 < K ∧
      ∀ H : ℝ, 2 ≤ H → ∀ (m : ℕ) (_ : NeZero m) (X Y : DirichletCharacter ℂ m),
        (m : ℝ) ≤ H → X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ,
        1 - d / Real.log H < β → β < 1 → X.LFunction β = 0 →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → |ρ.im| ≤ H → ρ ≠ (β : ℂ) →
        Y.LFunction ρ = 0 →
        A * Real.exp (-(K * (1 - ρ.re) * Real.log H)) ≤ (1 - β) * Real.log H := by
  obtain ⟨d, c, M, hd, hc, hr⟩ := hregion
  obtain ⟨b, hb, hsmallmod⟩ := leaf_bounded_moduli825 M
  refine ⟨min (d / 3) b, d / 3, 3 / c, lt_min (by positivity) hb, by positivity, by positivity, ?_⟩
  intro H hH m hm X Y hmH hX hs β hβ hβ₁ hz ρ hhalf hσ ht hne hw
  let : NeZero m := hm
  have hm₃ : 3 ≤ m := by
    by_contra! hm₂
    have hmpos := Nat.pos_of_ne_zero hm.out
    have hone : m = 1 ∨ m = 2 := by omega
    have hcard : Nat.card (DirichletCharacter ℂ m) = 1 := by
      rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      rcases hone with rfl | rfl <;> decide
    have hsub := Fintype.card_le_one_iff_subsingleton.mp
      (show Fintype.card (DirichletCharacter ℂ m) ≤ 1 by rw [← Nat.card_eq_fintype_card, hcard])
    exact hX (@Subsingleton.elim _ hsub X 1)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm₃
  have hL := Real.log_pos (by linarith : 1 < H)
  have hlm := Real.log_pos (by linarith : (1 : ℝ) < m)
  let g := Real.log ((m : ℝ) * (1 + |ρ.im|))
  have hg : 0 < g := by
    apply Real.log_pos
    nlinarith [abs_nonneg ρ.im, mul_nonneg (Nat.cast_nonneg m) (abs_nonneg ρ.im)]
  have hG : g ≤ 3 * Real.log H := by
    have hn : (m : ℝ) * (1 + |ρ.im|) ≤ H ^ 3 := by
      calc _ ≤ H * (1 + H) := mul_le_mul hmH (by linarith) (by positivity) (by linarith)
           _ ≤ H ^ 3 := by nlinarith [mul_nonneg (show 0 ≤ H ^ 2 - H - 1 by nlinarith) (by linarith : 0 ≤ H)]
    simpa [g, Real.log_pow] using Real.log_le_log (by positivity : 0 < (m : ℝ) * (1 + |ρ.im|)) hn
  have hδ : 0 < 1 - β := by linarith
  have hchoice : (1 - β) * Real.log H < min (d / 3) b := (lt_div_iff₀ hL).1 (by linarith)
  have hsmall := hchoice.trans_le (min_le_left _ _)
  have hM : M ≤ m := by
    by_contra! hn
    exact (not_le_of_gt (hchoice.trans_le (min_le_right _ _))) (hsmallmod m hm hn.le X β H hX hs hβ₁ hz hH)
  have hβm : 1 - d / Real.log m ≤ β := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hmH) hδ.le
    have hp : 1 - β ≤ d / Real.log m := (le_div_iff₀ hlm).2 (by linarith)
    linarith
  have hδg : (1 - β) * g ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_left hG hδ.le]
  have hleft : ρ.re < 1 - c / g * Real.log (d * Real.exp 1 / ((1 - β) * g)) := by
    by_contra! hn
    exact hr m hm hm₃ hM X Y hX hs β hβm hβ₁ hz ρ hhalf hσ hne hδg hn hw
  have hbase := leaf_native_log_gap825 hd hc hδ hg hleft
  have hpow : Real.exp (-(3 / c * (1 - ρ.re) * Real.log H)) ≤
      Real.exp (-((1 - ρ.re) * g / c)) := by
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by linarith : 0 ≤ 1 - ρ.re)) hc.le
    convert neg_le_neg h using 1
    ring
  have hchain := (mul_le_mul_of_nonneg_left hpow hd.le).trans hbase
  nlinarith [mul_le_mul_of_nonneg_left hG hδ.le]


/-- LEAF. Class EASY. A scalar test of Gallagher 1970 page 338 after display 30.
Any pair of real parts with unit multiplicities meets a log free density
upper bound with constant two. This includes the exceptional gap model. -/
theorem leaf_two_point_density825 {T K σ : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hσ : σ ≤ 1) (u v : ℝ) :
    (if σ ≤ u then 1 else 0) + (if σ ≤ v then 1 else 0) ≤
      2 * T ^ (K * (1 - σ)) := by
  have h := Real.one_le_rpow hT (mul_nonneg hK (sub_nonneg.mpr hσ))
  split_ifs <;> linarith


/-- LEAF. Class EASY. Knapowski 1962 pages 169 and 170, the product f
before display 2.1 and the shift in display 2.2. A competing zero produces
a zero of a nonprincipal product at the same ordinate and at most δ to
its left. For a principal competitor use the selected character twice. -/
theorem leaf_competing_product_zero825 {m : ℕ} [NeZero m]
    (X Y : DirichletCharacter ℂ m) {β : ℝ} {ρ : ℂ}
    (hX : X ≠ 1) (hsq : X ^ 2 = 1) (hβ : β < 1) (hσ : ρ.re < 1)
    (hne : ρ ≠ (β : ℂ)) (hw : Y.LFunction ρ = 0) :
    ∃ ξ : DirichletCharacter ℂ m, ξ ≠ 1 ∧ ∃ z : ℂ,
      ρ.re - (1 - β) ≤ z.re ∧ z.re ≤ ρ.re ∧ z.im = ρ.im ∧ z ≠ (β : ℂ) ∧
      ξ.LFunction z * (ξ * X).LFunction (z + ((1 - β : ℝ) : ℂ)) = 0 := by
  by_cases hY : Y = 1
  · subst Y
    refine ⟨X, hX, ρ - ((1 - β : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    · simp
    · intro h
      have hr := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re] at hr
      linarith
    · rw [← sq, hsq, sub_add_cancel, hw, mul_zero]
  · exact ⟨Y, hY, ρ, by linarith, le_rfl, rfl, hne, by rw [hw, zero_mul]⟩


/-- LEAF. Class EASY. Knapowski 1962 page 169, displays 1.3 and 2.1.
An exponential gap bound excludes the closed native region once the
strip constant is shrunk strictly. -/
theorem leaf_strict_native_boundary825 {d A K δ g σ : ℝ}
    (hd : 0 < d) (hK : 0 < K) (hδ : 0 < δ) (hg : 0 < g)
    (hscale : d * Real.exp 1 < A)
    (hgap : A * Real.exp (-(K * ((1 - σ) * g))) ≤ δ * g) :
    σ < 1 - (1 / K) / g * Real.log (d * Real.exp 1 / (δ * g)) := by
  let u := K * ((1 - σ) * g)
  change A * Real.exp (-u) ≤ _ at hgap
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)] at hgap
  have harg : d * Real.exp 1 / (δ * g) < Real.exp u :=
    (div_lt_iff₀ (mul_pos hδ hg)).2 (by linarith)
  have hlog := (Real.log_lt_iff_lt_exp (by positivity : 0 < d * Real.exp 1 / (δ * g))).2 harg
  have h := div_lt_div_of_pos_right hlog (mul_pos hK hg)
  have hu : u / (K * g) = 1 - σ := by dsimp [u]; field_simp
  rw [hu] at h
  rw [show (1 / K) / g * Real.log (d * Real.exp 1 / (δ * g)) =
      Real.log (d * Real.exp 1 / (δ * g)) / (K * g) by ring]
  linarith


/-- LEAF. Class MEDIUM. Knapowski 1962 pages 169 and 170, displays
1.3, 2.1 and 2.2. CONDITIONAL ON display 2.1 for the product f.
The exponent one case of Siegel covers competitors near the critical line.
For the other zeros the principal shift costs a constant since δg ≤ 1. -/
theorem leaf_native_region_of_display21825
    (h21 : ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            (1 - β₁) * Real.log (m * (1 + |ρ₀.im|))) : ∃ d c : ℝ, ∃ M : ℕ, 0 < d ∧ 0 < c ∧
      ∀ (m : ℕ) (_ : NeZero m), 3 ≤ m → M ≤ m → ∀ (X Y : DirichletCharacter ℂ m),
        X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ, 1 - d / Real.log m ≤ β → β < 1 →
        X.LFunction β = 0 → ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → ρ ≠ (β : ℂ) →
        let g := Real.log ((m : ℝ) * (1 + |ρ.im|))
        (1 - β) * g ≤ d → 1 - c / g * Real.log (d * Real.exp 1 / ((1 - β) * g)) ≤ ρ.re →
        Y.LFunction ρ ≠ 0 := by
  obtain ⟨b, a, k, B, hb, ha, hk, h21⟩ := h21
  obtain ⟨s, hs, hS⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero 1 one_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := min (s * Real.log 2) (a * Real.exp (-k))
  let K := max 4 k
  let d := min (min (b / 2) 1) (min (Real.log 2 / 4) (A / (2 * Real.exp 1)))
  have hA : 0 < A := lt_min (mul_pos hs hl2) (mul_pos ha (Real.exp_pos _))
  have hK : 0 < K := hk.trans_le (le_max_right _ _)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdL : d ≤ min (b / 2) 1 := min_le_left _ _
  have hdR : d ≤ min (Real.log 2 / 4) (A / (2 * Real.exp 1)) := min_le_right _ _
  have hscale : d * Real.exp 1 < A := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).1 (hdR.trans (min_le_right _ _))
    nlinarith
  refine ⟨d, 1 / K, max 8 ⌈B⌉₊, hd, by positivity, ?_⟩
  intro m hm hm₃ hM X Y hX hsq β hβ hβ₁ hz ρ hhalf hσ hne g hsmall hright hw
  let : NeZero m := hm
  have hm8 : 8 ≤ m := (le_max_left _ _).trans hM
  have hBm := (Nat.le_ceil B).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hM))
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hlm := Real.log_pos (by linarith : (1 : ℝ) < m)
  have h2m := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hm2
  have hmg : Real.log m ≤ g := Real.log_le_log hm0
    (le_mul_of_one_le_right hm0.le (by linarith [abs_nonneg ρ.im]))
  have hg := hlm.trans_le hmg
  have hδ : 0 < 1 - β := by linarith
  have hβlog := (le_div_iff₀ hlm).1 (by linarith : 1 - β ≤ d / Real.log m)
  have hδ₄ : 1 - β ≤ 1 / 4 := by
    have hlow := mul_le_mul_of_nonneg_left h2m hδ.le
    have h := hdR.trans (min_le_left _ _)
    nlinarith only [hβlog, hlow, h, hl2, mul_pos hl2 (show (0 : ℝ) < 1 by norm_num)]
  have hβb : 1 - b / Real.log m < β := by
    have hb' := hdL.trans (min_le_left _ _)
    have h := (lt_div_iff₀ hlm).2 (show (1 - β) * Real.log m < b by linarith)
    linarith
  apply (not_lt_of_ge hright)
  apply leaf_strict_native_boundary825 hd hK hδ hg hscale
  by_cases hlow : ρ.re ≤ 3 / 4
  · have hS' := hS m hm8 X hX hsq β hβ₁.le hz
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hS'
    have hk4 : 4 ≤ K := le_max_left _ _
    have hpow : Real.exp (-(K * ((1 - ρ.re) * g))) ≤ Real.exp (-(Real.log m)) := by
      apply Real.exp_le_exp.mpr
      have hprod : 1 ≤ K * (1 - ρ.re) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk4) (by linarith : 0 ≤ 1 - ρ.re)]
      nlinarith [mul_le_mul_of_nonneg_right hprod hg.le]
    have h1 := mul_le_mul (min_le_left (s * Real.log 2) (a * Real.exp (-k)))
      hpow (Real.exp_pos _).le (mul_nonneg hs.le hl2.le)
    rw [show Real.exp (-(Real.log m)) = (m : ℝ)⁻¹ by rw [Real.exp_neg, Real.exp_log hm0]] at h1
    calc A * _ ≤ s / (m : ℝ) * Real.log 2 := by
           convert h1 using 1
           ring
         _ ≤ (1 - β) * g := mul_le_mul (by linarith) (h2m.trans hmg) hl2.le hδ.le
  · obtain ⟨ξ, hξ, z, hzr, _, hzi, hzne, hf⟩ :=
      leaf_competing_product_zero825 X Y hX hsq hβ₁ hσ hne hw
    have h := h21 m hm X ξ β hBm hβb hβ₁ hX (by simpa [sq] using hsq) hz hξ z
      (by linarith) hzne hf
    rw [hzi] at h
    change a * Real.exp (-(k * ((1 - z.re) * g))) < (1 - β) * g at h
    have hg₁ : (1 - β) * g ≤ 1 := hsmall.trans (hdL.trans (min_le_right _ _))
    have hex : Real.exp (-k) * Real.exp (-(K * ((1 - ρ.re) * g))) ≤
        Real.exp (-(k * ((1 - z.re) * g))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : 1 - z.re ≤ 1 - ρ.re + (1 - β)) hg.le) hk.le
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 4 k) (mul_nonneg (sub_nonneg.mpr hσ.le) hg.le)
      have h3 := mul_le_mul_of_nonneg_left hg₁ hk.le
      dsimp [K]
      nlinarith only [h1, h2, h3]
    calc A * _ ≤ (a * Real.exp (-k)) * Real.exp (-(K * ((1 - ρ.re) * g))) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
         _ ≤ a * Real.exp (-(k * ((1 - z.re) * g))) := by
           rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hex ha.le
         _ ≤ (1 - β) * g := h.le


/-- LEAF. Class EASY. Scalar test of Gallagher 1970 pages 336 to 338,
displays 26 to 30. A strict ordinary Page separation, every Siegel power
bound and the density bound for both points allow the widened bound to fail.
The real numbers in the model are not asserted to be zeros of L functions. -/
theorem leaf_scalar_tests_insufficient825 {b c₁ c₂ : ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (L₀ : ℝ) :
    ∃ L β σ : ℝ, L₀ < L ∧ 1 < L ∧
      1 - b / L < β ∧ β < 1 ∧ 1 - c₁ / L < β ∧
      1 / 2 < σ ∧ σ < 1 - b / L ∧
      (∀ ε : ℝ, 0 < ε → ε ^ 2 / 2 * (Real.exp L) ^ (-ε) ≤ 1 - β) ∧
      (∀ K α : ℝ, 0 ≤ K → α ≤ 1 →
        (if α ≤ β then 1 else 0) + (if α ≤ σ then 1 else 0) ≤
          2 * (Real.exp L) ^ (K * (1 - α))) ∧
      1 - c₂ / L * Real.log (Real.exp 1 * c₁ / ((1 - β) * L)) < σ := by
  obtain ⟨L, hbig, hL₁, hδ, hsmall, hs, hhalf, hbad⟩ :=
    fixed_strip_and_siegel_insufficient825 (b := 2 * b) (by positivity) hc₁ hc₂ (max L₀ (1 / b))
  have hL : 0 < L := by linarith
  let δ := 1 / L ^ 2
  let σ := 1 - (2 * b) / L
  have hβgap : 1 - (1 - δ) = δ := by ring
  have hδL : δ * L = 1 / L := by dsimp [δ]; field_simp
  have hB : δ * L < b := by
    rw [hδL, div_lt_iff₀ hL]
    have h := (div_lt_iff₀ hb).1 ((le_max_right _ _).trans_lt hbig)
    linarith
  have hpage := (lt_div_iff₀ hL).2 hB
  have hcut := (lt_div_iff₀ hL).2 hsmall
  refine ⟨L, 1 - δ, σ, (le_max_left _ _).trans_lt hbig, hL₁,
    by linarith, by linarith, by linarith, hhalf, ?_, ?_, ?_, ?_⟩
  · dsimp [σ]
    linarith [div_lt_div_of_pos_right (by linarith : b < 2 * b) hL]
  · simpa only [hβgap] using hs
  · intro K α hK hα
    exact leaf_two_point_density825 (Real.one_le_exp hL.le) hK hα _ _
  · simpa only [hβgap] using hbad


end LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825
