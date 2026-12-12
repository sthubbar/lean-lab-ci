/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Lemma52DualProof1122d
import LeanLab.Teravainen2016.PrimitivePrimeClasses
import LeanLab.Teravainen2016.PrimeWeightMean

open Finset Filter
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The shifted affine Fejér test has Fourier complexity at most m squared.
This verifies the test hypothesis of Proposition 3.2 on page 9. -/
theorem fejer_affine_complexity {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ}
    (HF : ∀ x, (F x : ℂ) = (1/(m:ℂ))*∑ p : Fin m × Fin m,
      eC (((p.2:ℝ)-(p.1:ℝ))*x)) (a b : ℝ) :
    FourierComplexityLE (fun k : ℤ => F (a*k+b)) (m*m) := by
  let E := (finProdFinEquiv (m:=m) (n:=m)).symm
  let d := fun p : Fin m × Fin m => (p.2:ℝ)-(p.1:ℝ)
  refine ⟨fun k => (1/(m:ℂ))*eC (d (E k)*b),fun k => d (E k)*a,?_,?_⟩
  · intro k
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [norm_mul,Dual1122d.norm_eC, mul_one,one_div,norm_inv,Complex.norm_natCast]
    apply (inv_le_one_of_one_le₀ hm').trans
    exact_mod_cast (show 1 ≤ m*m by nlinarith)
  · intro n
    rw [HF, mul_sum,← E.sum_comp]
    apply sum_congr rfl
    intro k _
    rw [mul_assoc,← Dual1122d.eC_add]
    congr 2
    dsimp [d]
    ring

/-- On a dyadic middle third the sum of a fixed Fejér test along an irrational
rotation is at least the interval size minus a constant independent of the
scale and initial phase. Teräväinen, page 44. -/
theorem fejer_dyadic_rotation_bound {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ}
    (HF : ∀ x, (F x : ℂ) = (1/(m:ℂ))*∑ p : Fin m × Fin m,
      eC (((p.2:ℝ)-(p.1:ℝ))*x)) {a : ℝ} (ha : Irrational a) :
    ∃ D : ℝ, ∀ N : ℕ, ∀ b : ℝ,
      ((dyad N).card:ℝ) - D ≤ ∑ n ∈ dyad N, F (a*n+b) := by
  classical
  let d := fun p : Fin m × Fin m => (p.2:ℤ)-(p.1:ℤ)
  let B := fun p : Fin m × Fin m => 1/(2*distInt ((d p:ℝ)*a))
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(∑ p, B p)/(m:ℝ),?_⟩
  intro N b
  let T := fun p : Fin m × Fin m => ∑ n ∈ dyad N, eC ((d p:ℝ)*(a*n+b))
  have hT (p : Fin m × Fin m) :
      (if p.1=p.2 then ((dyad N).card:ℝ) else 0) - B p ≤ (T p).re := by
    by_cases he : p.1=p.2
    · have hz : d p = 0 := by simp [d,he]
      simp [T,B,hz,eC,distInt,he]
    · have hd : d p ≠ 0 := by
        intro hz
        apply he
        apply Fin.ext
        dsimp [d] at hz
        omega
      let γ := (d p:ℝ)*a
      have hi : Irrational γ := ha.intCast_mul hd
      have hg : 0 < distInt γ := abs_pos.mpr (sub_ne_zero.mpr (hi.ne_int _))
      have hsum := leaf_geometric_interval (dyad N) (dyad_convex1122b N) γ (round γ) (abs_sub_round γ)
      have heq : T p = eC ((d p:ℝ)*b) * ∑ n ∈ dyad N, eC (γ*n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [← Dual1122d.eC_add]
        congr 1
        dsimp [γ]
        ring
      have hnorm : ‖T p‖ ≤ B p := by
        rw [heq,norm_mul,Dual1122d.norm_eC,one_mul]
        exact (le_div_iff₀ (by change 0 < 2*distInt γ;positivity)).mpr hsum
      simp only [ite_eq_right he,zero_sub]
      exact (neg_le_neg hnorm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hsum := sum_le_sum (s:=univ) fun p _ => hT p
  have hdiag : (∑ p : Fin m × Fin m, if p.1=p.2 then ((dyad N).card:ℝ) else 0) = m*(dyad N).card := by
    simp [Fintype.sum_prod_type]
  rw [sum_sub_distrib,hdiag] at hsum
  have htotal : (∑ p, (T p).re) = (m:ℝ)*∑ n ∈ dyad N, F (a*n+b) := by
    change ∑ p, (∑ n ∈ dyad N, eC ((d p:ℝ)*(a*n+b))).re = _
    simp_rw [Complex.re_sum]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro n _
    have hne : (m:ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
    have heq : (m:ℂ)*(F (a*n+b):ℂ) = ∑ p, eC ((d p:ℝ)*(a*n+b)) := by
      rw [HF]
      simp [d,hne]
    simpa [Complex.re_sum] using (congrArg Complex.re heq).symm
  rw [htotal] at hsum
  have := (div_le_iff₀ hm').mpr (by linarith : (m:ℝ)*(dyad N).card-∑ p,B p ≤ (∑ n ∈ dyad N,F (a*n+b))*m)
  convert this using 1
  field_simp

/-- Proposition 3.2 puts arbitrarily large primitive primes in every fixed
irrational rotation window. The width is fixed before the scale grows.
Teräväinen, pages 44 and 45, comparison with the shrinking target. -/
theorem primitive_prime_rotation_fixed_window (H : Prop32) {ξ : ℝ} (hξ : Irrational ξ)
    (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (X : ℕ) :
    ∃ p : ℕ, X ≤ p ∧ InPStar p ∧ distInt (ξ*p+κ) < ε := by
  classical
  obtain ⟨δ,C,hδ,hC,HH⟩ := H
  obtain ⟨K,hK,HK⟩ := prime_weight_mass_from_selberg
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (16*K/(δ*(2*ε)^2)))
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left (1:ℝ) _).trans hm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hcoef : K/((m:ℝ)*(2*ε)^2) ≤ δ/16 := by
    have h := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hm)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨F,hF,HF,HFtail⟩ := fejer_test_data hm1
  obtain ⟨w,hw⟩ := exists_nat_ge (max wBig (max (((m*m:ℕ):ℝ)^20) ((C/(1/12))^3)))
  have hwBig := (le_max_left _ _).trans hw
  have hwCc := (le_max_left (((m*m:ℕ):ℝ)^20) _).trans ((le_max_right wBig _).trans hw)
  have he := div_rpow_third_le hC (by norm_num : 0 < (1/12:ℝ)) ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
  obtain ⟨b,hb,hbW,ham,Hb⟩ := primitive_amenable_shift (J:=5) (w:=w) le_rfl
  let W := WW 5 w
  have hW : 1 ≤ W := ham.1
  let a := ξ*(W:ℝ)
  let v := ξ*(b:ℝ)+κ
  have ha : Irrational a := hξ.mul_intCast (by omega)
  obtain ⟨D,HD⟩ := fejer_dyadic_rotation_bound hm1 HF ha
  obtain ⟨N₀,HN⟩ := HH (m*m) 5 w le_rfl hwBig hwCc
  obtain ⟨N,hN⟩ := exists_nat_ge (max (max ((N₀:ℝ)) (3*(X:ℝ)+8)) (12*(D+3)))
  have hN₀ : N₀ ≤ N := by exact_mod_cast (le_max_left (N₀:ℝ) _).trans ((le_max_left _ _).trans hN)
  have hNX := (le_max_right (N₀:ℝ) _).trans ((le_max_left _ _).trans hN)
  have hXn : 3*X+8 ≤ N := by exact_mod_cast hNX
  have hN1 : 1 ≤ N := by omega
  let t : ℤ := (N/2:ℕ)
  let χ := fun z : ℤ => F (-a*z+(a*t+v))
  have hsame (n : ℕ) : χ (t-n) = F (a*n+v) := by
    dsimp [χ];push_cast;congr 1;ring
  have htest := HN χ (fun _ => hF _) (fejer_affine_complexity hm1 HF (-a) (a*t+v)) b hb hbW ham N hN₀ t
  have ht₁ : (N:ℝ)/3 < t := by
    change (N:ℝ)/3 < (((N/2:ℕ):ℤ):ℝ)
    rw [Int.cast_natCast]
    have h : (N:ℝ) < 3*((N/2:ℕ):ℝ) := by exact_mod_cast (show N < 3*(N/2) by omega)
    linarith
  have ht₂ : (t:ℝ) < 2*N/3 := by
    change (((N/2:ℕ):ℤ):ℝ) < 2*N/3
    rw [Int.cast_natCast]
    have h : 3*((N/2:ℕ):ℝ) < 2*N := by exact_mod_cast (show 3*(N/2) < 2*N by omega)
    linarith
  specialize htest ht₁ ht₂
  simp only [hsame] at htest
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hf (n : ℕ) : 0 ≤ fW W b N n := fW_nonneg _ _ (by omega) _ _
  have hmass := HK 5 w le_rfl hwBig b hb hbW ham N hN1
  have hmean := HD N v
  have hcost := mul_le_mul_of_nonneg_right he hNpos.le
  have hlower : δ/6*N ≤ ∑ n ∈ dyad N, fW W b N n * F (a*n+v) := by
    apply le_trans _ htest
    have hD := (le_max_right _ _).trans hN
    have hcard := card_dyad_ge N
    rw [show C*N/(w:ℝ)^((1:ℝ)/3) = (C/(w:ℝ)^((1:ℝ)/3))*N by ring]
    nlinarith [mul_le_mul_of_nonneg_left
      (show (N:ℝ)/6 ≤ ∑ n ∈ dyad N,F (a*n+v) - C/(w:ℝ)^((1:ℝ)/3)*N by linarith) hδ.le]
  by_contra! hnone
  have hupper : (∑ n ∈ dyad N, fW W b N n * F (a*n+v)) ≤ δ/16*N := calc
    _ ≤ ∑ n ∈ dyad N, fW W b N n * (1/((m:ℝ)*(2*ε)^2)) := by
      apply sum_le_sum
      intro n hn
      by_cases hz : fW W b N n = 0
      · simp [hz]
      obtain ⟨hn₁,_,hgood⟩ := fW_ne_zero hz
      let p := (W*n+b).toNat
      have hp : (p:ℤ) = W*n+b := Int.toNat_of_nonneg hgood.1.le
      have hpn : X ≤ p := by
        have hnx : (X:ℝ) ≤ n := by linarith
        have hnx' : (X:ℤ) ≤ n := by exact_mod_cast hnx
        have hmul := mul_le_mul_of_nonneg_right hW (Int.natCast_nonneg n)
        omega
      have hprim := primitive_of_good_residues (hp ▸ hgood) (hp ▸ (Hb n).1) (hp ▸ (Hb n).2)
      have hangle : ξ*p+κ=a*n+v := by
        have hh : (p:ℝ)=(W:ℝ)*n+b := by exact_mod_cast hp
        rw [hh];dsimp [a,v];ring
      exact mul_le_mul_of_nonneg_left (HFtail hε (hangle ▸ hnone p hpn hprim)) (hf n)
    _ = (∑ n ∈ dyad N, fW W b N n)*(1/((m:ℝ)*(2*ε)^2)) := (sum_mul ..).symm
    _ ≤ (K*N)*(1/((m:ℝ)*(2*ε)^2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf n)).trans hmass
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hcoef hNpos.le using 1
      ring
  nlinarith [mul_pos hδ hNpos]

/-- A fixed width conclusion does not imply the rate on page 44 of
Teräväinen. The numerical witness stays within the range of circle distances. -/
theorem fixed_width_without_shrinking_rate {θ : ℝ} (hθ : 0 < θ) :
    ∃ d : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ d n ∧ d n ≤ 1/2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, d n < ε) ∧
      ∀ n : ℕ, 2 ≤ n → (n:ℝ)^(-θ)/2 < d n := by
  let d := fun n : ℕ => (n:ℝ)^(-(θ/2))/2
  have hhalf : 0 < θ/2 := by linarith
  refine ⟨d,?_,?_,?_⟩
  · intro n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by dsimp [d]; positivity, by
      dsimp [d]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn' (show -(θ/2) ≤ 0 by linarith)⟩
  · intro ε hε
    have ht := ((tendsto_rpow_neg_atTop hhalf).comp tendsto_natCast_atTop_atTop).div_const 2
    apply (by simpa [d,Function.comp_def] using ht : Filter.Tendsto d Filter.atTop (nhds 0)).eventually_lt_const hε
  · intro n hn
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (show 1 < n by omega)) (by linarith : -θ < -(θ/2))) (by norm_num)

end LeanLab.Teravainen2016
