/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs
import LeanLab.Teravainen2016.PrimeWeightMean
import LeanLab.Teravainen2016.Lemma52DualProof1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The flat part of the half interval bump on page 11 has positive
density in the dyadic summation range. -/
theorem half_bump_dyadic_mean {N : ℕ} (hN : 96 ≤ N) (ψ : ℤ → ℝ)
    (hψ : ∀ n, 0 ≤ ψ n) (hflat : ∀ n : ℤ, |(n:ℝ)/N-5/12| ≤ 1/48 → 1/2 ≤ ψ n) :
    (N:ℝ)/96 ≤ ∑ n ∈ dyad N, ψ n := by
  classical
  let T := Icc (19*N/48+1) (21*N/48)
  have hsize : N ≤ 48*T.card := by simp [T,Nat.card_Icc];omega
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have bounds {n:ℕ} (hn:n∈T) : 19*(N:ℝ) ≤ 48*n ∧ 48*(n:ℝ) ≤ 21*N := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨by exact_mod_cast (show 19*N ≤ 48*n by omega),by exact_mod_cast (show 48*n ≤ 21*N by omega)⟩
  have hsub : T ⊆ dyad N := by
    intro n hn
    obtain ⟨h1,h2⟩ := bounds hn
    refine mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (show (n:ℝ)<N by linarith)),by linarith,by linarith⟩
  calc
    _ ≤ (T.card:ℝ)*(1/2) := by
      have h : (N:ℝ) ≤ 48*T.card := by exact_mod_cast hsize
      linarith
    _ = ∑ _n ∈ T, (1/2:ℝ) := by simp
    _ ≤ ∑ n ∈ T, ψ n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := bounds hn
      apply hflat
      rw [Int.cast_natCast,abs_le]
      constructor
      · have hh := (le_div_iff₀ hNr).mpr (by linarith : (19/48:ℝ)*N ≤ n)
        linarith
      · have hh := (div_le_iff₀ hNr).mpr (by linarith : (n:ℝ) ≤ (21/48)*N)
        linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hψ n)

/-- Reflection about the shift in Proposition 3.2 preserves Fourier
complexity. This inserts the page 11 bump into the dyadic estimate. -/
theorem fourier_complexity_reflect_shift {ψ : ℤ → ℝ} {d : ℕ}
    (H : FourierComplexityLE ψ d) (t : ℤ) : FourierComplexityLE (fun x => ψ (t-x)) d := by
  obtain ⟨c,α,hc,H⟩ := H
  refine ⟨fun j => c j*eC (α j*t),fun j => -α j,?_,?_⟩
  · intro j;simpa [Dual1122d.norm_eC,norm_mul] using hc j
  · intro n
    rw [H]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,← Dual1122d.eC_add]
    push_cast
    congr 2
    ring

/-- Proposition 3.2 alone supplies condition ii for the binary
transference argument: a positive unweighted half interval mean in every
bounded amenable class for sufficiently large w and N. Page 11. -/
theorem half_prime_mass_from_weighted (H : Prop32) :
    ∃ a : ℝ, 0 < a ∧ ∃ w₀ : ℝ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → w₀ ≤ w →
      ∃ N₀ : ℕ, ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ N : ℕ, N₀ ≤ N → a*N ≤ ∑ n ∈ half N, fW (WW J w) b N n := by
  classical
  obtain ⟨δ,C,hδ,hC,HH⟩ := H
  obtain ⟨K,hK,HK⟩ := prime_weight_mass_from_selberg
  let e := δ/(384*K)
  have he : 0 < e := by dsimp [e];positivity
  obtain ⟨d,HB⟩ := half_interval_bump e he
  refine ⟨δ/384,by positivity,max ((d:ℝ)^20) ((C/(1/192))^3),?_⟩
  intro J w hJ hw hw'
  have hcost := div_rpow_third_le hC (by norm_num : 0 < (1/192:ℝ)) ((le_max_right _ _).trans hw')
  obtain ⟨N₀,HN⟩ := HH d J w hJ hw ((le_max_left _ _).trans hw')
  refine ⟨max N₀ 96,?_⟩
  intro b hb hbW ham N hN
  have h96 := (le_max_right N₀ 96).trans hN
  have hNpos : 0 < N := by omega
  obtain ⟨ψ,hcomp,h01,hflat,hout⟩ := HB N hNpos
  let t : ℤ := (N/2:ℕ)
  have ht1 : (N:ℝ)/3 < t := by
    change (N:ℝ)/3 < (((N/2:ℕ):ℤ):ℝ);rw [Int.cast_natCast]
    have h : (N:ℝ)<3*((N/2:ℕ):ℝ) := by exact_mod_cast (show N < 3*(N/2) by omega)
    linarith
  have ht2 : (t:ℝ)<2*N/3 := by
    change (((N/2:ℕ):ℤ):ℝ)<2*N/3;rw [Int.cast_natCast]
    have h : 3*((N/2:ℕ):ℝ)<2*N := by exact_mod_cast (show 3*(N/2)<2*N by omega)
    linarith
  have HL := HN (fun x => ψ (t-x)) (fun n => (h01 _).1) (fourier_complexity_reflect_shift hcomp t)
    b hb hbW ham N ((le_max_left _ _).trans hN) t ht1 ht2
  simp only [sub_sub_cancel] at HL
  let f := fW (WW J w) b N
  have hf (n) : 0 ≤ f n := fW_nonneg _ _ (by have h := ham.1;omega) _ _
  have heK : e*K=δ/384 := by dsimp [e];field_simp
  have hmean := half_bump_dyadic_mean h96 ψ (fun n => (h01 n).1) hflat
  have hcost' := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg N)
  rw [show C*N/(w:ℝ)^((1:ℝ)/3) = (C/(w:ℝ)^((1:ℝ)/3))*N by ring] at HL
  have hlower : δ/384*N+e*K*N ≤ ∑ n ∈ range N, f n*ψ n := calc
    _ ≤ δ*(∑ n ∈ dyad N, ψ n - C/(w:ℝ)^((1:ℝ)/3)*N) := by
      rw [heK]
      nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ)/192 ≤ ∑ n ∈ dyad N, ψ n - C/(w:ℝ)^((1:ℝ)/3)*N by linarith) hδ.le]
    _ ≤ _ := HL
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => mul_nonneg (hf n) (h01 _).1)
  have h := half_interval_lower_of_bump N 1 f (fun _ => 1) ψ t he.le hf (fun _ => zero_le_one)
    fourierComplexity_one (fun n _ => (h01 n).2) hout (HK J w hJ hw b hb hbW ham N (by omega))
    (by simpa using hlower)
  simpa [f] using h

/-- The page 11 conclusion in each admissible pair of classes follows
from the dyadic weighted prime lower bound alone. -/
theorem binary_classes_from_weighted (H : Prop32) :
    ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, 5 ≤ J → ∃ w : ℕ, ClassConclusion ε J w := by
  intro ε hε J hJ
  obtain ⟨δ₁,hδ₁,w₁,Hhalf⟩ := half_prime_mass_from_weighted H
  obtain ⟨δ₀, C, hδ₀, hC, H32⟩ := H
  have h33 := prop33_of_cross paper_cross_scale_restriction_input
  obtain ⟨K₃, hK₃, H3⟩ := h33 3 (by norm_num)
  obtain ⟨K₄, hK₄, H4⟩ := h33 4 (by norm_num)
  set K₀ := max 1 (max K₃ K₄)
  set δ := min δ₀ δ₁ / 20 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨η, hη0, hη1, Ωb, H21⟩ := prop21_small_proved K₀ δ (ε / 2) (le_max_left _ _) hδ (by positivity)
  obtain ⟨Cc, HCc⟩ := paper_smooth_cutoff_input Ωb η hη0 (by linarith)
  set c₀ := (η / 2) ^ Ωb / 4 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set R := max (max wBig ((Cc : ℝ) ^ 20)) (max ((C / c₀) ^ 3) w₁)
  refine ⟨⌈R⌉₊, ?_⟩
  have hR : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  set w := ⌈R⌉₊
  have hw1 : wBig ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hw2 : (Cc : ℝ) ^ 20 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hw3 : (C / c₀) ^ 3 ≤ (w : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hw4 : w₁ ≤ (w : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hY : C / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ c₀ := div_rpow_third_le hC hc₀pos hw3
  obtain ⟨N₀, HN₀⟩ := H32 Cc J w hJ hw1 hw2
  obtain ⟨N₁, HN₁⟩ := Hhalf J w hJ hw1 hw4
  have hS := Sw_spec w
  have hSp : ∀ q ∈ Sw w, q.Prime := fun q hq => (hS q hq).1
  have hWpos : 0 < WW J w := Wmod_pos hSp
  intro B₁ B₂ hb1 hb1' hb2 hb2' hA₁ hA₂
  refine ⟨max (max N₀ N₁) 100, fun M hM => ?_⟩
  have hM0 : N₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM1 : N₁ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by omega
  set f₁ := fW (WW J w) B₁ M
  set f₂ := fW (WW J w) B₂ M
  have hf₁ : ∀ n, 0 ≤ f₁ n := fun n => fW_nonneg _ _ hWpos M n
  have hf₂ : ∀ n, 0 ≤ f₂ n := fun n => fW_nonneg _ _ hWpos M n
  obtain ⟨Ω, hΩ, h1Ω, hΩb, H⟩ := H21 M hMpos f₁ f₂ hf₁ hf₂
  obtain ⟨χ, hχp, hχc⟩ := HCc M hMpos Ω hΩ hΩb
  have hMr : (100 : ℝ) ≤ M := by exact_mod_cast hM100
  have hnorm : (η / 2) ^ Ωb ≤ chiNorm M χ :=
    le_trans (pow_le_pow_of_le_one (by positivity) (by linarith) hΩb) hχp.2.2.2.2.2
  -- Condition i
  have ci : ∀ t : ℤ, (M : ℝ) / 3 < t → (t : ℝ) < 2 * M / 3 → δ * chiNorm M χ ≤ convChi M f₂ χ t := by
    intro t ht1 ht2
    have hb := HN₀ χ hχp.1 hχc B₂ hb2 hb2' hA₂ M hM0 t ht1 ht2
    have hYle : C * M / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ M * chiNorm M χ / 4 := by
      have e : C * M / (w : ℝ) ^ ((1 : ℝ) / 3) = M * (C / (w : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      rw [e]
      have : C / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ chiNorm M χ / 4 := by
        rw [hc₀] at hY; linarith
      have hM0' : (0 : ℝ) ≤ M := by positivity
      nlinarith
    have := stepI_proved M Ω η χ f₂ δ₀ _ t (by omega) hχp h1Ω hη0 hη1.le hδ₀ hf₂
      (fun n hn => ⟨(fW_ne_zero hn).1, (fW_ne_zero hn).2.1⟩) hYle ht1 ht2 hb
    have hn0 : 0 ≤ chiNorm M χ := le_trans (by positivity) hnorm
    have : δ ≤ δ₀ / 20 := by rw [hδdef]; gcongr; exact min_le_left _ _
    nlinarith
  -- Condition ii
  have cii : δ * M ≤ ∑ n ∈ (range M).filter (fun n : ℕ => (M : ℝ) / 3 < n ∧ (n : ℝ) < M / 2),
      f₁ n := by
    show δ * M ≤ ∑ n ∈ half M, f₁ n
    have hle : δ ≤ δ₁ := by
      rw [hδdef]
      linarith [min_le_right δ₀ δ₁]
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg M)).trans (HN₁ B₁ hb1 hb1' hA₁ M hM1)
  -- Condition iii
  have ciii : ∀ r ∈ ({3, 4} : Finset ℕ), ∑ ξ ∈ range M, ‖fhat M f₁ ξ‖ ^ r ≤ K₀ ∧
      ∑ ξ ∈ range M, ‖fhat M f₂ ξ‖ ^ r ≤ K₀ := by
    intro r hr
    have hK3 : K₃ ≤ K₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK4 : K₄ ≤ K₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · have a1 := H3 J w hJ hw1 B₁ hb1 hb1' hA₁ M (by omega) f₁ hf₁ (fun n _ => le_rfl)
      have a2 := H3 J w hJ hw1 B₂ hb2 hb2' hA₂ M (by omega) f₂ hf₂ (fun n _ => le_rfl)
      simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at a1 a2
      exact ⟨a1.trans hK3, a2.trans hK3⟩
    · have a1 := H4 J w hJ hw1 B₁ hb1 hb1' hA₁ M (by omega) f₁ hf₁ (fun n _ => le_rfl)
      have a2 := H4 J w hJ hw1 B₂ hb2 hb2' hA₂ M (by omega) f₂ hf₂ (fun n _ => le_rfl)
      simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at a1 a2
      exact ⟨a1.trans hK4, a2.trans hK4⟩
  have hiv := H χ hχp ci cii ciii
  refine le_trans ?_ hiv
  have hsub : {n ∈ Icc 0 M | 9 * M ≤ 10 * n ∧ ¬ Rep (WW J w) B₁ B₂ n} ⊆
      {n ∈ Icc 0 M | 9 * M ≤ 10 * n ∧ conv M f₁ f₂ n < δ ^ 2 / 3} := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    refine ⟨hn.1, hn.2.1, ?_⟩
    by_contra hc
    push Not at hc
    exact hn.2.2 (rep_of_conv_pos hMpos hn.1.2 hn.2.1 (lt_of_lt_of_le (by positivity) hc))
  exact_mod_cast card_le_card hsub

/-- Teräväinen, Theorem 1.1 on page 1. Localization of the constant test
supplies the last half interval mass needed on page 11. -/
theorem theorem11_from_weighted (H : Prop32) : Theorem11 :=
  theorem11_of_classes fun ε hε hε' =>
    binary_classes_from_weighted H ε hε _ (by
      apply Nat.le_floor
      rw [le_div_iff₀ hε]
      push_cast
      linarith)

end LeanLab.Teravainen2016
