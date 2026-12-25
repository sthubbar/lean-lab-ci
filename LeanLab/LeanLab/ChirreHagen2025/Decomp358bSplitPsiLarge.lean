import LeanLab.ChirreHagen2025.Decomp358b
import LeanLab.DERZ1997.Decomp1529a

/-!
Split of `Decomp358b.schoenfeld_psi_large`.
Schoenfeld 1976, Math. Comp. 30, pages 337 to 339, proof of Theorem 10, displays 6.6 to 6.12.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp358bSplitPsiLarge
open LeanLab.ChirreHagen2025.Decomp358b

open Real
open Finset
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory Set Filter Topology
open LeanLab.Dudek2014.Section22 (psiF psi1 psi1_ext)
open LeanLab.Dudek2014.SigmaT (rhoF fz wgt f1 rhoF_re rhoF_ne hasDerivAt_fz
  norm_cpow_rhoF norm_rho_mul_ge norm_rho_mul_ge' norm_fz_le norm_fz_le'
  wgt_le wgt_le_inv_sq wgt_nonneg integral_two_div_cube integrableOn_two_div_cube Zr)
open LeanLab.PNTPort.ExplicitPsi1.Trivial (gZ ZIdx psi1_formula error_bound Zreal tb Zr_eq_Zreal)
open LeanLab.PNTPort.ExplicitPsi1 (Zall Zall_eq zterm)
open LeanLab.DERZ1997.Decomp1529a (zetaZerosPos zetaMult zetaZeros_finite rvm_upper rvm_lower)
open LeanLab.ChirreHagen2025.Lemma26P (Mt c_lower c_upper)
open LeanLab.Routes.Decomp1551c (ordinates14_gZ_of_RH)

private lemma zetaZerosPos_finite_x9m4 (T : ℝ) : (zetaZerosPos T).Finite := by
  refine (zetaZeros_finite T).subset ?_
  intro ρ hρ
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, by rw [abs_of_pos hρ.2.2.2.1]; exact hρ.2.2.2.2⟩

private lemma gZ_ne_zero_x9m4 (i : ZIdx) : gZ i ≠ 0 := by
  intro h
  have hmem : (i.1.1 : ℂ) ∈
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
    rw [← Zall_eq]
    exact i.1.2
  obtain ⟨hz, hre0, hre1⟩ := hmem
  have him : (i.1.1 : ℂ).im = 0 := by simpa [gZ] using h
  have his : (i.1.1 : ℂ) = (((i.1.1 : ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hre0 hre1).2
  rw [his] at hz
  simp [hz] at hneg

private lemma Zall_ne_one_x9m4 {ρ : Zall} : (ρ : ℂ) ≠ 1 := by
  intro h
  have hmem : (ρ : ℂ) ∈
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
    rw [← Zall_eq]
    exact ρ.2
  rw [h] at hmem
  simp at hmem

private lemma zetaMult_conj_x9m4 {ρ : ℂ} (hρ : ρ ≠ 1) :
    zetaMult (starRingEnd ℂ ρ) = zetaMult ρ := by
  have han : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta hρ
  have hEq : (fun z : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) = riemannZeta := by
    funext z
    rw [riemannZeta_conj, starRingEnd_self_apply]
  have hord := LeanLab.HelfgottMajor.ZeroCount1623.order_conj (g := riemannZeta) (w := ρ) han
  rw [hEq] at hord
  unfold zetaMult analyticOrderNatAt
  rw [hord]

private lemma zidx_eq_of_parts_x9m4 {i j : ZIdx}
    (hval : (i.1.1 : ℂ) = (j.1.1 : ℂ))
    (hfin : (i.2 : ℕ) = (j.2 : ℕ)) : i = j := by
  rcases i with ⟨ρi, ki⟩
  rcases j with ⟨ρj, kj⟩
  dsimp only at hval hfin
  have hsub : ρi = ρj := Subtype.ext hval
  subst hsub
  rw [Fin.ext hfin]

private lemma card_le_sigma_univ_x9m4 (F : Finset ℂ) (X : Finset ZIdx)
    (f : ZIdx → ℂ) (hf : ∀ i ∈ X, f i ∈ F)
    (k : ∀ i, Fin (zetaMult (f i)))
    (hinj : ∀ i ∈ X, ∀ j ∈ X,
      (⟨f i, k i⟩ : Sigma (fun ρ : ℂ => Fin (zetaMult ρ))) = ⟨f j, k j⟩ → i = j) :
    X.card ≤ ∑ ρ ∈ F, zetaMult ρ := by
  classical
  let T : Finset (Sigma (fun ρ : ℂ => Fin (zetaMult ρ))) :=
    F.sigma (fun ρ => (Finset.univ : Finset (Fin (zetaMult ρ))))
  let g : X → T := fun i =>
    ⟨⟨f i.1, k i.1⟩, Finset.mem_sigma.mpr ⟨hf i.1 i.2, Finset.mem_univ _⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hval : (⟨f a.1, k a.1⟩ : Sigma (fun ρ : ℂ => Fin (zetaMult ρ))) =
        ⟨f b.1, k b.1⟩ := congrArg Subtype.val hab
    exact Subtype.ext (hinj a.1 a.2 b.1 b.2 hval)
  have hle := Finset.card_le_card_of_injective hg
  have hcardT : T.card = ∑ ρ ∈ F, zetaMult ρ := by
    dsimp only [T]
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro ρ _
    simp
  rwa [hcardT] at hle

private lemma count_bridge_le_x9m4 {T : ℝ} (hfin : (zetaZerosPos T).Finite)
    (s : Finset ZIdx) :
    ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
      2 * ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℝ) := by
  classical
  set F := hfin.toFinset with hFdef
  set S := s.filter (fun i => |gZ i| ≤ T) with hSdef
  set P := S.filter (fun i => 0 < gZ i) with hPdef
  set N := S.filter (fun i => ¬ 0 < gZ i) with hNdef
  have hsplit : S.card = P.card + N.card := by
    rw [hPdef, hNdef]
    exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun i => 0 < gZ i)).symm
  have hPmem : ∀ i ∈ P, (i.1.1 : ℂ) ∈ F := by
    intro i hi
    obtain ⟨hiS, hiP⟩ := Finset.mem_filter.mp hi
    obtain ⟨his, hile⟩ := Finset.mem_filter.mp hiS
    have hmem : (i.1.1 : ℂ) ∈
        ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
      rw [← Zall_eq]
      exact i.1.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    rw [hFdef, Set.Finite.mem_toFinset]
    simp only [zetaZerosPos]
    refine ⟨hz, hre0, hre1, ?_, ?_⟩
    · simpa [gZ] using hiP
    · have h1 : (i.1.1 : ℂ).im = gZ i := rfl
      rw [h1]
      exact (le_abs_self (gZ i)).trans hile
  have hPcard : P.card ≤ ∑ ρ ∈ F, zetaMult ρ := by
    apply card_le_sigma_univ_x9m4 F P (fun i => (i.1.1 : ℂ)) hPmem (fun i => i.2)
    intro i hi j hj hij
    apply zidx_eq_of_parts_x9m4
    · exact congrArg Sigma.fst hij
    · exact congrArg (fun x : Sigma (fun ρ : ℂ => Fin (zetaMult ρ)) => (x.2 : ℕ)) hij
  have hNneg : ∀ i ∈ N, gZ i < 0 := by
    intro i hi
    have hle : gZ i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne hle (gZ_ne_zero_x9m4 i)
  have hNmem : ∀ i ∈ N, starRingEnd ℂ (i.1.1 : ℂ) ∈ F := by
    intro i hi
    obtain ⟨hiS, hiN⟩ := Finset.mem_filter.mp hi
    obtain ⟨his, hile⟩ := Finset.mem_filter.mp hiS
    have hmem : (i.1.1 : ℂ) ∈
        ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
      rw [← Zall_eq]
      exact i.1.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hneg := hNneg i hi
    rw [hFdef, Set.Finite.mem_toFinset]
    simp only [zetaZerosPos]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [riemannZeta_conj, hz, map_zero]
    · simpa using hre0
    · simpa using hre1
    · have h1 : (starRingEnd ℂ (i.1.1 : ℂ)).im = - gZ i := by simp [gZ]
      rw [h1]; linarith
    · have h1 : (starRingEnd ℂ (i.1.1 : ℂ)).im = - gZ i := by simp [gZ]
      rw [h1]
      rw [abs_of_neg hneg] at hile
      linarith
  have hNcard : N.card ≤ ∑ ρ ∈ F, zetaMult ρ := by
    let kN : ∀ i : ZIdx, Fin (zetaMult (starRingEnd ℂ (i.1.1 : ℂ))) := fun i =>
      i.2.cast (zetaMult_conj_x9m4 (Zall_ne_one_x9m4 (ρ := i.1))).symm
    apply card_le_sigma_univ_x9m4 F N (fun i => starRingEnd ℂ (i.1.1 : ℂ)) hNmem kN
    intro i hi j hj hij
    apply zidx_eq_of_parts_x9m4
    · have hconj : starRingEnd ℂ (i.1.1 : ℂ) = starRingEnd ℂ (j.1.1 : ℂ) :=
        congrArg Sigma.fst hij
      have h2 := congrArg (starRingEnd ℂ) hconj
      simpa using h2
    · have h := congrArg (fun x : Sigma (fun ρ : ℂ => Fin (zetaMult ρ)) => (x.2 : ℕ)) hij
      have e1 : ((kN i : Fin (zetaMult (starRingEnd ℂ (i.1.1 : ℂ)))) : ℕ) = (i.2 : ℕ) := rfl
      have e2 : ((kN j : Fin (zetaMult (starRingEnd ℂ (j.1.1 : ℂ)))) : ℕ) = (j.2 : ℕ) := rfl
      exact e1.symm.trans (h.trans e2)
  have hcastP : (P.card : ℝ) ≤ ∑ ρ ∈ F, (zetaMult ρ : ℝ) := by exact_mod_cast hPcard
  have hcastN : (N.card : ℝ) ≤ ∑ ρ ∈ F, (zetaMult ρ : ℝ) := by exact_mod_cast hNcard
  have hcastS : (S.card : ℝ) = (P.card : ℝ) + (N.card : ℝ) := by
    rw [hsplit]; push_cast; ring
  linarith

private lemma count_bridge_window_x9m4 {T t : ℝ} (hTt : T ≤ t)
    (hfinT : (zetaZerosPos T).Finite) (hfint : (zetaZerosPos t).Finite)
    (s : Finset ZIdx) :
    ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
      2 * ((∑ ρ ∈ hfint.toFinset, (zetaMult ρ : ℝ)) -
           (∑ ρ ∈ hfinT.toFinset, (zetaMult ρ : ℝ))) := by
  classical
  set F := hfint.toFinset with hFdef
  set F0 := hfinT.toFinset with hF0def
  set D := F \ F0 with hDdef
  have hsub : F0 ⊆ F := by
    intro ρ hρ
    rw [hF0def, Set.Finite.mem_toFinset] at hρ
    rw [hFdef, Set.Finite.mem_toFinset]
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2.trans hTt⟩
  have hsumD : ∑ ρ ∈ D, (zetaMult ρ : ℝ) =
      (∑ ρ ∈ F, (zetaMult ρ : ℝ)) - (∑ ρ ∈ F0, (zetaMult ρ : ℝ)) := by
    rw [hDdef]
    exact Finset.sum_sdiff_eq_sub hsub
  set S := s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t) with hSdef
  set P := S.filter (fun i => 0 < gZ i) with hPdef
  set N := S.filter (fun i => ¬ 0 < gZ i) with hNdef
  have hsplit : S.card = P.card + N.card := by
    rw [hPdef, hNdef]
    exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun i => 0 < gZ i)).symm
  have hPmem : ∀ i ∈ P, (i.1.1 : ℂ) ∈ D := by
    intro i hi
    obtain ⟨hiS, hiP⟩ := Finset.mem_filter.mp hi
    obtain ⟨his, hgt, hle⟩ := Finset.mem_filter.mp hiS
    have hmem : (i.1.1 : ℂ) ∈
        ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
      rw [← Zall_eq]
      exact i.1.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have him : (i.1.1 : ℂ).im = gZ i := rfl
    have hgt' : T < (i.1.1 : ℂ).im := by
      have : |gZ i| = gZ i := abs_of_pos hiP
      rw [him]
      linarith
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hFdef, Set.Finite.mem_toFinset]
      have hlepos : gZ i ≤ t := by
        rw [abs_of_pos hiP] at hle
        exact hle
      refine ⟨hz, hre0, hre1, by rw [him]; exact hiP, by rw [him]; exact hlepos⟩
    · rw [hF0def, Set.Finite.mem_toFinset]
      intro hmemT
      have hleT : (i.1.1 : ℂ).im ≤ T := hmemT.2.2.2.2
      linarith
  have hPcard : P.card ≤ ∑ ρ ∈ D, zetaMult ρ := by
    apply card_le_sigma_univ_x9m4 D P (fun i => (i.1.1 : ℂ)) hPmem (fun i => i.2)
    intro i hi j hj hij
    apply zidx_eq_of_parts_x9m4
    · exact congrArg Sigma.fst hij
    · exact congrArg (fun x : Sigma (fun ρ : ℂ => Fin (zetaMult ρ)) => (x.2 : ℕ)) hij
  have hNneg : ∀ i ∈ N, gZ i < 0 := by
    intro i hi
    have hle0 : gZ i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne hle0 (gZ_ne_zero_x9m4 i)
  have hNmem : ∀ i ∈ N, starRingEnd ℂ (i.1.1 : ℂ) ∈ D := by
    intro i hi
    obtain ⟨hiS, hiN⟩ := Finset.mem_filter.mp hi
    obtain ⟨his, hgt, hle⟩ := Finset.mem_filter.mp hiS
    have hmem : (i.1.1 : ℂ) ∈
        ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ) := by
      rw [← Zall_eq]
      exact i.1.2
    obtain ⟨hz, hre0, hre1⟩ := hmem
    have hneg := hNneg i hi
    have hconjim : (starRingEnd ℂ (i.1.1 : ℂ)).im = - gZ i := by simp [gZ]
    have hgt' : T < - gZ i := by rw [abs_of_neg hneg] at hgt; linarith
    have hle' : - gZ i ≤ t := by rw [abs_of_neg hneg] at hle; exact hle
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hFdef, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [riemannZeta_conj, hz, map_zero]
      · simpa using hre0
      · simpa using hre1
      · rw [hconjim]; linarith
      · rw [hconjim]; exact hle'
    · rw [hF0def, Set.Finite.mem_toFinset]
      intro hmemT
      have hleT : (starRingEnd ℂ (i.1.1 : ℂ)).im ≤ T := hmemT.2.2.2.2
      rw [hconjim] at hleT
      linarith
  have hNcard : N.card ≤ ∑ ρ ∈ D, zetaMult ρ := by
    let kN : ∀ i : ZIdx, Fin (zetaMult (starRingEnd ℂ (i.1.1 : ℂ))) := fun i =>
      i.2.cast (zetaMult_conj_x9m4 (Zall_ne_one_x9m4 (ρ := i.1))).symm
    apply card_le_sigma_univ_x9m4 D N (fun i => starRingEnd ℂ (i.1.1 : ℂ)) hNmem kN
    intro i hi j hj hij
    apply zidx_eq_of_parts_x9m4
    · have hconj : starRingEnd ℂ (i.1.1 : ℂ) = starRingEnd ℂ (j.1.1 : ℂ) :=
        congrArg Sigma.fst hij
      have h2 := congrArg (starRingEnd ℂ) hconj
      simpa using h2
    · have h := congrArg (fun x : Sigma (fun ρ : ℂ => Fin (zetaMult ρ)) => (x.2 : ℕ)) hij
      have e1 : ((kN i : Fin (zetaMult (starRingEnd ℂ (i.1.1 : ℂ)))) : ℕ) = (i.2 : ℕ) := rfl
      have e2 : ((kN j : Fin (zetaMult (starRingEnd ℂ (j.1.1 : ℂ)))) : ℕ) = (j.2 : ℕ) := rfl
      exact e1.symm.trans (h.trans e2)
  have hcastP : (P.card : ℝ) ≤ ∑ ρ ∈ D, (zetaMult ρ : ℝ) := by exact_mod_cast hPcard
  have hcastN : (N.card : ℝ) ≤ ∑ ρ ∈ D, (zetaMult ρ : ℝ) := by exact_mod_cast hNcard
  have hcastS : (S.card : ℝ) = (P.card : ℝ) + (N.card : ℝ) := by
    rw [hsplit]; push_cast; ring
  rw [← hsumD]
  linarith

private lemma Mt_eq_x9m4 {x : ℝ} (hx : 0 < x) :
    Mt x = x * (Real.log x - Real.log (2 * Real.pi) - 1) / (2 * Real.pi) + 7 / 8 := by
  unfold Mt
  rw [Real.log_div hx.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos 1).ne',
    Real.log_exp]
  ring

private lemma log_two_pi_le_184_x9m4 : Real.log (2 * Real.pi) ≤ 1.84 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hp := Real.pi_lt_d4
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 1.84 = Real.exp 1 * Real.exp 0.84 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  rw [e]
  nlinarith [Real.exp_pos 0.84]

private lemma rr_le_eh_x9m4 {t : ℝ} (ht : Real.exp 1 ≤ t) :
    0.14 * Real.log t + 0.45 * Real.log (Real.log t) + 1.6 ≤
      0.31 * Real.log t + 1.6 := by
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  set u := Real.log t with hu
  have hu0 : 0 < u := by linarith
  have ha : (-1 : ℝ) ≤ Real.log (17 / 45) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_neg_one_lt_d9
    linarith
  have hmul : Real.log ((17 / 45 : ℝ) * u) = Real.log (17 / 45) + Real.log u :=
    Real.log_mul (by norm_num) hu0.ne'
  have hle := Real.log_le_sub_one_of_pos (show 0 < (17 / 45 : ℝ) * u by positivity)
  have hkey : Real.log u ≤ (17 / 45 : ℝ) * u := by linarith
  have hcoef : (0.45 : ℝ) * ((17 / 45 : ℝ) * u) = 0.17 * u := by ring
  have hmul2 : (0.45 : ℝ) * Real.log u ≤ 0.45 * ((17 / 45 : ℝ) * u) :=
    mul_le_mul_of_nonneg_left hkey (by norm_num)
  linarith

private lemma rosser_head_gZ_x9m4 :
    ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ZIdx,
      ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)) := by
  intro T hT s
  have hT0 : 0 < T := by linarith
  have hTexp : Real.exp 1 ≤ T := by
    have := Real.exp_one_lt_d9
    linarith
  have hfin := zetaZerosPos_finite_x9m4 T
  have h1 := rvm_upper hTexp hfin
  have h2 := count_bridge_le_x9m4 hfin s
  have hrr := rr_le_eh_x9m4 hTexp
  have hMt : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
      T / (2 * Real.pi) + 7 / 8 = Mt T := by
    rw [Mt_eq_x9m4 hT0, Real.log_div hT0.ne' (by positivity)]
    ring
  rw [hMt] at h1
  linarith

private lemma rosser_win_gZ_x9m4 :
    ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ZIdx,
      ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))) := by
  intro T t hT hTt s
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hTexp : Real.exp 1 ≤ T := by
    have := Real.exp_one_lt_d9
    linarith
  have htexp : Real.exp 1 ≤ t := hTexp.trans hTt
  have hfinT := zetaZerosPos_finite_x9m4 T
  have hfint := zetaZerosPos_finite_x9m4 t
  have hwin := count_bridge_window_x9m4 hTt hfinT hfint s
  have hupper := rvm_upper htexp hfint
  have hlower := rvm_lower hTexp hfinT
  have hrrT := rr_le_eh_x9m4 hTexp
  have hrrt := rr_le_eh_x9m4 htexp
  have hMtT : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
      T / (2 * Real.pi) + 7 / 8 = Mt T := by
    rw [Mt_eq_x9m4 hT0, Real.log_div hT0.ne' (by positivity)]
    ring
  have hMtt : t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) -
      t / (2 * Real.pi) + 7 / 8 = Mt t := by
    rw [Mt_eq_x9m4 ht0, Real.log_div ht0.ne' (by positivity)]
    ring
  rw [hMtT] at hlower
  rw [hMtt] at hupper
  linarith


private lemma one_div_sq_int_x9m4 {g T : ℝ} (hg : 0 < g) (hgT : g ≤ T) :
    ∫ t in Ioc g T, 1 / t ^ 2 = 1 / g - 1 / T := by
  rw [← intervalIntegral.integral_of_le hgT]
  have hd : ∀ t ∈ uIcc g T, HasDerivAt (fun y => -(1 / y)) (1 / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hgT] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hg ht.1
    have := ((hasDerivAt_id t).inv ht0.ne').neg
    convert this using 1
    · funext y; simp [one_div]
    · simp [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hgT]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hg ht.1
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0.ne')).continuousWithinAt

private lemma log14_le_27_x9m4 : Real.log 14 ≤ 2.7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7)
  have e : Real.exp 2.7 = Real.exp 1 ^ 2 * Real.exp 0.7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
  nlinarith

private lemma inv_two_pi_ge_x9m4 : (0.158 : ℝ) ≤ 1 / (2 * Real.pi) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]


private lemma log_two_pi_ge_1837_x9m4 : (1.837 : ℝ) ≤ Real.log (2 * Real.pi) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (837 / 1000 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have e : Real.exp (1.837 : ℝ) = Real.exp 1 * Real.exp (837 / 1000 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  have hpi : (6.28 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hprod := mul_le_mul h1.le h2 (by positivity) (by norm_num)
  norm_num at hprod
  linarith [hprod, hpi]

private lemma log14_le_264_x9m4 : Real.log 14 ≤ 2.64 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have e : Real.exp (2.64 : ℝ) = Real.exp 1 ^ 2 * Real.exp (16 / 25 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 25) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
  have hprod := mul_le_mul h3 h2 (by positivity) (by positivity)
  have hnum : (14 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 * (2221267 / 1171875 : ℝ) := by norm_num
  linarith [hprod, hnum]

private lemma head_inv_R_x9m4 {ι : Type*} {γ : ι → ℝ}
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ι,
      ((s.filter (fun i => |γ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (h14 : ∀ i, 14 ≤ |γ i|) {T : ℝ} (hT : 14 ≤ T) (s : Finset ι) :
    ∑ i ∈ s.filter (fun i => |γ i| ≤ T), 1 / |γ i| ≤
      (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35 := by
  let mR : ℝ → ℝ := fun t => t * (Real.log t - Real.log (2 * Real.pi) - 1) / Real.pi +
    0.62 * Real.log t + 4.95
  let FFR : ℝ → ℝ := fun t => (Real.log t - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) -
    0.62 * (Real.log t + 1) / t - 4.95 / t
  have hT0 : 0 < T := by linarith
  set S := s.filter (fun i => |γ i| ≤ T) with hSdef
  have hterm : ∀ i ∈ S, 1 / |γ i| =
      1 / T + ∫ t in Ioc 14 T, (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right (h14 i),
      one_div_sq_int_x9m4 (by linarith [h14 i]) hi.2]
    ring
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Icc 14 T) := fun t ht =>
    (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne')).continuousWithinAt
  have hint : ∀ i ∈ S, Integrable (fun t => (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t)
      (volume.restrict (Ioc 14 T)) :=
    fun i _ => ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioi
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← integral_finsetSum S hint,
    Finset.sum_const, nsmul_eq_mul]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt FFR (mR t / t ^ 2) t := by
    intro t ht
    have hl := Real.hasDerivAt_log ht.ne'
    have h1 := (((hl.sub_const (Real.log (2 * Real.pi))).sub_const 1).pow 2).div_const (2 * Real.pi)
    have h2 := ((hl.add_const 1).const_mul 0.62).div (hasDerivAt_id t) ht.ne'
    have h3 := (hasDerivAt_id t).inv ht.ne' |>.const_mul 4.95
    have h := (h1.sub h2).sub h3
    convert h using 1
    · funext y; simp [FFR, div_eq_mul_inv]
    · dsimp only [mR]; simp only [id, Nat.cast_ofNat]; field_simp; ring
  have hcont_mR : ContinuousOn (fun t => mR t / t ^ 2) (Set.Ici 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
    apply ContinuousAt.continuousWithinAt
    dsimp only [mR]
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
    apply ContinuousAt.div _ (continuousAt_id.pow 2) (pow_ne_zero 2 ht0.ne')
    fun_prop (disch := exact ht0.ne')
  have hmaj : IntegrableOn (fun t => mR t / t ^ 2) (Ioc 14 T) :=
    ((hcont_mR.mono (fun t ht => by simp only [Set.mem_Ici]; linarith [ht.1])).integrableOn_Icc
      ).mono_set Ioc_subset_Icc_self
  have hI : ∫ t in Ioc 14 T, mR t / t ^ 2 = FFR T - FFR 14 := by
    rw [← intervalIntegral.integral_of_le hT]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht; rw [uIcc_of_le hT] at ht; exact hderiv t (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact hcont_mR.mono (fun t ht => by simp only [Set.mem_Ici]; linarith [ht.1])
  have hmajbound : ∀ t : ℝ, 14 ≤ t →
      2 * (Mt t + (0.31 * Real.log t + 1.6)) ≤ mR t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [Mt_eq_x9m4 ht0]
    dsimp only [mR]
    exact le_of_eq (by ring)
  have hle : ∫ t in Ioc 14 T, ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t ≤
      ∫ t in Ioc 14 T, mR t / t ^ 2 := by
    refine setIntegral_mono_on (integrable_finsetSum S hint) hmaj measurableSet_Ioc
      fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have e : ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t =
        ((S.filter (fun i => |γ i| < t)).card : ℝ) * (1 / t ^ 2) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : |γ i| < t <;> simp [Set.indicator, h]
    rw [e, ← mul_one_div (mR t)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hsub : S.filter (fun i => |γ i| < t) ⊆ s.filter (fun i => |γ i| ≤ t) := by
      intro i hi
      simp only [S, Finset.mem_filter] at hi ⊢
      exact ⟨hi.1.1, hi.2.le⟩
    have hc1 : ((S.filter (fun i => |γ i| < t)).card : ℝ) ≤
        ((s.filter (fun i => |γ i| ≤ t)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc1.trans ((hHead t (by linarith [ht.1]) s).trans (hmajbound t (by linarith [ht.1])))
  have hcard : (S.card : ℝ) * (1 / T) ≤ mR T * (1 / T) :=
    mul_le_mul_of_nonneg_right ((hHead T hT s).trans (hmajbound T hT)) (by positivity)
  have hfin : mR T * (1 / T) + (FFR T - FFR 14) ≤
      (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35 := by
    have hl27 := log14_le_27_x9m4
    have hl264 := log14_le_264_x9m4
    have hc1837 := log_two_pi_ge_1837_x9m4
    have hpi := inv_two_pi_ge_x9m4
    have hEq : mR T * (1 / T) + (FFR T - FFR 14) =
        (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) - 1 / (2 * Real.pi)
          - 0.62 / T - FFR 14 := by
      dsimp only [mR, FFR]; field_simp; ring
    rw [hEq]
    have hFF14 : FFR 14 = (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) -
        0.62 * (Real.log 14 + 1) / 14 - 4.95 / 14 := by dsimp only [FFR]
    rw [hFF14]
    have hd : (0.197 : ℝ) ≤ Real.log (2 * Real.pi) + 1 - Real.log 14 := by linarith
    have hsqge : (0.197 : ℝ) ^ 2 ≤ (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.197) hd 2
      have e : (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 =
          (Real.log (2 * Real.pi) + 1 - Real.log 14) ^ 2 := by ring
      linarith [h1]
    have hpoly : 2 * Real.pi * (0.62 * Real.log 14 + 5.57) -
        14 * (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 ≤ 14 + 9.8 * Real.pi := by
      have hlog14nn : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
      have hprod : 2 * Real.pi * (0.62 * Real.log 14 + 5.57) ≤ 6.2832 * 7.2068 := by
        apply mul_le_mul
        · linarith [Real.pi_lt_d4]
        · linarith
        · linarith
        · norm_num
      have hrhs : (44.772 : ℝ) ≤ 14 + 9.8 * Real.pi := by linarith [Real.pi_gt_d2]
      have hsq14 : (14 : ℝ) * (0.197 ^ 2) ≤
          14 * (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 := by
        nlinarith [hsqge]
      nlinarith [hprod, hrhs, hsq14]
    have hconstNoT : -1 / (2 * Real.pi) + 0.62 * (Real.log 14 + 1) / 14 + 4.95 / 14 -
        (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) ≤ 0.35 := by
      have hdiv := div_le_div_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ 28 * Real.pi)
      have eL : (2 * Real.pi * (0.62 * Real.log 14 + 5.57) -
          14 * (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2) / (28 * Real.pi) =
          (0.62 * Real.log 14 + 5.57) / 14 -
            (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) := by
        field_simp; ring
      have eR : (14 + 9.8 * Real.pi) / (28 * Real.pi) = 0.35 + 1 / (2 * Real.pi) := by
        field_simp; ring
      rw [eL, eR] at hdiv
      have hEq2 : -1 / (2 * Real.pi) + 0.62 * (Real.log 14 + 1) / 14 + 4.95 / 14 -
          (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) =
          ((0.62 * Real.log 14 + 5.57) / 14 -
            (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi)) -
            1 / (2 * Real.pi) := by ring
      rw [hEq2]
      linarith [hdiv]
    have hTterm : -(0.62 / T) ≤ 0 := by
      have hpos : 0 < 0.62 / T := by positivity
      linarith [hpos]
    have hcomb : (-1 / (2 * Real.pi) + 0.62 * (Real.log 14 + 1) / 14 + 4.95 / 14 -
        (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi)) + (-(0.62 / T)) ≤ 0.35 := by
      linarith [hconstNoT, hTterm]
    have hgoal2 : (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) - 1 / (2 * Real.pi) -
        0.62 / T - ((Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) -
        0.62 * (Real.log 14 + 1) / 14 - 4.95 / 14) =
        (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) +
          ((-1 / (2 * Real.pi) + 0.62 * (Real.log 14 + 1) / 14 + 4.95 / 14 -
            (Real.log 14 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi)) + (-(0.62 / T))) := by
      ring
    rw [hgoal2]
    linarith [hcomb]
  have hsum : (S.card : ℝ) * (1 / T) +
      ∫ t in Ioc 14 T, ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t ≤
      mR T * (1 / T) + (FFR T - FFR 14) := by rw [← hI]; linarith
  calc _ = (S.card : ℝ) * (1 / T) +
        ∫ t in Ioc 14 T, ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 1 / t ^ 2) t := by ring
    _ ≤ _ := hsum.trans hfin


private lemma log14_ge_26_x9m4 : (2.6 : ℝ) ≤ Real.log 14 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 2.6 = Real.exp 1 ^ 2 * Real.exp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h2 : Real.exp 0.6 ≤ 1.8222 := by
    have := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rw [e]
  have : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by gcongr
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.6]

private lemma tail_inv_sq_R_x9m4 {ι : Type*} {γ : ι → ℝ}
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ι,
      ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    {T : ℝ} (hT : 14 ≤ T) (s : Finset ι) :
    (∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ T), 1 / γ i ^ 2) ≤
      (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
        (1.24 * Real.log T + 6.71) / T ^ 2 := by
  let h2R : ℝ → ℝ → ℝ := fun T t =>
    (((t * (Real.log t - Real.log (2 * Real.pi) - 1) -
      T * (Real.log T - Real.log (2 * Real.pi) - 1)) / Real.pi) +
      0.62 * Real.log t + 0.62 * Real.log T + 6.4) * (2 / t ^ 3)
  let H2R : ℝ → ℝ → ℝ := fun T x =>
    2 * (Real.log x - Real.log (2 * Real.pi)) / (Real.pi * x)
      - T * (Real.log T - Real.log (2 * Real.pi) - 1) / (Real.pi * x ^ 2)
      + (0.62 * Real.log x + 0.62 * Real.log T + 6.71) / x ^ 2
  have hT0 : 0 < T := by linarith
  set S := s.filter (fun i => ¬ |γ i| ≤ T) with hSdef
  have h2_nonneg : ∀ t : ℝ, T ≤ t → 0 ≤ h2R T t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hphi : 0 ≤ 2 / t ^ 3 := by positivity
    have hlog14ge := log14_ge_26_x9m4
    have hc_le := log_two_pi_le_184_x9m4
    have hgdiff : T * (Real.log T - Real.log (2 * Real.pi) - 1) ≤
        t * (Real.log t - Real.log (2 * Real.pi) - 1) := by
      let c := Real.log (2 * Real.pi)
      let g : ℝ → ℝ := fun u => u * (Real.log u - c - 1)
      have hderivg : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.log x - c) x := by
        intro x hx
        have h := (hasDerivAt_id x).mul (((Real.hasDerivAt_log hx.ne').sub_const c).sub_const 1)
        convert h using 1
        · funext y; simp [g]
        · simp only [id]
          field_simp [hx.ne']
          ring
      have hmono : MonotoneOn g (Set.Ici 14) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 14)
        · intro x hx
          have hx0 : 0 < x := by simp only [Set.mem_Ici] at hx; linarith
          exact (ContinuousAt.mul continuousAt_id
            (((Real.continuousAt_log hx0.ne').sub continuousAt_const).sub
              continuousAt_const)).continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          simp only [Set.mem_Ioi] at hx
          exact (hderivg x (by linarith [hx])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          simp only [Set.mem_Ioi] at hx
          have hx0 : 0 < x := by linarith [hx]
          rw [(hderivg x hx0).deriv]
          have hlogx : Real.log 14 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
          linarith [hlog14ge, hlogx, hc_le]
      have hmemT : T ∈ Set.Ici 14 := hT
      have hmemt : t ∈ Set.Ici 14 := by simp only [Set.mem_Ici]; linarith
      have hres := hmono hmemT hmemt ht
      simpa [g, c] using hres
    have hlogTpos : 0 ≤ Real.log T := by
      have : Real.log 14 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith [hlog14ge]
    have hlogtpos : 0 ≤ Real.log t := by
      have : Real.log T ≤ Real.log t := Real.log_le_log (by linarith) ht
      linarith
    have hnum : 0 ≤ (t * (Real.log t - Real.log (2 * Real.pi) - 1) -
        T * (Real.log T - Real.log (2 * Real.pi) - 1)) / Real.pi :=
      div_nonneg (by linarith [hgdiff]) Real.pi_pos.le
    have hsec : 0 ≤ 0.62 * Real.log t + 0.62 * Real.log T + 6.4 := by linarith
    dsimp only [h2R]
    exact mul_nonneg (by linarith) hphi
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => -H2R T y) (h2R T x) x := by
    intro x hx
    have hl := Real.hasDerivAt_log hx.ne'
    let K2 : ℝ := 0.62 * Real.log T + 6.71
    have h1 := ((hl.sub_const (Real.log (2 * Real.pi))).const_mul 2).div
      ((hasDerivAt_id x).const_mul Real.pi) (by rw [id]; positivity)
    have h2' := (hasDerivAt_const x (T * (Real.log T - Real.log (2 * Real.pi) - 1))).div
      ((hasDerivAt_pow 2 x).const_mul Real.pi) (by positivity)
    have h3 := ((hl.const_mul 0.62).add_const K2).div (hasDerivAt_pow 2 x) (by positivity)
    have h := ((h1.sub h2').add h3).neg
    convert h using 1
    · funext y
      simp only [H2R, K2, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id]
      ring
    · dsimp only [h2R, K2]
      simp only [id, Nat.cast_ofNat]
      field_simp
      ring
  have htend : Tendsto (H2R T) atTop (𝓝 0) := by
    have a1 := LeanLab.ChirreHagen2025.Lemma26P.tendsto_log_pow_div 1
    have a0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have b1 := LeanLab.ChirreHagen2025.Lemma26P.tendsto_log_pow_div_sq 1
    have b0 := LeanLab.ChirreHagen2025.Lemma26P.tendsto_log_pow_div_sq 0
    have h := (((a1.const_mul (2 / Real.pi)).sub
      (a0.const_mul (2 * Real.log (2 * Real.pi) / Real.pi))).sub
      (b0.const_mul (T * (Real.log T - Real.log (2 * Real.pi) - 1) / Real.pi))).add
      ((b1.const_mul 0.62).add (b0.const_mul (0.62 * Real.log T + 6.71)))
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [H2R]
    field_simp
    ring
  have hInt : IntegrableOn (h2R T) (Ioi T) ∧ ∫ t in Ioi T, h2R T t = H2R T T := by
    have hc : ContinuousWithinAt (fun y => -H2R T y) (Ici T) T :=
      (hderiv T hT0).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioi T, HasDerivAt (fun y => -H2R T y) (h2R T x) x :=
      fun x hx => hderiv x (by simp at hx; linarith)
    have hp : ∀ x ∈ Ioi T, 0 ≤ h2R T x := fun x hx =>
      h2_nonneg x (by simp at hx; linarith)
    have hl : Tendsto (fun y => -H2R T y) atTop (𝓝 0) := by simpa using htend.neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl]
    ring
  have hterm : ∀ i ∈ S, 1 / γ i ^ 2 =
      ∫ t in Ioi T, (Ioi |γ i|).indicator (fun t => 2 / t ^ 3) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hg : T < |γ i| := lt_of_not_ge hi.2
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hg.le,
      integral_two_div_cube (by linarith), sq_abs]
  have hint : ∀ i ∈ S, Integrable (fun t => (Ioi |γ i|).indicator (fun t => 2 / t ^ 3) t)
      (volume.restrict (Ioi T)) :=
    fun i _ => (integrableOn_two_div_cube hT0).indicator measurableSet_Ioi
  have hcalc : H2R T T =
      (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
        (1.24 * Real.log T + 6.71) / T ^ 2 := by
    dsimp only [H2R]
    field_simp
    ring
  calc ∑ i ∈ S, 1 / γ i ^ 2
      = ∫ t in Ioi T, ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 2 / t ^ 3) t := by
        rw [Finset.sum_congr rfl hterm, ← integral_finsetSum S hint]
    _ ≤ ∫ t in Ioi T, h2R T t := by
        refine setIntegral_mono_on (integrable_finsetSum S hint) hInt.1 measurableSet_Ioi
          fun t ht => ?_
        have ht' : T < t := ht
        have ht0 : 0 < t := by linarith
        have hphi : 0 ≤ 2 / t ^ 3 := by positivity
        have e : ∑ i ∈ S, (Ioi |γ i|).indicator (fun t => 2 / t ^ 3) t =
            ((S.filter (fun i => |γ i| < t)).card : ℝ) * (2 / t ^ 3) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : |γ i| < t <;> simp [Set.indicator, h]
        rw [e]
        have hsub : S.filter (fun i => |γ i| < t) ⊆
            s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t) := by
          intro i hi
          simp only [S, Finset.mem_filter] at hi ⊢
          exact ⟨hi.1.1, lt_of_not_ge hi.1.2, hi.2.le⟩
        have hc1 : ((S.filter (fun i => |γ i| < t)).card : ℝ) ≤
            ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hc2 := hWin T t hT ht'.le s
        have hcount : ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤
            ((t * (Real.log t - Real.log (2 * Real.pi) - 1) -
              T * (Real.log T - Real.log (2 * Real.pi) - 1)) / Real.pi) +
              0.62 * Real.log t + 0.62 * Real.log T + 6.4 := by
          rw [Mt_eq_x9m4 ht0, Mt_eq_x9m4 hT0] at hc2
          have e2 : 2 * ((t * (Real.log t - Real.log (2 * Real.pi) - 1) / (2 * Real.pi) + 7 / 8 +
              (0.31 * Real.log t + 1.6)) -
              (T * (Real.log T - Real.log (2 * Real.pi) - 1) / (2 * Real.pi) + 7 / 8 -
              (0.31 * Real.log T + 1.6))) =
              ((t * (Real.log t - Real.log (2 * Real.pi) - 1) -
              T * (Real.log T - Real.log (2 * Real.pi) - 1)) / Real.pi) +
              0.62 * Real.log t + 0.62 * Real.log T + 6.4 := by
            field_simp
            ring
          rw [e2] at hc2
          exact hc2
        dsimp only [h2R]
        exact mul_le_mul_of_nonneg_right (hc1.trans hcount) hphi
    _ = H2R T T := hInt.2
    _ = (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
        (1.24 * Real.log T + 6.71) / T ^ 2 := hcalc


private lemma summable_wgt_R_x9m4 {ι : Type*} {γ : ι → ℝ}
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ι,
      ((s.filter (fun i => |γ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ι,
      ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6)))) :
    Summable (wgt γ) := by
  apply summable_of_sum_le (c := 11) (fun i => wgt_nonneg γ i)
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => |γ i| ≤ 14)]
  have htail := tail_inv_sq_R_x9m4 hWin (le_refl 14) s
  have hhead : ∑ i ∈ s.filter (fun i => |γ i| ≤ 14), wgt γ i ≤ 10 := by
    calc ∑ i ∈ s.filter (fun i => |γ i| ≤ 14), wgt γ i
        ≤ ∑ i ∈ s.filter (fun i => |γ i| ≤ 14), (4 / 3 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact wgt_le γ i
      _ = ((s.filter (fun i => |γ i| ≤ 14)).card : ℝ) * (4 / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Mt 14 + (0.31 * Real.log 14 + 1.6))) * (4 / 3) := by
          gcongr
          exact hHead 14 (le_refl 14) s
      _ ≤ 10 := by
          have hMt := Mt_eq_x9m4 (by norm_num : (0 : ℝ) < 14)
          have hlog := log14_le_27_x9m4
          have hc := c_lower
          have hpi := Real.pi_lt_d2
          have hnum : Real.log 14 - Real.log (2 * Real.pi) - 1 ≤ -0.1 := by
            linarith
          have hL : 14 * (Real.log 14 - Real.log (2 * Real.pi) - 1) /
              (2 * Real.pi) ≤ -1.4 / 6.3 := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : 14 * (Real.log 14 - Real.log (2 * Real.pi) - 1) ≤ -1.4 := by
              nlinarith
            have hpi2 : 2 * Real.pi ≤ 6.3 := by linarith
            have h2 : (-1.4 / 6.3 : ℝ) * (2 * Real.pi) ≥ -1.4 := by
              have hp0 : 0 < Real.pi := Real.pi_pos
              have hratio : 0 ≤ (2 * Real.pi) / 6.3 := by positivity
              have hratio_le : (2 * Real.pi) / 6.3 ≤ 1 := by
                rw [div_le_one (by norm_num)]; linarith
              have e : (-1.4 / 6.3 : ℝ) * (2 * Real.pi) =
                  -1.4 * ((2 * Real.pi) / 6.3) := by ring
              rw [e]
              nlinarith [hratio_le]
            linarith
          rw [hMt]
          nlinarith [hL, hlog]
  have htail1 : ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ 14), wgt γ i ≤ 1 := by
    calc ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ 14), wgt γ i
        ≤ ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ 14), 1 / γ i ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hnot : ¬ |γ i| ≤ 14 := (Finset.mem_filter.mp hi).2
          have hne : γ i ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hnot
            norm_num at hnot
          exact wgt_le_inv_sq γ hne
      _ ≤ (Real.log 14 - Real.log (2 * Real.pi) + 1) / (Real.pi * 14) +
          (1.24 * Real.log 14 + 6.71) / 14 ^ 2 := htail
      _ ≤ 1 := by
          have hlog := log14_le_27_x9m4
          have hc := c_lower
          have h1 : (Real.log 14 - Real.log (2 * Real.pi) + 1) / (Real.pi * 14) ≤ 0.2 := by
            rw [div_le_iff₀ (by positivity)]
            have hnum : Real.log 14 - Real.log (2 * Real.pi) + 1 ≤ 2 := by linarith
            have hpige : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
            nlinarith [hpige]
          have h2 : (1.24 * Real.log 14 + 6.71) / 14 ^ 2 ≤ 0.8 := by
            rw [div_le_iff₀ (by norm_num)]
            nlinarith [hlog]
          linarith
  linarith

private lemma norm_rhoF_ge_x9m4 (g : ℝ) : |g| ≤ ‖rhoF g‖ := by
  have := Complex.abs_im_le_norm (rhoF g); simpa [rhoF] using this

private lemma norm_rhoF_pos_x9m4 (g : ℝ) : 0 < ‖rhoF g‖ :=
  norm_pos_iff.mpr (rhoF_ne g)

private lemma first_diff_small_x9m4 (g : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ‖fz (rhoF g) (x + h) - fz (rhoF g) x‖ ≤ h * ((x + h) ^ (1 / 2 : ℝ) / ‖rhoF g‖) := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := fz (rhoF g))
    (a := x) (b := x + h) (C := (x + h) ^ (1 / 2 : ℝ) / ‖rhoF g‖)
    (fun v hv => (hasDerivAt_fz g (by linarith [hv.1])).hasDerivWithinAt)
    (fun v hv => by
      have hv0 : 0 < v := by linarith [hv.1]
      unfold f1
      rw [norm_div]
      apply div_le_div_of_nonneg_right _ (norm_rhoF_pos_x9m4 g).le
      have e : (v : ℂ) ^ rhoF g = (v : ℂ) ^ (rhoF g + (0 : ℂ)) := by rw [add_zero]
      rw [e, norm_cpow_rhoF hv0]
      simp only [Complex.zero_re, add_zero]
      exact Real.rpow_le_rpow hv0.le hv.2.le (by norm_num))
    (x + h) ⟨by linarith, le_rfl⟩
  calc _ ≤ (x + h) ^ (1 / 2 : ℝ) / ‖rhoF g‖ * (x + h - x) := hm
    _ = _ := by ring

private lemma first_diff_large_x9m4 (g : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ‖fz (rhoF g) (x + h) - fz (rhoF g) x‖ ≤
      2 * (x + h) ^ (3 / 2 : ℝ) / ‖rhoF g * (rhoF g + 1)‖ := by
  have hn : 0 < ‖rhoF g * (rhoF g + 1)‖ := lt_of_lt_of_le (by norm_num) (norm_rho_mul_ge' g)
  have a := norm_fz_le g (by linarith : 0 < x + h) le_rfl
  have b := norm_fz_le g hx (by linarith : x ≤ x + h)
  rw [le_div_iff₀ hn]
  calc ‖fz (rhoF g) (x + h) - fz (rhoF g) x‖ * ‖rhoF g * (rhoF g + 1)‖
      ≤ (‖fz (rhoF g) (x + h)‖ + ‖fz (rhoF g) x‖) * ‖rhoF g * (rhoF g + 1)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 2 * (x + h) ^ (3 / 2 : ℝ) := by nlinarith

private lemma summable_fz_R_x9m4 {ι : Type*} {γ : ι → ℝ}
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ι,
      ((s.filter (fun i => |γ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ι,
      ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    {y : ℝ} (hy : 0 < y) :
    Summable (fun i => fz (rhoF (γ i)) y) :=
  Summable.of_norm_bounded ((summable_wgt_R_x9m4 hHead hWin).mul_left (y ^ (3 / 2 : ℝ)))
    (fun i => norm_fz_le' (γ i) hy)

private lemma zdiff_R_x9m4 {ι : Type*} {γ : ι → ℝ}
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ι,
      ((s.filter (fun i => |γ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ι,
      ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    (h14 : ∀ i, 14 ≤ |γ i|)
    {x h T : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hT : 14 ≤ T) :
    ‖(∑' i, fz (rhoF (γ i)) (x + h)) - ∑' i, fz (rhoF (γ i)) x‖ ≤
      h * (x + h) ^ (1 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) +
      2 * (x + h) ^ (3 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) := by
  have hxh : 0 < x + h := by linarith
  set D : ι → ℂ := fun i => fz (rhoF (γ i)) (x + h) - fz (rhoF (γ i)) x
  have sa := summable_fz_R_x9m4 hHead hWin hxh
  have sb := summable_fz_R_x9m4 hHead hWin hx
  have eD : (∑' i, fz (rhoF (γ i)) (x + h)) - ∑' i, fz (rhoF (γ i)) x = ∑' i, D i :=
    (sa.tsum_sub sb).symm
  rw [eD]
  set B := 2 * (x + h) ^ (3 / 2 : ℝ)
  have hB : 0 ≤ B := by positivity
  set a := h * (x + h) ^ (1 / 2 : ℝ)
  have ha : 0 ≤ a := by positivity
  have hne : ∀ i, γ i ≠ 0 := fun i h0 => by
    have := h14 i; rw [h0, abs_zero] at this; linarith
  have hDn : ∀ i, ‖D i‖ ≤ B * wgt γ i := fun i => by
    have := first_diff_large_x9m4 (γ i) hx hh
    unfold wgt; rw [mul_one_div]; exact this
  have hsumN : Summable (fun i => ‖D i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hDn
      ((summable_wgt_R_x9m4 hHead hWin).mul_left B)
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖D i‖ ≤
      a * ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) +
        B * ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) := by
    intro s
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => |γ i| ≤ T)]
    have h1 : ∑ i ∈ s.filter (fun i => |γ i| ≤ T), ‖D i‖ ≤
        a * ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) := by
      calc _ ≤ ∑ i ∈ s.filter (fun i => |γ i| ≤ T), a * (1 / |γ i|) := by
            apply Finset.sum_le_sum
            intro i _
            have h0 : 0 < |γ i| := abs_pos.mpr (hne i)
            have := first_diff_small_x9m4 (γ i) hx hh
            refine this.trans ?_
            rw [← mul_div_assoc, mul_one_div]
            exact div_le_div_of_nonneg_left ha h0 (norm_rhoF_ge_x9m4 _)
        _ = a * ∑ i ∈ s.filter (fun i => |γ i| ≤ T), 1 / |γ i| := by rw [Finset.mul_sum]
        _ ≤ a * _ := by
            gcongr
            exact head_inv_R_x9m4 hHead h14 hT s
    have h2 : ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ T), ‖D i‖ ≤
        B * ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) := by
      calc _ ≤ ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ T), B * (1 / γ i ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact (hDn i).trans (mul_le_mul_of_nonneg_left (wgt_le_inv_sq γ (hne i)) hB)
        _ = B * ∑ i ∈ s.filter (fun i => ¬ |γ i| ≤ T), 1 / γ i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ B * _ := by
            gcongr
            exact tail_inv_sq_R_x9m4 hWin hT s
    linarith
  calc ‖∑' i, D i‖ ≤ ∑' i, ‖D i‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ _ := hsumN.tsum_le_of_sum_le hfin


private lemma psi1_split_x9m4 {y : ℝ} (hy : 1 < y) :
    |psi1 y - (y ^ 2 / 2 - y * Real.log (2 * Real.pi) - Zreal y)| ≤ 2.393 := by
  rw [psi1_formula hy]
  have := error_bound hy
  have e : y ^ 2 / 2 - y * Real.log (2 * Real.pi) - Zreal y +
      (deriv riemannZeta (-1) / riemannZeta (-1)).re -
      y * ∑' n, tb y n - (y ^ 2 / 2 - y * Real.log (2 * Real.pi) - Zreal y) =
      (deriv riemannZeta (-1) / riemannZeta (-1)).re - y * ∑' n, tb y n := by ring
  rw [e]; exact this

private lemma psi1_diff_bounds_x9m4 {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    h * psiF x ≤ psi1 (x + h) - psi1 x ∧ psi1 (x + h) - psi1 x ≤ h * psiF (x + h) := by
  set M := ⌊x + h⌋₊ with hM
  have hxM : ⌊x⌋₊ ≤ M := Nat.floor_le_floor (by linarith)
  have e1 := psi1_ext (show 0 ≤ x + h by linarith) (le_refl M)
  have e0 := psi1_ext hx hxM
  have hdiff : psi1 (x + h) - psi1 x =
      ∑ n ∈ Finset.Iic M, (max (x + h - n) 0 - max (x - n) 0) * Λ n := by
    rw [← e1, ← e0, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => by ring
  have hΛ : ∀ n : ℕ, 0 ≤ Λ n := fun n => ArithmeticFunction.vonMangoldt_nonneg
  constructor
  · rw [hdiff]
    have hsub : Finset.Iic ⌊x⌋₊ ⊆ Finset.Iic M := by
      intro n hn
      simp only [Finset.mem_Iic] at hn ⊢
      omega
    have hpsi : h * psiF x = ∑ n ∈ Finset.Iic ⌊x⌋₊,
        (max (x + h - n) 0 - max (x - n) 0) * Λ n := by
      unfold psiF
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Iic] at hn
      have hn' : (n : ℝ) ≤ x := by
        have : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
        exact this.trans (Nat.floor_le hx)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [hpsi]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    apply mul_nonneg _ (hΛ n)
    have : max (x - n) 0 ≤ max (x + h - n) 0 := max_le_max (by linarith) le_rfl
    linarith
  · rw [hdiff]
    unfold psiF
    rw [← hM, mul_sum]
    refine sum_le_sum fun n _ => ?_
    apply mul_le_mul_of_nonneg_right _ (hΛ n)
    rcases le_total (x - n) 0 with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (x + h - n) 0 with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith

private lemma zreal_diff_R_x9m4 (hRH : RiemannHypothesis)
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ZIdx,
      ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ZIdx,
      ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    (h14 : ∀ i, 14 ≤ |gZ i|)
    {y h T : ℝ} (hy : 0 < y) (hh : 0 ≤ h) (hT : 14 ≤ T) :
    |Zreal (y + h) - Zreal y| ≤
      h * (y + h) ^ (1 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) +
      2 * (y + h) ^ (3 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) := by
  rw [← Zr_eq_Zreal hRH (by linarith), ← Zr_eq_Zreal hRH hy]
  unfold LeanLab.Dudek2014.SigmaT.Zr
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (zdiff_R_x9m4 hHead hWin h14 hy hh hT)

private theorem psi_upper_R_x9m4 (hRH : RiemannHypothesis)
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ZIdx,
      ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ZIdx,
      ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    (h14 : ∀ i, 14 ≤ |gZ i|)
    {x h T : ℝ} (hx : 1 < x) (hh : 0 < h) (hT : 14 ≤ T) :
    psiF x ≤ x + h / 2 - Real.log (2 * Real.pi) + 4.786 / h +
      (x + h) ^ (1 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) +
      2 * (x + h) ^ (3 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) / h := by
  set S1 : ℝ := (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35 with hS1
  set S2 : ℝ := (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
    (1.24 * Real.log T + 6.71) / T ^ 2 with hS2
  obtain ⟨u1, -⟩ := psi1_diff_bounds_x9m4 (by linarith : (0 : ℝ) ≤ x) hh
  have a1 := abs_le.1 (psi1_split_x9m4 (by linarith : 1 < x + h))
  have a0 := abs_le.1 (psi1_split_x9m4 hx)
  have z := abs_le.1 (zreal_diff_R_x9m4 hRH hHead hWin h14 (by linarith : (0 : ℝ) < x) hh.le hT)
  rw [← hS1, ← hS2] at z
  have key : h * psiF x ≤ h * (x + h / 2 - Real.log (2 * Real.pi) + 4.786 / h +
      (x + h) ^ (1 / 2 : ℝ) * S1 + 2 * (x + h) ^ (3 / 2 : ℝ) * S2 / h) := by
    have e : h * (x + h / 2 - Real.log (2 * Real.pi) + 4.786 / h +
        (x + h) ^ (1 / 2 : ℝ) * S1 + 2 * (x + h) ^ (3 / 2 : ℝ) * S2 / h) =
        x * h + h ^ 2 / 2 - h * Real.log (2 * Real.pi) + 4.786 +
        (h * (x + h) ^ (1 / 2 : ℝ) * S1 + 2 * (x + h) ^ (3 / 2 : ℝ) * S2) := by
      field_simp; ring
    rw [e]
    have e2 : (x + h) ^ 2 / 2 - (x + h) * Real.log (2 * Real.pi) =
        x ^ 2 / 2 - x * Real.log (2 * Real.pi) +
          (x * h + h ^ 2 / 2 - h * Real.log (2 * Real.pi)) := by ring
    linarith
  exact le_of_mul_le_mul_left key hh

private theorem psi_lower_R_x9m4 (hRH : RiemannHypothesis)
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ZIdx,
      ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ZIdx,
      ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    (h14 : ∀ i, 14 ≤ |gZ i|)
    {x h T : ℝ} (hx : 1 < x - h) (hh : 0 < h) (hT : 14 ≤ T) :
    x - h / 2 - Real.log (2 * Real.pi) - 4.786 / h -
      x ^ (1 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35) -
      2 * x ^ (3 / 2 : ℝ) *
        ((Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
          (1.24 * Real.log T + 6.71) / T ^ 2) / h ≤ psiF x := by
  set S1 : ℝ := (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35 with hS1
  set S2 : ℝ := (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
    (1.24 * Real.log T + 6.71) / T ^ 2 with hS2
  obtain ⟨-, u2⟩ := psi1_diff_bounds_x9m4 (by linarith : (0 : ℝ) ≤ x - h) hh
  rw [sub_add_cancel] at u2
  have a1 := abs_le.1 (psi1_split_x9m4 (by linarith : 1 < x))
  have a0 := abs_le.1 (psi1_split_x9m4 hx)
  have z := abs_le.1 (zreal_diff_R_x9m4 hRH hHead hWin h14
    (by linarith : (0 : ℝ) < x - h) hh.le hT)
  rw [sub_add_cancel] at z
  rw [← hS1, ← hS2] at z
  have key : h * (x - h / 2 - Real.log (2 * Real.pi) - 4.786 / h -
      x ^ (1 / 2 : ℝ) * S1 - 2 * x ^ (3 / 2 : ℝ) * S2 / h) ≤ h * psiF x := by
    have e : h * (x - h / 2 - Real.log (2 * Real.pi) - 4.786 / h -
        x ^ (1 / 2 : ℝ) * S1 - 2 * x ^ (3 / 2 : ℝ) * S2 / h) =
        x * h - h ^ 2 / 2 - h * Real.log (2 * Real.pi) - 4.786 -
        (h * x ^ (1 / 2 : ℝ) * S1 + 2 * x ^ (3 / 2 : ℝ) * S2) := by
      field_simp; ring
    rw [e]
    have e2 : (x - h) ^ 2 / 2 - (x - h) * Real.log (2 * Real.pi) =
        x ^ 2 / 2 - x * Real.log (2 * Real.pi) -
          (x * h - h ^ 2 / 2 - h * Real.log (2 * Real.pi)) := by ring
    linarith
  exact le_of_mul_le_mul_left key hh


private lemma log_le_mul_rpow_neg_exp_x9m4 {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    Real.log t ≤ t ^ a / (a * Real.exp 1) := by
  let w := a * Real.log t
  have hw : w ≤ Real.exp (w - 1) := by
    by_cases hw0 : w ≤ 0
    · exact hw0.trans (le_of_lt (Real.exp_pos _))
    · have hwpos : 0 < w := lt_of_not_ge hw0
      have hlog := Real.log_le_sub_one_of_pos hwpos
      have h2 := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hwpos] at h2
  have hew : Real.exp w = t ^ a := by
    dsimp only [w]
    rw [Real.rpow_def_of_pos ht a]
    congr 1
    ring
  have hfin : a * Real.log t ≤ t ^ a / Real.exp 1 := by
    have : Real.exp (w - 1) = Real.exp w / Real.exp 1 := Real.exp_sub w 1
    rw [this, hew] at hw
    simpa [w] using hw
  have hpos : 0 < a * Real.exp 1 := by positivity
  rw [le_div_iff₀ hpos]
  have h2 := mul_le_mul_of_nonneg_right hfin (Real.exp_pos 1).le
  have h3 : (t ^ a / Real.exp 1) * Real.exp 1 = t ^ a :=
    div_mul_cancel₀ _ (Real.exp_pos 1).ne'
  rw [h3] at h2
  have e : a * Real.log t * Real.exp 1 = Real.log t * (a * Real.exp 1) := by ring
  rwa [e] at h2

private lemma log16_bounds_x9m4 : (2.77 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ 2.78 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have he2 : Real.exp (2.77 : ℝ) = Real.exp 1 ^ 2 * Real.exp (77 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_bound' (x := (77 / 100 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    rw [he2]
    have h3 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by gcongr
    have hprod := mul_le_mul h3 h2 (by positivity) (by norm_num)
    norm_num at hprod
    have heexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heexp2] at hprod
    linarith [hprod]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have he2 : Real.exp (2.78 : ℝ) = Real.exp 1 ^ 2 * Real.exp (39 / 50 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 50) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    rw [he2]
    have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
    have hprod := mul_le_mul h3 h2 (by positivity) (by positivity)
    norm_num at hprod
    have heexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heexp2] at hprod
    linarith [hprod]

private lemma facts16_x9m4 {x : ℝ} (hx : Real.exp 16 ≤ x) :
    2980 ≤ Real.sqrt x ∧ 16 ≤ Real.log x ∧ Real.log x ^ 2 ≤ Real.sqrt x / 10 ∧
      Real.log x ^ 3 ≤ 1.5 * Real.sqrt x ∧ 2.77 ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log x / 5 ∧ Real.sqrt x * Real.sqrt x = x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hL16 : 16 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 16) hx
    rwa [Real.log_exp] at h
  have hs2980 : 2980 ≤ Real.sqrt x := by
    have h8ge : (2980 : ℝ) ≤ Real.exp 8 := by
      have h1 := Real.exp_one_gt_d9
      have e : Real.exp 8 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have h2 : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := by gcongr
      have h3 : (2980 : ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
      linarith
    have hsqe : Real.exp 16 = Real.exp 8 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h8le : Real.exp 8 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Real.exp_pos 8).le hx0.le, ← hsqe]
      exact hx
    linarith
  have hLsq : Real.log x ^ 2 ≤ Real.sqrt x / 10 := by
    by_cases hmid : x ≤ Real.exp (16.5 : ℝ)
    · have hLle : Real.log x ≤ 16.5 := by
        have := Real.log_le_log hx0 hmid
        rwa [Real.log_exp] at this
      have hL0 : 0 ≤ Real.log x := by linarith
      have hsqL : Real.log x ^ 2 ≤ 16.5 ^ 2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ (16.5 : ℝ) - Real.log x)
          (by linarith : 0 ≤ (16.5 : ℝ) + Real.log x)]
      have h165 : (16.5 : ℝ) ^ 2 = 272.25 := by norm_num
      nlinarith [hsqL, h165, hs2980]
    · have hxge : Real.exp (16.5 : ℝ) ≤ x := le_of_not_ge hmid
      have hsharp := log_le_mul_rpow_neg_exp_x9m4 hx0 (by norm_num : (0 : ℝ) < 1 / 10)
      have hL0 : 0 ≤ Real.log x := by linarith
      have hsq : Real.log x ^ 2 ≤
          (x ^ (1 / 10 : ℝ) / ((1 / 10) * Real.exp 1)) ^ 2 :=
        pow_le_pow_left₀ hL0 hsharp 2
      have hp : (x ^ (1 / 10 : ℝ) / ((1 / 10) * Real.exp 1)) ^ 2 =
          100 * x ^ (1 / 5 : ℝ) / (Real.exp 1) ^ 2 := by
        have hpow : (x ^ (1 / 10 : ℝ)) ^ 2 = x ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        rw [div_pow, hpow]
        field_simp
        ring
      rw [hp] at hsq
      have hsqx : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      rw [hsqx]
      have hmidle : 100 * x ^ (1 / 5 : ℝ) / (Real.exp 1) ^ 2 ≤
          x ^ (1 / 2 : ℝ) / 10 := by
        have hx310 : Real.exp (99 / 20 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
          have h := Real.rpow_le_rpow (Real.exp_pos (16.5 : ℝ)).le hxge
            (by norm_num : (0 : ℝ) ≤ 3 / 10)
          have he : (Real.exp (16.5 : ℝ)) ^ (3 / 10 : ℝ) = Real.exp (99 / 20 : ℝ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1
            norm_num
          rwa [he] at h
        have hcore : (1000 : ℝ) ≤ (Real.exp 1) ^ 2 * x ^ (3 / 10 : ℝ) := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) 5
          norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
          have he1 := Real.exp_one_gt_d9
          have hexp : (1000 : ℝ) ≤ (Real.exp 1) ^ 2 * Real.exp (99 / 20 : ℝ) := by
            have hprod : (Real.exp 1) ^ 2 * Real.exp (99 / 20 : ℝ) =
                Real.exp (139 / 20 : ℝ) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
            rw [hprod]
            have h3 : Real.exp (139 / 20 : ℝ) =
                Real.exp 1 ^ 6 * Real.exp (19 / 20 : ℝ) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
            rw [h3]
            have h4 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := by gcongr
            have hprod2 := mul_le_mul h4 hsum (by positivity) (by positivity)
            norm_num at hprod2
            have heexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
            rw [heexp6] at hprod2
            linarith [hprod2]
          have hmul := mul_le_mul_of_nonneg_left hx310 (sq_nonneg (Real.exp 1))
          linarith
        have hxpowpos : 0 < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hx0 _
        have h13 : x ^ (1 / 2 : ℝ) = x ^ (1 / 5 : ℝ) * x ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        rw [h13]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hcore hxpowpos.le
        nlinarith [hmul]
      exact hsq.trans hmidle
  have hLcub : Real.log x ^ 3 ≤ 1.5 * Real.sqrt x := by
    by_cases hmid : x ≤ Real.exp (16.4 : ℝ)
    · have hLle : Real.log x ≤ 16.4 := by
        have := Real.log_le_log hx0 hmid
        rwa [Real.log_exp] at this
      have hL0 : 0 ≤ Real.log x := by linarith
      have hsqL : Real.log x ^ 2 ≤ 16.4 ^ 2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ (16.4 : ℝ) - Real.log x)
          (by linarith : 0 ≤ (16.4 : ℝ) + Real.log x)]
      have hcube : Real.log x ^ 3 ≤ 16.4 ^ 3 := by
        calc Real.log x ^ 3 = Real.log x * Real.log x ^ 2 := by ring
          _ ≤ 16.4 * 16.4 ^ 2 := mul_le_mul hLle hsqL (sq_nonneg _) (by norm_num)
          _ = 16.4 ^ 3 := by ring
      have h164 : (16.4 : ℝ) ^ 3 = 4410.944 := by norm_num
      nlinarith [hcube, h164, hs2980]
    · have hxge : Real.exp (16.4 : ℝ) ≤ x := le_of_not_ge hmid
      have hsharp := log_le_mul_rpow_neg_exp_x9m4 hx0 (by norm_num : (0 : ℝ) < 1 / 12)
      have hL0 : 0 ≤ Real.log x := by linarith
      have hcube : Real.log x ^ 3 ≤
          (x ^ (1 / 12 : ℝ) / ((1 / 12) * Real.exp 1)) ^ 3 :=
        pow_le_pow_left₀ hL0 hsharp 3
      have hp : (x ^ (1 / 12 : ℝ) / ((1 / 12) * Real.exp 1)) ^ 3 =
          1728 * x ^ (1 / 4 : ℝ) / (Real.exp 1) ^ 3 := by
        have hpow : (x ^ (1 / 12 : ℝ)) ^ 3 = x ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        rw [div_pow, hpow]
        field_simp
        ring
      rw [hp] at hcube
      have hsqx : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      rw [hsqx]
      have hmidle : 1728 * x ^ (1 / 4 : ℝ) / (Real.exp 1) ^ 3 ≤
          1.5 * x ^ (1 / 2 : ℝ) := by
        have hxq : Real.exp (41 / 10 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (Real.exp_pos (16.4 : ℝ)).le hxge
            (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have he : (Real.exp (16.4 : ℝ)) ^ (1 / 4 : ℝ) = Real.exp (41 / 10 : ℝ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1
            norm_num
          rwa [he] at h
        have hexp410 : (60 : ℝ) ≤ Real.exp (41 / 10 : ℝ) := by
          have e : Real.exp (41 / 10 : ℝ) =
              Real.exp 1 ^ 4 * Real.exp (1 / 10 : ℝ) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
          have h1 := Real.exp_one_gt_d9
          have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [e]
          have h3 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr
          have hprod := mul_le_mul h3 hq (by norm_num) (by positivity)
          norm_num at hprod
          have heexp4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [heexp4] at hprod
          linarith [hprod]
        have hexp3 : (19.2 : ℝ) ≤ (Real.exp 1) ^ 3 := by
          have h1 := Real.exp_one_gt_d9
          have h3 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
          have h4 : (19.2 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
          linarith
        have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
        have hcore : (1152 : ℝ) ≤ (Real.exp 1) ^ 3 * x ^ (1 / 4 : ℝ) := by
          have h2 : (60 : ℝ) ≤ x ^ (1 / 4 : ℝ) := hexp410.trans hxq
          have hprod := mul_le_mul hexp3 h2 (by norm_num) (by positivity)
          norm_num at hprod
          have heexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [heexp3] at hprod
          linarith [hprod]
        have hquarter : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        rw [hquarter]
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hcore hqpos.le
        nlinarith [hmul, hqpos]
      exact hcube.trans hmidle
  have hlogL_ge : 2.77 ≤ Real.log (Real.log x) := by
    have hlog_mono : Real.log 16 ≤ Real.log (Real.log x) :=
      Real.log_le_log (by norm_num) hL16
    exact log16_bounds_x9m4.1.trans hlog_mono
  have hlogL_le : Real.log (Real.log x) ≤ Real.log x / 5 := by
    have h16b := log16_bounds_x9m4
    have hLpos : 0 < Real.log x := by linarith
    have hmul := Real.log_mul (show (16 : ℝ) ≠ 0 by norm_num)
      (show Real.log x / 16 ≠ 0 by positivity)
    have h16eq : (16 : ℝ) * (Real.log x / 16) = Real.log x := by field_simp
    rw [h16eq] at hmul
    have hlog := Real.log_le_sub_one_of_pos (div_pos hLpos (by norm_num : (0 : ℝ) < 16))
    linarith [hmul, hlog, h16b.2, hL16]
  exact ⟨hs2980, hL16, hLsq, hLcub, hlogL_ge, hlogL_le, hsx⟩


private lemma params16_x9m4 {x : ℝ} (hx : Real.exp 16 ≤ x) :
    let s := Real.sqrt x
    let L := Real.log x
    14 ≤ 2 * Real.pi * s / L ∧ 0 < s * L / Real.pi ∧ 1 < x - s * L / Real.pi ∧ 1 < x ∧
      Real.log (2 * Real.pi * s / L) =
        Real.log (2 * Real.pi) + L / 2 - Real.log L ∧
      (x + s * L / Real.pi) ^ (1 / 2 : ℝ) ≤ s + L / (2 * Real.pi) ∧
      x ^ (1 / 2 : ℝ) = s ∧
      (x + s * L / Real.pi) / (s * L / Real.pi) = (Real.pi * s + L) / L := by
  obtain ⟨hs2980, hL16, hLsq, hLcub, hlogL_ge, hlogL_le, hsx⟩ := facts16_x9m4 hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hL0 : 0 < Real.log x := by linarith
  have hsx' : Real.sqrt x ^ 2 = x := by rw [sq, hsx]
  have hx17 : (17 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (16 : ℝ)
    linarith
  have hLs : Real.log x ≤ Real.sqrt x / 160 := by
    have h1 : Real.log x ≤ Real.log x ^ 2 / 16 := by
      have hL0' : 0 ≤ Real.log x := by linarith
      nlinarith
    have h2 : Real.log x ^ 2 / 16 ≤ (Real.sqrt x / 10) / 16 :=
      div_le_div_of_nonneg_right hLsq (by norm_num)
    linarith
  dsimp only
  constructor
  · rw [le_div_iff₀ hL0]
    have hpige : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
    nlinarith [hs2980, hs0]
  constructor
  · positivity
  constructor
  · have hbound : Real.sqrt x * Real.log x / Real.pi ≤ x / 2 := by
      have h1 : Real.sqrt x * Real.log x ≤ Real.sqrt x * (Real.sqrt x / 160) :=
        mul_le_mul_of_nonneg_left hLs hs0.le
      have h2 : Real.sqrt x * (Real.sqrt x / 160) = x / 160 := by
        rw [← mul_div_assoc, hsx]
      have hpi : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
      have h3 : Real.sqrt x * Real.log x / Real.pi ≤ Real.sqrt x * Real.log x / 3.14 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi
      have h4 : (x / 160) / 3.14 ≤ x / 2 := by
        rw [div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [hx0]
      have h5 : Real.sqrt x * Real.log x / 3.14 ≤ (x / 160) / 3.14 :=
        div_le_div_of_nonneg_right (h1.trans h2.le) (by norm_num)
      linarith [h3, h4, h5]
    linarith
  constructor
  · linarith
  constructor
  · rw [Real.log_div (by positivity) hL0.ne', Real.log_mul (by positivity) hs0.ne']
    have hlogs : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt hx0.le]
    rw [hlogs]
  constructor
  · have hKpos : 0 < Real.sqrt x + Real.log x / (2 * Real.pi) := by positivity
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_le_left hKpos.le]
    have e : (Real.sqrt x + Real.log x / (2 * Real.pi)) ^ 2 =
        x + Real.sqrt x * Real.log x / Real.pi + (Real.log x / (2 * Real.pi)) ^ 2 := by
      have hsq : Real.sqrt x * Real.sqrt x = x := hsx
      have hterm : 2 * (Real.sqrt x * (Real.log x / (2 * Real.pi))) =
          Real.sqrt x * Real.log x / Real.pi := by
        field_simp [Real.pi_ne_zero]
      calc (Real.sqrt x + Real.log x / (2 * Real.pi)) ^ 2
          = Real.sqrt x * Real.sqrt x +
              2 * (Real.sqrt x * (Real.log x / (2 * Real.pi))) +
              (Real.log x / (2 * Real.pi)) ^ 2 := by ring
        _ = x + 2 * (Real.sqrt x * (Real.log x / (2 * Real.pi))) +
              (Real.log x / (2 * Real.pi)) ^ 2 := by rw [hsq]
        _ = x + Real.sqrt x * Real.log x / Real.pi +
              (Real.log x / (2 * Real.pi)) ^ 2 := by rw [hterm]
    rw [e]
    have : 0 ≤ (Real.log x / (2 * Real.pi)) ^ 2 := sq_nonneg _
    linarith
  constructor
  · rw [Real.sqrt_eq_rpow]
  · rw [← hsx]
    have hsqrtx : Real.sqrt (Real.sqrt x * Real.sqrt x) = Real.sqrt x := by
      rw [← sq, Real.sqrt_sq hs0.le]
    rw [hsqrtx]
    field_simp [hL0.ne', hs0.ne', Real.pi_ne_zero]


set_option maxHeartbeats 4000000 in
private lemma core611_x9m4 {s L l c p E : ℝ} (hs : 2980 ≤ s) (hL : 16 ≤ L)
    (hL2 : L ^ 2 ≤ s / 10) (hL3 : L ^ 3 ≤ 1.5 * s) (hl : 2.77 ≤ l)
    (hlL : l ≤ L / 5) (hc1 : 1.8 ≤ c) (hc2 : c ≤ 1.84)
    (hp1 : 3.14 ≤ p) (hp2 : p ≤ 3.15) (hE0 : 0 ≤ E) (hE : E ≤ 1.84) :
    s * L / (2 * p) + E + 4.786 / (s * L / p) +
      (s + L / (2 * p)) * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) +
      2 * (s + L / (2 * p)) * (p * s + L) / L *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) ≤
    s * L * (L - 1) / (8 * p) - s / 4 := by
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < p := by linarith
  set D := L / 2 - l with hD
  set M := c + D with hM
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDle : D ≤ L / 2 - 2.77 := by rw [hD]; linarith
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hMle : M ≤ L / 2 - 0.93 := by rw [hM, hD]; linarith
  have hDhalf : D ≤ L / 2 := by linarith
  set S1v := D ^ 2 / (2 * p) + 0.35 with hS1v
  set u := L / (2 * p) with hu
  let T0 : ℝ := L * (300 * D + 124 * M * p + 671 * p + 300) / (200 * p ^ 2)
  let T1 : ℝ := L ^ 2 * (200 * D + 372 * M * p + 2013 * p + 200) / (400 * p ^ 3)
  let T2 : ℝ := L ^ 3 * (124 * M + 671) / (400 * p ^ 3)
  let Delta : ℝ := (5 * L ^ 2 - 25 * L - 20 * D ^ 2 - 40 * D - 24 * p - 40) / (40 * p)
  have hR : 4.786 / (s * L / p) ≤ 0.001 := by
    have hsp : 0 < s * L / p := by positivity
    rw [div_le_iff₀ hsp]
    have h1 : 2980 * 16 ≤ s * L := by nlinarith
    have e : 0.001 * (s * L / p) = (0.001 * (s * L)) / p := by field_simp
    rw [e, le_div_iff₀ hp0]
    nlinarith [h1, hp2]
  have huS1 : u * S1v ≤ 0.015 * s := by
    have hS1_le : S1v ≤ L ^ 2 / 18 + 0.35 := by
      dsimp only [S1v]
      have hD2 : D ^ 2 ≤ L ^ 2 / 4 := by nlinarith
      have hfrac : D ^ 2 / (2 * p) ≤ D ^ 2 / 6 := by
        apply div_le_div_of_nonneg_left (sq_nonneg D) (by norm_num) (by linarith)
      have hfrac2 : D ^ 2 / 6 ≤ (L ^ 2 / 4) / 6 :=
        div_le_div_of_nonneg_right hD2 (by norm_num)
      have h24 : (L ^ 2 / 4) / 6 = L ^ 2 / 24 := by ring
      have hle : L ^ 2 / 24 ≤ L ^ 2 / 18 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith [sq_nonneg L]
      linarith
    have hu_le : u ≤ L / 6 := by
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hp1]
    have hS1_nonneg : 0 ≤ S1v := by dsimp only [S1v]; positivity
    have hmul := mul_le_mul hu_le hS1_le hS1_nonneg (by linarith)
    have hexp : (L / 6) * (L ^ 2 / 18 + 0.35) = L ^ 3 / 108 + 0.35 * L / 6 := by ring
    rw [hexp] at hmul
    have hLle2 : L ≤ s / 160 := by
      have hL16' : 0 ≤ L - 16 := by linarith
      have hprod : 0 ≤ L * (L - 16) := mul_nonneg hL0.le hL16'
      nlinarith [hL2, hprod]
    nlinarith [hmul, hL3, hLle2]
  have hT0le : T0 ≤ 0.031 * s := by
    have hnum : 300 * D + 124 * M * p + 671 * p + 300 ≤ 345.3 * L + 3132.35 := by
      have hDp : 300 * D ≤ 300 * (L / 2) := by nlinarith [hDhalf]
      have hMp : M * p ≤ (L / 2 - 0.93) * 3.15 :=
        mul_le_mul hMle hp2 hp0.le (by linarith)
      have hMp2 : 124 * (M * p) ≤ 124 * ((L / 2 - 0.93) * 3.15) := by linarith [hMp]
      have h6 : 671 * p + 300 ≤ 671 * 3.15 + 300 := by linarith [hp2]
      have hlin : 300 * (L / 2) + 124 * ((L / 2 - 0.93) * 3.15) + (671 * 3.15 + 300) ≤
          345.3 * L + 3132.35 := by
        have e : 300 * (L / 2) + 124 * ((L / 2 - 0.93) * 3.15) + (671 * 3.15 + 300) =
            345.3 * L + 2050.392 := by ring
        rw [e]; linarith
      linarith [hDp, hMp2, h6, hlin]
    have hnum0 : 0 ≤ 345.3 * L + 3132.35 := by linarith
    have hnum0' : 0 ≤ 300 * D + 124 * M * p + 671 * p + 300 := by
      have h1 : 0 ≤ 300 * D := by positivity
      have h2 : 0 ≤ 124 * M * p := by positivity
      have h3 : 0 ≤ 671 * p := by positivity
      linarith
    have hfrac : (300 * D + 124 * M * p + 671 * p + 300) / (200 * p ^ 2) ≤
        (345.3 * L + 3132.35) / 1800 := by
      calc (300 * D + 124 * M * p + 671 * p + 300) / (200 * p ^ 2)
          ≤ (345.3 * L + 3132.35) / (200 * p ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (345.3 * L + 3132.35) / 1800 := by
            apply div_le_div_of_nonneg_left hnum0 (by norm_num)
            nlinarith [hp1]
    have hT0eq : T0 = L * ((300 * D + 124 * M * p + 671 * p + 300) / (200 * p ^ 2)) := by
      dsimp only [T0]; ring
    rw [hT0eq]
    have hmulL := mul_le_mul_of_nonneg_left hfrac hL0.le
    have hLle2 : L ≤ s / 160 := by
      have hL16' : 0 ≤ L - 16 := by linarith
      have hprod : 0 ≤ L * (L - 16) := mul_nonneg hL0.le hL16'
      nlinarith [hL2, hprod]
    have hx1 : 0 ≤ L := hL0.le
    have hquad : L * ((345.3 * L + 3132.35) / 1800) ≤ 0.2 * L ^ 2 + 1.75 * L := by
      have e : L * ((345.3 * L + 3132.35) / 1800) =
          (345.3 / 1800) * L ^ 2 + (3132.35 / 1800) * L := by ring
      rw [e]
      have c1 : (345.3 / 1800 : ℝ) ≤ 0.2 := by norm_num
      have c2 : (3132.35 / 1800 : ℝ) ≤ 1.75 := by norm_num
      nlinarith [sq_nonneg L, hL0]
    nlinarith [hmulL, hquad, hL2, hLle2]
  have hT1le : T1 / s ≤ 0.177 := by
    have hnum : 200 * D + 372 * M * p + 2013 * p + 200 ≤ 685.9 * L + 8697.062 := by
      have hDp : 200 * D ≤ 200 * (L / 2) := by nlinarith [hDhalf]
      have hMp : M * p ≤ (L / 2 - 0.93) * 3.15 :=
        mul_le_mul hMle hp2 hp0.le (by linarith)
      have hMp2 : 372 * (M * p) ≤ 372 * ((L / 2 - 0.93) * 3.15) := by nlinarith [hMp]
      have h6 : 2013 * p + 200 ≤ 2013 * 3.15 + 200 := by nlinarith [hp2]
      nlinarith [hDp, hMp2, h6]
    have hnum0 : 0 ≤ 685.9 * L + 8697.062 := by nlinarith
    have hnum0' : 0 ≤ 200 * D + 372 * M * p + 2013 * p + 200 := by
      nlinarith [hD0, mul_nonneg hM0 hp0.le]
    have hfrac : (200 * D + 372 * M * p + 2013 * p + 200) / (400 * p ^ 3) ≤
        (685.9 * L + 8697.062) / 10800 := by
      calc (200 * D + 372 * M * p + 2013 * p + 200) / (400 * p ^ 3)
          ≤ (685.9 * L + 8697.062) / (400 * p ^ 3) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (685.9 * L + 8697.062) / 10800 := by
            apply div_le_div_of_nonneg_left hnum0 (by norm_num)
            have : (27 : ℝ) ≤ p ^ 3 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) hp1 3
              norm_num at h
              linarith
            linarith
    have hT1eq : T1 = L ^ 2 * ((200 * D + 372 * M * p + 2013 * p + 200) / (400 * p ^ 3)) := by
      dsimp only [T1]; ring
    rw [hT1eq]
    have hmulL2 := mul_le_mul_of_nonneg_left hfrac (sq_nonneg L)
    have hquad : L ^ 2 * ((685.9 * L + 8697.062) / 10800) ≤
        0.064 * L ^ 3 + 0.806 * L ^ 2 := by
      have e : L ^ 2 * ((685.9 * L + 8697.062) / 10800) =
          (685.9 / 10800) * L ^ 3 + (8697.062 / 10800) * L ^ 2 := by ring
      rw [e]
      have c1 : (685.9 / 10800 : ℝ) ≤ 0.064 := by norm_num
      have c2 : (8697.062 / 10800 : ℝ) ≤ 0.806 := by norm_num
      nlinarith [sq_nonneg L, pow_pos hL0 2]
    have hT1s : L ^ 2 * ((685.9 * L + 8697.062) / 10800) ≤ 0.177 * s := by
      nlinarith [hquad, hL3, hL2]
    rw [div_le_iff₀ hs0]
    nlinarith [hmulL2, hquad, hL3, hL2]
  have hT2le : T2 / s ^ 2 ≤ 0.0001 := by
    have hLle2 : L ≤ s / 160 := by
      have hL16' : 0 ≤ L - 16 := by linarith
      have hprod : 0 ≤ L * (L - 16) := mul_nonneg hL0.le hL16'
      nlinarith [hL2, hprod]
    have hnum : 124 * M + 671 ≤ 0.7 * s := by
      have h1 : 124 * M ≤ 124 * (L / 2 - 0.93) := by nlinarith [hMle]
      have h2 : (899.16 : ℝ) ≤ 0.3018 * s := by nlinarith [hs]
      have : 124 * (L / 2 - 0.93) + 671 ≤ 0.7 * s := by nlinarith [hLle2, hs]
      linarith
    have hnum0 : 0 ≤ 124 * M + 671 := by nlinarith [hM0]
    have hfrac : (124 * M + 671) / (400 * p ^ 3) ≤ (0.7 * s) / 10800 := by
      calc (124 * M + 671) / (400 * p ^ 3)
          ≤ (0.7 * s) / (400 * p ^ 3) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (0.7 * s) / 10800 := by
            apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
            have : (27 : ℝ) ≤ p ^ 3 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) hp1 3
              norm_num at h
              linarith
            linarith
    have hT2eq : T2 = L ^ 3 * ((124 * M + 671) / (400 * p ^ 3)) := by
      dsimp only [T2]; ring
    rw [hT2eq]
    have hmul := mul_le_mul_of_nonneg_left hfrac (pow_pos hL0 3).le
    have hmul2 : L ^ 3 * ((0.7 * s) / 10800) ≤ (1.5 * s) * ((0.7 * s) / 10800) :=
      mul_le_mul_of_nonneg_right hL3 (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < s ^ 2)]
    nlinarith [hmul, hmul2]
  have hDelta : 0.064 * s ≤ s * Delta := by
    set X := L / 2 - 2.77 - D with hX
    have hX0 : 0 ≤ X := by rw [hX]; linarith
    have hXle : X ≤ L / 2 - 2.77 := by rw [hX]; linarith
    have hLX : L / 2 + 2.77 ≤ L - X := by rw [hX]; linarith
    have hposfactor : 0 ≤ 20 * (L - X) - 70.8 := by nlinarith [hLX, hL]
    have hnonnegterm : 0 ≤ X * (20 * (L - X) - 70.8) := mul_nonneg hX0 hposfactor
    have hbaseNL : 0 ≤ 10.4 * L - 26.56 * p - 82.658 := by nlinarith [hL, hp2]
    have hN : 0 ≤ 5 * L ^ 2 - 25 * L - 20 * D ^ 2 - 40 * D - 24 * p - 40 - 2.56 * p := by
      have hident : 5 * L ^ 2 - 25 * L - 20 * D ^ 2 - 40 * D - 24 * p - 40 - 2.56 * p =
          10.4 * L - 26.56 * p - 82.658 + X * (20 * (L - X) - 70.8) := by
        rw [hX]; field_simp; ring
      linarith
    have hfrac : 0.064 ≤ Delta := by
      dsimp only [Delta]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hN]
    have hmul := mul_le_mul_of_nonneg_right hfrac hs0.le
    simpa [mul_comm] using hmul
  have hmain : s * L * (L - 1) / (8 * p) - s / 4 -
      (s * L / (2 * p) + s * S1v + s * (D + 1) / p) = s * Delta := by
    dsimp only [S1v, Delta]
    rw [hD]
    field_simp
    ring
  have hFB : 2 * (s + u) * (p * s + L) / L *
      ((D + 1) * L / (2 * p ^ 2 * s) + (1.24 * M + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) =
      s * (D + 1) / p + T0 + T1 / s + T2 / s ^ 2 := by
    dsimp only [T0, T1, T2, u]
    field_simp
    ring
  have hKS1 : (s + u) * S1v = s * S1v + u * S1v := by ring
  have hLHS_eq : s * L / (2 * p) + E + 4.786 / (s * L / p) + (s + u) * S1v +
      2 * (s + u) * (p * s + L) / L *
        ((D + 1) * L / (2 * p ^ 2 * s) + (1.24 * M + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) =
      s * L / (2 * p) + s * S1v + s * (D + 1) / p +
        (E + 4.786 / (s * L / p) + u * S1v + T0 + T1 / s + T2 / s ^ 2) := by
    rw [hKS1, hFB]
    ring
  have hleftovers : E + 4.786 / (s * L / p) + u * S1v + T0 + T1 / s + T2 / s ^ 2 ≤
      s * Delta := by
    have hsum : E + 4.786 / (s * L / p) + u * S1v + T0 + T1 / s + T2 / s ^ 2 ≤
        1.84 + 0.001 + 0.015 * s + 0.031 * s + 0.177 + 0.0001 := by
      linarith only [hE, hR, huS1, hT0le, hT1le, hT2le]
    have hbudget : (1.84 + 0.001 + 0.015 * s + 0.031 * s + 0.177 + 0.0001 : ℝ) ≤ s * Delta := by
      nlinarith only [hDelta, hs]
    linarith only [hsum, hbudget]
  have hMrew : (1.24 * M + 6.71) = 1.24 * (c + L / 2 - l) + 6.71 := by rw [hM, hD]; ring
  have hgoal_eq : s * L / (2 * p) + E + 4.786 / (s * L / p) + (s + u) * S1v +
      2 * (s + u) * (p * s + L) / L *
        ((D + 1) * L / (2 * p ^ 2 * s) + (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) =
      s * L / (2 * p) + E + 4.786 / (s * L / p) + (s + u) * S1v +
      2 * (s + u) * (p * s + L) / L *
        ((D + 1) * L / (2 * p ^ 2 * s) + (1.24 * M + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := by
    rw [hMrew]
  rw [hgoal_eq, hLHS_eq]
  linarith only [hmain, hleftovers]


private lemma psiF_eq_psi_x9m4 (x : ℝ) : psiF x = Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  unfold psiF
  rfl

set_option maxHeartbeats 2000000 in
private theorem psi_bound_611_x9m4 (hRH : RiemannHypothesis)
    (hHead : ∀ T : ℝ, 14 ≤ T → ∀ s : Finset ZIdx,
      ((s.filter (fun i => |gZ i| ≤ T)).card : ℝ) ≤
        2 * (Mt T + (0.31 * Real.log T + 1.6)))
    (hWin : ∀ T t : ℝ, 14 ≤ T → T ≤ t → ∀ s : Finset ZIdx,
      ((s.filter (fun i => T < |gZ i| ∧ |gZ i| ≤ t)).card : ℝ) ≤
        2 * ((Mt t + (0.31 * Real.log t + 1.6)) -
          (Mt T - (0.31 * Real.log T + 1.6))))
    (h14 : ∀ i, 14 ≤ |gZ i|)
    {x : ℝ} (hx : Real.exp 16 ≤ x) :
    |Chebyshev.psi x - x| ≤
      Real.sqrt x * Real.log x * (Real.log x - 1) / (8 * Real.pi) - Real.sqrt x / 4 := by
  have hpx := params16_x9m4 hx
  dsimp only at hpx
  have hf := facts16_x9m4 hx
  set s := Real.sqrt x with hsdef
  set L := Real.log x with hLdef
  set l := Real.log L with hldef
  set p := Real.pi with hpdef
  set c := Real.log (2 * p) with hcdef
  set h := s * L / p with hhdef
  set T := 2 * p * s / L with hTdef
  obtain ⟨hs2980, hL16, hLsq, hLcub, hlogLge, hlogLle, hsx⟩ := hf
  obtain ⟨hT14, hspos0, hxminus, hx1, hlogT, hsqrt_le, hxpow, hratio⟩ := hpx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < p := by rw [hpdef]; exact Real.pi_pos
  have hh0 : 0 < h := hspos0
  have hc1 : (1.8 : ℝ) ≤ c := by
    rw [hcdef]
    simpa [hpdef] using c_lower
  have hc2 : c ≤ 1.84 := by
    rw [hcdef]
    simpa [hpdef] using log_two_pi_le_184_x9m4
  have hp1 : (3.14 : ℝ) ≤ p := by
    rw [hpdef]; exact Real.pi_gt_d2.le
  have hp2 : p ≤ 3.15 := by
    rw [hpdef]; exact Real.pi_lt_d2.le
  have hcval : Real.log (2 * Real.pi) = c := by
    rw [← hpdef, ← hcdef]
  have hDpos : 0 ≤ L / 2 - l := by linarith [hlogLle, hL16]
  have hS1val : (Real.log T - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) + 0.35 =
      (L / 2 - l) ^ 2 / (2 * p) + 0.35 := by
    rw [hlogT, hcval, hpdef]
    ring
  have hS2val : (Real.log T - Real.log (2 * Real.pi) + 1) / (Real.pi * T) +
      (1.24 * Real.log T + 6.71) / T ^ 2 =
      (L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
        (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2) := by
    rw [hlogT, hcval, hTdef, hpdef]
    field_simp
    ring
  have hcore : s * L / (2 * p) + c + 4.786 / (s * L / p) +
      (s + L / (2 * p)) * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) +
      2 * (s + L / (2 * p)) * (p * s + L) / L *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) ≤
      s * L * (L - 1) / (8 * p) - s / 4 :=
    core611_x9m4 hs2980 hL16 hLsq hLcub hlogLge hlogLle hc1 hc2 hp1 hp2
      (by linarith [hc1]) hc2
  rw [← hhdef] at hcore
  have hS2nonneg : 0 ≤ (L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
      (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2) := by
    have hMpos : 0 ≤ c + L / 2 - l := by linarith [hc1, hDpos]
    have hnum1 : 0 ≤ L / 2 - l + 1 := by linarith [hDpos]
    have hden1 : 0 < 2 * p ^ 2 * s := by positivity
    have hden2 : 0 < 4 * p ^ 2 * s ^ 2 := by positivity
    have h1 : 0 ≤ (L / 2 - l + 1) * L / (2 * p ^ 2 * s) :=
      div_nonneg (mul_nonneg hnum1 hL0.le) hden1.le
    have h2 : 0 ≤ (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2) :=
      div_nonneg (mul_nonneg (by linarith [hMpos, hc1]) (sq_nonneg L)) hden2.le
    linarith
  have hS1nonneg : 0 ≤ (L / 2 - l) ^ 2 / (2 * p) + 0.35 := by
    have hden : 0 < 2 * p := by positivity
    have h1 := div_nonneg (sq_nonneg (L / 2 - l)) hden.le
    linarith
  have hKnonneg : 0 ≤ s + L / (2 * p) := by positivity
  have hX3 : (x + h) ^ (3 / 2 : ℝ) ≤ (x + h) * (s + L / (2 * p)) := by
    have hbase : 0 ≤ x + h := by linarith [hx0, hh0]
    have e : (x + h) ^ (3 / 2 : ℝ) = (x + h) * (x + h) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hbase (by norm_num),
        Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_left hsqrt_le hbase
  have hxhh : x + h = h * ((p * s + L) / L) := by
    rw [← hsx, hhdef]
    field_simp
  have hX3div : 2 * (x + h) ^ (3 / 2 : ℝ) * ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
      (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) / h ≤
      2 * (s + L / (2 * p)) * (p * s + L) / L *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := by
    rw [div_le_iff₀ hh0]
    have hbig : (x + h) ^ (3 / 2 : ℝ) ≤ (x + h) * (s + L / (2 * p)) := hX3
    have hstep : 2 * (x + h) ^ (3 / 2 : ℝ) *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) ≤
        2 * ((x + h) * (s + L / (2 * p))) *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ hS2nonneg
      nlinarith [hbig]
    calc 2 * (x + h) ^ (3 / 2 : ℝ) *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2))
        ≤ 2 * ((x + h) * (s + L / (2 * p))) *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := hstep
      _ = (2 * (s + L / (2 * p)) * (p * s + L) / L *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2))) * h := by
            rw [hxhh]; field_simp
  have hub : psiF x - x ≤ s * L * (L - 1) / (8 * p) - s / 4 := by
    have hup := psi_upper_R_x9m4 hRH hHead hWin h14 (x := x) (h := h) (T := T)
      hx1 hh0 hT14
    rw [hS1val, hS2val, hcval] at hup
    have hstep1 : (x + h) ^ (1 / 2 : ℝ) * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) ≤
        (s + L / (2 * p)) * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) :=
      mul_le_mul_of_nonneg_right hsqrt_le hS1nonneg
    have hstep2 : 2 * (x + h) ^ (3 / 2 : ℝ) *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) / h ≤
        2 * (s + L / (2 * p)) * (p * s + L) / L *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := hX3div
    have hcnonneg : 0 ≤ c := by linarith [hc1]
    have hhalf : h / 2 = s * L / (2 * p) := by
      rw [hhdef]; ring
    linarith only [hup, hstep1, hstep2, hcore, hhalf, hcnonneg]
  have hlow_bound : x - psiF x ≤ s * L * (L - 1) / (8 * p) - s / 4 := by
    have hlow := psi_lower_R_x9m4 hRH hHead hWin h14 (x := x) (h := h) (T := T)
      hxminus hh0 hT14
    rw [hS1val, hS2val, hcval, hxpow] at hlow
    have hK : s ≤ s + L / (2 * p) := by
      have : 0 ≤ L / (2 * p) := by positivity
      linarith
    have hx1rel : x ≤ x + h := by linarith [hh0]
    have hstep1 : s * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) ≤
        (s + L / (2 * p)) * ((L / 2 - l) ^ 2 / (2 * p) + 0.35) :=
      mul_le_mul_of_nonneg_right hK hS1nonneg
    have hX3x : x ^ (3 / 2 : ℝ) ≤ (x + h) * (s + L / (2 * p)) := by
      have hbase : 0 ≤ x := hx0.le
      have e : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hbase (by norm_num),
          Real.rpow_one]
      rw [e, hxpow]
      exact mul_le_mul hx1rel hK (by positivity) (by linarith [hx0, hh0])
    have hstep2 : 2 * x ^ (3 / 2 : ℝ) *
        ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
          (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) / h ≤
        2 * (s + L / (2 * p)) * (p * s + L) / L *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := by
      rw [div_le_iff₀ hh0]
      have hstep : 2 * x ^ (3 / 2 : ℝ) *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) ≤
          2 * ((x + h) * (s + L / (2 * p))) *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ hS2nonneg
        nlinarith [hX3x]
      calc 2 * x ^ (3 / 2 : ℝ) *
          ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
            (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2))
          ≤ 2 * ((x + h) * (s + L / (2 * p))) *
            ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
              (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2)) := hstep
        _ = (2 * (s + L / (2 * p)) * (p * s + L) / L *
            ((L / 2 - l + 1) * L / (2 * p ^ 2 * s) +
              (1.24 * (c + L / 2 - l) + 6.71) * L ^ 2 / (4 * p ^ 2 * s ^ 2))) * h := by
              rw [hxhh]; field_simp
    have hcnonneg : 0 ≤ c := by linarith [hc1]
    have hhalf : h / 2 = s * L / (2 * p) := by
      rw [hhdef]; ring
    linarith only [hlow, hstep1, hstep2, hcore, hhalf, hcnonneg]
  have habs : |psiF x - x| ≤ s * L * (L - 1) / (8 * p) - s / 4 := by
    rw [abs_le]
    constructor
    · linarith [hlow_bound]
    · linarith [hub]
  have hpsi := psiF_eq_psi_x9m4 x
  rw [hpsi] at habs
  exact habs

/-- LEAF: Schoenfeld 1976 page 338 display 6.11 with page 339 line 1, the case xi = e^16:
under RH, with S3 = S4 = 0 and Lemmas 8 and 9 for m = 1, one has
|psi x - x| / x < log x * (log x - a5) / (8 pi sqrt x) for x at least e^16,
where a5 from display 6.12 is positive at xi = e^16. Class HARD. -/
theorem schoenfeld_6_11_at_e16 (hRH : RiemannHypothesis) :
    ∃ a5 : ℝ, 0 < a5 ∧ ∀ x : ℝ, Real.exp 16 ≤ x →
      |Chebyshev.psi x - x| / x <
        Real.log x * (Real.log x - a5) / (8 * Real.pi * Real.sqrt x) := by
  refine ⟨1, ?_, ?_⟩
  · norm_num
  · intro x hx
    have h14 : ∀ i, 14 ≤ |gZ i| := by
      simpa [LeanLab.ChirreHagen2025.SmoothT2.Ordinates14] using ordinates14_gZ_of_RH hRH
    have hb := psi_bound_611_x9m4 hRH rosser_head_gZ_x9m4 rosser_win_gZ_x9m4 h14 hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
    have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hstrict : |Chebyshev.psi x - x| <
        Real.sqrt x * Real.log x * (Real.log x - 1) / (8 * Real.pi) := by
      have hpos : 0 < Real.sqrt x / 4 := by positivity
      linarith [hb, hpos]
    rw [div_lt_iff₀ hx0]
    have e : Real.log x * (Real.log x - 1) / (8 * Real.pi * Real.sqrt x) * x =
        Real.sqrt x * Real.log x * (Real.log x - 1) / (8 * Real.pi) := by
      have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      rw [← hsx]
      have hsqx : Real.sqrt (Real.sqrt x * Real.sqrt x) = Real.sqrt x := by
        rw [← sq, Real.sqrt_sq hs0.le]
      rw [hsqx]
      field_simp
    rw [e]
    exact hstrict

/-- Schoenfeld 1976 page 339 line 1: display 6.2 for x at least e^16 follows from 6.11.
CONDITIONAL ON the LEAF `schoenfeld_6_11_at_e16`. -/
theorem schoenfeld_psi_large_of_leaves (hRH : RiemannHypothesis) (y : ℝ)
    (hy : Real.exp 16 ≤ y) :
    |Chebyshev.psi y - y| ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
  obtain ⟨a5, ha5, h⟩ := schoenfeld_6_11_at_e16 hRH
  have hb := h y hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 16) hy
  have hL : 0 < Real.log y := by
    have : (16 : ℝ) ≤ Real.log y := by
      rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hy
    linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 8 * Real.pi * Real.sqrt y := by positivity
  have h2 : Real.log y * (Real.log y - a5) / (8 * Real.pi * Real.sqrt y) ≤
      Real.log y ^ 2 / (8 * Real.pi * Real.sqrt y) := by
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith
  have h3 : |Chebyshev.psi y - y| / y ≤ Real.log y ^ 2 / (8 * Real.pi * Real.sqrt y) :=
    hb.le.trans h2
  rw [div_le_iff₀ hy0] at h3
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  calc |Chebyshev.psi y - y| ≤ Real.log y ^ 2 / (8 * Real.pi * Real.sqrt y) * y := h3
    _ = Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
      have hs0 : Real.sqrt y ≠ 0 := hs.ne'
      field_simp
      simp [Real.sq_sqrt hy0.le]

end LeanLab.ChirreHagen2025.Decomp358bSplitPsiLarge
