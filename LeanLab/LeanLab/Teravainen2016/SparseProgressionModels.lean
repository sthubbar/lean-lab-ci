/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.ProgressionFourier
import LeanLab.Teravainen2016.DenseProgressionCount
import LeanLab.Teravainen2016.MainInputs

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Green and Tao, pages 162 and 163, displays 5.8 through 5.15.
The positive smoothing kernel has bounded second moment independent of the
modulus and approximates a function uniformly on its Fourier spectrum. -/
theorem progression_smoothing_kernel {K e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (f : ZMod N → ℝ),
      (∑ ξ, ‖normalizedDFT (fun x => (f x : ℂ)) ξ‖^((5:ℝ)/2) ≤ K) →
      (∀ ξ, ‖normalizedDFT (fun x => (f x : ℂ)) ξ‖ ≤ 2) →
      ∃ ψ : ZMod N → ℝ, (∀ x, 0 ≤ ψ x) ∧ (N:ℝ)⁻¹ * ∑ x, ψ x = 1 ∧
        (N:ℝ)⁻¹ * ∑ x, (ψ x)^2 ≤ C ∧
        ∀ ξ, ‖normalizedDFT (fun x => (ψ x : ℂ)) ξ‖ ≤ 1 ∧
          ‖normalizedDFT (fun x => (f x : ℂ)) ξ *
            (1 - normalizedDFT (fun x => (ψ x : ℂ)) ξ ^ 2)‖ ≤ e := by
  classical
  let t := e / 2
  let q := (5:ℝ)/2
  let η := min (1/40:ℝ) (e/120)
  let k := ⌈K/t^q⌉₊
  have ht : 0 < t := by dsimp [t]; positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Cc,HC⟩ := paper_smooth_cutoff_input k η hη hη'
  let L := (η/2)^k
  have hL : 0 < L := by dsimp [L]; positivity
  let U := (Cc:ℝ)^2 / L
  have hU : 0 ≤ U := div_nonneg (sq_nonneg _) hL.le
  refine ⟨U^2+1,by positivity,?_⟩
  intro N _ f hmoment hF
  let F := normalizedDFT (fun x => (f x : ℂ))
  let S := (range N).filter fun ξ : ℕ => t ≤ ‖F (ξ : ZMod N)‖
  have hmom : ∑ ξ ∈ range N, ‖F ξ‖^q ≤ K := by
    rw [← sum_zmod_val]
    simpa [F,q] using hmoment
  have hk : S.card ≤ k := by
    have h1 : (S.card:ℝ)*t^q ≤ K := calc
      _ = ∑ _ξ ∈ S, t^q := by simp
      _ ≤ ∑ ξ ∈ S, ‖F ξ‖^q := sum_le_sum fun ξ hi =>
        Real.rpow_le_rpow ht.le (mem_filter.mp hi).2 (by norm_num [q])
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun (ξ : ℕ) _ _ =>
        Real.rpow_nonneg (norm_nonneg (F ξ)) _).trans hmom
    exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos ht q)).mpr h1).trans (Nat.le_ceil _)
  obtain ⟨χ,hχ,hc⟩ := HC N (NeZero.pos _) S (filter_subset _ _) hk
  let m := chiNorm N χ
  have hm : 0 < m := chiNorm_pos hη hχ
  have hLm : L ≤ m := (pow_le_pow_of_le_one (by positivity : 0 ≤ η/2) (by linarith : η/2 ≤ 1) hk).trans hχ.2.2.2.2.2
  let ψ := fun x : ZMod N => m⁻¹ * χ x.val
  have hψ (x) : 0 ≤ ψ x := mul_nonneg (inv_nonneg.mpr hm.le) (hχ.1 _)
  have hψU (x) : ψ x ≤ U := by
    change m⁻¹ * χ x.val ≤ _
    rw [inv_mul_eq_div]
    apply div_le_div₀ (sq_nonneg _) ((le_abs_self _).trans (fourierComplexity_abs_le hc _)) hL hLm
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hmean : (N:ℝ)⁻¹ * ∑ x, ψ x = 1 := by
    simp only [ψ,← mul_sum]
    rw [sum_zmod_val (fun n => χ (n : ℤ))]
    calc _ = m⁻¹ * chiNorm N χ := by unfold chiNorm; ring
         _ = 1 := inv_mul_cancel₀ hm.ne'
  have henergy : (N:ℝ)⁻¹ * ∑ x, (ψ x)^2 ≤ U^2+1 := calc
    _ ≤ (N:ℝ)⁻¹ * ∑ _x : ZMod N, U^2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => pow_le_pow_left₀ (hψ x) (hψU x) 2) (inv_nonneg.mpr hN.le)
    _ = U^2 := by simp; field_simp
    _ ≤ _ := by linarith
  refine ⟨ψ,hψ,hmean,henergy,?_⟩
  intro ξ
  let u := normalizedDFT (fun x => (ψ x : ℂ)) ξ
  have huform : u = fhat N (fun n => χ n) ξ.val / (m:ℂ) := by
    have h := fhat_eq_normalizedDFT N (fun n => m⁻¹ * χ n) ξ.val
    rw [ZMod.natCast_zmod_val,fhat_real_smul] at h
    change _ = _ at h
    dsimp [u,ψ]
    rw [← h]; push_cast; ring
  have hu : ‖u‖ ≤ 1 := huform ▸ chi_fourier_norm_le hη hχ ξ.val
  refine ⟨hu,?_⟩
  change ‖F ξ * (1-u^2)‖ ≤ e
  rw [norm_mul]
  by_cases hs : t ≤ ‖F ξ‖
  · have hS : ξ.val ∈ S := mem_filter.mpr ⟨mem_range.mpr ξ.val_lt,by simpa using hs⟩
    have hdef : ‖1-u‖ ≤ 30*η := huform ▸ chi_fourier_defect (NeZero.pos N) hη (by linarith) hχ hS
    have hp : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [show (1:ℂ)-u^2 = (1-u)*(1+u) by ring,norm_mul]
    calc
      _ ≤ 2*((30*η)*2) := by gcongr; exact hF ξ
      _ ≤ e := by linarith [min_le_right (1/40:ℝ) (e/120)]
  · have hu2 : ‖u^2‖ ≤ 1 := by rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hd : ‖1-u^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc
      _ ≤ t*2 := mul_le_mul (le_of_not_ge hs) hd (norm_nonneg _) ht.le
      _ = e := by dsimp [t]; ring

/-- The positive count consequence of Green and Tao, page 162, Proposition 5.1,
at exponent five halves. Multiplication by two must be invertible. All constants
are uniform in the cyclic group. -/
theorem sparse_weighted_progressions {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N], Nat.Coprime 2 N →
      ∀ f ν : ZMod N → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      δ * N ≤ ∑ x, f x →
      (∀ ξ, ‖normalizedDFT (fun x => (ν x : ℂ)) ξ - (if ξ = 0 then 1 else 0)‖ ≤ η) →
      (∑ ξ, ‖normalizedDFT (fun x => (f x : ℂ)) ξ‖^((5:ℝ)/2) ≤ K) →
      c * (N:ℝ)^2 ≤ ∑ p : ZMod N × ZMod N, f (p.1-p.2) * f p.1 * f (p.1+p.2) := by
  classical
  obtain ⟨c,hc,HD⟩ := dense_weighted_progressions (δ := δ/2) (by positivity)
  let e := (c / (9*K))^2 / 2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨C,hC,Hψ⟩ := progression_smoothing_kernel (K := K) he
  let η := min 1 C⁻¹
  have hη : 0 < η := lt_min one_pos (inv_pos.mpr hC)
  refine ⟨η,c,hη,hc,?_⟩
  intro N _ hodd f ν hf hmean hν hmom
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  let F := normalizedDFT (fun x => (f x : ℂ))
  have hF : ∀ ξ, ‖F ξ‖ ≤ 2 := by
    intro ξ
    have hhat := fhat_norm_le_mean N (fun n => f n) (fun n => (hf _).1) ξ.val
    rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val,← sum_zmod_val] at hhat
    simp only [ZMod.natCast_zmod_val] at hhat
    have hz := hν 0
    rw [ite_eq_left rfl,principal_coefficient_mean,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hz
    have hmon := mul_le_mul_of_nonneg_left (sum_le_sum fun x (_ : x ∈ (univ : Finset (ZMod N))) => (hf x).2)
      (inv_nonneg.mpr hN.le)
    exact hhat.trans (by linarith [(abs_le.mp hz).2,min_le_left (1:ℝ) C⁻¹])
  obtain ⟨ψ,hp,hpm,hpe,herr⟩ := Hψ f hmom hF
  have hηe : η * ((N:ℝ)⁻¹ * ∑ x, (ψ x)^2) ≤ 1 := calc
    _ ≤ η*C := mul_le_mul_of_nonneg_left hpe hη.le
    _ ≤ C⁻¹*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
    _ = 1 := inv_mul_cancel₀ hC.ne'
  obtain ⟨g,hg,hgm,hgf⟩ := dense_model_from_smoothing f ν ψ hf hp hpm hν hηe
  let V := normalizedDFT (fun x => (g x : ℂ))
  let σ := (ZMod.unitOfCoprime 2 hodd).mulLeft.trans (Equiv.neg _)
  have hs (x) : σ x = -(2*x) := by simp [σ,Units.mulLeft_apply]
  have hV (ξ) : ‖V ξ‖ ≤ ‖F ξ‖ := by
    rw [show V ξ = _ from hgf ξ, norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (herr ξ).1 2)
  have hd (ξ) : ‖F ξ - V ξ‖ ≤ e := by
    rw [show V ξ = _ from hgf ξ]
    convert (herr ξ).2 using 2
    dsimp [F]; ring
  have H := progression_spectrum_error σ F V he.le hmom hV hd
  simp only [hs] at H
  have heq : 9*Real.sqrt (2*e)*K = c := by
    rw [show 2*e = (c/(9*K))^2 by dsimp [e];ring,Real.sqrt_sq (by positivity)]
    field_simp
  rw [heq] at H
  let P (a : ZMod N → ℝ) := ∑ p : ZMod N × ZMod N, a (p.1-p.2) * a p.1 * a (p.1+p.2)
  have identity (a : ZMod N → ℝ) :
      ((((N:ℝ)⁻¹)^2*P a : ℝ) : ℂ) =
      ∑ ξ, normalizedDFT (fun x => (a x : ℂ)) ξ ^ 2 * normalizedDFT (fun x => (a x : ℂ)) (-(2*ξ)) := by
    simpa [P,sq] using progression_count_fourier (fun x => (a x : ℂ)) (fun x => (a x : ℂ)) (fun x => (a x : ℂ))
  change ‖_ - _‖ ≤ c at H
  dsimp only [F,V] at H
  rw [← identity f,← identity g,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  have havg : δ/2 * Fintype.card (ZMod N) ≤ ∑ x, g x/2 := by
    rw [← sum_div,hgm,ZMod.card]
    linarith
  have Hmain := HD (fun x => g x/2) (fun x => ⟨by linarith [(hg x).1],by linarith [(hg x).2]⟩) havg
  have hres : c*(N:ℝ)^2 ≤ P g / 8 := by
    rw [ZMod.card] at Hmain
    convert Hmain using 1
    dsimp [P]; rw [sum_div]; apply sum_congr rfl; intro p _; ring
  have hdist := (abs_le.mp H).1
  rw [← mul_sub, inv_pow,inv_mul_eq_div] at hdist
  have hdiff := (le_div_iff₀ (sq_pos_of_pos hN)).mp hdist
  change c*(N:ℝ)^2 ≤ P f
  nlinarith [mul_pos hc (sq_pos_of_pos hN)]

/-- Green and Tao, page 167. If the weighted progression count exceeds the
maximum possible diagonal contribution, the support contains a progression
with nonzero step. -/
theorem nontrivial_progression_of_weight {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) {U : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ U)
    (h : (Fintype.card G:ℝ) * U^3 <
      ∑ p : G × G, f (p.1-p.2)*f p.1*f (p.1+p.2)) :
    ∃ b d : G, d ≠ 0 ∧ 0 < f (b-d) ∧ 0 < f b ∧ 0 < f (b+d) := by
  classical
  by_contra! hn
  have hsum : (∑ p : G × G, f (p.1-p.2)*f p.1*f (p.1+p.2)) ≤
      ∑ b : G, ∑ d : G, if d = 0 then U^3 else 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro b _
    apply sum_le_sum
    intro d _
    by_cases h0 : d = 0
    · subst d; simp only [sub_zero,add_zero,ite_true]
      simpa [pow_succ,sq] using pow_le_pow_left₀ (hf b).1 (hf b).2 3
    · rw [ite_eq_right h0]
      by_cases hl : 0 < f (b-d)
      · by_cases hm : 0 < f b
        · have hz := le_antisymm (hn b d h0 hl hm) (hf _).1
          simp [hz]
        · simp [le_antisymm (not_lt.mp hm) (hf b).1]
      · simp [le_antisymm (not_lt.mp hl) (hf _).1]
  exact (not_lt_of_ge (by simpa using hsum)) h

end LeanLab.Teravainen2016
