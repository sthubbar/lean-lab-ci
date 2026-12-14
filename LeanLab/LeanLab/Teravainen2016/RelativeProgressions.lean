import LeanLab.Teravainen2016.Varnavides
import LeanLab.Teravainen2016.TernaryTransference

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016.RelativeRoth

private noncomputable def ft {p : ℕ} [NeZero p] (f : ZMod p → ℝ) := normalizedDFT (fun x => (f x:ℂ))
private noncomputable def avg {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := (p:ℝ)⁻¹ * ∑ x, f x
private noncomputable def convR {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  (p:ℝ)⁻¹ * ∑ y, f y * g (x-y)
private noncomputable def tri {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ :=
  (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ x, ∑ y, f x*f y*f (2*y-x))

private theorem ft_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ft f 0 = (avg f : ℝ) := by
  unfold ft normalizedDFT avg
  rw [ZMod.dft_apply_zero]
  push_cast
  ring

private theorem ft_norm {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (ξ : ZMod p) :
    ‖ft f ξ‖ ≤ avg f := by
  have hh := fhat_norm_le_mean p (fun n : ℕ => f n) (fun n => hf _) ξ.val
  rw [fhat_eq_normalizedDFT] at hh
  simp only [ZMod.natCast_zmod_val] at hh
  convert hh using 1
  · rfl
  unfold avg
  rw [← sum_zmod_val (fun n : ℕ => f n)]
  simp

private theorem ft_invert {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) :
    (f x:ℂ) = ∑ ξ, ft f ξ * ZMod.stdAddChar (x*ξ) := by
  let F (y : ZMod p) : ℂ := f y
  have hi := congrFun (ZMod.dft_dft F) (-x)
  rw [ZMod.dft_apply] at hi
  simp only [neg_neg,smul_eq_mul] at hi
  have hx (j : ZMod p) : -(j * -x) = x*j := by ring
  simp_rw [hx] at hi
  unfold ft normalizedDFT
  calc (f x : ℂ) = (p:ℂ)⁻¹ * ((p:ℂ) * F x) := by simp [F,show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
       _ = _ := by
         rw [← hi,mul_sum]
         apply sum_congr rfl
         intro i _
         dsimp [F]
         ring

private theorem ft_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (ξ : ZMod p) :
    ft (convR f g) ξ = ft f ξ * ft g ξ := by
  have h : (fun x => (convR f g x:ℂ)) = cyclicConv (fun x => (f x:ℂ)) (fun x => (g x:ℂ)) := by
    funext x; simp [convR,cyclicConv]
  unfold ft
  rw [h, normalizedDFT_conv]

private theorem tri_fourier {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (tri f:ℂ) = ∑ ξ, (ft f ξ)^2 * ft f (-2*ξ) := by
  let c (t : ZMod p) : ℂ := ZMod.stdAddChar t
  have hc (ξ x y : ZMod p) : c ((2*y-x)*ξ) = c (-(x*ξ))*c (-(y*(-2*ξ))) := by
    unfold c
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hft (ξ : ZMod p) : ∑ x, (f x:ℂ)*c (-(x*ξ)) = (p:ℂ) * ft f ξ := by
    unfold c ft normalizedDFT
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p),one_mul]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have ht (x y : ZMod p) : (f (2*y-x):ℂ) = ∑ ξ, ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ)))) := by
    rw [ft_invert f (2*y-x)]
    exact sum_congr rfl fun ξ _ => congrArg (ft f ξ * ·) (hc ξ x y)
  unfold tri
  push_cast
  simp_rw [ht,mul_sum]
  have swap (u : ZMod p → ZMod p → ZMod p → ℂ) :
      ∑ x, ∑ y, ∑ ξ, u x y ξ = ∑ ξ, ∑ x, ∑ y, u x y ξ := by
    calc _ = ∑ x, ∑ ξ, ∑ y, u x y ξ := sum_congr rfl fun x _ => sum_comm
         _ = _ := sum_comm
  rw [swap]
  apply sum_congr rfl
  intro ξ _
  have he (x y : ZMod p) :
      (p:ℂ)⁻¹*((p:ℂ)⁻¹*((f x:ℂ)*f y * (ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ))))))) =
      (p:ℂ)⁻¹*((p:ℂ)⁻¹*ft f ξ)*((f x:ℂ)*c (-(x*ξ)))*((f y:ℂ)*c (-(y*(-2*ξ)))) := by ring
  simp_rw [he,← mul_sum]
  rw [← sum_mul,← mul_sum,hft,hft]
  field_simp [show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]

private theorem convolution_nonneg {p : ℕ} [NeZero p] {f g : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod p) : 0 ≤ convR f g x :=
  mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (hf _) (hg _))

private theorem convolution_mono {p : ℕ} [NeZero p] {f g b : ZMod p → ℝ}
    (h : ∀ x, f x ≤ g x) (hb : ∀ x, 0 ≤ b x) (x : ZMod p) : convR f b x ≤ convR g b x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h _) (hb _)) (by positivity)

private theorem fourier_approx_upper {p : ℕ} [NeZero p] (ν b : ZMod p → ℝ) {η L : ℝ} (hη : 0 ≤ η)
    (hm : avg b = 1) (hE : ∑ ξ, ‖ft b ξ‖^2 ≤ L)
    (hν : ∀ ξ, ‖ft ν ξ - (if ξ=0 then 1 else 0)‖ ≤ η) (x : ZMod p) :
    convR (convR ν b) b x ≤ 1 + η*L := by
  let ch (ξ : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)
  have hi := ft_invert (convR (convR ν b) b) x
  simp only [ft_conv] at hi
  have hzero : ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ = 1 := by
    simp [ch,ft_zero,hm]
  have he : (convR (convR ν b) b x:ℂ)-1 = ∑ ξ, (ft ν ξ-(if ξ=0 then 1 else 0)) * ft b ξ^2 * ch ξ := by
    calc
     _ = (∑ ξ, ft ν ξ * ft b ξ * ft b ξ * ch ξ) - ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ := congrArg₂ (· - ·) hi hzero.symm
     _ = _ := ?_
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro ξ _
    dsimp [ch]
    ring
  have hnorm : ‖(convR (convR ν b) b x:ℂ)-1‖ ≤ η*L := by
    rw [he]
    calc _ ≤ _ := norm_sum_le _ _
         _ ≤ ∑ ξ, η*‖ft b ξ‖^2 := by
           apply sum_le_sum
           intro ξ _
           simp only [norm_mul,norm_pow,ch,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
           exact mul_le_mul_of_nonneg_right (hν _) (sq_nonneg _)
         _ ≤ _ := by rw [← mul_sum]; gcongr
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hnorm
  linarith [(abs_le.mp hnorm).2]


private theorem smoothing_error {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (f b : ZMod p → ℝ) {t K : ℝ} (ht : 0 ≤ t)
    (hm : ∀ i, ‖ft b i‖ ≤ 1)
    (hs : ∀ i, ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2)
    (hK : ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K) :
    |tri f - tri (convR (convR f b) b)| ≤ 18*t*K := by
  let F := ft f
  let g := convR (convR f b) b
  let G := ft g
  have hG i : G i = F i*(ft b i)^2 := by dsimp [G,g,F]; rw [ft_conv,ft_conv]; ring
  have hm2 i : ‖(ft b i)^2‖ ≤ 1 := by simpa only [norm_pow,one_pow] using
    (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
  have hle i : ‖G i‖ ≤ ‖F i‖ := by rw [hG,norm_mul]; simpa using mul_le_mul_of_nonneg_left (hm2 i) (norm_nonneg (F i))
  have hsmall i : ‖F i-G i‖ ≤ t^2 := by rw [hG,← mul_one_sub,norm_mul]; exact hs i
  have hdiff i : ‖F i-G i‖ ≤ 2*‖F i‖ := (norm_sub_le _ _).trans (by linarith [hle i])
  have hsqrt i : ‖F i-G i‖ ≤ 2*t*Real.sqrt ‖F i‖ := by
    let d := ‖F i-G i‖
    have h1 : d*d ≤ t^2*(2*‖F i‖) := mul_le_mul (hsmall i) (hdiff i) (norm_nonneg _) (sq_nonneg _)
    have h2 : (2*t*Real.sqrt ‖F i‖)^2 = 4*t^2*‖F i‖ := by rw [mul_pow,Real.sq_sqrt]; ring; positivity
    have h3 : d^2 ≤ (2*t*Real.sqrt ‖F i‖)^2 := by rw [h2]; nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg (F i))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3
  let A i := ‖F i‖^((5:ℝ)/2)
  have he (i j : ZMod p) : ‖F i^2*F j-G i^2*G j‖ ≤ 6*t*(2*A i+A j) := by
    have hi := TernaryTransference.half_product_bound (norm_nonneg (F i)) (norm_nonneg (F i)) (norm_nonneg (F j))
    have hj := TernaryTransference.half_product_bound (norm_nonneg (F j)) (norm_nonneg (F i)) (norm_nonneg (F i))
    change Real.sqrt ‖F i‖ * ‖F i‖ * ‖F j‖ ≤ A i + A i + A j at hi
    change Real.sqrt ‖F j‖ * ‖F i‖ * ‖F i‖ ≤ A j + A i + A i at hj
    have u : ‖(F i-G i)*F i*F j‖ ≤ 2*t*(2*A i+A j) := by
      simp only [norm_mul]
      calc _ ≤ (2*t*Real.sqrt ‖F i‖)*‖F i‖*‖F j‖ := by gcongr; exact hsqrt _
           _ = (2*t)*(Real.sqrt ‖F i‖*‖F i‖*‖F j‖) := by ring
           _ ≤ _ := by gcongr; linarith
    have v : ‖(F i-G i)*G i*F j‖ ≤ 2*t*(2*A i+A j) := by
      refine le_trans ?_ u
      simp only [norm_mul]; gcongr; exact hle _
    have w : ‖(F j-G j)*G i*G i‖ ≤ 2*t*(2*A i+A j) := by
      simp only [norm_mul]
      calc _ ≤ (2*t*Real.sqrt ‖F j‖)*‖F i‖*‖F i‖ := by gcongr <;> first | apply hsqrt | apply hle
           _ = (2*t)*(Real.sqrt ‖F j‖*‖F i‖*‖F i‖) := by ring
           _ ≤ _ := by gcongr; linarith
    rw [show F i^2*F j-G i^2*G j = (F i-G i)*F i*F j + (F i-G i)*G i*F j + (F j-G j)*G i*G i by ring]
    linarith [norm_add_le ((F i-G i)*F i*F j) ((F i-G i)*G i*F j),
      norm_add_le ((F i-G i)*F i*F j+(F i-G i)*G i*F j) ((F j-G j)*G i*G i)]
  have h2 : (-2 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]; change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have hperm : ∑ i, A (-2*i) = ∑ i, A i := Equiv.sum_comp (Equiv.mulLeft₀ (-2:ZMod p) h2) A
  have H : ‖(tri f:ℂ)-(tri g:ℂ)‖ ≤ 18*t*K := by
    rw [tri_fourier,tri_fourier,← sum_sub_distrib]
    calc _ ≤ _ := norm_sum_le _ _
         _ ≤ ∑ i, 6*t*(2*A i + A (-2*i)) := sum_le_sum fun i _ => he i _
         _ = (6*t)*(2*(∑ i,A i)+∑ i,A i) := by rw [← mul_sum,sum_add_distrib,← mul_sum,hperm]
         _ ≤ _ := by change (∑ i,A i) ≤ K at hK; nlinarith [mul_le_mul_of_nonneg_left hK ht]
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using H


/-- Green and Tao, Proposition 5.1 at Fourier moment five halves. -/
theorem relative_progressions (δ K : ℝ) (hδ : 0 < δ) (hK : 1 ≤ K) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ f ν : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      δ*p ≤ ∑ x, f x →
      (∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ K) →
      (∀ i, ‖normalizedDFT (fun x => (ν x:ℂ)) i - (if i=0 then 1 else 0)‖ ≤ τ) →
      c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
  obtain ⟨c,hc,p₀,H⟩ := dense_weighted_progressions (δ/2) (by positivity)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let t := c/(18*K)
  have ht : 0 < t := by dsimp [t]; positivity
  let s := t^2/2
  have hs : 0 < s := by dsimp [s]; positivity
  let η := min (1/4:ℝ) (t^2/120)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  let k := ⌈K/s^((5:ℝ)/2)⌉₊
  obtain ⟨C,HC⟩ := paper_smooth_cutoff_input k η hη hη'
  let L := 1+((C:ℝ)^2/(η/2)^k)^2
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨c,L⁻¹,hc,inv_pos.mpr hL0,max p₀ 3,?_⟩
  intro p inst hp f ν hf hd hF hν
  change ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K at hF
  change ∀ i, ‖ft ν i - (if i=0 then 1 else 0)‖ ≤ L⁻¹ at hν
  have hp3 : 2 < p := by omega
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hτ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hν0 := hν 0
  rw [if_pos rfl, ft_zero] at hν0
  simp only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hν0
  have hav : avg f ≤ 2 := by
    have hh : avg f ≤ avg ν := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (hf x).2) (by positivity)
    linarith [(abs_le.mp hν0).2]
  let S := univ.filter (fun i : ZMod p => s ≤ ‖ft f i‖)
  let Ω := S.image ZMod.val
  have hΩ : Ω ⊆ range p := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr i.val_lt
  have hSc : (S.card:ℝ)*s^((5:ℝ)/2) ≤ K := by
    calc _ = ∑ _i ∈ S,s^((5:ℝ)/2) := by simp
         _ ≤ ∑ i ∈ S,‖ft f i‖^((5:ℝ)/2) := sum_le_sum fun i hi =>
           Real.rpow_le_rpow hs.le (mem_filter.mp hi).2 (by norm_num)
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hF
  have hΩc : Ω.card ≤ k := by
    refine card_image_le.trans ?_
    exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr hSc).trans (Nat.le_ceil _)
  obtain ⟨χ,hχ,hC⟩ := HC p (by omega) Ω hΩ hΩc
  let b (x : ZMod p) := (chiNorm p χ)⁻¹*χ x.val
  have hχ0 := chiNorm_pos hη hχ
  have hb x : 0 ≤ b x := mul_nonneg (inv_nonneg.mpr hχ0.le) (hχ.1 _)
  have hbm : avg b = 1 := by
    unfold avg b
    rw [← mul_sum,sum_zmod_val (fun n => χ (n:ℤ))]
    change (p:ℝ)⁻¹*((chiNorm p χ)⁻¹*_) = 1
    rw [mul_left_comm,← chiNorm,inv_mul_cancel₀ hχ0.ne']
  have hbF i : ft b i = fhat p (fun n => χ n) i.val / (chiNorm p χ : ℂ) := by
    have he := fhat_eq_normalizedDFT p (fun n => (chiNorm p χ)⁻¹*χ n) i.val
    rw [ZMod.natCast_zmod_val] at he
    change fhat p _ i.val = ft b i at he
    rw [← he]
    rw [fhat_real_smul]; push_cast; simp [div_eq_inv_mul]
  have hbm1 i : ‖ft b i‖ ≤ 1 := (ft_norm b hb i).trans_eq hbm
  have boundb x : b x ≤ (C:ℝ)^2/(η/2)^k := by
    have hden : (η/2)^k ≤ chiNorm p χ :=
      (pow_le_pow_of_le_one (by positivity) (by linarith) hΩc).trans hχ.2.2.2.2.2
    dsimp [b]; rw [inv_mul_eq_div]
    exact div_le_div₀ (by positivity) ((le_abs_self _).trans (fourierComplexity_abs_le hC _)) (by positivity) hden
  have hE : ∑ i, ‖ft b i‖^2 ≤ L := by
    have hh := normalized_parseval (fun x : ZMod p => (b x:ℂ))
    change ∑ x, ‖(b x:ℂ)‖^2 = (p:ℝ)*∑ i, ‖ft b i‖^2 at hh
    let U := (C:ℝ)^2/(η/2)^k
    have hv : ∑ x, ‖(b x:ℂ)‖^2 ≤ ∑ _x : ZMod p, U^2 := by
      apply sum_le_sum
      intro x _
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb x)]
      exact pow_le_pow_left₀ (hb x) (boundb x) 2
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hv
    rw [hh] at hv
    exact (le_of_mul_le_mul_left hv hp0).trans (by dsimp [L,U]; linarith)
  have hdef i : ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2 := by
    by_cases hi : i ∈ S
    · have h1 := chi_fourier_defect (N:=p) (by omega) hη (by linarith) hχ (mem_image_of_mem ZMod.val hi)
      rw [← hbF] at h1
      have hplus : ‖1+ft b i‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hbm1 i])
      rw [show (1:ℂ)-ft b i^2 = (1-ft b i)*(1+ft b i) by ring,norm_mul]
      have hηt := min_le_right (1/4:ℝ) (t^2/120)
      change η ≤ t^2/120 at hηt
      have hFn := (ft_norm f (fun x => (hf x).1) i).trans hav
      nlinarith [mul_le_mul h1 hplus (norm_nonneg _) (by positivity : 0 ≤ 30*η),
        mul_le_mul_of_nonneg_right hFn (mul_nonneg (norm_nonneg (1-ft b i)) (norm_nonneg (1+ft b i)))]
    · have hi' : ‖ft f i‖ ≤ s := by simpa [S,not_le] using (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
      have h2 : ‖1-ft b i^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hbm1 i) 2])
      exact (mul_le_mul hi' h2 (norm_nonneg _) hs.le).trans (by dsimp [s]; linarith)
  let g := convR (convR f b) b
  have hg x : 0 ≤ g x := convolution_nonneg (convolution_nonneg (fun x => (hf x).1) hb) hb x
  have hg2 x : g x ≤ 2 := by
    have h := fourier_approx_upper ν b (inv_nonneg.mpr hL0.le) hbm hE hν x
    rw [inv_mul_cancel₀ hL0.ne'] at h
    exact (convolution_mono (convolution_mono (fun x => (hf x).2) hb) hb x).trans (by linarith)
  have hag : avg g = avg f := by
    have h : ft g 0 = ft f 0 := by dsimp [g]; rw [ft_conv,ft_conv,ft_zero b,hbm]; simp
    simpa only [ft_zero,Complex.ofReal_inj] using h
  have hdg : δ/2*p ≤ ∑ x, g x/2 := by
    unfold avg at hag
    have eq := mul_left_cancel₀ (inv_ne_zero hp0.ne') hag
    rw [← sum_div,eq]; linarith
  have hmain := H p (by omega) (fun x => g x/2) (fun x => ⟨div_nonneg (hg x) (by norm_num), by linarith [hg2 x]⟩) hdg
  have hmain' : 8*c ≤ tri g := by
    have eq (x y : ZMod p) : g x/2*(g y/2)*(g (2*y-x)/2) = (g x*g y*g (2*y-x))/8 := by ring
    simp_rw [eq,← sum_div] at hmain
    unfold tri
    rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith
  have herr := smoothing_error hp3 f b ht.le hbm1 hdef hF
  have htc : 18*t*K = c := by dsimp [t]; field_simp
  rw [htc] at herr
  change |tri f - tri g| ≤ c at herr
  have hfin : c ≤ tri f := by linarith [(abs_le.mp herr).1]
  unfold tri at hfin
  rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hfin
  nlinarith

#print axioms relative_progressions
end LeanLab.Teravainen2016.RelativeRoth
