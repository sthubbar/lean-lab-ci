import LeanLab.Teravainen2016.MainInputs
import LeanLab.Teravainen2016.LevelSetSplit

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016.TernaryTransference

private theorem conv3_fourier {N : ℕ} [NeZero N] (f g h : ℕ → ℝ) :
    (conv3 N f g h N : ℂ) = ∑ ξ ∈ range N, fhat N f ξ * fhat N g ξ * fhat N h ξ := by
  have hn : 0 < N := NeZero.pos N
  have hinv (u : ℕ → ℝ) : (u 0 : ℂ) = ∑ ξ ∈ range N, fhat N u ξ := by
    unfold fhat
    rw [← mul_sum, sum_comm]
    have hort (n : ℕ) (hn' : n < N) :
        ∑ ξ ∈ range N, (u n : ℂ) * eC (-((ξ:ℝ)*n/N)) =
          if n = 0 then (u 0:ℂ)*N else 0 := by
      rw [← mul_sum]
      have he (ξ : ℕ) : -((ξ:ℝ)*n/N) = (ξ:ℝ)*((-(n:ℤ):ℤ):ℝ)/N := by push_cast; ring
      simp_rw [he]
      rw [lss_orth _ hn.ne']
      simp only [dvd_neg, Int.natCast_dvd_natCast]
      by_cases hz : n = 0
      · simp [hz]
      · have hh : ¬ N ∣ n := fun hd => (not_le_of_gt hn') (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
        simp [hh,hz]
    rw [sum_congr rfl fun n hn' => hort n (mem_range.mp hn')]
    simp [hn, hn.ne', mul_comm]
  have heq : conv3 N f g h N = conv N f (conv N g h) 0 := by
    unfold conv3 conv
    simp only [zero_add]
    have hm (n k : ℕ) (hn' : n < N) (hk : k < N) :
        (N + 2*N-n-k)%N = ((N-n)%N+N-k)%N := by
      have e1 : N + 2*N-n-k = (N-n)+(N-k)+N := by omega
      have e2 : (N-n)%N+N-k = (N-n)%N+(N-k) := by omega
      rw [e1,e2,Nat.add_mod_right,Nat.mod_add_mod]
    calc _ = (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ n ∈ range N, ∑ k ∈ range N,
              f n * (g k * h (((N-n)%N+N-k)%N))) := by
              rw [← mul_assoc, ← mul_inv, sq]
              congr 1
              apply sum_congr rfl; intro n hn'
              apply sum_congr rfl; intro k hk
              rw [hm n k (mem_range.mp hn') (mem_range.mp hk), mul_assoc]
         _ = _ := by
           congr 1
           rw [mul_sum]
           apply sum_congr rfl
           intro n hn'
           simp only [← mul_sum]
           ring
  rw [heq, hinv]
  simp only [fhat_conv, mul_assoc]

/-- Counting the two smoothed coordinates in the proof of Theorem 2.3 on page 8. -/
private theorem smooth_triple_lower (N : ℕ) (hN : 200 ≤ N) (δ : ℝ) (hδ : 0 < δ)
    (f g h : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (hlocal : ∀ k : ℕ, (N:ℝ)/4 ≤ k → (k:ℝ) < N/2 → δ ≤ g k ∧ δ ≤ h k)
    (hmass : δ*N ≤ ∑ n ∈ (range (N+1)).filter (fun n : ℕ => (N:ℝ)/10 ≤ n ∧ (n:ℝ) ≤ 2*N/5), f n) :
    δ^3/100 ≤ conv3 N f g h N := by
  let I := (range (N+1)).filter (fun n : ℕ => (N:ℝ)/10 ≤ n ∧ (n:ℝ) ≤ 2*N/5)
  let P (n k : ℕ) := f n*g k*h ((N+2*N-n-k)%N)
  have hP n k : 0 ≤ P n k := mul_nonneg (mul_nonneg (hf _) (hg _)) (hh _)
  have hm : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnmem {n : ℕ} (hn : n ∈ I) : N ≤ 10*n ∧ 5*n ≤ 2*N := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
    exact ⟨by exact_mod_cast (by linarith : (N:ℝ) ≤ 10*n), by exact_mod_cast (by linarith : 5*(n:ℝ) ≤ 2*N)⟩
  have hi : I ⊆ range N := fun n hn => mem_range.mpr (by have := hnmem hn; omega)
  have hcard : (N:ℝ)/100 ≤ (N/50:ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ N/50*100 by omega)
  have hrow n (hn : n ∈ I) : f n * δ^2 * ((N:ℝ)/100) ≤ ∑ k ∈ range N, P n k := by
    let J := Ico ((N-n)/2) ((N-n)/2+N/50)
    have hn1 := hnmem hn
    have hJ {k : ℕ} (hk : k ∈ J) :
        N ≤ 4*k ∧ 2*k < N ∧ N ≤ 4*(N-n-k) ∧ 2*(N-n-k) < N ∧ n+k ≤ N := by
      have ⟨h1,h2⟩ := mem_Ico.mp hk
      omega
    have hc : J.card = N/50 := by simp [J]
    calc _ ≤ f n*δ^2 * (J.card:ℝ) := by rw [hc]; exact mul_le_mul_of_nonneg_left hcard (mul_nonneg (hf n) (sq_nonneg δ))
         _ = ∑ _k ∈ J, f n*δ^2 := by simp; ring
         _ ≤ ∑ k ∈ J, P n k := by
           apply sum_le_sum
           intro k hk
           obtain ⟨h1,h2,h3,h4,h5⟩ := hJ hk
           have loc (k : ℕ) (hk1 : N ≤ 4*k) (hk2 : 2*k < N) := hlocal k
             (by exact_mod_cast ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by exact_mod_cast (by omega : N ≤ k*4))))
             (by apply (lt_div_iff₀ (by norm_num)).mpr; exact_mod_cast (by omega : k*2 < N))
           have he : (N+2*N-n-k)%N = N-n-k := by
             rw [show N+2*N-n-k = N-n-k + N+N by omega, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
           dsimp [P]
           rw [he, mul_assoc, sq]
           exact mul_le_mul_of_nonneg_left (mul_le_mul (loc k h1 h2).1 (loc _ h3 h4).2 hδ.le (hg k)) (hf n)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (by have := hJ hk; omega)) (fun k _ _ => hP n k)
  unfold conv3
  change _ ≤ ((N:ℝ)^2)⁻¹ * ∑ n ∈ range N, ∑ k ∈ range N, P n k
  rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hm)]
  calc _ ≤ (∑ n ∈ I, f n) * (δ^2*((N:ℝ)/100)) := by
         have hl := mul_le_mul_of_nonneg_right hmass (show 0 ≤ δ^2*((N:ℝ)/100) by positivity)
         change _ ≤ (∑ n ∈ I, f n)*_ at hl
         linarith
       _ = ∑ n ∈ I, f n*δ^2*((N:ℝ)/100) := by simp only [sum_mul, mul_assoc]
       _ ≤ _ := (sum_le_sum hrow).trans (sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => sum_nonneg fun k _ => hP n k))


theorem half_product_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt a*b*c ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
  let v := max a (max b c)
  have ha' : a ≤ v := le_max_left _ _
  have hb' : b ≤ v := (le_max_left b c).trans (le_max_right _ _)
  have hc' : c ≤ v := (le_max_right b c).trans (le_max_right _ _)
  have hv := ha.trans ha'
  have hmax : v^((5:ℝ)/2) ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
    have hvals : v = a ∨ v = b ∨ v = c := by
      dsimp [v]
      rcases le_total b c with h|h
      · rw [max_eq_right h]
        rcases le_total a c with h|h
        · exact Or.inr (Or.inr (max_eq_right h))
        · exact Or.inl (max_eq_left h)
      · rw [max_eq_left h]
        rcases le_total a b with h|h
        · exact Or.inr (Or.inl (max_eq_right h))
        · exact Or.inl (max_eq_left h)
    rcases hvals with h|h|h <;> rw [h] <;> linarith [Real.rpow_nonneg ha ((5:ℝ)/2),Real.rpow_nonneg hb ((5:ℝ)/2),Real.rpow_nonneg hc ((5:ℝ)/2)]
  calc _ ≤ Real.sqrt v*v*v := by gcongr
       _ = v^((5:ℝ)/2) := by
         rw [show (5:ℝ)/2 = 1/2+2 by norm_num, Real.rpow_add_of_nonneg hv (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_two]; ring
       _ ≤ _ := hmax

private theorem smoothing_spectral_error (N : ℕ) (F G H m : ℕ → ℂ) (Ω : Finset ℕ) {K t η : ℝ}
    (hK : 1 ≤ K) (ht : 0 < t) (hη : 0 < η)
    (hF : ∑ i ∈ range N, ‖F i‖^((5:ℝ)/2) ≤ K)
    (hG : ∑ i ∈ range N, ‖G i‖^((5:ℝ)/2) ≤ K)
    (hH : ∑ i ∈ range N, ‖H i‖^((5:ℝ)/2) ≤ K)
    (hm : ∀ i, ‖m i‖ ≤ 1) (hsmall : ∀ i ∈ range N, i ∉ Ω → ‖F i‖ ≤ t^2)
    (hbig : ∀ i ∈ Ω, ‖1-m i‖ ≤ 30*η) :
    ‖∑ i ∈ range N, F i*G i*H i*(1-m i^2)‖ ≤ (2*t+60*η*K)*(3*K) := by
  let p : ℝ := 5/2
  let A (i : ℕ) := ‖F i‖^p + ‖G i‖^p + ‖H i‖^p
  have hA i : 0 ≤ A i := by dsimp [A]; positivity
  have hsum : ∑ i ∈ range N, A i ≤ 3*K := by
    dsimp [A,p]
    rw [sum_add_distrib, sum_add_distrib]
    linarith
  have hp i (hi : i ∈ range N) : Real.sqrt ‖F i‖ ≤ K := by
    by_cases h : ‖F i‖ ≤ 1
    · exact (show Real.sqrt ‖F i‖ ≤ 1 by simpa using Real.sqrt_le_sqrt h).trans hK
    · have hx := le_of_not_ge h
      have hh : Real.sqrt ‖F i‖ ≤ ‖F i‖^p := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [p])
      exact hh.trans ((single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (F j)) p) hi).trans hF)
  have hterm i (hi : i ∈ range N) : ‖F i*G i*H i*(1-m i^2)‖ ≤ (2*t+60*η*K)*A i := by
    have hn : ‖1+m i‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hm i])
    have hn' : ‖1-m i^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith [sq_nonneg (1-‖m i‖),mul_self_le_mul_self (norm_nonneg (m i)) (hm i)])
    have hf : Real.sqrt ‖F i‖*‖1-m i^2‖ ≤ 2*t+60*η*K := by
      by_cases hh : i ∈ Ω
      · have hdiff : ‖1-m i^2‖ ≤ 60*η := by
          rw [show (1:ℂ)-m i^2 = (1-m i)*(1+m i) by ring, norm_mul]
          nlinarith [mul_le_mul (hbig i hh) hn (norm_nonneg _) (show 0 ≤ 30*η by positivity)]
        nlinarith [mul_le_mul (hp i hi) hdiff (norm_nonneg _) (show 0 ≤ K by linarith)]
      · have hs : Real.sqrt ‖F i‖ ≤ t := by simpa [Real.sqrt_sq ht.le] using Real.sqrt_le_sqrt (hsmall i hi hh)
        nlinarith [mul_le_mul hs hn' (norm_nonneg _) ht.le, mul_nonneg hη.le (show 0 ≤ K by linarith)]
    simp only [norm_mul]
    calc _ = (Real.sqrt ‖F i‖ * ‖1-m i^2‖)*(Real.sqrt ‖F i‖*‖G i‖*‖H i‖) := by
               nlinarith only [show (Real.sqrt ‖F i‖)^2*‖G i‖*‖H i‖*‖1-m i^2‖ = ‖F i‖*‖G i‖*‖H i‖*‖1-m i^2‖ by rw [Real.sq_sqrt (norm_nonneg _)]]
         _ ≤ _ := mul_le_mul hf (half_product_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
  calc _ ≤ _ := norm_sum_le _ _
       _ ≤ _ := sum_le_sum hterm
       _ = _ := (mul_sum _ _ _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)


/-- Matomäki and Shao, Theorem 2.3 on page 4 and its proof on page 8.
The cutoff depends on the first function. The two remaining functions may
then be chosen freely subject to the three stated estimates. -/
theorem ternary_transference : MSThm23 := by
  intro K δ hK hδ
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let t := δ^3/(10000*K)
  let η := min (1/40:ℝ) (t/(60*K))
  have ht : 0 < t := by dsimp [t]; positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1/20 := (min_le_left _ _).trans_lt (by norm_num)
  have hηt := (le_div_iff₀ (show 0 < 60*K by positivity)).mp (min_le_right (1/40:ℝ) (t/(60*K)))
  have hparam : (2*t+60*η*K)*(3*K) ≤ δ^3/200 := by
    have htK : t*(10000*K) = δ^3 := by dsimp [t]; field_simp
    change η*(60*K) ≤ t at hηt
    nlinarith [mul_le_mul_of_nonneg_right hηt hK0.le, pow_pos hδ 3]
  let k := ⌈K / (t^2)^((5:ℝ)/2)⌉₊+1
  obtain ⟨Cc,HC⟩ := paper_smooth_cutoff_input k η hη (by linarith)
  refine ⟨η,hη,hη1,k,Cc,200,?_⟩
  intro N hN f₁ hf₁
  have hN0 : 0 < N := by omega
  letI : NeZero N := ⟨hN0.ne'⟩
  let S := (range N).filter (fun i => t^2 ≤ ‖fhat N f₁ i‖)
  let p : ℝ := 5/2
  let good := ∑ i ∈ range N, ‖fhat N f₁ i‖^p ≤ K
  let Ω := insert (1%N) (if good then S else ∅)
  have hΩ : Ω ⊆ range N := by
    apply insert_subset (mem_range.mpr (Nat.mod_lt _ hN0))
    split_ifs
    · exact filter_subset _ _
    · exact empty_subset _
  have hΩc : Ω.card ≤ k := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    split_ifs with h
    · have hsmall : (S.card:ℝ)*(t^2)^p ≤ K := by
        calc _ = ∑ _i ∈ S, (t^2)^p := by simp
             _ ≤ ∑ i ∈ S, ‖fhat N f₁ i‖^p := sum_le_sum fun i hi =>
               Real.rpow_le_rpow (sq_nonneg _) (mem_filter.mp hi).2 (by norm_num [p])
             _ ≤ ∑ i ∈ range N, ‖fhat N f₁ i‖^p :=
               sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
             _ ≤ _ := h
      exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos (sq_pos_of_pos ht) p)).mpr hsmall).trans (Nat.le_ceil _)
    · simp
  obtain ⟨χ,hχ,hCc⟩ := HC N hN0 Ω hΩ hΩc
  refine ⟨Ω,hΩ,mem_insert_self _ _,hΩc,χ,hχ,hCc,?_⟩
  intro f₂ f₃ hf₂ hf₃ hloc hmass hmom
  obtain ⟨h1,h2,h3⟩ := hmom
  have hgood : good := h1
  have hχpos := chiNorm_pos hη hχ
  let g (f : ℕ → ℝ) (n : ℕ) := (chiNorm N χ)⁻¹ * conv N f (fun k => χ k) n
  let m (ξ : ℕ) := fhat N (fun k => χ k) ξ / (chiNorm N χ : ℂ)
  have hgp (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (n : ℕ) : 0 ≤ g f n :=
    mul_nonneg (inv_nonneg.mpr hχpos.le) (conv_nonneg N f _ hf (fun k => hχ.1 k) n)
  have hlocal (n : ℕ) (hlo : (N:ℝ)/4 ≤ n) (hhi : (n:ℝ) < N/2) : δ ≤ g f₂ n ∧ δ ≤ g f₃ n := by
    have h := hloc n (by simpa using hlo) (by simpa using hhi)
    dsimp [g]
    rw [conv_cutoff_eq N hN0 f₂ χ hχ.2.2.1, conv_cutoff_eq N hN0 f₃ χ hχ.2.2.1,
      inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hχpos, le_div_iff₀ hχpos]
    exact h
  have hlower := smooth_triple_lower N hN δ hδ f₁ (g f₂) (g f₃) hf₁ (hgp _ hf₂) (hgp _ hf₃) hlocal hmass
  have hat (f : ℕ → ℝ) (ξ : ℕ) : fhat N (g f) ξ = fhat N f ξ * m ξ := by
    dsimp [g,m]
    rw [fhat_real_smul, fhat_conv]
    push_cast
    ring
  have hnorm := smoothing_spectral_error N (fhat N f₁) (fhat N f₂) (fhat N f₃) m Ω hK ht hη h1 h2 h3
    (fun i => chi_fourier_norm_le hη hχ i)
    (fun i hi hh => by
      by_contra! ht'
      exact hh (mem_insert_of_mem (by rw [if_pos hgood]; exact mem_filter.mpr ⟨hi,ht'.le⟩)))
    (fun i hi => chi_fourier_defect hN0 hη (by linarith) hχ hi)
  have heq : ((conv3 N f₁ f₂ f₃ N - conv3 N f₁ (g f₂) (g f₃) N : ℝ) : ℂ) =
      ∑ i ∈ range N, fhat N f₁ i*fhat N f₂ i*fhat N f₃ i*(1-m i^2) := by
    rw [Complex.ofReal_sub, conv3_fourier, conv3_fourier, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hat,hat]
    ring
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  linarith [(abs_le.mp (hnorm.trans hparam)).1]

#print axioms ternary_transference

end LeanLab.Teravainen2016.TernaryTransference
