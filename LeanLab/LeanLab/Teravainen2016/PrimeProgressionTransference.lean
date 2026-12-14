import LeanLab.Teravainen2016.ProgressionNormalization
import LeanLab.Teravainen2016.DenseModularSplit
import LeanLab.Teravainen2016.EnvelopingUniformity
import LeanLab.Teravainen2016.RelativeProgressions
open Finset Filter
open scoped Classical
namespace LeanLab.Teravainen2016

private noncomputable def compressed (A : Set ℕ) (N W B L p : ℕ) : Finset ℕ :=
  (range p).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ N < 3*(W*m+B) ∧
    3*(W*m+B) < 2*N ∧ W*m+B ∈ A)

/-- Passing to the compressed middle third loses only the endpoints. -/
private theorem compression_count (A : Set ℕ) (N W B p : ℕ) (hW : 0 < W) (hB : B ≤ W)
    (hp : N/W ≤ p) :
    #{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ≤
      (compressed A N W B (N/W) p).card + 2*(W+2) := by
  let L := N/W
  let S := compressed A N W B L p
  let lo := Icc (N/3) (N/3+W+1)
  let hi := Icc (2*N/3-W-1) (2*N/3)
  have hWL : W*L ≤ N := Nat.mul_div_le N W
  have hWL' : N < W*L+W := by
    dsimp [L]
    have := Nat.div_add_mod N W
    have := Nat.mod_lt N hW
    omega
  have hsub : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ⊆
      (S.image (fun m => W*m+B) ∪ lo) ∪ hi := by
    intro n hn
    obtain ⟨_,hlo,hhi,hA,m,_,rfl⟩ := mem_filter.mp hn
    by_cases h1 : L < 3*m
    · by_cases h2 : 3*m < 2*L
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨m,mem_filter.mpr
          ⟨mem_range.mpr (by change L ≤ p at hp; omega),h1,h2,hlo,hhi,hA⟩,rfl⟩))
      · apply mem_union_right _ (mem_Icc.mpr ⟨?_,by omega⟩)
        have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h2)
        have h0 : 2*N ≤ 3*(W*m+B)+2*W := by nlinarith
        omega
    · apply mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,?_⟩))
      have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h1)
      have h0 : 3*(W*m+B) ≤ N+3*W := by nlinarith
      omega
  have h1 : lo.card ≤ W+2 := by simp [lo,Nat.card_Icc]; omega
  have h2 : hi.card ≤ W+2 := by simp [hi,Nat.card_Icc]; omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' := card_union_le (S.image (fun m => W*m+B)) lo
  have hh : (S.image (fun m => W*m+B)).card ≤ S.card := card_image_le
  change _ ≤ S.card+2*(W+2)
  omega

private theorem no_wrap {L p x y z : ℕ} (hp : L ≤ p) (hx : L < 3*x ∧ 3*x < 2*L)
    (hy : L < 3*y ∧ 3*y < 2*L) (hz : L < 3*z ∧ 3*z < 2*L)
    (he : (x : ZMod p) + z = 2*y) : x+z=2*y := by
  let d : ℤ := (x:ℤ)+z-2*y
  have hd : (p:ℤ) ∣ d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp
    dsimp [d]; push_cast; linear_combination he
  have h1 : -(p:ℤ) < d := by dsimp [d]; omega
  have h2 : d < (p:ℤ) := by dsimp [d]; omega
  have h3 : d.natAbs < (p:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd h3
  dsimp [d] at h0
  omega

private theorem nondiagonal {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (a c : ℝ)
    (ha : 0 ≤ a) (hc : a^3 < c*p)
    (H : c*(p:ℝ)^2 ≤ ∑ x : ZMod p, ∑ y : ZMod p,
        (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
          (if (2*y-x).val ∈ S then a else 0)) :
    ∃ x y : ZMod p, x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S ∧ (2*y-x).val ∈ S := by
  by_contra! hn
  have hxy (x y : ZMod p) :
      (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
        (if (2*y-x).val ∈ S then a else 0) ≤ if y=x then a^3 else 0 := by
    by_cases he : x=y
    · subst y; rw [if_pos rfl]; split_ifs <;> first | positivity | nlinarith [pow_nonneg ha 3]
    · specialize hn x y he
      split_ifs <;> simp_all
  have hsum := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => hxy x y
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [mul_lt_mul_of_pos_left hc hp]


private theorem eventual_log_small (r ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^r ≤ ε*N := by
  have h := ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ)<1)).bound hε)
  obtain ⟨N₀,H⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N₀,fun N hN => ?_⟩
  have hh := H N hN
  simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)] using hh

private theorem eventual_decay (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n:ℝ)^(-a) ≤ ε := by
  obtain ⟨n₀,H⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_lt_const hε)
  exact ⟨n₀,fun n hn => (H n hn).le⟩

private theorem amplitude_bound {w L N : ℕ} {r C u d : ℝ} (hu : u = (3:ℝ)/2)
    (hr : 0 ≤ r) (hC : 1 ≤ C) (hd : d = (r/2)^u/C)
    (hl : 0 < Real.log w) (hNL : Real.log N ≤ 2*Real.log L)
    {v : ℝ} (hv : 0 ≤ v) (h : r ≤ Real.log w*v) :
    (d*(Real.log N)^u/(Real.log w)^u)*C ≤ (Real.log L)^u*v^u := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  rw [hd]
  have ht : r/2 * Real.log N ≤ Real.log L*v*Real.log w := by
    have hh := mul_le_mul_of_nonneg_left hNL (show 0 ≤ r/2 by positivity)
    have hh' := mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg L)
    nlinarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_natCast_nonneg N)) ht (by rw [hu]; norm_num : 0 ≤ u)
  rw [Real.mul_rpow (by positivity) (Real.log_natCast_nonneg _),
    Real.mul_rpow (mul_nonneg (Real.log_natCast_nonneg _) hv) hl.le,
    Real.mul_rpow (Real.log_natCast_nonneg _) hv] at hpow
  have hw0 : 0 < Real.log w ^ u := Real.rpow_pos_of_pos hl _
  calc _ = ((r/2)^u*(Real.log N)^u)/(Real.log w)^u := by field_simp
       _ ≤ _ := (div_le_iff₀ hw0).mpr hpow

private theorem sufficient_mass {δ δ₁ d u : ℝ} {N W w p s : ℕ} (hd : 0 < d)
    (hW : 0 < W) (hw : 0 < Real.log w) (hN : 0 < Real.log N)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hp : (p:ℝ)*W ≤ 2*N)
    (hcount : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ s+ (2*(W+2):ℕ))
    (hlarge : (Real.log N)^u ≤ (δ₁*δ*Real.log w^u/(2*(2*(W+2):ℕ)*W))*N) :
    (δ₁*δ*d/4)*(p:ℝ) ≤ s*(d*(Real.log N)^u/(Real.log w)^u) := by
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hwr := Real.rpow_pos_of_pos hw u
  have hNr := Real.rpow_pos_of_pos hN u
  have hE : (0:ℝ)<(2*(W+2):ℕ) := by positivity
  let E : ℝ := (2*(W+2):ℕ)
  have he : 2*E*W*Real.log N^u ≤ δ₁*δ*Real.log w^u*N := by
    change _ ≤ (_/(2*E*W))*_ at hlarge
    rw [div_mul_eq_mul_div,le_div_iff₀ (by dsimp [E]; positivity)] at hlarge
    linarith
  rw [div_le_iff₀ (mul_pos hWr hNr)] at hcount
  change _ ≤ ((s:ℝ)+E)*_ at hcount
  have hbase : δ₁*δ*Real.log w^u*N ≤ 2*s*W*Real.log N^u := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hwr]
  have huu := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ₁*δ*d*Real.log w^u by positivity)
  have hvv := mul_le_mul_of_nonneg_right hbase hd.le
  apply le_of_mul_le_mul_right (a:= (W:ℝ)) ?_ hWr
  nlinarith


set_option maxHeartbeats 1000000 in
/-- Teräväinen, Theorem 1.3, page 17, after display 4.6. -/
theorem prime_progression_transference : type_of% @leaf_transference_T13 := by
  intro A hA δ δ₁ hδ hδ1 hδ₁
  let u : ℝ := 3/2
  obtain ⟨r,hr,Hr⟩ := totient_log_lower
  obtain ⟨C₀,hC₀,HC⟩ := paper_enveloping_domination_input
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let d := (r/2)^u/C
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,hK,HK⟩ := paper_cross_scale_restriction_input ((5:ℝ)/2) (by norm_num)
  obtain ⟨c,τ,hc,hτ,p₀,H⟩ := RelativeRoth.relative_progressions (δ₁*δ*d/4) (max K 1) (by positivity) (le_max_right _ _)
  obtain ⟨U,hU,HU⟩ := enveloping_fourier_uniform
  have hε : 0 < τ/(2*U) := by positivity
  obtain ⟨w₀,hw₀⟩ := eventual_decay (1/2) _ (by norm_num) hε
  obtain ⟨p₁,hp₁⟩ := eventual_decay (1/5) _ (by norm_num) hε
  refine ⟨max (w₀:ℝ) 3,?_⟩
  intro w hw hw' B hB hBW ham hmass X
  let J := ⌊10/δ⌋₊
  let W := (WW J w).toNat
  let b := B.toNat
  have hJ : 5 ≤ J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast; linarith))
  have hw3 : 3 ≤ w := by exact_mod_cast (le_max_right (w₀:ℝ) 3).trans hw'
  have hw0 : w₀ ≤ w := by exact_mod_cast (le_max_left (w₀:ℝ) 3).trans hw'
  have hWz : 0 < WW J w := ham.1
  have hWe : (W:ℤ) = WW J w := Int.toNat_of_nonneg hWz.le
  have hbe : (b:ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hW : 0 < W := by exact_mod_cast (show (0:ℤ)<W by rw [hWe]; exact hWz)
  have hbW : b ≤ W := by exact_mod_cast (show (b:ℤ)≤W by rw [hWe,hbe]; exact hBW)
  have hBW' : B < WW J w := by
    apply lt_of_le_of_ne hBW
    intro e
    have hdiv : (6:ℤ)^3 ∣ 1 := (ham.2.2.1.isUnit_of_dvd' (e ▸ ham.2.1) ham.2.1).dvd
    norm_num at hdiv
  have hlw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1<w by omega))
  let v := (Nat.totient W:ℝ)/(WW J w:ℝ)
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hWz.le)
  have hrv : r ≤ Real.log w*v := Hr J w hw3
  let E : ℝ := (2*(W+2):ℕ)
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨N₀,H₀⟩ := eventual_log_small u (δ₁*δ*Real.log w^u/(2*E*W)) (by positivity)
  let k := (d/(Real.log w)^u)^3
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N₁,H₁⟩ := eventual_log_small (u*3) (c/(4*W*k)) (by positivity)
  let T := max (max (max p₀ p₁) (2*W+4)) 3
  obtain ⟨N,hNX,hcount⟩ := hmass (max (max (max N₀ N₁) (W*T)) X)
  let L := N/W
  have hL : T ≤ L := (Nat.le_div_iff_mul_le hW).mpr (by rw [Nat.mul_comm]; omega)
  have hL0 : 1 ≤ L := by dsimp [T] at hL; omega
  have hN0 : 1 < N := by
    have := (Nat.mul_div_le N W)
    change W*L ≤ N at this
    dsimp [T] at hL
    nlinarith
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN0)
  obtain ⟨p,hprime,hLp,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  letI : Fact p.Prime := ⟨hprime⟩
  have hNW : W*L ≤ N := Nat.mul_div_le _ _
  have hNW' : N < W*L+W := by dsimp [L]; have := Nat.div_add_mod N W; have := Nat.mod_lt N hW; omega
  have hNL : N ≤ L^2 := by
    have hLW : 2*W+4 ≤ L := by dsimp [T] at hL; omega
    nlinarith [Nat.mul_le_mul_right L hLW]
  have hlogNL : Real.log N ≤ 2*Real.log L := by
    have H := Real.log_le_log (by positivity : 0 < (N:ℝ)) (show (N:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hNL)
    simpa only [Real.log_pow,Nat.cast_ofNat] using H
  have hpW : (p:ℝ)*W ≤ 2*N := by
    exact_mod_cast (show p*W ≤ 2*N by nlinarith [Nat.mul_le_mul_right W hpL])
  have hNWp : N < 2*W*p := by nlinarith [Nat.mul_le_mul_left W hLp]
  let S := compressed A N W b L p
  have hei : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B} =
      {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+b} := by
    ext n
    simp only [mem_filter, ← hWe,← hbe, ← Nat.cast_mul,← Nat.cast_add,Nat.cast_inj]
  have hcount' : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ S.card+E := by
    change _ ≤ (#{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B}:ℝ) at hcount
    rw [hei,← hWe] at hcount
    push_cast at hcount
    exact hcount.trans (by dsimp only [S,L,E]; exact_mod_cast compression_count A N W b p hW hbW hLp.le)
  let a := d*Real.log N^u/(Real.log w)^u
  have ha : 0 < a := by dsimp [a]; positivity
  let g (n : ℕ) := if n ∈ S then a else 0
  let f (x : ZMod p) := g x.val
  let ν (x : ZMod p) := envelopingBeta w (WW J w) B p x.val
  have hg n : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity
  have hdom (n : ℕ) : g n*C ≤ fW (WW J w) B L n := by
    by_cases hn : n ∈ S
    · obtain ⟨_,hm₁,hm₂,_,_,hmA⟩ := mem_filter.mp hn
      have hpstar := hA hmA
      obtain ⟨hpp,x,y,hxy,hp⟩ := hpstar
      have hy : Good (WW J w*n+B) := by
        rw [← hWe,← hbe,← Nat.cast_mul,← Nat.cast_add]
        refine ⟨by exact_mod_cast hpp.pos,by change (Int.toNat ((W*n+b:ℕ):ℤ)).Prime; simpa only [Int.toNat_natCast] using hpp,x,y,by linarith,0,?_⟩
        simp [hxy]
      have hwin : (L:ℝ)/3 < n ∧ (n:ℝ)<2*L/3 := by
        constructor
        · rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : L<n*3)
        · rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : n*3<2*L)
      rw [show g n = a by simp [g,hn],fW,if_pos ⟨hwin.1,hwin.2,hy⟩]
      exact amplitude_bound rfl hr.le hC rfl hlw hlogNL hv hrv
    · simpa [g,hn] using fW_nonneg (WW J w) B hWz L n
  have hgW n : g n ≤ fW (WW J w) B L n :=
    (by simpa using mul_le_mul_of_nonneg_left hC (hg n) : g n ≤ g n*C).trans (hdom n)
  have hft (h : ℕ → ℝ) (ξ : ZMod p) :
      normalizedDFT (fun x : ZMod p => (h x.val:ℂ)) ξ = fhat p h ξ.val := by
    rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val]
  have hF : ∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ max K 1 := by
    simp only [f,hft]
    rw [sum_zmod_val (fun i => ‖fhat p g i‖^((5:ℝ)/2))]
    exact (HK J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL g hg (fun n _ => hgW n)).trans (le_max_left _ _)
  have hν ξ : ‖normalizedDFT (fun x => (ν x:ℂ)) ξ - (if ξ=0 then 1 else 0)‖ ≤ τ := by
    rw [show normalizedDFT (fun x => (ν x:ℂ)) ξ = _ from hft _ ξ]
    have hh := HU J w hJ hw B (by omega) hBW' ham p (by omega) ξ.val ξ.val_lt
    simp only [ZMod.val_eq_zero] at hh
    refine hh.trans ?_
    have h1 := hw₀ w hw0
    have h2 := hp₁ p (by dsimp [T] at hL; omega)
    rw [le_div_iff₀ (by positivity)] at h1 h2
    convert (show U*((w:ℝ)^(-(1/2:ℝ))+(p:ℝ)^(-(1/5:ℝ))) ≤ τ by linarith) using 1 <;> norm_num
  have hfv x : 0 ≤ f x ∧ f x ≤ ν x := by
    refine ⟨hg _,?_⟩
    have h := HC J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL x.val x.val_lt
    have hβ := envelopingBeta_nonneg w (WW J w) B p x.val
    have hh := mul_le_mul_of_nonneg_left (min_le_left (envelopingBeta w (WW J w) B p x.val) (envelopingCap p)) hC₀.le
    have h' := (hdom x.val).trans (h.trans (hh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hβ)))
    exact le_of_mul_le_mul_right (by simpa [mul_comm,C,ν,f] using h') hC0
  have hfsum : ∑ x, f x = S.card*a := by
    unfold f; rw [sum_zmod_val]; dsimp [g]; rw [← sum_filter]
    have heq : (range p).filter (fun n => n ∈ S) = S :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
    rw [heq]; simp
  have hden : (δ₁*δ*d/4)*(p:ℝ) ≤ ∑ x, f x := by
    rw [hfsum]
    exact sufficient_mass hd hW hlw hlN hδ hδ₁ hpW hcount' (H₀ N (by omega))
  have Hmain := H p (by dsimp [T] at hL; omega) f ν hfv hden hF hν
  have ha3 : a^3 < c*p := by
    have hh := H₁ N (by omega)
    have hea : a^3 = k*Real.log N^(u*3) := by
      rw [show a = (d/Real.log w^u)*Real.log N^u by dsimp [a]; ring, mul_pow,← Real.rpow_mul_natCast hlN.le u 3]; norm_num [k]
    rw [hea]
    have hh2 : Real.log N^(u*3)*(4*W*k) ≤ c*N := (le_div_iff₀ (by positivity)).mp (hh.trans_eq (by ring))
    have hn : (N:ℝ)<2*W*p := by exact_mod_cast hNWp
    exact lt_of_mul_lt_mul_left (a:= (4:ℝ)*W) (by nlinarith [mul_lt_mul_of_pos_left hn hc]) (by positivity)
  obtain ⟨x,y,hne,hx,hy,hz⟩ := nondiagonal S a c ha.le ha3 Hmain
  let z := 2*y-x
  obtain ⟨_,hx₁,hx₂,hx₃,hx₄,hxA⟩ := mem_filter.mp hx
  obtain ⟨_,hy₁,hy₂,hy₃,hy₄,hyA⟩ := mem_filter.mp hy
  obtain ⟨_,hz₁,hz₂,hz₃,hz₄,hzA⟩ := mem_filter.mp hz
  have hxz : x.val+z.val = 2*y.val := no_wrap hLp.le ⟨hx₁,hx₂⟩ ⟨hy₁,hy₂⟩ ⟨hz₁,hz₂⟩ (by simp [z])
  refine ⟨N,W*x.val+b,W*y.val+b,W*z.val+b,by omega,hxA,hyA,hzA,hx₃,hx₄,hy₃,hy₄,hz₃,hz₄,?_,?_⟩
  · intro he
    exact hne (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hW (by omega)))
  · have e : W*x.val+b+(W*z.val+b)=2*(W*y.val+b) := by rw [show W*x.val+b+(W*z.val+b)=W*(x.val+z.val)+2*b by ring,hxz]; ring
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod N)) e

#print axioms prime_progression_transference
end LeanLab.Teravainen2016
