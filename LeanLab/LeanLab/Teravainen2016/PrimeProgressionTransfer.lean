/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SparseProgressionModels
import LeanLab.Teravainen2016.SelbergUniformity
import LeanLab.Teravainen2016.SelbergRestrictionProof
import LeanLab.Teravainen2016.ProgressionResidueDensity
import LeanLab.Teravainen2016.DenseModularSplit

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The transference step on a normalized residue class on page 17. At a
fixed positive density, a function below the prime weight on a sufficiently
large odd cyclic group contains a nontrivial progression in its support. -/
theorem progression_in_prime_weight {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₀ : ℝ, ∃ N₀ : ℕ, ∀ {J w N : ℕ} [NeZero N], 5 ≤ J → wBig ≤ w → w₀ ≤ w →
      N₀ ≤ N → Nat.Coprime 2 N → ∀ {b : ℤ}, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → (∀ n < N, f n ≤ fW (WW J w) b N n) →
      δ*N ≤ ∑ n ∈ range N, f n →
      ∃ x d : ZMod N, d ≠ 0 ∧ 0 < f (x-d).val ∧ 0 < f x.val ∧ 0 < f (x+d).val := by
  obtain ⟨d,hd,Hd⟩ := cross_scale_prime_domination
  let A := max d 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  obtain ⟨K,hK,HK⟩ := cross_scale_prime_restriction ((5:ℝ)/2) (by norm_num)
  obtain ⟨η,c,hη,hc,HR⟩ := sparse_weighted_progressions (δ := δ/A) (by positivity) hK
  obtain ⟨D,hD,HU⟩ := raw_selberg_fourier_uniform
  let E := envelopingGrowthConstant (1/6)
  have hE : 0 < E := envelopingGrowthConstant_pos (by norm_num)
  refine ⟨(D/η)^2,⌈(E^3/c)^2⌉₊+1,?_⟩
  intro J w N _ hJ hw hw₀ hN₀ hodd b hb hbW hamen f hf hfw hmean
  have hN := NeZero.pos N
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hwpos : (0:ℝ) < w := (Real.rpow_pos_of_pos (by norm_num : 0 < (10:ℝ)) _).trans_le hw
  have htol : D*(w:ℝ)^(-(1:ℝ)/2) ≤ η := by
    have hs : D/η ≤ Real.sqrt w := (Real.le_sqrt (by positivity) hwpos.le).mpr hw₀
    rw [show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg hwpos.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
      div_le_iff₀ (Real.sqrt_pos.mpr hwpos)]
    linarith [(div_le_iff₀ hη).mp hs]
  let g := fun n => f n / A
  have hg (n) : 0 ≤ g n := div_nonneg (hf n) hA.le
  have hgf (n) : g n ≤ f n := div_le_self (hf n) hA1
  have hgW (n) (hn : n < N) : g n ≤ fW (WW J w) b N n := (hgf n).trans (hfw n hn)
  let ν := fun x : ZMod N => envelopingBeta w (WW J w) b N x.val
  have hdom (x : ZMod N) : g x.val ≤ ν x := by
    apply (div_le_iff₀ hA).mpr
    have hβ := restrictionBeta_nonneg w (WW J w) b N x.val
    have hβ' : restrictionBeta w (WW J w) b N x.val ≤ ν x := min_le_left _ _
    exact (hfw _ x.val_lt).trans ((Hd J w hJ hw b hb hbW hamen N N hN le_rfl (by omega) _ x.val_lt).trans
      (by rw [mul_comm (ν x)]; exact mul_le_mul (le_max_left _ _) hβ' hβ hA.le))
  have hν (ξ : ZMod N) : ‖normalizedDFT (fun x => (ν x:ℂ)) ξ -
      (if ξ = 0 then 1 else 0)‖ ≤ η := by
    have hh := (HU hJ hw hb hbW hamen hN ξ.val ξ.val_lt).trans htol
    rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val] at hh
    simpa [ν,ZMod.val_eq_zero] using hh
  have hm : δ/A * N ≤ ∑ x : ZMod N, g x.val := by
    rw [sum_zmod_val]; dsimp [g]; rw [← sum_div]
    calc _ = δ*N/A := by ring
         _ ≤ _ := div_le_div_of_nonneg_right hmean hA.le
  have hmoment := HK J w hJ hw b hb hbW hamen N N hN le_rfl (by omega) g hg hgW
  rw [← sum_zmod_val (fun ξ => ‖fhat N g ξ‖^((5:ℝ)/2))] at hmoment
  simp_rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val] at hmoment
  have hprog := HR hodd (fun x => g x.val) ν (fun x => ⟨hg _,hdom x⟩) hm hν hmoment
  have hscale : E^3/c < Real.sqrt N := by
    apply (Real.lt_sqrt (by positivity)).mpr
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈(E^3/c)^2⌉₊ < N by omega))
  have hcap : (envelopingCap N)^3 < c*N := calc
    _ ≤ (E*(N:ℝ)^((1:ℝ)/6))^3 :=
      pow_le_pow_left₀ (envelopingCap_nonneg _) (envelopingCap_le_rpow (by norm_num) hN) _
    _ = E^3*Real.sqrt N := by
      rw [mul_pow,← Real.rpow_mul_natCast hNr.le,Real.sqrt_eq_rpow]
      norm_num
    _ < c*Real.sqrt N*Real.sqrt N := mul_lt_mul_of_pos_right
      (by linarith [(div_lt_iff₀ hc).mp hscale]) (Real.sqrt_pos.mpr hNr)
    _ = c*N := by rw [mul_assoc,Real.mul_self_sqrt hNr.le]
  have hdiag : (Fintype.card (ZMod N):ℝ)*(envelopingCap N)^3 < c*(N:ℝ)^2 := by
    rw [ZMod.card]; nlinarith [mul_lt_mul_of_pos_left hcap hNr]
  have hWpos : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
  obtain ⟨x,d',hd',hl,hm',hr⟩ := nontrivial_progression_of_weight (fun x : ZMod N => g x.val)
    (fun x => ⟨hg _,(hgW _ x.val_lt).trans (fW_le_envelopingCap hWpos hN le_rfl _)⟩) (hdiag.trans_le hprog)
  exact ⟨x,d',hd',hl.trans_le (hgf _),hm'.trans_le (hgf _),hr.trans_le (hgf _)⟩

/-- Teräväinen, page 17. The lower class count in display 4.6 supplies the
mean after the affine change of variables. The odd modulus, diagonal bound
and small Fourier error give a nontrivial progression in the original class. -/
theorem modular_progressions_from_class_count : type_of% @leaf_transference_T13 := by
  classical
  intro A hA δ δ₁ hδ hδ1 hδ₁
  let J := ⌊10/δ⌋₊
  have hJ : 5 ≤ J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast;linarith))
  let a := δ₁*δ
  let r := (3:ℝ)/2
  let δ' := a/4*(Real.exp (-16)/2)^r
  have ha : 0 < a := mul_pos hδ₁ hδ
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  obtain ⟨w₀,L₀,HP⟩ := progression_in_prime_weight hδ'
  refine ⟨max 5 w₀,?_⟩
  intro w hw hw₀ b hb hbW ham H X
  have hw5 : 5 ≤ w := by exact_mod_cast (le_max_left (5:ℝ) w₀).trans hw₀
  let W := (WW J w).toNat
  let B := b.toNat
  have hWz : (W:ℤ) = WW J w := (SingularLower1122d.WW_facts hJ).1
  have hBz : (B:ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hW : 0 < W := by have hh : 1 ≤ WW J w := ham.1; omega
  have hBW : B ≤ W := by exact_mod_cast (show (B:ℤ) ≤ (W:ℤ) by rw [hBz,hWz];exact hbW)
  have hb' : b < WW J w := lt_of_le_of_ne hbW (by
    intro he
    have h2 : (2:ℤ) ∣ WW J w := by
      rw [← hWz]; exact_mod_cast (SingularLower1122d.WW_facts hJ).2.1
    exact (by norm_num [Int.isUnit_iff] : ¬ IsUnit (2:ℤ)) (ham.2.2.1.isUnit_of_dvd' (he ▸ h2) h2))
  obtain ⟨N₀,HD⟩ := class_density_after_rescaling (J := J) hJ hw5 ha
  obtain ⟨N,hN,HC⟩ := H (max X (max N₀ ((2*W)*(L₀+1))))
  have hNX := (le_max_left _ _).trans hN
  have hN₀ := (le_max_left N₀ _).trans ((le_max_right _ _).trans hN)
  have hNbig := (le_max_right N₀ _).trans ((le_max_right X _).trans hN)
  let u := N/(2*W)
  let L := 2*u+1
  have hL : 0 < L := Nat.succ_pos _
  let : NeZero L := ⟨hL.ne'⟩
  have hLW : L₀ ≤ L := by
    have hu : L₀+1 ≤ u := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hNbig)
    dsimp [L];omega
  have hodd : Nat.Coprime 2 L := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    dsimp [L];omega
  have hlu : W*L ≤ N+W ∧ N ≤ W*L+W := by
    have he := Nat.mod_add_div N (2*W)
    have hr := Nat.mod_lt N (by positivity : 0 < 2*W)
    change N%(2*W)+(2*W)*u = N at he
    have hprod : W*L = (2*W)*u+W := by dsimp [L];ring
    rw [hprod]; omega
  let S := (range L).filter fun m => L < 3*m ∧ 3*m < 2*L ∧
    N < 3*(W*m+B) ∧ 3*(W*m+B) < 2*N ∧ W*m+B ∈ A
  let T := (range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B
  have hT : a*Real.log w^r*N / ((W:ℝ)*Real.log N^r) ≤ T.card := by
    have he : (WW J w:ℝ) = W := by exact_mod_cast hWz.symm
    change δ₁*δ*Real.log w^r*N / ((WW J w:ℝ)*Real.log N^r) ≤ _ at HC
    rw [he] at HC
    apply HC.trans
    exact_mod_cast (card_le_card (show _ ⊆ T from by
      intro n hn
      obtain ⟨hn',h1,h2,hnA,m,hm,hnm⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn',h1,h2,hnA,m,hm,?_⟩
      rw [← hWz,← hBz] at hnm
      exact_mod_cast hnm))
  have hST : T.card ≤ S.card+10 := affine_middle_count A hW hBW hlu.1 hlu.2
  have hmass := HD hN₀ hlu.1 hlu.2 hT hST
  let pwt := Real.log L^r * ((Nat.totient W:ℝ)/W)^r
  let f := fun m => if m ∈ S then pwt else 0
  have hpwt : 0 ≤ pwt := mul_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
    (Real.rpow_nonneg (by positivity) _)
  have hf (m) : 0 ≤ f m := by dsimp [f];split_ifs <;> positivity
  have hfw (m) (_ : m < L) : f m ≤ fW (WW J w) b L m := by
    by_cases hm : m ∈ S
    · obtain ⟨h₁,h₂,_,_,hmA⟩ := (mem_filter.mp hm).2
      obtain ⟨hp,x,y,hxy,hpval⟩ := hA hmA
      have he : ((W*m+B:ℕ):ℤ) = WW J w*m+b := by push_cast;rw [hWz,hBz]
      have hgood : Good (WW J w*m+b) := by
        rw [← he]
        refine ⟨by exact_mod_cast hp.pos,by simpa only [Int.toNat_natCast] using hp,x,y,by rw [hpval];ring,0,?_⟩
        simp [hxy]
      have hwreal : (WW J w:ℝ) = W := by exact_mod_cast hWz.symm
      have h₁' : (L:ℝ)/3 < m := by
        have h : (L:ℝ) < 3*m := by exact_mod_cast h₁
        linarith
      have h₂' : (m:ℝ) < 2*L/3 := by
        have h : 3*(m:ℝ) < 2*L := by exact_mod_cast h₂
        linarith
      simp [f,hm,fW,h₁',h₂',hgood,pwt,hwreal,W,r]
    · simp only [f,ite_eq_right hm]; exact fW_nonneg _ _ (by have hh : 1 ≤ WW J w := ham.1; omega) _ _
  have hfs : δ'*L ≤ ∑ m ∈ range L, f m := by
    have he : ∑ m ∈ range L, f m = (S.card:ℝ)*pwt := by
      simp only [f,← sum_filter]
      rw [filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),sum_const,nsmul_eq_mul]
    rw [he,mul_comm (S.card:ℝ) pwt]; exact hmass
  obtain ⟨x,d,hd,hl,hm,hr⟩ := HP hJ hw ((le_max_right _ _).trans hw₀) hLW hodd (by omega) hb' ham f hf hfw hfs
  have hmem (v : ZMod L) (hv : 0 < f v.val) : v.val ∈ S := by
    by_contra h
    simp [f,h] at hv
  let i := (x-d).val
  let j := x.val
  let k := (x+d).val
  have hi := (mem_filter.mp (hmem _ hl)).2
  have hj := (mem_filter.mp (hmem _ hm)).2
  have hk := (mem_filter.mp (hmem _ hr)).2
  have hmod : (i:ZMod L)+k = 2*j := by simp [i,j,k];ring
  have heq := middle_third_modEq_eq hi.1 hi.2.1 hj.1 hj.2.1 hk.1 hk.2.1 hmod
  have hij : i ≠ j := by
    intro hh
    have hx : x-d = x := ZMod.val_injective L hh
    exact hd (sub_eq_self.mp hx)
  refine ⟨N,W*i+B,W*j+B,W*k+B,hNX,hi.2.2.2.2,hj.2.2.2.2,hk.2.2.2.2,
    hi.2.2.1,hi.2.2.2.1,hj.2.2.1,hj.2.2.2.1,hk.2.2.1,hk.2.2.2.1,?_,?_⟩
  · intro hh; exact hij (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel hh))
  · have h : W*i+B+(W*k+B)=2*(W*j+B) := by nlinarith [congrArg (W*·) heq]
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod N)) h

end LeanLab.Teravainen2016
