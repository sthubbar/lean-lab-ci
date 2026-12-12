/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SingularLower1122d
import LeanLab.PNTSieve.MertensProduct

open Finset Filter Asymptotics
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The lower bound for the totient factor in the normalization of the
progression weight on page 17. The Euler product agrees with the full product
up to w, so the elementary Mertens bound gives an absolute constant. -/
theorem totient_ratio_log_lower {J w : ℕ} (hJ : 5 ≤ J) (hw : 5 ≤ w) :
    Real.exp (-16) ≤ Real.log w * ((Nat.totient (WW J w).toNat:ℝ) / WW J w) := by
  have hW : 0 < WW J w := Wmod_pos (fun r hr => (Sw_spec w r hr).1)
  have hn : (WW J w).toNat ≠ 0 := by omega
  have he : (((WW J w).toNat : ℕ):ℝ) = (WW J w:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hW.le)
  have hφ := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors (WW J w).toNat)
  push_cast at hφ
  rw [hφ,he,mul_div_cancel_left₀ _ (by exact_mod_cast hW.ne' : (WW J w:ℝ) ≠ 0)]
  have hset : (WW J w).toNat.primeFactors = (Icc 1 w).filter Nat.Prime := by
    rw [SingularLower1122d.WW_primeFactors hJ]
    ext p
    simp only [mem_insert,Sw,mem_filter,mem_Icc]
    constructor
    · rintro (rfl|rfl|⟨⟨hp,hpw⟩,hprime⟩)
      · exact ⟨⟨by decide,by omega⟩,by decide⟩
      · exact ⟨⟨by decide,by omega⟩,by decide⟩
      · exact ⟨⟨by omega,hpw⟩,hprime⟩
    · rintro ⟨⟨_,hpw⟩,hprime⟩
      by_cases hp : 5 ≤ p
      · exact Or.inr (Or.inr ⟨⟨hp,hpw⟩,hprime⟩)
      · interval_cases p <;> norm_num at *
  rw [hset]
  have H := LeanLab.PNTSieve.Mertens.mertens_product_ge w (by omega)
  have hlog : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  simpa only [one_div,mul_comm] using (div_le_iff₀ hlog).mp H

/-- Counting under the affine change of variable in Teräväinen, page 17,
display 4.6. At an odd scale within one of N/W, at most ten representatives
are lost by imposing both middle third conditions. -/
theorem affine_middle_count (A : Set ℕ) {N W B L : ℕ} (hW : 0 < W) (hB : B ≤ W)
    (hlo : W*L ≤ N+W) (hhi : N ≤ W*L+W) :
    ((range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧
      ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B).card ≤
    ((range L).filter fun m => L < 3*m ∧ 3*m < 2*L ∧
      N < 3*(W*m+B) ∧ 3*(W*m+B) < 2*N ∧ W*m+B ∈ A).card + 10 := by
  classical
  let S := (range L).filter fun m => L < 3*m ∧ 3*m < 2*L ∧
    N < 3*(W*m+B) ∧ 3*(W*m+B) < 2*N ∧ W*m+B ∈ A
  let lo := Icc (L/3-2) (L/3)
  let hi := Icc (2*L/3) (2*L/3+3)
  let T := (range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧
    ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B
  have hsub : T ⊆ ((S ∪ lo) ∪ hi).image (fun m => W*m+B) := by
    intro n hn
    obtain ⟨hn₁,hn₂,hnA,m,_,rfl⟩ := (mem_filter.mp hn).2
    refine mem_image.mpr ⟨m,?_,rfl⟩
    have hleft : L < 3*m+5 := by
      by_contra! hh
      have h := Nat.mul_le_mul_left W hh
      nlinarith
    have hright : 3*m < 2*L+3 := by
      by_contra! hh
      have h := Nat.mul_le_mul_left W hh
      nlinarith
    by_cases h1 : L < 3*m
    · by_cases h2 : 3*m < 2*L
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_range.mpr (by omega),h1,h2,hn₁,hn₂,hnA⟩))
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩))
  have htotal := (card_le_card hsub).trans card_image_le
  have h1 := card_union_le S lo
  have h2 := card_union_le (S ∪ lo) hi
  have hlo' : lo.card ≤ 3 := by dsimp [lo];rw [Nat.card_Icc];omega
  have hhi' : hi.card ≤ 4 := by dsimp [hi];rw [Nat.card_Icc];omega
  change T.card ≤ S.card+10
  omega

/-- The density lower bound after dividing by W and discarding the boundary
points on page 17. The constants are uniform in w. The size threshold may
depend on the modulus. -/
theorem class_density_after_rescaling {J w : ℕ} (hJ : 5 ≤ J) (hw : 5 ≤ w) {a : ℝ} (ha : 0 < a) :
    let W := (WW J w).toNat
    let r := (3:ℝ)/2
    ∃ N₀ : ℕ, ∀ {N L S T : ℕ}, N₀ ≤ N → W*L ≤ N+W → N ≤ W*L+W →
      a * Real.log w ^ r * N / ((W:ℝ)*Real.log N ^ r) ≤ T → T ≤ S+10 →
      (a/4 * (Real.exp (-16)/2)^r) * L ≤
        Real.log L ^ r * ((Nat.totient W:ℝ)/W)^r * S := by
  dsimp only
  let W := (WW J w).toNat
  let r := (3:ℝ)/2
  have hWz : (W:ℤ) = WW J w := (SingularLower1122d.WW_facts hJ).1
  have hWn : 0 < W := by have h := Wmod_pos (fun p hp => (Sw_spec w p hp).1) (J := J); change 0 < WW J w at h; omega
  have hW : (0:ℝ) < W := by exact_mod_cast hWn
  have hwlog : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have har : 0 < a*Real.log w^r := mul_pos ha (Real.rpow_pos_of_pos hwlog _)
  have hh := (isLittleO_log_rpow_rpow_atTop r (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < a*Real.log w^r/(20*W) by positivity)
  obtain ⟨N₁,H⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hh)
  refine ⟨max N₁ ((2*W+2)^2),?_⟩
  intro N L S T hN hlo hhi hcard hST
  have hNbig := (le_max_right N₁ ((2*W+2)^2)).trans hN
  have hN0 : 1 < N := by nlinarith [sq_nonneg (2*W)]
  have hLW : W+1 ≤ L := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left W (show L ≤ W by omega)
    nlinarith
  have hNle : N ≤ L^2 := by
    have hh := Nat.mul_le_mul_right (L+1) (show W ≤ L-1 by omega)
    have hL0 : 1 ≤ L := by omega
    have hl : (L-1)*(L+1)+1 = L^2 := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hL0
      rw [hu];simp;ring
    nlinarith
  have hL2 : 1 < L := by omega
  have hNlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN0)
  have hLlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL2)
  have hlogs : Real.log N ≤ 2*Real.log L := calc
    _ ≤ Real.log ((L:ℝ)^2) := Real.log_le_log (by positivity) (by exact_mod_cast hNle)
    _ = _ := by rw [Real.log_pow];norm_num
  have hNpos : (0:ℝ) < N := by positivity
  have hNW : W ≤ N := by nlinarith
  change W*L ≤ N+W at hlo
  have hWL : (W:ℝ)*L ≤ 2*N := by exact_mod_cast (show W*L ≤ 2*N by omega)
  have hlogr := Real.rpow_pos_of_pos hNlog r
  have hb := H N ((le_max_left _ _).trans hN)
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.rpow_nonneg hNlog.le _),
    abs_of_nonneg hNpos.le] at hb
  have hbig : 20*(W:ℝ)*Real.log N^r ≤ a*Real.log w^r*N := by
    have hh := (le_div_iff₀ (by positivity : 0 < 20*(W:ℝ))).mp
      (show Real.log N^r ≤ (a*Real.log w^r*N)/(20*W) by convert hb using 1;ring)
    linarith
  have hcnt := (div_le_iff₀ (mul_pos hW hlogr)).mp hcard
  have hSTr : (T:ℝ) ≤ S+10 := by exact_mod_cast hST
  have hs : a*Real.log w^r*L ≤ 4*(S:ℝ)*Real.log N^r := by
    have h1 := mul_le_mul_of_nonneg_right hSTr (mul_nonneg hW.le hlogr.le)
    have h2 := mul_le_mul_of_nonneg_left hWL har.le
    apply le_of_mul_le_mul_left (a := (W:ℝ)) _ hW
    nlinarith
  have hr : 0 ≤ r := by norm_num [r]
  have hlogbound : Real.log N^r ≤ (2:ℝ)^r*Real.log L^r := by
    rw [← Real.mul_rpow (by norm_num) hLlog.le]
    exact Real.rpow_le_rpow hNlog.le hlogs hr
  let φ := (Nat.totient W:ℝ)/W
  have hφ : 0 ≤ φ := div_nonneg (Nat.cast_nonneg _) hW.le
  have htot : Real.exp (-16) ≤ Real.log w * φ := by
    have ht := totient_ratio_log_lower hJ hw
    have hh : (WW J w:ℝ) = W := by exact_mod_cast hWz.symm
    rwa [hh] at ht
  have hh := Real.rpow_le_rpow (Real.exp_pos _).le htot hr
  rw [Real.mul_rpow hwlog.le hφ] at hh
  have hprod := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hφ r)
  have hlogs' := mul_le_mul_of_nonneg_left hlogbound (by positivity : (0:ℝ) ≤ 4*S)
  have hlarge := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a*(L:ℝ))
  have hlast := mul_le_mul_of_nonneg_right hlogs' (Real.rpow_nonneg hφ r)
  change _ ≤ Real.log L^r*φ^r*S
  rw [Real.div_rpow (Real.exp_pos _).le (by norm_num)]
  change a/4*(Real.exp (-16)^r/(2:ℝ)^r)*L ≤ _
  rw [show a/4*(Real.exp (-16)^r/(2:ℝ)^r)*L = (a*Real.exp (-16)^r*L/4)/(2:ℝ)^r by ring]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^r)).mpr
  nlinarith

end LeanLab.Teravainen2016
