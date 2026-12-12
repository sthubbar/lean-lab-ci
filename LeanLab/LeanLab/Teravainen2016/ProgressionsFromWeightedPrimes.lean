import LeanLab.Teravainen2016.AmenableCount
import LeanLab.Teravainen2016.PrimitivePrimeMass
import LeanLab.Teravainen2016.PrimeProgressionTransference

open Finset Real Filter
open scoped Classical
namespace LeanLab.Teravainen2016

private theorem residue_pigeonhole {N W : ℕ} (hW : 0<W) (h6 : (6:ℤ)^3 ∣ (W:ℤ)) (hN : 3*W ≤ N)
    (A : Set ℕ) (hA : A ⊆ PStar)
    (hT : ((range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n∈A)).Nonempty) :
    let S := (Icc (1:ℕ) W).filter (fun b : ℕ => Amenable (W:ℤ) (b:ℤ))
    ∃ b ∈ S, #{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n∈A} ≤ S.card *
      #{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n∈A ∧ ∃ m : ℕ, 1 ≤ m ∧ n=W*m+b} := by
  let T := (range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n∈A)
  let S := (Icc (1:ℕ) W).filter (fun b : ℕ => Amenable (W:ℤ) (b:ℤ))
  change ∃ b ∈ S, T.card ≤ S.card * _ 
  have hmap : (T:Set ℕ).MapsTo (fun n => n%W) S := by
    intro n hn
    obtain ⟨_,hn1,_,hnA⟩ := mem_filter.mp hn
    have hw' : W<n := by omega
    have ha := inPStar_amenable (hA hnA) (by exact_mod_cast hW : 1 ≤ (W:ℤ)) h6 (by exact_mod_cast hw')
    have hm' := amenable_add_mul ha (-(n/W:ℕ):ℤ)
    have he : (n:ℤ)+(W:ℤ)*(-(n/W:ℕ):ℤ) = (n%W:ℕ) := by
      have hh : (W:ℤ)*(n/W:ℕ)+(n%W:ℕ) = n := by exact_mod_cast Nat.div_add_mod n W
      linarith
    rw [he] at hm'
    have hn0 : n%W≠0 := by
      intro e
      rw [e,Nat.cast_zero] at hm'
      have hu : (6:ℤ)^3 ∣ 1 := (hm'.2.2.1.isUnit_of_dvd' (dvd_zero _) h6).dvd
      norm_num at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,(Nat.mod_lt _ hW).le⟩,hm'⟩
  obtain ⟨n,hn⟩ := hT
  have hS : S.Nonempty := ⟨n%W,hmap hn⟩
  let f b := (T.filter (fun n => n%W=b)).card
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image f hS
  refine ⟨b,hb,?_⟩
  have hsum : T.card ≤ S.card*f b := by
    calc _ = ∑ b ∈ S,f b := card_eq_sum_card_fiberwise hmap
         _ ≤ ∑ _i ∈ S,f b := sum_le_sum fun i hi => hmax i hi
         _ = _ := by simp
  refine hsum.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro n hn
  obtain ⟨hnT,hr⟩ := mem_filter.mp hn
  obtain ⟨hnR,hn1,hn2,hnA⟩ := mem_filter.mp hnT
  refine mem_filter.mpr ⟨hnR,hn1,hn2,hnA,n/W,(Nat.le_div_iff_mul_le hW).mpr (by omega),?_⟩
  rw [← hr]; exact (Nat.div_add_mod _ _).symm

private theorem multiply_density {a C δ v u N W P T K F : ℝ} (ha : 0<a) (hC : 0<C)
    (hδ : 0<δ) (hv : 0<v) (hu : 0<u) (hW : 0<W) (hF : 0≤F)
    (hP : a*N≤P*u) (hT : δ*P≤T) (hK : K*v≤C*W) (hM : T≤K*F) :
    a/C*δ*v*N/(W*u) ≤ F := by
  rw [div_le_iff₀ (mul_pos hW hu)]
  apply le_of_mul_le_mul_left (a:=C) _ hC
  have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg hδ.le hv.le)
  have h2 := mul_le_mul_of_nonneg_right hT (mul_nonneg hv.le hu.le)
  have h3 := mul_le_mul_of_nonneg_right hM (mul_nonneg hv.le hu.le)
  have h4 := mul_le_mul_of_nonneg_right hK (mul_nonneg hF hu.le)
  rw [show C*(a/C*δ*v*N) = a*δ*v*N by field_simp]
  linarith

/-- Display 4.6 follows from Proposition 3.2 with no other prime input. -/
theorem pigeonhole_of_weighted_primes (h32 : Prop32) : type_of% @leaf_pigeonhole_4_6_T13 := by
  obtain ⟨a,ha,N₀,HP⟩ := primitive_middle_third_of_prop32 h32
  obtain ⟨C,hC,HC⟩ := amenable_class_count
  refine ⟨a/C,div_pos ha hC,?_⟩
  intro A hA δ hδ hδ' hmid
  let J := ⌊10/δ⌋₊
  have hJ : 5≤J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast; linarith))
  refine ⟨3,?_⟩
  intro w hw hw3
  let W := (WW J w).toNat
  have hWz := WW_pos' J w
  have he : (W:ℤ) = WW J w := Int.toNat_of_nonneg hWz.le
  have hW : 0<W := by exact_mod_cast (show (0:ℤ)<W by rwa [he])
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have her : (W:ℝ) = (WW J w:ℝ) := by exact_mod_cast he
  have hlw : 0 < log w := log_pos (by linarith)
  obtain ⟨b₀,_,_,_,_,_,hb₀,_⟩ := amenable_pair_exists J w hJ
  have h6 : (6:ℤ)^3 ∣ W := by rw [he]; exact hb₀.2.1
  let S := (Icc (1:ℕ) W).filter (fun b : ℕ => Amenable (W:ℤ) (b:ℤ))
  let F (N b : ℕ) := (range N).filter (fun n => N<3*n ∧ 3*n<2*N ∧ n∈A ∧ ∃ m : ℕ, 1 ≤ m ∧ n=W*m+b)
  let R (b N : ℕ) := a/C*δ*(log w)^((3:ℝ)/2)*N/((W:ℝ)*(log N)^((3:ℝ)/2)) ≤ (F N b).card
  have hfreq : ∃ᶠ N in atTop, ∃ b ∈ S, R b N := by
    apply frequently_atTop.mpr
    intro X
    obtain ⟨N,hN,hD⟩ := hmid (max (max (max X N₀) (3*W)) 3)
    let T := (range N).filter (fun n => N<3*n ∧ 3*n<2*N ∧ n∈A)
    let P := (range N).filter (fun n => N<3*n ∧ 3*n<2*N ∧ n∈PStar)
    have hPN := HP N (by omega)
    change a*N ≤ (P.card:ℝ)*_ at hPN
    change δ*(P.card:ℝ) ≤ T.card at hD
    have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hlN : 0<log N := log_pos (by exact_mod_cast (show 1<N by omega))
    have hT : T.Nonempty := by
      apply card_pos.mp
      have hp : (0:ℝ)<P.card := by by_contra! h; nlinarith [mul_pos ha hNr,mul_nonpos_of_nonpos_of_nonneg h (rpow_nonneg hlN.le ((3:ℝ)/2))]
      exact_mod_cast (mul_pos hδ hp).trans_le hD
    obtain ⟨b,hb,Hb⟩ := residue_pigeonhole hW h6 (by omega : 3*W≤N) A hA hT
    refine ⟨N,by omega,b,hb,?_⟩
    have hS := HC J w hJ hw
    rw [← he] at hS
    push_cast at hS
    exact multiply_density ha hC hδ (rpow_pos_of_pos hlw _) (rpow_pos_of_pos hlN _) hWr
      (Nat.cast_nonneg (F N b).card) hPN hD hS (by exact_mod_cast Hb)
  obtain ⟨b,hb,hR⟩ := (frequently_exists_finset S).mp hfreq
  have hb0 := (mem_Icc.mp (mem_filter.mp hb).1).1
  have hbW := (mem_Icc.mp (mem_filter.mp hb).1).2
  have ham : Amenable (WW J w) b := he ▸ (mem_filter.mp hb).2
  refine ⟨b,by exact_mod_cast hb0,by rw [← he]; exact_mod_cast hbW,ham,?_⟩
  intro X
  obtain ⟨N,hNX,hFN⟩ := frequently_atTop.mp hR X
  refine ⟨N,hNX,?_⟩
  unfold R F at hFN
  rw [← he]
  simpa only [Int.cast_natCast,← Nat.cast_mul,← Nat.cast_add,Nat.cast_inj] using hFN

/-- Teräväinen's Theorem 1.3 with Proposition 3.2 as its only remaining input. -/
theorem theorem13_of_weighted_primes (h32 : Prop32) : Theorem13 := by
  intro A hA hδ
  apply infinitelyMany3AP_of_middle_thirds
  obtain ⟨δ,hδ0,hδ1,hmid⟩ := leaf_middle_third_density_T13 A hA hδ
  obtain ⟨δ₁,hδ₁,hpig⟩ := pigeonhole_of_weighted_primes h32
  obtain ⟨w₁,hw₁⟩ := hpig A hA δ hδ0 hδ1 hmid
  obtain ⟨w₂,hw₂⟩ := prime_progression_transference A hA δ δ₁ hδ0 hδ1 hδ₁
  obtain ⟨w,hw⟩ := exists_nat_ge (max wBig (max w₁ w₂))
  have hB := (le_max_left wBig (max w₁ w₂)).trans hw
  obtain ⟨B,hB1,hBW,ham,hcount⟩ := hw₁ w hB ((le_max_left _ _).trans ((le_max_right _ _).trans hw))
  exact hw₂ w hB ((le_max_right _ _).trans ((le_max_right _ _).trans hw)) B hB1 hBW ham hcount

#print axioms pigeonhole_of_weighted_primes
#print axioms theorem13_of_weighted_primes
end LeanLab.Teravainen2016
