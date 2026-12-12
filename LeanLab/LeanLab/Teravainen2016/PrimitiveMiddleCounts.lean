/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.PrimitivePrimeClasses
import LeanLab.Teravainen2016.NormalizationSplit

open Finset Filter Asymptotics
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The residue classes in display 4.6 obey the local conditions at every
prime dividing W. Their number times the product of inverse local densities
is at most W. Teräväinen, page 17, Chinese remainder count. -/
theorem amenable_residue_product_bound {J w : ℕ} (hJ : 5 ≤ J) :
    (((range (WW J w).toNat).filter (fun (b:ℕ) => Amenable (WW J w) b)).card:ℝ) *
      ∏ p ∈ (WW J w).toNat.primeFactors, SingularLower1122d.gLoc p ≤ (WW J w:ℝ) := by
  classical
  let W := (WW J w).toNat
  have hWz : (W:ℤ) = WW J w := (SingularLower1122d.WW_facts hJ).1
  have hW : 0 < W := by
    have hh : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
    omega
  let R := (range W).filter fun (b:ℕ) => Amenable (WW J w) b
  have hsub : R ⊆ QRes W 1 0 := by
    intro b hb
    change b ∈ (range W).filter (fun (b:ℕ) => Amenable (WW J w) b) at hb
    rw [QRes,mem_filter]
    obtain ⟨hb0,hb⟩ := mem_filter.mp hb
    refine ⟨hb0,?_,?_⟩
    · simpa only [one_mul,add_zero,hWz] using hb.2.2.1
    · intro p hp hp4 hp3 hpd
      have hZ : (p:ℤ) ∣ WW J w := by rw [← hWz];exact_mod_cast hpd
      simpa using hb.2.2.2.1 p hp hp4 hp3 hZ
  let g := SingularLower1122d.gLoc
  let P := ∏ p ∈ W.primeFactors, (p:ℝ)
  have hP : 0 < P := prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hg (p) (hp : p ∈ W.primeFactors) : 0 ≤ g p ∧
      (((range p).filter (QResCount1122b.Loc 1 0 p)).card:ℝ)*g p ≤ p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hprime⟩
    have hn : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hprime.not_dvd_one
    rw [QResCount1122b.loc_count p 1 0 hn]
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
    dsimp [g,SingularLower1122d.gLoc]
    by_cases h3 : p = 3
    · subst p;norm_num
    by_cases hr : p%4 = 3
    · have hp5 : 5 ≤ p := by
        by_contra! h
        interval_cases p <;> norm_num at *
      have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp5
      have hpos : (0:ℝ) < 1-2/p := by rw [sub_pos,div_lt_one (by linarith)];linarith
      simp only [hr,h3,ite_false,ite_true,true_and,not_false_eq_true,Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat]
      refine ⟨by positivity, le_of_eq ?_⟩
      rw [← div_eq_mul_inv,div_eq_iff hpos.ne']
      field_simp [show (p:ℝ) ≠ 0 by linarith]
    · have hpos : (0:ℝ) < 1-1/p := by rw [sub_pos,div_lt_one (by linarith)];linarith
      simp only [hr,false_and,ite_false,Nat.cast_sub hprime.one_le,Nat.cast_one]
      refine ⟨by positivity,le_of_eq ?_⟩
      rw [← div_eq_mul_inv,div_eq_iff hpos.ne']
      field_simp [show (p:ℝ) ≠ 0 by linarith]
  have hprod := prod_le_prod₀ (s := W.primeFactors)
    (fun p hp => mul_nonneg (Nat.cast_nonneg _) (hg p hp).1) (fun p hp => (hg p hp).2)
  have hcnt := QResCount1122b.sieve_count (QResCount1122b.Loc 1 0) W
  rw [← QResCount1122b.qres_eq_filter W hW.ne' 1 0] at hcnt
  have hcnt' := congrArg (Nat.cast : ℕ → ℝ) hcnt
  push_cast at hcnt'
  rw [prod_mul_distrib] at hprod
  have hreal : (WW J w:ℝ) = W := by exact_mod_cast hWz.symm
  rw [hreal]
  change (R.card:ℝ) * _ ≤ _
  calc
    _ ≤ ((QRes W 1 0).card:ℝ) * ∏ p ∈ W.primeFactors, g p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (prod_nonneg fun p hp => (hg p hp).1)
    _ ≤ W := by
      apply le_of_mul_le_mul_right (a := P) _ hP
      calc
        _ = ((QRes W 1 0).card * P : ℝ) * ∏ p ∈ W.primeFactors,g p := by ring
        _ = (W:ℝ) * ((∏ p ∈ W.primeFactors, (((range p).filter (QResCount1122b.Loc 1 0 p)).card:ℝ)) *
            ∏ p ∈ W.primeFactors,g p) := by rw [show ((QRes W 1 0).card:ℝ)*P = _ from hcnt'];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- The number of amenable classes below W is at most an absolute constant
times W divided by log w to the power three halves. Teräväinen, page 17,
just after display 4.6. -/
theorem amenable_residue_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {J w : ℕ}, 5 ≤ J → wBig ≤ w →
      (((range (WW J w).toNat).filter (fun (b:ℕ) => Amenable (WW J w) b)).card:ℝ) *
        Real.log w^((3:ℝ)/2) ≤ C * (WW J w:ℝ) := by
  classical
  obtain ⟨c,hc,H⟩ := SingularLower1122d.singular_series_lower_proved
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro J w hJ hw
  obtain ⟨b,_,_,_,_,_,hb,_⟩ := amenable_pair_exists J w hJ
  have hq : QRes 1 (WW J w) b = {0} := by
    rw [QResCount1122b.qres_eq_filter 1 (by decide)]
    simp
  have h0 : 0 ∈ QRes 1 (WW J w) b := by simp [hq]
  have h := H J w hJ hw b hb 1 le_rfl 0 h0
  rw [SingularLower1122d.singularS_factor hJ hb le_rfl h0,hq] at h
  simp only [Nat.cast_one,card_singleton,div_self one_ne_zero,mul_one,one_mul] at h
  have hw10 : (10:ℝ) ≤ w := (show (10:ℝ) ≤ wBig from by
    unfold wBig
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 10) (by norm_num : 0 ≤ (10:ℝ)))).trans hw
  have hl : 0 < Real.log w := Real.log_pos (by linarith)
  have hW0 : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
  have hW : 0 < (WW J w:ℝ) := by exact_mod_cast hW0
  have hφ : (0:ℝ) < (WW J w).toNat.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < (WW J w).toNat by omega)
  have ht := totient_ratio_le_inv_log J w hJ hw
  have ht' : Real.log w ≤ (WW J w:ℝ) / (WW J w).toNat.totient := by
    apply (le_div_iff₀ hφ).mpr
    have hh := (div_le_div_iff₀ hW hl).mp ht
    linarith
  have hs := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le ht' (by norm_num : 0 ≤ (3:ℝ)/2)) hc.le).trans h
  let R := ((range (WW J w).toNat).filter (fun (b:ℕ) => Amenable (WW J w) b)).card
  have H' := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R)).trans (amenable_residue_product_bound hJ)
  rw [inv_mul_eq_div,le_div_iff₀ hc]
  change (R:ℝ) * _ * c ≤ _
  nlinarith

/-- Amenability in Definition 3.1 is invariant under adding any multiple of
the modulus. This passes from a large primitive prime to its bounded residue
in the pigeonhole argument on page 17. -/
theorem amenable_add_multiple {K b : ℤ} (hb : Amenable K b) (m : ℤ) :
    Amenable K (b+K*m) := by
  obtain ⟨hK,h6,hcop,hlocal,j,t,h,he,h3,k,hk⟩ := hb
  refine ⟨hK,h6,?_,?_,j,t,h+3*k*m,?_,?_,⟨k,hk⟩⟩
  · obtain ⟨x,y,hxy⟩ := hcop
    exact ⟨x,y-x*m,by linear_combination hxy⟩
  · intro p hp h4 hp3 hpK hpB
    apply hlocal p hp h4 hp3 hpK
    exact (dvd_add_right (hpK.mul_right m)).mp (by convert hpB using 1;ring)
  · rw [show b+K*m-1 = b-1+K*m by ring, he,hk,pow_add,pow_succ 3]
    ring
  · intro hbad
    apply h3
    have he : 4*(h+3*k*m)+1 = 4*h+1+3*(4*k*m) := by ring
    rw [he] at hbad
    exact (dvd_add_left (dvd_mul_right _ _)).mp hbad

/-- At a fixed scale, pigeonholing the primitive primes over the admissible
bounded residues of W preserves the explicit density gain of display 4.6.
The primitive count and the number of amenable classes are separate factors. -/
theorem primitive_residue_pigeonhole {J w N : ℕ} (hJ : 5 ≤ J) (A : Set ℕ) (hA : A ⊆ PStar)
    (hN : 3*(WW J w).toNat < N) :
    ∃ b ∈ (range (WW J w).toNat).filter (fun (b:ℕ) => Amenable (WW J w) b),
      ((range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A)).card ≤
        ((range (WW J w).toNat).filter (fun (b:ℕ) => Amenable (WW J w) b)).card *
        ((range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧
          ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m + b)).card := by
  classical
  let W := (WW J w).toNat
  have hWz : (W:ℤ) = WW J w := (SingularLower1122d.WW_facts hJ).1
  have hWpos : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
  have hW : 0 < W := by omega
  obtain ⟨b₀,_,hb₀,hb₀W,_,_,ha,_⟩ := amenable_pair_exists J w hJ
  let R := (range W).filter (fun (b:ℕ) => Amenable (WW J w) b)
  let S := (range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A)
  let T := fun (b:ℕ) => (range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧
    ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+b)
  have hR : R.Nonempty := ⟨b₀.toNat,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [Int.toNat_of_nonneg hb₀] using ha⟩⟩
  have hmap (n) (hn : n ∈ S) : n%W ∈ R ∧ n ∈ T (n%W) := by
    obtain ⟨hnR,h1,h2,hnA⟩ := mem_filter.mp hn
    have hWn : W < n := by change 3*W < N at hN;omega
    have hp := inPStar_amenable (hA hnA) ha.1 ha.2.1 (by rw [← hWz];exact_mod_cast hWn)
    have he := Nat.mod_add_div n W
    have hm : 1 ≤ n/W := (Nat.le_div_iff_mul_le hW).mpr (by omega)
    have he' : ((n%W:ℕ):ℤ) + WW J w * ((n/W:ℕ):ℤ) = n := by rw [← hWz];exact_mod_cast he
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW),?_⟩,
      mem_filter.mpr ⟨hnR,h1,h2,hnA,n/W,hm,by linarith⟩⟩
    have hh := amenable_add_multiple hp (-((n/W:ℕ):ℤ))
    convert hh using 1
    linarith
  obtain ⟨b,hb,hmax⟩ := exists_max_image R (fun b => (T b).card) hR
  refine ⟨b,hb,?_⟩
  calc
    S.card ≤ (R.biUnion T).card := card_le_card fun n hn =>
      mem_biUnion.mpr ⟨n%W,(hmap n hn).1,(hmap n hn).2⟩
    _ ≤ ∑ j ∈ R, (T j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ R, (T b).card := sum_le_sum fun j hj => hmax j hj
    _ = _ := by simp [R,T,W]

/-- The middle third at scale L maps into the middle third at N with at most
four boundary indices lost. This is the reverse interval comparison in
Teräväinen, page 17, immediately before display 4.6. -/
theorem affine_middle_image_lower {W B L N : ℕ} (hW : 0 < W) (hB : B ≤ W)
    (hlo : W*L ≤ N) (hhi : N < W*L+W) (S : Finset ℕ) (A : Set ℕ)
    (hS : ∀ m ∈ S, L < 3*m ∧ 3*m < 2*L ∧ W*m+B ∈ A) :
    S.card ≤ ((range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A).card+4 := by
  classical
  let T := (range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A
  let E := Icc (2*L/3-2) (2*L/3)
  have hgood : (S \ E).image (fun m => W*m+B) ⊆ T := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂,hmA⟩ := hS m (mem_sdiff.mp hm).1
    have hnot := (mem_sdiff.mp hm).2
    have hl : N < 3*(W*m+B) := by
      have hy := Nat.mul_le_mul_left W (show L+1 ≤ 3*m by omega)
      nlinarith
    have hleft : 3*m+3 ≤ 2*L := by
      by_contra! hh
      exact hnot (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hr : 3*(W*m+B) < 2*N := by
      have hs : 3*m+4 ≤ 2*L := by
        by_contra! hh
        exact hnot (mem_Icc.mpr ⟨by omega,by omega⟩)
      have hx := Nat.mul_le_mul_left W hs
      nlinarith
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hr,hmA⟩
  have hinj : Function.Injective (fun m : ℕ => W*m+B) := by
    intro m n he;exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel he)
  have hkeep := card_le_card hgood
  rw [card_image_of_injective _ hinj] at hkeep
  have hE : E.card ≤ 3 := by dsimp [E];rw [Nat.card_Icc];omega
  change S.card ≤ T.card+4
  have hh := card_le_card_sdiff_add_card (s := S) (t := E)
  omega

/-- The constant test in the weighted prime lower bound supplies positive
mass of primitive primes in one fixed class on every sufficiently large scale.
Teräväinen, page 17, before display 4.6. -/
theorem primitive_class_mass_from_weighted (H : Prop32) :
    ∃ W B : ℕ, 0 < W ∧ B ≤ W ∧ ∃ a : ℝ, 0 < a ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      a*L ≤ Real.log L^((3:ℝ)/2) *
        (((range L).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ W*m+B ∈ PStar)).card:ℝ) := by
  classical
  obtain ⟨δ,C,hδ,hC,HH⟩ := H
  obtain ⟨w,hw⟩ := exists_nat_ge (max wBig (max 1 ((C/(1/24))^3)))
  have hwB := (le_max_left _ _).trans hw
  have hw1 := (le_max_left 1 _).trans ((le_max_right wBig _).trans hw)
  have he := div_rpow_third_le hC (by norm_num : 0 < (1/24:ℝ)) ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
  obtain ⟨b,hb,hbW,ha,Hb⟩ := primitive_amenable_shift (J := 5) (w := w) le_rfl
  obtain ⟨N₀,HN⟩ := HH 1 5 w le_rfl hwB (by simpa using hw1)
  let W := (WW 5 w).toNat
  let B := b.toNat
  have hWz : (W:ℤ) = WW 5 w := (SingularLower1122d.WW_facts le_rfl).1
  have hBz : (B:ℤ) = b := Int.toNat_of_nonneg hb
  have hW : 0 < W := by have h : 1 ≤ WW 5 w := ha.1;omega
  have hBW : B ≤ W := by exact_mod_cast (show (B:ℤ) ≤ W by rw [hBz,hWz];exact hbW.le)
  refine ⟨W,B,hW,hBW,δ/6,by positivity,max N₀ 24,?_⟩
  intro L hL
  have h24 : 24 ≤ L := (le_max_right _ _).trans hL
  have htime := HN (fun _ => 1) (fun _ => zero_le_one) fourierComplexity_one b hb hbW ha L
    ((le_max_left _ _).trans hL) ((L/2:ℕ):ℤ)
    (by rw [Int.cast_natCast]; have h : (L:ℝ) < 3*((L/2:ℕ):ℝ) := by exact_mod_cast (show L < 3*(L/2) by omega)
        linarith)
    (by rw [Int.cast_natCast]; have h : 3*((L/2:ℕ):ℝ) < 2*L := by exact_mod_cast (show 3*(L/2) < 2*L by omega)
        linarith)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htime
  have hcard := card_dyad_ge L
  have herror := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)
  have h24' : (24:ℝ) ≤ L := by exact_mod_cast h24
  have htotal : δ/6*L ≤ ∑ n ∈ dyad L, fW (WW 5 w) b L n := by
    apply le_trans _ htime
    rw [show C*L/(w:ℝ)^((1:ℝ)/3) = (C/(w:ℝ)^((1:ℝ)/3))*L by ring]
    nlinarith [mul_le_mul_of_nonneg_left (show (L:ℝ)/6 ≤ (dyad L).card - C/(w:ℝ)^((1:ℝ)/3)*L by linarith) hδ.le]
  let S := (range L).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ W*m+B ∈ PStar)
  let V := Real.log L^((3:ℝ)/2)
  have hφ : (Nat.totient W:ℝ)/(WW 5 w) ≤ 1 := by
    have hh : (WW 5 w:ℝ) = W := by exact_mod_cast hWz.symm
    rw [hh,div_le_one (by exact_mod_cast hW : (0:ℝ)<W)]; exact_mod_cast Nat.totient_le W
  have hφ0 : 0 ≤ (Nat.totient W:ℝ)/(WW 5 w) :=
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (show 0 ≤ WW 5 w by omega))
  have hV : 0 ≤ V := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  calc
    _ ≤ _ := htotal
    _ ≤ ∑ n ∈ dyad L, (if n ∈ S then V else 0) := by
      apply sum_le_sum
      intro n hn
      unfold fW
      split_ifs with hnG hnS
      · exact mul_le_of_le_one_right hV (Real.rpow_le_one hφ0 hφ (by norm_num))
      · obtain ⟨h₁,h₂,hg⟩ := hnG
        have he : ((W*n+B:ℕ):ℤ) = WW 5 w*n+b := by push_cast;rw [hWz,hBz]
        have hs : W*n+B ∈ PStar := primitive_of_good_residues (he ▸ hg) (he ▸ (Hb n).1) (he ▸ (Hb n).2)
        exfalso;apply hnS
        exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
          by exact_mod_cast (show (L:ℝ) < 3*n by linarith),
          by exact_mod_cast (show 3*(n:ℝ) < 2*L by linarith),hs⟩
      · exact hV
      · exact le_rfl
    _ ≤ V*S.card := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm V]
      apply mul_le_mul_of_nonneg_right _ hV
      exact_mod_cast card_le_card (show (dyad L).filter (· ∈ S) ⊆ S from fun _ hn => (mem_filter.mp hn).2)

/-- Teräväinen, page 17. The constant test of Proposition 3.2 gives the
primitive prime lower bound on every sufficiently large middle third. -/
theorem primitive_middle_count_from_weighted (H : Prop32) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c*N ≤ Real.log N^((3:ℝ)/2) *
        (((range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ PStar)).card:ℝ) := by
  obtain ⟨W,B,hW,hB,a,ha,L₀,HM⟩ := primitive_class_mass_from_weighted H
  let r := (3:ℝ)/2
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  have hh := (isLittleO_log_rpow_rpow_atTop r (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < a/(16*W) by positivity)
  obtain ⟨N₁,H₁⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hh)
  refine ⟨a/(4*W),by positivity,max N₁ (W*max L₀ 2),?_⟩
  intro N hN
  let L := N/W
  have hL : max L₀ 2 ≤ L := (Nat.le_div_iff_mul_le hW).mpr
    (by simpa only [mul_comm] using (le_max_right N₁ _).trans hN)
  have hL2 := (le_max_right L₀ 2).trans hL
  have hL0 := (le_max_left L₀ 2).trans hL
  have hWL : W*L ≤ N := Nat.mul_div_le _ _
  have hNW : N < W*L+W := by have h := Nat.mod_add_div N W; have hr := Nat.mod_lt N hW; change N%W+W*L=N at h;omega
  have hLle : L ≤ N := Nat.div_le_self _ _
  have hlogL : 0 ≤ Real.log L := Real.log_natCast_nonneg _
  have hlogN := Real.log_natCast_nonneg N
  have hmono : Real.log (L:ℝ)^r ≤ Real.log (N:ℝ)^r := Real.rpow_le_rpow hlogL
    (Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) (by exact_mod_cast hLle)) (by norm_num : 0 ≤ r)
  let S := (range L).filter fun m => L < 3*m ∧ 3*m < 2*L ∧ W*m+B ∈ PStar
  let T := (range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ PStar
  have hST : S.card ≤ T.card+4 := affine_middle_image_lower hW hB hWL hNW S PStar
    (fun m hm => (mem_filter.mp hm).2)
  have hst : (S.card:ℝ) ≤ T.card+4 := by exact_mod_cast hST
  have hmass := (HM L hL0).trans (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg S.card))
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_left hst (Real.rpow_nonneg hlogN r))
  have hb := H₁ N ((le_max_left _ _).trans hN)
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.rpow_nonneg hlogN _),
    abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at hb
  have hcost : 16*(W:ℝ)*Real.log N^r ≤ a*N := by
    have hdiv : Real.log N^r ≤ a*N/(16*W) := by convert hb using 1;ring
    linarith [(le_div_iff₀ (by positivity)).mp hdiv]
  have hNL : (N:ℝ) ≤ 2*(W:ℝ)*L := by
    exact_mod_cast (show N ≤ 2*W*L by nlinarith [Nat.mul_le_mul_left W hL2])
  have hh := mul_le_mul_of_nonneg_left hNL ha.le
  have hh' := mul_le_mul_of_nonneg_left hmass' hw.le
  change a/(4*W)*N ≤ Real.log N^r*(T.card:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

/-- An absolute middle third lower bound for the primitive primes yields
the fixed class count of display 4.6 on page 17 of Teräväinen. -/
theorem class_count_from_primitive_lower
    (H : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c*N ≤ Real.log N^((3:ℝ)/2) *
        (((range N).filter (fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ PStar)).card:ℝ)) :
    type_of% @leaf_pigeonhole_4_6_T13 := by
  classical
  obtain ⟨c,hc,N₀,Hp⟩ := H
  obtain ⟨C,hC,HR⟩ := amenable_residue_count
  refine ⟨c/C,div_pos hc hC,?_⟩
  intro A hA δ hδ hδ1 HA
  refine ⟨5,?_⟩
  intro w hw hw5
  let J := ⌊10/δ⌋₊
  have hJ : 5 ≤ J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast;linarith))
  let W := (WW J w).toNat
  let R := (range W).filter fun (b:ℕ) => Amenable (WW J w) b
  have hWz : (W:ℤ) = WW J w := (SingularLower1122d.WW_facts hJ).1
  have hWpos : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
  have hWr : 0 < (WW J w:ℝ) := by exact_mod_cast hWpos
  let r := (3:ℝ)/2
  let g := Real.log w^r
  have hg : 0 ≤ g := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  let T := fun (b N:ℕ) => (range N).filter fun n => N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧
    ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+b
  let G := fun (b N:ℕ) => c/C*δ*g*N/((WW J w:ℝ)*Real.log N^r) ≤ ((T b N).card:ℝ)
  have hfreq : ∃ᶠ N in Filter.atTop, ∃ b ∈ R, G b N := by
    apply Filter.frequently_atTop.mpr
    intro X
    obtain ⟨N,hN,hd⟩ := HA (max X (max N₀ (3*W+2)))
    have hs := (le_max_right X _).trans hN
    have hn := (le_max_right N₀ _).trans hs
    have hscale : 3*W < N := by omega
    obtain ⟨b,hb,hbN⟩ := primitive_residue_pigeonhole hJ A hA hscale
    refine ⟨N,(le_max_left _ _).trans hN,b,hb,?_⟩
    let l := Real.log N^r
    have hl : 0 < l := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega))) _
    have hnR : (#{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A}:ℝ) ≤ (R.card:ℝ)*(T b N).card := by
      exact_mod_cast hbN
    have hp := Hp N ((le_max_left N₀ _).trans hs)
    have hd' := hd.trans hnR
    have h1 : c*δ*g*N ≤ (R.card:ℝ)*g * (l*(T b N).card) := calc
      _ = (c*N)*(δ*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (mul_nonneg hδ.le hg)
      _ = (δ*(#{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ PStar}:ℝ))*(g*l) := by dsimp [l,r];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd' (mul_nonneg hg hl.le)
      _ = _ := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (HR hJ hw)
      (mul_nonneg hl.le (Nat.cast_nonneg (T b N).card)))
    change c/C*δ*g*N/((WW J w:ℝ)*l) ≤ ((T b N).card:ℝ)
    apply (div_le_iff₀ (mul_pos hWr hl)).mpr
    apply le_of_mul_le_mul_left (a:=C) _ hC
    calc
      C*(c/C*δ*g*N) = c*δ*g*N := by field_simp
      _ ≤ _ := h2
      _ = _ := by ring
  obtain ⟨b,hb,Hb⟩ := (Filter.frequently_exists_finset R).mp hfreq
  obtain ⟨hbW,ham⟩ := mem_filter.mp hb
  have hbW' := mem_range.mp hbW
  have hbpos : b ≠ 0 := by
    intro he
    subst b
    have h2 : (2:ℤ) ∣ WW J w := by rw [← hWz];exact_mod_cast (SingularLower1122d.WW_facts hJ).2.1
    exact (by norm_num [Int.isUnit_iff] : ¬ IsUnit (2:ℤ))
      (ham.2.2.1.isUnit_of_dvd' (by simp) h2)
  exact ⟨b,by omega,by change (b:ℤ) ≤ WW J w;omega,ham,Filter.frequently_atTop.mp Hb⟩

/-- Proposition 3.2 implies the dense modular progression input on page 17. -/
theorem dense_modular_progressions_of_weighted (H : Prop32) :
    type_of% @paper_dense_modular_progressions_input := by
  intro A hA hδ
  obtain ⟨δ, hδ0, hδ1, hmid⟩ := leaf_middle_third_density_T13 A hA hδ
  obtain ⟨δ₁, hδ₁, hpig⟩ := class_count_from_primitive_lower (primitive_middle_count_from_weighted H)
  obtain ⟨w₁, hw₁⟩ := hpig A hA δ hδ0 hδ1 hmid
  obtain ⟨w₂, hw₂⟩ := modular_progressions_from_class_count A hA δ δ₁ hδ0 hδ1 hδ₁
  obtain ⟨w, hw⟩ := exists_nat_ge (max wBig (max w₁ w₂))
  have hwB : wBig ≤ w := le_trans (le_max_left _ _) hw
  have hw1 : w₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hw2 : w₂ ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  obtain ⟨B, hB1, hBW, hBam, hcount⟩ := hw₁ w hwB hw1
  exact hw₂ w hwB hw2 B hB1 hBW hBam hcount

/-- Teräväinen, Theorem 1.3 on page 2. Proposition 3.2 suffices for the
relative progression theorem with the primitive primes as the ambient set. -/
theorem theorem13_from_weighted (H : Prop32) : Theorem13 := by
  intro A hA hd
  exact infinitelyMany3AP_of_middle_thirds (dense_modular_progressions_of_weighted H A hA hd)

end LeanLab.Teravainen2016
