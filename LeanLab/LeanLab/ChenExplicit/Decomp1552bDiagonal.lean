/-
AI wrote the Lean code. CODEX task760.
Yamada, Explicit Chen's theorem, pages 23 and 24, eqs 100 to 104.
-/
import LeanLab.ChenExplicit.Decomp1552bConductor

open Finset Real
open scoped Classical
open LeanLab.PNTPort.LargeSieve

noncomputable section
namespace LeanLab.ChenExplicit.D1552
open Decomp324

/-- Partial summation for the large conductor term in Yamada page 24
eq 103. A quadratic prefix bound costs a linear upper cutoff after
division by the conductor. -/
theorem reciprocal_weight_of_quadratic_prefix (R Q : ℕ) (hR : 0 < R) (hRQ : R ≤ Q)
    (a : ℕ → ℝ) (C H : ℝ) (hH : 0 ≤ H)
    (hprefix : ∀ k, R ≤ k → k ≤ Q → ∑ r ∈ Icc R k, a r ≤ C + H * (k:ℝ)^2) :
    ∑ r ∈ Icc R Q, a r / r ≤ C / R + 2*H*Q := by
  let A (k : ℕ) := ∑ r ∈ Ico R k, a r
  let F (k : ℕ) := ∑ r ∈ Ico R k, a r / r
  have hRp : (0:ℝ) < R := by exact_mod_cast hR
  have hI (n : ℕ) : Ico R (n+1) = Icc R n := by ext r; simp only [mem_Ico,mem_Icc]; omega
  have hstep (k : ℕ) (hk : R ≤ k) (hq : k ≤ Q+1) :
      F k ≤ A k / k + (C/R-C/k) + H*((k:ℝ)-R) := by
    induction k, hk using Nat.le_induction with
    | base => simp [F,A]
    | succ k hk ih =>
      have hkq : k ≤ Q := by omega
      have ht := hprefix k hk hkq
      have hkp : (0:ℝ)<k := by exact_mod_cast (hR.trans_le hk)
      have hsucc : 0 < (k:ℝ)+1 := by positivity
      have hAk : A (k+1) = A k + a k := sum_Ico_succ_top hk _
      have hFk : F (k+1) = F k + a k/k := sum_Ico_succ_top hk _
      have hAB : A k+a k ≤ C+H*(k:ℝ)^2 := by
        rw [← hAk]; simpa [A,hI] using ht
      have hterm : (A k+a k-C)/((k:ℝ)*((k:ℝ)+1)) ≤ H := by
        apply (div_le_iff₀ (mul_pos hkp hsucc)).mpr
        nlinarith only [hAB,mul_nonneg hH hkp.le]
      rw [hAk,hFk,Nat.cast_succ]
      calc
        _ ≤ A k/k+(C/R-C/k)+H*((k:ℝ)-R)+a k/k :=
          add_le_add (ih (by omega)) le_rfl
        _ = (A k+a k)/((k:ℝ)+1)+(C/R-C/((k:ℝ)+1))+H*((k:ℝ)-R)+
            (A k+a k-C)/((k:ℝ)*((k:ℝ)+1)) := by field_simp; ring
        _ ≤ _ := by linarith only [hterm]
  have hqpos : (0:ℝ)<Q := by exact_mod_cast (hR.trans_le hRQ)
  have hlast : A (Q+1)/((Q:ℝ)+1) ≤ C/((Q:ℝ)+1)+H*Q := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : A (Q+1) ≤ C+H*(Q:ℝ)^2 := by simpa [A,hI] using hprefix Q hRQ le_rfl
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [hh,mul_nonneg hH hqpos.le]
  have h := hstep (Q+1) (by omega) le_rfl
  rw [Nat.cast_succ] at h
  change (∑ r ∈ Icc R Q, a r/r) ≤ _
  have hF : F (Q+1) = ∑ r ∈ Icc R Q, a r/r := by simp [F,hI]
  rw [hF] at h
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  nlinarith only [h,hlast,mul_le_mul_of_nonneg_left hR1 hH]

/-- Exact integer interval input to the bilinear large sieve with independent lengths in Yamada
page 24 eq 103. Both coefficient sequences depend on the cofactor s
alone, so the same sequences work throughout a conductor block. -/
theorem productCharSum_cofactor_integer_of_lengths {r : ℕ} (ψ : DirichletCharacter ℂ r)
    (s : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) :
    let M := ⌈X⌉₊-1
    let K := ⌈Y⌉₊-1
    productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z =
      ∑ m ∈ Ioc (0:ℤ) (0+M), ∑ n ∈ Ioc (0:ℤ) (0+K),
        (if m.toNat.Coprime s then (c m.toNat : ℂ) else 0) *
        (if n.toNat ∈ primesIco Z Y ∧ n.toNat.Coprime s then (1:ℂ) else 0) *
        ψ ((m*n:ℤ) : ZMod r) := by
  classical
  let I := Ico 1 ⌈Y⌉₊
  let P := primesIco Z Y
  let M := ⌈X⌉₊-1
  let K := ⌈Y⌉₊-1
  have hset (t : ℝ) : (Ico 1 ⌈t⌉₊).map Nat.castEmbedding = Ioc (0:ℤ) (0+(⌈t⌉₊-1 : ℕ)) := by
    ext z
    simp only [mem_map, Nat.castEmbedding_apply, mem_Ioc, zero_add]
    constructor
    · rintro ⟨n,hn,rfl⟩
      have := mem_Ico.mp hn
      omega
    · rintro ⟨hz,hzM⟩
      refine ⟨z.toNat,mem_Ico.mpr ?_,by omega⟩
      omega
  have hP : I.filter (fun p => p ∈ P) = P := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun hp =>
      ⟨mem_Ico.mpr ⟨(mem_filter.mp hp).2.1.pos,mem_range.mp (mem_filter.mp hp).1⟩,hp⟩⟩
  have hval (v : ℕ) : (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) (v : ZMod (r*s)) =
      if v.Coprime s then ψ (v : ZMod r) else 0 := by
    by_cases h1 : v.Coprime s
    · rw [ite_eq_left h1]
      by_cases h2 : v.Coprime r
      · have hcop := Nat.coprime_mul_iff_right.mpr ⟨h2,h1⟩
        simpa using ψ.changeLevel_eq_cast_of_dvd' (dvd_mul_right r s)
          (Nat.isCoprime_iff_coprime.mpr hcop)
      · rw [MulChar.map_nonunit _ (fun h => h2 (Nat.coprime_mul_iff_right.mp
          ((ZMod.isUnit_iff_coprime v (r*s)).mp h)).1),
          MulChar.map_nonunit _ (fun h => h2 ((ZMod.isUnit_iff_coprime v r).mp h))]
    · rw [ite_eq_right h1]
      exact MulChar.map_nonunit _ (fun h => h1 (Nat.coprime_mul_iff_right.mp
        ((ZMod.isUnit_iff_coprime v (r*s)).mp h)).2)
  dsimp only
  change (∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ P, _ ) = ∑ m ∈ Ioc (0:ℤ) (0+M), ∑ n ∈ Ioc (0:ℤ) (0+K), _
  rw [← hset X,← hset Y]
  simp only [sum_map,Nat.castEmbedding_apply,Int.toNat_natCast,Int.cast_mul,Int.cast_natCast]
  apply sum_congr rfl
  intro n hn
  conv_lhs => rw [← hP,sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [hval]
  by_cases hpP : p ∈ P <;> by_cases hn1 : n.Coprime s <;> by_cases hp1 : p.Coprime s <;>
    simp [P, Nat.coprime_mul_iff_left, hpP,hn1,hp1,Nat.cast_mul] at *
  all_goals split_ifs <;> simp_all

/-- Exact integer interval input to the bilinear large sieve in Yamada
page 24 eq 103. Both coefficient sequences depend on the cofactor s
alone, so the same sequences work throughout a conductor block. -/
theorem productCharSum_cofactor_integer {r : ℕ} (ψ : DirichletCharacter ℂ r)
    (s : ℕ) (c : ℕ → ℝ) (Y Z : ℝ) :
    let M := ⌈Y⌉₊-1
    productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c Y Y Z =
      ∑ m ∈ Ioc (0:ℤ) (0+M), ∑ n ∈ Ioc (0:ℤ) (0+M),
        (if m.toNat.Coprime s then (c m.toNat : ℂ) else 0) *
        (if n.toNat ∈ primesIco Z Y ∧ n.toNat.Coprime s then (1:ℂ) else 0) *
        ψ ((m*n:ℤ) : ZMod r) := by
  exact productCharSum_cofactor_integer_of_lengths ψ s c Y Y Z

/-- On the diagonal X = Y the primitive bilinear large sieve gives a
quadratic prefix bound with the same two coefficient sequences for
all conductors. This is the balanced case of Yamada page 24 eq 103. -/
theorem cofactor_quadratic_prefix (s Q : ℕ) (c : ℕ → ℝ) (Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hY : 0 ≤ Y) :
    ∑ i ∈ primIdx Q, ((i.1+1 : ℕ):ℝ) / (i.1+1).totient *
      ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right (i.1+1) s) i.2) c Y Y Z‖ ≤
        Y^2 + 2*Y*(Q:ℝ)^2 := by
  classical
  obtain rfl | hQ := Nat.eq_zero_or_pos Q
  · simp [primIdx]; positivity
  let M := ⌈Y⌉₊-1
  let J := Ioc (0:ℤ) (0+M)
  let a := fun n : ℤ => if n.toNat.Coprime s then (c n.toNat : ℂ) else 0
  let b := fun n : ℤ => if n.toNat ∈ primesIco Z Y ∧ n.toNat.Coprime s then (1:ℂ) else 0
  have hM : (M:ℝ) ≤ Y := by
    dsimp only [M]
    rcases Nat.eq_zero_or_pos ⌈Y⌉₊ with h | h
    · simpa [h] using hY
    · rw [Nat.cast_sub h]; push_cast; linarith [Nat.ceil_lt_add_one hY]
  have hcard : J.card = M := by simp [J,Int.card_Ioc]
  have ha : ∑ n ∈ J, ‖a n‖ ^2 ≤ Y := by
    refine le_trans ?_ hM
    calc
      _ ≤ ∑ n ∈ J, (1:ℝ) := by
        apply sum_le_sum
        intro n _
        dsimp only [a]
        split_ifs
        · rw [Complex.norm_real,Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hc _)
        · norm_num
      _ = _ := by simp [hcard]
  have hb : ∑ n ∈ J, ‖b n‖ ^2 ≤ Y := by
    refine le_trans ?_ hM
    calc
      _ ≤ ∑ n ∈ J, (1:ℝ) := by
        apply sum_le_sum
        intro n _
        dsimp only [b]
        split_ifs <;> norm_num
      _ = _ := by simp [hcard]
  have h := bilinear_large_sieve hQ a b 0 0 M M
  simp_rw [productCharSum_cofactor_integer]
  let W := ∑ i ∈ primIdx Q, ((i.1+1:ℕ):ℝ)/(i.1+1).totient *
      ‖∑ m ∈ J, ∑ n ∈ J, a m*b n*i.2 ((m*n:ℤ) : ZMod (i.1+1))‖
  change W ≤ _
  change W^2 ≤ ((M+2*(Q:ℝ)^2)*(∑ n ∈ J, ‖a n‖^2))*
    ((M+2*(Q:ℝ)^2)*(∑ n ∈ J, ‖b n‖^2)) at h
  have hM0 : 0 ≤ (M:ℝ)+2*(Q:ℝ)^2 := by positivity
  have hY0 : 0 ≤ (Y+2*(Q:ℝ)^2)*Y := by positivity
  have hMY := add_le_add hM (le_rfl (a := 2*(Q:ℝ)^2))
  have ha' := mul_le_mul hMY ha (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hb' := mul_le_mul hMY hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hh := h.trans (mul_le_mul ha' hb' (mul_nonneg hM0 (sum_nonneg fun _ _ => sq_nonneg _)) hY0)
  nlinarith only [hh,hY0]

/-- The conductor sum for a single cofactor on the diagonal, after
the reciprocal conductor weight in Yamada page 24 eq 103. -/
theorem cofactor_conductor_range (s R Q : ℕ) (hR : 0<R) (hRQ : R≤Q)
    (c : ℕ → ℝ) (Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1) (hY : 0 ≤ Y) :
    ∑ r ∈ Icc R Q, (1/(r.totient:ℝ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c Y Y Z‖ ≤
      Y^2/R + 4*Y*Q := by
  classical
  let V (r : ℕ) := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c Y Y Z‖
  let a (r : ℕ) := (r:ℝ)/r.totient * V r
  have ha (r : ℕ) : 0 ≤ a r := by dsimp [a,V]; positivity
  have hs (k : ℕ) : ∑ r ∈ Icc 1 k, a r ≤ Y^2+2*Y*(k:ℝ)^2 := by
    have hh := cofactor_quadratic_prefix s k c Y Z hc hY
    rw [primIdx, sum_sigma] at hh
    have hI : Icc 1 k = Ico 1 (k+1) := by ext r; simp only [mem_Ico,mem_Icc]; omega
    rw [hI,sum_Ico_eq_sum_range]
    simpa only [Nat.add_sub_cancel, Nat.add_comm 1, a,V,mul_sum,Nat.cast_add,Nat.cast_one] using hh
  have hprefix (k : ℕ) (hrk : R≤k) (_hk : k≤Q) :
      ∑ r ∈ Icc R k, a r ≤ Y^2 + 2*Y*(k:ℝ)^2 := by
    refine le_trans ?_ (hs k)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hR le_rfl) (fun r _ _ => ha r)
  have hh := reciprocal_weight_of_quadratic_prefix R Q hR hRQ a (Y^2) (2*Y) (by positivity) hprefix
  have heq (r : ℕ) (hr : r ∈ Icc R Q) : a r/r = 1/(r.totient:ℝ)*V r := by
    have hrp : (0:ℝ) < r := by exact_mod_cast hR.trans_le (mem_Icc.mp hr).1
    dsimp [a]; field_simp
  rw [sum_congr rfl heq] at hh
  change (∑ r ∈ Icc R Q, 1/(r.totient:ℝ)*V r) ≤ _
  convert hh using 1 <;> ring

/-- The cofactor and conductor of a modulus below Q both lie in the
positive Q by Q box. This gives the unweighted reindexing for Yamada
page 23 eq 100 with any nonnegative function of the two indices. -/
theorem sum_modulus_divisors_le_box (Q : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q)
    (f : ℕ → ℕ → ℝ) (hf : ∀ r s, 0 ≤ f r s) :
    ∑ d ∈ S, ∑ r ∈ d.divisors, f r (d/r) ≤ ∑ s ∈ Icc 1 Q, ∑ r ∈ Icc 1 Q, f r s := by
  classical
  let B := (Icc 1 Q).product (Icc 1 Q)
  have heq (d : ℕ) (hd : d ∈ S) : d.divisorsAntidiagonal =
      B.filter (fun p => p.1*p.2 = d) := by
    have hd' := mem_Icc.mp (hS hd)
    ext ⟨r,s⟩
    simp only [Nat.mem_divisorsAntidiagonal,B,Finset.product_eq_sprod,mem_filter,mem_product,mem_Icc]
    constructor
    · rintro ⟨h,hd0⟩
      have hprod : 0<r*s := h ▸ hd'.1
      have hr : 0<r := Nat.pos_of_mul_pos_right hprod
      have hs : 0<s := Nat.pos_of_mul_pos_left hprod
      have hu : r*s≤Q := h ▸ hd'.2
      exact ⟨⟨⟨hr,(Nat.le_mul_of_pos_right r hs).trans hu⟩,
        ⟨hs,(Nat.le_mul_of_pos_left s hr).trans hu⟩⟩,h⟩
    · exact fun h => ⟨h.2,by omega⟩
  calc
    _ = ∑ d ∈ S, ∑ b ∈ B.filter (fun p => p.1*p.2=d), f b.1 b.2 := by
      apply sum_congr rfl
      intro d hd
      rw [← heq d hd, Nat.sum_divisorsAntidiagonal]
    _ = ∑ b ∈ B, ∑ d ∈ S, if b.1*b.2=d then f b.1 b.2 else 0 := by
      simp only [sum_filter]; rw [sum_comm]
    _ ≤ ∑ b ∈ B, f b.1 b.2 := by
      apply sum_le_sum
      intro b hb
      simp only [sum_ite_eq]
      split_ifs <;> simp [hf]
    _ = _ := by rw [show B=(Icc 1 Q).product (Icc 1 Q) by rfl, Finset.product_eq_sprod, sum_product]; apply sum_comm

/-- Yamada page 24, eq 103. Sum cofactors first at a free conductor cutoff. -/
theorem large_sector_le_cofactor_box_at (cut : ℝ) (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) :
    let Q := ⌊sqrt (X*Y)/log Y^10⌋₊
    let R := ⌈cut⌉₊
    conductorSectorAt cut false q₁ c X Y Z ≤
      ∑ s ∈ Icc 1 Q, (1/(s.totient:ℝ)) * ∑ r ∈ Icc R Q, (1/(r.totient:ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖ := by
  classical
  let D := sqrt (X*Y)/log Y^10
  let Q := ⌊D⌋₊
  let L := cut
  let R := ⌈L⌉₊
  let S := (range ⌈D⌉₊).filter (fun d => 0<d ∧ ¬q₁ ∣ d)
  let V (r s : ℕ) := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖
  let f (r s : ℕ) := if R≤r then (1/(s.totient:ℝ)) * ((1/(r.totient:ℝ))*V r s) else 0
  have hV (r s : ℕ) : 0 ≤ V r s := sum_nonneg fun _ _ => norm_nonneg _
  have hf (r s : ℕ) : 0 ≤ f r s := by dsimp only [f]; split_ifs <;> positivity [hV]
  have hS : S ⊆ Icc 1 Q := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_filter.mp hd).2.1,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)).le⟩
  have hlocal (d : ℕ) (hd : d∈S) [NeZero d] :
      (1/(d.totient:ℝ)) * (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
        if (decide ((χ.conductor:ℝ)<L) == false) then ‖productCharSum χ c X Y Z‖ else 0) ≤
        ∑ r ∈ d.divisors, f r (d/r) := by
    rw [nonprincipal_sum_by_conductor, mul_sum]
    calc
      _ ≤ ∑ r ∈ d.divisors.filter (fun r => r≠1), f r (d/r) := by
        apply sum_le_sum
        intro r hr
        have hdv := (Nat.mem_divisors.mp (mem_filter.mp hr).1).1
        have hr0 := Nat.pos_of_mem_divisors (mem_filter.mp hr).1
        rw [dite_eq_left hdv]
        obtain ⟨s,rfl⟩ := hdv
        have hs0 : 0<s := Nat.pos_of_mul_pos_left (mem_filter.mp hd).2.1
        rw [Nat.mul_div_cancel_left _ hr0]
        let A := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
        have he (ψ : DirichletCharacter ℂ r) (hψ : ψ∈A) :
            (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ).conductor = r :=
          (DirichletCharacter.conductor_changeLevel ψ _).trans (mem_filter.mp hψ).2
        by_cases hR : R≤r
        · have hL : ¬(r:ℝ)<L := not_lt.mpr (Nat.ceil_le.mp hR)
          have hsumeq : (∑ ψ ∈ A, if (decide (((DirichletCharacter.changeLevel (dvd_mul_right r s) ψ).conductor:ℝ)<L) == false)
              then ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖ else 0) = V r s := by
            apply sum_congr rfl
            intro ψ hψ
            simp [he ψ hψ,hL]
          rw [hsumeq,show f r s=(1/(s.totient:ℝ))*((1/(r.totient:ℝ))*V r s) by simp [f,hR], ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (hV r s)
          rw [one_div_mul_one_div, mul_comm (s.totient:ℝ)]
          exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hr0)
            (by exact_mod_cast Nat.totient_pos.mpr hs0)) (by exact_mod_cast Nat.totient_super_multiplicative r s)
        · have hL : (r:ℝ)<L := Nat.lt_ceil.mp (lt_of_not_ge hR)
          have hz : (∑ ψ ∈ A, if (decide (((DirichletCharacter.changeLevel (dvd_mul_right r s) ψ).conductor:ℝ)<L) == false)
              then ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖ else 0) = 0 := by
            apply sum_eq_zero
            intro ψ hψ
            simp [he ψ hψ,hL]
          rw [hz]; simp [f,hR]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun r _ _ => hf r _)
  change conductorSectorAt cut false q₁ c X Y Z ≤ _
  unfold conductorSectorAt
  calc
    _ ≤ ∑ d ∈ S, ∑ r ∈ d.divisors, f r (d/r) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_filter.mp hd).2.1.ne'
      haveI : NeZero d := ⟨hd0⟩
      rw [dite_eq_right hd0]
      exact hlocal d hd
    _ ≤ ∑ s ∈ Icc 1 Q, ∑ r ∈ Icc 1 Q, f r s := sum_modulus_divisors_le_box Q S hS f hf
    _ ≤ _ := by
      apply sum_le_sum
      intro s hs
      rw [mul_sum]
      dsimp only [f]
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        exact mem_Icc.mpr ⟨(mem_filter.mp hr).2,(mem_Icc.mp (mem_filter.mp hr).1).2⟩
      · intro r _ _
        change 0 ≤ 1/(s.totient:ℝ)*(1/(r.totient:ℝ)*V r s)
        positivity [hV]

/-- Cofactor first form of the large sector in Yamada page 23 eq 100.
Relaxing the product cutoff to a rectangular box keeps the character
primitive and the cofactor fixed in each inner sum. -/
theorem large_sector_le_cofactor_box (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) :
    let Q := ⌊sqrt (X*Y)/log Y^10⌋₊
    let R := ⌈log Y^10⌉₊
    sectorMass false q₁ c X Y Z ≤
      ∑ s ∈ Icc 1 Q, (1/(s.totient:ℝ)) * ∑ r ∈ Icc R Q, (1/(r.totient:ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖ := by
  exact large_sector_le_cofactor_box_at (log Y^10) q₁ c X Y Z

/-- The actual large conductor sector of Yamada page 24 eqs 103 and 104
fits the allocated budget on the diagonal, for every bounded coefficient
sequence and every prime interval. -/
theorem large_conductor_sector_diagonal (q₁ : ℕ) (c : ℕ → ℝ) (Y Z : ℝ)
    (hY : 0 < Y) (ht : exp 30 ≤ log Y) (hc : ∀ n, |c n| ≤ 1) :
    sectorMass false q₁ c Y Y Z ≤ 2*exp (-145)*Y*Y/log Y^4 := by
  classical
  let t := log Y
  let L := t^10
  let D := Y/L
  let Q := ⌊D⌋₊
  let R := ⌈L⌉₊
  have ht1 : 1≤t := (one_le_exp_iff.mpr (by norm_num)).trans ht
  have htp : 0<t := zero_lt_one.trans_le ht1
  have hL1 : 1≤L := one_le_pow₀ ht1
  have hLp : 0<L := zero_lt_one.trans_le hL1
  have hDp : 0<D := div_pos hY hLp
  have hQ : (Q:ℝ)≤D := Nat.floor_le hDp.le
  have hR : L≤(R:ℝ) := Nat.le_ceil _
  have hRp : 0<R := Nat.one_le_ceil_iff.mpr hLp
  have hQY : (Q:ℝ)≤Y := hQ.trans (div_le_self hY.le hL1)
  let V (r s : ℕ) := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c Y Y Z‖
  have hbox := large_sector_le_cofactor_box q₁ c Y Y Z
  rw [sqrt_mul_self hY.le] at hbox
  change sectorMass false q₁ c Y Y Z ≤
    ∑ s ∈ Icc 1 Q, (1/(s.totient:ℝ)) * ∑ r ∈ Icc R Q, (1/(r.totient:ℝ))*V r s at hbox
  by_cases hRQ : R≤Q
  case neg =>
    have hnone : Icc R Q = ∅ := Icc_eq_empty (by omega)
    rw [hnone] at hbox
    simp only [sum_empty,mul_zero,sum_const_zero] at hbox
    exact hbox.trans (by positivity)
  have hQp := hRp.trans_le hRQ
  have hb : ∀ s, (∑ r ∈ Icc R Q, 1/(r.totient:ℝ)*V r s) ≤ 5*Y^2/L := by
    intro s
    refine (cofactor_conductor_range s R Q hRp hRQ c Y Z hc hY.le).trans ?_
    have hfirst := div_le_div_of_nonneg_left (sq_nonneg Y) hLp hR
    have hsecond := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 4*Y)
    dsimp only [D] at hsecond
    exact (add_le_add hfirst hsecond).trans_eq (by ring)
  have htot : ∑ s ∈ Icc 1 Q, 1/(s.totient:ℝ) ≤ 4*t := by
    refine (sum_inv_totient_le_two_log Q hQp).trans ?_
    have hlog := log_le_log (by exact_mod_cast hQp : (0:ℝ)<Q) hQY
    change _ ≤ 4*log Y
    dsimp only [t] at ht1
    linarith
  have hcoef : 20 ≤ 2*exp (-145)*t^5 := by
    calc
      20 ≤ 2*exp 5 := by
        have h := pow_div_factorial_le_exp 5 (by norm_num : (0:ℝ)≤5) 2
        norm_num at h; linarith
      _ = 2*exp (-145)*exp 30^5 := by rw [← exp_nat_mul,mul_assoc,← exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ht 5) (by positivity)
  refine hbox.trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 Q, 1/(s.totient:ℝ)*(5*Y^2/L) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb s) (by positivity)
    _ = (∑ s ∈ Icc 1 Q, 1/(s.totient:ℝ))*(5*Y^2/L) := (sum_mul ..).symm
    _ ≤ (4*t)*(5*Y^2/L) := mul_le_mul_of_nonneg_right htot (by positivity)
    _ ≤ _ := by
      change (4*t)*(5*Y^2/t^10) ≤ 2*exp (-145)*Y*Y/t^4
      field_simp
      linarith only [hcoef]

end LeanLab.ChenExplicit.D1552
