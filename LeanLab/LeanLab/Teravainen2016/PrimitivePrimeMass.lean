import LeanLab.Teravainen2016.PrimitiveLocal
import LeanLab.Teravainen2016.Ternary36
import LeanLab.Teravainen2016.ThresholdCounterexample
open Finset Real
open scoped Classical
namespace LeanLab.Teravainen2016

private theorem primitive_of_good {n : ℕ} (h : Good (n:ℤ)) (h4 : ¬(4:ℤ) ∣ (n:ℤ)-1)
    (h3 : ¬(3:ℤ) ∣ (n:ℤ)-1) : n ∈ PStar := by
  obtain ⟨_,hpp,x,y,hxy,k,hg⟩ := h
  refine ⟨by simpa using hpp,x,y,?_,by linarith⟩
  by_contra hn
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn
  have hqz : (q:ℤ) ∣ (Int.gcd x y:ℤ) := by exact_mod_cast hqd
  have hq6 := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (hqz.trans hg)
  have hfac : (q:ℤ) ∣ (2:ℤ)*3 := by simpa using hq6
  obtain h2|h3' := (Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hfac
  · have eq : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast h2)
    subst q
    obtain ⟨a,ha⟩ := hqz.trans (Int.gcd_dvd_left x y)
    obtain ⟨b,hb⟩ := hqz.trans (Int.gcd_dvd_right x y)
    apply h4
    exact ⟨a^2+b^2,by rw [hxy,ha,hb]; ring⟩
  · have eq : q=3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast h3')
    subst q
    obtain ⟨a,ha⟩ := hqz.trans (Int.gcd_dvd_left x y)
    obtain ⟨b,hb⟩ := hqz.trans (Int.gcd_dvd_right x y)
    exact h3 ⟨3*(a^2+b^2),by rw [hxy,ha,hb]; ring⟩

private theorem primitive_class (w : ℕ) : ∃ b : ℤ, 0 ≤ b ∧ b < WW 5 w ∧ Amenable (WW 5 w) b ∧
    ∀ m n : ℕ, (n:ℤ)=WW 5 w*m+b → Good (n:ℤ) → n ∈ PStar := by
  obtain ⟨B,h2,h3,hs⟩ := crt_W 5 (Sw_spec w) 3 5 2
  let W := WW 5 w
  have hW := Wmod_pos (J:=5) (fun q hq => (Sw_spec w q hq).1)
  let b := B%W
  have hbp p (hp : p ∈ Sw w) : ¬(p:ℤ)∣B ∧ ¬(p:ℤ)∣B-1 := by
    have hc := hs.of_dvd (dvd_prod_of_mem (fun p : ℕ => (p:ℤ)) hp)
    have h := Int.modEq_iff_dvd.mp hc
    have hp5 : (5:ℤ) ≤ p := by exact_mod_cast (Sw_spec w p hp).2
    constructor
    · intro hd; have h' : (p:ℤ) ∣ 2 := by convert dvd_add h hd using 1 <;> ring
      have := Int.le_of_dvd (by norm_num : (0:ℤ)<2) h'; omega
    · intro hd; have h' : (p:ℤ) ∣ 1 := by convert dvd_add h hd using 1 <;> ring
      have := Int.le_of_dvd (by norm_num : (0:ℤ)<1) h'; omega
  have ha := amenable_emod (J:=5) le_rfl (Sw_spec w) (B:=B) (a:=1) (c:=2) (i:=0)
    (by decide) (by decide) (by simpa using h2) (by simpa using h3) (by decide) (by decide) (by decide) hbp
  refine ⟨b,Int.emod_nonneg _ hW.ne',Int.emod_lt_of_pos _ hW,ha,?_⟩
  intro m n hn hg
  have hm : (n:ℤ) ≡ B [ZMOD W] := by
    rw [hn]; change W*m+B%W ≡ B [ZMOD W]
    exact (Int.modEq_iff_dvd.mpr ⟨-m,by ring⟩ : W*m+B%W ≡ B%W [ZMOD W]).trans (Int.mod_modEq B W)
  have hn4 : (n:ℤ) ≡ 3 [ZMOD 4] :=
    (hm.of_dvd (by exact two_pow_dvd_Wmod (Sw w) (by decide : 2≤5))).trans (h2.of_dvd (by norm_num))
  have hn3 : (n:ℤ) ≡ 5 [ZMOD 3] :=
    (hm.of_dvd (by change (3:ℤ) ∣ 2^5*27*(∏ p ∈ Sw w,(p:ℤ)); exact (dvd_mul_of_dvd_right (by norm_num : (3:ℤ)∣27) _).trans (dvd_mul_right _ _))).trans (h3.of_dvd (by norm_num))
  apply primitive_of_good hg
  · intro hv; obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp hn4; obtain ⟨k,hk⟩ := hv; omega
  · intro hv; obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp hn3; obtain ⟨k,hk⟩ := hv; omega


private theorem prime_window_bound {W b : ℕ} (hW : 0<W) (hb : b≤W) (N : ℕ)
    (hg : ∀ m n : ℕ, n=W*m+b → Good (n:ℤ) → n ∈ PStar) :
    ∑ m ∈ dyad (N/W), fW (W:ℤ) (b:ℤ) (N/W) m ≤
      (Real.log N)^((3:ℝ)/2)*
        ((#{n ∈ range N | N<3*n ∧ 3*n<2*N ∧ n∈PStar}:ℝ)+(2*(W+2):ℕ)) := by
  let M := N/W
  let F := fW (W:ℤ) (b:ℤ) M
  let S := (dyad M).filter (fun m => F m ≠ 0)
  let P := (range N).filter (fun n => N<3*n ∧ 3*n<2*N ∧ n∈PStar)
  let lo := Icc (N/3-W-1) (N/3)
  let hi := Icc (2*N/3) (2*N/3+W+1)
  have hwM : W*M ≤ N := Nat.mul_div_le _ _
  have hwM' : N < W*M+W := by dsimp [M]; have := Nat.div_add_mod N W; have := Nat.mod_lt N hW; omega
  have hF {m : ℕ} (hm : m ∈ S) : M<3*m ∧ 3*m<2*M ∧ Good ((W*m+b:ℕ):ℤ) := by
    have hn := (mem_filter.mp hm).2
    dsimp [F,fW] at hn
    split_ifs at hn with hh
    · rcases hh with ⟨h1,h2,h3⟩
      rw [div_lt_iff₀ (by norm_num)] at h1
      rw [lt_div_iff₀ (by norm_num)] at h2
      exact ⟨by exact_mod_cast (by linarith : (M:ℝ)<3*m),by exact_mod_cast (by linarith : (3:ℝ)*m<2*M),by simpa using h3⟩
    · contradiction
  have hsub : S.image (fun m => W*m+b) ⊆ (P ∪ lo) ∪ hi := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2,h3⟩ := hF hm
    by_cases hlow : N < 3*(W*m+b)
    · by_cases hhi : 3*(W*m+b)<2*N
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hlow,hhi,hg _ _ rfl h3⟩))
      · apply mem_union_right _ (mem_Icc.mpr ⟨by omega,?_⟩)
        have ht : 3*(W*m+b) ≤ 2*N+3*W := by nlinarith [Nat.mul_le_mul_left W h2.le]
        omega
    · apply mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨?_,by omega⟩))
      have ht : N < 3*(W*m+b)+W := by nlinarith [Nat.mul_le_mul_left W h1.le]
      omega
  have hS : S.card ≤ P.card+2*(W+2) := by
    have hinj : Function.Injective (fun m : ℕ => W*m+b) := fun _ _ hh => Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel hh)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_image_of_injective _ hinj] at hh
    have h' := card_union_le P lo
    have hl : lo.card ≤ W+2 := by simp [lo,Nat.card_Icc]; omega
    have hi' : hi.card ≤ W+2 := by simp [hi,Nat.card_Icc]; omega
    omega
  have hφ : (Nat.totient W:ℝ)/(W:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hW)).mpr (by exact_mod_cast Nat.totient_le W)
  have hFm (m : ℕ) : F m ≤ Real.log N^((3:ℝ)/2) := by
    by_cases hm : M=0
    · simp [F,fW,hm]; positivity
    have hm0 : 0 < M := Nat.pos_of_ne_zero hm
    dsimp [F,fW]; split_ifs
    · simp only [Int.toNat_natCast,Int.cast_natCast]
      have hmN : M≤N := Nat.div_le_self _ _
      have hlog := Real.log_le_log (by exact_mod_cast hm0 : (0:ℝ)<M) (by exact_mod_cast hmN : (M:ℝ)≤N)
      have ht := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hφ (by norm_num : (0:ℝ)≤3/2)
      rw [Real.one_rpow] at ht
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) ht).trans
        (Real.rpow_le_rpow (Real.log_natCast_nonneg _) hlog (by norm_num))
    · positivity
  change ∑ m ∈ dyad M,F m ≤ _*((P.card:ℝ)+_)
  calc _ = ∑ m ∈ S,F m := (sum_subset (filter_subset _ _) fun i hi hn => by simpa [S,hi] using hn).symm
       _ ≤ ∑ _m ∈ S,Real.log N^((3:ℝ)/2) := sum_le_sum fun i _ => hFm i
       _ = Real.log N^((3:ℝ)/2)*S.card := by simp [mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)


/-- The absolute lower bound for primitive shifted primes used on page 17,
derived from Proposition 3.2 with the constant cutoff. -/
theorem primitive_middle_third_of_prop32 (h32 : Prop32) :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      c*N ≤ (#{n ∈ range N | N<3*n ∧ 3*n<2*N ∧ n∈PStar}:ℝ)*
        (Real.log N)^((3:ℝ)/2) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := h32
  obtain ⟨w,hw⟩ := exists_nat_ge (max (max wBig 1) ((C/(1/12))^3))
  have hwB : wBig ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hw1 : (1:ℝ) ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hCw := div_rpow_third_le hC (by norm_num : (0:ℝ)<1/12) ((le_max_right _ _).trans hw)
  obtain ⟨b,hb,hb',ha,hg⟩ := primitive_class w
  let W := (WW 5 w).toNat
  let B := b.toNat
  have he : (W:ℤ) = WW 5 w := Int.toNat_of_nonneg (by have := ha.1; omega)
  have heb : (B:ℤ)=b := Int.toNat_of_nonneg hb
  have hW : 0<W := by exact_mod_cast (show (0:ℤ)<W by rw [he]; exact ha.1)
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hBW : B≤W := by exact_mod_cast (show (B:ℤ) ≤ W by rw [he,heb]; exact hb'.le)
  obtain ⟨L₀,HL⟩ := H 1 5 w le_rfl hwB (by simpa using hw1)
  let c := δ/(32*W)
  let E : ℝ := (2*(W+2):ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have small := ((isLittleO_log_rpow_rpow_atTop ((3:ℝ)/2) (by norm_num : (0:ℝ)<1)).bound (div_pos hc hE))
  obtain ⟨N₁,H₁⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually small)
  refine ⟨c,hc,max N₁ (W*(max 48 L₀)),?_⟩
  intro N hN
  let L := N/W
  have hL : max 48 L₀ ≤ L := (Nat.le_div_iff_mul_le hW).mpr (by rw [Nat.mul_comm]; omega)
  have hLr : (48:ℝ)≤L := by exact_mod_cast (show 48≤L by omega)
  have hNL : N ≤ 2*W*L := by
    have ha : N < W*L+W := by dsimp [L]; have := Nat.div_add_mod N W; have := Nat.mod_lt N hW; omega
    nlinarith [Nat.mul_le_mul_left W (by omega : 1≤L)]
  have hNL' : (N:ℝ) ≤ 2*W*L := by exact_mod_cast hNL
  have hmass := HL (fun _ => 1) (fun _ => zero_le_one) fourierComplexity_one b hb hb' ha L (by omega)
    ((L/2:ℕ):ℤ) (by push_cast; rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : L<L/2*3))
    (by push_cast; rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : L/2*3<2*L))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hmass
  have hcard := card_dyad_ge L
  have hlow : δ*L/8 ≤ ∑ n ∈ dyad L, fW (WW 5 w) b L n := by
    refine le_trans ?_ hmass
    have hs : C*L/(w:ℝ)^((1:ℝ)/3) ≤ (L:ℝ)/12 := by
      calc _ = (C/(w:ℝ)^((1:ℝ)/3))*L := by ring
           _ ≤ (1/12:ℝ)*L := mul_le_mul_of_nonneg_right hCw (Nat.cast_nonneg _)
           _ = _ := by ring
    have hh : (L:ℝ)/8 ≤ #(dyad L)-C*L/(w:ℝ)^((1:ℝ)/3) := by linarith
    linarith [mul_le_mul_of_nonneg_left hh hδ.le]
  have hup := prime_window_bound hW hBW N (fun m n hn hh => hg m n (by rw [← he,← heb]; exact_mod_cast hn) hh)
  rw [he,heb] at hup
  have hjoin := hlow.trans hup
  have herr := H₁ N (by omega)
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)] at herr
  have hErr : E*Real.log N^((3:ℝ)/2) ≤ c*N := by
    have H := mul_le_mul_of_nonneg_left herr hE.le
    calc _ ≤ _ := H
         _ = _ := by field_simp
  have hcW : c*(32*W) = δ := by dsimp [c]; field_simp
  have hbase : 2*c*N ≤ δ*L/8 := by nlinarith [mul_le_mul_of_nonneg_left hNL' hc.le,congrArg (· *(L:ℝ)) hcW]
  change _ ≤ Real.log N^((3:ℝ)/2)*(_+E) at hjoin
  linarith

#print axioms primitive_middle_third_of_prop32
end LeanLab.Teravainen2016
