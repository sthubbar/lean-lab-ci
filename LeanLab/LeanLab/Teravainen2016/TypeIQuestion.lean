import LeanLab.Teravainen2016.WeightedPrimeSplit

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.TypeIQuestion

/-- The terms selected by the coefficient at two and the residue class two. -/
def block (v : ℕ) : Finset ℕ :=
  (Icc (8 * v ^ 10) (9 * v ^ 10)).filter fun n => 2 * n ≡ 2 [MOD v]

private theorem block_card (v : ℕ) (hv : 1 ≤ v) : v ^ 9 ≤ (block v).card := by
  let f (k : ℕ) := v * (8 * v ^ 9 + k) + 1
  have hsub : (range (v ^ 9)).image f ⊆ block v := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    have hk' : k + 1 ≤ v ^ 9 := mem_range.mp hk
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      dsimp [f]
      constructor
      · nlinarith only [Nat.zero_le (v*k), show v * (8*v^9+k) = 8*v^10+v*k by ring]
      · have hh := Nat.mul_le_mul_left v hk'
        nlinarith only [hh,hv,show v*v^9=v^10 by ring]
    · change (2 * (v * (8 * v ^ 9 + k) + 1)) % v = 2 % v
      rw [show 2 * (v * (8 * v ^ 9 + k) + 1) = 2 + v * (2*(8*v^9+k)) by ring,
        Nat.add_mul_mod_self_left]
  have hi : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) (Nat.add_right_cancel h))
  simpa [card_image_of_injective _ hi] using card_le_card hsub

private theorem phase_lower (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 9/8) :
    1/2 ≤ (eC x).re := by
  have hperiod : eC x = eC (x-1) := by
    convert Lemma53Port.eC_add_l (x-1) 1 using 1
    · congr 1
      ring
    · rw [show eC 1 = 1 by simpa using Lemma53Port.eC_int_l 1, mul_one]
  rw [hperiod]
  have heq : (eC (x-1)).re = Real.cos (2*Real.pi*(x-1)) := by
    simp [eC, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [heq, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · linarith [Real.pi_pos]
  · nlinarith only [mul_nonneg Real.pi_pos.le (show 0 ≤ 9/8-x by linarith),Real.pi_pos]

/-- Real parts of all phases in the complete residue sum are positive. -/
theorem block_sum_lower (v : ℕ) (hv : 1 ≤ v) :
    (v:ℝ)^9/2 ≤ ‖∑ n ∈ block v, eC (2 * n / (16*(v:ℝ)^10))‖ := by
  have hv' : (0:ℝ)<v := by exact_mod_cast (by omega : 0<v)
  calc (v:ℝ)^9/2 ≤ ((block v).card:ℝ)/2 := by
         gcongr
         exact_mod_cast block_card v hv
    _ = ∑ _ ∈ block v, (1/2:ℝ) := by simp; ring
    _ ≤ ∑ n ∈ block v, (eC (2*n/(16*(v:ℝ)^10))).re := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
        apply phase_lower
        · apply (le_div_iff₀ (by positivity)).mpr
          have : 8*(v:ℝ)^10 ≤ n := by exact_mod_cast hl
          linarith
        · apply (div_le_iff₀ (by positivity)).mpr
          have : (n:ℝ) ≤ 9*(v:ℝ)^10 := by exact_mod_cast hu
          linarith
    _ ≤ _ := by rw [← Complex.re_sum]; exact Complex.re_le_norm _

private theorem denominator (v : ℕ) (hv : 0 < v) :
    (16*v^10) / (16*v^10).gcd (v^2) = 16*v^8 := by
  have heq : 16*v^10 = (16*v^8)*v^2 := by ring
  rw [Nat.gcd_eq_right (heq ▸ dvd_mul_left _ _), heq, Nat.mul_div_cancel _ (by positivity)]

private theorem root_bound (v : ℝ) (hv : 1 ≤ v) :
    Real.sqrt (16*v^10/v) * Real.sqrt (2+16*v^10/(v*(16*v^8))+16*v^8) ≤
      20*v^8*Real.sqrt v := by
  have hv0 : 0 < v := by linarith
  rw [show 16*v^10/v = 16*v^9 by field_simp,
    show 16*v^10/(v*(16*v^8)) = v by field_simp]
  have h1 : 1 ≤ v^8 := one_le_pow₀ hv
  have h2 : v ≤ v^8 := by simpa using pow_le_pow_right₀ hv (by decide : 1 ≤ 8)
  have hs : 2 + v + 16*v^8 ≤ 19*v^8 := by linarith
  have hsq : (Real.sqrt (16*v^9) * Real.sqrt (2+v+16*v^8))^2 ≤ (20*v^8*Real.sqrt v)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt hv0.le]
    calc 16*v^9*(2+v+16*v^8) ≤ 16*v^9*(19*v^8) := by gcongr
         _ ≤ _ := by nlinarith only [show 0 ≤ v^17 by positivity]
  exact le_of_sq_le_sq hsq (by positivity)

/-- An exact rational frequency with an arbitrarily large odd modulus tests the
printed denominator in Lemma 8.1 on page 31. -/
theorem printed_typeI_test (K : ℝ) (hK : 0 < K) (X : ℕ) :
    ∃ v : ℕ, X ≤ v ∧ Odd v ∧ 2 ≤ v ∧
    let N : ℕ := 16*v^10
    let qv : ℕ := N / N.gcd (v^2)
    K * Real.sqrt ((N:ℝ)/v) * Real.sqrt (2+(N:ℝ)/(v*qv)+qv) * Real.log N ^ 1000 <
      ‖∑ n ∈ block v, eC (2*n/(N:ℝ))‖ := by
  obtain ⟨V,hV⟩ := eventually_log_rpow_le_sqrt (100*(K+1)*14^1000) 1000
  let v := 2 * (max X V + 1) + 1
  have hv : 2 ≤ v := by dsimp [v]; omega
  have hx : X ≤ v := by dsimp [v]; omega
  have hvv : V ≤ v := by dsimp [v]; omega
  refine ⟨v,hx,⟨max X V + 1,rfl⟩,hv,?_⟩
  dsimp only
  rw [denominator v (by omega)]
  push_cast
  have hv2 : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0:ℝ) < v := by linarith
  have hl : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hlog : Real.log (16*(v:ℝ)^10) ≤ 14*Real.log v := by
    rw [Real.log_mul (by norm_num) (by positivity),
      show (16:ℝ)=2^4 by norm_num, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_log (by norm_num) hv2]
  have hp : Real.log (16*(v:ℝ)^10)^1000 ≤ (14*Real.log v)^1000 := by
    exact pow_le_pow_left₀ (Real.log_nonneg (by nlinarith [one_le_pow₀ (by linarith : (1:ℝ)≤v) (n:=10)])) hlog _
  have hh := hV v hvv
  rw [show (1000:ℝ)=(1000:ℕ) by norm_num, Real.rpow_natCast] at hh
  have hs : 20*K*(14*Real.log v)^1000 < Real.sqrt v / 2 := by
    rw [mul_pow]
    have hpos : 0 < 14^1000 * Real.log (v:ℝ)^1000 :=
      mul_pos (by positivity) (pow_pos (Real.log_pos (by linarith)) _)
    nlinarith only [hh,hpos,mul_pos hK hpos]
  calc _ ≤ K * (20*(v:ℝ)^8*Real.sqrt v) * (14*Real.log v)^1000 := by
          rw [mul_assoc K]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (root_bound (v:ℝ) (by linarith)) hK.le) hp (by positivity) (by positivity)
       _ = (20*K*(14*Real.log v)^1000) * ((v:ℝ)^8*Real.sqrt v) := by ring
       _ < (Real.sqrt v / 2) * ((v:ℝ)^8*Real.sqrt v) := by gcongr
       _ = (v:ℝ)^9/2 := by nlinarith only [Real.sq_sqrt hv0.le, show (v:ℝ)^8*(Real.sqrt v)^2 = v^9 by rw [Real.sq_sqrt hv0.le]; ring]
       _ ≤ _ := block_sum_lower v (by omega)

/-- The selected residue, endpoints, coefficient and frequency satisfy the
hypotheses in the printed estimate. Take R = 1, ρ = 0 and ε = 1/10. -/
theorem test_parameters (v : ℕ) (hv : 2 ≤ v) (hodd : Odd v) :
    let N : ℕ := 16*v^10
    let t : ℕ := 18*v^10
    Nat.Coprime 2 v ∧ Nat.Coprime 1 N ∧ 1 ≤ N ∧ N ≤ t ∧ t ≤ 2*N ∧
    (v:ℝ) ≤ (N:ℝ)^((1:ℝ)/10) ∧ (2:ℝ) ≤ (N:ℝ)^((2:ℝ)/5) ∧
    |(1/(N:ℝ)) - 1/N| ≤ 1/((N:ℝ)*v)^2 ∧
    ∀ m : ℕ, 0 < m → ‖(if m = 2 then 1 else 0 : ℂ)‖ ≤
      (m.divisors.card:ℝ)^2 * Real.log m := by
  dsimp only
  have hv2 : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0:ℝ) < v := by linarith
  have hbase : (1:ℝ) ≤ 16*(v:ℝ)^10 := by
    nlinarith [one_le_pow₀ (by linarith : (1:ℝ)≤v) (n:=10)]
  have hr : (v:ℝ) ≤ (16*(v:ℝ)^10)^((1:ℝ)/10) := by
    calc (v:ℝ) = ((v:ℝ)^10)^((1:ℝ)/10) := by
           rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [pow_pos hv0 10]) (by norm_num)
  push_cast
  refine ⟨hodd.coprime_two_left, Nat.coprime_one_left _, by have : 0 < v^10 := pow_pos (by omega) _; omega,
    by omega, by omega, hr, hv2.trans (hr.trans (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num))), ?_, ?_⟩
  · rw [sub_self, abs_zero]
    positivity
  · intro m hm
    by_cases he : m = 2
    · subst m
      norm_num [show (2:ℕ).divisors.card=2 by decide]
      linarith [Real.log_two_gt_d9]
    · simp [he]
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))

/-- The full sum over both possible values of m equals the block under test. -/
theorem full_inner_sum (v : ℕ) :
    (∑ m ∈ Icc 1 2, ∑ n ∈ (range (18*v^10+1)).filter
      (fun n : ℕ => 16*v^10 ≤ m*n ∧ m*n ≤ 18*v^10 ∧ m*n ≡ 2 [MOD v]),
      (if m = 2 then 1 else 0 : ℂ) * eC ((m:ℝ)*n/(16*(v:ℝ)^10))) =
    ∑ n ∈ block v, eC (2*n/(16*(v:ℝ)^10)) := by
  have hf : (range (18*v^10+1)).filter
      (fun n : ℕ => 16*v^10 ≤ 2*n ∧ 2*n ≤ 18*v^10 ∧ 2*n ≡ 2 [MOD v]) = block v := by
    ext n
    simp only [block, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨_,hl,hu,hmod⟩
      exact ⟨⟨by omega,by omega⟩,hmod⟩
    · rintro ⟨⟨hl,hu⟩,hmod⟩
      exact ⟨by omega, by omega, by omega, hmod⟩
  rw [show Icc 1 2 = ({1,2}:Finset ℕ) by decide]
  simp [hf]

#print axioms test_parameters
#print axioms full_inner_sum
#print axioms block_sum_lower
#print axioms printed_typeI_test
end LeanLab.Teravainen2016.TypeIQuestion
