import LeanLab.HelfgottMajor.SPLIT_seventeen_right_rectangle_bound_F9917

/-!
# Self-contained FALSE witness for conductor seventeen rectangle leaf (tag v7k3m)

The witness proof inlines its private helpers so that the file builds against main
without any extra module beyond the target import. AI wrote this Lean code.
-/

namespace LeanLab.HelfgottMajor
open Complex Set

/-- A scaled exponential Taylor certificate for one term of a Dirichlet polynomial.
The input logarithm, Taylor polynomial and final power each have an explicit error. -/
private theorem nat_cpow_taylor_certificate_v7k3m {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (s A B : ℂ) (l δ e d : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s.re)
    (hlog : |Real.log n-l| ≤ δ) (hclose : ‖s‖*δ < 1)
    (hz : ‖(-s)*(l:ℂ)/K‖ ≤ 0.6) (hA : ‖A‖ ≤ 1)
    (hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s)*(l:ℂ)/K)^j / j.factorial)-A‖ ≤ e)
    (hPow : ‖A^K-B‖ ≤ d) :
    ‖(n:ℂ)^(-s)-B‖ ≤ 2*‖s‖*δ + K*(0.000000002+e)+d := by
  let z := (-s)*(l:ℂ)/K
  have hK' : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hlr : ((-s)*(l:ℂ)).re ≤ 0 := by
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hl
  have hzr : z.re ≤ 0 := by
    dsimp [z]
    rw [← Complex.ofReal_natCast K, Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hlr (Nat.cast_nonneg _)
  have hb : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hzr
  have hlarge : ‖Complex.exp ((-s)*(l:ℂ))‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hlr
  have hδ : ‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ ≤ ‖s‖*δ := by
    rw [← mul_sub, ← Complex.ofReal_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl ((-s)*(l:ℂ))
    ((-s)*(Real.log n:ℂ)) (hδ.trans_lt hclose)
  have hd : ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖ ≤ 2*‖s‖*δ := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n,
      ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
    calc _ ≤ (1+1)*‖Complex.exp ((-s)*(l:ℂ))‖*‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ := hdiff
         _ ≤ (1+1)*1*(‖s‖*δ) := by gcongr
         _ = _ := by ring
  let P := ∑ j ∈ Finset.range 10, z^j/j.factorial
  have he : ‖Complex.exp z-P‖ ≤ 0.000000002 := by
    have h := Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0<10)
    refine h.trans ?_
    calc _ ≤ (0.6:ℝ)^10*((11:ℝ)*((Nat.factorial 10:ℝ)*10)⁻¹) := by gcongr <;> norm_num
         _ ≤ _ := by norm_num [Nat.factorial]
  have hbase : ‖Complex.exp z-A‖ ≤ 0.000000002+e :=
    (norm_sub_le_norm_sub_add_norm_sub _ P _).trans (add_le_add he hTaylor)
  have hpower (k : ℕ) : ‖Complex.exp z^k-A^k‖ ≤ k*(0.000000002+e) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : Complex.exp z^(k+1)-A^(k+1) =
          (Complex.exp z^k-A^k)*A + Complex.exp z^k*(Complex.exp z-A) := by ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,norm_pow]
      have hk := pow_le_one₀ (norm_nonneg _) hb (n := k)
      calc _ ≤ (k*(0.000000002+e))*1+1*(0.000000002+e) := by
               have hae := (norm_nonneg _).trans hbase
               have hk' := (norm_nonneg _).trans ih
               gcongr
           _ = _ := by push_cast; ring
  have hprod : Complex.exp ((-s)*(l:ℂ)) = Complex.exp z^K := by
    rw [← Complex.exp_nat_mul]
    dsimp [z]
    congr 1
    field_simp
  calc _ ≤ ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖+
          ‖Complex.exp ((-s)*(l:ℂ))-B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖s‖*δ + (‖Complex.exp z^K-A^K‖+‖A^K-B‖) := by
         apply add_le_add hd
         rw [hprod]
         exact norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hpower K,hPow]

end LeanLab.HelfgottMajor

namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000
variable {q : ℕ} [NeZero q]

private lemma pair_mul_toC_v7k3m (z w : ℚ × ℚ) : (((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) + ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  have h1 : ((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) = (z.1:ℂ)*(w.1:ℂ) - (z.2:ℂ)*(w.2:ℂ) := by push_cast; ring
  have h2 : ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) = (z.1:ℂ)*(w.2:ℂ) + (z.2:ℂ)*(w.1:ℂ) := by push_cast; ring
  rw [h1, h2]; ring_nf; simp [Complex.I_sq]; ring
private lemma pair_add_toC_v7k3m (z w : ℚ × ℚ) : (((z.1 + w.1 : ℚ) : ℂ) + ((z.2 + w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) + ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_sub_toC_v7k3m (z w : ℚ × ℚ) : (((z.1 - w.1 : ℚ) : ℂ) + ((z.2 - w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_scale_toC_v7k3m (r : ℚ) (z : ℚ × ℚ) : (((r*z.1 : ℚ) : ℂ) + ((r*z.2 : ℚ) : ℂ) * Complex.I) = (r : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) := by push_cast; ring
private lemma pair_pow_toC_v7k3m (z : ℚ × ℚ) (n : ℕ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    (((gpow z n).1 : ℂ) + ((gpow z n).2 : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))^n := by
  dsimp only; induction n with
  | zero => norm_num
  | succ n ih =>
    simp only []; rw [pair_mul_toC_v7k3m]; rw [ih, pow_succ]; ring
private lemma log_series_error_v7k3m {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    |Real.log n - (l : ℝ)| ≤ 1 / 10000000 := by
  let b := Nat.clog 2 n; let x : ℚ := 1 - (n : ℚ) / 2^b; let u : ℚ := b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9; change |Real.log n - (l : ℝ)| ≤ 1 / 10000000; have htab : ∀ j : Fin 513, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2^(Nat.clog 2 j.val) ∧
      2^(Nat.clog 2 j.val) ≤ 2*j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, by omega⟩ hn; change b ≤ 9 at hb; change n ≤ 2^b at hl; change 2^b ≤ 2*n at hh; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2^b := by exact_mod_cast hl
  have hbh : (2 : ℝ)^b ≤ 2*n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2^b := by simp [x]
  have hx0 : 0 ≤ (x : ℝ) := by rw [hxr]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbl)
  have hx2 : (x : ℝ) ≤ 1 / 2 := by rw [hxr]; have : (1/2 : ℝ) ≤ n / 2^b := (le_div_iff₀ (by positivity)).mpr (by linarith); linarith
  have he := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ))
    (by rw [abs_of_nonneg hx0]; linarith) 30
  rw [abs_of_nonneg hx0] at he; have he' : ((x : ℝ) ^ 31) / (1 - (x : ℝ)) ≤ 1 / 100000000 := by apply (div_le_iff₀ (by linarith)).mpr; have hp := pow_le_pow_left₀ hx0 hx2 31; norm_num at hp; linarith
  have heq : Real.log (1 - (x : ℝ)) = Real.log n - b * Real.log 2 := by rw [hxr, sub_sub_cancel, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  rw [heq] at he; have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10:ℚ)^9*u); have hfloor' := Int.lt_floor_add_one ((10:ℚ)^9*u); have hround : l ≤ u ∧ u < l + 1 / 10^9 := by
    dsimp only [l]; constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (l : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (l : ℝ) + 1 / 10^9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < ((l + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi; exact hi
  obtain ⟨hlo, hup⟩ := abs_le.mp (he.trans he'); have h2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b); have h2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b); rw [abs_le]; constructor <;> linarith [hround'.1, hround'.2, Nat.cast_nonneg (α := ℝ) b]
private lemma nat_cpow_split_v7k3m (b : ℕ) (hb : 0 < b) (s0 w : ℂ) : (b : ℂ)^(-(s0 + w)) = (b : ℂ)^(-s0) * Complex.exp (-w * (Real.log b : ℂ)) := by
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hlog : Complex.log (b : ℂ) = (Real.log b : ℂ) := by rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg b)]
  rw [Complex.cpow_def_of_ne_zero hbne, Complex.cpow_def_of_ne_zero hbne, hlog]; rw [← Complex.exp_add]; congr 1; ring
private lemma geom_tail_v7k3m (x w : ℂ) (hx : x ≠ 0) (hxw : x + w ≠ 0) (N : ℕ) : (x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) = (-w)^(N + 1) / (x^(N + 1) * (x + w)) := by
  induction N with
  | zero =>
      simp; field_simp [hx, hxw]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ]; have hxN : x^(N + 2) ≠ 0 := pow_ne_zero _ hx
      calc (x + w)⁻¹ - (∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) + (-w)^(N + 1) / x^(N + 1 + 1))
          = ((x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1)) - (-w)^(N + 1) / x^(N + 2) := by ring
        _ = (-w)^(N + 1) / (x^(N + 1) * (x + w)) - (-w)^(N + 1) / x^(N + 2) := by rw [ih]
        _ = (-w)^(N + 1 + 1) / (x^(N + 1 + 1) * (x + w)) := by field_simp [hx, hxw, hxN]; ring
private lemma nat_cpow_norm_le_one_v7k3m (b : ℕ) (hb1 : 1 ≤ b) (z : ℂ) (hz : 0 ≤ z.re) : ‖(b : ℂ)^(-z)‖ ≤ 1 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
  rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
private lemma pair_sum_toC_v7k3m {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) : (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) = ∑ i ∈ s, (((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have hL : ((((f a + s.sum f).1 : ℚ) : ℂ) + ((f a + s.sum f).2 : ℚ) * Complex.I) =
          (((f a).1 : ℂ) + ((f a).2 : ℂ) * Complex.I) +
            (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) := by
        exact pair_add_toC_v7k3m (f a) (s.sum f)
      rw [hL, ← ih]
private lemma round9_coord_v7k3m (u : ℚ) : |(u : ℝ) - (((⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℝ)| ≤ 1 / 1000000000 := by
  let r : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9; change |(u : ℝ) - (r : ℝ)| ≤ 1 / 1000000000; have hl : r ≤ u := by dsimp only [r]; apply (div_le_iff₀ (by norm_num : (0:ℚ) < (10:ℚ)^9)).mpr; rw [mul_comm u]; exact Int.floor_le _
  have hh : u < r + (1:ℚ) / 1000000000 := by
    dsimp only [r]; have h := Int.lt_floor_add_one ((10:ℚ)^9 * u); have h' : (10:ℚ)^9 * u < (⌊(10:ℚ)^9 * u⌋ : ℚ) + 1 := by exact_mod_cast h
    rw [← sub_pos] at h' ⊢; have hd : (0:ℚ) < (10:ℚ)^9 := by norm_num
    field_simp [hd]; nlinarith [h']
  have hl' : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hl
  have hh' : (u : ℝ) < (r : ℝ) + 1 / 1000000000 := by
    have hcast : ((r + (1:ℚ) / 1000000000 : ℚ) : ℝ) = (r : ℝ) + 1 / 1000000000 := by push_cast; ring
    rw [← hcast]; exact_mod_cast hh
  have hu : (0:ℝ) ≤ (u:ℝ) - (r:ℝ) := by linarith
  rw [abs_of_nonneg hu]; linarith
private lemma round9_pair_error_v7k3m (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) + (((⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) * Complex.I))‖ ≤ 2 / 1000000000 := by
  let r1 : ℚ := (⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9; let r2 : ℚ := (⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9; change ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I))‖ ≤ 2 / 1000000000; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).re =
      (z.1 : ℝ) - (r1 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).im =
      (z.2 : ℝ) - (r2 : ℝ) := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hre, him]; have h1 := round9_coord_v7k3m z.1; have h2 := round9_coord_v7k3m z.2; change |(z.1:ℝ) - (r1:ℝ)| ≤ _ at h1; change |(z.2:ℝ) - (r2:ℝ)| ≤ _ at h2; linarith
private lemma chain_sq_step_v7k3m (u v w : ℂ) (e : ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1 + 1/1000) (he : ‖u - v‖ ≤ e) (hw : ‖v^2 - w‖ ≤ 2/1000000000) : ‖u^2 - w‖ ≤ (201/100 : ℝ) * e + 2/1000000000 := by
  have h1 : ‖u^2 - v^2‖ ≤ (201/100 : ℝ) * e := by
    have hid : u^2 - v^2 = (u - v) * (u + v) := by ring
    rw [hid, norm_mul]; have huv : ‖u + v‖ ≤ 2 + 1/1000 := by have h := norm_add_le u v; linarith
    have he0 : 0 ≤ e := le_trans (norm_nonneg _) he; have hvn : 0 ≤ ‖u - v‖ := norm_nonneg _; nlinarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (u^2) (v^2) w; linarith
private lemma pair_inv_toC_v7k3m (z : ℚ × ℚ) (hz : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) ≠ 0) : (((z.1/(z.1^2+z.2^2) : ℚ) : ℂ) + ((-z.2/(z.1^2+z.2^2) : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹ := by
  have hd : z.1^2 + z.2^2 ≠ 0 := by
    intro h0; have hr : (z.1:ℝ)^2 + (z.2:ℝ)^2 = 0 := by
      have h1 : ((z.1^2 + z.2^2 : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h1; exact h1
    have h1 : (z.1:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    have h2 : (z.2:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    apply hz; have hc1 : (z.1:ℂ) = 0 := by exact_mod_cast h1
    have hc2 : (z.2:ℂ) = 0 := by exact_mod_cast h2
    simp [hc1, hc2]
  apply eq_inv_of_mul_eq_one_left; have hdC : ((z.1:ℂ)^2 + (z.2:ℂ)^2) ≠ 0 := by
    have : ((z.1:ℂ)^2 + (z.2:ℂ)^2) = ((z.1^2 + z.2^2 : ℚ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast hd
  push_cast; field_simp [hdC]; ring_nf; simp [Complex.I_sq]
private lemma Rcoef_spec_v7k3m (q : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_v7k3m z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_v7k3m z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_v7k3m z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_v7k3m r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_v7k3m z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((3*q+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((3*q+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : ((((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-(((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring
private lemma C_sum3x_v7k3m (f : ℕ → ℚ × ℚ) :
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    (((sum3 f).1 : ℂ) + ((sum3 f).2 : ℂ) * Complex.I)
      = ∑ n ∈ Finset.range 3, (((f n).1 : ℂ) + ((f n).2 : ℂ) * Complex.I) := by
  intro gadd sum3; dsimp only [sum3, gadd]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring
private lemma Tcoef_spec_v7k3m (q : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range 3).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (3*q+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (3*q+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sum3 Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_v7k3m z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_v7k3m z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_v7k3m r z
  have Hsum3 : ∀ f : ℕ → ℚ × ℚ, TC (sum3 f) = ∑ n ∈ Finset.range 3, TC (f n) := by intro f; exact C_sum3x_v7k3m f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by intro sf f; dsimp only [TC]; exact pair_sum_toC_v7k3m sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range 3).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range 3).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from Hsum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
private lemma E_poly2_v7k3m (l w : ℂ) : (∑ m ∈ Finset.range 9, (-w * l)^m / (m.factorial : ℂ)) = ∑ m ∈ Finset.range 9, ((((-1:ℂ)^m) * l^m) / (m.factorial : ℂ)) * w^m := by
  refine Finset.sum_congr rfl ?_; intro m hm; have h1 : (-w * l)^m = (-1:ℂ)^m * l^m * w^m := by rw [show (-w * l) = ((-1) * w) * l by ring, mul_pow, mul_pow]; ring
  rw [h1]; ring
private lemma R_poly2_v7k3m (q a : ℕ) (s0 w : ℂ) (hs1 : s0 - 1 ≠ 0) :
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    let R : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1)) + 1/2 + B*(s0+w)
    let g : ℕ → ℂ := fun j => if j=0 then A*(s0-1)⁻¹ + 1/2 + B*s0
      else if j=1 then -(A)*((s0-1)^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
    R = ∑ j ∈ Finset.range 9, g j * w^j := by
  intro A B R g; have hsum : (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1))
      = ∑ j ∈ Finset.range 9, ((-1:ℂ)^j * w^j) / (s0-1)^(j+1) := by
    refine Finset.sum_congr rfl ?_; intro j hj; rw [show (-w)^j = (-1:ℂ)^j * w^j by
      rw [show (-w:ℂ) = (-1)*w by ring, mul_pow]]
  dsimp only [R, g]; rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; field_simp [hs1]; ring
private lemma conv9_v7k3m (f g : ℕ → ℂ) (w : ℂ) : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j) = ∑ k ∈ Finset.range 17, (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k := by
  have hL : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j)
      = ∑ p ∈ (Finset.range 9) ×ˢ (Finset.range 9), f p.1 * g p.2 * w^(p.1+p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']; refine Finset.sum_congr rfl ?_; intro p hp; rw [pow_add]; ring
  have hR : (∑ k ∈ Finset.range 17,
        (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k)
      = ∑ x ∈ (Finset.range 17).sigma (fun k => Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)),
          f (x.1 - x.2) * g x.2 * w^x.1 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]
  rw [hL, hR]; refine Finset.sum_nbij' (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.2⟩ : Sigma fun k => ℕ))
    (fun x : Sigma fun k => ℕ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; refine ⟨?_, ?_, ?_⟩
    · omega
    · by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
    · simp only [min_def]; by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hj8 : j ≤ 8 := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    simp only [Finset.mem_product, Finset.mem_range]; constructor
    · by_cases h : k ≤ 8
      · simp only [h, if_true] at hjlo; omega
      · simp only [h, if_false] at hjlo; omega
    · exact lt_of_le_of_lt hj8 (by norm_num)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; ext
    · show p.1 + p.2 - p.2 = p.1
      omega
    · rfl
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    ext
    · show k - j + j = k
      omega
    · rfl
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; have hsub : p.1 + p.2 - p.2 = p.1 := by omega
    rw [hsub, pow_add]
private lemma sum9_17_v7k3m (f : ℕ → ℂ) (w : ℂ) : (Finset.range 9).sum (fun m => f m * w^m) = (Finset.range 17).sum (fun k => (if k ≤ 8 then f k else 0) * w^k) := by
  rw [show (17:ℕ) = 9 + 8 by decide, Finset.sum_range_add]; have htail : (Finset.range 8).sum (fun x => (if 9 + x ≤ 8 then f (9 + x) else 0) * w^(9+x)) = 0 := by apply Finset.sum_eq_zero; intro x hx; have hx8 := Finset.mem_range.mp hx; rw [if_neg (by omega), zero_mul]
  rw [htail, add_zero]; refine Finset.sum_congr rfl ?_; intro k hk; have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
  rw [if_pos hk8]
private lemma cpow_div_nat_v7k3m (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (w : ℂ) : ((M:ℂ)/(q:ℂ))^w = (M:ℂ)^w / (q:ℂ)^w := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : Complex.log (M:ℂ) = (Real.log M : ℂ) := by rw [← Complex.ofReal_natCast M, Complex.ofReal_log (Nat.cast_nonneg M)]
  have hlogq : Complex.log (q:ℂ) = (Real.log q : ℂ) := by rw [← Complex.ofReal_natCast q, Complex.ofReal_log (Nat.cast_nonneg q)]
  have hlogdiv : Complex.log ((M:ℂ)/(q:ℂ)) = ((Real.log M - Real.log q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast M, ← Complex.ofReal_natCast q, ← Complex.ofReal_div,
      ← Complex.ofReal_log (by positivity)]
    congr 1; exact Real.log_div hMR.ne' hqR.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hMC hqC), Complex.cpow_def_of_ne_zero hMC,
    Complex.cpow_def_of_ne_zero hqC, hlogdiv, hlogM, hlogq, ← Complex.exp_sub]
  congr 1; push_cast; ring
private lemma cpow_mul_div_base_nat_v7k3m (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (s : ℂ) : (q:ℂ)^(-s) * (((M:ℂ)/(q:ℂ)))^(-s) = (M:ℂ)^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cpow_div_nat_v7k3m q M hq hM (-s)]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by simp [hqC]
  field_simp [hqpow]
private lemma cpow_one_sub_nat_v7k3m (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(1-s) = (M:ℂ) * (M:ℂ)^(-s) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
private lemma cpow_neg_sub_one_nat_v7k3m (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(-s-1) = (M:ℂ)^(-s) / (M:ℂ) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]
private lemma cpow_frac_aux_v7k3m (q n a : ℕ) (hq : 0 < q) (hna : 0 < q*n+a) (s : ℂ) : (q:ℂ)^(-s) * (((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s)) = (((q*n+a:ℕ):ℂ))^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((q*n+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; exact cpow_mul_div_base_nat_v7k3m q (q*n+a) hq hna s
private lemma cpow_half_aux_v7k3m (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s))/2) = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; have h := cpow_mul_div_base_nat_v7k3m q (3*q+a) hq hMpos s
  calc (q:ℂ)^(-s) * (((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s))/2)
      = ((q:ℂ)^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s)))/2 := by ring
    _ = (((3*q+a:ℕ):ℂ))^(-s)/2 := by rw [h]
    _ = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by ring
private lemma cpow_pole_aux_v7k3m (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(1-s))/(s-1)) = (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_v7k3m q (3*q+a) hq hMpos (1-s)]; rw [cpow_one_sub_nat_v7k3m (3*q+a) hMpos s, cpow_one_sub_nat_v7k3m q hq s]; have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma cpow_B2_aux_v7k3m (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * (s * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s-1))) / 12) = (((3*q+a:ℕ):ℂ))^(-s) * (((q:ℂ)*s)/(12*(((3*q+a:ℕ):ℂ)))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_v7k3m q (3*q+a) hq hMpos (-s-1)]; rw [cpow_neg_sub_one_nat_v7k3m (3*q+a) hMpos s, cpow_neg_sub_one_nat_v7k3m q hq s]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma EM2_single_eq_v7k3m (q : ℕ) (hq : 0 < q) (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) : (q:ℂ)^(-s) * ( ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))) + ((3:ℂ) + (a:ℂ)/q)^(1-s)/(s-1) + ((3:ℂ) + (a:ℂ)/q)^(-s)/2 + s * ((3:ℂ) + (a:ℂ)/q)^(-s-1)/12) = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s)) + (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))
      = ∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro n hn; have hna : 0 < q*n+a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux_v7k3m q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_aux_v7k3m q a hq s, cpow_half_aux_v7k3m q a hq s, cpow_B2_aux_v7k3m q a hq s]; ring
private lemma TC_norm_sq_v7k3m (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 = ((z.1^2 + z.2^2 : ℚ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; push_cast; ring
private lemma TC_norm_le_gabs1_v7k3m (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ ((|z.1| + |z.2| : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; have h1 : ((|z.1| + |z.2| : ℚ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by push_cast; simp [Rat.cast_abs]
  rw [h1]
private lemma two_pi_exp_le_v7k3m : 2 * Real.pi * Real.exp 1 ≤ 171 / 10 := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hprod : Real.pi * Real.exp 1 ≤ (31416 / 10000 : ℝ) * (27182818286 / 10000000000 : ℝ) :=
    mul_le_mul hpi he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  norm_num at hprod ⊢; linarith
private lemma Ubound_v7k3m (b : ℕ) (hb : 0 < b) (u : ℚ) (hu : 0 < u) (hsq : (1 / ((b : ℝ) * (u : ℝ)))^2 ≤ (b : ℝ)) : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (u : ℝ) := by
  have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hsqrt : (1 / ((b:ℝ)*(u:ℝ))) ≤ Real.sqrt (b:ℝ) := Real.le_sqrt_of_sq_le hsq; have hpos : 0 < (b:ℝ) * (u:ℝ) := by positivity
  have hleft : ((b:ℝ)*(u:ℝ)) * (1/((b:ℝ)*(u:ℝ))) = 1 := by field_simp
  have h2 : (1:ℝ) ≤ (b:ℝ)*(u:ℝ)*Real.sqrt (b:ℝ) := by rw [← hleft]; exact mul_le_mul_of_nonneg_left hsqrt hpos.le
  have hrpow : ((b:ℝ)) ^ (-3/2 : ℝ) = 1 / ((b:ℝ) * Real.sqrt (b:ℝ)) := by
    rw [show (-3/2:ℝ) = (-1:ℝ) + (-(1/2):ℝ) by norm_num, Real.rpow_add hb0,
      Real.rpow_neg_one, Real.rpow_neg hb0.le, Real.sqrt_eq_rpow]
    field_simp [hb0.ne']
  rw [hrpow, div_le_iff₀ (by positivity : 0 < (b:ℝ)*Real.sqrt (b:ℝ))]; nlinarith [h2]
private lemma term_chi_rpow_le_v7k3m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (hb1 : 1 ≤ b) (sre : ℝ) (hsre : 1/2 ≤ sre) (U : ℚ) (hU : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (U : ℝ)) : ‖χ a‖ * ((b : ℕ) : ℝ)^(-sre - 1) ≤ (U : ℝ) := by
  have hnorm : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ (a : ZMod q); have hnonneg : 0 ≤ (((b : ℕ) : ℝ))^(-sre - 1) := Real.rpow_nonneg (by positivity) _; have h1 : ‖χ a‖ * (((b : ℕ) : ℝ))^(-sre - 1) ≤ 1 * (((b : ℕ) : ℝ))^(-sre - 1) :=
    mul_le_mul_of_nonneg_right hnorm hnonneg
  have hb1' : (1:ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb1
  have h2 : (((b : ℕ) : ℝ))^(-sre - 1) ≤ (((b : ℕ) : ℝ))^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
  have h3 : (((b : ℕ) : ℝ))^(-3/2 : ℝ) ≤ (U : ℝ) := by simpa using hU
  rw [one_mul] at h1; linarith
open Complex
private lemma q_rpow_base_eq_v7k3m (q a : ℕ) (hq : 0 < q) (s : ℝ) : (q : ℝ)^(-s) * ((3 : ℝ) + (a : ℝ) / (q : ℝ))^(-s-1) = (q : ℝ) * ((3*q + a : ℕ) : ℝ)^(-s-1) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hM0 : (0:ℝ) < ((3*q + a : ℕ):ℝ) := by positivity
  have hbase : (3:ℝ) + (a:ℝ)/(q:ℝ) = ((3*q+a:ℕ):ℝ)/(q:ℝ) := by push_cast; field_simp [hq0.ne']
  rw [hbase, Real.div_rpow hM0.le hq0.le]; have hqid : (q:ℝ)^(-s) = (q:ℝ) * (q:ℝ)^(-s-1) := by
    calc (q:ℝ)^(-s) = (q:ℝ)^(1 + (-s-1)) := by congr 1; ring
      _ = (q:ℝ)^1 * (q:ℝ)^(-s-1) := Real.rpow_add hq0 1 _
      _ = (q:ℝ) * (q:ℝ)^(-s-1) := by rw [Real.rpow_one]
  have hqpow : (q:ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'; have hMpow : ((3*q+a:ℕ):ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'; rw [mul_div_assoc', div_eq_iff hqpow, hqid] <;> ring
private lemma q_rpow_sum_eq_v7k3m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (sre : ℝ) : (q:ℝ)^(-sre) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) = (q:ℝ) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by
  have hq : 0 < q := NeZero.pos q; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have hb := q_rpow_base_eq_v7k3m q a hq sre
  calc (q:ℝ)^(-sre) * (‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1))
      = ‖χ a‖ * ((q:ℝ)^(-sre) * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) := by ring
    _ = ‖χ a‖ * ((q:ℝ) * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by rw [hb]
    _ = (q:ℝ) * (‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by ring
open Complex
private lemma LFunction_sub_Tactual_bound_v7k3m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : ‖DirichletCharacter.LFunction χ s - ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ)))))‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hEM := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved χ hs h1 3; have hqpos : 0 < q := NeZero.pos q; have heq : (q:ℂ)^(-s) * (∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
        (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
        s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
      = ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have hsingle := EM2_single_eq_v7k3m q hqpos a ha1 s h1; have hsingle' : (q:ℂ)^(-s) * (
        ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)))
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(1-s)/(s-1)
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s)/2
          + s * (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s-1)/12)
        = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s)))
          + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
      simpa using hsingle
    calc (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
        = χ a * ((q:ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12)) := by ring
      _ = χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by rw [hsingle']
  rw [heq] at hEM; exact hEM
private lemma logC_eq_series_check_v7k3m (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 68) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0
    l = logC n := by
  interval_cases n <;> decide +kernel
private theorem logC_bound_v7k3m (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 68) : |Real.log n - (((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0) n : ℚ) : ℝ)| ≤ 1 / 100000 := by
  have h1 := log_series_error_v7k3m (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_v7k3m n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma logC_bound_tight_v7k3m (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 68) : |Real.log n - ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0) n : ℝ)| ≤ 1 / 10000000 := by
  have h1 := log_series_error_v7k3m (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_v7k3m n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma baseT_map32_v7k3m (n : ℕ) (σ t : ℚ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
  intro gmul gscale gpow logC baseT s0; have hsum : (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) := by
    simp only [baseT]; rw [pair_sum_toC_v7k3m]
  rw [hsum]; refine Finset.sum_congr rfl ?_; intro j hj; have hscale : ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) =
      ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).1 : ℂ) +
        ((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).2 : ℂ) * Complex.I)) := by
    exact pair_scale_toC_v7k3m _ _
  rw [hscale]; have hpow := pair_pow_toC_v7k3m (-σ * (logC n / 32), -t * (logC n / 32)) j; dsimp only at hpow; rw [hpow]; have hbase : (((-σ * (logC n / 32) : ℚ) : ℂ) + ((-t * (logC n / 32) : ℚ) : ℂ) * Complex.I) =
      (-s0) * (((logC n : ℚ) : ℂ) / 32) := by
    simp only [s0]; push_cast; ring
  have hbase2 : (-s0) * (((logC n : ℚ) : ℂ) / 32) =
      (-s0) * ((((logC n : ℚ) : ℝ) / 32 : ℂ)) := by
    push_cast; ring
  rw [hbase, hbase2]; rw [show (((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (((j.factorial : ℕ) : ℂ))⁻¹ by
    push_cast; rfl]
  ring
private lemma base_chain_approx32_v7k3m (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 68) (σ t : ℚ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht0 : -11/10 ≤ t) (ht1 : t ≤ 5 / 2) (B : ℚ × ℚ) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2);
    let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1);
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2);
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let round9 := fun x : ℚ => (⌊(10:ℚ)^9 * x⌋ : ℚ)/(10:ℚ)^9;
    let rpair := fun z : ℚ×ℚ => (round9 z.1, round9 z.2);
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0;
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j));
    let c : ℚ := 99999999/100000000;
    let r0 := rpair (gscale c (baseT n σ t));
    let r1 := rpair (gmul r0 r0);
    let r2 := rpair (gmul r1 r1);
    let r3 := rpair (gmul r2 r2);
    let r4 := rpair (gmul r3 r3);
    let r5 := rpair (gmul r4 r4);
    B = r5 →
    ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B.1 : ℂ) + (B.2 : ℂ) * Complex.I))‖ ≤ 1 / 50000 := by
  intro gadd gmul gscale gpow round9 rpair logC baseT c r0 r1 r2 r3 r4 r5 hB; let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set lR : ℝ := ((logC n : ℚ) : ℝ); have hlog : |Real.log n - lR| ≤ 1 / 10000000 := by
    have h := logC_bound_tight_v7k3m n hn2 hn64; simpa [lR, logC] using h
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast hσ0
  have hσle1 : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ1
  have ht0' : -(11/10 : ℝ) ≤ (t : ℝ) := by
    have h : ((-11/10 : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    norm_num at h ⊢; exact h
  have ht1' : (t : ℝ) ≤ 5/2 := by
    have h : (t : ℝ) ≤ ((5/2 : ℚ) : ℝ) := by exact_mod_cast ht1
    norm_num at h ⊢; exact h
  have hs0sq : ‖s0‖^2 ≤ (3 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have hre : s0.re = (σ : ℝ) := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him]
    have hσ2 : (σ : ℝ)^2 ≤ 1 := by
      nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hσ1)]
    have ht2 : (t : ℝ)^2 ≤ (5/2 : ℝ)^2 := by
      have hprod : 0 ≤ ((5/2 : ℝ) - (t:ℝ)) * ((t:ℝ) + 5/2) :=
        mul_nonneg (by linarith [ht1']) (by linarith [ht0'])
      nlinarith [hprod, ht1']
    nlinarith [hσ2, ht2]
  have hs0norm : ‖s0‖ ≤ 3 := by nlinarith [norm_nonneg s0]
  have hl69 : (69 / 100 : ℝ) ≤ lR := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hl_nonneg : 0 ≤ lR := by linarith
  have hl3 : lR ≤ 5 := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else if n = 65 then ((834877453:ℚ)/(200000000)) else if n = 66 then ((2094827369:ℚ)/(500000000)) else if n = 67 then ((840938523:ℚ)/(200000000)) else if n = 68 then ((4219507701:ℚ)/(1000000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hznorm : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ≤ (0.6 : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl_nonneg]
    have h32 : ‖((32:ℕ):ℂ)‖ = 32 := by norm_num
    rw [h32]
    calc ‖s0‖ * lR / 32 ≤ 3 * 5 / 32 := by
          apply div_le_div_of_nonneg_right ?_ (by norm_num); exact mul_le_mul hs0norm hl3 hl_nonneg (by norm_num)
      _ ≤ (0.6 : ℝ) := by norm_num
  set P : ℂ := ∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ); set A : ℂ := (c : ℂ) * P; have hPmap : TC (baseT n σ t) = P := by
    have h := baseT_map32_v7k3m n σ t; have h' : TC (baseT n σ t) =
        ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
      dsimp only [TC]; exact h
    rw [h']; dsimp only [P, lR]; push_cast; ring_nf
  have hPnorm : ‖P‖ ≤ 1 + 2/1000000000 := by
    have hExp := Complex.exp_bound (x := (-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) (by linarith [hznorm]) (n := 10) (by decide); have hP : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ ≤ 2/1000000000 := by
      refine hExp.trans ?_; have hzpow10 : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (norm_nonneg _) hznorm 10
      have hcoefpos : (0:ℝ) ≤ (((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)) := by positivity
      calc ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)))
          ≤ (0.6 : ℝ) ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹))) := by
            exact mul_le_mul_of_nonneg_right hzpow10 hcoefpos
        _ ≤ 2/1000000000 := by norm_num [Nat.factorial]
    have hzre : ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)).re ≤ 0 := by
      have heq : (-s0) * (lR : ℂ) / ((32:ℕ):ℂ) =
          ((-((σ : ℝ) * lR / 32) : ℝ) : ℂ) + ((-((t : ℝ) * lR / 32) : ℝ) : ℂ) * Complex.I := by
        simp only [s0]; push_cast; ring
      rw [heq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, mul_one, Complex.add_im]
      have hσnn : (0:ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ0
      have : 0 ≤ (σ : ℝ) * lR / 32 := by positivity
      linarith
    have hE : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hzre
    have htri := norm_sub_le (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))) P; have : ‖P‖ ≤ ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ +
        ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ := by
      calc ‖P‖ = ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) -
            (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hA_le : ‖A‖ ≤ 1 := by
    have hcnorm : ‖(c : ℂ)‖ = (99999999:ℝ)/100000000 := by
      have hcval : (c : ℂ) = (((99999999:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    simp only [A, norm_mul, hcnorm]; nlinarith [hPnorm]
  have hmul : TC (gscale c (baseT n σ t)) = A := by
    have hs := pair_scale_toC_v7k3m c (baseT n σ t); rw [show TC (gscale c (baseT n σ t)) = (c:ℂ) * TC (baseT n σ t) from by
      dsimp only [TC, gscale]; exact pair_scale_toC_v7k3m c (baseT n σ t)]
    rw [hPmap]
  have hstep : ∀ (r s : ℚ × ℚ), s = rpair (gmul r r) → ‖TC r ^ 2 - TC s‖ ≤ 2/1000000000 := by
    intro r s hs; rw [hs]; have hm : TC (gmul r r) = TC r * TC r := by
      dsimp only [TC, gmul]; exact pair_mul_toC_v7k3m r r
    have hrnd : ‖TC (gmul r r) - TC (rpair (gmul r r))‖ ≤ 2/1000000000 := by
      have h := round9_pair_error_v7k3m (gmul r r); simpa [TC, rpair, round9] using h
    rw [sq, ← hm]; exact hrnd
  have he0 : ‖A - TC r0‖ ≤ 2/1000000000 := by
    have h := round9_pair_error_v7k3m (gscale c (baseT n σ t)); have h' : ‖TC (gscale c (baseT n σ t)) - TC (rpair (gscale c (baseT n σ t)))‖ ≤ 2/1000000000 := by
      dsimp only [TC, rpair, round9]; exact h
    rw [hmul] at h'; exact h'
  have hs0 : ‖TC r0 ^ 2 - TC r1‖ ≤ 2/1000000000 := hstep r0 r1 rfl; have hs1 : ‖TC r1 ^ 2 - TC r2‖ ≤ 2/1000000000 := hstep r1 r2 rfl; have hs2 : ‖TC r2 ^ 2 - TC r3‖ ≤ 2/1000000000 := hstep r2 r3 rfl; have hs3 : ‖TC r3 ^ 2 - TC r4‖ ≤ 2/1000000000 := hstep r3 r4 rfl; have hs4 : ‖TC r4 ^ 2 - TC r5‖ ≤ 2/1000000000 := hstep r4 r5 rfl; have hA2 : ‖A^2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA4 : ‖A^4‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA8 : ‖A^8‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA16 : ‖A^16‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hv0 : ‖TC r0‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := by
      calc ‖TC r0‖ = ‖A - (A - TC r0)‖ := by congr 1; ring
        _ ≤ ‖A‖ + ‖A - TC r0‖ := norm_sub_le _ _
    have hb : ‖A - TC r0‖ ≤ 1/1000000 := by
      refine he0.trans ?_; norm_num
    calc ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA_le hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he1 : ‖A^2 - TC r1‖ ≤ (201/100 : ℝ) * (2/1000000000) + 2/1000000000 :=
    chain_sq_step_v7k3m A (TC r0) (TC r1) (2/1000000000) hA_le hv0 he0 hs0
  have hv1 : ‖TC r1‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := by
      calc ‖TC r1‖ = ‖A^2 - (A^2 - TC r1)‖ := by congr 1; ring
        _ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := norm_sub_le _ _
    have hb : ‖A^2 - TC r1‖ ≤ 1/1000000 := by
      refine he1.trans ?_; norm_num
    calc ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA2 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he2 : ‖A^4 - TC r2‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^4 = (A^2)^2 := by ring
    rw [heq]; exact chain_sq_step_v7k3m (A^2) (TC r1) (TC r2) _ hA2 hv1 he1 hs1
  have hv2 : ‖TC r2‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := by
      calc ‖TC r2‖ = ‖A^4 - (A^4 - TC r2)‖ := by congr 1; ring
        _ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := norm_sub_le _ _
    have hb : ‖A^4 - TC r2‖ ≤ 1/1000000 := by
      refine he2.trans ?_; norm_num
    calc ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA4 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he3 : ‖A^8 - TC r3‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^8 = (A^4)^2 := by ring
    rw [heq]; exact chain_sq_step_v7k3m (A^4) (TC r2) (TC r3) _ hA4 hv2 he2 hs2
  have hv3 : ‖TC r3‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := by
      calc ‖TC r3‖ = ‖A^8 - (A^8 - TC r3)‖ := by congr 1; ring
        _ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := norm_sub_le _ _
    have hb : ‖A^8 - TC r3‖ ≤ 1/1000000 := by
      refine he3.trans ?_; norm_num
    calc ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA8 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he4 : ‖A^16 - TC r4‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^16 = (A^8)^2 := by ring
    rw [heq]; exact chain_sq_step_v7k3m (A^8) (TC r3) (TC r4) _ hA8 hv3 he3 hs3
  have hv4 : ‖TC r4‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := by
      calc ‖TC r4‖ = ‖A^16 - (A^16 - TC r4)‖ := by congr 1; ring
        _ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := norm_sub_le _ _
    have hb : ‖A^16 - TC r4‖ ≤ 1/1000000 := by
      refine he4.trans ?_; norm_num
    calc ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA16 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he5 : ‖A^32 - TC r5‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^32 = (A^16)^2 := by ring
    rw [heq]; exact chain_sq_step_v7k3m (A^16) (TC r4) (TC r5) _ hA16 hv4 he4 hs4
  have hPow : ‖A^32 - TC B‖ ≤ 1/1000000 := by
    rw [hB]; refine he5.trans ?_; norm_num
  have hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ)) - A‖ ≤ 3/100000000 := by
    have h1 : P - A = (1 - (c:ℂ)) * P := by simp only [A]; ring
    have hcnorm : ‖(1 - (c:ℂ))‖ = (1:ℝ)/100000000 := by
      have hcval : (1 - (c:ℂ)) = (((1:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have he : ‖P - A‖ ≤ 3/100000000 := by
      calc ‖P - A‖ = ‖(1 - (c:ℂ)) * P‖ := by rw [h1]
        _ = ‖(1 - (c:ℂ))‖ * ‖P‖ := norm_mul _ _
        _ = (1/100000000) * ‖P‖ := by rw [hcnorm]
        _ ≤ (1/100000000) * (1 + 2/1000000000) := by gcongr
        _ ≤ 3/100000000 := by norm_num
    change ‖P - A‖ ≤ 3/100000000; exact he
  have hclose : ‖s0‖ * (1 / 10000000) < 1 := by
    calc ‖s0‖ * (1/10000000) ≤ 3 * (1/10000000) := by gcongr
      _ < 1 := by norm_num
  have hcert := LeanLab.HelfgottMajor.nat_cpow_taylor_certificate_v7k3m (n := n) (K := 32) (by omega) (by decide)
    s0 A (TC B) lR (1 / 10000000) (3/100000000) (1/1000000)
    hl_nonneg hs0re hlog hclose hznorm hA_le hTaylor hPow
  have hfin : 2 * ‖s0‖ * (1 / 10000000) + (32:ℝ) * (0.000000002 + 3/100000000) + 1/1000000 ≤ 1 / 50000 := by
    have := hs0norm; linarith
  exact hcert.trans hfin
private lemma U_bound_all_seventeen_v7k3m (b : ℕ) (hb52 : 52 ≤ b) (hb68 : b ≤ 68) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 52 then (((2667:ℚ)/(1000000))) else if b = 53 then (((81:ℚ)/(31250))) else if b = 54 then (((2521:ℚ)/(1000000))) else if b = 55 then (((613:ℚ)/(250000))) else if b = 56 then (((2387:ℚ)/(1000000))) else if b = 57 then (((581:ℚ)/(250000))) else if b = 58 then (((283:ℚ)/(125000))) else if b = 59 then (((2207:ℚ)/(1000000))) else if b = 60 then (((269:ℚ)/(125000))) else if b = 61 then (((2099:ℚ)/(1000000))) else if b = 62 then (((2049:ℚ)/(1000000))) else if b = 63 then (((1:ℚ)/(500))) else if b = 64 then (((977:ℚ)/(500000))) else if b = 65 then (((1909:ℚ)/(1000000))) else if b = 66 then (((933:ℚ)/(500000))) else if b = 67 then (((57:ℚ)/(31250))) else if b = 68 then (((223:ℚ)/(125000))) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_v7k3m 52 (by norm_num) (((2667:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 53 (by norm_num) (((81:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 54 (by norm_num) (((2521:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 55 (by norm_num) (((613:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 56 (by norm_num) (((2387:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 57 (by norm_num) (((581:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 58 (by norm_num) (((283:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 59 (by norm_num) (((2207:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 60 (by norm_num) (((269:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 61 (by norm_num) (((2099:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 62 (by norm_num) (((2049:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 63 (by norm_num) (((1:ℚ)/(500))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 64 (by norm_num) (((977:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 65 (by norm_num) (((1909:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 66 (by norm_num) (((933:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 67 (by norm_num) (((57:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_v7k3m 68 (by norm_num) (((223:ℚ)/(125000))) (by norm_num) (by norm_num)
private lemma sum_norm_rpow_le_seventeen_v7k3m (χ : DirichletCharacter ℂ 17) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), ‖χ a‖ * ((3*17 + a : ℕ) : ℝ)^(-sre-1) ≤ ((37051/1000000 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 52 then (((2667:ℚ)/(1000000))) else if b = 53 then (((81:ℚ)/(31250))) else if b = 54 then (((2521:ℚ)/(1000000))) else if b = 55 then (((613:ℚ)/(250000))) else if b = 56 then (((2387:ℚ)/(1000000))) else if b = 57 then (((581:ℚ)/(250000))) else if b = 58 then (((283:ℚ)/(125000))) else if b = 59 then (((2207:ℚ)/(1000000))) else if b = 60 then (((269:ℚ)/(125000))) else if b = 61 then (((2099:ℚ)/(1000000))) else if b = 62 then (((2049:ℚ)/(1000000))) else if b = 63 then (((1:ℚ)/(500))) else if b = 64 then (((977:ℚ)/(500000))) else if b = 65 then (((1909:ℚ)/(1000000))) else if b = 66 then (((933:ℚ)/(500000))) else if b = 67 then (((57:ℚ)/(31250))) else if b = 68 then (((223:ℚ)/(125000))) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 17 : Finset ℕ),
      ‖χ a‖ * ((3*17 + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (51+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_v7k3m χ a (51+a) (by omega) sre hsre (U (51+a))
      (U_bound_all_seventeen_v7k3m (51+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a)) = (37051/1000000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a)) ≤ (37051/1000000 : ℚ) := by rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), U (51+a) : ℚ) : ℝ) ≤ ((37051/1000000 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 17 : Finset ℕ), ((U (51+a) : ℚ) : ℝ)) ≤ ((37051/1000000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR
private lemma sqrt2_half_close_lo_v7k3m (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/2) :
    |y - ((7071067:ℝ)/10000000)| ≤ 1/1000000 := by
  have hsqr_lo : (((7071067:ℝ)/10000000) - 1/1000000)^2 < 1/2 := by norm_num
  have hsqr2 : 1/2 < ((((7071067:ℝ)/10000000)) + 1/1000000)^2 := by norm_num
  have hyup : y < (7071067:ℝ)/10000000 + 1/1000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7071067:ℝ)/10000000 + 1/1000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (7071067:ℝ)/10000000 - 1/1000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
private lemma sqrt2_half_close_hi_v7k3m (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/2) :
    |y - ((7071068:ℝ)/10000000)| ≤ 1/1000000 := by
  have hsqr_lo : (((7071068:ℝ)/10000000) - 1/1000000)^2 < 1/2 := by norm_num
  have hsqr2 : 1/2 < ((((7071068:ℝ)/10000000)) + 1/1000000)^2 := by norm_num
  have hyup : y < (7071068:ℝ)/10000000 + 1/1000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7071068:ℝ)/10000000 + 1/1000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (7071068:ℝ)/10000000 - 1/1000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
private lemma sqrt2_half_close_neg_lo_v7k3m (y : ℝ) (hy0 : y ≤ 0) (hy : y^2 = 1/2) :
    |y - ((-7071067:ℝ)/10000000)| ≤ 1/1000000 := by
  have h := sqrt2_half_close_lo_v7k3m (-y) (by linarith) (by simpa using hy)
  have h2 : -y - (7071067:ℝ)/10000000 = -(y - ((-7071067:ℝ)/10000000)) := by ring
  rw [h2, abs_neg] at h; exact h
private lemma sqrt2_half_close_neg_hi_v7k3m (y : ℝ) (hy0 : y ≤ 0) (hy : y^2 = 1/2) :
    |y - ((-7071068:ℝ)/10000000)| ≤ 1/1000000 := by
  have h := sqrt2_half_close_hi_v7k3m (-y) (by linarith) (by simpa using hy)
  have h2 : -y - (7071068:ℝ)/10000000 = -(y - ((-7071068:ℝ)/10000000)) := by ring
  rw [h2, abs_neg] at h; exact h
private lemma sqrt_eighth_close_v7k3m (y : ℝ) (hy0 : 0 ≤ y) (hy : y^2 = 1/8) :
    |y - ((3535534:ℝ)/10000000)| ≤ 3/10000000 := by
  have hsqr_lo : (((3535534:ℝ)/10000000) - 3/10000000)^2 < 1/8 := by norm_num
  have hsqr2 : 1/8 < ((((3535534:ℝ)/10000000)) + 3/10000000)^2 := by norm_num
  have hyup : y < (3535534:ℝ)/10000000 + 3/10000000 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (3535534:ℝ)/10000000 + 3/10000000) h 2
    rw [hy] at hle; nlinarith
  have hylo : (3535534:ℝ)/10000000 - 3/10000000 < y := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ hy0 h 2
    rw [hy] at hle; nlinarith
  rw [abs_le]; constructor <;> linarith
private lemma quartic_root_close_pos_v7k3m (x : ℝ) (hx0 : 0 ≤ x) (h : 8*x^4 - 8*x^2 + 1 = 0) :
    (x^2 ≤ 1/2 ∧ |x - ((3826834:ℝ)/10000000)| ≤ 1/1000000) ∨
    (1/2 < x^2 ∧ |x - ((9238795:ℝ)/10000000)| ≤ 1/1000000) := by
  have hv2 : (x^2 - 1/2)^2 = 1/8 := by
    have e : (x^2 - 1/2)^2 = (8*x^4 - 8*x^2 + 1)/8 + 1/8 := by ring
    rw [e, h]; norm_num
  have hvc := sqrt_eighth_close_v7k3m |x^2 - 1/2| (abs_nonneg _) (by rw [sq_abs]; exact hv2)
  rcases le_or_gt (x^2) (1/2) with hle | hgt
  · left
    have hv_eq : |x^2 - 1/2| = 1/2 - x^2 := by rw [abs_of_nonpos (by linarith : x^2 - 1/2 ≤ 0)]; ring
    rw [hv_eq] at hvc
    have hvc' := abs_le.mp hvc
    have hx2lo : (1:ℝ)/2 - 3535537/10000000 ≤ x^2 := by linarith [hvc'.2]
    have hx2hi : x^2 ≤ (1:ℝ)/2 - 3535531/10000000 := by linarith [hvc'.1]
    refine ⟨hle, ?_⟩
    have hnum1 : ((3826834:ℝ)/10000000 - 1/1000000)^2 < (1:ℝ)/2 - 3535537/10000000 := by norm_num
    have hnum2 : (1:ℝ)/2 - 3535531/10000000 < ((3826834:ℝ)/10000000 + 1/1000000)^2 := by norm_num
    rw [abs_le]; constructor
    · by_contra hlt; push_neg at hlt
      have hlt' : x < (3826834:ℝ)/10000000 - 1/1000000 := by linarith
      have hp := pow_le_pow_left₀ hx0 (le_of_lt hlt') 2
      nlinarith
    · by_contra hge; push_neg at hge
      have hge' : (3826834:ℝ)/10000000 + 1/1000000 < x := by linarith
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3826834:ℝ)/10000000 + 1/1000000) (le_of_lt hge') 2
      nlinarith
  · right
    have hv_eq : |x^2 - 1/2| = x^2 - 1/2 := abs_of_pos (by linarith)
    rw [hv_eq] at hvc
    have hvc' := abs_le.mp hvc
    have hx2lo : (1:ℝ)/2 + 3535531/10000000 ≤ x^2 := by linarith [hvc'.1]
    have hx2hi : x^2 ≤ (1:ℝ)/2 + 3535537/10000000 := by linarith [hvc'.2]
    refine ⟨hgt, ?_⟩
    have hnum1 : ((9238795:ℝ)/10000000 - 1/1000000)^2 < (1:ℝ)/2 + 3535531/10000000 := by norm_num
    have hnum2 : (1:ℝ)/2 + 3535537/10000000 < ((9238795:ℝ)/10000000 + 1/1000000)^2 := by norm_num
    rw [abs_le]; constructor
    · by_contra hlt; push_neg at hlt
      have hlt' : x < (9238795:ℝ)/10000000 - 1/1000000 := by linarith
      have hp := pow_le_pow_left₀ hx0 (le_of_lt hlt') 2
      nlinarith
    · by_contra hge; push_neg at hge
      have hge' : (9238795:ℝ)/10000000 + 1/1000000 < x := by linarith
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (9238795:ℝ)/10000000 + 1/1000000) (le_of_lt hge') 2
      nlinarith
private lemma quartic_root_close_neg_v7k3m (x : ℝ) (hx0 : x ≤ 0) (h : 8*x^4 - 8*x^2 + 1 = 0) :
    (x^2 ≤ 1/2 ∧ |x - ((-3826834:ℝ)/10000000)| ≤ 1/1000000) ∨
    (1/2 < x^2 ∧ |x - ((-9238795:ℝ)/10000000)| ≤ 1/1000000) := by
  have h' : 8*(-x)^4 - 8*(-x)^2 + 1 = 0 := by
    have e : 8*(-x)^4 - 8*(-x)^2 + 1 = 8*x^4 - 8*x^2 + 1 := by ring
    rw [e]; exact h
  have hpos := quartic_root_close_pos_v7k3m (-x) (by linarith) h'
  rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by simpa using h1, ?_⟩
    have e : -x - (3826834:ℝ)/10000000 = -(x - ((-3826834:ℝ)/10000000)) := by ring
    rw [e, abs_neg] at h2; exact h2
  · right
    refine ⟨by simpa using h1, ?_⟩
    have e : -x - (9238795:ℝ)/10000000 = -(x - ((-9238795:ℝ)/10000000)) := by ring
    rw [e, abs_neg] at h2; exact h2
private lemma norm_pow_sub_pow_le_v7k3m (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k : ℕ, ‖u^k - v^k‖ ≤ (k:ℝ) * ‖u - v‖ := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u^(k+1) - v^(k+1) = u*(u^k - v^k) + (u - v)*v^k := by ring
    have h1 : ‖u * (u^k - v^k)‖ ≤ (k:ℝ)*‖u-v‖ := by
      rw [norm_mul]
      calc ‖u‖*‖u^k-v^k‖ ≤ 1*((k:ℝ)*‖u-v‖) := mul_le_mul hu ih (norm_nonneg _) (by norm_num)
        _ = (k:ℝ)*‖u-v‖ := by ring
    have h2 : ‖(u-v)*v^k‖ ≤ ‖u-v‖ := by
      rw [norm_mul]
      have hvk : ‖v^k‖ ≤ 1 := by
        rw [norm_pow]
        calc ‖v‖^k ≤ 1^k := pow_le_pow_left₀ (norm_nonneg v) hv k
          _ = 1 := by simp
      calc ‖u-v‖*‖v^k‖ ≤ ‖u-v‖*1 := mul_le_mul_of_nonneg_left hvk (norm_nonneg _)
        _ = ‖u-v‖ := by ring
    calc ‖u^(k+1)-v^(k+1)‖ ≤ ‖u*(u^k - v^k)‖ + ‖(u - v)*v^k‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (k:ℝ)*‖u-v‖ + ‖u-v‖ := add_le_add h1 h2
      _ = ((k+1:ℕ):ℝ)*‖u-v‖ := by push_cast; ring
private lemma norm_le_one_of_sq_le_v7k3m (z : ℂ) (h : ‖z‖^2 ≤ 1) : ‖z‖ ≤ 1 := by
  nlinarith [norm_nonneg z]
private lemma close_norm_v7k3m (y : ℂ) (re im : ℝ)
    (hre : |y.re - re| ≤ 1/1000000) (him : |y.im - im| ≤ 1/1000000) :
    ‖y - ((re:ℂ) + (im:ℂ) * Complex.I)‖ ≤ 2/1000000 := by
  have hn := Complex.norm_le_abs_re_add_abs_im (y - ((re:ℂ) + (im:ℂ) * Complex.I))
  have h1 : (y - ((re:ℂ) + (im:ℂ) * Complex.I)).re = y.re - re := by simp
  have h2 : (y - ((re:ℂ) + (im:ℂ) * Complex.I)).im = y.im - im := by simp
  rw [h1, h2] at hn
  have hre' := abs_le.mp hre; have him' := abs_le.mp him
  linarith
private lemma complex_sq_re_im_v7k3m (y : ℂ) : (y^2).re = y.re^2 - y.im^2 ∧ (y^2).im = 2*y.re*y.im := by
  constructor <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
private lemma re_sq_add_im_sq_of_norm_eq_one_v7k3m (y : ℂ) (h : ‖y‖ = 1) : y.re^2 + y.im^2 = 1 := by
  have h2 : ‖y‖^2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith
private lemma re_pow_four_v7k3m (y : ℂ) : (y^4).re = y.re^4 - 6*y.re^2*y.im^2 + y.im^4 := by
  have h4 : y^4 = (y^2)^2 := by ring
  rw [h4, (complex_sq_re_im_v7k3m (y^2)).1, (complex_sq_re_im_v7k3m y).1, (complex_sq_re_im_v7k3m y).2]
  ring
private lemma kmap_le_v7k3m (a : ℕ) (ha1 : 1 ≤ a) (ha16 : a ≤ 16) : (if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) ≤ 15 := by
  interval_cases a <;> norm_num

private lemma wOf17_gap_v7k3m (j : Fin 16) (a : Fin 16) :
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1);
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2);
    let gnorm2 := fun z : ℚ × ℚ => z.1^2 + z.2^2;
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0;
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    gnorm2 (gsub (wOf j.val (a.val+1)) (gpow (wOf j.val 3) (kmap (a.val+1)))) ≤ ((1:ℚ)/500000)^2 := by
  intro gmul gpow gsub gnorm2 kmap wOf
  fin_cases j <;> fin_cases a <;> decide +kernel
private lemma base_norm_v7k3m (j : Fin 16) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ‖TC (wOf j.val 3)‖ ≤ 1 := by
  intro TC wOf
  fin_cases j <;>
    (apply norm_le_one_of_sq_le_v7k3m
     rw [Complex.sq_norm, Complex.normSq_apply]; simp [TC, wOf]; try norm_num)
private lemma gap_norm_v7k3m (j : Fin 16) (a : Fin 16) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ‖TC (wOf j.val (a.val + 1)) - (TC (wOf j.val 3)) ^ (kmap (a.val + 1))‖ ≤ 1 / 500000 := by
  intro TC kmap wOf
  let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
  let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
  let gnorm2 := fun z : ℚ × ℚ => z.1^2 + z.2^2
  have hrat : gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) ≤ ((1:ℚ)/500000)^2 := by
    have h := wOf17_gap_v7k3m j a
    exact h
  have heq1 : TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
      = TC (wOf j.val (a.val + 1)) - TC (gpow (wOf j.val 3) (kmap (a.val + 1))) := by
    simpa [TC, gsub] using (pair_sub_toC_v7k3m (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
  have heq2 : TC (gpow (wOf j.val 3) (kmap (a.val + 1))) = (TC (wOf j.val 3)) ^ (kmap (a.val + 1)) := by
    simpa [TC, gpow, gmul] using (pair_pow_toC_v7k3m (wOf j.val 3) (kmap (a.val + 1)))
  have hcy : TC (wOf j.val (a.val + 1)) - (TC (wOf j.val 3)) ^ (kmap (a.val + 1))
      = TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) := by
    rw [heq1, heq2]
  have hnorm_sq : ‖TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))‖^2
      = ((gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) : ℚ) : ℝ) := by
    simpa [TC, gnorm2] using TC_norm_sq_v7k3m (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))
  have hleR : ((gnorm2 (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1)))) : ℚ) : ℝ)
      ≤ (((1:ℚ)/500000)^2 : ℚ) := Rat.cast_le.mpr hrat
  have hrhs : ((((1:ℚ)/500000)^2 : ℚ) : ℝ) = (1/500000 : ℝ)^2 := by push_cast; ring
  rw [hrhs] at hleR
  have hsq : ‖TC (gsub (wOf j.val (a.val + 1)) (gpow (wOf j.val 3) (kmap (a.val + 1))))‖^2 ≤ (1/500000 : ℝ)^2 := by
    rw [hnorm_sq]; exact hleR
  have hpos : (0:ℝ) ≤ 1/500000 := by norm_num
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  rw [hcy]; exact hsqrt
private lemma row_bound_from_close_v7k3m (χ : DirichletCharacter ℂ 17) (j : Fin 16) (y : ℂ) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    (∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ (kmap a))) →
    ‖y - TC (wOf j.val 3)‖ ≤ 2 / 1000000 →
    ‖TC (wOf j.val 3)‖ ≤ 1 →
    ‖y‖ ≤ 1 →
    ∀ a ∈ Finset.Icc 1 17, ‖TC (wOf j.val a) - χ a‖ ≤ 1 / 25000 := by
  intro TC kmap wOf hval hv hvnorm hyn a ha
  obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
  by_cases ha17eq : a = 17
  · subst ha17eq
    have hw0 : TC (wOf j.val 17) = 0 := by simp [TC, wOf]
    have hch0 : χ (17:ℕ) = 0 := by
      have h := hval 17 (by simp [Finset.mem_Icc])
      simpa using h
    rw [hw0, hch0]; simp
  · have ha16 : a ≤ 16 := by omega
    have hχ : χ (a:ℕ) = y ^ (kmap a) := by
      have h := hval a (Finset.mem_Icc.mpr ⟨ha1, ha17⟩)
      simpa [ha17eq] using h
    have hm15 : (kmap a) ≤ 15 := by
      have hka : kmap a = (if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) := rfl
      rw [hka]; exact kmap_le_v7k3m a ha1 ha16
    have hg := gap_norm_v7k3m j ⟨a - 1, by omega⟩
    change ‖TC (wOf j.val (a - 1 + 1)) - (TC (wOf j.val 3)) ^ (kmap (a - 1 + 1))‖ ≤ 1/500000 at hg
    have hsub : a - 1 + 1 = a := by omega
    have hgap : ‖TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)‖ ≤ 1/500000 := by
      rw [hsub] at hg; exact hg
    have hpow : ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖ ≤ 15 * (2 / 1000000) := by
      calc ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖
          = ‖y ^ (kmap a) - (TC (wOf j.val 3)) ^ (kmap a)‖ := norm_sub_rev _ _
        _ ≤ ((kmap a : ℕ) : ℝ) * ‖y - TC (wOf j.val 3)‖ := norm_pow_sub_pow_le_v7k3m y (TC (wOf j.val 3)) hyn hvnorm (kmap a)
        _ ≤ 15 * (2 / 1000000) := by
          have hmR : ((kmap a : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hm15
          exact mul_le_mul hmR hv (norm_nonneg _) (by norm_num)
    have htri : ‖TC (wOf j.val a) - χ a‖ ≤
        ‖TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)‖ +
        ‖(TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)‖ := by
      rw [hχ]
      have e : TC (wOf j.val a) - y ^ (kmap a) =
          (TC (wOf j.val a) - (TC (wOf j.val 3)) ^ (kmap a)) +
          ((TC (wOf j.val 3)) ^ (kmap a) - y ^ (kmap a)) := by ring
      rw [e]; exact norm_add_le _ _
    linarith

private lemma height_seventeen_le_v7k3m : 2 * Real.pi * Real.exp 1 / (17 : ℝ) ≤ 101/100 := by
  have h := two_pi_exp_le_v7k3m
  norm_num at h ⊢
  linarith
private lemma character_row_seventeen_v7k3m (χ : DirichletCharacter ℂ 17) :
    let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let kmap : ℕ → ℕ := fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 7 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 8 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 9 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 10 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 10 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 11 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 12 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 11 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 13 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 15 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 13 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 6 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 7 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 8 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 11 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 12 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 15 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 14 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 6 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 7 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 10 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 11 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 12 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 15 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 16 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 15 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 3 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 5 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 10 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ∃ j : Fin 16, ∀ a ∈ Finset.Icc 1 17,
      ‖TC (wOf j.val a) - χ a‖ ≤ 1/25000 := by
  intro TC kmap wOf
  let y : ℂ := χ (3:ℕ)
  have h1 : χ (1:ℕ) = 1 := by simpa using map_one χ
  have hzero17 : χ (17:ℕ) = 0 := by
    rw [show ((17:ℕ):ZMod 17) = 0 by decide]
    exact χ.map_zero' (by decide)
  have hpow0 : χ (1:ℕ) = y^0 := by rw [pow_zero]; exact h1
  have hpow1 : χ (3:ℕ) = y^1 := by rw [pow_one]
  have hm2 := map_mul χ (((3:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul2 : (((3:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((9:ℕ)) : ZMod 17) := by decide
  have hpow2 : χ (9:ℕ) = y^2 := by
    calc χ (9:ℕ) = χ (3:ℕ) * χ (3:ℕ) := by
          rw [hmul2] at hm2; exact hm2
      _ = y * y := by rw [hpow1, pow_one]
      _ = y^2 := by ring
  have hm3 := map_mul χ (((9:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul3 : (((9:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((10:ℕ)) : ZMod 17) := by decide
  have hpow3 : χ (10:ℕ) = y^3 := by
    calc χ (10:ℕ) = χ (9:ℕ) * χ (3:ℕ) := by
          rw [hmul3] at hm3; exact hm3
      _ = y^2 * y := by rw [hpow2]
      _ = y^3 := by ring
  have hm4 := map_mul χ (((10:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul4 : (((10:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((13:ℕ)) : ZMod 17) := by decide
  have hpow4 : χ (13:ℕ) = y^4 := by
    calc χ (13:ℕ) = χ (10:ℕ) * χ (3:ℕ) := by
          rw [hmul4] at hm4; exact hm4
      _ = y^3 * y := by rw [hpow3]
      _ = y^4 := by ring
  have hm5 := map_mul χ (((13:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul5 : (((13:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((5:ℕ)) : ZMod 17) := by decide
  have hpow5 : χ (5:ℕ) = y^5 := by
    calc χ (5:ℕ) = χ (13:ℕ) * χ (3:ℕ) := by
          rw [hmul5] at hm5; exact hm5
      _ = y^4 * y := by rw [hpow4]
      _ = y^5 := by ring
  have hm6 := map_mul χ (((5:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul6 : (((5:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((15:ℕ)) : ZMod 17) := by decide
  have hpow6 : χ (15:ℕ) = y^6 := by
    calc χ (15:ℕ) = χ (5:ℕ) * χ (3:ℕ) := by
          rw [hmul6] at hm6; exact hm6
      _ = y^5 * y := by rw [hpow5]
      _ = y^6 := by ring
  have hm7 := map_mul χ (((15:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul7 : (((15:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((11:ℕ)) : ZMod 17) := by decide
  have hpow7 : χ (11:ℕ) = y^7 := by
    calc χ (11:ℕ) = χ (15:ℕ) * χ (3:ℕ) := by
          rw [hmul7] at hm7; exact hm7
      _ = y^6 * y := by rw [hpow6]
      _ = y^7 := by ring
  have hm8 := map_mul χ (((11:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul8 : (((11:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((16:ℕ)) : ZMod 17) := by decide
  have hpow8 : χ (16:ℕ) = y^8 := by
    calc χ (16:ℕ) = χ (11:ℕ) * χ (3:ℕ) := by
          rw [hmul8] at hm8; exact hm8
      _ = y^7 * y := by rw [hpow7]
      _ = y^8 := by ring
  have hm9 := map_mul χ (((16:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul9 : (((16:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((14:ℕ)) : ZMod 17) := by decide
  have hpow9 : χ (14:ℕ) = y^9 := by
    calc χ (14:ℕ) = χ (16:ℕ) * χ (3:ℕ) := by
          rw [hmul9] at hm9; exact hm9
      _ = y^8 * y := by rw [hpow8]
      _ = y^9 := by ring
  have hm10 := map_mul χ (((14:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul10 : (((14:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((8:ℕ)) : ZMod 17) := by decide
  have hpow10 : χ (8:ℕ) = y^10 := by
    calc χ (8:ℕ) = χ (14:ℕ) * χ (3:ℕ) := by
          rw [hmul10] at hm10; exact hm10
      _ = y^9 * y := by rw [hpow9]
      _ = y^10 := by ring
  have hm11 := map_mul χ (((8:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul11 : (((8:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((7:ℕ)) : ZMod 17) := by decide
  have hpow11 : χ (7:ℕ) = y^11 := by
    calc χ (7:ℕ) = χ (8:ℕ) * χ (3:ℕ) := by
          rw [hmul11] at hm11; exact hm11
      _ = y^10 * y := by rw [hpow10]
      _ = y^11 := by ring
  have hm12 := map_mul χ (((7:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul12 : (((7:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((4:ℕ)) : ZMod 17) := by decide
  have hpow12 : χ (4:ℕ) = y^12 := by
    calc χ (4:ℕ) = χ (7:ℕ) * χ (3:ℕ) := by
          rw [hmul12] at hm12; exact hm12
      _ = y^11 * y := by rw [hpow11]
      _ = y^12 := by ring
  have hm13 := map_mul χ (((4:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul13 : (((4:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((12:ℕ)) : ZMod 17) := by decide
  have hpow13 : χ (12:ℕ) = y^13 := by
    calc χ (12:ℕ) = χ (4:ℕ) * χ (3:ℕ) := by
          rw [hmul13] at hm13; exact hm13
      _ = y^12 * y := by rw [hpow12]
      _ = y^13 := by ring
  have hm14 := map_mul χ (((12:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul14 : (((12:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((2:ℕ)) : ZMod 17) := by decide
  have hpow14 : χ (2:ℕ) = y^14 := by
    calc χ (2:ℕ) = χ (12:ℕ) * χ (3:ℕ) := by
          rw [hmul14] at hm14; exact hm14
      _ = y^13 * y := by rw [hpow13]
      _ = y^14 := by ring
  have hm15 := map_mul χ (((2:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul15 : (((2:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((6:ℕ)) : ZMod 17) := by decide
  have hpow15 : χ (6:ℕ) = y^15 := by
    calc χ (6:ℕ) = χ (2:ℕ) * χ (3:ℕ) := by
          rw [hmul15] at hm15; exact hm15
      _ = y^14 * y := by rw [hpow14]
      _ = y^15 := by ring
  have hm16 := map_mul χ (((6:ℕ)) : ZMod 17) (((3:ℕ)) : ZMod 17)
  have hmul16 : (((6:ℕ)) : ZMod 17) * (((3:ℕ)) : ZMod 17) = (((1:ℕ)) : ZMod 17) := by decide
  have hpow16 : χ (1:ℕ) = y^16 := by
    calc χ (1:ℕ) = χ (6:ℕ) * χ (3:ℕ) := by
          rw [hmul16] at hm16; exact hm16
      _ = y^15 * y := by rw [hpow15]
      _ = y^16 := by ring
  have hval : ∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ (kmap a)) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · simpa [kmap] using hpow0
    · simpa [kmap] using hpow14
    · simpa [kmap] using hpow1
    · simpa [kmap] using hpow12
    · simpa [kmap] using hpow5
    · simpa [kmap] using hpow15
    · simpa [kmap] using hpow11
    · simpa [kmap] using hpow10
    · simpa [kmap] using hpow2
    · simpa [kmap] using hpow3
    · simpa [kmap] using hpow7
    · simpa [kmap] using hpow13
    · simpa [kmap] using hpow4
    · simpa [kmap] using hpow9
    · simpa [kmap] using hpow6
    · simpa [kmap] using hpow8
    · simpa [kmap] using hzero17
  have hy16 : y^16 = 1 := by rw [← hpow16]; exact h1
  have hync : ‖y‖ = 1 := by
    have h6n : ‖y‖^16 = 1 := by rw [← norm_pow, hy16, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) (by norm_num : 16 ≠ 0)).mp h6n
  have hyn : ‖y‖ ≤ 1 := le_of_eq hync
  have hfactor : (y - 1) * ((y + 1) * ((y^2 + 1) * ((y^4 + 1) * (y^8 + 1)))) = 0 := by
    have e : (y - 1) * ((y + 1) * ((y^2 + 1) * ((y^4 + 1) * (y^8 + 1)))) = y^16 - 1 := by ring
    rw [e, hy16]; ring
  rcases mul_eq_zero.mp hfactor with hcase1 | hrest1
  · -- y = 1
    have hy : y = 1 := by linear_combination hcase1
    have hre : |y.re - ((1:ℝ)/(1))| ≤ 1/1000000 := by
      rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
    have him : |y.im - ((0:ℝ)/(1))| ≤ 1/1000000 := by
      rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
    refine ⟨0, ?_⟩
    refine row_bound_from_close_v7k3m χ ⟨0, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨0, by decide⟩) hyn
    have hdef : TC (wOf 0 3) = ((((1:ℝ)/(1)) : ℝ) : ℂ) + ((((0:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
    change ‖y - TC (wOf 0 3)‖ ≤ 2 / 1000000
    rw [hdef]
    exact close_norm_v7k3m y (((1:ℝ)/(1))) (((0:ℝ)/(1))) hre him
  · rcases mul_eq_zero.mp hrest1 with hcase2 | hrest2
    · -- y = -1
      have hy : y = -1 := by linear_combination hcase2
      have hre : |y.re - ((-1:ℝ)/(1))| ≤ 1/1000000 := by
        rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
      have him : |y.im - ((0:ℝ)/(1))| ≤ 1/1000000 := by
        rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
      refine ⟨8, ?_⟩
      refine row_bound_from_close_v7k3m χ ⟨8, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨8, by decide⟩) hyn
      have hdef : TC (wOf 8 3) = ((((-1:ℝ)/(1)) : ℝ) : ℂ) + ((((0:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
      change ‖y - TC (wOf 8 3)‖ ≤ 2 / 1000000
      rw [hdef]
      exact close_norm_v7k3m y (((-1:ℝ)/(1))) (((0:ℝ)/(1))) hre him
    · rcases mul_eq_zero.mp hrest2 with hcase3 | hrest3
      · -- y^2 = -1
        have hfac2 : (y - Complex.I) * (y + Complex.I) = 0 := by
          have e : (y - Complex.I) * (y + Complex.I) = y^2 + 1 := by
            calc (y - Complex.I) * (y + Complex.I) = y^2 - Complex.I^2 := by ring
              _ = y^2 + 1 := by rw [Complex.I_sq]; ring
          rw [e]; exact hcase3
        rcases mul_eq_zero.mp hfac2 with hyI | hymI
        · have hy : y = Complex.I := by linear_combination hyI
          have hre : |y.re - ((0:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          have him : |y.im - ((1:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          refine ⟨4, ?_⟩
          refine row_bound_from_close_v7k3m χ ⟨4, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨4, by decide⟩) hyn
          have hdef : TC (wOf 4 3) = ((((0:ℝ)/(1)) : ℝ) : ℂ) + ((((1:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
          change ‖y - TC (wOf 4 3)‖ ≤ 2 / 1000000
          rw [hdef]
          exact close_norm_v7k3m y (((0:ℝ)/(1))) (((1:ℝ)/(1))) hre him
        · have hy : y = -Complex.I := by linear_combination hymI
          have hre : |y.re - ((0:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          have him : |y.im - ((-1:ℝ)/(1))| ≤ 1/1000000 := by
            rw [hy]; simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; norm_num
          refine ⟨12, ?_⟩
          refine row_bound_from_close_v7k3m χ ⟨12, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨12, by decide⟩) hyn
          have hdef : TC (wOf 12 3) = ((((0:ℝ)/(1)) : ℝ) : ℂ) + ((((-1:ℝ)/(1)) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
          change ‖y - TC (wOf 12 3)‖ ≤ 2 / 1000000
          rw [hdef]
          exact close_norm_v7k3m y (((0:ℝ)/(1))) (((-1:ℝ)/(1))) hre him
      · rcases mul_eq_zero.mp hrest3 with hcase4 | hcase5
        · -- y^4 = -1
          have hfac4 : (y^2 - Complex.I) * (y^2 + Complex.I) = 0 := by
            have e : (y^2 - Complex.I) * (y^2 + Complex.I) = y^4 + 1 := by
              calc (y^2 - Complex.I) * (y^2 + Complex.I) = (y^2)^2 - Complex.I^2 := by ring
                _ = y^4 + 1 := by rw [Complex.I_sq]; ring
            rw [e]; exact hcase4
          rcases mul_eq_zero.mp hfac4 with hy2I | hy2mI
          · -- y^2 = I
            have hy2eq : y^2 = Complex.I := by linear_combination hy2I
            have hre_eq : y.re^2 - y.im^2 = 0 := by
              have h := congrArg Complex.re hy2eq
              rw [(complex_sq_re_im_v7k3m y).1] at h
              simpa using h
            have him_eq : 2*y.re*y.im = 1 := by
              have h := congrArg Complex.im hy2eq
              rw [(complex_sq_re_im_v7k3m y).2] at h
              simpa using h
            have hnorm2x : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_v7k3m y hync
            have hx2 : y.re^2 = 1/2 := by linarith
            have hz2 : y.im^2 = 1/2 := by linarith
            have hprod : y.re * y.im = 1/2 := by linarith
            rcases lt_trichotomy y.re 0 with hxneg | hxzero | hxpos
            · have hzneg : y.im < 0 := by
                by_contra h; push_neg at h
                have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hxneg) h
                nlinarith [hprod]
              have hre : |y.re - ((-7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_lo_v7k3m y.re (le_of_lt hxneg) hx2
              have him : |y.im - ((-7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_hi_v7k3m y.im (le_of_lt hzneg) hz2
              refine ⟨10, ?_⟩
              refine row_bound_from_close_v7k3m χ ⟨10, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨10, by decide⟩) hyn
              have hdef : TC (wOf 10 3) = ((((-7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 10 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_v7k3m y (((-7071067:ℝ)/(10000000))) (((-7071068:ℝ)/(10000000))) hre him
            · exfalso; rw [hxzero] at hx2; norm_num at hx2
            · have hzpos : 0 < y.im := by
                by_contra h; push_neg at h
                have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxpos) h
                nlinarith [hprod]
              have hre : |y.re - ((7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_lo_v7k3m y.re (le_of_lt hxpos) hx2
              have him : |y.im - ((7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_hi_v7k3m y.im (le_of_lt hzpos) hz2
              refine ⟨2, ?_⟩
              refine row_bound_from_close_v7k3m χ ⟨2, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨2, by decide⟩) hyn
              have hdef : TC (wOf 2 3) = ((((7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 2 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_v7k3m y (((7071067:ℝ)/(10000000))) (((7071068:ℝ)/(10000000))) hre him
          · -- y^2 = -I
            have hy2eq : y^2 = -Complex.I := by linear_combination hy2mI
            have hre_eq : y.re^2 - y.im^2 = 0 := by
              have h := congrArg Complex.re hy2eq
              rw [(complex_sq_re_im_v7k3m y).1] at h
              simpa using h
            have him_eq : 2*y.re*y.im = -1 := by
              have h := congrArg Complex.im hy2eq
              rw [(complex_sq_re_im_v7k3m y).2] at h
              simpa using h
            have hnorm2x : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_v7k3m y hync
            have hx2 : y.re^2 = 1/2 := by linarith
            have hz2 : y.im^2 = 1/2 := by linarith
            have hprod : y.re * y.im = -1/2 := by linarith
            rcases lt_trichotomy y.re 0 with hxneg | hxzero | hxpos
            · have hzpos : 0 < y.im := by
                by_contra h; push_neg at h
                have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hxneg) h
                nlinarith [hprod]
              have hre : |y.re - ((-7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_lo_v7k3m y.re (le_of_lt hxneg) hx2
              have him : |y.im - ((7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_hi_v7k3m y.im (le_of_lt hzpos) hz2
              refine ⟨6, ?_⟩
              refine row_bound_from_close_v7k3m χ ⟨6, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨6, by decide⟩) hyn
              have hdef : TC (wOf 6 3) = ((((-7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 6 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_v7k3m y (((-7071067:ℝ)/(10000000))) (((7071068:ℝ)/(10000000))) hre him
            · exfalso; rw [hxzero] at hx2; norm_num at hx2
            · have hzneg : y.im < 0 := by
                by_contra h; push_neg at h
                have := mul_nonneg (le_of_lt hxpos) h
                nlinarith [hprod]
              have hre : |y.re - ((7071067:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_lo_v7k3m y.re (le_of_lt hxpos) hx2
              have him : |y.im - ((-7071068:ℝ)/(10000000))| ≤ 1/1000000 := by
                exact sqrt2_half_close_neg_hi_v7k3m y.im (le_of_lt hzneg) hz2
              refine ⟨14, ?_⟩
              refine row_bound_from_close_v7k3m χ ⟨14, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨14, by decide⟩) hyn
              have hdef : TC (wOf 14 3) = ((((7071067:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-7071068:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
              change ‖y - TC (wOf 14 3)‖ ≤ 2 / 1000000
              rw [hdef]
              exact close_norm_v7k3m y (((7071067:ℝ)/(10000000))) (((-7071068:ℝ)/(10000000))) hre him
        · -- y^8 = -1
          have hy8eq : y^8 = -1 := by linear_combination hcase5
          have hfac8 : (y^4 - Complex.I) * (y^4 + Complex.I) = 0 := by
            have e : (y^4 - Complex.I) * (y^4 + Complex.I) = y^8 + 1 := by
              calc (y^4 - Complex.I) * (y^4 + Complex.I) = (y^4)^2 - Complex.I^2 := by ring
                _ = y^8 + 1 := by rw [Complex.I_sq]; ring
            rw [e]; exact hcase5
          rcases mul_eq_zero.mp hfac8 with hy4I | hy4mI
          · have hy4eq : y^4 = Complex.I := by linear_combination hy4I
            have hre4zero : (y^4).re = 0 := by rw [hy4eq]; simp
            have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by rw [← re_pow_four_v7k3m y]; exact hre4zero
            have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_v7k3m y hync
            have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
              linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
            have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
              linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
            rcases le_or_gt 0 y.re with hxge | hxneg
            · have hxcase := quartic_root_close_pos_v7k3m y.re hxge hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.2, hxge]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨3, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨3, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨3, by decide⟩) hyn
                    have hdef : TC (wOf 3 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 3 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨13, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨13, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨13, by decide⟩) hyn
                    have hdef : TC (wOf 13 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 13 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨1, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨1, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨1, by decide⟩) hyn
                    have hdef : TC (wOf 1 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 1 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨15, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨15, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨15, by decide⟩) hyn
                    have hdef : TC (wOf 15 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 15 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
            · have hxcase := quartic_root_close_neg_v7k3m y.re (le_of_lt hxneg) hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.1, hxneg]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨5, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨5, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨5, by decide⟩) hyn
                    have hdef : TC (wOf 5 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 5 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨11, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨11, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨11, by decide⟩) hyn
                    have hdef : TC (wOf 11 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 11 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨7, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨7, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨7, by decide⟩) hyn
                    have hdef : TC (wOf 7 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 7 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨9, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨9, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨9, by decide⟩) hyn
                    have hdef : TC (wOf 9 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 9 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
          · have hy4eq : y^4 = -Complex.I := by linear_combination hy4mI
            have hre4zero : (y^4).re = 0 := by rw [hy4eq]; simp
            have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by rw [← re_pow_four_v7k3m y]; exact hre4zero
            have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_v7k3m y hync
            have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
              linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
            have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
              linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
            rcases le_or_gt 0 y.re with hxge | hxneg
            · have hxcase := quartic_root_close_pos_v7k3m y.re hxge hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.2, hxge]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨3, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨3, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨3, by decide⟩) hyn
                    have hdef : TC (wOf 3 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 3 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨13, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨13, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨13, by decide⟩) hyn
                    have hdef : TC (wOf 13 3) = ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 13 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨1, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨1, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨1, by decide⟩) hyn
                    have hdef : TC (wOf 1 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 1 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨15, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨15, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨15, by decide⟩) hyn
                    have hdef : TC (wOf 15 3) = ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 15 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
            · have hxcase := quartic_root_close_neg_v7k3m y.re (le_of_lt hxneg) hpoly_x
              rcases hxcase with ⟨hxsmall, hxcl⟩ | ⟨hxlarge, hxcl⟩
              · -- x small
                have hx2lt : y.re^2 < 1/2 := by
                  have hxabs := abs_le.mp hxcl
                  have hnum : ((3826834:ℝ)/10000000 + 1/1000000)^2 < 1/2 := by norm_num
                  nlinarith [hxabs.1, hxneg]
                have hz2gt : 1/2 < y.im^2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨5, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨5, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨5, by decide⟩) hyn
                    have hdef : TC (wOf 5 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 5 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-3826834:ℝ)/(10000000))) (((9238795:ℝ)/(10000000))) hre him
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · exfalso; linarith
                  · have hre : |y.re - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨11, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨11, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨11, by decide⟩) hyn
                    have hdef : TC (wOf 11 3) = ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 11 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-3826834:ℝ)/(10000000))) (((-9238795:ℝ)/(10000000))) hre him
              · -- x large
                have hz2lt : y.im^2 < 1/2 := by linarith
                rcases le_or_gt 0 y.im with hzge | hzneg
                · have hzcase := quartic_root_close_pos_v7k3m y.im hzge hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨7, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨7, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨7, by decide⟩) hyn
                    have hdef : TC (wOf 7 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 7 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-9238795:ℝ)/(10000000))) (((3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
                · have hzcase := quartic_root_close_neg_v7k3m y.im (le_of_lt hzneg) hpoly_z
                  rcases hzcase with ⟨hzs, hzcl⟩ | ⟨hzl, hzcl⟩
                  · have hre : |y.re - ((-9238795:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hxcl
                    have him : |y.im - ((-3826834:ℝ)/(10000000))| ≤ 1/1000000 := by
                      exact hzcl
                    refine ⟨9, ?_⟩
                    refine row_bound_from_close_v7k3m χ ⟨9, by decide⟩ y hval ?_ (base_norm_v7k3m ⟨9, by decide⟩) hyn
                    have hdef : TC (wOf 9 3) = ((((-9238795:ℝ)/(10000000)) : ℝ) : ℂ) + ((((-3826834:ℝ)/(10000000)) : ℝ) : ℂ) * Complex.I := by
                      apply Complex.ext <;> simp [TC, wOf, Complex.mul_re, Complex.mul_im] <;> norm_num
                    change ‖y - TC (wOf 9 3)‖ ≤ 2 / 1000000
                    rw [hdef]
                    exact close_norm_v7k3m y (((-9238795:ℝ)/(10000000))) (((-3826834:ℝ)/(10000000))) hre him
                  · exfalso; linarith
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17


namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17

open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux17


private theorem gen17_v7k3m :
    ∀ x : (ZMod 17)ˣ, ∃ k : Fin 16,
      (ZMod.unitOfCoprime 3 (by norm_num)) ^ (k : ℕ) = x := by decide

private theorem nat17_zero_v7k3m : ((17:ℕ) : ZMod 17) = 0 := by decide

private theorem kmap_pow_v7k3m :
    ∀ a : ℕ, 1 ≤ a → a ≤ 16 →
      ((a:ℕ) : ZMod 17) = (3 : ZMod 17) ^ ((fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) a) := by
  intro a ha1 ha16
  interval_cases a <;> decide


private theorem rpow_neg_two_le_of_le_v7k3m (b : ℕ) (hb : 1 ≤ b) (u : ℚ) (hu : 0 < u)
    (h : 1 ≤ (u:ℝ) * (b:ℝ)^2) : ((b:ℝ)) ^ ((-2:ℝ)) ≤ (u:ℝ) := by
  have hbpos : (0:ℝ) < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb2pos : 0 < (b:ℝ)^2 := pow_pos hbpos 2
  have hpow : ((b:ℝ)) ^ ((-2:ℝ)) = (((b:ℝ)^2))⁻¹ := by
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg hbpos.le]
    simp [Real.rpow_ofNat]
  rw [hpow]
  have h1 : (1:ℝ) ≤ (u:ℝ) * (b:ℝ)^2 := h
  have := div_le_div_of_nonneg_right h1 hb2pos.le
  rw [one_div] at this
  have h2 : ((u:ℝ) * (b:ℝ)^2) / (b:ℝ)^2 = (u:ℝ) := by field_simp [hb2pos.ne']
  rwa [h2] at this

private theorem y_facts_v7k3m :
    let y : ℂ := Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    y ≠ 1 ∧ y ≠ 0 ∧ ‖y‖ = 1 ∧
    |y.re - ((-9238795:ℝ)/10000000)| ≤ 1/1000000 ∧
    |y.im - ((-3826834:ℝ)/10000000)| ≤ 1/1000000 := by
  intro y
  have hyre : y.re = Real.cos (9 * Real.pi / 8) := by
    show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)).re = _
    exact Complex.exp_ofReal_mul_I_re _
  have hyim : y.im = Real.sin (9 * Real.pi / 8) := by
    show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)).im = _
    exact Complex.exp_ofReal_mul_I_im _
  have hreneg : y.re < 0 := by
    rw [hyre]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have himneg : y.im < 0 := by
    rw [hyim]
    have h : (9 * Real.pi / 8 : ℝ) = Real.pi / 8 + Real.pi := by ring
    rw [h, Real.sin_add_pi]
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hyne1 : y ≠ 1 := by
    intro hy1
    have h1 : y.re = 1 := by rw [hy1]; simp
    linarith
  have hy0 : y ≠ 0 := Complex.exp_ne_zero _
  have hync : ‖y‖ = 1 := by simp [y, Complex.norm_exp]
  have hy4 : y^4 = Complex.I := by
    have h1 : y^4 = Complex.exp ((4:ℕ) * ((((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I))) := by
      show (Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I))^4 = _
      rw [← Complex.exp_nat_mul]
    rw [h1]
    have harg : (4:ℕ) * ((((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)) =
        ((2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    have h4 : Complex.exp ((2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      rw [show (2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (2:ℕ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
      norm_num
    rw [harg, Complex.exp_add, h4, Complex.exp_pi_div_two_mul_I]
    ring
  have hre4zero : (y^4).re = 0 := by rw [hy4]; simp
  have hre4poly : y.re^4 - 6*y.re^2*y.im^2 + y.im^4 = 0 := by
    rw [← re_pow_four_v7k3m y]; exact hre4zero
  have hsum2 : y.re^2 + y.im^2 = 1 := re_sq_add_im_sq_of_norm_eq_one_v7k3m y hync
  have hpoly_x : 8*y.re^4 - 8*y.re^2 + 1 = 0 := by
    linear_combination hre4poly + (7*y.re^2 - y.im^2 - 1) * hsum2
  have hpoly_z : 8*y.im^4 - 8*y.im^2 + 1 = 0 := by
    linear_combination hre4poly + (-y.re^2 + 7*y.im^2 - 1) * hsum2
  have hre2gt : 1/2 < y.re^2 := by
    rw [hyre]
    have h9 : 9 * Real.pi / 8 = Real.pi - (-(Real.pi / 8)) := by ring
    rw [h9, Real.cos_pi_sub, Real.cos_neg]
    have hcos : √2/2 < Real.cos (Real.pi / 8) := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 8) (y := Real.pi / 4)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.cos_pi_div_four] at this
    have hsq : (√2/2)^2 < (Real.cos (Real.pi / 8))^2 := by
      have hpos : 0 < √2/2 := by positivity
      nlinarith [hcos]
    have e1 : (-Real.cos (Real.pi / 8))^2 = (Real.cos (Real.pi / 8))^2 := by ring
    have e2 : (√2/2)^2 = (1:ℝ)/2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [e1]; linarith
  have him2le : y.im^2 ≤ 1/2 := by
    rw [hyim]
    have h9 : 9 * Real.pi / 8 = Real.pi - (-(Real.pi / 8)) := by ring
    rw [h9, Real.sin_pi_sub, Real.sin_neg]
    have hpos8 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlt : Real.sin (Real.pi / 8) < √2/2 := by
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.sin_pi_div_four] at this
    have e2 : (√2/2)^2 = (1:ℝ)/2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    have hsq : (Real.sin (Real.pi / 8))^2 < (√2/2)^2 := by nlinarith [hpos8, hlt]
    have eneg : (-Real.sin (Real.pi / 8))^2 = (Real.sin (Real.pi / 8))^2 := by ring
    rw [eneg]; linarith
  have hreclose : |y.re - ((-9238795:ℝ)/10000000)| ≤ 1/1000000 := by
    rcases quartic_root_close_neg_v7k3m y.re (le_of_lt hreneg) hpoly_x with ⟨hsmall, hcl⟩ | ⟨hlarge, hcl⟩
    · exfalso; linarith
    · exact hcl
  have himclose : |y.im - ((-3826834:ℝ)/10000000)| ≤ 1/1000000 := by
    rcases quartic_root_close_neg_v7k3m y.im (le_of_lt himneg) hpoly_z with ⟨hsmall, hcl⟩ | ⟨hlarge, hcl⟩
    · exact hcl
    · exfalso; linarith
  exact ⟨hyne1, hy0, hync, hreclose, himclose⟩


private theorem exists_chi_row7_v7k3m :
    ∃ χ : DirichletCharacter ℂ 17, χ.IsPrimitive ∧
      let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
      let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
      ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let y : ℂ := Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
  obtain ⟨hyne1, hy0, hync, hreclose, himclose⟩ := y_facts_v7k3m
  let ζ : ℂˣ := Units.mk0 y hy0
  have hcard : Fintype.card (ZMod 17)ˣ = 16 := by
    rw [Fintype.card_units, ZMod.card]
  have hζ : ζ ∈ rootsOfUnity (Fintype.card (ZMod 17)ˣ) ℂ := by
    rw [hcard, Complex.mem_rootsOfUnity]
    refine ⟨9, by norm_num, ?_⟩
    have hcoe : (ζ : ℂ) = y := rfl
    rw [hcoe]
    show Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((9 : ℂ) / 16)) =
      Complex.exp (((9 * Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  let g : (ZMod 17)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  have hg : ∀ x : (ZMod 17)ˣ, x ∈ Subgroup.zpowers g := by
    intro x
    rw [Subgroup.mem_zpowers_iff]
    obtain ⟨k, hk⟩ := gen17_v7k3m x
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    exact hk
  let χ : DirichletCharacter ℂ 17 := MulChar.ofRootOfUnity hζ hg
  have hχ3 : χ (3 : ZMod 17) = y := by
    have hspec := MulChar.ofRootOfUnity_spec hζ hg
    have hgval : ((g : (ZMod 17)ˣ) : ZMod 17) = (3 : ZMod 17) := by
      simp [g, ZMod.coe_unitOfCoprime]
    have hzval : ((ζ : ℂˣ) : ℂ) = y := rfl
    rw [← hgval, ← hzval]
    exact hspec
  have hχne1 : χ ≠ 1 := by
    intro heq
    have h1 : χ (3 : ZMod 17) = 1 := by
      rw [heq]
      exact MulChar.one_apply (by
        refine ⟨ZMod.unitOfCoprime 3 (by norm_num), ?_⟩
        simp [ZMod.coe_unitOfCoprime])
    rw [hχ3] at h1
    exact hyne1 h1
  have hχprim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : χ.conductor ∣ 17 := DirichletCharacter.conductor_dvd_level χ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvd with h1 | h17
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχne1
    · exact h17
  refine ⟨χ, hχprim, ?_⟩
  intro TC w
  have hval : ∀ a ∈ Finset.Icc 1 17, χ (a:ℕ) = (if a = 17 then 0 else y ^ ((fun a : ℕ => if a = 1 then 0 else if a = 2 then 14 else if a = 3 then 1 else if a = 4 then 12 else if a = 5 then 5 else if a = 6 then 15 else if a = 7 then 11 else if a = 8 then 10 else if a = 9 then 2 else if a = 10 then 3 else if a = 11 then 7 else if a = 12 then 13 else if a = 13 then 4 else if a = 14 then 9 else if a = 15 then 6 else if a = 16 then 8 else 0) a)) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    by_cases h17 : a = 17
    · subst h17
      simp
      change χ ((17:ℕ) : ZMod 17) = 0
      rw [nat17_zero_v7k3m, MulChar.map_zero]
    · have ha16 : a ≤ 16 := by omega
      rw [if_neg h17]
      have := kmap_pow_v7k3m a ha1 ha16
      rw [this, map_pow, hχ3]
  have hbase := base_norm_v7k3m ⟨9, by decide⟩
  have hv : ‖y - TC (w 3)‖ ≤ 2 / 1000000 := by
    have hdef : TC (w 3) = ((((-9238795:ℝ)/10000000) : ℝ) : ℂ) + ((((-3826834:ℝ)/10000000) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TC, w] <;> norm_num
    rw [hdef]
    exact close_norm_v7k3m y _ _ hreclose himclose
  have hrow := row_bound_from_close_v7k3m χ ⟨9, by decide⟩ y hval hv hbase (le_of_eq hync)
  exact hrow

theorem not_seventeen_right_rect_lower_left_F9917_om7d :
    ¬ (type_of% @seventeen_right_rect_lower_left_F9917_om7d) := by
  intro hleaf
  obtain ⟨χ, hχprim, hrow_raw⟩ := exists_chi_row7_v7k3m
  let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let w : ℕ → ℚ × ℚ := fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 3 then (((-1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 4 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 5 then (((1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 6 then (((-1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 7 then (((1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 8 then (((-7071067:ℚ)/(10000000)), ((-1767767:ℚ)/(2500000))) else if a = 9 then (((7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 10 then (((-1913417:ℚ)/(5000000)), ((-1847759:ℚ)/(2000000))) else if a = 11 then (((1847759:ℚ)/(2000000)), ((-1913417:ℚ)/(5000000))) else if a = 12 then (((-1913417:ℚ)/(5000000)), ((1847759:ℚ)/(2000000))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1847759:ℚ)/(2000000)), ((1913417:ℚ)/(5000000))) else if a = 15 then (((-7071067:ℚ)/(10000000)), ((1767767:ℚ)/(2500000))) else if a = 16 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)
  let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then ((((1:ℚ)/(1)), ((0:ℚ)/(1)))) else if n = 2 then (((54393387:ℚ)/(100000000)), ((451813681:ℚ)/(1000000000))) else if n = 3 then (((52519507:ℚ)/(200000000)), ((5141747:ℚ)/(10000000))) else if n = 4 then (((22932117:ℚ)/(250000000)), ((491513683:ℚ)/(1000000000))) else if n = 5 then (((-17276719:ℚ)/(1000000000)), ((446879589:ℚ)/(1000000000))) else if n = 6 then (((-11184439:ℚ)/(125000000)), ((398322331:ℚ)/(1000000000))) else if n = 7 then (((-69238989:ℚ)/(500000000)), ((175841471:ℚ)/(500000000))) else if n = 8 then (((-86089229:ℚ)/(500000000)), ((61759043:ℚ)/(200000000))) else if n = 9 then (((-195418237:ℚ)/(1000000000)), ((135021061:ℚ)/(500000000))) else if n = 10 then (((-105651893:ℚ)/(500000000)), ((5881679:ℚ)/(25000000))) else if n = 11 then (((-221903343:ℚ)/(1000000000)), ((51031809:ℚ)/(250000000))) else if n = 12 then (((-228636321:ℚ)/(1000000000)), ((176234803:ℚ)/(1000000000))) else if n = 13 then (((-232501801:ℚ)/(1000000000)), ((151214857:ℚ)/(1000000000))) else if n = 14 then (((-117109057:ℚ)/(500000000)), ((64363029:ℚ)/(500000000))) else if n = 15 then (((-46862219:ℚ)/(200000000)), ((21693251:ℚ)/(200000000))) else if n = 16 then (((-233171681:ℚ)/(1000000000)), ((45085809:ℚ)/(500000000))) else if n = 17 then (((-57773587:ℚ)/(250000000)), ((73613131:ℚ)/(1000000000))) else if n = 18 then (((-1141517:ℚ)/(5000000)), ((58592433:ℚ)/(1000000000))) else if n = 19 then (((-224971429:ℚ)/(1000000000)), ((44937701:ℚ)/(1000000000))) else if n = 20 then (((-110616143:ℚ)/(500000000)), ((32499837:ℚ)/(1000000000))) else if n = 21 then (((-108595263:ℚ)/(500000000)), ((2643651:ℚ)/(125000000))) else if n = 22 then (((-106464147:ℚ)/(500000000)), ((10772753:ℚ)/(1000000000))) else if n = 23 then (((-407247:ℚ)/(1953125)), ((1271611:ℚ)/(1000000000))) else if n = 24 then (((-101994203:ℚ)/(500000000)), ((-930119:ℚ)/(125000000))) else if n = 25 then (((-99701479:ℚ)/(500000000)), ((-15441243:ℚ)/(1000000000))) else if n = 26 then (((-48696653:ℚ)/(250000000)), ((-22796627:ℚ)/(1000000000))) else if n = 27 then (((-190165241:ℚ)/(1000000000)), ((-29566729:ℚ)/(1000000000))) else if n = 28 then (((-92779709:ℚ)/(500000000)), ((-17902251:ℚ)/(500000000))) else if n = 29 then (((-180985477:ℚ)/(1000000000)), ((-4155707:ℚ)/(100000000))) else if n = 30 then (((-8822817:ℚ)/(50000000)), ((-46866503:ℚ)/(1000000000))) else if n = 31 then (((-171982149:ℚ)/(1000000000)), ((-51770483:ℚ)/(1000000000))) else if n = 32 then (((-418927:ℚ)/(2500000)), ((-56302781:ℚ)/(1000000000))) else if n = 33 then (((-81614197:ℚ)/(500000000)), ((-60493799:ℚ)/(1000000000))) else if n = 34 then (((-15895951:ℚ)/(100000000)), ((-3218547:ℚ)/(50000000))) else if n = 35 then (((-77383769:ℚ)/(500000000)), ((-67958939:ℚ)/(1000000000))) else if n = 36 then (((-75327433:ℚ)/(500000000)), ((-3564011:ℚ)/(50000000))) else if n = 37 then (((-73311539:ℚ)/(500000000)), ((-74355099:ℚ)/(1000000000))) else if n = 38 then (((-142673093:ℚ)/(1000000000)), ((-4825129:ℚ)/(62500000))) else if n = 39 then (((-17350663:ℚ)/(125000000)), ((-39918963:ℚ)/(500000000))) else if n = 40 then (((-135019649:ℚ)/(1000000000)), ((-82278041:ℚ)/(1000000000))) else if n = 41 then (((-65657861:ℚ)/(500000000)), ((-8453643:ℚ)/(100000000))) else if n = 42 then (((-63846413:ℚ)/(500000000)), ((-43312957:ℚ)/(500000000))) else if n = 43 then (((-12415003:ℚ)/(100000000)), ((-8855827:ℚ)/(100000000))) else if n = 44 then (((-120686231:ℚ)/(1000000000)), ((-90344291:ℚ)/(1000000000))) else if n = 45 then (((-117300161:ℚ)/(1000000000)), ((-91993901:ℚ)/(1000000000))) else if n = 46 then (((-11399047:ℚ)/(100000000)), ((-18703249:ℚ)/(200000000))) else if n = 47 then (((-11075569:ℚ)/(100000000)), ((-47459871:ℚ)/(500000000))) else if n = 48 then (((-107594313:ℚ)/(1000000000)), ((-24053043:ℚ)/(250000000))) else if n = 49 then (((-4180191:ℚ)/(40000000)), ((-97400719:ℚ)/(1000000000))) else if n = 50 then (((-6342843:ℚ)/(62500000)), ((-49246017:ℚ)/(500000000))) else if n = 51 then (((-1539607:ℚ)/(15625000)), ((-99492277:ℚ)/(1000000000))) else if n = 52 then (((-95651237:ℚ)/(1000000000)), ((-6275447:ℚ)/(62500000))) else if n = 53 then (((-92833051:ℚ)/(1000000000)), ((-25310491:ℚ)/(250000000))) else if n = 54 then (((-2814959:ℚ)/(31250000)), ((-51000821:ℚ)/(500000000))) else if n = 55 then (((-87386567:ℚ)/(1000000000)), ((-6418173:ℚ)/(62500000))) else if n = 56 then (((-21188779:ℚ)/(250000000)), ((-103313601:ℚ)/(1000000000))) else if n = 57 then (((-82182799:ℚ)/(1000000000)), ((-103874127:ℚ)/(1000000000))) else if n = 58 then (((-79668109:ℚ)/(1000000000)), ((-26094013:ℚ)/(250000000))) else if n = 59 then (((-19302387:ℚ)/(250000000)), ((-52411417:ℚ)/(500000000))) else if n = 60 then (((-9350709:ℚ)/(125000000)), ((-26304427:ℚ)/(250000000))) else if n = 61 then (((-72455061:ℚ)/(1000000000)), ((-105563699:ℚ)/(1000000000))) else if n = 62 then (((-35078161:ℚ)/(500000000)), ((-26465911:ℚ)/(250000000))) else if n = 63 then (((-13581621:ℚ)/(200000000)), ((-106120187:ℚ)/(1000000000))) else if n = 64 then (((-65709087:ℚ)/(1000000000)), ((-26583953:ℚ)/(250000000))) else if n = 65 then (((-12711597:ℚ)/(200000000)), ((-2130257:ℚ)/(20000000))) else if n = 66 then (((-61453541:ℚ)/(1000000000)), ((-6665843:ℚ)/(62500000))) else if n = 67 then (((-59394543:ℚ)/(1000000000)), ((-5337989:ℚ)/(50000000))) else if n = 68 then (((-57379809:ℚ)/(1000000000)), ((-106833651:ℚ)/(1000000000))) else (((0:ℚ)/(1)), ((0:ℚ)/(1)))
  let sq : ℚ × ℚ := ((((1:ℚ)/2)), (((-1:ℚ))))
  let s : ℂ := TC sq
  have hrow : ∀ a ∈ Finset.Icc 1 17, ‖TC (w a) - χ a‖ ≤ 1/25000 := by
    intro a ha
    exact hrow_raw a ha
  have hsre : s.re = (1/2 : ℝ) := by simp [s, TC, sq]
  have hsim : s.im = (-1 : ℝ) := by simp [s, TC, sq]
  have hsrepos : 0 < s.re := by norm_num [hsre]
  have hsrehalf : 1/2 ≤ s.re := by norm_num [hsre]
  have hsre1 : s.re ≤ 1 := by norm_num [hsre]
  have hsimlow : -1 ≤ s.im := by norm_num [hsim]
  have hsimhigh : s.im ≤ 1/2 := by norm_num [hsim]
  have hsne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim] at this
    norm_num at this
  let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2)
  let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2)
  let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
  let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2)
  let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
  let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w)
  let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|
  let Rq : ℕ → ℚ × ℚ := fun a => let M := 3*17 + a; let inv := gdiv (1,0) (gsub sq (1,0));
    gadd (gadd (gscale ((M : ℚ)/(17 : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale ((17 : ℚ)/(12 * (M : ℚ))) sq)
  let A0 := (Finset.Icc 1 17).sum fun a => gmul (w a)
    (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
  have hcert : ((A0.1)^2 + (A0.2)^2 ≥ (((22:ℚ)/10))^2) ∧
      ((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) ≤ (64:ℚ)) := by
    decide +kernel
  have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 68 →
      ‖(n : ℂ)^(-s) - TC (B n)‖ ≤ 1/50000 := by
    intro n hn2 hn68
    have h := base_chain_approx32_v7k3m n hn2 hn68 (((1:ℚ)/2)) (((-1:ℚ)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
      (by interval_cases n <;> decide +kernel)
    have hexp : -(((((1:ℚ)/2) : ℚ) : ℂ) + ((((-1:ℚ)) : ℚ) : ℂ) * Complex.I) = -s := by
      simp only [s, TC, sq]
    rw [hexp] at h
    simpa [TC] using h
  have hB_all : ∀ b : ℕ, 1 ≤ b → b ≤ 68 → ‖(b : ℂ)^(-s) - TC (B b)‖ ≤ 1/50000 := by
    intro b hb1 hb68
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · subst h1
      have hpow1 : (((1:ℕ)):ℂ)^(-s) = 1 := by simp
      have hTB1 : TC (B 1) = 1 := by
        have hb1v : B 1 = ((1:ℚ),(0:ℚ)) := by decide +kernel
        rw [hb1v]; simp [TC]
      rw [hpow1, hTB1]; norm_num
    · exact hB b (by omega) hb68
  have hRq : ∀ a : ℕ, TC (Rq a) =
      (((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s - 1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))) := by
    intro a
    have hx : ((((((1:ℚ)/2) : ℚ) : ℂ) + ((((-1:ℚ)) : ℚ) : ℂ) * Complex.I) - 1 ≠ 0) := by
      intro hzero
      have h := congrArg Complex.im hzero
      simp [sq] at h
    have hspec := Rcoef_spec_v7k3m 17 (by norm_num) (((1:ℚ)/2)) (((-1:ℚ))) hx a 0
    simp only [if_true] at hspec
    convert hspec using 1
    simp only [TC, sq, s]; push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  let Tactual : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s))) +
    (((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))
  let Tappr : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => TC (B (17*n+a))) +
    TC (B (51+a)) * TC (Rq a)
  let mainχ : ℂ := (Finset.Icc 1 17).sum (fun a : ℕ => χ a * Tactual a)
  let mainw : ℂ := (Finset.Icc 1 17).sum (fun a => TC (w a) * Tactual a)
  let approx : ℂ := (Finset.Icc 1 17).sum (fun a => TC (w a) * Tappr a)
  have hsumR : (Finset.Icc 1 17).sum (fun a : ℕ => ((gabs1 (Rq a) : ℚ) : ℝ)) =
      (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) := by
    push_cast; rfl
  have hcard17 : (Finset.Icc 1 17).card = 17 := by decide
  have hwnorm : ∀ a ∈ Finset.Icc 1 17, ‖TC (w a)‖ ≤ 1 := by
    intro a ha
    obtain ⟨ha1,ha17⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;>
      (apply norm_le_one_of_sq_le_v7k3m
       rw [Complex.sq_norm, Complex.normSq_apply]
       simp [TC, w]
       try norm_num)
  have hBerr : ‖mainw - approx‖ ≤ (115:ℝ)/50000 := by
    have hsub : mainw - approx =
        (Finset.Icc 1 17).sum (fun a => TC (w a) * (Tactual a - Tappr a)) := by
      dsimp only [mainw, approx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_; intro a ha; ring
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : ℕ, a ∈ Finset.Icc 1 17 →
        ‖TC (w a) * (Tactual a - Tappr a)‖ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
      intro a ha
      obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
      have hRqa := hRq a
      have hsplit : Tactual a - Tappr a =
          ((Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))) +
          ((((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)) := by
        dsimp only [Tactual, Tappr]
        rw [hRqa]
        simp only [Finset.sum_sub_distrib]
        ring
      have hTdiff : ‖Tactual a - Tappr a‖ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
        rw [hsplit]
        have hsum : ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))‖ ≤ (3:ℝ)/50000 := by
          refine (norm_sum_le _ _).trans ?_
          have hterm' : ∀ n ∈ Finset.range 3, ‖(((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a)))‖ ≤ (1:ℝ)/50000 := by
            intro n hn
            have hn3 : n < 3 := Finset.mem_range.mp hn
            exact hB_all (17*n+a) (by omega) (by omega)
          calc (Finset.range 3).sum (fun n => ‖(((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a)))‖)
              ≤ (Finset.range 3).sum (fun _ => (1:ℝ)/50000) := Finset.sum_le_sum hterm'
            _ = (3:ℝ)/50000 := by norm_num
        have hpole : ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by
          rw [norm_mul]
          have h1 : ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a)))‖ ≤ (1:ℝ)/50000 :=
            hB_all (51+a) (by omega) (by omega)
          have h2 : ‖TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
            simpa [TC, gabs1] using TC_norm_le_gabs1_v7k3m (Rq a)
          calc ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a)))‖ * ‖TC (Rq a)‖
              ≤ (1:ℝ)/50000 * ((gabs1 (Rq a) : ℚ) : ℝ) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
            _ = ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := by ring
        calc ‖((Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))) +
              ((((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a))‖
            ≤ ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s) - TC (B (17*n+a))))‖ +
              ‖(((3*17+a:ℕ):ℂ)^(-s) - TC (B (51+a))) * TC (Rq a)‖ := norm_add_le _ _
          _ ≤ (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := add_le_add hsum hpole
      rw [norm_mul]
      have hw := hwnorm a ha
      calc ‖TC (w a)‖ * ‖Tactual a - Tappr a‖
          ≤ 1 * ((3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000) :=
            mul_le_mul hw hTdiff (norm_nonneg _) (by norm_num)
        _ = (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000 := one_mul _
    calc (Finset.Icc 1 17).sum (fun a : ℕ => ‖TC (w a) * (Tactual a - Tappr a)‖)
        ≤ (Finset.Icc 1 17).sum (fun a : ℕ => (3:ℝ)/50000 + ((gabs1 (Rq a) : ℚ) : ℝ)/50000) :=
          Finset.sum_le_sum hterm
      _ = (17:ℝ) * ((3:ℝ)/50000) + (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)/50000 := by
          rw [Finset.sum_add_distrib]
          have hc : (Finset.Icc 1 17).sum (fun _ : ℕ => (3:ℝ)/50000) = 17 * ((3:ℝ)/50000) := by
            rw [Finset.sum_const, hcard17]; norm_num
          have hg : (Finset.Icc 1 17).sum (fun a : ℕ => ((gabs1 (Rq a) : ℚ) : ℝ)/50000)
              = (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)/50000 := by
            rw [← Finset.sum_div, hsumR]
          rw [hc, hg]
      _ ≤ (17:ℝ) * ((3:ℝ)/50000) + (64:ℝ)/50000 := by
          have hc2 : (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) ≤ (64:ℝ) := by
            exact_mod_cast hcert.2
          linarith
      _ = (115:ℝ)/50000 := by norm_num
  have hTactual_norm : ∀ a ∈ Finset.Icc 1 17,
      ‖Tactual a‖ ≤ (3:ℝ) + ((gabs1 (Rq a) : ℚ) : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha17⟩ := Finset.mem_Icc.mp ha
    have hRqa := hRq a
    have hpow : ∀ b : ℕ, 1 ≤ b → ‖((b:ℕ):ℂ)^(-s)‖ ≤ (1:ℝ) := by
      intro b hb
      exact nat_cpow_norm_le_one_v7k3m b hb s (le_of_lt hsrepos)
    have hsum : ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s)))‖ ≤ (3:ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.range 3, ‖(((17*n+a:ℕ):ℂ)^(-s))‖ ≤ (1:ℝ) := by
        intro n hn
        have hn3 : n < 3 := Finset.mem_range.mp hn
        exact hpow (17*n+a) (by omega)
      calc (Finset.range 3).sum (fun n => ‖(((17*n+a:ℕ):ℂ)^(-s))‖)
          ≤ (Finset.range 3).sum (fun _ => (1:ℝ)) := Finset.sum_le_sum hterm
        _ = 3 := by norm_num
    have hpole : ‖(((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖
        ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
      rw [← hRqa, norm_mul]
      have h1 := hpow (51+a) (by omega)
      have h2 : ‖TC (Rq a)‖ ≤ ((gabs1 (Rq a) : ℚ) : ℝ) := by
        simpa [TC, gabs1] using TC_norm_le_gabs1_v7k3m (Rq a)
      calc ‖(((3*17+a:ℕ):ℂ)^(-s))‖ * ‖TC (Rq a)‖
          ≤ 1 * ((gabs1 (Rq a) : ℚ) : ℝ) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = ((gabs1 (Rq a) : ℚ) : ℝ) := one_mul _
    calc ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s))) +
          (((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖
        ≤ ‖(Finset.range 3).sum (fun n => (((17*n+a:ℕ):ℂ)^(-s)))‖ +
          ‖(((3*17+a:ℕ):ℂ)^(-s)) * ((((3*17+a:ℕ):ℂ)/((17:ℕ):ℂ))*(s-1)⁻¹ + 1/2 + ((17:ℕ):ℂ)*s/(12*(((3*17+a:ℕ):ℂ))))‖ := norm_add_le _ _
      _ ≤ 3 + ((gabs1 (Rq a) : ℚ) : ℝ) := add_le_add hsum hpole
  have hwerr : ‖mainχ - mainw‖ ≤ (115:ℝ)/25000 := by
    have hsub : mainχ - mainw =
        (Finset.Icc 1 17).sum (fun a : ℕ => (χ a - TC (w a)) * Tactual a) := by
      dsimp only [mainχ, mainw]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha
      ring
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a : ℕ, a ∈ Finset.Icc 1 17 →
        ‖(χ a - TC (w a)) * Tactual a‖ ≤ (1:ℝ)/25000 * (3 + ((gabs1 (Rq a) : ℚ) : ℝ)) := by
      intro a ha
      rw [norm_mul]
      have h1 : ‖χ a - TC (w a)‖ ≤ (1:ℝ)/25000 := by
        rw [norm_sub_rev]
        exact hrow a ha
      have h2 := hTactual_norm a ha
      exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum_eq : (Finset.Icc 1 17).sum
        (fun a : ℕ => (1:ℝ)/25000 * (3 + ((gabs1 (Rq a) : ℚ) : ℝ)))
        = (1:ℝ)/25000 * ((17:ℝ)*3 + (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, hsumR]
      have hc : (Finset.Icc 1 17).sum (fun _ : ℕ => (3:ℝ)) = (17:ℝ)*3 := by
        rw [Finset.sum_const, hcard17]; norm_num
      rw [hc]
    rw [hsum_eq]
    have hc2 : (((Finset.Icc 1 17).sum (fun a => gabs1 (Rq a)) : ℚ) : ℝ) ≤ (64:ℝ) := by
      exact_mod_cast hcert.2
    nlinarith
  have hA0_eq : TC A0 = approx := by
    have hleft : TC A0 = (Finset.Icc 1 17).sum (fun a : ℕ =>
        TC (gmul (w a)
          (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))))) := by
      dsimp only [A0, TC]
      rw [pair_sum_toC_v7k3m]
    rw [hleft]
    dsimp only [approx, Tappr]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have h1 : TC (gmul (w a)
        (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))))
        = TC (w a) * TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))) := by
      simpa only [TC, gmul] using pair_mul_toC_v7k3m (w a)
        (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
    have hX : TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
        = (Finset.range 3).sum (fun n => TC (B (17*n+a))) + TC (B (51+a)) * TC (Rq a) := by
      have e1 : TC (gadd (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a)))
          = TC (gadd (gadd (B a) (B (17+a))) (B (34+a))) + TC (gmul (B (51+a)) (Rq a)) := by
        simpa only [TC, gadd] using pair_add_toC_v7k3m
          (gadd (gadd (B a) (B (17+a))) (B (34+a))) (gmul (B (51+a)) (Rq a))
      have e2 : TC (gmul (B (51+a)) (Rq a)) = TC (B (51+a)) * TC (Rq a) := by
        simpa only [TC, gmul] using pair_mul_toC_v7k3m (B (51+a)) (Rq a)
      have e3 : TC (gadd (gadd (B a) (B (17+a))) (B (34+a)))
          = TC (B a) + TC (B (17+a)) + TC (B (34+a)) := by
        have e31 : TC (gadd (gadd (B a) (B (17+a))) (B (34+a)))
            = TC (gadd (B a) (B (17+a))) + TC (B (34+a)) := by
          simpa only [TC, gadd] using pair_add_toC_v7k3m (gadd (B a) (B (17+a))) (B (34+a))
        have e32 : TC (gadd (B a) (B (17+a))) = TC (B a) + TC (B (17+a)) := by
          simpa only [TC, gadd] using pair_add_toC_v7k3m (B a) (B (17+a))
        rw [e31, e32]
      rw [e1, e2, e3]
      have es : (Finset.range 3).sum (fun n => TC (B (17*n+a)))
          = TC (B a) + TC (B (17+a)) + TC (B (34+a)) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num
      rw [es]
    rw [h1, hX]
  have hnormA0 : (22:ℝ)/10 ≤ ‖TC A0‖ := by
    have hcast1 : (((((22:ℚ)/10))^2 : ℚ) : ℝ) ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := by
      exact_mod_cast hcert.1
    have hcast2 : ((22:ℝ)/10)^2 ≤ ‖TC A0‖^2 := by
      calc ((22:ℝ)/10)^2 = (((((22:ℚ)/10))^2 : ℚ) : ℝ) := by push_cast; ring
        _ ≤ (((A0.1)^2 + (A0.2)^2 : ℚ) : ℝ) := hcast1
        _ = ‖TC A0‖^2 := by rw [TC_norm_sq_v7k3m A0]
    by_contra hlt
    push_neg at hlt
    have hpos : 0 ≤ ‖TC A0‖ := norm_nonneg _
    have hsq : ‖TC A0‖^2 < ((22:ℝ)/10)^2 := by nlinarith
    linarith
  have happrox_low : (22:ℝ)/10 ≤ ‖approx‖ := by
    rw [← hA0_eq]; exact hnormA0
  have hmain_low : ‖mainχ‖ ≥ (22:ℝ)/10 - (115:ℝ)/50000 - (115:ℝ)/25000 := by
    have htri1 : ‖approx‖ ≤ ‖mainw‖ + ‖mainw - approx‖ := by
      calc ‖approx‖ = ‖mainw - (mainw - approx)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have htri2 : ‖mainw‖ ≤ ‖mainχ‖ + ‖mainχ - mainw‖ := by
      calc ‖mainw‖ = ‖mainχ - (mainχ - mainw)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [happrox_low, hBerr, hwerr, htri1, htri2]
  have hRbound : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
      ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1) ≤ (71:ℝ)/1000 := by
    have hnorm_s : ‖s‖ ≤ (112:ℝ)/100 := by
      have hsq : ‖s‖^2 ≤ ((112:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]; norm_num
      nlinarith [norm_nonneg s]
    have hnorm_s1 : ‖s + 1‖ ≤ (181:ℝ)/100 := by
      have hsq : ‖s + 1‖^2 ≤ ((181:ℝ)/100)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
        rw [hsre, hsim]; norm_num
      nlinarith [norm_nonneg (s + 1)]
    have hsum0 := sum_norm_rpow_le_seventeen_v7k3m χ s.re (by rw [hsre])
    have hprod := q_rpow_sum_eq_v7k3m (q := 17) χ s.re
    have hprod' : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))
        = (17:ℝ) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))) := by
      simpa using hprod
    have hsum_le : (17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) ≤ (629867:ℝ)/1000000 := by
      rw [hprod']
      calc (17:ℝ) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1)))
          ≤ (17:ℝ) * ((37051:ℝ)/1000000) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc (Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3*17+a:ℕ):ℝ)^(-s.re-1))
                ≤ ((37051/1000000 : ℚ) : ℝ) := hsum0
              _ = (37051:ℝ)/1000000 := by norm_num
        _ = (629867:ℝ)/1000000 := by norm_num
    have hfac : ‖s‖ * ‖s + 1‖ / 12 ≤ ((112:ℝ)/100)*((181:ℝ)/100)/12 := by
      have hm : ‖s‖ * ‖s + 1‖ ≤ ((112:ℝ)/100)*((181:ℝ)/100) :=
        mul_le_mul hnorm_s hnorm_s1 (norm_nonneg _) (by norm_num)
      exact div_le_div_of_nonneg_right hm (by norm_num)
    have hre1 : s.re + 1 = (3:ℝ)/2 := by rw [hsre]; norm_num
    have hmain_eq : ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
        ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1)
        = (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / (s.re+1) := by ring
    rw [hmain_eq, hre1]
    calc (‖s‖ * ‖s + 1‖ / 12) *
          ((17:ℝ)^(-s.re) * ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1)))) / ((3:ℝ)/2)
        ≤ (((112:ℝ)/100)*((181:ℝ)/100)/12) * ((629867:ℝ)/1000000) / ((3:ℝ)/2) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul hfac hsum_le (by positivity) (by norm_num)
      _ ≤ (71:ℝ)/1000 := by norm_num

  have hEM := LFunction_sub_Tactual_bound_v7k3m (q := 17) χ hsrepos hsne1
  have hEM' : ‖DirichletCharacter.LFunction χ s - mainχ‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (17:ℝ)^(-s.re) *
        ((Finset.Icc 1 17).sum (fun a : ℕ => ‖χ a‖ * ((3:ℝ) + (a:ℝ)/17)^(-s.re-1))) / (s.re+1) := by
    simpa [mainχ, Tactual] using hEM
  have hLgt : 2 < ‖DirichletCharacter.LFunction χ s‖ := by
    have htri : ‖mainχ‖ ≤ ‖DirichletCharacter.LFunction χ s‖ +
        ‖DirichletCharacter.LFunction χ s - mainχ‖ := by
      calc ‖mainχ‖ = ‖DirichletCharacter.LFunction χ s - (DirichletCharacter.LFunction χ s - mainχ)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [hmain_low, hRbound, hEM', htri]
  have hbound := hleaf χ hχprim rfl s hsrehalf hsre1 hsimlow hsimhigh
  linarith [hbound, hLgt]
end LeanLab.HelfgottMajor.B1129S3_czh
