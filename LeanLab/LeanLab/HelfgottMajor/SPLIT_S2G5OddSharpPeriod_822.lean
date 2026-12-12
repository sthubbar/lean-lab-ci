import LeanLab.ChenExplicit.GammaBounds
import LeanLab.HelfgottMajor.PVOddSmall1122
import LeanLab.HelfgottMajor.PVOddTrunc1122
import LeanLab.HelfgottMajor.PVOddFold1122
import LeanLab.HelfgottMajor.PVLemmasWire1122
import LeanLab.HelfgottMajor.EvenPVSums

/-! Estimates for the one period odd character bounds used with Helfgott page 36,
display 4.20. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.PolyaVinogradov123
open Real Finset

/-- LEAF Class EASY. Lapkova page 4, Lemma 3, odd line. For levels at least
48 its explicit upper bound fits the budget of the sharpened auxiliary
estimate for Helfgott page 36, display 4.20. -/
theorem leaf_lapkova_budget_822 {q : ℕ} (hq : 48 ≤ q) :
    1 / (2 * π) * sqrt q * log q + 0.8204 * sqrt q + 1.0285 ≤
      sqrt q / π * (1 / 2 * log q + log (log q) + 17 / 10) := by
  have h48 : (48 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 6.92 ≤ sqrt (q : ℝ) := by
    apply (le_sqrt (by norm_num) (Nat.cast_nonneg q)).2
    linarith
  have hpow := log_le_log (by positivity : 0 < (2 : ℝ)^39)
    (by norm_num : (2 : ℝ)^39 ≤ 48^7)
  rw [log_pow, log_pow] at hpow
  norm_num at hpow
  have hlog : 3.86 ≤ log (q : ℝ) := by
    linarith [log_le_log (by norm_num) h48, log_two_gt_d9]
  have hfrac := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3.86 / 4)
  rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow] at hfrac
  norm_num at hfrac
  have hll : 1.349 ≤ log (log (q : ℝ)) := by
    linarith [log_le_log (by norm_num) hlog, log_two_gt_d9]
  apply (mul_le_mul_iff_of_pos_right pi_pos).mp
  field_simp [ne_of_gt pi_pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hll) (sqrt_nonneg (q : ℝ)),
    mul_nonneg (sub_nonneg.mpr pi_lt_d4.le) (sqrt_nonneg (q : ℝ)), pi_lt_d4.le]

/-- LEAF Class EASY. A rational lower bound for the sharp period budget on
the finite range of Helfgott page 36, display 4.20. The index is the integer
part of the base two logarithm. -/
theorem leaf_period_dyadic_budget_822 {q : ℕ} (h8 : 8 ≤ q) (hq : q ≤ 1200) :
    sqrt q * ((q.log2 : ℝ) + 3) / 6 ≤
      sqrt q / π * (1 / 2 * log q + log (log q) + 17 / 10) := by
  have h0 : q ≠ 0 := by omega
  set k := q.log2 with hk
  have hlo : 3 ≤ k := (Nat.le_log2 h0).2 h8
  have hhi : k < 11 := (Nat.log2_lt h0).2 (by norm_num; omega)
  have hp : (2 : ℝ)^k ≤ q := by exact_mod_cast Nat.log2_self_le h0
  have hlog := log_le_log (by positivity) hp
  rw [log_pow] at hlog
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hlo
  have hl : 0.69 * k ≤ log (q : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr log_two_gt_d9.le) (Nat.cast_nonneg k)]
  have hb : 0 < 0.69 * (k : ℝ) := by positivity
  have ht := one_sub_inv_le_log_of_pos (div_pos hb (by norm_num : (0 : ℝ) < 4))
  rw [log_div hb.ne' (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow] at ht
  have hll := log_le_log hb hl
  have hcore : ((k : ℝ) + 3) / 6 * π ≤
      1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10 := by
    interval_cases k <;> norm_num at ht hl hll ⊢ <;> linarith [pi_lt_d2, log_two_gt_d9]
  have hs := mul_le_mul_of_nonneg_left hcore (sqrt_nonneg (q : ℝ))
  apply (mul_le_mul_iff_of_pos_right pi_pos).mp
  convert hs using 1 <;> field_simp

/-- LEAF Class EASY. Pair opposite residue classes in the finite check for
Helfgott page 36, display 4.20. Each excess unit of multiplicity costs at
most one in the norm. -/
theorem leaf_period_signed_mass_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (w : ZMod q → ℕ) :
    2 * ‖∑ a : ZMod q, (w a : ℂ) * χ a‖ ≤
      (∑ a : ZMod q, ((w a : ℤ) - w (-a)).natAbs : ℕ) := by
  have h1 : χ (-1) = -1 := by
    have hm : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    exact (mul_self_eq_one_iff.mp hm).resolve_left hodd
  have hneg (a : ZMod q) : χ (-a) = -χ a := by
    rw [← neg_one_mul a, map_mul, h1, neg_one_mul]
  let S := ∑ a : ZMod q, (w a : ℂ) * χ a
  have hr : (∑ a : ZMod q, (w (-a) : ℂ) * χ a) = -S := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => (w a : ℂ) * χ a)
    simpa [S, hneg, Finset.sum_neg_distrib] using congrArg Neg.neg h
  have he : (2 : ℂ) * S = ∑ a : ZMod q, (((w a : ℤ) - w (-a) : ℤ) : ℂ) * χ a := by
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hr]
    change 2 * S = S - -S
    ring
  have h := norm_sum_le (univ : Finset (ZMod q))
    (fun a => (((w a : ℤ) - w (-a) : ℤ) : ℂ) * χ a)
  rw [← he, norm_mul] at h
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  refine h.trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul]
  calc _ ≤ ‖(((w a : ℤ) - w (-a) : ℤ) : ℂ)‖ * 1 := by
          gcongr
          exact DirichletCharacter.norm_le_one χ a
       _ = _ := by
         generalize ((w a : ℤ) - w (-a)) = z
         rw [mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
           Nat.cast_natAbs, Int.cast_abs]

/-- Row k counts ordered k-tuples of units from the prefix, by their product
modulo q. Row zero is concentrated at one. -/
def periodProductRows822 (q d : ℕ) [NeZero q] : ℕ → Vector (Vector ℕ q) (d+1)
  | 0 => Vector.ofFn fun k => Vector.ofFn fun a =>
      if k.val = 0 ∧ ZMod.finEquiv q a = 1 then 1 else 0
  | n+1 =>
      let old := periodProductRows822 q d n
      if h : Nat.Coprime (n+1) q then
        let u := ZMod.unitOfCoprime (n+1) h
        Vector.ofFn fun k => Vector.ofFn fun a =>
          ∑ j ∈ range (k.val+1), k.val.choose j *
            (old[k.val-j]'(by have := k.isLt; omega))[((ZMod.finEquiv q).symm (((u⁻¹ ^ j : (ZMod q)ˣ) : ZMod q) * ZMod.finEquiv q a)).val]
      else old

/-- LEAF Class MEDIUM. In the finite check for Helfgott page 36, display
4.20, applying a character to the product counts gives the power of its
prefix sum. The update is the binomial theorem at the new endpoint. -/
theorem leaf_period_product_evaluation_822 {q d : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (k : Fin (d+1)) :
    ∑ a : ZMod q, ((periodProductRows822 q d n)[k.val][((ZMod.finEquiv q).symm a).val] : ℂ) * χ a =
      (∑ m ∈ Icc 1 n, χ (m : ZMod q)) ^ k.val := by
  induction n generalizing k with
  | zero =>
    simp only [periodProductRows822, Vector.getElem_ofFn]
    by_cases hk : k.val = 0 <;> simp [hk]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    by_cases h : Nat.Coprime (n+1) q
    · let u := ZMod.unitOfCoprime (n+1) h
      simp only [periodProductRows822, dite_eq_left h, Vector.getElem_ofFn,
        Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      rw [sum_comm, add_comm (∑ m ∈ Icc 1 n, χ (m : ZMod q)), add_pow]
      refine sum_congr rfl fun j hj => ?_
      let t : Fin (d+1) := ⟨k.val-j, by have := k.isLt; omega⟩
      have perm := (u ^ j).mulLeft_bijective.sum_comp (fun a : ZMod q =>
        ((periodProductRows822 q d n)[t.val][((ZMod.finEquiv q).symm
          (((u⁻¹ ^ j : (ZMod q)ˣ) : ZMod q) * a)).val] : ℂ) * χ a)
      have heval := ih t
      have hmul := congrArg (fun z : ℂ => χ (u : ZMod q)^j * z) heval
      rw [Finset.mul_sum] at hmul
      have hp : (∑ a : ZMod q,
          ((periodProductRows822 q d n)[t.val][((ZMod.finEquiv q).symm
            (((u⁻¹ ^ j : (ZMod q)ˣ) : ZMod q) * a)).val] : ℂ) * χ a) =
          χ (u : ZMod q)^j * (∑ m ∈ Icc 1 n, χ (m : ZMod q))^t.val := by
        rw [← perm, ← hmul]
        apply sum_congr rfl
        intro a _
        have hc : (((u⁻¹ ^ j : (ZMod q)ˣ) : ZMod q) * (↑(u^j) * a)) = a := by
          rw [inv_pow]; exact (u^j).inv_mul_cancel_left a
        simp only [hc]
        simp only [map_mul χ, Units.val_pow_eq_pow_val, map_pow χ]
        ring
      change (∑ a : ZMod q, (k.val.choose j : ℂ) * _ * χ a) = _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have he (a : ZMod q) : ZMod.finEquiv q ⟨((ZMod.finEquiv q).symm a).val, _⟩ = a :=
        (ZMod.finEquiv q).apply_symm_apply a
      simp_rw [he]
      rw [hp]
      simp [t, u, ZMod.coe_unitOfCoprime, mul_comm, mul_left_comm]
    · have hz : χ ((n+1 : ℕ) : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).1 hu))
      simp only [periodProductRows822, dite_eq_right h, hz, add_zero]
      exact ih k

/-- Twice the signed fourth moment majorant. Each opposite pair is counted
in both orders. -/
def periodFourthMass822 (q : ℕ) [NeZero q] (n : ℕ) : ℕ :=
  let row := (periodProductRows822 q 4 n)[4]
  ∑ i : Fin q, ((row[i.val] : ℤ) - row[(-(i : Fin q)).val]).natAbs
/-- LEAF Class EASY. The integer certificate in the finite test for
Helfgott page 36, display 4.20. The two counts per reflected pair give the
factor two. Taking the fourth root gives the dyadic bound. -/
theorem leaf_period_of_mass_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (h8 : 8 ≤ q) (hq : q ≤ 1200) (n : ℕ)
    (hm : 6^4 * periodFourthMass822 q n ≤ 2 * q^2 * (q.log2+3)^4) :
    ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt q / π * (1 / 2 * log q + log (log q) + 17 / 10) := by
  let row := (periodProductRows822 q 4 n)[4]
  let w (a : ZMod q) := row[((ZMod.finEquiv q).symm a).val]
  have h := leaf_period_signed_mass_822 χ hodd w
  have he := leaf_period_product_evaluation_822 (d := 4) χ n (⟨4, by decide⟩ : Fin 5)
  change (∑ a : ZMod q, (w a : ℂ) * χ a) = (∑ m ∈ Icc 1 n, χ (m : ZMod q))^4 at he
  rw [he, norm_pow] at h
  have hc : (∑ a : ZMod q, ((w a : ℤ) - w (-a)).natAbs) = periodFourthMass822 q n := by
    unfold periodFourthMass822
    rw [← Equiv.sum_comp (ZMod.finEquiv q).toEquiv]
    apply sum_congr rfl
    intro i _
    simp [w, row, ← map_neg]
  rw [hc] at h
  have hm' : (6:ℝ)^4 * periodFourthMass822 q n ≤ 2 * (q:ℝ)^2 * ((q.log2:ℝ)+3)^4 := by
    exact_mod_cast hm
  refine le_trans ?_ (leaf_period_dyadic_budget_822 h8 hq)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [div_pow, mul_pow, show sqrt (q:ℝ)^4 = (q:ℝ)^2 by rw [show 4 = 2*2 by decide, pow_mul, sq_sqrt (Nat.cast_nonneg q)]]
  linarith

/-- LEAF Class EASY. For the averaged cotangent kernel from the odd
Fourier expansion on Pomerance page 9, the tail weight is at most the
inverse square of the angle. -/
theorem leaf_period_cot_tail_822 {x : ℝ} (hx : 0 < x) (hp : x < π/2) :
    cot x / sin x ≤ 1 / x^2 := by
  set t := x/2 with ht
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htπ : t < π/2 := by dsimp [t]; linarith [pi_pos]
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], htπ⟩
  have htA := le_tan ht0.le htπ
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at htA
  have hs : x * cos t^2 ≤ sin x := by
    calc x * cos t^2 = 2 * (t * cos t) * cos t := by rw [ht]; ring
         _ ≤ 2 * sin t * cos t := by gcongr
         _ = sin x := by rw [← sin_two_mul, ht]; ring_nf
  have hc2 : x^2 * cos x ≤ (x * cos t^2)^2 := by
    rw [show x = 2*t from by rw [ht]; ring, cos_two_mul]
    nlinarith [sq_nonneg (2*t*(1-cos t^2))]
  have hs0 := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  rw [cot_eq_cos_div_sin, div_div, div_le_div_iff₀ (mul_pos hs0 hs0) (sq_pos_of_pos hx)]
  have := pow_le_pow_left₀ (show 0 ≤ x * cos t^2 by positivity) hs 2
  nlinarith

/-- LEAF Class MEDIUM. Optimize the box average of the Fourier expansion
on Pomerance page 9. Here the smoothing half width is the integer part of
the square root divided by pi. The frequency cutoff is the ceiling of
the square root. -/
theorem leaf_period_box_medium_budget_822 {q : ℕ} (hq : 676 ≤ q) :
    let s := sqrt (q : ℝ)
    let K := ⌊s / π⌋₊
    let L : ℝ := 2 * K + 1
    let H : ℝ := ⌈s⌉₊
    L/2 + 1 + s/π * (log H + eulerMascheroniConstant + log 2 + 3/H +
        2*q/(π*L*H)) ≤
      s/π * (1/2 * log q + log (log q) + 17/10) := by
  intro s K L H
  have hqR : (676:ℝ) ≤ q := by exact_mod_cast hq
  have hs : 26 ≤ s := (le_sqrt (by norm_num) (Nat.cast_nonneg q)).2 (by linarith)
  have hs0 : 0 < s := by linarith
  have hsq : s^2 = q := sq_sqrt (Nat.cast_nonneg q)
  have hH : s ≤ H := Nat.le_ceil s
  have hH0 : 0 < H := lt_of_lt_of_le hs0 hH
  have hH1 : H < s+1 := Nat.ceil_lt_add_one hs0.le
  have hK0 : (K:ℝ) ≤ s/π := Nat.floor_le (div_nonneg hs0.le pi_pos.le)
  have hK1 : s/π < K+1 := Nat.lt_floor_add_one _
  let u := π*L/(2*s)
  have hL : 0 < L := by dsimp [L]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hkA := (le_div_iff₀ pi_pos).mp hK0
  have hkB := (div_lt_iff₀ pi_pos).mp hK1
  have hu0 : 0.939 ≤ u := by
    dsimp [u,L]; rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_d2.le]
  have hu1 : u ≤ 1.061 := by
    dsimp [u,L]; rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_lt_d2.le]
  have hu2 : u + 1/u ≤ 2.005 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hu]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu0) (sub_nonneg.mpr hu1)]
  have he : π/s ≤ 0.122 := (div_le_iff₀ hs0).2 (by linarith [pi_lt_d2])
  have htail : 2*(q:ℝ)/(π*L*H) ≤ 1/u := by
    rw [div_le_div_iff₀ (by positivity) hu]
    dsimp [u]
    field_simp
    rw [← hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ π * L * s by positivity)]
  have hceil : log H ≤ log s + 0.039 := by
    have ha := log_le_sub_one_of_pos (div_pos hH0 hs0)
    rw [log_div hH0.ne' hs0.ne'] at ha
    have hb : H/s ≤ 1.039 := (div_le_iff₀ hs0).2 (by linarith)
    linarith
  have h3 : 3/H ≤ 0.116 := (div_le_iff₀ hH0).2 (by linarith)
  have hlogq : 6.5 ≤ log (q:ℝ) := by
    have hp : (2:ℝ)^47 ≤ (q:ℝ)^5 := (by norm_num : (2:ℝ)^47 ≤ 676^5).trans
      (pow_le_pow_left₀ (by norm_num) hqR _)
    have hd := log_le_log (by positivity) hp
    rw [log_pow, log_pow] at hd
    norm_num at hd
    linarith [log_two_gt_d9]
  have hll : 1.87 ≤ log (log (q:ℝ)) := by
    have hd := log_le_log (by norm_num : 0 < (2:ℝ)^27)
      (by norm_num : (2:ℝ)^27 ≤ 6.5^10)
    rw [log_pow, log_pow] at hd
    norm_num at hd
    linarith [log_le_log (by norm_num) hlogq, log_two_gt_d9]
  have hlogs : log s = log (q:ℝ)/2 := log_sqrt (Nat.cast_nonneg q)
  have hscalar : u + π/s + (log H + eulerMascheroniConstant + log 2 + 3/H +
      2*q/(π*L*H)) ≤ 1/2 * log q + log (log (q:ℝ)) + 17/10 := by
    linarith [LeanLab.ChenExplicit.Gamma.gamma_lt, log_two_lt_d9]
  have hfinal := mul_le_mul_of_nonneg_left hscalar (div_nonneg hs0.le pi_pos.le)
  convert hfinal using 1
  dsimp [u]; field_simp


/-- LEAF Class MEDIUM. Optimize the box average of the Fourier expansion
on Pomerance page 9. Here the smoothing half width is the integer part of
the square root divided by pi. The frequency cutoff is the ceiling of
the square root. -/
theorem leaf_period_box_budget_822 {q : ℕ} (hq : 1200 < q) :
    let s := sqrt (q : ℝ)
    let K := ⌊s / π⌋₊
    let L : ℝ := 2 * K + 1
    let H : ℝ := ⌈s⌉₊
    L/2 + 1 + s/π * (log H + eulerMascheroniConstant + log 2 + 3/H +
        2*q/(π*L*H)) ≤
      s/π * (1/2 * log q + log (log q) + 17/10) := by
  exact leaf_period_box_medium_budget_822 (by omega)

/-- LEAF Class EASY. Summing a cosine over a centered box multiplies its
center value by the Dirichlet kernel. This is the box average of the two
endpoint cosines on Pomerance page 9. -/
theorem leaf_period_box_cos_822 (K b : ℕ) {x : ℝ} (hx : sin x ≠ 0) :
    ∑ j ∈ range (2*K+1), cos (2*x*((b:ℝ)+j)) =
      sin ((2*(K:ℝ)+1)*x) / sin x * cos (2*x*((b:ℝ)+K)) := by
  have h := Real.sin_mul_sum_cos (2*K+1) (2*x) (2*x*b)
  push_cast at h
  rw [show 2*x/2=x by ring] at h
  have ha (j : ℕ) : 2*x*((b:ℝ)+j) = 2*x*j+2*x*b := by ring
  simp_rw [ha]
  rw [show ((2*(K:ℝ)+1)*x) = ((2*(K:ℝ)+1)*(2*x)/2) by ring,
    show 2*x*K + 2*x*b = ((2*(K:ℝ)+1)-1)*(2*x)/2+2*x*b by ring]
  rw [div_mul_eq_mul_div, eq_div_iff hx, mul_comm]
  exact h

/-- The two endpoint cosines in the finite odd character expansion. -/
noncomputable def periodWave822 (q v M N : ℕ) : ℝ :=
  cos (2*π*v*(N+1 : ℕ)/q) - cos (2*π*v*M/q)

/-- Absolute bound for the average of a Fourier mode over L translates. -/
noncomputable def periodAtten822 (q L v : ℕ) : ℝ :=
  min 1 (1/((L:ℝ) * |sin (π*v/q)|))
/-- LEAF Class EASY. Averaging the endpoint cosine difference on Pomerance
page 9 gives one common multiplier. Its absolute value is bounded by
both one and the inverse sine bound. -/
theorem leaf_period_box_wave_822 {q v : ℕ} (hv : 0 < v) (hvq : v < q) (K M N : ℕ) :
    |∑ j ∈ range (2*K+1), periodWave822 q v (M+j) (N+j)| ≤
      (2*K+1 : ℕ) * |periodWave822 q v (M+K) (N+K)| * periodAtten822 q (2*K+1) v := by
  let x := π*(v:ℝ)/q
  have hq : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hxπ : x < π := by
    dsimp [x]; rw [div_lt_iff₀ hq]; gcongr
  have hs := sin_pos_of_pos_of_lt_pi hx0 hxπ
  let L := 2*K+1
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hW (j : ℕ) : periodWave822 q v (M+j) (N+j) =
      cos (2*x*((N+1:ℕ)+ (j:ℝ))) - cos (2*x*((M:ℝ)+j)) := by
    unfold periodWave822 x
    push_cast; congr 1 <;> congr 1 <;> ring
  simp_rw [hW]
  rw [sum_sub_distrib, leaf_period_box_cos_822 K (N+1) hs.ne', leaf_period_box_cos_822 K M hs.ne',
    ← mul_sub, abs_mul]
  let z := sin ((L:ℝ)*x) / sin x
  rw [show 2*(K:ℝ)+1 = (L:ℝ) by dsimp [L]; push_cast; rfl]
  change |z| * _ ≤ (L:ℝ) * _ * periodAtten822 q L v
  have hz1 : |z| ≤ L := by
    have h := abs_sin_sum_le (range L) (fun _ => x)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [abs_of_pos hs] at h
    simpa [z, abs_div, abs_of_pos hs, div_le_iff₀ hs] using h
  have hz2 : |z| ≤ 1/sin x := by
    dsimp [z]; rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) hs.le
  have hz : |z| ≤ (L:ℝ) * periodAtten822 q L v := by
    unfold periodAtten822
    change |z| ≤ L * min 1 (1/((L:ℝ)*|sin x|))
    rw [mul_min_of_nonneg _ _ hL.le, mul_one, abs_of_pos hs]
    refine le_min hz1 ?_
    convert hz2 using 1
    field_simp
  calc _ ≤ ((L:ℝ)*periodAtten822 q L v) * _ := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
       _ = _ := by ring

/-- LEAF Class MEDIUM. Sum the averaged kernel in Pomerance page 9.
The head uses the cosine harmonic sum there. The tail uses the telescoping
inverse square bound. -/
theorem leaf_period_box_sum_822 {q L H J : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hHJ : H ≤ J) (hJ : 2*J < q) (M N : ℕ) :
    (∑ v ∈ Icc 1 J, |cot (π*v/q)| * |periodWave822 q v M N| *
      periodAtten822 q L v) ≤
      q/π * (log H + eulerMascheroniConstant + log 2 + 3/H + 2*q/(π*L*H)) := by
  let F (v : ℕ) := |cot (π*v/q)| * |periodWave822 q v M N| * periodAtten822 q L v
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hH0 : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hx (v : ℕ) (hv : 1 ≤ v) (hvJ : v ≤ J) :
      0 < π*v/q ∧ π*v/q < π/2 := by
    have h : (2:ℝ)*v < q := by exact_mod_cast (by omega : 2*v < q)
    constructor
    · positivity
    · rw [div_lt_div_iff₀ hq0 (by norm_num)]
      nlinarith [mul_lt_mul_of_pos_left h pi_pos]
  have hcot {x : ℝ} (h : 0 < x ∧ x < π/2) : 0 ≤ cot x := by
    rw [cot_eq_cos_div_sin]
    exact div_nonneg (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, h.1], h.2⟩).le
      (sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])).le
  have head : (∑ v ∈ Icc 1 H, F v) ≤
      q/π * (log H + eulerMascheroniConstant + log 2 + 3/H) := by
    let α := 2*π*(N+1 : ℕ)/q
    let β := 2*π*M/q
    have hsum := LeanLab.HelfgottMajor.PVLemmasWire1122.pomerance_sec4 α β H hH
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum.le (by positivity : 0 ≤ (q:ℝ)/π))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hv
    have hv0 : 0 < (v:ℝ) := by exact_mod_cast (by omega : 0 < v)
    have h4 := hx v h1 (h2.trans hHJ)
    have heq : periodWave822 q v M N = cos (v*α) - cos (v*β) := by
      dsimp [periodWave822,α,β]; congr 1 <;> congr 1 <;> ring
    calc F v ≤ |cot (π*v/q)| * |periodWave822 q v M N| * 1 := by
                 dsimp [F]; gcongr; exact min_le_left _ _
         _ ≤ (q/(π*v)) * |periodWave822 q v M N| := by
                 rw [mul_one, abs_of_nonneg (hcot h4)]
                 gcongr
                 exact LeanLab.HelfgottMajor.PVOddTrunc1122.cot_le h1 (by omega)
         _ = _ := by rw [heq]; ring
  have tail : (∑ v ∈ Ioc H J, F v) ≤ 2*(q:ℝ)^2/(L*π^2) * (1/(H:ℝ)) := by
    have ht := sum_inv_sq_Ioc_le hH (J-H)
    rw [Nat.add_sub_of_le hHJ] at ht
    have ht' : (∑ v ∈ Ioc H J, 1/(v:ℝ)^2) ≤ 1/(H:ℝ) := by
      linarith [show 0 ≤ 1/(J:ℝ) by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*(q:ℝ)^2/(L*π^2)))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hv
    have h4 := hx v (by omega) h2
    let x := π*v/q
    have hs := sin_pos_of_pos_of_lt_pi h4.1 (by linarith [h4.2, pi_pos])
    have hw : |periodWave822 q v M N| ≤ 2 :=
      abs_le.mpr ⟨by unfold periodWave822; linarith [neg_one_le_cos (2*π*v*(N+1:ℕ)/q), cos_le_one (2*π*v*M/q)],
        by unfold periodWave822; linarith [cos_le_one (2*π*v*(N+1:ℕ)/q), neg_one_le_cos (2*π*v*M/q)]⟩
    have ha : periodAtten822 q L v ≤ 1/((L:ℝ)*sin x) := by
      unfold periodAtten822; rw [abs_of_pos hs]; exact min_le_right _ _
    calc F v ≤ |cot x| * |periodWave822 q v M N| * (1/((L:ℝ)*sin x)) :=
               mul_le_mul_of_nonneg_left ha (by positivity)
         _ ≤ |cot x| * 2 * (1/((L:ℝ)*sin x)) := by gcongr
         _ = 2/(L:ℝ) * (cot x / sin x) := by rw [abs_of_nonneg (hcot h4)]; ring
         _ ≤ 2/(L:ℝ) * (1/x^2) :=
               mul_le_mul_of_nonneg_left (leaf_period_cot_tail_822 h4.1 h4.2) (by positivity)
         _ = _ := by dsimp [x]; field_simp
  have heq (a : ℕ) : Icc 1 a = Ioc 0 a := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [heq] at head ⊢
  change (∑ v ∈ Ioc 0 J, F v) ≤ _
  rw [← sum_Ioc_consecutive F (Nat.zero_le H) hHJ]
  convert add_le_add head tail using 1
  ring

/-- LEAF Class EASY. The total distance of the box translates from their
center is K times K+1. This counts the endpoint cost for the interval
in Pomerance page 9. -/
theorem leaf_period_box_distance_822 (K : ℕ) :
    ∑ j ∈ range (2*K+1), |(j:ℝ)-K| = (K:ℝ)*(K+1) := by
  rw [show 2*K+1 = K+(K+1) by omega, sum_range_add]
  have hA : (∑ j ∈ range K, |(j:ℝ)-K|) = ∑ j ∈ range K, ((K:ℝ)-j) := by
    apply sum_congr rfl
    intro j hj
    have h : (j:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hj).le
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  rw [hA, sum_sub_distrib]
  simp only [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ (_:ℕ)),
    sum_const, card_range, nsmul_eq_mul, sum_range_succ]
  ring

/-- The character sum on the translate by j of the closed interval from M to N. -/
noncomputable def periodWindow822 {q : ℕ} (χ : DirichletCharacter ℂ q) (M N j : ℕ) : ℂ :=
  ∑ m ∈ Icc (M+j) (N+j), χ (m : ZMod q)
/-- LEAF Class EASY. Moving the interval from Pomerance page 9 by one
integer changes at most one character value at each end. -/
theorem leaf_period_shift_822 {q : ℕ} (χ : DirichletCharacter ℂ q) {M N : ℕ}
    (hMN : M ≤ N+1) (j k : ℕ) :
    ‖periodWindow822 χ M N j - periodWindow822 χ M N k‖ ≤ 2*|(j:ℝ)-k| := by
  let F (t : ℕ) := ∑ i ∈ range t, χ (i : ZMod q)
  have hw (t : ℕ) : periodWindow822 χ M N t = F (N+1+t) - F (M+t) := by
    unfold periodWindow822 F
    rw [← sum_Ico_eq_sub _ (by omega : M+t ≤ N+1+t), show N+1+t = (N+t)+1 by omega,
      Ico_add_one_right_eq_Icc]
  have hb (a : ℕ) : ‖F (a+j) - F (a+k)‖ ≤ |(j:ℝ)-k| := by
    rcases le_total k j with h | h
    · have ht := LeanLab.HelfgottMajor.PVOddSmall1122.window χ (Nat.add_le_add_left h a)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      dsimp [F]; push_cast at ht; linarith
    · have ht := LeanLab.HelfgottMajor.PVOddSmall1122.window χ (Nat.add_le_add_left h a)
      rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      dsimp [F]; push_cast at ht; linarith
  rw [hw, hw, show F (N+1+j)-F (M+j)-(F (N+1+k)-F (M+k)) =
    (F (N+1+j)-F (N+1+k))-(F (M+j)-F (M+k)) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hb (N+1), hb M])

/-- LEAF Class EASY. In the translate average of the interval on Pomerance
page 9, the unsmoothed sum at the center costs at most L/2 beyond the
average, where L = 2K+1. -/
theorem leaf_period_center_le_822 {q : ℕ} (χ : DirichletCharacter ℂ q) {M N : ℕ}
    (hMN : M ≤ N+1) (K : ℕ) :
    ((2*K+1 : ℕ) : ℝ) * ‖periodWindow822 χ M N K‖ ≤
      ((2*K+1 : ℕ) : ℝ)^2 / 2 + ‖∑ j ∈ range (2*K+1), periodWindow822 χ M N j‖ := by
  let W := periodWindow822 χ M N
  let L := 2*K+1
  have heq : (L:ℂ) * W K = (∑ j ∈ range L, (W K - W j)) + ∑ j ∈ range L, W j := by
    simp [sum_sub_distrib]
  have hn := norm_add_le (∑ j ∈ range L, (W K - W j)) (∑ j ∈ range L, W j)
  rw [← heq, norm_mul, Complex.norm_natCast] at hn
  have hD : ‖∑ j ∈ range L, (W K-W j)‖ ≤ 2*((K:ℝ)*(K+1)) := by
    rw [← leaf_period_box_distance_822, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_sub_rev]
    exact leaf_period_shift_822 χ hMN j K
  change (L:ℝ)*‖W K‖ ≤ (L:ℝ)^2/2 + ‖∑ j ∈ range L, W j‖
  refine hn.trans (add_le_add (hD.trans ?_) (le_refl _))
  dsimp [L]; push_cast; nlinarith

/-- The cosine form of the finite Fourier contribution to a translated interval. -/
noncomputable def periodTransform822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (M N j : ℕ) : ℂ :=
  ∑ h : ZMod q, χ⁻¹ h * (cot (π*h.val/q) : ℂ) *
    (periodWave822 q h.val (M+j) (N+j) : ℂ)
/-- LEAF Class MEDIUM. Average the finite Fourier contribution before using
the triangle inequality in Pomerance page 9. The zero frequency has
cotangent weight zero. -/
theorem leaf_period_transform_le_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (M N K : ℕ) :
    ‖∑ j ∈ range (2*K+1), periodTransform822 χ M N j‖ ≤
      ((2*K+1 : ℕ) : ℝ) * ∑ h : ZMod q, |cot (π*h.val/q)| *
        |periodWave822 q h.val (M+K) (N+K)| * periodAtten822 q (2*K+1) h.val := by
  simp only [periodTransform822]
  rw [sum_comm, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [← mul_sum, ← Complex.ofReal_sum, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos h.val with hz | hp
  · simp [hz, cot_eq_cos_div_sin]
  have hw := leaf_period_box_wave_822 hp (ZMod.val_lt h) K M N
  calc ‖χ⁻¹ h‖ * |cot (π*h.val/q)| * _ ≤
        1 * |cot (π*h.val/q)| *
          (((2*K+1:ℕ):ℝ)* |periodWave822 q h.val (M+K) (N+K)| * periodAtten822 q (2*K+1) h.val) := by
            gcongr
            exact DirichletCharacter.norm_le_one χ⁻¹ h
       _ = _ := by ring

/-- LEAF Class EASY. Reflect the averaged cotangent sum to the positive
half of the period. The extra sine weight has the same value at the two
reflected frequencies in Pomerance page 9. -/
theorem leaf_period_box_fold_822 {q : ℕ} [NeZero q] (hq : 7 ≤ q) (L M N : ℕ) :
    (∑ h : ZMod q, |cot (π*h.val/q)| * |periodWave822 q h.val M N| *
      periodAtten822 q L h.val) =
    2 * ∑ v ∈ Icc 1 ((q-1)/2), |cot (π*v/q)| * |periodWave822 q v M N| *
      periodAtten822 q L v := by
  let G (v : ℕ) := |cot (π*v/q)| * |periodWave822 q v M N| * periodAtten822 q L v
  change (∑ h : ZMod q, G h.val) = 2 * ∑ v ∈ Icc 1 ((q-1)/2), G v
  rw [LeanLab.HelfgottMajor.PVOddFold1122.sum_zmod_val]
  apply LeanLab.HelfgottMajor.PVOddFold1122.fold_range hq
  · simp [G, cot_eq_cos_div_sin]
  · intro v hv
    dsimp only [G, periodWave822]
    rw [LeanLab.HelfgottMajor.PVOddFold1122.G_reflect (by omega) M N v hv]
    unfold periodAtten822
    rw [Nat.cast_sub hv, show π*((q:ℝ)-v)/q = π-π*v/q by
      have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      field_simp]
    rw [sin_pi_sub]
  · rintro ⟨k,h⟩
    have hqk : q/2 = k := by omega
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    dsimp only [G]; rw [hqk]
    have he : π*(k:ℝ)/q = π/2 := by rw [h]; push_cast; field_simp
    simp [he, cot_eq_cos_div_sin]

/-- LEAF Class MEDIUM. Sum the finite odd Fourier identity over L
translated intervals before taking its norm. The two endpoint terms
on Pomerance page 9 cost at most L in total. -/
theorem leaf_period_average_fourier_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hodd : χ (-1) ≠ 1) {M N : ℕ}
    (hMN : M ≤ N+1) (L : ℕ) :
    ‖∑ j ∈ range L, periodWindow822 χ M N j‖ ≤
      L + ‖∑ j ∈ range L, periodTransform822 χ M N j‖ / (2*sqrt q) := by
  let τ := gaussSum χ⁻¹ ZMod.stdAddChar
  let W := periodWindow822 χ M N
  let T := periodTransform822 χ M N
  let E (j : ℕ) := χ ((N+j+1 : ℕ) : ZMod q) - χ ((M+j : ℕ) : ZMod q)
  have hτ : ‖τ‖ = sqrt q := LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
    (LeanLab.HelfgottMajor.PVEvenPolya1122.isPrimitive_inv hχ)
  have hm : χ⁻¹ (-1) = -1 := by
    have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    rw [MulChar.inv_apply_eq_inv', (mul_self_eq_one_iff.mp h).resolve_left hodd]
    norm_num
  have hid (j : ℕ) : τ*W j = -(1/2)*τ*E j - Complex.I/2*T j := by
    have h := LeanLab.HelfgottMajor.PVOddCot1122.polya_interval_cot hχ hq
      (M := M+j) (N := N+j) (by omega)
    rw [LeanLab.HelfgottMajor.PVOddFold1122.sum_pair χ hq hm] at h
    simpa only [τ, W, T, E, periodWindow822, periodTransform822, periodWave822, Complex.ofReal_sub] using h
  have hsum : τ * (∑ j ∈ range L, W j) =
      -(1/2)*τ*(∑ j ∈ range L, E j) - Complex.I/2*(∑ j ∈ range L, T j) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => hid j
  have hE : ‖∑ j ∈ range L, E j‖ ≤ 2*L := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ j ∈ range L, ‖E j‖) ≤ ∑ _j ∈ range L, (2:ℝ) := by
           refine sum_le_sum fun j _ => (norm_sub_le _ _).trans ?_
           linarith [DirichletCharacter.norm_le_one χ ((N+j+1:ℕ):ZMod q),
             DirichletCharacter.norm_le_one χ ((M+j:ℕ):ZMod q)]
         _ = _ := by simp [mul_comm]
  have ht := norm_sub_le (-(1/2)*τ*(∑ j ∈ range L, E j)) (Complex.I/2*(∑ j ∈ range L, T j))
  rw [← hsum, norm_mul, hτ, norm_mul, norm_mul, norm_neg, hτ, norm_mul,
    norm_div Complex.I, Complex.norm_I] at ht
  norm_num at ht
  have hs : 0 < sqrt (q:ℝ) := sqrt_pos.mpr (by exact_mod_cast NeZero.pos q)
  change ‖∑ j ∈ range L, W j‖ ≤ (L:ℝ) + ‖∑ j ∈ range L, T j‖ / (2*sqrt q)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) hs.le]

/-- LEAF Class MEDIUM. With an arbitrary box half width K and frequency
cutoff H, the centered interval estimate follows from the endpoint, cosine
head and inverse square tail bounds. Source is Pomerance page 9 and the
finite Fourier representation of its odd kernel. -/
theorem leaf_period_box_bound_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hodd : χ (-1) ≠ 1) (hq : 7 ≤ q) (n K H : ℕ)
    (hK : K ≤ q) (hH : 1 ≤ H) (hHJ : H ≤ (q-1)/2) :
    let L : ℝ := 2*K+1
    ‖∑ m ∈ Icc 1 n, χ (m : ZMod q)‖ ≤
      L/2 + 1 + sqrt q/π * (log H + eulerMascheroniConstant + log 2 + 3/H + 2*q/(π*L*H)) := by
  intro L
  let M := q-K+1
  let N := q-K+n
  have hMN : M ≤ N+1 := by dsimp [M,N]; omega
  have hshift (t : ℕ) : (∑ i ∈ Icc (q+1) (q+t), χ (i : ZMod q)) =
      ∑ i ∈ Icc 1 t, χ (i : ZMod q) := by
    induction t with
    | zero => simp
    | succ t ih =>
      change (∑ i ∈ Icc (q+1) ((q+t)+1), χ (i:ZMod q)) = ∑ i ∈ Icc 1 (t+1), χ (i:ZMod q)
      rw [sum_Icc_succ_top (by omega : q+1 ≤ q+t+1), sum_Icc_succ_top (by omega : 1 ≤ t+1), ih]
      simp
  have heq : periodWindow822 χ M N K = ∑ i ∈ Icc 1 n, χ (i:ZMod q) := by
    unfold periodWindow822
    rw [show M+K=q+1 by dsimp [M]; omega, show N+K=q+n by dsimp [N]; omega, hshift]
  have hcast : ((2*K+1:ℕ):ℝ) = L := by dsimp [L]; push_cast; rfl
  have hL : 0 < L := by dsimp [L]; positivity
  let s := sqrt (q:ℝ)
  have hs : 0 < s := sqrt_pos.mpr (by exact_mod_cast NeZero.pos q)
  let A := log H + eulerMascheroniConstant + log 2 + 3/(H:ℝ) + 2*q/(π*L*H)
  have hC := leaf_period_center_le_822 χ hMN K
  rw [heq,hcast] at hC
  have hW := leaf_period_average_fourier_822 χ hχ (by omega) hodd hMN (2*K+1)
  rw [hcast] at hW
  have hT := leaf_period_transform_le_822 χ M N K
  rw [leaf_period_box_fold_822 hq, hcast] at hT
  have hF := leaf_period_box_sum_822 (L := 2*K+1) (by omega) hH hHJ
    (by omega : 2*((q-1)/2) < q) (M+K) (N+K)
  rw [hcast] at hF
  apply (mul_le_mul_iff_of_pos_left hL).mp
  calc
    _ ≤ L^2/2 + (L + L*(2*(q/π*A))/(2*s)) := by
      refine hC.trans (add_le_add (le_refl _) (hW.trans (add_le_add (le_refl _) ?_)))
      exact div_le_div_of_nonneg_right (hT.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hF (by norm_num)) hL.le)) (by positivity)
    _ = L*(L/2+1+s/π*A) := by
      have hsq : s^2 = q := sq_sqrt (Nat.cast_nonneg q)
      field_simp
      nlinarith only [congrArg (fun t : ℝ => A*t) hsq]

/-- LEAF Class EASY. The two cutoffs in the box average are admissible.
Pomerance page 9 and Helfgott page 36. -/
theorem leaf_period_cutoffs_822 {q : ℕ} (hq : 16 ≤ q) :
    ⌊sqrt (q : ℝ)/π⌋₊ ≤ q ∧ 1 ≤ ⌈sqrt (q : ℝ)⌉₊ ∧
      ⌈sqrt (q : ℝ)⌉₊ ≤ (q-1)/2 := by
  let s := sqrt (q : ℝ)
  have hqr : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hs : 4 ≤ s := (le_sqrt (by norm_num) (Nat.cast_nonneg q)).2 (by linarith)
  have hsq : s^2 = q := sq_sqrt (Nat.cast_nonneg q)
  have hk := Nat.floor_le (div_nonneg (sqrt_nonneg (q:ℝ)) pi_pos.le)
  have h1 : s / π ≤ s := (div_le_iff₀ pi_pos).2
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith [pi_gt_three] : 0 ≤ π-1)])
  have hkq : (⌊s/π⌋₊ : ℝ) ≤ q := by
    change (⌊s/π⌋₊:ℝ) ≤ s/π at hk
    nlinarith [sq_nonneg (s-1)]
  have hc := Nat.le_ceil s
  have hc' := Nat.ceil_lt_add_one (by linarith : 0 ≤ s)
  have ha : (1:ℝ) ≤ ⌈s⌉₊ := by linarith
  have hb : (2:ℝ)*⌈s⌉₊ < q := by nlinarith [sq_nonneg (s-2)]
  have hb' : 2*⌈s⌉₊ < q := by exact_mod_cast hb
  exact ⟨by exact_mod_cast hkq, by exact_mod_cast ha, by change ⌈s⌉₊ ≤ (q-1)/2; omega⟩

/-- LEAF Class EASY. The first correction to the cotangent majorant
in the odd Fourier expansion of Pomerance page 9. -/
theorem leaf_period_cot_linear_822 {x : ℝ} (hx : 0 < x) (hπ : x < π / 2) :
    cot x ≤ 1/x - x/3 := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hx' : x ≤ 1.58 := by linarith [pi_lt_d2]
  have hx2 : x^2 ≤ 1.58^2 := by gcongr
  have hfa : 0 ≤ 1-x^2/3 := by linarith
  have hfb : 0 ≤ x/2-(x/2)^3/6 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx2)]
  have hsmall := sin_ge_sub_cube (show 0 ≤ x/2 by positivity)
  have hcos : cos x ≤ 1-x^2/2+x^4/24 := by
    rw [show x = 2*(x/2) by ring, cos_two_mul_eq_one_sub] 
    nlinarith [sq_le_sq' (by linarith : -(sin (x/2)) ≤ x/2-(x/2)^3/6) hsmall,
      pow_nonneg hx.le 6]
  rw [cot_eq_cos_div_sin, div_le_iff₀ hsin]
  apply (mul_le_mul_iff_of_pos_left hx).mp
  calc
    x*cos x ≤ x*(1-x^2/2+x^4/24) := by gcongr
    _ ≤ (1-x^2/3)*(x-x^3/6) := by nlinarith [pow_nonneg hx.le 5]
    _ ≤ (1-x^2/3)*sin x := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hx.le) hfa
    _ = x*((1/x - x/3)*sin x) := by field_simp

/-- LEAF Class EASY. The finite Dirichlet kernel for the odd Fourier
sum on Pomerance page 9. -/
theorem leaf_period_dirichlet_sum_822 (J : ℕ) (t : ℝ) :
    sin t * (1 + 2 * ∑ m ∈ Icc 1 J, cos (2*(m:ℝ)*t)) = sin ((2*(J:ℝ)+1)*t) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h := two_mul_sin_mul_cos t (2*((J:ℝ)+1)*t)
    rw [show t-2*((J:ℝ)+1)*t = -((2*J+1)*t) by ring, sin_neg,
      show t+2*((J:ℝ)+1)*t = (2*(J+1)+1)*t by ring] at h
    linarith only [ih,h]

/-- LEAF Class MEDIUM. The triangular cosine sum in the odd Fourier
estimate on Pomerance page 9 is a square after multiplication by
the square of the sine. -/
theorem leaf_period_fejer_square_822 (J : ℕ) (t : ℝ) :
    sin t ^ 2 * ((J:ℝ)+1 + 2*∑ m ∈ Icc 1 J, ((J:ℝ)+1-m)*cos (2*(m:ℝ)*t)) =
      sin (((J:ℝ)+1)*t)^2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    push_cast
    have hsplit : ∑ m ∈ Icc 1 (J+1), ((J:ℝ)+1+1-m)*cos (2*(m:ℝ)*t) =
        (∑ m ∈ Icc 1 J, ((J:ℝ)+1-m)*cos (2*(m:ℝ)*t)) +
        ∑ m ∈ Icc 1 (J+1), cos (2*(m:ℝ)*t) := by
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (f:=fun m : ℕ => cos (2*(m:ℝ)*t)) (by omega)]
      push_cast
      have he (m : ℕ) : ((J:ℝ)+1+1-m)*cos (2*(m:ℝ)*t) =
          ((J:ℝ)+1-m)*cos (2*(m:ℝ)*t) + cos (2*(m:ℝ)*t) := by ring
      simp_rw [he]
      rw [sum_add_distrib]
      ring
    rw [hsplit]
    have hD := leaf_period_dirichlet_sum_822 (J+1) t
    push_cast at hD
    have hs := two_mul_sin_mul_sin ((2*((J:ℝ)+1)+1)*t) t
    rw [show (2*((J:ℝ)+1)+1)*t-t = 2*((J+1)*t) by ring,
      show (2*((J:ℝ)+1)+1)*t+t = 2*((J+1+1)*t) by ring] at hs
    rw [sin_sq_eq_half_sub (((J:ℝ)+1)*t)] at ih
    rw [sin_sq_eq_half_sub (((J:ℝ)+1+1)*t)]
    linarith only [ih,hs, congrArg (fun x : ℝ => sin t*x) hD]

/-- LEAF Class EASY. The unweighted cosine sum over positive half
frequencies in the odd expansion on Pomerance page 9 is nonpositive
at a nonzero grid point. -/
theorem leaf_period_grid_cos_822 {q w : ℕ} (hw : 0 < w) (hwq : w < q) :
    let t := π*w/q
    ∑ m ∈ Icc 1 ((q-1)/2), cos (2*(m:ℝ)*t) ≤ 0 := by
  intro t
  let J := (q-1)/2
  have hq : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t < π := by
    dsimp [t]; rw [div_lt_iff₀ hq]; gcongr
  have hsin := sin_pos_of_pos_of_lt_pi ht htπ
  have hqt : (q:ℝ)*t = w*π := by dsimp [t]; field_simp
  have hh : sin ((2*(J:ℝ)+1)*t) ≤ sin t := by
    rcases (show 2*J+1=q ∨ 2*J+2=q by dsimp [J]; omega) with h | h
    · have he : 2*(J:ℝ)+1=q := by exact_mod_cast h
      rw [he, hqt, sin_nat_mul_pi]; exact hsin.le
    · have he : 2*(J:ℝ)+2=q := by exact_mod_cast h
      rw [show (2*(J:ℝ)+1)*t=w*π-t by linear_combination hqt + t*he,
        sin_sub, sin_nat_mul_pi, zero_mul, zero_sub]
      nlinarith [mul_nonneg (by linarith [neg_one_le_cos ((w:ℝ)*π)] :
        0 ≤ 1+cos ((w:ℝ)*π)) hsin.le]
  have hD := leaf_period_dirichlet_sum_822 J t
  have h1 : 1+2*∑ m ∈ Icc 1 J, cos (2*(m:ℝ)*t) ≤ 1 :=
    (mul_le_mul_iff_of_pos_left hsin).mp (by rw [hD,mul_one]; exact hh)
  linarith

/-- LEAF Class MEDIUM. The nonzero grid frequencies retain a linear
weight in the cotangent correction for Pomerance page 9. -/
theorem leaf_period_weighted_wave_822 {q w : ℕ} (hw : 0 < w) (hwq : w < q) :
    let J := (q-1)/2
    let t := π*w/q
    ((J:ℝ)^2-1)/2 ≤ ∑ m ∈ Icc 1 J, (m:ℝ)*(1-cos (2*(m:ℝ)*t)) := by
  intro J t
  have hq : (0:ℝ) < q := by exact_mod_cast (by omega : 0<q)
  have ht : 0 < t := by dsimp [t]; positivity
  have htπ : t < π := by dsimp [t]; rw [div_lt_iff₀ hq]; gcongr
  have hsin := sin_pos_of_pos_of_lt_pi ht htπ
  have hf := leaf_period_fejer_square_822 J t
  have hpos : 0 ≤ (J:ℝ)+1+2*∑ m ∈ Icc 1 J, ((J:ℝ)+1-m)*cos (2*(m:ℝ)*t) :=
    nonneg_of_mul_nonneg_right (hf.trans_ge (sq_nonneg _)) (sq_pos_of_pos hsin)
  have hz := leaf_period_grid_cos_822 hw hwq
  change ∑ m ∈ Icc 1 J, cos (2*(m:ℝ)*t) ≤ 0 at hz
  have hp := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (J:ℝ)+1) hz
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum] at hpos
  have htri (k : ℕ) : 2*(∑ m ∈ Icc 1 k, (m:ℝ)) = (k:ℝ)*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (by omega)]; push_cast; linarith only [ih]
  simp_rw [mul_sub,mul_one,sum_sub_distrib]
  linarith only [hpos,hp,htri J]

/-- LEAF Class EASY. In the initial interval the left character value
vanishes. The endpoint contribution on Pomerance page 9 costs one half. -/
theorem leaf_period_initial_cot_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hodd : χ (-1) ≠ 1) (hq : 7 ≤ q) (n : ℕ) :
    let t := π*((n:ℝ)+1)/q
    ‖∑ m ∈ Icc 1 n, χ (m:ZMod q)‖ ≤ 1/2 +
      (∑ m ∈ Icc 1 ((q-1)/2), cot (π*m/q)*(1-cos (2*(m:ℝ)*t))) / sqrt q := by
  intro t
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  have hz : χ ((0:ℕ):ZMod q) = 0 := by simpa using MulChar.map_zero χ
  have hs : 0 < sqrt (q:ℝ) := sqrt_pos.mpr (by exact_mod_cast (by omega : 0<q))
  let τ := gaussSum χ⁻¹ ZMod.stdAddChar
  have hτ : ‖τ‖ = sqrt q := LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
    (LeanLab.HelfgottMajor.PVEvenPolya1122.isPrimitive_inv hχ)
  have hid := LeanLab.HelfgottMajor.PVOddCot1122.polya_interval_cot hχ (by omega)
    (M:=0) (N:=n) (by omega)
  have hI : Icc 0 n = insert 0 (Icc 1 n) :=
    (insert_Icc_succ_left_eq_Icc (Nat.zero_le n)).symm
  rw [hI,sum_insert (by simp),hz,zero_add,sub_zero] at hid
  have hF := LeanLab.HelfgottMajor.PVOddFold1122.cot_sum_fold χ hq hodd 0 n
  have ha (m : ℕ) : (m:ℝ)*(2*π*(n+1)/q) = 2*m*t := by dsimp [t]; ring
  simp only [Nat.cast_zero,mul_zero,zero_div,cos_zero,ha,
    abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))] at hF
  have hn := (congrArg norm hid).le.trans (norm_sub_le _ _)
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_I,
    Complex.norm_ofNat] at hn
  dsimp [τ] at hτ
  rw [hτ, norm_one] at hn
  have he := DirichletCharacter.norm_le_one χ ((n+1:ℕ):ZMod q)
  apply (mul_le_mul_iff_of_pos_right hs).mp
  rw [add_mul,div_mul_cancel₀ _ hs.ne']
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr he)]

/-- LEAF Class MEDIUM. Keep the first cotangent correction when applying
the harmonic cosine estimate of Pomerance page 9 to the initial interval. -/
theorem leaf_period_corrected_cot_sum_822 {q w : ℕ} (hq : 7 ≤ q) (hw : 0 < w) (hwq : w < q) :
    let J := (q-1)/2
    let t := π*w/q
    (∑ m ∈ Icc 1 J, cot (π*m/q)*(1-cos (2*(m:ℝ)*t))) ≤
      q/π*(log J + eulerMascheroniConstant + log 2 + 3/J) -
        π/(3*q)*(((J:ℝ)^2-1)/2) := by
  intro J t
  let A (m : ℕ) := 1-cos (2*(m:ℝ)*t)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hA (m : ℕ) : 0 ≤ A m := sub_nonneg.mpr (cos_le_one _)
  have hterm (m : ℕ) (hm : m ∈ Icc 1 J) :
      cot (π*m/q)*A m ≤ q/π*(A m/m) - π/(3*q)*(m*A m) := by
    obtain ⟨hm1,hmJ⟩ := mem_Icc.mp hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2 : (2:ℝ)*m < q := by exact_mod_cast (by dsimp [J] at hmJ; omega : 2*m<q)
    have hπ : π*m/q < π/2 := by rw [div_lt_div_iff₀ hqr (by norm_num)]; nlinarith [mul_pos pi_pos (sub_pos.mpr h2)]
    refine (mul_le_mul_of_nonneg_right (leaf_period_cot_linear_822 (by positivity) hπ) (hA m)).trans_eq ?_
    field_simp
  have hsum := sum_le_sum hterm
  simp only [sum_sub_distrib,← mul_sum] at hsum
  have hP := LeanLab.HelfgottMajor.PVLemmasWire1122.pomerance_sec4 0 (2*t) J
    (by dsimp [J]; omega)
  have he (m : ℕ) : (m:ℝ)*(2*t) = 2*m*t := by ring
  have hab (m : ℕ) : |1-cos (2*(m:ℝ)*t)| = A m := abs_of_nonneg (hA m)
  simp only [mul_zero,cos_zero,he,hab] at hP
  have hW := leaf_period_weighted_wave_822 hw hwq
  change ((J:ℝ)^2-1)/2 ≤ ∑ m ∈ Icc 1 J, (m:ℝ)*A m at hW
  exact hsum.trans (sub_le_sub (mul_le_mul_of_nonneg_left hP.le (by positivity))
    (mul_le_mul_of_nonneg_left hW (by positivity)))

/-- LEAF Class MEDIUM. A rational enclosure for the scalar budget of
the half-period Fourier estimate on Pomerance page 9. The powers of two
enclose both logarithms. -/
theorem leaf_period_band_822 {q a b l u v s j : ℕ} (ha : a ≤ q) (hb : q ≤ b)
    (ha4 : 4 ≤ a) (hs : 0 < s) (hsq : s^2 ≤ a) (hj : 0 < j) (hj' : 2*j+1 ≤ a)
    (hlo : (2:ℝ)^l ≤ (a:ℝ)^32) (hhi : (b:ℝ)^32 ≤ (2:ℝ)^u)
    (hl : 0 < l) (hll : (2:ℝ)^v ≤ (l*0.69314/32:ℝ)^32)
    (hcost : 3.142/(2*s:ℝ) + u*0.69315/64 + 0.57722 + 3/(j:ℝ) -
        3.14^2/24*(1-4/(a:ℝ)) ≤ v*0.69314/32+17/10) :
    let J := (q-1)/2
    π/(2*sqrt q) + log q/2 + eulerMascheroniConstant + 3/J -
      π^2*((J:ℝ)^2-1)/(6*(q:ℝ)^2) ≤ log (log q)+17/10 := by
  intro J
  have har : (a:ℝ) ≤ q := by exact_mod_cast ha
  have hbr : (q:ℝ) ≤ b := by exact_mod_cast hb
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le ha0 har
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  have hJ : (j:ℝ) ≤ J := by exact_mod_cast (by dsimp [J]; omega : j ≤ J)
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hJ0 : (0:ℝ) < J := lt_of_lt_of_le hj0 hJ
  have hJs : (q:ℝ)-2 ≤ 2*J := by
    have h : q ≤ 2*J+2 := by dsimp [J]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  have hsroot : (s:ℝ) ≤ sqrt q := (le_sqrt hsr.le hq0.le).2
    (le_trans (by exact_mod_cast hsq : (s:ℝ)^2 ≤ a) har)
  have hp : π/(2*sqrt q) ≤ 3.142/(2*s:ℝ) := by
    gcongr
    exact pi_lt_d4.le.trans (by norm_num)
  have hlogL : (l:ℝ)*0.69314/32 ≤ log q := by
    have h := log_le_log (by positivity) (hlo.trans (pow_le_pow_left₀ ha0.le har 32))
    rw [log_pow,log_pow] at h
    norm_num at h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (by linarith [log_two_gt_d9] : 0 ≤ log 2-0.69314)]
  have hlogU : log q/2 ≤ (u:ℝ)*0.69315/64 := by
    have h := log_le_log (by positivity) ((pow_le_pow_left₀ hq0.le hbr 32).trans hhi)
    rw [log_pow,log_pow] at h
    norm_num at h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) (by linarith [log_two_lt_d9] : 0 ≤ 0.69315-log 2)]
  have hloglog : (v:ℝ)*0.69314/32 ≤ log (log (q:ℝ)) := by
    have h := log_le_log (by positivity) hll
    rw [log_pow,log_pow] at h
    norm_num at h
    have hl0 : (0:ℝ) < l := by exact_mod_cast hl
    have h' := log_le_log (by positivity) hlogL
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) (by linarith [log_two_gt_d9] : 0 ≤ log 2-0.69314)]
  have h3 : 3/(J:ℝ) ≤ 3/(j:ℝ) := by gcongr
  have hfrac : 1-4/(a:ℝ) ≤ 1-4/(q:ℝ) := by gcongr
  have hfrac0 : 0 ≤ 1-4/(a:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ ha0,one_mul]; exact_mod_cast ha4
  have hsave : 3.14^2/24*(1-4/(a:ℝ)) ≤ π^2*((J:ℝ)^2-1)/(6*(q:ℝ)^2) := by
    calc
      _ ≤ π^2/24*(1-4/(q:ℝ)) := by gcongr; linarith [pi_gt_d4]
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity)]
        have hr : π^2/24*(1-4/(q:ℝ))*(6*(q:ℝ)^2) = π^2/4*((q:ℝ)^2-4*q) := by
          field_simp
          ring
        rw [hr]
        have hsq' : ((q:ℝ)-2)^2 ≤ (2*(J:ℝ))^2 := by gcongr; linarith [show (4:ℝ) ≤ a by exact_mod_cast ha4]
        nlinarith only [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hsq')]
  linarith [LeanLab.ChenExplicit.Gamma.gamma_lt]

set_option exponentiation.threshold 512 in
/-- LEAF Class EASY. Six rational enclosures cover the intermediate
moduli in the sharp odd budget for Helfgott page 36, display 4.20. -/
theorem leaf_period_intermediate_budget_822 {q : ℕ} (h16 : 16 ≤ q) (hq : q ≤ 675) :
    let J := (q-1)/2
    π/(2*sqrt q) + log q/2 + eulerMascheroniConstant + 3/J -
      π^2*((J:ℝ)^2-1)/(6*(q:ℝ)^2) ≤ log (log q)+17/10 := by
  by_cases h25 : q ≤ 25
  · apply leaf_period_band_822 (a:=16) (b:=25) (l:=128) (u:=149)
      (v:=47) (s:=4) (j:=7) (by omega) (by omega) <;> norm_num
  by_cases h62 : q ≤ 62
  · apply leaf_period_band_822 (a:=26) (b:=62) (l:=150) (u:=191)
      (v:=54) (s:=5) (j:=12) (by omega) (by omega) <;> norm_num
  by_cases h177 : q ≤ 177
  · apply leaf_period_band_822 (a:=63) (b:=177) (l:=191) (u:=239)
      (v:=65) (s:=7) (j:=31) (by omega) (by omega) <;> norm_num
  by_cases h394 : q ≤ 394
  · apply leaf_period_band_822 (a:=178) (b:=394) (l:=239) (u:=276)
      (v:=75) (s:=13) (j:=88) (by omega) (by omega) <;> norm_num
  by_cases h608 : q ≤ 608
  · apply leaf_period_band_822 (a:=395) (b:=608) (l:=276) (u:=296)
      (v:=82) (s:=19) (j:=197) (by omega) (by omega) <;> norm_num
  apply leaf_period_band_822 (a:=609) (b:=675) (l:=296) (u:=301)
      (v:=85) (s:=24) (j:=304) (by omega) (by omega) <;> norm_num

/-- LEAF Class MEDIUM. The corrected initial interval estimate fits
the budget of Helfgott page 36 on the intermediate moduli. -/
theorem leaf_period_intermediate_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hodd : χ (-1) ≠ 1) (h16 : 16 ≤ q) (hq : q ≤ 675)
    (n : ℕ) (hn : n+1 < q) :
    ‖∑ m ∈ Icc 1 n, χ (m:ZMod q)‖ ≤
      sqrt (q:ℝ)/π*(1/2*log q+log (log q)+17/10) := by
  let J := (q-1)/2
  let s := sqrt (q:ℝ)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0<q)
  have hs : 0 < s := sqrt_pos.mpr hq0
  have hsq : s^2 = q := sq_sqrt hq0.le
  have hJ0 : (0:ℝ) < J := by exact_mod_cast (by dsimp [J]; omega : 0 < J)
  have hJ2 : (J:ℝ)*2 ≤ q := by exact_mod_cast (by dsimp [J]; omega : J*2 ≤ q)
  have hlog := log_le_log (by positivity) hJ2
  rw [log_mul hJ0.ne' (by norm_num)] at hlog
  have hI := leaf_period_initial_cot_822 χ hχ hodd (by omega) n
  have hF := leaf_period_corrected_cot_sum_822 (by omega : 7 ≤ q) (by omega : 0 < n+1) hn
  dsimp only at hI hF
  push_cast at hF
  have hB := leaf_period_intermediate_budget_822 h16 hq
  change π/(2*s)+log q/2+eulerMascheroniConstant+3/J-π^2*((J:ℝ)^2-1)/(6*(q:ℝ)^2) ≤ _ at hB
  calc
    _ ≤ 1/2+(q/π*(log J+eulerMascheroniConstant+log 2+3/J)-
        π/(3*q)*(((J:ℝ)^2-1)/2))/s := hI.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right hF hs.le))
    _ = s/π*(π/(2*s)+(log J+eulerMascheroniConstant+log 2+3/J)-
        π^2*((J:ℝ)^2-1)/(6*(q:ℝ)^2)) := by
      rw [← hsq]
      field_simp
      ring
    _ ≤ _ := by gcongr; linarith only [hB,hlog]

set_option maxHeartbeats 10000000 in
/-- LEAF Class EASY. First block of the finite fourth moment check for
Helfgott page 36, display 4.20. This includes all endpoints of each period. -/
theorem leaf_period_mass_first_822 {q : ℕ} [NeZero q] (h8 : 8 ≤ q) (hq : q ≤ 15)
    (n : ℕ) (hn : n < q) :
    6^4 * periodFourthMass822 q n ≤ 2 * q^2 * (q.log2+3)^4 := by
  let mass (t n : ℕ) := if h : t = 0 then 0 else @periodFourthMass822 t ⟨h⟩ n
  suffices 6^4 * mass q n ≤ 2 * q^2 * (q.log2+3)^4 by
    simpa [mass, NeZero.ne q] using this
  dsimp only [mass]
  interval_cases q <;> interval_cases n <;> decide +kernel

/-- The number of ordered unit pairs in a half-open interval with a given
product modulo q. Pomerance page 10 uses short intervals to check small levels. -/
def periodPairCount822 (q a b r : ℕ) : ℕ :=
  ∑ x ∈ Ico a b, ∑ y ∈ Ico a b,
    if Nat.Coprime (x*y) q ∧ x*y%q = r then 1 else 0

/-- Twice the signed pair mass for the interval. -/
def periodPairMass822 (q a b : ℕ) : ℕ :=
  ∑ r ∈ range q, ((periodPairCount822 q a b r : ℤ) -
    periodPairCount822 q a b ((q-r)%q)).natAbs

/-- LEAF Class MEDIUM. The square of an interval sum is bounded by the
signed pair mass for the finite checks on Pomerance page 10. -/
theorem leaf_period_pair_mass_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (a b : ℕ) :
    2*‖∑ m ∈ Ico a b, χ (m:ZMod q)‖^2 ≤ (periodPairMass822 q a b:ℝ) := by
  let w (r : ZMod q) := periodPairCount822 q a b r.val
  have eval : ∑ r : ZMod q, (w r : ℂ)*χ r = (∑ m ∈ Ico a b, χ (m:ZMod q))^2 := by
    simp only [w,periodPairCount822,Nat.cast_sum,sum_mul]
    rw [sq, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← map_mul, ← Nat.cast_mul]
    by_cases hunit : Nat.Coprime (x*y) q
    · have hiff (r : ZMod q) : x*y%q = r.val ↔ ((x*y:ℕ):ZMod q) = r := by
        rw [← ZMod.val_natCast]; exact (ZMod.val_injective q).eq_iff
      have he (r : ZMod q) : (Nat.Coprime (x*y) q ∧ x*y%q = r.val) ↔ ((x*y:ℕ):ZMod q) = r :=
        (and_iff_right hunit).trans (hiff r)
      simp only [he,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
      simp
    · simp only [hunit,false_and,ite_false,Nat.cast_zero,zero_mul,sum_const_zero]
      exact (MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hunit)).symm
  have h := leaf_period_signed_mass_822 χ hodd w
  rw [eval,norm_pow] at h
  convert h using 1
  congr 1
  unfold periodPairMass822
  rw [← Fin.sum_univ_eq_sum_range (fun r => ((periodPairCount822 q a b r:ℤ) -
    periodPairCount822 q a b ((q-r)%q)).natAbs)]
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    change (∑ r : Fin (q+1), _) = ∑ r : Fin (q+1), _
    refine sum_congr rfl fun r _ => ?_
    rfl

/-- LEAF Class EASY. The odd prefix path retraces itself on the second
half period, as used in the finite checks on Pomerance page 10. -/
theorem leaf_period_range_reflect_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (hq : 2 ≤ q) {k : ℕ} (hkq : k ≤ q) :
    ∑ m ∈ range k, χ (m:ZMod q) = ∑ m ∈ range (q+1-k), χ (m:ZMod q) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  have hne : χ ≠ 1 := by
    intro he; apply hodd; rw [he]; exact MulChar.one_apply isUnit_one.neg
  have hm : χ (-1) = -1 := by
    have h : χ (-1)*χ (-1)=1 := by rw [← map_mul]; simp
    exact (mul_self_eq_one_iff.mp h).resolve_left hodd
  have hf := LeanLab.HelfgottMajor.PVOddSmall1122.sum_range_zmod q (fun m => χ m)
  rw [MulChar.sum_eq_zero_of_ne_one hne] at hf
  have hflip := sum_Ico_reflect (fun m : ℕ => χ (m:ZMod q)) k (m:=q) (n:=q) (by omega)
  have he (m : ℕ) (h : m ∈ Ico k q) : χ ((q-m:ℕ):ZMod q) = -χ (m:ZMod q) := by
    rw [Nat.cast_sub (mem_Ico.mp h).2.le,ZMod.natCast_self,zero_sub,← neg_one_mul,
      map_mul,hm,neg_one_mul]
  rw [sum_congr rfl he,sum_neg_distrib,show q+1-q=1 by omega,
    sum_Ico_eq_sub _ hkq, sum_Ico_eq_sub _ (by omega : 1 ≤ q+1-k), hf] at hflip
  simpa [MulChar.map_zero χ] using hflip

/-- LEAF Class MEDIUM. The norm of any odd interval sum occurs on
an ordered interval in the first half period. Pomerance page 10,
finite checks following display 11. -/
theorem leaf_period_half_interval_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hodd : χ (-1) ≠ 1) (hq : 2 ≤ q) (M N : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ (q+1)/2 ∧
      ‖∑ m ∈ Icc M N, χ (m:ZMod q)‖ = ‖∑ m ∈ Ico a b, χ (m:ZMod q)‖ := by
  let F (k : ℕ) := ∑ m ∈ range k, χ (m:ZMod q)
  have hn : χ ≠ 1 := by
    intro he; apply hodd; rw [he]; exact MulChar.one_apply isUnit_one.neg
  have hred (j : ℕ) : ∃ k ≤ (q+1)/2, F j = F k := by
    let u := j%q
    have hu : u<q := Nat.mod_lt j (NeZero.pos q)
    have he : F j = F u := LeanLab.HelfgottMajor.PVOddSmall1122.init_mod χ hn j
    by_cases h : u ≤ (q+1)/2
    · exact ⟨u,h,he⟩
    · exact ⟨q+1-u,by omega,he.trans (leaf_period_range_reflect_822 χ hodd hq hu.le)⟩
  by_cases hMN : M ≤ N+1
  · obtain ⟨a,ha,hea⟩ := hred M
    obtain ⟨b,hb,heb⟩ := hred (N+1)
    have he : ∑ m ∈ Icc M N, χ (m:ZMod q) = F b-F a := by
      rw [← hea,← heb]
      change _ = (∑ m ∈ range (N+1), χ (m:ZMod q)) - ∑ m ∈ range M, χ (m:ZMod q)
      rw [← sum_Ico_eq_sub _ hMN,show Ico M (N+1) = Icc M N by ext; simp]
    rcases le_total a b with h | h
    · exact ⟨a,b,h,hb,by rw [he,sum_Ico_eq_sub _ h]⟩
    · exact ⟨b,a,h,ha,by rw [he,norm_sub_rev,sum_Ico_eq_sub _ h]⟩
  · exact ⟨0,0,le_rfl,Nat.zero_le _,by simp [Icc_eq_empty (by omega : ¬ M ≤ N)]⟩

/-- Accumulate the unit products of x with a through a+k-1 into residue buckets.
This computes the finite pair counts from Pomerance page 10. -/
def periodPairSweep822 (q a x : ℕ) (row : Vector ℕ q) : ℕ → Vector ℕ q
  | 0 => row
  | k+1 =>
    let v := periodPairSweep822 q a x row k
    let prod := x*(a+k)
    let i := prod%q
    if prod.Coprime q then v.setIfInBounds i (v[i]!+1) else v

/-- LEAF Class EASY. Each updated residue bucket counts exactly the new
ordered unit pairs in Pomerance's short interval check on page 10. -/
theorem leaf_period_pair_sweep_822 (q a x : ℕ) (row : Vector ℕ q) (k i : ℕ) (hi : i < q) :
    (periodPairSweep822 q a x row k)[i] = row[i] + ∑ j ∈ range k,
      if (x*(a+j)).Coprime q ∧ x*(a+j)%q = i then 1 else 0 := by
  induction k with
  | zero => simp [periodPairSweep822]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases h : (x*(a+k)).Coprime q
    · rw [periodPairSweep822,ite_eq_left h]
      by_cases he : x*(a+k)%q = i
      · simp [he,hi,ih,add_assoc]
        exact h
      · simp [he,ih]
    · rw [periodPairSweep822,ite_eq_right h,ih]
      simp only [h,false_and,ite_false,add_zero]

/-- Build one row of product counts for all residues at once. -/
def periodPairRow822 (q a width : ℕ) : ℕ → Vector ℕ q
  | 0 => Vector.replicate q 0
  | k+1 => periodPairSweep822 q a (a+k) (periodPairRow822 q a width k) width

/-- LEAF Class EASY. The row at full width holds the ordered pair counts
for the interval in the finite test of Pomerance page 10. -/
theorem leaf_period_pair_row_822 (q a b i : ℕ) (hi : i < q) :
    (periodPairRow822 q a (b-a) (b-a))[i] = periodPairCount822 q a b i := by
  have hr (k : ℕ) : (periodPairRow822 q a (b-a) k)[i] =
      ∑ x ∈ range k, ∑ y ∈ range (b-a),
        if ((a+x)*(a+y)).Coprime q ∧ (a+x)*(a+y)%q=i then 1 else 0 := by
    induction k with
    | zero => simp [periodPairRow822]
    | succ k ih =>
      rw [periodPairRow822,leaf_period_pair_sweep_822 _ _ _ _ _ _ hi,ih,sum_range_succ]
  rw [hr]
  unfold periodPairCount822
  simp_rw [sum_Ico_eq_sum_range]

/-- Evaluate the two signed contributions for every residue bucket.
Pomerance page 10, finite checks after display 11. -/
def periodPairMassFast822 (q a b : ℕ) : ℕ :=
  let row := periodPairRow822 q a (b-a) (b-a)
  ∑ i ∈ range q, ((row[i]! : ℤ)-row[(q-i)%q]!).natAbs

/-- LEAF Class EASY. The bucket calculation gives exactly the signed
pair mass in the finite checks of Pomerance page 10. -/
theorem leaf_period_pair_mass_fast_822 (q a b : ℕ) :
    periodPairMassFast822 q a b = periodPairMass822 q a b := by
  unfold periodPairMassFast822 periodPairMass822
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have h' := Nat.mod_lt (q-i) (by omega : 0 < q)
  simp [h,h',leaf_period_pair_row_822]

/-- LEAF Class EASY. Only units contribute to a character sum on
the short intervals checked on Pomerance page 10. -/
theorem leaf_period_unit_count_822 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ) : ‖∑ m ∈ Ico a b, χ (m:ZMod q)‖ ≤
      ((Ico a b).filter (fun m => m.Coprime q)).card := by
  calc
    _ ≤ ∑ m ∈ Ico a b, ‖χ (m:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ico a b, if m.Coprime q then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro m _
      by_cases h : m.Coprime q
      · rw [ite_eq_left h]; exact DirichletCharacter.norm_le_one _ _
      · rw [ite_eq_right h,MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp h),norm_zero]
    _ = _ := by simp

/-- LEAF Class EASY. Pomerance page 10, display 11, and the second
line of Helfgott page 36, display 4.20, give a strictly larger
right side than the sharpened auxiliary target. -/
theorem leaf_period_printed_gap_822 {q : ℕ} (hq : 0 < q) :
    sqrt q/π*(1/2*log q+log (log q)+17/10) <
      1/(2*π)*sqrt q*log q + 1/π*sqrt q*log (log q) + sqrt q := by
  have hs : 0 < sqrt (q:ℝ) := sqrt_pos.mpr (by exact_mod_cast hq)
  have h : (17:ℝ)/10 < π := by linarith [pi_gt_three]
  apply (mul_lt_mul_iff_of_pos_right pi_pos).mp
  field_simp
  linarith only [h]

/-- Squared thresholds in the three finite checks following display 11
on Pomerance page 10. -/
def periodShortSquare822 (q : ℕ) : ℕ :=
  if q ≤ 12 then q else if q ≤ 28 then 36 else 100

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
/-- LEAF Class EASY. Integer verification of the finite interval checks
reported on Pomerance page 10. Each case uses the unit count or the
signed second moment. -/
theorem leaf_period_short_certificate_822 (q a : ℕ) (hq : 2 ≤ q) (h44 : q ≤ 44)
    (ha : a ≤ (q+1)/2) :
    (List.range ((q+1)/2+1)).all (fun b =>
      decide (((Ico a b).filter (fun m => m.Coprime q)).card^2 < periodShortSquare822 q) ||
      decide (periodPairMassFast822 q a b < 2*periodShortSquare822 q)) = true := by
  interval_cases q <;> norm_num at ha <;> interval_cases a <;> decide +kernel

end LeanLab.HelfgottMajor.PolyaVinogradov123
