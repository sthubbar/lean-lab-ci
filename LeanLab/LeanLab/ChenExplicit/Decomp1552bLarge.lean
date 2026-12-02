/-
AI wrote the Lean code. CODEX task760.
Yamada, Explicit Chen's theorem, pages 23, 24 and 28.
The large conductor bound for unequal lengths.
-/
import LeanLab.ChenExplicit.Decomp1552bDiagonal

open Finset Real
open scoped Classical
open LeanLab.PNTPort.LargeSieve

noncomputable section
namespace LeanLab.ChenExplicit.D1552
open Decomp324

/-- Partial summation with a linear as well as a quadratic contribution.
Only the linear contribution in Yamada page 24 eq 103 carries a
logarithmic loss. -/
theorem reciprocal_weight_of_linear_quadratic_prefix (R Q : ℕ) (hR : 0<R) (hRQ : R≤Q)
    (a : ℕ → ℝ) (C G H : ℝ) (hG : 0≤G) (hH : 0≤H)
    (hprefix : ∀ k, R≤k → k≤Q → ∑ r ∈ Icc R k, a r ≤ C+G*k+H*(k:ℝ)^2) :
    ∑ r ∈ Icc R Q, a r/r ≤ C/R + G*(2+log Q) + 2*H*Q := by
  classical
  have hRp : (0:ℝ)<R := by exact_mod_cast hR
  have hQp : 0<Q := hR.trans_le hRQ
  have haux (k : ℕ) (hk : R≤k) (hkq : k≤Q) :
      ∑ r ∈ Icc R k, (a r-G) ≤ (C+G*R)+H*(k:ℝ)^2 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    nlinarith only [hprefix k hk hkq,hG]
  have hh := reciprocal_weight_of_quadratic_prefix R Q hR hRQ (fun r => a r-G)
    (C+G*R) H hH haux
  simp_rw [sub_div] at hh
  rw [sum_sub_distrib] at hh
  have hrec : ∑ r ∈ Icc R Q, 1/(r:ℝ) ≤ 1+log Q := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hR le_rfl)
      (fun r _ _ => by positivity)) ?_
    have hh := harmonic_le_one_add_log Q
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using hh
  have hGsum : ∑ r ∈ Icc R Q, G/r ≤ G*(1+log Q) := by
    simpa only [mul_sum,← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hrec hG
  rw [add_div,mul_div_cancel_right₀ _ hRp.ne'] at hh
  linarith only [hh,hGsum]

/-- The linear cross term of the primitive large sieve is retained
explicitly for separate integer and prime lengths in Yamada eq 103. -/
theorem cofactor_prefix_of_lengths (s Q : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hX : 0≤X) (hY : 0≤Y) :
    let A := sqrt X * sqrt Y
    ∑ i ∈ primIdx Q, ((i.1+1 : ℕ):ℝ)/(i.1+1).totient *
      ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right (i.1+1) s) i.2) c X Y Z‖ ≤
      X*Y + 2*A*(sqrt X+sqrt Y)*Q + 4*A*(Q:ℝ)^2 := by
  classical
  obtain rfl | hQ := Nat.eq_zero_or_pos Q
  · simp [primIdx]; positivity
  let M (u : ℝ) := ⌈u⌉₊-1
  let J (u : ℝ) := Ioc (0:ℤ) (0+M u)
  let a := fun n : ℤ => if n.toNat.Coprime s then (c n.toNat : ℂ) else 0
  let b := fun n : ℤ => if n.toNat∈primesIco Z Y ∧ n.toNat.Coprime s then (1:ℂ) else 0
  have hM (u : ℝ) (hu : 0≤u) : ((M u):ℝ) ≤ u := by
    dsimp only [M]
    rcases Nat.eq_zero_or_pos ⌈u⌉₊ with h | h
    · simpa [h] using hu
    · rw [Nat.cast_sub h]; push_cast; linarith [Nat.ceil_lt_add_one hu]
  have henergy (g : ℤ → ℂ) (u : ℝ) (hu : 0≤u) (hg : ∀ n, ‖g n‖≤1) :
      ((M u:ℝ)+2*(Q:ℝ)^2)*∑ n ∈ J u, ‖g n‖^2 ≤ ((sqrt u+2*Q)*sqrt u)^2 := by
    have hb : (∑ n ∈ J u, ‖g n‖^2) ≤ u := by
      refine le_trans ?_ (hM u hu)
      have hh := sum_le_sum (s := J u) fun n _ => pow_le_one₀ (norm_nonneg (g n)) (hg n) (n := 2)
      simpa [J,Int.card_Ioc] using hh
    have hfirst : (M u:ℝ)+2*(Q:ℝ)^2 ≤ (sqrt u+2*Q)^2 := by
      have hh := hM u hu
      nlinarith only [hh,sq_sqrt hu,mul_nonneg (sqrt_nonneg u) (Nat.cast_nonneg Q),sq_nonneg (Q:ℝ)]
    rw [mul_pow,sq_sqrt hu]
    exact mul_le_mul hfirst hb (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have ha := henergy a X hX (fun n => by
    dsimp only [a]; split_ifs
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using hc _
    · norm_num)
  have hb := henergy b Y hY (fun n => by dsimp only [b]; split_ifs <;> norm_num)
  have hh := bilinear_large_sieve hQ a b 0 0 (M X) (M Y)
  let W := ∑ i ∈ primIdx Q, ((i.1+1:ℕ):ℝ)/(i.1+1).totient *
      ‖∑ m ∈ J X, ∑ n ∈ J Y, a m*b n*i.2 ((m*n:ℤ):ZMod (i.1+1))‖
  change W^2 ≤ ((M X+2*(Q:ℝ)^2)*_)*((M Y+2*(Q:ℝ)^2)*_) at hh
  have hsq := hh.trans (mul_le_mul ha hb (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
    (sq_nonneg _))
  simp_rw [productCharSum_cofactor_integer_of_lengths]
  change W ≤ _
  calc
    _ ≤ ((sqrt X+2*Q)*sqrt X)*((sqrt Y+2*Q)*sqrt Y) := by
      have hnn : 0≤((sqrt X+2*Q)*sqrt X)*((sqrt Y+2*Q)*sqrt Y) := by positivity
      rw [← mul_pow] at hsq
      nlinarith only [hsq,hnn]
    _ = _ := by
      have hx := sq_sqrt hX
      have hy := sq_sqrt hY
      ring_nf
      simp only [hx,hy]

/-- Yamada page 24, eqs 103 and 104. The lower conductor affects only the constant prefix term. -/
theorem large_sector_envelope_at (cut : ℝ) (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 1 ≤ cut)
    (hD : 1 ≤ sqrt (X*Y)/log Y^10) :
    let A := sqrt X*sqrt Y
    let D := sqrt (X*Y)/log Y^10
    conductorSectorAt cut false q₁ c X Y Z ≤ 
      2*(1+log D)*(X*Y/cut + 2*A*(sqrt X+sqrt Y)*(2+log D) + 8*A*D) := by
  classical
  let A := sqrt X*sqrt Y
  let D := sqrt (X*Y)/log Y^10
  let G := 2*A*(sqrt X+sqrt Y)
  let L := cut
  let Q := ⌊D⌋₊
  let R := ⌈L⌉₊
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have hR : 0<R := Nat.one_le_ceil_iff.mpr hLpos
  have hQ : (Q:ℝ) ≤ D := Nat.floor_le (zero_le_one.trans hD)
  have hQpos : 1 ≤ Q := (Nat.one_le_floor_iff D).mpr hD
  have hlg := log_le_log (by exact_mod_cast hQpos : (0:ℝ)<Q) hQ
  have hDlog : 0 ≤ log D := log_nonneg hD
  have hA : 0 ≤ A := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let V (r s : ℕ) := ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    ‖productCharSum (DirichletCharacter.changeLevel (dvd_mul_right r s) ψ) c X Y Z‖
  let B := X*Y/L + G*(2+log D) + 8*A*D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsingle (s : ℕ) : (∑ r ∈ Icc R Q, 1/(r.totient:ℝ)*V r s) ≤ B := by
    by_cases hRQ : R ≤ Q
    case neg => simpa [Icc_eq_empty (show ¬R ≤ Q from hRQ)] using hB
    let a (r : ℕ) := (r:ℝ)/r.totient*V r s
    have ha (r : ℕ) : 0 ≤ a r := by dsimp [a,V]; positivity
    have hprefix (k : ℕ) (_hk : R ≤ k) (_hkQ : k ≤ Q) :
        ∑ r ∈ Icc R k, a r ≤ X*Y+G*k+(4*A)*(k:ℝ)^2 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hR le_rfl) (fun r _ _ => ha r)) ?_
      have h := cofactor_prefix_of_lengths s k c X Y Z hc hX hY
      rw [primIdx,sum_sigma] at h
      have hs : Icc 1 k=Ico 1 (k+1) := by ext r; simp only [mem_Ico,mem_Icc]; omega
      rw [hs,sum_Ico_eq_sum_range]
      simpa only [a,V,G,A,Nat.add_sub_cancel,Nat.add_comm 1,mul_sum,Nat.cast_add,Nat.cast_one] using h
    have hh := reciprocal_weight_of_linear_quadratic_prefix R Q hR hRQ a (X*Y) G (4*A) hG
      (by positivity) hprefix
    have heq (r : ℕ) (hr : r ∈ Icc R Q) : a r/r=1/(r.totient:ℝ)*V r s := by
      have hpos : (0:ℝ)<r := by exact_mod_cast hR.trans_le (mem_Icc.mp hr).1
      dsimp [a]; field_simp
    rw [sum_congr rfl heq] at hh
    refine hh.trans ?_
    have hfirst := div_le_div_of_nonneg_left (mul_nonneg hX hY) hLpos (Nat.le_ceil L)
    have hsecond := mul_le_mul_of_nonneg_left (add_le_add (le_rfl (a := (2:ℝ))) hlg) hG
    have hthird := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 8*A)
    dsimp only [B]
    calc
      _ = X*Y/R + G*(2+log Q) + (8*A)*Q := by ring
      _ ≤ _ := add_le_add (add_le_add hfirst hsecond) hthird
  have hsum := (sum_inv_totient_le_two_log Q hQpos).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_rfl (a := (1:ℝ))) hlg) (by norm_num : (0:ℝ) ≤ 2))
  refine (large_sector_le_cofactor_box_at cut q₁ c X Y Z).trans ?_
  change (∑ s ∈ Icc 1 Q, (1/(s.totient:ℝ))*∑ r ∈ Icc R Q, 1/(r.totient:ℝ)*V r s) ≤ 2*(1+log D)*B
  calc
    _ ≤ ∑ s ∈ Icc 1 Q, 1/(s.totient:ℝ)*B :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsingle s) (by positivity)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hB

/-- An unconditional bound for the actual large sector with separate
lengths. In Yamada eqs 103 and 104 the cross term incurs one extra
logarithm, the other two terms do not. -/
theorem large_sector_explicit_envelope (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 1 ≤ log Y^10)
    (hD : 1 ≤ sqrt (X*Y)/log Y^10) :
    let A := sqrt X*sqrt Y
    let D := sqrt (X*Y)/log Y^10
    sectorMass false q₁ c X Y Z ≤ 
      2*(1+log D)*(X*Y/log Y^10 + 2*A*(sqrt X+sqrt Y)*(2+log D) + 8*A*D) := by
  exact large_sector_envelope_at (log Y^10) q₁ c X Y Z hc hX hY hL hD

/-- Every geometric block used in Yamada page 28 eq 123 meets the
stronger lower bound on X for the large conductor proof. -/
theorem eq123_block_sizes (N : ℕ) (hN : exp (exp 36) < N) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1/100) (j : ℕ) (hj : j < Jblk N ε) :
    let Z := wj N ε j
    let Y := Yj N ε j
    let X := (N:ℝ)/Z
    log Y^22 < X ∧ X*Y ≤ (1+ε)*N ∧ X*Y < 2*N ∧ z8 N < Y ∧ z8 N ≤ Z ∧ Z < Y := by
  let X := (N : ℝ) / wj N ε j
  let Y := Yj N ε j
  let Z := wj N ε j
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hL : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have h36 : (100000 : ℝ) < exp 36 := by
    have h := pow_div_factorial_le_exp 36 (by norm_num : (0 : ℝ) ≤ 36) 5
    norm_num at h
    linarith
  have hLp : 0 < log N := by linarith
  have hzpos : 0 < z8 N := rpow_pos_of_pos hNp _
  have hypos : 0 < y3 N := rpow_pos_of_pos hNp _
  have hb : 1 < 1 + ε := by linarith
  have hwpos : 0 < Z := mul_pos hzpos (pow_pos (by linarith) _)
  have hzw : z8 N ≤ Z := by
    unfold Z wj
    exact le_mul_of_one_le_right hzpos.le (one_le_pow₀ hb.le)
  have hwlog : log Z = log N / 8 + j * log (1 + ε) := by
    change log (wj N ε j) = _
    rw [wj, log_mul hzpos.ne' (pow_pos (by linarith : 0 < 1 + ε) _).ne', log_pow, log_rpow hNp]
    ring
  have hwy : Z < y3 N := by
    apply (log_lt_log_iff hwpos hypos).mp
    have h := (lt_div_iff₀ (log_pos hb)).mp (Nat.lt_ceil.mp hj)
    rw [log_div hypos.ne' hzpos.ne', log_rpow hNp, log_rpow hNp] at h
    rw [hwlog, log_rpow hNp]
    linarith
  have hwY : Z ≤ Y := le_min hwy.le (by dsimp [Z]; nlinarith)
  have hYy : Y ≤ y3 N := min_le_left _ _
  have hYw : Y ≤ (1 + ε) * Z := min_le_right _ _
  have hYpos : 0 < Y := hwpos.trans_le hwY
  have hYlog : 0 < log Y := by
    have hlogz : 0 < log (z8 N) := by rw [log_rpow hNp]; positivity
    exact hlogz.trans_le (log_le_log hzpos (hzw.trans hwY))
  have hYlogL : log Y ≤ log N := by
    have h := log_le_log hYpos hYy
    rw [log_rpow hNp] at h
    linarith
  have hr := log_div_self_antitoneOn
    (show exp 36 ∈ Set.Ici (exp 1) by simp only [Set.mem_Ici]; exact exp_le_exp.mpr (by norm_num))
    (show log (N : ℝ) ∈ Set.Ici (exp 1) by
      simp only [Set.mem_Ici]; exact (exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 36)).trans hL.le)
    hL.le
  simp only [log_exp] at hr
  have hratio : 36 / exp 36 < (1 / 1000 : ℝ) := by apply (div_lt_iff₀ (exp_pos _)).2; linarith
  have hloglog : log (log N) < log N / 1000 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_lt_iff₀ hLp).mp (hr.trans_lt hratio)
  have hXpos : 0 < X := div_pos hNp hwpos
  have hXlarge : log Y ^ 22 < X := by
    apply (log_lt_log_iff (pow_pos hYlog _) hXpos).mp
    rw [log_pow]
    have hll := (log_le_log hYlog hYlogL).trans_lt hloglog
    have hwly := log_lt_log hwpos hwy
    rw [log_rpow hNp] at hwly
    change 22 * log (log Y) < log ((N : ℝ) / Z)
    rw [log_div hNp.ne' hwpos.ne']
    linarith
  have hprod : X*Z=N := by dsimp only [X]; exact div_mul_cancel₀ _ hwpos.ne'
  have hupper : X*Y ≤ (1+ε)*N := by
    have hh := mul_le_mul_of_nonneg_left hYw hXpos.le
    rw [← hprod]; nlinarith only [hh]
  have hstrict : Z<Y := lt_min hwy (by nlinarith only [mul_pos hε hwpos])
  exact ⟨hXlarge,hupper,by nlinarith [mul_pos (show 0<1-ε by linarith) hNp],
    hzw.trans_lt hstrict,hzw,hstrict⟩

/-- Yamada pages 23 and 24. The large conductor budget also holds from half the tenth log power. -/
theorem large_conductor_sector_at_cutoff (cut : ℝ) (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hcut : log Y^10/2 ≤ cut) (hX : log Y^22 ≤ X) (hXY : X*Y < 2*N) (hY : z8 N < Y) :
    conductorSectorAt cut false q₁ c X Y Z ≤ 2*exp (-145)*X*Y/log Y^4 := by
  classical
  let t := log Y
  let L := t^10
  let A := sqrt X*sqrt Y
  let D := sqrt (X*Y)/L
  have hNp : (0:ℝ)<N := (exp_pos _).trans hN
  have hYp : 0<Y := (rpow_pos_of_pos hNp _).trans hY
  have hlN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hl : log N/8 < t := by
    have hh := log_lt_log (rpow_pos_of_pos hNp _) hY
    rw [log_rpow hNp] at hh
    dsimp [t]; linarith
  have ht : exp 31 ≤ t := by
    have he : (8:ℝ)<exp 5 := by
      have hh := pow_div_factorial_le_exp 5 (by norm_num : (0:ℝ) ≤ 5) 2
      norm_num at hh; linarith
    have hh := mul_lt_mul_of_pos_left he (exp_pos (31:ℝ))
    rw [← exp_add] at hh
    norm_num at hh; linarith
  have ht1 : 1<t := (one_lt_exp_iff.mpr (by norm_num)).trans_le ht
  have ht0 : 0<t := zero_lt_one.trans ht1
  have hL : 1 ≤ L := one_le_pow₀ ht1.le
  have hX10 : t^10<X := (pow_lt_pow_right₀ ht1 (by decide : 10<22)).trans_le hX
  have hXp : 0<X := (pow_pos ht0 _).trans hX10
  have hD : 1 ≤ D := (Small1552b.sector_arith N hN X Y hX10 hXY hY).1
  have hlog : log D ≤ 5*t := by
    have hd := div_le_self (sqrt_nonneg (X*Y)) hL
    have hh := log_le_log (zero_lt_one.trans_le hD) hd
    rw [log_sqrt (mul_nonneg hXp.le hYp.le)] at hh
    have hh' := log_le_log (mul_pos hXp hYp) hXY.le
    rw [log_mul (by norm_num) hNp.ne'] at hh'
    linarith [Real.log_two_lt_d9]
  have htbig : (2000:ℝ) ≤ t := by
    have hh := pow_div_factorial_le_exp 31 (by norm_num : (0:ℝ) ≤ 31) 3
    norm_num at hh; linarith
  have hY22 : t^22 ≤ Y := by
    have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos ht0)
    rw [log_sqrt ht0.le] at hh
    have h44 : 44 ≤ sqrt t := le_sqrt_of_sq_le (show (44:ℝ)^2 ≤ t by linarith)
    have hlt : 22*log t ≤ t := by
      nlinarith only [hh,mul_le_mul_of_nonneg_right h44 (sqrt_nonneg t),sq_sqrt ht0.le]
    have he := exp_le_exp.mpr hlt
    rw [show (22:ℝ)=(22:ℕ) by norm_num,exp_nat_mul,exp_log ht0,exp_log hYp] at he
    exact he
  have hsX : t^11 ≤ sqrt X := le_sqrt_of_sq_le (calc (t^11)^2=t^22 := by ring
    _ ≤ X := hX)
  have hsY : t^11 ≤ sqrt Y := le_sqrt_of_sq_le (calc (t^11)^2=t^22 := by ring
    _ ≤ Y := hY22)
  have hcross : 2*A*(sqrt X+sqrt Y) ≤ 4*X*Y/t^11 := by
    apply (le_div_iff₀ (pow_pos ht0 11)).mpr
    have hx := (mul_le_mul_of_nonneg_left hsX (sqrt_nonneg X)).trans_eq (mul_self_sqrt hXp.le)
    have hy := (mul_le_mul_of_nonneg_left hsY (sqrt_nonneg Y)).trans_eq (mul_self_sqrt hYp.le)
    have heq : 2*A*(sqrt X+sqrt Y)*t^11 = 2*((sqrt X*t^11)*Y+(sqrt Y*t^11)*X) := by
      dsimp only [A]; ring_nf; rw [sq_sqrt hXp.le,sq_sqrt hYp.le]; ring
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_right hx hYp.le,mul_le_mul_of_nonneg_right hy hXp.le]
  have hAD : A*D = X*Y/L := by
    dsimp only [A,D]; rw [sqrt_mul hXp.le]
    rw [← mul_div_assoc, ← sq, mul_pow,sq_sqrt hXp.le,sq_sqrt hYp.le]
  have hD0 := log_nonneg hD
  have hlog2 : 2+log D ≤ 7*t := by linarith
  have hcrosst := mul_le_mul hcross hlog2 (by linarith : 0 ≤ 2+log D) (by positivity)
  have hfirst := div_le_div_of_nonneg_left (mul_nonneg hXp.le hYp.le)
    (by positivity : 0 < L/2) hcut
  have hinside : X*Y/cut+2*A*(sqrt X+sqrt Y)*(2+log D)+8*A*D ≤ 38*X*Y/t^10 := by
    rw [mul_assoc 8,hAD]
    refine (add_le_add (add_le_add hfirst hcrosst) le_rfl).trans_eq ?_
    dsimp only [L]; field_simp <;> ring
  have hhalf : 1 ≤ L/2 := by
    have htwo : 2 ≤ t := by linarith
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo 10
    dsimp only [L]; norm_num at hh; linarith
  have hcutpos : 0 < cut := zero_lt_one.trans_le (hhalf.trans hcut)
  have he := large_sector_envelope_at cut q₁ c X Y Z hc hXp.le hYp.le (hhalf.trans hcut) hD
  have hfac : 2*(1+log D) ≤ 12*t := by linarith
  have hcoef : (456:ℝ) ≤ 2*exp (-145)*t^5 := by
    calc
      456 ≤ 2*exp 10 := by
        have hh := pow_div_factorial_le_exp 10 (by norm_num : (0:ℝ) ≤ 10) 4
        norm_num at hh; linarith
      _ = 2*exp (-145)*exp 31^5 := by rw [← exp_nat_mul,mul_assoc,← exp_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ht 5) (by positivity)
  refine he.trans ?_
  calc
    _ ≤ (12*t)*(38*X*Y/t^10) := mul_le_mul hfac hinside (by positivity) (by positivity)
    _ ≤ _ := by
      change (12*t)*(38*X*Y/t^10) ≤ 2*exp (-145)*X*Y/t^4
      field_simp; linarith only [hcoef]

/-- The full large conductor allocation in Yamada eq 99 holds whenever
the integer length is at least the twenty second power of log Y.
This includes the bilinear rectangles used in eq 123. -/
theorem large_conductor_sector_of_log_pow (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y^22 ≤ X) (hXY : X*Y < 2*N) (hY : z8 N < Y) :
    sectorMass false q₁ c X Y Z ≤ 2*exp (-145)*X*Y/log Y^4 := by
  exact large_conductor_sector_at_cutoff (log Y^10) N q₁ hN c X Y Z hc
    (by linarith only [show 0 ≤ log Y^10 by positivity]) hX hXY hY

/-- Yamada page 22, eq 99, for long integer sums under the aggregate prime estimate. -/
theorem lemma72_of_aggregate_in_long_range (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (res : ℕ → ℕ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hres : ∀ d, 0 < d → Nat.Coprime (res d) d)
    (hX : log Y ^ 22 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < log Y ^ 10 → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco Z Y, ψ (p : ZMod r)‖ ≤ Y / (1000 * log Y ^ 10)) :
    Lemma72At q₁ c res X Y Z := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have ht : 1 ≤ log Y := by
    have hn := log_lt_log (exp_pos _) hN
    have hy := log_lt_log (rpow_pos_of_pos hNp _) hY
    rw [log_exp] at hn
    rw [log_rpow hNp] at hy
    linarith [add_one_le_exp (36:ℝ)]
  have hX10 := (pow_le_pow_right₀ ht (by decide : 10 ≤ 22)).trans_lt hX
  exact (discrepancy_le_sectors q₁ c res X Y Z hres).trans
    ((add_le_add (small_sector_of_interval_aggregate N q₁ hN c X Y Z hc hX10 hXY hY hprime)
      (large_conductor_sector_of_log_pow N q₁ hN c X Y Z hc hX.le hXY hY)).trans
      (sector_budget X Y ((by positivity : 0 ≤ log Y ^ 22).trans hX.le)
        ((rpow_pos_of_pos hNp _).trans hY).le))


/-- The finite transfer in Yamada page 28, eq 123, uses only the discrepancy on this block. -/
theorem eq123_of_block_discrepancy (N q₁ : ℕ) (hN : exp (exp 36) < N) (hq : Adm N q₁)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (j : ℕ) (hj : j < Jblk N ε)
    (hblock : ∀ (c : ℕ → ℝ) (res : ℕ → ℕ), (∀ n, |c n| ≤ 1) →
      (∀ d, 0 < d → Nat.Coprime (res d) d) →
      Lemma72At q₁ c res ((N:ℝ)/wj N ε j) (Yj N ε j) (wj N ε j)) :
    ∑ d ∈ Dset N q₁, |r1 N ε j d| ≤ exp (-144) * (1 + ε) * N / log (Yj N ε j) ^ 4 := by
  let C := fun n : ℕ => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y3 N ≤ r ∧ r ≤ s ∧ n = r * s ∧ Nat.Coprime n N
  let c : ℕ → ℝ := fun n => if C n then 1 else 0
  let res := fun d => if Nat.Coprime N d then N else 1
  let X := (N : ℝ) / wj N ε j
  let Y := Yj N ε j
  let Z := wj N ε j
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN

  obtain ⟨_, hxy, _, hYz, hzw, hwY⟩ := eq123_block_sizes N hN ε hε hε1 j hj
  have hwpos : 0 < Z := (rpow_pos_of_pos hNp _).trans_le hzw
  have hXpos : 0 < X := div_pos hNp hwpos
  have hYlog : 0 < log Y := by
    have hz := log_lt_log (rpow_pos_of_pos hNp _) hYz
    rw [log_rpow hNp] at hz
    have hn := log_lt_log (exp_pos _) hN
    rw [log_exp] at hn
    change 0 < log (Yj N ε j)
    linarith [exp_pos (36:ℝ)]
  have hYlogL : log Y ≤ log N := by
    have h := log_le_log ((rpow_pos_of_pos hNp _).trans hYz)
      (min_le_left (y3 N) ((1+ε)*wj N ε j))
    change log (Yj N ε j) ≤ log N
    change log (Yj N ε j) ≤ log (y3 N) at h
    rw [log_rpow hNp] at h
    have hn := log_lt_log (exp_pos _) hN
    rw [log_exp] at hn
    linarith [exp_pos (36:ℝ)]
  have hXYlo : (N : ℝ) ≤ X * Y := by
    have hxZ : X * Z = N := div_mul_cancel₀ _ hwpos.ne'
    exact hxZ.ge.trans (mul_le_mul_of_nonneg_left hwY.le hXpos.le)
  have hbound := hblock c res
    (by intro n; dsimp [c]; split_ifs <;> norm_num)
    (by intro d hd; dsimp [res]; split_ifs with h; exact h; exact Nat.coprime_one_left d)
  have hdprops (d : ℕ) (hd : d ∈ Dset N q₁) :
      0 < d ∧ ¬ q₁ ∣ d ∧ Nat.Coprime N d ∧ res d = N := by
    obtain ⟨hdD, hdP⟩ := mem_filter.mp hd
    have hdp : 0 < d := Nat.pos_of_ne_zero hdP.1.ne_zero
    have hnd : Nat.Coprime N d := by
      apply Nat.coprime_of_dvd'
      intro p hp hpN hpd
      exact False.elim ((hdP.2 p hp hpd).2.1 hpN)
    refine ⟨hdp, ?_, hnd, by change (if Nat.Coprime N d then N else 1) = N; exact ite_eq_left hnd⟩
    intro hqd
    rcases hq with hq0 | ⟨hqp, hqbound⟩
    · subst q₁; simp only [zero_dvd_iff] at hqd; omega
    · exact (hdP.2 q₁ hqp hqd).2.2 rfl
  have hDupper : Dsv N ≤ sqrt (X * Y) / log Y ^ 10 := by
    unfold Dsv
    gcongr
  have hdsub : Dset N q₁ ⊆ (range ⌈sqrt (X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d) := by
    intro d hd
    have hp := hdprops d hd
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_), hp.1, hp.2.1⟩
    exact (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)).trans_le hDupper
  have hcnt (g : ℕ → ℝ) := sum_Bj_bilinear N hN ε hε hε1 j hj g
  have hdiv (d : ℕ) : cntDiv N ε j d = ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
      if n * p ≡ N [MOD d] then c n else 0 := by
    letI : DecidableEq ℤ := Classical.decEq ℤ
    calc
      _ = ∑ m ∈ Bj N ε j, if (d : ℤ) ∣ (N : ℤ) - (m : ℤ) then (1 : ℝ) else 0 := by
        unfold cntDiv
        simp only [Finset.bind_def, Finset.pure_def, Finset.sup_eq_biUnion,
          Finset.biUnion_singleton, Finset.filter_image,
          sum_boole]
        exact congrArg (Nat.cast : ℕ → ℝ) (Finset.card_image_of_injective _ (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)))
      _ = _ := (hcnt (fun m => if (d : ℤ) ∣ (N : ℤ) - (m : ℤ) then 1 else 0)).trans (by
        apply sum_congr rfl
        intro n hn
        apply sum_congr rfl
        intro p hp
        change (if C n then (if (d : ℤ) ∣ (N : ℤ) - (n*p : ℕ) then 1 else 0) else 0) = _
        dsimp only [c]
        simp only [← Nat.modEq_iff_dvd]
        split_ifs <;> rfl)
  have hcop (d : ℕ) : cntCop N ε j d = ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
      if Nat.Coprime (n * p) d then c n else 0 := by
    calc
      _ = ∑ m ∈ Bj N ε j, if Nat.Coprime m d then (1 : ℝ) else 0 := by simp only [sum_boole]; rfl
      _ = _ := (hcnt (fun m => if Nat.Coprime m d then 1 else 0)).trans (by
        apply sum_congr rfl
        intro n hn
        apply sum_congr rfl
        intro p hp
        change (if C n then (if Nat.Coprime (n*p) d then 1 else 0) else 0) = _
        dsimp only [c]
        split_ifs <;> rfl)
  unfold Lemma72At at hbound
  calc
    _ ≤ ∑ d ∈ (range ⌈sqrt (X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
        |∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y, (if n*p ≡ res d [MOD d] then c n else 0) -
          (1 / (d.totient : ℝ)) * ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
            (if Nat.Coprime (n*p) d then c n else 0)| := by
      apply (sum_le_sum fun d hd => le_of_eq ?_).trans
        (sum_le_sum_of_subset_of_nonneg hdsub (by intros; positivity))
      rw [(hdprops d hd).2.2.2, r1, hdiv, hcop]
      congr 1
      ring
    _ ≤ exp (-144) * X * Y / log Y ^ 4 := hbound
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hxy (exp_pos (-144)).le

/-- Yamada page 28, eq 123 with the block logarithm, from one local prime estimate. -/
theorem eq123_of_aggregate (N q₁ : ℕ) (hN : exp (exp 36) < N) (hq : Adm N q₁)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (j : ℕ) (hj : j < Jblk N ε)
    (hprime : ∀ (r : ℕ) [NeZero r], 2 ≤ r → (r : ℝ) < log (Yj N ε j) ^ 10 → ¬ q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ primesIco (wj N ε j) (Yj N ε j), ψ (p : ZMod r)‖ ≤
          Yj N ε j / (1000 * log (Yj N ε j) ^ 10)) :
    ∑ d ∈ Dset N q₁, |r1 N ε j d| ≤ exp (-144) * (1 + ε) * N / log (Yj N ε j) ^ 4 := by
  obtain ⟨hX,_,hXY,hY,_,_⟩ := eq123_block_sizes N hN ε hε hε1 j hj
  exact eq123_of_block_discrepancy N q₁ hN hq ε hε hε1 j hj (fun c res hc hr =>
    lemma72_of_aggregate_in_long_range N q₁ hN c res _ _ _ hc hr hX hXY hY hprime)

/-- Yamada page 28, eq 123. Half the upper cutoff fits the lower endpoint on every block. -/
theorem half_cutoff_le_at_nearby_endpoint (Y Z : ℝ) (hZ : 20 ≤ log Z) (hZpos : 0 < Z)
    (hYZ : Y ≤ 2*Z) (hY : Z ≤ Y) : log Y ^ 10 / 2 ≤ log Z ^ 10 := by
  have hlog := log_le_log (hZpos.trans_le hY) hYZ
  rw [log_mul (by norm_num) hZpos.ne'] at hlog
  have hy : log Y ≤ (21/20)*log Z := by linarith [Real.log_two_lt_d9]
  have hz0 : 0 ≤ log Z := by linarith
  have hy0 : 0 ≤ log Y := hz0.trans (log_le_log hZpos hY)
  have h := pow_le_pow_left₀ hy0 hy 10
  rw [mul_pow] at h
  have hfac := mul_le_mul_of_nonneg_right (by norm_num : (21/20:ℝ)^10 ≤ 2) (pow_nonneg hz0 10)
  linarith

/-- Yamada pages 22 to 24. Use each closed prefix estimate only in its own conductor range. -/
theorem lemma72_of_local_prefix_bounds (N q₁ : ℕ) (hN : exp (exp 36) < N)
    (c : ℕ → ℝ) (res : ℕ → ℕ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hres : ∀ d, 0 < d → Nat.Coprime (res d) d)
    (hX : log Y ^ 22 < X) (hXY : X * Y < 2 * N) (hY : z8 N < Y)
    (hZ : z8 N ≤ Z) (hZY : Z ≤ Y) (hnear : Y ≤ 2*Z)
    (hprime : ∀ x ∈ ({Z,Y} : Finset ℝ), ∀ (r : ℕ) [NeZero r],
      2 ≤ r → (r:ℝ) ≤ log x ^ 10 → ¬q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ (p : ZMod r)‖ ≤ (1/10000:ℝ)*x/log x^10) :
    Lemma72At q₁ c res X Y Z := by
  classical
  let cut := log Y^10/2
  have hNp : (0:ℝ)<N := (exp_pos _).trans hN
  have hzpos : 0<Z := (rpow_pos_of_pos hNp _).trans_le hZ
  have hypos := hzpos.trans_le hZY
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hzlower := log_le_log (rpow_pos_of_pos hNp _) hZ
  rw [log_rpow hNp] at hzlower
  have he : (8:ℝ)<exp 3 := by
    have hh := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0:ℝ) ≤ 2) (by decide : 3 ≠ 0)
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have hh := mul_lt_mul_of_pos_left he (exp_pos (33:ℝ))
  rw [← exp_add] at hh
  norm_num at hh
  have hz33 : exp 33 ≤ log Z := by linarith
  have hy33 := hz33.trans (log_le_log hzpos hZY)
  have hz20 : 20 ≤ log Z := by linarith [add_one_le_exp (33:ℝ)]
  have hz10 : exp 10 ≤ Z := (exp_le_exp.mpr (by linarith : 10 ≤ log Z)).trans_eq (exp_log hzpos)
  have hcutZ := half_cutoff_le_at_nearby_endpoint Y Z hz20 hzpos hnear hZY
  have hcut0 : 0 ≤ cut := by dsimp [cut]; positivity
  have hcutL : cut ≤ log Y^10 := by dsimp [cut]; linarith only [show 0 ≤ log Y^10 by positivity]
  have hX10 := (pow_le_pow_right₀ (by linarith [add_one_le_exp (33:ℝ)] : 1 ≤ log Y)
    (by decide : 10 ≤ 22)).trans_lt hX
  have hsmall := small_sector_budget_at cut hcut0 N q₁ hN c X Y Z hc hX10 hXY hY hcutL (by
    intro r _ hr hrC hrq
    have hrY := hrC.le.trans hcutL
    have hrZ := hrC.le.trans hcutZ
    exact eq101_interval_of_prefix_bounds _ Z Y hz10 hZY hy33 hrY
      (hprime Y (by simp) r hr hrY hrq) (hprime Z (by simp) r hr hrZ hrq))
  exact (discrepancy_le_sectors_at cut q₁ c res X Y Z hres).trans
    ((add_le_add hsmall (large_conductor_sector_at_cutoff cut N q₁ hN c X Y Z hc le_rfl hX.le hXY hY)).trans
      (sector_budget X Y ((by positivity : 0 ≤ log Y^22).trans hX.le) hypos.le))

/-- Yamada page 28, eq 123 with the local logarithm, from two endpoint estimates at their own cutoffs. -/
theorem eq123_of_local_prefix_bounds (N q₁ : ℕ) (hN : exp (exp 36) < N) (hq : Adm N q₁)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (j : ℕ) (hj : j < Jblk N ε)
    (hprime : ∀ x ∈ ({wj N ε j,Yj N ε j} : Finset ℝ), ∀ (r : ℕ) [NeZero r],
      2 ≤ r → (r:ℝ) ≤ log x ^ 10 → ¬q₁ ∣ r →
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ (p : ZMod r)‖ ≤ (1/10000:ℝ)*x/log x^10) :
    ∑ d ∈ Dset N q₁, |r1 N ε j d| ≤ exp (-144) * (1 + ε) * N / log (Yj N ε j) ^ 4 := by
  obtain ⟨hX,_,hXY,hY,hZ,hZY⟩ := eq123_block_sizes N hN ε hε hε1 j hj
  have hnear : Yj N ε j ≤ 2*wj N ε j :=
    (min_le_right ..).trans (mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ 2)
      ((rpow_nonneg (Nat.cast_nonneg N) _).trans hZ))
  exact eq123_of_block_discrepancy N q₁ hN hq ε hε hε1 j hj (fun c res hc hr =>
    lemma72_of_local_prefix_bounds N q₁ hN c res _ _ _ hc hr hX hXY hY hZ hZY.le hnear hprime)

end LeanLab.ChenExplicit.D1552
