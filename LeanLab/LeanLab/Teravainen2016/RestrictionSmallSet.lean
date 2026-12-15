import LeanLab.Teravainen2016.RestrictionFareyKernel
import LeanLab.Teravainen2016.RestrictedDivisorMoment
import LeanLab.DensityGoldbach.U1502Pairs
import LeanLab.PNTPort.LargeSieve.Parseval

open Finset
open scoped Classical
open LeanLab.DensityGoldbach.U1502 LeanLab.PNTPort.LargeSieve
namespace LeanLab.Teravainen2016

private def fractionBox (T : ℕ) := (Icc 1 T).sigma (fun q => range q)
private noncomputable def fractionWeight (j : Σ _ : ℕ, ℕ) : ℝ := 1 / j.1
private noncomputable def fractionPoint (j : Σ _ : ℕ, ℕ) : ℝ := j.2 / (j.1 : ℝ)

private theorem full_fraction_transform (T m : ℕ) :
    ‖Gz (fractionBox T) fractionWeight fractionPoint m‖ =
      (((Icc 1 T).filter (· ∣ m)).card : ℝ) := by
  have hq (q : ℕ) (hq : q ∈ Icc 1 T) :
      ∑ a ∈ range q, ((1 / (q : ℝ) : ℝ) : ℂ) * e (-((m : ℝ) * (a / (q : ℝ)))) =
          if q ∣ m then (1 : ℂ) else 0 := by
    have hqp : 0 < q := (mem_Icc.mp hq).1
    rw [← mul_sum]
    have he (a : ℕ) : -((m : ℝ) * (a / (q : ℝ))) = ((-(m : ℤ) : ℤ) : ℝ) * a / q := by
      push_cast; ring
    simp_rw [he]
    rw [sum_e_mul_div _ hqp]
    simp only [dvd_neg, Int.natCast_dvd_natCast]
    split_ifs <;> push_cast <;> simp [hqp.ne']
  have heq : Gz (fractionBox T) fractionWeight fractionPoint m =
      (((Icc 1 T).filter (· ∣ m)).card : ℂ) := by
    unfold Gz fractionBox fractionWeight fractionPoint
    rw [sum_sigma]
    push_cast
    calc _ = ∑ q ∈ Icc 1 T, if q ∣ m then (1 : ℂ) else 0 := by
                apply sum_congr rfl
                intro q h
                simpa using hq q h
         _ = _ := by rw [← sum_filter]; simp
  rw [heq, Complex.norm_natCast]

private theorem divisor_filter_eq (T m : ℕ) (hm : m ≠ 0) :
    (Icc 1 T).filter (· ∣ m) = m.divisors.filter (· ≤ T) := by
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨⟨h.2, hm⟩, h.1.2⟩
  · rintro ⟨⟨hd, _⟩, hT⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm), hT⟩, hd⟩

/-- The complete residue sum at positive arguments costs one restricted divisor count.
Parseval handles counts below B to the power η. A higher moment handles larger counts. -/
private theorem weighted_pair_energy (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) [NeZero N] (R : Finset (ZMod N)) (L : ℕ),
      1 ≤ R.card → L ≤ N →
      (∑ m ∈ Ico 1 L, ‖Gz (fractionBox R.card) fractionWeight fractionPoint m‖ *
        ‖Pz R m‖ ^ 2) ≤ A * N * (R.card : ℝ) ^ (1 + η) := by
  obtain ⟨j, hj⟩ := exists_nat_ge (2 / η)
  let k := j + 1
  obtain ⟨C, hC, H⟩ := restricted_divisor_moment_pos k (by dsimp [k]; omega) 1 one_pos
  refine ⟨1 + C, by linarith, ?_⟩
  intro N inst R L hB hLN
  let b : ℝ := R.card
  have hb : 1 ≤ b := by dsimp [b]; exact_mod_cast hB
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  let d (m : ℕ) : ℝ := ((Icc 1 R.card).filter (· ∣ m)).card
  let P (m : ℕ) : ℝ := ‖Pz R m‖ ^ 2
  have hd0 (m) : 0 ≤ d m := by dsimp [d]; positivity
  have hsumd : ∑ m ∈ Ico 1 L, d m ^ k ≤ C * N * b := by
    have hsub : Ico 1 L ⊆ Ico 1 (N + 1) := Ico_subset_Ico_right (by omega)
    calc _ ≤ ∑ m ∈ Ico 1 (N + 1), d m ^ k := sum_le_sum_of_subset_of_nonneg hsub
            (fun m _ _ => pow_nonneg (hd0 m) _)
         _ = ∑ n ∈ range N, d (n+1) ^ k := by
             rw [sum_Ico_eq_sum_range]; simp [add_comm]
         _ ≤ _ := by
             simpa [d, divisor_filter_eq, b] using H N R.card hB
  have hp : ∑ m ∈ Ico 1 L, P m ≤ N * b := sum_Pz_sq_le R L hLN
  have hlarge : b ^ 2 ≤ (b ^ η) ^ j := by
    have he := (div_le_iff₀ hη).mp hj
    rw [← Real.rpow_natCast (b ^ η), ← Real.rpow_mul hb0.le, ← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hb
    linarith
  have hterm m : d m * P m ≤ b ^ η * P m + d m ^ k := by
    by_cases hd : d m ≤ b ^ η
    · exact le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
        (le_add_of_nonneg_right (pow_nonneg (hd0 m) _))
    · have hg := hlarge.trans (pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) (le_of_not_ge hd) j)
      have hp' : P m ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_Pz_le R m) _
      have hlt := mul_le_mul_of_nonneg_left (hp'.trans hg) (hd0 m)
      have hf : 0 ≤ b ^ η * P m := mul_nonneg (Real.rpow_nonneg hb0.le _) (sq_nonneg _)
      dsimp [k]
      rw [pow_succ]
      linarith [mul_comm (d m) (d m ^ j)]
  have hb_le : b ≤ b ^ (1 + η) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hb (by linarith : 1 ≤ 1 + η)
  change _ ≤ (1+C) * N * b ^ (1+η)
  simp_rw [full_fraction_transform]
  change ∑ m ∈ Ico 1 L, d m * P m ≤ _
  calc _ ≤ _ := sum_le_sum (fun m _ => hterm m)
       _ = b ^ η * (∑ m ∈ Ico 1 L, P m) + ∑ m ∈ Ico 1 L, d m ^ k := by
         rw [sum_add_distrib, mul_sum]
       _ ≤ b ^ η * (N * b) + C * N * b :=
         add_le_add (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hb0.le _)) hsumd
       _ ≤ _ := by
         have heq : b ^ η * ((N : ℝ) * b) = N * b ^ (1+η) := by
           rw [Real.rpow_add hb0, Real.rpow_one]; ring
         rw [heq]
         nlinarith [mul_le_mul_of_nonneg_left hb_le (show 0 ≤ C*(N:ℝ) by positivity)]


private theorem fraction_weight_sum (T : ℕ) :
    ∑ j ∈ fractionBox T, fractionWeight j = T := by
  unfold fractionBox fractionWeight
  rw [sum_sigma]
  calc _ = ∑ _q ∈ Icc 1 T, (1 : ℝ) := by
            apply sum_congr rfl
            intro q hq
            have hqp : 0 < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
            simp [hqp.ne']
       _ = _ := by simp

private noncomputable def fractionPair {N : ℕ} [NeZero N] (R : Finset (ZMod N))
    (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ fractionBox R.card, fractionWeight j *
    ∑ r ∈ R, ∑ t ∈ R, f (thetaN N (r-t) - fractionPoint j)

private theorem fractionPair_mono {N : ℕ} [NeZero N] (R : Finset (ZMod N))
    {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : fractionPair R f ≤ fractionPair R g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun r _ => sum_le_sum fun t _ => h _) (by unfold fractionWeight; positivity)

private theorem fractionPair_const {N : ℕ} [NeZero N] (R : Finset (ZMod N)) (c : ℝ) :
    fractionPair R (fun _ => c) = (R.card : ℝ)^3 * c := by
  simp only [fractionPair, sum_const, nsmul_eq_mul, ← sum_mul, fraction_weight_sum]
  ring

private theorem fejer_pair_levels (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (R : Finset (ZMod N)) (L : ℕ),
      1 ≤ R.card → R.card ^ 2 ≤ N → 1 ≤ L → L ≤ N →
      fractionPair R (fej L) ≤ A * N * (R.card : ℝ) ^ (1+η) ∧
      fractionPair R (fej L) ≤ (R.card : ℝ)^3 * L := by
  obtain ⟨C, hC, HC⟩ := weighted_pair_energy η hη
  refine ⟨1 + 2*C, by linarith, ?_⟩
  intro N inst R L hR hRN hL hLN
  have hB : 1 ≤ (R.card : ℝ) := by exact_mod_cast hR
  have hBN : (R.card : ℝ)^2 ≤ N := by exact_mod_cast hRN
  have hbe : (R.card : ℝ) ≤ (R.card : ℝ)^(1+η) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by linarith : 1 ≤ 1+η)
  constructor
  · have h := pair_bound R L hL (fractionBox R.card) fractionWeight fractionPoint
        (fun j _ => by unfold fractionWeight; positivity)
    have h0 : ‖Gz (fractionBox R.card) fractionWeight fractionPoint 0‖ = (R.card : ℝ) := by
      simpa using full_fraction_transform R.card 0
    rw [h0] at h
    have hP : ‖Pz R 0‖^2 ≤ (R.card : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_Pz_le _ _) _
    have hmain : (R.card : ℝ)*‖Pz R 0‖^2 ≤ N * (R.card : ℝ)^(1+η) := by
      rw [mul_comm]
      exact mul_le_mul (hP.trans hBN) hbe (by positivity) (by positivity)
    exact h.trans (by linarith [HC N R L hR hLN])
  · rw [← fractionPair_const]
    apply fractionPair_mono
    intro θ
    have hsum : ‖∑ n ∈ range L, e (n * θ)‖ ≤ L := by
      simpa [norm_e] using norm_sum_le (range L) (fun n : ℕ => e (n * θ))
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
    unfold fej
    rw [one_div, inv_mul_le_iff₀ hLr]
    simpa [sq] using pow_le_pow_left₀ (norm_nonneg _) hsum 2

/-- The geometric sum over Fourier lengths costs only the last length to the
power δ, times a constant depending on δ. -/
private theorem dyadic_power_sum (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ range (J+1), ((2:ℝ)^i)^δ ≤
      ((2:ℝ)^δ / ((2:ℝ)^δ-1)) * ((2:ℝ)^J)^δ := by
  let u := (2:ℝ)^δ
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) hδ
  have hr (i : ℕ) : ((2:ℝ)^i)^δ = u^i := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simp_rw [hr]
  rw [geom_sum_eq hu.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith : 0 < u-1), pow_succ]
  linarith [mul_comm u (u^J)]

private theorem level_interpolate {X A N B L η δ : ℝ}
    (hX : 0 ≤ X) (hA : 1 ≤ A) (hN : 0 < N) (hB : 1 ≤ B) (hL : 0 < L)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : X ≤ A*N*B^(1+η)) (h2 : X ≤ B^3*L) :
    X ≤ (A*N^(1-δ)*B^(1+η+2*δ)) * L^δ := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hA' : 0 < A := zero_lt_one.trans_le hA
  rcases eq_or_lt_of_le hX with h|h
  · rw [← h]; positivity
  have hpow : X = X^(1-δ) * X^δ := by rw [← Real.rpow_add h]; simp
  calc X = _ := hpow
       _ ≤ (A*N*B^(1+η))^(1-δ) * (B^3*L)^δ :=
         mul_le_mul (Real.rpow_le_rpow hX h1 (by linarith)) (Real.rpow_le_rpow hX h2 hδ.le)
           (Real.rpow_nonneg hX _) (Real.rpow_nonneg (by positivity) _)
       _ = (A^(1-δ)*N^(1-δ)*B^((1+η)*(1-δ)+3*δ))*L^δ := by
         rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA'.le hN.le,
           Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hB'.le,
           ← Real.rpow_natCast B 3, ← Real.rpow_mul hB'.le, Real.rpow_add hB']
         norm_num
         ring
       _ ≤ _ := by
         have hA1 : A^(1-δ) ≤ A := by
           simpa using Real.rpow_le_rpow_of_exponent_le hA (by linarith : 1-δ ≤ 1)
         have hbpow := Real.rpow_le_rpow_of_exponent_le hB (show (1+η)*(1-δ)+3*δ ≤ 1+η+2*δ by nlinarith [mul_nonneg hη hδ.le])
         gcongr

private theorem full_pair_kernel {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : Finset (ZMod N)),
      4 ≤ N → 1 ≤ R.card → R.card^2 ≤ N →
      fractionPair R (psiN N) ≤ C * (R.card : ℝ)^(1+η+2*δ) := by
  obtain ⟨A,hA,HA⟩ := fejer_pair_levels η hη
  let U := (2:ℝ)^δ / ((2:ℝ)^δ-1)
  have hu : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  have hU : 0 < U := div_pos (by positivity) (by linarith)
  refine ⟨128*A*U+8, by positivity, ?_⟩
  intro N inst R hN hR hRN
  let J := Jn N
  let B : ℝ := R.card
  let E := 1+η+2*δ
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast hR
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hJ := Jn_spec N hN
  have hJ1 : 2^J ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.le_succ J)).trans hJ.1
  have hJ2 : (N:ℝ) ≤ 4*(2:ℝ)^J := by
    have h := hJ.2.le
    change N ≤ 2^(J+2) at h
    rw [pow_add] at h
    exact_mod_cast (by omega : N ≤ 4*2^J)
  have hbound i (hi : i ∈ range (J+1)) :
      fractionPair R (fej (2^i)) ≤ (A*(N:ℝ)^(1-δ)*B^E) * ((2:ℝ)^i)^δ := by
    have hL : 2^i ≤ N := (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega : i ≤ J)).trans hJ1
    obtain ⟨h1,h2⟩ := HA N R (2^i) hR hRN (Nat.one_le_pow _ _ (by decide)) hL
    have hx : 0 ≤ fractionPair R (fej (2^i)) := by
      apply sum_nonneg
      intro j _
      exact mul_nonneg (by unfold fractionWeight; positivity) (sum_nonneg fun r _ => sum_nonneg fun t _ => fej_nonneg _ _)
    simpa [Nat.cast_pow] using level_interpolate hx hA hN' hB (show 0 < ((2^i : ℕ):ℝ) by positivity) hη.le hδ hδ1 h1 h2
  have hsum : ∑ i ∈ range (J+1), fractionPair R (fej (2^i)) ≤
        A * N * B^E * U := by
    calc _ ≤ _ := sum_le_sum hbound
         _ = _ := (mul_sum _ _ _).symm
         _ ≤ (A*(N:ℝ)^(1-δ)*B^E) * (U*((2:ℝ)^J)^δ) :=
           mul_le_mul_of_nonneg_left (dyadic_power_sum J hδ) (by positivity)
         _ ≤ (A*(N:ℝ)^(1-δ)*B^E) * (U*(N:ℝ)^δ) := by
           have hh : (2:ℝ)^J ≤ N := by exact_mod_cast hJ1
           gcongr
         _ = _ := by
           have hh : (N:ℝ)^(1-δ)*(N:ℝ)^δ = N := by rw [← Real.rpow_add hN']; simp
           linear_combination A * B^E * U * hh
  have hlin : fractionPair R (fun θ => 32 * Kd N θ + 8 / N) =
      (32 / (2:ℝ)^J) * (∑ i ∈ range (J+1), fractionPair R (fej (2^i))) + B^3*(8/N) := by
    have hadd (f g : ℝ → ℝ) : fractionPair R (fun θ => f θ + g θ) = fractionPair R f + fractionPair R g := by
      simp only [fractionPair, sum_add_distrib, mul_add]
    have hmul (c : ℝ) (f : ℝ → ℝ) : fractionPair R (fun θ => c * f θ) = c * fractionPair R f := by
      unfold fractionPair
      simp only [← mul_sum]
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    have hS (g : ℕ → ℝ → ℝ) (V : Finset ℕ) : fractionPair R (fun θ => ∑ i ∈ V, g i θ) =
        ∑ i ∈ V, fractionPair R (g i) := by
      induction V using Finset.induction_on with
      | empty => simp [fractionPair]
      | insert i V hi ih => simp only [sum_insert hi, hadd, ih]
    change fractionPair R (fun θ => 32 * ((1 / (2:ℝ)^J) * ∑ i ∈ range (J+1), fej (2^i) θ) + 8/N) = _
    rw [hadd, hmul, hmul, hS, fractionPair_const]
    dsimp [B]
    ring
  have hBl : B ≤ B^E := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (show 1 ≤ E by dsimp [E]; linarith)
  have hconst : B^3*(8/N) ≤ 8*B^E := by
    have hbs : B^2 ≤ (N:ℝ) := by dsimp [B]; exact_mod_cast hRN
    rw [← mul_div_assoc, div_le_iff₀ hN']
    nlinarith [mul_le_mul_of_nonneg_right hbs hB'.le, mul_le_mul_of_nonneg_right hBl hN'.le]
  have hK : (32 / (2:ℝ)^J) * (A*N*B^E*U) ≤ 128*A*U*B^E := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hJ2 (show 0 ≤ A*B^E*U by positivity)]
  calc _ ≤ _ := fractionPair_mono R (fun θ => psi_le_Kd N hN θ)
       _ = _ := hlin
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hconst
       _ ≤ _ := by linarith

private theorem psi_residue (M x y : ℕ) [NeZero M] (a : ℝ) :
    psiN M ((y-x : ℝ)/M - a) = psiN M (thetaN M ((y : ZMod M)-x)-a) := by
  let r := (y : ZMod M) - x
  have hz : ((((y : ℤ) - x - r.val : ℤ) : ZMod M)) = 0 := by
    push_cast
    simp [r]
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hr : (y:ℝ)-x-r.val = (M:ℝ)*j := by exact_mod_cast hj
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have he : ((y:ℝ)-x)/M - a = (thetaN M r-a) + j := by
    unfold thetaN
    field_simp
    linear_combination hr
  rw [he]
  unfold psiN dist0
  rw [round_add_intCast, Int.cast_add]
  have hjc : thetaN M r - a + (j : ℝ) - (↑(round (thetaN M r - a)) + ↑j) = thetaN M r - a - round (thetaN M r - a) := by ring
  rw [hjc]

private theorem fractionPair_nat (M : ℕ) [NeZero M] (B : Finset ℕ) (hB : B ⊆ range M) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 B.card, ∑ a ∈ range q,
      1/(q:ℝ) * psiN M (((y:ℝ)-x)/M-a/q) =
      fractionPair (B.image (fun x : ℕ => (x : ZMod M))) (psiN M) := by
  let R := B.image (fun x : ℕ => (x : ZMod M))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod M)) B := by
    intro x hx y hy h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (hB hx)), ZMod.val_natCast_of_lt (mem_range.mp (hB hy))]
      using congrArg ZMod.val h
  have hcard : R.card = B.card := card_image_of_injOn hinj
  let F := fractionBox B.card
  let v (x y : ℕ) (j : Σ _ : ℕ, ℕ) := fractionWeight j * psiN M (thetaN M ((y:ZMod M)-x)-fractionPoint j)
  calc _ = ∑ x ∈ B, ∑ y ∈ B, ∑ j ∈ F, v x y j := by
              apply sum_congr rfl; intro x hx
              apply sum_congr rfl; intro y hy
              dsimp [F, fractionBox]
              rw [sum_sigma]
              apply sum_congr rfl; intro q hq
              apply sum_congr rfl; intro a ha
              unfold v fractionWeight fractionPoint
              rw [psi_residue]
       _ = ∑ y ∈ B, ∑ x ∈ B, ∑ j ∈ F, v x y j := sum_comm
       _ = ∑ y ∈ B, ∑ j ∈ F, ∑ x ∈ B, v x y j := sum_congr rfl fun _ _ => sum_comm
       _ = ∑ j ∈ F, ∑ y ∈ B, ∑ x ∈ B, v x y j := sum_comm
       _ = fractionPair R (psiN M) := by
         unfold fractionPair
         rw [hcard]
         simp only [R, sum_image hinj, mul_sum, v, F]

private theorem kernel_le_psi (M : ℕ) (θ : ℝ) :
    1 / max 1 (2*M*dist0 θ) ≤ psiN M θ := by
  unfold psiN
  split_ifs with h
  · exact (div_le_one (one_pos.trans_le (le_max_left _ _))).mpr (le_max_left _ _)
  · have hd : 0 < (M:ℝ)*dist0 θ := by linarith
    apply one_div_le_one_div_of_le hd
    exact (by linarith : (M:ℝ)*dist0 θ ≤ 2*M*dist0 θ).trans (le_max_right _ _)

private theorem small_fraction_kernel (M Q T : ℕ) (s θ : ℝ) (hs : 0 < s) :
    ∑ q ∈ Icc 1 (min T Q), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (q:ℝ)^(s-1)*(1/max 1 (2*M*dist0 (θ-a/q))) ≤
    (T:ℝ)^s * ∑ q ∈ Icc 1 T, ∑ a ∈ range q, 1/(q:ℝ)*psiN M (θ-a/q) := by
  rw [mul_sum]
  have hq (q : ℕ) (hq : q ∈ Icc 1 (min T Q)) :
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), (q:ℝ)^(s-1)*(1/max 1 (2*M*dist0 (θ-a/q))) ≤
        (T:ℝ)^s * ∑ a ∈ range q, 1/(q:ℝ)*psiN M (θ-a/q) := by
    rw [mul_sum]
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
    have hqT : (q:ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hq).2.trans (min_le_left _ _)
    have hw : (q:ℝ)^(s-1) ≤ (T:ℝ)^s*(1/q) := by
      rw [Real.rpow_sub hq0, Real.rpow_one, mul_one_div]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hq0.le hqT hs.le) hq0.le
    calc _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), (T:ℝ)^s*(1/(q:ℝ)*psiN M (θ-a/q)) := by
            apply sum_le_sum
            intro a _
            rw [← mul_assoc]
            exact mul_le_mul hw (kernel_le_psi _ _) (one_div_nonneg.mpr (zero_le_one.trans (le_max_left _ _))) (by positivity)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
           mul_nonneg (by positivity) (mul_nonneg (by positivity) (psiN_nonneg _ _)))
  exact (sum_le_sum hq).trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_left _ _))
    (fun q _ _ => mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (by positivity) (psiN_nonneg _ _))))

/-- Green and Tao, Proposition 4.1, pages 156 to 158. The rational kernel
summed over all differences of a small set has mass at most K times its
cardinality to the power one plus ε. -/
theorem small_set_rational_kernel :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, B ⊆ range M → (B.card : ℝ) < (M : ℝ) ^ c →
        ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (q : ℝ) ^ (ε / 2 - 1) *
              (1 / max 1 (2 * M * |((((y : ℝ) - x)) / M - a / q) -
                round ((((y : ℝ) - x)) / M - a / q)|))
          ≤ K * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε hε1
  let η := ε/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C,hC,HC⟩ := full_pair_kernel hη hη (by dsimp [η]; linarith)
  refine ⟨1/10, by norm_num, C+5, by linarith, ?_⟩
  intro M hM B hsub hsmall
  have hM0 : 0 < M := hM
  letI : NeZero M := ⟨hM0.ne'⟩
  by_cases he : B = ∅
  · subst B; simp [Real.zero_rpow (by linarith : 1+ε ≠ 0)]
  let b : ℝ := B.card
  let E := 1+η+2*η
  let Q := ⌊(M : ℝ) ^ ((1 : ℝ)/5)⌋₊
  let s := ε/2
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hMr0 : (0:ℝ) < M := by exact_mod_cast hM0
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hMr (by norm_num : (0:ℝ) ≤ 1/5))
  have hb0 : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hb : 1 ≤ b := by dsimp [b]; exact_mod_cast hb0
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hbM (k : ℕ) : b^k ≤ (M:ℝ)^((1:ℝ)/10*k) := by
    rw [Real.rpow_mul hMr0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hbp.le hsmall.le _
  have hb2 : B.card^2 ≤ M := by
    have hm : (M:ℝ)^((1:ℝ)/10*(2:ℕ)) ≤ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le hMr (by norm_num : (1:ℝ)/10*(2:ℕ) ≤ 1)
    have h := (hbM 2).trans hm
    dsimp [b] at h
    exact_mod_cast h
  let R := B.image (fun x : ℕ => (x : ZMod M))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod M)) B := by
    intro x hx y hy h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (hsub hx)), ZMod.val_natCast_of_lt (mem_range.mp (hsub hy))]
      using congrArg ZMod.val h
  have hR : R.card = B.card := card_image_of_injOn hinj
  have hF : fractionPair R (psiN M) ≤ (C+3)*b^E := by
    by_cases h4 : 4 ≤ M
    · have h := HC M R h4 (hR ▸ hb0) (hR ▸ hb2)
      change _ ≤ (C+3)*(B.card:ℝ)^E
      rw [hR] at h
      exact h.trans (by dsimp [E]; gcongr; linarith)
    · have hpsi θ : psiN M θ ≤ 1 := by
        unfold psiN
        split_ifs with h
        · rfl
        · exact (div_le_one (by linarith)).mpr (by linarith)
      have h3 : b^2 ≤ 3 := by dsimp [b]; exact_mod_cast (by omega : B.card^2 ≤ 3)
      have he1 : b ≤ b^E := by simpa using Real.rpow_le_rpow_of_exponent_le hb (show 1 ≤ E by dsimp [E]; linarith)
      calc _ ≤ _ := fractionPair_mono R hpsi
           _ = b^3 := by rw [fractionPair_const, hR, mul_one]
           _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h3 hbp.le, mul_pos hC (Real.rpow_pos_of_pos hbp E)]
  let θ (x y : ℕ) := ((y:ℝ)-x)/M
  let K (t : ℝ) (q : ℕ) := ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    (q:ℝ)^(s-1) * (1/max 1 (2*M*dist0 (t-a/q)))
  let P (t : ℝ) := ∑ q ∈ Icc 1 B.card, ∑ a ∈ range q, 1/(q:ℝ)*psiN M (t-a/q)
  have hsplit : Icc 1 Q = Icc 1 (min B.card Q) ∪ Ioc B.card Q := by
    ext q
    simp only [mem_Icc, mem_union, mem_Ioc, le_min_iff]
    omega
  have hdis : Disjoint (Icc 1 (min B.card Q)) (Ioc B.card Q) :=
    disjoint_left.mpr fun q h1 h2 => (not_lt_of_ge ((mem_Icc.mp h1).2.trans (min_le_left _ _))) (mem_Ioc.mp h2).1
  have hpt (t : ℝ) : ∑ q ∈ Icc 1 Q, K t q ≤ b^s * P t + (b^(s-1)+(Q:ℝ)^4/M) := by
    rw [hsplit, sum_union hdis]
    exact add_le_add (small_fraction_kernel M Q B.card s t hs)
      (large_denominator_kernel M Q B.card hM0 hQ hb0 s t hs1)
  have hlow : b^s * (∑ x ∈ B, ∑ y ∈ B, P (θ x y)) ≤ (C+3)*b^(1+ε) := by
    have hh : ∑ x ∈ B, ∑ y ∈ B, P (θ x y) = fractionPair R (psiN M) := fractionPair_nat M B hsub
    rw [hh]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hbp.le s)
         _ = (C+3)*b^(s+E) := by rw [Real.rpow_add hbp s E]; ring
         _ ≤ _ := by
           have hse : s+E ≤ 1+ε := by dsimp [s,E,η]; linarith
           gcongr
  have hlarge : b^2*(b^(s-1)+(Q:ℝ)^4/M) ≤ 2*b^(1+ε) := by
    have hqle : (Q:ℝ) ≤ (M:ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
    have hq4 : (Q:ℝ)^4 ≤ (M:ℝ)^((4:ℝ)/5) := by
      calc _ ≤ ((M:ℝ)^((1:ℝ)/5))^4 := pow_le_pow_left₀ (by positivity) hqle _
           _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hMr0.le]; norm_num
    have hprod : b^2*(Q:ℝ)^4 ≤ M := by
      calc _ ≤ _ := mul_le_mul (hbM 2) hq4 (by positivity) (by positivity)
           _ = _ := by rw [← Real.rpow_add hMr0]; norm_num
    have heq : b^2*b^(s-1) = b^(1+s) := by rw [← Real.rpow_two, ← Real.rpow_add hbp]; ring_nf
    have hmon := Real.rpow_le_rpow_of_exponent_le hb (show 1+s ≤ 1+ε by dsimp [s]; linarith)
    have hOne := Real.one_le_rpow hb (show 0 ≤ 1+ε by linarith)
    rw [mul_add, heq, ← mul_div_assoc]
    have hf : b^2*(Q:ℝ)^4/M ≤ 1 := (div_le_one hMr0).mpr hprod
    linarith
  change ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 Q, K (θ x y) q ≤ _
  calc _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => hpt (θ x y)
       _ = b^s*(∑ x ∈ B, ∑ y ∈ B, P (θ x y)) + b^2*(b^(s-1)+(Q:ℝ)^4/M) := by
         simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [b]; ring
       _ ≤ _ := by change _ ≤ (C+5)*b^(1+ε); linarith

#print axioms small_set_rational_kernel

end LeanLab.Teravainen2016
