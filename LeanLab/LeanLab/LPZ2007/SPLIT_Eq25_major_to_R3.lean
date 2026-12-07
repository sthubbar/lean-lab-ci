import LeanLab.LPZ2007.ZeroFamily373
import LeanLab.Zhan1991.WellKnownProof1122d
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.Perelli1996.Series320
import LeanLab.HardyLittlewood1923.CharacterExpansion
import LeanLab.HardyLittlewood1923.GammaVertical
import LeanLab.BhowmikGrimmelt2026.Convolution
import LeanLab.LPZ2007.LocalWindow780
import LeanLab.LPZ2007.Gamma373
import LeanLab.LanguascoPintzZaccagnini2007.PintzParameter758
import LeanLab.LPZ2007.R3AsympClean
import LeanLab.LPZ2007.MinorBessel
import LeanLab.LPZ2007.SPLIT_Eq25_primitive_mode_expansion

/-!
One exponent reductions for P0045 pages 6 and 7.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Filter MeasureTheory

/-- LEAF. Class EASY. P0045 page 7, between displays 13 and 14.
Fix the last j exponents and sum over the first one. -/
theorem eq25_sum_shifts {β : Type*} [AddCommMonoid β] (j M N : ℕ) (f : ℕ → β) :
    ∑ ν ∈ tuples (j + 1) M, f (N - pow2sum ν) =
      ∑ t ∈ tuples j M, ∑ a ∈ Icc 1 M, f (N - pow2sum t - 2 ^ a) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun ν _ => (Fin.tail ν, ν 0))
    (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    simp only [tuples, mem_product, Fintype.mem_piFinset] at hν ⊢
    exact ⟨fun i => hν i.succ, hν 0⟩
  · intro p hp
    simp only [tuples, mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    exact Fin.cases (by simpa using hp.2) (fun i => by simpa using hp.1 i) i
  · intro ν _
    simp
  · intro p _
    simp
  · intro ν _
    have hsum : pow2sum ν = 2 ^ ν 0 + pow2sum (Fin.tail ν) := by
      simp [pow2sum, Fin.sum_univ_succ, Fin.tail]
    simp only [hsum, Nat.sub_sub, Nat.add_comm (pow2sum (Fin.tail ν))]

/-- LEAF. Class EASY. P0045 page 3, the arcs in display 4.
When P is at most X each arc lies between minus one and two. -/
theorem eq25_arc_enclosure {X P : ℝ} (hP : 0 < P) (hPX : P ≤ X) :
    majorArcs X P ⊆ Set.Icc (-1 : ℝ) 2 := by
  rintro α ⟨q, a, hq, -, -, haq, -, hlo, hhi⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  have hQ : 1 ≤ X / P := (one_le_div hP).2 hPX
  have hw : 1 / ((q : ℝ) * (X / P)) ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hq' hQ) |>.trans_eq (by norm_num)
  have ha : (a : ℝ) / q ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast haq)
  exact ⟨by linarith [show 0 ≤ (a : ℝ) / q by positivity], by linarith⟩

/-- LEAF. Class EASY. P0045 page 7, displays 12 to 14.
Fix the last j exponents. The full error is the sum of the one exponent
binary errors over those choices. -/
theorem eq25_group_binary_errors (j : ℕ) {X P : ℝ} (hP : 0 < P)
    (hPX : P ≤ X) (N : ℕ)
    (hs : ∀ ν ∈ tuples (j + 1) ⌊Lp X⌋₊, pow2sum ν ≤ N) :
    RMpp (j + 1) X P N - (R3AsympClean.R3 (j + 1) X N : ℂ) =
      ∑ t ∈ tuples j ⌊Lp X⌋₊, ∑ a ∈ Icc 1 ⌊Lp X⌋₊,
        let n := N - pow2sum t - 2 ^ a
        RM X P n - (((n : ℝ) * sing n : ℝ) : ℂ) := by
  classical
  let M := ⌊Lp X⌋₊
  have hG (α : ℝ) : Gx X α ^ (j + 1) =
      ∑ ν ∈ tuples (j + 1) M, e (pow2sum ν * α) := by
    unfold Gx tuples
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    refine sum_congr rfl fun ν _ => ?_
    unfold e pow2sum
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
  have hpt (α : ℝ) : Sx X α ^ 2 * Gx X α ^ (j + 1) * e (-(N * α)) =
      ∑ ν ∈ tuples (j + 1) M, Sx X α ^ 2 * e (-(((N - pow2sum ν : ℕ) : ℝ) * α)) := by
    rw [hG, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun ν hν => ?_
    rw [mul_assoc, Nat.cast_sub (hs ν hν)]
    congr 1
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsub := eq25_arc_enclosure hP hPX
  have hRM : RMpp (j + 1) X P N = ∑ ν ∈ tuples (j + 1) M, RM X P (N - pow2sum ν) := by
    unfold RMpp RM
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum]
    intro ν _
    apply MeasureTheory.IntegrableOn.mono_set _ hsub
    apply Continuous.integrableOn_Icc
    unfold Sx e
    fun_prop
  rw [hRM, R3AsympClean.R3, Complex.ofReal_sum, ← sum_sub_distrib]
  exact eq25_sum_shifts j M N (fun n => RM X P n - (((n : ℝ) * sing n : ℝ) : ℂ))

/-- LEAF. Class MEDIUM. P0045 pages 6 and 7, displays 11 to 15.
One bound for the sum of binary errors over a single exponent suffices for
every positive k. The same admissible P works for all shifted arguments.
The conclusion is conditional on the displayed one exponent estimate. -/
theorem eq25_major_of_one_power
    (h : ∃ B η0 : ℝ, 0 ≤ B ∧ 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧
        ∀ m : ℕ, Even m → 3 * X / 5 ≤ m → (m : ℝ) ≤ X →
          ‖∑ a ∈ Icc 1 ⌊Lp X⌋₊,
            let n := m - 2 ^ a
            RM X P n - (((n : ℝ) * sing n : ℝ) : ℂ)‖ ≤ B * η * m * Lg X +
              η * ∑ a ∈ Icc 1 ⌊Lp X⌋₊, ((m - 2 ^ a : ℕ) : ℝ) * sing (m - 2 ^ a)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  rintro (_ | j) hk
  · omega
  obtain ⟨B, η0, hB, hη0, H⟩ := h
  let C := twoC0 * ∑' d, romanovTerm d
  refine ⟨B + C + 1, η0, hη0, fun η hη hηsmall => ?_⟩
  obtain ⟨X3, H3⟩ := R3AsympClean.eq25_R3_asymp_proved (j + 1) (by omega) 1 one_pos
  obtain ⟨X0, HX⟩ := H η hη hηsmall
  let r := 15 * (j + 1)
  refine ⟨max (max X0 X3) ((2 : ℝ) ^ ((r : ℝ) ^ 2 + 1)), fun X hX => ?_⟩
  have hcut := (le_max_right _ _).trans hX
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) hcut
  have hL : (r : ℝ) ^ 2 + 1 ≤ Lg X :=
    (Real.le_logb_iff_rpow_le (by norm_num) hXp).2 hcut
  have hL1 : 1 ≤ Lg X := by linarith [sq_nonneg (r : ℝ)]
  have hr : (r : ℝ) ≤ √(Lg X) := (Real.le_sqrt (by positivity) (by linarith)).2 (by linarith)
  have hx : 1 ≤ X := (Real.one_le_rpow (by norm_num) (by positivity)).trans hcut
  obtain ⟨P, hPR, HP⟩ := HX X ((le_max_left X0 X3).trans ((le_max_left _ _).trans hX))
  have hP : 0 < P := (Real.rpow_pos_of_pos hXp _).trans_le hPR.1
  have hPX : P ≤ X := hPR.2.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.41 : ℝ) ≤ 1 by norm_num))
  let M := ⌊Lp X⌋₊
  have hsqrt : √(Lg X) ≤ Lg X := by
    calc √(Lg X) ≤ √(Lg X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Lg X := Real.sqrt_sq (by linarith)
  have hM : (M : ℝ) ≤ Lp X := Nat.floor_le (by unfold Lp; linarith)
  have hML : (M : ℝ) ≤ Lg X := by unfold Lp at hM; linarith [Real.sqrt_nonneg (Lg X)]
  have hpow : (2 : ℝ) ^ M * 2 ^ r ≤ X := by
    rw [← pow_add, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((M + r : ℕ) : ℝ) ≤ 2 ^ Lg X := by
           apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
           push_cast
           unfold Lp at hM
           linarith
      _ = X := Real.rpow_logb (by norm_num) (by norm_num) hXp
  have hsmall (d : ℕ) (hd : d ≤ j + 1) (t : Fin d → ℕ) (ht : t ∈ tuples d M) :
      (pow2sum t : ℝ) ≤ X / 15 := by
    have hdeg : 15 * d ≤ 2 ^ r :=
      (Nat.mul_le_mul_left 15 hd).trans (Nat.lt_two_pow_self (n := r)).le
    have hterm : pow2sum t ≤ d * 2 ^ M := by
      unfold pow2sum
      calc ∑ i, 2 ^ t i ≤ ∑ _i : Fin d, 2 ^ M := sum_le_sum fun i _ =>
             Nat.pow_le_pow_right (by decide) (mem_Icc.mp (Fintype.mem_piFinset.mp ht i)).2
        _ = d * 2 ^ M := by simp
    have hterm' : (pow2sum t : ℝ) ≤ d * (2 : ℝ) ^ M := by exact_mod_cast hterm
    have hdeg' : 15 * (d : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hdeg
    nlinarith only [hterm', mul_le_mul_of_nonneg_left hdeg' (by positivity : 0 ≤ (2 : ℝ) ^ M), hpow]
  refine ⟨P, hPR, fun N hNe hNJ => ?_⟩
  have hshift (d : ℕ) (hd : d ≤ j + 1) (t : Fin d → ℕ) (ht : t ∈ tuples d M) :
      pow2sum t ≤ N := by
    have := hsmall d hd t ht
    exact_mod_cast (show (pow2sum t : ℝ) ≤ N by linarith [hNJ.1])
  let w (n : ℕ) : ℝ := n * sing n
  have hR3 : R3AsympClean.R3 (j + 1) X N ≤ (C + 1) * N * Lg X ^ (j + 1) := by
    have hm := (abs_le.mp (H3 X ((le_max_right X0 X3).trans
      ((le_max_left _ _).trans hX)) N hNe hNJ)).2
    have hcoef := mul_le_mul_of_nonneg_left
      (Ckn_le_romanov Lemma61Port.lemma61_proved j N) R3AsympClean.twoC0_pos.le
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N))
      (pow_nonneg (by linarith : 0 ≤ Lg X) (j + 1))
    change R3AsympClean.R3 (j + 1) X N - _ ≤ _ at hm
    dsimp [C] at *
    linarith only [hm, hprod]
  rw [eq25_group_binary_errors j hP hPX N (hshift _ le_rfl)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ tuples j M, (B * η * N * Lg X +
        η * ∑ a ∈ Icc 1 M, w (N - pow2sum t - 2 ^ a)) := by
      refine sum_le_sum fun t ht => ?_
      have hs := hshift j (by omega) t ht
      have htEven : Even (pow2sum t) := by
        unfold pow2sum
        refine Finset.even_sum _ fun i _ => (Nat.even_pow).2 ⟨even_two, ?_⟩
        have := (mem_Icc.mp (Fintype.mem_piFinset.mp ht i)).1
        omega
      have hmEven := (Nat.even_sub hs).2 ⟨fun _ => htEven, fun _ => hNe⟩
      have hlow : 3 * X / 5 ≤ ((N - pow2sum t : ℕ) : ℝ) := by
        rw [Nat.cast_sub hs]
        linarith [hsmall j (by omega) t ht, hNJ.1]
      have hu : ((N - pow2sum t : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N (pow2sum t)
      exact (HP _ hmEven hlow (hu.trans hNJ.2)).trans
        (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (mul_nonneg hB hη.le)) (by linarith : 0 ≤ Lg X)) le_rfl)
    _ = (M : ℝ) ^ j * (B * η * N * Lg X) + η * R3AsympClean.R3 (j + 1) X N := by
      rw [sum_add_distrib, ← Finset.mul_sum (a := η), ← eq25_sum_shifts j M N w]
      simp [w, R3AsympClean.R3, card_tuples, M]
    _ ≤ Lg X ^ j * (B * η * N * Lg X) + η * ((C + 1) * N * Lg X ^ (j + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg M) hML _) (by positivity))
        (mul_le_mul_of_nonneg_left hR3 hη.le)
    _ = _ := by rw [pow_succ]; ring

/-- LEAF. Class MEDIUM. P0045 pages 6 and 7, displays 11 to 14.
For one exponent, sum the relative errors off the exceptional moduli.
Charge each remaining term to a divisor in the exceptional family. -/
theorem eq25_one_power_exceptional (X P : ℝ) (m : ℕ) (E : Finset ℕ)
    {η A ε : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hlt : ∀ a ∈ Icc 1 ⌊Lp X⌋₊, 2 ^ a < m)
    (hgood : ∀ a ∈ Icc 1 ⌊Lp X⌋₊, (∀ s ∈ E, ¬ s ∣ m - 2 ^ a) →
      ‖RM X P (m - 2 ^ a) - ((((m - 2 ^ a : ℕ) : ℝ) * sing (m - 2 ^ a) : ℝ) : ℂ)‖ ≤
        η * ((m - 2 ^ a : ℕ) : ℝ) * sing (m - 2 ^ a))
    (hbad : ∀ a ∈ Icc 1 ⌊Lp X⌋₊, (∃ s ∈ E, s ∣ m - 2 ^ a) →
      ‖RM X P (m - 2 ^ a)‖ ≤ A * ((m - 2 ^ a : ℕ) : ℝ) * sing (m - 2 ^ a))
    (hcount : ∀ s ∈ E, Amr X m s ≤ ε * Lg X) :
    ‖∑ a ∈ Icc 1 ⌊Lp X⌋₊,
        let n := m - 2 ^ a
        RM X P n - (((n : ℝ) * sing n : ℝ) : ℂ)‖ ≤
      (A + 1) * m * (E.card * (ε * Lg X)) +
        η * ∑ a ∈ Icc 1 ⌊Lp X⌋₊, ((m - 2 ^ a : ℕ) : ℝ) * sing (m - 2 ^ a) := by
  classical
  let V := Icc 1 ⌊Lp X⌋₊
  let n (a : ℕ) := m - 2 ^ a
  let w (a : ℕ) : ℝ := n a * sing (n a)
  let f (s a : ℕ) : ℝ := if s ∣ n a then sing (n a) else 0
  have hf (s a : ℕ) : 0 ≤ f s a := by
    dsimp [f]
    split <;> simp [Lemma62Port.sing_nonneg']
  have hw (a : ℕ) : 0 ≤ w a := mul_nonneg (Nat.cast_nonneg _) (Lemma62Port.sing_nonneg' _)
  have hsum : ∑ a ∈ V, ∑ s ∈ E, f s a ≤ E.card * (ε * Lg X) := by
    rw [sum_comm]
    calc _ ≤ ∑ _s ∈ E, ε * Lg X := by
           refine sum_le_sum fun s hs => le_trans (le_of_eq ?_) (hcount s hs)
           unfold Amr
           rw [sum_filter]
           exact sum_congr rfl fun a ha => by simp [f, n, hlt a ha]
      _ = _ := by simp
  have hcoef : 0 ≤ (A + 1) * m := by positivity
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ a ∈ V, ((A + 1) * m * (∑ s ∈ E, f s a) + η * w a) := by
         refine sum_le_sum fun a ha => ?_
         by_cases h : ∃ s ∈ E, s ∣ n a
         · obtain ⟨s, hs, hd⟩ := h
           have hcharge : sing (n a) ≤ ∑ t ∈ E, f t a := by
             simpa [f, hd] using single_le_sum (f := fun t => f t a) (fun t _ => hf t a) hs
           have hn : (n a : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m (2 ^ a)
           have hwle : w a ≤ (m : ℝ) * ∑ t ∈ E, f t a :=
             mul_le_mul hn hcharge (Lemma62Port.sing_nonneg' _) (Nat.cast_nonneg _)
           have hb : ‖RM X P (n a)‖ ≤ A * w a := by
             simpa [w, n, mul_assoc] using hbad a ha ⟨s, hs, hd⟩
           have ht := norm_sub_le (RM X P (n a)) ((w a : ℝ) : ℂ)
           rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw a)] at ht
           change ‖RM X P (n a) - ((w a : ℝ) : ℂ)‖ ≤ _
           nlinarith only [ht, hb, mul_le_mul_of_nonneg_left hwle
             (by linarith : 0 ≤ A + 1), mul_nonneg hη (hw a)]
         · have hg : ‖RM X P (n a) - ((w a : ℝ) : ℂ)‖ ≤ η * w a := by
             simpa [w, n, mul_assoc] using hgood a ha (fun t ht hd => h ⟨t, ht, hd⟩)
           exact hg.trans (le_add_of_nonneg_left (mul_nonneg hcoef (sum_nonneg fun s _ => hf s a)))
    _ = (A + 1) * m * (∑ a ∈ V, ∑ s ∈ E, f s a) + η * ∑ a ∈ V, w a := by
      rw [sum_add_distrib, mul_sum, mul_sum (a := η)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum hcoef) le_rfl

/-- LEAF. Class EASY. P0045 page 3, the phase in display 4.
Reflection about an integral translate sends every integral Fourier
frequency to its complex conjugate. -/
theorem eq25_phase_reflect (b t : ℤ) (α : ℝ) :
    e ((b : ℝ) * ((t : ℝ) - α)) = star (e ((b : ℝ) * α)) := by
  unfold e
  change _ = starRingEnd ℂ (Complex.exp _)
  rw [← Complex.exp_conj]
  have he : (2 * π * Complex.I * (((b : ℝ) * ((t : ℝ) - α) : ℝ) : ℂ)) =
      ((b * t : ℤ) : ℂ) * (2 * π * Complex.I) +
        starRingEnd ℂ (2 * π * Complex.I * (((b : ℝ) * α : ℝ) : ℂ)) := by
    push_cast
    simp
    rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat _ 2]
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- LEAF. Class MEDIUM. P0045 page 3, display 4. The complex binary
integral is real when the arc at one is separate from the other arcs.
Reflection pairs their reduced numerators. -/
theorem eq25_binary_im_zero {X P : ℝ} (hP : 1 ≤ P) (hsep : P * (P + 1) < X)
    (n : ℕ) : (RM X P n).im = 0 := by
  classical
  let δ := P / X
  have hPp : 0 < P := by linarith
  have hXp : 0 < X := by nlinarith
  have hδ : 0 < δ := div_pos hPp hXp
  have hδ1 : δ < 1 := (div_lt_one hXp).2 (by nlinarith)
  let I := Set.Icc (1 - δ) (1 + δ)
  let U : Set ℝ := {α | ∃ q a : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ P ∧ 1 ≤ a ∧ a < q ∧
    Nat.Coprime a q ∧ (a : ℝ) / q - δ / q ≤ α ∧ α ≤ (a : ℝ) / q + δ / q}
  have hwidth (q : ℕ) (hq : 0 < q) : 1 / ((q : ℝ) * (X / P)) = δ / q := by
    dsimp [δ]
    field_simp
  have hU : majorArcs X P = U ∪ I := by
    ext α
    constructor
    · rintro ⟨q, a, hq, hqP, ha, haq, hcop, hlo, hhi⟩
      rw [hwidth q hq] at hlo hhi
      by_cases hq1 : q = 1
      · subst q
        have ha1 : a = 1 := by omega
        subst a
        exact Or.inr (by simpa [I] using And.intro hlo hhi)
      · have hlt : a < q := by
          rcases lt_or_eq_of_le haq with h | rfl
          · exact h
          · simp at hcop; omega
        exact Or.inl ⟨q, a, by omega, hqP, ha, hlt, hcop, hlo, hhi⟩
    · rintro (⟨q, a, hq, hqP, ha, haq, hc, hlo, hhi⟩ | h)
      · exact ⟨q, a, by omega, hqP, ha, haq.le, hc,
          by rwa [hwidth q (by omega)], by rwa [hwidth q (by omega)]⟩
      · refine ⟨1, 1, by decide, by simpa using hP, by decide, le_rfl, by decide, ?_⟩
        simpa [hwidth 1 (by decide), I] using h
  have hdisj : Disjoint U I := by
    refine Set.disjoint_left.mpr ?_
    rintro α ⟨q, a, hq, hqP, ha, haq, hc, hlo, hhi⟩ hi
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hle : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have hδq : δ * ((q : ℝ) + 1) < 1 := by
      rw [mul_comm, ← mul_div_assoc, div_lt_one hXp]
      nlinarith [mul_le_mul_of_nonneg_left hqP hPp.le]
    have h1 : (a : ℝ) / q + δ / q < 1 - δ := by
      rw [← add_div, div_lt_iff₀ hq0]
      nlinarith
    exact (hhi.trans_lt h1).not_ge hi.1
  have Ureflect (α : ℝ) (h : α ∈ U) : 1 - α ∈ U := by
    obtain ⟨q, a, hq, hqP, ha, haq, hc, hlo, hhi⟩ := h
    refine ⟨q, q - a, hq, hqP, by omega, by omega, (Nat.coprime_self_sub_left haq.le).2 hc, ?_⟩
    rw [Nat.cast_sub haq.le, sub_div, div_self (by positivity : (q : ℝ) ≠ 0)]
    constructor <;> linarith
  let F (α : ℝ) := Sx X α ^ 2 * e (-(n * α))
  have hf (t : ℤ) (α : ℝ) : F ((t : ℝ) - α) = star (F α) := by
    have hS : Sx X ((t : ℝ) - α) = star (Sx X α) := by
      unfold Sx
      simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      refine sum_congr rfl fun m _ => ?_
      rw [show e ((m : ℝ) * ((t : ℝ) - α)) = star (e ((m : ℝ) * α)) by
        simpa using eq25_phase_reflect (m : ℤ) t α]
      rfl
    have hn := eq25_phase_reflect (-(n : ℤ)) t α
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul] at hn
    simp [F, hS, hn, star_mul', star_pow]
  have hreal (V : Set ℝ) (t : ℤ) (hV : (fun α : ℝ => (t : ℝ) - α) ⁻¹' V = V) :
      (∫ α in V, F α).im = 0 := by
    have he := (volume.measurePreserving_sub_left (t : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_subLeft _) F V
    rw [hV] at he
    simp_rw [hf] at he
    change (∫ α in V, starRingEnd ℂ (F α)) = _ at he
    rw [integral_conj] at he
    have him := congrArg Complex.im he
    simp only [Complex.conj_im] at him
    linarith
  have hUi : (∫ α in U, F α).im = 0 := hreal U 1 (by
    ext α
    simp only [Set.mem_preimage, Int.cast_one]
    exact ⟨fun h => by simpa using Ureflect (1 - α) h, Ureflect α⟩)
  have hIi : (∫ α in I, F α).im = 0 := hreal I 2 (by
    ext α
    norm_num only [Set.mem_preimage, Int.cast_ofNat]
    change (1 - δ ≤ 2 - α ∧ 2 - α ≤ 1 + δ) ↔ (1 - δ ≤ α ∧ α ≤ 1 + δ)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
  have hcF : Continuous F := by unfold F Sx e; fun_prop
  have hUb : U ⊆ Set.Icc (-1 : ℝ) 2 := by
    rintro α ⟨q, a, hq, hqP, ha, haq, _, hlo, hhi⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hq0 : (0 : ℝ) < q := by linarith
    have hw : δ / q ≤ 1 := (div_le_one hq0).2 (by linarith)
    have ha1 : (a : ℝ) / q ≤ 1 := (div_le_one hq0).2 (by exact_mod_cast haq.le)
    exact ⟨by linarith [show 0 ≤ (a : ℝ) / q by positivity], by linarith⟩
  change (∫ α in majorArcs X P, F α).im = 0
  rw [hU, setIntegral_union hdisj measurableSet_Icc (hcF.integrableOn_Icc.mono_set hUb)
    hcF.integrableOn_Icc, Complex.add_im, hUi, hIi, add_zero]

/-- LEAF. Class EASY. P0045 page 3, displays 4 and 5.
For all sufficiently large scales and all admissible parameters the complex
error from any real main term equals the absolute real error. -/
theorem eq25_binary_abs_eventually :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P → ∀ n : ℕ, ∀ b : ℝ,
      ‖RM X P n - (b : ℂ)‖ = |(RM X P n).re - b| := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.18)).eventually_ge_atTop 3)
  refine ⟨max Y 1, fun X hX P hP n b => ?_⟩
  have hx := (le_max_right Y 1).trans hX
  have hx0 : 0 < X := by linarith
  have hp1 : 1 ≤ P := (Real.one_le_rpow hx (by norm_num)).trans hP.1
  have h82 : P ^ 2 ≤ X ^ (0.82 : ℝ) := by
    calc P ^ 2 ≤ (X ^ (0.41 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hP.2 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h18 := hY X ((le_max_left Y 1).trans hX)
  have hsep : P * (P + 1) < X := by
    have h1 : 2 * X ^ (0.82 : ℝ) < X ^ (0.18 : ℝ) * X ^ (0.82 : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hx0 _)
    rw [← Real.rpow_add hx0, show (0.18 : ℝ) + 0.82 = 1 by norm_num, Real.rpow_one] at h1
    nlinarith [mul_nonneg (by linarith : 0 ≤ P - 1) (by linarith : 0 ≤ P)]
  have he : RM X P n = (((RM X P n).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [eq25_binary_im_zero hp1 hsep])
  conv_lhs => rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- LEAF. Class MEDIUM. P0045 pages 6 and 7, displays 9 to 14.
A binary estimate off finitely many odd moduli and an absolute estimate
on their multiples suffice. The cardinal bound is fixed before the
lower bound on the moduli. Both estimates must use the same P. -/
theorem eq25_major_of_binary_estimates
    (h : ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ r0 : ℕ, ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        ∃ P : ℝ, PRange X P ∧ ∃ E : Finset ℕ, E.card ≤ K ∧
          (∀ s ∈ E, Odd s ∧ r0 ≤ s) ∧
          (∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X → (∀ s ∈ E, ¬ s ∣ n) →
            |(RM X P n).re - n * sing n| ≤ η * n * sing n) ∧
          (∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X → (∃ s ∈ E, s ∣ n) →
            |(RM X P n).re| ≤ A * n * sing n)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  apply eq25_major_of_one_power
  obtain ⟨η0, hη0, H⟩ := h
  refine ⟨1, η0, zero_le_one, hη0, fun η hη hηsmall => ?_⟩
  obtain ⟨K, A, hA, HA⟩ := H η hη hηsmall
  let ε := η / ((A + 1) * ((K : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r0, X62, H62⟩ := Lemma62Port.lemma62_A ε hε
  obtain ⟨X0, HX⟩ := HA r0
  obtain ⟨Xr, Hr⟩ := eq25_binary_abs_eventually
  refine ⟨max (max X0 Xr) (max X62 65536), fun X hX => ?_⟩
  obtain ⟨P, hP, E, hK, hE, hgood, hbad⟩ := HX X ((le_max_left X0 Xr).trans ((le_max_left _ _).trans hX))
  have hrm := Hr X ((le_max_right X0 Xr).trans ((le_max_left _ _).trans hX)) P hP
  have hX62 := (le_max_left X62 65536).trans ((le_max_right _ _).trans hX)
  have hXbig := (le_max_right X62 65536).trans ((le_max_right _ _).trans hX)
  have hXp : 0 < X := by linarith
  have hL : 16 ≤ Lg X := (Real.le_logb_iff_rpow_le (by norm_num) hXp).2 (by
    norm_num; exact hXbig)
  have hsqrt : 4 ≤ √(Lg X) := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hLp : 0 ≤ Lp X := by
    unfold Lp
    have := Real.sqrt_le_sqrt (show Lg X ≤ Lg X ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at this
    linarith
  have hpow (a : ℕ) (ha : a ∈ Icc 1 ⌊Lp X⌋₊) : (2 : ℝ) ^ a * 16 ≤ X := by
    have ha' : (a : ℝ) ≤ Lp X := (by exact_mod_cast (mem_Icc.mp ha).2 : (a : ℝ) ≤ ⌊Lp X⌋₊).trans (Nat.floor_le hLp)
    unfold Lp at ha'
    calc (2 : ℝ) ^ a * 16 = (2 : ℝ) ^ (a + 4 : ℕ) := by rw [pow_add]; norm_num
      _ = (2 : ℝ) ^ ((a + 4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ 2 ^ Lg X := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = X := Real.rpow_logb (by norm_num) (by norm_num) hXp
  refine ⟨P, hP, fun m hme hmlo hmhi => ?_⟩
  have hlt (a : ℕ) (ha : a ∈ Icc 1 ⌊Lp X⌋₊) : 2 ^ a < m := by
    exact_mod_cast (show (2 : ℝ) ^ a < m by linarith [hpow a ha])
  have hwin (a : ℕ) (ha : a ∈ Icc 1 ⌊Lp X⌋₊) :
      Even (m - 2 ^ a) ∧ X / 2 ≤ ((m - 2 ^ a : ℕ) : ℝ) ∧ ((m - 2 ^ a : ℕ) : ℝ) ≤ X := by
    have hp : Even (2 ^ a : ℕ) := (Nat.even_pow).2 ⟨even_two, by have := (mem_Icc.mp ha).1; omega⟩
    refine ⟨(Nat.even_sub (hlt a ha).le).2 ⟨fun _ => hp, fun _ => hme⟩, ?_⟩
    rw [Nat.cast_sub (hlt a ha).le, Nat.cast_pow, Nat.cast_ofNat]
    constructor <;> linarith [hpow a ha, show 0 ≤ (2 : ℝ) ^ a by positivity]
  have hb := eq25_one_power_exceptional X P m E hη.le hA hlt
    (fun a ha hn => by
      obtain ⟨he, hlo, hhi⟩ := hwin a ha
      rw [hrm]
      exact hgood _ he hlo hhi hn)
    (fun a ha hn => by
      obtain ⟨he, hlo, hhi⟩ := hwin a ha
      simpa only [sub_zero, Complex.ofReal_zero] using
        (hrm (m - 2 ^ a) 0).le.trans (by simpa only [sub_zero] using hbad _ he hlo hhi hn))
    (fun s hs => H62 X hX62 m (by linarith) hmhi s (hE s hs).1 (hE s hs).2)
  refine hb.trans (add_le_add ?_ le_rfl)
  have hcard : (E.card : ℝ) ≤ K := by exact_mod_cast hK
  have hcost : (A + 1) * E.card * ε ≤ η := by
    calc (A + 1) * E.card * ε ≤ ((A + 1) * ((K : ℝ) + 1)) * ε := by gcongr; linarith
      _ = η := by dsimp [ε]; field_simp
  have hh := mul_le_mul_of_nonneg_right hcost (mul_nonneg (Nat.cast_nonneg m) (by linarith : 0 ≤ Lg X))
  linarith only [hh]

/-- LEAF. Class EASY. P0045 page 7, the reduced modulus before display 14.
Division by the common factor gives an odd divisor of each exceptional n. -/
theorem eq25_reduced_modulus (r C : ℕ) (hC : 0 < C) :
    let s := oddRad r / Nat.gcd (oddRad r) C
    Odd s ∧ (∀ n, r ∣ C * n → s ∣ n) ∧ oddRad r ≤ s * C := by
  let d := oddRad r
  let g := Nat.gcd d C
  have hd : Odd d := by
    apply Nat.odd_iff.mpr
    apply Nat.two_dvd_ne_zero.mp
    intro h
    obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    obtain ⟨hp', hp2⟩ := mem_filter.mp hp
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hp')).mp h2
    omega
  have hdiv : d ∣ r :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd r)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hC
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  refine ⟨Odd.of_dvd_nat hd (Nat.div_dvd_of_dvd hgd), fun n hn => ?_, ?_⟩
  · apply (Nat.div_dvd_iff_dvd_mul hgd hg).2
    exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr (hdiv.trans hn)
  · calc d = d / g * g := (Nat.div_mul_cancel hgd).symm
         _ ≤ d / g * C := Nat.mul_le_mul_left _ (Nat.le_of_dvd hC (Nat.gcd_dvd_right _ _))

/-- LEAF. Class MEDIUM. P0045 page 6, the remark after display 10, and
pages 6 and 7, displays 11 to 14. The binary major arc estimates on the
full window with uniformly growing odd radicals imply the complex bound
for all positive k. The binary estimates are the only analytic input. -/
theorem eq25_major_of_growing_radicals
    (h : ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (Cstar C1 : ℕ) (B : ℝ) (g : ℝ → ℝ), 1 ≤ Cstar ∧
        Tendsto g atTop atTop ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
          ∃ P : ℝ, PRange X P ∧ ∃ rs : Finset ℕ, rs.card ≤ C1 ∧
            (∀ r ∈ rs, g X ≤ oddRad r) ∧
            (∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X →
              (∀ r ∈ rs, ¬ r ∣ Cstar * n) →
                |(RM X P n).re - n * sing n| ≤ η * n * sing n) ∧
            (∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X →
              |(RM X P n).re| ≤ B * n * sing n)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_binary_estimates
  obtain ⟨η0, hη0, H⟩ := h
  refine ⟨η0, hη0, fun η hη hηsmall => ?_⟩
  obtain ⟨C, K, B, g, hC, hg, X0, HX⟩ := H η hη hηsmall
  refine ⟨K, |B|, abs_nonneg _, fun r0 => ?_⟩
  obtain ⟨Xg, HG⟩ := eventually_atTop.mp (hg.eventually_ge_atTop ((r0 : ℝ) * C))
  refine ⟨max X0 Xg, fun X hX => ?_⟩
  obtain ⟨P, hP, rs, hcard, hr, hgood, hall⟩ := HX X ((le_max_left _ _).trans hX)
  let s (r : ℕ) := oddRad r / Nat.gcd (oddRad r) C
  refine ⟨P, hP, rs.image s, card_image_le.trans hcard, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hrmem, rfl⟩ := mem_image.mp hq
    have hs := eq25_reduced_modulus r C hC
    refine ⟨hs.1, ?_⟩
    have hlow := (HG X ((le_max_right _ _).trans hX)).trans (hr r hrmem)
    have hnat : r0 * C ≤ oddRad r := by exact_mod_cast hlow
    exact Nat.le_of_mul_le_mul_right (hnat.trans hs.2.2) hC
  · intro n he hlo hhi hnone
    exact hgood n he hlo hhi fun r hrmem hd =>
      hnone _ (mem_image_of_mem s hrmem) ((eq25_reduced_modulus r C hC).2.1 n hd)
  · intro n he hlo hhi _
    exact (hall n he hlo hhi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n)) (Lemma62Port.sing_nonneg' n))

/-- LEAF. Class MEDIUM. P0045 page 3, the arcs in display 4.
With the same allowed denominators, widening the normalized arc radius by d
adds total length at most twice the denominator cutoff times d. -/
theorem eq25_major_arc_width {X Y P Q : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hQ : 0 < Q) (hcut : ⌊P⌋₊ = ⌊Q⌋₊) (hwidth : P / X ≤ Q / Y) :
    majorArcs X P ⊆ majorArcs Y Q ∧
      volume.real (majorArcs Y Q \ majorArcs X P) ≤ 2 * ⌊P⌋₊ * (Q / Y - P / X) := by
  classical
  let u := P / X
  let v := Q / Y
  let K := ⌊P⌋₊
  have hKle : (K : ℝ) ≤ P := Nat.floor_le hP.le
  have hKle' : (K : ℝ) ≤ Q := by simpa only [K, hcut] using Nat.floor_le hQ.le
  have hrX {q : ℕ} (hq : 1 ≤ q) : 1 / ((q : ℝ) * (X / P)) = u / q := by
    dsimp [u]
    field_simp
  have hrY {q : ℕ} (hq : 1 ≤ q) : 1 / ((q : ℝ) * (Y / Q)) = v / q := by
    dsimp [v]
    field_simp
  have hrad (q : ℕ) : u / q ≤ v / q :=
    div_le_div_of_nonneg_right hwidth (Nat.cast_nonneg q)
  constructor
  · rintro α ⟨q, a, hq, hqP, ha, haq, hcop, hlo, hhi⟩
    refine ⟨q, a, hq, ?_, ha, haq, hcop, ?_, ?_⟩
    · exact (by exact_mod_cast (Nat.le_floor hqP) : (q : ℝ) ≤ K).trans hKle'
    · rw [hrX hq] at hlo
      rw [hrY hq]
      linarith only [hlo, hrad q]
    · rw [hrX hq] at hhi
      rw [hrY hq]
      linarith only [hhi, hrad q]
  let E (q a : ℕ) := Set.Icc ((a : ℝ) / q - v / q) (a / q - u / q) ∪
    Set.Icc ((a : ℝ) / q + u / q) (a / q + v / q)
  let U := ⋃ q ∈ Icc 1 K, ⋃ a ∈ Icc 1 q, E q a
  have hcmp : IsCompact U := by
    apply (Icc 1 K).finite_toSet.isCompact_biUnion
    intro q _
    apply (Icc 1 q).finite_toSet.isCompact_biUnion
    intro a _
    exact isCompact_Icc.union isCompact_Icc
  have hsub : majorArcs Y Q \ majorArcs X P ⊆ U := by
    rintro α ⟨⟨q, a, hq, hqQ, ha, haq, hcop, hlo, hhi⟩, hout⟩
    have hqK : q ≤ K := by simpa only [K, hcut] using Nat.le_floor hqQ
    have hqP := (show (q : ℝ) ≤ K by exact_mod_cast hqK).trans hKle
    rw [hrY hq] at hlo hhi
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨hq, hqK⟩,
      Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨ha, haq⟩, ?_⟩⟩⟩⟩
    by_cases hleft : α ≤ (a : ℝ) / q - u / q
    · exact Or.inl ⟨hlo, hleft⟩
    · refine Or.inr ⟨?_, hhi⟩
      by_contra! hin
      apply hout
      exact ⟨q, a, hq, hqP, ha, haq, hcop, by rw [hrX hq]; linarith,
        by rw [hrX hq]; exact hin.le⟩
  have hE (q a : ℕ) : volume.real (E q a) ≤ 2 * (v - u) / q := by
    apply (measureReal_union_le _ _).trans
    rw [Real.volume_real_Icc_of_le (sub_le_sub_left (hrad q) _),
      Real.volume_real_Icc_of_le (add_le_add_right (hrad q) _)]
    ring_nf
    exact le_rfl
  calc
    _ ≤ volume.real U := measureReal_mono hsub hcmp.measure_lt_top.ne
    _ ≤ ∑ q ∈ Icc 1 K, ∑ a ∈ Icc 1 q, volume.real (E q a) :=
      (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun q _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _q ∈ Icc 1 K, 2 * (v - u) := by
      apply sum_le_sum
      intro q hq
      apply (sum_le_sum fun a _ => hE q a).trans
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := (mem_Icc.mp hq).1; omega)
      simp [hq0, mul_div_cancel₀, mul_comm]
    _ = _ := by simp [u, v, K]; ring

/-- LEAF. Class MEDIUM. P0045 page 3, displays 4 and 5.
Rounding X down leaves the prime sum fixed. With the same P the change
in the binary integral is bounded uniformly in the frequency by O of P squared. -/
theorem eq25_binary_round_down {X P : ℝ} (hX : 2 ≤ X) (hP : 0 < P)
    (hPY : P ≤ (⌊X⌋₊ : ℝ)) (n : ℕ) :
    ‖RM X P n - RM (⌊X⌋₊ : ℝ) P n‖ ≤ 2 * (Real.log 4 + 4) ^ 2 * P ^ 2 := by
  classical
  let Y : ℝ := ⌊X⌋₊
  have hY : 0 < Y := hP.trans_le hPY
  have hYX : Y ≤ X := Nat.floor_le (by linarith)
  have hgap : X - Y ≤ 1 := by linarith [Nat.lt_floor_add_one X]
  obtain ⟨hsub, hlen⟩ := eq25_major_arc_width (X := X) (Y := Y) (by linarith) hY hP hP rfl
    (div_le_div_of_nonneg_left hP.le hY hYX)
  let F (α : ℝ) := Sx Y α ^ 2 * e (-(n * α))
  have hS (α : ℝ) : Sx X α = Sx Y α := by simp [Sx, Y]
  have heq : RM X P n = ∫ α in majorArcs X P, F α := by
    unfold RM F
    simp_rw [hS]
  have hbound := eq25_arc_enclosure hP hPY
  have hint : IntegrableOn F (majorArcs Y P) := by
    apply IntegrableOn.mono_set _ hbound
    apply Continuous.integrableOn_Icc
    unfold F Sx e
    fun_prop
  have hlenfin : volume (majorArcs Y P \ majorArcs X P) < ⊤ :=
    (measure_mono (Set.sdiff_subset.trans hbound)).trans_lt isCompact_Icc.measure_lt_top
  let C := Real.log 4 + 4
  have hnorm (α : ℝ) : ‖F α‖ ≤ (C * Y) ^ 2 := by
    have hs : ‖Sx Y α‖ ≤ Chebyshev.psi Y := by
      apply (MinorBessel.norm_Sx_le Y α).trans_eq
      rw [← MinorBessel.sum_vonMangoldt_eq_psi, MinorBessel.sum_range_succ_eq_Icc _ (by simp)]
    have hpsi := hs.trans (Chebyshev.psi_le_const_mul_self hY.le)
    simpa [F, norm_mul, norm_pow, MinorBessel.norm_e, C] using
      pow_le_pow_left₀ (norm_nonneg _) hpsi 2
  rw [norm_sub_rev, heq]
  change ‖(∫ α in majorArcs Y P, F α) - ∫ α in majorArcs X P, F α‖ ≤ _
  rw [← setIntegral_sdiff (MinorBessel.measurableSet_majorArcs X P) hint hsub]
  apply (norm_setIntegral_le_of_norm_le_const hlenfin fun α _ => hnorm α).trans
  apply (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)).trans
  have hid : (C * Y) ^ 2 * (2 * (⌊P⌋₊ : ℝ) * (P / Y - P / X)) =
      2 * C ^ 2 * ⌊P⌋₊ * P * (Y / X) * (X - Y) := by
    field_simp
  rw [hid]
  have hC : 0 ≤ 2 * C ^ 2 * ⌊P⌋₊ * P := by positivity
  calc
    _ ≤ 2 * C ^ 2 * ⌊P⌋₊ * P * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 hYX) hC)
        hgap (sub_nonneg.mpr hYX) (by positivity)
    _ ≤ _ := by
      simp only [mul_one]
      rw [pow_two P, ← mul_assoc]
      gcongr
      exact Nat.floor_le hP.le

/-- LEAF. Class MEDIUM. P0045 page 3 and page 6, display 11.
Rounding the scale at fixed admissible P costs arbitrarily little relative
to the binary main term throughout the even half window. -/
theorem eq25_floor_relative_error {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P → ∀ n : ℕ,
      Even n → X / 2 ≤ n →
      ‖RM X P n - RM (⌊X⌋₊ : ℝ) P n‖ ≤ ε * n * sing n := by
  let C := 2 * (Real.log 4 + 4) ^ 2
  have hc0 := R3AsympClean.twoC0_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.18)).eventually_ge_atTop
      (max 2 (2 * C / (ε * twoC0))))
  refine ⟨max 4 Y, ?_⟩
  intro X hX P hp n he hn
  have h4 := (le_max_left 4 Y).trans hX
  have hXp : 0 < X := by linarith
  have hg := hY X ((le_max_right _ _).trans hX)
  have hpos : 0 < P := (Real.rpow_pos_of_pos hXp _).trans_le hp.1
  have hx82 : 0 < X ^ (0.82 : ℝ) := Real.rpow_pos_of_pos hXp _
  have hmul : X ^ (0.18 : ℝ) * X ^ (0.82 : ℝ) = X := by
    rw [← Real.rpow_add hXp, show (0.18 : ℝ) + 0.82 = 1 by norm_num, Real.rpow_one]
  have hp82 : P ^ 2 ≤ X ^ (0.82 : ℝ) := by
    calc P ^ 2 ≤ (X ^ (0.41 : ℝ)) ^ 2 := pow_le_pow_left₀ hpos.le hp.2 2
         _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num
  have hpY : P ≤ (⌊X⌋₊ : ℝ) := by
    have h2 : 2 * X ^ (0.82 : ℝ) ≤ X := by
      exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hg) hx82.le).trans_eq hmul
    have hh := hp.2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by norm_num : (0.41 : ℝ) ≤ 0.82))
    linarith [Nat.lt_floor_add_one X]
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn; linarith
  have hs : twoC0 ≤ sing n := by
    rw [eq2_proof n he hn0]
    apply le_mul_of_one_le_right hc0.le
    apply Finset.one_le_prod₀
    intro p hp'
    have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp').2
    exact (one_le_div (by linarith)).2 (by linarith)
  have hcost : 2 * C ≤ X ^ (0.18 : ℝ) * (ε * twoC0) :=
    (div_le_iff₀ (mul_pos hε hc0)).1 ((le_max_right _ _).trans hg)
  apply (eq25_binary_round_down (by linarith) hpos hpY n).trans
  change C * P ^ 2 ≤ _
  apply (mul_le_mul_of_nonneg_left hp82 (by dsimp [C]; positivity)).trans
  have hm := mul_le_mul_of_nonneg_right hcost hx82.le
  have hlow := mul_le_mul_of_nonneg_left hn (mul_pos hε hc0).le
  have hbound := mul_le_mul_of_nonneg_left hs (mul_nonneg hε.le (Nat.cast_nonneg n))
  calc C * X ^ (0.82 : ℝ) ≤ (ε * twoC0) * (X / 2) := by
         linear_combination hm / 2 + ε * twoC0 * hmul / 2
       _ ≤ (ε * twoC0) * n := hlow
       _ ≤ _ := by linarith only [hbound]

/-- LEAF. Class MEDIUM. P0045 pages 3, 6 and 7, displays 4 and 11 to 14.
Integer scale estimates suffice if their P also clears the lower endpoint
at the next integer. The allowance is explicit in the hypothesis. -/
theorem eq25_major_of_integer_binary
    (h : ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ r0 : ℕ, ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
        ∃ P : ℝ, ((Y : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (Y : ℝ) ^ (0.41 : ℝ) ∧
          ∃ E : Finset ℕ, E.card ≤ K ∧ (∀ s ∈ E, Odd s ∧ r0 ≤ s) ∧
            (∀ n : ℕ, Even n → (Y : ℝ) / 2 ≤ n → n ≤ Y → (∀ s ∈ E, ¬ s ∣ n) →
              |(RM Y P n).re - n * sing n| ≤ η * n * sing n) ∧
            (∀ n : ℕ, Even n → (Y : ℝ) / 2 ≤ n → n ≤ Y → (∃ s ∈ E, s ∣ n) →
              |(RM Y P n).re| ≤ A * n * sing n)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  apply eq25_major_of_binary_estimates
  obtain ⟨η0, hη0, H⟩ := h
  refine ⟨min η0 1, lt_min hη0 one_pos, ?_⟩
  intro η hη hm
  have hε : 0 < η / 2 := by positivity
  obtain ⟨K, A, hA, HA⟩ := H (η / 2) hε (by linarith [lt_min_iff.mp hm])
  obtain ⟨Z, hZ⟩ := eq25_floor_relative_error hε
  refine ⟨K, A + 1, by linarith, fun r0 => ?_⟩
  obtain ⟨Y0, hY0⟩ := HA r0
  refine ⟨max Z Y0, fun X hX => ?_⟩
  let Y := ⌊X⌋₊
  have hYX : (Y : ℝ) ≤ X := Nat.floor_le ((Nat.cast_nonneg Y0).trans ((le_max_right _ _).trans hX))
  obtain ⟨P, hp, hq, E, hK, hE, hg, hb⟩ := hY0 Y (Nat.le_floor ((le_max_right _ _).trans hX))
  have hpr : PRange X P :=
    ⟨(Real.rpow_le_rpow ((Nat.cast_nonneg Y).trans hYX) (Nat.lt_floor_add_one X).le (by norm_num)).trans hp,
      hq.trans (Real.rpow_le_rpow (Nat.cast_nonneg Y) hYX (by norm_num))⟩
  have hd (n : ℕ) (he : Even n) (hn : X / 2 ≤ n) :
      |(RM X P n).re - (RM Y P n).re| ≤ η / 2 * n * sing n :=
    (Complex.abs_re_le_norm (RM X P n - RM Y P n)).trans (hZ X ((le_max_left _ _).trans hX) P hpr n he hn)
  refine ⟨P, hpr, E, hK, hE, ?_, ?_⟩
  · intro n he hn hu hs
    have Hn := hg n he (by linarith) (Nat.le_floor hu) hs
    exact (abs_sub_le _ _ _).trans (by linarith only [hd n he hn, Hn])
  · intro n he hn hu hs
    have Hn := hb n he (by linarith) (Nat.le_floor hu) hs
    have hη1 := (lt_min_iff.mp hm).2
    have hweight := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (Lemma62Port.sing_nonneg' n)
    have hab : |(RM X P n).re| ≤ |(RM X P n).re - (RM Y P n).re| + |(RM Y P n).re| := by
      simpa only [sub_zero] using abs_sub_le (RM X P n).re (RM Y P n).re 0
    nlinarith only [Hn, hab, hd n he hn, mul_nonneg (show 0 ≤ 1 - η / 2 by linarith) hweight]

/-- LEAF. Class MEDIUM. Pintz 2018 page 9, Theorem 1, and pages 33 and 34,
displays 10.5 and 10.6. The interval for P has room for integer rounding
and both finite avoidance conditions at the same P. -/
theorem eq25_integer_parameter_with_gaps :
    ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∀ {ι : Type*} [Fintype ι] (K : ℕ),
      Fintype.card ι ≤ K + 1 → ∀ (r : ι → ℕ), (∀ i, 0 < r i) → ∀ γ : ι → ℝ,
      let ε₀ := (1 / 200 : ℝ) / (10 * ((K : ℝ) + 1) ^ 2)
      ∃ P : ℝ, ((Y : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (Y : ℝ) ^ (0.41 : ℝ) ∧
        (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
          (Nat.lcm (r i) (r j) : ℝ) ≤ P * (Y : ℝ) ^ (-ε₀)) ∧
        (∀ i, |γ i| ≤ P / r i * (Y : ℝ) ^ ε₀ → |γ i| ≤ P / r i * (Y : ℝ) ^ (-4 * ε₀)) := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 200 : ℝ))).eventually_ge_atTop 2)
  refine ⟨max 2 ⌈Z⌉₊, ?_⟩
  intro Y hY ι _ K hK r hr γ
  have htwo : 2 ≤ Y := (le_max_left _ _).trans hY
  have hy : 1 < (Y : ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hy0 : 0 < (Y : ℝ) := by linarith
  have hlarge := hZ Y ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 2 ⌈Z⌉₊).trans hY)))
  obtain ⟨P, hlo, hhi, hpair, hheight⟩ := pintz_major_parameter758
    (P₀ := (Y : ℝ) ^ (0.41 : ℝ)) hy (Real.rpow_pos_of_pos hy0 _)
    (by norm_num : 0 < (1 / 200 : ℝ)) K hK r hr γ
  refine ⟨P, le_trans ?_ hlo, hhi, hpair, hheight⟩
  calc ((Y : ℝ) + 1) ^ (0.4 : ℝ) ≤ (2 * (Y : ℝ)) ^ (0.4 : ℝ) :=
         Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
       _ = (2 : ℝ) ^ (0.4 : ℝ) * (Y : ℝ) ^ (0.4 : ℝ) :=
         Real.mul_rpow (by norm_num) hy0.le
       _ ≤ (Y : ℝ) ^ (1 / 200 : ℝ) * (Y : ℝ) ^ (0.4 : ℝ) := by
         gcongr
         have h2 : (2 : ℝ) ^ (0.4 : ℝ) ≤ 2 := by
           simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
             (by norm_num : (0.4 : ℝ) ≤ 1)
         exact h2.trans hlarge
       _ = _ := by rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; norm_num

/-- LEAF. Class MEDIUM. P0045 pages 5 and 6, Lemma 4.1 and display 11.
Removing the pole pair leaves K times the sum of K and two correction pairs.
A bound on each generalized singular series gives the stated additive error. -/
theorem eq25_formula_pair_error {K n : ℕ} {X H T P ε : ℝ} (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hX : Real.exp (2 * H) ≤ X) (hε : 0 ≤ ε)
    (ρ : Fin (K + 1) → ℂ) (Sg : Fin (K + 1) → Fin (K + 1) → ℂ)
    (hρ0 : ρ 0 = 1) (hρ : ∀ i, ρ i = 1 ∨ ∃ z ∈ EZero X H T P, ρ i = z.2.2)
    (hS0 : Sg 0 0 = (sing n : ℂ)) (hS : ∀ i j, (i, j) ≠ (0, 0) → ‖Sg i j‖ ≤ ε) :
    let F := fun i j => Sg i j * Aw i * Aw j *
      (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
        (n : ℂ) ^ (ρ i + ρ j - 1)
    ‖RM X P n - ((n : ℂ) * sing n)‖ ≤
      ‖RM X P n - ∑ i, ∑ j, F i j‖ + (K : ℝ) * (K + 2) * ε * Real.pi * n := by
  classical
  intro F
  let I := Fin (K + 1) × Fin (K + 1)
  let z : I := (0, 0)
  let f (p : I) := F p.1 p.2
  have hzero : f z = (n : ℂ) * sing n := by
    have hg : Complex.Gamma (1 + 1) = 1 := by simpa using Complex.Gamma_nat_eq_factorial 1
    simp [f, z, F, hρ0, hS0, Aw, hg, mul_comm]
  have hnorm (p : I) (hp : p ≠ z) : ‖f p‖ ≤ ε * (Real.pi * n) := by
    have hA (i : Fin (K + 1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
    have hΓ := Gamma373.explicit_formula_pair_bound hH hX (hρ p.1) (hρ p.2)
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    calc ‖f p‖ = ‖Sg p.1 p.2‖ *
           ‖(Complex.Gamma (ρ p.1) * Complex.Gamma (ρ p.2) / Complex.Gamma (ρ p.1 + ρ p.2)) *
             (n : ℂ) ^ (ρ p.1 + ρ p.2 - 1)‖ := by simp [f, F, hA]; ring
         _ ≤ _ := mul_le_mul (hS _ _ hp) (by simpa using hΓ) (norm_nonneg _) hε
  have hsum : (∑ i, ∑ j, F i j) = ∑ p : I, f p := by
    simpa [I, f] using (Fintype.sum_prod_type (fun p : I => F p.1 p.2)).symm
  have hdiff : (∑ i, ∑ j, F i j) - (n : ℂ) * sing n = ∑ p ∈ univ.erase z, f p := by
    rw [hsum, ← hzero]
    exact (sum_erase_eq_sub (f := f) (mem_univ z)).symm
  apply (norm_sub_le_norm_sub_add_norm_sub (RM X P n) (∑ i, ∑ j, F i j) ((n : ℂ) * sing n)).trans
  apply add_le_add le_rfl
  rw [hdiff]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun p hp => hnorm p (mem_erase.mp hp).1).trans
  have hcard : (univ.erase z).card + 1 = (K + 1) * (K + 1) := by
    simp [I, Fintype.card_prod]
  have hc : ((univ.erase z).card : ℝ) + 1 = ((K : ℝ) + 1) * (K + 1) := by exact_mod_cast hcard
  simp only [sum_const, nsmul_eq_mul]
  have he : ((univ.erase z).card : ℝ) = (K : ℝ) * (K + 2) := by nlinarith only [hc]
  rw [he]
  exact le_of_eq (by ring)

/-- LEAF. Class MEDIUM. P0045 pages 5 and 6, Lemma 4.1 and Corollary 4.2.
At fixed formula data the same binary integral has a relative main term
off the exceptional divisors and an absolute bound at every input.
The explicit formula remainder is kept in both conclusions. -/
theorem eq25_binary_bounds_from_formula {K n C : ℕ} {X H T P ε D : ℝ} (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hX : Real.exp (2 * H) ≤ X) (hε : 0 ≤ ε)
    (r : Fin (K + 1) → ℕ) (ρ : Fin (K + 1) → ℂ) (Sg : Fin (K + 1) → Fin (K + 1) → ℂ)
    (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
    (hρ0 : ρ 0 = 1) (hρ : ∀ i, ρ i = 1 ∨ ∃ z ∈ EZero X H T P, ρ i = z.2.2)
    (hS0 : Sg 0 0 = (sing n : ℂ)) (hS : ∀ i j, ‖Sg i j‖ ≤ sing n)
    (hsmall : ∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < ε ^ (-3 : ℤ)) →
      ‖Sg i j‖ ≤ ε)
    (hrem : ‖RM X P n - ∑ i, ∑ j, Sg i j * Aw i * Aw j *
        (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
        (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ D) :
    ((∀ i, i ≠ 0 → ¬ r i ∣ C * n) → ‖RM X P n - ((n : ℂ) * sing n)‖ ≤
      D + (K : ℝ) * (K + 2) * ε * Real.pi * n) ∧
    ‖RM X P n‖ ≤ D + (1 + (K : ℝ) * (K + 2) * Real.pi) * n * sing n := by
  have hsn := Lemma62Port.sing_nonneg' n
  constructor
  · intro hgood
    apply (eq25_formula_pair_error hn hH hX hε ρ Sg hρ0 hρ hS0 ?_).trans
    · exact add_le_add hrem le_rfl
    · intro i j hij
      apply hsmall
      rintro ⟨hi, hj, _⟩
      by_cases h : i = 0
      · exact hgood j (fun h' => hij (Prod.ext h h')) hj
      · exact hgood i h hi
  · have he := eq25_formula_pair_error hn hH hX hsn ρ Sg hρ0 hρ hS0 (fun i j _ => hS i j)
    have hmain : ‖(n : ℂ) * sing n‖ = (n : ℝ) * sing n := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsn]
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (RM X P n) ((n : ℂ) * sing n) 0
    rw [sub_zero, sub_zero, hmain] at htriangle
    linarith only [htriangle, he.trans (add_le_add hrem le_rfl)]

/-- LEAF. Class EASY. P0045 page 5, Lemma 4.1, and page 6, display 11.
The two absolute truncation errors in the printed formula have arbitrarily
small relative cost on the half window, with H and T fixed before X. -/
theorem eq25_choose_truncation {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (B H0 T0 : ℝ) :
    ∃ H T : ℝ, max 1 H0 ≤ H ∧ max 1 T0 ≤ T ∧
      ∀ X : ℝ, 0 ≤ X → ∀ n : ℕ, 1 ≤ n → Even n → X / 2 ≤ n →
        B * (X * Real.exp (-c * H) + X / √T) ≤ η * n * sing n := by
  have hc0 := R3AsympClean.twoC0_pos
  let M := max 1 (4 * (|B| + 1) / (η * twoC0))
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := by linarith
  let H := max (max 1 H0) (Real.log M / c)
  let T := max (max 1 T0) (M ^ 2)
  refine ⟨H, T, le_max_left _ _, le_max_left _ _, ?_⟩
  have he : Real.exp (-c * H) ≤ 1 / M := by
    rw [neg_mul, Real.exp_neg, one_div]
    apply inv_anti₀ hMp
    rw [← Real.log_le_iff_le_exp hMp]
    exact (div_le_iff₀ hc).mp (le_max_right _ _ : Real.log M / c ≤ H) |>.trans_eq (mul_comm _ _)
  have ht : M ≤ √T := (Real.le_sqrt hMp.le (by dsimp [T]; positivity)).mpr (le_max_right _ _)
  have hb : 2 * (|B| / M) ≤ η * twoC0 / 2 := by
    have h := (div_le_iff₀ (mul_pos hη hc0)).mp
      (le_max_right _ _ : 4 * (|B| + 1) / (η * twoC0) ≤ M)
    rw [mul_div_assoc', div_le_iff₀ hMp]
    nlinarith only [h]
  intro X hX n hn hnEven hwin
  have hs : twoC0 ≤ sing n := by
    rw [eq2_proof n hnEven (by omega)]
    apply le_mul_of_one_le_right hc0.le
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  have hpiece := add_le_add (mul_le_mul_of_nonneg_left he hX)
    (div_le_div_of_nonneg_left hX hMp ht)
  calc B * (X * Real.exp (-c * H) + X / √T) ≤ |B| * (X * (1 / M) + X / M) :=
         mul_le_mul (le_abs_self _) hpiece (by positivity) (abs_nonneg _)
       _ = (2 * (|B| / M)) * X := by ring
       _ ≤ (η * twoC0 / 2) * X := mul_le_mul_of_nonneg_right hb hX
       _ = η * (X / 2) * twoC0 := by ring
       _ ≤ η * n * sing n := mul_le_mul (mul_le_mul_of_nonneg_left hwin hη.le) hs hc0.le (by positivity)

/-- LEAF. Class EASY. P0045 pages 5 and 6 and Pintz 2018 page 9.
Truncation absorbs a remainder with the singular series weight as well
as an absolute remainder. One choice works for the entire half window. -/
theorem eq25_choose_weighted_truncation {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (B H0 T0 : ℝ) :
    ∃ H T : ℝ, max 1 H0 ≤ H ∧ max 1 T0 ≤ T ∧
      ∀ X : ℝ, 0 ≤ X → ∀ n : ℕ, 1 ≤ n → Even n → X / 2 ≤ n →
        B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) ≤ η * n * sing n := by
  have hc0 := R3AsympClean.twoC0_pos
  have hs2 : sing 2 = twoC0 := by
    rw [eq2_proof 2 (by decide) (by decide)]
    simp [Nat.prime_two.primeFactors, filter_singleton]
  let ε := η / (1 + twoC0)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨H, T, hH, hT, hrem⟩ := eq25_choose_truncation hc hε B H0 T0
  refine ⟨H, T, hH, hT, ?_⟩
  intro X hX n hn hne hwin
  have hconst := hrem 4 (by norm_num) 2 (by decide) (by decide) (by norm_num)
  rw [hs2] at hconst
  have hnorm : B * (X * Real.exp (-c * H) + X / √T) ≤ ε * (X / 2) * twoC0 := by
    convert mul_le_mul_of_nonneg_right hconst (show 0 ≤ X / 4 by positivity) using 1 <;> ring
  have hbase := hrem X hX n hn hne hwin
  have hweight := mul_le_mul_of_nonneg_right hnorm (Lemma62Port.sing_nonneg' n)
  have hscale := mul_le_mul_of_nonneg_right hwin (mul_nonneg (mul_nonneg hε.le hc0.le)
    (Lemma62Port.sing_nonneg' n))
  have hid : ε * (1 + twoC0) = η := div_mul_cancel₀ _ (by positivity)
  rw [← hid]
  linarith only [hbase, hweight, hscale]

/-- LEAF. Class MEDIUM. P0045 pages 5 to 7, Lemma 4.1 and displays 9 to 14.
An explicit formula on the half window suffices when its indexed family is
bounded before the small coefficient cutoff is chosen and its odd radicals
grow uniformly. The remainder allows one plus the singular series as a weight. All estimates use the same family and arc parameter. -/
theorem eq25_major_of_wide_formula
    (hformula : ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ M : ℕ, ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (g : ℝ → ℝ), 1 ≤ C ∧
          Tendsto g atTop atTop ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
            ∃ P : ℝ, PRange X P ∧ ∃ K : ℕ, K ≤ M ∧
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P ∧ g X ≤ oddRad (r i)) ∧
                ∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ) ∧
                  ‖RM X P n - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                    (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
                      (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_growing_radicals
  obtain ⟨c, B, H0, T0, hc, HF⟩ := hformula
  refine ⟨1, one_pos, ?_⟩
  intro η hη hη1
  obtain ⟨H, T, hH, hT, hrem⟩ := eq25_choose_weighted_truncation hc (half_pos hη) B H0 T0
  obtain ⟨M, δ0, hδ0, HM⟩ := HF H T hH hT
  let A := (M : ℝ) * (M + 2) * Real.pi
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc0 := R3AsympClean.twoC0_pos
  let δ := min (δ0 / 2) (η * twoC0 / (2 * (A + 1)))
  have hδ : 0 < δ := lt_min (half_pos hδ0) (by positivity)
  have hδsmall : δ < δ0 := (min_le_left _ _).trans_lt (by linarith)
  have hcost : δ * A ≤ η * twoC0 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp
      (min_le_right (δ0 / 2) (η * twoC0 / (2 * (A + 1))))
    change δ * (2 * (A + 1)) ≤ η * twoC0 at hh
    nlinarith only [hh, hδ]
  obtain ⟨C, g, hC, hg, X0, HX⟩ := HM δ hδ hδsmall
  refine ⟨C, M, A + 2, g, hC, hg, max X0 (max 2 (Real.exp (2 * H))), ?_⟩
  intro X hX
  have hmax := (le_max_right X0 (max 2 (Real.exp (2 * H)))).trans hX
  have hx2 := (le_max_left _ _).trans hmax
  have hxH := (le_max_right _ _).trans hmax
  obtain ⟨P, hp, K, hK, r, χ, ρ, cond, Sg, _, hρ0, hzero, hdata⟩ :=
    HX X ((le_max_left _ _).trans hX)
  let E := (univ.erase (0 : Fin (K + 1))).image r
  have hρ (i) : ρ i = 1 ∨ ∃ z ∈ EZero X H T P, ρ i = z.2.2 := by
    by_cases hi : i = 0
    · exact Or.inl (hi ▸ hρ0)
    · exact Or.inr ⟨⟨r i, χ i, ρ i⟩, (hzero i hi).1, rfl⟩
  have hKM : (K : ℝ) * (K + 2) * Real.pi ≤ A := by
    have hik : (K : ℝ) ≤ M := by exact_mod_cast hK
    dsimp [A]
    gcongr
  refine ⟨P, hp, E, card_image_le.trans (by simpa using hK), ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    exact (hzero i (mem_erase.mp hi).1).2
  have hb (n : ℕ) (he : Even n) (hlo : X / 2 ≤ n) (hhi : (n : ℝ) ≤ X) := by
    have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    obtain ⟨hs0, hs, hsmall, happrox⟩ := hdata n he hlo hhi
    exact eq25_binary_bounds_from_formula hn ((le_max_left 1 H0).trans hH) hxH hδ.le
      r ρ (fun i j => Sg i j n) cond hρ0 hρ hs0 hs hsmall
      (happrox.trans (hrem X (by linarith) n hn he hlo))
  constructor
  · intro n he hlo hhi hgood
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hlo; linarith
    have hs : twoC0 ≤ sing n := by
      rw [eq2_proof n he hn0]
      apply le_mul_of_one_le_right hc0.le
      apply Finset.one_le_prod₀
      intro p hp'
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp').2
      exact (one_le_div (by linarith)).2 (by linarith)
    have hbin := (hb n he hlo hhi).1 (fun i hi => hgood (r i) (mem_image_of_mem r (mem_erase.mpr ⟨hi, mem_univ _⟩)))
    have hpair := mul_le_mul_of_nonneg_left hKM hδ.le
    have hcs := hpair.trans hcost
    have hscale := mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg n)
    have hweight := mul_le_mul_of_nonneg_left hs (mul_nonneg hη.le (Nat.cast_nonneg n))
    have hr := Complex.abs_re_le_norm (RM X P n - (n : ℂ) * sing n)
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, zero_mul, sub_zero] at hr
    exact hr.trans (hbin.trans (by linarith only [hscale, hweight]))
  · intro n he hlo hhi
    apply (Complex.abs_re_le_norm _).trans ((hb n he hlo hhi).2.trans ?_)
    let w := (n : ℝ) * sing n
    have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Lemma62Port.sing_nonneg' _)
    have ha := mul_le_mul_of_nonneg_right hKM hw
    have hηw := mul_le_mul_of_nonneg_right (show η / 2 ≤ 1 by linarith) hw
    dsimp [w] at ha hηw
    linarith only [ha, hηw]

open Classical in
/-- LEAF. Class EASY. P0045 pages 4 and 5, display 8 and Lemma 4.1. On the admissible
arc range the Jutila count gives one integer bound before the family is
selected. Repeated indices are charged to their actual multiplicities. -/
theorem eq25_index_count_on_admissible (hc : JutilaBound)
    {H T : ℝ} (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ M : ℕ, ∃ X0 : ℝ, ∀ X P : ℝ, X0 ≤ X → PRange X P →
      ∀ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ i, i ≠ 0 → z i ∈ EZero X H T P) →
        (∀ w, ((univ.erase (0 : Fin (K + 1))).filter fun i => z i = w).card ≤
          analyticOrderNatAt (Lfun w.2.1) w.2.2) → K ≤ M := by
  classical
  obtain ⟨B, _, hB⟩ := indexed_zero_count_of_jutila780.{0} hc
  obtain ⟨Xc, hcount⟩ := hB H T hH hT
  obtain ⟨Xt, ht⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop T)
  refine ⟨⌈B * (H + 1) * Real.exp (4 * H)⌉₊, max Xc (max Xt 1), ?_⟩
  intro X P hx hp K z hz hfib
  have hmax := (le_max_right Xc (max Xt 1)).trans hx
  have hX : 1 ≤ X := (le_max_right Xt _).trans hmax
  have hTP := (ht X ((le_max_left Xt _).trans hmax)).trans hp.1
  have hPX : P ≤ √X := by
    rw [Real.sqrt_eq_rpow]
    exact hp.2.trans (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
  have hb := hcount X P ((le_max_left _ _).trans hx) hTP hPX
    (univ.erase (0 : Fin (K + 1))) z (fun i hi => hz i (mem_erase.mp hi).1)
    (fun w _ => hfib w)
  have hk : (K : ℝ) ≤ B * (H + 1) * Real.exp (4 * H) := by simpa using hb
  exact_mod_cast hk.trans (Nat.le_ceil _)

open Classical in
/-- LEAF. Class MEDIUM. P0045 pages 4 to 7 and Pintz 2018 page 9.
The Jutila estimate supplies the uniform family size for the major arc
route if the explicit formula charges each occurrence to its zero order. -/
theorem eq25_major_of_counted_formula (hc : JutilaBound)
    (hformula : ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (g : ℝ → ℝ), 1 ≤ C ∧
          Tendsto g atTop atTop ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
            ∃ P : ℝ, PRange X P ∧ ∃ K : ℕ,
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P ∧ g X ≤ oddRad (r i)) ∧
                (∀ w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) ∧
                ∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ) ∧
                  ‖RM X P n - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                    (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
                      (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_wide_formula
  obtain ⟨c, B, H0, T0, hcpos, hf⟩ := hformula
  refine ⟨c, B, H0, T0, hcpos, ?_⟩
  intro H T hH hT
  obtain ⟨M, Xc, hcount⟩ := eq25_index_count_on_admissible hc
    ((le_max_left 1 H0).trans hH) ((le_max_left 1 T0).trans hT)
  obtain ⟨δ0, hδ0, hδ⟩ := hf H T hH hT
  refine ⟨M, δ0, hδ0, ?_⟩
  intro δ hpos hsmall
  obtain ⟨C, g, hC, hg, X0, hx⟩ := hδ δ hpos hsmall
  refine ⟨C, g, hC, hg, max X0 Xc, ?_⟩
  intro X hX
  obtain ⟨P, hp, K, r, χ, ρ, cond, Sg, hr, hρ, hz, hmult, hdata⟩ :=
    hx X ((le_max_left _ _).trans hX)
  let z (i : Fin (K + 1)) : Σ q : ℕ, DirichletCharacter ℂ q × ℂ := ⟨r i, χ i, ρ i⟩
  have hK := hcount X P ((le_max_right _ _).trans hX) hp K z
    (fun i hi => (hz i hi).1) hmult
  exact ⟨P, hp, K, hK, r, χ, ρ, cond, Sg, hr, hρ, hz, hdata⟩

open AddCircle LeanLab.ExceptionalSet.PintzAlthofer2026Bessel in
/-- LEAF. Class EASY. P0045 page 3 and Pintz ELAZ pages 243 and 245.
Parseval on any unit interval for the native phase and complex weights. -/
theorem eq25_interval_energy (M : ℕ) (a : ℕ → ℂ) (s : ℝ) :
    ∫ α in s..s + 1, ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2 =
      ∑ m ∈ range (M + 1), ‖a m‖ ^ 2 := by
  let F (α : ℝ) := ∑ m ∈ range (M + 1), a m * e (m * α)
  change (∫ α in s..s + 1, ‖F α‖ ^ 2) = _
  rw [← MinorBessel.integral_norm_sq_liftIoc]
  have h : liftIoc 1 s F = trig a M := by
    funext t
    let y := (equivIoc 1 s t : ℝ)
    have ht : (y : AddCircle (1 : ℝ)) = t := coe_equivIoc
    change F y = trig a M t
    rw [← ht]
    unfold F trig
    refine sum_congr rfl fun m _ => ?_
    rw [fourier_coe_apply]
    unfold e
    congr 2
    push_cast
    ring
  rw [h, LeanLab.ExceptionalSet.PintzAlthofer2026Sup.parseval_trig]

/-- LEAF. Class EASY. P0045 page 3, display 4. The fixed enclosure for all
major arcs costs at most three full Fourier periods. -/
theorem eq25_enclosure_energy (M : ℕ) (a : ℕ → ℂ) :
    ∫ α in Set.Icc (-1 : ℝ) 2, ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2 =
      3 * ∑ m ∈ range (M + 1), ‖a m‖ ^ 2 := by
  let F (α : ℝ) := ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2
  have hF : Continuous F := by
    dsimp [F]
    unfold e
    fun_prop
  change (∫ α in Set.Icc _ _, F α) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h (s : ℝ) : (∫ α in s..s + 1, F α) = _ := eq25_interval_energy M a s
  have h1 := h (-1)
  have h2 := h 0
  have h3 := h 1
  norm_num at h1 h2 h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 2)
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _), h1, h2, h3]
  ring

/-- LEAF. Class MEDIUM. P0045 page 3 and Pintz ELAZ pages 243 and 245.
Replacing any finite prime weights changes the binary arc integral by
a bound in terms of the squared coefficient errors and squared sums. -/
theorem eq25_binary_energy_stability {X P t : ℝ} (hP : 0 < P) (hPX : P ≤ X)
    (ht : 0 < t) (M n : ℕ) (a b : ℕ → ℂ) :
    let F := fun (w : ℕ → ℂ) (α : ℝ) => ∑ m ∈ range (M + 1), w m * e (m * α)
    ‖(∫ α in majorArcs X P, F a α ^ 2 * e (-(n * α))) -
      ∫ α in majorArcs X P, F b α ^ 2 * e (-(n * α))‖ ≤
        (3 / 2 : ℝ) * (t * ∑ m ∈ range (M + 1), ‖a m - b m‖ ^ 2 +
          t⁻¹ * ∑ m ∈ range (M + 1), ‖a m + b m‖ ^ 2) := by
  intro F
  let d := fun m => a m - b m
  let u := fun m => a m + b m
  have hF (w) : Continuous (F w) := by
    dsimp [F, e]
    fun_prop
  have hsub := eq25_arc_enclosure hP hPX
  have hint (w) : IntegrableOn (fun α : ℝ => F w α ^ 2 * e (-(n * α))) (majorArcs X P) := by
    have hh := (hF w).pow 2
    exact (hh.mul (MinorBessel.continuous_e.comp ((continuous_const.mul continuous_id).neg))).integrableOn_Icc.mono_set hsub
  rw [← integral_sub (hint a) (hint b)]
  have heq (α : ℝ) : F a α ^ 2 * e (-(n * α)) - F b α ^ 2 * e (-(n * α)) =
      F d α * F u α * e (-(n * α)) := by
    have hd : F d α = F a α - F b α := by simp [F, d, sub_mul, sum_sub_distrib]
    have hu : F u α = F a α + F b α := by simp [F, u, add_mul, sum_add_distrib]
    rw [hd, hu]
    ring
  simp_rw [heq]
  calc
    _ ≤ ∫ α in majorArcs X P, ‖F d α * F u α * e (-(n * α))‖ := norm_integral_le_integral_norm _
    _ = ∫ α in majorArcs X P, ‖F d α‖ * ‖F u α‖ := by simp_rw [norm_mul, MinorBessel.norm_e, mul_one]
    _ ≤ ∫ α in Set.Icc (-1 : ℝ) 2, ‖F d α‖ * ‖F u α‖ := by
      apply setIntegral_mono_set ((hF d).norm.mul (hF u).norm).integrableOn_Icc
      · exact Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · exact hsub.eventuallyLE
    _ ≤ ∫ α in Set.Icc (-1 : ℝ) 2, (t * ‖F d α‖ ^ 2 + t⁻¹ * ‖F u α‖ ^ 2) / 2 := by
      apply setIntegral_mono_on ((hF d).norm.mul (hF u).norm).integrableOn_Icc
        (((continuous_const.mul ((hF d).norm.pow 2)).add
          (continuous_const.mul ((hF u).norm.pow 2))).div_const 2).integrableOn_Icc measurableSet_Icc
      intro α _
      have hsq := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg (t * ‖F d α‖ - ‖F u α‖))
      change ‖F d α‖ * ‖F u α‖ ≤ (t * ‖F d α‖ ^ 2 + t⁻¹ * ‖F u α‖ ^ 2) / 2
      nlinarith [show t⁻¹ * (t * ‖F d α‖ - ‖F u α‖) ^ 2 =
        t * ‖F d α‖ ^ 2 - 2 * ‖F d α‖ * ‖F u α‖ + t⁻¹ * ‖F u α‖ ^ 2 by field_simp; ring]
    _ = _ := by
      rw [integral_div, integral_add, integral_const_mul, integral_const_mul,
        eq25_enclosure_energy M d, eq25_enclosure_energy M u]
      · ring
      · exact (continuous_const.mul ((hF d).norm.pow 2)).integrableOn_Icc
      · exact (continuous_const.mul ((hF u).norm.pow 2)).integrableOn_Icc

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 page 3 and Pintz ELAZ pages 243 and 245.
Deleting prime powers and primes up to Y costs at most the displayed
coefficient energy. The bound applies to every nonnegative real cutoff. -/
theorem eq25_prime_cutoff_energy {X : ℕ} (hX : 1 ≤ X) {Y : ℝ} (hY : 0 ≤ Y) :
    let w := fun m : ℕ => if m.Prime ∧ Y < m then Λ m else 0
    (∑ m ∈ range (X + 1), (Λ m - w m) ^ 2) ≤
      Real.log X * (2 * √X * Real.log X + Y * Real.log X) ∧
    (∑ m ∈ range (X + 1), (Λ m + w m) ^ 2) ≤ 24 * X * Real.log X := by
  intro w
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL := Real.log_natCast_nonneg X
  have h0 (m : ℕ) : 0 ≤ w m := by dsimp [w]; split_ifs <;> positivity
  have hw (m : ℕ) : w m ≤ Λ m := by dsimp [w]; split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  have hlog {m : ℕ} (hm : m ∈ Icc 1 X) : Λ m ≤ Real.log X := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (mem_Icc.mp hm).1 : (0 : ℝ) < m) (by exact_mod_cast (mem_Icc.mp hm).2))
  have hdiff (m) (hm : m ∈ Icc 1 X) : Λ m - w m ≤
      (if ¬ m.Prime then Λ m else 0) + (if (m : ℝ) ≤ Y then Real.log X else 0) := by
    by_cases hp : m.Prime <;> by_cases hy : Y < m <;>
      simp [w, hp, hy, not_le.mpr, le_of_not_gt, hlog hm, hL]
  have hsmall : (∑ m ∈ Icc 1 X, if (m : ℝ) ≤ Y then Real.log X else 0) ≤ Y * Real.log X := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    have hsub : (Icc 1 X).filter (fun m : ℕ => (m : ℝ) ≤ Y) ⊆ Icc 1 ⌊Y⌋₊ :=
      fun m hm => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, Nat.le_floor (mem_filter.mp hm).2⟩
    have hh := card_le_card hsub
    simp at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hY)
  have hnp : (∑ m ∈ Icc 1 X, if ¬ m.Prime then Λ m else 0) = Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    rfl
  have hsum := sum_le_sum hdiff
  rw [sum_add_distrib, hnp] at hsum
  have hpsi := Chebyshev.psi_sub_theta_le hX1
  constructor
  · rw [MinorBessel.sum_range_succ_eq_Icc _ (by simp [w])]
    calc _ ≤ ∑ m ∈ Icc 1 X, Real.log X * (Λ m - w m) := by
               apply sum_le_sum
               intro m hm
               rw [sq]
               exact mul_le_mul_of_nonneg_right (by linarith [hlog hm, h0 m]) (sub_nonneg.mpr (hw m))
         _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith) hL
  · have hsumSq := MinorBessel.sum_vonMangoldt_sq_le hX1
    rw [Nat.floor_natCast] at hsumSq
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc _ ≤ ∑ m ∈ range (X + 1), 4 * Λ m ^ 2 := by
               apply sum_le_sum
               intro m _
               dsimp [w]
               split_ifs <;> nlinarith [sq_nonneg (ArithmeticFunction.vonMangoldt m)]
         _ ≤ _ := by
             rw [← mul_sum]
             have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg X)) hL
             linarith

/-- LEAF. Class EASY. Pintz ELAZ pages 243 and 245 and P0045 page 5.
A logarithmic balancing parameter absorbs both coefficient energies for
each fixed positive exponent in the lower prime cutoff. -/
theorem eq25_absorb_cutoff_energy {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ D U : ℝ,
      D ≤ Real.log x * (2 * √x * Real.log x + x ^ (1 - ε) * Real.log x) →
      U ≤ 24 * x * Real.log x →
      (3 / 2 : ℝ) * (Real.log x ^ 3 * D + (Real.log x ^ 3)⁻¹ * U) ≤ η * x := by
  let δ := min ε (1 / 2 : ℝ)
  let κ := η / 6
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 5 hδ).bound hκ,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (24 / κ)), eventually_ge_atTop (1 : ℝ)]
    with x h5 hL hx
  let L := Real.log x
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hxpos : 0 < x := by linarith
  have hpow : L ^ 5 ≤ κ * x ^ δ := by
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hLpos.le 5),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), L] using h5
  have hs : √x ≤ x ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith [min_le_right ε (1 / 2 : ℝ)]
  have he := Real.rpow_le_rpow_of_exponent_le hx
    (show 1 - ε ≤ 1 - δ by linarith [min_le_left ε (1 / 2 : ℝ)])
  have hmid := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxpos.le (1 - δ))
  have hid : x ^ (1 - δ) * x ^ δ = x := by rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
  have hprod : x ^ (1 - δ) * L ^ 5 ≤ κ * x := by
    calc _ ≤ x ^ (1 - δ) * (κ * x ^ δ) := hmid
         _ = κ * (x ^ (1 - δ) * x ^ δ) := by ring
         _ = κ * x := by rw [hid]
  have hA := (mul_le_mul_of_nonneg_right hs (pow_nonneg hLpos.le 5)).trans hprod
  have hB := (mul_le_mul_of_nonneg_right he (pow_nonneg hLpos.le 5)).trans hprod
  have h24 := (div_le_iff₀ hκ).mp ((le_max_right 1 (24 / κ)).trans hL)
  have h24' : 24 ≤ κ * L ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (mul_nonneg hκ.le hLpos.le)]
  intro D U hD hU
  change D ≤ L * (2 * √x * L + x ^ (1 - ε) * L) at hD
  change U ≤ 24 * x * L at hU
  have hd := mul_le_mul_of_nonneg_left hD (pow_nonneg hLpos.le 3)
  have hu : (L ^ 3)⁻¹ * U ≤ κ * x := by
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hLpos 3)]
    have h := mul_le_mul_of_nonneg_right h24' (mul_nonneg hxpos.le hLpos.le)
    linarith only [hU, h]
  change 3 / 2 * (L ^ 3 * D + (L ^ 3)⁻¹ * U) ≤ η * x
  have hk : η * x = 6 * (κ * x) := by dsimp [κ]; ring
  rw [hk]
  linarith only [hd, hu, hA, hB]

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 page 3, display 4, and Pintz ELAZ pages 243 and 245.
Replacing the full von Mangoldt sum by the primes above X to the power
one minus epsilon costs arbitrarily little compared with X. The estimate
is uniform in the frequency and every positive arc parameter up to X. -/
theorem eq25_prime_cutoff_transfer {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P → P ≤ X → ∀ n : ℕ,
      ‖RM X P n - ∫ α in majorArcs X P,
        (∑ m ∈ range (⌊X⌋₊ + 1), ((if m.Prime ∧ X ^ (1 - ε) < m
          then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α))‖ ≤ η * X := by
  filter_upwards [eq25_absorb_cutoff_energy hε hη, eventually_ge_atTop (2 : ℝ)]
    with X hbal hX
  intro P hP hPX n
  let w (m : ℕ) : ℝ := if m.Prime ∧ X ^ (1 - ε) < m then Λ m else 0
  have hY : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hYX := Nat.floor_le (by linarith : 0 ≤ X)
  have hlog : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)) hYX
  obtain ⟨hd, hu⟩ := eq25_prime_cutoff_energy hY (Real.rpow_nonneg (by linarith : 0 ≤ X) (1 - ε))
  have hLX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hD := hd.trans (show Real.log (⌊X⌋₊ : ℝ) *
      (2 * √(⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) + X ^ (1 - ε) * Real.log (⌊X⌋₊ : ℝ)) ≤
      Real.log X * (2 * √X * Real.log X + X ^ (1 - ε) * Real.log X) by
        have hL := Real.log_natCast_nonneg ⌊X⌋₊
        have hpow := Real.rpow_nonneg (by linarith : 0 ≤ X) (1 - ε)
        gcongr)
  have hU := hu.trans (show 24 * (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) ≤ 24 * X * Real.log X by
    have hL := Real.log_natCast_nonneg ⌊X⌋₊
    gcongr)
  have hfinal := hbal _ _ hD hU
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hstab := eq25_binary_energy_stability hP hPX (pow_pos hL 3) ⌊X⌋₊ n
    (fun m => (Λ m : ℂ)) (fun m => (w m : ℂ))
  have hS (α : ℝ) : (∑ m ∈ range (⌊X⌋₊ + 1), (Λ m : ℂ) * e (m * α)) = Sx X α := by
    rw [MinorBessel.sum_range_succ_eq_Icc _ (by simp)]
    rfl
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hstab
  simp_rw [hS] at hstab
  exact hstab.trans hfinal

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 pages 3 and 6 to 7, and Pintz ELAZ pages 243 and 245.
Natural scale binary estimates for the truncated prime sum imply the
full real scale major arc estimate. The same arc parameter is retained. -/
theorem eq25_major_of_integer_cutoff_binary :
    let R := fun (ε : ℝ) (Y : ℕ) (P : ℝ) (n : ℕ) => ∫ α in majorArcs Y P,
      (∑ m ∈ range (Y + 1), ((if m.Prime ∧ (Y : ℝ) ^ (1 - ε) < m then Λ m else 0 : ℝ) : ℂ) *
        e (m * α)) ^ 2 * e (-(n * α))
    (∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ r0 : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
        ∃ P : ℝ, ((Y : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (Y : ℝ) ^ (0.41 : ℝ) ∧
          ∃ E : Finset ℕ, E.card ≤ K ∧ (∀ s ∈ E, Odd s ∧ r0 ≤ s) ∧
            (∀ n : ℕ, Even n → (Y : ℝ) / 2 ≤ n → n ≤ Y → (∀ s ∈ E, ¬ s ∣ n) →
              |(R ε Y P n).re - n * sing n| ≤ η * n * sing n) ∧
            (∀ n : ℕ, Even n → (Y : ℝ) / 2 ≤ n → n ≤ Y → (∃ s ∈ E, s ∣ n) →
              |(R ε Y P n).re| ≤ A * n * sing n)) →
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  intro R h
  apply eq25_major_of_integer_binary
  obtain ⟨η0, hη0, hf⟩ := h
  refine ⟨η0, hη0, ?_⟩
  intro η hη hh
  have hc0 := R3AsympClean.twoC0_pos
  obtain ⟨K, A, hA, hsrc⟩ := hf (η / 2) (half_pos hη) (by linarith)
  refine ⟨K, A + η / 2, by linarith, ?_⟩
  intro r0
  obtain ⟨ε, hε, Y0, HY⟩ := hsrc r0
  have hcut := tendsto_natCast_atTop_atTop.eventually
    (eq25_prime_cutoff_transfer hε (show 0 < η * twoC0 / 4 by positivity))
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hcut
  refine ⟨max 2 (max Y0 Y1), ?_⟩
  intro Y hY
  have hy2 : 2 ≤ Y := (le_max_left _ _).trans hY
  have hmax := (le_max_right 2 (max Y0 Y1)).trans hY
  obtain ⟨P, hPl, hPu, E, hK, hE, hgood, hbad⟩ := HY Y ((le_max_left _ _).trans hmax)
  have hP : 0 < P := (Real.rpow_pos_of_pos (by positivity : 0 < (Y : ℝ) + 1) _).trans_le hPl
  have hpY : P ≤ (Y : ℝ) := by
    calc _ ≤ (Y : ℝ) ^ (0.41 : ℝ) := hPu
         _ ≤ (Y : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
         _ = _ := Real.rpow_one _
  have hdiff (n : ℕ) (he : Even n) (hlo : (Y : ℝ) / 2 ≤ n) :
      |(RM Y P n).re - (R ε Y P n).re| ≤ η / 2 * n * sing n := by
    have hn : n ≠ 0 := by
      rintro rfl
      have hy : (2 : ℝ) ≤ Y := by exact_mod_cast hy2
      norm_num at hlo
      linarith
    have hs : twoC0 ≤ sing n := by
      rw [eq2_proof n he hn]
      apply le_mul_of_one_le_right hc0.le
      refine one_le_prod₀ fun p hp => ?_
      have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
      exact (one_le_div (by linarith)).2 (by linarith)
    have hm := hY1 Y ((le_max_right _ _).trans hmax) P hP hpY n
    rw [Nat.floor_natCast] at hm
    have hr := Complex.abs_re_le_norm (RM Y P n - R ε Y P n)
    have hmul := mul_le_mul_of_nonneg_left hlo (mul_nonneg hη.le hc0.le)
    have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg hη.le (Nat.cast_nonneg n))
    exact hr.trans (hm.trans (by linarith only [hmul, hs']))
  refine ⟨P, hPl, hPu, E, hK, hE, ?_, ?_⟩
  · intro n he hlo hhi havoid
    exact (abs_sub_le _ (R ε Y P n).re _).trans (by linarith only [hdiff n he hlo, hgood n he hlo hhi havoid])
  · intro n he hlo hhi hhit
    have hh' := abs_sub_le (RM Y P n).re (R ε Y P n).re 0
    simp only [sub_zero] at hh'
    linarith only [hh', hdiff n he hlo, hbad n he hlo hhi hhit]

open Asymptotics in
/-- LEAF. Class MEDIUM. Iwaniec 1974 page 97 and P0045 page 6.
At a fixed upper bound for the radical the logarithmic denominator
is sublinear in the logarithm of the scale. -/
theorem eq25_fixed_radical_sublinear (A : ℝ) :
    (fun u : ℝ => 40000 * (A + (u * Real.log u) ^ (3 / 4 : ℝ))) =o[atTop] (fun u : ℝ => u) := by
  have h := (isBigO_refl (fun u : ℝ => u) atTop).mul_isLittleO
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))
  have hprod : (fun u : ℝ => u * Real.log u) =o[atTop] (fun u : ℝ => u ^ (4 / 3 : ℝ)) := by
    apply h.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    change u * u ^ (1 / 3 : ℝ) = u ^ (4 / 3 : ℝ)
    calc _ = u ^ (1 : ℝ) * u ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add hu]; norm_num
  have hpow : (fun u : ℝ => (u * Real.log u) ^ (3 / 4 : ℝ)) =o[atTop] (fun u : ℝ => u) := by
    apply (hprod.rpow (by norm_num : (0 : ℝ) < 3 / 4)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => Real.rpow_nonneg hu _)).congr'
      (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [← Real.rpow_mul hu]
    norm_num
  exact ((isLittleO_const_id_atTop A).add hpow).const_mul_left 40000

/-- LEAF. Class MEDIUM. Iwaniec 1974 page 97, Theorem 2, and P0045 page 6.
The corrected zero free region excludes every fixed bound on the odd
radical. Real characters use conductor classification and finiteness. -/
theorem eq25_small_radicals_eventually_empty
    (hreg : ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
        let l := Real.log ((r : ℝ) * (|s.im| + 3))
        1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
          s.re → Lfun χ s ≠ 0)
    {H T : ℝ} (hH : 1 ≤ H) (hT : 1 ≤ T) (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, PRange X P → ∀ z ∈ EZero X H T P, A < oddRad z.1 := by
  classical
  have hHp : 0 < H := by linarith
  obtain ⟨b, hb⟩ := Decomp407a.bounded_moduli_empty H T (8 * A)
  let Z := Real.log (2 * (A : ℝ))
  have ho := (eq25_fixed_radical_sublinear Z).bound (by positivity : (0 : ℝ) < 1 / (8 * H))
  have hlim : Tendsto (fun X : ℝ => 4 * Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually ho, eventually_ge_atTop b, eventually_ge_atTop (T + 3),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hsmall hXb hXT hLX
  intro P hp z hz
  by_contra ha
  have hrad := le_of_not_gt ha
  by_cases hr : ∀ a, (z.2.1 a).im = 0
  · have hh := realPrimitiveModulus z.1 hz.1 z.2.1 hz.2.2.1 hr
    have hr8 : z.1 ≤ 8 * A := by omega
    have hx : z ∈ EZero X H T (8 * A) :=
      ⟨hz.1, by exact_mod_cast hr8, hz.2.2⟩
    rw [hb X _ hXb le_rfl] at hx
    exact hx.elim
  push Not at hr
  let l := Real.log ((z.1 : ℝ) * (|z.2.2.im| + 3))
  let B := 40000 * (Real.log (2 * (oddRad z.1 : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))
  have hq : (1 : ℝ) ≤ z.1 := by exact_mod_cast hz.1
  have hX : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hl1 : 1 ≤ l := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (z.1 : ℝ) * (|z.2.2.im| + 3))).mpr
    have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ |z.2.2.im| + 3 by positivity)
    linarith [Real.exp_one_lt_d9, abs_nonneg z.2.2.im]
  have hrX : (z.1 : ℝ) ≤ X := hz.2.1.trans (hp.2.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (0.41 : ℝ) ≤ 1)))
  have hlX : l ≤ 2 * Real.log X := by
    have hh := Real.log_le_log (by positivity : 0 < (z.1 : ℝ) * (|z.2.2.im| + 3))
      (mul_le_mul hrX (by linarith [hz.2.2.2.2.2] : |z.2.2.im| + 3 ≤ X) (by positivity) hXp.le)
    rwa [Real.log_mul hXp.ne' hXp.ne', ← two_mul] at hh
  have hr0 : 0 < oddRad z.1 := Finset.prod_pos fun p hp' => by
    have := (mem_filter.mp hp').2
    omega
  have hR : (1 : ℝ) ≤ oddRad z.1 := by exact_mod_cast hr0
  have hB : 0 < B := by
    dsimp [B]
    have hlog : 0 < Real.log (2 * (oddRad z.1 : ℝ)) := Real.log_pos (by linarith)
    have hlogl : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
    positivity
  have hmag : B ≤ 40000 * (Z + ((4 * Real.log X) * Real.log (4 * Real.log X)) ^ (3 / 4 : ℝ)) := by
    dsimp [B, Z]
    have hlogl : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
    have haR : (oddRad z.1 : ℝ) ≤ A := by exact_mod_cast hrad
    have hl4 : l ≤ 4 * Real.log X := by linarith
    have h2l : 2 * l ≤ 4 * Real.log X := by linarith
    have harg := mul_le_mul hl4 (Real.log_le_log (by linarith) h2l) hlogl (by linarith)
    have hpow := Real.rpow_le_rpow (mul_nonneg (by linarith) hlogl) harg (by norm_num : 0 ≤ (3 / 4 : ℝ))
    have hfirst := Real.log_le_log (by linarith : 0 < 2 * (oddRad z.1 : ℝ))
      (mul_le_mul_of_nonneg_left haR (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hbsmall : B ≤ (1 / (8 * H)) * (4 * Real.log X) := by
    apply hmag.trans
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 4 * Real.log X)] using hsmall
  have hzero : z.2.2.re ≤ 1 - 1 / B := le_of_not_gt fun hw =>
    (hreg z.1 hz.1 z.2.1 hz.2.2.1 hr z.2.2 hw) hz.2.2.2.1
  have hrecip : 1 / B ≤ H / Real.log X := by linarith [hz.2.2.2.2.1]
  have hh := (div_le_div_iff₀ hB (by linarith : 0 < Real.log X)).mp hrecip
  have hxH : H * (1 / (8 * H) * (4 * Real.log X)) = Real.log X / 2 := by field_simp; ring
  have hmul := mul_le_mul_of_nonneg_left hbsmall hHp.le
  linarith only [hh, hmul, hxH, hLX]

/-- LEAF. Class EASY. P0045 pages 6 and 7.
The least exceptional odd radical and the floor of the scale give one
growth function valid for all admissible choices of the parameter. -/
theorem eq25_radical_growth_envelope {H T : ℝ}
    (h : ∀ A : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, PRange X P →
      ∀ z ∈ EZero X H T P, A < oddRad z.1) :
    ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧
      ∀ X P : ℝ, PRange X P → ∀ z ∈ EZero X H T P, g X ≤ oddRad z.1 := by
  classical
  let S (X : ℝ) : Set ℕ := {r | r = ⌊X⌋₊ ∨ ∃ P : ℝ, PRange X P ∧
    ∃ z ∈ EZero X H T P, r = oddRad z.1}
  have hne (X : ℝ) : (S X).Nonempty := ⟨⌊X⌋₊, Or.inl rfl⟩
  refine ⟨fun X => (sInf (S X) : ℕ), tendsto_atTop.2 ?_, ?_⟩
  · intro a
    filter_upwards [h ⌈a⌉₊, eventually_ge_atTop (⌈a⌉₊ : ℝ)] with X hA hX
    have hlow : ⌈a⌉₊ ≤ sInf (S X) := by
      apply le_csInf (hne X)
      intro r hr
      rcases hr with hr | ⟨P, hp, z, hz, rfl⟩
      · subst r
        exact Nat.le_floor hX
      · exact (hA P hp z hz).le
    exact (Nat.le_ceil a).trans (by exact_mod_cast hlow)
  · intro X P hp z hz
    change (↑(sInf (S X)) : ℝ) ≤ ↑(oddRad z.1)
    exact_mod_cast (Nat.sInf_le (s := S X) (m := oddRad z.1) (Or.inr ⟨P, hp, z, hz, rfl⟩))

/-- LEAF. Class EASY. Pintz 2018 page 9.
At fixed height a power saving fits under the exponential error. -/
theorem eq25_absorb_formula_power (D : ℝ) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, D * X ^ (1 - σ) ≤ η * X := by
  filter_upwards [(tendsto_rpow_atTop hσ).eventually_ge_atTop (D / η),
    eventually_gt_atTop (0 : ℝ)] with X hpow hX
  rw [Real.rpow_sub hX, Real.rpow_one, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hX σ)]
  have h := (div_le_iff₀ hη).mp hpow
  calc D * X ≤ (X ^ σ * η) * X := mul_le_mul_of_nonneg_right h hX.le
       _ = _ := by ring

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class EASY. P0045 page 3 and Pintz 2018 pages 9 and 37.
The same cutoff and power saving transfer works for any proposed value
of the finite explicit sum and the relative remainder. -/
theorem eq25_cutoff_formula_remainder {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (B D c H T : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P → P ≤ X → ∀ (n : ℕ) (z : ℂ),
      ‖(∫ α in majorArcs X P,
        (∑ m ∈ range (⌊X⌋₊ + 1), ((if m.Prime ∧ X ^ (1 - ε) < m
          then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α))) - z‖ ≤
        B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) →
      ‖RM X P n - z‖ ≤ (B + 2) * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) := by
  have he := Real.exp_pos (-c * H)
  filter_upwards [eq25_prime_cutoff_transfer hε he, eq25_absorb_formula_power D hσ he,
    eventually_ge_atTop (0 : ℝ)] with X hcut hpow hX
  intro P hP hPX n z hz
  have hw : X * Real.exp (-c * H) ≤ (1 + sing n) * (X * Real.exp (-c * H) + X / √T) := by
    have hpos : 0 ≤ X / √T := by positivity
    have hnon : 0 ≤ X * Real.exp (-c * H) + X / √T := by positivity
    nlinarith only [hpos, mul_nonneg (Lemma62Port.sing_nonneg' n) hnon]
  have h := (norm_sub_le_norm_sub_add_norm_sub (RM X P n) _ z).trans
    (add_le_add (hcut P hP hPX n) hz)
  exact h.trans (by nlinarith only [hw, hpow])

/-- LEAF. Class EASY. Pintz 2018 page 5, displays 1.20 to 1.22.
For the later relative coefficient bound the correction acquires the
same singular series as the main term. Only divisibility is needed. -/
theorem eq25_binary_relative_coefficients {K n C : ℕ} {X H T P ε D : ℝ} (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hX : Real.exp (2 * H) ≤ X) (hε : 0 ≤ ε)
    (r : Fin (K + 1) → ℕ) (ρ : Fin (K + 1) → ℂ) (Sg : Fin (K + 1) → Fin (K + 1) → ℂ)
    (hρ0 : ρ 0 = 1) (hρ : ∀ i, ρ i = 1 ∨ ∃ z ∈ EZero X H T P, ρ i = z.2.2)
    (hS0 : Sg 0 0 = (sing n : ℂ)) (hS : ∀ i j, ‖Sg i j‖ ≤ sing n)
    (hsmall : ∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n) →
      ‖Sg i j‖ ≤ ε * sing n)
    (hrem : ‖RM X P n - ∑ i, ∑ j, Sg i j * Aw i * Aw j *
        (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
        (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ D) :
    ((∀ i, i ≠ 0 → ¬ r i ∣ C * n) → ‖RM X P n - ((n : ℂ) * sing n)‖ ≤
      D + (K : ℝ) * (K + 2) * (ε * sing n) * Real.pi * n) ∧
    ‖RM X P n‖ ≤ D + (1 + (K : ℝ) * (K + 2) * Real.pi) * n * sing n := by
  have hsn := Lemma62Port.sing_nonneg' n
  constructor
  · intro hgood
    apply (eq25_formula_pair_error hn hH hX (mul_nonneg hε hsn) ρ Sg hρ0 hρ hS0 ?_).trans
    · exact add_le_add hrem le_rfl
    · intro i j hij
      apply hsmall
      rintro ⟨hi, hj⟩
      by_cases h : i = 0
      · exact hgood j (fun h' => hij (Prod.ext h h')) hj
      · exact hgood i h hi
  · have he := eq25_formula_pair_error hn hH hX hsn ρ Sg hρ0 hρ hS0 (fun i j _ => hS i j)
    have hmain : ‖(n : ℂ) * sing n‖ = (n : ℝ) * sing n := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsn]
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (RM X P n) ((n : ℂ) * sing n) 0
    rw [sub_zero, sub_zero, hmain] at htriangle
    linarith only [htriangle, he.trans (add_le_add hrem le_rfl)]

set_option maxHeartbeats 1500000 in
open Classical in
open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 pages 4 to 7, Iwaniec 1974 page 97,
Pintz ELAZ pages 243 and 245 and Pintz 2018 page 9.
An indexed formula for the truncated prime sum suffices with the Jutila
count and the corrected zero free region. The cutoff and the power saving
can depend on the chosen thresholds. -/
theorem eq25_major_of_truncated_formula (hc : JutilaBound)
    (hreg : ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
        let l := Real.log ((r : ℝ) * (|s.im| + 3))
        1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
          s.re → Lfun χ s ≠ 0)
    (hformula : ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (ε σ D : ℝ), 1 ≤ C ∧
          0 < ε ∧ 0 < σ ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
            ∃ P : ℝ, PRange X P ∧ ∃ K : ℕ,
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) ∧
                (∀ w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) ∧
                ∀ n : ℕ, Even n → X / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ) ∧
                  ‖( ∫ α in majorArcs X P,
        (∑ m ∈ range (⌊X⌋₊ + 1), ((if m.Prime ∧ X ^ (1 - ε) < m
          then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α)) ) - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                    (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
                      (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_counted_formula hc
  obtain ⟨c, B, H0, T0, hcpos, hf⟩ := hformula
  refine ⟨c, B + 2, H0, T0, hcpos, ?_⟩
  intro H T hH hT
  obtain ⟨g, hg, hrad⟩ := eq25_radical_growth_envelope
    (eq25_small_radicals_eventually_empty hreg ((le_max_left 1 H0).trans hH)
      ((le_max_left 1 T0).trans hT))
  obtain ⟨δ0, hδ0, hδ⟩ := hf H T hH hT
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hpos hsmall
  obtain ⟨C, ε, σ, D, hC, hε, hσ, X0, hx⟩ := hδ δ hpos hsmall
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (eq25_cutoff_formula_remainder hε hσ B D c H T)
  refine ⟨C, g, hC, hg, max X0 (max 1 Y), ?_⟩
  intro X hX
  obtain ⟨P, hp, K, r, χ, ρ, cond, Sg, hr, hρ, hz, hmult, hdata⟩ :=
    hx X ((le_max_left _ _).trans hX)
  have h1 : 1 ≤ X := (le_max_left 1 Y).trans ((le_max_right _ _).trans hX)
  have hcut := hY X ((le_max_right 1 Y).trans ((le_max_right _ _).trans hX))
  have hXp : 0 < X := by linarith
  have hP : 0 < P := (Real.rpow_pos_of_pos hXp _).trans_le hp.1
  have hPX : P ≤ X := hp.2.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.41 : ℝ) ≤ 1))
  refine ⟨P, hp, K, r, χ, ρ, cond, Sg, hr, hρ, fun i hi => ⟨hz i hi, hrad X P hp _ (hz i hi)⟩,
    hmult, ?_⟩
  intro n hn hlo hhi
  obtain ⟨h00, hsg, hδsg, happrox⟩ := hdata n hn hlo hhi
  refine ⟨h00, hsg, hδsg, ?_⟩
  exact hcut P hP hPX n _ happrox

set_option maxHeartbeats 2000000 in
open Classical in
open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 pages 3 to 7 and Pintz 2018 pages 5, 9 and 37.
An integer scale formula with the relative generalized singular series bound
suffices. Its parameter clears the lower endpoint for the next integer.
The zero count and the corrected Iwaniec region are separate inputs. -/
theorem eq25_major_of_integer_relative_formula (hc : JutilaBound)
    (hreg : ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
        let l := Real.log ((r : ℝ) * (|s.im| + 3))
        1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
          s.re → Lfun χ s ≠ 0)
    (hformula : ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (ε σ D : ℝ), 1 ≤ C ∧
          0 < ε ∧ 0 < σ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧ ∃ K : ℕ,
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) ∧
                (∀ w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) ∧
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ * sing n) ∧
                  ‖(∫ α in majorArcs X P,
        (∑ m ∈ range (X + 1), ((if m.Prime ∧ (X : ℝ) ^ (1 - ε) < m
          then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α))) - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                    (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
                      (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_integer_binary
  obtain ⟨c, B, H0, T0, hcpos, hf⟩ := hformula
  refine ⟨1, one_pos, ?_⟩
  intro η hη hη1
  obtain ⟨H, T, hH, hT, hrem⟩ := eq25_choose_weighted_truncation hcpos (half_pos hη) (B + 2) H0 T0
  have hH1 := (le_max_left 1 H0).trans hH
  have hT1 := (le_max_left 1 T0).trans hT
  obtain ⟨M, Xm, hcount⟩ := eq25_index_count_on_admissible hc hH1 hT1
  obtain ⟨δ0, hδ0, hδ⟩ := hf H T hH hT
  let A := (M : ℝ) * (M + 2) * Real.pi
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := min (δ0 / 2) (η / (2 * (A + 1)))
  have hpos : 0 < δ := lt_min (half_pos hδ0) (by positivity)
  have hsmall : δ < δ0 := (min_le_left _ _).trans_lt (by linarith)
  have hcost : δ * A ≤ η / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp
      (min_le_right (δ0 / 2) (η / (2 * (A + 1))))
    change δ * (2 * (A + 1)) ≤ η at hh
    nlinarith only [hh, hpos]
  obtain ⟨C, ε, σ, D, hC, hε, hσ, Y0, hY⟩ := hδ δ hpos hsmall
  obtain ⟨Xc, hcut⟩ := eventually_atTop.1 (eq25_cutoff_formula_remainder hε hσ B D c H T)
  refine ⟨M, A + 2, by positivity, ?_⟩
  intro r0
  obtain ⟨Xr, hrad⟩ := eventually_atTop.1 (eq25_small_radicals_eventually_empty hreg hH1 hT1 (r0 * C))
  let Xt := max 2 (max (Real.exp (2 * H)) (max Xm (max Xc Xr)))
  refine ⟨max Y0 ⌈Xt⌉₊, ?_⟩
  intro Y hlarge
  have hY0 := (le_max_left Y0 _).trans hlarge
  have ht : Xt ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Y0 _).trans hlarge)
  have h2 : 2 ≤ (Y : ℝ) := (le_max_left _ _).trans ht
  have hzH : Real.exp (2 * H) ≤ (Y : ℝ) := le_trans (le_max_left _ _) ((le_max_right _ _).trans ht)
  have hlow : max Xm (max Xc Xr) ≤ (Y : ℝ) := le_trans (le_max_right _ _) ((le_max_right _ _).trans ht)
  have hm := (le_max_left _ _).trans hlow
  have hcx := (le_max_left Xc Xr).trans ((le_max_right _ _).trans hlow)
  have hrx := (le_max_right Xc Xr).trans ((le_max_right _ _).trans hlow)
  obtain ⟨P, hp0, hp1, K, r, χ, ρ, cond, Sg, _, hρ0, hz, hmult, hdata⟩ := hY Y hY0
  have hp : PRange Y P := ⟨(Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)).trans hp0, hp1⟩
  have hYP : P ≤ Y := hp1.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (Y : ℝ))
      (by norm_num : (0.41 : ℝ) ≤ 1))
  have hP : 0 < P := (Real.rpow_pos_of_pos (by linarith : 0 < (Y : ℝ)) _).trans_le hp.1
  let z (i : Fin (K + 1)) : Σ q : ℕ, DirichletCharacter ℂ q × ℂ := ⟨r i, χ i, ρ i⟩
  have hK := hcount Y P hm hp K z hz hmult
  have hKM : (K : ℝ) * (K + 2) * Real.pi ≤ A := by
    have hik : (K : ℝ) ≤ M := by exact_mod_cast hK
    dsimp [A]
    gcongr
  have hrho (i) : ρ i = 1 ∨ ∃ w ∈ EZero Y H T P, ρ i = w.2.2 := by
    by_cases hi : i = 0
    · exact Or.inl (hi ▸ hρ0)
    · exact Or.inr ⟨z i, hz i hi, rfl⟩
  let s (i : Fin (K + 1)) := oddRad (r i) / Nat.gcd (oddRad (r i)) C
  let E := (univ.erase (0 : Fin (K + 1))).image s
  refine ⟨P, hp0, hp1, E, card_image_le.trans (by simpa using hK), ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have hs := eq25_reduced_modulus (r i) C hC
    have hr := hrad Y hrx P hp (z i) (hz i (mem_erase.mp hi).1)
    exact ⟨hs.1, Nat.le_of_mul_le_mul_right (hr.le.trans hs.2.2) hC⟩
  all_goals
    intro n he hlo hhi hgroup
    have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    obtain ⟨h00, hsg, hδsg, happrox⟩ := hdata n he hlo (by exact_mod_cast hhi)
    have habs := hcut Y hcx P hP hYP n _ (by simpa only [Nat.floor_natCast] using happrox)
    have hb := eq25_binary_relative_coefficients hn hH1 hzH hpos.le r ρ (fun i j => Sg i j n)
      hρ0 hrho h00 hsg (fun i j hdiv => hδsg i j (fun hcon => hdiv ⟨hcon.1, hcon.2.1⟩))
      (habs.trans (hrem Y (Nat.cast_nonneg _) n hn he hlo))
    have hw := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (Lemma62Port.sing_nonneg' n)
  · have hgood (i : Fin (K + 1)) (hi : i ≠ 0) (hd : r i ∣ C * n) : False :=
      hgroup _ (mem_image_of_mem s (mem_erase.mpr ⟨hi, mem_univ _⟩)) ((eq25_reduced_modulus (r i) C hC).2.1 n hd)
    have hcs := (mul_le_mul_of_nonneg_left hKM hpos.le).trans hcost
    have hscale := mul_le_mul_of_nonneg_right hcs hw
    have hr := Complex.abs_re_le_norm (RM Y P n - (n : ℂ) * sing n)
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, zero_mul, sub_zero] at hr
    exact hr.trans ((hb.1 hgood).trans (by linarith only [hscale]))
  · have ha := mul_le_mul_of_nonneg_right hKM hw
    have hηw := mul_le_mul_of_nonneg_right (show η / 2 ≤ 1 by linarith) hw
    exact (Complex.abs_re_le_norm _).trans (hb.2.trans (by linarith only [ha, hηw]))

/-- LEAF. Class EASY. P0045 page 6 and Iwaniec 1974 page 97.
The sealed stronger assumption implies the corrected nonreal region.
This is the denominator comparison below the route import boundary. -/
theorem eq25_corrected_region_of_sealed (h : IwaniecZeroFree) :
    ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
        let l := Real.log ((r : ℝ) * (|s.im| + 3))
        1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
          s.re → Lfun χ s ≠ 0 := by
  intro r hr χ hprim hnr s _ hs
  let t := s.im
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (2 : ℝ) ≤ r * (|t| + 2) := by nlinarith [abs_nonneg t]
  have h23 : (r : ℝ) * (|t| + 2) ≤ r * (|t| + 3) := by nlinarith
  have ha2 : log 2 ≤ log ((r : ℝ) * (|t| + 2)) := log_le_log (by norm_num) h2
  have hab : log ((r : ℝ) * (|t| + 2)) ≤ log ((r : ℝ) * (|t| + 3)) :=
    log_le_log (by linarith) h23
  have hl2 := log_two_gt_d9
  have ha0 : 0 < log ((r : ℝ) * (|t| + 2)) := by linarith
  have hla0 : 0 ≤ log (2 * log ((r : ℝ) * (|t| + 2))) := log_nonneg (by linarith)
  have hlab : log (2 * log ((r : ℝ) * (|t| + 2))) ≤ log (2 * log ((r : ℝ) * (|t| + 3))) :=
    log_le_log (by positivity) (by linarith)
  have hprod : log ((r : ℝ) * (|t| + 2)) * log (2 * log ((r : ℝ) * (|t| + 2))) ≤
      log ((r : ℝ) * (|t| + 3)) * log (2 * log ((r : ℝ) * (|t| + 3))) :=
    mul_le_mul hab hlab hla0 (by linarith)
  have hp := rpow_le_rpow (mul_nonneg ha0.le hla0) hprod (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hrad : 0 < oddRad r := Finset.prod_pos fun p hp => by
    have := (mem_filter.mp hp).2
    omega
  have hR : (1 : ℝ) ≤ oddRad r := by exact_mod_cast hrad
  have hlograd : 0 < log (2 * (oddRad r : ℝ)) := log_pos (by linarith)
  have hB : 0 < iwB r t := by
    unfold iwB
    dsimp
    positivity
  have hBD : iwB r t ≤ 40000 * (log (2 * (oddRad r : ℝ)) +
      (log ((r : ℝ) * (|t| + 3)) * log (2 * log ((r : ℝ) * (|t| + 3)))) ^ (3 / 4 : ℝ)) := by
    unfold iwB
    dsimp
    nlinarith only [hp]
  apply h r hr χ hprim hnr s
  have hrec := one_div_le_one_div_of_le hB hBD
  exact (sub_le_sub_left hrec 1).trans_lt hs

/-- LEAF. Class MEDIUM. Pintz 2018 page 12, Lemma 4.9.
Away from both endpoints the derivative of the discrete beta kernel has
a uniform bound for exponents with real part at most one. -/
theorem eq25_beta_core_derivative {a N x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) (hy : a ≤ N - x)
    (s t : ℂ) (hs : s.re ≤ 1) (ht : t.re ≤ 1) :
    ∃ d : ℂ, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s - 1) * ((N - y : ℝ) : ℂ) ^ (t - 1)) d x ∧
      ‖d‖ ≤ (‖s - 1‖ + ‖t - 1‖) / a := by
  have hpos : 0 < a := by linarith
  have hd (v : ℂ) {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ v) (v * (u : ℂ) ^ (v - 1)) u := by
    by_cases hv : v = 0
    · subst v
      simpa using hasDerivAt_const u (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const hu.ne' hv
  have hbd (v : ℂ) (hv : v.re ≤ 1) {u : ℝ} (hu : a ≤ u) :
      ‖(u : ℂ) ^ (v - 1)‖ ≤ 1 ∧ ‖(u : ℂ) ^ (v - 1 - 1)‖ ≤ 1 / a := by
    have h1 := ha.trans hu
    have hp := hpos.trans_le hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp only [Complex.sub_re, Complex.one_re]
    refine ⟨Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), ?_⟩
    calc u ^ (v.re - 1 - 1) ≤ u ^ (-1 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
         _ = 1 / u := by rw [Real.rpow_neg_one, one_div]
         _ ≤ 1 / a := one_div_le_one_div_of_le hpos hu
  have hdx := hd (s - 1) (hpos.trans_le hx)
  have hdy := (hd (t - 1) (hpos.trans_le hy)).scomp x ((hasDerivAt_const x N).sub (hasDerivAt_id x))
  simp only [zero_sub, neg_smul, one_smul, Function.comp_def] at hdy
  refine ⟨_, hdx.mul hdy, ?_⟩
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_neg]
  obtain ⟨hx0, hx1⟩ := hbd s hs hx
  obtain ⟨hy0, hy1⟩ := hbd t ht hy
  calc _ ≤ ‖s - 1‖ * (1 / a) * 1 + 1 * (‖t - 1‖ * (1 / a)) := by gcongr
       _ = _ := by ring

/-- LEAF. Class EASY. Pintz 2018 pages 12 and 13, displays 4.8 to 4.10.
On consecutive unit cells a bounded derivative controls the difference
between the sum at right endpoints and the integral. -/
theorem eq25_unit_cell_quadrature (f : ℝ → ℂ) {a b : ℕ} (hab : a ≤ b) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x ∈ Set.Icc (a : ℝ) b, ∃ d : ℂ, HasDerivAt f d x ∧ ‖d‖ ≤ L) :
    ‖(∑ k ∈ Ico a b, f (k + 1)) - ∫ x in (a : ℝ)..b, f x‖ ≤ (b - a : ℕ) * L := by
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) := (hd x hx).choose_spec.1.differentiableAt
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : ‖deriv f x‖ ≤ L := by
    rw [(hd x hx).choose_spec.1.deriv]
    exact (hd x hx).choose_spec.2
  have hcont := fun x hx => (hdiff x hx).continuousAt
  have hsub (k : ℕ) (hk : k ∈ Ico a b) : Set.Icc (k : ℝ) (k + 1) ⊆ Set.Icc (a : ℝ) b := by
    have hka : (a : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
    have hkb : (k : ℝ) + 1 ≤ b := by exact_mod_cast (mem_Ico.mp hk).2
    exact Set.Icc_subset_Icc hka hkb
  have hint (k : ℕ) (hk : k ∈ Ico a b) : IntervalIntegrable f volume (k : ℝ) (k + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact fun x hx => (hcont x (hsub k hk hx)).continuousWithinAt
  have hid (k : ℕ) (hk : k ∈ Ico a b) :
      ‖f (k + 1) - ∫ x in (k : ℝ)..k+1, f x‖ ≤ L := by
    have ht : f (k+1) - ∫ x in (k : ℝ)..k+1, f x = ∫ x in (k : ℝ)..k+1, f (k+1) - f x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint k hk), intervalIntegral.integral_const]
      simp
    rw [ht]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ)) (b := k+1) (C := L)
      (f := fun x => f (k+1) - f x) (by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hp := (convex_Icc (a : ℝ) b).norm_image_sub_le_of_norm_deriv_le hdiff hbound
          (hsub k hk ⟨hx.1.le,hx.2⟩) (hsub k hk ⟨by linarith, le_rfl⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])] at hp
        exact hp.trans (by nlinarith only [mul_nonneg hL (sub_nonneg.mpr hx.1.le)]))
    simpa using hh
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) hab
    (fun k hk => by simpa using hint k (mem_Ico.mpr hk)), ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := Ico a b) (g := fun _ => L) (fun k hk => by simpa using hid k hk)

/-- LEAF. Class EASY. Pintz 2018 page 13, display 4.10.
The left omitted integral costs at most twice its length when the left
exponent has real part at least one half and both are at most one. -/
theorem eq25_beta_edge_integral {a N : ℝ} (ha : 1 ≤ a) (haN : a + 1 ≤ N)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : t.re ≤ 1) :
    let f := fun x : ℝ => (x : ℂ) ^ (s - 1) * ((N - x : ℝ) : ℂ) ^ (t - 1)
    IntervalIntegrable f volume 0 a ∧ ‖∫ x in 0..a, f x‖ ≤ 2 * a := by
  intro f
  have hapos : 0 < a := by linarith
  have he : -1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  constructor
  · apply (intervalIntegral.intervalIntegrable_cpow' he).mul_continuousOn
    rw [Set.uIcc_of_le hapos.le]
    intro x hx
    have hxN : N - x ≠ 0 := by linarith [hx.2]
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hxN)).comp
      ((continuousAt_const.sub continuousAt_id) : ContinuousAt (fun y : ℝ => N - y) x)).continuousWithinAt
  · have hbound : ‖∫ x in 0..a, f x‖ ≤ ∫ x in 0..a, x ^ (s.re - 1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hapos.le
      · apply Eventually.of_forall
        intro x hx
        have hy : 1 ≤ N - x := by linarith [hx.2]
        dsimp [f]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < N - x)]
        simp only [Complex.sub_re, Complex.one_re]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
      · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    apply hbound.trans
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith), sub_zero,
      div_le_iff₀ (by linarith)]
    have hp : a ^ s.re ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hs1
    rw [Real.rpow_one] at hp
    nlinarith only [hp, mul_nonneg hapos.le (sub_nonneg.mpr hs)]

/-- LEAF. Class MEDIUM. Pintz 2018 pages 12 and 13, Lemma 4.9 and displays 4.8 to 4.10.
For the exceptional strip the discrete convolution truncated at a on
both ends differs from its gamma term by at most four a plus the stated
derivative error. The bound is uniform in both exponents. -/
theorem eq25_truncated_beta_convolution {a n : ℕ} (ha : 1 ≤ a) (han : 2 * a ≤ n)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖(∑ k ∈ Ico a (n - a), ((k + 1 : ℕ) : ℂ) ^ (s - 1) *
      ((n : ℂ) - (k + 1 : ℕ)) ^ (t - 1)) -
        Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t) * (n : ℂ) ^ (s + t - 1)‖ ≤
      (n : ℝ) * ((‖s - 1‖ + ‖t - 1‖) / a) + 4 * a := by
  let f (x : ℝ) := (x : ℂ) ^ (s - 1) * (((n : ℝ) - x : ℝ) : ℂ) ^ (t - 1)
  let g (x : ℝ) := (x : ℂ) ^ (t - 1) * (((n : ℝ) - x : ℝ) : ℂ) ^ (s - 1)
  have haR : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hnaR : (a : ℝ) + 1 ≤ n := by exact_mod_cast (show a + 1 ≤ n by omega)
  have hna : a ≤ n - a := by omega
  have hcast : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := Nat.cast_sub (by omega)
  have hL : 0 ≤ (‖s - 1‖ + ‖t - 1‖) / (a : ℝ) := by positivity
  have hd (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) (n - a : ℕ)) :
      ∃ d : ℂ, HasDerivAt f d x ∧ ‖d‖ ≤ (‖s - 1‖ + ‖t - 1‖) / a := by
    have hh := hx.2
    rw [hcast] at hh
    exact eq25_beta_core_derivative haR hx.1 (by linarith) s t hs1 ht1
  have hquad := eq25_unit_cell_quadrature f hna hL hd
  have hslen : ((n - a - a : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - a - a ≤ n by omega)
  have hquad' := hquad.trans (mul_le_mul_of_nonneg_right hslen hL)
  rw [hcast] at hquad'
  obtain ⟨hleft, hleftB⟩ := eq25_beta_edge_integral haR hnaR s t hs hs1 ht1
  obtain ⟨hother, hotherB⟩ := eq25_beta_edge_integral haR hnaR t s ht ht1 hs1
  change IntervalIntegrable f volume 0 a at hleft
  change ‖∫ x in 0..(a : ℝ), f x‖ ≤ 2 * a at hleftB
  change IntervalIntegrable g volume 0 a at hother
  change ‖∫ x in 0..(a : ℝ), g x‖ ≤ 2 * a at hotherB
  have hreflect (x : ℝ) : g (n - x) = f x := by simp [g, f, mul_comm]
  have hright : IntervalIntegrable f volume ((n : ℝ) - a) n := by
    simpa only [hreflect, sub_zero] using (hother.comp_sub_left (n : ℝ)).symm
  have hrightB : ‖∫ x in (n : ℝ)-a..n, f x‖ ≤ 2 * a := by
    simp_rw [← hreflect]
    simpa only [intervalIntegral.integral_comp_sub_left g, sub_self, sub_sub_cancel] using hotherB
  have hmid : IntervalIntegrable f volume (a : ℝ) (n - a) := by
    apply ContinuousOn.intervalIntegrable
    have hac : (a : ℝ) ≤ (n - a : ℕ) := by exact_mod_cast hna
    rw [Set.uIcc_of_le (hcast ▸ hac)]
    intro x hx
    exact (hd x (by rw [hcast]; exact hx)).choose_spec.1.continuousAt.continuousWithinAt
  have hsum := (intervalIntegral.integral_add_adjacent_intervals hleft hmid).symm
  have htotal := intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmid) hright
  rw [hsum] at htotal
  have hgamma : (∫ x in 0..(n : ℝ), f x) = Complex.Gamma s * Complex.Gamma t /
      Complex.Gamma (s + t) * (n : ℂ) ^ (s + t - 1) := by
    have he := Complex.betaIntegral_scaled s t (show 0 < (n : ℝ) by linarith)
    rw [Complex.betaIntegral_eq_Gamma_mul_div s t (by linarith) (by linarith)] at he
    simpa only [f, Complex.ofReal_sub, Complex.ofReal_natCast, mul_comm] using he
  rw [← hgamma, ← htotal]
  have hident :
      (∑ k ∈ Ico a (n - a), ((k + 1 : ℕ) : ℂ) ^ (s - 1) * ((n : ℂ) - (k + 1 : ℕ)) ^ (t - 1)) =
        ∑ k ∈ Ico a (n - a), f (k+1) := by simp [f]
  rw [hident]
  generalize (∑ k ∈ Ico a (n-a), f (k+1)) = Z at *
  generalize (∫ x in 0..(a : ℝ), f x) = l at *
  generalize (∫ x in (a : ℝ)..(n : ℝ)-a, f x) = m at *
  generalize (∫ x in (n : ℝ)-a..n, f x) = r at *
  rw [show Z - (l + m + r) = (Z - m) - l - r by abel]
  linarith only [norm_sub_le ((Z-m)-l) r, norm_sub_le (Z-m) l, hquad', hleftB, hrightB]

/-- LEAF. Class EASY. Pintz 2018 page 2 display 1.7 and pages 12 and 13.
Requiring both variables to exceed the cutoff strictly costs at most
one additional term in the bound for the beta convolution. -/
theorem eq25_strict_beta_convolution {a n : ℕ} (ha : 1 ≤ a) (han : 2 * a < n)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖(∑ k ∈ Ico (a + 1) (n - a), (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)) -
        Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t) * (n : ℂ) ^ (s + t - 1)‖ ≤
      (n : ℝ) * ((‖s - 1‖ + ‖t - 1‖) / a) + 4 * a + 1 := by
  let f (k : ℕ) := (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)
  have hsum := eq25_truncated_beta_convolution ha han.le s t hs hs1 ht ht1
  change ‖(∑ k ∈ Ico a (n-a), f (k+1)) - _‖ ≤ _ at hsum
  rw [sum_Ico_add' f a (n-a) 1, sum_Ico_succ_top (by omega : a + 1 ≤ n-a)] at hsum
  have hfa : ‖f (n-a)‖ ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n-a : ℕ) := by exact_mod_cast (show 1 ≤ n-a by omega)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hsub : (n : ℂ) - ↑(n-a : ℕ) = (a : ℂ) := by rw [Nat.cast_sub (by omega)]; ring
    dsimp [f]
    rw [hsub, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < (n-a : ℕ)),
      ← Complex.ofReal_natCast a, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (a:ℝ))]
    simp only [Complex.sub_re, Complex.one_re]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  change ‖(∑ k ∈ Ico (a + 1) (n-a), f k) - _‖ ≤ _
  generalize (∑ k ∈ Ico (a + 1) (n-a), f k) = z at *
  generalize (Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * (n:ℂ) ^ (s+t-1)) = w at *
  have hh := norm_sub_le (z + f (n-a) - w) (f (n-a))
  rw [show z + f (n-a) - w - f (n-a) = z - w by abel] at hh
  linarith only [hh, hfa, hsum]

/-- LEAF. Class MEDIUM. Pintz 2018 pages 12 and 13, Lemma 4.9, and page 37.
At the actual prime cutoff the discrete beta convolution has a uniform
power saving throughout the half window. Both cutoff inequalities are strict. -/
theorem eq25_beta_cutoff_power_saving {ε : ℝ} (hε : 0 < ε) (hεh : ε ≤ 1 / 2) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, X / 2 ≤ n → (n : ℝ) ≤ X →
      ∀ s t : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 1 / 2 ≤ t.re → t.re ≤ 1 →
      let a := ⌊X ^ (1 - ε)⌋₊
      ‖(∑ k ∈ Ico (a + 1) (n - a), (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)) -
        Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t) * (n : ℂ) ^ (s + t - 1)‖ ≤
        (2 * (‖s - 1‖ + ‖t - 1‖) + 5) * X ^ (1 - ε) := by
  have hu : 0 < 1 - ε := by linarith
  filter_upwards [(tendsto_rpow_atTop hu).eventually_ge_atTop 2,
    (tendsto_rpow_atTop hε).eventually_ge_atTop 8, eventually_ge_atTop (1 : ℝ)] with X hU hV hX
  intro n hlo hhi s t hs hs1 ht ht1 a
  have hx : 0 < X := by linarith
  let U := X ^ (1 - ε)
  have hU2 : 2 ≤ U := hU
  have ha : 1 ≤ a := Nat.le_floor (by norm_num; change 1 ≤ U; linarith)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hf : (a : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hg : U < (a : ℝ) + 1 := Nat.lt_floor_add_one U
  have hid : U * X ^ ε = X := by dsimp [U]; rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have h8 : 8 * U ≤ X := by nlinarith only [mul_nonneg (show 0 ≤ U by linarith) (sub_nonneg.mpr hV), hid]
  have han : 2 * a < n := by exact_mod_cast (show 2 * (a : ℝ) < n by linarith)
  have hVU : X ^ ε ≤ U := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hnU : (n : ℝ) ≤ 2 * a * U := by
    have hA : U ≤ 2 * a := by linarith
    have hh := mul_le_mul hA hVU (Real.rpow_nonneg hx.le ε) (by positivity)
    exact hhi.trans (hid ▸ hh)
  let V := ‖s - 1‖ + ‖t - 1‖
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hfrac : (n : ℝ) * (V / a) ≤ 2 * U * V := by
    rw [← mul_div_assoc, div_le_iff₀ hapos]
    convert mul_le_mul_of_nonneg_right hnU hV0 using 1; ring
  have hb := eq25_strict_beta_convolution ha han s t hs hs1 ht ht1
  apply hb.trans
  change (n : ℝ) * (V / a) + 4 * a + 1 ≤ (2 * V + 5) * U
  nlinarith only [hfrac, hf, hU2]

/-- LEAF. Class EASY. Pintz 2018 page 36, display 10.23.
The full period integral of two truncated modes is the convolution with
both cutoffs strict. This identity also covers the empty range. -/
theorem eq25_fourier_cutoff_convolution (a Y n : ℕ) (hn : n ≤ Y) (v w : ℕ → ℂ) :
    (∫ α in (0 : ℝ)..1,
      (∑ k ∈ Ico (a+1) (Y+1), v k * e (k * α)) *
      (∑ k ∈ Ico (a+1) (Y+1), w k * e (k * α)) * e (-(n * α))) =
      ∑ k ∈ Ico (a+1) (n-a), v k * w (n-k) := by
  have he (x : ℝ) : e x = LeanLab.BhowmikGrimmelt2026.ee x := rfl
  simp_rw [he]
  rw [LeanLab.BhowmikGrimmelt2026.finite_fourier_convolution]
  have hsub : Ico (a+1) (n-a) ⊆ Ico (a+1) (Y+1) := Ico_subset_Ico_right (by omega)
  rw [← sum_subset hsub (f := fun k => ∑ j ∈ Ico (a+1) (Y+1), if k+j=n then v k * w j else 0)
      (by
        intro k hk hbad
        apply sum_eq_zero
        intro j hj
        rw [ite_eq_right]
        simp only [mem_Ico] at hk hbad hj
        omega)]
  apply sum_congr rfl
  intro k hk
  have hh := mem_Ico.mp hk
  have hkn : k ≤ n := by omega
  have hmem : n - k ∈ Ico (a+1) (Y+1) := mem_Ico.mpr ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem (n-k) hmem (fun j _ hj => ite_eq_right (by omega))]
  simp [Nat.add_sub_of_le hkn]

/-- LEAF. Class MEDIUM. Pintz 2018 page 36, display 10.23.
For pole or zero pairs of bounded height on the half window the full
period integral differs from its gamma term by O of the prime cutoff. -/
theorem eq25_zero_mode_gamma_integral {ε H T : ℝ} (hε : 0 < ε) (hεh : ε ≤ 1 / 2)
    (hH : 1 ≤ H) (hT : 0 ≤ T) :
    ∀ᶠ X : ℝ in atTop, ∀ (P : ℝ) (n : ℕ), X / 2 ≤ n → (n : ℝ) ≤ X → ∀ s t : ℂ,
      (s = 1 ∨ ∃ z ∈ EZero X H T P, s = z.2.2) →
      (t = 1 ∨ ∃ z ∈ EZero X H T P, t = z.2.2) →
      let I := Ico (⌊X ^ (1-ε)⌋₊ + 1) (⌊X⌋₊ + 1)
      ‖(∫ α in (0 : ℝ)..1,
        (∑ k ∈ I, (k : ℂ) ^ (s-1) * e (k * α)) *
        (∑ k ∈ I, (k : ℂ) ^ (t-1) * e (k * α)) * e (-(n * α))) -
        Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * (n : ℂ) ^ (s+t-1)‖ ≤
        (4 * T + 9) * X ^ (1 - ε) := by
  filter_upwards [eq25_beta_cutoff_power_saving hε hεh, eventually_ge_atTop (Real.exp (2*H))] with X hpow hX
  intro P n hlo hhi s t hs ht I
  have hlog : 2 * H ≤ Real.log X := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hd : H / Real.log X ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb (w : ℂ) (hw : w = 1 ∨ ∃ z ∈ EZero X H T P, w = z.2.2) :
      1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ ‖w-1‖ ≤ T+1 := by
    rcases hw with rfl | ⟨z, hz, rfl⟩
    · norm_num; linarith
    have hbot : 1 / 2 ≤ z.2.2.re := by linarith [hz.2.2.2.2.1]
    have htop := (ZeroFamily373.primitive_zero_re_lt_one hz.1 z.2.1 hz.2.2.1 hz.2.2.2.1).le
    refine ⟨hbot, htop, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith), Complex.sub_im, Complex.one_im, sub_zero]
    linarith [hz.2.2.2.2.2]
  dsimp only [I]
  rw [eq25_fourier_cutoff_convolution _ _ n (Nat.le_floor hhi)]
  have heq (k : ℕ) (hk : k ∈ Ico (⌊X ^ (1 - ε)⌋₊ + 1) (n - ⌊X ^ (1 - ε)⌋₊)) :
      ((n-k : ℕ) : ℂ) = (n : ℂ) - k := Nat.cast_sub (by have := (mem_Ico.mp hk).2; omega)
  have hsum := sum_congr (s₁ := Ico (⌊X ^ (1-ε)⌋₊ + 1) (n-⌊X ^ (1-ε)⌋₊)) rfl
    (fun (k : ℕ) hk => congrArg (fun z : ℂ => (k : ℂ) ^ (s-1) * z ^ (t-1)) (heq k hk))
  rw [hsum]
  obtain ⟨hs0, hs1, hsn⟩ := hb s hs
  obtain ⟨ht0, ht1, htn⟩ := hb t ht
  apply (hpow n hlo hhi s t hs0 hs1 ht0 ht1).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ((Real.exp_pos _).trans_le hX).le _)

/-- LEAF. Class EASY. Pintz 2018 pages 35 to 37, displays 10.22 to 10.27.
Replacing every pair integral by its gamma term costs at most the number
of ordered pairs times the singular series and the uniform pair error. -/
theorem eq25_replace_formula_pairs {K n : ℕ} {D : ℝ}
    (S U V : Fin (K + 1) → Fin (K + 1) → ℂ)
    (hS : ∀ i j, ‖S i j‖ ≤ sing n) (hUV : ∀ i j, ‖U i j - V i j‖ ≤ D) :
    ‖(∑ i, ∑ j, S i j * Aw i * Aw j * U i j) -
      ∑ i, ∑ j, S i j * Aw i * Aw j * V i j‖ ≤ ((K : ℝ) + 1) ^ 2 * sing n * D := by
  have hA (i : Fin (K+1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i _ => norm_sum_le _ _).trans
  calc _ ≤ ∑ _i : Fin (K+1), ∑ _j : Fin (K+1), sing n * D := by
         apply sum_le_sum
         intro i _
         apply sum_le_sum
         intro j _
         simp only [norm_mul, hA, mul_one]
         exact mul_le_mul (hS i j) (hUV i j) (norm_nonneg _) (Lemma62Port.sing_nonneg' n)
       _ = _ := by simp; ring

set_option maxHeartbeats 2500000 in
open Classical in
open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 pages 3 to 7 and Pintz 2018 pages 35 to 37.
The full period zero modes suffice in the integer formula. The gamma step
is proved with the prime cutoff and each nonpole index is counted with
its actual analytic order. -/
theorem eq25_major_of_integrated_modes (hc : JutilaBound)
    (hreg : ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
        let l := Real.log ((r : ℝ) * (|s.im| + 3))
        1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
          s.re → Lfun χ s ≠ 0)
    (hformula : ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (ε σ D : ℝ), 1 ≤ C ∧
          0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧ ∃ K : ℕ,
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) ∧
                (∀ w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) ∧
                let I := Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1)
                let mode (i : Fin (K + 1)) (α : ℝ) :=
                  ∑ m ∈ I, (m : ℂ) ^ (ρ i - 1) * e (m * α)
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ * sing n) ∧
                  ‖(∫ α in majorArcs X P,
                    (∑ m ∈ range (X + 1), ((if m.Prime ∧ (X : ℝ) ^ (1 - ε) < m
                      then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α))) -
                    ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                      (∫ α in (0 : ℝ)..1, mode i α * mode j α * e (-(n * α)))‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ)) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
        ‖RMpp k X P N - (R3AsympClean.R3 k X N : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  classical
  apply eq25_major_of_integer_relative_formula hc hreg
  obtain ⟨c, B, H0, T0, hcpos, hf⟩ := hformula
  refine ⟨c, B+1, H0, T0, hcpos, ?_⟩
  intro H T hH hT
  have hH1 := (le_max_left 1 H0).trans hH
  have hT1 := (le_max_left 1 T0).trans hT
  have ht0 : 0 ≤ T := by linarith
  obtain ⟨M, Xm, hcount⟩ := eq25_index_count_on_admissible hc hH1 hT1
  obtain ⟨δ0, hδ0, hδ⟩ := hf H T hH hT
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hpos hsmall
  obtain ⟨C, ε, σ, D, hC, hε, hεh, hσ, Y0, hY⟩ := hδ δ hpos hsmall
  let A := ((M : ℝ)+1)^2 * (4*T+9)
  obtain ⟨Xb, hbeta⟩ := eventually_atTop.1 (eq25_zero_mode_gamma_integral hε hεh hH1 ht0)
  obtain ⟨Xe, he⟩ := eventually_atTop.1 (eq25_absorb_formula_power A hε (Real.exp_pos (-c*H)))
  let Xt := max 1 (max Xm (max Xb Xe))
  refine ⟨C, ε, σ, D, hC, hε, hσ, max Y0 ⌈Xt⌉₊, ?_⟩
  intro Y hlarge
  have ht : Xt ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Y0 _).trans hlarge)
  have hy : 1 ≤ (Y : ℝ) := (le_max_left _ _).trans ht
  have hm := (le_max_left Xm _).trans ((le_max_right _ _).trans ht)
  have hh := (le_max_right Xm _).trans ((le_max_right _ _).trans ht)
  obtain ⟨P, hp0, hp1, K, r, χ, ρ, cond, Sg, hr0, hρ0, hz, hmult, hdata⟩ :=
    hY Y ((le_max_left _ _).trans hlarge)
  have hp : PRange Y P := ⟨(Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)).trans hp0, hp1⟩
  let z (i : Fin (K + 1)) : Σ q : ℕ, DirichletCharacter ℂ q × ℂ := ⟨r i, χ i, ρ i⟩
  have hK := hcount Y P hm hp K z hz hmult
  have hrho (i) : ρ i = 1 ∨ ∃ w ∈ EZero Y H T P, ρ i = w.2.2 := by
    by_cases hi : i = 0
    · exact Or.inl (hi ▸ hρ0)
    · exact Or.inr ⟨z i, hz i hi, rfl⟩
  refine ⟨P, hp0, hp1, K, r, χ, ρ, cond, Sg, hr0, hρ0, hz, hmult, ?_⟩
  intro n hn hlo hhi
  obtain ⟨h00, hsg, hδsg, happrox⟩ := hdata n hn hlo hhi
  refine ⟨h00, hsg, hδsg, ?_⟩
  let I := Ico (⌊(Y : ℝ) ^ (1 - ε)⌋₊ + 1) (Y + 1)
  let mode (i : Fin (K+1)) (α : ℝ) := ∑ m ∈ I, (m : ℂ) ^ (ρ i-1) * e (m*α)
  let U (i j : Fin (K+1)) := ∫ α in (0:ℝ)..1, mode i α * mode j α * e (-(n*α))
  let V (i j : Fin (K+1)) := (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) /
    Complex.Gamma (ρ i + ρ j)) * (n : ℂ) ^ (ρ i + ρ j - 1)
  let E := (4*T+9) * (Y : ℝ) ^ (1-ε)
  have hUV (i j) : ‖U i j - V i j‖ ≤ E := by
    simpa only [U, V, mode, I, E, Nat.floor_natCast] using
      hbeta Y ((le_max_left Xb Xe).trans hh) P n hlo hhi (ρ i) (ρ j) (hrho i) (hrho j)
  have hb := eq25_replace_formula_pairs (fun i j => Sg i j n) U V hsg hUV
  have hk : (K : ℝ) ≤ M := by exact_mod_cast hK
  have hbudget : ((K : ℝ)+1)^2 * E ≤ (Y : ℝ) * Real.exp (-c*H) := by
    apply le_trans ?_ ((he Y ((le_max_right Xb Xe).trans hh)).trans_eq (mul_comm _ _))
    change ((K : ℝ)+1)^2 * ((4*T+9) * (Y : ℝ)^(1-ε)) ≤ ((M : ℝ)+1)^2 * (4*T+9) * (Y : ℝ)^(1-ε)
    rw [← mul_assoc]
    gcongr
  have hsing := Lemma62Port.sing_nonneg' n
  have hwt := mul_le_mul_of_nonneg_right hbudget hsing
  have hcost : ((K : ℝ)+1)^2 * sing n * E ≤
      (1 + sing n) * ((Y:ℝ) * Real.exp (-c*H) + Y / √T) := by
    have h1 : 0 ≤ (Y:ℝ) * Real.exp (-c*H) := by positivity
    have h2 : 0 ≤ (1+sing n) * ((Y:ℝ)/√T) := by positivity
    nlinarith only [hwt, h1, h2]
  have hbudget' := hb.trans hcost
  simp only [V, ← mul_assoc] at hbudget'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add happrox hbudget').trans (by ring_nf; rfl))

/-- LEAF. Class MEDIUM. Pintz 2018 page 36, display 10.25.
The sharp vertical gamma estimate extends through real part two, with
the polynomial weight written in terms of height alone. -/
theorem eq25_gamma_vertical_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 →
      ‖Complex.Gamma z‖ ≤ C * (1 + |z.im|) ^ (z.re - 1/2) * Real.exp (- (Real.pi * |z.im| / 2)) := by
  let C := Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hstrip (z : ℂ) (hlo : 1/2 ≤ z.re) (hhi : z.re ≤ 3/2) :
      ‖Complex.Gamma z‖ ≤ (3*C) * (1 + |z.im|) ^ (z.re-1/2) * Real.exp (-(Real.pi * |z.im| / 2)) := by
    have hh := LeanLab.HardyLittlewood1923.Task52.gamma_vertical hlo hhi
    have hz : ‖z+1‖ ≤ 3*(1+|z.im|) := by
      have h := Complex.norm_le_abs_re_add_abs_im (z+1)
      simp only [Complex.add_re, Complex.one_re, abs_of_nonneg (by linarith : 0 ≤ z.re+1),
        Complex.add_im, Complex.one_im, add_zero] at h
      linarith [abs_nonneg z.im]
    have he : 0 ≤ z.re - 1/2 := by linarith
    have hp := Real.rpow_le_rpow (norm_nonneg _) hz he
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
    have h3 : (3:ℝ) ^ (z.re-1/2) ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by linarith : z.re-1/2 ≤ 1)
    have hb := hp.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _))
    calc _ ≤ C * ‖z+1‖ ^ (z.re-1/2) * Real.exp (-(Real.pi*|z.im|/2)) := hh
         _ ≤ C * (3 * (1+|z.im|) ^ (z.re-1/2)) * Real.exp (-(Real.pi*|z.im|/2)) := by gcongr
         _ = _ := by ring
  refine ⟨3*C, by positivity, ?_⟩
  intro z hlo hhi
  by_cases h : z.re ≤ 3/2
  · exact hstrip z hlo h
  have hr : 1/2 ≤ (z-1).re := by simp; linarith
  have ht : (z-1).re ≤ 3/2 := by simp; linarith
  have hn : z-1 ≠ 0 := fun he => by rw [he] at hr; norm_num at hr
  have hg := Complex.Gamma_add_one (z-1) hn
  rw [sub_add_cancel] at hg
  have hprev := hstrip (z-1) hr ht
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
  have hnorm : ‖z-1‖ ≤ 1+|z.im| := by
    have hh := Complex.norm_le_abs_re_add_abs_im (z-1)
    simp only [Complex.sub_re, Complex.one_re, abs_of_nonneg (by linarith : 0 ≤ z.re-1),
      Complex.sub_im, Complex.one_im, sub_zero] at hh
    linarith
  rw [hg, norm_mul]
  apply (mul_le_mul hnorm hprev (norm_nonneg _) (by positivity)).trans_eq
  have hpow : (1+|z.im|) * (1+|z.im|)^(z.re-1-1/2) = (1+|z.im|)^(z.re-1/2) := by
    calc _ = (1+|z.im|)^(1:ℝ) * (1+|z.im|)^(z.re-1-1/2) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [← hpow]
  ring

/-- LEAF. Class EASY. Pintz 2018 page 36, display 10.25.
The sine in the reflection formula grows by at most the exponential of
pi times the absolute height. -/
theorem eq25_reflection_sine_bound (z : ℂ) :
    ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  let w : ℂ := Real.pi * z
  have h := congrArg norm (Complex.two_sin (x := w))
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h
  have hb := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    Complex.neg_im, zero_sub, neg_neg] at hb
  have hw : w.im = Real.pi * z.im := by simp [w]
  have hpi := Real.pi_pos
  have hl : w.im ≤ Real.pi * |z.im| := hw ▸ mul_le_mul_of_nonneg_left (le_abs_self _) hpi.le
  have hr : -w.im ≤ Real.pi * |z.im| := by rw [hw, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hpi.le
  norm_num at h
  rw [neg_mul] at hb
  change ‖Complex.sin w‖ ≤ _
  linarith only [h,hb,Real.exp_le_exp.mpr hl,Real.exp_le_exp.mpr hr]

/-- LEAF. Class MEDIUM. Pintz 2018 page 36, display 10.25.
Reflection and two gamma recurrences give a reciprocal vertical estimate
for the denominator of the gamma quotient. -/
theorem eq25_reciprocal_gamma_vertical :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖(Complex.Gamma z)⁻¹‖ * (1 + |z.im|)^(z.re-1/2) ≤
        B * Real.exp (Real.pi * |z.im| / 2) := by
  obtain ⟨C, hC, hupper⟩ := eq25_gamma_vertical_upper
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0:ℂ) 3).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨4*(|L|+1) + 4*C, by positivity, ?_⟩
  intro z h1 h2
  let U := 1 + |z.im|
  let p := z.re - 1/2
  let θ := Real.pi * |z.im| / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hu : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
  have hu0 : 0 < U := by linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  change ‖(Complex.Gamma z)⁻¹‖ * U^p ≤ (4*(|L|+1) + 4*C) * Real.exp θ
  by_cases hlow : |z.im| < 1
  · have hmem : z ∈ Metric.closedBall (0:ℂ) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at hh
      linarith
    have hn := (hL z hmem).trans (le_abs_self L)
    have hu2 : U ≤ 2 := by dsimp [U]; linarith
    have hpow : U ^ p ≤ 4 := by
      have ha := Real.rpow_le_rpow_of_exponent_le hu hp2
      rw [Real.rpow_two] at ha
      nlinarith only [ha, sq_nonneg (2-U), mul_nonneg (sub_nonneg.mpr hu2) (by linarith : 0 ≤ 2+U)]
    have hh := mul_le_mul hn hpow (Real.rpow_nonneg hu0.le _) (abs_nonneg _)
    exact hh.trans ((by linarith : |L| * 4 ≤ 4*(|L|+1)+4*C).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hθ)))
  have hhi : 1 ≤ |z.im| := le_of_not_gt hlow
  have h1n : U ≤ 2 * ‖1 - z‖ := by
    have hh := Complex.abs_im_le_norm (1-z)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hh
    dsimp [U]; linarith
  have h2n : U ≤ 2 * ‖2 - z‖ := by
    have hh := Complex.abs_im_le_norm (2-z)
    simp at hh
    dsimp [U]; linarith
  have hn1 : (1:ℂ)-z ≠ 0 := by intro h; rw [h, norm_zero] at h1n; linarith
  have hn2 : (2:ℂ)-z ≠ 0 := by intro h; rw [h, norm_zero] at h2n; linarith
  have hg1 := Complex.Gamma_add_one _ hn1
  have hg2 := Complex.Gamma_add_one _ hn2
  rw [show (1:ℂ)-z+1 = 2-z by ring] at hg1
  rw [show (2:ℂ)-z+1 = 3-z by ring, hg1] at hg2
  have h3 := hupper (3-z) (by simp; linarith) (by simp; linarith)
  simp at h3
  rw [← one_div (2 : ℝ)] at h3
  change ‖Complex.Gamma (3-z)‖ ≤ C*U^(3-z.re-1/2)*Real.exp (-θ) at h3
  have hw : U^(3-z.re-1/2) * U^p = U^2 := by
    rw [← Real.rpow_add hu0, show 3-z.re-1/2+p = 2 by dsimp [p]; ring, Real.rpow_two]
  have h3b := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hu0.le p)
  rw [show C*U^(3-z.re-1/2)*Real.exp (-θ)*U^p = C*(U^(3-z.re-1/2)*U^p)*Real.exp (-θ) by ring,
    hw, hg2, norm_mul, norm_mul] at h3b
  have hprod := mul_le_mul h2n h1n hu0.le (by positivity)
  have hweight := mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (norm_nonneg (Complex.Gamma (1-z))) (Real.rpow_nonneg hu0.le p))
  have hlowΓ : ‖Complex.Gamma (1-z)‖*U^p ≤ 4*C*Real.exp (-θ) := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hu0) : _ ≤ _)
    nlinarith only [hweight, h3b]
  have hsin : Complex.sin (Real.pi*z) ≠ 0 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp he
    have hh := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im,
      mul_zero, zero_mul, add_zero] at hh
    have hz : z.im = 0 := (mul_eq_zero.mp hh).resolve_left Real.pi_ne_zero
    norm_num [hz] at hhi
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (show 0 < z.re by linarith)
  have hreflection := Complex.Gamma_mul_Gamma_one_sub z
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hid : (Complex.Gamma z)⁻¹ = Complex.Gamma (1-z) * Complex.sin (Real.pi*z) / Real.pi := by
    field_simp [hΓ, hπ]
    rw [mul_comm z (Real.pi : ℂ)]
    linear_combination ((div_eq_iff hsin).mp hreflection.symm)
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hs := eq25_reflection_sine_bound z
  have hπ1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : Real.exp (-θ) * Real.exp (Real.pi*|z.im|) = Real.exp θ := by
    rw [← Real.exp_add]; congr 1; dsimp [θ]; ring
  calc _ ≤ (‖Complex.Gamma (1-z)‖ * U^p) * ‖Complex.sin (Real.pi*z)‖ := by
         rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
         nlinarith only [mul_nonneg (sub_nonneg.mpr hπ1)
           (mul_nonneg (mul_nonneg (norm_nonneg (Complex.Gamma (1-z))) (Real.rpow_nonneg hu0.le p))
             (norm_nonneg (Complex.sin (Real.pi*z))))]
       _ ≤ (4*C*Real.exp (-θ)) * Real.exp (Real.pi*|z.im|) :=
         mul_le_mul hlowΓ hs (norm_nonneg _) (by positivity)
       _ = 4*C*Real.exp θ := by rw [mul_assoc, he]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg L]) (Real.exp_pos _).le

/-- LEAF. Class MEDIUM. Pintz 2018 page 36, display 10.25.
The exponential gain when the two heights have opposite signs absorbs
the loss in the polynomial weights of the three gamma factors. -/
theorem eq25_gamma_height_balance (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    let U := 1 + |x|
    let V := 1 + |y|
    let Z := 1 + |x+y|
    let W := max U V
    U^a * V^b * W^(1/2:ℝ) * Real.exp (-(Real.pi * |x| / 2)) *
        Real.exp (-(Real.pi * |y| / 2)) * Real.exp (Real.pi * |x+y| / 2) ≤
      4 * Z^(a+b+1/2) := by
  intro U V Z W
  let d := |x|+|y|-|x+y|
  have hd : 0 ≤ d := sub_nonneg.mpr (abs_add_le x y)
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [abs_nonneg (x+y)]
  have hpZ : 0 < Z := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hW : 0 < W := hU.trans_le (le_max_left _ _)
  have hWle : W ≤ Z*(1+d) := by
    have hle : W ≤ Z+d := by
      apply max_le <;> dsimp [U,V,Z,d] <;> linarith [abs_nonneg x, abs_nonneg y]
    nlinarith only [hle, mul_nonneg (sub_nonneg.mpr hZ) hd]
  have hpow : U^a * V^b * W^(1/2:ℝ) ≤ Z^(a+b+1/2)*(1+d)^2 := by
    have h1 := mul_le_mul (Real.rpow_le_rpow hU.le (le_max_left U V) ha)
      (Real.rpow_le_rpow hV.le (le_max_right U V) hb) (Real.rpow_nonneg hV.le b) (Real.rpow_nonneg hW.le a)
    change U^a * V^b ≤ W^a * W^b at h1
    calc _ ≤ (W^a * W^b) * W^(1/2:ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
         _ = W^(a+b+1/2) := by rw [← Real.rpow_add hW, ← Real.rpow_add hW]
         _ ≤ (Z*(1+d))^(a+b+1/2) := Real.rpow_le_rpow hW.le hWle (by linarith)
         _ = Z^(a+b+1/2)*(1+d)^(a+b+1/2) := Real.mul_rpow hpZ.le (by linarith)
         _ ≤ _ := mul_le_mul_of_nonneg_left (by
           simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+d)
             (by linarith : a+b+1/2 ≤ 2)) (Real.rpow_nonneg hpZ.le _)
  have hsmall : 1+d ≤ 2*Real.exp (d/2) := by linarith [Real.add_one_le_exp (d/2)]
  have h2 : (1+d)^2 ≤ 4*Real.exp (Real.pi*d/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+d) hsmall 2
    rw [mul_pow, ← Real.exp_nat_mul] at hh
    have hπ := Real.pi_gt_three
    have he := Real.exp_le_exp.mpr (show (2:ℝ)*(d/2) ≤ Real.pi*d/2 by nlinarith only [mul_nonneg hd (by linarith : 0 ≤ Real.pi-2)])
    nlinarith only [hh,he]
  have heq : Real.exp (-(Real.pi*|x|/2))*Real.exp (-(Real.pi*|y|/2))*Real.exp (Real.pi*|x+y|/2) =
      Real.exp (-(Real.pi*d/2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [d]; ring
  have hfin : (1+d)^2 * Real.exp (-(Real.pi*d/2)) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h2
  calc _ = (U^a*V^b*W^(1/2:ℝ))*Real.exp (-(Real.pi*d/2)) := by rw [← heq]; ring
       _ ≤ (Z^(a+b+1/2)*(1+d)^2)*Real.exp (-(Real.pi*d/2)) := mul_le_mul_of_nonneg_right hpow (by positivity)
       _ ≤ _ := by
         rw [mul_assoc, mul_comm 4]
         exact mul_le_mul_of_nonneg_left hfin (Real.rpow_nonneg hpZ.le _)

/-- LEAF. Class MEDIUM. Pintz 2018 page 36, display 10.25.
On the exceptional strip the gamma quotient times the square root of
one plus the larger height is bounded by an absolute constant. -/
theorem eq25_gamma_pair_height_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1/2 ≤ t.re → t.re ≤ 1 →
      ‖Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t)‖ *
        Real.sqrt (1 + max |s.im| |t.im|) ≤ C := by
  obtain ⟨A, hA, hup⟩ := eq25_gamma_vertical_upper
  obtain ⟨B, hB, hinv⟩ := eq25_reciprocal_gamma_vertical
  refine ⟨4*A^2*B, by positivity, ?_⟩
  intro s t hs hs1 ht ht1
  let U := 1+|s.im|
  let V := 1+|t.im|
  let W := max U V
  let Z := 1+|s.im+t.im|
  let a := s.re-1/2
  let b := t.re-1/2
  let es := Real.exp (-(Real.pi*|s.im|/2))
  let et := Real.exp (-(Real.pi*|t.im|/2))
  let ez := Real.exp (Real.pi*|s.im+t.im|/2)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a+b ≤ 1 := by dsimp [a,b]; linarith
  have hgs : ‖Complex.Gamma s‖ ≤ A*U^a*es := hup s hs (by linarith)
  have hgt : ‖Complex.Gamma t‖ ≤ A*V^b*et := hup t ht (by linarith)
  have hgz := hinv (s+t) (by simp; linarith) (by simp; linarith)
  rw [Complex.add_re, Complex.add_im, show s.re+t.re-1/2 = a+b+1/2 by dsimp [a,b]; ring] at hgz
  change ‖(Complex.Gamma (s+t))⁻¹‖ * Z^(a+b+1/2) ≤ B*ez at hgz
  have hbal : U^a*V^b*W^(1/2:ℝ)*es*et*ez ≤ 4*Z^(a+b+1/2) :=
    eq25_gamma_height_balance s.im t.im a b ha hb hab
  have hw : 1+max |s.im| |t.im| = W := by dsimp [W,U,V]; exact add_max ..
  rw [hw, Real.sqrt_eq_rpow, div_eq_mul_inv, norm_mul, norm_mul]
  have hz : 0 < Z := by dsimp [Z]; positivity
  apply le_of_mul_le_mul_right (a := Z^(a+b+1/2)) ?_ (Real.rpow_pos_of_pos hz _)
  calc _ = (‖Complex.Gamma s‖ * ‖Complex.Gamma t‖ * W^(1/2:ℝ)) *
            (‖(Complex.Gamma (s+t))⁻¹‖ * Z^(a+b+1/2)) := by ring
       _ ≤ ((A*U^a*es)*(A*V^b*et)*W^(1/2:ℝ)) * (B*ez) := by
         have hu : 0 ≤ U := by dsimp [U]; positivity
         have hv : 0 ≤ V := by dsimp [V]; positivity
         have hw0 : 0 ≤ W := hu.trans (le_max_left _ _)
         have hes : 0 ≤ es := (Real.exp_pos _).le
         have het : 0 ≤ et := (Real.exp_pos _).le
         gcongr
       _ = (A^2*B)*(U^a*V^b*W^(1/2:ℝ)*es*et*ez) := by ring
       _ ≤ (A^2*B)*(4*Z^(a+b+1/2)) := mul_le_mul_of_nonneg_left hbal (by positivity)
       _ = _ := by ring

/-- LEAF. Class EASY. Pintz 2018 page 36, displays 10.25 and 10.26.
A pair in the strip with at least one height above T contributes at
most a constant times n divided by the square root of T. -/
theorem eq25_high_pair_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℂ) (n T : ℝ),
      1 / 2 ≤ s.re → s.re ≤ 1 → 1 / 2 ≤ t.re → t.re ≤ 1 → 1 ≤ n →
      0 < T → T ≤ max |s.im| |t.im| →
      ‖Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t) *
        (n : ℂ) ^ (s + t - 1)‖ ≤ C * n / Real.sqrt T := by
  obtain ⟨C, hC, hdecay⟩ := eq25_gamma_pair_height_decay
  refine ⟨C, hC, ?_⟩
  intro s t n T hs hs1 ht ht1 hn hT hh
  have hnp : 0 < n := by linarith
  have hp : n ^ (s + t - 1).re ≤ n := by
    apply (Real.rpow_le_rpow_of_exponent_le hn ?_).trans_eq (Real.rpow_one n)
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith
  let G := Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t)
  have hΓ : ‖G‖ * Real.sqrt T ≤ C := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith : T ≤ 1 + max |s.im| |t.im|)) (norm_nonneg _)).trans
      (hdecay s t hs hs1 ht ht1)
  change ‖G * (n : ℂ) ^ (s + t - 1)‖ ≤ _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnp, le_div_iff₀ (Real.sqrt_pos_of_pos hT),
    mul_right_comm]
  exact mul_le_mul hΓ hp (Real.rpow_nonneg hnp.le _) hC.le

open Classical in
/-- LEAF. Class EASY. Pintz 2018 pages 36 and 37, displays 10.25 to
10.27. Deleting every term above a height cutoff costs at most the
square of the family size times the uniform high pair estimate. -/
theorem eq25_discard_high_gamma_pairs :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ρ : Fin (K+1) → ℂ)
      (S : Fin (K+1) → Fin (K+1) → ℂ) (A n T : ℝ),
      (∀ i, 1/2 ≤ (ρ i).re ∧ (ρ i).re ≤ 1) → (∀ i j, ‖S i j‖ ≤ A) →
      1 ≤ n → 0 < T →
      let F i j := S i j * Aw i * Aw j *
        (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j) *
          (n : ℂ) ^ (ρ i + ρ j - 1))
      ‖(∑ i, ∑ j, F i j) - ∑ i, ∑ j,
          (if max |(ρ i).im| |(ρ j).im| ≤ T then F i j else 0)‖ ≤
        ((K : ℝ)+1)^2 * A * C * n / Real.sqrt T := by
  obtain ⟨C, hC, hpair⟩ := eq25_high_pair_power_bound
  refine ⟨C, hC, ?_⟩
  intro K ρ S A n T hρ hS hn hT F
  have hA := (norm_nonneg _).trans (hS 0 0)
  have hn0 : 0 ≤ n := by linarith
  have hw (i : Fin (K+1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  let D i j := F i j - (if max |(ρ i).im| |(ρ j).im| ≤ T then F i j else 0)
  have hD (i j : Fin (K+1)) : ‖D i j‖ ≤ A * (C*n/Real.sqrt T) := by
    dsimp only [D]
    split_ifs with h
    · simp only [sub_self,norm_zero]; positivity
    · rw [sub_zero]; dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, hw, hw, mul_one, mul_one]
      exact mul_le_mul (hS i j)
        (hpair _ _ n T (hρ i).1 (hρ i).2 (hρ j).1 (hρ j).2 hn hT (le_of_not_ge h))
        (norm_nonneg _) hA
  simp only [← sum_sub_distrib]
  change ‖∑ i, ∑ j, D i j‖ ≤ _
  calc _ ≤ ∑ i, ∑ j, ‖D i j‖ := (norm_sum_le ..).trans (sum_le_sum fun i _ => norm_sum_le ..)
       _ ≤ ∑ _i : Fin (K+1), ∑ _j : Fin (K+1), A * (C*n/Real.sqrt T) :=
         sum_le_sum fun i _ => sum_le_sum fun j _ => hD i j
       _ = _ := by simp; ring

open scoped ArithmeticFunction.vonMangoldt in
/-- Pintz 2018 page 16, display 6.1. The prime sum at a rational center
in primitive character coordinates. The outer Gauss sum uses modulus q.
The inner character has its primitive conductor. -/
noncomputable def eq25PrimitivePrimeArc (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
      ∑ m ∈ range (X+1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) * e (m * η)

/-- LEAF. Class EASY. Pintz 2018 pages 7 and 16, displays 2.1 and 6.1.
The additive phase at a rational center agrees with the finite additive
character used in the Gauss transform. -/
theorem eq25_rational_center_phase (q : ℕ) [NeZero q] (a m : ℕ) :
    e ((m : ℝ) * (a / q)) = ZMod.stdAddChar.mulShift (a : ZMod q) (m : ZMod q) := by
  rw [AddChar.mulShift_apply, show (a : ZMod q) * m = ((a * m : ℕ) : ℤ) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class EASY. Pintz 2018 page 16, display 6.1.
Above the denominator cutoff every retained prime is a unit. The
primitive character expansion on its rational arc is exact. -/
theorem eq25_prime_arc_dissection (q : ℕ) [NeZero q] (a X : ℕ) (Y η : ℝ) (hq : (q : ℝ) ≤ Y) :
    (∑ m ∈ range (X+1), ((if m.Prime ∧ Y < m then Λ m else 0 : ℝ) : ℂ) *
      e (m * ((a : ℝ) / q + η))) = eq25PrimitivePrimeArc q a X Y η := by
  classical
  unfold eq25PrimitivePrimeArc
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m.Prime ∧ Y < m
  · have hm : q < m := by exact_mod_cast hq.trans_lt h.2
    have hcop := h.1.coprime_iff_not_dvd.mpr (fun hd => hm.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
    have hu := (ZMod.isUnit_iff_coprime m q).mpr hcop
    have hχ (χ : DirichletCharacter ℂ q) :
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) = χ ((m : ZMod q)⁻¹) := by
      have hh := χ⁻¹.primitiveCharacter_apply_of_isCoprime (a := (m : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast] at hh
      rw [hh, MulChar.inv_apply, ← hu.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
    have hh := LeanLab.HardyLittlewood1923.Task52.additive_character_expansion_div
      (ZMod.stdAddChar.mulShift (a : ZMod q)) hu
    have he (u v : ℝ) : e (u + v) = e u * e v := by
      unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [ite_eq_left h, mul_add, he, eq25_rational_center_phase, hh]
    simp only [ite_eq_left h, hχ, mul_sum, sum_mul]
    apply sum_congr rfl
    intro χ _
    ring
  · simp [h]

/-- P0045 page 3, display 4. Reduced numerators a and positive denominators
q up to P, indexed by the pair consisting of q minus one and a. -/
noncomputable def eq25ArcIndices (P : ℝ) : Finset (ℕ × ℕ) :=
  ((range ⌊P⌋₊) ×ˢ (Icc 1 ⌊P⌋₊)).filter fun t => t.2 ≤ t.1+1 ∧ t.2.Coprime (t.1+1)

/-- P0045 page 3, display 4. The closed arc at a reduced rational center.
The first index is the denominator minus one. -/
def eq25ArcCell (X P : ℝ) (t : ℕ × ℕ) : Set ℝ :=
  Set.Icc (((t.2 : ℝ) - P/X) / (t.1+1)) (((t.2 : ℝ) + P/X) / (t.1+1))

/-- LEAF. Class EASY. P0045 page 3, display 4.
The native major arcs are exactly the finite union of the indexed cells. -/
theorem eq25_major_arcs_cells {X P : ℝ} (hX : 0 < X) (hP : 0 < P) :
    majorArcs X P = ⋃ t ∈ eq25ArcIndices P, eq25ArcCell X P t := by
  ext α
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, a, hq, hqP, ha, haq, hc, hl, hr⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hd := Nat.le_floor hqP
    refine ⟨(d,a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_Icc.mpr ⟨ha, haq.trans hd⟩⟩, haq, hc⟩, ?_⟩
    change _ ≤ α ∧ α ≤ _
    push_cast at hl hr
    constructor
    · convert hl using 1; field_simp
    · convert hr using 1; field_simp
  · rintro ⟨⟨d,a⟩, hm, hl, hr⟩
    obtain ⟨hm, haq, hc⟩ := mem_filter.mp hm
    obtain ⟨hd, ha⟩ := mem_product.mp hm
    have hq := mem_range.mp hd
    refine ⟨d+1, a, by omega, (by exact_mod_cast (show d+1 ≤ ⌊P⌋₊ by omega) : ((d+1 : ℕ) : ℝ) ≤ ⌊P⌋₊).trans
      (Nat.floor_le hP.le), (mem_Icc.mp ha).1, haq, hc, ?_, ?_⟩
    · push_cast; convert hl using 1; field_simp
    · push_cast; convert hr using 1; field_simp

/-- LEAF. Class EASY. P0045 page 3 and Pintz 2018 page 16.
Distinct reduced major arc cells are disjoint when twice P squared is
strictly less than X. -/
theorem eq25_major_cells_disjoint {X P : ℝ} (hX : 0 < X) (hP : 0 < P) (hsep : 2*P^2 < X) :
    Set.PairwiseDisjoint (eq25ArcIndices P : Set (ℕ × ℕ)) (eq25ArcCell X P) := by
  rintro ⟨d,a⟩ hda ⟨f,b⟩ hfb hne
  obtain ⟨hd, _, hac, hcop⟩ := show d < ⌊P⌋₊ ∧ a ∈ Icc 1 ⌊P⌋₊ ∧ a ≤ d+1 ∧ a.Coprime (d+1) by
    simpa [eq25ArcIndices, and_assoc] using hda
  obtain ⟨hf, _, hbc, hcop'⟩ := show f < ⌊P⌋₊ ∧ b ∈ Icc 1 ⌊P⌋₊ ∧ b ≤ f+1 ∧ b.Coprime (f+1) by
    simpa [eq25ArcIndices, and_assoc] using hfb
  let q := d+1
  let s := f+1
  have hq : (q : ℝ) ≤ P := (show (q : ℝ) ≤ (⌊P⌋₊ : ℕ) by exact_mod_cast (show q ≤ ⌊P⌋₊ by dsimp [q]; omega)).trans (Nat.floor_le hP.le)
  have hs : (s : ℝ) ≤ P := (show (s : ℝ) ≤ (⌊P⌋₊ : ℕ) by exact_mod_cast (show s ≤ ⌊P⌋₊ by dsimp [s]; omega)).trans (Nat.floor_le hP.le)
  have hqp : (0:ℝ) < q := by dsimp [q]; positivity
  have hsp : (0:ℝ) < s := by dsimp [s]; positivity
  have hsmall : P/X * (q+s : ℝ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hX]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hq hs) hP.le, hsep]
  apply Set.disjoint_left.mpr
  intro α hα hβ
  have hc (g c : ℕ) (h : α ∈ eq25ArcCell X P (g,c)) :
      (c : ℝ) - P/X ≤ α*((g+1 : ℕ) : ℝ) ∧ α*((g+1 : ℕ) : ℝ) ≤ c+P/X := by
    obtain ⟨hl, hr⟩ := h
    push_cast
    exact ⟨(div_le_iff₀ (by positivity)).mp hl, (le_div_iff₀ (by positivity)).mp hr⟩
  have h1 := hc d a hα
  have h2 := hc f b hβ
  change _ ≤ α*(q : ℝ) ∧ α*(q : ℝ) ≤ _ at h1
  change _ ≤ α*(s : ℝ) ∧ α*(s : ℝ) ≤ _ at h2
  have hleft : a*s < b*q+1 := by
    exact_mod_cast (show (a:ℝ)*s < b*q+1 by
      nlinarith only [mul_le_mul_of_nonneg_right h1.1 hsp.le, mul_le_mul_of_nonneg_right h2.2 hqp.le,hsmall])
  have hright : b*q < a*s+1 := by
    exact_mod_cast (show (b:ℝ)*q < a*s+1 by
      nlinarith only [mul_le_mul_of_nonneg_right h2.1 hqp.le, mul_le_mul_of_nonneg_right h1.2 hsp.le,hsmall])
  have he : a*s = b*q := by omega
  have hqs : q = s := Nat.dvd_antisymm
    (hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b))
    (hcop'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left s a))
  have hab : a = b := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ f) (by simpa only [hqs] using he)
  apply hne
  exact Prod.ext (by dsimp [q,s] at hqs; omega) hab

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class EASY. P0045 page 3 and Pintz 2018 page 16, display 6.1.
For disjoint cells and a prime cutoff at least P, the truncated binary
integral is a finite sum of integrals in primitive character coordinates. -/
theorem eq25_integral_primitive_arcs {X : ℕ} {P Y : ℝ} (hX : 0 < (X : ℝ)) (hP : 0 < P)
    (hsep : 2*P^2 < X) (hcut : P ≤ Y) (n : ℕ) :
    (∫ α in majorArcs X P, (∑ m ∈ range (X+1), ((if m.Prime ∧ Y < m then Λ m else 0 : ℝ) : ℂ) *
       e (m*α))^2 * e (-(n*α))) =
      ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
        (eq25PrimitivePrimeArc (t.1+1) t.2 X Y (α - (t.2 : ℝ)/(t.1+1)))^2 * e (-(n*α)) := by
  classical
  let S (α : ℝ) := ∑ m ∈ range (X+1), ((if m.Prime ∧ Y < m then Λ m else 0 : ℝ) : ℂ) * e (m*α)
  let F (α : ℝ) := S α ^ 2 * e (-(n*α))
  have hF : Continuous F := by unfold F S e; fun_prop
  change (∫ α in majorArcs X P, F α) = _
  rw [eq25_major_arcs_cells hX hP, integral_biUnion_finset (s := eq25ArcCell X P) (μ := volume) (f := F) _ (fun _ _ => measurableSet_Icc)
    (eq25_major_cells_disjoint hX hP hsep) (fun _ _ => hF.integrableOn_Icc)]
  apply sum_congr rfl
  intro t ht
  have hq := mem_range.mp (mem_product.mp (mem_filter.mp ht).1).1
  have hqY : ((t.1+1 : ℕ) : ℝ) ≤ Y := (show ((t.1+1 : ℕ) : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast (show t.1+1 ≤ ⌊P⌋₊ by omega)).trans
    ((Nat.floor_le hP.le).trans hcut)
  apply setIntegral_congr_fun measurableSet_Icc
  intro α _
  have h := eq25_prime_arc_dissection (t.1+1) t.2 X Y (α - t.2/(t.1+1)) hqY
  push_cast at h
  rw [add_sub_cancel] at h
  exact congrArg (fun z : ℂ => z^2 * e (-(n*α))) h

/-- LEAF. Class EASY. P0045 page 3 and Pintz 2018 page 16, display 6.1.
Every admissible parameter eventually gives disjoint cells and lies
below the cutoff for each exponent at most one half. -/
theorem eq25_primitive_cutoff_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, PRange X P → ∀ ε : ℝ, ε ≤ 1/2 →
      0 < X ∧ 0 < P ∧ 2*P^2 < X ∧ P ≤ X^(1-ε) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.18)).eventually_ge_atTop 3] with X hX h18
  intro P hp ε hε
  have hx : 0 < X := by linarith
  have hP := (Real.rpow_pos_of_pos hx (0.4:ℝ)).trans_le hp.1
  refine ⟨hx,hP,?_,hp.2.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))⟩
  have h82 : P^2 ≤ X^(0.82:ℝ) := by
    calc P^2 ≤ (X^(0.41:ℝ))^2 := pow_le_pow_left₀ hP.le hp.2 2
         _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hh := mul_lt_mul_of_pos_right (by linarith : 2 < X^(0.18:ℝ)) (Real.rpow_pos_of_pos hx (0.82:ℝ))
  rw [← Real.rpow_add hx, show (0.18:ℝ) + 0.82 = 1 by norm_num, Real.rpow_one] at hh
  linarith

/-- Pintz 2018 pages 7 and 8, displays 2.1 to 2.3. One modulus in
the binary singular series. The inverse characters occur in the two
Gauss factors and the forward characters occur in the additive sum. -/
noncomputable def eq25CharacterTerm {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | q+1 =>
    if h : r ∣ q+1 ∧ s ∣ q+1 then
      let χq := DirichletCharacter.changeLevel h.1 χ
      let ψq := DirichletCharacter.changeLevel h.2 ψ
      gaussSum χq⁻¹ ZMod.stdAddChar * gaussSum ψq⁻¹ ZMod.stdAddChar / ((q+1).totient : ℂ)^2 *
        ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime (q+1)),
          χq (a : ZMod (q+1)) * ψq (a : ZMod (q+1)) * e (-((n:ℝ)*a/(q+1)))
    else 0

/-- Pintz 2018 page 8, display 2.3 and page 37, display 10.27.
The effective series includes the pair only when its conductor lcm
lies within the common arc parameter. -/
noncomputable def eq25CutSeries {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (P : ℝ) (n : ℕ) : ℂ :=
  if (Nat.lcm r s : ℝ) ≤ P then ∑' q : ℕ, eq25CharacterTerm χ ψ n q else 0

/-- LEAF. Class EASY. Pintz 2018 pages 7 and 33, displays 2.2 and 10.4.
The complete numerator sum of two shifted Gauss factors is the
coefficient for that modulus. -/
theorem eq25_character_term_shifted {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hr : r ∣ d+1) (hs : s ∣ d+1) :
    let χq := DirichletCharacter.changeLevel hr χ
    let ψq := DirichletCharacter.changeLevel hs ψ
    eq25CharacterTerm χ ψ n (d+1) =
      ∑ a ∈ (range (d+1)).filter (fun a => a.Coprime (d+1)),
        (gaussSum χq⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) / ((d+1).totient : ℂ)) *
        (gaussSum ψq⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) / ((d+1).totient : ℂ)) *
        e (-((n:ℝ)*a/(d+1))) := by
  intro χq ψq
  rw [eq25CharacterTerm, dite_eq_left ⟨hr,hs⟩, mul_sum]
  apply sum_congr rfl
  intro a ha
  have hu := (ZMod.isUnit_iff_coprime a (d+1)).mpr (mem_filter.mp ha).2
  have hg (θ : DirichletCharacter ℂ (d+1)) :
      gaussSum θ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) = θ (a : ZMod (d+1)) * gaussSum θ⁻¹ ZMod.stdAddChar := by
    simpa only [inv_inv,hu.unit_spec] using gaussSum_mulShift_eq θ⁻¹ ZMod.stdAddChar hu.unit
  rw [hg,hg]
  dsimp only [χq,ψq]
  ring

/-- LEAF. Class EASY. P0045 page 2, display 2 and Pintz 2018 page 19.
The native binary singular series equals the Perelli prime product. -/
theorem eq25_sing_perelli (n : ℕ) : sing n = LeanLab.Perelli1996.Sing n := by
  rw [LeanLab.Perelli1996.sing_eq]
  apply tprod_congr
  intro p
  unfold LeanLab.Perelli1996.singF
  split_ifs
  · have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hden : (p.1 : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hden]
    ring
  · rfl

open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 pages 18 and 19 and P0045 page 2.
Each pole pair coefficient is the signed Ramanujan term for the
classical binary singular series. -/
theorem eq25_pole_character_term (n q : ℕ) :
    eq25CharacterTerm (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n q =
      LeanLab.Perelli1996.Series320.coefficient n q := by
  cases q with
  | zero => simp [eq25CharacterTerm,Series320.coefficient_zero]
  | succ d =>
    rw [eq25CharacterTerm, dite_eq_left ⟨one_dvd _,one_dvd _⟩]
    simp only [DirichletCharacter.changeLevel_one, inv_one, LeanLab.Zhan1991.gaussSum_one_wk]
    have hs : (∑ a ∈ (range (d+1)).filter (fun a => a.Coprime (d+1)),
        (1 : DirichletCharacter ℂ (d+1)) (a : ZMod (d+1)) *
        (1 : DirichletCharacter ℂ (d+1)) (a : ZMod (d+1)) * e (-((n:ℝ)*a/(d+1)))) =
        RamanujanInt400.ramanujanSumInt (d+1) (-(n:ℤ)) := by
      apply sum_congr rfl
      intro a ha
      have hu := (ZMod.isUnit_iff_coprime a (d+1)).mpr (mem_filter.mp ha).2
      rw [MulChar.one_apply hu, one_mul, one_mul]
      unfold e Kernel.e
      congr 1
      push_cast
      ring
    rw [hs, RamanujanInt400.ramanujanSumInt_eq_natAbs _ _ (Nat.succ_pos _), Int.natAbs_neg,
      Int.natAbs_natCast, Series320.coefficient]
    simp only [pow_two]

/-- LEAF. Class EASY. Pintz 2018 page 19 and page 37, display 10.27.
The effective coefficient of the pole pair is exactly the native
singular series at every positive input and every P at least one. -/
theorem eq25_pole_cut_series {P : ℝ} (hP : 1 ≤ P) {n : ℕ} (hn : 0 < n) :
    eq25CutSeries (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) P n = (sing n : ℂ) := by
  unfold eq25CutSeries
  simp only [Nat.lcm_self, Nat.cast_one, ite_eq_left hP]
  simp_rw [eq25_pole_character_term]
  rw [LeanLab.Perelli1996.Series320.tsum_coefficient _ hn, eq25_sing_perelli]

/-- Pintz 2018 page 5, display 1.22. The five conductor quantities that
govern relative decay of the binary generalized singular series. The
argument c is the conductor of the product at the common level. -/
noncomputable def eq25PairScale (r s c n : ℕ) : ℝ :=
  max ((r : ℝ)^2 / (Nat.gcd r s : ℝ)^2) (max ((s : ℝ)^2 / (Nat.gcd r s : ℝ)^2)
    (max ((r : ℝ) / (Nat.gcd n r : ℝ)) (max ((s : ℝ) / (Nat.gcd n s : ℝ)) c)))

/-- LEAF. Class EASY. Pintz 2018 page 5, display 1.22 and Pintz ELAZ
page 245, display 15.21. A small conductor quotient divides the common
factorial used for all exceptional pairs. -/
theorem eq25_quotient_divides_factorial {r n : ℕ} (hr : 1 ≤ r) {V : ℝ}
    (h : (r : ℝ) / (Nat.gcd n r : ℝ) < V) : r ∣ (⌈V⌉₊).factorial * n := by
  obtain ⟨d,hd⟩ := Nat.gcd_dvd_right n r
  have hg := Nat.gcd_pos_of_pos_right n hr
  have hdpos : 0 < d := by
    by_contra! hh
    have he : d = 0 := by omega
    rw [he,mul_zero] at hd
    omega
  have hg0 : (Nat.gcd n r : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hquot : (r : ℝ) / (Nat.gcd n r : ℝ) = d := by
    rw [div_eq_iff hg0,mul_comm]
    exact_mod_cast hd
  rw [hquot] at h
  have hle : d ≤ ⌈V⌉₊ := by exact_mod_cast h.le.trans (Nat.le_ceil V)
  exact (dvd_of_eq (hd.trans (Nat.mul_comm _ _))).trans
    (mul_dvd_mul (Nat.dvd_factorial hdpos hle) (Nat.gcd_dvd_left n r))

/-- LEAF. Class EASY. Pintz 2018 page 5, display 1.21 and Pintz ELAZ
page 245, displays 15.20 and 15.21. At all large U the logarithmic
decay is at most delta as soon as U is at least delta to minus three. -/
theorem eq25_relative_log_threshold (A : ℝ) (hA : 0 ≤ A) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ U : ℝ, Y ≤ U → ∀ δ : ℝ, 0 < δ → δ^(-3:ℤ) ≤ U →
      A * Real.log U ^ 2 / Real.sqrt U ≤ δ := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/6)).bound
    (by positivity : 0 < 1 / (A+1))
  obtain ⟨b,hb⟩ := eventually_atTop.mp hh
  refine ⟨max 1 b,le_max_left _ _,?_⟩
  intro U hU δ hd hdu
  have hu : 0 < U := zero_lt_one.trans_le ((le_max_left 1 b).trans hU)
  let t := U^(1/6:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have h6 : t^6 = U := by dsimp [t]; rw [← Real.rpow_natCast,← Real.rpow_mul hu.le]; norm_num
  have hsqrt : Real.sqrt U = t^3 := by
    rw [← h6,show t^6 = (t^3)^2 by ring,Real.sqrt_sq (by positivity)]
  have hlog := hb U ((le_max_right 1 b).trans hU)
  change ‖Real.log U ^ (2:ℝ)‖ ≤ 1 / (A+1) * ‖t‖ at hlog
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg ht.le,one_div,← div_eq_inv_mul] at hlog
  have hmain : A * Real.log U^2 ≤ t := by
    have := (le_div_iff₀ (by positivity : 0 < A+1)).mp hlog
    nlinarith only [this,sq_nonneg (Real.log U)]
  have hinv : (δ⁻¹)^3 ≤ (t^2)^3 := by
    rw [show (t^2)^3 = t^6 by ring,h6,inv_pow]
    simpa only [zpow_neg, zpow_ofNat] using hdu
  have hδ := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hinv
  have hδ' := mul_le_mul_of_nonneg_left hδ hd.le
  rw [mul_inv_cancel₀ hd.ne'] at hδ'
  rw [hsqrt,div_le_iff₀ (by positivity)]
  nlinarith only [hmain,mul_le_mul_of_nonneg_right hδ' ht.le]

/-- LEAF. Class EASY. Pintz 2018 page 5, displays 1.21 and 1.22 and
Pintz ELAZ page 245. The source decay yields one factorial for all
conductor pairs at a given tolerance and the relative off divisor bound. -/
theorem eq25_relative_exception_cutoff (A Y : ℝ) (hA : 0 ≤ A) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ r s c n : ℕ, 1 ≤ r → 1 ≤ s → ∀ F : ℂ,
      (Y ≤ eq25PairScale r s c n → ‖F‖ ≤ A * sing n *
        Real.log (eq25PairScale r s c n)^2 / Real.sqrt (eq25PairScale r s c n)) →
      ¬ (r ∣ (⌈δ^(-3:ℤ)⌉₊).factorial*n ∧ s ∣ (⌈δ^(-3:ℤ)⌉₊).factorial*n ∧ (c:ℝ) < δ^(-3:ℤ)) →
      ‖F‖ ≤ δ * sing n := by
  obtain ⟨Z,hZ,hdec⟩ := eq25_relative_log_threshold A hA
  have hM := hZ.trans (le_max_right Y Z)
  refine ⟨(max Y Z)⁻¹,by positivity,?_⟩
  intro δ hδ hsmall r s c n hr hs F hF hout
  have h1 : max Y Z < δ⁻¹ := (lt_inv_comm₀ hδ (by linarith)).mp hsmall
  have hm : max Y Z ≤ δ^(-3:ℤ) := by
    rw [show δ^(-3:ℤ) = (δ⁻¹)^3 by rw [zpow_neg,inv_pow]; norm_cast]
    exact h1.le.trans (le_self_pow₀ (by linarith) (by norm_num))
  let U := eq25PairScale r s c n
  have hu : δ^(-3:ℤ) ≤ U := by
    by_contra! h
    have h₁ : (r:ℝ)/(Nat.gcd n r:ℝ) ≤ U :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h₂ : (s:ℝ)/(Nat.gcd n s:ℝ) ≤ U :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h₃ : (c:ℝ) ≤ U :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact hout ⟨eq25_quotient_divides_factorial hr (h₁.trans_lt h),
      eq25_quotient_divides_factorial hs (h₂.trans_lt h), h₃.trans_lt h⟩
  have hb := hF ((le_max_left _ _).trans (hm.trans hu))
  have hd := mul_le_mul_of_nonneg_right (hdec U ((le_max_right _ _).trans (hm.trans hu)) δ hδ hu)
    (Lemma62Port.sing_nonneg' n)
  change ‖F‖ ≤ A * sing n * Real.log U^2 / Real.sqrt U at hb
  exact hb.trans ((le_of_eq (by ring : A * sing n * Real.log U^2 / Real.sqrt U =
    A * Real.log U^2 / Real.sqrt U * sing n)).trans hd)

open Classical in
/-- LEAF. Class EASY. P0045 pages 4 and 5 and Pintz 2018 pages 8
and 33. The actual finite zero box has an indexing with exactly the
analytic order of each zero and a separate index for the pole. -/
theorem eq25_full_zero_inventory (X H T P : ℝ) :
    ∃ (K : ℕ) (r : Fin (K+1) → ℕ) (χ : (i : Fin (K+1)) → DirichletCharacter ℂ (r i))
      (ρ : Fin (K+1) → ℂ), r 0 = 1 ∧ χ 0 = 1 ∧ ρ 0 = 1 ∧
      (∀ i, i ≠ 0 → (⟨r i,χ i,ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈ EZero X H T P) ∧
      ∀ w ∈ EZero X H T P,
        ((univ.erase (0 : Fin (K + 1))).filter fun i =>
          (⟨r i,χ i,ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
            analyticOrderNatAt (Lfun w.2.1) w.2.2 := by
  classical
  let W := Σ q : ℕ, DirichletCharacter ℂ q × ℂ
  let S := (ZeroFamily373.EZero_finite X H T P).toFinset
  let ord (w : W) := analyticOrderNatAt (Lfun w.2.1) w.2.2
  let L := S.val.bind fun w => Multiset.replicate (ord w) w
  let K := L.toList.length
  let v : List.Vector W K := ⟨L.toList,rfl⟩
  let z : Fin (K+1) → W := Fin.cases ⟨1,1,1⟩ v.get
  refine ⟨K,fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2,rfl,rfl,rfl,?_,?_⟩
  · intro i
    refine Fin.cases (by simp) (fun j _ => ?_) i
    change v.get j ∈ EZero X H T P
    have hj : v.get j ∈ L.toList := List.get_mem _ _
    obtain ⟨w,hw,hm⟩ := Multiset.mem_bind.mp (Multiset.mem_toList.mp hj)
    have he := Multiset.eq_of_mem_replicate hm
    exact he ▸ ((ZeroFamily373.EZero_finite X H T P).mem_toFinset.mp (show w ∈ S from hw))
  · intro w hw
    have hcount : L.count w = ord w := by
      rw [show L.count w = ∑ x ∈ S, (Multiset.replicate (ord x) x).count w from Multiset.count_bind]
      simp only [Multiset.count_replicate, sum_ite_eq', (ZeroFamily373.EZero_finite X H T P).mem_toFinset.mpr hw, ite_true, S]
    have hv : v.toList.count w = L.count w := by
      change L.toList.count w = L.count w
      simpa only [Multiset.coe_toList] using
        (show L.toList.count w = (L.toList : Multiset W).count w from (Multiset.coe_count w L.toList).symm)
    change ((univ.erase (0:Fin (K+1))).filter (fun i => z i = w)).card = ord w
    rw [Fin.univ_succ, erase_cons, filter_map,card_map]
    exact (Fin.card_filter_univ_eq_vector_get_eq_count w v).trans (hv.trans hcount)

open Classical in
/-- LEAF. Class MEDIUM. P0045 pages 5 and 6, Pintz ELAZ page 245,
Pintz 2018 pages 5, 16 and 33 to 37, displays 6.1 and 10.22 to 10.27.
Compare the dissected primitive character integral with full period
low zero modes at one parameter on the integer half window. The estimate holds for each indexing with full analytic order. The pair
coefficients are the actual lcm restricted generalized singular series.
The secondary estimates use the five conductor quantities in display 1.22. The parameter is chosen independently of the later coefficient tolerance. -/
theorem eq25_primitive_mode_expansion :
    ∃ c B H0 T0 A Y : ℝ, 0 < c ∧ 0 ≤ A ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ ε σ D : ℝ,
          0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧ ∀ (K : ℕ)
                (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                let cond (i j : Fin (K+1)) :=
                  (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (r i) (r j)) (χ i) *
                   DirichletCharacter.changeLevel (Nat.dvd_lcm_right (r i) (r j)) (χ j)).conductor
                let Sg (i j : Fin (K+1)) := eq25CutSeries (χ i) (χ j) P
                let I := Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1)
                let mode (i : Fin (K + 1)) (α : ℝ) :=
                  ∑ m ∈ I, (m : ℂ) ^ (ρ i - 1) * e (m * α)
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  (∀ i j, (i,j) ≠ (0,0) → ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, let U := eq25PairScale (r i) (r j) (cond i j) n
                    Y ≤ U → ‖Sg i j n‖ ≤ A * sing n * Real.log U^2 / Real.sqrt U) ∧
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1+1) t.2 X ((X : ℝ)^(1-ε))
                      (α - (t.2 : ℝ)/(t.1+1)))^2 * e (-(n*α))) -
                    ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                      (∫ α in (0 : ℝ)..1, mode i α * mode j α * e (-(n * α)))‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  classical
  obtain ⟨c, B, H0, T0, A, Y, hc, hA, hcoefficients⟩ :=
    Task6860.eq25_primitive_mode_coefficient_leaf
  refine ⟨c, B, H0, T0, A, Y, hc, hA, ?_⟩
  intro H T hH hT
  obtain ⟨ε, σ, D, hε, hεh, hσ, X0, hX⟩ := hcoefficients H T hH hT
  refine ⟨ε, σ, D, hε, hεh, hσ, X0, ?_⟩
  intro X hX
  obtain ⟨P, hp0, hp1, hcoefficientData⟩ := hX X hX
  have happroximation :=
    Task6860.eq25_primitive_mode_approximation_leaf c B H0 T0 A Y hc hA
      H T hH hT ε σ D hε hεh hσ X0 X hX P hp0 hp1
  refine ⟨P, hp0, hp1, ?_⟩
  intro K r χ ρ hr hχ hρ hzeros hmult
  have hcoefficientData :=
    hcoefficientData K r χ ρ hr hχ hρ hzeros hmult
  have happroximation := happroximation K r χ ρ hr hχ hρ hzeros hmult
  constructor
  · simpa only [Task6860.eq25CutSeries, eq25CutSeries, Task6860.eq25PairScale,
      eq25PairScale] using hcoefficientData
  · simpa only [Task6860.eq25CutSeries, eq25CutSeries, Task6860.eq25PrimitivePrimeArc,
      eq25PrimitivePrimeArc, Task6860.eq25ArcIndices, eq25ArcIndices,
      Task6860.eq25ArcCell, eq25ArcCell] using happroximation

open Classical in
open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class MEDIUM. P0045 pages 5 and 6, Pintz 2018 page 5, pages
33 to 37 and display 10.22. The integer formula compares the
truncated prime integral with full period zero modes on the integer
half window. All pairs and all inputs use the same parameter. The
effective coefficients include the conductor lcm restriction. -/
theorem eq25_integer_mode_expansion :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T → ∃ δ0 : ℝ, 0 < δ0 ∧
        ∀ δ : ℝ, 0 < δ → δ < δ0 → ∃ (C : ℕ) (ε σ D : ℝ), 1 ≤ C ∧
          0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < σ ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧ ∃ K : ℕ,
              ∃ (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
                (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
                (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
                r 0 = 1 ∧ ρ 0 = 1 ∧
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) ∧
                (∀ w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) ∧
                let I := Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1)
                let mode (i : Fin (K + 1)) (α : ℝ) :=
                  ∑ m ∈ I, (m : ℂ) ^ (ρ i - 1) * e (m * α)
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  Sg 0 0 n = (sing n : ℂ) ∧ (∀ i j, ‖Sg i j n‖ ≤ sing n) ∧
                  (∀ i j, ¬ (r i ∣ C * n ∧ r j ∣ C * n ∧ (cond i j : ℝ) < δ ^ (-3 : ℤ)) →
                    ‖Sg i j n‖ ≤ δ * sing n) ∧
                  ‖(∫ α in majorArcs X P,
                    (∑ m ∈ range (X + 1), ((if m.Prime ∧ (X : ℝ) ^ (1 - ε) < m
                      then Λ m else 0 : ℝ) : ℂ) * e (m * α)) ^ 2 * e (-(n * α))) -
                    ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
                      (∫ α in (0 : ℝ)..1, mode i α * mode j α * e (-(n * α)))‖ ≤ B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  classical
  obtain ⟨c,B,H0,T0,A,Y,hc,hA,hf⟩ := eq25_primitive_mode_expansion
  refine ⟨c,B,H0,T0,hc,?_⟩
  intro H T hH hT
  obtain ⟨δ0,hδ0,hδ⟩ := eq25_relative_exception_cutoff A Y hA
  refine ⟨δ0,hδ0,?_⟩
  intro δ hpos hsmall
  let C := (⌈δ ^ (-3:ℤ)⌉₊).factorial
  have hC : 1 ≤ C := Nat.factorial_pos _
  obtain ⟨ε,σ,D,hε,hεh,hσ,X0,hY⟩ := hf H T hH hT
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 eq25_primitive_cutoff_eventually
  refine ⟨C,ε,σ,D,hC,hε,hεh,hσ,max X0 ⌈max 2 Z⌉₊,?_⟩
  intro X hl
  have hx : max 2 Z ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right X0 _).trans hl)
  have hx2 := (le_max_left 2 Z).trans hx
  obtain ⟨P,hp0,hp1,hfamily⟩ := hY X ((le_max_left _ _).trans hl)
  obtain ⟨K,r,χ,ρ,hr,hχ,hρ,hzeros,hmult⟩ := eq25_full_zero_inventory X H T P
  have hdata := hfamily K r χ ρ hr hχ hρ hzeros hmult
  have hp : PRange X P := ⟨(Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)).trans hp0,hp1⟩
  obtain ⟨hx0,hpPos,hsep,hcut⟩ := hZ X ((le_max_right 2 Z).trans hx) P hp ε hεh
  let cond (i j : Fin (K+1)) := (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (r i) (r j)) (χ i) *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right (r i) (r j)) (χ j)).conductor
  let Sg (i j : Fin (K+1)) := eq25CutSeries (χ i) (χ j) P
  let z (i : Fin (K+1)) : Σ q : ℕ, DirichletCharacter ℂ q × ℂ := ⟨r i,χ i,ρ i⟩
  have hord (w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) :
      ((univ.erase (0 : Fin (K+1))).filter (fun i => z i = w)).card ≤ analyticOrderNatAt (Lfun w.2.1) w.2.2 := by
    by_cases hw : w ∈ EZero X H T P
    · exact (hmult w hw).le
    · have he : ((univ.erase (0 : Fin (K+1))).filter (fun i => z i = w)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hm, heq⟩ := mem_filter.mp hi
        exact hw (heq ▸ (show z i ∈ EZero X H T P from hzeros i (mem_erase.mp hm).1))
      rw [he,card_empty]
      exact Nat.zero_le _
  refine ⟨P,hp0,hp1,K,r,χ,ρ,cond,Sg,hr,hρ,hzeros,hord,?_⟩
  intro I mode n hn hlo hhi
  obtain ⟨hsg, hraw, hm⟩ := hdata n hn hlo hhi
  have hPone : 1 ≤ P := (Real.one_le_rpow (by linarith : 1 ≤ (X:ℝ)) (by norm_num)).trans hp.1
  have hnpos : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have h00 : Sg 0 0 n = (sing n : ℂ) := by
    have hpole {v : ℕ} (θ : DirichletCharacter ℂ v) (hv : v=1) (hθ : θ=1) :
        eq25CutSeries θ θ P n = (sing n : ℂ) := by
      subst v; subst θ
      exact eq25_pole_cut_series hPone hnpos
    exact hpole _ hr hχ
  have hrpos (i : Fin (K+1)) : 1 ≤ r i := by
    by_cases hi : i = 0
    · rw [hi,hr]
    · exact (hzeros i hi).1
  refine ⟨h00,?_,?_,?_⟩
  · intro i j
    by_cases h : (i,j) = (0,0)
    · have hi := congrArg Prod.fst h
      have hj := congrArg Prod.snd h
      change i=0 at hi
      change j=0 at hj
      subst i; subst j
      rw [h00,Complex.norm_real,Real.norm_of_nonneg (Lemma62Port.sing_nonneg' n)]
    · exact hsg i j h
  · intro i j hout
    exact hδ δ hpos hsmall (r i) (r j) (cond i j) n (hrpos i) (hrpos j) (Sg i j n) (hraw i j) hout
  · rw [eq25_integral_primitive_arcs hx0 hpPos hsep hcut n]
    exact hm

/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. Summing the two
shifted Gauss factors over all additive frequencies gives the binary
convolution of the two characters. -/
theorem eq25_gauss_pair_fourier {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (m : ZMod q) :
    (∑ a : ZMod q, gaussSum χ (ZMod.stdAddChar.mulShift a) *
      gaussSum ψ (ZMod.stdAddChar.mulShift a) * ZMod.stdAddChar (a * -m)) =
      (q : ℂ) * ∑ x : ZMod q, χ x * ψ (m - x) := by
  classical
  let E : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have hpair (a : ZMod q) :
      gaussSum χ (E.mulShift a) * gaussSum ψ (E.mulShift a) * E (a * -m) =
        ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * E (a * (x + y - m)) := by
    rw [gaussSum, gaussSum, sum_mul_sum]
    simp_rw [sum_mul, AddChar.mulShift_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show a*(x+y-m) = a*x+a*y+a*(-m) by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hortho (x : ZMod q) :
      (∑ y : ZMod q, (χ x * ψ y) * ∑ a : ZMod q, E (a * (x+y-m))) =
        (q:ℂ) * (χ x * ψ (m-x)) := by
    simp_rw [E, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    refine (sum_eq_single (m-x) (fun y _ hy => ?_) (by simp)).trans ?_
    · have hh : x+y-m ≠ 0 := fun h => hy (by linear_combination h)
      rw [ite_eq_right hh,Nat.cast_zero,mul_zero]
    · rw [show x+(m-x)-m = 0 by ring,ite_eq_left rfl,mul_comm]
  calc _ = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * E (a*(x+y-m)) :=
         sum_congr rfl fun a _ => hpair a
       _ = ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * ∑ a : ZMod q, E (a*(x+y-m)) := by
         rw [sum_comm]
         refine sum_congr rfl fun x _ => ?_
         rw [sum_comm]; simp_rw [mul_sum]
       _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => hortho x

/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. At the lcm of
the two conductors the paired Gauss transform vanishes at nonunits. -/
theorem eq25_gauss_nonunit_vanish {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (hq : Nat.lcm χ.conductor ψ.conductor = q) {a : ZMod q} (ha : ¬ IsUnit a) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) * gaussSum ψ (ZMod.stdAddChar.mulShift a) = 0 := by
  let E := ZMod.stdAddChar.mulShift a
  have he : ¬ E.IsPrimitive := AddChar.not_isPrimitive_mulShift _ ha
  obtain ⟨d,hd,hdq,hde⟩ := E.exists_divisor_of_not_isPrimitive he
  by_contra hn
  have hc := factorsThrough_of_gaussSum_ne_zero E hd hde (left_ne_zero_of_mul hn)
  have hp := factorsThrough_of_gaussSum_ne_zero E hd hde (right_ne_zero_of_mul hn)
  have hdiv : q ∣ d := hq ▸ Nat.lcm_dvd (χ.conductor_dvd_of_mem_conductorSet hc)
    (ψ.conductor_dvd_of_mem_conductorSet hp)
  exact hdq.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)) hdiv)

/-- LEAF. Class MEDIUM. Pintz 2018 page 19, display 7.9.
At the conductor lcm the actual coefficient equals the normalized
binary convolution of the inverse characters. -/
theorem eq25_base_character_convolution {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hL : Nat.lcm r s = d+1) :
    let χq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_left r s) χ
    let ψq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_right r s) ψ
    eq25CharacterTerm χ ψ n (d+1) =
      (((d+1 : ℕ) : ℂ) / ((d+1).totient : ℂ)^2) *
        ∑ x : ZMod (d+1), χq⁻¹ x * ψq⁻¹ ((n : ZMod (d+1)) - x) := by
  classical
  intro χq ψq
  let q := d+1
  let E : AddChar (ZMod (d+1)) ℂ := ZMod.stdAddChar
  let G (a : ZMod (d+1)) := gaussSum χq⁻¹ (E.mulShift a) * gaussSum ψq⁻¹ (E.mulShift a) *
    E (a * -(n : ZMod (d+1)))
  have hc : Nat.lcm χq⁻¹.conductor ψq⁻¹.conductor = d+1 := by
    simpa only [χq, ψq,DirichletCharacter.conductor_inv,DirichletCharacter.conductor_changeLevel,
      show χ.conductor = r from hχ, show ψ.conductor = s from hψ] using hL
  have hphase (a : ℕ) : E ((a : ZMod (d+1)) * -(n : ZMod (d+1))) = e (-((n:ℝ)*a/(d+1))) := by
    dsimp [E]
    rw [show (a : ZMod (d+1)) * -(n : ZMod (d+1)) = ((-((a:ℤ)*n) : ℤ) : ZMod (d+1)) by push_cast; ring,
      ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    ring
  have hsum : (∑ a ∈ (range q).filter (fun a => a.Coprime q), G (a : ZMod (d+1))) = ∑ a, G a := by
    rw [sum_filter]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro a
    have he : (ZMod.finEquiv q) a = (a.val : ZMod (d+1)) := by
      change (ZMod.finEquiv (d+1) a) = (a.val : ZMod (d+1))
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (d+1) a)]
      rfl
    change _ = G (ZMod.finEquiv q a)
    rw [he]
    split_ifs with hh
    · rfl
    · have hu : ¬ IsUnit (a.val : ZMod (d+1)) := fun h => hh ((ZMod.isUnit_iff_coprime _ _).mp h)
      dsimp only [G,E]; rw [eq25_gauss_nonunit_vanish _ _ hc hu, zero_mul]
  rw [eq25_character_term_shifted χ ψ n (hL ▸ Nat.dvd_lcm_left _ _) (hL ▸ Nat.dvd_lcm_right _ _)]
  calc _ = (∑ a ∈ (range q).filter (fun a => a.Coprime q), G (a : ZMod (d+1))) / ((d+1).totient : ℂ)^2 := by
         rw [sum_div]
         refine sum_congr rfl fun a _ => ?_
         simp only [G,hphase,E,χq,ψq]
         ring
       _ = _ := by rw [hsum, show (∑ a, G a) = _ from eq25_gauss_pair_fourier χq⁻¹ ψq⁻¹ n]; ring

open Classical in
/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. The sharp
local majorant for the base coefficient counts pairs of units whose
sum is the target residue. -/
theorem eq25_base_character_bound {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hL : Nat.lcm r s = d+1) :
    ‖eq25CharacterTerm χ ψ n (d+1)‖ ≤
      (((d+1 : ℕ) : ℝ) / ((d+1).totient : ℝ)^2) *
        ((univ.filter (fun x : ZMod (d+1) => IsUnit x ∧ IsUnit ((n : ZMod (d+1))-x))).card : ℝ) := by
  classical
  let χq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_left r s) χ
  let ψq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_right r s) ψ
  have hu (θ : DirichletCharacter ℂ (d+1)) (x : ZMod (d+1)) :
      ‖θ x‖ = if IsUnit x then (1:ℝ) else 0 := by
    split_ifs with h
    · simpa only [h.unit_spec] using DirichletCharacter.unit_norm_eq_one θ h.unit
    · rw [MulChar.map_nonunit _ h,norm_zero]
  rw [eq25_base_character_convolution χ ψ n hχ hψ hL,norm_mul,norm_div,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans_eq
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  rw [norm_mul, hu, hu]
  split_ifs <;> simp_all

end LeanLab.LPZ2007
