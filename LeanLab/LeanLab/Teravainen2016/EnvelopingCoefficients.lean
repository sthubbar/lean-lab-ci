/- Section 4, pages 13 to 17. The coefficient proofs come from EnvelopingFourierSplit and VDecay1122b.
Both files import MainInputsRestriction. This module supplies their closed argument to that file.
AI wrote the Lean code. -/
import LeanLab.Teravainen2016.EnvelopingWeights

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Display 4.3 as a function of the transported representative t, before the
substitution t equal to n, or M when n is 0. Its period divides P of z. -/
noncomputable def envelopingF (w : ℕ) (W b : ℤ) (M t : ℕ) : ℝ :=
  envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
    (∑ d ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors.filter
      (fun d => EnvelopingSifted w d (W * t + b)),
        envelopingRho w d ((M : ℝ) ^ ((1 : ℝ) / 10))) ^ 2

/-- Display 4.5 read as a finite Fourier coefficient: the discrete Fourier coefficient
of the P of z periodic function in display 4.3 at frequency a over q. -/
noncomputable def envelopingVraw (w : ℕ) (W b : ℤ) (M q a : ℕ) : ℂ :=
  (1 / (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ)) *
    ∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))),
      (envelopingF w W b M s : ℂ) * eC ((a : ℝ) * s / q)

/-- Display 4.5 with the support recorded on page 16: v of a over q is taken only for
q dividing P of z, square free and coprime to W, and a reduced residue mod q. -/
noncomputable def envelopingV (w : ℕ) (W b : ℤ) (M q a : ℕ) : ℂ :=
  if q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) ∧ Squarefree q ∧
      Nat.Coprime q W.natAbs ∧ a < q ∧ Nat.Coprime a q
  then envelopingVraw w W b M q a else 0

end LeanLab.Teravainen2016

namespace LeanLab.Teravainen2016.EnvelopingCoefficients

/-! Finite Fourier inversion on the divisors of the sieve modulus. -/

private noncomputable def envelopingF (w : ℕ) (W b : ℤ) (M t : ℕ) : ℝ :=
  envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
    (∑ d ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors.filter
      (fun d => EnvelopingSifted w d (W * t + b)),
        envelopingRho w d ((M : ℝ) ^ ((1 : ℝ) / 10))) ^ 2

private noncomputable def envelopingVraw (w : ℕ) (W b : ℤ) (M q a : ℕ) : ℂ :=
  (1 / (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ)) *
    ∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))),
      (envelopingF w W b M s : ℂ) * eC ((a : ℝ) * s / q)

private noncomputable def envelopingV (w : ℕ) (W b : ℤ) (M q a : ℕ) : ℂ :=
  if q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) ∧ Squarefree q ∧
      Nat.Coprime q W.natAbs ∧ a < q ∧ Nat.Coprime a q
  then envelopingVraw w W b M q a else 0

private theorem envelopingBeta_eq_F (w : ℕ) (W b : ℤ) (M n : ℕ) :
    envelopingBeta w W b M n = envelopingF w W b M (if n = 0 then M else n) := rfl

private theorem envelopingF_mod (w : ℕ) (W b : ℤ) (M t : ℕ) :
    envelopingF w W b M t =
      envelopingF w W b M (t % envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) := by
  unfold envelopingF
  set P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) with hPdef
  have hfilt : P.divisors.filter (fun d => EnvelopingSifted w d (W * (t : ℤ) + b)) =
      P.divisors.filter (fun d => EnvelopingSifted w d (W * ((t % P : ℕ) : ℤ) + b)) := by
    apply filter_congr
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    unfold EnvelopingSifted
    apply and_congr_right
    intro _
    apply forall₂_congr
    intro p hp
    apply and_congr_right
    intro _
    obtain ⟨c, hc⟩ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP
    have h' : (t : ℤ) = (P : ℤ) * ((t / P : ℕ) : ℤ) + ((t % P : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod t P).symm
    have key : W * (t : ℤ) + b =
        W * ((t % P : ℕ) : ℤ) + b + (p : ℤ) * (W * c * ((t / P : ℕ) : ℤ)) := by
      rw [h', hc]; push_cast; ring
    have key1 : W * (t : ℤ) + b - 1 =
        (W * ((t % P : ℕ) : ℤ) + b - 1) + (p : ℤ) * (W * c * ((t / P : ℕ) : ℤ)) := by
      rw [key]; ring
    rw [key1, key, dvd_add_left (dvd_mul_right _ _), dvd_add_left (dvd_mul_right _ _)]
  rw [hfilt]

private theorem efs_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem efs_eC_nat_mul (k : ℕ) (x : ℝ) : eC ((k : ℝ) * x) = (eC x) ^ k := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem efs_eC_int (m : ℤ) : eC ((m : ℝ)) = 1 := by
  rw [show eC ((m : ℝ)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) from rfl]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem efs_eC_eq_one {y : ℝ} (h : eC y = 1) : ∃ m : ℤ, y = m := by
  unfold eC at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have : ((y : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]
    ring
  exact_mod_cast this

private theorem efs_orth (P : ℕ) (hP : P ≠ 0) (x : ℤ) :
    ∑ k ∈ range P, eC ((k : ℝ) * x / P) = if (P : ℤ) ∣ x then (P : ℂ) else 0 := by
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hterm : ∀ k : ℕ, eC ((k : ℝ) * x / P) = eC ((x : ℝ) / P) ^ k := by
    intro k
    rw [← efs_eC_nat_mul]
    congr 1
    ring
  rw [sum_congr rfl (fun k _ => hterm k)]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have h1 : eC ((x : ℝ) / P) = 1 := by
      rw [hm]
      push_cast
      rw [show ((P : ℝ) * m / P) = (m : ℝ) by field_simp]
      exact efs_eC_int m
    simp [h1]
  · have hne : eC ((x : ℝ) / P) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := efs_eC_eq_one h1
      apply h
      refine ⟨m, ?_⟩
      have : (x : ℝ) = (P : ℝ) * m := by
        rw [div_eq_iff hPr] at hm
        rw [hm]
        ring
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have h2 : eC ((x : ℝ) / P) ^ P = 1 := by
      rw [← efs_eC_nat_mul, show (P : ℝ) * ((x : ℝ) / P) = (x : ℝ) by field_simp]
      exact efs_eC_int x
    rw [h2, sub_self, zero_div]

private theorem efs_reindex (P : ℕ) (hP : P ≠ 0) (x : ℝ) :
    ∑ q ∈ P.divisors, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      eC ((a : ℝ) * x / q) = ∑ k ∈ range P, eC ((k : ℝ) * x / P) := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun (qa : Σ _ : ℕ, ℕ) _ => qa.2 * (P / qa.1))
  · rintro ⟨q, a⟩ h
    simp only [mem_sigma, mem_filter, mem_range, Nat.mem_divisors] at h
    obtain ⟨⟨hqP, -⟩, haq, -⟩ := h
    simp only [mem_range]
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP)
    calc a * (P / q) < q * (P / q) :=
          Nat.mul_lt_mul_of_pos_right haq
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hqP) hq0)
      _ = P := Nat.mul_div_cancel' hqP
  · rintro ⟨q1, a1⟩ h1 ⟨q2, a2⟩ h2 heq
    simp only [mem_sigma, mem_filter, mem_range, Nat.mem_divisors] at h1 h2
    simp only at heq
    obtain ⟨⟨hq1P, -⟩, -, hc1⟩ := h1
    obtain ⟨⟨hq2P, -⟩, -, hc2⟩ := h2
    have hmul : a1 * q2 * P = a2 * q1 * P := by
      calc a1 * q2 * P = a1 * (P / q1) * q1 * q2 := by
            rw [mul_assoc a1 (P / q1) q1, Nat.div_mul_cancel hq1P]; ring
        _ = a2 * (P / q2) * q1 * q2 := by rw [heq]
        _ = a2 * q1 * (P / q2 * q2) := by ring
        _ = a2 * q1 * P := by rw [Nat.div_mul_cancel hq2P]
    have key : a1 * q2 = a2 * q1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hP) hmul
    have hd1 : q1 ∣ q2 := Nat.Coprime.dvd_of_dvd_mul_left hc1.symm ⟨a2, by linarith [key]⟩
    have hd2 : q2 ∣ q1 := Nat.Coprime.dvd_of_dvd_mul_left hc2.symm ⟨a1, by linarith [key]⟩
    have hq : q1 = q2 := Nat.dvd_antisymm hd1 hd2
    subst hq
    have hq0 : 0 < q1 := Nat.pos_of_dvd_of_pos hq1P (Nat.pos_of_ne_zero hP)
    have ha : a1 = a2 := Nat.eq_of_mul_eq_mul_right hq0 key
    subst ha
    rfl
  · intro k hk
    have hk' : k < P := mem_range.mp hk
    have hg0 : 0 < Nat.gcd k P := Nat.gcd_pos_of_pos_right k (Nat.pos_of_ne_zero hP)
    refine ⟨⟨P / Nat.gcd k P, k / Nat.gcd k P⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_range, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k P), hP⟩, ?_,
        Nat.coprime_div_gcd_div_gcd hg0⟩
      exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right k P) hk'
    · show k / Nat.gcd k P * (P / (P / Nat.gcd k P)) = k
      rw [Nat.div_div_self (Nat.gcd_dvd_right k P) hP,
        Nat.div_mul_cancel (Nat.gcd_dvd_left k P)]
  · rintro ⟨q, a⟩ h
    simp only [mem_sigma, mem_filter, mem_range, Nat.mem_divisors] at h
    obtain ⟨⟨hqP, -⟩, -, -⟩ := h
    have hq0 : (q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP)).ne'
    have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP
    congr 1
    push_cast [Nat.cast_div hqP hq0]
    field_simp

private theorem dft_inversion_divisors (P : ℕ) (hP : P ≠ 0) (f : ℕ → ℂ)
    (hf : ∀ t, f t = f (t % P)) (t : ℕ) :
    f t = ∑ q ∈ P.divisors, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ((1 / (P : ℂ)) * ∑ s ∈ range P, f s * eC ((a : ℝ) * s / q)) *
        eC (-((a : ℝ) * t / q)) := by
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have step : ∀ q a : ℕ, ((1 / (P : ℂ)) * ∑ s ∈ range P, f s * eC ((a : ℝ) * s / q)) *
      eC (-((a : ℝ) * t / q)) =
        ∑ s ∈ range P, (1 / (P : ℂ)) * f s * eC ((a : ℝ) * ((s : ℝ) - t) / q) := by
    intro q a
    rw [mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [show (a : ℝ) * ((s : ℝ) - t) / q = a * s / q + -(a * t / q) by ring, efs_eC_add]
    ring
  symm
  calc _ = ∑ q ∈ P.divisors, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∑ s ∈ range P, (1 / (P : ℂ)) * f s * eC ((a : ℝ) * ((s : ℝ) - t) / q) := by
        apply sum_congr rfl; intro q _; apply sum_congr rfl; intro a _; exact step q a
    _ = ∑ s ∈ range P, ∑ q ∈ P.divisors, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (1 / (P : ℂ)) * f s * eC ((a : ℝ) * ((s : ℝ) - t) / q) := by
        rw [← sum_comm]
        apply sum_congr rfl; intro q _
        exact sum_comm
    _ = ∑ s ∈ range P, (1 / (P : ℂ)) * f s *
        ∑ q ∈ P.divisors, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          eC ((a : ℝ) * ((s : ℝ) - t) / q) := by
        apply sum_congr rfl; intro s _
        rw [mul_sum]; apply sum_congr rfl; intro q _; rw [mul_sum]
    _ = ∑ s ∈ range P, (1 / (P : ℂ)) * f s *
        (if (P : ℤ) ∣ ((s : ℤ) - t) then (P : ℂ) else 0) := by
        apply sum_congr rfl; intro s _
        rw [efs_reindex P hP, ← efs_orth P hP]
        congr 1
        apply sum_congr rfl; intro k _
        congr 1
        push_cast
        ring
    _ = f t := by
        rw [sum_eq_single (t % P)]
        · have hd : (P : ℤ) ∣ ((t % P : ℕ) : ℤ) - t :=
            Nat.modEq_iff_dvd.mp (Nat.mod_modEq t P).symm
          rw [if_pos hd, ← hf]
          field_simp
        · intro s hs hne
          rw [if_neg, mul_zero]
          intro hd
          apply hne
          have hm : t % P = s % P := Nat.modEq_iff_dvd.mpr hd
          rw [hm, Nat.mod_eq_of_lt (mem_range.mp hs)]
        · intro h
          exact absurd (mem_range.mpr (Nat.mod_lt t (Nat.pos_of_ne_zero hP))) h

private theorem envelopingPrimeProduct_ne_zero (w : ℕ) (z : ℝ) : envelopingPrimeProduct w z ≠ 0 := by
  rw [envelopingPrimeProduct]
  exact prod_ne_zero_iff.mpr (fun p hp => (mem_filter.mp hp).2.1.ne_zero)

private theorem enveloping_fourier_inversion (w : ℕ) (W b : ℤ) (M t : ℕ) :
    (envelopingF w W b M t : ℂ) =
      ∑ q ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          envelopingVraw w W b M q a * eC (-((a : ℝ) * t / q)) :=
  dft_inversion_divisors _ (envelopingPrimeProduct_ne_zero _ _)
    (fun s => (envelopingF w W b M s : ℂ))
    (fun s => congrArg (fun x : ℝ => (x : ℂ)) (envelopingF_mod w W b M s)) t

private theorem efs_sum_range_mul {β : Type*} [AddCommMonoid β] (L m : ℕ) (f : ℕ → β) :
    ∑ s ∈ range (L * m), f s = ∑ j ∈ range m, ∑ r ∈ range L, f (L * j + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show L * (m + 1) = L * m + L by ring, sum_range_add, ih, sum_range_succ]

private theorem efs_sifted_shift (w d : ℕ) (W b : ℤ) (L r j : ℕ) (hdL : d ∣ L) :
    EnvelopingSifted w d (W * ((L * j + r : ℕ) : ℤ) + b) ↔
      EnvelopingSifted w d (W * (r : ℤ) + b) := by
  unfold EnvelopingSifted
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro p hp
  apply and_congr_right
  intro _
  obtain ⟨c, hc⟩ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdL
  have key : W * ((L * j + r : ℕ) : ℤ) + b = W * (r : ℤ) + b + (p : ℤ) * (W * c * j) := by
    rw [hc]; push_cast; ring
  have key1 : W * ((L * j + r : ℕ) : ℤ) + b - 1 =
      (W * (r : ℤ) + b - 1) + (p : ℤ) * (W * c * j) := by
    rw [key]; ring
  rw [key1, key, dvd_add_left (dvd_mul_right _ _), dvd_add_left (dvd_mul_right _ _)]

private theorem efs_periodic_vanish (P L q a : ℕ) (hP : P ≠ 0) (hLP : L ∣ P) (hqP : q ∣ P)
    (hq : ¬ q ∣ L) (ha : Nat.Coprime a q) (g : ℕ → ℂ) (hg : ∀ j r, g (L * j + r) = g r) :
    ∑ s ∈ range P, g s * eC ((a : ℝ) * s / q) = 0 := by
  obtain ⟨m, hm⟩ := hLP
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP)).ne'
  have hPm : (L : ℝ) * m = (P : ℝ) := by exact_mod_cast hm.symm
  rw [hm, efs_sum_range_mul]
  have hz : ∀ j r : ℕ, g (L * j + r) * eC ((a : ℝ) * ((L * j + r : ℕ) : ℝ) / q) =
      (g r * eC ((a : ℝ) * r / q)) * eC ((a : ℝ) * L / q) ^ j := by
    intro j r
    rw [hg, ← efs_eC_nat_mul, mul_assoc, ← efs_eC_add]
    congr 2
    push_cast
    ring
  rw [sum_congr rfl (fun j _ => sum_congr rfl (fun r _ => hz j r)), sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← mul_sum]
  have hne : eC ((a : ℝ) * L / q) ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := efs_eC_eq_one h1
    apply hq
    have h2 : ((a * L : ℕ) : ℤ) = n * q := by
      have : ((a : ℝ) * L) = n * q := by rw [div_eq_iff hq0] at hn; exact hn
      exact_mod_cast this
    have h3 : q ∣ a * L := Int.natCast_dvd_natCast.mp ⟨n, by rw [h2]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left ha.symm h3
  rw [geom_sum_eq hne]
  have h4 : eC ((a : ℝ) * L / q) ^ m = 1 := by
    rw [← efs_eC_nat_mul]
    obtain ⟨c, hc⟩ := hqP
    have hqc : (P : ℝ) = q * c := by exact_mod_cast hc
    have : (m : ℝ) * ((a : ℝ) * L / q) = (((a * c : ℕ) : ℤ) : ℝ) := by
      calc (m : ℝ) * ((a : ℝ) * L / q) = a * ((L : ℝ) * m) / q := by ring
        _ = a * ((q : ℝ) * c) / q := by rw [hPm, hqc]
        _ = (((a * c : ℕ) : ℤ) : ℝ) := by push_cast; field_simp
    rw [this]
    exact efs_eC_int _
  rw [h4, sub_self, zero_div, mul_zero]

private theorem efs_rho_zero (w d : ℕ) {z : ℝ} (hd : z < d) : envelopingRho w d z = 0 := by
  have hG : envelopingG w d z = 0 := by
    unfold envelopingG
    rw [filter_eq_empty_iff.mpr, sum_empty]
    intro δ hδ hle
    have hδ1 : 1 ≤ δ := (mem_Icc.mp hδ).1
    have hdl : (d : ℝ) ≤ (Nat.lcm d δ : ℝ) := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0]; simp
      · exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos h0 hδ1) (Nat.dvd_lcm_left d δ)
    linarith
  rw [envelopingRho, hG]
  simp

private theorem efs_F_expand (w : ℕ) (W b : ℤ) (M s : ℕ) :
    envelopingF w W b M s =
      ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
          envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
            (if EnvelopingSifted w d1 (W * (s : ℤ) + b)
              then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) else 0) *
            (if EnvelopingSifted w d2 (W * (s : ℤ) + b)
              then envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) else 0) := by
  unfold envelopingF
  rw [sum_filter, sq, sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro d1 _
  rw [mul_sum]
  apply sum_congr rfl
  intro d2 _
  ring

private theorem enveloping_vraw_vanish (w : ℕ) (W b : ℤ) (M q a : ℕ)
    (hq : q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)))
    (hqM : ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ < q) (ha : Nat.Coprime a q) :
    envelopingVraw w W b M q a = 0 := by
  have hzz : (M : ℝ) ^ ((1 : ℝ) / 10) * (M : ℝ) ^ ((1 : ℝ) / 10) = (M : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg M) (by norm_num)]
    norm_num
  have hz0 : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  unfold envelopingVraw
  simp only [efs_F_expand, Complex.ofReal_sum]
  generalize (M : ℝ) ^ ((1 : ℝ) / 10) = z at hq hzz hz0 ⊢
  have hP := envelopingPrimeProduct_ne_zero w z
  generalize envelopingPrimeProduct w z = P at hq hP ⊢
  rw [mul_eq_zero]
  right
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro d1 hd1
  rw [sum_comm]
  apply sum_eq_zero
  intro d2 hd2
  have hd1P := Nat.dvd_of_mem_divisors hd1
  have hd2P := Nat.dvd_of_mem_divisors hd2
  have hd1p := Nat.pos_of_mem_divisors hd1
  have hd2p := Nat.pos_of_mem_divisors hd2
  by_cases hsmall : (d1 : ℝ) ≤ z ∧ (d2 : ℝ) ≤ z
  · apply efs_periodic_vanish P (Nat.lcm d1 d2) q a hP (Nat.lcm_dvd hd1P hd2P) hq _ ha
    · intro j r
      simp only [efs_sifted_shift w d1 W b _ r j (Nat.dvd_lcm_left d1 d2),
        efs_sifted_shift w d2 W b _ r j (Nat.dvd_lcm_right d1 d2)]
    · intro hdvd
      have hL0 : 0 < Nat.lcm d1 d2 := Nat.lcm_pos hd1p hd2p
      have hqL := Nat.le_of_dvd hL0 hdvd
      have hLN : Nat.lcm d1 d2 ≤ ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
        apply Nat.le_floor
        calc (Nat.lcm d1 d2 : ℝ) ≤ ((d1 * d2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd1p hd2p) (Nat.lcm_dvd_mul d1 d2)
          _ = (d1 : ℝ) * d2 := by push_cast; ring
          _ ≤ z * z := mul_le_mul hsmall.1 hsmall.2 (Nat.cast_nonneg _) hz0
          _ = _ := hzz
      omega
  · apply sum_eq_zero
    intro s _
    rw [not_and_or] at hsmall
    rcases hsmall with h | h
    · rw [efs_rho_zero w d1 (not_le.mp h)]
      simp
    · rw [efs_rho_zero w d2 (not_le.mp h)]
      simp

private noncomputable def envelopingDensity (w d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (envelopingOmega w p : ℝ) / p

private theorem enveloping_divisor_support {J w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    Squarefree q ∧ Nat.Coprime q (WW J w).natAbs := by
  set S := (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z) with hS
  have hP : envelopingPrimeProduct w z = ∏ p ∈ S, p := rfl
  have hprime : ∀ k : ℕ, k.Prime → k ∣ envelopingPrimeProduct w z → w < k := by
    intro k hk hkP
    rw [hP] at hkP
    obtain ⟨p, hp, hkp⟩ := (hk.prime.dvd_finsetProd_iff _).mp hkP
    have hp' := (mem_filter.mp hp).2
    rw [(Nat.prime_dvd_prime_iff_eq hk hp'.1).mp hkp]
    exact hp'.2.1
  constructor
  · apply Squarefree.squarefree_of_dvd hq
    rw [hP]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1).mpr hij)
    · intro i hi
      exact (mem_filter.mp hi).2.1.prime.squarefree
  · apply Nat.coprime_of_dvd
    intro k hk hkq hkW
    have hwk := hprime k hk (dvd_trans hkq hq)
    have hkW' : (k : ℤ) ∣ Wmod J (Sw w) := Int.natCast_dvd.mpr hkW
    rcases prime_dvd_Wmod (fun r hr => (Sw_spec w r hr).1) hk hkW' with h | h | h
    · omega
    · omega
    · have := (mem_filter.mp h).1
      rw [mem_Icc] at this
      omega

private theorem efs_crt_sum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n)
    (f g : ℕ → ℝ) :
    ∑ r ∈ range (m * n), f (r % m) * g (r % n) =
      (∑ x ∈ range m, f x) * (∑ y ∈ range n, g y) := by
  rw [sum_mul_sum, ← sum_product']
  apply sum_nbij (fun r => (r % m, r % n))
  · intro r _
    simp only [mem_product, mem_range]
    exact ⟨Nat.mod_lt r hm, Nat.mod_lt r hn⟩
  · intro r1 h1 r2 h2 heq
    simp only [Prod.mk.injEq] at heq
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨heq.1, heq.2⟩
    have e1 := Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h1))
    have e2 := Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h2))
    unfold Nat.ModEq at hmod
    rw [e1, e2] at hmod
    exact hmod
  · rintro ⟨x, y⟩ hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hxy
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h x y
    refine ⟨k % (m * n), ?_, ?_⟩
    · exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)))
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
        unfold Nat.ModEq at hk1
        rw [hk1, Nat.mod_eq_of_lt hxy.1]
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
        unfold Nat.ModEq at hk2
        rw [hk2, Nat.mod_eq_of_lt hxy.2]
  · intro r _
    rfl

private theorem efs_count_prime (W b : ℤ) (p : ℕ) (hp : p.Prime) (hW : ¬ (p : ℤ) ∣ W) (c : Prop) :
    ∑ x ∈ range p, (if ((p : ℤ) ∣ W * (x : ℤ) + b ∨ (c ∧ (p : ℤ) ∣ W * (x : ℤ) + b - 1))
      then (1 : ℝ) else 0) = if c then 2 else 1 := by
  haveI := Fact.mk hp
  have hu : (W : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hW
  have hcond : ∀ x : ℕ, ((p : ℤ) ∣ W * (x : ℤ) + b ∨ (c ∧ (p : ℤ) ∣ W * (x : ℤ) + b - 1)) ↔
      ((W : ZMod p) * (x : ZMod p) + (b : ZMod p) = 0 ∨
        (c ∧ (W : ZMod p) * (x : ZMod p) + (b : ZMod p) - 1 = 0)) := by
    intro x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  simp only [hcond]
  have hrange : ∑ x ∈ range p, (if ((W : ZMod p) * (x : ZMod p) + (b : ZMod p) = 0 ∨
        (c ∧ (W : ZMod p) * (x : ZMod p) + (b : ZMod p) - 1 = 0)) then (1 : ℝ) else 0) =
      ∑ y : ZMod p, (if ((W : ZMod p) * y + (b : ZMod p) = 0 ∨
        (c ∧ (W : ZMod p) * y + (b : ZMod p) - 1 = 0)) then (1 : ℝ) else 0) := by
    apply sum_nbij (fun x : ℕ => (x : ZMod p))
    · intro x _
      exact mem_coe.mpr (mem_univ _)
    · intro x1 h1 x2 h2 heq
      have := congrArg ZMod.val heq
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h1)),
        Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h2))] at this
    · intro y _
      exact ⟨y.val, mem_coe.mpr (mem_range.mpr (ZMod.val_lt y)), ZMod.natCast_zmod_val y⟩
    · intro x _
      rfl
  rw [hrange]
  have hbij : Function.Bijective (fun y : ZMod p => (W : ZMod p) * y + (b : ZMod p)) := by
    constructor
    · intro y1 y2 heq
      simp only [add_left_inj] at heq
      exact mul_left_cancel₀ hu heq
    · intro z
      refine ⟨((W : ZMod p))⁻¹ * (z - b), ?_⟩
      simp only
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, sub_add_cancel]
  rw [Fintype.sum_bijective _ hbij
    (fun y => (if ((W : ZMod p) * y + (b : ZMod p) = 0 ∨
        (c ∧ (W : ZMod p) * y + (b : ZMod p) - 1 = 0)) then (1 : ℝ) else 0))
    (fun z => (if (z = 0 ∨ (c ∧ z - 1 = 0)) then (1 : ℝ) else 0)) (fun y => rfl)]
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  by_cases hc : c
  · have hsplit : ∀ z : ZMod p, (if (z = 0 ∨ (c ∧ z - 1 = 0)) then (1 : ℝ) else 0) =
        (if z = 0 then (1 : ℝ) else 0) + (if z = 1 then (1 : ℝ) else 0) := by
      intro z
      by_cases h0 : z = 0
      · subst h0; simp [h01]
      · by_cases h1 : z = 1
        · subst h1; simp [hc, h01.symm]
        · simp [h0, h1, sub_eq_zero]
    simp only [hsplit, sum_add_distrib, Fintype.sum_ite_eq', if_pos hc]
    norm_num
  · simp only [hc, false_and, or_false, Fintype.sum_ite_eq', if_false]

private theorem efs_prime_gt {w : ℕ} {z : ℝ} {k : ℕ} (hk : k.Prime)
    (hkP : k ∣ envelopingPrimeProduct w z) : w < k := by
  rw [envelopingPrimeProduct] at hkP
  obtain ⟨p, hp, hkp⟩ := (hk.prime.dvd_finsetProd_iff _).mp hkP
  have hp' := (mem_filter.mp hp).2
  rw [(Nat.prime_dvd_prime_iff_eq hk hp'.1).mp hkp]
  exact hp'.2.1

private theorem efs_sifted_lcm {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {d1 d2 : ℕ}
    (hd1 : d1 ∣ envelopingPrimeProduct w z) (hd2 : d2 ∣ envelopingPrimeProduct w z) (m : ℤ) :
    (EnvelopingSifted w d1 m ∧ EnvelopingSifted w d2 m) ↔
      EnvelopingSifted w (Nat.lcm d1 d2) m := by
  have hP := envelopingPrimeProduct_ne_zero w z
  have h1 : d1 ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ hd1))
  have h2 : d2 ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ hd2))
  have hsq1 := (enveloping_divisor_support (J := 5) hw hd1).1
  have hsq2 := (enveloping_divisor_support (J := 5) hw hd2).1
  have hsqL := (enveloping_divisor_support (J := 5) hw (Nat.lcm_dvd hd1 hd2)).1
  unfold EnvelopingSifted
  have hpf : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans hpd (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left _ _), Nat.lcm_ne_zero h1 h2⟩
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right _ _), Nat.lcm_ne_zero h1 h2⟩
  rw [hpf]
  simp only [hsq1, hsq2, hsqL, true_and, Finset.forall_mem_union]

private theorem efs_count_period {J w : ℕ} (hw : 5 ≤ w) (b : ℤ) (z : ℝ) {L : ℕ}
    (hL : L ∣ envelopingPrimeProduct w z) :
    ∑ r ∈ range L, (if EnvelopingSifted w L (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) =
      (L : ℝ) * envelopingDensity w L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  have hP := envelopingPrimeProduct_ne_zero w z
  have hL0 : L ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ hL))
  by_cases hL1 : L = 1
  · subst hL1
    simp [EnvelopingSifted, envelopingDensity]
  obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hL1
  obtain ⟨L', hL'⟩ := hpL
  have hsqL := (enveloping_divisor_support (J := J) hw hL).1
  rw [hL'] at hsqL
  have hcop : Nat.Coprime p L' := (Nat.squarefree_mul_iff.mp hsqL).1
  have hL'0 : L' ≠ 0 := by
    intro h; rw [h, mul_zero] at hL'; exact hL0 hL'
  have hL'lt : L' < L := by
    rw [hL']
    have := hp.two_le
    have : 0 < L' := Nat.pos_of_ne_zero hL'0
    nlinarith
  have hpP : p ∣ envelopingPrimeProduct w z := dvd_trans ⟨L', hL'⟩ hL
  have hL'P : L' ∣ envelopingPrimeProduct w z := dvd_trans ⟨p, by rw [hL']; ring⟩ hL
  have hwp : w < p := efs_prime_gt hp hpP
  have hpW : ¬ (p : ℤ) ∣ WW J w := by
    intro h
    rcases prime_dvd_Wmod (fun r hr => (Sw_spec w r hr).1) hp h with h | h | h
    · omega
    · omega
    · have := (mem_filter.mp h).1
      rw [mem_Icc] at this
      omega
  have hsplit : ∀ r : ℕ,
      (if EnvelopingSifted w L (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) =
        (if EnvelopingSifted w p (WW J w * ((r % p : ℕ) : ℤ) + b) then (1 : ℝ) else 0) *
        (if EnvelopingSifted w L' (WW J w * ((r % L' : ℕ) : ℤ) + b) then (1 : ℝ) else 0) := by
    intro r
    have e1 := efs_sifted_shift w p (WW J w) b p (r % p) (r / p) dvd_rfl
    have e2 := efs_sifted_shift w L' (WW J w) b L' (r % L') (r / L') dvd_rfl
    rw [Nat.div_add_mod] at e1 e2
    have e3 := efs_sifted_lcm hw hpP hL'P (WW J w * (r : ℤ) + b)
    rw [Nat.Coprime.lcm_eq_mul hcop, ← hL'] at e3
    rw [← e1, ← e2, ← e3]
    split_ifs <;> simp_all
  rw [sum_congr rfl (fun r _ => hsplit r), hL',
    efs_crt_sum p L' hp.pos (Nat.pos_of_ne_zero hL'0) hcop
      (fun x => if EnvelopingSifted w p (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)
      (fun y => if EnvelopingSifted w L' (WW J w * (y : ℤ) + b) then (1 : ℝ) else 0),
    ih L' hL'lt hL'P]
  have hsp : ∀ m : ℤ, EnvelopingSifted w p m ↔
      ((p : ℤ) ∣ m ∨ (p % 4 = 3 ∧ (p : ℤ) ∣ m - 1)) := by
    intro m
    unfold EnvelopingSifted
    rw [hp.primeFactors]
    simp [hp.squarefree, hwp]
  simp only [hsp]
  have hcount := efs_count_prime (WW J w) b p hp hpW (p % 4 = 3)
  have hdens : envelopingDensity w (p * L') = envelopingDensity w p * envelopingDensity w L' := by
    unfold envelopingDensity
    rw [Nat.Coprime.primeFactors_mul hcop,
      prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  have hdp : (p : ℝ) * envelopingDensity w p = if p % 4 = 3 then 2 else 1 := by
    unfold envelopingDensity
    rw [hp.primeFactors, prod_singleton]
    have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    unfold envelopingOmega
    rw [if_neg (by omega)]
    by_cases h3 : p % 4 = 3
    · rw [if_pos h3, if_neg (by omega)]
      field_simp
      norm_num
    · rw [if_neg h3, if_pos (by omega)]
      field_simp
      norm_num
  calc _ = (if p % 4 = 3 then (2 : ℝ) else 1) * ((L' : ℝ) * envelopingDensity w L') := by
        congr 1
        convert hcount
    _ = _ := by
        rw [hdens, ← hdp]
        push_cast
        ring

private theorem efs_count_lcm {J w : ℕ} (hw : 5 ≤ w) (b : ℤ) (z : ℝ) {d1 d2 : ℕ}
    (hd1 : d1 ∣ envelopingPrimeProduct w z) (hd2 : d2 ∣ envelopingPrimeProduct w z) :
    ∑ s ∈ range (envelopingPrimeProduct w z),
      ((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0) *
        (if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) =
      (envelopingPrimeProduct w z : ℝ) * envelopingDensity w (Nat.lcm d1 d2) := by
  have hLP : Nat.lcm d1 d2 ∣ envelopingPrimeProduct w z := Nat.lcm_dvd hd1 hd2
  have hc := efs_count_period (J := J) hw b z hLP
  have hone : ∀ s : ℕ,
      ((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0) *
        (if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) =
      (if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0) := by
    intro s
    rw [← efs_sifted_lcm hw hd1 hd2]
    split_ifs <;> simp_all
  rw [sum_congr rfl (fun s _ => hone s)]
  obtain ⟨m, hm⟩ := hLP
  rw [hm, efs_sum_range_mul]
  have hper : ∀ j r : ℕ,
      (if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * ((Nat.lcm d1 d2 * j + r : ℕ) : ℤ) + b)
        then (1 : ℝ) else 0) =
      (if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) := by
    intro j r
    simp only [efs_sifted_shift w (Nat.lcm d1 d2) (WW J w) b (Nat.lcm d1 d2) r j dvd_rfl]
  rw [sum_congr rfl (fun j _ => sum_congr rfl (fun r _ => hper j r)), sum_const, card_range,
    nsmul_eq_mul, hc]
  push_cast
  ring

private theorem sel_mu_sq (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {f : ℕ}
    (hf : f ∈ (envelopingPrimeProduct w z).divisors) :
    (ArithmeticFunction.moebius f : ℝ) ^ 2 = 1 := by
  have hsq := (enveloping_divisor_support (J := 5) hw (Nat.dvd_of_mem_divisors hf)).1
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  simp

private theorem sel_h_ne (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {f : ℕ}
    (hf : f ∈ (envelopingPrimeProduct w z).divisors) : envelopingH w f ≠ 0 := by
  have hfP := Nat.dvd_of_mem_divisors hf
  have hsq := (enveloping_divisor_support (J := 5) hw hfP).1
  unfold envelopingH
  rw [if_pos hsq, prod_ne_zero_iff]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hwp : w < p := efs_prime_gt hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hfP)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs
  · apply div_ne_zero (by norm_num)
    exact Nat.cast_ne_zero.mpr (by omega)
  · apply div_ne_zero (by norm_num)
    exact Nat.cast_ne_zero.mpr (by omega)

private theorem sel_h_dvd (w : ℕ) {z : ℝ} {δ : ℕ} (hδz : (δ : ℝ) ≤ z) (hh : envelopingH w δ ≠ 0) :
    δ ∣ envelopingPrimeProduct w z := by
  unfold envelopingH at hh
  split_ifs at hh with hsq
  · rw [prod_ne_zero_iff] at hh
    rw [← Nat.prod_primeFactors_of_squarefree hsq, envelopingPrimeProduct]
    apply prod_dvd_prod_of_subset
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hδ0 : δ ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    have hpd' : p ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ0) (Nat.dvd_of_mem_primeFactors hp)
    have hpz : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hpd') hδz
    have hwp : w < p := by
      by_contra hc
      apply hh p hp
      simp [envelopingOmega, show p ≤ w by omega]
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hpp, hwp, hpz⟩
    have := Nat.le_floor hpz
    omega
  · exact absurd rfl hh

private theorem sel_G1 (w : ℕ) (hw : 5 ≤ w) (z : ℝ) (hz : 1 ≤ z) :
    envelopingG w 1 z =
      ∑ e ∈ (envelopingPrimeProduct w z).divisors,
        (if (e : ℝ) ≤ z then envelopingH w e else 0) := by
  rw [← sum_filter]
  unfold envelopingG
  symm
  apply sum_subset
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he1, Nat.le_floor he2⟩, ?_⟩
    simpa using he2
  · intro δ hδ hδn
    obtain ⟨-, hδz⟩ := mem_filter.mp hδ
    simp only [Nat.lcm_one_left] at hδz
    by_contra hne
    apply hδn
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨sel_h_dvd w hδz hne,
      envelopingPrimeProduct_ne_zero w z⟩, hδz⟩

private theorem sel_sum_mu (k : ℕ) :
    ∑ j ∈ k.divisors, (ArithmeticFunction.moebius j : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F k) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

private theorem sel_moebius (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {f e : ℕ}
    (hf : f ∈ (envelopingPrimeProduct w z).divisors)
    (he : e ∈ (envelopingPrimeProduct w z).divisors) :
    ∑ d ∈ (envelopingPrimeProduct w z).divisors,
      (if f ∣ d ∧ d ∣ e then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if f = e then (ArithmeticFunction.moebius f : ℝ) else 0 := by
  have heP := Nat.dvd_of_mem_divisors he
  have hP := envelopingPrimeProduct_ne_zero w z
  have he0 : e ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ heP))
  have hsq := (enveloping_divisor_support (J := 5) hw heP).1
  by_cases hfe : f ∣ e
  · obtain ⟨k, rfl⟩ := hfe
    have hf0 : f ≠ 0 := left_ne_zero_of_mul he0
    have hk0 : k ≠ 0 := right_ne_zero_of_mul he0
    have hcop : Nat.Coprime f k := Nat.coprime_of_squarefree_mul hsq
    rw [← sum_filter]
    have hset : (envelopingPrimeProduct w z).divisors.filter (fun d => f ∣ d ∧ d ∣ f * k) =
        k.divisors.image (fun j => f * j) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_image]
      constructor
      · rintro ⟨-, ⟨j, rfl⟩, hd⟩
        exact ⟨j, ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hf0)).mp hd, hk0⟩, rfl⟩
      · rintro ⟨j, ⟨hj, -⟩, rfl⟩
        refine ⟨⟨dvd_trans (mul_dvd_mul_left f hj) heP, hP⟩, dvd_mul_right _ _,
          mul_dvd_mul_left f hj⟩
    rw [hset, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf0) h)]
    have hmul : ∀ j ∈ k.divisors, (ArithmeticFunction.moebius (f * j) : ℝ) =
        (ArithmeticFunction.moebius f : ℝ) * ArithmeticFunction.moebius j := by
      intro j hj
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hj) hcop)]
      push_cast; ring
    rw [sum_congr rfl hmul, ← mul_sum, sel_sum_mu]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have : f ≠ f * k := by
        intro h
        apply hk1
        have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf0) (h.symm.trans (mul_one f).symm)
        exact this
      simp [hk1, this]
  · have hne : f ≠ e := fun h => hfe (h ▸ dvd_rfl)
    rw [if_neg hne]
    apply sum_eq_zero
    intro d _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hfe (dvd_trans h1 h2)

private theorem sel_divisors_image {n : ℕ} (hn : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (fun t => ∏ p ∈ t, p) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  ext d
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hd, -⟩
    refine ⟨d.primeFactors, Nat.primeFactors_mono hd hn0, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, hn0⟩
    calc ∏ p ∈ t, p ∣ ∏ p ∈ n.primeFactors, p := prod_dvd_prod_of_subset _ _ _ ht
      _ = n := Nat.prod_primeFactors_of_squarefree hn

private theorem sel_sum_divisors {n : ℕ} (hn : Squarefree n) (F : ℕ → ℝ) :
    ∑ f ∈ n.divisors, F f = ∑ t ∈ n.primeFactors.powerset, F (∏ p ∈ t, p) := by
  rw [sel_divisors_image hn, sum_image]
  intro a ha b hb hab
  have hpa : ∀ p ∈ a, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ha hp)
  have hpb : ∀ p ∈ b, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp hb hp)
  rw [← Nat.primeFactors_prod hpa, ← Nat.primeFactors_prod hpb]
  exact congrArg Nat.primeFactors hab

private theorem sel_h_prod (w : ℕ) {n : ℕ} (hn : Squarefree n) {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) :
    envelopingH w (∏ p ∈ t, p) =
      ∏ p ∈ t, (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
  have hpt : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht hp)
  have hdvd : ∏ p ∈ t, p ∣ n := by
    calc ∏ p ∈ t, p ∣ ∏ p ∈ n.primeFactors, p := prod_dvd_prod_of_subset _ _ _ ht
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  unfold envelopingH
  rw [if_pos (hn.squarefree_of_dvd hdvd), Nat.primeFactors_prod hpt]

private theorem sel_inv_g (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {n : ℕ}
    (hn : n ∣ envelopingPrimeProduct w z) :
    ∑ f ∈ n.divisors, (envelopingH w f)⁻¹ = (envelopingDensity w n)⁻¹ := by
  have hsq := (enveloping_divisor_support (J := 5) hw hn).1
  rw [sel_sum_divisors hsq]
  rw [sum_congr rfl (fun t ht => by rw [sel_h_prod w hsq (mem_powerset.mp ht), ← prod_inv_distrib])]
  rw [← prod_one_add, envelopingDensity, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hwp : w < p := efs_prime_gt hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hn)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  split_ifs
  · rw [Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring_nf
  · rw [Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring_nf


private theorem sel_g_ne (w : ℕ) (z : ℝ) {n : ℕ} (hn : n ∣ envelopingPrimeProduct w z) :
    envelopingDensity w n ≠ 0 := by
  unfold envelopingDensity
  rw [prod_ne_zero_iff]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hwp : w < p := efs_prime_gt hpp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hn)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  split_ifs <;> simp [this]

private theorem sel_g_lcm (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {d1 d2 : ℕ}
    (hd1 : d1 ∈ (envelopingPrimeProduct w z).divisors)
    (hd2 : d2 ∈ (envelopingPrimeProduct w z).divisors) :
    envelopingDensity w (Nat.lcm d1 d2) =
      envelopingDensity w d1 * envelopingDensity w d2 *
        ∑ f ∈ (envelopingPrimeProduct w z).divisors,
          (if f ∣ d1 then (1 : ℝ) else 0) * (if f ∣ d2 then (1 : ℝ) else 0) / envelopingH w f := by
  have hP := envelopingPrimeProduct_ne_zero w z
  have hd1P := Nat.dvd_of_mem_divisors hd1
  have hd2P := Nat.dvd_of_mem_divisors hd2
  have h1 : d1 ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ hd1P))
  have h2 : d2 ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ hd2P))
  have hgP : Nat.gcd d1 d2 ∣ envelopingPrimeProduct w z := dvd_trans (Nat.gcd_dvd_left _ _) hd1P
  have hsum : ∑ f ∈ (envelopingPrimeProduct w z).divisors,
      (if f ∣ d1 then (1 : ℝ) else 0) * (if f ∣ d2 then (1 : ℝ) else 0) / envelopingH w f =
      (envelopingDensity w (Nat.gcd d1 d2))⁻¹ := by
    rw [← sel_inv_g w hw z hgP]
    have hc : ∀ f ∈ (envelopingPrimeProduct w z).divisors,
        (if f ∣ d1 then (1 : ℝ) else 0) * (if f ∣ d2 then (1 : ℝ) else 0) / envelopingH w f =
        if f ∣ Nat.gcd d1 d2 then (envelopingH w f)⁻¹ else 0 := by
      intro f _
      simp only [Nat.dvd_gcd_iff]
      by_cases a : f ∣ d1 <;> by_cases b : f ∣ d2 <;> simp [a, b]
    rw [sum_congr rfl hc, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext f
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h, Nat.gcd_ne_zero_left h1⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨dvd_trans h hgP, hP⟩, h⟩
  have hpf : (Nat.lcm d1 d2).primeFactors = (d1 * d2).primeFactors := by
    rw [Nat.primeFactors_mul h1 h2]
    ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans hpd (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left _ _), Nat.lcm_ne_zero h1 h2⟩
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right _ _), Nat.lcm_ne_zero h1 h2⟩
  have hmain : envelopingDensity w (Nat.gcd d1 d2) * envelopingDensity w (Nat.lcm d1 d2) =
      envelopingDensity w d1 * envelopingDensity w d2 := by
    unfold envelopingDensity
    rw [hpf]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul d1 d2 _
  rw [hsum, ← hmain]
  have := sel_g_ne w z hgP
  field_simp

private theorem sel_pf_lcm {a b : ℕ} (h1 : a ≠ 0) (h2 : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, -⟩
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans hpd (Nat.lcm_dvd_mul a b)) with h | h
    · exact Or.inl ⟨hp, h, h1⟩
    · exact Or.inr ⟨hp, h, h2⟩
  · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left _ _), Nat.lcm_ne_zero h1 h2⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right _ _), Nat.lcm_ne_zero h1 h2⟩

private theorem sel_local (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {p : ℕ} (hp : p.Prime)
    (hpP : p ∣ envelopingPrimeProduct w z) :
    (envelopingOmega w p : ℝ) / p *
      ((envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) + 1) =
      (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
  have hwp : w < p := efs_prime_gt hp hpP
  unfold envelopingOmega
  rw [if_neg (by omega)]
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  split_ifs
  · rw [Nat.cast_sub (by omega)]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  · rw [Nat.cast_sub (by omega)]
    have : (p : ℝ) - 2 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

private theorem sel_K (w : ℕ) (hw : 5 ≤ w) (z : ℝ) {d e : ℕ} (hde : d ∣ e)
    (he : e ∣ envelopingPrimeProduct w z) :
    envelopingDensity w d *
      ∑ δ ∈ (envelopingPrimeProduct w z).divisors,
        (if Nat.lcm d δ = e then envelopingH w δ else 0) = envelopingH w e := by
  have hP := envelopingPrimeProduct_ne_zero w z
  have he0 : e ≠ 0 := fun h => hP (Nat.eq_zero_of_zero_dvd (h ▸ he))
  have hd0 : d ≠ 0 := fun h => he0 (Nat.eq_zero_of_zero_dvd (h ▸ hde))
  have hsq := (enveloping_divisor_support (J := 5) hw he).1
  set E := e.primeFactors with hE
  set Dp := d.primeFactors with hDp
  have hDE : Dp ⊆ E := Nat.primeFactors_mono hde he0
  set hp : ℕ → ℝ := fun p =>
    (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) with hhp
  -- step a
  have ha : ∑ δ ∈ (envelopingPrimeProduct w z).divisors,
      (if Nat.lcm d δ = e then envelopingH w δ else 0) =
      ∑ δ ∈ e.divisors, (if Nat.lcm d δ = e then envelopingH w δ else 0) := by
    symm
    apply sum_subset
    · intro δ hδ
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hδ) he, hP⟩
    · intro δ _ hδ
      rw [if_neg]
      intro hl
      apply hδ
      exact Nat.mem_divisors.mpr ⟨hl ▸ Nat.dvd_lcm_right d δ, he0⟩
  -- steps b and c
  have hc : ∀ t ∈ E.powerset,
      (if Nat.lcm d (∏ p ∈ t, p) = e then envelopingH w (∏ p ∈ t, p) else 0) =
      (∏ p ∈ t, hp p) * ∏ p ∈ E \ t, (if p ∈ Dp then (1 : ℝ) else 0) := by
    intro t ht
    have htE : t ⊆ E := mem_powerset.mp ht
    have hpt : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (htE hp)
    have htdvd : ∏ p ∈ t, p ∣ e := by
      calc ∏ p ∈ t, p ∣ ∏ p ∈ e.primeFactors, p := prod_dvd_prod_of_subset _ _ _ htE
        _ = e := Nat.prod_primeFactors_of_squarefree hsq
    have ht0 : ∏ p ∈ t, p ≠ 0 := fun h => he0 (Nat.eq_zero_of_zero_dvd (h ▸ htdvd))
    have hiff : Nat.lcm d (∏ p ∈ t, p) = e ↔ E \ t ⊆ Dp := by
      have hpf := sel_pf_lcm hd0 ht0
      rw [Nat.primeFactors_prod hpt] at hpf
      constructor
      · intro hl q hq
        rw [mem_sdiff] at hq
        have : q ∈ (Nat.lcm d (∏ p ∈ t, p)).primeFactors := by rw [hl]; exact hq.1
        rw [hpf, mem_union] at this
        rcases this with h | h
        · exact h
        · exact absurd h hq.2
      · intro hsub
        have hl : Nat.lcm d (∏ p ∈ t, p) ∣ e := Nat.lcm_dvd hde htdvd
        have hlsq := hsq.squarefree_of_dvd hl
        rw [← Nat.prod_primeFactors_of_squarefree hlsq, ← Nat.prod_primeFactors_of_squarefree hsq,
          hpf]
        congr 1
        ext q
        rw [mem_union]
        constructor
        · rintro (h | h)
          · exact hDE h
          · exact htE h
        · intro hq
          by_cases hqt : q ∈ t
          · exact Or.inr hqt
          · exact Or.inl (hsub (mem_sdiff.mpr ⟨hq, hqt⟩))
    have hbool : ∏ p ∈ E \ t, (if p ∈ Dp then (1 : ℝ) else 0) =
        if E \ t ⊆ Dp then 1 else 0 := by
      split_ifs with hs
      · exact prod_eq_one (fun p hp => if_pos (hs hp))
      · rw [not_subset] at hs
        obtain ⟨q, hq, hqD⟩ := hs
        exact prod_eq_zero hq (if_neg hqD)
    rw [hbool, sel_h_prod w hsq htE]
    by_cases hs : E \ t ⊆ Dp
    · rw [if_pos (hiff.mpr hs), if_pos hs, mul_one]
    · rw [if_neg (fun h => hs (hiff.mp h)), if_neg hs, mul_zero]
  rw [ha, sel_sum_divisors hsq, sum_congr rfl hc, ← prod_add]
  -- step e
  have hsplit : ∀ F : ℕ → ℝ, ∏ p ∈ E, F p = (∏ p ∈ Dp, F p) * ∏ p ∈ E.filter (· ∉ Dp), F p := by
    intro F
    rw [← prod_filter_mul_prod_filter_not E (· ∈ Dp)]
    congr 2
    ext q
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hDE h, h⟩⟩
  have hhe : envelopingH w e = ∏ p ∈ E, hp p := by
    unfold envelopingH; rw [if_pos hsq]
  rw [hhe, hsplit, hsplit hp]
  have h1 : ∏ p ∈ E.filter (· ∉ Dp), (hp p + if p ∈ Dp then (1 : ℝ) else 0) =
      ∏ p ∈ E.filter (· ∉ Dp), hp p :=
    prod_congr rfl (fun p hpm => by rw [if_neg (mem_filter.mp hpm).2, add_zero])
  have h2 : envelopingDensity w d * ∏ p ∈ Dp, (hp p + if p ∈ Dp then (1 : ℝ) else 0) =
      ∏ p ∈ Dp, hp p := by
    unfold envelopingDensity
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hpD
    rw [if_pos hpD]
    exact sel_local w hw z (Nat.prime_of_mem_primeFactors hpD)
      (dvd_trans (dvd_trans (Nat.dvd_of_mem_primeFactors hpD) hde) he)
  rw [h1, ← mul_assoc, h2]


private theorem sel_gG (w : ℕ) (hw : 5 ≤ w) (z : ℝ) (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∈ (envelopingPrimeProduct w z).divisors) :
    envelopingDensity w d * envelopingG w d z =
      ∑ e ∈ (envelopingPrimeProduct w z).divisors,
        (if d ∣ e ∧ (e : ℝ) ≤ z then envelopingH w e else 0) := by
  have hP := envelopingPrimeProduct_ne_zero w z
  have hdP := Nat.dvd_of_mem_divisors hd
  set D := (envelopingPrimeProduct w z).divisors with hD
  have hGd : envelopingG w d z =
      ∑ δ ∈ D, (if (Nat.lcm d δ : ℝ) ≤ z then envelopingH w δ else 0) := by
    rw [← sum_filter]
    unfold envelopingG
    symm
    apply sum_subset
    · intro δ hδ
      obtain ⟨hδ1, hδ2⟩ := mem_filter.mp hδ
      have hδ0 : δ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hδ1)
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hδle : δ ≤ Nat.lcm d δ :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 hδ0)) (Nat.dvd_lcm_right d δ)
      have hle : (δ : ℝ) ≤ z := le_trans (by exact_mod_cast hδle) hδ2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hδ1, Nat.le_floor hle⟩, hδ2⟩
    · intro δ hδ hδn
      obtain ⟨hδI, hδz⟩ := mem_filter.mp hδ
      have hδ0 : δ ≠ 0 := by have := (mem_Icc.mp hδI).1; omega
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hδle : δ ≤ Nat.lcm d δ :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 hδ0)) (Nat.dvd_lcm_right d δ)
      have hle : (δ : ℝ) ≤ z := le_trans (by exact_mod_cast hδle) hδz
      by_contra hne
      exact hδn (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨sel_h_dvd w hle hne, hP⟩, hδz⟩)
  have hR : ∀ e ∈ D, (if d ∣ e ∧ (e : ℝ) ≤ z then envelopingH w e else 0) =
      ∑ δ ∈ D, envelopingDensity w d *
        (if d ∣ e ∧ (e : ℝ) ≤ z then (if Nat.lcm d δ = e then envelopingH w δ else 0) else 0) := by
    intro e he
    split_ifs with h
    · rw [← mul_sum, sel_K w hw z h.1 (Nat.dvd_of_mem_divisors he)]
    · simp
  rw [sum_congr rfl hR, sum_comm, hGd, mul_sum]
  refine sum_congr rfl (fun δ hδ => ?_)
  rw [← mul_sum]
  congr 1
  have hlP : Nat.lcm d δ ∈ D :=
    Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hdP (Nat.dvd_of_mem_divisors hδ), hP⟩
  have hx : ∀ e ∈ D, (if d ∣ e ∧ (e : ℝ) ≤ z then
      (if Nat.lcm d δ = e then envelopingH w δ else 0) else 0) =
      if Nat.lcm d δ = e then (if (Nat.lcm d δ : ℝ) ≤ z then envelopingH w δ else 0) else 0 := by
    intro e _
    by_cases hl : Nat.lcm d δ = e
    · subst hl
      simp [Nat.dvd_lcm_left]
    · simp [hl]
  rw [sum_congr rfl hx, sum_ite_eq D (Nat.lcm d δ), if_pos hlP]

private theorem sel_y (w : ℕ) (hw : 5 ≤ w) (z : ℝ) (hz : 1 ≤ z) {f : ℕ}
    (hf : f ∈ (envelopingPrimeProduct w z).divisors) :
    ∑ d ∈ (envelopingPrimeProduct w z).divisors,
      envelopingRho w d z * envelopingDensity w d * (if f ∣ d then (1 : ℝ) else 0) =
      if (f : ℝ) ≤ z then
        (ArithmeticFunction.moebius f : ℝ) * envelopingH w f / envelopingG w 1 z else 0 := by
  set D := (envelopingPrimeProduct w z).divisors
  set G := envelopingG w 1 z
  have step1 : ∀ d ∈ D,
      envelopingRho w d z * envelopingDensity w d * (if f ∣ d then (1 : ℝ) else 0) =
      ∑ e ∈ D, (if (e : ℝ) ≤ z then envelopingH w e else 0) / G *
        (if f ∣ d ∧ d ∣ e then (ArithmeticFunction.moebius d : ℝ) else 0) := by
    intro d hd
    have h1 : envelopingRho w d z * envelopingDensity w d =
        (ArithmeticFunction.moebius d : ℝ) / G *
          (envelopingDensity w d * envelopingG w d z) := by
      unfold envelopingRho; ring
    rw [h1, sel_gG w hw z hz hd, mul_sum, sum_mul]
    refine sum_congr rfl (fun e _ => ?_)
    by_cases hfd : f ∣ d <;> by_cases hde : d ∣ e <;> by_cases hez : (e : ℝ) ≤ z <;>
      simp [hfd, hde, hez]; ring
  rw [sum_congr rfl step1, sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl (fun e he => by rw [sel_moebius w hw z hf he])]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq D f]
  simp only [hf, ite_true]
  split_ifs <;> ring
private theorem sel_identity_assembly {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    envelopingG w 1 z *
      ∑ d1 ∈ (envelopingPrimeProduct w z).divisors, ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        envelopingRho w d1 z * envelopingRho w d2 z * envelopingDensity w (Nat.lcm d1 d2) = 1 := by
  set D := (envelopingPrimeProduct w z).divisors with hD
  set G := envelopingG w 1 z with hGdef
  have hG : G ≠ 0 := (lt_of_lt_of_le one_pos (envelopingG_one_le w hz)).ne'
  set a : ℕ → ℕ → ℝ := fun d f =>
    envelopingRho w d z * envelopingDensity w d * (if f ∣ d then (1 : ℝ) else 0) with ha
  have hexp : ∀ d1 ∈ D, ∀ d2 ∈ D,
      envelopingRho w d1 z * envelopingRho w d2 z * envelopingDensity w (Nat.lcm d1 d2) =
      ∑ f ∈ D, a d1 f * a d2 f / envelopingH w f := by
    intro d1 hd1 d2 hd2
    rw [sel_g_lcm w hw z hd1 hd2, mul_sum, mul_sum]
    refine sum_congr rfl (fun f _ => ?_)
    simp only [ha]
    ring
  have hQ : ∑ d1 ∈ D, ∑ d2 ∈ D,
      envelopingRho w d1 z * envelopingRho w d2 z * envelopingDensity w (Nat.lcm d1 d2) =
      ∑ f ∈ D, (∑ d ∈ D, a d f) * (∑ d ∈ D, a d f) / envelopingH w f := by
    rw [sum_congr rfl (fun d1 hd1 => sum_congr rfl (fun d2 hd2 => hexp d1 hd1 d2 hd2))]
    conv_rhs => simp only [sum_mul_sum, sum_div]
    rw [sum_congr rfl (fun d1 _ => sum_comm)]
    rw [sum_comm]
  have hy : ∀ f ∈ D, (∑ d ∈ D, a d f) * (∑ d ∈ D, a d f) / envelopingH w f =
      (if (f : ℝ) ≤ z then envelopingH w f else 0) / G ^ 2 := by
    intro f hf
    have hyf : ∑ d ∈ D, a d f = _ := sel_y w hw z hz hf
    rw [← hGdef] at hyf
    rw [hyf]
    have hh := sel_h_ne w hw z hf
    have hmu := sel_mu_sq w hw z hf
    split_ifs
    · field_simp
      exact hmu
    · simp
  rw [hQ, sum_congr rfl hy, ← sum_div, ← sel_G1 w hw z hz]
  field_simp
  ring

private theorem efs_selberg_identity {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    envelopingG w 1 z *
      ∑ d1 ∈ (envelopingPrimeProduct w z).divisors, ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        envelopingRho w d1 z * envelopingRho w d2 z * envelopingDensity w (Nat.lcm d1 d2) = 1 := by
  exact sel_identity_assembly hw hz

private theorem enveloping_vraw_one_zero {J w : ℕ} (hJ : 5 ≤ J) (hw : wBig ≤ w) {b : ℤ}
    (hb : 0 ≤ b) (hbW : b < WW J w) (hamen : Amenable (WW J w) b) {M : ℕ} (hM : 1 ≤ M) :
    envelopingVraw w (WW J w) b M 1 0 = 1 := by
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  have hz : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hR : ∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))),
      envelopingF w (WW J w) b M s =
        (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) := by
    simp only [efs_F_expand]
    have hsel := efs_selberg_identity hw5 hz
    generalize (M : ℝ) ^ ((1 : ℝ) / 10) = z at hsel ⊢
    rw [sum_comm]
    have hterm : ∀ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ s ∈ range (envelopingPrimeProduct w z),
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            envelopingG w 1 z *
              (if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then envelopingRho w d1 z else 0) *
              (if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then envelopingRho w d2 z else 0) =
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (envelopingPrimeProduct w z : ℝ) * (envelopingG w 1 z *
            (envelopingRho w d1 z * envelopingRho w d2 z *
              envelopingDensity w (Nat.lcm d1 d2))) := by
      intro d1 hd1
      rw [sum_comm]
      apply sum_congr rfl
      intro d2 hd2
      have hc := efs_count_lcm (J := J) hw5 b z (Nat.dvd_of_mem_divisors hd1)
        (Nat.dvd_of_mem_divisors hd2)
      calc _ = envelopingG w 1 z * envelopingRho w d1 z * envelopingRho w d2 z *
            ∑ s ∈ range (envelopingPrimeProduct w z),
              ((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0) *
                (if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro s _
            split_ifs <;> ring
        _ = _ := by rw [hc]; ring
    rw [sum_congr rfl hterm]
    conv_rhs => rw [← mul_one (envelopingPrimeProduct w z : ℝ), ← hsel]
    simp only [mul_sum]
  unfold envelopingVraw
  have he0 : ∀ s : ℕ, eC (((0 : ℕ) : ℝ) * s / ((1 : ℕ) : ℝ)) = 1 := by
    intro s
    simpa using efs_eC_int 0
  simp only [he0, mul_one]
  rw [← Complex.ofReal_sum, hR]
  have hP : (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) ≠ 0 := by
    exact_mod_cast envelopingPrimeProduct_ne_zero _ _
  push_cast
  field_simp

/-! Local character sums and the Selberg quadratic form. -/

private theorem efsv_eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  simp [eC, Complex.norm_exp]

private theorem efsv_eC_mod (q a r : ℕ) (hq : q ≠ 0) :
    eC ((a : ℝ) * (r : ℝ) / (q : ℝ)) = eC ((a : ℝ) * ((r % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hcast : (r : ℝ) = ((r % q : ℕ) : ℝ) + (q : ℝ) * ((r / q : ℕ) : ℝ) := by
    have h : (((q * (r / q) + r % q : ℕ)) : ℝ) = (r : ℝ) := by
      rw [Nat.div_add_mod r q]
    push_cast at h
    linarith [h]
  have key : (a : ℝ) * (r : ℝ) / (q : ℝ) =
      (a : ℝ) * ((r % q : ℕ) : ℝ) / (q : ℝ) + ((a * (r / q) : ℕ) : ℝ) := by
    have hexp : (a : ℝ) * (r : ℝ) =
        (a : ℝ) * ((r % q : ℕ) : ℝ) + (a : ℝ) * ((r / q : ℕ) : ℝ) * (q : ℝ) := by
      rw [hcast]; ring
    have hL : (a : ℝ) * (r : ℝ) / (q : ℝ) * (q : ℝ) = (a : ℝ) * (r : ℝ) := by
      rw [div_mul_cancel₀ _ hq']
    have hR : ((a : ℝ) * ((r % q : ℕ) : ℝ) / (q : ℝ) + ((a * (r / q) : ℕ) : ℝ)) * (q : ℝ)
        = (a : ℝ) * (r : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hq', hexp]
      push_cast
      ring
    exact mul_right_cancel₀ hq' (by rw [hL, hR])
  rw [key, efs_eC_add]
  have hone : eC ((a * (r / q) : ℕ) : ℝ) = 1 := by
    rw [show ((a * (r / q) : ℕ) : ℝ) = ((((a * (r / q) : ℕ)) : ℤ) : ℝ) from
      (Int.cast_natCast (R := ℝ) (a * (r / q))).symm]
    exact efs_eC_int _
  rw [hone, mul_one]

private theorem efsv_sifted_mul {w : ℕ} {m : ℤ} {q M : ℕ} (hsq : Squarefree q) (hsM : Squarefree M)
    (hc : Nat.Coprime q M) :
    EnvelopingSifted w (q * M) m ↔ EnvelopingSifted w q m ∧ EnvelopingSifted w M m := by
  unfold EnvelopingSifted
  have hsqm : Squarefree (q * M) ↔ (Nat.Coprime q M ∧ Squarefree q ∧ Squarefree M) :=
    Nat.squarefree_mul_iff
  rw [Nat.Coprime.primeFactors_mul hc, Finset.forall_mem_union, hsqm]
  constructor
  · rintro ⟨⟨-, hq, hM⟩, h1, h2⟩
    exact ⟨⟨hsq, h1⟩, ⟨hsM, h2⟩⟩
  · rintro ⟨⟨hq, h1⟩, ⟨hM, h2⟩⟩
    exact ⟨⟨hc, hq, hM⟩, h1, h2⟩

private theorem efsv_crt_sum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) (f g : ℕ → ℂ) :
    ∑ r ∈ range (m * n), f (r % m) * g (r % n) =
      (∑ x ∈ range m, f x) * (∑ y ∈ range n, g y) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply sum_nbij (fun r => (r % m, r % n))
  · intro r _
    simp only [mem_product, mem_range]
    exact ⟨Nat.mod_lt r hm, Nat.mod_lt r hn⟩
  · intro r1 h1 r2 h2 heq
    simp only [Prod.mk.injEq] at heq
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨heq.1, heq.2⟩
    have e1 := Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h1))
    have e2 := Nat.mod_eq_of_lt (mem_range.mp (mem_coe.mp h2))
    unfold Nat.ModEq at hmod
    rw [e1, e2] at hmod
    exact hmod
  · rintro ⟨x, y⟩ hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hxy
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h x y
    refine ⟨k % (m * n), ?_, ?_⟩
    · exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)))
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
        unfold Nat.ModEq at hk1
        rw [hk1, Nat.mod_eq_of_lt hxy.1]
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
        unfold Nat.ModEq at hk2
        rw [hk2, Nat.mod_eq_of_lt hxy.2]
  · intro r _
    rfl

private theorem efsv_ind_lcm {w J : ℕ} (hw : 5 ≤ w) {z : ℝ} {d1 d2 : ℕ} (b : ℤ) {s : ℕ}
    (hd1 : d1 ∣ envelopingPrimeProduct w z) (hd2 : d2 ∣ envelopingPrimeProduct w z) :
    (((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) *
        (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) =
      (((if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) := by
  have hiff := efs_sifted_lcm hw hd1 hd2 (WW J w * (s : ℤ) + b)
  by_cases h1 : EnvelopingSifted w d1 (WW J w * (s : ℤ) + b)
  · by_cases h2 : EnvelopingSifted w d2 (WW J w * (s : ℤ) + b)
    · have hL := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos hL]
      norm_num
    · have hL : ¬ EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg hL]
      norm_num
  · have hL : ¬ EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg hL]
    norm_num


private theorem efsv_twist_period {J w : ℕ} (hw : 5 ≤ w) (b : ℤ) (z : ℝ) {q L : ℕ}
    (hqP : q ∣ envelopingPrimeProduct w z) (hL : L ∣ envelopingPrimeProduct w z)
    (hqL : q ∣ L) (a : ℕ) :
    ∑ r ∈ range L,
        ((((if EnvelopingSifted w L (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      (∑ x ∈ range q,
        ((((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ)))) *
        (((L / q : ℕ) * envelopingDensity w (L / q) : ℝ) : ℂ) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP0)
  have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hL (Nat.pos_of_ne_zero hP0)
  have hqL' := hqL
  obtain ⟨Mm, hMm⟩ := hqL'
  have hMpos : 0 < Mm := Nat.pos_of_mul_pos_left (hMm ▸ hLpos)
  have hsqL : Squarefree (q * Mm) := hMm ▸ (enveloping_divisor_support (J := J) hw hL).1
  have hsplit := Nat.squarefree_mul_iff.mp hsqL
  have hc : Nat.Coprime q Mm := hsplit.1
  have hsqQ : Squarefree q := hsplit.2.1
  have hsqMm : Squarefree Mm := hsplit.2.2
  have hLq : L / q = Mm := by
    refine Nat.eq_of_mul_eq_mul_right hqpos ?_
    rw [Nat.div_mul_cancel hqL, hMm, Nat.mul_comm]
  have hpt : ∀ r : ℕ,
      ((((if EnvelopingSifted w (q * Mm) (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
        (((((if EnvelopingSifted w q (WW J w * (((r % q : ℕ)) : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * ((r % q : ℕ) : ℝ) / (q : ℝ))) *
          ((((if EnvelopingSifted w Mm (WW J w * (((r % Mm : ℕ)) : ℤ) + b) then (1 : ℝ) else 0)) : ℂ))) := by
    intro r
    rw [efsv_eC_mod q a r hqpos.ne']
    have hs : ((if EnvelopingSifted w (q * Mm) (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) =
        ((if EnvelopingSifted w q (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) *
          ((if EnvelopingSifted w Mm (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) := by
      rw [efsv_sifted_mul (m := WW J w * (r : ℤ) + b) hsqQ hsqMm hc]
      by_cases h1 : EnvelopingSifted w q (WW J w * (r : ℤ) + b)
      · by_cases h2 : EnvelopingSifted w Mm (WW J w * (r : ℤ) + b)
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; norm_num
        · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; norm_num
      · rw [if_neg (fun h => h1 h.1), if_neg h1]; norm_num
    have e1 : ((if EnvelopingSifted w q (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) =
        ((if EnvelopingSifted w q (WW J w * ((r % q : ℕ) : ℤ) + b) then (1 : ℝ) else 0) : ℂ) := by
      have hs1 := efs_sifted_shift w q (WW J w) b q (r % q) (r / q) dvd_rfl
      rw [Nat.div_add_mod] at hs1
      rw [hs1]
    have e2 : ((if EnvelopingSifted w Mm (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) =
        ((if EnvelopingSifted w Mm (WW J w * ((r % Mm : ℕ) : ℤ) + b) then (1 : ℝ) else 0) : ℂ) := by
      have hs2 := efs_sifted_shift w Mm (WW J w) b Mm (r % Mm) (r / Mm) dvd_rfl
      rw [Nat.div_add_mod] at hs2
      rw [hs2]
    conv_lhs => rw [hs, e1, e2]
    ring
  have hMmP : Mm ∣ envelopingPrimeProduct w z := dvd_trans (dvd_mul_left Mm q) (hMm ▸ hL)
  have hcount := efs_count_period (J := J) hw b z hMmP
  have hg : (∑ y ∈ range Mm, (((if EnvelopingSifted w Mm (WW J w * (y : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) = (((Mm : ℝ) * envelopingDensity w Mm : ℝ) : ℂ) := by
    have h1 : (∑ y ∈ range Mm, (((if EnvelopingSifted w Mm (WW J w * (y : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) =
        (((∑ y ∈ range Mm,
          (if EnvelopingSifted w Mm (WW J w * (y : ℤ) + b) then (1 : ℝ) else 0)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : EnvelopingSifted w Mm (WW J w * (y : ℤ) + b)
      · simp [h]
      · simp [h]
    rw [h1, hcount]
  have hsum : (∑ r ∈ range (q * Mm),
      ((((if EnvelopingSifted w (q * Mm) (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (r : ℝ) / (q : ℝ)))) =
      ∑ r ∈ range (q * Mm),
        (((((if EnvelopingSifted w q (WW J w * (((r % q : ℕ)) : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * ((r % q : ℕ) : ℝ) / (q : ℝ))) *
          ((((if EnvelopingSifted w Mm (WW J w * (((r % Mm : ℕ)) : ℤ) + b) then (1 : ℝ) else 0)) : ℂ))) :=
    Finset.sum_congr rfl (fun r _ => hpt r)
  rw [hLq, hMm, hsum]
  rw [efsv_crt_sum q Mm hqpos hMpos hc
      (fun x => ((((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))))
      (fun y => ((((if EnvelopingSifted w Mm (WW J w * (y : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)))]
  rw [hg]
  try push_cast
  try ring


private theorem efsv_twist_range {J w : ℕ} (hw : 5 ≤ w) (b : ℤ) (z : ℝ) {q L : ℕ}
    (hqP : q ∣ envelopingPrimeProduct w z) (hL : L ∣ envelopingPrimeProduct w z)
    (hqL : q ∣ L) (a : ℕ) :
    ∑ s ∈ range (envelopingPrimeProduct w z),
        ((((if EnvelopingSifted w L (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) =
      (((envelopingPrimeProduct w z) / L : ℕ) : ℂ) *
        ((∑ x ∈ range q,
          ((((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ)))) *
          (((L / q : ℕ) * envelopingDensity w (L / q) : ℝ) : ℂ)) := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hL (Nat.pos_of_ne_zero hP0)
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP0)
  have hLc := hL
  obtain ⟨m, hm⟩ := hLc
  have hPL : L * m / L = m := Nat.mul_div_right m hLpos
  have hper : ∀ (j r : ℕ),
      ((((if EnvelopingSifted w L (WW J w * (((L * j + r : ℕ)) : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * ((L * j + r : ℕ) : ℝ) / (q : ℝ))) =
        (((((if EnvelopingSifted w L (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (r : ℝ) / (q : ℝ))) *
          eC ((a : ℝ) * ((L * j : ℕ) : ℝ) / (q : ℝ))) := by
    intro j r
    have hs : ((if EnvelopingSifted w L (WW J w * ((L * j + r : ℕ) : ℤ) + b) then (1 : ℝ) else 0) : ℂ) =
        ((if EnvelopingSifted w L (WW J w * (r : ℤ) + b) then (1 : ℝ) else 0) : ℂ) := by
      have hh := efs_sifted_shift w L (WW J w) b L r j dvd_rfl
      rw [hh]
    rw [hs]
    rw [show (a : ℝ) * ((L * j + r : ℕ) : ℝ) / (q : ℝ)
        = (a : ℝ) * (r : ℝ) / (q : ℝ) + (a : ℝ) * ((L * j : ℕ) : ℝ) / (q : ℝ) by
      push_cast; ring]
    rw [efs_eC_add]
    ring
  have h1 : ∀ j : ℕ, eC ((a : ℝ) * ((L * j : ℕ) : ℝ) / (q : ℝ)) = 1 := by
    intro j
    obtain ⟨c, hc⟩ := dvd_mul_of_dvd_left hqL j
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hkey : (a : ℝ) * ((L * j : ℕ) : ℝ) / (q : ℝ) = (((a * c : ℕ) : ℤ) : ℝ) := by
      rw [hc]; push_cast; field_simp
    rw [hkey, efs_eC_int]
  rw [hm, efs_sum_range_mul]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => by rw [hper j r, h1 j, mul_one]))]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [efsv_twist_period (J := J) hw b z hqP hL hqL a, hPL]


private theorem vdecay_local_eval {J w : ℕ} (hw : 5 ≤ w) (b : ℤ) (M : ℕ) {q a : ℕ}
    (hqP : q ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)))
    (ha : a < q) (hcop : Nat.Coprime a q) :
    ‖envelopingVraw w (WW J w) b M q a‖ ≤
      envelopingDensity w q *
        |envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
            ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
              if q ∣ Nat.lcm d1 d2 then
                envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
                  envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
                    envelopingDensity w (Nat.lcm d1 d2 / q)
              else 0| := by
  have hP0 : envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) ≠ 0 := envelopingPrimeProduct_ne_zero w ((M : ℝ) ^ ((1 : ℝ) / 10))
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hP0)
  have hq0c : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  -- (1) the twisted sum over one full range, in the form the CRT produces
  have hstep : ∀ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∀ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
      (∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))), ((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ))
        = if q ∣ Nat.lcm d1 d2 then
            (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 : ℕ) : ℂ) * (∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) *
              (((Nat.lcm d1 d2 / q : ℕ) * envelopingDensity w (Nat.lcm d1 d2 / q) : ℝ) : ℂ)
          else 0 := by
    intro d1 hd1 d2 hd2
    have hd1P : d1 ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) := Nat.dvd_of_mem_divisors hd1
    have hd2P : d2 ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) := Nat.dvd_of_mem_divisors hd2
    have hLP : Nat.lcm d1 d2 ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) := Nat.lcm_dvd hd1P hd2P
    have hconv : ∀ s : ℕ,
        (((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) =
          ((((if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) := by
      intro s
      have hi := efsv_ind_lcm (J := J) hw (z := ((M : ℝ) ^ ((1 : ℝ) / 10))) b (s := s) hd1P hd2P
      rw [← hi]
      ring
    rw [Finset.sum_congr rfl (fun s _ => hconv s)]
    by_cases hqL : q ∣ Nat.lcm d1 d2
    · rw [if_pos hqL]
      rw [efsv_twist_range (J := J) hw b ((M : ℝ) ^ ((1 : ℝ) / 10)) hqP hLP hqL a]
      ring
    · rw [if_neg hqL]
      exact efs_periodic_vanish (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) (Nat.lcm d1 d2) q a hP0 hLP hqP hqL hcop
        (fun s => (((if EnvelopingSifted w (Nat.lcm d1 d2) (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ))
        (fun j r => by
          simp only [efs_sifted_shift w (Nat.lcm d1 d2) (WW J w) b (Nat.lcm d1 d2) r j dvd_rfl])
  -- (2) expanding the square inside the Fourier coefficient
  have hFs : ∀ s : ℕ, ((envelopingF w (WW J w) b M s : ℝ) : ℂ) =
      ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
          (((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ))) := by
    intro s
    rw [efs_F_expand, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro d2 _
    by_cases h1 : EnvelopingSifted w d1 (WW J w * (s : ℤ) + b)
    · by_cases h2 : EnvelopingSifted w d2 (WW J w * (s : ℤ) + b)
      · simp only [h1, h2, if_true]
        push_cast
        ring
      · simp only [h1, h2, if_true, if_false]
        simp
    · simp only [h1, if_false]
      simp
  -- (3) the local factor `(P/L)(L/q)` is `P/q`
  have hfac : ∀ d1 d2 : ℕ, q ∣ Nat.lcm d1 d2 → Nat.lcm d1 d2 ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) →
      (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 : ℕ) : ℂ) * (((Nat.lcm d1 d2 / q : ℕ)) : ℂ) =
        (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ) : ℂ) := by
    intro d1 d2 hqL hLP
    have hkey : ((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2) * (Nat.lcm d1 d2 / q) = (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q := by
      refine Nat.eq_of_mul_eq_mul_right hqpos ?_
      have h1' : (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 * Nat.lcm d1 d2 = envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) := Nat.div_mul_cancel hLP
      have h2' : Nat.lcm d1 d2 / q * q = Nat.lcm d1 d2 := Nat.div_mul_cancel hqL
      calc ((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 * (Nat.lcm d1 d2 / q)) * q
          = (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 * (Nat.lcm d1 d2 / q * q) := by ring
        _ = (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 * Nat.lcm d1 d2 := by rw [h2']
        _ = envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) := h1'
        _ = (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q * q := (Nat.div_mul_cancel hqP).symm
    rw [← hkey]
    push_cast
    ring
  -- (4) each pair contributes the exact multiple of the local sum
  have hpair : ∀ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∀ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
      ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
          (if q ∣ Nat.lcm d1 d2 then
            (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 : ℕ) : ℂ) * (∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) *
              (((Nat.lcm d1 d2 / q : ℕ) * envelopingDensity w (Nat.lcm d1 d2 / q) : ℝ) : ℂ)
          else 0)
        = ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
            (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q) else 0)) : ℝ) : ℂ) := by
    intro d1 hd1 d2 hd2
    have hLP : Nat.lcm d1 d2 ∣ envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) :=
      Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2)
    by_cases hqL : q ∣ Nat.lcm d1 d2
    · simp only [hqL, if_true]
      have hf := hfac d1 d2 hqL hLP
      calc ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
            ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 : ℕ) : ℂ) * (∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) *
              (((Nat.lcm d1 d2 / q : ℕ) * envelopingDensity w (Nat.lcm d1 d2 / q) : ℝ) : ℂ))
          = ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / Nat.lcm d1 d2 : ℕ) : ℂ) * ((Nat.lcm d1 d2 / q : ℕ) : ℂ))) *
              (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q))) : ℝ) : ℂ) := by
            push_cast
            ring
        _ = ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ) : ℂ)) *
              (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q))) : ℝ) : ℂ) := by
            rw [hf]
    · simp only [hqL, if_false]
      simp
  -- (5) the expansion of the Fourier coefficient, coefficient by coefficient
  have hcore : (∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))), ((envelopingF w (WW J w) b M s : ℝ) : ℂ) *
        eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) =
      ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
          (∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))), ((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) := by
    simp only [hFs]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hinner : (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
          (∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))), ((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)))
      = ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
          ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)) := by
    have hSs : ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)) =
        ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
          (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (if q ∣ Nat.lcm d1 d2 then
            envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q) else 0)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro d1 _
      rw [Finset.mul_sum, Complex.ofReal_sum]
    rw [hSs]
    have h1 : (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) : ℂ) *
          (∑ s ∈ range (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))), ((((if EnvelopingSifted w d1 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (s : ℝ) / (q : ℝ))) * (((if EnvelopingSifted w d2 (WW J w * (s : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)))
        = ∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
            ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
              (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (if q ∣ Nat.lcm d1 d2 then
                envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q) else 0)) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro d1 hd1
      apply Finset.sum_congr rfl
      intro d2 hd2
      rw [hstep d1 hd1 d2 hd2]
      exact hpair d1 hd1 d2 hd2
    have hfac2 : (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
        (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (if q ∣ Nat.lcm d1 d2 then
          envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q) else 0)) : ℝ) : ℂ))
        = ((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
          (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
            (((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingDensity w (Nat.lcm d1 d2 / q) else 0)) : ℝ) : ℂ)) := by
      simp only [Finset.mul_sum]
    rw [h1, hfac2, ← hSs]
  have hPq : (1 / (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ)) * (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ) : ℂ) = 1 / (q : ℂ) := by
    have hPc : (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) ≠ 0 := by exact_mod_cast hP0
    have hPeq : (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) = (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ) : ℂ) * (q : ℂ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqP]
    have hPq0 : (((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ) : ℂ) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hPeq
      exact hPc hPeq
    rw [hPeq]
    field_simp
  have hV : envelopingVraw w (WW J w) b M q a
      = (∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * (1 / (q : ℂ)) * ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)) := by
    unfold envelopingVraw
    rw [hcore, hinner]
    have hre : (1 / (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ)) * (((∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
          ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)))
        = (∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))) * ((1 / (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ)) * ((((envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))) / q : ℕ)) : ℂ)) *
          ((envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)) := by ring
    rw [hre, hPq]
  rw [hV, norm_mul, norm_mul]
  have hqinv : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hGS : ‖(envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) : ℂ) * (((∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0) : ℝ) : ℂ)‖ = |envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0)| := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hqinv, hGS]
  have hcle : ‖(∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ)))‖ ≤ (q : ℝ) * envelopingDensity w q := by
    refine (norm_sum_le (s := range q) _).trans ?_
    have hsum : (∑ x ∈ range q, ‖((((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ)) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ))‖)
        = ∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0))) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : EnvelopingSifted w q (WW J w * (x : ℤ) + b)
      · simp [hx, efsv_eC_norm]
      · simp [hx]
    rw [hsum, efs_count_period (J := J) hw b ((M : ℝ) ^ ((1 : ℝ) / 10)) hqP]
  calc ‖(∑ x ∈ range q, (((if EnvelopingSifted w q (WW J w * (x : ℤ) + b) then (1 : ℝ) else 0)) : ℂ) * eC ((a : ℝ) * (x : ℝ) / (q : ℝ)))‖ * (1 / (q : ℝ)) * |envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0)|
      ≤ ((q : ℝ) * envelopingDensity w q) * (1 / (q : ℝ)) * |envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0)| := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle (by positivity))
        exact abs_nonneg _
    _ = envelopingDensity w q * |envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * (∑ d1 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors, ∑ d2 ∈ (envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))).divisors,
        if q ∣ Nat.lcm d1 d2 then envelopingRho w d1 ((M : ℝ) ^ ((1 : ℝ) / 10)) * envelopingRho w d2 ((M : ℝ) ^ ((1 : ℝ) / 10)) *
          envelopingDensity w (Nat.lcm d1 d2 / q) else 0)| := by
        have hqr : (q : ℝ) ≠ 0 := by positivity
        field_simp



private theorem vdc_pair_prod (s : Finset ℕ) (φ : ℕ → Bool → Bool → ℝ) :
    ∏ p ∈ s, (φ p true true + φ p true false + φ p false true + φ p false false) =
      ∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ t1) (p ∈ t2) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hne : ∀ p ∈ s, p ≠ a := fun p hp h => ha (h ▸ hp)
    have hs1 : ∀ (u w : Finset ℕ),
        ∏ p ∈ s, φ p (p ∈ u) (p ∈ insert a w) = ∏ p ∈ s, φ p (p ∈ u) (p ∈ w) := by
      intro u w
      exact Finset.prod_congr rfl
        (fun p hp => by simp [Finset.mem_insert, hne p hp])
    have hs2 : ∀ (u w : Finset ℕ),
        ∏ p ∈ s, φ p (p ∈ insert a u) (p ∈ w) = ∏ p ∈ s, φ p (p ∈ u) (p ∈ w) := by
      intro u w
      exact Finset.prod_congr rfl
        (fun p hp => by simp [Finset.mem_insert, hne p hp])
    have hs12 : ∀ (u w : Finset ℕ),
        ∏ p ∈ s, φ p (p ∈ insert a u) (p ∈ insert a w) = ∏ p ∈ s, φ p (p ∈ u) (p ∈ w) := by
      intro u w
      exact Finset.prod_congr rfl
        (fun p hp => by simp [Finset.mem_insert, hne p hp])
    -- values at the inserted prime
    have hff : ∀ (u : Finset ℕ), a ∉ u → φ a (a ∈ u) (a ∈ u) = φ a false false := by
      intro u hu
      congr 1 <;> simp [hu]
    have inner : ∀ (w1 : Finset ℕ), w1 ⊆ s →
        (∑ t2 ∈ (insert a s).powerset, ∏ p ∈ insert a s, φ p (p ∈ w1) (p ∈ t2))
        = (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ w1) (p ∈ t2)) * φ a (a ∈ w1) (a ∈ w1)
          + (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ w1) (p ∈ t2)) * φ a (a ∈ w1) true := by
      intro w1 hw1
      have hna : ¬ (a ∈ w1) := fun h => ha (hw1 h)
      rw [Finset.sum_powerset_insert ha, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro u2 hu2
        have hu2s : u2 ⊆ s := Finset.mem_powerset.mp hu2
        have hnu2 : ¬ (a ∈ u2) := fun h => ha (hu2s h)
        have hv : φ a (a ∈ w1) (a ∈ u2) = φ a (a ∈ w1) (a ∈ w1) := by
          congr 1 <;> simp [hna, hnu2]
        rw [Finset.prod_insert ha, hv, mul_comm]
      · apply Finset.sum_congr rfl
        intro u2 hu2
        have hv : φ a (a ∈ w1) (a ∈ insert a u2) = φ a (a ∈ w1) true := by simp
        rw [Finset.prod_insert ha, hs1 w1 u2, hv, mul_comm]
    have inner2 : ∀ (w1 : Finset ℕ), w1 ⊆ s →
        (∑ t2 ∈ (insert a s).powerset, ∏ p ∈ insert a s, φ p (p ∈ insert a w1) (p ∈ t2))
        = (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ w1) (p ∈ t2)) * φ a true false
          + (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ w1) (p ∈ t2)) * φ a true true := by
      intro w1 hw1
      rw [Finset.sum_powerset_insert ha, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro u2 hu2
        have hu2s : u2 ⊆ s := Finset.mem_powerset.mp hu2
        have hnu2 : ¬ (a ∈ u2) := fun h => ha (hu2s h)
        have hv : φ a (a ∈ insert a w1) (a ∈ u2) = φ a true false := by
          congr 1 <;> simp [hnu2]
        rw [Finset.prod_insert ha, hs2 w1 u2, hv, mul_comm]
      · apply Finset.sum_congr rfl
        intro u2 hu2
        have hv : φ a (a ∈ insert a w1) (a ∈ insert a u2) = φ a true true := by simp
        rw [Finset.prod_insert ha, hs12 w1 u2, hv, mul_comm]
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha]
    have S1 : (∑ t ∈ s.powerset, ∑ t2 ∈ (insert a s).powerset,
          ∏ p ∈ insert a s, φ p (p ∈ t) (p ∈ t2))
        = ∑ t ∈ s.powerset, ((∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ t) (p ∈ t2)) * φ a false false
            + (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ t) (p ∈ t2)) * φ a false true) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [inner t (Finset.mem_powerset.mp ht)]
      have hna : ¬ (a ∈ t) := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [show φ a (a ∈ t) (a ∈ t) = φ a false false from by congr 1 <;> simp [hna],
        show φ a (a ∈ t) true = φ a false true from by congr 1 <;> simp [hna]]
    have S2 : (∑ t ∈ s.powerset, ∑ t2 ∈ (insert a s).powerset,
          ∏ p ∈ insert a s, φ p (p ∈ insert a t) (p ∈ t2))
        = ∑ t ∈ s.powerset, ((∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ t) (p ∈ t2)) * φ a true false
            + (∑ t2 ∈ s.powerset, ∏ p ∈ s, φ p (p ∈ t) (p ∈ t2)) * φ a true true) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [inner2 t (Finset.mem_powerset.mp ht)]
    rw [S1, S2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    ring

private theorem vdc_sum_powerset_split {s off qs : Finset ℕ} (hu : off ∪ qs = s)
    (hd : Disjoint off qs) (G : Finset ℕ → ℝ) :
    ∑ t ∈ s.powerset, G t = ∑ n ∈ off.powerset, ∑ a ∈ qs.powerset, G (n ∪ a) := by
  have hprod : (∑ n ∈ off.powerset, ∑ a ∈ qs.powerset, G (n ∪ a))
      = ∑ x ∈ off.powerset ×ˢ qs.powerset, G (x.1 ∪ x.2) :=
    (Finset.sum_product _ _ (fun x : Finset ℕ × Finset ℕ => G (x.1 ∪ x.2))).symm
  rw [hprod]
  refine (Finset.sum_bij (fun (x : Finset ℕ × Finset ℕ) _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨n, a⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    refine Finset.mem_powerset.mpr ?_
    rw [← hu]
    exact Finset.union_subset_union hx.1 hx.2
  · rintro ⟨n1, a1⟩ hx1 ⟨n2, a2⟩ hx2 heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hx1 hx2
    obtain ⟨hn1, ha1⟩ := hx1
    obtain ⟨hn2, ha2⟩ := hx2
    have hdj : ∀ x, x ∈ off → x ∉ qs := fun x hx hx' => Finset.disjoint_left.mp hd hx hx'
    have heq' : n1 ∪ a1 = n2 ∪ a2 := heq
    have hnn : n1 = n2 := by
      refine Finset.ext (fun x => ?_)
      constructor
      · intro hx
        have h1 : x ∈ n1 ∪ a1 := Finset.mem_union_left _ hx
        rw [heq'] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd (ha2 h) (hdj x (hn1 hx))
      · intro hx
        have h1 : x ∈ n2 ∪ a2 := Finset.mem_union_left _ hx
        rw [← heq'] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd (ha1 h) (hdj x (hn2 hx))
    have haa : a1 = a2 := by
      refine Finset.ext (fun x => ?_)
      constructor
      · intro hx
        have h1 : x ∈ n1 ∪ a1 := Finset.mem_union_right _ hx
        rw [heq'] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact absurd (ha1 hx) (hdj x (hn2 h))
        · exact h
      · intro hx
        have h1 : x ∈ n2 ∪ a2 := Finset.mem_union_right _ hx
        rw [← heq'] at h1
        rcases Finset.mem_union.mp h1 with h | h
        · exact absurd (ha2 hx) (hdj x (hn1 h))
        · exact h
    rw [hnn, haa]
  · intro t ht
    refine ⟨(t ∩ off, t ∩ qs), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · refine Finset.ext (fun x => ?_)
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        have ht' : t ⊆ off ∪ qs := by rw [hu]; exact Finset.mem_powerset.mp ht
        rcases Finset.mem_union.mp (ht' h) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
  · rintro ⟨n, a⟩ hx
    rfl


private theorem vdc_P_sqfree {w : ℕ} (hw : 5 ≤ w) (z : ℝ) :
    Squarefree (envelopingPrimeProduct w z) :=
  (enveloping_divisor_support (J := 5) hw (dvd_refl _)).1

private theorem vdc_prime {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

private theorem vdc_E_ne (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp' => (hp p hp').ne_zero)

private theorem vdc_E_sqfree (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    Squarefree (∏ p ∈ t, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij)
  · intro i hi
    exact (hp i hi).squarefree

private theorem vdc_E_pf (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t :=
  Nat.primeFactors_prod hp

private theorem vdc_E_dvd {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {t : Finset ℕ}
    (ht : t ⊆ (envelopingPrimeProduct w z).primeFactors) :
    ∏ p ∈ t, p ∣ envelopingPrimeProduct w z := by
  calc ∏ p ∈ t, p ∣ ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, p :=
        prod_dvd_prod_of_subset _ _ _ ht
    _ = envelopingPrimeProduct w z := Nat.prod_primeFactors_of_squarefree (vdc_P_sqfree hw z)

private theorem vdc_H_E {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {t : Finset ℕ}
    (ht : t ⊆ (envelopingPrimeProduct w z).primeFactors) :
    envelopingH w (∏ p ∈ t, p) =
      ∏ p ∈ t, (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) :=
  sel_h_prod w (vdc_P_sqfree hw z) ht

private theorem vdc_g_E {w : ℕ} {t : Finset ℕ} (hp : ∀ p ∈ t, p.Prime) :
    envelopingDensity w (∏ p ∈ t, p) = ∏ p ∈ t, (envelopingOmega w p : ℝ) / p := by
  unfold envelopingDensity
  rw [vdc_E_pf t hp]

private theorem vdc_cardFactors_E (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ t, p) = t.card := by
  induction t using Finset.induction with
  | empty => simp [ArithmeticFunction.cardFactors]
  | insert a t ha ih =>
    have hpa : a.Prime := hp a (Finset.mem_insert_self a t)
    have hpt : ∀ p ∈ t, p.Prime := fun p hp' => hp p (Finset.mem_insert_of_mem hp')
    rw [Finset.prod_insert ha,
      ArithmeticFunction.cardFactors_mul hpa.ne_zero (vdc_E_ne t hpt), ih hpt,
      ArithmeticFunction.cardFactors_apply_prime hpa, Finset.card_insert_of_notMem ha]
    omega

private theorem vdc_mu_E (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) = ∏ p ∈ t, (-1 : ℝ) := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (vdc_E_sqfree t hp),
    vdc_cardFactors_E t hp, Finset.prod_const]
  push_cast
  ring


private theorem vdc_W_E {w q : ℕ} {z : ℝ} {t : Finset ℕ}
    (ht : t ⊆ (envelopingPrimeProduct w z).primeFactors)
    (hq : q ∣ envelopingPrimeProduct w z) :
    (if q ∣ ∏ p ∈ t, p then envelopingDensity w ((∏ p ∈ t, p) / q) else 0)
      = ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
          (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
           else (if p ∣ q then 0 else 1)) := by
  set s := (envelopingPrimeProduct w z).primeFactors with hs
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hpT : ∀ p ∈ t, p.Prime := fun p hp => vdc_prime (ht hp)
  have hsqP : Squarefree (envelopingPrimeProduct w z) := by
    unfold envelopingPrimeProduct
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1).mpr hij)
    · intro i hi
      exact (Finset.mem_filter.mp hi).2.1.prime.squarefree
  have hpS : ∀ p ∈ s, p.Prime := fun p hp => vdc_prime (hs ▸ hp)
  have hEt0 : ∏ p ∈ t, p ≠ 0 := vdc_E_ne t hpT
  have hEtpf : (∏ p ∈ t, p).primeFactors = t := vdc_E_pf t hpT
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hP0 (Nat.eq_zero_of_zero_dvd hq)
  -- the right hand side, split as (s \ t) and t
  have hsplitR : ∏ p ∈ s, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
        else (if p ∣ q then 0 else 1))
      = (∏ p ∈ s \ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
          else (if p ∣ q then 0 else 1)))
        * ∏ p ∈ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
          else (if p ∣ q then 0 else 1)) :=
    (Finset.prod_sdiff ht).symm
  by_cases hcase : q ∣ ∏ p ∈ t, p
  · rw [if_pos hcase, hsplitR]
    -- the three ingredients
    have hdq0 : (∏ p ∈ t, p) / q ≠ 0 := by
      intro h
      exact hEt0 (by rw [← Nat.mul_div_cancel' hcase, h, mul_zero])
    have hmul : q * ((∏ p ∈ t, p) / q) = ∏ p ∈ t, p := Nat.mul_div_cancel' hcase
    have hsqdiv : Squarefree ((∏ p ∈ t, p) / q) :=
      (vdc_E_sqfree t hpT).squarefree_of_dvd (Nat.div_dvd_of_dvd hcase)
    have hsqmul : Squarefree (q * ((∏ p ∈ t, p) / q)) := by rw [hmul]; exact vdc_E_sqfree t hpT
    have hcop : Nat.Coprime q ((∏ p ∈ t, p) / q) := Nat.coprime_of_squarefree_mul hsqmul
    have hdisj : Disjoint q.primeFactors ((∏ p ∈ t, p) / q).primeFactors :=
      hcop.disjoint_primeFactors
    have hpf : q.primeFactors ∪ ((∏ p ∈ t, p) / q).primeFactors = t := by
      rw [← Nat.primeFactors_mul hq0 hdq0, hmul, hEtpf]
    have hqsub : q.primeFactors ⊆ t := by rw [← hpf]; exact Finset.subset_union_left
    have hdiff : ((∏ p ∈ t, p) / q).primeFactors = t \ q.primeFactors := by
      conv_rhs => rw [← hpf]
      exact (Finset.union_sdiff_cancel_left hdisj).symm
    have hprq : ∀ p ∈ ((∏ p ∈ t, p) / q).primeFactors, p.Prime := by
      intro p hp
      rw [hdiff] at hp
      exact hpT p (Finset.mem_sdiff.mp hp).1
    have hgdiv : envelopingDensity w ((∏ p ∈ t, p) / q) =
        ∏ p ∈ t \ q.primeFactors, (envelopingOmega w p : ℝ) / p := by
      have h1 : envelopingDensity w ((∏ p ∈ t, p) / q) =
          ∏ p ∈ ((∏ p ∈ t, p) / q).primeFactors, (envelopingOmega w p : ℝ) / p := by
        refine Eq.trans ?_ (vdc_g_E (w := w) hprq)
        exact congrArg (envelopingDensity w) (Nat.prod_primeFactors_of_squarefree hsqdiv).symm
      rw [h1, hdiff]
    have hleft : ∏ p ∈ s \ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
        else (if p ∣ q then 0 else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hpt : p ∉ t := hp.2
      have hpq : ¬ (p ∣ q) := by
        intro hd
        exact hpt (hqsub (Nat.mem_primeFactors.mpr ⟨hpS p hp.1, hd, hq0⟩))
      simp [hpt, hpq]
    have hright : ∏ p ∈ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
        else (if p ∣ q then 0 else 1))
        = ∏ p ∈ t \ q.primeFactors, (envelopingOmega w p : ℝ) / p := by
      have step1 : ∏ p ∈ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
          else (if p ∣ q then 0 else 1))
          = ∏ p ∈ t, (if p ∈ q.primeFactors then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpq : p ∣ q ↔ p ∈ q.primeFactors :=
          ⟨fun hd => Nat.mem_primeFactors.mpr ⟨hpT p hp, hd, hq0⟩, Nat.dvd_of_mem_primeFactors⟩
        by_cases h1 : p ∣ q
        · simp [hp, h1, hpq.mp h1]
        · have h2 : p ∉ q.primeFactors := fun h => h1 (hpq.mpr h)
          simp [hp, h1, h2]
      have step2 : ∏ p ∈ t ∩ q.primeFactors,
          (if p ∈ q.primeFactors then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        rw [Finset.mem_inter] at hp
        simp [hp.2]
      have step3 : t \ (t ∩ q.primeFactors) = t \ q.primeFactors := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [step1, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := t) (s₂ := q.primeFactors)),
        step2, step3, mul_one]
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.mem_sdiff] at hp
      simp [hp.2]
    rw [hleft, hright, hgdiv, one_mul]
  · rw [if_neg hcase, hsplitR]
    have hex : ∃ p ∈ q.primeFactors, p ∉ t := by
      by_contra hc
      push_neg at hc
      have hd : q ∣ ∏ p ∈ t, p := by
        have h1 : q = ∏ p ∈ q.primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree (hsqP.squarefree_of_dvd hq)).symm
        rw [h1]
        exact prod_dvd_prod_of_subset _ _ _ hc
      exact hcase hd
    obtain ⟨p, hp, hpt⟩ := hex
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hps : p ∈ s := by
      rw [hs]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpq.trans hq, hP0⟩
    have hzero : (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
        else (if p ∣ q then 0 else 1)) = 0 := by
      simp [hpt, hpq]
    have hz1 : ∏ p ∈ s \ t, (if p ∈ t then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
        else (if p ∣ q then 0 else 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hps, hpt⟩) hzero
    rw [hz1, zero_mul]


private theorem vdc_merge_products (s u1 u2 : Finset ℕ) (c1 c2 : ℕ → ℝ)
    (k : ℕ → Bool → ℝ) :
    (∏ p ∈ s, (if p ∈ u1 then c1 p else 1)) * (∏ p ∈ s, (if p ∈ u2 then c2 p else 1))
      * (∏ p ∈ s, k p (p ∈ u1 ∨ p ∈ u2))
    = ∏ p ∈ s, ((if p ∈ u1 then c1 p else 1) * (if p ∈ u2 then c2 p else 1)
        * k p (p ∈ u1 ∨ p ∈ u2)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private theorem vdc_prod_ite_mem_single {s u : Finset ℕ} (hu : u ⊆ s) (c : ℕ → ℝ) :
    (∏ p ∈ u, c p) = ∏ p ∈ s, (if p ∈ u then c p else 1) :=
  ((Finset.prod_ite_mem s u c).trans (by rw [Finset.inter_eq_right.mpr hu])).symm

private theorem vdc_lcm_E (u1 u2 : Finset ℕ) (h1 : ∀ p ∈ u1, p.Prime)
    (h2 : ∀ p ∈ u2, p.Prime) :
    Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) = ∏ p ∈ u1 ∪ u2, p := by
  have hn1 : ∏ p ∈ u1, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (h1 p hp).ne_zero)
  have hn2 : ∏ p ∈ u2, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (h2 p hp).ne_zero)
  have hpf : (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p)).primeFactors = u1 ∪ u2 := by
    rw [sel_pf_lcm hn1 hn2, vdc_E_pf u1 h1, vdc_E_pf u2 h2]
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.lcm_dvd (prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
      (prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)
  · rw [← hpf]
    exact Nat.prod_primeFactors_dvd _

private theorem vdc_mu_div_g {w : ℕ} (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) / envelopingDensity w (∏ p ∈ t, p)
      = ∏ p ∈ t, (-(1 : ℝ) / ((envelopingOmega w p : ℝ) / p)) := by
  rw [vdc_mu_E t hp, vdc_g_E hp]
  simp only [Finset.prod_div_distrib]

private theorem vdc_omega_pos {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    (0 : ℝ) < (envelopingOmega w p : ℝ) := by
  have hpp := vdc_prime hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> norm_num

private theorem vdc_merge3 (s : Finset ℕ) (f1 f2 f3 : ℕ → ℝ) :
    (∏ p ∈ s, f1 p) * (∏ p ∈ s, f2 p) * (∏ p ∈ s, f3 p)
      = ∏ p ∈ s, (f1 p * f2 p * f3 p) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]


private theorem vdc_weight_factor {w q : ℕ} {z : ℝ} {u1 u2 : Finset ℕ}
    (hu1 : u1 ⊆ (envelopingPrimeProduct w z).primeFactors)
    (hu2 : u2 ⊆ (envelopingPrimeProduct w z).primeFactors)
    (hq : q ∣ envelopingPrimeProduct w z) :
    (if q ∣ Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) then
        (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
            (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
          envelopingDensity w (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) / q)
      else 0)
      / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p))
      = ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
          ((if p ∈ u1 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
            * (if p ∈ u2 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
            * (if p ∈ u1 ∨ p ∈ u2 then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
               else (if p ∣ q then 0 else 1))) := by
  have hp1 : ∀ p ∈ u1, p.Prime := fun p hp => vdc_prime (hu1 hp)
  have hp2 : ∀ p ∈ u2, p.Prime := fun p hp => vdc_prime (hu2 hp)
  have hup : u1 ∪ u2 ⊆ (envelopingPrimeProduct w z).primeFactors :=
    Finset.union_subset hu1 hu2
  have hg1 : envelopingDensity w (∏ p ∈ u1, p) ≠ 0 := by
    rw [vdc_g_E hp1]
    refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
    have hpos := vdc_omega_pos (hu1 hp)
    have : (0 : ℝ) < p := by exact_mod_cast (hp1 p hp).pos
    positivity
  have hg2 : envelopingDensity w (∏ p ∈ u2, p) ≠ 0 := by
    rw [vdc_g_E hp2]
    refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
    have hpos := vdc_omega_pos (hu2 hp)
    have : (0 : ℝ) < p := by exact_mod_cast (hp2 p hp).pos
    positivity
  rw [vdc_lcm_E u1 u2 hp1 hp2]
  have hnum : (if q ∣ ∏ p ∈ u1 ∪ u2, p then
        (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
            (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
          envelopingDensity w ((∏ p ∈ u1 ∪ u2, p) / q)
      else 0)
      = (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
          (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
        (if q ∣ ∏ p ∈ u1 ∪ u2, p then
          envelopingDensity w ((∏ p ∈ u1 ∪ u2, p) / q) else 0) := by
    by_cases h : q ∣ ∏ p ∈ u1 ∪ u2, p <;> simp [h]
  rw [hnum, vdc_W_E hup hq]
  have hkey : ((ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
        (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
        ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
          (if p ∈ u1 ∪ u2 then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
           else (if p ∣ q then 0 else 1)))
      / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p))
      = ((ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) / envelopingDensity w (∏ p ∈ u1, p)) *
          ((ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) / envelopingDensity w (∏ p ∈ u2, p)) *
        ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
          (if p ∈ u1 ∪ u2 then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
           else (if p ∣ q then 0 else 1)) := by
    rw [div_eq_iff (mul_ne_zero hg1 hg2)]
    field_simp
  rw [hkey]
  rw [vdc_mu_div_g u1 hp1]
  rw [vdc_mu_div_g u2 hp2]
  rw [vdc_prod_ite_mem_single hu1]
  rw [vdc_prod_ite_mem_single hu2]
  simp only [Finset.mem_union]
  rw [vdc_merge3]


private theorem vdc_expand {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d1 d2 : ℕ}
    (hd1 : d1 ∈ (envelopingPrimeProduct w z).divisors)
    (hd2 : d2 ∈ (envelopingPrimeProduct w z).divisors) :
    (if q ∣ Nat.lcm d1 d2 then
        (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
          ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
          envelopingDensity w (Nat.lcm d1 d2 / q)
      else 0)
    = ∑ e1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) *
        ((if q ∣ Nat.lcm d1 d2 then
            (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
              envelopingDensity w (Nat.lcm d1 d2 / q) else 0) /
          (envelopingDensity w d1 * envelopingDensity w d2)) := by
  have hgs1 : envelopingDensity w d1 ≠ 0 := sel_g_ne w z (Nat.dvd_of_mem_divisors hd1)
  have hgs2 : envelopingDensity w d2 ≠ 0 := sel_g_ne w z (Nat.dvd_of_mem_divisors hd2)
  set c : ℝ := ((if q ∣ Nat.lcm d1 d2 then
      (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
        envelopingDensity w (Nat.lcm d1 d2 / q) else 0) /
    (envelopingDensity w d1 * envelopingDensity w d2)) with hc
  set S1 : ℝ := ∑ e ∈ (envelopingPrimeProduct w z).divisors,
    (if d1 ∣ e then (if (e : ℝ) ≤ z then envelopingH w e else 0) else 0) with hS1
  set S2 : ℝ := ∑ e ∈ (envelopingPrimeProduct w z).divisors,
    (if d2 ∣ e then (if (e : ℝ) ≤ z then envelopingH w e else 0) else 0) with hS2
  have key : ∀ d : ℕ, d ∈ (envelopingPrimeProduct w z).divisors →
      envelopingG w d z =
        (∑ e ∈ (envelopingPrimeProduct w z).divisors,
          (if d ∣ e then (if (e : ℝ) ≤ z then envelopingH w e else 0) else 0)) /
          envelopingDensity w d := by
    intro d hd
    rw [eq_div_iff (sel_g_ne w z (Nat.dvd_of_mem_divisors hd)), mul_comm]
    refine (sel_gG w hw z hz hd).trans ?_
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : d ∣ e <;> by_cases h2 : (e : ℝ) ≤ z <;> simp [h, h2]
  rw [key d1 hd1, key d2 hd2]
  -- the right hand side collapses to `S1 * S2 * c`
  have hA : ∀ e1 ∈ (envelopingPrimeProduct w z).divisors,
      (∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c)
      = (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        ((∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
          (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0)) * c) := by
    intro e1 he1
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e2 he2
    ring
  have hstep1 : (∑ e1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c)
      = (∑ e1 ∈ (envelopingPrimeProduct w z).divisors,
          (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0)) *
        (∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
          (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro e1 _
    apply Finset.sum_congr rfl
    intro e2 _
    ring
  have hstep2 : (∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c)
      = (∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0)) * c :=
    (Finset.sum_mul _ _ _).symm
  rw [hstep1, hstep2, ← hS1, ← hS2]
  by_cases hC : q ∣ Nat.lcm d1 d2
  · rw [if_pos hC, hc]
    simp only [hC, if_pos]
    field_simp
    try ring
  · rw [if_neg hC, hc]
    simp only [hC, if_neg, not_false_eq_true, zero_div, mul_zero, and_self, and_true]


private theorem vdc_assemble {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z)
    (hq : q ∣ envelopingPrimeProduct w z) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
            ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0))
    = ∑ e1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ e2 ∈ (envelopingPrimeProduct w z).divisors,
        (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) *
          (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) *
          (∑ d1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun d => d ∣ e1),
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors.filter (fun d => d ∣ e2),
            (if q ∣ Nat.lcm d1 d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0) / (envelopingDensity w d1 * envelopingDensity w d2)) := by
  set D := (envelopingPrimeProduct w z).divisors with hD
  -- abbreviation for the local coefficient
  set c : ℕ → ℕ → ℝ := fun d1 d2 =>
    (if q ∣ Nat.lcm d1 d2 then
      (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
        envelopingDensity w (Nat.lcm d1 d2 / q)
    else 0) / (envelopingDensity w d1 * envelopingDensity w d2) with hc
  -- step 1: expand each summand
  have hstep1 : ∀ d1 ∈ D, ∀ d2 ∈ D,
      (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
            ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0)
      = ∑ e1 ∈ D, ∑ e2 ∈ D,
          (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
          (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) *
          c d1 d2 := fun d1 hd1 d2 hd2 => vdc_expand hw hz hd1 hd2
  rw [Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => hstep1 d1 hd1 d2 hd2))]
  -- step 2: permute the four sums
  have hperm : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e1 ∈ D, ∑ e2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2)
      = ∑ e1 ∈ D, ∑ e2 ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2 := by
    have h1 : ∀ d1, (∑ d2 ∈ D, ∑ e1 ∈ D, ∑ e2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2)
        = ∑ e1 ∈ D, ∑ d2 ∈ D, ∑ e2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2 := by
      intro d1; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun d1 _ => h1 d1), Finset.sum_comm]
    have h3 : ∀ e1, (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2)
        = ∑ d1 ∈ D, ∑ e2 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2 := by
      intro e1; apply Finset.sum_congr rfl; intro d1 _; rw [Finset.sum_comm]
    simp only [h3]
    have h5 : ∀ e1, (∑ d1 ∈ D, ∑ e2 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2)
        = ∑ e2 ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
        (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2 := by
      intro e1; rw [Finset.sum_comm]
    simp only [h5]
  rw [hperm]
  -- step 3: factor the constants out of the inner sums
  apply Finset.sum_congr rfl
  intro e1 he1
  apply Finset.sum_congr rfl
  intro e2 he2
  have hin : (∑ d1 ∈ D.filter (fun d => d ∣ e1), ∑ d2 ∈ D.filter (fun d => d ∣ e2), c d1 d2)
      = ∑ d1 ∈ D, (if d1 ∣ e1 then (∑ d2 ∈ D, (if d2 ∣ e2 then c d1 d2 else 0)) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d1 _
    by_cases h1 : d1 ∣ e1
    · rw [if_pos h1, if_pos h1, Finset.sum_filter]
    · rw [if_neg h1, if_neg h1]
  have hR : (∑ d1 ∈ D.filter (fun d => d ∣ e1), ∑ d2 ∈ D.filter (fun d => d ∣ e2),
        (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) *
          (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) * c d1 d2)
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          (if d1 ∣ e1 then (if (e1 : ℝ) ≤ z then envelopingH w e1 else 0) else 0) *
          (if d2 ∣ e2 then (if (e2 : ℝ) ≤ z then envelopingH w e2 else 0) else 0) * c d1 d2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_filter]
    by_cases h1 : d1 ∣ e1
    · simp only [if_pos h1]
      apply Finset.sum_congr rfl
      intro d2 _
      by_cases h2 : d2 ∣ e2 <;> simp [h2] <;> ring
    · simp only [if_neg h1]
      simp
  rw [← hR]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]


private theorem vdc_sum_indicator {s t : Finset ℕ} (ht : t ⊆ s) (G : Finset ℕ → ℝ) :
    (∑ u ∈ s.powerset, (if u ⊆ t then G u else 0)) = ∑ u ∈ t.powerset, G u := by
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.Subset.trans h ht, h⟩⟩

private theorem vdc_filter_divisors {P' e : ℕ} (he : e ∣ P') (hP : P' ≠ 0) :
    P'.divisors.filter (fun d => d ∣ e) = e.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdP, -⟩, hde⟩
    refine ⟨hde, fun h => hP ?_⟩
    rw [h] at he
    exact Nat.eq_zero_of_zero_dvd he
  · rintro ⟨hde, -⟩
    exact ⟨⟨hde.trans he, hP⟩, hde⟩

private theorem vdc_ind_prod {s t1 t2 u1 u2 : Finset ℕ} (hu1 : u1 ⊆ s) (hu2 : u2 ⊆ s)
    (ht1 : t1 ⊆ s) (ht2 : t2 ⊆ s) (φ : ℕ → Bool → Bool → ℝ) :
    (if u1 ⊆ t1 ∧ u2 ⊆ t2 then ∏ p ∈ s, φ p (p ∈ u1) (p ∈ u2) else 0)
      = ∏ p ∈ s, (if (p ∈ u1 → p ∈ t1) ∧ (p ∈ u2 → p ∈ t2) then φ p (p ∈ u1) (p ∈ u2) else 0) := by
  by_cases H : u1 ⊆ t1 ∧ u2 ⊆ t2
  · rw [if_pos H]
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_pos ⟨fun h => H.1 h, fun h => H.2 h⟩]
  · rw [if_neg H]
    have hex : ∃ p ∈ s, ¬ ((p ∈ u1 → p ∈ t1) ∧ (p ∈ u2 → p ∈ t2)) := by
      by_contra hc
      push_neg at hc
      exact H ⟨fun x hx => (hc x (hu1 hx)).1 hx, fun x hx => (hc x (hu2 hx)).2 hx⟩
    obtain ⟨p, hp, hnp⟩ := hex
    exact (Finset.prod_eq_zero hp (if_neg hnp)).symm

private theorem vdc_local {w q : ℕ} {p : ℕ} {t1 t2 : Finset ℕ}
    (ha : (envelopingOmega w p : ℝ) / p ≠ 0) :
    (if (p ∈ t1 ∧ p ∈ t2) then
        (-(1 : ℝ) / ((envelopingOmega w p : ℝ) / p)) * (-(1 : ℝ) / ((envelopingOmega w p : ℝ) / p)) *
          (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) else 0)
      + (if p ∈ t1 then
          (-(1 : ℝ) / ((envelopingOmega w p : ℝ) / p)) * 1 *
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) else 0)
      + (if p ∈ t2 then
          1 * (-(1 : ℝ) / ((envelopingOmega w p : ℝ) / p)) *
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) else 0)
      + (1 * 1 * (if p ∣ q then (0 : ℝ) else 1))
      = ((if p ∈ t1 ∧ p ∈ t2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ t1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ t2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1)) := by
  by_cases h1 : p ∈ t1 <;> by_cases h2 : p ∈ t2 <;> by_cases h3 : p ∣ q <;>
    simp only [h1, h2, h3, if_true, if_false, and_self, and_false] <;>
    field_simp <;> ring


private theorem vdc_H_prime {w : ℕ} {z : ℝ} {p : ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    envelopingH w p = ((envelopingOmega w p : ℝ) / p) / (1 - (envelopingOmega w p : ℝ) / p) := by
  have hpp := vdc_prime hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hlep : envelopingOmega w p ≤ p := by
    have : (6 : ℕ) ≤ p := by omega
    omega
  unfold envelopingH
  rw [if_pos hpp.squarefree, hpp.primeFactors, Finset.prod_singleton, Nat.cast_sub hlep]
  have h2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hlt : ((envelopingOmega w p : ℝ)) < p := by linarith
  have hpos : (0:ℝ) < 1 - (envelopingOmega w p : ℝ) / p := by
    rw [sub_pos, div_lt_one hp0]
    linarith
  have hpne : (p : ℝ) ≠ 0 := by linarith
  field_simp
  try ring

private theorem vdc_abs_off {w q : ℕ} {z : ℝ} {p : ℕ} {t1 t2 : Finset ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) (hpq : ¬ p ∣ q) :
    (if p ∈ t1 then envelopingH w p else 1) * (if p ∈ t2 then envelopingH w p else 1) *
      |((if p ∈ t1 ∧ p ∈ t2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ t1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ t2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|
      = (if p ∈ t1 ∧ p ∈ t2 then envelopingH w p
          else if p ∈ t1 ∨ p ∈ t2 then 0 else 1) := by
  have hH := vdc_H_prime hw hp
  have hwp : w < p := efs_prime_gt (vdc_prime hp) (Nat.dvd_of_mem_primeFactors hp)
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have ha1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by exact_mod_cast hom1
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have h6 : (6 : ℝ) ≤ p := by
    have : (6 : ℕ) ≤ p := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  set a : ℝ := (envelopingOmega w p : ℝ) / p with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have halt : a < 1 := by
    rw [ha, div_lt_one hp0]; linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  by_cases h1 : p ∈ t1
  · by_cases h2 : p ∈ t2
    · simp only [h1, h2, if_true, and_self, or_self, hpq, if_false, or_true, true_or]
      have hv : a / a ^ 2 + -(a / a) + -(a / a) + 1 = 1 / a - 1 := by
        field_simp
        ring
      have hpos : (0 : ℝ) < 1 / a - 1 := by
        have h2' : 1 < 1 / a := by rw [one_lt_div ha0]; linarith
        linarith
      rw [hv, abs_of_pos hpos, hH, ha]
      field_simp
      try ring
    · simp only [h1, h2, if_true, if_false, and_false, or_false, false_or, hpq, and_true]
      have hz : (0 : ℝ) + -(a / a) + 0 + 1 = 0 := by
        field_simp
        try ring
      rw [hz, abs_zero]
      ring
  · by_cases h2 : p ∈ t2
    · simp only [h1, h2, if_true, if_false, and_false, or_false, false_or, hpq, and_true]
      have hz : (0 : ℝ) + 0 + -(a / a) + 1 = 0 := by
        field_simp
        try ring
      rw [hz, abs_zero]
      ring
    · simp only [h1, h2, if_false, and_false, or_self, or_false, false_or, hpq]
      norm_num


private theorem vdc_abs_qs {w q : ℕ} {z : ℝ} {p : ℕ} {t1 t2 : Finset ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) (hpq : p ∣ q) :
    (if p ∈ t1 then envelopingH w p else 1) * (if p ∈ t2 then envelopingH w p else 1) *
      |((if p ∈ t1 ∧ p ∈ t2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ t1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ t2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|
      = (if p ∈ t1 ∧ p ∈ t2 then
          (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else if p ∈ t1 ∨ p ∈ t2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
  have hH := vdc_H_prime hw hp
  have hwp : w < p := efs_prime_gt (vdc_prime hp) (Nat.dvd_of_mem_primeFactors hp)
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have ha1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by exact_mod_cast hom1
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have h6 : (6 : ℝ) ≤ p := by
    have : (6 : ℕ) ≤ p := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  set a : ℝ := (envelopingOmega w p : ℝ) / p with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have halt : a < 1 / 2 := by
    rw [ha, div_lt_iff₀ hp0]
    nlinarith
  have hane : a ≠ 0 := ne_of_gt ha0
  by_cases h1 : p ∈ t1
  · by_cases h2 : p ∈ t2
    · simp only [h1, h2, if_true, and_self, or_self, hpq, if_false, or_true, true_or]
      have hv : 1 / a ^ 2 + -(1 / a) + -(1 / a) + 0 = (1 - 2 * a) / a ^ 2 := by
        field_simp
        ring
      have hnn : (0 : ℝ) ≤ (1 - 2 * a) / a ^ 2 := by
        apply div_nonneg _ (by positivity)
        linarith
      rw [hv, abs_of_nonneg hnn, hH, ha]
      field_simp
      try ring
    · simp only [h1, h2, if_true, if_false, and_false, or_false, false_or, hpq, and_true]
      have hv : (0 : ℝ) + -(1 / a) + 0 + 0 = -(1 / a) := by ring
      rw [hv, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / a), hH, ha]
      field_simp
      try ring
  · by_cases h2 : p ∈ t2
    · simp only [h1, h2, if_true, if_false, and_false, or_false, false_or, hpq, and_true]
      have hv : (0 : ℝ) + 0 + -(1 / a) + 0 = -(1 / a) := by ring
      rw [hv, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / a), hH, ha]
      field_simp
      try ring
    · simp only [h1, h2, if_false, and_false, or_self, or_false, false_or, hpq, reduceIte]
      norm_num

private theorem vdc_psi_factor {w q : ℕ} (hw : 5 ≤ w) {z : ℝ}
    (hq : q ∣ envelopingPrimeProduct w z) {e1 e2 : ℕ}
    (he1 : e1 ∈ (envelopingPrimeProduct w z).divisors)
    (he2 : e2 ∈ (envelopingPrimeProduct w z).divisors) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors.filter (fun d => d ∣ e1),
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors.filter (fun d => d ∣ e2),
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0) / (envelopingDensity w d1 * envelopingDensity w d2))
    = ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
        ((if p ∈ e1.primeFactors ∧ p ∈ e2.primeFactors then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ e1.primeFactors then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ e2.primeFactors then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1)) := by

  set s : Finset ℕ := (envelopingPrimeProduct w z).primeFactors with hs
  set P' : ℕ := envelopingPrimeProduct w z with hP'
  have hP0 : P' ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hsqP : Squarefree P' := vdc_P_sqfree hw z
  have ht1 : e1.primeFactors ⊆ s := by
    rw [hs]; exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he1) hP0
  have ht2 : e2.primeFactors ⊆ s := by
    rw [hs]; exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he2) hP0
  have he1P : e1 ∣ P' := Nat.dvd_of_mem_divisors he1
  have he2P : e2 ∣ P' := Nat.dvd_of_mem_divisors he2
  have hp1 : ∀ p ∈ e1.primeFactors, p.Prime := fun p hp => vdc_prime (ht1 hp)
  have hp2 : ∀ p ∈ e2.primeFactors, p.Prime := fun p hp => vdc_prime (ht2 hp)
  have hsq1 : Squarefree e1 := hsqP.squarefree_of_dvd he1P
  have hsq2 : Squarefree e2 := hsqP.squarefree_of_dvd he2P
  have hA : ∀ p ∈ s, (envelopingOmega w p : ℝ) / p ≠ 0 := by
    intro p hp
    have h := vdc_omega_pos (hs ▸ hp)
    have hp' : (0:ℝ) < p := by exact_mod_cast (vdc_prime (hs ▸ hp)).pos
    positivity
  -- (A) the filtered divisor sums become subset sums over the prime factors
  have stepA : (∑ d1 ∈ P'.divisors.filter (fun d => d ∣ e1),
        ∑ d2 ∈ P'.divisors.filter (fun d => d ∣ e2),
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0) / (envelopingDensity w d1 * envelopingDensity w d2))
      = ∑ u1 ∈ e1.primeFactors.powerset, ∑ u2 ∈ e2.primeFactors.powerset,
        (if q ∣ Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) then
          (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
              (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
            envelopingDensity w (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) / q)
        else 0) / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p)) := by
    rw [vdc_filter_divisors he1P hP0, vdc_filter_divisors he2P hP0]
    rw [sel_sum_divisors hsq1]
    apply Finset.sum_congr rfl
    intro u1 hu1
    rw [sel_sum_divisors hsq2]
  -- (B) extend the sums to the whole support, with inclusion indicators
  have hB : (∑ u1 ∈ e1.primeFactors.powerset, ∑ u2 ∈ e2.primeFactors.powerset,
        (if q ∣ Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) then
          (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
              (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
            envelopingDensity w (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) / q)
        else 0) / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p)))
      = ∑ u1 ∈ s.powerset, ∑ u2 ∈ s.powerset,
          (if u1 ⊆ e1.primeFactors then
            (if u2 ⊆ e2.primeFactors then
              (if q ∣ Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) then
                (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
                    (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
                  envelopingDensity w (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) / q)
              else 0) / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p))
            else 0) else 0) := by
    rw [← vdc_sum_indicator ht1]
    apply Finset.sum_congr rfl
    intro u1 _
    by_cases h : u1 ⊆ e1.primeFactors
    · simp only [if_pos h]
      exact (vdc_sum_indicator ht2 _).symm
    · simp only [if_neg h]
      simp
  -- (C) each summand is the product of the restricted local factors
  have stepC : (∑ u1 ∈ s.powerset, ∑ u2 ∈ s.powerset,
        (if u1 ⊆ e1.primeFactors then
          (if u2 ⊆ e2.primeFactors then
            (if q ∣ Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) then
              (ArithmeticFunction.moebius (∏ p ∈ u1, p) : ℝ) *
                  (ArithmeticFunction.moebius (∏ p ∈ u2, p) : ℝ) *
                envelopingDensity w (Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) / q)
            else 0) / (envelopingDensity w (∏ p ∈ u1, p) * envelopingDensity w (∏ p ∈ u2, p))
          else 0) else 0))
      = ∑ u1 ∈ s.powerset, ∑ u2 ∈ s.powerset, ∏ p ∈ s,
          (if (p ∈ u1 → p ∈ e1.primeFactors) ∧ (p ∈ u2 → p ∈ e2.primeFactors) then
            (if p ∈ u1 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
              * (if p ∈ u2 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
              * (if p ∈ u1 ∨ p ∈ u2 then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
                 else (if p ∣ q then (0 : ℝ) else 1))
          else 0) := by
    apply Finset.sum_congr rfl
    intro u1 hu1
    apply Finset.sum_congr rfl
    intro u2 hu2
    have hu1s : u1 ⊆ s := Finset.mem_powerset.mp hu1
    have hu2s : u2 ⊆ s := Finset.mem_powerset.mp hu2
    have hW := vdc_weight_factor hu1s hu2s hq
    by_cases h1 : u1 ⊆ e1.primeFactors
    · by_cases h2 : u2 ⊆ e2.primeFactors
      · simp only [if_pos h1, if_pos h2]
        rw [hW, hs]
        apply Finset.prod_congr rfl
        intro p _
        rw [if_pos (show (p ∈ u1 → p ∈ e1.primeFactors) ∧ (p ∈ u2 → p ∈ e2.primeFactors)
          from ⟨fun hp => h1 hp, fun hp => h2 hp⟩)]
      · simp only [if_pos h1, if_neg h2]
        obtain ⟨p0, hp0u2, hp0t2⟩ := Finset.not_subset.mp h2
        refine (Finset.prod_eq_zero (hu2s hp0u2) ?_).symm
        rw [if_neg]
        intro hh
        exact hp0t2 (hh.2 hp0u2)
    · simp only [if_neg h1]
      obtain ⟨p0, hp0u1, hp0t1⟩ := Finset.not_subset.mp h1
      refine (Finset.prod_eq_zero (hu1s hp0u1) ?_).symm
      rw [if_neg]
      intro hh
      exact hp0t1 (hh.1 hp0u1)
  rw [stepA, hB, stepC]
  -- (D) convert the local factors to `decide` form and read off the product of local sums
  have hconv : ∀ u1 u2 : Finset ℕ,
      (∏ p ∈ s,
        (if (p ∈ u1 → p ∈ e1.primeFactors) ∧ (p ∈ u2 → p ∈ e2.primeFactors) then
          (if p ∈ u1 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
            * (if p ∈ u2 then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
            * (if p ∈ u1 ∨ p ∈ u2 then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
               else (if p ∣ q then (0 : ℝ) else 1))
        else 0))
      = ∏ p ∈ s,
        (fun p i j =>
          if (i = true → p ∈ e1.primeFactors) ∧ (j = true → p ∈ e2.primeFactors) then
            (if i then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
              * (if j then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
              * (if i ∨ j then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
                 else (if p ∣ q then (0 : ℝ) else 1))
          else 0) p (decide (p ∈ u1)) (decide (p ∈ u2)) := by
    intro u1 u2
    apply Finset.prod_congr rfl
    intro p _
    simp
  simp only [hconv]
  rw [← vdc_pair_prod s (fun p i j =>
    if (i = true → p ∈ e1.primeFactors) ∧ (j = true → p ∈ e2.primeFactors) then
      (if i then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
        * (if j then -(1 : ℝ) / ((envelopingOmega w p : ℝ) / p) else 1)
        * (if i ∨ j then (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p)
           else (if p ∣ q then (0 : ℝ) else 1))
    else 0)]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [reduceIte, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, or_self,
    and_self, true_implies, false_implies, and_true, true_and, and_false, false_and, or_true,
    true_or, decide_true, reduceCtorEq]
  exact vdc_local (q := q) (p := p) (t1 := e1.primeFactors) (t2 := e2.primeFactors) (hA p hp)

private theorem vdc_mass {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    (∑ n ∈ (envelopingPrimeProduct w z).primeFactors.powerset,
        (if ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ n, p) else 0))
      ≤ envelopingG w 1 z := by
  rw [← sel_sum_divisors (vdc_P_sqfree hw z) (fun e => if (e : ℝ) ≤ z then envelopingH w e else 0),
    sel_G1 w hw z hz]

private theorem vdc_H_le_one {w : ℕ} {z : ℝ} {p : ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : envelopingH w p ≤ 1 := by
  rw [vdc_H_prime hw hp]
  have hpp := vdc_prime hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  have h5 : 5 < p := by omega
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have ha1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by exact_mod_cast hom1
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hapos : (0 : ℝ) < (envelopingOmega w p : ℝ) / p := by positivity
  have hlt : (envelopingOmega w p : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp0]; nlinarith
  rw [div_le_one (by linarith)]
  linarith


private theorem vdc_off_prod {w : ℕ} {s off qs n1 n2 : Finset ℕ}
    (hu : off ∪ qs = s) (hd : Disjoint off qs) (hn1 : n1 ⊆ off) (hn2 : n2 ⊆ off) :
    ∏ p ∈ s \ qs, (if p ∈ n1 ∧ p ∈ n2 then envelopingH w p
        else if p ∈ n1 ∨ p ∈ n2 then (0 : ℝ) else 1)
      = (if n1 = n2 then ∏ p ∈ n1, envelopingH w p else 0) := by
  have hso : s \ qs = off := by
    rw [← hu, Finset.union_sdiff_cancel_right hd]
  rw [hso]
  by_cases h : n1 = n2
  · rw [if_pos h, h]
    have hsimp : ∀ p, (if p ∈ n2 ∧ p ∈ n2 then envelopingH w p
        else if p ∈ n2 ∨ p ∈ n2 then (0:ℝ) else 1)
        = (if p ∈ n2 then envelopingH w p else 1) := by
      intro p
      by_cases h1 : p ∈ n2 <;> simp [h1]
    simp only [hsimp]
    rw [← vdc_prod_ite_mem_single hn2]
  · rw [if_neg h]
    have hex : ∃ p, (p ∈ n1 ∧ p ∉ n2) ∨ (p ∈ n2 ∧ p ∉ n1) := by
      by_cases hs1 : n1 ⊆ n2
      · have hs2 : ¬ n2 ⊆ n1 := fun h2 => h (Finset.Subset.antisymm hs1 h2)
        obtain ⟨p, hp2, hp1⟩ := Finset.not_subset.mp hs2
        exact ⟨p, Or.inr ⟨hp2, hp1⟩⟩
      · obtain ⟨p, hp1, hp2⟩ := Finset.not_subset.mp hs1
        exact ⟨p, Or.inl ⟨hp1, hp2⟩⟩
    obtain ⟨p, hp⟩ := hex
    refine Finset.prod_eq_zero (i := p) ?_ ?_
    · rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hn1 h1
      · exact hn2 h1
    · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]


private theorem vdc_qs_arith {w : ℕ} {z : ℝ} {p : ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    2 / (1 - (envelopingOmega w p : ℝ) / p)
      + (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
      ≤ 4 := by
  have hpp := vdc_prime hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  have h5 : 5 < p := by omega
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have ha1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by exact_mod_cast hom1
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hlt : (envelopingOmega w p : ℝ) / p ≤ 1 / 3 := by
    rw [div_le_iff₀ hp0]; linarith
  set a := (envelopingOmega w p : ℝ) / p with ha
  have h1a : 0 < 1 - a := by linarith
  have hane : (1 - a) ≠ 0 := ne_of_gt h1a
  have key : 2 / (1 - a) + (1 - 2 * a) / (1 - a) ^ 2
      = (2 * (1 - a) + (1 - 2 * a)) / (1 - a) ^ 2 := by
    field_simp
    try ring
  rw [key]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (1 - a) ^ 2)]
  nlinarith [sq_nonneg (1 - 2 * a)]

private theorem vdc_H_nonneg (w d : ℕ) : 0 ≤ envelopingH w d := by
  unfold envelopingH
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => by positivity)
  · exact le_rfl

private theorem vdc_G1_pos {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    0 < envelopingG w 1 z := by
  rw [sel_G1 w hw z hz]
  have hmem : (1 : ℕ) ∈ (envelopingPrimeProduct w z).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, envelopingPrimeProduct_ne_zero w z⟩
  have hle := Finset.single_le_sum
    (f := fun e : ℕ => if (e : ℝ) ≤ z then envelopingH w e else 0)
    (fun i _ => by split_ifs with h <;> [exact vdc_H_nonneg w i; exact le_rfl]) hmem
  have hone : (if ((1 : ℕ) : ℝ) ≤ z then envelopingH w 1 else 0) = 1 := by
    rw [if_pos (by simpa using hz)]
    unfold envelopingH
    simp
  rw [hone] at hle
  linarith

private theorem vdc_rho_mul {w : ℕ} {z : ℝ} {d1 d2 : ℕ} (hG : envelopingG w 1 z ≠ 0) :
    envelopingRho w d1 z * envelopingRho w d2 z =
      (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
        ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) /
          (envelopingG w 1 z) ^ 2 := by
  unfold envelopingRho
  field_simp

private theorem vdc_E_mem {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {u : Finset ℕ}
    (hu : u ⊆ (envelopingPrimeProduct w z).primeFactors) :
    ∏ p ∈ u, p ∈ (envelopingPrimeProduct w z).divisors :=
  Nat.mem_divisors.mpr ⟨vdc_E_dvd hw hu, envelopingPrimeProduct_ne_zero w z⟩

private theorem vdc_E_pf' {w : ℕ} {z : ℝ} {u : Finset ℕ}
    (hu : u ⊆ (envelopingPrimeProduct w z).primeFactors) :
    (∏ p ∈ u, p).primeFactors = u :=
  vdc_E_pf u (fun p hp => vdc_prime (hu hp))

private theorem vdc_A_off {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} {p : ℕ}
    {t1 t2 n1 n2 : Finset ℕ} (hp : p ∈ (envelopingPrimeProduct w z).primeFactors)
    (hpq : ¬ p ∣ q) (hn1 : n1 ⊆ t1) (hn2 : n2 ⊆ t2)
    (hq1 : ∀ x ∈ t1, x ∉ n1 → x ∣ q) (hq2 : ∀ x ∈ t2, x ∉ n2 → x ∣ q) :
    (if p ∈ t1 then envelopingH w p else 1) * (if p ∈ t2 then envelopingH w p else 1) *
      |((if p ∈ t1 ∧ p ∈ t2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ t1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ t2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|
      = (if p ∈ n1 ∧ p ∈ n2 then envelopingH w p
          else if p ∈ n1 ∨ p ∈ n2 then 0 else 1) := by
  rw [vdc_abs_off (w := w) (q := q) (z := z) (p := p) (t1 := t1) (t2 := t2) hw hp hpq]
  have e1 : (p ∈ t1) ↔ (p ∈ n1) :=
    ⟨fun h => by
        by_contra h'
        exact hpq (hq1 p h h'),
      fun h => hn1 h⟩
  have e2 : (p ∈ t2) ↔ (p ∈ n2) :=
    ⟨fun h => by
        by_contra h'
        exact hpq (hq2 p h h'),
      fun h => hn2 h⟩
  simp only [e1, e2]

private theorem vdc_A_qs {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} {p : ℕ}
    {t1 t2 a1 a2 : Finset ℕ} (hp : p ∈ (envelopingPrimeProduct w z).primeFactors)
    (hpq : p ∣ q) (ha1 : a1 ⊆ t1) (ha2 : a2 ⊆ t2)
    (ho1 : ∀ x ∈ t1, x ∉ a1 → ¬ x ∣ q) (ho2 : ∀ x ∈ t2, x ∉ a2 → ¬ x ∣ q) :
    (if p ∈ t1 then envelopingH w p else 1) * (if p ∈ t2 then envelopingH w p else 1) *
      |((if p ∈ t1 ∧ p ∈ t2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ t1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ t2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|
      = (if p ∈ a1 ∧ p ∈ a2 then
          (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
  rw [vdc_abs_qs (w := w) (q := q) (z := z) (p := p) (t1 := t1) (t2 := t2) hw hp hpq]
  have e1 : (p ∈ t1) ↔ (p ∈ a1) :=
    ⟨fun h => by
        by_contra h'
        exact ho1 p h h' hpq,
      fun h => ha1 h⟩
  have e2 : (p ∈ t2) ↔ (p ∈ a2) :=
    ⟨fun h => by
        by_contra h'
        exact ho2 p h h' hpq,
      fun h => ha2 h⟩
  simp only [e1, e2]

private theorem vdc_prod_sdiff_split {s qs : Finset ℕ} (h : qs ⊆ s) (f : ℕ → ℝ) :
    (∏ p ∈ s, f p) = (∏ p ∈ s \ qs, f p) * ∏ p ∈ qs, f p :=
  (Finset.prod_sdiff h).symm

private theorem vdc_subset_form {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z)
    (hq : q ∣ envelopingPrimeProduct w z) :
    (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
            ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0)) =
    ∑ u1 ∈ (envelopingPrimeProduct w z).primeFactors.powerset,
      ∑ u2 ∈ (envelopingPrimeProduct w z).primeFactors.powerset,
        (if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u1, p) else 0) *
          (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u2, p) else 0) *
          ∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
            ((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1)) := by
  rw [vdc_assemble hw hz hq]
  rw [sel_sum_divisors (vdc_P_sqfree hw z)]
  apply Finset.sum_congr rfl
  intro u1 hu1
  rw [sel_sum_divisors (vdc_P_sqfree hw z)]
  apply Finset.sum_congr rfl
  intro u2 hu2
  have hu1s : u1 ⊆ (envelopingPrimeProduct w z).primeFactors := Finset.mem_powerset.mp hu1
  have hu2s : u2 ⊆ (envelopingPrimeProduct w z).primeFactors := Finset.mem_powerset.mp hu2
  rw [vdc_psi_factor (w := w) (q := q) hw hq (vdc_E_mem hw hu1s) (vdc_E_mem hw hu2s),
    vdc_E_pf' hu1s, vdc_E_pf' hu2s]


private theorem vdc_W_eq {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {u : Finset ℕ}
    (hu : u ⊆ (envelopingPrimeProduct w z).primeFactors) :
    (∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u then envelopingH w p else 1)) = envelopingH w (∏ p ∈ u, p) := by
  rw [(vdc_prod_ite_mem_single hu (fun p => envelopingH w p)).symm]
  have h1 : (∏ p ∈ u, envelopingH w p)
      = ∏ p ∈ u, (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [vdc_H_prime hw (hu hp)]
    have hwp : w < p := efs_prime_gt (vdc_prime (hu hp)) (Nat.dvd_of_mem_primeFactors (hu hp))
    have hom1 : 1 ≤ envelopingOmega w p := by
      unfold envelopingOmega
      rw [if_neg (by omega : ¬ p ≤ w)]
      split_ifs <;> omega
    have hom2 : envelopingOmega w p ≤ 2 := by
      unfold envelopingOmega
      rw [if_neg (by omega : ¬ p ≤ w)]
      split_ifs <;> omega
    have hle : envelopingOmega w p ≤ p := by omega
    have hp0 : (0 : ℝ) < p := by
      have : 0 < p := (vdc_prime (hu hp)).pos
      exact_mod_cast this
    rw [Nat.cast_sub hle]
    have h2 : (0 : ℝ) < (p : ℝ) - (envelopingOmega w p : ℝ) := by
      have h2a : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
      have h2b : (6 : ℝ) ≤ p := by
        have : 6 ≤ p := by omega
        exact_mod_cast this
      linarith
    field_simp
  rw [h1, ← vdc_H_E hw hu]

private theorem vdc_H_prod {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {u : Finset ℕ}
    (hu : u ⊆ (envelopingPrimeProduct w z).primeFactors) :
    (∏ p ∈ u, envelopingH w p) = envelopingH w (∏ p ∈ u, p) := by
  rw [vdc_prod_ite_mem_single hu (fun p => envelopingH w p), vdc_W_eq hw hu]

private theorem vdc_qs_nn {w : ℕ} {z : ℝ} {p : ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    0 ≤ 2 / (1 - (envelopingOmega w p : ℝ) / p)
        + (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2 := by
  have hwp : w < p := efs_prime_gt (vdc_prime hp) (Nat.dvd_of_mem_primeFactors hp)
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := (vdc_prime hp).pos
    exact_mod_cast this
  have hp6 : (6 : ℝ) ≤ p := by
    have : 6 ≤ p := by omega
    exact_mod_cast this
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  set a : ℝ := (envelopingOmega w p : ℝ) / p with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have halt : a ≤ 1 / 3 := by
    rw [ha, div_le_iff₀ hp0]
    linarith
  have h1a : 0 < 1 - a := by linarith
  have key : 2 / (1 - a) + (1 - 2 * a) / (1 - a) ^ 2 = (3 - 4 * a) / (1 - a) ^ 2 := by
    field_simp
    ring
  rw [key]
  apply div_nonneg _ (by positivity)
  linarith

private theorem vdc_product_eval {w q : ℕ} (hw : 5 ≤ w) {z : ℝ}
    (hq : q ∣ envelopingPrimeProduct w z) {n1 n2 a1 a2 : Finset ℕ}
    (hn1 : n1 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) (hn2 : n2 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q))
    (ha1 : a1 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) (ha2 : a2 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) :
    (∏ p ∈ (envelopingPrimeProduct w z).primeFactors,
        (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ n2 ∪ a2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ n2 ∪ a2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ n2 ∪ a2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
      = (if n1 = n2 then ∏ p ∈ n1, envelopingH w p else 0) *
        ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q),
          (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
  have hqsS : ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) ⊆ (envelopingPrimeProduct w z).primeFactors := Finset.filter_subset _ _
  have hunion : ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) ∪ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) = (envelopingPrimeProduct w z).primeFactors := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q))
      ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2
  have hSdiff : (envelopingPrimeProduct w z).primeFactors \ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q))
      = ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [vdc_prod_sdiff_split hqsS, hSdiff]
  congr 1
  · apply Eq.trans (b := ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q),
        (if p ∈ n1 ∧ p ∈ n2 then envelopingH w p else if p ∈ n1 ∨ p ∈ n2 then 0 else 1))
    · apply Finset.prod_congr rfl
      intro p hp
      have hpS : p ∈ (envelopingPrimeProduct w z).primeFactors := (Finset.mem_filter.mp hp).1
      have hpq : ¬ p ∣ q := (Finset.mem_filter.mp hp).2
      exact vdc_A_off (z := z) hw hpS hpq Finset.subset_union_left Finset.subset_union_left
        (fun x hx hx' => by
          rcases Finset.mem_union.mp hx with h | h
          · exact absurd h hx'
          · exact (Finset.mem_filter.mp (ha1 h)).2)
        (fun x hx hx' => by
          rcases Finset.mem_union.mp hx with h | h
          · exact absurd h hx'
          · exact (Finset.mem_filter.mp (ha2 h)).2)
    · rw [← hSdiff]
      exact vdc_off_prod (w := w) hunion hdisj hn1 hn2
  · apply Finset.prod_congr rfl
    intro p hp
    have hpS : p ∈ (envelopingPrimeProduct w z).primeFactors := (Finset.mem_filter.mp hp).1
    have hpq : p ∣ q := (Finset.mem_filter.mp hp).2
    exact vdc_A_qs (z := z) hw hpS hpq Finset.subset_union_right Finset.subset_union_right
      (fun x hx hx' => by
        rcases Finset.mem_union.mp hx with h | h
        · exact (Finset.mem_filter.mp (hn1 h)).2
        · exact absurd h hx')
      (fun x hx hx' => by
        rcases Finset.mem_union.mp hx with h | h
        · exact (Finset.mem_filter.mp (hn2 h)).2
        · exact absurd h hx')


private theorem vdc_mass_off {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    (∑ n ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset,
        (if ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n, envelopingH w p else 0))
      ≤ envelopingG w 1 z := by
  have hsub : ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset ⊆ ((envelopingPrimeProduct w z).primeFactors).powerset :=
    Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  have hstep : (∑ n ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset,
        (if ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n, envelopingH w p else 0))
      = ∑ n ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset,
        (if ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ n, p) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnS : n ⊆ (envelopingPrimeProduct w z).primeFactors :=
      Finset.Subset.trans (Finset.mem_powerset.mp hn) (Finset.filter_subset _ _)
    by_cases h : ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z
    · rw [if_pos h, if_pos h, vdc_H_prod hw hnS]
    · rw [if_neg h, if_neg h]
  rw [hstep]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (vdc_mass hw hz)
  intro n hn _
  split_ifs
  · exact vdc_H_nonneg w _
  · exact le_rfl

private theorem vdc_qs_sum_bound {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} {qs : Finset ℕ}
    (hqs : qs ⊆ (envelopingPrimeProduct w z).primeFactors) :
    (∑ a1 ∈ qs.powerset, ∑ a2 ∈ qs.powerset,
      ∏ p ∈ qs, (if p ∈ a1 ∧ p ∈ a2 then
          (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0))
      ≤ 4 ^ qs.card := by
  have hpair := vdc_pair_prod qs (fun p (i : Bool) (j : Bool) =>
    if i then (if j then
      (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
      else 1 / (1 - (envelopingOmega w p : ℝ) / p))
    else (if j then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0))
  have hpair' : (∏ p ∈ qs, ((1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
        + 1 / (1 - (envelopingOmega w p : ℝ) / p)
        + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 0))
      = ∑ a1 ∈ qs.powerset, ∑ a2 ∈ qs.powerset,
      ∏ p ∈ qs, (if p ∈ a1 then (if p ∈ a2 then (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else 1 / (1 - (envelopingOmega w p : ℝ) / p)) else (if p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)) := by
    simpa using hpair
  have hconv : (∑ a1 ∈ qs.powerset, ∑ a2 ∈ qs.powerset,
      ∏ p ∈ qs, (if p ∈ a1 then (if p ∈ a2 then (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else 1 / (1 - (envelopingOmega w p : ℝ) / p)) else (if p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)))
      = ∑ a1 ∈ qs.powerset, ∑ a2 ∈ qs.powerset,
      ∏ p ∈ qs, (if p ∈ a1 ∧ p ∈ a2 then (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
          else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
    apply Finset.sum_congr rfl
    intro a1 _
    apply Finset.sum_congr rfl
    intro a2 _
    apply Finset.prod_congr rfl
    intro p _
    by_cases h1 : p ∈ a1 <;> by_cases h2 : p ∈ a2 <;> simp [h1, h2]
  rw [← hconv, ← hpair', ← Finset.prod_const (s := qs) (b := (4 : ℝ))]
  have hfac : ∀ p : ℕ, ((1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
        + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 0)
      = 2 / (1 - (envelopingOmega w p : ℝ) / p)
        + (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2 := by
    intro p
    ring
  have h0 : ∀ p ∈ qs, 0 ≤ ((1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
        + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 0) := by
    intro p hp
    rw [hfac p]
    exact vdc_qs_nn hw (hqs hp)
  have h1 : ∀ p ∈ qs, ((1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
        + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 1 / (1 - (envelopingOmega w p : ℝ) / p) + 0) ≤ 4 := by
    intro p hp
    rw [hfac p]
    exact vdc_qs_arith (w := w) (z := z) hw (hqs hp)
  apply prod_le_prod₀
  · exact h0
  · exact h1


private theorem vdc_qs_pos {w : ℕ} {z : ℝ} {p : ℕ} (hw : 5 ≤ w)
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    0 ≤ (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
    ∧ 0 ≤ 1 / (1 - (envelopingOmega w p : ℝ) / p) := by
  have hwp : w < p := efs_prime_gt (vdc_prime hp) (Nat.dvd_of_mem_primeFactors hp)
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega
    rw [if_neg (by omega : ¬ p ≤ w)]
    split_ifs <;> omega
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := (vdc_prime hp).pos
    exact_mod_cast this
  have ha2 : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hom2
  have hp6 : (6 : ℝ) ≤ p := by
    have : 6 ≤ p := by omega
    exact_mod_cast this
  set a : ℝ := (envelopingOmega w p : ℝ) / p with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have halt : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ hp0]
    linarith
  constructor
  · apply div_nonneg _ (by positivity)
    linarith
  · apply div_nonneg (by norm_num)
    linarith

private theorem vdc_qs_prod_nn {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} {qs : Finset ℕ}
    (hqs : qs ⊆ (envelopingPrimeProduct w z).primeFactors) (a1 a2 : Finset ℕ) :
    0 ≤ ∏ p ∈ qs, (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
  apply Finset.prod_nonneg
  intro p hp
  by_cases h1 : p ∈ a1 <;> by_cases h2 : p ∈ a2
  · simp only [h1, h2, if_true, and_self]
    exact (vdc_qs_pos hw (hqs hp)).1
  · simp only [h1, h2, if_true, if_false, and_false, or_false]
    exact (vdc_qs_pos hw (hqs hp)).2
  · simp only [h1, h2, if_true, if_false, and_false, or_false]
    exact (vdc_qs_pos hw (hqs hp)).2
  · simp only [h1, h2, if_false, and_false, or_self]
    exact le_rfl

private theorem vdc_core {w q : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z)
    (hq : q ∣ envelopingPrimeProduct w z) :
    |∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
            ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0)| ≤ envelopingG w 1 z * 4 ^ q.primeFactors.card := by
  have hP0 : (envelopingPrimeProduct w z) ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hP0 (Nat.zero_dvd.mp hq)
  have hEmono : ∀ n a : Finset ℕ, n ∪ a ⊆ (envelopingPrimeProduct w z).primeFactors →
      ((∏ p ∈ n, p : ℕ) : ℝ) ≤ ((∏ p ∈ n ∪ a, p : ℕ) : ℝ) := by
    intro n a hna
    have h1 : ∏ p ∈ n, p ≤ ∏ p ∈ n ∪ a, p :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
        (fun x hx _ => (vdc_prime (hna hx)).one_le)
    exact_mod_cast h1
  have hI2 : ∀ t : ℝ, (if t ≤ z then (1 : ℝ) else 0) ≤ 1 := by
    intro t
    split_ifs <;> norm_num
  have hI1 : ∀ n a : Finset ℕ, n ∪ a ⊆ (envelopingPrimeProduct w z).primeFactors →
      (if ((∏ p ∈ n ∪ a, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) ≤
        (if ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) := by
    intro n a hna
    by_cases h : ((∏ p ∈ n, p : ℕ) : ℝ) ≤ z
    · rw [if_pos h]
      split_ifs <;> norm_num
    · rw [if_neg h, if_neg (fun hc => h (le_trans (hEmono n a hna) hc))]
  have hAform : ∀ u : Finset ℕ, u ⊆ (envelopingPrimeProduct w z).primeFactors → (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u, p) else 0) = (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u then envelopingH w p else 1)) := by
    intro u hu
    by_cases h : ((∏ p ∈ u, p : ℕ) : ℝ) ≤ z
    · rw [if_pos h, if_pos h, one_mul, vdc_W_eq hw hu]
    · rw [if_neg h, if_neg h, zero_mul]
  have hAnneg : ∀ u : Finset ℕ, 0 ≤ (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u, p) else 0) := by
    intro u
    split_ifs
    · exact vdc_H_nonneg w _
    · exact le_rfl
  have hTermEq : ∀ u1 : Finset ℕ, u1 ⊆ (envelopingPrimeProduct w z).primeFactors → ∀ u2 : Finset ℕ, u2 ⊆ (envelopingPrimeProduct w z).primeFactors →
      |(if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u1, p) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u2, p) else 0) *
          ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, ((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| = (if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| := by
    intro u1 hu1 u2 hu2
    rw [abs_mul, abs_mul, abs_of_nonneg (hAnneg u1), abs_of_nonneg (hAnneg u2),
      Finset.abs_prod, hAform u1 hu1, hAform u2 hu2]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have hbound : ∀ n1 : Finset ℕ, n1 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q) → ∀ n2 : Finset ℕ, n2 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q) →
      ∀ a1 : Finset ℕ, a1 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q) → ∀ a2 : Finset ℕ, a2 ⊆ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q) →
      (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n2 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ n2 ∪ a2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ n2 ∪ a2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ n2 ∪ a2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|
        ≤ (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by
    intro n1 hn1 n2 hn2 a1 ha1 a2 ha2
    rw [vdc_product_eval (w := w) (q := q) hw (z := z) hq hn1 hn2 ha1 ha2]
    have hQFnn : (0 : ℝ) ≤ ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := vdc_qs_prod_nn (q := q) hw (Finset.filter_subset _ _) a1 a2
    have hPnn : (0 : ℝ) ≤ ∏ p ∈ n1, envelopingH w p :=
      Finset.prod_nonneg (fun p _ => vdc_H_nonneg w p)
    by_cases hnn : n1 = n2
    · subst hnn
      rw [if_pos rfl, if_pos rfl]
      by_cases hEz : ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z
      · rw [if_pos hEz]
        have hIle : (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n1 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        calc (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n1 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) *
              ((∏ p ∈ n1, envelopingH w p) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0))
            = ((if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n1 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0)) *
              ((∏ p ∈ n1, envelopingH w p) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)) := by ring
          _ ≤ 1 * ((∏ p ∈ n1, envelopingH w p) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)) :=
              mul_le_mul_of_nonneg_right hIle (mul_nonneg hPnn hQFnn)
          _ = (∏ p ∈ n1, envelopingH w p) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) := by ring
      · rw [if_neg hEz]
        have h0 : (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) = 0 := by
          rw [if_neg (fun hc => hEz (le_trans (hEmono n1 a1 (Finset.union_subset
            (Finset.Subset.trans hn1 (Finset.filter_subset _ _))
            (Finset.Subset.trans ha1 (Finset.filter_subset _ _)))) hc))]
        rw [h0]
        norm_num
    · rw [if_neg hnn, if_neg hnn]
      norm_num
  have hmain : |∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
      ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
        (if q ∣ Nat.lcm d1 d2 then
          (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
            ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
            envelopingDensity w (Nat.lcm d1 d2 / q)
        else 0)| ≤ ∑ u1 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, |(if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u1, p) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u2, p) else 0) *
          ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, ((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| := by
    rw [vdc_subset_form (q := q) hw hz hq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro u1 _
    exact Finset.abs_sum_le_sum_abs _ _
  refine hmain.trans ?_
  have hstep1 : (∑ u1 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, |(if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u1, p) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then envelopingH w (∏ p ∈ u2, p) else 0) *
          ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, ((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
      = ∑ u1 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| := by
    apply Finset.sum_congr rfl
    intro u1 hu1
    apply Finset.sum_congr rfl
    intro u2 hu2
    exact hTermEq u1 (Finset.mem_powerset.mp hu1) u2 (Finset.mem_powerset.mp hu2)
  rw [hstep1]
  have hunion : ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) ∪ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) = ((envelopingPrimeProduct w z).primeFactors) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  have hsplitA : (∑ u1 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
      = ∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| :=
    vdc_sum_powerset_split (s := (envelopingPrimeProduct w z).primeFactors) (off := (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) (qs := (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) hunion hdisj
      (fun u1 => ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ u1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ u1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ u1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ u1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
  rw [hsplitA]
  have hsplitB : ∀ n1 a1 : Finset ℕ, (∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
      = ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n2 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ n2 ∪ a2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ n2 ∪ a2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ n2 ∪ a2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| := by
    intro n1 a1
    exact vdc_sum_powerset_split (s := (envelopingPrimeProduct w z).primeFactors) (off := (envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)) (qs := (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)) hunion hdisj
      (fun u2 => (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
  have hstep2 : (∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ u2 ∈ ((envelopingPrimeProduct w z).primeFactors).powerset, (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ u2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ u2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ u2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ u2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))|)
      = ∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, (if ((∏ p ∈ n1 ∪ a1, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * (if ((∏ p ∈ n2 ∪ a2, p : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors, (if p ∈ n1 ∪ a1 then envelopingH w p else 1) * (if p ∈ n2 ∪ a2 then envelopingH w p else 1) *
          |((if p ∈ n1 ∪ a1 ∧ p ∈ n2 ∪ a2 then
            (if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
              ((envelopingOmega w p : ℝ) / p) ^ 2 else 0)
          + (if p ∈ n1 ∪ a1 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∈ n2 ∪ a2 then
              -((if p ∣ q then (1 : ℝ) else (envelopingOmega w p : ℝ) / p) /
                ((envelopingOmega w p : ℝ) / p)) else 0)
          + (if p ∣ q then (0 : ℝ) else 1))| := by
    apply Finset.sum_congr rfl
    intro n1 _
    apply Finset.sum_congr rfl
    intro a1 _
    exact hsplitB n1 a1
  rw [hstep2]
  refine le_trans (Finset.sum_le_sum (fun n1 hn1 => Finset.sum_le_sum (fun a1 ha1 =>
      Finset.sum_le_sum (fun n2 hn2 => Finset.sum_le_sum (fun a2 ha2 =>
        hbound n1 (Finset.mem_powerset.mp hn1) n2 (Finset.mem_powerset.mp hn2)
          a1 (Finset.mem_powerset.mp ha1) a2 (Finset.mem_powerset.mp ha2)))))) ?_
  have hfac : (∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset,
        (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0) * ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0))
      = (∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0)) * (∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro n1 _
    apply Finset.sum_congr rfl
    intro a1 _
    rw [Finset.sum_mul_sum]
  rw [hfac]
  have hmass : (∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0)) ≤ envelopingG w 1 z := by
    have hinner : ∀ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset,
        (∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0))
        = (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) := by
      intro n1 hn1
      rw [Finset.sum_ite_eq, if_pos hn1]
    have hstep : (∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, ∑ n2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset, (if n1 = n2 then (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) else 0))
        = ∑ n1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => ¬ p ∣ q)).powerset,
          (if ((∏ p ∈ n1, p : ℕ) : ℝ) ≤ z then ∏ p ∈ n1, envelopingH w p else 0) :=
      Finset.sum_congr rfl (fun n1 hn1 => hinner n1 hn1)
    rw [hstep]
    exact vdc_mass_off (q := q) hw hz
  have hqs : (∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0)) ≤ 4 ^ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).card :=
    vdc_qs_sum_bound (w := w) (q := q) (z := z) hw (Finset.filter_subset _ _)
  have hqsn : (0 : ℝ) ≤ ∑ a1 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∑ a2 ∈ ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).powerset, ∏ p ∈ (envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q), (if p ∈ a1 ∧ p ∈ a2 then
            (1 - 2 * ((envelopingOmega w p : ℝ) / p)) / (1 - (envelopingOmega w p : ℝ) / p) ^ 2
            else if p ∈ a1 ∨ p ∈ a2 then 1 / (1 - (envelopingOmega w p : ℝ) / p) else 0) :=
    Finset.sum_nonneg (fun a1 _ => Finset.sum_nonneg (fun a2 _ =>
      vdc_qs_prod_nn (q := q) hw (Finset.filter_subset _ _) a1 a2))
  have hG1n : (0 : ℝ) ≤ envelopingG w 1 z := (vdc_G1_pos hw hz).le
  refine (mul_le_mul hmass hqs hqsn hG1n).trans (le_of_eq ?_)
  have hqscard : ((envelopingPrimeProduct w z).primeFactors.filter (fun p => p ∣ q)).card = q.primeFactors.card := by
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxq⟩
      exact Nat.mem_primeFactors.mpr ⟨vdc_prime hx, hxq, hq0⟩
    · intro hx
      obtain ⟨hxp, hxq, -⟩ := Nat.mem_primeFactors.mp hx
      exact ⟨Nat.mem_primeFactors.mpr ⟨hxp, hxq.trans hq, hP0⟩, hxq⟩
  rw [hqscard]

private theorem vdecay_quadratic_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z → ∀ q : ℕ,
      q ∣ envelopingPrimeProduct w z →
        |envelopingG w 1 z *
          ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
            ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
              if q ∣ Nat.lcm d1 d2 then
                envelopingRho w d1 z * envelopingRho w d2 z *
                  envelopingDensity w (Nat.lcm d1 d2 / q)
              else 0| ≤ K ^ q.primeFactors.card := by
  refine ⟨4, by norm_num, ?_⟩
  intro w hwBig z hz q hq
  have hwBig5 : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig5.trans hwBig)
  have hG1 : 0 < envelopingG w 1 z := vdc_G1_pos hw5 hz
  have hne : envelopingG w 1 z ≠ 0 := hG1.ne'
  have hsum : (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if q ∣ Nat.lcm d1 d2 then
            envelopingRho w d1 z * envelopingRho w d2 z *
              envelopingDensity w (Nat.lcm d1 d2 / q)
          else 0))
      = (1 / (envelopingG w 1 z) ^ 2) *
        (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
                ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d1 _
    apply Finset.sum_congr rfl
    intro d2 _
    by_cases h : q ∣ Nat.lcm d1 d2
    · rw [if_pos h, if_pos h, vdc_rho_mul hne]
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  rw [hsum]
  have hkey : envelopingG w 1 z * ((1 / (envelopingG w 1 z) ^ 2) *
        (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
                ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0)))
      = (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              (ArithmeticFunction.moebius d1 : ℝ) * envelopingG w d1 z *
                ((ArithmeticFunction.moebius d2 : ℝ) * envelopingG w d2 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0)) / envelopingG w 1 z := by
    field_simp
  rw [hkey, abs_div, abs_of_pos hG1, div_le_iff₀ hG1]
  refine (vdc_core (q := q) hw5 hz hq).trans (le_of_eq ?_)
  ring

private theorem vdecay_density_le (w : ℕ) {q : ℕ} (hq : Squarefree q) :
    envelopingDensity w q ≤ (2 : ℝ) ^ q.primeFactors.card / q := by
  unfold envelopingDensity
  have h1 : ∏ p ∈ q.primeFactors, (envelopingOmega w p : ℝ) / p ≤
      ∏ p ∈ q.primeFactors, (2 : ℝ) / p := by
    apply prod_le_prod₀
    · intro p _; positivity
    · intro p _
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold envelopingOmega
      split_ifs <;> norm_num
  refine h1.trans (le_of_eq ?_)
  rw [prod_div_distrib, prod_const]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

private theorem vdecay_omega_pow_le {K : ℝ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      K ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
  set X := K ^ (1 / ε) with hX
  set T := ⌈X⌉₊ with hT
  refine ⟨K ^ T, by positivity, ?_⟩
  intro q hq
  set S := q.primeFactors.filter (fun p : ℕ => (p : ℝ) < X) with hS
  set L := q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < X) with hL
  have hcard : q.primeFactors.card = S.card + L.card :=
    (card_filter_add_card_filter_not _).symm
  have hSc : S.card ≤ T := by
    calc S.card ≤ (range T).card := by
          apply card_le_card
          intro p hp
          rw [mem_filter] at hp
          rw [mem_range]
          have : (p : ℝ) < T := lt_of_lt_of_le hp.2 (Nat.le_ceil X)
          exact_mod_cast this
      _ = T := card_range T
  have hS' : K ^ S.card ≤ K ^ T := pow_le_pow_right₀ hK hSc
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hKX : X ^ ε = K := by
    rw [hX, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
  have hL' : K ^ L.card ≤ (q : ℝ) ^ ε := by
    calc K ^ L.card = ∏ p ∈ L, K := by rw [prod_const]
      _ ≤ ∏ p ∈ L, (p : ℝ) ^ ε := by
          apply prod_le_prod₀
          · intro p _; linarith
          · intro p hp
            rw [mem_filter] at hp
            rw [← hKX]
            exact Real.rpow_le_rpow hX0 (not_lt.mp hp.2) hε.le
      _ = (∏ p ∈ L, (p : ℝ)) ^ ε := by
          rw [Real.finsetProd_rpow]
          intro p _; positivity
      _ ≤ (q : ℝ) ^ ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          have hdvd : ∏ p ∈ L, p ∣ q :=
            dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
              (Nat.prod_primeFactors_dvd q)
          have := Nat.le_of_dvd (by omega) hdvd
          rw [← Nat.cast_prod]
          exact_mod_cast this
  rw [hcard, pow_add]
  exact mul_le_mul hS' hL' (by positivity) (by positivity)

private theorem enveloping_v_decay_of_leaves :
    ∃ D : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < D ε) ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 1 ≤ q → ∀ a < q, Nat.Coprime a q →
            ‖envelopingV w (WW J w) b M q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1) := by
  obtain ⟨K, hK1, HB⟩ := vdecay_quadratic_bound
  have hK2 : (1 : ℝ) ≤ 2 * K := by linarith
  choose C hC0 hC using fun (ε : ℝ) (hε : 0 < ε) => vdecay_omega_pow_le hK2 hε
  refine ⟨fun ε => if h : 0 < ε then C ε h else 1, ?_, ?_⟩
  · intro ε hε
    simp only [hε, dite_true]
    exact hC0 ε hε
  intro J w hJ hw b hb hbW hamen M hM ε hε q hq a ha hcop
  simp only [hε, dite_true]
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  have hz : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold envelopingV
  split_ifs with hs
  · obtain ⟨hqP, hsq, -, -, -⟩ := hs
    have hA := vdecay_local_eval (J := J) hw5 b M hqP ha hcop
    have hBq := HB w hw _ hz q hqP
    have hD := vdecay_density_le w hsq
    have hc := hC ε hε q hq
    calc _ ≤ _ := hA
      _ ≤ (2 : ℝ) ^ q.primeFactors.card / q * K ^ q.primeFactors.card :=
          mul_le_mul hD hBq (abs_nonneg _) (by positivity)
      _ = (2 * K) ^ q.primeFactors.card / q := by rw [mul_pow]; ring
      _ ≤ C ε hε * (q : ℝ) ^ ε / q := div_le_div_of_nonneg_right hc hq0.le
      _ = C ε hε * (q : ℝ) ^ (ε - 1) := by
          rw [Real.rpow_sub_one hq0.ne', mul_div_assoc]
  · rw [norm_zero]
    exact mul_nonneg (hC0 ε hε).le (Real.rpow_nonneg hq0.le _)

/-- Proposition 4.1 v. The rational Fourier decay for the public coefficient of display 4.5. -/
theorem coefficient_decay :
    ∃ D : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < D ε) ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 1 ≤ q → ∀ a < q, Nat.Coprime a q →
            ‖LeanLab.Teravainen2016.envelopingV w (WW J w) b M q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1) :=
  enveloping_v_decay_of_leaves

/-- Proposition 4.1 iv and v. The uncapped sieve has uniform rational Fourier decay. -/
theorem fourier_expansion :
    ∃ D : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < D ε) ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierExpansion w (WW J w) b M D := by
  obtain ⟨D, hD, Hdecay⟩ := enveloping_v_decay_of_leaves
  refine ⟨D, hD, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  set P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10)) with hPdef
  have hP0 : P ≠ 0 := by
    rw [hPdef, envelopingPrimeProduct]
    exact prod_ne_zero_iff.mpr (fun p hp => (mem_filter.mp hp).2.1.ne_zero)
  refine ⟨envelopingV w (WW J w) b M, ?_, ?_, ?_, ?_⟩
  · rw [envelopingV, if_pos ⟨one_dvd _, squarefree_one, Nat.coprime_one_left _,
      Nat.zero_lt_one, Nat.coprime_zero_left 1 |>.mpr rfl⟩]
    exact enveloping_vraw_one_zero hJ hw hb hbW hamen hM
  · intro q a h hq1
    rw [envelopingV, if_neg]
    rintro ⟨_, hsq, hcop, _, _⟩
    rcases h with h | h
    · exact h hsq
    · exact hq1 (Nat.Coprime.eq_one_of_dvd hcop (Int.natCast_dvd.mp h))
  · intro ε hε q hq a ha hcop
    exact Hdecay J w hJ hw b hb hbW hamen M hM ε hε q hq a ha hcop
  · intro n _
    rw [envelopingBeta_eq_F, enveloping_fourier_inversion]
    set t := if n = 0 then M else n
    set N := ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊
    let g : ℕ → ℂ := fun q => ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      envelopingVraw w (WW J w) b M q a * eC (-((a : ℝ) * t / q))
    let h : ℕ → ℂ := fun q => ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      envelopingV w (WW J w) b M q a * eC (-((a : ℝ) * t / q))
    change ∑ q ∈ P.divisors, g q = ∑ q ∈ Icc 1 N, h q
    have h1 : ∑ q ∈ P.divisors ∩ Icc 1 N, g q = ∑ q ∈ P.divisors, g q := by
      apply sum_subset inter_subset_left
      intro q hq hqn
      have hqP : q ∣ P := Nat.dvd_of_mem_divisors hq
      have hq1 : 1 ≤ q := Nat.pos_of_mem_divisors hq
      have hqN : N < q := by
        by_contra hc
        exact hqn (mem_inter.mpr ⟨hq, mem_Icc.mpr ⟨hq1, by omega⟩⟩)
      apply sum_eq_zero
      intro a ha
      rw [enveloping_vraw_vanish w (WW J w) b M q a hqP hqN (mem_filter.mp ha).2, zero_mul]
    have h2 : ∑ q ∈ P.divisors ∩ Icc 1 N, h q = ∑ q ∈ Icc 1 N, h q := by
      apply sum_subset inter_subset_right
      intro q hq hqn
      have hqP : ¬ q ∣ P := by
        intro hd
        exact hqn (mem_inter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hP0⟩, hq⟩)
      apply sum_eq_zero
      intro a _
      rw [envelopingV, if_neg (fun hh => hqP hh.1), zero_mul]
    rw [← h1, ← h2]
    apply sum_congr rfl
    intro q hq
    have hqP : q ∣ P := Nat.dvd_of_mem_divisors (mem_inter.mp hq).1
    obtain ⟨hsq, hcop⟩ := enveloping_divisor_support (J := J) hw5 hqP
    apply sum_congr rfl
    intro a ha
    have ha' := mem_filter.mp ha
    rw [envelopingV, if_pos ⟨hqP, hsq, hcop, mem_range.mp ha'.1, ha'.2⟩]


/-- The incomplete sum of a nonconstant character costs at most one period. -/
private theorem incomplete_character_bound {q a M : ℕ} (hM : 1 ≤ M)
    (ha : 0 < a) (haq : a < q) :
    ‖∑ n ∈ range M, eC (-((a : ℝ) * (if n = 0 then M else n) / q))‖ ≤ q := by
  let u := eC (-(a : ℝ) / q)
  have hu : ‖u‖ = 1 := by simp [u, eC, Complex.norm_exp]
  have hq : (0 : ℝ) < q := by exact_mod_cast (ha.trans haq)
  have hper : u ^ q = 1 := by
    rw [← efs_eC_nat_mul, show (q : ℝ) * (-(a : ℝ) / q) = -a by field_simp]
    exact_mod_cast efs_eC_int (-(a : ℤ))
  have hne : u ≠ 1 := by
    intro hu1
    obtain ⟨m, hm⟩ := efs_eC_eq_one hu1
    have hmin : (-1 : ℝ) < -(a : ℝ) / q := by
      rw [lt_div_iff₀ hq]
      linarith [show (a : ℝ) < q by exact_mod_cast haq]
    have hmax : -(a : ℝ) / q < 0 := div_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (Nat.cast_pos.mpr ha)) hq
    rw [hm] at hmin hmax
    have : (-1 : ℤ) < m := by exact_mod_cast hmin
    have : m < 0 := by exact_mod_cast hmax
    omega
  have hpow (t : ℕ) : eC (-((a : ℝ) * t / q)) = u ^ t := by
    rw [← efs_eC_nat_mul]
    congr 1
    ring
  have hr : ∑ n ∈ range M, u ^ n = ∑ n ∈ range (M % q), u ^ n := by
    rw [geom_sum_eq hne, geom_sum_eq hne, pow_eq_pow_mod M hper]
  have hshift : ∑ n ∈ range M, u ^ (if n = 0 then M else n) =
      (∑ n ∈ range M, u ^ n) * u := by
    rw [sum_mul]
    simp_rw [← pow_succ]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [sum_range_succ', sum_range_succ (f := fun n => u ^ (n + 1))]
    simp
  have ht (n : ℕ) : eC (-((a : ℝ) * (if n = 0 then M else n) / q)) =
      u ^ (if n = 0 then M else n) := by split_ifs <;> apply hpow
  simp_rw [ht]
  rw [hshift, hr, norm_mul, hu, mul_one]
  calc _ ≤ ∑ n ∈ range (M % q), ‖u ^ n‖ := norm_sum_le _ _
    _ ≤ q := by simpa [norm_pow, hu] using
                   (show ((M % q : ℕ) : ℝ) ≤ q by exact_mod_cast (Nat.mod_lt M (ha.trans haq)).le)

/-- Page 13, Proposition 4.1 ii from iv and v. Summing the rational expansion
over one interval bounds the uncapped mean. -/
theorem mean_of_rational_expansion {w M : ℕ} {W b : ℤ} {D : ℝ → ℝ}
    (hM : 1 ≤ M) (hD : 0 ≤ D 1) (hex : EnvelopingFourierExpansion w W b M D) :
    ∑ n ∈ range M, envelopingBeta w W b M n ≤ (1 + D 1) * M := by
  obtain ⟨v, hv1, _, hv, hex⟩ := hex
  let Q := ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊
  let R (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
  let E (q a n : ℕ) := eC (-((a : ℝ) * (if n = 0 then M else n) / q))
  let S (q : ℕ) := ∑ a ∈ R q, v q a * ∑ n ∈ range M, E q a n
  have hex' : ∑ n ∈ range M, (envelopingBeta w W b M n : ℂ) =
      ∑ q ∈ Icc 1 Q, S q := by
    calc _ = ∑ n ∈ range M, ∑ q ∈ Icc 1 Q, ∑ a ∈ R q, v q a * E q a n :=
           sum_congr rfl fun n hn => hex n (mem_range.mp hn)
         _ = _ := by
           rw [sum_comm]
           apply sum_congr rfl
           intro q _
           rw [sum_comm]
           simp only [S, mul_sum]
  have hOne : S 1 = M := by simp [S, R, E, hv1, eC]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM' (by norm_num : 0 ≤ (1 : ℝ)/5))
  have hOneMem : 1 ∈ Icc 1 Q := mem_Icc.mpr ⟨le_rfl, hQ⟩
  let T := (Icc 1 Q).erase 1
  have hqbound (q : ℕ) (hq : q ∈ T) : ‖S q‖ ≤ (Q : ℝ) ^ 2 * D 1 := by
    have hq1 := mem_Icc.mp (mem_of_mem_erase hq)
    have hne := ne_of_mem_erase hq
    have hterm (a : ℕ) (ha : a ∈ R q) : ‖v q a * ∑ n ∈ range M, E q a n‖ ≤ D 1 * Q := by
      obtain ⟨haq, hcop⟩ := mem_filter.mp ha
      have ha0 : 0 < a := by
        by_contra! hc
        have h0 : a = 0 := by omega
        simp [h0] at hcop
        omega
      have hval := hv 1 one_pos q hq1.1 a (mem_range.mp haq) hcop
      simp only [sub_self, Real.rpow_zero, mul_one] at hval
      rw [norm_mul]
      exact mul_le_mul hval ((incomplete_character_bound hM ha0 (mem_range.mp haq)).trans
        (by exact_mod_cast hq1.2)) (norm_nonneg _) hD
    have hc : ((R q).card : ℝ) ≤ Q := by
      exact_mod_cast ((card_filter_le (range q) _).trans_eq (card_range q)).trans hq1.2
    calc ‖S q‖ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ R q, D 1 * Q := sum_le_sum hterm
      _ = (R q).card * (D 1 * Q) := by simp
      _ ≤ (Q : ℝ) * (D 1 * Q) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hcard : (T.card : ℝ) ≤ Q := by
    exact_mod_cast ((card_le_card (erase_subset 1 (Icc 1 Q))).trans_eq (by simp : (Icc 1 Q).card = Q))
  have hQcube : (Q : ℝ) ^ 3 ≤ M := by
    have hf : (Q : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ)/5) := Nat.floor_le (by positivity)
    calc _ ≤ ((M : ℝ) ^ ((1 : ℝ)/5)) ^ 3 := pow_le_pow_left₀ (by positivity) hf _
      _ = (M : ℝ) ^ ((3 : ℝ)/5) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ M := by simpa using Real.rpow_le_rpow_of_exponent_le hM' (by norm_num : (3 : ℝ)/5 ≤ 1)
  have hnorm : ‖∑ n ∈ range M, (envelopingBeta w W b M n : ℂ)‖ =
      ∑ n ∈ range M, envelopingBeta w W b M n := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg fun _ _ => envelopingBeta_nonneg _ _ _ _ _
  rw [← hnorm, hex', ← add_sum_erase (Icc 1 Q) S hOneMem, hOne]
  calc _ ≤ (M : ℝ) + ‖∑ q ∈ T, S q‖ := by simpa [T] using
                (norm_add_le (M : ℂ) (∑ q ∈ T, S q))
    _ ≤ M + ∑ q ∈ T, ‖S q‖ := add_le_add_right (norm_sum_le _ _) _
    _ ≤ M + ∑ _q ∈ T, (Q : ℝ) ^ 2 * D 1 := add_le_add_right (sum_le_sum hqbound) _
    _ = M + T.card * ((Q : ℝ) ^ 2 * D 1) := by simp
    _ ≤ M + (Q : ℝ) * ((Q : ℝ) ^ 2 * D 1) := by gcongr
    _ = M + (Q : ℝ)^3 * D 1 := by ring
    _ ≤ (1 + D 1) * M := by nlinarith [mul_le_mul_of_nonneg_right hQcube hD]


end LeanLab.Teravainen2016.EnvelopingCoefficients
