import LeanLab.BHP1997.S208PrimeBlockTransfer
import LeanLab.PNTPort.StrongPNT.Bridge

namespace LeanLab.BHP1997.DecompC165d

open Complex Filter Set DecompC165b

/-- P0069 page 20, Lemma 5. The strong prime number theorem gives a square
root logarithm error for the prime theta function after removing prime powers. -/
theorem s208_theta_root_log_error :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨min c (1 / 2), max K 0 + max B 0, lt_min hc (by norm_num), by positivity, ?_⟩
  intro x hx
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    norm_num at h
    exact h
  have hx2 : 2 ≤ x := h2e.trans hx
  have hx0 : 0 < x := zero_lt_two.trans_le hx2
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hroot : Real.sqrt (Real.log x) ≤ Real.log x :=
    (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
  have hpsi := hK x hx2
  have hsqrt : Real.sqrt x ≤ x * Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x)) := by
    calc
      _ = x * Real.exp (-(1 / 2) * Real.log x) := by
        rw [show -(1 / 2 : ℝ) * Real.log x = Real.log x * (-(1 / 2)) by ring,
          ← Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow, mul_comm x,
          ← Real.rpow_add_one hx0.ne']
        congr 1
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hx0.le
        have h₁ := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2))
          (Real.sqrt_nonneg (Real.log x))
        linarith
  let E := Real.exp (-(min c (1 / 2)) * Real.sqrt (Real.log x))
  have hpsi' : |Chebyshev.psi x - x| ≤ max K 0 * x * E := by
    refine hpsi.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
    · apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (min_le_left c (1 / 2))
        (Real.sqrt_nonneg (Real.log x))
      linarith
  change |Chebyshev.theta x - x| ≤ (max K 0 + max B 0) * x * E
  rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) -
    (Chebyshev.psi x - Chebyshev.theta x) by ring]
  calc
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ max K 0 * x * E + max B 0 * (x * E) := by
      apply add_le_add hpsi'
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
      exact (hB x).trans (mul_le_mul (le_max_left _ _) hsqrt (Real.sqrt_nonneg _) (by positivity))
    _ = _ := by ring

/-- P0069 page 20, Lemma 5. Below the square root logarithm height cutoff,
the bare prime sum retains the reciprocal height decay of the main term. -/
theorem s208_prime_inverse_height_root_log {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ^ a ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, 1 ≤ |t| →
        |t| ≤ Real.exp (b * Real.sqrt (Real.log x)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) / |t| := by
  obtain ⟨c, C, hc, hC, htheta⟩ := s208_theta_root_log_error
  let b := c * Real.sqrt a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, ?_⟩
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (Real.exp 1))
  refine ⟨3 + 8 * C, max 1 U, by positivity, ?_⟩
  intro x hx u v hxu huv hv t htl htu
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hu : Real.exp 1 ≤ u := (hU x ((le_max_right _ _).trans hx)).trans hxu
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have ht : 0 < |t| := zero_lt_one.trans_le htl
  let L := Real.sqrt (Real.log x)
  let E := C * Real.exp (-(2 * b) * L)
  have hE : 0 ≤ E := by positivity
  have hlocal : ∀ y ∈ Icc u v, |Chebyshev.theta y - y| ≤ E * y := by
    intro y hy
    have hey := hu.trans hy.1
    have hy0 := (Real.exp_pos _).trans_le hey
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 a) (hxu.trans hy.1)
    rw [Real.log_rpow hx0] at hlog
    have hL : Real.sqrt a * L ≤ Real.sqrt (Real.log y) := by
      rw [← Real.sqrt_mul ha.le]
      exact Real.sqrt_le_sqrt hlog
    have he : Real.exp (-c * Real.sqrt (Real.log y)) ≤ Real.exp (-(2 * b) * L) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hL hc.le
      dsimp [b]
      linarith
    exact (htheta y hey).trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hC hy0.le)).trans_eq
      (by dsimp [E]; ring))
  have hEt : E * |t| ≤ C / |t| := by
    apply (le_div_iff₀ ht).mpr
    calc
      _ = E * |t| ^ 2 := by ring
      _ ≤ E * Real.exp (b * L) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htu 2) hE
      _ = C * Real.exp (-(2 * b) * L + (b * L + b * L)) := by
        rw [Real.exp_add, Real.exp_add]
        dsimp [E]
        ring
      _ = _ := by
        rw [show -(2 * b) * L + (b * L + b * L) = 0 by ring, Real.exp_zero, mul_one]
  have hbudget : E * (3 + |t|) ≤ 4 * (C / |t|) := by
    calc
      _ ≤ E * (4 * |t|) := mul_le_mul_of_nonneg_left (by linarith) hE
      _ = 4 * (E * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEt (by norm_num)
  have hR : 0 ≤ (3 + 8 * C) * u ^ (1 / 2 : ℝ) / |t| := by positivity
  refine s208_remove_log_weight hu huv hR t ?_
  intro w hw
  have hab := s208_theta_twist_le hu0 hw.1 (hw.2.trans hv) (abs_pos.mp ht) hE
    (fun y hy => hlocal y ⟨hy.1, hy.2.trans hw.2⟩)
  calc
    _ ≤ _ := hab
    _ ≤ 3 * u ^ (1 / 2 : ℝ) / |t| +
        2 * (4 * (C / |t|)) * u ^ (1 / 2 : ℝ) :=
      add_le_add le_rfl (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbudget zero_le_two) (Real.rpow_nonneg hu0.le _))
    _ = _ := by ring

/-- P0069 page 20, Lemma 5. The bare prime estimate holds through a height
exponential in the square root of log x, with a positive constant in the
exponent depending on the lower prime scale. -/
theorem s208_prime_twist_root_log_height {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ u v : ℝ, x ^ a ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (b * Real.sqrt (Real.log x)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208_prime_inverse_height_root_log ha
  refine ⟨b, hb, fun A => ?_⟩
  obtain ⟨U, hU⟩ := f11051_height_log_saving A
  refine ⟨K, max 1 (max X U), hK, ?_⟩
  intro x hx u v hu huv hv t htlo hthi
  have hx1 := (le_max_left _ _).trans hx
  have hxXU := (le_max_right _ _).trans hx
  have ht1 : 1 ≤ |t| := (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)).trans htlo
  refine (hX x ((le_max_left _ _).trans hxXU) u v hu huv hv t ht1 hthi).trans ?_
  rw [div_eq_mul_one_div]
  have hu0 : 0 ≤ u := zero_le_one.trans ((Real.one_le_rpow hx1 ha.le).trans hu)
  exact mul_le_mul_of_nonneg_left (hU x ((le_max_right _ _).trans hxXU) t htlo)
    (mul_nonneg hK (Real.rpow_nonneg hu0 _))

/-- P0069 page 20, Lemma 5. The longer height band from the strong prime number
theorem also holds for the principal character in every stated prime block. -/
theorem s208_prime_block_32_root_log_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧
    ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (b * Real.sqrt (Real.log x)) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, hprime⟩ := s208_prime_twist_root_log_height (by positivity : 0 < ε / 4)
  exact ⟨b, hb, s208_prime_block_32_of_local_bound hε hε8
    (fun x => Real.exp (b * Real.sqrt (Real.log x))) (fun A _ => hprime A)⟩

end LeanLab.BHP1997.DecompC165d
