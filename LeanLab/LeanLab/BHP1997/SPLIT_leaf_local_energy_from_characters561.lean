/-
Split of the rational arc local energy leaf for BHP1997 Decomp561d.
Three leaves: the short variable coefficient moment, the rational arc term
bound and the Farey window covering. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561d

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set
open scoped ComplexConjugate

/-- LEAF. The short variable coefficient moment. From the divisor bound on b,
the sum over the short support Ioc floor Y floor 2Y of the squared coefficients
is at most a constant times Y times a fixed power of log Y. OPEN. -/
theorem leaf_short_variable_moment561 (B : ℝ) :
    ∃ c C : ℝ, ∀ Y : ℝ, C ≤ Y →
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤
        C * Y * Real.log Y ^ c := by
  sorry

/-- LEAF. The rational arc term bound. With the exceptional cardinality, the
coefficient energy and the complementary character energy bounds, every
modulus at most the Farey order has its principal, exceptional and
complementary character arc contribution bounded by a uniform constant times
length times a fixed power of log x. OPEN. -/
theorem leaf_arc_sum_fixed561 (ε D L A c x v S C5 Cch : ℝ) (b : ℕ → ℂ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hε : 0 < ε) (he : ε < 1 / 100) (hD : L / 2 + 2 ≤ D) (hL : 0 < L) (hc : 0 ≤ c)
    (hA1 : 2 + c + L ≤ 4 * A) (hA2 : L + 1 ≤ A) (hx1 : 1 < x) (hl : 2 ≤ Real.log x)
    (hS : 0 ≤ S)
    (hS2 : ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 ≤
      S * length512 ε x * Real.log x ^ c)
    (h5 : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ((E q).card : ℝ) ≤ C5 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (hch : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q) ≤
        Cch * length512 ε x * Real.log x ^ (-A)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) + 12 * |Cch|) *
            length512 ε x * Real.log x ^ (-L) := by
  sorry

/-- LEAF. The Farey window covering. Under the elementary size conditions on
x and the Farey order, a uniform bound on the rational arc term for every
modulus at most the Farey order bounds the local minor energy by twice that
bound. This is the rational arc covering and nonunit residue bookkeeping step.
OPEN. -/
theorem leaf_window_bound561 (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (ζ Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd) :
    localMinorEnergy512 ε D x b ζ ≤ 2 * Bd := by
  sorry

/-- Displays 2.11 to 2.15 of the source. Conditional on the three
leaves above, the local minor arc energy has arbitrary logarithmic saving.
The assembly chains the coefficient moment, the rational arc term bound and
the Farey window covering. -/
theorem leaf_local_energy_from_characters561_split :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ (a b : ℝ → ℕ → ℂ) (u v : ℝ) (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)),
    let θ₁ : ℝ := 11 / 20 + ε
    let θ₂ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
    let Y : ℝ → ℝ := fun x => x ^ θ₁
    let Q : ℝ → ℕ := fun x => ⌊(Y x ^ θ₂) ^ (1 / 2 : ℝ) / 2⌋₊
    let I : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
    let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ x →
        ‖∑ k ∈ (I x).filter (fun k : ℕ => (k : ℝ) ≤ t),
          (a x k * χ (k : ZMod q) - delta χ * u / Real.log x)‖ ≤ C * Y x * Real.log x ^ (-A)) →
    (∃ C : ℝ, ∀ x k, ‖a x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
      ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
      Nat.gcd k (primorialBelow (Real.log x ^ A)) ≠ 1 → a x k = 0) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
        ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
            C * Y x * Real.log x ^ (-A)) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ Q x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
      ∀ z : ℝ, (q * Q x : ℝ) / (6 * Y x) ≤ z → z ≤ 6 * q * Q x / Y x →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (Y x / 2)..(3 * Y x),
            ‖∑ m ∈ (J x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ^ 2 ≤
          C * ((q : ℝ) * Q x) ^ 2 * Y x * Real.log x ^ (-A)) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
        characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q (E A x q) ≤
          C * length512 ε x * Real.log x ^ (-A)) →
    (∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
        localMinorEnergy512 ε D x (b x) ζ ≤
          C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  obtain ⟨c1, C1, hmom⟩ := leaf_short_variable_moment561 B
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hchar L hL
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨L / 2 + 2, fun D hD => ?_⟩
  have hA : 0 < L + 3 + |c1| := by have := abs_nonneg c1; linarith
  obtain ⟨C5, hC5⟩ := h5 _ hA
  obtain ⟨Cch, hCch⟩ := hchar _ hA
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact mul_pos (mul_pos (by linarith) (by norm_num)) (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, 6 * Real.log x ^ (2 * D) ≤ x ^ θ := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * D) hθ0).bound (show (0:ℝ) < 1 / 6 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx2) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop, C1 ≤ x ^ (11 / 20 + ε : ℝ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (ev1.and ev2)
  let K : ℝ := 36 * v ^ 2 + 36 * C5 ^ 2 * (2 * (C2 ^ 2 * |C1|) + 4 * v ^ 2) + 12 * |Cch|
  refine ⟨max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))), fun x hx ζ => ?_⟩
  have hx' := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hxX0, hxe, hx5, hxch, hxK⟩ := hx'
  obtain ⟨hev1, hev2⟩ := hX0 x hxX0
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hx1 : 1 < x := by
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
  have hl : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hY0 : 0 ≤ length512 ε x := by linarith
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hlogYle : Real.log (length512 ε x) ≤ Real.log x := by rw [hlogY]; nlinarith
  have hS2 : ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2 ≤
      C2 ^ 2 * |C1| * length512 ε x * Real.log x ^ |c1| := by
    have hm := hmom (length512 ε x) hev2
    have a1 : Real.log (length512 ε x) ^ c1 ≤ Real.log x ^ |c1| :=
      (Real.rpow_le_rpow_of_exponent_le hlogY1 (le_abs_self c1)).trans
        (Real.rpow_le_rpow (by linarith) hlogYle (abs_nonneg _))
    have a0 : 0 ≤ Real.log (length512 ε x) ^ c1 := Real.rpow_nonneg (by linarith) _
    have a2 : C1 * length512 ε x * Real.log (length512 ε x) ^ c1 ≤
        |C1| * length512 ε x * Real.log x ^ |c1| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0) a0).trans
        (mul_le_mul_of_nonneg_left a1 (mul_nonneg (abs_nonneg _) hY0))
    calc ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            C2 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have := pow_le_pow_left₀ (norm_nonneg _) (hC2 x m).2 2
          rw [mul_pow] at this
          have e : (((m.divisors.card : ℕ) : ℝ) ^ B) ^ 2 =
              ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
          rw [e] at this; exact this
      _ = C2 ^ 2 * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := (Finset.mul_sum _ _ _).symm
      _ ≤ C2 ^ 2 * (C1 * length512 ε x * Real.log (length512 ε x) ^ c1) :=
          mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ ≤ C2 ^ 2 * (|C1| * length512 ε x * Real.log x ^ |c1|) :=
          mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ = _ := by ring
  have harc := leaf_arc_sum_fixed561 ε D L (L + 3 + |c1|) |c1| x v (C2 ^ 2 * |C1|) C5 Cch (b x)
    (E (L + 3 + |c1|) x) hε he hD hL (abs_nonneg _) (by linarith [abs_nonneg c1])
    (by linarith [abs_nonneg c1]) hx1 hl (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hS2
    (fun q hq1 hqQ => (hC5 x hx5 q hq1 hqQ).1) (fun q hq1 hqQ => hCch x hxch q hq1 hqQ)
  have hQeq : order512 ε x = ⌊x ^ θ / 2⌋₊ := by
    unfold order512 length512
    rw [hθ, Real.rpow_mul hx0.le, Real.rpow_mul hx0.le]
  have hP1 : 1 ≤ Real.log x ^ (2 * D) := Real.one_le_rpow (by linarith) (by linarith)
  have hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x := by
    rw [hQeq, Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le (le_trans zero_le_one hP1)
    linarith
  have hQ2 : 2 ≤ order512 ε x := by omega
  have hwin := leaf_window_bound561 ε D x (b x) v (E (L + 3 + |c1|) x) ζ _ hx1 hQ2 hQD harc
  refine hwin.trans ?_
  have hYw : 0 ≤ length512 ε x * Real.log x ^ (-L) :=
    mul_nonneg hY0 (Real.rpow_nonneg (by linarith) _)
  have hKle : 2 * K ≤ max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))) :=
    (le_max_right Cch (2 * K)).trans ((le_max_right C5 _).trans
      ((le_max_right (Real.exp 2) _).trans (le_max_right X0 _)))
  have := mul_le_mul_of_nonneg_right hKle hYw
  linarith

end LeanLab.BHP1997.Decomp561d
