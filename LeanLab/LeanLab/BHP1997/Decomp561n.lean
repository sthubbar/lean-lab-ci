/-
P0069 page 7 display 2.5 and the following S2 replacement leading to 2.6.
Independent split of the long and short coefficient replacements.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_long_coefficient561
import LeanLab.BHP1997.ShortReplacement561

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

/-- P0069 page 7 following 2.5, the short coefficient replacement error alone. -/
noncomputable def shortReplacementError561 (ε D x : ℝ) (b : ℕ → ℂ) (u v : ℝ) : ℝ :=
  ∑ N ∈ frequencies512 ε x,
    ‖longPrincipal561 ε D x b u N - principalArc512 ε D x u v N‖ ^ 2

/-- P0069 page 7 display 2.5 and its S2 analogue, the combined coefficient error. -/
noncomputable def coefficientReplacementError512 (ε D x : ℝ)
    (a b : ℕ → ℂ) (u v : ℝ) : ℝ :=
  ∑ N ∈ frequencies512 ε x,
    ‖(∫ t in major512 ε D x, integrand512 ε x a b N t) - principalArc512 ε D x u v N‖ ^ 2

/-- LEAF. P0069 page 7 display 2.5, long coefficient replacement only.
Use the prefix distribution of a, its rough support, the Gauss evaluation and
partial summation. The short polynomial keeps its actual coefficient b and
only its divisor bound is assumed. Decomp561g proves the additive twist step.
The only input on the short polynomial is its coefficient divisor bound. -/
theorem leaf_long_coefficient561 :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (a b : ℝ → ℕ → ℂ) (u : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let I : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ x →
          ‖∑ k ∈ (I x).filter (fun k : ℕ => (k : ℝ) ≤ t),
            (a x k * χ (k : ZMod q) - delta χ * u / Real.log x)‖ ≤ C * Y x * Real.log x ^ (-A)) →
      (∃ C : ℝ, ∀ x k, ‖a x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
        ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
        Nat.gcd k (primorialBelow (Real.log x ^ A)) ≠ 1 → a x k = 0) →
      ∀ A : ℝ, 0 < A → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          longReplacementError561 ε D x (a x) (b x) u ≤ C * scale512 ε A x := by
  exact leaf_long_coefficient561_split

/-- LEAF. P0069 page 7 after display 2.5, short coefficient replacement only.
The long polynomial is already the explicit principal model. Use the prefix
distribution of b, its divisor bound and partial summation. The rational
character expansion must account for the nonunit residue classes. This is
not the large modulus local S2 estimate on page 9. No exceptional set or
moving window input is assumed here. -/
theorem leaf_short_coefficient561 :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℝ → ℕ → ℂ) (u v : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
      (∃ C : ℝ, ∀ x k, ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A)) →
      ∀ A : ℝ, 0 < A → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          shortReplacementError561 ε D x (b x) u v ≤ C * scale512 ε A x := by
  intro B
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _ b u v
  dsimp only
  intro _hcoef hdist A hA
  obtain ⟨W, hW⟩ := leaf_long_frequency_card561 ε hε
  refine ⟨0, fun D hD => ?_⟩
  let R : ℝ := (A + 7) / 2
  obtain ⟨X, hX⟩ := hdist (18 * D + R) (by dsimp [R]; linarith)
  let K := 6 * (1 + 4 * Real.pi) * |u| * |X|
  let C := max (max W X) (max (Real.exp 1) (2 * K ^ 2))
  refine ⟨C, fun x hx => ?_⟩
  have hxWX := (le_max_left _ _).trans hx
  have hxE := (le_max_left (Real.exp 1) (2 * K ^ 2)).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxE
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  let Y := length512 ε x
  let L := Real.log x
  let H := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
  let M := |X| * Y * L ^ (-(18 * D + R))
  have hY : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hL : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxE
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hchar (n : ℕ) (hn : 1 ≤ n) (hnL : (n : ℝ) ≤ L ^ (2 * D)) (χ : DirichletCharacter ℂ n)
      (t : ℝ) (ht : t ≤ 2 * Y) :
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (b x m * χ (m : ZMod n) - delta χ * (v / Real.log Y))‖ ≤ M := by
    have hp : (n : ℝ) ≤ L ^ (18 * D + R) :=
      hnL.trans (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [R]; linarith))
    have hdist' := hX x ((le_max_right _ _).trans hxWX) n hn hp χ t ht
    have heq : delta χ * (v : ℂ) / (Real.log Y : ℂ) =
        delta χ * ((v : ℂ) / (Real.log Y : ℂ)) := mul_div_assoc _ _ _
    simp only [← heq]
    exact hdist'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hY0) (Real.rpow_nonneg hL0.le _))
  have hfreq (N : ℕ) :
      ‖longPrincipal561 ε D x (b x) u N - principalArc512 ε D x u v N‖ ≤
        K * Y * L ^ (-R) := by
    refine (short_replacement_pointwise561 ε D x u v (b x) N hD hx0 hL hY M hM hchar).trans_eq ?_
    have hpow : L ^ (18 * D) * L ^ (-(18 * D + R)) = L ^ (-R) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    change 6 * (1 + 4 * Real.pi) * |u| * L ^ (18 * D) * M = _
    dsimp [M, K]
    calc
      _ = 6 * (1 + 4 * Real.pi) * |u| * |X| * Y * (L ^ (18 * D) * L ^ (-(18 * D + R))) := by ring
      _ = _ := by rw [hpow]
  have hsq : (K * Y * L ^ (-R)) ^ 2 = K ^ 2 * Y ^ 2 * L ^ (-A - 7) := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hL0.le]
    congr 1
    dsimp [R]
    ring
  have hscale : 0 ≤ scale512 ε A x := by
    unfold scale512
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) (sq_nonneg _))
      (Real.rpow_nonneg hL0.le _)
  unfold shortReplacementError561
  calc
    _ ≤ ∑ _N ∈ frequencies512 ε x, (K * Y * L ^ (-R)) ^ 2 :=
      Finset.sum_le_sum fun N _ => pow_le_pow_left₀ (norm_nonneg _) (hfreq N) 2
    _ ≤ (2 * H) * (K * Y * L ^ (-R)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hW x ((le_max_left _ _).trans hxWX)) (sq_nonneg _)
    _ = (2 * K ^ 2) * scale512 ε A x := by
      rw [hsq]
      unfold scale512
      change (2 * H) * (K ^ 2 * Y ^ 2 * L ^ (-A - 7)) = (2 * K ^ 2) * (H * Y ^ 2 * L ^ (-A - 7))
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hscale

/-- P0069 page 7 display 2.5 and its S2 replacement, exact expanded coefficient conclusion.
CONDITIONAL ON the separate long and short coefficient inputs. -/
theorem major_coefficients561 :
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
    ∀ A : ℝ, 0 < A → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        coefficientReplacementError512 ε D x (a x) (b x) u v ≤ C * scale512 ε A x := by
  intro B
  obtain ⟨ε₁, hε₁, hlong⟩ := leaf_long_coefficient561 B
  obtain ⟨ε₂, hε₂, hshort⟩ := leaf_short_coefficient561 B
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 _h5 A hA
  have hL := hlong ε hε (lt_of_lt_of_le he (min_le_left _ _)) a b u h1 h2 h3 A hA
  have hb : ∃ C : ℝ, ∀ x k, ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B := by
    obtain ⟨C, hC⟩ := h2
    exact ⟨C, fun x k => (hC x k).2⟩
  have hS := hshort ε hε (lt_of_lt_of_le he (min_le_right _ _)) b u v hb h4 A hA
  apply combine_eventual561 ε A
    (fun D x => longReplacementError561 ε D x (a x) (b x) u)
    (fun D x => shortReplacementError561 ε D x (b x) u v)
    (fun D x => coefficientReplacementError512 ε D x (a x) (b x) u v) hL hS
  intro D x
  exact two_error_mean_square561 _ _ _ _

end LeanLab.BHP1997.Decomp561n
