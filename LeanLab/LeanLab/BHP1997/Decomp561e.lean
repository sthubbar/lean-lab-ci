/-
P0069 pages 8 and 9, displays 2.10 and 2.11.
Independent split of the periodic kernel reduction.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp512a
import LeanLab.BHP1997.KernelData635
import LeanLab.BHP1997.ShortDivisorEnergy561
import LeanLab.BHP1997.KernelLocalization561
import LeanLab.BHP1997.SPLIT_leaf_kernel_schur561

namespace LeanLab.BHP1997.Decomp561e
open Classical Complex Thm2 MeasureTheory Set Decomp561d

/-- LEAF. P0069 page 8 display 2.10, the finite Fourier and Cauchy reduction.
The norm bound for the even frequency geometric kernel is proved in Decomp561c.
Only the integral rearrangement and the two Cauchy inequalities remain here.
There are no coefficient distribution or logarithmic saving premises. OPEN. -/
theorem leaf_kernel_schur561 :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε D x : ℝ, ∀ a b : ℕ → ℂ,
      2 ≤ x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) →
      ∀ W : ℝ, 0 ≤ W → (∀ ζ : ℝ, weightedEnergy561 ε D x b ζ ≤ W) →
        minorError512 ε D x a b ≤
          K * longEnergy561 ε x a * Real.sqrt (shortEnergy561 ε x b) * Real.sqrt W := by
  exact leaf_kernel_schur561_split

/-- LEAF. P0069 page 9, reduction of 2.10 to 2.11.
Dyadic neighborhoods of the two periodic poles turn the uniform local energy
bound U into a weighted energy bound C H squared U. This finite integral
inequality uses only the uniform local energy premise. -/
theorem leaf_kernel_localization561 :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε D x : ℝ, ∀ b : ℕ → ℂ,
      2 ≤ x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) →
      ∀ U : ℝ, 0 ≤ U →
      (∀ ζ : ℝ, localMinorEnergy512 ε D x b ζ ≤ U) →
      ∀ ζ : ℝ, weightedEnergy561 ε D x b ζ ≤
        K * (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))) ^ 2 * U := by
  refine ⟨16, by norm_num, ?_⟩
  intro ε D x b hH U hU hlocal ζ
  let H : ℝ := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
  let a : ℝ := 1 / (order512 ε x : ℝ)
  let m : Set ℝ := minor512 ε D x
  let f : ℝ → ℝ := fun t =>
    ‖polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b t‖ ^ 2
  have hm : MeasurableSet m := by
    unfold m minor512 major512 period512
    exact measurableSet_Ioc.diff (measurableSet_Ioc.inter
      (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_Icc))
  have hsubset : m ⊆ Ioc a (a + 1) := by
    intro t ht
    have hp : t ∈ period512 ε x := ht.1
    simpa only [period512, a, add_comm] using hp
  have hperiod : ∀ᵐ t ∂volume.restrict m, t ∈ Ioc a (a + 1) :=
    (ae_restrict_mem hm).mono (fun _ ht => hsubset ht)
  have hpoly : Continuous
      (polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b) := by
    unfold polynomial512
    exact continuous_finsetSum _ fun k _ =>
      ((fourier (k : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)).const_mul (b k)
  have hf : Integrable f (volume.restrict m) :=
    (hpoly.norm.pow 2).integrableOn_Icc.mono_set
      (hsubset.trans (Ioc_subset_Icc_self : Ioc a (a + 1) ⊆ Icc a (a + 1)))
  have hlocal' (c : ℝ) :
      ∫ t in Ioo (c - 1 / H) (c + 1 / H), f t ∂(volume.restrict m) ≤ U := by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    exact hlocal c
  exact two_pole_weight_integral_le (ζ := ζ) hf (fun t => sq_nonneg _) hH hU hperiod hlocal'

/-- LEAF. P0069 page 9 before 2.11, the coefficient energy bounds from Parseval
and hypothesis ii. A short divisor dominates a fixed power of the divisor count.
Counting multiples in each support interval gives the needed logarithmic moment. -/
theorem leaf_coefficient_energies561 :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a b : ℝ → ℕ → ℂ,
        (∃ C : ℝ, ∀ x k, ‖a x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
          ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
        ∃ M C : ℝ, 0 ≤ M ∧ 1 ≤ C ∧ ∀ x : ℝ, C ≤ x →
          longEnergy561 ε x (a x) ≤ C * length512 ε x * Real.log x ^ M ∧
          shortEnergy561 ε x (b x) ≤ C * length512 ε x * Real.log x ^ M := by
  intro B
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro ε hε hε' a b hab
  obtain ⟨C₀, hC₀⟩ := hab
  let θ : ℝ := 11 / 20 + ε
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθlo : 1 ≤ 2 * θ := by dsimp [θ]; linarith
  have hθhi : 0 < 1 - θ := by dsimp [θ]; linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hθhi).eventually_ge_atTop 2)
  let j : ℕ := ⌈2 * B⌉₊
  let M : ℕ := 2 ^ (2 * j)
  let K : ℝ := (3 * (2 : ℝ) ^ j) * (2 : ℝ) ^ M
  let C : ℝ := max (|C₀| ^ 2 * K) (max X (Real.exp 1))
  have hCe : Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, C, Nat.cast_nonneg _, (Real.one_le_exp_iff.mpr zero_le_one).trans hCe, ?_⟩
  intro x hx
  let Y : ℝ := length512 ε x
  have hxE : Real.exp 1 ≤ x := hCe.trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp_iff.mpr zero_le_one).trans hxE
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlog x' (hx' : Real.exp 1 ≤ x') : 1 ≤ Real.log x' := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx'
  have hlogx := hlog x hxE
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 hθ0
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hYx : 2 * Y ≤ x := by
    have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    change 2 * x ^ θ ≤ x
    calc
      _ ≤ x ^ (1 - θ) * x ^ θ :=
        mul_le_mul_of_nonneg_right (hX x hxX) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hxY : x ≤ Y ^ 2 := by
    change x ≤ (x ^ θ) ^ 2
    rw [← Real.rpow_mul_natCast hx0.le]
    calc
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (θ * (2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hfloorY : (1 : ℝ) ≤ (⌊Y⌋₊ : ℕ) := by
    exact_mod_cast (Nat.le_floor (n := 1) (by simpa using hY1))
  have hlogY : 1 + Real.log (⌊Y⌋₊ : ℕ) ≤ 2 * Real.log x := by
    have h₁ := Real.log_le_log (zero_lt_one.trans_le hfloorY)
      ((Nat.floor_le hY0).trans (show Y ≤ x by linarith))
    linarith
  have hlogY0 : 0 ≤ 1 + Real.log (⌊Y⌋₊ : ℕ) :=
    add_nonneg zero_le_one (Real.log_nonneg hfloorY)
  have hlocal (f : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ C₀ * (k.divisors.card : ℝ) ^ B)
      {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hlen : v - u ≤ 2 * Y) (hv : v ≤ Y ^ 2) :
      ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, ‖f k‖ ^ 2 ≤ C * Y * Real.log x ^ (M : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
        ‖f k‖ ^ 2 ≤ |C₀| ^ 2 * (k.divisors.card : ℝ) ^ j := by
      intro k hk
      have hk0 : k ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1).ne'
      have hd : (1 : ℝ) ≤ k.divisors.card := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk0⟩)
      have h₁ := (hf k).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      calc
        _ ≤ (|C₀| * (k.divisors.card : ℝ) ^ B) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h₁ 2
        _ = |C₀| ^ 2 * (k.divisors.card : ℝ) ^ (2 * B) := by
          rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm B]
          norm_num
        _ ≤ |C₀| ^ 2 * (k.divisors.card : ℝ) ^ (j : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (Nat.le_ceil _))
            (sq_nonneg _)
        _ = _ := by rw [Real.rpow_natCast]
    have hmoment := divisor_moment_window561 j hu huv hY1 hlen hv
    have hscale : (3 * (2 : ℝ) ^ j) * Y * (1 + Real.log (⌊Y⌋₊ : ℕ)) ^ M ≤
        K * Y * Real.log x ^ (M : ℝ) := calc
      _ ≤ (3 * (2 : ℝ) ^ j) * Y * (2 * Real.log x) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY0 hlogY M) (by positivity)
      _ = _ := by rw [mul_pow, Real.rpow_natCast]; dsimp [K]; ring
    calc
      _ ≤ ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, |C₀| ^ 2 * (k.divisors.card : ℝ) ^ j :=
        Finset.sum_le_sum hterm
      _ = |C₀| ^ 2 * ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (k.divisors.card : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ |C₀| ^ 2 * (K * Y * Real.log x ^ (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmoment.trans hscale) (sq_nonneg _)
      _ = (|C₀| ^ 2 * K) * Y * Real.log x ^ (M : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0) (by positivity)
  have hparseval (s : Finset ℕ) (f : ℕ → ℂ) :
      (∫ t in period512 ε x, ‖polynomial512 s f t‖ ^ 2) = ∑ k ∈ s, ‖f k‖ ^ 2 := by
    let u : ℝ := 1 / (order512 ε x : ℝ)
    rw [show period512 ε x = Ioc u (u + 1) by simp only [period512, u, add_comm]]
    rw [← intervalIntegral.integral_of_le (show u ≤ u + 1 by linarith)]
    exact Section2MS.parseval512 s f u
  simp only [longEnergy561, shortEnergy561, hparseval]
  exact ⟨hlocal (a x) (fun k => (hC₀ x k).1) (by linarith) (by linarith) (by linarith) hxY,
    hlocal (b x) (fun k => (hC₀ x k).2) hY0 (by linarith) (by linarith) (hYx.trans hxY)⟩

/-- P0069 pages 8 and 9 displays 2.10 and 2.11, explicit logarithmic budget.
Local exponent twice A plus three M plus 14 absorbs the three half powers of
coefficient energy and leaves the required exponent minus A minus 7. -/
theorem kernel_log_absorption561 {H Y l C₀ C₁ K M A : ℝ}
    (hH : 0 ≤ H) (hY : 0 ≤ Y) (hl : 0 < l)
    (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hK : 1 ≤ K) :
    (C₀ * Y * l ^ M) * Real.sqrt (C₀ * Y * l ^ M) *
        Real.sqrt (K * H ^ 2 * (C₁ * Y * l ^ (-(2 * A + 3 * M + 14)))) ≤
      C₀ ^ 2 * K * C₁ * H * Y ^ 2 * l ^ (-A - 7) := by
  let J : ℝ := C₀ * K * C₁
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₀ hK) hC₁
  have hU : 0 ≤ C₀ * Y * l ^ M := by positivity
  have hZ : 0 ≤ J * H * Y * l ^ (-A - M - 7) := by positivity
  have hsq :
      (C₀ * Y * l ^ M) * (K * H ^ 2 * (C₁ * Y * l ^ (-(2 * A + 3 * M + 14)))) ≤
        (J * H * Y * l ^ (-A - M - 7)) ^ 2 := by
    have hp : l ^ M * l ^ (-(2 * A + 3 * M + 14)) = (l ^ (-A - M - 7)) ^ 2 := by
      rw [← Real.rpow_add hl, ← Real.rpow_mul_natCast hl.le]
      congr 1
      ring
    calc
      _ = J * H ^ 2 * Y ^ 2 * (l ^ M * l ^ (-(2 * A + 3 * M + 14))) := by dsimp [J]; ring
      _ = J * H ^ 2 * Y ^ 2 * (l ^ (-A - M - 7)) ^ 2 := by rw [hp]
      _ ≤ J ^ 2 * H ^ 2 * Y ^ 2 * (l ^ (-A - M - 7)) ^ 2 := by
        gcongr
        nlinarith
      _ = _ := by ring
  have hroot := (Real.sqrt_le_iff).mpr ⟨hZ, hsq⟩
  calc
    _ = (C₀ * Y * l ^ M) * Real.sqrt
        ((C₀ * Y * l ^ M) * (K * H ^ 2 * (C₁ * Y * l ^ (-(2 * A + 3 * M + 14))))) := by
      rw [Real.sqrt_mul hU]
      ring
    _ ≤ (C₀ * Y * l ^ M) * (J * H * Y * l ^ (-A - M - 7)) :=
      mul_le_mul_of_nonneg_left hroot hU
    _ = _ := by
      have hp : l ^ M * l ^ (-A - M - 7) = l ^ (-A - 7) := by
        rw [← Real.rpow_add hl]
        congr 1
        ring
      calc
        _ = C₀ ^ 2 * K * C₁ * H * Y ^ 2 * (l ^ M * l ^ (-A - M - 7)) := by dsimp [J]; ring
        _ = _ := by rw [hp]

/-- P0069 pages 8 and 9 displays 2.10 and 2.11, the exact expanded kernel
reduction leaf. CONDITIONAL ON the finite Schur, dyadic localization and
coefficient energy leaves. No direct admission occurs in this assembly. -/
theorem minor_kernel_reduction561 :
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
    (∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
        localMinorEnergy512 ε D x (b x) ζ ≤
          C * length512 ε x * Real.log x ^ (-L)) →
    ∀ A : ℝ, 0 < A → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        minorError512 ε D x (a x) (b x) ≤ C * scale512 ε A x := by
  intro B
  obtain ⟨ε₀, hε₀, hcoeff⟩ := leaf_coefficient_energies561 B
  obtain ⟨K, hK, hSchur⟩ := leaf_kernel_schur561
  obtain ⟨G, hG, hLoc⟩ := leaf_kernel_localization561
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro _h1 h2 _h3 _h4 _h5 hlocal A hA
  obtain ⟨M, C₀, hM, hC₀, henergy⟩ := hcoeff ε hε he a b h2
  have hθ : 0 < (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) :=
    mul_pos (by linarith) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  let L : ℝ := 2 * A + 3 * M + 14
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨D₀, hD₀⟩ := hlocal L hL
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hD₀ D hD
  let C₂ : ℝ := max C₁ 1
  let P : ℝ := K * C₀ ^ 2 * G * C₂
  let C : ℝ := max (max (max C₀ C₁) (max X 3)) P
  refine ⟨C, fun x hx => ?_⟩
  have hxC₀ : C₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hxC₁ : C₁ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  let H : ℝ := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
  let Y : ℝ := length512 ε x
  let U : ℝ := C₂ * Y * Real.log x ^ (-L)
  let W : ℝ := G * H ^ 2 * U
  have hH : 2 ≤ H := hX x hxX
  have hY : 0 ≤ Y := Real.rpow_nonneg hx0 _
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlocalU (ζ : ℝ) : localMinorEnergy512 ε D x (b x) ζ ≤ U := by
    calc
      _ ≤ C₁ * Y * Real.log x ^ (-L) := hC₁ x hxC₁ ζ
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hY) (Real.rpow_nonneg hlog.le _)
  have hweighted := hLoc ε D x (b x) hH U hU hlocalU
  have hbound := hSchur ε D x (a x) (b x) hH W hW hweighted
  have hE₁ : 0 ≤ longEnergy561 ε x (a x) := integral_nonneg fun _ => sq_nonneg _
  have hce : 0 ≤ C₀ * Y * Real.log x ^ M := by positivity
  calc
    minorError512 ε D x (a x) (b x) ≤
        K * longEnergy561 ε x (a x) * Real.sqrt (shortEnergy561 ε x (b x)) * Real.sqrt W := hbound
    _ ≤ K * (C₀ * Y * Real.log x ^ M) * Real.sqrt (C₀ * Y * Real.log x ^ M) * Real.sqrt W := by
      gcongr
      · exact (henergy x hxC₀).1
      · exact (henergy x hxC₀).2
    _ = K * ((C₀ * Y * Real.log x ^ M) * Real.sqrt (C₀ * Y * Real.log x ^ M) * Real.sqrt W) := by ring
    _ ≤ K * (C₀ ^ 2 * G * C₂ * H * Y ^ 2 * Real.log x ^ (-A - 7)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ K)
      exact kernel_log_absorption561 (by linarith) hY hlog hC₀ hC₂ hG
    _ = P * scale512 ε A x := by dsimp [P, scale512, H, Y]; ring
    _ ≤ C * scale512 ε A x := by
      apply mul_le_mul_of_nonneg_right (le_max_right _ _)
      unfold scale512
      positivity

end LeanLab.BHP1997.Decomp561e
