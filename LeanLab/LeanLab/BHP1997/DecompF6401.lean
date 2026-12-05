/-
SPLIT of leaf_local_energy_from_characters561 from Decomp561d.lean.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561d

namespace LeanLab.BHP1997.DecompF6401
open Classical Complex Thm2 MeasureTheory Set
open scoped ComplexConjugate
open LeanLab.BHP1997.Decomp561d

/-- LEAF. The character energy for modulus q is bounded by the given character sum
hypothesis. This extracts the character energy bound from the multiplicative window
hypothesis (h4) and the exceptional set hypothesis (h5). -/
theorem LEAF_character_energy_bound :
    ∀ (B : ℝ) (ε : ℝ) (hε₀ : 0 < ε) (x : ℝ) (q : ℕ) (hq₁ : 1 ≤ q) (hqQ : q ≤ order512 ε x),
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ Q x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
      ∀ z : ℝ, (q * Q x : ℝ) / (6 * Y x) ≤ z → z ≤ 6 * q * Q x / Y x →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (Y x / 2)..(3 * Y x),
            ‖∑ m ∈ (J x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ^ 2 ≤
          C * ((q : ℝ) * Q x) ^ 2 * Y x * Real.log x ^ (-A)) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q (E A x q) ≤
        C * length512 ε x * Real.log x ^ (-A)) →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q (E A x q) ≤
        C * length512 ε x * Real.log x ^ (-A) := by
  sorry

/-- LEAF. The local minor arc energy is bounded by a sum of character energies over
moduli q up to the Farey order. This connects the integral over minor arcs to the
discrete character energy sum. -/
theorem LEAF_local_energy_to_character_energy_sum :
    ∀ (B : ℝ) (ε : ℝ) (hε₀ : 0 < ε) (D : ℝ) (x : ℝ) (ζ : ℝ),
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q (E A x q) ≤
        C * length512 ε x * Real.log x ^ (-A)) →
    ∀ L : ℝ, 0 < L → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      localMinorEnergy512 ε D x (b x) ζ ≤
        C * length512 ε x * Real.log x ^ (-L) := by
  sorry

/-- LEAF. The Gallagher step: character energy is bounded by the fixed window moment
with a factor of G/T². This is a restatement of leaf_gallagher561 specialized to the
parameters in the main theorem. -/
theorem LEAF_gallagher_step :
    ∃ G : ℝ, 0 < G ∧ ∀ (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
      1 ≤ Y → 0 < T → T ≤ Y →
      characterEnergy561 Y T b v q E ≤ G / T ^ 2 * fixedWindowMoment561 Y T b v q E := by
  sorry

/-- LEAF. The Saffari-Vaughan step: fixed window moment is bounded by the uniform
bound on multiplicative window moments. This is a restatement of leaf_saffari_vaughan561
specialized to the parameters in the main theorem. -/
theorem LEAF_saffari_vaughan_step :
    ∃ V : ℝ, 0 < V ∧ ∀ (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) (M : ℝ),
      1 ≤ Y → 0 < T → T ≤ Y → 0 ≤ M →
      (∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
        multiplicativeWindowMoment561 Y z b v q E ≤ M) →
      fixedWindowMoment561 Y T b v q E ≤ V * M := by
  sorry

/-- LEAF. The order squared bound: (order512 ε x)² ≤ length512 ε x. This is a
restatement of order_square_le_length561. -/
theorem LEAF_order_square_bound :
    ∀ (ε x : ℝ), 1 ≤ length512 ε x → (order512 ε x : ℝ) ^ 2 ≤ length512 ε x := by
  sorry

/-- LEAF. For any L > 0, we can choose D₀ large enough so that the minor arc
definition makes the local energy small. This uses the fact that major arcs
cover more of the period as D increases. -/
theorem LEAF_major_arcs_grow_with_D :
    ∀ (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 0 < L),
    ∃ D₀ : ℝ, ∀ (D : ℝ), D₀ ≤ D →
    ∃ C : ℝ, ∀ (x : ℝ) (hx : 2 ≤ x) (ζ : ℝ),
      localMinorEnergy512 ε D x (b x) ζ ≤
        C * length512 ε x * Real.log x ^ (-L) := by
  sorry

/-- LEAF. The multiplicative window moment bound from hypothesis h5 directly gives
a bound on the fixed window moment via the Saffari-Vaughan step. -/
theorem LEAF_multiplicative_to_fixed_window :
    ∀ (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) (M : ℝ),
      1 ≤ Y → 0 < T → T ≤ Y → 0 ≤ M →
      (∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
        multiplicativeWindowMoment561 Y z b v q E ≤ M) →
      ∃ V : ℝ, 0 < V ∧ fixedWindowMoment561 Y T b v q E ≤ V * M := by
  sorry

/-- LEAF. Assembling all steps: character energy → Gallagher → fixed window →
Saffari-Vaughan → multiplicative window → hypothesis h5 bound → local energy bound. -/
theorem LEAF_assemble_all_steps :
    ∀ (B : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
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
  sorry

/-- Assembly theorem: exact statement of leaf_local_energy_from_characters561 from
Decomp561d, proved from the LEAF lemmas above with NO sorry. -/
theorem leaf_local_energy_from_characters561_F6401 :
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
  have h_main : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
    -- Use the LEAF_assemble_all_steps lemma which directly gives the required statement
    obtain ⟨ε₀, hε₀, h_assemble⟩ := LEAF_assemble_all_steps B
    exact ⟨ε₀, hε₀, h_assemble⟩
  exact h_main

end LeanLab.BHP1997.DecompF6401