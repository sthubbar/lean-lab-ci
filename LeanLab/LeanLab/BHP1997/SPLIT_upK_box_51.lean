/-
Pages 48 and 53. The dyadic box kept estimate is cut into its pieces: the partition of one
dyadic box of the kept part of k_m by the first arrangement in the region, the vanishing of
the four impossible arrangements, and one Lemma 33 application per remaining arrangement,
whose exceptional sets are recombined by an abstract union step.

The statement of the assembly theorem is textually identical to the leaf statement in
Prep1122KeptBoxes.lean, and the assembly is proved from the LEAF theorems of this file and
the proved Cauchy Schwarz and box count steps of that file. It does not use the leaf this
file splits, nor any theorem built on it. No new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122KeptBoxes

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Summing over the first index of a finite list of conditions: for P on Fin n, the indicator that some P g holds equals the sum over g of the indicator that g is the first index where P holds. This is the partition of the kept terms by their first arrangement, page 53. PROVED. -/
theorem upKS_first_sum {n : ℕ} (P : Fin n → Prop) (r : ℝ) :
    (∑ g : Fin n, if P g ∧ ∀ j < g, ¬ P j then r else 0) = if ∃ g, P g then r else 0 := by
  by_cases h : ∃ g, P g
  · rw [if_pos h]
    have hne : (Finset.univ.filter P).Nonempty := by
      obtain ⟨g, hg⟩ := h
      exact ⟨g, by simp [hg]⟩
    set g0 := (Finset.univ.filter P).min' hne with hg0def
    have hg0 : P g0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin : ∀ j < g0, ¬ P j := fun j hj hPj =>
      absurd (Finset.min'_le _ j (by simp [hPj])) (not_le.mpr hj)
    rw [Finset.sum_eq_single g0]
    · rw [if_pos ⟨hg0, hmin⟩]
    · intro g _ hgne
      rw [if_neg]
      rintro ⟨hPg, hlt⟩
      rcases lt_trichotomy g g0 with h1 | h1 | h1
      · exact hmin g h1 hPg
      · exact hgne h1
      · exact hlt g0 h1 hg0
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun g _ => if_neg fun hg => h ⟨g, hg.1⟩

/-- Page 53: upperPrimeCovered is the statement that one of the twelve arrangements of the exponents a, b, c lies in the Lemma 33 region of page 48, listed in the order of its definition. PROVED. -/
theorem upKS_covered_iff (ε a b c : ℝ) :
    upperPrimeCovered ε a b c ↔ ∃ g : Fin 12,
      upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
        (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) := by
  unfold upperPrimeCovered
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩, ⟨9, h⟩,
      ⟨10, h⟩, ⟨11, h⟩]
  · rintro ⟨g, hg⟩
    fin_cases g <;> simp_all

/-- LEAF: page 53, the first regrouping of one dyadic box of the kept part of k_m. The kept box coefficient for the box index i equals the sum over the twelve first arrangements g of the coefficient keeping only terms for which g is their first arrangement in the region. This is the identity partition step that lets each arrangement be handled by its own Lemma 33 application. -/
theorem upK_split_box_partition_51 (ε Y : ℝ) (i : ℕ × ℕ × ℕ) (m : ℕ) :
    (∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
      ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
          if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
              upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
                (Real.log p3 / Real.log Y)
            then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) =
      ∑ g : Fin 12,
        ∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
                    (Real.log p3 / Real.log Y)
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p3 _ => ?_
  set a := Real.log p1 / Real.log Y
  set b := Real.log p2 / Real.log Y
  set c := Real.log p3 / Real.log Y
  by_cases hB : (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i
  · simp only [hB, true_and]
    rw [upKS_first_sum (fun g : Fin 12 =>
      upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
        (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g)), upKS_covered_iff]
    split_ifs <;> rfl
  · simp only [hB, false_and, ite_false, Finset.sum_const_zero]

/-- LEAF: page 53, the four impossible arrangements of the region list: for g = 1, 3, 5, 7 the ordered pair puts the smaller exponent first, the region requires the second exponent at most the first, and p3 < p2 < p1 rules the pair out. The g-piece of the kept box coefficient is therefore the zero sum. -/
theorem upK_split_box_vanish_51 (ε Y : ℝ) (hY : 1 < Y) (i : ℕ × ℕ × ℕ) (g : Fin 12)
    (hg : g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 7) (m : ℕ) :
    (∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
      ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
          if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
              (fun a b c : ℝ =>
                upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                  (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                ∀ j < g, ¬ upperPairRegion ε
                  (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                  (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
                (Real.log p3 / Real.log Y)
            then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun p1 hp1 => Finset.sum_eq_zero fun p2 hp2 =>
    Finset.sum_eq_zero fun p3 hp3 => ?_
  rw [if_neg]
  rintro ⟨_, hG, _⟩
  have hp1' := Finset.mem_filter.mp hp1
  have hp2' := Finset.mem_filter.mp hp2
  have hp3' := Finset.mem_filter.mp hp3
  have h3prime : (2 : ℝ) ≤ p3 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp3'.1).two_le
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hc0 : 0 < Real.log p3 / Real.log Y :=
    div_pos (Real.log_pos (by linarith)) hlY
  have hcb : Real.log p3 / Real.log Y < Real.log p2 / Real.log Y :=
    div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hp3'.2.2) hlY
  have hba : Real.log p2 / Real.log Y < Real.log p1 / Real.log Y :=
    div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hp2'.2.2) hlY
  rcases hg with rfl | rfl | rfl | rfl <;> simp only [upperPairRegion] at hG <;>
    simp at hG <;> linarith [hG.1]

/-- Page 53, the union of the exceptional sets of the separate Lemma 33 applications, in abstract form. For a finite family of arrangements g with V g, each with its own exceptional set F g of at most C_g K in size and its own bound C_g R for a sum of nonnegative terms over the characters outside F g, the union of the F g serves all g at once, with one constant. PROVED. -/
theorem upKS_union_exc {ι : Type} [Fintype ι] (V : ι → Prop) [DecidablePred V]
    (Q : ℝ → ℕ) (K : ℝ → ℝ → ℕ → ℝ) (R : ℝ → ℝ → ℕ → ℝ)
    (Φ : ι → ℕ × ℕ × ℕ → ℝ → (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hK : ∀ A x q, 1 ≤ x → 0 ≤ K A x q) (hR : ∀ A' x q, 1 ≤ x → 0 ≤ R A' x q)
    (hΦ : ∀ g i x q χ, 1 ≤ x → 0 ≤ Φ g i x q χ)
    (h : ∀ g, V g → ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ Q x → ((E A x q).card : ℝ) ≤ C * K A x q ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            Φ g i x q χ ≤ C * R A' x q) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ Q x → ((E A x q).card : ℝ) ≤ C * K A x q ∧
        ∀ i : ℕ × ℕ × ℕ, ∀ g, V g →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            Φ g i x q χ ≤ C * R A' x q := by
  have h' : ∀ g, ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), V g →
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ Q x → ((E A x q).card : ℝ) ≤ C * K A x q ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            Φ g i x q χ ≤ C * R A' x q := by
    intro g
    by_cases hg : V g
    · obtain ⟨E, hE⟩ := h g hg
      exact ⟨E, fun _ => hE⟩
    · exact ⟨fun _ _ _ => ∅, fun h' => absurd h' hg⟩
  choose F hF using h'
  refine ⟨fun A x q => (Finset.univ.filter V).biUnion fun g => F g A x q,
    fun A hA A' hA' => ?_⟩
  have hC : ∀ g, ∃ C : ℝ, V g → ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ Q x → ((F g A x q).card : ℝ) ≤ C * K A x q ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ F g A x q).filter (· ≠ 1),
            Φ g i x q χ ≤ C * R A' x q := by
    intro g
    by_cases hg : V g
    · obtain ⟨C, hC⟩ := hF g hg A hA A' hA'
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h' => absurd h' hg⟩
  choose Cg hCg using hC
  refine ⟨1 + ∑ g, |Cg g|, fun x hx q hq hqQ => ?_⟩
  have hS0 : 0 ≤ ∑ g, |Cg g| := Finset.sum_nonneg fun g _ => abs_nonneg _
  have hle : ∀ g, Cg g ≤ 1 + ∑ g, |Cg g| := fun g =>
    le_trans (le_abs_self _) (le_trans
      (Finset.single_le_sum (f := fun g => |Cg g|) (fun g _ => abs_nonneg _) (Finset.mem_univ g))
      (by linarith))
  have hx1 : 1 ≤ x := le_trans (by linarith) hx
  have hK0 := hK A x q hx1
  have hR0 := hR A' x q hx1
  constructor
  · calc (((Finset.univ.filter V).biUnion fun g => F g A x q).card : ℝ)
        ≤ ∑ g ∈ Finset.univ.filter V, ((F g A x q).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ g ∈ Finset.univ.filter V, |Cg g| * K A x q := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hgV := (Finset.mem_filter.mp hg).2
          exact le_trans ((hCg g hgV x (le_trans (hle g) hx) q hq hqQ).1)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hK0)
      _ ≤ ∑ g, |Cg g| * K A x q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun g _ _ => mul_nonneg (abs_nonneg _) hK0
      _ = (∑ g, |Cg g|) * K A x q := by rw [Finset.sum_mul]
      _ ≤ (1 + ∑ g, |Cg g|) * K A x q := mul_le_mul_of_nonneg_right (by linarith) hK0
  · intro i g hg
    have hgo := (hCg g hg x (le_trans (hle g) hx) q hq hqQ).2 i
    refine le_trans ?_ (le_trans hgo (mul_le_mul_of_nonneg_right (hle g) hR0))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun χ _ _ => hΦ g i x q χ hx1
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_biUnion, not_exists, not_and] at hχ ⊢
    exact ⟨fun h' => hχ.1 g hg h', hχ.2⟩

/-- LEAF: page 53 with Lemma 33 on page 48, display 5.1 page 43: ONE application of Lemma 33 to ONE fixed first arrangement g of the twelve, g not one of the impossible 1, 3, 5, 7, on every dyadic box of the kept part of k_m, with an exceptional set that may depend on g. One step of the kept part, split off so it can be attacked on its own. The removal of the cross conditions is implicit in this step, as is the pointwise region test. -/
theorem upK_split_one_group_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (g : Fin 12) (hg1 : g ≠ 1) (hg3 : g ≠ 3) (hg5 : g ≠ 5) (hg7 : g ≠ 7)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') := by
  sorry

/-- The dyadic box kept estimate assembled from its pieces: the union of the eight feasible
arrangement applications through the abstract union step, the vanishing of the four impossible
arrangements, the partition of the box coefficient by the first arrangement, and the proved
Cauchy Schwarz and box count steps of Prep1122KeptBoxes. The statement is textually identical to
the leaf statement this file splits; the proof runs through the LEAF theorems above. CONDITIONAL
on the same two hypotheses. -/
theorem upK_box_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i : ℕ × ℕ × ℕ,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε))) (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') := by
  -- one Lemma 33 application per feasible arrangement, unioned into one exceptional family
  have key := upKS_union_exc (fun g : Fin 12 => g ≠ 1 ∧ g ≠ 3 ∧ g ≠ 5 ∧ g ≠ 7) (sieveQ ε)
    (fun A x q => (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (fun A' x q => (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A'))
    (fun g i x q χ =>
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
    (by intro A x q hx; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hx) _))
    (by intro A' x q hx
        have hx0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hx) _))
    (by intro g i x q χ hx
        have hx0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
        refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
        positivity)
    (fun g hg => by
      obtain ⟨E, hE⟩ := upK_split_one_group_51 h4 h9 g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hε hε8
      refine ⟨E, fun A hA A' hA' => ?_⟩
      obtain ⟨C, hC⟩ := hE A hA A' hA'
      refine ⟨C, fun x hx q hq hqQ => ?_⟩
      obtain ⟨h1, h2⟩ := hC x hx q hq hqQ
      exact ⟨by simpa only [mul_assoc] using h1, fun i => by simpa only [mul_assoc] using h2 i⟩)
  obtain ⟨E, hE⟩ := key
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  set D := max C 2 with hDdef
  refine ⟨max (max D 1) (144 * max D 0), fun x hx q hq hqQ => ?_⟩
  have hxC : D ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxD : C ≤ x := le_trans (le_max_left _ _) hxC
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hxC
  have hx0 : 0 < x := by linarith
  have hCout : 144 * max D 0 ≤ max (max D 1) (144 * max D 0) := le_max_right _ _
  have hCC : D ≤ max (max D 1) (144 * max D 0) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hqQpos : (0 : ℝ) < (q : ℝ) * (sieveQ ε x : ℝ) := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hQ1
    positivity
  have hT : 0 < x ^ (11 / 20 + ε) / ((q : ℝ) * (sieveQ ε x : ℝ)) := div_pos hY0 hqQpos
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLA : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0 _
  have hW : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by
    positivity
  obtain ⟨hcard0, hV⟩ := hC x hxD q hq hqQ
  have hDD : C ≤ D := le_max_left _ _
  rw [← mul_assoc] at hcard0
  have hcard : ((E A x q).card : ℝ) ≤ D * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    le_trans hcard0 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDD (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _))
  have hgg : ∀ i : ℕ × ℕ × ℕ, ∀ g : Fin 12,
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
                    ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        D * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
    intro i g
    by_cases hg : g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 7
    · have hY : 1 < x ^ (11 / 20 + ε) := Real.one_lt_rpow (by linarith) (by positivity)
      have hv := fun m => upK_split_box_vanish_51 ε (x ^ (11 / 20 + ε)) hY i g hg m
      simp only [hv, Complex.ofReal_zero, zero_mul, zero_div, Finset.sum_const_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        intervalIntegral.integral_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_right _ _)) hW) hLA
    · push Not at hg
      have h2 : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) :=
        hV i g hg
      rw [← mul_assoc] at h2
      exact le_trans h2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDD hW) hLA)
  refine ⟨le_trans hcard (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hL0 _)), fun i => ?_⟩
  have hJ : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    omega
  have hrw : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  upperPrimeCovered ε (Real.log p1 / Real.log (x ^ (11 / 20 + ε))) (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ∑ m ∈ rightInterval ε x, (∑ g : Fin 12, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q)) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    intro χ t
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [upK_split_box_partition_51 ε (x ^ (11 / 20 + ε)) i m, ← Finset.sum_mul]
    push_cast
    rfl

  calc _ = ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (∑ g : Fin 12, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q)) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hrw χ t]
    _ ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ((Finset.univ : Finset (Fin 12)).card : ℝ) * ∑ g : Fin 12,
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) :=
        Finset.sum_le_sum fun χ _ => upK_window_cs _ _ hJ _ hT (neg_le_self hY0.le)
    _ = ((Finset.univ : Finset (Fin 12)).card : ℝ) * ∑ g : Fin 12,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (((∑ p1 ∈ m.primeFactors.filter
            (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
              if (Nat.log 2 p1, Nat.log 2 p2, Nat.log 2 p3) = i ∧
                  (fun a b c : ℝ =>
                    upperPairRegion ε (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] g)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] g) ∧
                    ∀ j < g, ¬ upperPairRegion ε
                      (![a, b, a, c, b, c, a + b, c, a + c, b, b + c, a] j)
                      (![b, a, c, a, c, b, c, a + b, b, a + c, a, b + c] j))
                    (Real.log p1 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p2 / Real.log (x ^ (11 / 20 + ε)))
                    (Real.log p3 / Real.log (x ^ (11 / 20 + ε)))
                then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Finset.univ : Finset (Fin 12)).card : ℝ) * ∑ _g : Fin 12,
          D * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hgg i g) (Nat.cast_nonneg _)
    _ = 144 * D * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
    _ ≤ max (max D 1) (144 * max D 0) *
          (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hW) hLA
        exact le_trans (by linarith [le_max_left D 0]) hCout


end LeanLab.BHP1997.DecompC165d
