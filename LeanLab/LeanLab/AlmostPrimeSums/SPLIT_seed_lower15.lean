import LeanLab.AlmostPrimeSums.Decomp616
import LeanLab.AlmostPrimeSums.SPLIT_seed_lower10

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-fifteen lower seed of Decomp616 into smaller leaves:
the strict-cutoff set identity, the half-range lower count on the first half of
the finite sifted sequence, and the reflection identity that pairs its two halves.
No existing statement is changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- LEAF. Strict cutoff conversion. The sifted set at exponent fifteen is the
coprime interval filtered by the absence of every prime divisor p with
p at most N to the one fifteenth. This is the exact finite set identity that
translates the strict integer cutoff into the prime condition. -/
theorem leaf_sifted_fifteen_as_aset (N : ℕ) :
    Finite616.sifted N (cutoff N (15 : ℝ)) =
      (TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n)) := by
  rw [Finite616.sifted, TogashiUchiyamaSection5.Aset]
  apply Finset.filter_congr
  intro n hn
  simp only [LeanLab.BakerHarmanPintz1997.Rough]
  constructor
  · intro hr p hp hple
    apply hr p hp
    have hiff : (p : ℝ) ≤ (N : ℝ) ^ (1 / (15 : ℝ)) ↔ (p : ℝ) ^ (15 : ℝ) ≤ N := by
      rw [one_div]
      exact Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg N)
        (by norm_num : (0 : ℝ) < 15)
    exact (cutoff_prime_iff N p (by norm_num : (0 : ℝ) < 15)).mpr (hiff.mp hple)
  · intro hr p hp hlt
    have hpow := (cutoff_prime_iff N p (by norm_num : (0 : ℝ) < 15)).mp hlt
    have hiff : (p : ℝ) ≤ (N : ℝ) ^ (1 / (15 : ℝ)) ↔ (p : ℝ) ^ (15 : ℝ) ≤ N := by
      rw [one_div]
      exact Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg N)
        (by norm_num : (0 : ℝ) < 15)
    exact hr p hp (hiff.mpr hpow)

private theorem sifted_fifteen_half_reflect_l15x7 {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) → ¬ p ∣ n * (N - n)
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter P
  have hmemS : ∀ n ∈ S, n ∈ TogashiUchiyamaSection5.Aset N ∧ P n := by
    intro n hn; simpa only [S, mem_filter] using hn
  have hltN : ∀ n ∈ S, n < N := by
    intro n hn
    obtain ⟨hnA, _⟩ := hmemS n hn
    simp only [TogashiUchiyamaSection5.Aset, mem_filter, mem_Icc] at hnA
    obtain ⟨⟨hn1, hnN⟩, hcop⟩ := hnA
    have hne : n ≠ N := by
      intro he
      subst n
      have hg : N.gcd N = 1 := hcop
      rw [Nat.gcd_self] at hg
      omega
    omega
  have hsym : ∀ n ∈ S, N - n ∈ S := by
    intro n hn
    obtain ⟨hnA, hP⟩ := hmemS n hn
    have hnlt := hltN n hn
    simp only [TogashiUchiyamaSection5.Aset, mem_filter, mem_Icc] at hnA
    obtain ⟨⟨hn1, hnN⟩, hcop⟩ := hnA
    have hsub1 : 1 ≤ N - n := by omega
    have hsubN : N - n ≤ N := by omega
    have hcop' : (N - n).Coprime N := by
      exact (Nat.coprime_self_sub_left hnlt.le).mpr hcop
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [TogashiUchiyamaSection5.Aset, mem_filter, mem_Icc]
      exact ⟨⟨hsub1, hsubN⟩, hcop'⟩
    · intro p hp hple
      have hPeq : (N - n) * (N - (N - n)) = n * (N - n) := by
        rw [Nat.sub_sub_self hnlt.le, Nat.mul_comm]
      rw [hPeq]
      exact hP p hp hple
  have hmap : ∀ n ∈ S.filter (fun n => ¬ 2 * n < N),
      N - n ∈ S.filter (fun n => 2 * n < N) := by
    intro n hn
    obtain ⟨hnS, hnot⟩ := mem_filter.mp hn
    have hnlt := hltN n hnS
    have hge : N ≤ 2 * n := by omega
    have hgt : N < 2 * n := by
      refine lt_of_le_of_ne hge ?_
      intro heq
      obtain ⟨hnA, _⟩ := hmemS n hnS
      simp only [TogashiUchiyamaSection5.Aset, mem_filter, mem_Icc] at hnA
      have hcop := hnA.2
      have hn1 : n = 1 := by
        rw [heq] at hcop
        have hdvd : n ∣ n.gcd (2 * n) := Nat.dvd_gcd dvd_rfl (Nat.dvd_mul_left n 2)
        rw [hcop.gcd_eq_one] at hdvd
        exact Nat.dvd_one.mp hdvd
      subst n
      omega
    refine mem_filter.mpr ⟨hsym n hnS, ?_⟩
    have hsub : N - (N - n) = n := Nat.sub_sub_self hnlt.le
    omega
  have hinj : ∀ a ∈ S.filter (fun n => ¬ 2 * n < N),
      ∀ b ∈ S.filter (fun n => ¬ 2 * n < N), N - a = N - b → a = b := by
    intro a ha b hb hab
    have halt := hltN a (mem_filter.mp ha).1
    have hblt := hltN b (mem_filter.mp hb).1
    omega
  have hsurj : ∀ m ∈ S.filter (fun n => 2 * n < N),
      ∃ n, ∃ (_ : n ∈ S.filter (fun n => ¬ 2 * n < N)), N - n = m := by
    intro m hm
    obtain ⟨hmS, hmlt⟩ := mem_filter.mp hm
    have hmltN := hltN m hmS
    refine ⟨N - m, ?_, ?_⟩
    · refine mem_filter.mpr ⟨hsym m hmS, ?_⟩
      omega
    · exact Nat.sub_sub_self hmltN.le
  have hcard := Finset.card_bij (fun n _ => N - n) hmap hinj hsurj
  change ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((S.filter (fun n => 2 * n < N)).card : ℝ)
  exact_mod_cast hcard

/-- LEAF. Lower count on the first half of the sifted sequence. On indices with
2 n < N, the count of surviving pairs is at least half the printed coefficient
112.49985 times the main scale, up to any positive relative error. This is the
analytic lower sieve estimate restricted to the first half of the pair range. -/
theorem leaf_lower15_low (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      112.49985 * M T N ≤
        ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
              ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) +
          η * M T N := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  filter_upwards [seed_lower10_step_lower15 T hT hTpaper (η / 2) hη2,
    eventually_ge_atTop 4, section5_size_inputs hT hη] with N hlow hN4 hsize he
  have hlowN := hlow he
  rw [leaf_sifted_fifteen_as_aset N] at hlowN
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
      ¬ p ∣ n * (N - n))
  change (112.49985 : ℝ) * M T N ≤
    ((S.filter (fun n => 2 * n < N)).card : ℝ) + η * M T N
  have hlowS : (224.9997 : ℝ) * M T N ≤
      (S.card : ℝ) + η / 2 * M T N := by
    simpa only [S] using hlowN
  have href := sifted_fifteen_half_reflect_l15x7 he hN4
  have hsplitN := Finset.card_filter_add_card_filter_not (s := S) (p := fun n => 2 * n < N)
  have hsplit : ((S.filter (fun n => 2 * n < N)).card : ℝ) +
      ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsplitN
  have hrefS : ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) =
      ((S.filter (fun n => 2 * n < N)).card : ℝ) := by
    simpa only [S] using href
  rw [hrefS] at hsplit
  have hM : 0 ≤ M T N := by linarith [hsize.2]
  have hηM : (η / 2) * M T N ≤ η * M T N := by
    apply mul_le_mul_of_nonneg_right ?_ hM
    linarith
  have hdouble : (224.9997 : ℝ) * M T N =
      112.49985 * M T N + 112.49985 * M T N := by ring
  rw [hdouble, ← hsplit] at hlowS
  linarith

/-- LEAF. Reflection symmetry of the two halves. For every even N at least four,
the map n to N minus n pairs the surviving indices with 2 n < N and those with
not 2 n < N in the filtered set, so the two half-cardinalities are equal. -/
theorem leaf_sifted_fifteen_half_reflect {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
          ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) := by
  exact sifted_fifteen_half_reflect_l15x7 hN hN4

/-- The exponent-fifteen lower seed follows from the three leaves: rewrite the
strict sifted set through the cutoff leaf, split the finite set into its two
half-ranges, use the reflection leaf to equalize their cardinalities, and add
the two half-coefficients of the low-half count. -/
theorem seed_lower15_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Lower T 15 224.9997 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  filter_upwards [leaf_lower15_low T hT hTpaper (η / 2) hη2,
    eventually_ge_atTop 4] with N hlow hN4 he
  have hlowN := hlow he
  rw [leaf_sifted_fifteen_as_aset N]
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 15) →
      ¬ p ∣ n * (N - n))
  change (224.9997 : ℝ) * M T N ≤ (S.card : ℝ) + η * M T N
  have href := leaf_sifted_fifteen_half_reflect he hN4
  have hsplit : ((S.filter (fun n => 2 * n < N)).card : ℝ) +
      ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun n => 2 * n < N))
  have hrefS : ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) =
      ((S.filter (fun n => 2 * n < N)).card : ℝ) := by
    simpa only [S] using href
  rw [hrefS] at hsplit
  have hlowS : (112.49985 : ℝ) * M T N ≤
      ((S.filter (fun n => 2 * n < N)).card : ℝ) + η / 2 * M T N := by
    simpa only [S] using hlowN
  have hdouble : (224.9997 : ℝ) * M T N =
      112.49985 * M T N + 112.49985 * M T N := by ring
  rw [hdouble, ← hsplit]
  linarith

end LeanLab.AlmostPrimeSums.Decomp616
