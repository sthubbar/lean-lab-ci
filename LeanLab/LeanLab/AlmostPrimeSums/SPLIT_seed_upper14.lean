import LeanLab.AlmostPrimeSums.Decomp616

/-!
AI wrote the Lean code. Goldbach is open.
Split of the sealed exponent-fourteen upper seed of Decomp616 into smaller leaves:
the strict-cutoff set identity, the half-range upper count on the first half of
the finite sifted sequence, and the reflection identity that pairs its two halves.
No existing statement is changed.
-/

open Filter Real Finset
noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp616
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- LEAF. Strict cutoff conversion. The sifted set at exponent fourteen is the
coprime interval filtered by the absence of every prime divisor p with
p at most N to the one fourteenth. This is the exact finite set identity that
translates the strict integer cutoff into the prime condition. -/
theorem leaf_sifted_fourteen_aset (N : ℕ) :
    Finite616.sifted N (cutoff N (14 : ℝ)) =
      (TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n)) := by
  sorry

/-- LEAF. Upper count on the first half of the sifted sequence. On indices with
2 n < N, the count of surviving pairs is at most half the printed coefficient
98.0011 times the main scale, up to any positive relative error. This is the
analytic upper sieve estimate restricted to the first half of the pair range. -/
theorem leaf_upper14_low (T : ℝ) (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
            ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) ≤
        (98.0011 + η) * M T N := by
  sorry

/-- LEAF. Reflection symmetry of the two halves. For every even N at least four,
the map n to N minus n pairs the surviving indices with 2 n < N and those with
not 2 n < N in the filtered set, so the two half-cardinalities are equal. -/
theorem leaf_sifted_fourteen_half_reflect {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n))).filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((((TogashiUchiyamaSection5.Aset N).filter (fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ n * (N - n))).filter (fun n => 2 * n < N)).card : ℝ) := by
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
      ¬ p ∣ n * (N - n))
  change (((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) =
    ((S.filter (fun n => 2 * n < N)).card : ℝ))
  norm_cast
  apply Finset.card_bij (fun a _ => N - a)
  · intro a ha
    have haH := Finset.mem_filter.mp ha
    have haS := Finset.mem_filter.mp haH.1
    have haA : a ∈ TogashiUchiyamaSection5.Aset N := haS.1
    have hPa : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
        ¬ p ∣ a * (N - a) := haS.2
    have hhigh : ¬ 2 * a < N := haH.2
    have ha_mem := (TogashiUchiyamaSection5.mem_Aset.mp haA)
    have hlt : a < N := TogashiUchiyamaSection5.lt_of_mem_Aset (by omega) haA
    have hcop : a.Coprime N := ha_mem.2.2
    have hc1 : (N - a).Coprime a :=
      (Nat.coprime_sub_self_left ha_mem.2.1).mpr hcop.symm
    have hc2 : (N - a).Coprime (a + (N - a)) :=
      (Nat.coprime_add_self_right).mpr hc1
    have hsum : a + (N - a) = N := by omega
    have hcop' : (N - a).Coprime N := by simpa [hsum] using hc2
    have hsub : N - (N - a) = a := by omega
    have hPa' : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
        ¬ p ∣ (N - a) * (N - (N - a)) := by
      intro p hp hle
      rw [hsub, Nat.mul_comm]
      exact hPa p hp hle
    have hne : 2 * a ≠ N := by
      intro h2
      have hdvd : a ∣ N := ⟨2, by omega⟩
      have hone := Nat.Coprime.eq_one_of_dvd hcop hdvd
      omega
    have hlow : 2 * (N - a) < N := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hPa'⟩, hlow⟩
    rw [TogashiUchiyamaSection5.mem_Aset]
    exact ⟨by omega, by omega, hcop'⟩
  · intro a ha b hb hab
    have haH := Finset.mem_filter.mp ha
    have hbH := Finset.mem_filter.mp hb
    have halt : a < N := TogashiUchiyamaSection5.lt_of_mem_Aset (by omega)
      (Finset.mem_filter.mp haH.1).1
    have hblt : b < N := TogashiUchiyamaSection5.lt_of_mem_Aset (by omega)
      (Finset.mem_filter.mp hbH.1).1
    change N - a = N - b at hab
    omega
  · intro b hb
    have hbL := Finset.mem_filter.mp hb
    have hbS := Finset.mem_filter.mp hbL.1
    have hbA : b ∈ TogashiUchiyamaSection5.Aset N := hbS.1
    have hPb : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
        ¬ p ∣ b * (N - b) := hbS.2
    have hblow : 2 * b < N := hbL.2
    have hb_mem := (TogashiUchiyamaSection5.mem_Aset.mp hbA)
    have hblt : b < N := TogashiUchiyamaSection5.lt_of_mem_Aset (by omega) hbA
    have hcop : b.Coprime N := hb_mem.2.2
    refine ⟨N - b, ?_, ?_⟩
    · have hc1 : (N - b).Coprime b :=
        (Nat.coprime_sub_self_left hb_mem.2.1).mpr hcop.symm
      have hc2 : (N - b).Coprime (b + (N - b)) :=
        (Nat.coprime_add_self_right).mpr hc1
      have hsum : b + (N - b) = N := by omega
      have hcop' : (N - b).Coprime N := by simpa [hsum] using hc2
      have hsub : N - (N - b) = b := by omega
      have hPa : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
          ¬ p ∣ (N - b) * (N - (N - b)) := by
        intro p hp hle
        rw [hsub, Nat.mul_comm]
        exact hPb p hp hle
      have hhigh : ¬ 2 * (N - b) < N := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hPa⟩, hhigh⟩
      rw [TogashiUchiyamaSection5.mem_Aset]
      exact ⟨by omega, by omega, hcop'⟩
    · omega

/-- The exponent-fourteen upper seed follows from the three leaves: rewrite the
strict sifted set through the cutoff leaf, split the finite set into its two
half-ranges, use the reflection leaf to equalize their cardinalities, and double
the half-range coefficient from 98.0011 to 196.0022. -/
theorem seed_upper14_split (T : ℝ) (hT : 0 < T) (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) : Upper T 14 196.0022 := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  filter_upwards [leaf_upper14_low T hT hTpaper (η / 2) hη2,
    eventually_ge_atTop 4] with N hup hN4 he
  have hupN := hup he
  rw [leaf_sifted_fourteen_aset N]
  let S : Finset ℕ := (TogashiUchiyamaSection5.Aset N).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 14) →
      ¬ p ∣ n * (N - n))
  change (S.card : ℝ) ≤ (196.0022 + η) * M T N
  have href := leaf_sifted_fourteen_half_reflect he hN4
  have hsplit : ((S.filter (fun n => 2 * n < N)).card : ℝ) +
      ((S.filter (fun n => ¬ 2 * n < N)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun n => 2 * n < N))
  rw [href] at hsplit
  have hupS : (((S.filter (fun n => 2 * n < N)).card : ℝ)) ≤
      (98.0011 + η / 2) * M T N := by
    simpa only [S] using hupN
  have h2 : (S.card : ℝ) = 2 * ((S.filter (fun n => 2 * n < N)).card : ℝ) := by
    rw [← hsplit]
    ring
  have hcoef : 2 * (98.0011 + η / 2) = (196.0022 + η) := by ring
  rw [h2]
  have hstep : 2 * (((S.filter (fun n => 2 * n < N)).card : ℝ)) ≤
      2 * ((98.0011 + η / 2) * M T N) := by linarith
  calc 2 * (((S.filter (fun n => 2 * n < N)).card : ℝ))
      ≤ 2 * ((98.0011 + η / 2) * M T N) := hstep
    _ = (196.0022 + η) * M T N := by
        rw [← mul_assoc, hcoef]

end LeanLab.AlmostPrimeSums.Decomp616
