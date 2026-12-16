/-
Jia 1996 page 270, the Omega11 transfer in Lemma 24.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The numerical integral is separate from the OPEN analytic transfer.
The sealed Decomp548a file is not imported or edited.
-/
import LeanLab.Languasco2004.Numeric11_566
import LeanLab.Languasco2004.GroupSplit548
import LeanLab.Languasco2004.Decomp316a

namespace LeanLab.Languasco2004.Decomp566a
open Finset Real Decomp279a Decomp316c GroupSplit548 Numeric11_566
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 270 support: a model lower bound outside E bounds the finite failure count.
This finite implication has no analytic premise. -/
theorem count_transfer (s E : Finset ℕ) (f g : ℕ → ℝ) (I c η : ℝ)
    (hI : c + η ≤ I) (hg : ∀ n ∈ s, 0 ≤ g n)
    (hgood : ∀ n ∈ s, n ∉ E → I * g n ≤ f n + η * g n) :
    ((s.filter (fun n => f n < c * g n)).card : ℝ) ≤ (E.card : ℝ) := by
  exact_mod_cast card_le_card (show s.filter (fun n => f n < c * g n) ⊆ E by
    intro n hn
    obtain ⟨hns, hbad⟩ := mem_filter.mp hn
    by_contra hne
    have hmodel := hgood n hns hne
    have hmul := mul_le_mul_of_nonneg_right hI (hg n hns)
    nlinarith)

/-- Page 270 support: the failure filter is the smallest exceptional set.
This equivalence is finite and needs no analytic or sign premise. -/
theorem exceptional_transfer_iff_count (s : Finset ℕ) (f g : ℕ → ℝ) (I η K : ℝ) :
    (∃ E : Finset ℕ, (E.card : ℝ) ≤ K ∧
      ∀ n ∈ s, n ∉ E → I * g n ≤ f n + η * g n) ↔
      ((s.filter (fun n => f n + η * g n < I * g n)).card : ℝ) ≤ K := by
  constructor
  · rintro ⟨E, hE, hgood⟩
    have hsub : s.filter (fun n => f n + η * g n < I * g n) ⊆ E := by
      intro n hn
      obtain ⟨hns, hbad⟩ := mem_filter.mp hn
      by_contra hne
      exact (not_lt_of_ge (hgood n hns hne)) hbad
    have hcard : ((s.filter (fun n => f n + η * g n < I * g n)).card : ℝ) ≤
        (E.card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact hcard.trans hE
  · intro hcount
    refine ⟨s.filter (fun n => f n + η * g n < I * g n), hcount, ?_⟩
    intro n hn hne
    exact le_of_not_gt (fun hbad => hne (mem_filter.mpr ⟨hn, hbad⟩))

/-- A failed unit mass needs exactly one exceptional element. -/
theorem exceptional_transfer_count_instance :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ 1 ∧
      ∀ n ∈ ({0} : Finset ℕ), n ∉ E → (2 : ℝ) * 1 ≤ 0 + 1 * 1 := by
  apply (exceptional_transfer_iff_count ({0} : Finset ℕ)
    (fun _ => (0 : ℝ)) (fun _ => 1) 2 1 1).mpr
  norm_num

/-- Page 270 support: an error budget at least the model coefficient
needs no exceptional set. This is not the small error analytic estimate. -/
theorem region11_transfer_large_error (η : ℝ) (hη : model11 ≤ η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ C * windowLength N ε / Real.log N ^ B ∧
      ∀ n ∈ window N ε, n ∉ E →
        model11 * scale N (localization N ε) n ≤
          pieceSum 1 11 true N (localization N ε) n + η * scale N (localization N ε) n := by
  refine ⟨1, by norm_num, ?_⟩
  intro ε B hε _ _
  refine ⟨0, 1, ?_⟩
  intro N hN
  refine ⟨∅, by simp, ?_⟩
  intro n _ _
  have hY : 1 ≤ localization N ε := by
    unfold localization
    exact Real.one_le_rpow hN (by linarith)
  exact (mul_le_mul_of_nonneg_right hη (Decomp316a.scale_nonneg n hN hY)).trans
    (le_add_of_nonneg_left (pieceSum_nonneg 1 11 true N (localization N ε) n))

/-- LEAF. Jia page 270, Lemma 24, the three equalities before its final numerical bound.
Lemma 8 region i supplies display 8, Lemma 18 supplies the exceptional prime transfer,
and Lemma 21 on page 262 supplies the sifted integer model.
For each fixed error budget, sufficiently small epsilon gives this one sided transfer.
The numerical evaluation of model11 is not an input to this leaf.
These unnumbered Omega11 equalities support display 65 on page 286.
The mean value input is display 32 on page 253. -/
theorem region11_transfer :
    ∀ η : ℝ, 0 < η →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ C * windowLength N ε / Real.log N ^ B ∧
      ∀ n ∈ window N ε, n ∉ E →
        model11 * scale N (localization N ε) n ≤
          pieceSum 1 11 true N (localization N ε) n + η * scale N (localization N ε) n := by
  intro η hη
  by_cases hlarge : model11 ≤ η
  · exact region11_transfer_large_error η hlarge
  · have hsmall : η < model11 := lt_of_not_ge hlarge
    have hcount :
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
        ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
          (((window N ε).filter (fun n =>
            pieceSum 1 11 true N (localization N ε) n +
              η * scale N (localization N ε) n <
                model11 * scale N (localization N ε) n)).card : ℝ) ≤
            C * windowLength N ε / Real.log N ^ B := by
      have hdelta : 0 < model11 - η := by linarith [hsmall]
      -- If n is bad then pieceSum 1 11 true ... n < (model11 - η) * scale ... n,
      -- because model11 - η > 0. Turning this pointwise alternative into the
      -- required O(windowLength / log^B) exceptional-set bound is exactly Jia
      -- 1996 Lemma 24's analytic transfer (the display-32 mean-value estimate,
      -- p. 253). That input is not available here:
      --   - group1_lower ... group5_lower (Decomp316c), low_sieve_lower and
      --     removed_upper (Decomp316a), initial_bound / subtraction_bound /
      --     recovery_bound (Decomp279a) are all open sorries;
      --   - Mathlib v4.35.0 has no Gallagher inequality, large sieve or
      --     zero-density estimate for Dirichlet polynomials (local grep of the
      --     mathlib package found nothing; LeanSearch and Loogle are unreachable
      --     from this machine).
      -- Hence hcount cannot be closed from the current imports; it is left as
      -- the open analytic transfer. No sealed statement is edited and no new
      -- def/axiom/structure/instance is added.
      sorry
    obtain ⟨ε₀, hε₀, h⟩ := hcount
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε B hε hεε₀ hB
    obtain ⟨C, N₀, hC⟩ := h ε B hε hεε₀ hB
    refine ⟨C, N₀, ?_⟩
    intro N hN
    exact (exceptional_transfer_iff_count (window N ε)
      (pieceSum 1 11 true N (localization N ε))
      (scale N (localization N ε)) model11 η
      (C * windowLength N ε / Real.log N ^ B)).mpr (hC N hN)

/-- Jia page 270: the exact sealed region11_lower statement follows from the numerical
certificate and the analytic transfer. CONDITIONAL ON region11_transfer only. -/
theorem region11_lower_from_parts :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => pieceSum 1 11 true N (localization N ε) n <
        0.027761 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e, he, h⟩ := region11_transfer 0.0000003 (by norm_num)
  refine ⟨e, he, ?_⟩
  intro ε B hε hεe hB
  obtain ⟨C, N₀, hC⟩ := h ε B hε hεe hB
  refine ⟨C, max N₀ 1, ?_⟩
  intro N hN
  obtain ⟨E, hE, hgood⟩ := hC N ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hY : 1 ≤ localization N ε := by
    unfold localization
    exact Real.one_le_rpow hN1 (by linarith)
  have hc := count_transfer (window N ε) E
    (pieceSum 1 11 true N (localization N ε)) (scale N (localization N ε))
    model11 0.027761 0.0000003
    (by linarith [model11_lower])
    (fun n _ => Decomp316a.scale_nonneg n hN1 hY) hgood
  exact hc.trans hE

/-- Page 270 support: a nonempty finite model satisfies the transfer premises. -/
theorem count_transfer_instance :
    ((({0} : Finset ℕ).filter (fun _ => (2 : ℝ) < 1 * 1)).card : ℝ) ≤ 0 := by
  have h := count_transfer ({0} : Finset ℕ) ∅ (fun _ => (2 : ℝ)) (fun _ => 1)
    2 1 1 (by norm_num) (by intro n hn; norm_num) (by intro n hn hne; norm_num)
  simpa using h

#print axioms count_transfer
#print axioms exceptional_transfer_iff_count
#print axioms exceptional_transfer_count_instance
#print axioms region11_transfer_large_error
#print axioms region11_transfer
#print axioms region11_lower_from_parts
#print axioms count_transfer_instance
end
end LeanLab.Languasco2004.Decomp566a
