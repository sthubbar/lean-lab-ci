/-
P0059 arXiv 1407.7902v1, page 2 display 2.1 and page 9 Theorem 2.7 display 2.64.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.PositiveEnvelope807
import LeanLab.KadiriLumley2014.ZeroBudget259
import LeanLab.KadiriLumley2014.BrunTitchmarshMV

namespace LeanLab.KadiriLumley2014.Task807

open Real Set MeasureTheory Task64 Task92 Task259 Task301

/-- Theorem 2.7 for parameters where the upper interval length in the
Brun Titchmarsh term is greater than one. The certificate at X0 suffices at every larger X.
CONDITIONAL ON the named zero inputs, Costa Pereira and Montgomery Vaughan. -/
theorem prime_interval_of_positive_envelope {m : ℕ} {δ u X₀ X a T₁ σ c₁ c₂ c₃ D x : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ₁ : δ ≤ 0.0001) (hu : 0 < u) (hu₁ : u ≤ 0.0001)
    (hδu : δ = m * u) (hX₀ : Real.exp 38 ≤ X₀) (hX : X₀ ≤ X)
    (ha : 0 ≤ a) (ha₂ : a ≤ 1 / 2) (hgap : 1 < X₀ * (Real.exp u - 1))
    (hD : D = 1 / intervalFraction δ u a) (hx : Real.exp u * (X * (1 + δ * (1 - a))) = x)
    (hT₀ : 1132491 ≤ T₁) (hTH : T₁ ≤ 30610000000)
    (hσ : 3 / 5 < σ) (hσ₁ : σ < 1)
    (hHeight : VerifiedHeight 30610000000) (hLow : LowZeroData 1132491 2001052 11.637732363)
    (hZF : ZeroFreeRegion 5.69693) (hCount : RosserCountBound)
    (hDensity : DensityBound σ c₁ c₂ c₃) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hlog : Real.log X₀ < 5.69693 * m * (Real.log 30610000000) ^ 2)
    (hCosta : CostaEstimate) (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hCertificate : envelopeBudget m δ u X₀ a T₁ σ c₁ c₂ c₃ < 1 + δ / 2) :
    ∃ p : ℕ, p.Prime ∧ (1 - 1 / D) * x < p ∧ (p : ℝ) < x := by
  have hX₀10 : 10 < X₀ := by linarith [Real.add_one_le_exp (38 : ℝ)]
  have hX₀0 : 0 < X₀ := by linarith
  have hX0 : 0 < X := hX₀0.trans_le hX
  have hX38 : Real.exp 38 ≤ X := hX₀.trans hX
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hgapX : 1 < X * (Real.exp u - 1) :=
    hgap.trans_le (mul_le_mul_of_nonneg_right hX he.le)
  have hS := lemma2_5_positive m hm hX₀10 hT₀ hTH hσ hσ₁
    hHeight hLow hZF hCount hDensity hc₁ hc₂ hlog
  have hZ := lemma2_6_positive_certified hm hδ hδ₁ hu hu₁ hδu hX₀10 hT₀ hTH hσ hσ₁
    hHeight hLow hZF hCount hDensity hc₁ hc₂ hlog hS
  have hbase : normalizedBudget m δ u X₀ a < 1 + δ / 2 := by
    unfold normalizedBudget envelopeBudget at *
    linarith only [hZ, hCertificate]
  have hSum := absolute_zero_summable (by omega : 0 < m) hδ hu hX₀0
  have hBudget := normalizedBudget_lt_of_base m hδ.le hu hX₀0 hX ha ha₂ hgap hSum hbase
  have hMargin := (normalizedBudget_lt_iff m δ a hu hX0).mp hBudget
  have hLower := (smoothed_explicit_lower hm hδ hδ₁ hu hu₁ hX38).2
  have hPsi : (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt X +
      tailCoefficient δ u X * tailMass m a / (∫ t in (0 : ℝ)..1, weight m t) < psiAverage m δ u X := by
    linarith only [hMargin, hLower]
  have hTail := tail_bound_of_pointwise m hδ.le hX0.le ha ha₂
    (fun t ht => BrunTitchmarshMV.brun_titchmarsh_pointwise_of_MV hMV hδ.le hδ₁ hu hu₁ hX38 hgapX ht)
  have hPositive := central_positive_of_psi_margin hCosta m hδ.le hδ₁ hu.le hu₁ hX38 ha ha₂ hTail hPsi
  obtain ⟨p, hp, hlo, hhi⟩ := prime_of_smoothing hδ hu.le hX0 ha ha₂ hPositive
  have hB : 1 + δ * (1 - a) ≠ 0 := by
    have := mul_nonneg hδ.le (show 0 ≤ 1 - a by linarith)
    positivity
  have hLowEnd := lower_endpoint_identity (X := X) hB hD
  rw [hx] at hLowEnd hhi
  exact ⟨p, hp, by rwa [hLowEnd], hhi⟩

end LeanLab.KadiriLumley2014.Task807
