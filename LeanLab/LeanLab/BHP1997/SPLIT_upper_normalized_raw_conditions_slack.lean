/-
Split of the OPEN target `upper_normalized_raw_conditions_slack` of UpperShortC165Leaves into two
leaves: the bounded slowly varying rescaling of the raw short weight together with the short
distribution condition for the normalized coefficient at the slack density, and the transfer from
that distribution condition to the short mean square condition for the same rescaling and the same
slack density. The new file imports only LeanLab.BHP1997.UpperShortC165Leaves, adds no definition,
and leaves the sealed statement untouched. The assembly
`upper_normalized_raw_conditions_slack_split` has the statement of the target verbatim. Since
2026-11-21 it is proved by `upslack_route` of Prep1121UpslackRoute, which follows the paper's own
route for b1 on page 53, and no longer uses the two leaves below.
QUESTION, audit burst-20261122 unit P1122-0104: the transfer leaf
`upper_slack_split_mean_square_transfer` is unfaithful to P0069 and is kept only as history; no
declaration in the lab uses it. See notes/burst-20261122/BHP1997-0104.md.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperShortC165Leaves
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 pages 3 and 53. The positive local Buchstab profile supplies a
bounded rescaling with the eventual lower bound and the slack prefix estimate. -/
theorem upper_slack_rescaled_distribution_of_buchstab
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε + δ)
        (upperNormCoeff ε lam) := by
  obtain ⟨D, c, K, hc, hD, hLip, hconv, hmain⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε + δ
  obtain ⟨hb, hlo⟩ := upper_slack_factor_exists (v := v) hc hD (hconv δ hδ)
  exact ⟨fun x m => v / D x m, |v| / c, hb, hlo,
    upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hmain⟩

/-- LEAF: P0069 page 53 with display 5.17 on page 51, the rescaling step only. There are `lam` and
`Lambda` with `|lam x m| <= Lambda` for all `x` and `m`, with `lam` at least one on `rightInterval eps
x` from some `X` on, and the short distribution condition at the slack density, that is the
reciprocal-log main term plus the deleted integral plus the slack delta. The raw weight follows the
reciprocal of the logarithm of the local size while the condition asks for a constant density, so the
factor carries the ratio and the uniform short character sum estimate supplies the saving that
absorbs the slack. No second moment clause is asked, which is what makes this leaf weaker than the
target. -/
theorem upper_slack_split_rescaled_short_distribution
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  exact upper_slack_rescaled_distribution_of_buchstab hω hz hε hε8 hδ

/-- LEAF: the short mean square condition follows from the short distribution condition for the
normalized coefficient, with the same rescaling, the same density and the same slack delta. Once the
centered short character sums over every window of the right interval are uniformly small, the
second moment over the second-moment-exceptional characters is bounded by the same quantity, those
exceptional characters being the ones where a windowed sum is atypically large, and their number is
then bounded by a saving in the modulus. This leaf keeps the rescaling fixed by taking it as an
argument, so it asks for the transfer only and never for the existence of the rescaling, which is
what makes it weaker than the target. QUESTION, audit burst-20261122 unit P1122-0104: unfaithful.
It derives page 3 condition iv, display 1.9 at every modulus up to Q, from condition iii, display 1.8
at moduli up to a power of log x only, for an arbitrary `lam`. P0069 never argues this way: 1.9 for
b1 comes from Lemma 29 on page 43 applied to 5.1 and 5.2, see page 53. The exact sealed implication is refuted by
`upper_slack_split_mean_square_transfer_false_task794` in RefuteUpperSlackTransferTask794.
The active assembly uses `upslack_route`. -/
theorem upper_slack_split_mean_square_transfer
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) :
    Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  sorry

/-- The target `upper_normalized_raw_conditions_slack` of UpperShortC165Leaves, verbatim. Rerouted
to `upslack_route` of Prep1121UpslackRoute, the page 53 route through Lemmas 29, 33 and 34; the two
leaves above are no longer used, see the QUESTION in the file header. The target declaration is not
used. -/
theorem upper_normalized_raw_conditions_slack_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) ∧
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  exact upslack_route h4 h9 hω hz hε hε8 hδ

end LeanLab.BHP1997.DecompC165d
