/-
P0059 Kadiri and Lumley 2014, arXiv 1407.7902v1, page 2 Corollary 1.2 and its proof on page 13,
page 9 Theorem 2.7 display 2.64 at the Table 2 rows log 4e18 and 60. ROUTE BURST S1
burst-20261209, KEEP GOING unit S1-03: the Palomar entry PalomarEntry.corollary1_2_of_inputs
with its two display 2.64 hypotheses h0 and h60 discharged by
EndpointPhase772.table_endpoint_budget_of_rosser_height, as Row59Budget.lean does at row 59.
The result is Corollary 1.2 CONDITIONAL ON five cited inputs only: the even Goldbach
verification to 4e18 of Oliveira e Silva, Herzog and Pardi 2014, Montgomery and Vaughan 1973
Theorem 2, Dusart 2010 Theorem 5.2, Platt and Trudgian 2021 Theorem 1 and Rosser 1941 Theorem 19.
Compare TableTwoInclusive796.corollary1_2_of_original_verifications, which uses Platt 2011 at
height 3.061e10 and the Kadiri 2005 zero free region instead of the 3e12 height.
No sorry, no new axiom. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Row59Budget

namespace LeanLab.KadiriLumley2014.PalomarPublished

open Real Set MeasureTheory
open LeanLab.KadiriLumley2014.Task64 LeanLab.KadiriLumley2014.Task92
open LeanLab.KadiriLumley2014.Task259 LeanLab.KadiriLumley2014.Task399

/-- Display 2.64 with the true zero sum at a printed Table 2 row, from the two published
statements in their cited form, the proof of Row59Budget.row59_endpoint_budget_published for any
row. CONDITIONAL ON PlattTrudgianHeight and RosserTheorem19. -/
theorem endpoint_budget_published {r : PrintedRow} (hr : r ∈ tableTwo)
    (hPT : Row59Budget.PlattTrudgianHeight) (hR : Row59Budget.RosserTheorem19) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) *
          tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) :=
  table_endpoint_budget_of_rosser_height hr
    (fun z hz h0 h1 hp ht => hPT z hz h0 h1 hp (ht.trans (by norm_num)))
    (rosserCountBound_of_inclusive (fun T hT => by
      rw [inclusiveCount_eq_tsum_zeta_order]
      exact hR T hT))

/-- Page 2 Corollary 1.2: every odd n with 5 < n < 1966196911 * 4 * 10^18 is a sum of three
primes. CONDITIONAL ON the five cited inputs hEven, hMV, hDus, hPT and hR named above. -/
theorem corollary1_2_of_published_inputs (hEven : EvenGoldbachUpTo (4 * 10 ^ 18))
    (hMV : LeanLab.RamareSaouter2003.Thm4Parts.MVBrunTitchmarsh)
    (hDus : ∀ t : ℝ, 122568683 ≤ t →
      |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2)
    (hPT : Row59Budget.PlattTrudgianHeight) (hR : Row59Budget.RosserTheorem19) :
    ∀ n : ℕ, Odd n → 5 < n → n < 1966196911 * (4 * 10 ^ 18) → IsTernarySum n :=
  PalomarEntry.corollary1_2_of_inputs hEven hMV hDus
    (endpoint_budget_published (by decide +kernel) hPT hR)
    (endpoint_budget_published (by decide +kernel) hPT hR)

end LeanLab.KadiriLumley2014.PalomarPublished
