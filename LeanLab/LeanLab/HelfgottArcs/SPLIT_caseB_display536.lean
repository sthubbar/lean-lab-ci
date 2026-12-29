import LeanLab.HelfgottArcs.Decomp119LeavesIIS124CaseB

namespace LeanLab.HelfgottArcs.Decomp119LeavesIIS124CaseB
open LeanLab.HelfgottArcs.Decomp119
open Real Filter
open scoped Topology

/-- LEAF: the Type II estimate with the second parameter choice at theta = exp 2,
bounding ‖II α x‖ by the displayed expression in terms of q', δ', Nat.totient q',
U, V and the four constants, before the substitution of the worst-case bounds. -/
theorem caseB_estimate536 (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hb1 : 8 < |δ'|) (hb2 : 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q') :
    ‖II α x‖ ≤
      (let y : ℝ := x ^ ((1 : ℝ) / 3) / 6
       let Q : ℝ := x / U x
       let V : ℝ := x ^ ((1 : ℝ) / 3) / 3
       let κ2 : ℝ := 1.93768
       let κ6 : ℝ := 0.60428
       let κ7 : ℝ := 0.1281
       let κ9 : ℝ := 3.9086
       let q : ℝ := (q' : ℝ)
       let d : ℝ := |δ'|
       let φ : ℝ := (Nat.totient q' : ℝ)
       let ρ : ℝ := q / Q
       2 * x / Real.sqrt (d * φ) *
           Real.sqrt ((Real.log (x / (U x * Real.exp 2 * d * q)) +
               Real.log (3 * d * q / 8) * Real.log (Real.log (8 * x / (3 * U x * d * q)) /
                 Real.log (8 * Real.exp 2 / 3))) *
             (κ6 * Real.log (x / (U x * Real.exp 2 * d * q)) + 2 * κ7)) +
         2 * κ2 / 3 * (x / Real.sqrt (2 * d * q) + x / 4 / Real.sqrt (Q - q)) *
           (Real.log (Real.exp 2 * d * q) ^ ((3 : ℝ) / 2) - Real.log V ^ ((3 : ℝ) / 2)) +
         (κ2 / Real.sqrt (2 * (1 - ρ)) *
             (Real.sqrt (Real.log V) + Real.sqrt (1 / Real.log V)) + κ9) *
           (x / Real.sqrt V) +
         κ2 * Real.sqrt (q / φ) * Real.sqrt (Real.log (Real.exp 2 * d * q)) *
           (x / Real.sqrt (U x))) := by
  sorry

/-- LEAF: the elementary substitution of the worst-case parameter bounds into the
Type II estimate, using |δ'| > 8, 8y < |δ'| q', q' ≤ y, |δ'| q' ≤ U,
q'/Nat.totient q' ≤ frakF y, and the monotonicity or the termwise slack needed to
reach the case b display. -/
theorem caseB_display_from_536 (x : ℝ) (q' : ℕ) (δ' : ℝ)
    (hx : 2.16e20 ≤ x) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hb1 : 8 < |δ'|) (hb2 : 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')
    (hy : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6)
    (htot : (q' : ℝ) / (Nat.totient q' : ℝ) ≤ frakF (x ^ ((1 : ℝ) / 3) / 6)) :
    (let y : ℝ := x ^ ((1 : ℝ) / 3) / 6
       let Q : ℝ := x / U x
       let V : ℝ := x ^ ((1 : ℝ) / 3) / 3
       let κ2 : ℝ := 1.93768
       let κ6 : ℝ := 0.60428
       let κ7 : ℝ := 0.1281
       let κ9 : ℝ := 3.9086
       let q : ℝ := (q' : ℝ)
       let d : ℝ := |δ'|
       let φ : ℝ := (Nat.totient q' : ℝ)
       let ρ : ℝ := q / Q
       2 * x / Real.sqrt (d * φ) *
           Real.sqrt ((Real.log (x / (U x * Real.exp 2 * d * q)) +
               Real.log (3 * d * q / 8) * Real.log (Real.log (8 * x / (3 * U x * d * q)) /
                 Real.log (8 * Real.exp 2 / 3))) *
             (κ6 * Real.log (x / (U x * Real.exp 2 * d * q)) + 2 * κ7)) +
         2 * κ2 / 3 * (x / Real.sqrt (2 * d * q) + x / 4 / Real.sqrt (Q - q)) *
           (Real.log (Real.exp 2 * d * q) ^ ((3 : ℝ) / 2) - Real.log V ^ ((3 : ℝ) / 2)) +
         (κ2 / Real.sqrt (2 * (1 - ρ)) *
             (Real.sqrt (Real.log V) + Real.sqrt (1 / Real.log V)) + κ9) *
           (x / Real.sqrt V) +
         κ2 * Real.sqrt (q / φ) * Real.sqrt (Real.log (Real.exp 2 * d * q)) *
           (x / Real.sqrt (U x))) ≤ caseBDisplay x := by
  sorry

/-- LEAF: the totient bound q'/Nat.totient q' ≤ frakF y for 1 ≤ q' ≤ y and
x ≥ 2.16e20 with y = x^(1/3)/6, including the small cases q' = 1 and q' = 2. -/
theorem caseB_totient_bound (x : ℝ) (hx : 2.16e20 ≤ x) (q' : ℕ) (hq1 : 1 ≤ q')
    (hy : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    (q' : ℝ) / (Nat.totient q' : ℝ) ≤ frakF (x ^ ((1 : ℝ) / 3) / 6) := by
  sorry

/-- Assembly of the case b display leaf from the three smaller leaves, exact
parent statement. -/
theorem caseB_display536_split (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hb1 : 8 < |δ'|) (hb2 : 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')
    (hy : (q' : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    ‖II α x‖ ≤ caseBDisplay x := by
  have h1 := caseB_estimate536 x α hx a' q' δ' h2α hg hq1 hδ hb1 hb2
  have htot := caseB_totient_bound x hx q' hq1 hy
  exact le_trans h1 (caseB_display_from_536 x q' δ' hx hq1 hδ hb1 hb2 hy htot)

end LeanLab.HelfgottArcs.Decomp119LeavesIIS124CaseB
