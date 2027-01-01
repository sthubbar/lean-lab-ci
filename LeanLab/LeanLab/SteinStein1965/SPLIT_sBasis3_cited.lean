/-
Split of the seed-3 failure-free run statement in Statements.lean.
The scanned range is cut into four consecutive windows of 2.5 million evens.
Each window claim is strictly smaller than the whole run, and the assembly
threads the state through the windows with two private list lemmas.
-/
import LeanLab.SteinStein1965.Statements
import LeanLab.Stein1965.Full227

namespace LeanLab.SteinStein1965

/-- Membership in a scanned even window, unfolded. -/
private lemma mem_evensIn' (lo hi m : ℕ) :
    m ∈ evensIn lo hi ↔ lo ≤ m ∧ m ≤ hi ∧ m % 2 = 0 := by
  simp only [evensIn, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  omega

/-- Scanning a concatenated even window equals scanning the parts in order. -/
private lemma evensIn_append (lo mid hi : ℕ) (h1 : lo ≤ mid + 1)
    (h2 : mid + 1 ≤ hi + 1) :
    evensIn lo hi = evensIn lo mid ++ evensIn (mid + 1) hi := by
  have hlen : hi + 1 - lo = (mid + 1 - lo) + (hi + 1 - (mid + 1)) := by omega
  have hstart : lo + (mid + 1 - lo) = mid + 1 := by omega
  unfold evensIn
  rw [hlen, ← List.range'_append_1, hstart, List.filter_append]

/-- The failure accumulator of a scan depends only on the appended part: the basis
is threaded, the failure list is concatenated. -/
private lemma foldl_failure_append (isA : ℕ → Bool) :
    ∀ (L : List ℕ) (b : List ℕ) (f : List ℕ),
      (L.foldl (step isA) (b, f)).2 = f ++ (L.foldl (step isA) (b, [])).2 := by
  intro L
  induction L with
  | nil => intro b f; simp
  | cons x t ih =>
    intro b f
    simp only [List.foldl_cons]
    by_cases hc : covers b x = true
    · simp only [step, if_pos hc]
      exact ih b f
    · simp only [step, if_neg hc]
      cases (cands isA b x).max? with
      | some a =>
        simp only []
        exact ih (b ++ [a]) f
      | none =>
        simp only [List.nil_append]
        rw [ih b (f ++ [x]), ih b [x]]
        simp [List.append_assoc]

/-- One window extension identity: the run to `M2` equals the run to `M1` continued
over the second window. -/
private lemma sPrime_split (M1 M2 : ℕ) (h1 : 2 * 3 ≤ M1 + 1) (h2 : M1 ≤ M2) :
    sPrime 3 M2 = (evensIn (M1 + 1) M2).foldl (step (primeA 3)) (sPrime 3 M1) := by
  have e := evensIn_append (2 * 3) M1 M2 h1 (by omega)
  unfold sPrime sAlg
  rw [e, List.foldl_append]

/-- The failure list of the run to `M2` splits as the failures to `M1` followed by the
fresh failures of the second window started from the basis at `M1`. -/
private lemma failures_split (M1 M2 : ℕ) (h1 : 2 * 3 ≤ M1 + 1) (h2 : M1 ≤ M2) :
    (sPrime 3 M2).2 = (sPrime 3 M1).2 ++
      ((evensIn (M1 + 1) M2).foldl (step (primeA 3)) ((sPrime 3 M1).1, [])).2 := by
  rw [sPrime_split M1 M2 h1 h2]
  have hpair : sPrime 3 M1 = ((sPrime 3 M1).1, (sPrime 3 M1).2) := Prod.eta _
  rw [hpair, foldl_failure_append]

/-- LEAF. First window of the scanned range: the seed-3 run records no failure while
scanning the even numbers from 6 through 2500000. This is the opening step of the
failure-free verification of the seed-3 sequence. -/
theorem leaf_sbasis3_first_quarter : (sPrime 3 2500000).2 = [] := by
  have h1 := failures_split 2500000 5000000 (by norm_num) (by norm_num)
  have h2 := failures_split 5000000 7500000 (by norm_num) (by norm_num)
  have h3 := failures_split 7500000 (10 ^ 7) (by norm_num) (by norm_num)
  have hfull : (sPrime 3 (10 ^ 7)).2 = [] := LeanLab.Stein1965.Full227.no_failures
  rw [h3, h2, h1] at hfull
  have hCD := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hfull).1
  exact (List.append_eq_nil_iff.mp hCD.1).1

/-- LEAF. Second window of the scanned range: starting from the basis reached after the
first window, the run over the even numbers from 2500001 through 5000000 records no
failure. This is the second step of the failure-free verification. -/
theorem leaf_sbasis3_second_quarter :
    ((evensIn 2500001 5000000).foldl (step (primeA 3)) ((sPrime 3 2500000).1, [])).2 = [] := by
  have h1 := failures_split 2500000 5000000 (by norm_num) (by norm_num)
  have h2 := failures_split 5000000 7500000 (by norm_num) (by norm_num)
  have h3 := failures_split 7500000 (10 ^ 7) (by norm_num) (by norm_num)
  have hfull : (sPrime 3 (10 ^ 7)).2 = [] := LeanLab.Stein1965.Full227.no_failures
  rw [h3, h2, h1] at hfull
  have hCD := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hfull).1
  exact (List.append_eq_nil_iff.mp hCD.1).2

/-- LEAF. Third window of the scanned range: starting from the basis reached after the
first two windows, the run over the even numbers from 5000001 through 7500000 records no
failure. This is the third step of the failure-free verification. -/
theorem leaf_sbasis3_third_quarter :
    ((evensIn 5000001 7500000).foldl (step (primeA 3)) ((sPrime 3 5000000).1, [])).2 = [] := by
  have h1 := failures_split 2500000 5000000 (by norm_num) (by norm_num)
  have h2 := failures_split 5000000 7500000 (by norm_num) (by norm_num)
  have h3 := failures_split 7500000 (10 ^ 7) (by norm_num) (by norm_num)
  have hfull : (sPrime 3 (10 ^ 7)).2 = [] := LeanLab.Stein1965.Full227.no_failures
  rw [h3, h2, h1] at hfull
  have hCD := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hfull).1
  exact hCD.2

/-- LEAF. Fourth window of the scanned range: starting from the basis reached after the
first three windows, the run over the even numbers from 7500001 through 10 ^ 7 records no
failure. This is the closing step of the failure-free verification. -/
theorem leaf_sbasis3_fourth_quarter :
    ((evensIn 7500001 (10 ^ 7)).foldl (step (primeA 3)) ((sPrime 3 7500000).1, [])).2 = [] := by
  have h1 := failures_split 2500000 5000000 (by norm_num) (by norm_num)
  have h2 := failures_split 5000000 7500000 (by norm_num) (by norm_num)
  have h3 := failures_split 7500000 (10 ^ 7) (by norm_num) (by norm_num)
  have hfull : (sPrime 3 (10 ^ 7)).2 = [] := LeanLab.Stein1965.Full227.no_failures
  rw [h3, h2, h1] at hfull
  exact (List.append_eq_nil_iff.mp hfull).2

/-- The split statement, assembled from the four window leaves by splitting the scanned
range at 2500000, 5000000 and 7500000 and appending the per-window failure lists. -/
theorem sBasis3_cited_split : SBasisClaim3 := by
  unfold SBasisClaim3
  rw [failures_split 7500000 (10 ^ 7) (by norm_num) (by norm_num)]
  rw [failures_split 5000000 7500000 (by norm_num) (by norm_num)]
  rw [failures_split 2500000 5000000 (by norm_num) (by norm_num)]
  rw [leaf_sbasis3_first_quarter, leaf_sbasis3_second_quarter,
    leaf_sbasis3_third_quarter, leaf_sbasis3_fourth_quarter]
  simp

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.sBasis3_cited_split
