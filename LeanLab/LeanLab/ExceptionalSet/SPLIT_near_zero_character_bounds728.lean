import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

/-!
P0082 page 358 Lemma 3 and P0015 pages 364 to 366.
Parameterize the existing assemblies to use their deeper proof leaves.
The source assemblies keep their original headers and bodies.
No new analytic input is asserted here.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroBounds728
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (BPLemma3Hyp)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde mvWtilde)

/-- Assembly. P0015 page 365 and the integral defined on page 364.
CONDITIONAL ON the supplied exceptional integral expansion.
The finite Fourier evaluation is proved in Lemma3MV617Split. -/
theorem expansion_from_integral728
    (hIntegral : type_of% @Lemma3MV617Split.mv_617_tilde_integral) :
    type_of% @Lemma3MVSplit.mv_617_tilde := by
  intro a ha
  obtain ⟨C, hC, h⟩ := hIntegral a ha
  refine ⟨C, hC, fun θ hθ hθ1 => ?_⟩
  obtain ⟨P₀, hP⟩ := h θ hθ hθ1
  refine ⟨P₀, fun X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev => ?_⟩
  have hI := Lemma3MV617Split.mv_Itilde_eval β (X ^ θ) X (Real.rpow_nonneg hX.le θ) m hm hmX
  have key := hP X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  rw [hI, Complex.ofReal_re] at key
  exact key

/-- Assembly. P0082 page 358 Lemma 3 from P0015 page 365 display 6.17 tilde
and page 366 display 7.1 tilde. CONDITIONAL ON the two supplied estimates.
This is the existing finite error calculation with its inputs explicit. -/
theorem bpLemma3Hyp_from_bounds728
    (hExpansion : type_of% @Lemma3MVSplit.mv_617_tilde)
    (hMean : type_of% @Lemma3MVSplit.mv_71_tilde) : BPLemma3Hyp := by
  intro a ha
  obtain ⟨CA, hCA, hA⟩ := hExpansion a ha
  obtain ⟨B, c₆, hB, hc₆, hW⟩ := hMean a ha
  refine ⟨CA * (1 + B + B ^ 2 * a), c₆, by positivity, hc₆, ?_⟩
  intro θ hθ hθ6
  obtain ⟨PA, hPA⟩ := hA θ hθ hθ6
  obtain ⟨PB, hPB⟩ := hW θ hθ hθ6
  refine ⟨max (max PA PB) 2, ?_⟩
  intro X hX hP r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have hPA' : PA ≤ X ^ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hPB' : PB ≤ X ^ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hP2 : (2 : ℝ) ≤ X ^ θ := le_trans (le_max_right _ _) hP
  have hlogP : 0 < Real.log (X ^ θ) := Real.log_pos (by linarith)
  have hA1 := hPA X hX hPA' r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have hW1 := hPB X hX hPB' r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  set P := X ^ θ with hPdef
  set W := mvWtilde β P X χ
  set M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  set u := (1 - β) * Real.log P with hu
  set e := Real.exp (-(c₆ / θ)) with he
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hlogP.le
  have hua : u ≤ a := by
    have h1 : 1 - β ≤ a / Real.log P := by linarith
    exact (le_div_iff₀ hlogP).mp h1
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hc₆.le hθ.le)
  have hW2 : |W| ≤ B * Real.sqrt X * (u * e) := by
    have : B * Real.sqrt X * (1 - β) * e * Real.log P = B * Real.sqrt X * (u * e) := by
      rw [hu]; ring
    rw [← this]; exact hW1
  have hterms := Lemma3MVSplit.w_terms_le W B X u e a hB.le hX.le hu0 hua he0 he1 hW2
  have hM : 0 ≤ M := by positivity
  have hD : 0 ≤ divisorError r P m := by
    unfold divisorError
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact sum_nonneg (fun q _ => by positivity)
    · apply mul_nonneg (by positivity)
      exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hchi : 0 ≤ X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M := by positivity
  have hk : 1 ≤ 1 + B + B ^ 2 * a := by
    have := mul_nonneg (sq_nonneg B) ha.le; linarith
  have hCk : CA ≤ CA * (1 + B + B ^ 2 * a) := le_mul_of_one_le_right hCA.le hk
  have hfin : CA * M * (W * Real.sqrt X + W ^ 2) ≤
      CA * (1 + B + B ^ 2 * a) * X * M * (1 - β) * e * Real.log P := by
    have h1 : CA * M * (W * Real.sqrt X + W ^ 2) ≤ CA * M * ((B + B ^ 2 * a) * X * (u * e)) :=
      mul_le_mul_of_nonneg_left hterms (by positivity)
    have h2 : CA * M * ((B + B ^ 2 * a) * X * (u * e)) ≤
        CA * (1 + B + B ^ 2 * a) * X * M * (u * e) := by
      have hY : 0 ≤ CA * X * M * (u * e) := by positivity
      calc CA * M * ((B + B ^ 2 * a) * X * (u * e)) = (B + B ^ 2 * a) * (CA * X * M * (u * e)) := by
            ring
        _ ≤ (1 + B + B ^ 2 * a) * (CA * X * M * (u * e)) :=
            mul_le_mul_of_nonneg_right (by linarith) hY
        _ = CA * (1 + B + B ^ 2 * a) * X * M * (u * e) := by ring
    calc CA * M * (W * Real.sqrt X + W ^ 2) ≤ CA * (1 + B + B ^ 2 * a) * X * M * (u * e) :=
          h1.trans h2
      _ = CA * (1 + B + B ^ 2 * a) * X * M * (1 - β) * e * Real.log P := by rw [hu]; ring
  have hXD : CA * X * divisorError r P m ≤ CA * (1 + B + B ^ 2 * a) * X * divisorError r P m := by
    have h0 : 0 ≤ X * divisorError r P m := mul_nonneg hX.le hD
    calc CA * X * divisorError r P m = CA * (X * divisorError r P m) := by ring
      _ ≤ CA * (1 + B + B ^ 2 * a) * (X * divisorError r P m) := mul_le_mul_of_nonneg_right hCk h0
      _ = CA * (1 + B + B ^ 2 * a) * X * divisorError r P m := by ring
  have hXc : CA * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M ≤
      CA * (1 + B + B ^ 2 * a) * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M := by
    have e1 : CA * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M =
        CA * (X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M) := by ring
    have e2 : CA * (1 + B + B ^ 2 * a) * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) /
        (r.totient : ℝ) ^ 2 * M =
        CA * (1 + B + B ^ 2 * a) * (X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M) := by
      ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hCk hchi
  calc _ ≤ _ := hA1
    _ ≤ _ := by
      have : CA * X * M * (1 - β) * e * Real.log P =
          CA * X * M * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log P := by rw [he]
      linarith [hfin, hXD, hXc]


end LeanLab.ExceptionalSet.UpJ200.NearZeroBounds728
