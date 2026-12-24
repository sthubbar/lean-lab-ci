/-
LEAF file for the principal part R1 of Wu 1993, Quart. J. Math. Oxford 44 (1993), 109 to 128,
display 3.3, page 117, split in Split118WuChar.lean as leaf_split118_wu_R1_principal.
Branch repair omos/fix-free-nv-8-task12027 moved the two open steps that the rejected free-nv-8
branch had inserted into Split118WuChar.lean out of that existing file and into the two LEAF
declarations below. Split118WuChar.lean keeps main's version of every statement and its two
pre-existing sorries. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118WuChar

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

private lemma filter_card_le_div_add_one_k7q2
    (z h : ℝ) (l : ℕ) (hl : 1 ≤ l) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    (((Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ)
      ≤ h / (l : ℝ) + 1 := by
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlne : (l : ℝ) ≠ 0 := ne_of_gt hl0
  set A : ℕ := ⌊z / (l : ℝ)⌋₊ with hA
  set B : ℕ := ⌊(z + h) / (l : ℝ)⌋₊ with hB
  set d : ℝ := h / (l : ℝ) with hd
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hsub : (Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)
      ⊆ Finset.Ioc A B := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_Ioc]
    constructor
    · have hdiv : z / (l : ℝ) < (n : ℝ) := by
        rw [div_lt_iff₀ hl0]
        have hcast : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
        linarith [hn.2.1, hcast]
      have hAle : (A : ℝ) ≤ z / (l : ℝ) := Nat.floor_le (div_nonneg hz hl0.le)
      have hlt : (A : ℝ) < (n : ℝ) := lt_of_le_of_lt hAle hdiv
      exact_mod_cast hlt
    · have hdiv : (n : ℝ) ≤ (z + h) / (l : ℝ) := by
        rw [le_div_iff₀ hl0]
        have hcast : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
        linarith [hn.2.2, hcast]
      exact Nat.le_floor hdiv
  have hcard_nat : (((Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card) ≤ B - A := by
    calc (((Finset.range (⌊z + h⌋₊ + 1)).filter
        (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card)
        ≤ (Finset.Ioc A B).card := Finset.card_le_card hsub
      _ = B - A := by simp
  have hb_lt : (z + h) / (l : ℝ) ≤ (A : ℝ) + 1 + d := by
    have hfrac : z / (l : ℝ) < (A : ℝ) + 1 := Nat.lt_floor_add_one (z / (l : ℝ))
    have hadd : (z + h) / (l : ℝ) = z / (l : ℝ) + d := by
      rw [hd]; exact add_div z h (l : ℝ)
    linarith
  have hB_le : B ≤ A + 1 + ⌊d⌋₊ := by
    have hmono : B ≤ ⌊(A : ℝ) + 1 + d⌋₊ := Nat.floor_mono hb_lt
    have hrew : ⌊(A : ℝ) + 1 + d⌋₊ = ⌊d⌋₊ + (A + 1) := by
      have harg : (A : ℝ) + 1 + d = d + ((A + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg, Nat.floor_add_natCast hd0]
    omega
  have hBA : ((B - A : ℕ) : ℝ) ≤ d + 1 := by
    have hBle : (B : ℝ) ≤ (A : ℝ) + 1 + (⌊d⌋₊ : ℝ) := by exact_mod_cast hB_le
    have hfl : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd0
    rcases le_total A B with hAB | hBA'
    · have hcast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB
      rw [hcast]
      linarith
    · have hzero : B - A = 0 := Nat.sub_eq_zero_of_le hBA'
      simp [hzero]
      linarith
  have hcardR : ((((Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℕ) : ℝ) ≤ d + 1 := by
    calc ((((Finset.range (⌊z + h⌋₊ + 1)).filter
        (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℕ) : ℝ)
        ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ d + 1 := hBA
  simpa [hd] using hcardR

private lemma cheb_bound_k7q2 {x d : ℝ} (hx : 2 ≤ x) (hd : 14 ≤ d) :
    Real.log 4 * ((8 / 7 : ℝ) * d) +
      2 * Real.sqrt ((8 / 7 : ℝ) * d) * Real.log ((8 / 7 : ℝ) * d)
      ≤ 3 * (d + 1) * Real.log x + d := by
  set L : ℝ := Real.log 2 with hL
  have hLgt : (0.6931471803 : ℝ) < L := Real.log_two_gt_d9
  have hLlt : L < 0.6931471808 := Real.log_two_lt_d9
  have hL1 : L ≤ 1 := by linarith
  have hL14 : 19 * L ≤ 14 := by linarith
  have hlogx : L ≤ Real.log x := by
    rw [hL]
    exact Real.log_le_log (by norm_num) hx
  have hlog4 : Real.log 4 = 2 * L := by
    rw [hL]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  set u : ℝ := (8 / 7 : ℝ) * d with hu
  have hu16 : 16 ≤ u := by rw [hu]; linarith
  have hu0 : 0 ≤ u := by linarith
  set v : ℝ := Real.sqrt u with hv
  have hv4 : 4 ≤ v := by
    rw [hv]
    have hs16 : Real.sqrt 16 = (4 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h := Real.sqrt_le_sqrt hu16
    rwa [hs16] at h
  have hv0 : 0 < v := by linarith
  have hvsq : v ^ 2 = u := by rw [hv]; exact Real.sq_sqrt hu0
  have hlogu : Real.log u = 2 * Real.log v := by
    rw [← hvsq, Real.log_pow]
    norm_num
  have hlogv : Real.log v ≤ 2 * L + v / 4 - 1 := by
    have hv4pos : 0 < v / 4 := by linarith
    have hsplit : Real.log v = Real.log 4 + Real.log (v / 4) := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hv4pos)]
      congr 1
      field_simp
    have hle : Real.log (v / 4) ≤ v / 4 - 1 := Real.log_le_sub_one_of_pos hv4pos
    rw [hsplit, hlog4]
    linarith
  have hD0 : 0 ≤ (5 * L - 1) / 8 := by linarith
  set D : ℝ := (5 * L - 1) / 8 with hD
  have hQ4 : 14 - 19 * L = D * 4 ^ 2 + (4 - 8 * L) * 4 + 3 * L := by
    rw [hD]; ring
  have hQ4nonneg : 0 ≤ D * 4 ^ 2 + (4 - 8 * L) * 4 + 3 * L := by
    rw [← hQ4]; linarith
  have hQdiff : D * v ^ 2 + (4 - 8 * L) * v + 3 * L =
      D * 4 ^ 2 + (4 - 8 * L) * 4 + 3 * L +
        (v - 4) * (D * (v + 4) + (4 - 8 * L)) := by ring
  have hbracket : 0 ≤ D * (v + 4) + (4 - 8 * L) := by
    have hDterm : 8 * D ≤ D * (v + 4) := by
      have := mul_nonneg hD0 (show 0 ≤ v - 4 by linarith)
      nlinarith
    have h8D : 8 * D = 5 * L - 1 := by rw [hD]; ring
    nlinarith
  have hQnonneg : 0 ≤ D * v ^ 2 + (4 - 8 * L) * v + 3 * L := by
    rw [hQdiff]
    exact add_nonneg hQ4nonneg (mul_nonneg (by linarith) hbracket)
  have hmain : Real.log 4 * u + 2 * Real.sqrt u * Real.log u ≤
      ((21 * L + 7) / 8) * v ^ 2 + 3 * L := by
    have hsqrtu : Real.sqrt u = v := rfl
    rw [hsqrtu, hlogu, hlog4]
    have hstep : 4 * v * Real.log v ≤ 8 * L * v + v ^ 2 - 4 * v := by
      have := mul_le_mul_of_nonneg_left hlogv (by linarith : 0 ≤ 4 * v)
      nlinarith
    have hDrel : ((21 * L + 7) / 8) * v ^ 2 + 3 * L -
        ((2 * L + 1) * v ^ 2 + (8 * L - 4) * v) =
        D * v ^ 2 + (4 - 8 * L) * v + 3 * L := by
      rw [hD]; ring
    have htarget : (2 * L + 1) * v ^ 2 + (8 * L - 4) * v ≤
        ((21 * L + 7) / 8) * v ^ 2 + 3 * L := by
      rw [← sub_nonneg, hDrel]
      exact hQnonneg
    nlinarith [hstep, htarget]
  have hRge : ((21 * L + 7) / 8) * v ^ 2 + 3 * L ≤
      3 * (d + 1) * Real.log x + d := by
    have hv2u : v ^ 2 = (8 / 7 : ℝ) * d := by rw [hvsq, hu]
    have hd_eq : d = (7 / 8 : ℝ) * v ^ 2 := by
      rw [hv2u]; ring
    rw [hd_eq]
    have hlogx' := hlogx
    nlinarith [mul_nonneg (show 0 ≤ 3 * (v ^ 2 * (7 / 8) + 1) by positivity)
      (by linarith [hlogx] : 0 ≤ Real.log x - L)]
  rw [hu]
  rw [show Real.sqrt ((8 / 7 : ℝ) * d) = v from rfl] at hmain
  -- hmain is in terms of u; convert back
  have : Real.log 4 * ((8 / 7 : ℝ) * d) +
      2 * Real.sqrt ((8 / 7 : ℝ) * d) * Real.log ((8 / 7 : ℝ) * d) =
      Real.log 4 * u + 2 * Real.sqrt u * Real.log u := by rw [hu]
  rw [this]
  linarith

/-- LEAF: Wu 1993 display 3.3, page 117, the small-`h` trivial bound used in the proof of
`leaf_split118_wu_R1_principal`: for `x ≥ 2`, `θ > 0`, `1 ≤ q`, `1 ≤ l`, `0 ≤ h ≤ x ^ θ`,
`x / 2 < z ≤ x`, `|gq| ≤ 1`, the principal-character term satisfies
`|gq * wuE0 z h q l| ≤ 3 * (h / l + 1) * log x + h / l`, from the fact that the interval
`z < l n ≤ z + h` contains at most `h / l + 1` integers, each with von Mangoldt weight at
most `log x + log 2 ≤ 3 log x` for `x ≥ 2`. -/
theorem leaf_split118_wu_R1_trivial_bound :
    ∀ (θ : ℝ) (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → ∀ (l : ℕ), 1 ≤ l → ∀ (h z : ℝ),
      0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x → ∀ (gq : ℝ), |gq| ≤ 1 →
        |gq * wuE0 z h q l| ≤ 3 * (h / l + 1) * Real.log x + h / l := by
  intro θ x hx q hq l hl h z hh hhθ hz hzx gq hgq
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hzpos : 0 < z := by linarith
  have hz0 : 0 ≤ z := le_of_lt hzpos
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl1R : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlne : (l : ℝ) ≠ 0 := ne_of_gt hlR
  set d : ℝ := h / (l : ℝ) with hdd
  have hd0 : 0 ≤ d := by rw [hdd]; positivity
  set a : ℝ := z / (l : ℝ) with haa
  set b : ℝ := (z + h) / (l : ℝ) with hbb
  have hb_eq : b = a + d := by
    rw [hbb, haa, hdd]
    exact add_div z h (l : ℝ)
  let S : Finset ℕ := (Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)
  let Sq : Finset ℕ := (Finset.range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q)
  have hSq_sub : Sq ⊆ S := by
    intro n hn
    simp only [Sq, S, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have hSq_le_S : (∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ))
      ≤ ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hSq_sub (fun n _ _ => ?_)
    exact ArithmeticFunction.vonMangoldt_nonneg
  have hmem_props : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ b := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_range] at hn
    constructor
    · by_contra hlt
      have hzero : n = 0 := by omega
      subst hzero
      have hcast : ((l * 0 : ℕ) : ℝ) = 0 := by norm_num
      linarith [hn.2.1, hcast, hzpos]
    · have hdiv : (n : ℝ) ≤ (z + h) / (l : ℝ) := by
        rw [le_div_iff₀ hlR]
        have hcast : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
        linarith [hn.2.2, hcast]
      simpa [b] using hdiv
  have hS_le_R : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
      ≤ 3 * (d + 1) * Real.log x + d := by
    by_cases hb2 : b ≤ 2 * x ^ 3
    · by_cases hb1 : b < 1
      · have hsum0 : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro n hn
          obtain ⟨hn1, hnb⟩ := hmem_props n hn
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        rw [hsum0]
        have hR0 : 0 ≤ 3 * (d + 1) * Real.log x + d := by
          have : 0 ≤ Real.log x := le_of_lt hlogx
          nlinarith [hd0, this]
        exact hR0
      · have hbge1 : 1 ≤ b := by linarith
        have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg hbge1
        have hterm : ∀ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log b := by
          intro n hn
          obtain ⟨hn1, hnb⟩ := hmem_props n hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have h2 : Real.log (n : ℝ) ≤ Real.log b := Real.log_le_log hnpos hnb
          linarith
        have hS_le_card : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
            ≤ (S.card : ℝ) * Real.log b := by
          calc (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
              ≤ ∑ _n ∈ S, Real.log b := Finset.sum_le_sum hterm
            _ = (S.card : ℝ) * Real.log b := by simp
        have hcard : (S.card : ℝ) ≤ d + 1 := by
          simpa [S, hdd] using filter_card_le_div_add_one_k7q2 z h l hl hz0 hh
        have hS_le_card : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
            ≤ (d + 1) * Real.log b := by
          have := mul_le_mul_of_nonneg_right hcard hlogb0
          linarith
        have hlogb_bound : Real.log b ≤ 3 * Real.log x + d / (d + 1) := by
          by_cases hbx3 : b ≤ x ^ 3
          · have hlog_le : Real.log b ≤ 3 * Real.log x := by
              have hx3pos : 0 < x ^ 3 := by positivity
              calc Real.log b ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) hbx3
                _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
            have hfrac : 0 ≤ d / (d + 1) := by
              exact div_nonneg hd0 (by linarith)
            linarith
          · have hbx3lt : x ^ 3 < b := lt_of_not_ge hbx3
            have haz_le_x : a ≤ x := by
              rw [haa, div_le_iff₀ hlR]
              have hnonneg : 0 ≤ x * ((l : ℝ) - 1) :=
                mul_nonneg (by linarith) (by linarith [hl1R])
              have hxl : x ≤ x * (l : ℝ) := by nlinarith
              linarith
            have hd_gt : x ^ 3 - x < d := by
              have : b = a + d := hb_eq
              have hax' : a ≤ x := haz_le_x
              linarith
            have hxpoly : 6 ≤ x ^ 3 - x := by
              nlinarith [hx, sq_nonneg (x - 2)]
            have hdge3 : (3 : ℝ) ≤ d := by linarith
            have hfrac : Real.log 2 ≤ d / (d + 1) := by
              have h34 : Real.log 2 < (3 : ℝ) / 4 := by
                linarith [Real.log_two_lt_d9]
              have hle34 : (3 : ℝ) / 4 ≤ d / (d + 1) := by
                rw [le_div_iff₀ (by linarith : (0 : ℝ) < d + 1)]
                linarith
              linarith
            have hlog_le : Real.log b ≤ Real.log 2 + 3 * Real.log x := by
              calc Real.log b ≤ Real.log (2 * x ^ 3) :=
                    Real.log_le_log (by linarith) hb2
                _ = Real.log 2 + Real.log (x ^ 3) := by
                    rw [Real.log_mul (by norm_num) (by positivity)]
                _ = Real.log 2 + 3 * Real.log x := by rw [Real.log_pow]; norm_num
            linarith
        have hR : (d + 1) * Real.log b ≤ 3 * (d + 1) * Real.log x + d := by
          have hdpos : 0 < d + 1 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hlogb_bound (le_of_lt hdpos)
          have hcancel : (d + 1) * (d / (d + 1)) = d := by
            field_simp
          nlinarith [hmul, hcancel]
        linarith
    · push Not at hb2
      have hb16 : (1 : ℝ) ≤ b := by
        have hx3 : (8 : ℝ) ≤ x ^ 3 := by nlinarith [hx, sq_nonneg (x - 2)]
        linarith
      have hbpos : 0 < b := by linarith
      have hS_sub_psi : S ⊆ Finset.Ioc 0 ⌊b⌋₊ := by
        intro n hn
        rw [Finset.mem_Ioc]
        constructor
        · obtain ⟨hn1, _⟩ := hmem_props n hn
          omega
        · obtain ⟨_, hnb⟩ := hmem_props n hn
          exact Nat.le_floor hnb
      have hS_psi : (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
          ≤ Chebyshev.psi b := by
        calc (∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ))
            ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) := by
              exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub_psi
                (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          _ = Chebyshev.psi b := by rw [Chebyshev.psi]
      have hpsi := Chebyshev.psi_le hb16
      have haz_le_x : a ≤ x := by
        rw [haa, div_le_iff₀ hlR]
        have hnonneg : 0 ≤ x * ((l : ℝ) - 1) :=
          mul_nonneg (by linarith) (by linarith [hl1R])
        have hxl : x ≤ x * (l : ℝ) := by nlinarith
        linarith
      have hd_gt : 7 * x ≤ d := by
        have h1 : 7 * x ≤ 2 * x ^ 3 - x := by
          have : 0 ≤ x * (x - 2) * (x + 2) := by
            have hx2 : 0 ≤ x - 2 := by linarith
            have hx22 : 0 ≤ x + 2 := by linarith
            positivity
          nlinarith [this, hx]
        have : b = a + d := hb_eq
        linarith
      have hd14 : 14 ≤ d := by
        have hpoly : 14 ≤ 2 * x ^ 3 - x := by
          have hx2 : 0 ≤ x - 2 := by linarith
          have hx22 : 0 ≤ x + 2 := by linarith
          have hprod : 0 ≤ x * (x - 2) * (x + 2) := by positivity
          nlinarith [hprod, hx]
        linarith
      have hb_le_d : b ≤ (8 / 7 : ℝ) * d := by
        have : b = a + d := hb_eq
        linarith
      have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hterm1 : Real.log 4 * b ≤ Real.log 4 * ((8 / 7 : ℝ) * d) := by
        exact mul_le_mul_of_nonneg_left hb_le_d hlog4_nonneg
      have hMpos : 0 < (8 / 7 : ℝ) * d := by positivity
      have hMge1 : (1 : ℝ) ≤ (8 / 7 : ℝ) * d := by linarith
      have hsqrt_le : Real.sqrt b ≤ Real.sqrt ((8 / 7 : ℝ) * d) := Real.sqrt_le_sqrt hb_le_d
      have hlog_le : Real.log b ≤ Real.log ((8 / 7 : ℝ) * d) :=
        Real.log_le_log hbpos hb_le_d
      have hlogM_nonneg : 0 ≤ Real.log ((8 / 7 : ℝ) * d) := Real.log_nonneg hMge1
      have hterm2 : 2 * Real.sqrt b * Real.log b ≤
          2 * Real.sqrt ((8 / 7 : ℝ) * d) * Real.log ((8 / 7 : ℝ) * d) := by
        have hprod : Real.sqrt b * Real.log b ≤
            Real.sqrt ((8 / 7 : ℝ) * d) * Real.log ((8 / 7 : ℝ) * d) := by
          have hswap : Real.log b * Real.sqrt b ≤
              Real.log ((8 / 7 : ℝ) * d) * Real.sqrt ((8 / 7 : ℝ) * d) := by
            exact mul_le_mul hlog_le hsqrt_le (Real.sqrt_nonneg b) hlogM_nonneg
          have hcomm1 : Real.log b * Real.sqrt b = Real.sqrt b * Real.log b := mul_comm _ _
          have hcomm2 : Real.log ((8 / 7 : ℝ) * d) * Real.sqrt ((8 / 7 : ℝ) * d) =
              Real.sqrt ((8 / 7 : ℝ) * d) * Real.log ((8 / 7 : ℝ) * d) := mul_comm _ _
          linarith
        nlinarith
      have hcore := cheb_bound_k7q2 hx hd14
      have hmain : Real.log 4 * b + 2 * Real.sqrt b * Real.log b ≤
          3 * (d + 1) * Real.log x + d := by
        linarith [hpsi, hterm1, hterm2, hcore]
      linarith
  have hwu : wuE0 z h q l = (∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d := by
    simp only [wuE0, Sq, d]
  have hR_nonneg_d : d ≤ 3 * (d + 1) * Real.log x + d := by
    have : 0 ≤ 3 * (d + 1) * Real.log x := by
      have := le_of_lt hlogx
      nlinarith [hd0, this]
    linarith
  have hSq_abs : |(∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d|
      ≤ 3 * (d + 1) * Real.log x + d := by
    have hSq_nonneg : 0 ≤ ∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_le]
    constructor
    · linarith [hSq_nonneg, hR_nonneg_d]
    · have hd_le_R : d ≤ 3 * (d + 1) * Real.log x + d := hR_nonneg_d
      nlinarith [hSq_le_S, hS_le_R, hd_le_R, hd0]
  rw [hwu]
  have hgq_abs : |gq * ((∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d)| ≤
      |(∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d| := by
    rw [abs_mul]
    have hg0 : 0 ≤ |gq| := abs_nonneg gq
    have h1 : |gq| ≤ 1 := by simpa [abs_of_nonneg hg0] using hgq
    nlinarith [abs_nonneg ((∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d),
      hg0, h1]
  have hR_rewrite : 3 * (d + 1) * Real.log x + d =
      3 * (h / (l : ℝ) + 1) * Real.log x + h / (l : ℝ) := by rw [hdd]
  calc |gq * ((∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d)|
      ≤ |(∑ n ∈ Sq, (ArithmeticFunction.vonMangoldt n : ℝ)) - d| := hgq_abs
    _ ≤ 3 * (d + 1) * Real.log x + d := hSq_abs
    _ = 3 * (h / (l : ℝ) + 1) * Real.log x + h / (l : ℝ) := hR_rewrite

/-- LEAF: Huxley's short-interval prime number theorem in the logarithmic saving form needed
by the large-`h` case of `leaf_split118_wu_R1_principal` (Wu 1993 display 3.3, page 117):
for every `C > 0` there are `K > 0` and `x0 > 0` with
`|ψ(T + Δ) - ψ(T) - Δ| ≤ K * Δ / (log T) ^ C` for `T ≥ x0` and `Δ > 0`, where
`ψ(T + Δ) - ψ(T)` is the von Mangoldt sum over `T < n ≤ T + Δ`. This is the analytic input
that the branch recorded as missing from Mathlib and from the lab. -/
theorem leaf_split118_wu_R1_huxley_short_interval :
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 0 < x0 ∧
      ∀ T Δ : ℝ, x0 ≤ T → 0 < Δ →
        |(∑ n ∈ Finset.Ioc ⌊T⌋₊ ⌊T + Δ⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ)) - Δ| ≤
          K * Δ / (Real.log T) ^ C := by
  sorry

end LeanLab.Cai2002
