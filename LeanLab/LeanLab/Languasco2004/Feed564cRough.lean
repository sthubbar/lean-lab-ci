/-
Jia 1996 Lemma 27, pages 281 and 282, with Lemma 21 on page 262 and display 40 on page 261.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564c.rough12_to_integral into cited LEAF steps, burst-20261122.
The Buchstab leaves and the generic assembly are shared from Feed564bRough.
The parent statement is proved below from the leaves, CONDITIONAL ON the open leaves
and on nothing else.
-/
import LeanLab.Languasco2004.Feed564bRough
import LeanLab.Languasco2004.Decomp564a_rough30_Mertens

namespace LeanLab.Languasco2004.Feed564cRough
open Finset Real Decomp279a Decomp316c Model564 RemainderData564 Feed564bRough
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Jia pages 269 and 270, table rows 53 and 66: both primes lie in a fixed power window. -/
lemma region12_prime_windows (Y : ℝ) (hY : 2 ≤ Y) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : regionIndex Y p q ∈ labels12) :
    (Y ^ (1 / 20 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (4 : ℝ)) ∧
      (Y ^ (1 / 20 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Y ^ (4 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hLY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hs : ∃ i : ℕ, i ∈ labels12 ∧
      Y ^ (regionData i 0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (regionData i 1 : ℝ) ∧
      (p : ℝ) ^ (regionData i 2 : ℝ) * Y ^ (regionData i 3 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (regionData i 4 : ℝ) * Y ^ (regionData i 5 : ℝ) := by
    unfold regionIndex at hr
    split_ifs at hr with hex
    · exact ⟨Nat.find hex, hr, (Nat.find_spec hex).2⟩
    · norm_num [labels12] at hr
  obtain ⟨i, hi, hpa, hpb, hqa, hqb⟩ := hs
  have hi' : i = 53 ∨ i = 66 := by simpa [labels12] using hi
  rcases hi' with rfl | rfl <;>
    norm_num [regionData] at hpa hpb hqa hqb
  · have hpl := Real.log_le_log hp0 hpb
    have hql := Real.log_lt_log (by positivity) hqa
    rw [Real.log_rpow hY0] at hpl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp0,
      Real.log_rpow hY0] at hql
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 20 : ℝ) ≤
        3397 / 7830)).trans_lt hpa
    · exact hpb.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    · apply (Real.log_lt_log_iff (by positivity) hq0).mp
      rw [Real.log_rpow hY0]
      linarith
    · refine hqb.le.trans ?_
      calc (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ)
          ≤ 1 * Y ^ (17 / 12 : ℝ) := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
        _ ≤ Y ^ (4 : ℝ) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  · have hpl := Real.log_le_log hp0 hpb
    have hql := Real.log_lt_log (by positivity) hqa
    rw [Real.log_rpow hY0] at hpl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp0,
      Real.log_rpow hY0] at hql
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 20 : ℝ) ≤
        211 / 432)).trans_lt hpa
    · exact hpb.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    · apply (Real.log_lt_log_iff (by positivity) hq0).mp
      rw [Real.log_rpow hY0]
      linarith
    · refine hqb.le.trans ?_
      calc (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ)
          ≤ 1 * Y ^ (36 / 11 : ℝ) := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
        _ ≤ Y ^ (4 : ℝ) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)

/-- Jia page 282, Lemma 27 error absorption: the reciprocal pair sum is bounded. -/
lemma region12_reciprocal_sum :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1),
        if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
          then 1 / ((p : ℝ) * q) else 0) ≤ K := by
  obtain ⟨K, Y₀, hK⟩ := Decomp564aRoughMertens.prime_reciprocal_window
    (1 / 20) 4 (by norm_num) (by norm_num)
  refine ⟨(max K 0) ^ 2, max Y₀ 2, by positivity, ?_⟩
  intro Y hY
  let f : ℕ → ℝ := fun p =>
    if p.Prime ∧ Y ^ (1 / 20 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (4 : ℝ)
      then 1 / (p : ℝ) else 0
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split_ifs <;> positivity
  have hterm : ∀ p q : ℕ,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
        then 1 / ((p : ℝ) * q) else 0) ≤ f p * f q := by
    intro p q
    split_ifs with hc
    · obtain ⟨hpw, hqw⟩ := region12_prime_windows Y ((le_max_right _ _).trans hY)
        p q hc.1 hc.2.1 hc.2.2
      simp only [f, if_pos ⟨hc.1, hpw⟩, if_pos ⟨hc.2.1, hqw⟩,
        one_div_mul_one_div]
    · exact mul_nonneg (hf p) (hf q)
  have hsum : (∑ p ∈ range (⌊2 * Y⌋₊ + 1), f p) ≤ max K 0 :=
    (hK Y ((le_max_left _ _).trans hY) _).trans (le_max_left _ _)
  calc _ ≤ ∑ p ∈ range (⌊2 * Y⌋₊ + 1), ∑ q ∈ range (⌊2 * Y⌋₊ + 1), f p * f q :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => hterm p q
    _ = (∑ p ∈ range (⌊2 * Y⌋₊ + 1), f p) *
        (∑ p ∈ range (⌊2 * Y⌋₊ + 1), f p) := by rw [sum_mul_sum]
    _ ≤ (max K 0) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hsum hsum (sum_nonneg fun p _ => hf p) (le_max_right _ _)

/-- LEAF: Jia pages 281 and 282 with Lemma 21 on page 262, applied to each cofactor count
S of B_pq and q over regions 53 and 66, then summed; the Lemma 21 error is absorbed by the
Mertens bound for the sum of t over log q over these two regions. HARD -/
theorem rough12_lemma21_sum (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      buchstabMain labels12 w Y - η * (Y / Real.log Y) ≤ roughModel labels12 Y := by
  obtain ⟨K, Y₂, hK0, hK⟩ := region12_reciprocal_sum
  let ε : ℝ := η / (K + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεK : ε * K ≤ η := by
    have he : ε * (K + 1) = η := by
      dsimp [ε]
      field_simp
    nlinarith
  have hpoint : ∃ Y₁ : ℝ, ∀ Y : ℝ, Y₁ ≤ Y → ∀ p q : ℕ,
      p.Prime → q.Prime → regionIndex Y p q ∈ labels12 →
      w (Real.log (Y / ((p : ℝ) * q)) / Real.log q) *
          ((Y / ((p : ℝ) * q)) / Real.log q)
        - ε * Y / ((p : ℝ) * q * Real.log Y) ≤ (roughCount Y (p * q) q : ℝ) := by
    exact?
  obtain ⟨Y₁, hpoint⟩ := hpoint
  refine ⟨max (max Y₁ Y₂) 2, ?_⟩
  intro Y hY
  have hY1 : Y₁ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY2 : Y₂ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYpos : 0 < Y := by linarith [(le_max_right (max Y₁ Y₂) 2).trans hY]
  have hlog : 0 < Real.log Y :=
    Real.log_pos (by linarith [(le_max_right (max Y₁ Y₂) 2).trans hY])
  let A := Y / Real.log Y
  have hA : 0 ≤ A := div_nonneg hYpos.le hlog.le
  have hterm : ∀ p q : ℕ,
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12 then
        w (Real.log (Y / ((p : ℝ) * q)) / Real.log q) *
          ((Y / ((p : ℝ) * q)) / Real.log q) else 0) -
        ε * A * (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12 then
          1 / ((p : ℝ) * q) else 0) ≤
      (if p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12 then
        (roughCount Y (p * q) q : ℝ) else 0) := by
    intro p q
    split_ifs with hc
    · have he : ε * A * (1 / ((p : ℝ) * q)) =
          ε * Y / ((p : ℝ) * q * Real.log Y) := by dsimp [A]; ring
      rw [he]
      exact hpoint Y hY1 p q hc.1 hc.2.1 hc.2.2
    · simp
  have hsum := sum_le_sum fun p (_ : p ∈ range (⌊2 * Y⌋₊ + 1)) =>
    sum_le_sum fun q (_ : q ∈ range (⌊2 * Y⌋₊ + 1)) => hterm p q
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  have herror := mul_le_mul_of_nonneg_left (hK Y hY2) (mul_nonneg hε.le hA)
  have hbudget := mul_le_mul_of_nonneg_right hεK hA
  dsimp [A] at hsum herror hbudget
  unfold buchstabMain roughModel
  nlinarith

/-- LEAF: Jia pages 281 and 282, the prime number theorem Riemann sum step: the double prime
sum of the Lemma 21 main term over regions 53 and 66 is at least the Buchstab integral over
the seven printed subdomains, rows eleven to seventeen, times Y over log Y. HARD -/
theorem buchstabMain12_riemann (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) - η) *
        (Y / Real.log Y) ≤ buchstabMain labels12 w Y := by
  exact buchstabMain11_riemann w hw η hη

/-- Jia Lemma 27 pages 281 and 282: Decomp564c.rough12_to_integral from the leaves.
CONDITIONAL ON rough12_lemma21_sum and buchstabMain12_riemann. Same type as the parent. -/
theorem rough12_to_integral_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 2 ≤ Y →
      (integral12 - δ) * Y / Real.log Y ≤ roughModel labels12 Y := by
  obtain ⟨w, hw⟩ := isBuchstab_exists
  have hrow : integral12 ≤
      ∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i :=
    sum_le_sum fun i _ => row_integral_lower' w hw.1
      (buchstab_initial_segment w hw) (buchstab_global_lower w hw) i
  exact family_from_buchstab labels12 _ _ w hrow (rough12_lemma21_sum w hw)
    (buchstabMain12_riemann w hw) δ hδ

#print axioms rough12_lemma21_sum
#print axioms buchstabMain12_riemann
#print axioms rough12_to_integral_from_leaves
end
end LeanLab.Languasco2004.Feed564cRough
