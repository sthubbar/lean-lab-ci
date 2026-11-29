import LeanLab.ExceptionalSet.Progressions465

namespace LeanLab.ExceptionalSet

open Filter Topology Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (Lemma4 calE nu)

private theorem le_fract_iff_floor_shift (y z : ℝ) (hz : 0 ≤ z) :
    z ≤ Int.fract y ↔ ⌊y - z⌋ = ⌊y⌋ := by
  rw [Int.floor_eq_iff, Int.fract]
  have hy := Int.lt_floor_add_one y
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, _⟩
    linarith

private theorem fract_filter_eventually_right (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (α lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    ∀ᶠ t in 𝓝[>] α, (s.filter fun n => lo ≤ Int.fract (t * f n) ∧ Int.fract (t * f n) < hi) =
      s.filter fun n => lo ≤ Int.fract (α * f n) ∧ Int.fract (α * f n) < hi := by
  classical
  have hfloor (n : ℕ) (z : ℝ) : ∀ᶠ t in 𝓝[>] α, ⌊t * f n - z⌋ = ⌊α * f n - z⌋ := by
    have hc : Continuous (fun t : ℝ => t * f n - z) :=
      (continuous_id.mul continuous_const).sub continuous_const
    have hnhds : Tendsto (fun t : ℝ => t * f n - z) (𝓝[>] α) (𝓝 (α * f n - z)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hge : ∀ᶠ t in 𝓝[>] α, t * f n - z ∈ Set.Ici (α * f n - z) :=
      (show ∀ᶠ t in 𝓝[>] α, t ∈ Set.Ioi α from self_mem_nhdsWithin).mono fun t ht =>
        sub_le_sub_right (mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp ht).le (hf n)) _
    exact tendsto_pure.1 ((tendsto_floor_right_pure_floor (α * f n - z)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnhds hge))
  have hAll : ∀ᶠ t in 𝓝[>] α, ∀ n ∈ s,
      ⌊t * f n⌋ = ⌊α * f n⌋ ∧ ⌊t * f n - lo⌋ = ⌊α * f n - lo⌋ ∧
        ⌊t * f n - hi⌋ = ⌊α * f n - hi⌋ := by
    apply s.eventually_all.mpr
    intro n _
    simpa only [sub_zero] using (hfloor n 0).and ((hfloor n lo).and (hfloor n hi))
  filter_upwards [hAll] with t ht
  apply Finset.filter_congr
  intro n hn
  obtain ⟨h₀, h₁, h₂⟩ := ht n hn
  simp only [lt_iff_not_ge, le_fract_iff_floor_shift _ _ hlo, le_fract_iff_floor_shift _ _ hhi]
  rw [h₀, h₁, h₂]

private theorem floor_residue_fract_iff (x : ℝ) (d : ℕ) (hd : 0 < d) (a : ℤ) :
    (d : ℤ) ∣ ⌊x⌋ - a ↔
      ((a % (d : ℤ) : ℤ) : ℝ) / d ≤ Int.fract (x / d) ∧
        Int.fract (x / d) < (((a % (d : ℤ) : ℤ) : ℝ) + 1) / d := by
  let a' := a % (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' : 0 ≤ a' := Int.emod_nonneg _ hd'.ne'
  have ha'd : a' < d := Int.emod_lt_of_pos _ hd'
  have hred : (d : ℤ) ∣ ⌊x⌋ - a ↔ (d : ℤ) ∣ ⌊x⌋ - a' := by
    simp only [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      a', Int.emod_emod]
  rw [hred]
  constructor
  · exact Supply465.floor_residue_fract x d hd a' ha' ha'd
  · intro haInterval
    let b := ⌊x⌋ % (d : ℤ)
    have hb0 : 0 ≤ b := Int.emod_nonneg _ hd'.ne'
    have hbd : b < d := Int.emod_lt_of_pos _ hd'
    have hbdiv : (d : ℤ) ∣ ⌊x⌋ - b := by
      simp only [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
        b, Int.emod_emod]
    have hbInterval := Supply465.floor_residue_fract x d hd b hb0 hbd hbdiv
    have heq : b = a' := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hab | hab
      · have hsep : ((b : ℝ) + 1) / d ≤ (a' : ℝ) / d := by
          apply div_le_div_of_nonneg_right _ hdR.le
          exact_mod_cast (show b + 1 ≤ a' by omega)
        exact (not_lt_of_ge (hsep.trans haInterval.1)) hbInterval.2
      · have hsep : ((a' : ℝ) + 1) / d ≤ (b : ℝ) / d := by
          apply div_le_div_of_nonneg_right _ hdR.le
          exact_mod_cast (show a' + 1 ≤ b by omega)
        exact (not_lt_of_ge (hsep.trans hbInterval.1)) haInterval.2
    simpa only [heq] using hbdiv

/-- Brüdern and Perelli 1998 page 360, display 16, on the full half interval.
The equality endpoint for the modulus follows by right continuity of the finite
count in the frequency. CONDITIONAL ON Lemma 4.
AI wrote the Lean code. Goldbach is open. -/
theorem floor_progression_discrepancy732 (h4 : Lemma4) (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) → ∀ a : ℤ,
        |(((Ioc (N / 2) N).filter (fun n => (d : ℤ) ∣ nu γ n - a)).card : ℝ) -
          (N : ℝ) / (2 * d)| ≤ B * N / calE γ κ N := by
  classical
  obtain ⟨κ, B, hκ, hdisc⟩ := h4 γ hγ₁ hγ₂
  refine ⟨κ, |B|, hκ, abs_nonneg _, ?_⟩
  intro N hN d hd hdX a
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 < F γ N := Real.one_lt_exp_iff.mpr
    (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) γ)
  have hX0 : 0 ≤ F γ N := (Real.exp_pos _).le
  let α := (1 : ℝ) / d
  let L := F γ N ^ (-(1 / 2 : ℝ))
  have hLα : L ≤ α := by
    rw [show L = F γ N ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hX0]
    simpa only [α, one_div] using one_div_le_one_div_of_le hd0 hdX
  have hL1 : L < 1 := Real.rpow_lt_one_of_one_lt_of_neg hX1 (by norm_num)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := (div_le_one hd0).2 hd1
  let r := a % (d : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrd : r < d := Int.emod_lt_of_pos _ (by omega)
  let lo := (r : ℝ) / d
  let hi := ((r : ℝ) + 1) / d
  have hlo : 0 ≤ lo := by dsimp [lo]; exact div_nonneg (by exact_mod_cast hr0) hd0.le
  have hwidth : hi - lo = 1 / (d : ℝ) := by dsimp [hi, lo]; ring
  have hlohi : lo < hi := by linarith
  have hhi : hi ≤ 1 := (div_le_one hd0).2 (by exact_mod_cast (show r + 1 ≤ d by omega))
  let s : Finset ℕ := Ioc (N / 2) N
  let count (t : ℝ) := (s.filter (fun n : ℕ => lo ≤ Int.fract (t * F γ n) ∧ Int.fract (t * F γ n) < hi)).card
  have hcount : |(count α : ℝ) - (hi - lo) * N / 2| ≤ B * N *
      Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
    by_cases hstrict : L < α
    · exact hdisc N (by omega) α (by simpa only [abs_of_pos hα0] using hstrict)
        (by simpa only [abs_of_pos hα0] using hα1) hi lo hlo hlohi hhi
    · have hαlt : α < 1 := (le_of_not_gt hstrict).trans_lt hL1
      have hstable := fract_filter_eventually_right s (fun n : ℕ => F γ n) (fun _ => (Real.exp_pos _).le)
        α lo hi hlo (hlo.trans hlohi.le)
      have hnear : ∀ᶠ t in 𝓝[>] α, t < 1 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hαlt)
      obtain ⟨t, ht, ht1, htα⟩ := (hstable.and (hnear.and (show ∀ᶠ t in 𝓝[>] α,
        t ∈ Set.Ioi α from self_mem_nhdsWithin))).exists
      have ht0 : 0 < t := hα0.trans htα
      have htL : L < |t| := by rw [abs_of_pos ht0]; exact hLα.trans_lt htα
      have h := hdisc N (by omega) t htL (by rw [abs_of_pos ht0]; exact ht1.le) hi lo hlo hlohi hhi
      simpa only [count, s, ht] using h
  have hset : s.filter (fun n => (d : ℤ) ∣ nu γ n - a) =
      s.filter (fun n : ℕ => lo ≤ Int.fract (α * F γ n) ∧ Int.fract (α * F γ n) < hi) := by
    apply Finset.filter_congr
    intro n _
    have harg : α * F γ n = F γ n / d := by dsimp [α]; ring
    rw [harg]
    exact floor_residue_fract_iff (F γ n) d (by omega) a
  change |(((s.filter (fun n => (d : ℤ) ∣ nu γ n - a)).card : ℕ) : ℝ) - (N : ℝ) / (2 * d)| ≤ _
  rw [hset]
  change |(count α : ℝ) - (N : ℝ) / (2 * d)| ≤ _
  rw [show (N : ℝ) / (2 * d) = (hi - lo) * N / 2 by rw [hwidth]; ring]
  refine hcount.trans ?_
  rw [calE, neg_mul, Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg N)) (by positivity)

/-- Brüdern and Perelli 1998 page 360, line before display 16.
The printed fractional upper endpoint wraps at the final residue.
AI wrote the Lean code. Goldbach is open. -/
theorem fractional_endpoint_wrap732 (γ : ℝ) (n : ℕ) :
    (1 : ℤ) ∣ nu γ n - 0 ∧
      ¬ Int.fract (F γ n / 1) < Int.fract ((0 + 1) / 1 : ℝ) := by
  refine ⟨one_dvd _, ?_⟩
  simpa only [zero_add, div_one, Int.fract_one] using
    (not_lt_of_ge (Int.fract_nonneg (F γ n)))

/-- Brüdern and Perelli 1998 page 360, divisor grouping in the proof of Lemma 5.
A literal divisor weight gives an upper bound. Euler's totient gives the identity.
AI wrote the Lean code. Goldbach is open. -/
theorem gcd_divisor_weight_counterexample732 :
    (Nat.gcd 2 2 : ℝ) ≠ ∑ d ∈ (Nat.gcd 2 2).divisors, (d : ℝ) := by
  rw [show Nat.gcd 2 2 = 2 by decide, show Nat.divisors 2 = {1, 2} by decide]
  norm_num

#print axioms le_fract_iff_floor_shift
#print axioms fract_filter_eventually_right
#print axioms floor_residue_fract_iff

end LeanLab.ExceptionalSet
