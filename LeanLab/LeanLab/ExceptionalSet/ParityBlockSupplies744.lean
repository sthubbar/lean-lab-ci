import LeanLab.ExceptionalSet.SPLIT_leaf_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j0
import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j1
import LeanLab.ExceptionalSet.SPLIT_leaf_high_j1_large_phase_localizes
import LeanLab.ExceptionalSet.UpJ200.Decomp509a

/-!
P0082 page 369 display 39. The dyadic phase estimate localizes the other
three parity blocks and supplies their minor moments.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/
namespace LeanLab.ExceptionalSet.ParityBlockSupplies744

open Real Finset Set MeasureTheory
open LeanLab.ExceptionalSet.U1539 (nu calE)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a (oddDomain strips mass mass_integrable phase_window_parameters)
open LeanLab.ExceptionalSet.Decomp553a (blockPhase eventual_block_moment indices_low_j0)
open LeanLab.ExceptionalSet.Decomp553c (indices_low_j1)
open LeanLab.ExceptionalSet.Decomp553d (indices_high_j1)

/-- A point in the strips has a witnessing index within the height cap. -/
private theorem bounded_strip_gap {E X δ a b : ℝ} (hb : b ∈ strips E X δ a) :
    ∃ h : ℤ, (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ) ∧
      |(b - a) - (h : ℝ) / 2| ≤ X ^ (δ - 1) := by
  unfold strips at hb
  obtain ⟨h, hh, hI⟩ := Set.mem_iUnion₂.mp hb
  let H := E ^ (3 / 4 : ℝ)
  change h ∈ Finset.Icc (-⌊H⌋) ⌊H⌋ at hh
  obtain ⟨hhlo, hhhi⟩ := Finset.mem_Icc.mp hh
  have hFloor : (⌊H⌋ : ℝ) ≤ H := Int.floor_le _
  have hLo : -(⌊H⌋ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhlo
  have hHi : (h : ℝ) ≤ (⌊H⌋ : ℝ) := by exact_mod_cast hhhi
  have hIndex : |(h : ℝ)| ≤ H := abs_le.mpr
    ⟨(neg_le_neg hFloor).trans hLo, hHi.trans hFloor⟩
  obtain ⟨hlower, hupper⟩ := Set.mem_Icc.mp hI
  exact ⟨h, hIndex, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- P0082 page 369 display 39. Extract the nearby half integer for a block
whose endpoints and parity match an interval filter. -/
theorem localizes_for_indices (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (j : ℤ) (hj : j = 0 ∨ j = 1) (indices : ℕ → Finset ℕ) (u v : ℕ → ℕ)
    (huv : ∀ N, u N ≤ v N) (hv : ∀ N, v N ≤ N)
    (hind : ∀ N, indices N = (Finset.Ioc (u N) (v N)).filter (fun n => Even (nu γ n + j))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (indices N) (fun n => F γ n - j) (b - a)‖ →
              ∃ h : ℤ, |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := DyadicPhase744.parity_interval_large_phase_strip γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨N₀, fun N hNle a ha b hb hlarge => ?_⟩
  have hs := hN N hNle (u N) (v N) (huv N) (hv N) j hj a ha b hb
    (by simpa only [blockPhase, hind N] using hlarge)
  obtain ⟨h, _, hgap⟩ := bounded_strip_gap hs
  exact ⟨h, hgap⟩

/-- The lower parity block ends at the integer part of three N over four. -/
private theorem lower_indices_interval (γ : ℝ) (j : ℤ) (N : ℕ) :
    ((Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + j))).filter
      (fun n => n ≤ 3 * N / 4) =
    (Finset.Ioc (N / 2) (3 * N / 4)).filter (fun n => Even (nu γ n + j)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hparity⟩, hhi⟩
    exact ⟨⟨hn.1, hhi⟩, hparity⟩
  · rintro ⟨⟨hlo, hhi⟩, hparity⟩
    exact ⟨⟨⟨hlo, hhi.trans (by omega)⟩, hparity⟩, hhi⟩

/-- The upper parity block starts above the integer part of three N over four. -/
private theorem upper_indices_interval (γ : ℝ) (j : ℤ) (N : ℕ) :
    ((Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + j))).filter
      (fun n => ¬ n ≤ 3 * N / 4) =
    (Finset.Ioc (3 * N / 4) N).filter (fun n => Even (nu γ n + j)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, not_le]
  constructor
  · rintro ⟨⟨hn, hparity⟩, hhigh⟩
    exact ⟨⟨hhigh, hn.2⟩, hparity⟩
  · rintro ⟨⟨hhigh, hn⟩, hparity⟩
    exact ⟨⟨⟨by omega, hn⟩, hparity⟩, hhigh⟩

/-- P0082 page 369 display 39, the lower part with even floor values. -/
theorem low_even_localizes : type_of% @Decomp553a.leaf_low_j0_large_phase_localizes := by
  intro γ h1 h2
  refine localizes_for_indices γ h1 h2 0 (Or.inl rfl) (indices_low_j0 γ)
    (fun N => N / 2) (fun N => 3 * N / 4) (fun N => by omega) (fun N => by omega) ?_
  intro N
  exact lower_indices_interval γ 0 N

/-- P0082 page 369 after display 39, the lower part with odd floor values. -/
theorem low_odd_localizes : type_of% @Decomp553c.leaf_low_j1_large_phase_localizes := by
  intro γ h1 h2
  refine localizes_for_indices γ h1 h2 1 (Or.inr rfl) (indices_low_j1 γ)
    (fun N => N / 2) (fun N => 3 * N / 4) (fun N => by omega) (fun N => by omega) ?_
  intro N
  exact lower_indices_interval γ 1 N

/-- P0082 page 369 after display 39, the upper part with odd floor values. -/
theorem high_odd_localizes : type_of% @Decomp553d.leaf_high_j1_large_phase_localizes := by
  intro γ h1 h2
  refine localizes_for_indices γ h1 h2 1 (Or.inr rfl) (indices_high_j1 γ)
    (fun N => 3 * N / 4) (fun N => N) (fun N => by omega) (fun _ => le_rfl) ?_
  intro N
  exact upper_indices_interval γ 1 N

/-- P0082 page 369 display 39. The proved upper even localization gives the
smallness bound away from all its strips. -/
theorem high_even_off_lattice : type_of% @Decomp553b.leaf_high_j0_off_lattice_block_small := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hδ⟩ := Decomp553b.leaf_high_j0_large_phase_strip γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨N₀, fun N hNle a ha b hb hoff => ?_⟩
  by_contra! hlarge
  have hbStrip := hN N hNle a ha b hb hlarge
  obtain ⟨h, hheight, hgap⟩ := bounded_strip_gap hbStrip
  exact (hoff h hheight).not_ge hgap

/-- P0082 page 369 after display 39. The upper odd phase is small away
from the bounded half integer lattice. -/
theorem high_odd_off_lattice : type_of% @Decomp553d.leaf_high_j1_off_lattice_block_small := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hδ⟩ := DyadicPhase744.parity_interval_large_phase_strip γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨N₀, fun N hNle a ha b hb hoff => ?_⟩
  by_contra! hlarge
  have hbStrip := hN N hNle (3 * N / 4) N (by omega) le_rfl 1 (Or.inr rfl) a ha b hb
    (by simpa only [indices_high_j1, upper_indices_interval, blockPhase] using hlarge)
  obtain ⟨h, hheight, hgap⟩ := bounded_strip_gap hbStrip
  exact (hoff h hheight).not_ge hgap

/-- P0082 page 369 display 39. The prime kernel mass over the large phase
section of a parity filtered subinterval is bounded by the strip mass. -/
theorem parity_interval_inner_mass (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u v : ℕ, u ≤ v → v ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∫ b in oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
                {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖blockPhase ((Finset.Ioc u v).filter (fun n => Even (nu γ n + j)))
                    (fun n => F γ n - j) (b - a)‖},
                mass (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N ^ (-(5 / 12 : ℝ))) b) ≤
                  6 * C * F γ N * calE γ κ N ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨d₁, hd₁, hloc⟩ := DyadicPhase744.parity_interval_large_phase_strip γ h1 h2
  obtain ⟨d₂, hd₂, hmass⟩ := Decomp553b.leaf_high_j0_strip_mass γ h1 h2
  refine ⟨min d₁ (min d₂ 1), lt_min hd₁ (lt_min hd₂ one_pos), ?_⟩
  intro δ hδ hδcap
  have hδ₁ : δ < d₁ := hδcap.trans_le (min_le_left _ _)
  have hδ₂cap : δ < min d₂ 1 := hδcap.trans_le (min_le_right _ _)
  have hδ₂ : δ < d₂ := hδ₂cap.trans_le (min_le_left _ _)
  have hδle : δ ≤ 1 := hδ₂cap.le.trans (min_le_right _ _)
  obtain ⟨k₁, hk₁, hloc⟩ := hloc δ hδ hδ₁
  obtain ⟨k₂, hk₂, hmass⟩ := hmass δ hδ hδ₂
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro κ hκ hκcap
  obtain ⟨Nloc, hloc⟩ := hloc κ hκ (hκcap.trans (min_le_left _ _))
  obtain ⟨C, hC, Nmass, hmass⟩ := hmass κ hκ (hκcap.trans (min_le_right _ _))
  obtain ⟨Nwin, hwin⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδle hκ
  refine ⟨C, hC, max Nloc (max Nmass Nwin), ?_⟩
  intro N hN u v huv hv j hj a ha
  have hNloc : Nloc ≤ N := by omega
  have hNmass : Nmass ≤ N := by omega
  have hNwin : Nwin ≤ N := by omega
  have hE : 1 < calE γ κ N := (hwin N hNwin).2.1
  have hwidth : 0 < calE γ κ N ^ (-(5 / 12 : ℝ)) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hE) _
  have hwidth₁ : calE γ κ N ^ (-(5 / 12 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hE (by norm_num)
  refine le_trans (setIntegral_mono_set (μ := volume)
    (mass_integrable (F γ N ^ (6 * δ)) (F γ N) _ hwidth hwidth₁).integrableOn
    (Filter.Eventually.of_forall (fun b => norm_nonneg _))
    (Filter.Eventually.of_forall ?_)) (hmass N hNmass a ha)
  intro b hb
  exact ⟨hb.1, hloc N hNloc u v huv hv j hj a ha b hb.1 hb.2⟩

/-- P0082 page 368 display 35 and page 369 displays 37 to 39. The inner
mass bound gives the minor moment of every parity filtered subinterval. -/
theorem parity_interval_moment (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (j : ℤ) (hj : j = 0 ∨ j = 1) (u v : ℕ → ℕ)
    (huv : ∀ N, u N ≤ v N) (hv : ∀ N, v N ≤ N) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (Finset.Ioc (u N) (v N)).filter (fun n => Even (nu γ n + j)),
            ‖∫ a in oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              OddTail467.integrand (F γ N ^ (6 * δ)) (F γ N)
                (calE γ κ N ^ (-(5 / 12 : ℝ))) (F γ n - j) a‖ ^ 2) ≤
            B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  refine eventual_block_moment γ h1 h2
    (fun N => (Finset.Ioc (u N) (v N)).filter (fun n => Even (nu γ n + j)))
    (fun n => F γ n - j) ?_ ?_
  · intro N
    exact (Finset.card_filter_le _ _).trans
      ((Nat.card_Ioc (u N) (v N)).le.trans ((Nat.sub_le _ _).trans (hv N)))
  · obtain ⟨δ₀, hδ₀, hδ⟩ := parity_interval_inner_mass γ h1 h2
    refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
    obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
    refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
    obtain ⟨C, hC, N₀, hN₀⟩ := hκ κ hκpos hκle
    exact ⟨C, hC, N₀, fun N hN => hN₀ N hN (u N) (v N) (huv N) (hv N) j hj⟩

/-- P0082 page 369 display 39. The lower even large phase section has the strip mass bound. -/
theorem low_even_inner_mass : type_of% @Decomp553a.leaf_inner_low_j0 := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hδ⟩ := parity_interval_inner_mass γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨C, hC, N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨C, hC, N₀, fun N hNle a ha => ?_⟩
  simpa only [indices_low_j0, lower_indices_interval] using
    hN N hNle (N / 2) (3 * N / 4) (by omega) (by omega) 0 (Or.inl rfl) a ha

/-- P0082 page 369 display 39. The lower odd large phase section has the strip mass bound. -/
theorem low_odd_inner_mass : type_of% @Decomp553c.leaf_inner_low_j1 := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hδ⟩ := parity_interval_inner_mass γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨C, hC, N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨C, hC, N₀, fun N hNle a ha => ?_⟩
  simpa only [indices_low_j1, lower_indices_interval] using
    hN N hNle (N / 2) (3 * N / 4) (by omega) (by omega) 1 (Or.inr rfl) a ha

/-- P0082 page 369 display 39. The upper odd large phase section has the strip mass bound. -/
theorem high_odd_inner_mass : type_of% @Decomp553d.leaf_inner_high_j1 := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hδ⟩ := parity_interval_inner_mass γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδlt
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨C, hC, N₀, hN⟩ := hκ κ hκpos hκle
  refine ⟨C, hC, N₀, fun N hNle a ha => ?_⟩
  simpa only [indices_high_j1, upper_indices_interval] using
    hN N hNle (3 * N / 4) (N) (by omega) (le_rfl) 1 (Or.inr rfl) a ha

/-- P0082 page 368 display 35 and page 369 displays 37 to 39.
The full half interval moments share parameter bounds for both parity choices. -/
theorem half_parity_moment : type_of% @UpJ200.Decomp509a.leaf_shifted_parity_moment := by
  intro γ h1 h2
  have hm (j : ℤ) (hj : j = 0 ∨ j = 1) :=
    parity_interval_moment γ h1 h2 j hj (fun N => N / 2) (fun N => N) (fun N => by omega) (fun _ => le_rfl)
  obtain ⟨d₀, hd₀, h₀⟩ := hm 0 (Or.inl rfl)
  obtain ⟨d₁, hd₁, h₁⟩ := hm 1 (Or.inr rfl)
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, fun δ hδ hδlt => ?_⟩
  obtain ⟨k₀, hk₀, h₀⟩ := h₀ δ hδ (hδlt.trans_le (min_le_left _ _))
  obtain ⟨k₁, hk₁, h₁⟩ := h₁ δ hδ (hδlt.trans_le (min_le_right _ _))
  refine ⟨min k₀ k₁, lt_min hk₀ hk₁, fun κ hκ hκle => ?_⟩
  obtain ⟨B₀, hB₀, N₀, h₀⟩ := h₀ κ hκ (hκle.trans (min_le_left _ _))
  obtain ⟨B₁, hB₁, N₁, h₁⟩ := h₁ κ hκ (hκle.trans (min_le_right _ _))
  refine ⟨max B₀ B₁, lt_of_lt_of_le hB₀ (le_max_left _ _), max N₀ N₁, fun N hN j hj => ?_⟩
  have hcoef (B : ℝ) (hB : B ≤ max B₀ B₁) :
      B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) ≤
        max B₀ B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.exp_pos _).le _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) (sq_nonneg _)
  rcases hj with rfl | rfl
  · exact (h₀ N (by omega)).trans (hcoef B₀ (le_max_left _ _))
  · exact (h₁ N (by omega)).trans (hcoef B₁ (le_max_right _ _))

#print axioms bounded_strip_gap
#print axioms lower_indices_interval
#print axioms upper_indices_interval

end LeanLab.ExceptionalSet.ParityBlockSupplies744
