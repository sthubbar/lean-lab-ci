import LeanLab.ExceptionalSet.SPLIT_leaf_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.SPLIT_leaf_high_j1_large_phase_localizes
import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j0
import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j1

/-!
Parity block localization on the truncated domain.
Brüdern and Perelli page 368 Lemma 9 and page 369 display 39.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BlockLocalization745

open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a (blockPhase)

/-- With a parity selected interval of indices, large phases in the truncated
window lie in strips whose integer indices satisfy the finite height bound. -/
theorem block_window_localizes (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (j : ℤ) (hj : j = 0 ∨ j = 1) (s : ℕ → Finset ℕ) (lo hi : ℕ → ℕ)
    (hlo : ∀ N, lo N ≤ hi N) (hhi : ∀ N, hi N ≤ N)
    (hs : ∀ N, s N = (Finset.Ioc (lo N) (hi N)).filter (fun n => Even (nu γ n + j))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                  ‖blockPhase (s N) (fun n => F γ n - j) (b - a)‖ →
                ∃ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) ∧
                  |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
  obtain ⟨d, hd, hloc⟩ := ParityInterval745.parity_interval_localizes γ h1 h2
  refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδcap => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ (hδcap.trans_le (min_le_left _ _))
  refine ⟨k, hk, fun κ hκ hκcap => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ hκcap
  obtain ⟨Np, hp⟩ := phase_window_parameters γ δ κ h1 h2 hδ
    (hδcap.trans_le (min_le_right _ _)).le hκ
  refine ⟨max N₀ Np, fun N hN a ha b hb hlarge => ?_⟩
  have ht : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hnear : ∃ h : ℤ, |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
    rw [blockPhase, hs] at hlarge
    exact hloc N hN₀ j hj (lo N) (hi N) (hlo N) (hhi N) (b - a) ht hlarge
  obtain ⟨h, hh⟩ := hnear
  obtain ⟨-, -, -, -, -, -, -, hheight, hr⟩ := hp N ((le_max_right _ _).trans hN)
  exact ⟨h, half_integer_height _ _ _ h hr ht hh hheight, hh⟩

/-- The lower block with even floors localizes at the sealed radius. -/
theorem low_j0_large_phase_localizes :
    type_of% @Decomp553a.leaf_low_j0_large_phase_localizes := by
  classical
  intro γ h1 h2
  have hblock : ∀ N, Decomp553a.indices_low_j0 γ N =
      (Finset.Ioc (N / 2) (3 * N / 4)).filter (fun n => Even (nu γ n + (0 : ℤ))) := by
    intro N
    ext n
    simp only [Decomp553a.indices_low_j0, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
      exact ⟨⟨hinterval.1, hcut⟩, hparity⟩
    · rintro ⟨hinterval, hparity⟩
      exact ⟨⟨⟨hinterval.1, by omega⟩, hparity⟩, hinterval.2⟩
  obtain ⟨d, hd, hloc⟩ := block_window_localizes γ h1 h2 0 (Or.inl rfl)
    (Decomp553a.indices_low_j0 γ) (fun N => N / 2) (fun N => 3 * N / 4)
    (by intro N; omega) (by intro N; omega) hblock
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ hκk
  refine ⟨N₀, fun N hN a ha b hb hlarge => ?_⟩
  obtain ⟨h, -, hgap⟩ := hloc N hN a ha b hb hlarge
  exact ⟨h, hgap⟩

/-- The lower block with odd floors localizes at the sealed radius. -/
theorem low_j1_large_phase_localizes :
    type_of% @Decomp553c.leaf_low_j1_large_phase_localizes := by
  classical
  intro γ h1 h2
  have hblock : ∀ N, Decomp553c.indices_low_j1 γ N =
      (Finset.Ioc (N / 2) (3 * N / 4)).filter (fun n => Even (nu γ n + (1 : ℤ))) := by
    intro N
    ext n
    simp only [Decomp553c.indices_low_j1, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
      exact ⟨⟨hinterval.1, hcut⟩, hparity⟩
    · rintro ⟨hinterval, hparity⟩
      exact ⟨⟨⟨hinterval.1, by omega⟩, hparity⟩, hinterval.2⟩
  obtain ⟨d, hd, hloc⟩ := block_window_localizes γ h1 h2 1 (Or.inr rfl)
    (Decomp553c.indices_low_j1 γ) (fun N => N / 2) (fun N => 3 * N / 4)
    (by intro N; omega) (by intro N; omega) hblock
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ hκk
  refine ⟨N₀, fun N hN a ha b hb hlarge => ?_⟩
  obtain ⟨h, -, hgap⟩ := hloc N hN a ha b hb hlarge
  exact ⟨h, hgap⟩

/-- Large phases on the upper block with even floors lie in the sealed strips. -/
theorem high_j0_large_phase_strip :
    type_of% @Decomp553b.leaf_high_j0_large_phase_strip := by
  classical
  intro γ h1 h2
  have hblock : ∀ N, Decomp553b.indices_high_j0 γ N =
      (Finset.Ioc (3 * N / 4) N).filter (fun n => Even (nu γ n + (0 : ℤ))) := by
    intro N
    ext n
    simp only [Decomp553b.indices_high_j0, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
      exact ⟨⟨by omega, hinterval.2⟩, hparity⟩
    · rintro ⟨hinterval, hparity⟩
      exact ⟨⟨⟨by omega, hinterval.2⟩, hparity⟩, by omega⟩
  obtain ⟨d, hd, hloc⟩ := block_window_localizes γ h1 h2 0 (Or.inl rfl)
    (Decomp553b.indices_high_j0 γ) (fun N => 3 * N / 4) id (by intro N; dsimp; omega) (fun _ => le_rfl) hblock
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ hκk
  refine ⟨N₀, fun N hN a ha b hb hlarge => ?_⟩
  obtain ⟨h, hh, hgap⟩ := hloc N hN a ha b hb hlarge
  refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices _ h hh, ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp hgap
  exact ⟨by linarith, by linarith⟩

/-- The upper block with even floors is small away from the bounded strips. -/
theorem high_j0_off_lattice_block_small :
    type_of% @Decomp553b.leaf_high_j0_off_lattice_block_small := by
  intro γ h1 h2
  obtain ⟨d, hd, hloc⟩ := high_j0_large_phase_strip γ h1 h2
  refine ⟨d, hd, fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ hκk
  refine ⟨N₀, fun N hN a ha b hb hoff => le_of_not_gt (fun hlarge => ?_)⟩
  obtain ⟨h, hindex, hstrip⟩ := Set.mem_iUnion₂.mp (hloc N hN a ha b hb hlarge)
  have hh : (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
    rw [stripIndices, Finset.mem_Icc] at hindex
    have hfloor : |h| ≤ ⌊calE γ κ N ^ (3 / 4 : ℝ)⌋ := abs_le.mpr hindex
    rw [← Int.cast_abs]
    exact (Int.cast_le.mpr hfloor).trans (Int.floor_le _)
  have hgap : |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1) := by
    obtain ⟨ha, hb⟩ := Set.mem_Icc.mp hstrip
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hgap) (hoff h hh)

/-- The upper block with odd floors is small away from the bounded strips. -/
theorem high_j1_off_lattice_block_small :
    type_of% @Decomp553d.leaf_high_j1_off_lattice_block_small := by
  intro γ h1 h2
  obtain ⟨d, hd, hloc⟩ := Decomp553d.leaf_high_j1_large_phase_localizes γ h1 h2
  obtain ⟨d', hd', hidx⟩ := Decomp553d.leaf_high_j1_strip_index_bounded γ h1 h2
  refine ⟨min d d', lt_min hd hd', fun δ hδ hδd => ?_⟩
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ (hδd.trans_le (min_le_left _ _))
  obtain ⟨k', hk', hidx⟩ := hidx δ hδ (hδd.trans_le (min_le_right _ _))
  refine ⟨min k k', lt_min hk hk', fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hloc⟩ := hloc κ hκ (hκk.trans (min_le_left _ _))
  obtain ⟨N₁, hidx⟩ := hidx κ hκ (hκk.trans (min_le_right _ _))
  refine ⟨max N₀ N₁, fun N hN a ha b hb hoff => le_of_not_gt (fun hlarge => ?_)⟩
  obtain ⟨h, hgap⟩ := hloc N ((le_max_left _ _).trans hN) a ha b hb hlarge
  exact (not_lt_of_ge hgap) (hoff h (hidx N ((le_max_right _ _).trans hN) a ha b hb h hgap))

/-- The large phase part of the inner integral over a parity selected interval
has the shifted minor arc mass bound of display 39. -/
theorem block_inner_mass (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (j : ℤ) (hj : j = 0 ∨ j = 1) (s : ℕ → Finset ℕ) (lo hi : ℕ → ℕ)
    (hlo : ∀ N, lo N ≤ hi N) (hhi : ∀ N, hi N ≤ N)
    (hs : ∀ N, s N = (Finset.Ioc (lo N) (hi N)).filter (fun n => Even (nu γ n + j))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            (∫ b in oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N) ∩
              {b | (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (s N) (fun n => F γ n - j) (b - a)‖},
              mass (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N ^ (-(5 / 12 : ℝ))) b) ≤
                6 * C * F γ N * calE γ κ N ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨d, hd, hloc⟩ := block_window_localizes γ h1 h2 j hj s lo hi hlo hhi hs
  obtain ⟨dm, hdm, hminor⟩ := UpJ200.MinorSup446.leaf_minor_sup_supplied γ h1 h2
  refine ⟨min (min d dm) 1, lt_min (lt_min hd hdm) one_pos, fun δ hδ hδcap => ?_⟩
  have hδd := hδcap.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδdm := hδcap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 := (hδcap.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hloc⟩ := hloc δ hδ hδd
  obtain ⟨C, hC, Nm, hminor⟩ := hminor δ hδ hδdm
  refine ⟨k, hk, fun κ hκ hκcap => ?_⟩
  obtain ⟨Nl, hloc⟩ := hloc κ hκ hκcap
  obtain ⟨Np, hp⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδ1 hκ
  refine ⟨C, hC, max Nl (max Nm Np), fun N hN a ha => ?_⟩
  obtain ⟨-, hE, -, hlog, hscale, hTX, -, -, -⟩ := hp N (by omega)
  have hXpos : 0 < F γ N := Real.exp_pos _
  have hΔ : calE γ κ N ^ (-(5 / 12 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hE (by norm_num)
  apply prime_strip_inner (calE γ κ N) (F γ N) C δ hE.le hXpos hC.le hΔ hTX hlog hscale
    (hminor N (by omega)) a _ Set.inter_subset_left
  intro b hb
  obtain ⟨h, hh, hgap⟩ := hloc N (by omega) a ha b hb.1 hb.2
  refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices _ h hh, ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp hgap
  exact ⟨by linarith, by linarith⟩

/-- Display 39 on the assigned lower block with even floors. -/
theorem inner_low_j0 : type_of% @Decomp553a.leaf_inner_low_j0 := by
  classical
  intro γ h1 h2
  refine block_inner_mass γ h1 h2 0 (Or.inl rfl)
    (Decomp553a.indices_low_j0 γ) (fun N => N / 2) (fun N => 3 * N / 4) (by intro N; omega) (by intro N; omega) ?_
  intro N
  ext n
  simp only [Decomp553a.indices_low_j0, Finset.mem_filter, Finset.mem_Ioc, id_eq]
  constructor
  · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
    exact ⟨⟨hinterval.1, hcut⟩, hparity⟩
  · rintro ⟨hinterval, hparity⟩
    exact ⟨⟨⟨hinterval.1, by omega⟩, hparity⟩, hinterval.2⟩

/-- Display 39 on the assigned upper block with even floors. -/
theorem inner_high_j0 : type_of% @Decomp553b.leaf_inner_high_j0 := by
  classical
  intro γ h1 h2
  refine block_inner_mass γ h1 h2 0 (Or.inl rfl)
    (Decomp553b.indices_high_j0 γ) (fun N => 3 * N / 4) id (by intro N; dsimp; omega) (fun _ => le_rfl) ?_
  intro N
  ext n
  simp only [Decomp553b.indices_high_j0, Finset.mem_filter, Finset.mem_Ioc, id_eq]
  constructor
  · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
    exact ⟨⟨by omega, hinterval.2⟩, hparity⟩
  · rintro ⟨hinterval, hparity⟩
    exact ⟨⟨⟨by omega, hinterval.2⟩, hparity⟩, by omega⟩

/-- Display 39 on the assigned lower block with odd floors. -/
theorem inner_low_j1 : type_of% @Decomp553c.leaf_inner_low_j1 := by
  classical
  intro γ h1 h2
  refine block_inner_mass γ h1 h2 1 (Or.inr rfl)
    (Decomp553c.indices_low_j1 γ) (fun N => N / 2) (fun N => 3 * N / 4) (by intro N; omega) (by intro N; omega) ?_
  intro N
  ext n
  simp only [Decomp553c.indices_low_j1, Finset.mem_filter, Finset.mem_Ioc, id_eq]
  constructor
  · rintro ⟨⟨hinterval, hparity⟩, hcut⟩
    exact ⟨⟨hinterval.1, hcut⟩, hparity⟩
  · rintro ⟨hinterval, hparity⟩
    exact ⟨⟨⟨hinterval.1, by omega⟩, hparity⟩, hinterval.2⟩

/-- Display 39 on the assigned upper block with odd floors. -/
theorem inner_high_j1 : type_of% @Decomp553d.leaf_inner_high_j1 :=
  Decomp553d.leaf_inner_high_j1_split

end LeanLab.ExceptionalSet.BlockLocalization745
