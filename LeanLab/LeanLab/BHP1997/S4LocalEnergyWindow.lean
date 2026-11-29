/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the reduction of 2.11 to the arc bounds 2.12 to 2.15, for one fixed x.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4LocalEnergyArcIntegral
import LeanLab.BHP1997.S4LocalEnergyPrincipal
import LeanLab.BHP1997.S4LocalEnergyFarey

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS

/-- P0069 page 9 display 2.11 to 2.12, helper: finite union bound. The integral of a
nonnegative function over a set covered by finitely many measurable sets is at most the sum
of the integrals over the covering sets. -/
theorem s4_setIntegral_le_sum_cover {ι : Type*} (F : Finset ι) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (S : Set ℝ) (Sp : ι → Set ℝ) (hSm : MeasurableSet S)
    (hSpm : ∀ p ∈ F, MeasurableSet (Sp p)) (hint : ∀ p ∈ F, IntegrableOn f (Sp p))
    (hcov : S ⊆ ⋃ p ∈ F, Sp p) :
    ∫ t in S, f t ≤ ∑ p ∈ F, ∫ t in Sp p, f t := by
  rw [← integral_indicator hSm]
  have hsum : ∑ p ∈ F, ∫ t in Sp p, f t = ∫ t, ∑ p ∈ F, (Sp p).indicator f t := by
    rw [integral_finsetSum _ (fun p hp => (hint p hp).integrable_indicator (hSpm p hp))]
    exact Finset.sum_congr rfl fun p hp => (integral_indicator (hSpm p hp)).symm
  rw [hsum]
  have hnn : ∀ (p : ι) (t : ℝ), 0 ≤ (Sp p).indicator f t :=
    fun p t => indicator_nonneg (fun t _ => hf t) t
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun t => indicator_nonneg (fun t _ => hf t) t
  · exact integrable_finsetSum _ fun p hp => (hint p hp).integrable_indicator (hSpm p hp)
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ S
    · obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hcov ht)
      simp only [indicator_of_mem ht]
      calc f t = (Sp p).indicator f t := (indicator_of_mem htp f).symm
        _ ≤ ∑ p ∈ F, (Sp p).indicator f t :=
          Finset.single_le_sum (f := fun p => (Sp p).indicator f t) (fun i _ => hnn i t) hp
    · simp only [indicator_of_notMem ht]
      exact Finset.sum_nonneg fun i _ => hnn i t

/-- P0069 page 9 before display 2.12, helper: a point `t` of the complete period
`(1/Q, 1 + 1/Q]` within `1/(qQ)` of `r/q`, with `q + 1 < Q`, has `1 ≤ r ≤ q`, so the
fraction is one of the major arc centres. -/
theorem s4_arc_numerator_range (Q q : ℕ) (r : ℤ) (t : ℝ) (hq1 : 1 ≤ q) (hqQ : q + 1 < Q)
    (ht : t ∈ Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)))
    (habs : |t - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ))) : 1 ≤ r ∧ r ≤ q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hqQ' : (q : ℝ) + 1 < Q := by exact_mod_cast hqQ
  have hpos : (0 : ℝ) < q * Q := mul_pos hq hQ
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have e1 : (1 / (Q : ℝ) - 1 / ((q : ℝ) * Q)) * ((q : ℝ) * Q) = q - 1 := by
    field_simp
  have e2 : (r : ℝ) / q * ((q : ℝ) * Q) = r * Q := by
    field_simp
  have e3 : (1 + 1 / (Q : ℝ) + 1 / ((q : ℝ) * Q)) * ((q : ℝ) * Q) = q * Q + q + 1 := by
    field_simp
  have h1 : (q : ℝ) - 1 < r * Q := by
    rw [← e1, ← e2]
    exact mul_lt_mul_of_pos_right (by linarith [ht.1]) hpos
  have h2 : (r : ℝ) * Q ≤ q * Q + q + 1 := by
    rw [← e2, ← e3]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hpos.le
  constructor
  · by_contra hc
    have hr0 : (r : ℝ) ≤ 0 := by exact_mod_cast (by omega : r ≤ 0)
    nlinarith
  · by_contra hc
    have hr1 : (q : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : (q : ℤ) + 1 ≤ r)
    nlinarith

/-- P0069 page 9 displays 2.12 to 2.14 and page 10 display 2.15, helper: on one arc around
`r/q` of half width `1/(qQ)`, with the major arc removed when `q` is small, the energy of S2
is at most the uniform bound `Bd`. This combines the arc expansion with the two principal
bounds. -/
theorem s4_window_arc (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hsupp : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ∀ m ∈ Decomp561d.support561 (length512 ε x), b m ≠ 0 → Nat.Coprime m q)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((Decomp561d.support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ Decomp561d.support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((Decomp561d.support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          Decomp561d.characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd)
    (q : ℕ) (r : ℤ) (hq1 : 1 ≤ q) (hqQ : q ≤ order512 ε x) (hr : IsCoprime r (q : ℤ))
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAT : A ⊆ Icc (-1 / ((q : ℝ) * order512 ε x)) (1 / ((q : ℝ) * order512 ε x)))
    (hfar : q ≤ ⌊Real.log x ^ (2 * D)⌋₊ → ∀ η ∈ A,
      Real.log x ^ (4 * D) / (q * length512 ε x) ≤ |η|) :
    ∫ η in A, ‖polynomial512 (Decomp561d.support561 (length512 ε x)) b ((r : ℝ) / q + η)‖ ^ 2
      ≤ Bd := by
  have : NeZero q := ⟨by omega⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQr : (2 : ℝ) ≤ order512 ε x := by exact_mod_cast hQ
  have hT : (2 : ℝ) ≤ (q : ℝ) * order512 ε x := by nlinarith
  have hrU : IsUnit ((r : ℤ) : ZMod q) := by
    obtain ⟨a, c, hac⟩ := hr
    have h := congrArg (Int.cast : ℤ → ZMod q) hac
    push_cast at h
    rw [ZMod.natCast_self, mul_zero, add_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  have hsU : ∀ m ∈ Decomp561d.support561 (length512 ε x), b m ≠ 0 → IsUnit (m : ZMod q) :=
    fun m hm hbm => (ZMod.isUnit_iff_coprime m q).mpr (hsupp q hq1 hqQ m hm hbm)
  have h1 := s4_arc_integral (length512 ε x) ((q : ℝ) * order512 ε x) v hT b r hrU hsU (E q)
    A hA hAT
  have hhalf : ∀ η ∈ A, |η| ≤ 1 / 2 := by
    intro η hη
    have h := hAT hη
    have hle : 1 / ((q : ℝ) * order512 ε x) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hT
    rw [neg_div] at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hI : (∫ η in A, ‖polynomial512 (Decomp561d.support561 (length512 ε x))
        (fun _ => 1) η‖ ^ 2) ≤
      (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
        (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
       else ((Decomp561d.support561 (length512 ε x)).card : ℝ)) := by
    split_ifs with hL
    · have hY : 0 < length512 ε x := Real.rpow_pos_of_pos (by linarith) _
      have hlog : 0 < Real.log x ^ (4 * D) := Real.rpow_pos_of_pos (Real.log_pos hx) _
      have hqp : (0 : ℝ) < q := by linarith
      have hδ : 0 < Real.log x ^ (4 * D) / (q * length512 ε x) := by positivity
      have h2 := s4_principal_far (length512 ε x) _ hδ A hA
        (fun η hη => ⟨hfar hL η hη, hhalf η hη⟩)
      refine h2.trans (le_of_eq ?_)
      field_simp
    · refine s4_principal_all (length512 ε x) A hA (fun η hη => ?_)
      have h := abs_le.mp (hhalf η hη)
      exact ⟨by linarith [h.1], h.2⟩
  have ha : 0 ≤ 2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hI ha, harc q hq1 hqQ]

/-- P0069 page 5, helper: the minor arcs form a measurable set. -/
theorem s4_measurableSet_minor512 (ε D x : ℝ) : MeasurableSet (minor512 ε D x) := by
  unfold minor512 major512 period512
  refine measurableSet_Ioc.diff (measurableSet_Ioc.inter ?_)
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  exact Finset.measurableSet_biUnion _ fun r _ => measurableSet_Icc

/-- P0069 page 9 displays 2.11 to 2.14 and page 10 display 2.15, for one fixed x: the minor
arc part of the window (ζ - 1/H, ζ + 1/H) meets at most two punctured arcs, on each the
energy of S2 is at most the sum of the principal bound 2.14, the exceptional character bound
after 2.15 and q/φ(q) times the complementary character energy, so a uniform bound Bd for
that sum over q ≤ Q gives local energy at most 2 Bd. CONDITIONAL on the leaves of this
split. PROVED fable-20261129 S4. -/
theorem s4_window_bound (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (ζ Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x)
    (hsupp : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ∀ m ∈ Decomp561d.support561 (length512 ε x), b m ≠ 0 → Nat.Coprime m q)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((Decomp561d.support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ Decomp561d.support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((Decomp561d.support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          Decomp561d.characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd) :
    localMinorEnergy512 ε D x b ζ ≤ 2 * Bd := by
  have hx0 : 0 < x := by linarith
  set Y := length512 ε x with hYdef
  set Q := order512 ε x with hQdef
  set H : ℝ := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) with hHdef
  have hHpos : 0 < H := Real.rpow_pos_of_pos hx0 _
  have hHY : H = Y ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) := by
    rw [hHdef, hYdef, length512, Real.rpow_mul hx0.le]
  have hQle : (Q : ℝ) ≤ (Y ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)) ^ (1 / 2 : ℝ) / 2 := by
    rw [hQdef, order512]
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg hx0.le _) _) _) (by norm_num))
  have hρ : 2 * (1 / H) * (Q : ℝ) ^ 2 ≤ 1 := by
    rw [← hHY, ← Real.sqrt_eq_rpow] at hQle
    have hs : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHpos.le
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    rw [show 2 * (1 / H) * (Q : ℝ) ^ 2 = (2 * (Q : ℝ) ^ 2) / H by ring, div_le_one hHpos]
    nlinarith [Real.sqrt_nonneg H]
  obtain ⟨F, hcard, hF, hcov⟩ := s4_farey_two_arcs Q (by omega) (1 / H) hρ ζ
  set f : ℝ → ℝ := fun t => ‖polynomial512 (Decomp561d.support561 Y) b t‖ ^ 2 with hfdef
  have hfc : Continuous f := (continuous_polynomial512 _ _).norm.pow 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  set S : Set ℝ := Ioo (ζ - 1 / H) (ζ + 1 / H) ∩ minor512 ε D x with hSdef
  have hSm : MeasurableSet S := measurableSet_Ioo.inter (s4_measurableSet_minor512 ε D x)
  let Sp : ℕ × ℤ → Set ℝ := fun p =>
    S ∩ {t | |t - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / ((p.1 : ℝ) * (Q : ℝ))}
  have hSpm : ∀ p, MeasurableSet (Sp p) := fun p =>
    hSm.inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hint : ∀ p, IntegrableOn f (Sp p) := fun p =>
    (hfc.integrableOn_Icc (a := ζ - 1 / H) (b := ζ + 1 / H)).mono_set
      (fun t ht => Ioo_subset_Icc_self ht.1.1)
  have hcover : S ⊆ ⋃ p ∈ F, Sp p := by
    intro t ht
    obtain ⟨p, hp, hpt⟩ := hcov t ht.1
    exact mem_iUnion₂.mpr ⟨p, hp, ht, hpt⟩
  have hunion := s4_setIntegral_le_sum_cover F f hf0 S Sp hSm (fun p _ => hSpm p)
    (fun p _ => hint p) hcover
  have hBd0 : 0 ≤ Bd := by
    have h := s4_window_arc ε D x b v E Bd hx hQ hsupp harc 1 1 le_rfl (by omega)
      isCoprime_one_left ∅ MeasurableSet.empty (empty_subset _)
      (fun _ η hη => absurd hη (notMem_empty η))
    simpa using h
  have hterm : ∀ p ∈ F, ∫ t in Sp p, f t ≤ Bd := by
    rintro ⟨q, r⟩ hp
    obtain ⟨hq1, hqQ, hr⟩ := hF (q, r) hp
    simp only at hq1 hqQ hr
    have hemb : MeasurableEmbedding (fun η : ℝ => (r : ℝ) / (q : ℝ) + η) :=
      measurableEmbedding_addLeft _
    have htr := (measurePreserving_add_left volume ((r : ℝ) / (q : ℝ))).setIntegral_preimage_emb
      hemb f (Sp (q, r))
    rw [← htr]
    refine s4_window_arc ε D x b v E Bd hx hQ hsupp harc q r hq1 hqQ hr _
      ((hSpm (q, r)).preimage hemb.measurable) ?_ ?_
    · intro η hη
      have h : |(r : ℝ) / (q : ℝ) + η - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hη.2
      rw [add_sub_cancel_left] at h
      rw [neg_div]
      exact abs_le.mp h
    · intro hL η hη
      have hmin : (r : ℝ) / (q : ℝ) + η ∈ minor512 ε D x := hη.1.2
      have habs : |(r : ℝ) / (q : ℝ) + η - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hη.2
      have hper : (r : ℝ) / (q : ℝ) + η ∈ Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := hmin.1
      obtain ⟨hr1, hrq⟩ := s4_arc_numerator_range Q q r _ hq1 (by omega) hper habs
      by_contra hlt
      rw [not_le] at hlt
      apply hmin.2
      have hrn : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg (by omega)
      have hrR : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hrn
      have hcop : Nat.Coprime r.toNat q := Nat.isCoprime_iff_coprime.mp (by rw [hrn]; exact hr)
      refine ⟨hmin.1, ?_⟩
      simp only [mem_iUnion]
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, le_min hqQ hL⟩, r.toNat,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩, ?_⟩
      rw [hrR]
      obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
  have hfinal : ∑ p ∈ F, ∫ t in Sp p, f t ≤ 2 * Bd := by
    have h := Finset.sum_le_card_nsmul F _ Bd hterm
    rw [nsmul_eq_mul] at h
    have hc : (F.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  exact hunion.trans hfinal

end LeanLab.BHP1997.S4LocalEnergy
