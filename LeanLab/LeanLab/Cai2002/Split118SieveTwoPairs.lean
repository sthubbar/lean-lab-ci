/-
P0044, Cai 2002, page 598, Lemma 1 at display 4.10 of page 603: a second route to the exact statement
of leaf118TwoL_lemma1, through the Rosser weights and Buchstab's identity, whose one LEAF assumes
condition A2 in the form of Opera de Cribro (11.129), page 206 of papers/OperaDeCribro2010-ch11.txt:
∏_{w ≤ p < z'} (1 - g(p))⁻¹ ≤ (log z'/log w)(1 + K/log w) for every 2 ≤ w < z', here for z' ≤ z = D^{1/2}.
The LEAFs leaf118TwoI_iwaniec_upper, leaf118TwoR_main_term and leaf118TwoB_buchstab_sum assume it only
at z' = z; Theorem 11.13 is stated under (11.129) for every pair, so this route cites it exactly. The
density 1/(p - 1) satisfies the pair form by leaf118TwoI_A2_split118TwoA2, proved.
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoIwaniec
import LeanLab.Cai2002.Split118SieveTwoFirst
import LeanLab.Cai2002.CaiRosserWeight909

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Cai 2002 page 598, Lemma 1, the upper bound, reference [7]; Opera de Cribro Theorem 11.13
with κ = 1, β = 2, page 207 of papers/OperaDeCribro2010-ch11.txt, under (11.129) for every
2 ≤ w < z' ≤ z: at z = D^{1/2} the Buchstab form of the upper Rosser main term,
V(z) + Σ_q V(q) g(q) Σ_d g(d) over the chains d q failing D⁺ first at q, is at most
V(z)(F(2) + ε), F(2) = e^γ, once D ≥ D0(K, ε). Class HARD, cited wall: the inductive estimate of
Section 11.9 for the failing chains. -/
theorem leaf118TwoP_buchstab_sum (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D0, hbound⟩ := cai_rosser_upper_pair_bound_909 K ε hK hε
  refine ⟨D0, ?_⟩
  intro D hD P hP g hg hpair
  rw [← rosser_buchstab_split118TwoB D g P]
  exact hbound D hD P hP g hg hpair

/-- Page 603: for z' ≤ z the sifting primes of L in [w, z') are the primes p < z', (p, N) = 1,
p ≤ N, with p ≥ w, the set of leaf118TwoI_A2. -/
theorem pairs_set_eq_split118TwoP (N : ℕ) (z w z' : ℝ) (hz' : z' ≤ z) :
    ((range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ Nat.Coprime p N)).filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') =
      ((range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z' ∧ Nat.Coprime p N)).filter
        (fun p : ℕ => w ≤ (p : ℝ)) := by
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hr, hp, _, hc⟩, hw, hz⟩
    exact ⟨⟨hr, hp, hz, hc⟩, hw⟩
  · rintro ⟨⟨hr, hp, hz, hc⟩, hw⟩
    exact ⟨⟨hr, hp, lt_of_lt_of_le hz hz', hc⟩, hw, hz⟩

/-- Page 603, display 4.10, Lemma 1 applied to L: the exact statement of leaf118TwoL_lemma1 of
Split118SieveTwoLinear.lean, CONDITIONAL ON leaf118TwoP_buchstab_sum only, with the upper Rosser
weights, the proved upper bound property, Buchstab's identity, the proved A2 and the proved
counting step A1. -/
theorem leaf118TwoL_lemma1_split118TwoP (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        caiX118Two N 0.95 *
          (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
              (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
            (1 - 1 / ((p : ℝ) - 1))) * (Real.exp Real.eulerMascheroniConstant + δ) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  obtain ⟨K, hK, hA2⟩ := leaf118TwoI_A2_split118TwoA2
  obtain ⟨D0, hD0⟩ := leaf118TwoP_buchstab_sum K hK δ hδ
  obtain ⟨N1, hN1⟩ := sqrt_level_ge_split118TwoM B hB (max D0 2)
  obtain ⟨N2, hN2⟩ := caiX_nonneg_split118TwoL
  refine ⟨max N1 N2, fun N hev hN => ?_⟩
  set D := caiD118Two N 0.95 B with hDdef
  set PP := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
    (p : ℝ) < Real.sqrt D ∧ Nat.Coprime p N) with hPP
  have hs : max D0 2 ≤ Real.sqrt D := hN1 N (le_trans (le_max_left _ _) hN)
  have hX : 0 ≤ caiX118Two N 0.95 := hN2 N (le_trans (le_max_right _ _) hN)
  have hs2 : 2 ≤ Real.sqrt D := le_trans (le_max_right _ _) hs
  have hDnn : 0 ≤ D := by
    by_contra hneg
    have := Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hneg))
    linarith
  have hss : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDnn
  have hD0le : D0 ≤ D := by nlinarith [le_max_left D0 2]
  have hD1 : 1 < D := by nlinarith
  have hmem : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D ∧ Nat.Coprime p N := by
    intro p hp
    simp only [hPP, Finset.mem_filter] at hp
    exact hp.2
  have hg : ∀ p ∈ PP,
      0 ≤ (fun p : ℕ => 1 / ((p : ℝ) - 1)) p ∧ (fun p : ℕ => 1 / ((p : ℝ) - 1)) p < 1 := by
    intro p hp
    obtain ⟨hpp, _, hcop⟩ := hmem p hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp hcop (even_iff_two_dvd.mp hev)
    have h3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    simp only
    constructor
    · exact (one_div_pos.mpr (by linarith)).le
    · rw [div_lt_one (by linarith)]
      linarith
  have hpairs : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'),
          (1 - (fun p : ℕ => 1 / ((p : ℝ) - 1)) p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w) := by
    intro w z' hw hwz hz'
    rw [hPP, pairs_set_eq_split118TwoP N (Real.sqrt D) w z' hz']
    exact hA2 N hev z' w hw hwz
  have hmain := hD0 D hD0le PP (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩)
    (fun p : ℕ => 1 / ((p : ℝ) - 1)) hg hpairs
  rw [← rosser_buchstab_split118TwoB D (fun p : ℕ => 1 / ((p : ℝ) - 1)) PP] at hmain
  have hsupp : ∀ T ∈ PP.powerset, rosserLam118TwoI D T ≠ 0 → (((∏ p ∈ T, p : ℕ)) : ℝ) < D := by
    intro T hT hne
    have hup : rosserUpper118TwoI D T := by
      by_contra hc
      exact hne (by unfold rosserLam118TwoI; rw [if_neg hc])
    exact rosserUpper_lt_split118TwoR D hD1 T
      (fun p hp => (hmem p (Finset.mem_powerset.mp hT hp)).1.pos) hup
  have hc := sift_le_weights_split118TwoI N (Real.sqrt D) D PP hmem (rosserLam118TwoI D)
    (rosserLam_abs_le_split118TwoR D) hsupp
    (leaf118TwoR_upper_property D hD1 PP (fun p hp => (hmem p hp).1))
  have hm := mul_le_mul_of_nonneg_left hmain hX
  linarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.pairs_set_eq_split118TwoP
#print axioms LeanLab.Cai2002.leaf118TwoL_lemma1_split118TwoP
