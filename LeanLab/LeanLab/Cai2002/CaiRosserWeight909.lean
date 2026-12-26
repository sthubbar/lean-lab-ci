import LeanLab.Cai2002.Split118SieveTwoRosser
import LeanLab.AlmostPrimeSums.RosserComparison759
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Real
open scoped Topology
open LeanLab.AlmostPrimeSums LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserDelay759

noncomputable section
namespace LeanLab.Cai2002

/-- The list of primes above a position is its strict prefix,
and the primes at least that large include that position too. -/
private theorem cai_rosser_sorted_prefix_909 (T : Finset ℕ) (m : ℕ)
    (hm : m < (T.sort (· ≥ ·)).length) :
    let L := T.sort (· ≥ ·)
    let q := L[m]'hm
    (L.take m).toFinset = T.filter (fun p => q < p) ∧
      (L.take (m + 1)).toFinset = T.filter (fun p => q ≤ p) := by
  let L := T.sort (· ≥ ·)
  let q := L[m]'hm
  have hs : L.Pairwise (· > ·) := T.sortedGT_sort.pairwise
  have hcompare {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
      L[j]'hj < L[i]'hi := List.Pairwise.rel_getElem_of_lt hi hj hs hij
  have hlt {i : ℕ} (hi : i < L.length) : i < m ↔ q < L[i]'hi := by
    refine ⟨hcompare hi hm, ?_⟩
    intro h
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with hmi | hmi
    · subst i
      exact lt_irrefl _ h
    · exact (hcompare hm hi hmi).not_gt h
  have hle {i : ℕ} (hi : i < L.length) : i < m + 1 ↔ q ≤ L[i]'hi := by
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
      · exact ((hlt hi).1 h').le
      · subst i
        exact le_rfl
    · intro h
      by_contra hn
      have hmi : m < i := by omega
      exact (hcompare hm hi hmi).not_ge h
  have ht : L.toFinset = T := T.sort_toFinset _
  change (L.take m).toFinset = T.filter (fun p => q < p) ∧
      (L.take (m + 1)).toFinset = T.filter (fun p => q ≤ p)
  have hprefix (r : ℕ) (P : ℕ → Prop) [DecidablePred P]
      (hc : ∀ i (hi : i < L.length), i < r ↔ P (L[i]'hi)) :
      (L.take r).toFinset = T.filter P := by
    ext p
    have hmem : p ∈ T ↔ p ∈ L := by rw [← ht, List.mem_toFinset]
    simp only [List.mem_toFinset, Finset.mem_filter, hmem, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨List.getElem_mem (lt_min_iff.mp hi).2, (hc i (lt_min_iff.mp hi).2).1 (lt_min_iff.mp hi).1⟩
    · rintro ⟨hp, hP⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨i, lt_min ((hc i hi).2 hP) hi, rfl⟩
  exact ⟨hprefix m _ (fun _ hi => hlt hi), hprefix (m + 1) _ (fun _ hi => hle hi)⟩

/-- The set form of the upper Rosser support is its sorted list form. -/
private theorem cai_rosser_sort_condition_909 (D : ℝ) (T : Finset ℕ) :
    rosserUpper118TwoI D T ↔
      let L := T.sort (· ≥ ·)
      ∀ m < L.length, m % 2 = 0 →
        (((L.take m).prod : ℕ) : ℝ) * ((L.getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  classical
  let L := T.sort (· ≥ ·)
  have ht : L.toFinset = T := T.sort_toFinset _
  have hnd : L.Nodup := T.sort_nodup _
  have hconvert (m : ℕ) (hm : m < L.length) :
      let q := L[m]'hm
      (∏ p ∈ T.filter (fun p => q < p), p) = (L.take m).prod ∧
      ((T.filter (fun p => q ≤ p)).card = m + 1) ∧ L.getD m 0 = q := by
    let q := L[m]'hm
    obtain ⟨hp, hc⟩ := cai_rosser_sorted_prefix_909 T m hm
    change (L.take m).toFinset = T.filter (fun p => q < p) at hp
    change (L.take (m + 1)).toFinset = T.filter (fun p => q ≤ p) at hc
    change (∏ p ∈ T.filter (fun p => q < p), p) = (L.take m).prod ∧
      (T.filter (fun p => q ≤ p)).card = m + 1 ∧ L.getD m 0 = q
    refine ⟨?_, ?_, ?_⟩
    · rw [← hp]
      simpa using (List.prod_toFinset id (show (L.take m).Nodup from hnd.take))
    · rw [← hc, List.toFinset_card_of_nodup (show (L.take (m + 1)).Nodup from hnd.take), List.length_take, min_eq_left
        (Nat.succ_le_of_lt hm)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, q]
  change rosserUpper118TwoI D T ↔ ∀ m < L.length, m % 2 = 0 →
    (((L.take m).prod : ℕ) : ℝ) * ((L.getD m 0 : ℕ) : ℝ) ^ 3 < D
  constructor
  · intro h m hm hmod
    let q := L[m]'hm
    have hq : q ∈ T := ht ▸ List.mem_toFinset.mpr (List.getElem_mem hm)
    obtain ⟨hp, hc, hq'⟩ := hconvert m hm
    have hodd : Odd (T.filter (fun p => q ≤ p)).card := by
      rw [hc, Nat.odd_iff]
      omega
    rw [← hp, hq']
    exact h q hq hodd
  · intro h q hq hodd
    have hqL : q ∈ L := List.mem_toFinset.mp (ht.symm ▸ hq)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hqL
    obtain ⟨hp, hc, hq'⟩ := hconvert m hm
    rw [hc, Nat.odd_iff] at hodd
    have hmod : m % 2 = 0 := by omega
    simpa only [← hp, hq'] using h m hm hmod

/-- Cai 2002 page 598, Lemma 1. The set-of-primes form of the upper
Rosser weight agrees with the sorted prime-factor form used in the
beta sieve of Friedlander and Iwaniec, page 188, display 11.18, at beta equal to two. -/
theorem cai_rosser_upper_weight_eq_909 (D : ℝ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    rosserLam118TwoI D T =
      LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D true (∏ p ∈ T, p) := by
  classical
  let d := ∏ p ∈ T, p
  have hpr : d.primeFactors = T := Nat.primeFactors_prod hT
  have hsf : Squarefree d := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hT p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT p hp) (hT q hq)).2 hpq)
  have hcard : ArithmeticFunction.cardFactors d = T.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← List.toFinset_card_of_nodup hsf.nodup_primeFactorsList,
      Nat.toFinset_factors, hpr]
  have hmu : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ T.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, hcard]
    norm_cast
  rw [rosserLam118TwoI, LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight,
    LeanLab.AlmostPrimeSums.Decomp1527b.decPrimes]
  change (if rosserUpper118TwoI D T then (-1 : ℝ) ^ T.card else 0) =
    if Squarefree d ∧ (∀ m < (d.primeFactors.sort (· ≥ ·)).length, (true = true ↔ m % 2 = 0) →
      (((d.primeFactors.sort (· ≥ ·)).take m).prod : ℝ) *
        ((d.primeFactors.sort (· ≥ ·)).getD m 0 : ℝ) ^ 3 < D)
    then (ArithmeticFunction.moebius d : ℝ) else 0
  rw [hpr, hmu]
  simp only [hsf, true_and, eq_self, true_iff]
  rw [cai_rosser_sort_condition_909]
  by_cases h : ∀ m < (T.sort (· ≥ ·)).length, m % 2 = 0 →
      (((T.sort (· ≥ ·)).take m).prod : ℝ) *
        ((T.sort (· ≥ ·)).getD m 0 : ℝ) ^ 3 < D
  · simp
  · simp

/-- Cai 2002 page 598, Lemma 1, at sifting ratio two. The upper
Rosser main sum under the pair density condition is at most the
sieve volume times exp gamma plus any fixed positive reserve. -/
theorem cai_rosser_upper_pair_bound_909 (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) < sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
      (∀ w z : ℝ, 2 ≤ w → w < z → z ≤ sqrt D →
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ ≤
          log z / log w * (1 + K / log w)) →
      (∑ T ∈ P.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p) ≤
        (∏ p ∈ P, (1 - g p)) * (exp eulerMascheroniConstant + ε) := by
  classical
  obtain ⟨C, hC, hc⟩ := allStopping535_global_comparison759 K hK.le
  have htend : Tendsto (fun D : ℝ => C * log D ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_log_atTop).const_mul C
  obtain ⟨D1, hD1⟩ := eventually_atTop.mp (htend.eventually_lt_const hε)
  refine ⟨max D1 4, ?_⟩
  intro D hD P hP g hg hpair
  let z := sqrt D
  have hD4 : 4 ≤ D := (le_max_right _ _).trans hD
  have hD0 : 0 < D := by linarith
  have hz : 2 ≤ z := by
    change 2 ≤ sqrt D
    rw [le_sqrt (by norm_num) hD0.le]
    nlinarith
  have hlogz : 0 < log z := log_pos (by linarith)
  have hratio : log D / log z = 2 := by
    change log D / log (sqrt D) = 2
    rw [log_sqrt hD0.le]
    field_simp [ne_of_gt (log_pos (by linarith : 1 < D))]
  let Ppos := P.filter (fun p => 0 < g p)
  have hPsub : Ppos ⊆ P := filter_subset _ _
  have hprime : ∀ p ∈ Ppos, p.Prime := fun p hp => (hP p (hPsub hp)).1
  have hprodEq (Q : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] (hQ : Q ⊆ P) :
      (∏ p ∈ (Q.filter f).filter (fun p => 0 < g p), (1 - g p)⁻¹) =
        ∏ p ∈ Q.filter f, (1 - g p)⁻¹ := by
    rw [Finset.prod_filter]
    apply prod_congr rfl
    intro p hp
    split_ifs with hp'
    · rfl
    · have hzero : g p = 0 := le_antisymm (le_of_not_gt hp') (hg p (hQ (mem_filter.mp hp).1)).1
      simp [hzero]
  have hvol : (∏ p ∈ Ppos, (1 - g p)) = ∏ p ∈ P, (1 - g p) := by
    rw [show Ppos = P.filter (fun p => 0 < g p) by rfl, Finset.prod_filter]
    apply prod_congr rfl
    intro p hp
    split_ifs with h
    · rfl
    · simp [le_antisymm (le_of_not_gt h) (hg p hp).1]
  have hsum :
      (∑ T ∈ Ppos.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p) =
        ∑ T ∈ P.powerset, rosserLam118TwoI D T * ∏ p ∈ T, g p := by
    refine sum_subset (powerset_mono.mpr hPsub) ?_
    intro T hT hn
    have htp : T ⊆ P := mem_powerset.mp hT
    rw [mem_powerset] at hn
    obtain ⟨p, hp, hp'⟩ := not_subset.mp hn
    have hnpos : ¬ 0 < g p := fun h => hp' (mem_filter.mpr ⟨htp hp, h⟩)
    have hz' : g p = 0 := le_antisymm (le_of_not_gt hnpos) (hg p (htp hp)).1
    rw [prod_eq_zero hp hz', mul_zero]
  let PP := ∏ p ∈ Ppos, p
  have hPPos : PP.primeFactors = Ppos := Nat.primeFactors_prod hprime
  have hsq : Squarefree PP := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hprime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).2 hpq)
  let A : BoundingSieve :=
    { support := ∅
      prodPrimes := PP
      prodPrimes_squarefree := hsq
      weights := fun _ => 0
      weights_nonneg := fun _ => le_rfl
      totalMass := 0
      nu := ArithmeticFunction.prodPrimeFactors g
      nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
      nu_pos_of_prime := by
        intro p hp hd
        have hp' : p ∈ PP.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
        rw [hPPos] at hp'
        simpa [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors] using
          (mem_filter.mp hp').2
      nu_lt_one_of_prime := by
        intro p hp hd
        have hp' : p ∈ PP.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
        rw [hPPos] at hp'
        simpa [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors] using
          (hg p (hPsub hp')).2 }
  have hnu {p : ℕ} (hp : p ∈ Ppos) : A.nu p = g p := by
    have h := hprime p hp
    simp [A, ArithmeticFunction.prodPrimeFactors_apply h.ne_zero, h.primeFactors]
  have hden : LinearDensity A K := by
    intro w b hw hwb
    change (∏ p ∈ PP.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b),
      (1 - A.nu p)⁻¹) ≤ _
    rw [hPPos]
    have heq : (∏ p ∈ Ppos.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 - A.nu p)⁻¹) =
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 - g p)⁻¹ := by
      calc
        _ = ∏ p ∈ Ppos.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 - g p)⁻¹ := by
          apply prod_congr rfl
          intro p hp
          rw [hnu (mem_filter.mp hp).1]
        _ = _ := by
          rw [show Ppos.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b) =
              (P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b)).filter (fun p => 0 < g p) by
            simp only [Ppos, filter_filter, and_comm]]
          exact hprodEq P _ Subset.rfl
    rw [heq]
    by_cases hb : b ≤ z
    · exact hpair w b hw hwb hb
    · by_cases hwz : w < z
      · have he : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b) =
          P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
          apply filter_congr
          intro p hp
          have hpz : (p : ℝ) < z := (hP p hp).2
          simp only [hpz, hpz.trans (lt_of_not_ge hb), and_true]
        rw [he]
        refine (hpair w z hw hwz le_rfl).trans ?_
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (log_le_log (by linarith) (le_of_not_ge hb))
            (log_nonneg (by linarith : 1 ≤ w)))
          (add_nonneg zero_le_one (div_nonneg hK.le (log_nonneg (by linarith : 1 ≤ w))))
      · have he : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < b) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro p hp h
          exact (hP p hp).2.not_ge ((le_of_not_gt hwz).trans h.1)
        rw [he, prod_empty]
        have hlw : 0 < log w := log_pos (by linarith)
        have hr := (one_le_div hlw).2 (log_le_log (by linarith) hwb.le)
        exact one_le_mul_of_one_le_of_one_le hr
          (le_add_of_nonneg_right (div_nonneg hK.le hlw.le))
  have hcut : ∀ p ∈ A.prodPrimes.primeFactors, (p : ℝ) < z := by
    change ∀ p ∈ PP.primeFactors, (p : ℝ) < z
    rw [hPPos]
    exact fun p hp => (hP p (hPsub hp)).2
  have hfull : A.prodPrimes.primeFactors = Ppos := hPPos
  have hfilter := filter_eq_self.mpr hcut
  have hmain := RosserRecursion759.subsetMain535_eq_stopping A D z true
  simp only [RosserRecursion759.prefixVolume535, hfilter, ite_true] at hmain
  have hstop := hc A true D z hz (by linarith) (by rw [hratio]; norm_num) (by simp) hden
  simp only [RosserRecursion759.prefixVolume535, hfilter, hratio, jrResidual759, ite_true] at hstop
  have hF : jr1965F 2 = exp eulerMascheroniConstant := by
    rw [jr1965F_eq_of_le_three (by norm_num : (2 : ℝ) ≤ 3)]
    ring
  have hweight : jrWeight759 true 2 ≤ 1 := by
    change 3 * exp (-max (2 : ℝ) 3) / 2 ≤ 1
    rw [max_eq_right (by norm_num : (2 : ℝ) ≤ 3)]
    have hh : exp (-3 : ℝ) ≤ 1 / 2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (3 : ℝ)])
    linarith
  have he : C * log D ^ (-(1 / 3 : ℝ)) ≤ ε := (hD1 D ((le_max_left _ _).trans hD)).le
  have he0 : 0 ≤ C * log D ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg hC.le (rpow_nonneg (log_pos (by linarith : 1 < D)).le _)
  have hV : 0 ≤ ∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p) := by
    rw [hfull]
    exact prod_nonneg fun p hp => by rw [hnu hp]; linarith [(hg p (hPsub hp)).2]
  have hmain' : RosserRecursion759.subsetMain535 A Ppos D true ≤
      (∏ p ∈ A.prodPrimes.primeFactors, (1 - A.nu p)) * (exp eulerMascheroniConstant + ε) := by
    rw [← hfull, hmain]
    rw [hF] at hstop
    have hb := mul_le_mul_of_nonneg_left hweight he0
    have h := mul_le_mul_of_nonneg_left
      (add_le_add_left (hb.trans (by simpa using he))
        (exp eulerMascheroniConstant - 1)) hV
    linarith only [hstop, h]
  rw [← hsum, ← hvol]
  rw [hfull] at hmain'
  have hVolA : (∏ p ∈ Ppos, (1 - A.nu p)) = ∏ p ∈ Ppos, (1 - g p) := by
    exact prod_congr rfl (fun p hp => by rw [hnu hp])
  rw [hVolA] at hmain'
  refine (le_of_eq ?_).trans hmain'
  unfold RosserRecursion759.subsetMain535
  apply sum_congr rfl
  intro T hT
  rw [cai_rosser_upper_weight_eq_909 D T (fun p hp => hprime p ((mem_powerset.mp hT) hp))]
  congr 1
  exact prod_congr rfl (fun p hp => (hnu ((mem_powerset.mp hT) hp)).symm)

end LeanLab.Cai2002
