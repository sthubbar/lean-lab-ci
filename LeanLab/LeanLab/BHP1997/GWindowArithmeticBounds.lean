/-
The integer residue sums approximate the signed g window energy.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.GWindowArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

private theorem g_window_sum_on_residue {G : Type*} [AddCommMonoid G] {L U M r : ℕ} (hM : 0 < M) (hr : r < M)
    (hrL : r ≤ L) (hLU : L ≤ U) (f : ℕ → G) :
    (∑ n ∈ (Finset.Ioc L U).filter (fun n => n % M = r), f n) =
      ∑ k ∈ Finset.Ioc ((L - r) / M) ((U - r) / M), f (r + M * k) := by
  have hlo (k : ℕ) : L < r + M * k ↔ (L - r) / M < k := by
    rw [Nat.div_lt_iff_lt_mul hM, mul_comm k M]
    omega
  have hhi (k : ℕ) : r + M * k ≤ U ↔ k ≤ (U - r) / M := by
    have hrU := hrL.trans hLU
    rw [Nat.le_div_iff_mul_le hM, mul_comm k M]
    omega
  symm
  refine Finset.sum_bij (fun k _ => r + M * k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hkL, hkU⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hlo k).mpr hkL, (hhi k).mpr hkU⟩,
      by simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  · intro k _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
  · intro n hn
    obtain ⟨hnLU, hnMod⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnL, hnU⟩ := Finset.mem_Ioc.mp hnLU
    have heq : r + M * (n / M) = n := by
      simpa only [hnMod] using Nat.mod_add_div n M
    refine ⟨n / M, Finset.mem_Ioc.mpr ⟨(hlo _).mp ?_, (hhi _).mp ?_⟩, heq⟩
    · rwa [heq]
    · rwa [heq]

open scoped BigOperators

private lemma affineSumIoc {a b : ℕ} (hab : a ≤ b) (C D : ℝ) :
    (∑ k ∈ Finset.Ioc a b, (C + D * (k : ℝ))) =
      ((b : ℝ) - a) * (C + D * ((a : ℝ) + b + 1) / 2) := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ioc_succ_top h, ih h]
      push_cast
      ring
    · have h' : a = b + 1 := by omega
      subst a
      simp

private lemma mod_add_eq_zero_iff_residue (m d p : ℕ) (hp : 0 < p) :
    (m + d) % p = 0 ↔ m % p = (p - d % p) % p := by
  have hm := Nat.mod_lt m hp
  have hd := Nat.mod_lt d hp
  rw [Nat.add_mod]
  by_cases hz : d % p = 0
  · simp [hz]
  · have hpD : p - d % p < p := by omega
    rw [Nat.mod_eq_of_lt hpD]
    by_cases hl : m % p + d % p < p
    · rw [Nat.mod_eq_of_lt hl]
      omega
    · have hred : (m % p + d % p) % p = m % p + d % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ m % p + d % p)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hred]
      omega

private lemma residueAffineError {L U M r : ℕ} (hM : 0 < M) (hr : r < M)
    (hML : M ≤ L) (hLU : L ≤ U) (α β : ℝ) (hα : 0 ≤ α) :
    |(∑ n ∈ (Finset.Ioc L U).filter (fun n => n % M = r), (α * (n : ℝ) + β)) -
      (∑ n ∈ Finset.Ioc L U, (α * (n : ℝ) + β)) / M| ≤
      2 * α * U + |β| := by
  by_cases hLUeq : L = U
  · subst U
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, zero_div, sub_zero, abs_zero]
    positivity
  have hLt : L < U := lt_of_le_of_ne hLU hLUeq
  have hrL : r ≤ L := hr.le.trans hML
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  let l := (L - r) / M
  let u := (U - r) / M
  let rl : ℝ := ((L - r) % M : ℕ)
  let ru : ℝ := ((U - r) % M : ℕ)
  let N : ℝ := (u : ℝ) - l
  let mid : ℝ := ((L : ℝ) + U + 1) / 2
  let midResidue : ℝ := (r : ℝ) + (M : ℝ) * ((l : ℝ) + u + 1) / 2
  let μ : ℝ := α * mid + β
  let ν : ℝ := α * midResidue + β
  have horder : l ≤ u := Nat.div_le_div_right (Nat.sub_le_sub_right hLU r)
  have hN : 0 ≤ N := sub_nonneg.mpr (by exact_mod_cast horder)
  have hrl0 : 0 ≤ rl := Nat.cast_nonneg _
  have hru0 : 0 ≤ ru := Nat.cast_nonneg _
  have hrl : rl ≤ (M : ℝ) - 1 := by
    have hh : (L - r) % M + 1 ≤ M := Nat.succ_le_of_lt (Nat.mod_lt _ hM)
    change (((L - r) % M : ℕ) : ℝ) ≤ (M : ℝ) - 1
    have hc : (((L - r) % M + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hh
    push_cast at hc
    linarith
  have hru : ru ≤ (M : ℝ) - 1 := by
    have hh : (U - r) % M + 1 ≤ M := Nat.succ_le_of_lt (Nat.mod_lt _ hM)
    change (((U - r) % M : ℕ) : ℝ) ≤ (M : ℝ) - 1
    have hc : (((U - r) % M + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hh
    push_cast at hc
    linarith
  have eqL : (L : ℝ) = r + (M : ℝ) * l + rl := by
    have hh : r + M * l + (L - r) % M = L := by
      have h1 := Nat.mod_add_div (L - r) M
      change (L - r) % M + M * l = L - r at h1
      omega
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hh.symm
    push_cast at hc
    exact hc
  have eqU : (U : ℝ) = r + (M : ℝ) * u + ru := by
    have hh : r + M * u + (U - r) % M = U := by
      have h1 := Nat.mod_add_div (U - r) M
      change (U - r) % M + M * u = U - r at h1
      have hrU := hrL.trans hLU
      omega
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hh.symm
    push_cast at hc
    exact hc
  have hcount : N * M = (U : ℝ) - L + rl - ru := by
    dsimp only [N]
    linarith only [eqL, eqU]
  have hNM : N * M ≤ (U : ℝ) + M := by
    rw [hcount]
    linarith only [hrl, hru0, Nat.cast_nonneg (α := ℝ) L]
  have herrorCount : |N - ((U : ℝ) - L) / M| ≤ 1 := by
    have hh : N - ((U : ℝ) - L) / M = (rl - ru) / M := by
      apply (eq_div_iff hMreal.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hMreal.ne', hcount]
      ring
    rw [hh, abs_div, abs_of_pos hMreal]
    apply (div_le_one hMreal).mpr
    exact abs_le.mpr ⟨by linarith only [hrl0, hru, hMreal], by linarith only [hru0, hrl, hMreal]⟩
  have hmid : |ν - μ| ≤ α * M / 2 := by
    have hh : ν - μ = α * ((M : ℝ) - 1 - rl - ru) / 2 := by
      dsimp only [ν, μ, midResidue, mid]
      rw [eqL, eqU]
      ring
    rw [hh, abs_div, abs_mul, abs_of_nonneg hα, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [hrl, hru, hMreal],
      by linarith only [hrl0, hru0, hMreal]⟩) hα
  have hμ : |μ| ≤ α * U + |β| := by
    have hmid0 : 0 ≤ mid := by dsimp [mid]; positivity
    have hmidU : mid ≤ U := by
      have hh : (L : ℝ) + 1 ≤ U := by exact_mod_cast (Nat.succ_le_of_lt hLt)
      dsimp [mid]
      linarith only [hh]
    have hcomp : |α * mid| ≤ α * U := by
      rw [abs_mul, abs_of_nonneg hα, abs_of_nonneg hmid0]
      exact mul_le_mul_of_nonneg_left hmidU hα
    exact (abs_add_le (α * mid) β).trans (add_le_add hcomp le_rfl)
  have hResidue : (∑ n ∈ (Finset.Ioc L U).filter (fun n => n % M = r),
      (α * (n : ℝ) + β)) = N * ν := by
    rw [g_window_sum_on_residue hM hr hrL hLU]
    calc
      _ = ∑ k ∈ Finset.Ioc l u, ((α * r + β) + (α * M) * (k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      _ = _ := by
        rw [affineSumIoc horder]
        dsimp only [N, ν, midResidue]
        ring
  have hWhole : (∑ n ∈ Finset.Ioc L U, (α * (n : ℝ) + β)) = ((U : ℝ) - L) * μ := by
    have h : (∑ n ∈ Finset.Ioc L U, (α * (n : ℝ) + β)) =
        ∑ n ∈ Finset.Ioc L U, (β + α * (n : ℝ)) :=
      Finset.sum_congr rfl (fun n _ => add_comm _ _)
    rw [h, affineSumIoc hLU]
    dsimp only [μ, mid]
    ring
  rw [hResidue, hWhole]
  calc
    _ = |(N - ((U : ℝ) - L) / M) * μ + N * (ν - μ)| := by
      congr 1
      ring
    _ ≤ |N - ((U : ℝ) - L) / M| * |μ| + N * |ν - μ| := by
      simpa only [abs_mul, abs_of_nonneg hN] using
        abs_add_le ((N - ((U : ℝ) - L) / M) * μ) (N * (ν - μ))
    _ ≤ α * U + |β| + N * (α * M / 2) := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_right herrorCount (abs_nonneg _)).trans (by simpa using hμ))
        (mul_le_mul_of_nonneg_left hmid hN)
    _ ≤ 2 * α * U + |β| := by
      have hMU : (M : ℝ) ≤ U := by exact_mod_cast (hML.trans hLU)
      have h1 := mul_le_mul_of_nonneg_right hNM hα
      have h2 := mul_le_mul_of_nonneg_right hMU hα
      nlinarith only [h1, h2]

private theorem expectedNumerator_eq :
    expectedNumerator = 6253610099829557029652987807565876480 := by
  decide +kernel

end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

private theorem progressionWeight_spec {Y d L U M r : ℕ}
    (hM : 0 < M) (hr : r < M) (hrL : r ≤ L) (hLU : L ≤ U) :
    (progressionWeight Y d L U M r : ℝ) =
      ∑ n ∈ Finset.Ioc L U, if n ≡ r [MOD M] then 54 * (n : ℝ) - (d : ℝ) * Y else 0 := by
  rw [← Finset.sum_filter]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hr]
  rw [g_window_sum_on_residue hM hr hrL hLU]
  let a := (L - r) / M
  let b := (U - r) / M
  have hab : a ≤ b := Nat.div_le_div_right (Nat.sub_le_sub_right hLU r)
  calc
    _ = ((b : ℝ) - a) * (54 * r - (d : ℝ) * Y + 54 * M * ((a : ℝ) + b + 1) / 2) := by
      change ((((b - a : ℕ) : ℤ) *
        (27 * (2 * (r : ℤ) + (M : ℤ) * ((a : ℤ) + b + 1)) - (d : ℤ) * Y) : ℤ) : ℝ) = _
      push_cast [Nat.cast_sub hab]
      ring
    _ = ∑ k ∈ Finset.Ioc a b, ((54 * r - (d : ℝ) * Y) + (54 * M : ℝ) * k) :=
      (affineSumIoc hab _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring

end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

private theorem crt_condition {M p r t n : ℕ} (hc : M.Coprime p) :
    n ≡ (Nat.chineseRemainder hc r t : ℕ) [MOD M * p] ↔
      n ≡ r [MOD M] ∧ n ≡ t [MOD p] := by
  constructor
  · intro h
    constructor
    · exact (h.of_mul_right _).trans (Nat.chineseRemainder hc r t).property.1
    · exact (h.of_mul_left _).trans (Nat.chineseRemainder hc r t).property.2
  · rintro ⟨h1, h2⟩
    exact Nat.chineseRemainder_modEq_unique hc h1 h2

theorem siftedProgressionWeight_spec {Y d L U : ℕ} (hLU : L ≤ U)
    (ps : List ℕ) (hPair : ps.Pairwise Nat.Coprime) (hPos : ∀ p ∈ ps, 0 < p)
    {M r : ℕ} (hM : 0 < M) (hr : r < M)
    (hBound : M * ps.prod ≤ L) (hCop : ∀ p ∈ ps, M.Coprime p) :
    (siftedProgressionWeight Y d L U ps M r : ℝ) =
      ∑ n ∈ Finset.Ioc L U, if n ≡ r [MOD M] ∧
        (∀ p ∈ ps, n % p ≠ 0 ∧ (n + d) % p ≠ 0)
        then 54 * (n : ℝ) - (d : ℝ) * Y else 0 := by
  induction ps generalizing M r with
  | nil =>
    have hML : M ≤ L := by simpa using hBound
    simpa [siftedProgressionWeight] using progressionWeight_spec
      (Y := Y) (d := d) hM hr (hr.le.trans hML) hLU
  | cons p ps ih =>
    obtain ⟨hPairHead, hPairTail⟩ := List.pairwise_cons.mp hPair
    have hp := hPos p (by simp)
    have hTailPos : ∀ q ∈ ps, 0 < q := fun q hq => hPos q (by simp [hq])
    have hpM := hCop p (by simp)
    have hTailCop : ∀ q ∈ ps, M.Coprime q := fun q hq => hCop q (by simp [hq])
    have hNewCop : ∀ q ∈ ps, (M * p).Coprime q :=
      fun q hq => (hTailCop q hq).mul_left (hPairHead q hq)
    have hBoundNew : (M * p) * ps.prod ≤ L := by
      simpa only [List.prod_cons, mul_assoc] using hBound
    have hBoundOld : M * ps.prod ≤ L :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)).trans hBoundNew
    have hmain := ih hPairTail hTailPos hM hr hBoundOld hTailCop
    have hres (t : ℕ) := ih hPairTail hTailPos (Nat.mul_pos hM hp)
      (Nat.chineseRemainder_lt_mul hpM r t hM.ne' hp.ne') hBoundNew hNewCop
    rw [siftedProgressionWeight, dite_eq_left hpM, Int.cast_sub, Int.cast_sub, hmain, hres 0]
    by_cases hd : d % p = 0
    · rw [ite_eq_left hd, Int.cast_zero, sub_zero, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      simp only [crt_condition (r := r) (n := n) (t := 0) hpM]
      have hn0 : n ≡ 0 [MOD p] ↔ n % p = 0 := by simp [Nat.ModEq]
      simp only [List.forall_mem_cons, hn0]
      have hshift : (n + d) % p = 0 ↔ n % p = 0 := by
        simpa [hd] using mod_add_eq_zero_iff_residue n d p hp
      simp only [ne_eq, hshift]
      by_cases hm : n ≡ r [MOD M] <;> by_cases hp0 : n % p = 0 <;>
        by_cases htail : ∀ q ∈ ps, n % q ≠ 0 ∧ (n + d) % q ≠ 0 <;>
        simp [hm, hp0, htail]
    · rw [ite_eq_right hd, hres (p - d % p), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have hdlt := Nat.mod_lt d hp
      have hrem : p - d % p < p := by omega
      simp only [crt_condition (r := r) (n := n) (t := 0) hpM,
        crt_condition (r := r) (n := n) (t := p - d % p) hpM]
      have hn0 : n ≡ 0 [MOD p] ↔ n % p = 0 := by simp [Nat.ModEq]
      have hnrem : n ≡ p - d % p [MOD p] ↔ n % p = p - d % p := by
        simp [Nat.ModEq, Nat.mod_eq_of_lt hrem]
      simp only [List.forall_mem_cons, hn0, hnrem]
      have hshift : (n + d) % p = 0 ↔ n % p = p - d % p := by
        simpa only [Nat.mod_eq_of_lt hrem] using mod_add_eq_zero_iff_residue n d p hp
      simp only [ne_eq, hshift]
      by_cases hm : n ≡ r [MOD M] <;> by_cases hp0 : n % p = 0 <;>
        by_cases hpd : n % p = p - d % p <;>
        by_cases htail : ∀ q ∈ ps, n % q ≠ 0 ∧ (n + d) % q ≠ 0 <;>
        simp [hm, hp0, hpd, htail]
      all_goals omega

end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

private theorem siftedProgressionWeight_error {Y d L U : ℕ} (hLU : L ≤ U)
    (ps : List ℕ) (hPair : ps.Pairwise Nat.Coprime) (hPos : ∀ p ∈ ps, 0 < p)
    {M r : ℕ} (hM : 0 < M) (hr : r < M)
    (hBound : M * ps.prod ≤ L) (hCop : ∀ p ∈ ps, M.Coprime p) :
    let G := ∑ n ∈ Finset.Ioc L U, (54 * (n : ℝ) - (d : ℝ) * Y)
    |(siftedProgressionWeight Y d L U ps M r : ℝ) -
      G * ((permittedCount d ps : ℝ) / (ps.prod : ℝ)) / M| ≤
      (3 : ℝ) ^ ps.length * (108 * U + (d : ℝ) * Y) := by
  let G := ∑ n ∈ Finset.Ioc L U, (54 * (n : ℝ) - (d : ℝ) * Y)
  let B : ℝ := 108 * U + (d : ℝ) * Y
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change |(siftedProgressionWeight Y d L U ps M r : ℝ) -
      G * ((permittedCount d ps : ℝ) / (ps.prod : ℝ)) / M| ≤ (3 : ℝ) ^ ps.length * B
  induction ps generalizing M r with
  | nil =>
    have hML : M ≤ L := by simpa using hBound
    have hprog := progressionWeight_spec (Y := Y) (d := d) hM hr (hr.le.trans hML) hLU
    have hmod (n : ℕ) : n ≡ r [MOD M] ↔ n % M = r := by simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
    have hE := residueAffineError hM hr hML hLU 54 (-(d : ℝ) * Y) (by norm_num)
    rw [← Finset.sum_filter] at hprog
    rw [siftedProgressionWeight, hprog]
    have hedge (n : ℕ) : 54 * (n : ℝ) + (-(d : ℝ)) * Y = 54 * (n : ℝ) - (d : ℝ) * Y := by ring
    simp_rw [hedge] at hE
    have hBeta : |(-(d : ℝ)) * Y| = (d : ℝ) * Y := by
      rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    rw [hBeta, show (2 : ℝ) * 54 = 108 by norm_num] at hE
    simpa only [G, B, permittedCount, List.map_nil, List.prod_nil, List.length_nil,
      Int.cast_one, Nat.cast_one, mul_one, div_one, pow_zero, one_mul, hmod] using hE
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hPair
    have hp := hPos p (by simp)
    have hpM := hCop p (by simp)
    have hpos : ∀ q ∈ ps, 0 < q := fun q hq => hPos q (by simp [hq])
    have hcop : ∀ q ∈ ps, M.Coprime q := fun q hq => hCop q (by simp [hq])
    have hnew : ∀ q ∈ ps, (M * p).Coprime q :=
      fun q hq => (hcop q hq).mul_left (hhead q hq)
    have hBoundNew : (M * p) * ps.prod ≤ L := by
      simpa only [List.prod_cons, mul_assoc] using hBound
    have hBoundOld : M * ps.prod ≤ L :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)).trans hBoundNew
    let E : ℝ := G * ((permittedCount d ps : ℝ) / (ps.prod : ℝ))
    let R : ℝ := (3 : ℝ) ^ ps.length * B
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let err : ℝ := (siftedProgressionWeight Y d L U ps M r : ℝ) - E / M
    let removed (t : ℕ) : ℝ :=
      (siftedProgressionWeight Y d L U ps (M * p) (Nat.chineseRemainder hpM r t) : ℝ) -
        E / ((M * p : ℕ) : ℝ)
    have herr : |err| ≤ R := ih htail hpos hM hr hBoundOld hcop
    have hremoved (t : ℕ) : |removed t| ≤ R := ih htail hpos (Nat.mul_pos hM hp)
      (Nat.chineseRemainder_lt_mul hpM r t hM.ne' hp.ne') hBoundNew hnew
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hprod : G * ((permittedCount d (p :: ps) : ℝ) / ((p :: ps).prod : ℝ)) / M =
        E / M - (if d % p = 0 then 1 else 2) * (E / ((M * p : ℕ) : ℝ)) := by
      have hCons : permittedCount d (p :: ps) = ((p : ℤ) -
          (if d % p = 0 then 1 else 2)) * permittedCount d ps := rfl
      rw [hCons, List.prod_cons, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_natCast,
        Int.cast_one, Int.cast_ofNat, Nat.cast_mul, Nat.cast_mul]
      dsimp only [E]
      by_cases hh : d % p = 0 <;> simp only [hh, ite_true, ite_false]
      all_goals field_simp
    rw [List.length_cons, pow_succ, hprod]
    rw [show (3 ^ ps.length * 3) * B = R * 3 by dsimp [R]; ring]
    change |(siftedProgressionWeight Y d L U (p :: ps) M r : ℝ) -
      (E / M - (if d % p = 0 then 1 else 2) * (E / ((M * p : ℕ) : ℝ)))| ≤ R * 3
    rw [siftedProgressionWeight, dite_eq_left hpM, Int.cast_sub, Int.cast_sub]
    by_cases hh : d % p = 0
    · simp only [hh, ite_true, Int.cast_zero, sub_zero, one_mul]
      have he : |err - removed 0| ≤ R * 3 := by
        calc
          _ ≤ |err| + |removed 0| := by simpa [sub_eq_add_neg] using abs_add_le err (-removed 0)
          _ ≤ R + R := add_le_add herr (hremoved _)
          _ ≤ R * 3 := by linarith
      convert he using 1
      unfold err removed
      congr 1
      ring
    · simp only [hh, ite_false]
      have he : |err - removed 0 - removed (p - d % p)| ≤ R * 3 := by
        calc
          _ ≤ |err - removed 0| + |removed (p - d % p)| := abs_sub _ _
          _ ≤ (|err| + |removed 0|) + |removed (p - d % p)| :=
            add_le_add (by simpa [sub_eq_add_neg] using abs_add_le err (-removed 0)) le_rfl
          _ ≤ R + R + R := add_le_add (add_le_add herr (hremoved _)) (hremoved _)
          _ = R * 3 := by ring
      convert he using 1
      unfold err removed
      congr 1
      ring

end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

private theorem contribution_error {d : ℕ} (hd : d < 108) :
    |(contribution d : ℝ) -
      (pairResidueCount d : ℝ) * (weightedPairLength d : ℝ) / 200560490130| ≤
      100000000000000000000 := by
  let L := lowerEndpoint d
  let U := upperEndpoint d
  have hLU : L ≤ U := by
    simp only [L, U, lowerEndpoint, upperEndpoint, windowScale]
    omega
  let C : ℝ := (permittedCount d roughPrimes : ℝ)
  let G : ℝ := (weightedPairLength d : ℝ)
  let J : ℝ := C * G / 200560490130
  let R := siftedProgressionWeight windowScale d L U roughPrimes 6
  let M : ℝ := 50000000000000000000
  have hG : (∑ n ∈ Finset.Ioc L U, (54 * (n : ℝ) - (d : ℝ) * windowScale)) = G := by
    have he := affineSumIoc hLU (-(d : ℝ) * windowScale) 54
    have hh (n : ℕ) : (-(d : ℝ) * windowScale) + 54 * (n : ℝ) =
        54 * (n : ℝ) - (d : ℝ) * windowScale := by ring
    simp_rw [hh] at he
    rw [he]
    change _ = ((((U - L : ℕ) : ℤ) *
      (27 * ((U : ℤ) + L + 1) - (d : ℤ) * windowScale) : ℤ) : ℝ)
    push_cast [Nat.cast_sub hLU]
    ring
  have hR (r : ℕ) (hr : r < 6) : |(R r : ℝ) - J| ≤ M := by
    have hl : 6 * roughPrimes.prod ≤ L :=
      (show 6 * roughPrimes.prod ≤ windowScale by decide).trans (le_max_left _ _)
    have e := siftedProgressionWeight_error (Y := windowScale) (d := d)
      hLU roughPrimes (by decide) (by decide) (by decide : 0 < 6) hr hl (by decide)
    change |(R r : ℝ) -
      (∑ n ∈ Finset.Ioc L U, (54 * (n : ℝ) - (d : ℝ) * windowScale)) * (C / (roughPrimes.prod : ℝ)) / 6| ≤ _ at e
    rw [hG] at e
    have hGJ : G * (C / (roughPrimes.prod : ℝ)) / 6 = J := by
      rw [show roughPrimes.prod = 33426748355 by decide]
      simp only [J, Nat.cast_ofNat]
      ring
    rw [hGJ] at e
    refine e.trans ?_
    have hu : (U : ℝ) ≤ 6000000000000 := by
      exact_mod_cast Nat.sub_le (2 * windowScale) d
    have hd' : (d : ℝ) ≤ 107 := by exact_mod_cast Nat.le_of_lt_succ hd
    change (3 : ℝ) ^ 9 * (108 * U + (d : ℝ) * windowScale) ≤ M
    norm_num [M, windowScale]
    linarith only [hu, hd']
  have hexpect : (pairResidueCount d : ℝ) * (weightedPairLength d : ℝ) / 200560490130 =
      (if d % 3 = 0 then 2 else -1) * J := by
    change ((if d % 3 = 0 then 2 else -1 : ℤ) * permittedCount d roughPrimes : ℤ) *
      (weightedPairLength d : ℝ) / 200560490130 = _
    rw [Int.cast_mul, Int.cast_ite, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    dsimp only [J, C, G]
    ring
  rw [hexpect]
  change |((if d % 3 = 0 then R 1 + R 5 else
      if d % 3 = 1 then -R 1 else -R 5 : ℤ) : ℝ) -
      (if d % 3 = 0 then 2 else -1) * J| ≤ 100000000000000000000
  by_cases hd0 : d % 3 = 0
  · simp only [hd0, ite_true, Int.cast_add]
    calc
      _ = |((R 1 : ℝ) - J) + ((R 5 : ℝ) - J)| := by congr 1; ring
      _ ≤ |(R 1 : ℝ) - J| + |(R 5 : ℝ) - J| := abs_add_le _ _
      _ ≤ M + M := add_le_add (hR 1 (by decide)) (hR 5 (by decide))
      _ = _ := by norm_num [M]
  · simp only [hd0, ite_false, Int.cast_ite, Int.cast_neg]
    by_cases hd1 : d % 3 = 1
    · simp only [hd1, ite_true]
      calc
        _ = |(R 1 : ℝ) - J| := by rw [← abs_neg]; congr 1; ring
        _ ≤ M := hR 1 (by decide)
        _ ≤ _ := by norm_num [M]
    · simp only [hd1, ite_false]
      calc
        _ = |(R 5 : ℝ) - J| := by rw [← abs_neg]; congr 1; ring
        _ ≤ M := hR 5 (by decide)
        _ ≤ _ := by norm_num [M]

end LeanLab.BHP1997.GWindowTask973

namespace LeanLab.BHP1997.GWindowTask973

open scoped BigOperators

theorem exactNumerator_exceeds_window :
    ((windowScale : ℝ) + 54) * (3 * (windowScale : ℝ) - (windowScale : ℝ) / 2) <
      (exactNumerator : ℝ) := by
  let S := Finset.range 54
  let w (k : ℕ) : ℝ := if k = 0 then 1 else 2
  let E (k : ℕ) : ℝ :=
    (pairResidueCount (2 * k) : ℝ) * (weightedPairLength (2 * k) : ℝ) / 200560490130
  let V (k : ℕ) : ℝ := (contribution (2 * k) : ℝ)
  have hV : (exactNumerator : ℝ) = ∑ k ∈ S, w k * V k := by
    let f : ℕ → ℤ := fun k => (if k = 0 then 1 else 2) * contribution (2 * k)
    have h : exactNumerator = ∑ k ∈ S, f k := by
      unfold exactNumerator
      simpa only [List.toFinset_range, S] using (List.sum_toFinset f (List.nodup_range (n := 54))).symm
    rw [h, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [f, w, V]
  have hE : (expectedNumerator : ℝ) / 200560490130 = ∑ k ∈ S, w k * E k := by
    let f : ℕ → ℤ := fun k =>
      (if k = 0 then 1 else 2) * pairResidueCount (2 * k) * weightedPairLength (2 * k)
    have h : expectedNumerator = ∑ k ∈ S, f k := by
      unfold expectedNumerator
      simpa only [List.toFinset_range, S] using (List.sum_toFinset f (List.nodup_range (n := 54))).symm
    rw [h, Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, w, E, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_ofNat]
    ring
  let M : ℝ := 100000000000000000000
  have hApprox : |(exactNumerator : ℝ) - (expectedNumerator : ℝ) / 200560490130| ≤ 108 * M := by
    rw [hV, hE, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ S, |w k * V k - w k * E k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, 2 * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : 2 * k < 108 := by
          have h := Finset.mem_range.mp hk
          omega
        have hK : |V k - E k| ≤ M := contribution_error hk'
        have hw0 : 0 ≤ w k := by dsimp [w]; split_ifs <;> norm_num
        have hw2 : w k ≤ 2 := by dsimp [w]; split_ifs <;> norm_num
        rw [← mul_sub, abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul hw2 hK (abs_nonneg _) (by norm_num)
      _ = _ := by simp [S, Finset.sum_const, nsmul_eq_mul]; ring
  have hMargin : ((windowScale : ℝ) + 54) *
      (3 * (windowScale : ℝ) - (windowScale : ℝ) / 2) + 108 * M <
        (expectedNumerator : ℝ) / 200560490130 := by
    rw [expectedNumerator_eq]
    norm_num [windowScale, M]
  linarith only [hMargin, (abs_le.mp hApprox).1]

end LeanLab.BHP1997.GWindowTask973
