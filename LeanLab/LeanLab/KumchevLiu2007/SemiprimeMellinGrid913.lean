import LeanLab.KumchevLiu2007.SemiprimeMellinPrefix913
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Integer density sums for the principal semiprime estimate of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Task556a BlockSplit628


open Finset
open scoped BigOperators

/-- Right endpoint sums for a decreasing function differ by at most one
endpoint difference when the mesh of integer blocks is refined. -/
theorem grid_refinement_Ioc_bounds {p m n : ℕ} (hp : 0 < p) (hmn : m ≤ n)
    {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc (m : ℝ) n)) :
    (∑ k ∈ Finset.Ioc m n, g k) ≤ (∑ j ∈ Finset.Ioc (p * m) (p * n), g ((j : ℝ) / p) / p) ∧
    (∑ j ∈ Finset.Ioc (p * m) (p * n), g ((j : ℝ) / p) / p) ≤
      (∑ k ∈ Finset.Ioc m n, g k) + (g m - g n) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsub : Set.Icc (m : ℝ) (n : ℝ) ⊆ Set.Icc (m : ℝ) ((n + 1 : ℕ) : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ n)
    obtain ⟨ihlo, ihhi⟩ := ih (hg.mono hsub)
    let J := Finset.Ioc (p * n) (p * (n + 1))
    have hconst (x : ℝ) : ∑ _j ∈ J, g x / p = g x := by
      rw [Finset.sum_const, nsmul_eq_mul, show J.card = p by
        dsimp [J]; rw [Nat.card_Ioc, Nat.mul_succ, Nat.add_sub_cancel_left]]
      field_simp
    have hmb : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hnb : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hpt (j : ℕ) (hj : j ∈ J) :
        g (n + 1 : ℕ) / p ≤ g ((j : ℝ) / p) / p ∧
          g ((j : ℝ) / p) / p ≤ g n / p := by
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
      have hlo : (n : ℝ) ≤ (j : ℝ) / p := (le_div_iff₀ hpR).mpr (by
        rw [mul_comm]; exact_mod_cast hjlo.le)
      have hhi : (j : ℝ) / p ≤ ((n + 1 : ℕ) : ℝ) := (div_le_iff₀ hpR).mpr (by
        rw [mul_comm]; exact_mod_cast hjhi)
      have hjmem : (j : ℝ) / p ∈ Set.Icc (m : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨hmb.trans hlo, hhi⟩
      exact ⟨div_le_div_of_nonneg_right (hg hjmem ⟨hmb.trans hnb, le_rfl⟩ hhi) hpR.le,
        div_le_div_of_nonneg_right (hg ⟨hmb, hnb⟩ hjmem hlo) hpR.le⟩
    have hlow : g (n + 1 : ℕ) ≤ ∑ j ∈ J, g ((j : ℝ) / p) / p := by
      rw [← hconst (n + 1 : ℕ)]
      exact Finset.sum_le_sum fun j hj => (hpt j hj).1
    have hupp : (∑ j ∈ J, g ((j : ℝ) / p) / p) ≤ g n := by
      rw [← hconst n]
      exact Finset.sum_le_sum fun j hj => (hpt j hj).2
    have hfine := Finset.sum_Ioc_consecutive (fun j : ℕ => g ((j : ℝ) / p) / p)
      (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left p (Nat.le_succ n))
    have hcoarse := Finset.sum_Ioc_consecutive (fun j : ℕ => g j) hn (Nat.le_succ n)
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton] at hcoarse
    rw [← hfine, ← hcoarse]
    dsimp [J] at hlow hupp
    exact ⟨by linarith only [ihlo, hlow], by linarith only [ihhi, hupp]⟩


/-- The endpoint errors remain bounded when the fine interval is not aligned
with the integer endpoints of the coarser mesh. -/
theorem grid_refinement_floor_error_le {p m n : ℕ} (hp : 0 < p) (hmn : m ≤ n)
    {C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Icc ((m / p : ℕ) : ℝ) ((n : ℝ) / p)))
    (hbound : ∀ x ∈ Set.Icc ((m / p : ℕ) : ℝ) ((n : ℝ) / p), 0 ≤ g x ∧ g x ≤ C) :
    |(∑ j ∈ Finset.Ioc m n, g ((j : ℝ) / p) / p) -
      (∑ k ∈ Finset.Ioc (m / p) (n / p), g k)| ≤ 2 * C := by
  let a := p * (m / p)
  let b := p * (n / p)
  let f (j : ℕ) := g ((j : ℝ) / p) / p
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have ha : a ≤ m := by simpa [a, mul_comm] using Nat.div_mul_le_self m p
  have hb : b ≤ n := by simpa [b, mul_comm] using Nat.div_mul_le_self n p
  have ha' : m - a ≤ p := by
    have hm := Nat.mod_add_div m p
    have hr := Nat.mod_lt m hp
    dsimp [a]
    omega
  have hb' : n - b ≤ p := by
    have hn := Nat.mod_add_div n p
    have hr := Nat.mod_lt n hp
    dsimp [b]
    omega
  have hab := Nat.mul_le_mul_left p (Nat.div_le_div_right hmn : m / p ≤ n / p)
  have hEdge (u v : ℕ) (hau : a ≤ u) (hvn : v ≤ n) (huv : v - u ≤ p) :
      0 ≤ ∑ j ∈ Finset.Ioc u v, f j ∧ (∑ j ∈ Finset.Ioc u v, f j) ≤ C := by
    have hjBound (j : ℕ) (hj : j ∈ Finset.Ioc u v) : 0 ≤ f j ∧ f j ≤ C / p := by
      obtain ⟨hju, hjv⟩ := Finset.mem_Ioc.mp hj
      have hlo : ((m / p : ℕ) : ℝ) ≤ (j : ℝ) / p :=
        (le_div_iff₀ hpR).mpr (by rw [mul_comm]; exact_mod_cast hau.trans hju.le)
      have hhi : (j : ℝ) / p ≤ (n : ℝ) / p :=
        div_le_div_of_nonneg_right (by exact_mod_cast hjv.trans hvn) hpR.le
      obtain ⟨hlo', hhi'⟩ := hbound _ ⟨hlo, hhi⟩
      exact ⟨div_nonneg hlo' hpR.le, div_le_div_of_nonneg_right hhi' hpR.le⟩
    refine ⟨Finset.sum_nonneg (fun j hj => (hjBound j hj).1), ?_⟩
    calc
      _ ≤ ∑ _j ∈ Finset.Ioc u v, C / p := Finset.sum_le_sum (fun j hj => (hjBound j hj).2)
      _ = ((v - u : ℕ) : ℝ) * (C / p) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (C / p) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast huv) (div_nonneg hC hpR.le)
      _ = _ := by field_simp
  obtain ⟨hem0, hem1⟩ := hEdge a m le_rfl hmn ha'
  obtain ⟨hen0, hen1⟩ := hEdge b n hab le_rfl hb'
  have htel := (Finset.sum_Ioc_consecutive f ha hmn).trans
    (Finset.sum_Ioc_consecutive f hab hb).symm
  have hdiv (u : ℕ) : ((u / p : ℕ) : ℝ) ≤ (u : ℝ) / p := (le_div_iff₀ hpR).mpr (by
    exact_mod_cast Nat.div_mul_le_self u p)
  obtain ⟨hgrid0, hgrid1⟩ := grid_refinement_Ioc_bounds hp (Nat.div_le_div_right hmn)
    (hg.mono (Set.Icc_subset_Icc_right (hdiv n)))
  change (∑ k ∈ Finset.Ioc (m / p) (n / p), g k) ≤ ∑ j ∈ Finset.Ioc a b, f j at hgrid0
  change (∑ j ∈ Finset.Ioc a b, f j) ≤
    (∑ k ∈ Finset.Ioc (m / p) (n / p), g k) +
      (g (m / p : ℕ) - g (n / p : ℕ)) at hgrid1
  have hglo := (hbound _ ⟨le_rfl, (hdiv m).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmn) hpR.le)⟩).2
  have hghi := (hbound _ ⟨(by exact_mod_cast Nat.div_le_div_right hmn), hdiv n⟩).1
  change |(∑ j ∈ Finset.Ioc m n, f j) - ∑ k ∈ Finset.Ioc (m / p) (n / p), g k| ≤ _
  exact abs_le.mpr ⟨by linarith only [htel, hgrid0, hem1, hen0, hC],
    by linarith only [htel, hgrid1, hem0, hen1, hglo, hghi]⟩


open Filter

/-- P0088 page 15, the inner cofactor in the principal part. In a fixed
prime window the prime count differs from the log density on the product
grid by the prime number theorem error plus two endpoint units. -/
theorem primeCofactor_grid_count_error {p m n : ℕ} (hp : 3 ≤ p) (hpm : p * p ≤ m)
    (hmn : m ≤ n) {R : ℝ}
    (a : ℕ → ℝ) (hPNT : |∑ r ∈ Finset.Ioc (m / p) (n / p),
        (a r - 1 / Real.log r)| ≤ R) :
    |(∑ r ∈ Finset.Ioc (m / p) (n / p), a r) -
      ∑ j ∈ Finset.Ioc m n, 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))| ≤ R + 2 := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  let g (t : ℝ) : ℝ := 1 / Real.log t
  let I := Set.Icc ((m / p : ℕ) : ℝ) ((n : ℝ) / p)
  have hlower : (3 : ℝ) ≤ (m / p : ℕ) := by
    exact_mod_cast hp.trans ((Nat.le_div_iff_mul_le hp0).mpr hpm)
  have hlog (t : ℝ) (ht : t ∈ I) : 1 ≤ Real.log t :=
    (Real.le_log_iff_exp_le (by linarith [hlower.trans ht.1])).mpr
      (Real.exp_one_lt_three.le.trans (hlower.trans ht.1))
  have hanti : AntitoneOn g I := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (hlower.trans ha.1)
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (hlog a ha))
      (Real.log_le_log ha0 hab)
  have hmass (x : ℝ) (hx : x ∈ I) : 0 ≤ g x ∧ g x ≤ 1 := by
    have hx0 : 0 < Real.log x := zero_lt_one.trans_le (hlog x hx)
    exact ⟨div_nonneg zero_le_one hx0.le, (div_le_one hx0).mpr (hlog x hx)⟩
  have hgrid := grid_refinement_floor_error_le hp0 hmn zero_le_one hanti hmass
  have hFine : ∀ (j : ℕ), g ((j : ℝ) / p) / p = 1 / ((p : ℝ) * Real.log ((j : ℝ) / p)) := by
    intro j
    dsimp [g]
    rw [div_div, mul_comm]
  simp_rw [hFine, g] at hgrid
  rw [Finset.sum_sub_distrib] at hPNT
  have hsplit : (∑ r ∈ Finset.Ioc (m / p) (n / p), a r) -
      (∑ j ∈ Finset.Ioc m n, 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))) =
      ((∑ r ∈ Finset.Ioc (m / p) (n / p), a r) -
        ∑ r ∈ Finset.Ioc (m / p) (n / p), g r) +
      ((∑ r ∈ Finset.Ioc (m / p) (n / p), g r) -
        ∑ j ∈ Finset.Ioc m n, 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))) := by ring
  rw [hsplit]
  apply (abs_add_le ..).trans
  apply add_le_add hPNT
  rw [abs_sub_comm]
  simpa [g] using hgrid

/-- P0088 page 15. A prime cofactor count with strict ordering differs from
the inclusive discrete model by the grid error and one diagonal term. -/
theorem primeWindow_count_density_error {p l u : ℕ} (hp : 3 ≤ p) {R : ℝ} (hR : 0 ≤ R)
    (a : ℕ → ℝ)
    (hPNT : max p (l / p) ≤ u / p →
      |∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), (a r - 1 / Real.log r)| ≤ R) :
    |(∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r) -
      ∑ j ∈ Finset.Ioc (max l (p * p - 1)) u,
        1 / ((p : ℝ) * Real.log ((j : ℝ) / p))| ≤ R + 3 := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  let f (j : ℕ) : ℝ := 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))
  let m := max l (p * p)
  let b := max l (p * p - 1)
  have hdiv : m / p = max p (l / p) := by
    change max l (p * p) / p = _
    have hpdiv : p * p / p = p := Nat.mul_div_cancel p hp0
    rcases le_total l (p * p) with h | h
    · rw [max_eq_right h, hpdiv, max_eq_left]
      simpa only [hpdiv] using (Nat.div_le_div_right (c := p) h)
    · rw [max_eq_left h, max_eq_right]
      simpa only [hpdiv] using (Nat.div_le_div_right (c := p) h)
  have hbm : b ≤ m := max_le_max le_rfl (Nat.sub_le _ _)
  have hmb : m ≤ b + 1 := by
    dsimp [m, b]
    omega
  have hgrid :
      |(∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r) -
        ∑ j ∈ Finset.Ioc m u, f j| ≤ R + 2 := by
    by_cases h : m ≤ u
    · have hbound : |∑ r ∈ Finset.Ioc (m / p) (u / p), (a r - 1 / Real.log r)| ≤ R := by
        rw [hdiv]
        exact hPNT (hdiv ▸ (Nat.div_le_div_right h : m / p ≤ u / p))
      have hproof := primeCofactor_grid_count_error hp (show p * p ≤ m from le_max_right ..) h a hbound
      simpa only [hdiv, f] using hproof
    · rw [Finset.Ioc_eq_empty (by omega : ¬ m < u), Finset.sum_empty]
      have hh : ¬ max p (l / p) < u / p := by
        rw [← hdiv]
        exact not_lt_of_ge (Nat.div_le_div_right (by omega : u ≤ m))
      rw [Finset.Ioc_eq_empty hh, Finset.sum_empty, sub_zero, abs_zero]
      linarith
  have hsubset : Finset.Ioc m u ⊆ Finset.Ioc b u := by
    intro j hj
    obtain ⟨hjm, hju⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_Ioc.mpr ⟨hbm.trans_lt hjm, hju⟩
  let D := Finset.Ioc b u \ Finset.Ioc m u
  have hD (j : ℕ) (hj : j ∈ D) : p * p ≤ j ∧ j = m := by
    obtain ⟨hj, hj'⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjb, hju⟩ := Finset.mem_Ioc.mp hj
    have hjm : j ≤ m := by
      by_contra! hh
      exact hj' (Finset.mem_Ioc.mpr ⟨hh, hju⟩)
    have hpb : p * p - 1 ≤ b := le_max_right _ _
    omega
  have hDcard : D.card ≤ 1 := by
    apply (Finset.card_le_card (show D ⊆ {m} from fun j hj =>
      Finset.mem_singleton.mpr (hD j hj).2)).trans
    simp
  have hpoint (j : ℕ) (hj : j ∈ D) : |f j| ≤ 1 := by
    have hjR : (p : ℝ) * (p : ℝ) ≤ j := by exact_mod_cast (hD j hj).1
    have hjp : (3 : ℝ) ≤ (j : ℝ) / p := calc
      _ ≤ (p : ℝ) := by exact_mod_cast hp
      _ ≤ _ := (le_div_iff₀ hpR).mpr hjR
    have hlog : 1 ≤ Real.log ((j : ℝ) / p) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hjp)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hden := one_le_mul_of_one_le_of_one_le hp1 hlog
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr hden
  have hdiag : |∑ j ∈ D, f j| ≤ 1 := calc
    _ ≤ ∑ j ∈ D, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, (1 : ℝ) := Finset.sum_le_sum hpoint
    _ = (D.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hDcard
  change |(∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r) -
    ∑ j ∈ Finset.Ioc b u, f j| ≤ R + 3
  rw [← Finset.sum_sdiff hsubset, sub_add_eq_sub_sub_swap]
  calc
    _ ≤ |(∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r) -
        ∑ j ∈ Finset.Ioc m u, f j| + |∑ j ∈ D, f j| := abs_sub _ _
    _ ≤ (R + 2) + 1 := add_le_add hgrid hdiag
    _ = _ := by ring

/-- P0088 page 15. The discrete density over a semiprime prefix can also
be summed over the smaller prime first. Each cofactor model then has
one ordered product interval. -/
theorem discreteSemiprimeDensityPrefix_eq_grid (X B ε : ℝ) {k : ℕ} (hk : 0 < k)
    (hY : 0 < windowY X ε) :
    let M := Real.sqrt (windowY X ε)
    let L := ⌈M / 2⌉₊
    let U := min (⌈M⌉₊ - 1) (k - 1)
    (∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
      ∑ p ∈ (range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
        1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) =
    ∑ p ∈ Task506b.primeWindow X B ε,
      ∑ m ∈ Finset.Ioc (max (L - 1) (p * p - 1)) U,
        1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) := by
  classical
  intro M L U
  let S := (squareWindow (windowY X ε)).filter (fun m => m < k)
  let P := Task506b.primeWindow X B ε
  let z := Task506b.z0 X B ε
  let D (m : ℕ) := (range (m + 1)).filter
    (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m)
  let w (p m : ℕ) := 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))
  have hM0 : 0 < M := Real.sqrt_pos.mpr hY
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hU0 : 0 < ⌈M⌉₊ := Nat.ceil_pos.mpr hM0
  have hYeq : Task506b.Y X ε = windowY X ε := rfl
  have hroot : Real.sqrt M = windowY X ε ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt (windowY X ε)) = _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    norm_num
  have hS (m : ℕ) : m ∈ S ↔ L ≤ m ∧ m ≤ U := by
    change m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k) ↔ _
    simp only [squareWindow, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, hlo, hhi⟩, hk'⟩
      have hlo' := Nat.ceil_le.mpr hlo
      have hhi' : m < ⌈M⌉₊ := Nat.lt_ceil.mpr hhi
      exact ⟨hlo', le_min (by omega) (by omega)⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨ha, hb⟩ := le_min_iff.mp hhi
      have hhi' : (m : ℝ) < M := Nat.lt_ceil.mp (by omega)
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hhi'.le), Nat.ceil_le.mp hlo, hhi'⟩,
        by omega⟩
  have hD (m : ℕ) (hm : m ∈ S) : D m = P.filter (fun p => p * p ≤ m) := by
    have hmhi : (m : ℝ) < M := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
    ext p
    simp only [D, P, Task506b.primeWindow, hYeq, ← hroot, mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp, hpz, hsq⟩
      have hpsq : (p : ℝ) ^ 2 ≤ m := by rw [pow_two]; exact_mod_cast hsq
      have hphi := Real.lt_sqrt_of_sq_lt (hpsq.trans_lt hmhi)
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hphi.le), hp, hpz, hphi⟩, hsq⟩
    · rintro ⟨⟨_, hp, hpz, _⟩, hsq⟩
      have hpm : p ≤ m := (Nat.le_mul_of_pos_right p hp.pos).trans hsq
      exact ⟨Nat.lt_succ_of_le hpm, hp, hpz, hsq⟩
  have hgrid (p : ℕ) (hp : p ∈ P) :
      S.filter (fun m => p * p ≤ m) = Finset.Ioc (max (L - 1) (p * p - 1)) U := by
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
    have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
    ext m
    rw [mem_filter, hS, Finset.mem_Ioc, max_lt_iff]
    omega
  change (∑ m ∈ S, ∑ p ∈ D m, w p m) =
    ∑ p ∈ P, ∑ m ∈ Finset.Ioc (max (L - 1) (p * p - 1)) U, w p m
  calc
    _ = ∑ m ∈ S, ∑ p ∈ P.filter (fun p => p * p ≤ m), w p m :=
      Finset.sum_congr rfl (fun m hm => by rw [hD m hm])
    _ = ∑ p ∈ P, ∑ m ∈ S.filter (fun m => p * p ≤ m), w p m := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun p hp => by rw [hgrid p hp])

end LeanLab.KumchevLiu2007.Task913
