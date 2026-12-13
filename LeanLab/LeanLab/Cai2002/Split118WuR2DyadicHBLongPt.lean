/-
The pointwise Polya-Vinogradov bound of S_j.
Split of the MEDIUM LEAF `leaf_wu_hb_S_long_variable`, Split118WuR2DyadicHBS.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121, the case "il existe au moins un k' tel
que N_k' at least y log^(-6A - lambda - 68) x". ROUTE BURST burst-20261212, session S2, KEEP GOING
on target Cai2002, branch claude/Cai2002-S2-b1212-p2, stacked on claude/Cai2002-S2-b1212, and re-pointed in part p3 from the
cited leaf `leaf_wu_hb_pv_interval` to its proof `wu_hb_pv_interval_of_plain`. See
notes/burst-20261212/Cai2002-S2-b1212-p2.md and Cai2002-S2-b1212-p3.md.

* `wu_hb_S_long_pointwise`: Wu's line "S_j is O((the product of the N_k, k at least 2) f^(1/2)
  log^2 x)", S_j = the sum over n_1 of chi(n_1) log n_1 against the other variables, with the long
  variable among the first j, here any k0 below j. Wu's first variable is k0 = 0; any k0 below j
  has the coefficient 1 or log, so the same argument gives it.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBLongPVAbel

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002


open Classical in
lemma wuHB_long_split {r : ℕ} (k0 : Fin r) (S : Fin r → Finset ℕ) (A : Fin r → ℕ → ℂ)
    (Q : (Fin r → ℕ) → Prop) :
    ∑ n ∈ (Fintype.piFinset S).filter Q, ∏ k, A k (n k) =
      ∑ t ∈ ((Fintype.piFinset S).filter Q).image (fun n => Function.update n k0 0),
        (∏ k ∈ Finset.univ.erase k0, A k (t k)) *
          ∑ u ∈ (S k0).filter (fun u => Q (Function.update t k0 u)), A k0 u := by
  set F := (Fintype.piFinset S).filter Q with hF
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => Function.update n k0 0)
    (t := F.image (fun n => Function.update n k0 0)) (fun n hn => Finset.mem_image_of_mem _ hn)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.1 ht
  rw [Finset.mul_sum]
  have hn0' := hn0
  rw [hF, Finset.mem_filter, Fintype.mem_piFinset] at hn0'
  refine Finset.sum_nbij' (fun n => n k0)
    (fun u => Function.update (Function.update n0 k0 0) k0 u) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, hF, Fintype.mem_piFinset] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    simp only [Finset.mem_filter]
    refine ⟨hn1 k0, ?_⟩
    rw [← hn3]; simpa using hn2
  · intro u hu
    simp only [Finset.mem_filter, hF, Fintype.mem_piFinset] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    refine ⟨⟨fun k => ?_, hu2⟩, by simp⟩
    by_cases hk : k = k0
    · subst hk; simpa using hu1
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact hn0'.1 k
  · intro n hn
    simp only [Finset.mem_filter, hF] at hn
    obtain ⟨_, hn3⟩ := hn
    show Function.update (Function.update n0 k0 0) k0 (n k0) = n
    rw [← hn3]; simp
  · intro u hu
    simp
  · intro n hn
    simp only [Finset.mem_filter, hF] at hn
    obtain ⟨_, hn3⟩ := hn
    rw [← Finset.mul_prod_erase Finset.univ (fun k => A k (n k)) (Finset.mem_univ k0), mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk' : k ≠ k0 := (Finset.mem_erase.1 hk).1
    rw [← hn3, Function.update_of_ne hk']


lemma wuHB_long_prod_update {r : ℕ} (k0 : Fin r) (t : Fin r → ℕ) (u : ℕ) :
    ∏ k, Function.update t k0 u k = (∏ k ∈ Finset.univ.erase k0, t k) * u := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update t k0 u k)
    (Finset.mem_univ k0), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]
  · simp

open Classical in
lemma wuHB_long_interval (N z h : ℝ) (hN : 1 ≤ N) (hz : 0 < z) (hh : 0 ≤ h) (P : ℕ)
    (hP : 1 ≤ P) :
    ∃ a b : ℕ, (((Icc 1 ⌊2 * N⌋₊).filter (fun u : ℕ => N ≤ (u : ℝ) ∧ (u : ℝ) < 2 * N)).filter
      (fun u : ℕ => z < ((P * u : ℕ) : ℝ) ∧ ((P * u : ℕ) : ℝ) ≤ z + h)) = Ioc a b ∧
      (b : ℝ) ≤ z + h := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hc1 : 0 < ⌈N⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hc2 : 0 < ⌈2 * N⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨max (⌈N⌉₊ - 1) ⌊z / P⌋₊, min (⌈2 * N⌉₊ - 1) ⌊(z + h) / P⌋₊, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff, le_min_iff]
    have e1 : ⌈N⌉₊ - 1 < u ↔ N ≤ (u : ℝ) := by
      rw [← Nat.ceil_le]; omega
    have e2 : ⌊z / P⌋₊ < u ↔ z < ((P * u : ℕ) : ℝ) := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hP0]; push_cast; rw [mul_comm]
    have e3 : u ≤ ⌈2 * N⌉₊ - 1 ↔ (u : ℝ) < 2 * N := by
      rw [← Nat.lt_ceil]; omega
    have e4 : u ≤ ⌊(z + h) / P⌋₊ ↔ ((P * u : ℕ) : ℝ) ≤ z + h := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hP0]; push_cast; rw [mul_comm]
    rw [e1, e2, e3, e4]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      refine ⟨⟨⟨?_, Nat.le_floor h2.le⟩, h1, h2⟩, h3, h4⟩
      have : (1 : ℝ) ≤ u := le_trans hN h1
      exact_mod_cast this
  · have h1 : ((min (⌈2 * N⌉₊ - 1) ⌊(z + h) / P⌋₊ : ℕ) : ℝ) ≤ ⌊(z + h) / P⌋₊ := by
      exact_mod_cast min_le_right _ _
    have h2 : (⌊(z + h) / P⌋₊ : ℝ) ≤ (z + h) / P := Nat.floor_le (by positivity)
    have h3 : (z + h) / P ≤ z + h := div_le_self (by positivity) hP1
    linarith


lemma wuHB_long_prod_le {r : ℕ} (k0 : Fin r) (w : Fin r → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k : Fin r, k.val ≠ 0 → w k ≤ 1) (hwL : ∀ k, w k ≤ L) :
    ∏ k ∈ Finset.univ.erase k0, w k ≤ L := by
  by_cases h : ∃ k1 ∈ Finset.univ.erase k0, k1.val = 0
  · obtain ⟨k1, hk1, hv⟩ := h
    rw [← Finset.mul_prod_erase _ _ hk1]
    have h2 : ∏ k ∈ (Finset.univ.erase k0).erase k1, w k ≤ 1 := by
      refine Finset.prod_le_one₀ (fun k _ => hw0 k) (fun k hk => hw1 k ?_)
      intro hk0
      exact (Finset.mem_erase.1 hk).1 (Fin.ext (by rw [hk0, hv]))
    calc w k1 * ∏ k ∈ (Finset.univ.erase k0).erase k1, w k ≤ L * 1 :=
          mul_le_mul (hwL k1) h2 (Finset.prod_nonneg fun k _ => hw0 k) (by linarith)
      _ = L := mul_one L
  · push Not at h
    calc ∏ k ∈ Finset.univ.erase k0, w k ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ => hw0 k) (fun k hk => hw1 k (h k hk))
      _ ≤ L := hL

open Classical in
lemma wuHB_long_coeff_bound (X : ℝ) (j : ℕ) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (k n : ℕ)
    (x L : ℝ) (hL : Real.log (2 * x) = L) (hn1 : 1 ≤ n) (hn2 : (n : ℝ) ≤ 2 * x) (hx : 1 ≤ L) :
    ‖wuHBCoeff X j g k n‖ ≤ L ∧ (k ≠ 0 → ‖wuHBCoeff X j g k n‖ ≤ 1) := by
  subst hL
  unfold wuHBCoeff
  by_cases h0 : k = 0
  · simp only [h0, if_true, ne_eq, not_true_eq_false, false_implies, and_true]
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1')]
    exact Real.log_le_log (by linarith) hn2
  · simp only [h0, if_false]
    suffices h : ‖(if k < j then (1 : ℂ) else if k < 2 * j then
        (if (n : ℝ) ≤ X then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) else (g n : ℂ))‖ ≤ 1 by
      exact ⟨h.trans hx, fun _ => h⟩
    split_ifs
    · simp
    · rw [Complex.norm_intCast]
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hg n

lemma wuHB_long_card (N : ℝ) (hN : 1 ≤ N) :
    (((Icc 1 ⌊2 * N⌋₊).filter (fun t : ℕ => N ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N)).card : ℝ) ≤ 2 * N := by
  classical
  have hsub : ((Icc 1 ⌊2 * N⌋₊).filter (fun t : ℕ => N ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N)) ⊆
      Ico ⌈N⌉₊ ⌈2 * N⌉₊ := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    simp only [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.2 ht.2.1, Nat.lt_ceil.2 ht.2.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h1
  have h2 : ⌈N⌉₊ ≤ ⌈2 * N⌉₊ := Nat.ceil_mono (by linarith)
  have h3 : ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ) = (⌈2 * N⌉₊ : ℝ) - ⌈N⌉₊ := Nat.cast_sub h2
  have h4 : (⌈2 * N⌉₊ : ℝ) < 2 * N + 1 := Nat.ceil_lt_add_one (by linarith)
  have h5 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
  have h6 : (((Icc 1 ⌊2 * N⌋₊).filter (fun t : ℕ => N ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N)).card : ℝ) ≤
      ((⌈2 * N⌉₊ - ⌈N⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
  rw [h3] at h6
  linarith

lemma wuHB_long_le_prod {r : ℕ} (t : Fin r → ℕ) (h : ∀ k, 1 ≤ t k) (k : Fin r) :
    t k ≤ ∏ k, t k :=
  Nat.le_of_dvd (Finset.prod_pos fun k _ => h k) (Finset.dvd_prod_of_mem t (Finset.mem_univ k))

lemma wuHB_long_log_bound (x : ℝ) (hx : 3 ≤ x) (b : ℕ) (hb : (b : ℝ) ≤ 2 * x) :
    1 ≤ Real.log (2 * x) ∧ 1 + Real.log ((b : ℝ) + 1) ≤ 3 * Real.log (2 * x) := by
  have hL : 1 ≤ Real.log (2 * x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨hL, ?_⟩
  have h1 : Real.log ((b : ℝ) + 1) ≤ Real.log (2 * (2 * x)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  linarith

open Classical in
/-- PROVED: Wu 1993 page 121, S_j << (product of the other N_k) Q'^(1/2) log^2 x. For a primitive
chi mod f, z in (x/2, x], h in [0, x], a box with all N_k at least 1 and k0 below j, the sum S_j
is at most C sqrt f log f log(2x)^2 x / N_k0. Uses the proved Polya-Vinogradov bound
`wu_hb_pv_interval_of_plain`. -/
theorem wu_hb_S_long_pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ (X : ℝ) (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) →
      ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
      ∀ j ∈ Icc 1 4, ∀ N : Fin (2 * j + 1) → ℝ, (∀ k, 1 ≤ N k) →
      ∀ k0 : Fin (2 * j + 1), k0.val < j →
        ‖wuHBSum X j g χ z h N‖ ≤
          C * Real.sqrt f * Real.log f * Real.log (2 * x) ^ 2 * (x / N k0) := by
  obtain ⟨C0, hC0, hPV⟩ := wu_hb_pv_interval_of_plain
  refine ⟨1536 * C0, by positivity, ?_⟩
  intro x hx X g hg f hf χ hχ z h hz1 hz2 hh1 hh2 j hj N hN k0 hk0
  have hj' : j ≤ 4 := (Finset.mem_Icc.1 hj).2
  have hxz : 0 < z := by linarith
  have hzh : z + h ≤ 2 * x := by linarith
  have hL1 : 1 ≤ Real.log (2 * x) := (wuHB_long_log_bound x hx 0 (by simp; linarith)).1
  have hf0 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hB0 : 0 ≤ C0 * Real.sqrt f * Real.log f := by positivity
  have hN0 : 0 < N k0 := by linarith [hN k0]
  have hRHS : 0 ≤ (1536 * C0) * Real.sqrt f * Real.log f * Real.log (2 * x) ^ 2 * (x / N k0) := by
    have : 0 < x := by linarith
    positivity
  have hlogb : ∀ b : ℕ, (b : ℝ) ≤ 2 * x →
      1 + Real.log ((b : ℝ) + 1) ≤ 3 * Real.log (2 * x) := fun b hb =>
    (wuHB_long_log_bound x hx b hb).2
  generalize hLdef : Real.log (2 * x) = L at hL1 hRHS hlogb ⊢
  generalize hBdef : C0 * Real.sqrt f * Real.log f = B at hB0
  obtain ⟨S, hS⟩ : ∃ S : Fin (2 * j + 1) → Finset ℕ, S = fun k =>
      (Icc 1 ⌊2 * N k⌋₊).filter (fun t : ℕ => N k ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N k) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin (2 * j + 1) → ℕ → ℂ,
      A = fun (k : Fin (2 * j + 1)) (u : ℕ) => χ (u : ZMod f) * wuHBCoeff X j g k.val u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin (2 * j + 1) → ℕ) → Prop,
      Q = fun n => z < ((∏ k, n k : ℕ) : ℝ) ∧ ((∏ k, n k : ℕ) : ℝ) ≤ z + h := ⟨_, rfl⟩
  have hsum : wuHBSum X j g χ z h N =
      ∑ n ∈ (Fintype.piFinset S).filter Q, ∏ k, A k (n k) := by
    subst hS hA hQ
    unfold wuHBSum
    congr 1
    ext n
    simp only [Finset.mem_filter]
  have hSmem : ∀ k t, t ∈ S k → 1 ≤ t ∧ N k ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N k := by
    intro k t ht
    subst hS
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    exact ⟨ht.1.1, ht.2⟩
  have hSc : ∀ k, ((S k).card : ℝ) ≤ 2 * N k := by
    intro k; subst hS; exact wuHB_long_card _ (hN k)
  have hQ' : ∀ n, Q n ↔ (z < ((∏ k, n k : ℕ) : ℝ) ∧ ((∏ k, n k : ℕ) : ℝ) ≤ z + h) := by
    intro n; subst hQ; exact Iff.rfl
  have hA' : ∀ k u, A k u = χ (u : ZMod f) * wuHBCoeff X j g k.val u := by
    intro k u; subst hA; rfl
  rw [hsum, wuHB_long_split k0 S A Q]
  set F := (Fintype.piFinset S).filter Q with hF
  have hnb : ∀ n ∈ F, ∀ k, 1 ≤ n k ∧ N k ≤ (n k : ℝ) ∧ (n k : ℝ) ≤ 2 * x := by
    intro n hn k
    rw [hF, Finset.mem_filter, Fintype.mem_piFinset] at hn
    have h1 := hSmem k _ (hn.1 k)
    have h2 := (hQ' n).1 hn.2
    have h3 : n k ≤ ∏ k, n k := wuHB_long_le_prod n (fun k => (hSmem k _ (hn.1 k)).1) k
    have h4 : (n k : ℝ) ≤ ((∏ k, n k : ℕ) : ℝ) := by exact_mod_cast h3
    exact ⟨h1.1, h1.2.1, by linarith [h2.2]⟩
  have hAb : ∀ n ∈ F, ∀ k, ‖A k (n k)‖ ≤ L ∧ (k.val ≠ 0 → ‖A k (n k)‖ ≤ 1) := by
    intro n hn k
    obtain ⟨h1, _, h3⟩ := hnb n hn k
    obtain ⟨c1, c2⟩ := wuHB_long_coeff_bound X j g hg k.val (n k) x L hLdef h1 h3 hL1
    have hχ1 : ‖χ ((n k : ℕ) : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    rw [hA', norm_mul]
    refine ⟨?_, fun hk => ?_⟩
    · calc ‖χ ((n k : ℕ) : ZMod f)‖ * ‖wuHBCoeff X j g k.val (n k)‖ ≤ 1 * L :=
            mul_le_mul hχ1 c1 (norm_nonneg _) (by norm_num)
        _ = L := one_mul L
    · calc ‖χ ((n k : ℕ) : ZMod f)‖ * ‖wuHBCoeff X j g k.val (n k)‖ ≤ 1 * 1 :=
            mul_le_mul hχ1 (c2 hk) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
  by_cases hFe : F = ∅
  · rw [hFe]; simpa using hRHS
  obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.2 hFe
  have hprodN : ∏ k, N k ≤ 2 * x := by
    have hn0m := hn0
    rw [hF, Finset.mem_filter] at hn0m
    have h2 := (hQ' n0).1 hn0m.2
    calc ∏ k, N k ≤ ∏ k, (n0 k : ℝ) :=
          Finset.prod_le_prod₀ (fun k _ => by linarith [hN k]) (fun k _ => (hnb n0 hn0 k).2.1)
      _ = ((∏ k, n0 k : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 2 * x := by linarith [h2.2]
  have hprodE : ∏ k ∈ Finset.univ.erase k0, N k ≤ 2 * x / N k0 := by
    rw [le_div_iff₀ hN0]
    calc (∏ k ∈ Finset.univ.erase k0, N k) * N k0 = ∏ k, N k := by
          rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ N (Finset.mem_univ k0)
      _ ≤ 2 * x := hprodN
  have hcardT : ((F.image (fun n => Function.update n k0 0)).card : ℝ) ≤
      2 ^ (2 * j) * (2 * x / N k0) := by
    have hsub : F.image (fun n => Function.update n k0 0) ⊆
        Fintype.piFinset (fun k => if k = k0 then ({0} : Finset ℕ) else S k) := by
      intro t ht
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k = k0
      · subst hk; simp
      · rw [Function.update_of_ne hk, if_neg hk]
        have := hn
        rw [hF, Finset.mem_filter, Fintype.mem_piFinset] at this
        exact this.1 k
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h1
    have h2 : (((∏ k, (if k = k0 then ({0} : Finset ℕ) else S k).card : ℕ)) : ℝ) ≤
        ∏ k, (if k = k0 then (1 : ℝ) else 2 * N k) := by
      push_cast
      refine Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) (fun k _ => ?_)
      by_cases hk : k = k0
      · simp [hk]
      · simp only [hk, if_false]; exact hSc k
    have h3 : ∏ k, (if k = k0 then (1 : ℝ) else 2 * N k) =
        2 ^ (2 * j) * ∏ k ∈ Finset.univ.erase k0, N k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      simp only [if_true, one_mul]
      rw [Finset.prod_congr rfl (fun k hk => by rw [if_neg (Finset.mem_erase.1 hk).1])]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have h4 : ((F.image (fun n => Function.update n k0 0)).card : ℝ) ≤
        (((∏ k, (if k = k0 then ({0} : Finset ℕ) else S k).card : ℕ)) : ℝ) := by
      exact_mod_cast h1
    calc _ ≤ _ := h4
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hprodE (by positivity)
  have hterm : ∀ t ∈ F.image (fun n => Function.update n k0 0),
      ‖(∏ k ∈ Finset.univ.erase k0, A k (t k)) *
        ∑ u ∈ (S k0).filter (fun u => Q (Function.update t k0 u)), A k0 u‖ ≤
        L * (3 * L * B) := by
    intro t ht
    obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.1 ht
    rw [norm_mul]
    have hc : ‖∏ k ∈ Finset.univ.erase k0, A k (Function.update n1 k0 0 k)‖ ≤ L := by
      rw [norm_prod]
      have : ∏ k ∈ Finset.univ.erase k0, ‖A k (Function.update n1 k0 0 k)‖ =
          ∏ k ∈ Finset.univ.erase k0, ‖A k (n1 k)‖ :=
        Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1])
      rw [this]
      exact wuHB_long_prod_le k0 (fun k => ‖A k (n1 k)‖) L hL1 (fun k => norm_nonneg _)
        (fun k hk => (hAb n1 hn1 k).2 hk) (fun k => (hAb n1 hn1 k).1)
    have hP1 : 1 ≤ ∏ k ∈ Finset.univ.erase k0, Function.update n1 k0 0 k := by
      have : ∏ k ∈ Finset.univ.erase k0, Function.update n1 k0 0 k =
          ∏ k ∈ Finset.univ.erase k0, n1 k :=
        Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.1 hk).1])
      rw [this]
      have h0 : 0 < ∏ k ∈ Finset.univ.erase k0, n1 k :=
        Finset.prod_pos (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hnb n1 hn1 k).1)
      exact h0
    obtain ⟨a, b, hab, hb⟩ := wuHB_long_interval (N k0) z h (hN k0) hxz hh1 _ hP1
    have hSk : S k0 = (Icc 1 ⌊2 * N k0⌋₊).filter
        (fun t : ℕ => N k0 ≤ (t : ℝ) ∧ (t : ℝ) < 2 * N k0) := by rw [hS]
    have hU : (S k0).filter (fun u => Q (Function.update (Function.update n1 k0 0) k0 u)) =
        Ioc a b := by
      rw [← hab, hSk]
      refine Finset.filter_congr (fun u _ => ?_)
      rw [hQ', wuHB_long_prod_update]
    have hI : ‖∑ u ∈ (S k0).filter
        (fun u => Q (Function.update (Function.update n1 k0 0) k0 u)), A k0 u‖ ≤ 3 * L * B := by
      rw [hU]
      have hlb := hlogb b (by linarith)
      obtain ⟨hp1, hp2⟩ := hPV f hf χ hχ a b
      rw [hBdef] at hp1 hp2
      by_cases h0 : k0.val = 0
      · have : ∑ u ∈ Ioc a b, A k0 u = ∑ u ∈ Ioc a b, χ (u : ZMod f) * (Real.log u : ℂ) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hA']
          simp only [wuHBCoeff, h0, if_true]
        rw [this]
        calc _ ≤ _ := hp2
          _ ≤ B * (3 * L) := mul_le_mul_of_nonneg_left hlb hB0
          _ = 3 * L * B := by ring
      · have : ∑ u ∈ Ioc a b, A k0 u = ∑ u ∈ Ioc a b, χ (u : ZMod f) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hA']
          simp only [wuHBCoeff, h0, hk0, if_true, if_false, mul_one]
        rw [this]
        calc _ ≤ _ := hp1
          _ ≤ 3 * L * B := by nlinarith
    exact mul_le_mul hc hI (norm_nonneg _) (by linarith)
  have hj8 : (2 : ℝ) ^ (2 * j) ≤ 2 ^ 8 := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hxN : 0 ≤ x / N k0 := by
    have : 0 < x := by linarith
    positivity
  have hLB : 0 ≤ L * (3 * L * B) := by positivity
  calc ‖∑ t ∈ F.image (fun n => Function.update n k0 0), (∏ k ∈ Finset.univ.erase k0, A k (t k)) *
          ∑ u ∈ (S k0).filter (fun u => Q (Function.update t k0 u)), A k0 u‖
      ≤ ∑ t ∈ F.image (fun n => Function.update n k0 0), ‖(∏ k ∈ Finset.univ.erase k0, A k (t k)) *
          ∑ u ∈ (S k0).filter (fun u => Q (Function.update t k0 u)), A k0 u‖ := norm_sum_le _ _
    _ ≤ (F.image (fun n => Function.update n k0 0)).card • (L * (3 * L * B)) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((F.image (fun n => Function.update n k0 0)).card : ℝ) * (L * (3 * L * B)) := by
        rw [nsmul_eq_mul]
    _ ≤ 2 ^ (2 * j) * (2 * x / N k0) * (L * (3 * L * B)) :=
        mul_le_mul_of_nonneg_right hcardT hLB
    _ ≤ 2 ^ 8 * (2 * x / N k0) * (L * (3 * L * B)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj8 ?_) hLB
        have : 0 < x := by linarith
        positivity
    _ = (1536 * C0) * Real.sqrt f * Real.log f * L ^ 2 * (x / N k0) := by
        rw [← hBdef]; ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.wu_hb_S_long_pointwise
