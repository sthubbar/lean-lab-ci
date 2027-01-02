import LeanLab.ChenDoubleSieve.DecompF6307
import LeanLab.BS2022GRH.PortedMertens

/-!
# Split of `DecompF6307.leaf_lower_cand_F6307`

This file splits the lower candidate existence statement into four regime estimates:
the large level regime with `δ ≥ 1/2`, and for `0 < δ < 1/2` the three subintervals
of `s` in `[1, 10]` given by `[1, 2]`, `[2, 5]` and `[5, 10]`. The assembly combines
the four leaves by a case split on `δ` and on `s`, with no `sorry`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

private theorem phi_nonneg_m9x2c (δ : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ s : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  unfold Wu04.Phi
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem li_nonneg_m9x2c {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Wu04.li (N : ℝ) := by
  unfold Wu04.li
  apply intervalIntegral.integral_nonneg (by exact_mod_cast hN)
  intro t ht
  have ht2 : (2 : ℝ) ≤ t := ht.1
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

private theorem theta_nonneg_small_m9x2c {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  have hli := li_nonneg_m9x2c hN
  unfold Wu04.Theta
  refine mul_nonneg (mul_nonneg (by norm_num) hli) ?_
  apply Finset.sum_nonneg
  intro t ht
  have hd : 0 < Wu04.modulus t := by
    unfold Wu04.modulus
    exact Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
  have hphi : (0 : ℝ) < Nat.totient (Wu04.modulus t) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : 0 < Real.log (Wu04.Q δ N / Wu04.modulus t) := by
    by_cases hi : i = 0
    · subst hi
      have hm : Wu04.modulus t = 1 := by simp [Wu04.modulus]
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hQ : 1 < Wu04.Q δ N := by
        unfold Wu04.Q
        exact Real.one_lt_rpow hNr (by linarith)
      rw [hm]
      simp only [Nat.cast_one, div_one]
      exact Real.log_pos hQ
    · obtain ⟨n, hn⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero hi
      subst hn
      have hW : 1 < Wu04.W δ k N := by
        unfold Wu04.W
        exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (pow_pos hδ0 _)
      have hge : Wu04.W δ k N ≤ Wu04.Q δ N / Wu04.modulus t :=
        Wu04.residual_level_ge_W (by omega) hU ht
      exact Real.log_pos (hW.trans_le hge)
  exact div_nonneg (CN_pos _).le (mul_pos hphi hlog).le

private theorem lowerCandidate_of_normalized_le_m9x2c {F f : ℝ → ℝ}
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ)
    (s : ℝ) (ε : ℝ) (hcoef : Wu04.normalized f s ≤ ε) :
    Wu04.LowerCandidate f δ k 0 s (-ε) := by
  intro N _ hN _hEven i V Δ hU
  have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := phi_nonneg_m9x2c δ N i V Δ s
  have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
    theta_nonneg_small_m9x2c hδ0 hδ hU hN
  have hle : Wu04.normalized f s + -ε ≤ 0 := by linarith
  have hmul : (Wu04.normalized f s + -ε) * Wu04.Theta δ N i V Δ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hTheta
  linarith

private theorem normalized_two_eq_zero_m9x2c {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    Wu04.normalized f 2 = 0 := by
  have hf2 : f 2 = 0 := (hF.2.2.1 2 (by norm_num) le_rfl).2
  unfold Wu04.normalized
  rw [hf2]
  simp

private theorem index_zero_large_m9x2c {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    {k N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hN : 2 ≤ N) (hU : Wu04.UkData δ k N i V Δ) : i = 0 := by
  by_contra hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero hi
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hW : 1 < Wu04.W δ k N := by
    unfold Wu04.W
    exact Real.one_lt_rpow hNr (pow_pos (by linarith : (0 : ℝ) < δ) _)
  have hV0 : 1 < V 0 := hW.trans_le (hU.lower 0)
  have hlev := hU.level (0 : Fin (n + 1))
  have hempty : Finset.univ.filter (· < (0 : Fin (n + 1))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    exact not_lt.mpr (Fin.zero_le x)
  rw [hempty, Finset.prod_empty, one_mul] at hlev
  have hQle : Wu04.Q δ N ≤ 1 := by
    unfold Wu04.Q
    exact Real.rpow_le_one_of_one_le_of_nonpos hNr.le (by linarith)
  have hV0sq : 1 < V 0 ^ 2 := by nlinarith
  linarith

private theorem S_eq_primeCounting_m9x2c {N : ℕ} {y : ℝ} (hy : y ≤ 2) :
    Wu41.S (Wu04.A N) 1 N y = Nat.primeCounting N := by
  classical
  have hsift : ∀ a : ℕ, Wu41.Sifted N y a := by
    intro a q hq hqy _ _
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    linarith
  have himg : {a ∈ Wu04.A N | 1 ∣ a ∧ Wu41.Sifted N y a} = Wu04.A N := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact h.1
    · intro ha
      exact ⟨ha, one_dvd a, hsift a⟩
  unfold Wu41.S
  rw [himg]
  unfold Wu04.A
  rw [Finset.card_image_of_injOn]
  · rw [← Nat.primesLE_card_eq_primeCounting N, Nat.primesLE_eq_filter_range]
  · intro p hp q hq hpq
    have hp1 : p ∈ ((Finset.range (N + 1)).filter Nat.Prime) := by simpa using hp
    have hq1 : q ∈ ((Finset.range (N + 1)).filter Nat.Prime) := by simpa using hq
    have hpN : p < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have hqN : q < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq1).1
    have hpq' : N - p = N - q := hpq
    omega

private theorem ratio_le_sq_m9x2c (p : ℕ) (hp : 2 < p) :
    ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  rw [div_le_iff₀ h2]
  field_simp [h1.ne', h0.ne']
  nlinarith [sq_nonneg ((p : ℝ) - 3), hp3]

private theorem prime_sum_log_ratio_le_m9x2c :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y →
      ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
          Real.log (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        4 * (Real.log (Real.log Y) + C) := by
  let M0 : ℝ := LeanLab.BS2022GRH.PortedMertens.Mertens.M
  let E1 : ℝ := LeanLab.BS2022GRH.PortedMertens.Mertens.E₁
  let C0 : ℝ := |M0| + (Real.log 4 + 6 + E1) / Real.log 2
  refine ⟨max 0 C0, le_max_left _ _, ?_⟩
  intro Y hY
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogY : (0 : ℝ) < Real.log Y :=
    Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  set S : ℝ := ∑ p ∈ (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / p
  have hE := LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (x := Y) hY
  have hdef : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p Y =
      S - Real.log (Real.log Y) - M0 := rfl
  have hnum_nonneg : 0 ≤ Real.log 4 + 6 + E1 := by
    by_contra hneg
    have hlt : (Real.log 4 + 6 + E1) / Real.log Y < 0 :=
      div_neg_of_neg_of_pos (lt_of_not_ge hneg) hlogY
    linarith [abs_nonneg (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p Y)]
  have hEbound : |S - Real.log (Real.log Y) - M0| ≤
      (Real.log 4 + 6 + E1) / Real.log 2 := by
    rw [← hdef]
    exact hE.trans (div_le_div_of_nonneg_left hnum_nonneg hlog2 hlog2le)
  have hSle : S ≤ Real.log (Real.log Y) + |M0| +
      (Real.log 4 + 6 + E1) / Real.log 2 := by
    have h1 : S - Real.log (Real.log Y) - M0 ≤
        |S - Real.log (Real.log Y) - M0| := le_abs_self _
    have h2 : S - Real.log (Real.log Y) - M0 ≤
        (Real.log 4 + 6 + E1) / Real.log 2 := h1.trans hEbound
    have h3 : M0 ≤ |M0| := le_abs_self M0
    linarith
  have hsub : (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p) ⊆
      (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by have := hp.1.2.two_le; omega, hp.1.1⟩, hp.1.2⟩
  have hsum_le_S : ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
      (1 : ℝ) / (p : ℝ) ≤ S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have hterm : ∀ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
      Real.log (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 4 * ((p : ℝ)⁻¹) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hp2 : 2 < p := hp.2
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp2r : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hlog1 : Real.log (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        2 * Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hposL : 0 < ((p : ℝ) - 1) / ((p : ℝ) - 2) := div_pos hp1 hp2r
      have hratio := ratio_le_sq_m9x2c p hp2
      calc Real.log (((p : ℝ) - 1) / ((p : ℝ) - 2))
          ≤ Real.log (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) :=
            Real.log_le_log hposL hratio
        _ = 2 * Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
            rw [Real.log_pow]
            norm_num
    have hlog2' : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hp0 hp1)
      have heq : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
        field_simp [hp1.ne']
        ring
      linarith
    have hle3 : 1 / ((p : ℝ) - 1) ≤ 2 * ((p : ℝ)⁻¹) := by
      rw [div_le_iff₀ hp1]
      have : (2 * ((p : ℝ)⁻¹)) * ((p : ℝ) - 1) = 2 * ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [hp0.ne']
      rw [this, le_div_iff₀ hp0]
      linarith
    have h4 : 4 * ((p : ℝ)⁻¹) = 2 * (2 * ((p : ℝ)⁻¹)) := by ring
    linarith
  have hCmax : C0 ≤ max 0 C0 := le_max_right _ _
  calc ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
        Real.log (((p : ℝ) - 1) / ((p : ℝ) - 2))
      ≤ ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
          4 * ((p : ℝ)⁻¹) := Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p),
          (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _; rw [one_div]
    _ ≤ 4 * S := mul_le_mul_of_nonneg_left hsum_le_S (by norm_num)
    _ ≤ 4 * (Real.log (Real.log Y) + |M0| +
          (Real.log 4 + 6 + E1) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hSle (by norm_num)
    _ ≤ 4 * (Real.log (Real.log Y) + max 0 C0) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith

private theorem oddFactor_eventually_le_m9x2c :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℕ, ∀ N ≥ N0,
      oddFactor N ≤ K * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hCnonneg, hCbound⟩ := prime_sum_log_ratio_le_m9x2c
  let K : ℝ := 4 * Real.exp (4 * C)
  have hKnonneg : 0 ≤ K := by dsimp [K]; positivity
  let u : ℕ → ℝ := fun N => (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)
  have hu_tendsto : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlog
  have hlim : Filter.Tendsto (fun N : ℕ => 2 * (u N) ^ 7 * Real.exp (-(u N))) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).const_mul 2 |>.comp hu_tendsto
    simpa [Function.comp_def, mul_assoc] using h
  have h_ev_small : ∀ᶠ N : ℕ in Filter.atTop,
      2 * Real.log (N : ℝ) / (Real.exp (u N) * u N) ≤ 1 := by
    filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hu_tendsto.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      Filter.eventually_ge_atTop (3 : ℕ)] with N hlt hupos hN3
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hu_pow8 : (u N) ^ 8 = Real.log (N : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogNpos.le]
      norm_num
    have hEq : 2 * Real.log (N : ℝ) / (Real.exp (u N) * u N) =
        2 * (u N) ^ 7 * Real.exp (-(u N)) := by
      rw [← hu_pow8]
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero, hupos.ne']
    rw [hEq]
    linarith
  have h_ev_u : ∀ᶠ N : ℕ in Filter.atTop, Real.log 4 ≤ u N :=
    hu_tendsto.eventually (Filter.eventually_ge_atTop (Real.log 4))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (3 : ℕ)).and (h_ev_u.and h_ev_small))
  refine ⟨K, hKnonneg, N0, ?_⟩
  intro N hNge
  have hN3 : 3 ≤ N := (hN0 N hNge).1
  have hu_ge : Real.log 4 ≤ u N := (hN0 N hNge).2.1
  have hsmallratio := (hN0 N hNge).2.2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLpos : 0 < L := Real.log_pos hN1
  set Y : ℝ := Real.exp (L ^ (1 / 8 : ℝ)) with hYdef
  have hY4 : 4 ≤ Y := by
    rw [hYdef, ← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    apply Real.exp_le_exp.mpr
    have hu_eq : u N = L ^ (1 / 8 : ℝ) := rfl
    rw [← hu_eq]
    exact hu_ge
  have hY2 : 2 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hlogY : Real.log Y = L ^ (1 / 8 : ℝ) := Real.log_exp _
  have hlogYpos : 0 < Real.log Y := by
    rw [hlogY]
    exact Real.rpow_pos_of_pos hLpos _
  let P : Finset ℕ := N.primeFactors.filter (fun p => 2 < p)
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hodd : oddFactor N = ∏ p ∈ P, f p := by
    dsimp [oddFactor, P, f]
  let Ps : Finset ℕ := P.filter (fun p => (p : ℝ) ≤ Y)
  let Pl : Finset ℕ := P.filter (fun p => ¬ (p : ℝ) ≤ Y)
  have hsplit : ∏ p ∈ P, f p = (∏ p ∈ Ps, f p) * (∏ p ∈ Pl, f p) := by
    simpa [Ps, Pl] using
      (Finset.prod_filter_mul_prod_filter_not P (fun p => (p : ℝ) ≤ Y) f).symm
  let Qset : Finset ℕ := (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p)
  have hPs_sub : Ps ⊆ Qset := by
    intro p hp
    have hp1 : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpY : (p : ℝ) ≤ Y := (Finset.mem_filter.mp hp).2
    have hpP : p ∈ N.primeFactors := (Finset.mem_filter.mp hp1).1
    have hp2 : 2 < p := (Finset.mem_filter.mp hp1).2
    show p ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun p => 2 < p)
    rw [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨⟨Nat.le_floor hpY, Nat.prime_of_mem_primeFactors hpP⟩, hp2⟩
  have hfpos_Q : ∀ p ∈ Qset, 0 < f p := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hnum : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact div_pos hnum hden
  have hprod_small_Q : ∏ p ∈ Ps, f p ≤ ∏ p ∈ Qset, f p := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hPs_sub
    · intro p hp
      exact le_of_lt (hfpos_Q p (hPs_sub hp))
    · intro p hpQ _
      have hp2 : 2 < p := (Finset.mem_filter.mp hpQ).2
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      show 1 ≤ f p
      dsimp [f]
      rw [le_div_iff₀ hden]
      linarith
  have hlog_prod_Q : Real.log (∏ p ∈ Qset, f p) = ∑ p ∈ Qset, Real.log (f p) := by
    rw [Real.log_prod]
    intro p hp
    exact (hfpos_Q p hp).ne'
  have hQlog_le : Real.log (∏ p ∈ Qset, f p) ≤
      4 * (Real.log (Real.log Y) + C) := by
    rw [hlog_prod_Q]
    have hQsum := hCbound Y hY2
    simpa [Qset, f] using hQsum
  have hQle_exp : ∏ p ∈ Qset, f p ≤
      Real.exp (4 * (Real.log (Real.log Y) + C)) := by
    rw [← Real.exp_log (Finset.prod_pos fun p hp => hfpos_Q p hp)]
    exact Real.exp_le_exp.mpr hQlog_le
  have hloglogY : Real.log (Real.log Y) = (1 / 8 : ℝ) * Real.log L := by
    rw [hlogY]
    exact Real.log_rpow hLpos (1 / 8 : ℝ)
  have hexp_small : Real.exp (4 * (Real.log (Real.log Y) + C)) =
      Real.exp (4 * C) * L ^ (1 / 2 : ℝ) := by
    rw [hloglogY]
    rw [show 4 * ((1 / 8 : ℝ) * Real.log L + C) =
      4 * C + Real.log L * (1 / 2 : ℝ) by ring]
    rw [Real.exp_add]
    congr 1
    exact (Real.rpow_def_of_pos hLpos (1 / 2 : ℝ)).symm
  have hPs_bound : ∏ p ∈ Ps, f p ≤ Real.exp (4 * C) * L ^ (1 / 2 : ℝ) := by
    calc ∏ p ∈ Ps, f p ≤ ∏ p ∈ Qset, f p := hprod_small_Q
      _ ≤ Real.exp (4 * (Real.log (Real.log Y) + C)) := hQle_exp
      _ = Real.exp (4 * C) * L ^ (1 / 2 : ℝ) := hexp_small
  have hfpos_Pl : ∀ p ∈ Pl, 0 < f p := by
    intro p hp
    have hp1 : p ∈ P := (Finset.mem_filter.mp hp).1
    have hp2 : 2 < p := (Finset.mem_filter.mp hp1).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hnum : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact div_pos hnum hden
  have hPl_log_sum : ∑ p ∈ Pl, Real.log (f p) ≤ 1 := by
    have hterm1 : ∀ p ∈ Pl, Real.log (f p) ≤ 1 / ((p : ℝ) - 2) := by
      intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hrew : f p = 1 + 1 / ((p : ℝ) - 2) := by
        dsimp [f]
        field_simp [hden.ne']
        ring
      rw [hrew]
      have hpos : (0 : ℝ) < 1 + 1 / ((p : ℝ) - 2) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have heq : 1 + 1 / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by ring
      linarith
    have hterm2 : ∀ p ∈ Pl, 1 / ((p : ℝ) - 2) ≤ 2 / Y := by
      intro p hp
      have hpYnot : ¬ (p : ℝ) ≤ Y := (Finset.mem_filter.mp hp).2
      have hpY : Y < (p : ℝ) := lt_of_not_ge hpYnot
      have hden2 : Y / 2 ≤ (p : ℝ) - 2 := by linarith
      have hYpos2 : 0 < Y / 2 := by positivity
      have h1 := one_div_le_one_div_of_le hYpos2 hden2
      have heq : 1 / (Y / 2) = 2 / Y := by field_simp [hYpos.ne']
      linarith
    have hcard_le : (Pl.card : ℝ) ≤ L / Real.log Y := by
      have hPl_sub_pf : Pl ⊆ N.primeFactors := by
        intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hprod_dvd : (∏ p ∈ Pl, p) ∣ N := by
        have h1 : (∏ p ∈ Pl, p) ∣ (∏ p ∈ N.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset Pl N.primeFactors (fun p => p) hPl_sub_pf
        exact h1.trans (Nat.prod_primeFactors_dvd N)
      have hprod_le_N : (∏ p ∈ Pl, p) ≤ N := by
        have hNposNat : 0 < N := by omega
        exact Nat.le_of_dvd hNposNat hprod_dvd
      have hYpow_le : Y ^ Pl.card ≤ (N : ℝ) := by
        have h1 : Y ^ Pl.card ≤ ∏ p ∈ Pl, (p : ℝ) := by
          have hstep : ∏ _p ∈ Pl, Y ≤ ∏ p ∈ Pl, (p : ℝ) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              exact hYpos.le
            · intro p hp
              have hpYnot : ¬ (p : ℝ) ≤ Y := (Finset.mem_filter.mp hp).2
              linarith [lt_of_not_ge hpYnot]
          simpa only [Finset.prod_const] using hstep
        have h2 : (∏ p ∈ Pl, (p : ℝ)) = ((∏ p ∈ Pl, p : ℕ) : ℝ) := by
          rw [Finset.prod_natCast]
        have h3 : ((∏ p ∈ Pl, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hprod_le_N
        linarith
      have hlog_le : (Pl.card : ℝ) * Real.log Y ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (pow_pos hYpos Pl.card) hYpow_le
        rw [Real.log_pow] at h
        exact h
      exact (le_div_iff₀ hlogYpos).2 hlog_le
    calc ∑ p ∈ Pl, Real.log (f p)
      ≤ ∑ p ∈ Pl, 1 / ((p : ℝ) - 2) := Finset.sum_le_sum hterm1
      _ ≤ ∑ p ∈ Pl, 2 / Y := Finset.sum_le_sum hterm2
      _ = Pl.card * (2 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L / Real.log Y) * (2 / Y) := by
          apply mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * L / (Y * Real.log Y) := by
          field_simp [hYpos.ne', hlogYpos.ne']
      _ ≤ 1 := by
          have hYu : Y = Real.exp (u N) := by
            rw [hYdef, hLdef]
          rw [hYu, Real.log_exp]
          exact hsmallratio
  have hPl_bound : ∏ p ∈ Pl, f p ≤ Real.exp 1 := by
    have hpos : 0 < ∏ p ∈ Pl, f p :=
      Finset.prod_pos fun p hp => hfpos_Pl p hp
    have hlogeq : Real.log (∏ p ∈ Pl, f p) = ∑ p ∈ Pl, Real.log (f p) := by
      rw [Real.log_prod]
      intro p hp
      exact (hfpos_Pl p hp).ne'
    calc ∏ p ∈ Pl, f p = Real.exp (Real.log (∏ p ∈ Pl, f p)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [hlogeq]; exact hPl_log_sum)
  have hPl_nonneg : 0 ≤ ∏ p ∈ Pl, f p :=
    le_of_lt (Finset.prod_pos fun p hp => hfpos_Pl p hp)
  have hB_nonneg : 0 ≤ Real.exp (4 * C) * L ^ (1 / 2 : ℝ) := by
    apply mul_nonneg (Real.exp_nonneg _)
    exact Real.rpow_nonneg hLpos.le _
  have hodd_le : oddFactor N ≤ Real.exp (4 * C) * L ^ (1 / 2 : ℝ) * Real.exp 1 := by
    rw [hodd, hsplit]
    exact mul_le_mul hPs_bound hPl_bound hPl_nonneg hB_nonneg
  have hexp1_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  calc oddFactor N ≤ Real.exp (4 * C) * L ^ (1 / 2 : ℝ) * Real.exp 1 := hodd_le
    _ ≤ Real.exp (4 * C) * L ^ (1 / 2 : ℝ) * 4 := by
        apply mul_le_mul_of_nonneg_left hexp1_le
        exact hB_nonneg
    _ = K * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [hLdef]
        dsimp [K]
        ring

private theorem pi_lower_eventually_m9x2c :
    ∃ N0 : ℕ, ∀ N ≥ N0,
      (Real.log 2 / 2) * (N : ℝ) / Real.log (N : ℝ) ≤
        (Nat.primeCounting N : ℝ) := by
  refine ⟨2000, ?_⟩
  intro N hN
  have hN2000 : (2000 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hpi : (((N : ℝ) - 1) * Real.log 2 - Real.log ((N : ℝ) + 2)) /
      Real.log (N : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    simpa using (Chebyshev.pi_ge' (x := (N : ℝ)) hNr)
  have hsq : (N : ℝ) + 2 ≤ ((N : ℝ) / 32) ^ 2 := by nlinarith
  have hsqrt_le : ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 32 := by
    calc ((N : ℝ) + 2) ^ (1 / 2 : ℝ)
        ≤ (((N : ℝ) / 32) ^ 2) ^ (1 / 2 : ℝ) := by
          exact Real.rpow_le_rpow (by positivity) hsq (by norm_num)
      _ = (N : ℝ) / 32 := by
          rw [← Real.rpow_natCast ((N : ℝ) / 32) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) / 32)]
          norm_num
  have hlog_bound : Real.log ((N : ℝ) + 2) ≤ 2 * ((N : ℝ) / 32) := by
    have hle := Real.log_le_rpow_div (show (0 : ℝ) ≤ (N : ℝ) + 2 by positivity)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hdiv : ((N : ℝ) + 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) =
        2 * ((N : ℝ) + 2) ^ (1 / 2 : ℝ) := by ring
    rw [hdiv] at hle
    have : 2 * ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * ((N : ℝ) / 32) := by linarith
    linarith
  have hlog2ge : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmid : (N : ℝ) / 2 - 1 ≥ (N : ℝ) / 4 := by linarith
  have h16 : (N : ℝ) / 16 ≤ ((N : ℝ) / 2 - 1) * Real.log 2 := by
    have h1 : ((N : ℝ) / 2 - 1) * (1 / 4) ≤ ((N : ℝ) / 2 - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2ge (by linarith)
    nlinarith
  have hlog_bound2 : Real.log ((N : ℝ) + 2) ≤
      ((N : ℝ) / 2 - 1) * Real.log 2 := by
    have : 2 * ((N : ℝ) / 32) = (N : ℝ) / 16 := by ring
    linarith
  have hnum : (Real.log 2 / 2) * (N : ℝ) ≤
      ((N : ℝ) - 1) * Real.log 2 - Real.log ((N : ℝ) + 2) := by
    have hrew : ((N : ℝ) - 1) * Real.log 2 - (Real.log 2 / 2) * (N : ℝ) =
        ((N : ℝ) / 2 - 1) * Real.log 2 := by ring
    linarith
  calc (Real.log 2 / 2) * (N : ℝ) / Real.log (N : ℝ)
      ≤ (((N : ℝ) - 1) * Real.log 2 - Real.log ((N : ℝ) + 2)) /
          Real.log (N : ℝ) := by
        exact div_le_div_of_nonneg_right hnum hlogNpos.le
    _ ≤ (Nat.primeCounting N : ℝ) := hpi

private theorem theta_abs_eventually_m9x2c (δ : ℝ) (hδ : (1 / 2 : ℝ) < δ)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, ∀ N ≥ N0, 2 ≤ N →
      C * |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))| ≤
        (Nat.primeCounting N : ℝ) := by
  set a : ℝ := δ - 1 / 2 with ha
  have hapos : 0 < a := by rw [ha]; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨xli, hxli⟩ := LeanLab.ChenDoubleSieve.Burst8P2.li_upper (ε := 1) one_pos
  obtain ⟨K, hK0, Nodd, hNodd⟩ := oddFactor_eventually_le_m9x2c
  obtain ⟨Npi, hNpi⟩ := pi_lower_eventually_m9x2c
  let u : ℕ → ℝ := fun N => (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
  have hu_tendsto : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog
  let B : ℝ := 16 * C * K * LeanLab.ChenExplicit.twinC / (a * Real.log 2)
  obtain ⟨Nbig, hNbig⟩ := Filter.eventually_atTop.1
    (hu_tendsto.eventually (Filter.eventually_ge_atTop B))
  let N0 : ℕ := max (max Nodd Npi) (max (Nat.ceil xli) (max Nbig 2000))
  refine ⟨N0, ?_⟩
  intro N hN hN2
  have h1 : max Nodd Npi ≤ N := (le_max_left _ _).trans hN
  have h2 : max (Nat.ceil xli) (max Nbig 2000) ≤ N :=
    (le_max_right _ _).trans hN
  have hNoddle : Nodd ≤ N := (le_max_left _ _).trans h1
  have hNpile : Npi ≤ N := (le_max_right _ _).trans h1
  have hNceil : Nat.ceil xli ≤ N := (le_max_left _ _).trans h2
  have h3 : max Nbig 2000 ≤ N := (le_max_right _ _).trans h2
  have hNbigle : Nbig ≤ N := (le_max_left _ _).trans h3
  have hN2000 : 2000 ≤ N := (le_max_right _ _).trans h3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLpos' : 0 < L := by rw [hLdef]; exact hLpos
  have hQlog : Real.log (Wu04.Q δ N) = -a * L := by
    rw [Wu04.Q, Real.log_rpow hNpos, hLdef, ha]
    ring
  have hQlog_abs : |Real.log (Wu04.Q δ N)| = a * L := by
    rw [hQlog, abs_of_neg]
    · ring
    · have : 0 < a * L := mul_pos hapos hLpos'
      linarith
  have hli_nn : 0 ≤ Wu04.li (N : ℝ) := li_nonneg_m9x2c (by omega)
  have hCNpos : 0 < CN N := CN_pos N
  have habsTheta : |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))| =
      4 * Wu04.li (N : ℝ) * CN N / (a * L) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hli_nn]
    rw [abs_div, abs_of_pos hCNpos, hQlog_abs]
    field_simp
  have hli_le : Wu04.li (N : ℝ) ≤ 2 * ((N : ℝ) / L) := by
    have hxliN : xli ≤ (N : ℝ) := by
      have : (Nat.ceil xli : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNceil
      have hceil : xli ≤ (Nat.ceil xli : ℝ) := Nat.le_ceil xli
      linarith
    have h := hxli (N : ℝ) hxliN
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2] at h
    simpa [hLdef] using h
  have hCN_le : CN N ≤ K * L ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC := by
    have hodd' : oddFactor N ≤ K * L ^ (1 / 2 : ℝ) := by
      simpa [hLdef] using hNodd N hNoddle
    have hCN : CN N = oddFactor N * LeanLab.ChenExplicit.twinC := rfl
    rw [hCN]
    exact mul_le_mul_of_nonneg_right hodd' (le_of_lt LeanLab.ChenExplicit.twinC_pos)
  have hTheta_le : |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))| ≤
      8 * CN N * (N : ℝ) / (a * L ^ 2) := by
    rw [habsTheta]
    have hfac : 0 ≤ 4 * CN N / (a * L) :=
      div_nonneg (by positivity) (le_of_lt (mul_pos hapos hLpos'))
    calc 4 * Wu04.li (N : ℝ) * CN N / (a * L)
        = (4 * CN N / (a * L)) * Wu04.li (N : ℝ) := by ring
      _ ≤ (4 * CN N / (a * L)) * (2 * ((N : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left hli_le hfac
      _ = 8 * CN N * (N : ℝ) / (a * L ^ 2) := by
          field_simp [hLpos'.ne', hapos.ne']
          ring
  have hbig := hNbig N hNbigle
  have hcoef_le : 8 * C * K * LeanLab.ChenExplicit.twinC ≤
      (Real.log 2 / 2) * a * L ^ (1 / 2 : ℝ) := by
    have hfactor : 0 ≤ a * Real.log 2 / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbig hfactor
    have huL : u N = L ^ (1 / 2 : ℝ) := by
      dsimp [u]
    rw [huL] at hmul
    have hleft : (a * Real.log 2 / 2) * B =
        8 * C * K * LeanLab.ChenExplicit.twinC := by
      dsimp [B]
      field_simp [hapos.ne', hlog2pos.ne']
      ring
    have hright : (a * Real.log 2 / 2) * L ^ (1 / 2 : ℝ) =
        (Real.log 2 / 2) * a * L ^ (1 / 2 : ℝ) := by ring
    rw [hleft, hright] at hmul
    exact hmul
  have hcoef2 : 8 * C * K * LeanLab.ChenExplicit.twinC * L ^ (1 / 2 : ℝ) ≤
      (Real.log 2 / 2) * a * L := by
    have hsqrt_nonneg : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLpos'.le _
    calc 8 * C * K * LeanLab.ChenExplicit.twinC * L ^ (1 / 2 : ℝ)
        ≤ ((Real.log 2 / 2) * a * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef_le hsqrt_nonneg
      _ = (Real.log 2 / 2) * a * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
      _ = (Real.log 2 / 2) * a * L := by
          rw [← Real.rpow_add hLpos']
          norm_num
  refine (show C * |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))| ≤
      (Real.log 2 / 2) * (N : ℝ) / L from ?_).trans ?_
  · calc C * |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))|
        ≤ C * (8 * CN N * (N : ℝ) / (a * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hTheta_le hC
      _ ≤ C * (8 * (K * L ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC) *
            (N : ℝ) / (a * L ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ a * L ^ 2)
          apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (N : ℝ))
          exact mul_le_mul_of_nonneg_left hCN_le (by norm_num)
      _ ≤ (Real.log 2 / 2) * (N : ℝ) / L := by
          have hrew : C * (8 * (K * L ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC) *
              (N : ℝ) / (a * L ^ 2)) =
              (8 * C * K * LeanLab.ChenExplicit.twinC * L ^ (1 / 2 : ℝ)) *
                (N : ℝ) / (a * L ^ 2) := by ring
          rw [hrew]
          calc (8 * C * K * LeanLab.ChenExplicit.twinC * L ^ (1 / 2 : ℝ)) *
                (N : ℝ) / (a * L ^ 2)
              ≤ ((Real.log 2 / 2) * a * L) * (N : ℝ) / (a * L ^ 2) := by
                apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ a * L ^ 2)
                exact mul_le_mul_of_nonneg_right hcoef2 (by positivity : 0 ≤ (N : ℝ))
            _ = (Real.log 2 / 2) * (N : ℝ) / L := by
                field_simp [hapos.ne', hLpos'.ne']
  · have := hNpi N hNpile
    simpa [hLdef] using this

/-- LEAF: the large level regime estimate, for every `δ` with `1 / 2 ≤ δ` and every
`s` in `[1, 10]`: some threshold makes the negative error a lower candidate. This is
the part of the target statement restricted to `δ ≥ 1 / 2`. -/
theorem leaf_lower_cand_F6307_large_delta {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ : 1 / 2 ≤ δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  rcases lt_or_eq_of_le hδ with hδgt | hδeq
  · have hCnonneg : 0 ≤ |Wu04.normalized f s + -ε| := abs_nonneg _
    obtain ⟨N₁, hN₁⟩ := theta_abs_eventually_m9x2c δ hδgt
      |Wu04.normalized f s + -ε| hCnonneg
    refine ⟨max N₁ 2, ?_⟩
    intro N hNge hN2 _hEven i V Δ hU
    have hN₁le : N₁ ≤ N := (le_max_left _ _).trans hNge
    have hi : i = 0 := index_zero_large_m9x2c hδ hN2 hU
    subst hi
    have hV : V = Fin.elim0 := funext fun j => j.elim0
    have hPhi_eq : Wu04.Phi δ N 0 Fin.elim0 Δ s =
        Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) :=
      LeanLab.ChenDoubleSieve.Burst8P2.Phi_empty δ s N Δ
    have hTheta_eq : Wu04.Theta δ N 0 Fin.elim0 Δ =
        4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N)) :=
      LeanLab.ChenDoubleSieve.Burst8P2.Theta_empty δ N Δ
    have hQle1 : Wu04.Q δ N ≤ 1 := by
      unfold Wu04.Q
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
    have hQnonneg : 0 ≤ Wu04.Q δ N := by
      unfold Wu04.Q
      positivity
    have hsinv_nonneg : 0 ≤ 1 / s := by
      exact one_div_nonneg.mpr (by linarith [hs.1])
    have hy_le : Wu04.Q δ N ^ (1 / s) ≤ 2 := by
      have h1 : Wu04.Q δ N ^ (1 / s) ≤ 1 :=
        Real.rpow_le_one hQnonneg hQle1 hsinv_nonneg
      linarith
    have hS : Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) =
        Nat.primeCounting N := S_eq_primeCounting_m9x2c hy_le
    rw [hV, hPhi_eq, hTheta_eq, hS]
    have hleft_le_abs :
        (Wu04.normalized f s + -ε) *
          (4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))) ≤
          |Wu04.normalized f s + -ε| *
            |4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))| := by
      have h1 := le_abs_self ((Wu04.normalized f s + -ε) *
        (4 * Wu04.li (N : ℝ) * (CN N / Real.log (Wu04.Q δ N))))
      rw [abs_mul] at h1
      exact h1
    exact hleft_le_abs.trans (hN₁ N hN₁le hN2)
  · have hδhalf : δ = (1 / 2 : ℝ) := hδeq.symm
    refine ⟨0, ?_⟩
    intro N _hN0 hN2 _hEven i V Δ hU
    have hi : i = 0 := index_zero_large_m9x2c hδ hN2 hU
    subst hi
    have hV : V = Fin.elim0 := funext fun j => j.elim0
    have hPhi : 0 ≤ Wu04.Phi δ N 0 V Δ s := phi_nonneg_m9x2c δ N 0 V Δ s
    have hTheta : Wu04.Theta δ N 0 V Δ = 0 := by
      rw [hδhalf, hV, LeanLab.ChenDoubleSieve.Burst8P2.Theta_empty]
      have hQ : Wu04.Q (1 / 2 : ℝ) N = 1 := by
        unfold Wu04.Q
        norm_num
      rw [hQ, Real.log_one]
      simp
    rw [hTheta, mul_zero]
    exact hPhi

/-- LEAF: the small level regime estimate on the lower subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[1, 2]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_le_two {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  have hfs : f s = 0 := (hF.2.2.1 s (by linarith [hs.1]) hs.2).2
  have hnorm : Wu04.normalized f s = 0 := by
    unfold Wu04.normalized
    rw [hfs]
    simp
  refine ⟨0, ?_⟩
  intro N _ hN _hEven i V Δ hU
  rw [hnorm]
  have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := phi_nonneg_m9x2c δ N i V Δ s
  have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
    theta_nonneg_small_m9x2c hδ0 hδ hU hN
  have hcoef : (0 : ℝ) + -ε ≤ 0 := by linarith
  have hleft : ((0 : ℝ) + -ε) * Wu04.Theta δ N i V Δ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef hTheta
  linarith

/-- LEAF: the small level regime estimate on the middle subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[2, 5]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_mid {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (2 : ℝ) 5) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the small level regime estimate on the upper subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[5, 10]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_high {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (5 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- Assembly of `DecompF6307.leaf_lower_cand_F6307` from the four regime leaves, with
the target statement unchanged. -/
theorem leaf_lower_cand_F6307_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  by_cases hδhalf : 1 / 2 ≤ δ
  · exact leaf_lower_cand_F6307_large_delta hF δ hδhalf k hk s hs ε hε
  · have hδlt : δ < 1 / 2 := lt_of_not_ge hδhalf
    by_cases hs2 : s ≤ 2
    · exact leaf_lower_cand_F6307_small_delta_s_le_two hF δ hδ hδlt k hk s
        ⟨hs.1, hs2⟩ ε hε
    · have hs2' : 2 ≤ s := le_of_lt (lt_of_not_ge hs2)
      by_cases hs5 : s ≤ 5
      · exact leaf_lower_cand_F6307_small_delta_s_mid hF δ hδ hδlt k hk s
          ⟨hs2', hs5⟩ ε hε
      · have hs5' : 5 ≤ s := le_of_lt (lt_of_not_ge hs5)
        exact leaf_lower_cand_F6307_small_delta_s_high hF δ hδ hδlt k hk s
          ⟨hs5', hs.2⟩ ε hε

end LeanLab.ChenDoubleSieve.DecompF6307
