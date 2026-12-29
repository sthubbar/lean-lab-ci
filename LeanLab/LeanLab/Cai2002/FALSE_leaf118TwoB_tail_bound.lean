import LeanLab.Cai2002.SPLIT_leaf118TwoB_buchstab_sum
open Finset Real

noncomputable section
namespace LeanLab.Cai2002

private lemma log_two_lower_k7q2 : (693/1000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 3
  have hval : (∑ i ∈ range 3, (1/3 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
      (1/3 : ℝ) + (1/3 : ℝ)^3 / 3 + (1/3 : ℝ)^5 / 5 := by
    simp [sum_range_succ]
    norm_num
  have hlog : Real.log ((1 + (1/3 : ℝ)) / (1 - (1/3 : ℝ))) = Real.log 2 := by
    congr 1; norm_num
  rw [hlog] at h
  rw [hval] at h
  have h' : 2 * ((1/3 : ℝ) + (1/3 : ℝ)^3 / 3 + (1/3 : ℝ)^5 / 5) ≤ Real.log 2 := by
    linarith
  linarith

private lemma log_five_quarters_lower_k7q2 : (2/9 : ℝ) ≤ Real.log (5/4) := by
  have h := Real.le_log_one_add_of_nonneg (x := (1/4 : ℝ)) (by norm_num)
  have heq : (1 : ℝ) + 1/4 = 5/4 := by norm_num
  rw [heq] at h
  have h2 : 2 * (1/4 : ℝ) / ((1/4 : ℝ) + 2) = 2/9 := by norm_num
  linarith

private lemma log_fifty_lower_k7q2 : (39094/10000 : ℝ) ≤ Real.log 50 := by
  have h50 : Real.log 50 = 5 * Real.log 2 + 2 * Real.log (5/4) := by
    have h2 : Real.log (2^5) = 5 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have h54 : Real.log ((5/4 : ℝ)^2) = 2 * Real.log (5/4) := by
      rw [Real.log_pow]
      norm_num
    have hprod : (2:ℝ)^5 * (5/4)^2 = 50 := by norm_num
    calc Real.log 50 = Real.log ((2:ℝ)^5 * (5/4)^2) := by rw [hprod]
      _ = Real.log ((2:ℝ)^5) + Real.log ((5/4)^2) := by
        rw [Real.log_mul (by positivity) (by positivity)]
      _ = 5 * Real.log 2 + 2 * Real.log (5/4) := by rw [h2, h54]
  have hl2 := log_two_lower_k7q2
  have hl54 := log_five_quarters_lower_k7q2
  rw [h50]
  linarith

private lemma harmonic_fifty_lt_k7q2 : (↑(harmonic 50) : ℝ) < 44993/10000 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma gamma_lt_59_100_k7q2 : Real.eulerMascheroniConstant < (59/100 : ℝ) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 50
  have hseq : Real.eulerMascheroniSeq' 50 = (↑(harmonic 50) : ℝ) - Real.log 50 := by
    simp [Real.eulerMascheroniSeq']
  rw [hseq] at h
  have hh := harmonic_fifty_lt_k7q2
  have hl := log_fifty_lower_k7q2
  linarith

private lemma exp_gamma_lt_k7q2 : Real.exp Real.eulerMascheroniConstant < (184/100 : ℝ) := by
  have hg := gamma_lt_59_100_k7q2
  have hmono : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (59/100 : ℝ) :=
    Real.exp_le_exp.mpr hg.le
  have hpad := Real.exp_le_two_add_div_two_sub (x := (59/100 : ℝ)) (by norm_num) (by norm_num)
  have hval : (2 + (59/100 : ℝ)) / (2 - (59/100 : ℝ)) = 259/141 := by norm_num
  rw [hval] at hpad
  have : (259/141 : ℝ) < 184/100 := by norm_num
  linarith


private lemma sum_range_mul_pow_identity_k7q2 (r : ℝ) (n : ℕ) :
    (1 - r)^2 * (∑ k ∈ range n, (k : ℝ) * r^k) =
      r - (n : ℝ) * r^n + ((n : ℝ) - 1) * r^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hpow : r^(n+2) = r^(n+1) * r := by ring
    rw [hpow]
    push_cast
    ring

private lemma geom_sum_range_eq_k7q2 (r : ℝ) (n : ℕ) :
    (∑ k ∈ range n, r^k) * (r - 1) = r^n - 1 := by
  exact geom_sum_mul r n

private lemma pair_sum_powersetCard_two_k7q2 (s : Finset ℕ) (h : ℕ → ℝ) :
    (∑ T ∈ s.powersetCard 2, ∏ p ∈ T, h p) =
      ((∑ p ∈ s, h p)^2 - ∑ p ∈ s, (h p)^2) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp)]
    simp
  | insert a s ha ih =>
    have hpc : (insert a s).powersetCard 2 =
        s.powersetCard 2 ∪ (s.powersetCard 1).image (insert a) := by
      simpa using Finset.powersetCard_succ_insert (x := a) (s := s) ha 1
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, hU, hUT⟩
      have hTU : T ⊆ s := (Finset.mem_powersetCard.mp hT).1
      have haT : a ∈ T := by rw [← hUT]; exact Finset.mem_insert_self a U
      exact ha (hTU haT)
    have hpc1 : s.powersetCard 1 = s.image (fun p => ({p} : Finset ℕ)) := by
      ext U
      simp only [Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨hU, hc⟩
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
        exact ⟨p, hU (by rw [hp]; simp), hp.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.card_singleton p⟩
    have hinj1 : ∀ x ∈ s, ∀ y ∈ s, (insert a ({x} : Finset ℕ)) = insert a {y} → x = y := by
      intro x hx y hy hxy
      have hxnot : a ∉ ({x} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        intro h; exact ha (h ▸ hx)
      have hynot : a ∉ ({y} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        intro h; exact ha (h ▸ hy)
      have := congrArg (fun W : Finset ℕ => W.erase a) hxy
      simpa [hxnot, hynot] using this
    have h1 : (∑ U ∈ s.powersetCard 1, ∏ p ∈ insert a U, h p) =
        h a * ∑ p ∈ s, h p := by
      rw [hpc1, Finset.sum_image (by
        intro x hx y hy hxy
        simpa using hxy)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hap : a ∉ ({p} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        intro h; exact ha (h ▸ hp)
      rw [Finset.prod_insert hap]
      simp
    have hinj2 : ∀ U ∈ s.powersetCard 1, ∀ V ∈ s.powersetCard 1,
        (insert a U) = insert a V → U = V := by
      intro U hU V hV hUV
      have haU : a ∉ U := fun hm => ha ((Finset.mem_powersetCard.mp hU).1 hm)
      have haV : a ∉ V := fun hm => ha ((Finset.mem_powersetCard.mp hV).1 hm)
      apply Finset.ext
      intro x
      have hmem : x ∈ insert a U ↔ x ∈ insert a V := by rw [hUV]
      simp only [Finset.mem_insert] at hmem
      by_cases hx : x = a
      · subst hx
        simp [haU, haV] at hmem ⊢
      · simpa [hx] using hmem
    rw [hpc, Finset.sum_union hdisj, Finset.sum_image hinj2, h1, ih]
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    ring


private lemma eventually_log_le_rpow_k7q2 {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ D : ℝ in Filter.atTop, Real.log D ≤ c * D ^ δ := by
  have h := (isLittleO_log_rpow_atTop hδ).bound hc
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with D hD hD1
  have hrpowpos : 0 < D ^ δ := Real.rpow_pos_of_pos (by linarith) _
  have hlogpos : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  simpa [Real.norm_eq_abs, abs_of_nonneg hlogpos, abs_of_pos hrpowpos] using hD

private lemma eventually_primes_interval_card_k7q2 {u1 u2 : ℝ} (h1 : 0 < u1) (h12 : u1 < u2) :
    ∀ᶠ D : ℝ in Filter.atTop,
      50 ≤ #((Nat.primesLE ⌊D ^ u2⌋₊).filter (fun p : ℕ => (D ^ u1 : ℝ) ≤ (p : ℝ))) := by
  have hδ : 0 < u2 - u1 := by linarith
  have hu2pos : 0 < u2 := by linarith
  have hlog := eventually_log_le_rpow_k7q2 (δ := u2 - u1) hδ (c := 1 / (6 * u2)) (by positivity)
  have hx1top : ∀ᶠ D : ℝ in Filter.atTop, Real.exp 1 + 100 ≤ D ^ u1 :=
    (tendsto_rpow_atTop h1).eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hlog, hx1top, Filter.eventually_gt_atTop (1 : ℝ)] with D hlogD hx1 hD1
  set x1 : ℝ := D ^ u1 with hx1def
  set x2 : ℝ := D ^ u2 with hx2def
  have hDpos : 0 < D := by linarith
  have hx1pos : 0 < x1 := Real.rpow_pos_of_pos hDpos _
  have hx2pos : 0 < x2 := Real.rpow_pos_of_pos hDpos _
  have hx1ge : (100 : ℝ) ≤ x1 := by
    have hE : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
    linarith
  have hx1le_x2 : x1 ≤ x2 := by
    have : D ^ u1 ≤ D ^ u2 := Real.rpow_le_rpow_of_exponent_le hD1.le h12.le
    simpa [x1, x2] using this
  have hx2ge : (100 : ℝ) ≤ x2 := le_trans hx1ge hx1le_x2
  have hx2gt1 : 1 < x2 := by linarith
  have hlogDpos : 0 < Real.log D := Real.log_pos hD1
  have hlogx2_eq : Real.log x2 = u2 * Real.log D := by
    rw [hx2def, Real.log_rpow hDpos]
  have hlogx2_gt1 : (1 : ℝ) < Real.log x2 := by
    have hx1exp : Real.exp 1 < x1 := by linarith
    have h1lt : Real.log (Real.exp 1) < Real.log x1 :=
      Real.log_lt_log (Real.exp_pos 1) hx1exp
    have hle : Real.log x1 ≤ Real.log x2 := Real.log_le_log hx1pos hx1le_x2
    rw [Real.log_exp] at h1lt
    linarith
  have hx2_split : x2 = x1 * D ^ (u2 - u1) := by
    rw [hx1def, hx2def, ← Real.rpow_add hDpos]
    congr 1
    ring
  have hDpow_ge : 6 * u2 * Real.log D ≤ D ^ (u2 - u1) := by
    have h6 : (0:ℝ) < 6 * u2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hlogD (le_of_lt h6)
    have hsimp : 6 * u2 * (1 / (6 * u2) * D ^ (u2 - u1)) = D ^ (u2 - u1) := by
      field_simp
    rw [hsimp] at hm
    exact hm
  have hx2_ge : (69 / 200 : ℝ) * x2 ≥ (153 / 100 : ℝ) * x1 * Real.log x2 := by
    have hposx1 : 0 ≤ x1 := hx1pos.le
    have hu2logD_nn : 0 ≤ u2 * Real.log D := mul_nonneg hu2pos.le hlogDpos.le
    calc (69 / 200 : ℝ) * x2 = (69 / 200 : ℝ) * (x1 * D ^ (u2 - u1)) := by rw [hx2_split]
      _ ≥ (69 / 200 : ℝ) * (x1 * (6 * u2 * Real.log D)) := by
        gcongr
      _ = (207 / 100 : ℝ) * x1 * (u2 * Real.log D) := by ring
      _ ≥ (153 / 100 : ℝ) * x1 * (u2 * Real.log D) := by
        have hnn : 0 ≤ x1 * (u2 * Real.log D) := mul_nonneg hposx1 hu2logD_nn
        nlinarith
      _ = (153 / 100 : ℝ) * x1 * Real.log x2 := by rw [hlogx2_eq]
  have hlogx2_le_log2 : Real.log (x2 + 2) ≤ Real.log x2 + Real.log 2 := by
    have hle : x2 + 2 ≤ x2 * 2 := by linarith
    have h := Real.log_le_log (by positivity : 0 < x2 + 2) hle
    have hmul : Real.log (x2 * 2) = Real.log x2 + Real.log 2 :=
      Real.log_mul (ne_of_gt hx2pos) (by norm_num)
    linarith
  have hlogtwo_lower := log_two_lower_k7q2
  have hlogtwo_upper : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    norm_num at this
    exact this
  have hpi := Chebyshev.pi_ge' (x := x2) hx2gt1
  have hcore : ((x2 - 1) * Real.log 2 - Real.log (x2 + 2)) ≥
      (x1 + 53) * Real.log x2 := by
    have hx2half : x2 / 2 ≤ x2 - 2 := by linarith
    have hlog2pos : (0:ℝ) < Real.log 2 := by linarith
    have hstepA : (x2 - 1) * Real.log 2 - Real.log (x2 + 2) ≥
        (x2 - 2) * Real.log 2 - Real.log x2 := by linarith
    have hstepB : (x2 - 2) * Real.log 2 ≥ x2 / 2 * Real.log 2 := by
      exact mul_le_mul_of_nonneg_right hx2half hlog2pos.le
    have hstepC : x2 / 2 * Real.log 2 ≥ (69 / 200 : ℝ) * x2 := by
      have : Real.log 2 ≥ (69 / 200 : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left this hx2pos.le
      -- hstepC orientation: log2*x2/2 ≥69/200*x2
      nlinarith [hx2pos, hlogtwo_lower]
    have h53 : (x1 + 53) * Real.log x2 ≤ (153 / 100 : ℝ) * x1 * Real.log x2 := by
      have hcoeff : x1 + 53 ≤ (153 / 100 : ℝ) * x1 := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt (by linarith : 0 < Real.log x2))
    have hlogx2_nonneg : 0 ≤ Real.log x2 := by linarith
    have hfin : (153 / 100 : ℝ) * x1 * Real.log x2 ≤ (69 / 200 : ℝ) * x2 := hx2_ge
    nlinarith
  have hpi_ge_real : (x1 + 53 : ℝ) ≤ (⌊x2⌋₊.primeCounting : ℝ) := by
    have hlogpos : 0 < Real.log x2 := by linarith
    have hle : ((x1 + 53) * Real.log x2) / Real.log x2 ≤
        ((x2 - 1) * Real.log 2 - Real.log (x2 + 2)) / Real.log x2 :=
      div_le_div_of_nonneg_right hcore hlogpos.le
    have hcancel : (x1 + 53) * Real.log x2 / Real.log x2 = x1 + 53 :=
      mul_div_cancel_right₀ _ (ne_of_gt hlogpos)
    have hpi' : ((x2 - 1) * Real.log 2 - Real.log (x2 + 2)) / Real.log x2 ≤
        (⌊x2⌋₊.primeCounting : ℝ) := by
      simpa using hpi
    linarith
  have hpi_nat : ⌊x1⌋₊ + 51 ≤ ⌊x2⌋₊.primeCounting := by
    have hfloorx1 : (⌊x1⌋₊ : ℝ) ≤ x1 := Nat.floor_le (le_of_lt hx1pos)
    have hreal : ((⌊x1⌋₊ : ℝ) + 51) ≤ (⌊x2⌋₊.primeCounting : ℝ) := by
      have hdrop : (⌊x1⌋₊ : ℝ) + 51 ≤ x1 + 53 := by linarith
      linarith
    exact_mod_cast hreal
  set t : Finset ℕ := Nat.primesLE ⌊x2⌋₊ with ht
  set bad : Finset ℕ := t.filter (fun p : ℕ => ¬ (D ^ u1 : ℝ) ≤ (p : ℝ)) with hbad
  set good : Finset ℕ := t.filter (fun p : ℕ => (D ^ u1 : ℝ) ≤ (p : ℝ)) with hgood
  have hcardt : #t = ⌊x2⌋₊.primeCounting := by
    simp [t, Nat.primesLE_card_eq_primeCounting]
  have hbad_sub : bad ⊆ Finset.range (⌊x1⌋₊ + 1) := by
    intro p hp
    rw [hbad] at hp
    have hpnot : ¬ (D ^ u1 : ℝ) ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hplt : (p : ℝ) < x1 := lt_of_not_ge hpnot
    have hple : p ≤ ⌊x1⌋₊ := Nat.le_floor (le_of_lt hplt)
    simp [hple]
  have hbad_card_le : #bad ≤ ⌊x1⌋₊ + 1 := by
    calc #bad ≤ #(Finset.range (⌊x1⌋₊ + 1)) := Finset.card_le_card hbad_sub
      _ = ⌊x1⌋₊ + 1 := Finset.card_range _
  have hdiff_sub : t \ bad ⊆ good := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rw [hgood, Finset.mem_filter]
    refine ⟨hp.1, ?_⟩
    by_contra hnot
    exact hp.2 (by
      rw [hbad, Finset.mem_filter]
      exact ⟨hp.1, hnot⟩)
  have hgood_card : #t - #bad ≤ #good := by
    have h := Finset.le_card_sdiff (bad) (t)
    exact le_trans h (Finset.card_le_card hdiff_sub)
  have hgoal : 50 ≤ #good := by
    have h1' : 50 ≤ #t - #bad := by
      rw [hcardt]
      omega
    omega
  simpa [hgood, hx1def, hx2def] using hgoal


private lemma Rtot_lt_k7q2 :
    (((73:ℝ)/72)^50 * ((124:ℝ)/123)^50) < 5000/1671 := by
  norm_num

private lemma Ra_lt_k7q2 :
    ((124:ℝ)/123)^50 < 5000/3321 := by
  norm_num

private lemma Rtot_gt_zero_k7q2 :
    (0:ℝ) < ((73:ℝ)/72)^50 * ((124:ℝ)/123)^50 := by positivity

private lemma Ra_gt_zero_k7q2 :
    (0:ℝ) < ((124:ℝ)/123)^50 := by positivity

private lemma exists_B_A_eventually_k7q2 :
    ∀ᶠ D : ℝ in Filter.atTop,
      ∃ B A : Finset ℕ,
        #B = 50 ∧ #A = 50 ∧
        (∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ D ^ ((1671:ℝ)/10000)) ∧
        (∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ D ^ ((3321:ℝ)/10000)) := by
  have hB := eventually_primes_interval_card_k7q2 (u1 := (167:ℝ)/1000)
    (u2 := (1671:ℝ)/10000) (by norm_num) (by norm_num)
  have hA := eventually_primes_interval_card_k7q2 (u1 := (83:ℝ)/250)
    (u2 := (3321:ℝ)/10000) (by norm_num) (by norm_num)
  filter_upwards [hB, hA, Filter.eventually_gt_atTop (0 : ℝ)] with D hBc hAc hDpos
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (by simpa using hBc : 50 ≤ #((Nat.primesLE ⌊D ^ ((1671:ℝ)/10000)⌋₊).filter (fun p : ℕ => (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ))))
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (by simpa using hAc : 50 ≤ #((Nat.primesLE ⌊D ^ ((3321:ℝ)/10000)⌋₊).filter (fun p : ℕ => (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ))))
  refine ⟨B, A, hBcard, hAcard, ?_, ?_⟩
  · intro p hp
    have hmem := hBsub hp
    rw [Finset.mem_filter] at hmem
    have hple : p ≤ ⌊D ^ ((1671:ℝ)/10000)⌋₊ := (Nat.mem_primesLE.mp hmem.1).1
    have hple_real : (p : ℝ) ≤ D ^ ((1671:ℝ)/10000) := by
      have h1 : (p : ℝ) ≤ (⌊D ^ ((1671:ℝ)/10000)⌋₊ : ℝ) := by exact_mod_cast hple
      have h2 : (⌊D ^ ((1671:ℝ)/10000)⌋₊ : ℝ) ≤ D ^ ((1671:ℝ)/10000) := Nat.floor_le (Real.rpow_nonneg hDpos.le _)
      linarith
    exact ⟨(Nat.mem_primesLE.mp hmem.1).2, hmem.2, hple_real⟩
  · intro p hp
    have hmem := hAsub hp
    rw [Finset.mem_filter] at hmem
    have hple : p ≤ ⌊D ^ ((3321:ℝ)/10000)⌋₊ := (Nat.mem_primesLE.mp hmem.1).1
    have hple_real : (p : ℝ) ≤ D ^ ((3321:ℝ)/10000) := by
      have h1 : (p : ℝ) ≤ (⌊D ^ ((3321:ℝ)/10000)⌋₊ : ℝ) := by exact_mod_cast hple
      have h2 : (⌊D ^ ((3321:ℝ)/10000)⌋₊ : ℝ) ≤ D ^ ((3321:ℝ)/10000) := Nat.floor_le (Real.rpow_nonneg hDpos.le _)
      linarith
    exact ⟨(Nat.mem_primesLE.mp hmem.1).2, hmem.2, hple_real⟩


private lemma orderEmb_filter_lt_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k) (i : Fin k) :
    s.filter (fun p => p < s.orderEmbOfFin h i) =
      (Finset.univ.filter (fun j : Fin k => j < i)).map (s.orderEmbOfFin h).toEmbedding := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hplt⟩ := hp
    have hpr : p ∈ Set.range (s.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hpS
    rcases hpr with ⟨j, rfl⟩
    rw [Finset.mem_map]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (s.orderEmbOfFin h).lt_iff_lt.mp hplt
  · intro hp
    rw [Finset.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.orderEmbOfFin_mem s h j, ?_⟩
    exact (s.orderEmbOfFin h).lt_iff_lt.mpr hj.2

private lemma orderEmb_filter_gt_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k) (i : Fin k) :
    s.filter (fun p => s.orderEmbOfFin h i < p) =
      (Finset.univ.filter (fun j : Fin k => i < j)).map (s.orderEmbOfFin h).toEmbedding := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hplt⟩ := hp
    have hpr : p ∈ Set.range (s.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hpS
    rcases hpr with ⟨j, rfl⟩
    rw [Finset.mem_map]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (s.orderEmbOfFin h).lt_iff_lt.mp hplt
  · intro hp
    rw [Finset.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.orderEmbOfFin_mem s h j, ?_⟩
    exact (s.orderEmbOfFin h).lt_iff_lt.mpr hj.2

private lemma orderEmb_filter_lt_card_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k) (i : Fin k) :
    #(s.filter (fun p => p < s.orderEmbOfFin h i)) = i.val := by
  rw [orderEmb_filter_lt_k7q2 h i, Finset.card_map]
  have hcard : (univ.filter (fun j : Fin k => j < i)) = Finset.Iio i := by
    ext j; simp
  rw [hcard]
  exact Fin.card_Iio i

private lemma orderEmb_filter_gt_card_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k) (i : Fin k) :
    #(s.filter (fun p => s.orderEmbOfFin h i < p)) = (k - 1) - i.val := by
  rw [orderEmb_filter_gt_k7q2 h i, Finset.card_map]
  have hcard : (univ.filter (fun j : Fin k => i < j)) = Finset.Ioi i := by
    ext j; simp
  rw [hcard]
  exact Fin.card_Ioi i

private lemma sum_over_set_eq_fin_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k)
    (f : ℕ → ℝ) :
    (∑ p ∈ s, f p) = ∑ i : Fin k, f (s.orderEmbOfFin h i) := by
  have hm := Finset.map_orderEmbOfFin_univ s h
  calc (∑ p ∈ s, f p) =
      ∑ p ∈ Finset.map (s.orderEmbOfFin h).toEmbedding (Finset.univ : Finset (Fin k)), f p := by rw [hm]
    _ = ∑ i : Fin k, f (s.orderEmbOfFin h i) := by rw [Finset.sum_map]; simp

private lemma prod_over_set_eq_fin_k7q2 {s : Finset ℕ} {k : ℕ} (h : #s = k)
    (f : ℕ → ℝ) :
    (∏ p ∈ s, f p) = ∏ i : Fin k, f (s.orderEmbOfFin h i) := by
  have hm := Finset.map_orderEmbOfFin_univ s h
  calc (∏ p ∈ s, f p) =
      ∏ p ∈ Finset.map (s.orderEmbOfFin h).toEmbedding (Finset.univ : Finset (Fin k)), f p := by rw [hm]
    _ = ∏ i : Fin k, f (s.orderEmbOfFin h i) := by rw [Finset.prod_map]; simp


private lemma rpow_one_third_cube_k7q2 {D : ℝ} (hD : 0 < D) :
    (D ^ ((1:ℝ)/3)) ^ 3 = D := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
  norm_num

private lemma rosser_pair_k7q2 {D : ℝ} (hD : 0 < D) {u v : ℕ}
    (hu : (u : ℝ) < D ^ ((1:ℝ)/3)) (hv : (v : ℝ) < D ^ ((1:ℝ)/3)) :
    rosserUpper118TwoI D ({u, v} : Finset ℕ) := by
  classical
  have hcube : ∀ x : ℕ, (x : ℝ) < D ^ ((1:ℝ)/3) → (x : ℝ)^3 < D := by
    intro x hx
    have hxnn : (0:ℝ) ≤ (x:ℝ) := Nat.cast_nonneg x
    have hp := pow_lt_pow_left₀ hx hxnn (by norm_num : (3:ℕ) ≠ 0)
    rw [rpow_one_third_cube_k7q2 hD] at hp
    exact hp
  intro q hq hodd
  have hTcard : #({u, v} : Finset ℕ) ≤ 2 := by
    rcases eq_or_ne u v with huv | huv
    · subst v; simp
    · rw [Finset.card_pair huv]
  have hqmemfilt : q ∈ ({u, v} : Finset ℕ).filter (fun p => q ≤ p) :=
    Finset.mem_filter.mpr ⟨hq, le_rfl⟩
  have hcardpos : 0 < #(({u, v} : Finset ℕ).filter (fun p => q ≤ p)) :=
    Finset.card_pos.mpr ⟨q, hqmemfilt⟩
  have hcardle : #(({u, v} : Finset ℕ).filter (fun p => q ≤ p)) ≤ 2 :=
    le_trans (Finset.card_filter_le _ _) hTcard
  have hcard1 : #(({u, v} : Finset ℕ).filter (fun p => q ≤ p)) = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hempty : ({u, v} : Finset ℕ).filter (fun p => q < p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hlt
    have hp2 : p ∈ ({u, v} : Finset ℕ).filter (fun p => q ≤ p) :=
      Finset.mem_filter.mpr ⟨hp, le_of_lt hlt⟩
    have hne : p ≠ q := ne_of_gt hlt
    have hpair_sub : ({q, p} : Finset ℕ) ⊆ ({u, v} : Finset ℕ).filter (fun p => q ≤ p) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hqmemfilt
      · exact hp2
    have hpair_card : #({q, p} : Finset ℕ) = 2 := Finset.card_pair hne.symm
    have hge2 : 2 ≤ #(({u, v} : Finset ℕ).filter (fun p => q ≤ p)) := by
      rw [← hpair_card]
      exact Finset.card_le_card hpair_sub
    omega
  rw [hempty]
  simp only [Finset.prod_empty, Nat.cast_one, one_mul]
  have hqu : q = u ∨ q = v := by simpa using hq
  rcases hqu with hqu | hqv
  · rw [hqu]; exact hcube u hu
  · rw [hqv]; exact hcube v hv


private lemma triple_ge_D_k7q2 {D : ℝ} (hD : 1 < D)
    {B A : Finset ℕ}
    (hBmin : ∀ p ∈ B, D ^ ((167:ℝ)/1000) ≤ (p : ℝ))
    (hAmin : ∀ p ∈ A, D ^ ((83:ℝ)/250) ≤ (p : ℝ))
    {q u v : ℕ} (hq : q ∈ B ∪ A) (hu : u ∈ B ∪ A) (hv : v ∈ B ∪ A)
    (hAt : q ∈ A ∨ u ∈ A ∨ v ∈ A) :
    D ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 := by
  have hDpos : 0 < D := by linarith
  set lB : ℝ := D ^ ((167:ℝ)/1000) with hlB
  set lA : ℝ := D ^ ((83:ℝ)/250) with hlA
  have hlBpos : 0 < lB := Real.rpow_pos_of_pos hDpos _
  have hlApos : 0 < lA := Real.rpow_pos_of_pos hDpos _
  have hlAB : lB ≤ lA := by
    rw [hlB, hlA]
    exact Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)
  have hmem_min : ∀ p ∈ B ∪ A, lB ≤ (p : ℝ) := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · exact hBmin p hpB
    · exact le_trans hlAB (hAmin p hpA)
  have hq_ge : lB ≤ (q : ℝ) := hmem_min q hq
  have hu_ge : lB ≤ (u : ℝ) := hmem_min u hu
  have hv_ge : lB ≤ (v : ℝ) := hmem_min v hv
  have hlprodeq : lA * lB^4 = D := by
    have hlB4 : lB^4 = D ^ ((167:ℝ)/250) := by
      rw [hlB, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
      congr 1; norm_num
    rw [hlB4, hlA, ← Real.rpow_add hDpos]
    norm_num
  have hprod_ge : lA * lB^4 ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 := by
    have hBnonneg : 0 ≤ lB := le_of_lt hlBpos
    rcases hAt with hqA | huA | hvA
    · have hqA_ge : lA ≤ (q : ℝ) := hAmin q hqA
      have hq3 : lA * lB^2 ≤ (q : ℝ)^3 := by
        have hsq : lB^2 ≤ (q : ℝ)^2 := pow_le_pow_left₀ hBnonneg hq_ge 2
        have hqq : (q : ℝ)^3 = (q : ℝ) * (q : ℝ)^2 := by ring
        rw [hqq]
        calc lA * lB^2 ≤ lA * (q : ℝ)^2 := by gcongr
          _ ≤ (q : ℝ) * (q : ℝ)^2 := by
            have hq2nn : 0 ≤ (q : ℝ)^2 := sq_nonneg _
            exact mul_le_mul_of_nonneg_right hqA_ge hq2nn
      have huv : lB * lB ≤ (u : ℝ) * (v : ℝ) := by
        calc lB * lB ≤ lB * (v : ℝ) := by gcongr
          _ ≤ (u : ℝ) * (v : ℝ) := by
            have hvnn : 0 ≤ (v:ℝ) := le_trans hBnonneg hv_ge
            exact mul_le_mul_of_nonneg_right hu_ge hvnn
      calc lA * lB^4 = (lB * lB) * (lA * lB^2) := by ring
        _ ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 := by
          have h1nn : 0 ≤ lB * lB := mul_nonneg hBnonneg hBnonneg
          have h2nn : 0 ≤ lA * lB^2 := mul_nonneg (le_of_lt hlApos) (pow_nonneg hBnonneg 2)
          exact mul_le_mul huv hq3 h2nn (mul_nonneg (le_trans hBnonneg hu_ge) (le_trans hBnonneg hv_ge))
    · have huA_ge : lA ≤ (u : ℝ) := hAmin u huA
      have hq3 : lB^3 ≤ (q : ℝ)^3 := pow_le_pow_left₀ hBnonneg hq_ge 3
      have huv : lA * lB ≤ (u : ℝ) * (v : ℝ) := by
        calc lA * lB ≤ lA * (v : ℝ) := by
              have hvnn : 0 ≤ (v:ℝ) := le_trans hBnonneg hv_ge
              gcongr
          _ ≤ (u : ℝ) * (v : ℝ) := by
              have hvnn : 0 ≤ (v:ℝ) := le_trans hBnonneg hv_ge
              exact mul_le_mul_of_nonneg_right huA_ge hvnn
      calc lA * lB^4 = (lA * lB) * lB^3 := by ring
        _ ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 := by
          have hq3nn : 0 ≤ lB^3 := pow_nonneg hBnonneg 3
          have huvnn : 0 ≤ (u:ℝ)*(v:ℝ) := mul_nonneg (le_trans hBnonneg hu_ge) (le_trans hBnonneg hv_ge)
          exact mul_le_mul huv hq3 hq3nn huvnn
    · have hvA_ge : lA ≤ (v : ℝ) := hAmin v hvA
      have hq3 : lB^3 ≤ (q : ℝ)^3 := pow_le_pow_left₀ hBnonneg hq_ge 3
      have huv : lB * lA ≤ (u : ℝ) * (v : ℝ) := by
        calc lB * lA ≤ (u : ℝ) * lA := by
              have hAnn : 0 ≤ lA := le_of_lt hlApos
              gcongr
          _ ≤ (u : ℝ) * (v : ℝ) := by
              have hunn : 0 ≤ (u:ℝ) := le_trans hBnonneg hu_ge
              exact mul_le_mul_of_nonneg_left hvA_ge hunn
      have hcomm : lA * lB^4 = (lB * lA) * lB^3 := by ring
      rw [hcomm]
      have hq3nn : 0 ≤ lB^3 := pow_nonneg hBnonneg 3
      have huvnn : 0 ≤ (u:ℝ)*(v:ℝ) := mul_nonneg (le_trans hBnonneg hu_ge) (le_trans hBnonneg hv_ge)
      exact mul_le_mul huv hq3 hq3nn huvnn
  linarith [hlprodeq, hprod_ge]


open Classical in
private lemma inner_B_lower_k7q2 {D : ℝ} (hD : 1 < D)
    {B A : Finset ℕ} (hBcard : #B = 50) (hAcard : #A = 50)
    (hB : ∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((1671:ℝ)/10000))
    (hA : ∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((3321:ℝ)/10000))
    (hBAorder : ∀ b ∈ B, ∀ a ∈ A, b < a)
    (g : ℕ → ℝ) (hgB : ∀ p ∈ B, g p = 1/73) (hgA : ∀ p ∈ A, g p = 1/124)
    (q : ℕ) (hq : q ∈ B) :
    (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)
      ≥ (50 * 49 / 2 : ℝ) * (1/124)^2 +
        (50 : ℝ) * (#(B.filter (fun p => q < p)) : ℝ) * (1/124) * (1/73) := by
  classical
  have hDpos : 0 < D := by linarith
  set PP : Finset ℕ := B ∪ A with hPP
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have : p < p := hBAorder p hpB p hpA
    exact lt_irrefl p this
  set sB : Finset ℕ := B.filter (fun p => q < p) with hsB
  have hsBsubB : sB ⊆ B := Finset.filter_subset _ _
  have hdisjAsB : Disjoint A sB := by
    rw [Finset.disjoint_left]
    intro p hpA hpSB
    have hpB : p ∈ B := hsBsubB hpSB
    have : p < p := hBAorder p hpB p hpA
    exact lt_irrefl p this
  set U : Finset ℕ := A ∪ sB with hU
  have hUeq : PP.filter (fun p => q < p) = U := by
    rw [hPP, Finset.filter_union]
    have hAfilt : A.filter (fun p => q < p) = A := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact hBAorder q hq p hp
    rw [hAfilt]
    ext p
    simp only [hU, Finset.mem_union]
    constructor
    · rintro (hpB | hpA)
      · exact Or.inr hpB
      · exact Or.inl hpA
    · rintro (hpA | hpB)
      · exact Or.inr hpA
      · exact Or.inl hpB
  have hUsubPP : U ⊆ PP := by
    intro p hp
    rw [hU] at hp
    rw [hPP]
    rw [Finset.mem_union] at hp ⊢
    rcases hp with hpA | hpSB
    · exact Or.inr hpA
    · exact Or.inl (hsBsubB hpSB)
  have hPPbound : ∀ p ∈ PP, (p : ℝ) < D ^ ((1:ℝ)/3) := by
    intro p hp
    rw [hPP, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · have hle : (p : ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
      have hlt : D ^ ((1671:ℝ)/10000) < D ^ ((1:ℝ)/3) :=
        Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
      linarith
    · have hle : (p : ℝ) ≤ D ^ ((3321:ℝ)/10000) := (hA p hpA).2.2
      have hlt : D ^ ((3321:ℝ)/10000) < D ^ ((1:ℝ)/3) :=
        Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
      linarith
  have hPPnonneg : ∀ p ∈ PP, 0 ≤ g p := by
    intro p hp
    rw [hPP, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · rw [hgB p hpB]; norm_num
    · rw [hgA p hpA]; norm_num
  set Ftarget : Finset (Finset ℕ) :=
    (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅) with hFt
  set Ssub : Finset (Finset ℕ) := U.powersetCard 2 \ sB.powersetCard 2 with hSs
  have hSsub_subset : Ssub ⊆ Ftarget := by
    intro T hT
    rw [hSs, Finset.mem_sdiff] at hT
    obtain ⟨hTpc, hTnot⟩ := hT
    obtain ⟨hTsubU, hTcard⟩ := Finset.mem_powersetCard.mp hTpc
    have hTsubPP : T ⊆ PP := fun p hp => hUsubPP (hTsubU hp)
    rw [hFt, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · rw [hUeq]; exact hTsubU
    · obtain ⟨u, v, huv, hTuv⟩ := Finset.card_eq_two.mp hTcard
      have huT : u ∈ T := by rw [hTuv]; simp
      have hvT : v ∈ T := by rw [hTuv]; simp
      have huPP : u ∈ PP := hTsubPP huT
      have hvPP : v ∈ PP := hTsubPP hvT
      have hu_lt : (u : ℝ) < D ^ ((1:ℝ)/3) := hPPbound u huPP
      have hv_lt : (v : ℝ) < D ^ ((1:ℝ)/3) := hPPbound v hvPP
      have hross : rosserUpper118TwoI D T := by
        rw [hTuv]
        exact rosser_pair_k7q2 hDpos hu_lt hv_lt
      have heven : Even T.card := by rw [hTcard]; norm_num
      have hnotsubsB : ¬ T ⊆ sB := by
        intro hsub
        exact hTnot (Finset.mem_powersetCard.mpr ⟨hsub, hTcard⟩)
      have hexA : ∃ p ∈ T, p ∈ A := by
        by_contra hnone
        apply hnotsubsB
        intro p hpT
        have hpU := hTsubU hpT
        rw [hU, Finset.mem_union] at hpU
        rcases hpU with hpA | hpsB
        · exfalso; exact hnone ⟨p, hpT, hpA⟩
        · exact hpsB
      have hAt : q ∈ A ∨ u ∈ A ∨ v ∈ A := by
        rcases hexA with ⟨p, hpT, hpA⟩
        rw [hTuv] at hpT
        rcases Finset.mem_insert.mp hpT with hpu | hpv'' 
        · right; left
          rw [← hpu]; exact hpA
        · have hpv : p = v := Finset.mem_singleton.mp hpv''
          right; right
          rw [← hpv]; exact hpA
      have hqPP : q ∈ PP := by rw [hPP]; exact Finset.mem_union.mpr (Or.inl hq)
      have hDle : D ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 :=
        triple_ge_D_k7q2 hD (fun p hp => (hB p hp).2.1) (fun p hp => (hA p hp).2.1)
          hqPP huPP hvPP hAt
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) = (u : ℝ) * (v : ℝ) := by
        rw [hTuv, Finset.prod_pair huv]
        push_cast
        ring
      have hprod : D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3 := by
        rw [hcast]; exact hDle
      have hne : T ≠ ∅ := by
        intro h; rw [h] at hTcard; simp at hTcard
      exact ⟨⟨hross, heven, hprod⟩, hne⟩
  have hsum_le : ∑ T ∈ Ssub, ∏ p ∈ T, g p ≤ ∑ T ∈ Ftarget, ∏ p ∈ T, g p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub_subset
    intro T hTF hnot
    rw [hFt, Finset.mem_filter] at hTF
    have hTsub : T ⊆ PP.filter (fun p => q < p) := (Finset.mem_powerset.mp hTF.1)
    apply Finset.prod_nonneg
    intro p hpT
    exact hPPnonneg p (Finset.mem_filter.mp (hTsub hpT)).1
  have hsBsubU : sB ⊆ U := by
    intro p hp; rw [hU, Finset.mem_union]; exact Or.inr hp
  have hpc_sub : sB.powersetCard 2 ⊆ U.powersetCard 2 := Finset.powersetCard_mono hsBsubU
  have hsum_sdiff : ∑ T ∈ Ssub, ∏ p ∈ T, g p =
      (∑ T ∈ U.powersetCard 2, ∏ p ∈ T, g p) -
      (∑ T ∈ sB.powersetCard 2, ∏ p ∈ T, g p) := by
    rw [hSs]
    exact Finset.sum_sdiff_eq_sub hpc_sub
  have hsum_sB : ∑ p ∈ sB, g p = (#sB : ℝ) * (1/73) := by
    calc ∑ p ∈ sB, g p = ∑ p ∈ sB, (1/73 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp; exact hgB p (hsBsubB hp)
      _ = (#sB : ℝ) * (1/73) := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hsum_sB_sq : ∑ p ∈ sB, (g p)^2 = (#sB : ℝ) * (1/73)^2 := by
    calc ∑ p ∈ sB, (g p)^2 = ∑ p ∈ sB, ((1/73 : ℝ)^2) := by
          apply Finset.sum_congr rfl
          intro p hp; rw [hgB p (hsBsubB hp)]
      _ = (#sB : ℝ) * (1/73)^2 := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hsum_A : ∑ p ∈ A, g p = (#A : ℝ) * (1/124) := by
    calc ∑ p ∈ A, g p = ∑ p ∈ A, (1/124 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp; exact hgA p hp
      _ = (#A : ℝ) * (1/124) := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hsum_A_sq : ∑ p ∈ A, (g p)^2 = (#A : ℝ) * (1/124)^2 := by
    calc ∑ p ∈ A, (g p)^2 = ∑ p ∈ A, ((1/124 : ℝ)^2) := by
          apply Finset.sum_congr rfl
          intro p hp; rw [hgA p hp]
      _ = (#A : ℝ) * (1/124)^2 := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hsum_U : ∑ p ∈ U, g p = (#A : ℝ) * (1/124) + (#sB : ℝ) * (1/73) := by
    rw [hU, Finset.sum_union hdisjAsB, hsum_A, hsum_sB]
  have hsum_U_sq : ∑ p ∈ U, (g p)^2 =
      (#A : ℝ) * (1/124)^2 + (#sB : ℝ) * (1/73)^2 := by
    rw [hU, Finset.sum_union hdisjAsB, hsum_A_sq, hsum_sB_sq]
  have hpU := pair_sum_powersetCard_two_k7q2 U g
  have hpSB := pair_sum_powersetCard_two_k7q2 sB g
  rw [hsum_U, hsum_U_sq] at hpU
  rw [hsum_sB, hsum_sB_sq] at hpSB
  have hfinal : ∑ T ∈ Ssub, ∏ p ∈ T, g p =
      (50 * 49 / 2 : ℝ) * (1/124)^2 +
        (50 : ℝ) * (#sB : ℝ) * (1/124) * (1/73) := by
    rw [hsum_sdiff, hpU, hpSB, hAcard]
    ring
  have hh := hsum_le
  rw [hfinal] at hh
  simpa [hsB] using hh


open Classical in
private lemma inner_A_lower_k7q2 {D : ℝ} (hD : 1 < D)
    {B A : Finset ℕ} (hBcard : #B = 50) (hAcard : #A = 50)
    (hB : ∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((1671:ℝ)/10000))
    (hA : ∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((3321:ℝ)/10000))
    (hBAorder : ∀ b ∈ B, ∀ a ∈ A, b < a)
    (g : ℕ → ℝ) (hgB : ∀ p ∈ B, g p = 1/73) (hgA : ∀ p ∈ A, g p = 1/124)
    (q : ℕ) (hq : q ∈ A) :
    (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)
      ≥ ((#(A.filter (fun p => q < p)) : ℝ) *
          ((#(A.filter (fun p => q < p)) : ℝ) - 1) / 2) * (1/124)^2 := by
  classical
  have hDpos : 0 < D := by linarith
  set PP : Finset ℕ := B ∪ A with hPP
  set sA : Finset ℕ := A.filter (fun p => q < p) with hsA
  have hsAsubA : sA ⊆ A := Finset.filter_subset _ _
  have hsAsubPP : sA ⊆ PP := by
    intro p hp; rw [hPP, Finset.mem_union]; exact Or.inr (hsAsubA hp)
  have hUeq : PP.filter (fun p => q < p) = sA := by
    rw [hPP, Finset.filter_union]
    have hBfilt : B.filter (fun p => q < p) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hpB hqp
      have hpq : q < p := hqp
      have hpq' : p < q := hBAorder p hpB q hq
      omega
    rw [hBfilt, Finset.empty_union]
  have hPPbound : ∀ p ∈ PP, (p : ℝ) < D ^ ((1:ℝ)/3) := by
    intro p hp
    rw [hPP, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · have hle : (p : ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
      have hlt : D ^ ((1671:ℝ)/10000) < D ^ ((1:ℝ)/3) :=
        Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
      linarith
    · have hle : (p : ℝ) ≤ D ^ ((3321:ℝ)/10000) := (hA p hpA).2.2
      have hlt : D ^ ((3321:ℝ)/10000) < D ^ ((1:ℝ)/3) :=
        Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
      linarith
  have hPPnonneg : ∀ p ∈ PP, 0 ≤ g p := by
    intro p hp
    rw [hPP, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · rw [hgB p hpB]; norm_num
    · rw [hgA p hpA]; norm_num
  set Ftarget : Finset (Finset ℕ) :=
    (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅) with hFt
  set Ssub : Finset (Finset ℕ) := sA.powersetCard 2 with hSs
  have hSsub_subset : Ssub ⊆ Ftarget := by
    intro T hT
    obtain ⟨hTsubA, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hTsubPP : T ⊆ PP := fun p hp => hsAsubPP (hTsubA hp)
    rw [hFt, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · rw [hUeq]; exact hTsubA
    · obtain ⟨u, v, huv, hTuv⟩ := Finset.card_eq_two.mp hTcard
      have huPP : u ∈ PP := hTsubPP (by rw [hTuv]; simp)
      have hvPP : v ∈ PP := hTsubPP (by rw [hTuv]; simp)
      have hu_lt : (u : ℝ) < D ^ ((1:ℝ)/3) := hPPbound u huPP
      have hv_lt : (v : ℝ) < D ^ ((1:ℝ)/3) := hPPbound v hvPP
      have hross : rosserUpper118TwoI D T := by
        rw [hTuv]; exact rosser_pair_k7q2 hDpos hu_lt hv_lt
      have heven : Even T.card := by rw [hTcard]; norm_num
      have hqPP : q ∈ PP := by rw [hPP]; exact Finset.mem_union.mpr (Or.inr hq)
      have hDle : D ≤ ((u : ℝ) * (v : ℝ)) * (q : ℝ)^3 :=
        triple_ge_D_k7q2 hD (fun p hp => (hB p hp).2.1) (fun p hp => (hA p hp).2.1)
          hqPP huPP hvPP (Or.inl hq)
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) = (u : ℝ) * (v : ℝ) := by
        rw [hTuv, Finset.prod_pair huv]; push_cast; ring
      have hprod : D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3 := by
        rw [hcast]; exact hDle
      have hne : T ≠ ∅ := by
        intro h; rw [h] at hTcard; simp at hTcard
      exact ⟨⟨hross, heven, hprod⟩, hne⟩
  have hsum_le : ∑ T ∈ Ssub, ∏ p ∈ T, g p ≤ ∑ T ∈ Ftarget, ∏ p ∈ T, g p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub_subset
    intro T hTF hnot
    rw [hFt, Finset.mem_filter] at hTF
    have hTsub : T ⊆ PP.filter (fun p => q < p) := (Finset.mem_powerset.mp hTF.1)
    apply Finset.prod_nonneg
    intro p hpT
    exact hPPnonneg p (Finset.mem_filter.mp (hTsub hpT)).1
  have hsum_sA : ∑ p ∈ sA, g p = (#sA : ℝ) * (1/124) := by
    calc ∑ p ∈ sA, g p = ∑ p ∈ sA, (1/124 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp; exact hgA p (hsAsubA hp)
      _ = (#sA : ℝ) * (1/124) := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hsum_sA_sq : ∑ p ∈ sA, (g p)^2 = (#sA : ℝ) * (1/124)^2 := by
    calc ∑ p ∈ sA, (g p)^2 = ∑ p ∈ sA, ((1/124 : ℝ)^2) := by
          apply Finset.sum_congr rfl
          intro p hp; rw [hgA p (hsAsubA hp)]
      _ = (#sA : ℝ) * (1/124)^2 := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
  have hpSA := pair_sum_powersetCard_two_k7q2 sA g
  rw [hsum_sA, hsum_sA_sq] at hpSA
  have hfinal : ∑ T ∈ Ssub, ∏ p ∈ T, g p =
      ((#sA : ℝ) * ((#sA : ℝ) - 1) / 2) * (1/124)^2 := by
    rw [hSs, hpSA]
    ring
  have hh := hsum_le
  rw [hfinal] at hh
  simpa [hsA] using hh


private lemma factorB_pow_k7q2 {i : ℕ} (hi : i ≤ 50) :
    ((72:ℝ)/73)^i =
      (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        ((73:ℝ)/72)^(50-i) * ((124:ℝ)/123)^50 := by
  have ha : ((72:ℝ)/73) ≠ 0 := by norm_num
  have hb : ((123:ℝ)/124) ≠ 0 := by norm_num
  rw [show ((73:ℝ)/72) = ((72:ℝ)/73)⁻¹ by norm_num,
      show ((124:ℝ)/123) = ((123:ℝ)/124)⁻¹ by norm_num,
      inv_pow, inv_pow]
  rw [pow_sub₀ ((72:ℝ)/73) ha hi]
  field_simp [pow_ne_zero 50 ha, pow_ne_zero 50 hb]

private lemma factorA_pow_k7q2 {j : ℕ} (hj : j ≤ 50) :
    ((72:ℝ)/73)^50 * ((123:ℝ)/124)^j =
      (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) * ((124:ℝ)/123)^(50-j) := by
  have hb : ((123:ℝ)/124) ≠ 0 := by norm_num
  rw [show ((124:ℝ)/123) = ((123:ℝ)/124)⁻¹ by norm_num,
      inv_pow, pow_sub₀ ((123:ℝ)/124) hb hj]
  field_simp [pow_ne_zero 50 hb]



open Classical in
private lemma LHS_ge_V_sum_k7q2 {D : ℝ} (hD : 1 < D)
    {B A : Finset ℕ} (hBcard : #B = 50) (hAcard : #A = 50)
    (hB : ∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((1671:ℝ)/10000))
    (hA : ∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((3321:ℝ)/10000))
    (hBAorder : ∀ b ∈ B, ∀ a ∈ A, b < a)
    (g : ℕ → ℝ) (hgB : ∀ p ∈ B, g p = 1/73) (hgA : ∀ p ∈ A, g p = 1/124) :
    (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
      ((∑ i : Fin 50,
          ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
            ((50 * 49 / 2 : ℝ) * (1/124)^2 +
              (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) +
       (∑ j : Fin 50,
          ((124:ℝ)/123)^(50 - j.val) * (1/124) *
            (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
              (1/124)^2)))
      ≤
      (∑ q ∈ B ∪ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) := by
  classical
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have : p < p := hBAorder p hpB p hpA
    exact lt_irrefl p this
  have hBAdisj : Disjoint B A := hABdisj.symm
  have hPPnonneg : ∀ p ∈ B ∪ A, 0 ≤ g p := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · rw [hgB p hpB]; norm_num
    · rw [hgA p hpA]; norm_num
  let eB : Fin 50 ↪o ℕ := B.orderEmbOfFin hBcard
  let eA : Fin 50 ↪o ℕ := A.orderEmbOfFin hAcard
  have heBmem : ∀ i, eB i ∈ B := fun i => Finset.orderEmbOfFin_mem B hBcard i
  have heAmem : ∀ i, eA i ∈ A := fun i => Finset.orderEmbOfFin_mem A hAcard i
  have hprefixB : ∀ i : Fin 50,
      (∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) = ((72:ℝ)/73)^i.val := by
    intro i
    have hAempty : A.filter (fun p => p < eB i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a haA hlt
      have hltBA : eB i < a := hBAorder (eB i) (heBmem i) a haA
      omega
    have hfilter : (B ∪ A).filter (fun p => p < eB i) =
        B.filter (fun p => p < B.orderEmbOfFin hBcard i) := by
      rw [Finset.filter_union, hAempty, Finset.union_empty]
    rw [hfilter]
    have hconst : (∏ p ∈ B.filter (fun p => p < B.orderEmbOfFin hBcard i), (1 - g p)) =
        (72/73 : ℝ) ^ #(B.filter (fun p => p < B.orderEmbOfFin hBcard i)) := by
      calc (∏ p ∈ B.filter (fun p => p < B.orderEmbOfFin hBcard i), (1 - g p))
          = ∏ p ∈ B.filter (fun p => p < B.orderEmbOfFin hBcard i), (72/73 : ℝ) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [hgB p (Finset.mem_filter.mp hp).1]
            norm_num
        _ = (72/73 : ℝ) ^ #(B.filter (fun p => p < B.orderEmbOfFin hBcard i)) := by
            rw [Finset.prod_const]
    rw [hconst, orderEmb_filter_lt_card_k7q2 hBcard i]
  have hprefixA : ∀ j : Fin 50,
      (∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) =
        ((72:ℝ)/73)^50 * ((123:ℝ)/124)^j.val := by
    intro j
    have hBfilt : B.filter (fun p => p < eA j) = B := by
      apply Finset.filter_true_of_mem
      intro b hbB
      exact hBAorder b hbB (eA j) (heAmem j)
    have hfilter : (B ∪ A).filter (fun p => p < eA j) =
        B ∪ A.filter (fun p => p < A.orderEmbOfFin hAcard j) := by
      rw [Finset.filter_union, hBfilt]
    rw [hfilter]
    have hdisj : Disjoint B (A.filter (fun p => p < A.orderEmbOfFin hAcard j)) := by
      rw [Finset.disjoint_left]
      intro p hpB hpAf
      exact (Finset.disjoint_left.mp hBAdisj) hpB (Finset.mem_filter.mp hpAf).1
    rw [Finset.prod_union hdisj]
    have hprodB : (∏ p ∈ B, (1 - g p)) = ((72:ℝ)/73)^50 := by
      calc (∏ p ∈ B, (1 - g p)) = ∏ p ∈ B, (72/73 : ℝ) := by
            apply Finset.prod_congr rfl
            intro p hp; rw [hgB p hp]; norm_num
        _ = (72/73 : ℝ) ^ #B := by rw [Finset.prod_const]
        _ = (72/73 : ℝ) ^ 50 := by rw [hBcard]
    have hprodA : (∏ p ∈ A.filter (fun p => p < A.orderEmbOfFin hAcard j), (1 - g p)) =
        ((123:ℝ)/124) ^ j.val := by
      calc (∏ p ∈ A.filter (fun p => p < A.orderEmbOfFin hAcard j), (1 - g p))
          = ∏ p ∈ A.filter (fun p => p < A.orderEmbOfFin hAcard j), (123/124 : ℝ) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [hgA p (Finset.mem_filter.mp hp).1]
            norm_num
        _ = (123/124 : ℝ) ^ #(A.filter (fun p => p < A.orderEmbOfFin hAcard j)) := by
            rw [Finset.prod_const]
        _ = (123/124 : ℝ) ^ j.val := by rw [orderEmb_filter_lt_card_k7q2 hAcard j]
    rw [hprodB, hprodA]
  have htermB : ∀ i : Fin 50,
      ((∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) * g (eB i) *
        (∑ T ∈ (((B ∪ A).filter (fun p => eB i < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (eB i : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) ≥
      (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        (((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
          ((50 * 49 / 2 : ℝ) * (1/124)^2 +
            (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) := by
    intro i
    have hqB : eB i ∈ B := heBmem i
    have hinner := inner_B_lower_k7q2 hD hBcard hAcard hB hA hBAorder g hgB hgA (eB i) hqB
    rw [orderEmb_filter_gt_card_k7q2 hBcard i] at hinner
    have hgq : g (eB i) = 1/73 := hgB (eB i) hqB
    have hpref : (∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) = ((72:ℝ)/73)^i.val :=
      hprefixB i
    have hpref_nn : 0 ≤ (∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) := by
      rw [hpref]; positivity
    have hstep1 : ((∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) * g (eB i) *
        (∑ T ∈ (((B ∪ A).filter (fun p => eB i < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (eB i : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) ≥
        ((∏ p ∈ (B ∪ A).filter (fun p => p < eB i), (1 - g p)) * (1/73) *
          ((50 * 49 / 2 : ℝ) * (1/124)^2 +
            (50 : ℝ) * (((50 - 1 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) := by
      rw [hgq]
      gcongr
    have hcastk : ((50 - 1 - i.val : ℕ) : ℝ) = ((49 - i.val : ℕ) : ℝ) := by rfl
    rw [hcastk] at hstep1
    refine le_trans ?_ hstep1
    rw [hpref, factorB_pow_k7q2 (by omega : i.val ≤ 50)]
    apply le_of_eq; ring
  have htermA : ∀ j : Fin 50,
      ((∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) * g (eA j) *
        (∑ T ∈ (((B ∪ A).filter (fun p => eA j < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (eA j : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) ≥
      (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        (((124:ℝ)/123)^(50 - j.val) * (1/124) *
          (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
            (1/124)^2)) := by
    intro j
    have hqA : eA j ∈ A := heAmem j
    have hinner := inner_A_lower_k7q2 hD hBcard hAcard hB hA hBAorder g hgB hgA (eA j) hqA
    rw [orderEmb_filter_gt_card_k7q2 hAcard j] at hinner
    have hgq : g (eA j) = 1/124 := hgA (eA j) hqA
    have hpref : (∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) =
        ((72:ℝ)/73)^50 * ((123:ℝ)/124)^j.val := hprefixA j
    have hpref_nn : 0 ≤ (∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) := by
      rw [hpref]; positivity
    have hstep1 : ((∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) * g (eA j) *
        (∑ T ∈ (((B ∪ A).filter (fun p => eA j < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (eA j : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) ≥
        ((∏ p ∈ (B ∪ A).filter (fun p => p < eA j), (1 - g p)) * (1/124) *
          (((((50 - 1 - j.val : ℕ) : ℝ)) * ((((50 - 1 - j.val : ℕ) : ℝ)) - 1) / 2) *
            (1/124)^2)) := by
      rw [hgq]
      gcongr
    have hcastk : ((50 - 1 - j.val : ℕ) : ℝ) = ((49 - j.val : ℕ) : ℝ) := by rfl
    rw [hcastk] at hstep1
    refine le_trans ?_ hstep1
    rw [hpref, factorA_pow_k7q2 (by omega : j.val ≤ 50)]
    apply le_of_eq; ring
  have hsplit : (∑ q ∈ B ∪ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) =
      (∑ q ∈ B, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) +
      (∑ q ∈ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) := by
    rw [Finset.sum_union hBAdisj]
  rw [hsplit]
  have hBge : ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        (∑ i : Fin 50,
          ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
            ((50 * 49 / 2 : ℝ) * (1/124)^2 +
              (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73)))) ≤
      (∑ q ∈ B, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) := by
    have hss : (∑ q ∈ B, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) =
        ∑ i : Fin 50, ((∏ p ∈ (B ∪ A).filter (fun p => p < B.orderEmbOfFin hBcard i), (1 - g p)) *
          g (B.orderEmbOfFin hBcard i) *
          (∑ T ∈ (((B ∪ A).filter (fun p => B.orderEmbOfFin hBcard i < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (B.orderEmbOfFin hBcard i : ℝ)^3) ∧ T ≠ ∅)),
            ∏ p ∈ T, g p)) := by
      exact sum_over_set_eq_fin_k7q2 hBcard _
    rw [hss]
    calc ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
          (∑ i : Fin 50,
            ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
              ((50 * 49 / 2 : ℝ) * (1/124)^2 +
                (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))))
        = ∑ i : Fin 50, ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
            (((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
              ((50 * 49 / 2 : ℝ) * (1/124)^2 +
                (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73)))) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin 50, ((∏ p ∈ (B ∪ A).filter (fun p => p < B.orderEmbOfFin hBcard i), (1 - g p)) *
          g (B.orderEmbOfFin hBcard i) *
          (∑ T ∈ (((B ∪ A).filter (fun p => B.orderEmbOfFin hBcard i < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (B.orderEmbOfFin hBcard i : ℝ)^3) ∧ T ≠ ∅)),
            ∏ p ∈ T, g p)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact htermB i
  have hAge : ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        (∑ j : Fin 50,
          ((124:ℝ)/123)^(50 - j.val) * (1/124) *
            (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
              (1/124)^2))) ≤
      (∑ q ∈ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) := by
    have hss : (∑ q ∈ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p)) =
        ∑ j : Fin 50, ((∏ p ∈ (B ∪ A).filter (fun p => p < A.orderEmbOfFin hAcard j), (1 - g p)) *
          g (A.orderEmbOfFin hAcard j) *
          (∑ T ∈ (((B ∪ A).filter (fun p => A.orderEmbOfFin hAcard j < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (A.orderEmbOfFin hAcard j : ℝ)^3) ∧ T ≠ ∅)),
            ∏ p ∈ T, g p)) := by
      exact sum_over_set_eq_fin_k7q2 hAcard _
    rw [hss]
    calc ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
          (∑ j : Fin 50,
            ((124:ℝ)/123)^(50 - j.val) * (1/124) *
              (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
                (1/124)^2)))
        = ∑ j : Fin 50, ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
            (((124:ℝ)/123)^(50 - j.val) * (1/124) *
              (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
                (1/124)^2))) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin 50, ((∏ p ∈ (B ∪ A).filter (fun p => p < A.orderEmbOfFin hAcard j), (1 - g p)) *
          g (A.orderEmbOfFin hAcard j) *
          (∑ T ∈ (((B ∪ A).filter (fun p => A.orderEmbOfFin hAcard j < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (A.orderEmbOfFin hAcard j : ℝ)^3) ∧ T ≠ ∅)),
            ∏ p ∈ T, g p)) := by
            apply Finset.sum_le_sum
            intro j hj
            exact htermA j
  calc ((((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        ((∑ i : Fin 50,
          ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
            ((50 * 49 / 2 : ℝ) * (1/124)^2 +
              (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) +
       (∑ j : Fin 50,
          ((124:ℝ)/123)^(50 - j.val) * (1/124) *
            (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
              (1/124)^2))))
      = ((72:ℝ)/73)^50 * ((123:ℝ)/124)^50 *
          (∑ i : Fin 50,
            ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
              ((50 * 49 / 2 : ℝ) * (1/124)^2 +
                (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) +
        ((72:ℝ)/73)^50 * ((123:ℝ)/124)^50 *
          (∑ j : Fin 50,
            ((124:ℝ)/123)^(50 - j.val) * (1/124) *
              (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
                (1/124)^2)) := by ring
    _ ≤ _ := by linarith [hBge, hAge]


private lemma S_lower_k7q2 :
    (35/100 : ℝ) ≤
      (∑ i : Fin 50,
          ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
            ((50 * 49 / 2 : ℝ) * (1/124)^2 +
              (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) +
       (∑ j : Fin 50,
          ((124:ℝ)/123)^(50 - j.val) * (1/124) *
            (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
              (1/124)^2)) := by
  let rb : ℝ := 73/72
  let ra : ℝ := 124/123
  let BB : ℕ → ℝ := fun i =>
    rb^(50 - i) * ra^50 * (1/73) *
      ((50 * 49 / 2 : ℝ) * (1/124)^2 +
        (50 : ℝ) * (((49 - i : ℕ) : ℝ)) * (1/124) * (1/73))
  let AA : ℕ → ℝ := fun j =>
    ra^(50 - j) * (1/124) *
      (((((49 - j : ℕ) : ℝ)) * ((((49 - j : ℕ) : ℝ)) - 1) / 2) * (1/124)^2)
  have hBfin : (∑ i : Fin 50,
          ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
            ((50 * 49 / 2 : ℝ) * (1/124)^2 +
              (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) =
      ∑ i ∈ range 50, BB i := by
    have := Fin.sum_univ_eq_sum_range BB 50
    simpa [BB, rb, ra] using this
  have hAfin : (∑ j : Fin 50,
          ((124:ℝ)/123)^(50 - j.val) * (1/124) *
            (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
              (1/124)^2)) = ∑ j ∈ range 50, AA j := by
    have := Fin.sum_univ_eq_sum_range AA 50
    simpa [AA, rb, ra] using this
  rw [hBfin, hAfin]
  have hS0 : ∑ j ∈ range 50, rb^j = (rb^50 - 1) / (rb - 1) := by
    exact geom_sum_eq (by norm_num [rb] : rb ≠ 1) 50
  have hS1 : ∑ j ∈ range 50, (j : ℝ) * rb^j =
      (rb - (50 : ℝ) * rb^50 + ((50 : ℝ) - 1) * rb^(50+1)) / (1 - rb)^2 := by
    have h := sum_range_mul_pow_identity_k7q2 rb 50
    have hcoef : (1 - rb)^2 ≠ 0 := by norm_num [rb]
    rw [eq_div_iff hcoef]
    rw [mul_comm]
    exact h
  have hBsum : ∑ i ∈ range 50, BB i =
      ra^50 * (1/73) * rb *
        (((50 * 49 / 2 : ℝ) * (1/124)^2) * (∑ j ∈ range 50, rb^j) +
          ((50 : ℝ) * (1/124) * (1/73)) * (∑ j ∈ range 50, (j : ℝ) * rb^j)) := by
    rw [← Finset.sum_range_reflect (fun i => BB i) 50]
    have hterm : ∀ j ∈ range 50, BB (50 - 1 - j) =
        (ra^50 * (1/73) * rb) *
          (((50 * 49 / 2 : ℝ) * (1/124)^2) * rb^j +
            ((50 : ℝ) * (1/124) * (1/73)) * ((j : ℝ) * rb^j)) := by
      intro j hj
      have hjlt : j < 50 := Finset.mem_range.mp hj
      have h1 : 50 - (50 - 1 - j) = j + 1 := by omega
      have h2 : (49 - (50 - 1 - j) : ℕ) = j := by omega
      simp only [BB, h1, h2]
      ring
    calc ∑ j ∈ range 50, BB (50 - 1 - j)
        = ∑ j ∈ range 50, (ra^50 * (1/73) * rb) *
            (((50 * 49 / 2 : ℝ) * (1/124)^2) * rb^j +
              ((50 : ℝ) * (1/124) * (1/73)) * ((j : ℝ) * rb^j)) := by
          apply Finset.sum_congr rfl; intro j hj; exact hterm j hj
      _ = (ra^50 * (1/73) * rb) *
            (∑ j ∈ range 50,
              (((50 * 49 / 2 : ℝ) * (1/124)^2) * rb^j +
                ((50 : ℝ) * (1/124) * (1/73)) * ((j : ℝ) * rb^j))) := by
          rw [Finset.mul_sum]
      _ = (ra^50 * (1/73) * rb) *
            ((∑ j ∈ range 50, ((50 * 49 / 2 : ℝ) * (1/124)^2) * rb^j) +
             ∑ j ∈ range 50, ((50 : ℝ) * (1/124) * (1/73)) * ((j : ℝ) * rb^j)) := by
          rw [Finset.sum_add_distrib]
      _ = ra^50 * (1/73) * rb *
            (((50 * 49 / 2 : ℝ) * (1/124)^2) * (∑ j ∈ range 50, rb^j) +
              ((50 : ℝ) * (1/124) * (1/73)) * (∑ j ∈ range 50, (j : ℝ) * rb^j)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hAsum_ge : ∑ j ∈ range 50, AA j ≥
      ra * (1/124)^3 * (19600 : ℝ) := by
    have hterm : ∀ j ∈ range 50, AA j ≥
        ra * (1/124)^3 * ((49 - j : ℕ) * (48 - j : ℕ) / 2 : ℝ) := by
      intro j hj
      have hjlt : j < 50 := Finset.mem_range.mp hj
      have hexp : 1 ≤ 50 - j := by omega
      have hra1 : 1 ≤ ra := by norm_num [ra]
      have hrapow : ra ≤ ra^(50 - j) := by
        simpa using pow_le_pow_right₀ hra1 hexp
      have hcoef48 : ((((49 - j : ℕ) : ℝ)) * ((((49 - j : ℕ) : ℝ)) - 1) / 2) =
          (((49 - j : ℕ) : ℝ) * ((48 - j : ℕ) : ℝ) / 2) := by
        by_cases hj49 : j = 49
        · subst j; norm_num
        · have hjle : j ≤ 48 := by omega
          have h1 : (49 - j : ℕ) = (48 - j) + 1 := by omega
          rw [h1]; push_cast; ring
      simp only [AA, hcoef48]
      calc ra * (1/124)^3 * (((49 - j : ℕ) : ℝ) * ((48 - j : ℕ) : ℝ) / 2)
          = ra * (1/124) *
              ((((49 - j : ℕ) : ℝ) * ((48 - j : ℕ) : ℝ) / 2) * (1/124)^2) := by ring
        _ ≤ ra^(50 - j) * (1/124) *
              ((((49 - j : ℕ) : ℝ) * ((48 - j : ℕ) : ℝ) / 2) * (1/124)^2) := by
            gcongr
    have hsum_poly : ∑ j ∈ range 50, (((49 - j : ℕ) : ℝ) * (48 - j : ℕ) / 2 : ℝ) =
        (19600 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    calc ∑ j ∈ range 50, AA j
        ≥ ∑ j ∈ range 50, ra * (1/124)^3 * ((49 - j : ℕ) * (48 - j : ℕ) / 2 : ℝ) := by
          apply Finset.sum_le_sum; intro j hj; exact hterm j hj
      _ = ra * (1/124)^3 *
            (∑ j ∈ range 50, (((49 - j : ℕ) : ℝ) * (48 - j : ℕ) / 2 : ℝ)) := by
          rw [Finset.mul_sum]
      _ = ra * (1/124)^3 * (19600 : ℝ) := by rw [hsum_poly]
  have hBsum_val : ∑ i ∈ range 50, BB i =
      ((124:ℝ)/123)^50 * (1/73) * ((73:ℝ)/72) *
        (((50 * 49 / 2 : ℝ) * (1/124)^2) *
            ((((73:ℝ)/72)^50 - 1) / (((73:ℝ)/72) - 1)) +
          ((50 : ℝ) * (1/124) * (1/73)) *
            ((73/72 - (50:ℝ) * (73/72)^50 + ((50:ℝ) - 1) * (73/72)^51) /
              (1 - (73/72))^2)) := by
    rw [hBsum, hS0, hS1]
  have hsum_all : (∑ i ∈ range 50, BB i) + (∑ j ∈ range 50, AA j) ≥ (35/100 : ℝ) := by
    rw [hBsum_val]
    have hA := hAsum_ge
    simp only [ra] at hA
    norm_num at hA ⊢
  exact hsum_all


private lemma prod_one_le_k7q2 (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 1 ≤ f p) : 1 ≤ ∏ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ p ∈ s, f p := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    nlinarith

private lemma prod_subset_le_k7q2 {s t : Finset ℕ} (f : ℕ → ℝ) (hsub : s ⊆ t)
    (hf : ∀ p ∈ t, 1 ≤ f p) : ∏ p ∈ s, f p ≤ ∏ p ∈ t, f p := by
  classical
  have hcomp1 : 1 ≤ ∏ p ∈ t \ s, f p :=
    prod_one_le_k7q2 (t \ s) f (fun p hp => hf p (Finset.mem_sdiff.mp hp).1)
  have hprod_nn : 0 ≤ ∏ p ∈ s, f p := by
    apply Finset.prod_nonneg
    intro p hp
    have := hf p (hsub hp)
    linarith
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hsub
  calc ∏ p ∈ s, f p ≤ (∏ p ∈ s, f p) * (∏ p ∈ t \ s, f p) := by nlinarith
    _ = ∏ p ∈ s ∪ (t \ s), f p := by rw [Finset.prod_union Finset.disjoint_sdiff]
    _ = ∏ p ∈ t, f p := by rw [hunion]

open Classical in
private lemma prod_bound_k7q2 {D : ℝ} (hD : 1 < D)
    {B A : Finset ℕ} (hBcard : #B = 50) (hAcard : #A = 50)
    (hB : ∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((1671:ℝ)/10000))
    (hA : ∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ D ^ ((3321:ℝ)/10000))
    (g : ℕ → ℝ) (hgB : ∀ p ∈ B, g p = 1/73) (hgA : ∀ p ∈ A, g p = 1/124) :
    ∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
      ∏ p ∈ (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
        Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
  classical
  have hDpos : 0 < D := by linarith
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hupB : (p:ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
    have hloA : D ^ ((83:ℝ)/250) ≤ (p:ℝ) := (hA p hpA).2.1
    have hlt : D ^ ((1671:ℝ)/10000) < D ^ ((83:ℝ)/250) :=
      Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
    linarith
  have hBAdisj : Disjoint B A := hABdisj.symm
  have hprodB_val : ∏ p ∈ B, (1 - g p)⁻¹ = ((73:ℝ)/72)^50 := by
    calc ∏ p ∈ B, (1 - g p)⁻¹ = ∏ p ∈ B, ((73:ℝ)/72) := by
          apply Finset.prod_congr rfl
          intro p hp; rw [hgB p hp]; norm_num
      _ = ((73:ℝ)/72)^#B := by rw [Finset.prod_const]
      _ = ((73:ℝ)/72)^50 := by rw [hBcard]
  have hprodA_val : ∏ p ∈ A, (1 - g p)⁻¹ = ((124:ℝ)/123)^50 := by
    calc ∏ p ∈ A, (1 - g p)⁻¹ = ∏ p ∈ A, ((124:ℝ)/123) := by
          apply Finset.prod_congr rfl
          intro p hp; rw [hgA p hp]; norm_num
      _ = ((124:ℝ)/123)^#A := by rw [Finset.prod_const]
      _ = ((124:ℝ)/123)^50 := by rw [hAcard]
  have hPPinv_full : ∏ p ∈ B ∪ A, (1 - g p)⁻¹ =
      ((73:ℝ)/72)^50 * ((124:ℝ)/123)^50 := by
    rw [Finset.prod_union hBAdisj, hprodB_val, hprodA_val]
  have hPP_inv_ge : ∀ p ∈ B ∪ A, (1:ℝ) ≤ (1 - g p)⁻¹ := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · rw [hgB p hpB]; norm_num
    · rw [hgA p hpA]; norm_num
  have hA_inv_ge : ∀ p ∈ A, (1:ℝ) ≤ (1 - g p)⁻¹ := by
    intro p hp; rw [hgA p hp]; norm_num
  have hsqrt_log : Real.log (Real.sqrt D) = Real.log D / 2 := by
    rw [Real.log_sqrt hDpos.le]
  have hpowltB_A : D ^ ((1671:ℝ)/10000) < D ^ ((3321:ℝ)/10000) :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  have hpowltA_sqrt : D ^ ((3321:ℝ)/10000) < Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  intro w hw2 hwsqrt
  have hwpos : 0 < w := by linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD
  have hlogsqrt_pos : 0 < Real.log (Real.sqrt D) := by
    rw [hsqrt_log]; positivity
  have hratio_from_log_le : ∀ {e : ℝ}, 0 < e →
      Real.log w ≤ e * Real.log D →
      Real.log (Real.sqrt D) / Real.log w ≥ 1 / (2 * e) := by
    intro e he hle
    have hnum_nn : 0 ≤ Real.log D / 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum_nn hlogw_pos hle
    have hleft : (Real.log D / 2) / (e * Real.log D) = 1 / (2 * e) := by
      field_simp
    rw [hleft] at hdiv
    have hgoal : (Real.log D / 2) / Real.log w =
        Real.log (Real.sqrt D) / Real.log w := by rw [hsqrt_log]
    rw [hgoal] at hdiv
    exact hdiv
  have hfactor : (1:ℝ) ≤ 1 + 1 / Real.log w := by
    have hnn : 0 ≤ 1 / Real.log w := div_nonneg zero_le_one hlogw_pos.le
    linarith
  have hratio_nonneg : 0 ≤ Real.log (Real.sqrt D) / Real.log w :=
    div_nonneg hlogsqrt_pos.le hlogw_pos.le
  have hfinal_of_ratio : ∀ r : ℝ, 0 ≤ r →
      Real.log (Real.sqrt D) / Real.log w ≥ r →
      ∏ p ∈ (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤ r →
      ∏ p ∈ (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
        Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
    intro r hr hge hprod
    have hR : Real.log (Real.sqrt D) / Real.log w ≤
        Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
      simpa using mul_le_mul_of_nonneg_left hfactor hratio_nonneg
    exact le_trans hprod (le_trans hge hR)
  by_cases hw1 : w ≤ D ^ ((1671:ℝ)/10000)
  · have hlogw_le : Real.log w ≤ ((1671:ℝ)/10000) * Real.log D := by
      have hDpowpos : 0 < D ^ ((1671:ℝ)/10000) := Real.rpow_pos_of_pos hDpos _
      have hlog := Real.log_le_log hwpos hw1
      rw [Real.log_rpow hDpos] at hlog
      exact hlog
    have hratio_ge := hratio_from_log_le (e := (1671:ℝ)/10000) (by norm_num) hlogw_le
    have hratio_eq : 1 / (2 * ((1671:ℝ)/10000)) = 5000/1671 := by norm_num
    rw [hratio_eq] at hratio_ge
    have hsub : (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)) ⊆ B ∪ A :=
      Finset.filter_subset _ _
    have hprod_le := prod_subset_le_k7q2 (fun p => (1 - g p)⁻¹) hsub hPP_inv_ge
    rw [hPPinv_full] at hprod_le
    have hlt := Rtot_lt_k7q2
    exact hfinal_of_ratio (5000/1671) (by norm_num) hratio_ge (le_trans hprod_le hlt.le)
  · have hw3 : D ^ ((1671:ℝ)/10000) < w := lt_of_not_ge hw1
    by_cases hw2' : w ≤ D ^ ((3321:ℝ)/10000)
    · have hlogw_le : Real.log w ≤ ((3321:ℝ)/10000) * Real.log D := by
        have hDpowpos : 0 < D ^ ((3321:ℝ)/10000) := Real.rpow_pos_of_pos hDpos _
        have hlog := Real.log_le_log hwpos hw2'
        rw [Real.log_rpow hDpos] at hlog
        exact hlog
      have hratio_ge := hratio_from_log_le (e := (3321:ℝ)/10000) (by norm_num) hlogw_le
      have hratio_eq : 1 / (2 * ((3321:ℝ)/10000)) = 5000/3321 := by norm_num
      rw [hratio_eq] at hratio_ge
      have hsubA : (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)) ⊆ A := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpPP := hp.1
        have hwp := hp.2
        rw [Finset.mem_union] at hpPP
        rcases hpPP with hpB | hpA
        · exfalso
          have hupB : (p:ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
          linarith
        · exact hpA
      have hprod_le := prod_subset_le_k7q2 (fun p => (1 - g p)⁻¹) hsubA hA_inv_ge
      rw [hprodA_val] at hprod_le
      have hlt := Ra_lt_k7q2
      exact hfinal_of_ratio (5000/3321) (by norm_num) hratio_ge (le_trans hprod_le hlt.le)
    · have hw4 : D ^ ((3321:ℝ)/10000) < w := lt_of_not_ge hw2'
      have hempty : (B ∪ A).filter (fun p : ℕ => w ≤ (p : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hwp
        rw [Finset.mem_union] at hp
        rcases hp with hpB | hpA
        · have hupB : (p:ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
          linarith
        · have hupA : (p:ℝ) ≤ D ^ ((3321:ℝ)/10000) := (hA p hpA).2.2
          linarith
      rw [hempty]
      simp only [Finset.prod_empty]
      have hratio_ge1 : (1:ℝ) ≤ Real.log (Real.sqrt D) / Real.log w := by
        rw [le_div_iff₀ hlogw_pos]
        have hloglt : Real.log w < Real.log (Real.sqrt D) :=
          Real.log_lt_log hwpos hwsqrt
        linarith
      have hR : (1:ℝ) ≤ Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
        have hnn : 0 ≤ Real.log (Real.sqrt D) / Real.log w := by linarith
        have := mul_le_mul_of_nonneg_left hfactor hnn
        nlinarith
      exact hR












open Classical in
theorem not_leaf118TwoB_tail_bound : ¬ (type_of% @LeanLab.Cai2002.leaf118TwoB_tail_bound) := by
  intro hleaf
  obtain ⟨D0, hD0⟩ := hleaf 1 zero_lt_one (1/1000) (by norm_num)
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      (max D0 2 ≤ D) ∧
      ∃ B A : Finset ℕ,
        #B = 50 ∧ #A = 50 ∧
        (∀ p ∈ B, p.Prime ∧ (D ^ ((167:ℝ)/1000) : ℝ) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ D ^ ((1671:ℝ)/10000)) ∧
        (∀ p ∈ A, p.Prime ∧ (D ^ ((83:ℝ)/250) : ℝ) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ D ^ ((3321:ℝ)/10000)) := by
    filter_upwards [exists_B_A_eventually_k7q2, Filter.eventually_ge_atTop (max D0 2)]
      with D hD hge
    exact ⟨hge, hD⟩
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hev
  let D : ℝ := max t (max D0 2)
  have hDge : max D0 2 ≤ D := le_max_right _ _
  have hDt : t ≤ D := le_max_left _ _
  have hD0le : D0 ≤ D := by
    have : D0 ≤ max D0 2 := le_max_left _ _
    linarith
  have hD2 : (2:ℝ) ≤ D := le_trans (le_max_right D0 2) hDge
  have hD1 : 1 < D := by linarith
  obtain ⟨_, B, A, hBcard, hAcard, hB, hA⟩ := ht D hDt
  have hDpos : 0 < D := by linarith
  have hBAorder : ∀ b ∈ B, ∀ a ∈ A, b < a := by
    intro b hb a ha
    have hupB : (b:ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB b hb).2.2
    have hloA : D ^ ((83:ℝ)/250) ≤ (a:ℝ) := (hA a ha).2.1
    have hlt : D ^ ((1671:ℝ)/10000) < D ^ ((83:ℝ)/250) :=
      Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
    have : (b:ℝ) < (a:ℝ) := by linarith
    exact_mod_cast this
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have := hBAorder p hpB p hpA
    exact lt_irrefl p this
  have hBAdisj : Disjoint B A := hABdisj.symm
  let PP : Finset ℕ := B ∪ A
  let g : ℕ → ℝ := fun p => if p ∈ B then 1/73 else if p ∈ A then 1/124 else 0
  have hgB : ∀ p ∈ B, g p = 1/73 := by
    intro p hp; simp [g, hp]
  have hnotBofA : ∀ p ∈ A, p ∉ B := by
    intro p hpA hpB
    exact (Finset.disjoint_left.mp hABdisj) hpA hpB
  have hgA : ∀ p ∈ A, g p = 1/124 := by
    intro p hp
    have hnp : p ∉ B := hnotBofA p hp
    simp [g, hp, hnp]
  have hPPprime : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D := by
    intro p hp
    rw [show PP = B ∪ A from rfl, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · refine ⟨(hB p hpB).1, ?_⟩
      have hup : (p:ℝ) ≤ D ^ ((1671:ℝ)/10000) := (hB p hpB).2.2
      have hlt : D ^ ((1671:ℝ)/10000) < Real.sqrt D := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
      linarith
    · refine ⟨(hA p hpA).1, ?_⟩
      have hup : (p:ℝ) ≤ D ^ ((3321:ℝ)/10000) := (hA p hpA).2.2
      have hlt : D ^ ((3321:ℝ)/10000) < Real.sqrt D := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
      linarith
  have hPPg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    rw [show PP = B ∪ A from rfl, Finset.mem_union] at hp
    rcases hp with hpB | hpA
    · have hgv : g p = 1/73 := hgB p hpB
      rw [hgv]; norm_num
    · have hgv : g p = 1/124 := hgA p hpA
      rw [hgv]; norm_num
  have hA2 := prod_bound_k7q2 hD1 hBcard hAcard hB hA g hgB hgA
  have htail := hD0 D hD0le PP hPPprime g hPPg hA2
  have hLB := LHS_ge_V_sum_k7q2 hD1 hBcard hAcard hB hA hBAorder g hgB hgA
  have hVnonneg : (0:ℝ) ≤ ((72:ℝ)/73)^50 * ((123:ℝ)/124)^50 := by positivity
  have hVpos : (0:ℝ) < ((72:ℝ)/73)^50 * ((123:ℝ)/124)^50 := by positivity
  have hS35 := S_lower_k7q2
  have hLB35 : (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) * (35/100) ≤
      ∑ q ∈ B ∪ A, (∏ p ∈ (B ∪ A).filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (((B ∪ A).filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ)^3) ∧ T ≠ ∅)), ∏ p ∈ T, g p) := by
    have h1 : (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) * (35/100) ≤
        (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
          ((∑ i : Fin 50,
              ((73:ℝ)/72)^(50 - i.val) * ((124:ℝ)/123)^50 * (1/73) *
                ((50 * 49 / 2 : ℝ) * (1/124)^2 +
                  (50 : ℝ) * (((49 - i.val : ℕ) : ℝ)) * (1/124) * (1/73))) +
           (∑ j : Fin 50,
              ((124:ℝ)/123)^(50 - j.val) * (1/124) *
                (((((49 - j.val : ℕ) : ℝ)) * ((((49 - j.val : ℕ) : ℝ)) - 1) / 2) *
                  (1/124)^2))) := by
      exact mul_le_mul_of_nonneg_left hS35 hVnonneg
    exact le_trans h1 hLB
  -- rewrite target RHS product V into explicit
  have hVeq : ∏ p ∈ PP, (1 - g p) = ((72:ℝ)/73)^50 * ((123:ℝ)/124)^50 := by
    rw [show PP = B ∪ A from rfl, Finset.prod_union hBAdisj]
    have hprodB : ∏ p ∈ B, (1 - g p) = ((72:ℝ)/73)^50 := by
      calc ∏ p ∈ B, (1 - g p) = ∏ p ∈ B, ((72:ℝ)/73) := by
            apply Finset.prod_congr rfl
            intro p hp; rw [hgB p hp]; norm_num
        _ = ((72:ℝ)/73)^#B := by rw [Finset.prod_const]
        _ = ((72:ℝ)/73)^50 := by rw [hBcard]
    have hprodA : ∏ p ∈ A, (1 - g p) = ((123:ℝ)/124)^50 := by
      calc ∏ p ∈ A, (1 - g p) = ∏ p ∈ A, ((123:ℝ)/124) := by
            apply Finset.prod_congr rfl
            intro p hp; rw [hgA p hp]; norm_num
        _ = ((123:ℝ)/124)^#A := by rw [Finset.prod_const]
        _ = ((123:ℝ)/124)^50 := by rw [hAcard]
    rw [hprodB, hprodA]
  rw [hVeq] at htail
  have hle : (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) * (35/100) ≤
      (((72:ℝ)/73)^50 * ((123:ℝ)/124)^50) *
        (Real.exp Real.eulerMascheroniConstant - 3/2 + 2 * (1/1000) / 3) :=
    le_trans hLB35 htail
  have hCc : (35/100 : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant - 3/2 + 2 * (1/1000) / 3 := by
    exact le_of_mul_le_mul_left hle hVpos
  have hExp := exp_gamma_lt_k7q2
  norm_num at hCc ⊢
  linarith

end LeanLab.Cai2002
