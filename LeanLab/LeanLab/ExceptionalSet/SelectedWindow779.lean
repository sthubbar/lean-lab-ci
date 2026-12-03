import LeanLab.ExceptionalSet.SmallConductorCount779
import LeanLab.ExceptionalSet.SelectedCases779

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter Finset
open BrudernPerelli1998 (F)
open U1539 (R1 calE nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open Decomp527a (divisorError)

/-- P0082 pages 363 and 364, display 22. For each selected nontrivial
conductor, the large gcd indices in the actual floor window have any fixed
logarithmic saving. AI wrote the Lean code. Goldbach is open. -/
theorem selected_large_gcd_window_log_count (γ a t : ℝ)
    (h1 : 1 < γ) (h2 : γ < 3 / 2) (ha : 0 < a) (ht : 0 < t) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let P := F γ N ^ (6 * δ)
        ∀ r : ℕ, 1 < r → (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            (((window γ N).filter (fun n =>
              (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ))).card : ℝ) ≤
                K * N * Real.log P ^ (-t) := by
  obtain ⟨κs, S, hκs, hS, hsmall⟩ := small_conductor_large_gcd_log_count γ a t h1 h2 ha ht
  obtain ⟨δg, hδg, hlarge⟩ := Task767.large_gcd_count γ h1 h2
  refine ⟨min δg (1 / 12), lt_min hδg (by norm_num), fun δ hδ hd => ?_⟩
  obtain ⟨hdg, hd12⟩ := lt_min_iff.mp hd
  obtain ⟨κg, hκg, hlarge⟩ := hlarge δ hδ hdg
  let κ := min κs κg
  have hκ : 0 < κ := lt_min hκs hκg
  obtain ⟨B, hB, Ng, hlarge⟩ := hlarge κ hκ (min_le_right _ _)
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp
    (fixed_log_saving_below_exception_scale γ δ κ t 1 h2 hδ hκ one_pos)
  refine ⟨max S B, lt_max_of_lt_left hS, max 16 (max Ng Ne), ?_⟩
  intro N hN P r hr hrP hsel j hj
  obtain ⟨h16, hrest⟩ := max_le_iff.mp hN
  obtain ⟨hNg, hNe'⟩ := max_le_iff.mp hrest
  have hlogN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hX : 1 < F γ N := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlogN _)
  have hP : 1 < P := Real.one_lt_rpow hX (by positivity)
  have hL := Real.log_pos hP
  have hK {v : ℝ} (hv : v ≤ max S B) : v * N * Real.log P ^ (-t) ≤
      max S B * N * Real.log P ^ (-t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity))
      (Real.rpow_nonneg hL.le _)
  by_cases hcut : (r : ℝ) ≤ calE γ κs N ^ (1 / 7 : ℝ)
  · have hPX : P ≤ F γ N ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
    have hc := hsmall N (by omega) P hP r hr (hrP.trans hPX) hcut hsel j
    apply le_trans _ (hc.trans (hK (le_max_left _ _)))
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ (Decomp371a.window_subset_Ioc γ h1 N h16))
  · have hEpos : 0 < calE γ κ N := Real.exp_pos _
    have hE : calE γ κ N ≤ calE γ κs N := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hlogN.le _))
    have hlarger := (Real.rpow_le_rpow hEpos.le hE (by norm_num : 0 ≤ (1 / 7 : ℝ))).trans_lt
      (lt_of_not_ge hcut)
    have hc := hlarge N hNg r (by omega) hrP hlarger j hj
    have he : calE γ κ N ^ (-(1 / 12 : ℝ)) ≤ Real.log P ^ (-t) := by
      rw [Real.rpow_neg hEpos.le, Real.rpow_neg hL.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL _) (by simpa [P] using (hNe N hNe').le)
    exact hc.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans (hK (le_max_right _ _)))

/-- P0082 pages 362 to 364, the even coefficient in the proof of Lemma 7.
Outside an exceptional set with any fixed logarithmic saving the
coefficient exceeds a fixed positive multiple of X. -/
theorem even_major_log_exception_count (γ t : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (ht : 0 < t) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let X := F γ N
        let P := X ^ (6 * δ)
        ∀ j : ℤ, (j = 0 ∨ j = 1) →
          ((((window γ N).filter (fun n => Even (nu γ n + j) ∧ ((nu γ n + j : ℤ) : ℝ) ≤ X)).filter
            (fun n => (R1 P X (nu γ n + j)).re < c * X)).card : ℝ) ≤
              K * N * Real.log P ^ (-t) := by
  classical
  obtain ⟨a, ha, hchoose⟩ := leaf_selected_real_zero
  obtain ⟨δa, hδa, habs⟩ := leaf_absent_selected_F2975 γ h1 h2 a ha
  obtain ⟨δs, hδs, hsmall⟩ := PrimeProduct750.selected_small_gcd_major_lower_task750 a ha
  obtain ⟨δg, hδg, hgcd⟩ := selected_large_gcd_window_log_count γ a t h1 h2 ha ht
  obtain ⟨δm, hδm, hmean⟩ := Task767.divisor_error_mean γ h1 h2
  refine ⟨min δa (min δs (min δg δm)), lt_min hδa (lt_min hδs (lt_min hδg hδm)), fun δ hδ hd => ?_⟩
  obtain ⟨hda, hds, hdg, hdm⟩ := by simpa only [lt_min_iff] using hd
  obtain ⟨κa, hκa, habs⟩ := habs δ hδ hda
  obtain ⟨ca, Aa, hca, hAa, Na, habs⟩ := habs κa hκa le_rfl
  obtain ⟨cs, As, Xs, hcs, hAs, hsmall⟩ := hsmall δ hδ hds
  obtain ⟨K, hK, Ng, hgcd⟩ := hgcd δ hδ hdg
  obtain ⟨κ, hκ, hmean⟩ := hmean δ hδ hdm
  obtain ⟨C, hC, Nm, hmean⟩ := hmean κ hκ le_rfl
  let c := min ca cs
  let A := max Aa As
  have hc : 0 < c := lt_min hca hcs
  have hA : 0 < A := lt_max_of_lt_left hAa
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hPtop := (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  refine ⟨c / 2, K + 2 * A * C / c, by positivity, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop Na, eventually_ge_atTop Ng, eventually_ge_atTop Nm,
    eventually_ge_atTop 2, hF.eventually_ge_atTop (max Xs 2), hPtop.eventually_ge_atTop 2,
    fixed_log_saving_below_exception_scale γ δ κ t 1 h2 hδ hκ one_pos] with N hNa hNg hNm hN hXg hP2 hcomp
  intro X P j hj
  obtain ⟨hXs, hX2⟩ := max_le_iff.mp hXg
  change 2 ≤ X at hX2
  change 2 ≤ P at hP2
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < P by linarith)
  let L := Real.log P ^ (-t)
  have hL : 0 < L := Real.rpow_pos_of_pos hlog _
  let E := calE γ κ N
  have hE : 1 ≤ E := Real.one_le_exp
    (mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _))
  have hEpos : 0 < E := Real.exp_pos _
  have hEL : E ^ (-(1 / 2 : ℝ)) ≤ L := by
    apply (Real.rpow_le_rpow_of_exponent_le hE (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 12 : ℝ))).trans
    dsimp only [L]
    rw [Real.rpow_neg hEpos.le, Real.rpow_neg hlog.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog _) (by simpa [P, X, E] using hcomp.le)
  obtain ⟨r, hr, hrP, hsel⟩ := hchoose P hP2
  let s := (window γ N).filter (fun n => Even (nu γ n + j) ∧ ((nu γ n + j : ℤ) : ℝ) ≤ X)
  let g := fun n => divisorError r P (nu γ n + j)
  let rare := if r = 1 then ∅ else (window γ N).filter
    (fun n => (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ))
  have hg : ∀ n : ℕ, 0 ≤ g n := fun n => Decomp527a.divisorError_nonneg r P _ (by linarith)
  have hsum : ∑ n ∈ s, g n ≤ C * L * N := by
    calc
      _ ≤ ∑ n ∈ window γ N, g n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hg n)
      _ ≤ C * N * E ^ (-(1 / 2 : ℝ)) := hmean N hNm r hr hrP j hj
      _ ≤ C * N * L := mul_le_mul_of_nonneg_left hEL (by positivity)
      _ = _ := by ring
  have hrare : (rare.card : ℝ) ≤ K * L * N := by
    dsimp only [rare]
    split_ifs with hr1
    · simp only [card_empty, Nat.cast_zero]
      positivity
    · have h := hgcd N hNg r (by omega) hrP hsel j hj
      change _ ≤ K * N * L at h
      exact h.trans_eq (by ring)
  have hpoint (n : ℕ) (hn : n ∈ s) (hnot : n ∉ rare) :
      c * X ≤ (R1 P X (nu γ n + j)).re + A * X * g n := by
    obtain ⟨hnw, hev, hm⟩ := mem_filter.mp hn
    have lift {v B : ℝ} (hv : c ≤ v) (hB : B ≤ A)
        (hb : v * X ≤ (R1 P X (nu γ n + j)).re + B * X * g n) :
        c * X ≤ (R1 P X (nu γ n + j)).re + A * X * g n :=
      (mul_le_mul_of_nonneg_right hv hX.le).trans (hb.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hX.le) (hg n))))
    by_cases hr1 : r = 1
    · exact lift (min_le_left _ _) (le_max_left _ _) (habs N hNa r hr hrP hsel j hj n hnw hev hm hr1)
    · have hlow : (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ) / 24 := by
        by_contra! h
        exact hnot (by simpa [rare, hr1] using (And.intro hnw h))
      have hfloor := (mem_filter.mp hnw).2.1
      have hmlo : X / 2 < ((nu γ n + j : ℤ) : ℝ) := by
        rcases hj with rfl | rfl
        · simpa only [add_zero] using hfloor
        · push_cast
          linarith
      exact lift (min_le_right _ _) (le_max_right _ _)
        (hsmall X hXs (by linarith) r hr hrP hsel _ hmlo hm hev hlow)
  have h := Supply465.count_coefficient s rare (fun n => (R1 P X (nu γ n + j)).re) g
    c A (C * L) (K * L) X 1 N hc hA (by positivity) hX le_rfl (fun n _ => hg n)
    (by simpa using hsum) (by simpa using hrare) (fun n hn hh => by simpa using hpoint n hn hh)
  simp only [Real.one_rpow, mul_one] at h
  exact h.trans_eq (by dsimp only [L]; ring)

/-- P0082 pages 362 to 364, Lemmas 6 and 7. On the floor window the two
adjacent coefficients together exceed a fixed positive multiple of X
outside a set with any fixed logarithmic saving. -/
theorem adjacent_major_log_exception_count (γ t : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (ht : 0 < t) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        let X := F γ N
        let P := X ^ (6 * δ)
        (((window γ N).filter (fun n =>
          (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < c * X)).card : ℝ) ≤
            K * N * Real.log P ^ (-t) := by
  classical
  obtain ⟨δe, hδe, heven⟩ := even_major_log_exception_count γ t h1 h2 ht
  obtain ⟨δo, hδo, hodd⟩ := U1539.KaracubaSplit.lemma6_proved γ h1 h2
  refine ⟨min δe δo, lt_min hδe hδo, fun δ hδ hd => ?_⟩
  obtain ⟨hde, hdo⟩ := lt_min_iff.mp hd
  obtain ⟨c, K, hc, hK, Ne, heven⟩ := heven δ hδ hde
  obtain ⟨κ, B, hκ, No, hodd⟩ := hodd δ hδ hdo
  have hlim : Tendsto (fun N : ℕ => B * calE γ κ N ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 8 : ℝ))).comp
      (calE_tendsto_s134 γ h2 κ hκ)).const_mul B
  refine ⟨c / 2, 2 * K + 1 + |B|, by positivity, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop Ne, eventually_ge_atTop No, eventually_ge_atTop 16,
    hlim.eventually_lt_const (half_pos hc),
    fixed_log_saving_below_exception_scale γ δ κ t 1 h2 hδ hκ one_pos,
    fixed_log_saving_below_exception_scale γ δ 1 t 1 h2 hδ one_pos one_pos] with N hNe hNo hN hlimN hκscale h1scale
  let X := F γ N
  let P := X ^ (6 * δ)
  let L := Real.log P ^ (-t)
  let T := c / 2 * X
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hX1 : 1 < X := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlN _)
  have hX : 0 < X := zero_lt_one.trans hX1
  have hLP : 0 < Real.log P := Real.log_pos (Real.one_lt_rpow hX1 (by positivity))
  have hscale (k : ℝ) (h : 1 * Real.log P ^ t < calE γ k N ^ (1 / 12 : ℝ)) :
      calE γ k N ^ (-(1 / 12 : ℝ)) ≤ L := by
    dsimp only [L]
    rw [Real.rpow_neg (show 0 ≤ calE γ k N from (Real.exp_pos _).le), Real.rpow_neg hLP.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLP _) (by simpa using h.le)
  have hone : 1 ≤ N * L :=
    (Supply465.one_le_count_scale γ 1 h1 zero_le_one le_rfl N (by omega)).trans
      (mul_le_mul_of_nonneg_left (hscale 1 h1scale) (by positivity))
  let w := window γ N
  let f := fun n => R1 P X (Adjacent446.evenAdjacent γ n)
  let g := fun n => R1 P X (U1539.nuOdd γ n)
  let bad := fun j : ℤ => ((w.filter (fun n => Even (nu γ n + j) ∧ ((nu γ n + j : ℤ) : ℝ) ≤ X)).filter
    (fun n => (R1 P X (nu γ n + j)).re < c * X))
  have hbad (j : ℤ) (hj : j = 0 ∨ j = 1) : ((bad j).card : ℝ) ≤ K * N * L :=
    heven N hNe j hj
  have hesub : w.filter (fun n => (f n).re < c * X) ⊆ (bad 0 ∪ bad 1) ∪ {N} := by
    intro n hn
    obtain ⟨hw, hf⟩ := mem_filter.mp hn
    by_cases hnN : n = N
    · exact mem_union_right _ (mem_singleton.mpr hnN)
    · apply mem_union_left
      have hnlt := lt_of_le_of_ne (Decomp371a.window_upper γ h1 N (by omega) n hw) hnN
      by_cases he : Even (nu γ n)
      · apply mem_union_left
        have hx := Supply465.adjacent_le_X γ h1 N n hN hw hnlt 0 (by norm_num)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, by simpa using he, by simpa using hx⟩,
          by simpa [f, Adjacent446.evenAdjacent, he] using hf⟩
      · apply mem_union_right
        have hx := Supply465.adjacent_le_X γ h1 N n hN hw hnlt 1 (by norm_num)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, Int.even_add_one.mpr he, by exact_mod_cast hx⟩,
          by simpa [f, Adjacent446.evenAdjacent, he] using hf⟩
  have hecard : ((w.filter (fun n => (f n).re < c * X)).card : ℝ) ≤ (2 * K + 1) * N * L := by
    have hnat := (card_le_card hesub).trans (card_union_le _ _)
    have hthree := hnat.trans (Nat.add_le_add_right (card_union_le (bad 0) (bad 1)) _)
    simp only [card_singleton] at hthree
    have hreal := Nat.cast_le (α := ℝ).mpr hthree
    push_cast at hreal
    linarith only [hreal, hbad 0 (Or.inl rfl), hbad 1 (Or.inr rfl), hone]
  let oddBad := (Icc ((N + 1) / 2) N).filter (fun n =>
    B * X * calE γ κ N ^ (-(1 / 8 : ℝ)) < ‖g n‖)
  have hosub : w.filter (fun n => T < ‖g n‖) ⊆ oddBad := by
    intro n hn
    obtain ⟨hw, hg⟩ := mem_filter.mp hn
    have hI := mem_Ioc.mp (Decomp371a.window_subset_Ioc γ h1 N hN hw)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, hI.2⟩, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hlimN.le hX.le
    dsimp only [T] at hg
    linarith only [hmul, hg]
  have hocard : ((w.filter (fun n => T < ‖g n‖)).card : ℝ) ≤ |B| * N * L := by
    have hle : ((w.filter (fun n => T < ‖g n‖)).card : ℝ) ≤ oddBad.card :=
      Nat.cast_le.mpr (card_le_card hosub)
    refine (hle.trans (hodd N hNo)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
      (Real.rpow_nonneg (Real.exp_pos _).le _)).trans
      (mul_le_mul_of_nonneg_left (hscale κ hκscale) (by positivity))
  have hpair := Nat.cast_le (α := ℝ).mpr (Adjacent446.bad_pair_count w f g T)
  push_cast at hpair
  have hsum (n : ℕ) : f n + g n = R1 P X (nu γ n) + R1 P X (nu γ n + 1) :=
    Adjacent446.adjacent_sum (R1 P X) γ n
  simp_rw [hsum, show 2 * T = c * X by dsimp [T]; ring] at hpair
  exact hpair.trans ((add_le_add hecard hocard).trans_eq (by ring))

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
