import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.AffinePhase553
import LeanLab.ExceptionalSet.BrudernPerelliExplicit

/-! Uniform estimates for translated subintervals in Brüdern and Perelli.
AI wrote the Lean code. Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task753

open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539.KaracubaSplit
open Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F F_mono)
open scoped Topology

/-- The derivative estimate for any subinterval of the dyadic interval.
P0082 Lemma 10, pages 370 and 371, using prefixes in Karacuba Theorem 1. -/
theorem karacuba_subinterval753 (θ Θ Θ₀ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hΘ : 0 < Θ) (hΘθ : Θ < θ)
    (hθΘ₀ : θ < Θ₀) (hΘ₀ : Θ₀ < 1) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ (f : ℝ → ℝ) (k : ℕ), KClass N θ Θ Θ₀ δ f k → 2 ≤ δ * k →
      ∀ u v : ℕ, N ≤ u → v ≤ 2 * N →
        ‖∑ n ∈ Finset.Ioc u v, eC (f n)‖ ≤ B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  obtain ⟨A, γ, hA, hγ, hKb⟩ := karacubaThm1Named_proved (δ / 2) Θ₀ θ Θ ((Θ₀ - θ) / 2)
    (by positivity) (by linarith) (by linarith) hΘ (by linarith) (by linarith) hΘ₀ (by linarith)
  let c := min γ 1
  have hc : 0 < c := lt_min hγ zero_lt_one
  refine ⟨2 * (A + 1), c, by positivity, hc, ?_⟩
  intro N hN f k hK hbudget u v hu hv
  obtain ⟨hk3, hsm, hder, S, hSsub, hScard, hSb⟩ := hK
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let T := S.erase 1
  have hcard : S.card ≤ T.card + 1 := by
    by_cases hS1 : 1 ∈ S
    · exact (Finset.card_erase_add_one hS1).symm.le
    · simp [T, hS1]
  have hcardR : (S.card : ℝ) ≤ T.card + 1 := by exact_mod_cast hcard
  have hTcard : δ / 2 * n ≤ T.card := by
    push_cast at hbudget hScard
    nlinarith only [hbudget, hScard, hcardR, hδ]
  have hI : Set.Icc (N : ℝ) (N + N) = Set.Icc (N : ℝ) (2 * N) := by rw [two_mul]
  have hKH : KarHyp (δ / 2) Θ₀ θ Θ N N n f T := by
    refine ⟨?_, ?_, ?_, hTcard, ?_⟩
    · rw [hI]
      exact hsm
    · rw [hI]
      exact hder
    · intro s hs
      obtain ⟨hne, hsS⟩ := Finset.mem_erase.mp hs
      obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp (hSsub hsS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s hs x hx
      rw [hI] at hx
      exact hSb s (Finset.mem_erase.mp hs).2 x hx
  let X : ℝ := (N : ℝ) ^ (1 - c / ((n + 1 : ℕ) : ℝ) ^ 2)
  have hX : 1 ≤ X := by
    apply Real.one_le_rpow hNr
    rw [sub_nonneg, div_le_one (by positivity)]
    push_cast
    have hc1 : c ≤ 1 := min_le_right _ _
    nlinarith only [hc1, hn1]
  have hexp : (N : ℝ) ^ (1 - γ / (n : ℝ) ^ 2) ≤ X := by
    apply Real.rpow_le_rpow_of_exponent_le hNr
    have h1 : c / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ γ / ((n + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : γ / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ γ / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left hγ.le (by positivity)
      push_cast
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  let g (x : ℕ) := eC (f x)
  have hpref (w : ℕ) (hNw : N ≤ w) (hw : w ≤ 2 * N) :
      ‖∑ x ∈ Finset.Icc N w, g x‖ ≤ (A + 1) * X := by
    have hset : Finset.Icc N w = insert w (Finset.Ico N w) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hpre : ‖∑ x ∈ Finset.Ico N w, g x‖ ≤ A * X := by
      rcases eq_or_lt_of_le hNw with he | hlt
      · rw [← he, Finset.Ico_self, Finset.sum_empty, norm_zero]
        positivity
      have hp := hKb N N n hN hn2 f T hKH (w - N) (by omega) (by omega)
      have he : N + (w - N) = w := by omega
      rw [he] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left hexp hA.le)
    rw [hset, Finset.sum_insert (by simp)]
    refine (norm_add_le _ _).trans ?_
    have hu : ‖g w‖ = 1 := norm_eC _
    rw [hu]
    nlinarith [hpre]
  by_cases huv : u ≤ v
  · have hNvu := hu.trans huv
    have hd : Disjoint (Finset.Icc N u) (Finset.Ioc u v) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (not_lt_of_ge (Finset.mem_Icc.mp hx).2) (Finset.mem_Ioc.mp hy).1
    have hunion : Finset.Icc N u ∪ Finset.Ioc u v = Finset.Icc N v := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hsplit := Finset.sum_union (f := g) hd
    rw [hunion] at hsplit
    have heq : (∑ x ∈ Finset.Ioc u v, g x) =
        (∑ x ∈ Finset.Icc N v, g x) - ∑ x ∈ Finset.Icc N u, g x := by
      linear_combination -hsplit
    change ‖∑ x ∈ Finset.Ioc u v, g x‖ ≤ 2 * (A + 1) * X
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    have hsum := add_le_add (hpref v hNvu hv) (hpref u hu (huv.trans hv))
    linarith
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    positivity

/-- Frequency margins absorb dilation by a factor of three.
Brüdern and Perelli, page 377, from the logarithmic scale ratios. -/
private theorem frequency_scale753 (γ p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → F γ (3 * M) ^ p ≤ F γ M ^ q := by
  have ht := log_scale_rpow_ratio_tendsto γ 3 (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_order.1 ht).2 (q / p) ((lt_div_iff₀ hp).2 (by simpa using hpq)))
  refine ⟨max 2 ⌈m⌉₊, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hMm : m ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hM))
  have hL : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hpower : Real.log (M : ℝ) * Real.log M ^ (γ - 1) = Real.log M ^ γ := by
    nth_rw 1 [← Real.rpow_one (Real.log (M : ℝ))]
    rw [← Real.rpow_add hL, add_sub_cancel]
  have hratio := hm M hMm
  rw [div_div, hpower, lt_div_iff₀ hp, div_mul_eq_mul_div,
    div_lt_iff₀ (Real.rpow_pos_of_pos hL γ)] at hratio
  simpa only [F, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp, mul_comm q] using hratio.le

/-- Brüdern and Perelli Theorem 2 on each subinterval with a real linear twist.
Pages 354, 370, 371 and 377. The twist preserves derivatives of order at least two. -/
theorem brudern_perelli_twisted_subinterval753 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (c C : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hC0 : 0 < C) (hC1 : C < γ - 1) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
      ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
        ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n + β * n)‖ ≤
          A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  let c₁ := (1 + c) / 2
  let C₁ := (γ - 1 + C) / 2
  have hcc₁ : c < c₁ := by dsimp [c₁]; linarith
  have hCC₁ : C < C₁ := by dsimp [C₁]; linarith
  have hc₁0 : 0 < c₁ := hc0.trans hcc₁
  have hc₁1 : c₁ < 1 := by dsimp [c₁]; linarith
  have hC₁0 : 0 < C₁ := hC0.trans hCC₁
  have hC₁1 : C₁ < γ - 1 := by dsimp [C₁]; linarith
  let θ := min (1 / 4 : ℝ) ((γ - 1 - C₁) / (2 * γ))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθ1 : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθC : 1 + C₁ < γ * (1 - θ) := by
    have hγθ : γ * θ ≤ (γ - 1 - C₁) / 2 := by
      calc
        γ * θ ≤ γ * ((γ - 1 - C₁) / (2 * γ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = (γ - 1 - C₁) / 2 := by field_simp
    nlinarith
  let δ := deltaK c₁ θ
  have hd1 : 1 / (1 - θ / 2) < 1 / (1 - θ) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hd2 : 1 / (1 - θ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hd3 : 0 < 1 / (1 - θ / 2) := by apply div_pos one_pos; linarith
  have hδ0 : 0 < δ := by
    dsimp [δ, deltaK]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc₁1)) (sub_pos.mpr hd1)
  have hδ1 : δ < 1 := by
    dsimp [δ, deltaK]
    have : (1 - c₁) * (1 / (1 - θ) - 1 / (1 - θ / 2)) < 2 := by nlinarith
    nlinarith
  obtain ⟨B, b, hB, hb, hsub⟩ := karacuba_subinterval753 θ (θ / 2) (3 / 4) (δ / 2)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
  obtain ⟨-, -, -, -, -, h16a, h16b⟩ := section8_derivative_inputs
  obtain ⟨M₀, hM₀⟩ := classMembership_of_leaves h16a h16b γ c₁ C₁ θ
    h1 h2 hc₁0 hc₁1 hC₁0 hC₁1 hθ0 hθ1 hθC
  obtain ⟨M₁, hM₁⟩ := frequency_scale753 γ c c₁ hc0 hcc₁
  obtain ⟨M₂, hM₂⟩ := frequency_scale753 γ C C₁ hC0 hCC₁
  have hlim : Tendsto (fun M : ℕ => Real.log (M : ℝ) ^ (γ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < γ - 1)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (4 / (9 * δ)))
  let κ := b / 200
  have hκ : 0 < κ := by positivity
  obtain ⟨N₀, hN₀⟩ := leaf_T2_large_one γ κ h1 h2
  let L := 3 + M₀ + M₁ + M₂ + M₃
  let Nstar := N₀ + 2 * L
  obtain ⟨B₀, hB₀⟩ := leaf_T2_small γ κ Nstar
  refine ⟨κ, max B₀ (B + 1), hκ, (by positivity : 0 ≤ max B₀ (B + 1)), ?_⟩
  intro N hN u v hu hv α hlo hhi β
  let E := (N : ℝ) * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))
  have hE : 0 ≤ E := by positivity
  by_cases hbig : Nstar ≤ N
  · let M := N / 2
    have hML : L ≤ M := by dsimp [Nstar, M] at *; omega
    have hM3 : 3 ≤ M := by dsimp [L] at hML; omega
    have hMN : M ≤ N := by dsimp [M]; omega
    have hN3M : N ≤ 3 * M := by dsimp [M] at *; omega
    have hN2M : 2 * M ≤ N := by dsimp [M]; omega
    have hN2M' : N ≤ 2 * M + 1 := by dsimp [M]; omega
    have hFpos : 0 < F γ N ^ (-c) := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hα : 0 < |α| := hFpos.trans_le hlo
    have hmono := F_mono (show 0 < γ by linarith) hN hN3M
    have hlo' : F γ (2 * (M : ℝ)) ^ (-c₁) ≤ |α| := by
      apply le_trans _ hlo
      have hF2 : 0 < F γ (2 * (M : ℝ)) := Real.exp_pos _
      have hFN : 0 < F γ N := Real.exp_pos _
      rw [Real.rpow_neg hF2.le, Real.rpow_neg hFN.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hFN _) ?_
      calc
        F γ N ^ c ≤ F γ (3 * (M : ℝ)) ^ c := by
          apply Real.rpow_le_rpow (Real.exp_pos _).le _ hc0.le
          exact_mod_cast hmono
        _ ≤ F γ M ^ c₁ := hM₁ M (by dsimp [L] at hML; omega)
        _ ≤ F γ (2 * (M : ℝ)) ^ c₁ := by
          apply Real.rpow_le_rpow (Real.exp_pos _).le _ hc₁0.le
          exact_mod_cast (F_mono (show 0 < γ by linarith) (show 1 ≤ M by omega)
            (show M ≤ 2 * M by omega))
    have hhi' : |α| ≤ F γ M ^ C₁ := calc
      |α| ≤ F γ N ^ C := hhi
      _ ≤ F γ (3 * (M : ℝ)) ^ C := by
        apply Real.rpow_le_rpow (Real.exp_pos _).le _ hC0.le
        exact_mod_cast hmono
      _ ≤ F γ M ^ C₁ := hM₂ M (by dsimp [L] at hML; omega)
    obtain ⟨hK, hk, hk10⟩ := hM₀ M (by dsimp [L] at hML; omega) |α| hα hlo' hhi'
    have hbudget : 4 ≤ δ * kN γ M := by
      have hlarge := hM₃ M (by dsimp [L] at hML; omega)
      have hmul := (div_le_iff₀ (mul_pos (by norm_num) hδ0)).mp hlarge
      have hfloor : 9 * Real.log M ^ (γ - 1) ≤ (kN γ M : ℝ) := by
        simpa only [kN, Nat.cast_add, Nat.cast_one] using
          (Nat.lt_floor_add_one (9 * Real.log M ^ (γ - 1))).le
      have := mul_le_mul_of_nonneg_left hfloor hδ0.le
      nlinarith
    let β' := if 0 ≤ α then β else -β
    let w := min v (2 * M)
    have hphase : KClass M θ (θ / 2) (3 / 4) (δ / 2)
        (fun x => |α| * F γ x + β' * x) (kN γ M) := by
      simpa only [add_zero] using
        AffinePhase553.KClass_add_affine M (kN γ M) θ (θ / 2) (3 / 4) δ
          (fun x => |α| * F γ x) β' 0 hK (by linarith)
    have hprefix := hsub M (by omega) (fun x => |α| * F γ x + β' * x) (kN γ M)
      hphase (by nlinarith only [hbudget]) u w hu (min_le_right _ _)
    have hconvert := leaf_T2_conv γ b h1 hb M (by omega) (kN γ M) hk hk10
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hlog : Real.log (N : ℝ) ≤ 2 * Real.log M := by
      have hNsq : (N : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (show N ≤ M ^ 2 by nlinarith)
      calc
        Real.log (N : ℝ) ≤ Real.log ((M : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hN) hNsq
        _ = 2 * Real.log M := by rw [Real.log_pow]; norm_num
    have hp : 0 ≤ 3 - 2 * γ := by linarith
    have hpow : Real.log N ^ (3 - 2 * γ) ≤ 2 * Real.log M ^ (3 - 2 * γ) := calc
      Real.log N ^ (3 - 2 * γ) ≤ (2 * Real.log M) ^ (3 - 2 * γ) :=
        Real.rpow_le_rpow hlogN hlog hp
      _ = (2 : ℝ) ^ (3 - 2 * γ) * Real.log M ^ (3 - 2 * γ) :=
        Real.mul_rpow (by norm_num) hlogM
      _ ≤ 2 * Real.log M ^ (3 - 2 * γ) := by
        have hp2 : (2 : ℝ) ^ (3 - 2 * γ) ≤ 2 := calc
          (2 : ℝ) ^ (3 - 2 * γ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg hlogM _)
    have hcompare : (M : ℝ) * Real.exp (-(b / 100) * Real.log M ^ (3 - 2 * γ)) ≤ E := by
      refine mul_le_mul (by exact_mod_cast hMN) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (by positivity)
      dsimp [κ]
      nlinarith only [mul_le_mul_of_nonneg_left hpow hb.le]
    let g (n : ℕ) := eC (|α| * F γ n + β' * n)
    have hnorm : ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n + β * n)‖ =
        ‖∑ n ∈ Finset.Ioc u v, g n‖ := by
      by_cases ha : 0 ≤ α
      · simp [g, β', abs_of_nonneg ha, ha]
      · have hsum : (∑ n ∈ Finset.Ioc u v, eC (α * F γ n + β * n)) =
            (starRingEnd ℂ) (∑ n ∈ Finset.Ioc u v, g n) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← eC_neg]
          simp only [β', ha, ite_false, abs_of_neg (lt_of_not_ge ha)]
          congr 1
          ring
        rw [hsum, Complex.norm_conj]
    have hsum : ‖∑ n ∈ Finset.Ioc u v, g n‖ ≤ ‖∑ n ∈ Finset.Ioc u w, g n‖ + 1 := by
      by_cases hcut : v ≤ 2 * M
      · simp [w, min_eq_left hcut]
      · have hw : w = 2 * M := min_eq_right (by omega)
        have hv' : v = w + 1 := by omega
        by_cases huv : u ≤ w
        · have hset : Finset.Ioc u v = insert v (Finset.Ioc u w) := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_Ioc]
            omega
          rw [hset, Finset.sum_insert (by simp [Finset.mem_Ioc]; omega), add_comm]
          simpa only [g, norm_eC] using norm_add_le (∑ n ∈ Finset.Ioc u w, g n) (g v)
        · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
          positivity
    have hone : 1 ≤ E := hN₀ N (by dsimp [Nstar] at hbig; omega)
    rw [hnorm]
    calc
      ‖∑ n ∈ Finset.Ioc u v, g n‖ ≤ ‖∑ n ∈ Finset.Ioc u w, g n‖ + 1 := hsum
      _ ≤ B * E + E :=
        add_le_add (hprefix.trans (mul_le_mul_of_nonneg_left (hconvert.trans hcompare) hB.le)) hone
      _ = (B + 1) * E := by ring
      _ ≤ max B₀ (B + 1) * E := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
      _ = max B₀ (B + 1) * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := (mul_assoc _ _ _).symm
  · have hsmall := hB₀ N hN (lt_of_not_ge hbig)
    have htriv : ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n + β * n)‖ ≤ (N : ℝ) + 1 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_eC, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show v - u ≤ N + 1 by omega)
    exact htriv.trans (hsmall.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE))

end LeanLab.ExceptionalSet.Task753
