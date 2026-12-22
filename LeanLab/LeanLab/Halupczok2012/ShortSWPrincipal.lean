import LeanLab.Halupczok2012.ShortSWHuxley
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.U1495PPS

/-!
The principal character case of PP1993 page 45 display 6 and its restriction
to subintervals for display 12.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.ShortSiegelWalfisz

open Filter Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Removing the noncoprime terms from a principal character sum costs at most
their von Mangoldt mass up to the right endpoint. PPS1984 page 531, second display. -/
theorem principal_interval_loss_le {q : ℕ} {N Y : ℝ} (hY : 0 ≤ Y) (hYN : Y ≤ N) :
    ‖(∑ n ∈ kRange (N - Y) Y, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) -
      ((Chebyshev.psi N - Chebyshev.psi (N - Y) : ℝ) : ℂ)‖ ≤
      LeanLab.PNTPort.BV.psiBad N q := by
  have hwin : kRange (N - Y) Y = Ioc ⌊N - Y⌋₊ ⌊N⌋₊ := by
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (sub_nonneg.mpr hYN) hY,
      show N - Y + Y = N by ring]
  have hψ : Chebyshev.psi N - Chebyshev.psi (N - Y) = ∑ n ∈ kRange (N - Y) Y, Λ n := by
    rw [hwin, Chebyshev.psi, Chebyshev.psi,
      ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono (sub_le_self _ hY))]
    ring
  calc
    _ = ∑ n ∈ (kRange (N - Y) Y).filter (fun n => ¬ n.Coprime q), Λ n := by
      rw [hψ, Complex.ofReal_sum, ← sum_sub_distrib]
      simp_rw [show ∀ n : ℕ, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) -
          (Λ n : ℂ) = -(if ¬ n.Coprime q then (Λ n : ℂ) else 0) from by
        intro n
        by_cases hn : n.Coprime q
        · simp [hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)]
        · simp [hn, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hn)]]
      rw [sum_neg_distrib, norm_neg, ← sum_filter, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    _ ≤ _ := by
      rw [LeanLab.PNTPort.BV.psiBad, hwin]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hn, hb⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hhi⟩, hb⟩

/-- PP1993 page 45 display 6 for the principal character of every modulus
in the logarithmic range. CONDITIONAL ON HuxleyPsiInterval. -/
theorem principal_window_of_huxley (huxley : HuxleyPsiInterval)
    {ε D A : ℝ} (hε : 0 < ε) (_hD : 0 < D) (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ log N ^ D →
      ‖(∑ n ∈ kRange (N - Y) Y, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) -
        (Y : ℂ)‖ ≤ K * Y * log N ^ (-A) := by
  obtain ⟨K, hK, hPNT⟩ := psi_interval_of_huxley huxley hε hA
  obtain ⟨Q₀, hQ₀⟩ := eventually_log_rpow_le D (by norm_num : (0 : ℝ) < 7 / 12)
  obtain ⟨R₀, hR₀⟩ := eventually_log_rpow_le (A + 2) (by norm_num : (0 : ℝ) < 7 / 12)
  refine ⟨K + (log 2)⁻¹, by positivity, ?_⟩
  filter_upwards [hPNT, eventually_ge_atTop (exp 1), eventually_ge_atTop Q₀,
    eventually_ge_atTop R₀] with N hPNT hN hNQ hNR Y hY hYN q hq hqD
  have hNpos := (exp_pos 1).trans_le hN
  have hN1 := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hL : 0 < log N := zero_lt_one.trans_le ((le_log_iff_exp_le hNpos).mpr hN)
  have hYlo : N ^ (7 / 12 : ℝ) ≤ Y :=
    (rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hY
  have hYpos := (rpow_pos_of_pos hNpos _).trans_le hYlo
  have hqN := hqD.trans ((hQ₀ N hNQ).trans (hYlo.trans hYN))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq := log_le_log hq0 hqN
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hscale : (log N) ^ 2 ≤ Y * log N ^ (-A) := by
    calc
      _ = log N ^ (A + 2) * log N ^ (-A) := by
        rw [← rpow_add hL, show A + 2 + -A = 2 by ring, rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hR₀ N hNR).trans hYlo) (rpow_nonneg hL.le _)
  have hbad : LeanLab.PNTPort.BV.psiBad N q ≤ (log 2)⁻¹ * (Y * log N ^ (-A)) := by
    refine (LeanLab.PNTPort.BV.psiBad_le hN1 hq).trans ?_
    calc
      _ ≤ log N / log 2 * log N := by gcongr
      _ = (log 2)⁻¹ * log N ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hψ :
      ‖((Chebyshev.psi N - Chebyshev.psi (N - Y) : ℝ) : ℂ) - (Y : ℂ)‖ ≤
        K * Y * log N ^ (-A) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hPNT Y hY hYN
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((principal_interval_loss_le hYpos.le hYN).trans hbad) hψ).trans_eq (by ring))

/-- PP1993 page 46 display 12. Every real subinterval of the short window
has the required principal character bound on the scale of the full window.
CONDITIONAL ON HuxleyPsiInterval. -/
theorem principal_subinterval_of_huxley (huxley : HuxleyPsiInterval)
    {ε D A : ℝ} (hε : 0 < ε) (hD : 0 < D) (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ log N ^ D →
      ∀ u v : ℝ, N - Y ≤ u → u ≤ v → v ≤ N →
      ‖(∑ n ∈ kRange u (v - u), (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) -
        ((v - u : ℝ) : ℂ)‖ ≤ K * Y * log N ^ (-A) := by
  let θ := 7 / 12 + ε / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨K, hK, hmain⟩ := principal_window_of_huxley huxley (half_pos hε) hD hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp hmain
  have hratio := (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop ((2 : ℝ) ^ θ)
  refine ⟨4 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (exp 1), eventually_ge_atTop T, hratio]
    with N hN hTN hratio Y hY hYN q hq hqN u v hu huv hv
  have hNp := (exp_pos 1).trans_le hN
  have hLp := zero_lt_one.trans_le ((le_log_iff_exp_le hNp).mpr hN)
  have hYp := (rpow_pos_of_pos hNp _).trans_le hY
  let X := N + Y
  have hNX : N ≤ X := le_add_of_nonneg_right hYp.le
  have hlog := log_le_log hNp hNX
  have hqX := hqN.trans (rpow_le_rpow hLp.le hlog hD.le)
  have hscale : X ^ θ ≤ Y := by
    calc
      _ ≤ (2 * N) ^ θ :=
        rpow_le_rpow (hNp.le.trans hNX) (by dsimp [X]; linarith only [hYN]) hθ.le
      _ = (2 : ℝ) ^ θ * N ^ θ := mul_rpow (by norm_num) hNp.le
      _ ≤ N ^ (ε / 2) * N ^ θ := mul_le_mul_of_nonneg_right hratio (rpow_nonneg hNp.le _)
      _ = N ^ (7 / 12 + ε) := by rw [← rpow_add hNp]; congr 1; dsimp [θ]; ring
      _ ≤ Y := hY
  let f : ℕ → ℂ := fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)
  have htail (z : ℝ) (hzlo : N - Y ≤ z) (hzhi : z ≤ N) :
      ‖(∑ n ∈ Ioc ⌊z⌋₊ ⌊X⌋₊, f n) - ((X - z : ℝ) : ℂ)‖ ≤
        K * (2 * Y) * log N ^ (-A) := by
    have hz : 0 ≤ z := (sub_nonneg.mpr hYN).trans hzlo
    have hH : Y ≤ X - z := by dsimp [X]; linarith
    have hH' : X - z ≤ 2 * Y := by dsimp [X]; linarith
    have hb := hT X (hTN.trans hNX) (X - z) (hscale.trans hH) (sub_le_self _ hz) q hq hqX
    rw [show X - (X - z) = z by ring,
      Split398aMajorLeaves.kRange_eq_floor_Ioc hz (hYp.le.trans hH), show z + (X - z) = X by ring] at hb
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hH' hK.le)
      (rpow_le_rpow_of_nonpos hLp hlog (neg_nonpos.mpr hA.le))
      (rpow_nonneg (hLp.le.trans hlog) _) (by positivity))
  have hsum := sum_Ioc_consecutive f (Nat.floor_mono huv) (Nat.floor_mono (hv.trans hNX))
  rw [Split398aMajorLeaves.kRange_eq_floor_Ioc ((sub_nonneg.mpr hYN).trans hu) (sub_nonneg.mpr huv),
    show u + (v - u) = v by ring]
  have heq :
      (∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, f n) - ((v - u : ℝ) : ℂ) =
        ((∑ n ∈ Ioc ⌊u⌋₊ ⌊X⌋₊, f n) - ((X - u : ℝ) : ℂ)) -
        ((∑ n ∈ Ioc ⌊v⌋₊ ⌊X⌋₊, f n) - ((X - v : ℝ) : ℂ)) := by
    rw [← hsum]
    push_cast
    ring
  change ‖(∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, f n) - ((v - u : ℝ) : ℂ)‖ ≤ _
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add (htail u hu (huv.trans hv))
    (htail v (hu.trans huv) hv)).trans_eq (by ring))

end LeanLab.Halupczok2012.ShortSiegelWalfisz
