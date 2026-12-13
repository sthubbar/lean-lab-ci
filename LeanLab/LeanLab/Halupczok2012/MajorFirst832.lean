import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.Feed1122LargeModuliS136Char
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Halupczok2012.MajorRamanujan832
import LeanLab.Halupczok2012.MajorSecond832

/-!
The first major arc polynomial in Perelli Pintz 1993 page 46 display 12.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMajor

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open LeanLab.Halupczok2012 LeanLab.Halupczok2012.Decomp398a
open LeanLab.PNTPort
open LeanLab.PNTPort.Vinogradov (Aq)
open LeanLab.Halupczok2012.Feed1122LargeModuliS136Char (charBound charE char_expansion)

/-- The short interval input gives uniform character estimates for all the
prefixes of the first polynomial. For short prefixes the Mangoldt bound
gives a power saving because the input can use a smaller epsilon. -/
private theorem short_character_prefix (hSW : ShortSW) (ε B R : ℝ)
    (hε : 0 < ε) (hB : 0 < B) (hR : 0 < R) :
    ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ N Y : ℝ,
      N₀ ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ χ : DirichletCharacter ℂ q,
      ∀ u n : ℕ, (u + n : ℕ) ≤ ⌊N⌋₊ → (n : ℝ) ≤ 2 * Y →
        ‖charE (u : ℝ) (n : ℝ) χ‖ ≤ K * Y * Real.log N ^ (-R) := by
  obtain ⟨K, X₀, hSWb⟩ := hSW (ε / 2) (2 * B) R (by positivity) (by positivity) hR
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (log_rpow_le_eventually (R + 1)
    (s := ε / 2) (by positivity) (c := 1) one_pos)
  let C := 2 + 2 * |K| * 2 ^ R
  refine ⟨C, max (Real.exp 4) (max N₁ ((|X₀| + 1) ^ 2)), by dsimp [C]; positivity, ?_⟩
  intro N Y hN hNY hYN q hq hqN χ u n hun hn
  have hNexp := (le_max_left _ _).trans hN
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hNexp
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hNexp
  let L := Real.log N
  have hL4 : 4 ≤ L := (Real.le_log_iff_exp_le hN0).mpr hNexp
  have hL : 0 < L := by linarith
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hN0 _).trans_le hNY
  have hvN : ((u : ℝ) + n) ≤ N := by
    have hv := (Nat.cast_le.mpr hun).trans (Nat.floor_le hN0.le)
    exact_mod_cast hv
  have : NeZero q := ⟨by omega⟩
  have hscale : 0 ≤ Y * L ^ (-R) := by positivity
  by_cases hn' : (n : ℝ) ≤ N ^ (7 / 12 + ε / 2)
  · have hnorm : ‖charE (u : ℝ) (n : ℝ) χ‖ ≤ (n : ℝ) * (L + 1) := by
      unfold charE Feed1122LargeModuliS136Char.psiChi
      rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast,
        ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le u) (Nat.le_add_right u n),
        sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]
      have hcard : ((Ioc u (u + n)).card : ℝ) = n := by simp [Nat.card_Ioc]
      have hsum : ‖∑ m ∈ Ioc u (u + n), (Λ m : ℂ) * χ (m : ZMod q)‖ ≤ (n : ℝ) * L := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _m ∈ Ioc u (u + n), L := by
            apply sum_le_sum
            intro m hm
            obtain ⟨hm0, hmN⟩ := mem_Ioc.mp hm
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hmR : (m : ℝ) ≤ N := (Nat.cast_le.mpr hmN).trans
              (by simpa only [Nat.cast_add] using hvN)
            exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
              (ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hmR))
          _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
      have hmain : ‖(if χ = 1 then (n : ℂ) else 0)‖ ≤ (n : ℝ) := by split_ifs <;> simp
      simpa only [Complex.ofReal_natCast] using (norm_sub_le _ _).trans ((add_le_add hsum hmain).trans_eq (by ring))
    have hNpow : L ^ (R + 1) ≤ N ^ (ε / 2) := by
      simpa only [one_mul] using hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have hlog : L + 1 ≤ 2 * L := by linarith
    have hsmall : (n : ℝ) * L ≤ Y * L ^ (-R) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
      calc
        _ = (n : ℝ) * L ^ (R + 1) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
        _ ≤ N ^ (7 / 12 + ε / 2) * N ^ (ε / 2) := by gcongr
        _ = N ^ (7 / 12 + ε) := by rw [← Real.rpow_add hN0]; congr 1; ring
        _ ≤ Y := hNY
    calc
      _ ≤ _ := hnorm
      _ ≤ (n : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ 2 * (Y * L ^ (-R)) := by linarith
      _ ≤ C * (Y * L ^ (-R)) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [show 0 ≤ 2 * |K| * 2 ^ R by positivity]) hscale
      _ = _ := by ring
  · let x := (u : ℝ) + n
    have hxN : x ≤ N := hvN
    have hxroot : Real.sqrt N ≤ x := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ ≤ N ^ (7 / 12 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ ≤ (n : ℝ) := le_of_not_ge hn'
        _ ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hx0 : 0 < x := (Real.sqrt_pos.mpr hN0).trans_le hxroot
    have hxth : X₀ ≤ x := by
      have hN2 := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
      have hr := (Real.sqrt_le_sqrt hN2).trans hxroot
      rw [Real.sqrt_sq (by positivity : 0 ≤ |X₀| + 1)] at hr
      linarith [le_abs_self X₀]
    have hLx : L / 2 ≤ Real.log x := by
      have hl := Real.log_le_log (Real.sqrt_pos.mpr hN0) hxroot
      rwa [Real.log_sqrt hN0.le] at hl
    have hLx0 : 0 < Real.log x := by linarith
    have hqL : (q : ℝ) ≤ Real.log x ^ (2 * B) := by
      have he : L ≤ Real.log x ^ 2 := by
        nlinarith [mul_nonneg hLx0.le (show 0 ≤ Real.log x - 2 by linarith)]
      calc
        _ ≤ L ^ B := hqN
        _ ≤ (Real.log x ^ 2) ^ B := Real.rpow_le_rpow hL.le he hB.le
        _ = _ := by rw [← Real.rpow_two, ← Real.rpow_mul hLx0.le]
    have hxshort : x ^ (7 / 12 + ε / 2) ≤ n :=
      (Real.rpow_le_rpow hx0.le hxN (by linarith)).trans (le_of_not_ge hn')
    have hnx : (n : ℝ) ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hz : x - (n : ℝ) = u := by dsimp [x]; ring
    have hsumEq :
        (∑ k ∈ kRange (x - n) n, (Λ k : ℂ) * χ (k : ZMod q)) -
            deltaChi χ * (n : ℂ) = charE (u : ℝ) (n : ℝ) χ := by
      rw [hz]
      unfold charE Feed1122LargeModuliS136Char.psiChi
      rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast,
        ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le u) (Nat.le_add_right u n),
        sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]
      have hset : kRange (u : ℝ) (n : ℝ) = Ioc u (u + n) := by
        ext k
        simp only [Fourier398.window_mem, mem_Ioc]
        exact_mod_cast (Iff.rfl : (u < k ∧ k ≤ u + n) ↔ (u < k ∧ k ≤ u + n))
      rw [hset]
      unfold deltaChi
      split_ifs <;> simp
    have hshort := hSWb x n q χ hxth hxshort hnx hq hqL
    simp only [Complex.ofReal_natCast] at hshort
    rw [hsumEq] at hshort
    have hlogR : Real.log x ^ (-R) ≤ 2 ^ R * L ^ (-R) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L / 2) hLx (by linarith)).trans_eq ?_
      rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
      ring
    calc
      _ ≤ K * (n : ℝ) * Real.log x ^ (-R) := hshort
      _ ≤ |K| * (2 * Y) * (2 ^ R * L ^ (-R)) := by
        have h₁ : K * (n : ℝ) ≤ |K| * (2 * Y) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
        exact mul_le_mul h₁ hlogR (by positivity) (by positivity)
      _ = (2 * |K| * 2 ^ R) * (Y * L ^ (-R)) := by ring
      _ ≤ C * (Y * L ^ (-R)) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hscale
      _ = _ := by ring

/-- The additive character sum on one window is bounded by the sum of
the reduced-residue errors and the Mangoldt mass of nonunits. -/
private theorem aq_interval_bound (q : ℕ) (hq : 1 ≤ q) {a : ℤ}
    (hcop : IsCoprime a (q : ℤ)) (u v : ℕ) (huv : u ≤ v) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ r ∈ (range q).filter (fun r => r.Coprime q),
      |LeanLab.HeathBrown1985.psi v q r - LeanLab.HeathBrown1985.psi u q r -
        ((v : ℝ) - u) / q.totient| ≤ E) :
    ‖Aq q a v - Aq q a u - (μ q : ℂ) / q.totient * ((v : ℂ) - u)‖ ≤
      (q : ℝ) * E + BV.psiBad v q := by
  let p (r : ℕ) := LeanLab.HeathBrown1985.psi v q r - LeanLab.HeathBrown1985.psi u q r
  let e (r : ℕ) := phase ((a : ℝ) * r / q)
  let M : ℝ := ((v : ℝ) - u) / q.totient
  have he : Aq q a v - Aq q a u = ∑ r ∈ range q, e r * (p r : ℂ) := by
    rw [Vinogradov.Aq_eq q hq a v, Vinogradov.Aq_eq q hq a u, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by rw [← mul_sub, ← Complex.ofReal_sub]; rfl
  have hmain : (μ q : ℂ) / q.totient * ((v : ℂ) - u) =
      ∑ r ∈ (range q).filter (fun r => r.Coprime q), e r * (M : ℂ) := by
    rw [← sum_mul, show (∑ r ∈ (range q).filter (fun r => r.Coprime q), e r) = (μ q : ℂ) from
      Vinogradov.ramanujan_coprime hq hcop]
    push_cast [M]
    ring
  rw [he, hmain, ← sum_filter_add_sum_filter_not (range q) (fun r => r.Coprime q),
    add_sub_right_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ r ∈ (range q).filter (fun r => r.Coprime q), E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        rw [← mul_sub, norm_mul, show ‖e r‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _,
          one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact h r hr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hc := card_le_card (filter_subset (fun r : ℕ => r.Coprime q) (range q))
        rw [card_range] at hc
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hE
  · rw [← Vinogradov.sum_psi_bad q hq v]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, show ‖e r‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hψ : 0 ≤ LeanLab.HeathBrown1985.psi u q r := by
      unfold LeanLab.HeathBrown1985.psi
      exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hmono : LeanLab.HeathBrown1985.psi u q r ≤ LeanLab.HeathBrown1985.psi v q r := by
      unfold LeanLab.HeathBrown1985.psi
      simp only [Nat.floor_natCast]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter (p := fun n : ℕ => n % q = r % q) (Icc_subset_Icc_right huv))
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact (abs_of_nonneg (sub_nonneg.mpr hmono)).trans_le (sub_le_self _ hψ)

/-- Perelli Pintz 1993 page 46 display 12. Short interval Siegel Walfisz
implies the supremum estimate for R1 by Abel summation on the first window.
CONDITIONAL ON the short interval input of display 6. -/
theorem a7_R1_sup_proved (hSW : ShortSW) : A7Stmt := by
  intro ε A C' hε hA hC
  let B := bigB ε A
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  obtain ⟨K, N₀, hK, hpref⟩ := short_character_prefix hSW ε B (C' + B) hε hB (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (log_rpow_le_eventually (C' + 2)
    (s := 7 / 12) (by norm_num) (c := 1) one_pos)
  let C := (K + B / Real.log 2) * (1 + 4 * Real.pi)
  refine ⟨C, max N₀ (max N₁ 3), ?_⟩
  intro N Y q a η hN hNY hYN hq ha hη
  have hN3 : 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : 0 < N := by linarith
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by linarith)
  have hL1 : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]).trans hN3)
  have hY1 : 1 ≤ Y := (Real.one_le_rpow (by linarith : 1 ≤ N)
    (show 0 ≤ 7 / 12 + ε by linarith)).trans hNY
  have hY : 0 < Y := by linarith
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hq0 : q ≠ 0 := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqL : (q : ℝ) ≤ L ^ B := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hq).2
  have hcop : IsCoprime (a : ℤ) (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa only [Int.gcd_natCast_natCast] using (mem_filter.mp ha).2)
  let u := ⌊N - Y⌋₊
  let J := ⌊N⌋₊ - u
  have huJ : u + J = ⌊N⌋₊ := Nat.add_sub_of_le (Nat.floor_mono (by linarith))
  have hJ : (J : ℝ) ≤ 2 * Y := by
    have hu := Nat.lt_floor_add_one (N - Y)
    have hv := Nat.floor_le hN0.le
    have ht : ((u : ℝ) + J) = ⌊N⌋₊ := by exact_mod_cast huJ
    linarith
  have hW : kRange (N - Y) Y = Ioc u (u + J) := by
    ext k
    rw [Fourier398.window_mem, huJ, mem_Ioc, sub_add_cancel, ← Nat.floor_lt (by linarith),
      ← Nat.le_floor_iff hN0.le]
  let f (k : ℕ) : ℂ := (Λ (u + k) : ℂ) * phase ((a : ℝ) * (u + k : ℕ) / q) -
    (μ q : ℂ) / q.totient
  have hTranslate (g : ℕ → ℂ) (n : ℕ) : (∑ k ∈ Icc 1 n, g (u + k)) =
      ∑ k ∈ Ioc u (u + n), g k := by
    apply sum_nbij' (fun k => u + k) (fun k => k - u)
    · intro k hk
      have ⟨hk1, hk2⟩ := mem_Icc.mp hk
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro k hk
      have ⟨hk1, hk2⟩ := mem_Ioc.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _
      omega
    · intro k hk
      have := (mem_Ioc.mp hk).1
      omega
    · intro _ _
      rfl
  have hpart (n : ℕ) :
      (∑ k ∈ Icc 1 n, f k) = Aq q (a : ℤ) (u + n) - Aq q (a : ℤ) u -
        (μ q : ℂ) / q.totient * ((u + n : ℕ) - (u : ℂ)) := by
    unfold f
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      show n + 1 - 1 = n by omega,
      hTranslate (fun m => (Λ m : ℂ) * phase ((a : ℝ) * m / q)) n]
    unfold Aq
    have hset : Icc 1 (u + n) = Icc 1 u ∪ Ioc u (u + n) := by
      ext k
      simp only [mem_Icc, mem_Ioc, mem_union]
      omega
    have hd : Disjoint (Icc 1 u) (Ioc u (u + n)) := by
      refine disjoint_left.mpr fun k hk₁ hk₂ => ?_
      exact (not_lt_of_ge (mem_Icc.mp hk₁).2) (mem_Ioc.mp hk₂).1
    rw [hset, sum_union hd, add_sub_cancel_left]
    simp only [phase, Int.cast_natCast, Nat.cast_add, add_sub_cancel_left]
    ring
  let P := K * Y * L ^ (-(C' + B))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hterm (n : ℕ) (hn : n ≤ J) :
      ‖∑ k ∈ Icc 1 n, f k‖ ≤ (K + B / Real.log 2) * Y * L ^ (-C') := by
    have hnu : u + n ≤ ⌊N⌋₊ := (Nat.add_le_add_left hn u).trans_eq huJ
    have hnY := (Nat.cast_le.mpr hn).trans hJ
    have hunR : ((u + n : ℕ) : ℝ) ≤ N := (Nat.cast_le.mpr hnu).trans (Nat.floor_le hN0.le)
    have : NeZero q := ⟨hq0⟩
    have hchar (χ : DirichletCharacter ℂ q) : ‖charE (u : ℝ) (n : ℝ) χ‖ ≤ P :=
      hpref N Y ((le_max_left _ _).trans hN) hNY hYN q hq1 hqL χ u n hnu hnY
    have hcb : charBound u n q ≤ P := by
      unfold charBound
      rw [dite_eq_right hq0]
      have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hm : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      calc
        _ ≤ (1 / (q.totient : ℝ)) * ∑ _χ : DirichletCharacter ℂ q, P :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hchar χ) (by positivity)
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hm]; field_simp
    have hAP (r : ℕ) (hr : r.Coprime q) :
        |LeanLab.HeathBrown1985.psi (u + n : ℕ) q r - LeanLab.HeathBrown1985.psi u q r -
          (((u + n : ℕ) : ℝ) - u) / q.totient| ≤ P := by
      have hψ (w : ℕ) : psiAP (w : ℝ) q (r : ℤ) = LeanLab.HeathBrown1985.psi (w : ℝ) q r := by
        unfold psiAP LeanLab.HeathBrown1985.psi
        rw [Nat.floor_natCast]
        apply sum_congr _ fun _ _ => rfl
        ext k
        simp only [mem_filter, mem_Icc, mem_Ioc, Int.natCast_modEq_iff, Nat.ModEq]
        omega
      have hgcd : Int.gcd (r : ℤ) q = 1 := by
        simpa only [Int.gcd_natCast_natCast] using hr.gcd_eq_one
      have hb' := (char_expansion (u : ℝ) (n : ℝ) q r hq1 hgcd).trans hcb
      unfold ppsTerm at hb'
      rw [← Nat.cast_add, hψ, hψ] at hb'
      simpa only [Nat.cast_add, add_sub_cancel_left] using hb'
    rw [hpart]
    refine (aq_interval_bound q hq1 hcop u (u + n) (Nat.le_add_right u n) P hP
      (fun r hr => hAP r (mem_filter.mp hr).2)).trans ?_
    have hqlog : Real.log q ≤ B * L := by
      have hh := Real.log_le_log (by linarith : (0 : ℝ) < q) hqL
      rw [Real.log_rpow hL] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hL]) hB.le)
    have hlogpow : L ^ (C' + 2) ≤ Y := by
      have hz := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      rw [one_mul] at hz
      exact hz.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 7 / 12 ≤ 7 / 12 + ε)).trans hNY)
    have hL2 : L ^ 2 ≤ Y * L ^ (-C') := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _),
        ← Real.rpow_two, ← Real.rpow_add hL, add_comm (2 : ℝ)]
      exact hlogpow
    have hbad : BV.psiBad (u + n : ℕ) q ≤ (B / Real.log 2) * (Y * L ^ (-C')) := by
      by_cases hx : u + n = 0
      · rw [hx, Nat.cast_zero]
        simp [BV.psiBad, show 0 ≤ B / Real.log 2 * (Y * L ^ (-C')) by positivity]
      · have hx1 : (1 : ℝ) ≤ (u + n : ℕ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hx)
        have hl := Real.log_le_log (by linarith : (0 : ℝ) < (u + n : ℕ)) hunR
        calc
          _ ≤ Real.log q / Real.log 2 * Real.log (u + n : ℕ) := BV.psiBad_le hx1 hq1
          _ ≤ B * L / Real.log 2 * L := by gcongr
          _ = B / Real.log 2 * L ^ 2 := by ring
          _ ≤ _ := by gcongr
    have hfront : (q : ℝ) * P ≤ K * (Y * L ^ (-C')) := by
      calc
        _ ≤ L ^ B * P := mul_le_mul_of_nonneg_right hqL hP
        _ = _ := by
          dsimp [P]
          rw [neg_add, Real.rpow_add hL, Real.rpow_neg hL.le B]
          field_simp
    linarith [add_le_add hfront hbad]
  have hab := Vinogradov.abel_e f J η hterm
  have hR : ‖firstR N Y q a η‖ = ‖∑ k ∈ Icc 1 J, f k * phase ((k : ℝ) * η)‖ := by
    have he (k : ℕ) : f k * phase ((k : ℝ) * η) * phase ((u : ℝ) * η) =
        ((Λ (u + k) : ℂ) * phase ((u + k : ℕ) * ((a : ℝ) / q + η)) -
          ((μ q : ℂ) / q.totient) * phase ((u + k : ℕ) * η)) := by
      unfold f
      rw [sub_mul, sub_mul, mul_assoc (↑(Λ (u + k)) : ℂ), mul_assoc (↑(Λ (u + k)) : ℂ),
        mul_assoc (phase _), mul_assoc ((μ q : ℂ) / q.totient),
        ← Split398aMinor.phase_add, ← Split398aMinor.phase_add]
      have hphase : (a : ℝ) * (u + k : ℕ) / q + ((k : ℝ) * η + (u : ℝ) * η) =
          (u + k : ℕ) * ((a : ℝ) / q + η) := by push_cast; ring
      rw [hphase, show (k : ℝ) * η + (u : ℝ) * η = (u + k : ℕ) * η by push_cast; ring]
    have hR' : firstR N Y q a η =
        (∑ k ∈ Icc 1 J, f k * phase ((k : ℝ) * η)) * phase ((u : ℝ) * η) := by
      unfold firstR firstPoly firstT
      rw [mul_sum, ← sum_sub_distrib, hW, sum_mul]
      simp_rw [he]
      exact (hTranslate _ _).symm
    rw [hR', norm_mul, show ‖phase ((u : ℝ) * η)‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _, mul_one]
  have hη' : |η| ≤ arcWidth N Y ε A q := abs_le.mpr ⟨hη.1.le, hη.2.le⟩
  have hηJ : |η| * (J : ℝ) ≤ 2 * L ^ (2 * B) := by
    have hArc : 0 ≤ arcWidth N Y ε A q := by
      exact div_nonneg (Real.rpow_nonneg hL.le _) (by positivity)
    refine (mul_le_mul hη' hJ (Nat.cast_nonneg _) hArc).trans ?_
    dsimp [arcWidth, L, B]
    rw [show Real.log N ^ (2 * bigB ε A) / ((q : ℝ) * Y) * (2 * Y) =
      (2 * Real.log N ^ (2 * bigB ε A)) / q by field_simp]
    exact div_le_self (by positivity) hqR
  have hmod : 1 + 2 * Real.pi * |η| * (J : ℝ) ≤ (1 + 4 * Real.pi) * L ^ (2 * B) := by
    have hpow : 1 ≤ L ^ (2 * B) := Real.one_le_rpow hL1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hηJ (show 0 ≤ 2 * Real.pi by positivity)]
  rw [hR]
  calc
    _ ≤ _ := hab
    _ ≤ (K + B / Real.log 2) * Y * L ^ (-C') * ((1 + 4 * Real.pi) * L ^ (2 * B)) := by
      exact mul_le_mul_of_nonneg_left hmod (by positivity)
    _ = _ := by
      dsimp only [C]
      change _ = (K + B / Real.log 2) * (1 + 4 * Real.pi) * Y * L ^ (2 * B - C')
      rw [sub_eq_add_neg, Real.rpow_add hL]
      ring

/-- Perelli Pintz 1993 page 44 display 4. The major arc energy follows from
the short interval character estimate of display 6. -/
theorem major_energy_of_shortSW_proved (hSW : ShortSW) :
    ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
          ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2 ≤
        C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A) :=
  a10_assembly (a2_split a1_arcs_disjoint) a4_sigma1_proved a5_tail_mean_square_proved
    (a7_R1_sup_proved hSW) a8_R2_mean_square_proved a9_cauchy_schwarz

end LeanLab.Halupczok2012.Split398aMajor
