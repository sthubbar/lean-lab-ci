import LeanLab.Perelli1996.ArcModel320
import LeanLab.Halupczok2012.U1462Pointwise
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.Perelli1996.Series320
import LeanLab.Perelli1996.Triad22
import LeanLab.PNTPort.Vinogradov.MajorArc
import LeanLab.Halupczok2012.CharExpansion398c
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.U1462Analytic
import LeanLab.Halupczok2012.U1495PPS

/-!
Elementary estimates for the main term on Perelli Pintz 1993 page 45.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMajor

open Finset MeasureTheory
open LeanLab.Halupczok2012.Decomp398a (phase secondPoly)
open scoped Classical ArithmeticFunction.Moebius

/-- Perelli Pintz 1993 page 45, the error after summing the main integral over
the moduli. The sum of the modulus divided by its totient grows at most
linearly. -/
theorem sum_modulus_totient_ratio_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ q ∈ Icc 1 N, (q : ℝ) / q.totient ≤ 3 * Kc (1 / 4) * (N : ℝ) := by
  have hstep (q : ℕ) (hq : q ∈ Icc 1 N) : (q : ℝ) / q.totient ≤ Hs (1 / 4) q ^ 2 := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hprod (p : ℕ) (hp : p ∈ q.primeFactors) : (1 : ℝ) ≤
        1 + (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) - 1) := by
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
    have hHs : 1 ≤ Hs (1 / 4) q := by
      unfold Hs
      exact one_le_prod₀ hprod
    calc
      _ = (q : ℝ) * (1 / q.totient) := by ring
      _ = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
        rw [inv_totient_eq (mem_Icc.mp hq).1, ← mul_assoc, mul_one_div_cancel hq0.ne', one_mul]
      _ ≤ Hs (1 / 4) q := by
        unfold Hs
        apply prod_le_prod₀
        · intro p hp
          have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by positivity) (by linarith)
        · intro p hp
          have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hden : 0 < (p : ℝ) - 1 := by linarith
          have hpow : 1 ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
            Real.one_le_rpow (by linarith) (by norm_num)
          rw [div_le_iff₀ hden, add_mul, one_mul, div_mul_cancel₀ _ hden.ne']
          linarith
      _ ≤ _ := by nlinarith [sq_nonneg (Hs (1 / 4) q - 1)]
  have hreverse : ∑ q ∈ Icc 1 N, Hs (1 / 4) q ^ 2 =
      ∑ m ∈ Icc 1 N, Hs (1 / 4) (N + 1 - m) ^ 2 := by
    apply sum_bij (fun m _ => N + 1 - m)
    · intro m hm
      simp only [mem_Icc] at hm ⊢
      omega
    · intro m hm m' hm' h
      simp only [mem_Icc] at hm hm'
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      exact ⟨N + 1 - m, mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      simp only [mem_Icc] at hm
      rw [show N + 1 - (N + 1 - m) = m by omega]
  have hmass := sum_Hs_sq_le (σ := 1 / 4) (W := Icc 1 N) (x := 0) (y := N) (n := N + 1)
    (by norm_num) (by norm_num) (Nat.cast_nonneg N) (by
      intro q hq
      obtain ⟨h1, hqN⟩ := mem_Icc.mp hq
      exact ⟨by exact_mod_cast h1, by simpa only [zero_add] using (Nat.cast_le.mpr hqN),
        by omega⟩)
  have hpow : ((N + 1 : ℕ) : ℝ) ^ (2 * (1 / 4) : ℝ) ≤ 2 * (N : ℝ) := by
    have hn : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine (Real.rpow_le_self_of_one_le hn (by norm_num)).trans ?_
    push_cast
    linarith
  calc
    _ ≤ ∑ q ∈ Icc 1 N, Hs (1 / 4) q ^ 2 := sum_le_sum hstep
    _ = _ := hreverse
    _ ≤ Kc (1 / 4) * ((N : ℝ) + ((N + 1 : ℕ) : ℝ) ^ (2 * (1 / 4) : ℝ)) := hmass
    _ ≤ Kc (1 / 4) * ((N : ℝ) + 2 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (Kc_pos _).le
    _ = _ := by ring

/-- Perelli Pintz 1993 page 43, the main term count. Each representation
chooses a different positive second summand at most Y. -/
theorem ppM_le_window {m : ℕ} {N Y : ℝ} (hY : 0 ≤ Y) : ppM m N Y ≤ Y := by
  classical
  have hcard : ((Ioo 0 m).filter (ppCond m N Y)).card ≤ (Icc 1 ⌊Y⌋₊).card := by
    apply card_le_card_of_injOn (fun n => m - n)
    · intro n hn
      have h := mem_filter.mp hn
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_Ioo.mp h.1).2, Nat.le_floor h.2.2.2⟩
    · intro n hn a ha hea
      have hn' := (mem_Ioo.mp (mem_filter.mp hn).1).2
      have ha' := (mem_Ioo.mp (mem_filter.mp ha).1).2
      dsimp only at hea
      omega
  unfold ppM
  rw [Nat.card_Icc] at hcard
  simp only [add_tsub_cancel_right] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hY)

/-- Perelli Pintz 1993 page 45 display 7. The Ramanujan coefficient in the
main part has norm at most the reciprocal totient. -/
theorem ramanujan_coeff_norm_le (q : ℕ) (m : ℤ) (hq : 1 ≤ q) :
    ‖((μ q : ℂ)) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q m‖ ≤ 1 / (q.totient : ℝ) := by
  have hcard : (redRes q).card = q.totient := by
    unfold redRes
    rw [show Icc 1 q = Ico 1 (1 + q) by ext n; simp only [mem_Icc, mem_Ico]; omega]
    have he : ((Ico 1 (1 + q)).filter (fun a => a.Coprime q)) =
        (Ico 1 (1 + q)).filter (fun a => q.Coprime a) :=
      filter_congr fun a _ => Nat.coprime_comm
    rw [he]
    exact Nat.filter_coprime_Ico_eq_totient q 1
  have hram : ‖ramanujanSum q m‖ ≤ q.totient := by
    unfold ramanujanSum
    refine (norm_sum_le _ _).trans ?_
    simp only [phase, LeanLab.PNTPort.LargeSieve.norm_e, sum_const, nsmul_eq_mul, mul_one, hcard, le_rfl]
  have hμ : ‖(μ q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ 1 / (q.totient : ℝ) ^ 2 * q.totient :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hμ) (sq_nonneg _))
        hram (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Perelli Pintz 1993 page 45, the two displays after display 7.
The estimate for Sigma 1 follows from the main integral estimate and the
Ramanujan expansion of the singular series at even positive indices.
Conditional on these two inputs. -/
theorem sigma1_of_ramanujan_split (hA3 : A3Stmt)
    (hseries : ∀ k : ℕ, 0 < k → ∀ X : ℝ, 0 ≤ X →
      (S (2 * k) : ℂ) =
        (∑ q ∈ Icc 1 ⌊X⌋₊, ((μ q : ℂ)) ^ 2 / (q.totient : ℂ) ^ 2 *
          ramanujanSum q (-((2 * k : ℕ) : ℤ))) + ramanujanTail (2 * k) X) : A4Stmt := by
  intro ε A hε hA
  obtain ⟨C, N0, hA3⟩ := hA3 ε A hε hA
  let K := max C 0
  let J := 3 * Kc (1 / 4) * K
  have hK : 0 ≤ K := le_max_right _ _
  have hKc : 0 ≤ 3 * Kc (1 / 4) := mul_nonneg (by norm_num) (Kc_pos _).le
  have hJ : 0 ≤ J := mul_nonneg hKc hK
  refine ⟨J + 1, max N0 3, ?_⟩
  intro N Y k hN hlow hYN hk
  have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hNp : 0 < N := by linarith
  have hY : 0 ≤ Y := (Real.rpow_nonneg hNp.le _).trans hlow
  have hkpos : 0 < k := by
    unfold kRange at hk
    have hleft := (mem_filter.mp hk).2.1
    exact_mod_cast (half_pos hNp).trans hleft
  let L := Real.log N
  let B := bigB ε A
  let X := L ^ B
  let m : ℕ := 2 * k
  let P := majorQ N ε A
  let T (q : ℕ) := ∫ η in xiArc N Y ε A q, firstT N Y η * secondT Y η *
    phase (-(m : ℝ) * η)
  let W (q : ℕ) := ((μ q : ℂ)) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ))
  have hL1 : 1 ≤ L := one_le_log_of_three_le hN3
  have hL : 0 < L := by linarith
  have hB : 0 ≤ B := by unfold B bigB; positivity
  have hX : 1 ≤ X := Real.one_le_rpow hL1 hB
  have hP : P = Icc 1 ⌊X⌋₊ := rfl
  have hQ1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hQX := Nat.floor_le (show 0 ≤ X by linarith)
  have hσ : sigma1 N Y ε A m = ∑ q ∈ P, W q * T q := by
    unfold sigma1
    refine sum_congr rfl fun q _ => ?_
    dsimp only [W, T, ramanujanSum]
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hp : phase (-(m : ℝ) * (a : ℝ) / q) =
        phase ((a : ℝ) * (-(m : ℤ) : ℝ) / q) := by
      congr 1
      push_cast
      ring
    simp only [Int.cast_neg]
    rw [hp]
    ring
  have hsplit : (S m : ℂ) = (∑ q ∈ P, W q) + ramanujanTail m X :=
    hseries k hkpos X (by linarith)
  have hdiff : sigma1 N Y ε A m - ((S m * ppM m N Y : ℝ) : ℂ) =
      (∑ q ∈ P, W q * (T q - (ppM m N Y : ℂ))) -
        ramanujanTail m X * (ppM m N Y : ℂ) := by
    rw [hσ, Complex.ofReal_mul, hsplit]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    ring
  have hcoeff (q : ℕ) (hq : q ∈ P) : ‖W q‖ ≤ 1 / (q.totient : ℝ) :=
    ramanujan_coeff_norm_le q _ (mem_Icc.mp (hP ▸ hq)).1
  have hterm (q : ℕ) (hq : q ∈ P) :
      ‖W q * (T q - (ppM m N Y : ℂ))‖ ≤ K * Y / L ^ (2 * B) * ((q : ℝ) / q.totient) := by
    have h3 := hA3 N Y q m hN0 hlow hYN hq
    change ‖T q - (ppM m N Y : ℂ)‖ ≤ C * q * Y / L ^ (2 * B) at h3
    have hI : ‖T q - (ppM m N Y : ℂ)‖ ≤ K * q * Y / L ^ (2 * B) := by
      refine h3.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg q)) hY)
        (Real.rpow_nonneg hL.le _)
    rw [norm_mul]
    calc
      _ ≤ 1 / (q.totient : ℝ) * (K * q * Y / L ^ (2 * B)) :=
        mul_le_mul (hcoeff q hq) hI (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hpow : X / L ^ (2 * B) = L ^ (-B) := by
    dsimp only [X]
    rw [← Real.rpow_sub hL]
    congr 1
    ring
  have hRatio : ∑ q ∈ P, (q : ℝ) / q.totient ≤ 3 * Kc (1 / 4) * (⌊X⌋₊ : ℝ) := by
    rw [hP]
    exact sum_modulus_totient_ratio_le ⌊X⌋₊ hQ1
  have hsum :
      ‖∑ q ∈ P, W q * (T q - (ppM m N Y : ℂ))‖ ≤ J * (Y * L ^ (-B)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ P, K * Y / L ^ (2 * B) * ((q : ℝ) / q.totient) :=
        sum_le_sum hterm
      _ = K * Y / L ^ (2 * B) * ∑ q ∈ P, (q : ℝ) / q.totient := by rw [mul_sum]
      _ ≤ K * Y / L ^ (2 * B) * (3 * Kc (1 / 4) * (⌊X⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ ≤ K * Y / L ^ (2 * B) * (3 * Kc (1 / 4) * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQX hKc) (by positivity)
      _ = J * Y * (X / L ^ (2 * B)) := by dsimp [J]; ring
      _ = _ := by rw [hpow]; ring
  have hmass : 0 ≤ ppM m N Y := by unfold ppM; positivity
  have htail : ‖ramanujanTail m X * (ppM m N Y : ℂ)‖ ≤ Y * ‖ramanujanTail m X‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmass, mul_comm]
    exact mul_le_mul_of_nonneg_right (ppM_le_window hY) (norm_nonneg _)
  have h₁ : 0 ≤ Y * L ^ (-B) := by positivity
  have h₂ : 0 ≤ Y * ‖ramanujanTail m X‖ := by positivity
  change ‖sigma1 N Y ε A m - ((S m * ppM m N Y : ℝ) : ℂ)‖ ≤
    (J + 1) * (Y * ‖ramanujanTail m X‖ + Y * L ^ (-B))
  rw [hdiff]
  refine (norm_sub_le _ _).trans ((add_le_add hsum htail).trans ?_)
  calc
    _ ≤ (J + 1) * (Y * L ^ (-B)) + (J + 1) * (Y * ‖ramanujanTail m X‖) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) h₁)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ J + 1 by linarith) h₂)
    _ = _ := by ring

/-- Perelli Pintz 1993 pages 45 and 46, displays 6 and 12. A prefix
of the first prime window is the difference of two Siegel Walfisz windows
with a common right endpoint. Conditional on short Siegel Walfisz. -/
theorem short_prefix_char_bound (hSW : ShortSW) (ε D R : ℝ)
    (hε : 0 < ε) (hD : 0 < D) (hR : 0 < R) :
    ∃ K N0 : ℝ, 0 < K ∧ 3 ≤ N0 ∧ ∀ N Y t : ℝ, ∀ q : ℕ,
      ∀ χ : DirichletCharacter ℂ q,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → N - Y ≤ t → t ≤ N →
      1 ≤ q → (q : ℝ) ≤ Real.log N ^ D →
      ‖(∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        deltaChi χ * ((t - (N - Y) : ℝ) : ℂ)‖ ≤ K * Y * Real.log N ^ (-R) := by
  let θ := (7 / 12 : ℝ) + ε / 2
  obtain ⟨C, N1, hC⟩ := hSW (ε / 2) D R (by positivity) hD hR
  have hbig : ∀ᶠ N : ℝ in Filter.atTop, 2 ^ θ ≤ N ^ (ε / 2) :=
    (tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).eventually_ge_atTop (2 ^ θ)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hbig
  let M := max C 1
  let N0 := max 3 (max N1 N2)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨4 * M, N0, by positivity, le_max_left _ _, ?_⟩
  intro N Y t q χ hN hY hYN htL htU hq hqL
  let Z := N + Y
  let a := N - Y
  let f (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2' : N2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := by linarith
  have hYpos : 0 < Y := (Real.rpow_pos_of_pos hNpos _).trans_le hY
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hAZ : 0 ≤ a := by dsimp [a]; linarith
  have hZpow : Z ^ θ ≤ Y := by
    have hθ : 0 ≤ θ := by dsimp [θ]; positivity
    calc
      _ ≤ (2 * N) ^ θ := Real.rpow_le_rpow hZ.le (by dsimp [Z]; linarith) hθ
      _ = 2 ^ θ * N ^ θ := Real.mul_rpow (by norm_num) hNpos.le
      _ ≤ N ^ (ε / 2) * N ^ θ :=
        mul_le_mul_of_nonneg_right (hN2 N hN2') (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (7 / 12 + ε) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        dsimp [θ]
        ring
      _ ≤ Y := hY
  have hlog : Real.log N ≤ Real.log Z := Real.log_le_log hNpos (by dsimp [Z]; linarith)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hqZ : (q : ℝ) ≤ Real.log Z ^ D :=
    hqL.trans (Real.rpow_le_rpow hlogN.le hlog hD.le)
  have htail (u : ℝ) (huL : a ≤ u) (huU : u ≤ N) :
      ‖(∑ n ∈ Ioc ⌊u⌋₊ ⌊Z⌋₊, f n) - deltaChi χ * ((Z - u : ℝ) : ℂ)‖ ≤
        2 * M * Y * Real.log N ^ (-R) := by
    have hu0 : 0 ≤ u := hAZ.trans huL
    have huY : Y ≤ Z - u := by dsimp [Z]; linarith
    have huZ : u ≤ Z := by dsimp [Z]; linarith
    have hset : kRange (Z - (Z - u)) (Z - u) = Ioc ⌊u⌋₊ ⌊Z⌋₊ := by
      rw [show Z - (Z - u) = u by ring]
      ext m
      simp only [kRange, mem_filter, mem_Icc, zero_le, true_and, mem_Ioc,
        show u + (Z - u) = Z by ring, Nat.floor_lt hu0, Nat.le_floor_iff hZ.le]
      constructor
      · exact fun h => h.2
      · rintro ⟨hl, hr⟩
        exact ⟨Nat.cast_le.mp (hr.trans (Nat.le_ceil _)), hl, hr⟩
    have hZ1 : N1 ≤ Z := hN1.trans (by dsimp [Z]; linarith)
    have hh := hC Z (Z - u) q χ hZ1 (hZpow.trans huY) (by linarith) hq hqZ
    rw [hset] at hh
    have hlogpow : Real.log Z ^ (-R) ≤ Real.log N ^ (-R) :=
      Real.rpow_le_rpow_of_nonpos hlogN hlog (by linarith)
    refine hh.trans ?_
    calc
      _ ≤ M * (Z - u) * Real.log Z ^ (-R) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hYpos.le.trans huY))
          (Real.rpow_nonneg (hlogN.le.trans hlog) _)
      _ ≤ M * (2 * Y) * Real.log N ^ (-R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [Z, a] at *; linarith) hM.le)
          hlogpow (Real.rpow_nonneg (hlogN.le.trans hlog) _) (by positivity)
      _ = _ := by ring
  have haN : a ≤ N := by dsimp [a]; linarith
  have has := htail a le_rfl haN
  have hts := htail t htL htU
  have hsplit := sum_Ioc_consecutive f
    (Nat.floor_mono htL) (Nat.floor_mono (show t ≤ Z by dsimp [Z]; linarith))
  change ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, f n) - deltaChi χ * ((t - a : ℝ) : ℂ)‖ ≤ _
  have heq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, f n) - deltaChi χ * ((t - a : ℝ) : ℂ) =
      ((∑ n ∈ Ioc ⌊a⌋₊ ⌊Z⌋₊, f n) - deltaChi χ * ((Z - a : ℝ) : ℂ)) -
      ((∑ n ∈ Ioc ⌊t⌋₊ ⌊Z⌋₊, f n) - deltaChi χ * ((Z - t : ℝ) : ℂ)) := by
    rw [← hsplit]
    push_cast
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add has hts).trans_eq (by ring))

/-- Perelli Pintz 1993 page 46, before display 12. The rational prime
sum over a window is bounded by the twisted character errors and the
prime powers that share a prime factor with the modulus. -/
theorem rational_interval_error_le {s t E : ℝ} (hst : s ≤ t)
    (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Ioc ⌊s⌋₊ ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        deltaChi χ * ((t - s : ℝ) : ℂ)‖ ≤ E) :
    ‖LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) ⌊t⌋₊ -
      LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) ⌊s⌋₊ -
      ((μ q : ℂ) / (q.totient : ℂ)) * ((t - s : ℝ) : ℂ)‖ ≤
      (q : ℝ) * E + LeanLab.PNTPort.BV.psiBad (⌊t⌋₊ : ℝ) q := by
  let V := (range q).filter (fun r => Nat.Coprime r q)
  let W := (range q).filter (fun r => ¬ Nat.Coprime r q)
  let d (r : ℕ) : ℝ := LeanLab.HeathBrown1985.psi t q r - LeanLab.HeathBrown1985.psi s q r
  let e (r : ℕ) := LeanLab.PNTPort.LargeSieve.e (((a : ℤ) : ℝ) * r / q)
  let H := (t - s) / (q.totient : ℝ)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 1)
  let _ : NeZero q := ⟨by omega⟩
  have hpsi (x : ℝ) (r : ℕ) : psiAP x q (r : ℤ) = LeanLab.HeathBrown1985.psi x q r := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    simp only [psiAP, LeanLab.HeathBrown1985.psi, hI, Int.natCast_modEq_iff, Nat.ModEq]
  have hgood (r : ℕ) (hr : r ∈ V) : |d r - H| ≤ E := by
    have hcop := (mem_filter.mp hr).2
    have hrc : Int.gcd (r : ℤ) q = 1 := by
      simpa using hcop
    have h := Resplit398c.ppsTerm_le_sum_norm_charE hq hrc (z := s) (h := t - s) (by linarith)
    have he (χ : DirichletCharacter ℂ q) : ‖Resplit398c.charE s (t - s) χ‖ ≤ E := by
      by_cases hχ : χ = 1 <;>
        simpa [Resplit398c.charE, deltaChi, hχ, show s + (t - s) = t by ring] using hE χ
    have hc : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      rw [Nat.card_eq_fintype_card] at hcard
      exact_mod_cast hcard
    have hb := sum_le_sum (fun χ (_ : χ ∈ (univ : Finset (DirichletCharacter ℂ q))) => he χ)
    rw [sum_const, card_univ, nsmul_eq_mul, hc] at hb
    have hx : ppsTerm s (t - s) q (r : ℤ) ≤ E := by
      refine h.trans ?_
      calc
        _ ≤ (1 / (q.totient : ℝ)) * ((q.totient : ℝ) * E) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = E := by field_simp
    simpa only [ppsTerm, show s + (t - s) = t by ring, hpsi, d, H] using hx
  have hbad (r : ℕ) : |d r| ≤ LeanLab.HeathBrown1985.psi t q r := by
    have hk : LeanLab.HeathBrown1985.psi s q r ≤ LeanLab.HeathBrown1985.psi t q r := by
      unfold LeanLab.HeathBrown1985.psi
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hst))
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    have hn : 0 ≤ LeanLab.HeathBrown1985.psi s q r := by
      unfold LeanLab.HeathBrown1985.psi
      exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_of_nonneg (sub_nonneg.mpr hk)]
    exact sub_le_self _ hn
  have hCast (x : ℝ) (r : ℕ) :
      LeanLab.HeathBrown1985.psi (⌊x⌋₊ : ℝ) q r = LeanLab.HeathBrown1985.psi x q r := by
    simp only [LeanLab.HeathBrown1985.psi, Nat.floor_natCast]
  have hmain : (∑ r ∈ V, e r) = (μ q : ℂ) := by
    have hcop : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha
    exact LeanLab.PNTPort.Vinogradov.ramanujan_coprime hq hcop
  have hform :
      LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) ⌊t⌋₊ -
        LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) ⌊s⌋₊ -
        ((μ q : ℂ) / (q.totient : ℂ)) * ((t - s : ℝ) : ℂ) =
      (∑ r ∈ V, e r * ((d r - H : ℝ) : ℂ)) + ∑ r ∈ W, e r * (d r : ℂ) := by
    rw [LeanLab.PNTPort.Vinogradov.Aq_eq q hq, LeanLab.PNTPort.Vinogradov.Aq_eq q hq]
    simp_rw [hCast]
    have hsum : (∑ r ∈ range q, e r * (LeanLab.HeathBrown1985.psi t q r : ℂ)) -
        (∑ r ∈ range q, e r * (LeanLab.HeathBrown1985.psi s q r : ℂ)) =
        ∑ r ∈ range q, e r * (d r : ℂ) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      push_cast [d]
      ring
    change ((∑ r ∈ range q, e r * (LeanLab.HeathBrown1985.psi t q r : ℂ)) -
      (∑ r ∈ range q, e r * (LeanLab.HeathBrown1985.psi s q r : ℂ))) - _ = _
    rw [hsum, ← sum_filter_add_sum_filter_not (range q) (fun r => Nat.Coprime r q), ← hmain]
    simp only [V, W, Complex.ofReal_sub, mul_sub, sum_sub_distrib, ← sum_mul]
    push_cast [H]
    ring
  rw [hform]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ r ∈ V, ‖e r * ((d r - H : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ V, E := by
        apply sum_le_sum
        intro r hr
        rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hgood r hr
      _ = (V.card : ℝ) * E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * E := by
        have hc := card_le_card (filter_subset (fun r => Nat.Coprime r q) (range q))
        rw [card_range] at hc
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE0
  · calc
      _ ≤ ∑ r ∈ W, ‖e r * (d r : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ W, LeanLab.HeathBrown1985.psi t q r := by
        apply sum_le_sum
        intro r _
        rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hbad r
      _ = _ := by simpa only [hCast] using LeanLab.PNTPort.Vinogradov.sum_psi_bad q hq ⌊t⌋₊

/-- Perelli Pintz 1993 page 46, partial summation before display 12.
A uniform prefix bound on an integer window controls the phase twist
with the length of that window in the variation factor. -/
theorem abel_on_interval (f : ℕ → ℂ) (a n : ℕ) (η E : ℝ)
    (hE : ∀ j ≤ n, ‖∑ k ∈ Ioc a (a + j), f k‖ ≤ E) :
    ‖∑ k ∈ Ioc a (a + n), f k * phase ((k : ℝ) * η)‖ ≤
      E * (1 + 2 * Real.pi * |η| * n) := by
  let e := LeanLab.PNTPort.LargeSieve.e
  have hshift (g : ℕ → ℂ) (j : ℕ) :
      ∑ k ∈ Icc 1 j, g (a + k) = ∑ k ∈ Ioc a (a + j), g k := by
    refine sum_nbij' (fun k => a + k) (fun k => k - a) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      change k ∈ Icc 1 j at hk
      rw [mem_Icc] at hk
      exact mem_Ioc.mpr (by omega)
    · intro k hk
      change k ∈ Ioc a (a + j) at hk
      rw [mem_Ioc] at hk
      exact mem_Icc.mpr (by omega)
    · intro k _
      omega
    · intro k hk
      change k ∈ Ioc a (a + j) at hk
      rw [mem_Ioc] at hk
      omega
    · intro _ _
      rfl
  have h := LeanLab.PNTPort.Vinogradov.abel_e (fun k => f (a + k)) n η
    (E := E) (fun j hj => by rw [hshift]; exact hE j hj)
  have he : (∑ k ∈ Ioc a (a + n), f k * phase ((k : ℝ) * η)) =
      e ((a : ℝ) * η) * ∑ k ∈ Icc 1 n, f (a + k) * e ((k : ℝ) * η) := by
    rw [← hshift, mul_sum]
    apply sum_congr rfl
    intro k _
    change f (a + k) * e (((a + k : ℕ) : ℝ) * η) =
      e ((a : ℝ) * η) * (f (a + k) * e ((k : ℝ) * η))
    dsimp only [e]
    rw [Nat.cast_add, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
    ring
  simpa only [he, e, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul] using h

/-- Perelli Pintz 1993 page 46 display 12. The first remainder satisfies
the printed bound, conditional on the short interval Siegel Walfisz estimate. -/
theorem a7_R1_sup_of_shortSW (hSW : ShortSW) : A7Stmt := by
  intro ε A R hε hA hR
  let B := bigB ε A
  let D := R + B
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨K, N1, hK, hN13, hpref⟩ := short_prefix_char_bound hSW ε B D hε hB hD
  obtain ⟨N2, hN2⟩ := eventually_log_rpow_le (R + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let N0 := max N1 N2
  let C := K + B / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * (1 + 4 * Real.pi), N0, ?_⟩
  intro N Y q a η hN hY hYN hq ha hη
  have hN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hN2' : N2 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := hN13.trans hN1
  have hNpos : 0 < N := by linarith
  have hYp : N ^ (1 / 2 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
      (by linarith : (1 / 2 : ℝ) ≤ 7 / 12 + ε)).trans hY
  have hY1 : 1 ≤ Y := (Real.one_le_rpow (by linarith : 1 ≤ N) (by norm_num)).trans hYp
  have hYpos : 0 < Y := by linarith
  let L := Real.log N
  have hL1 : 1 ≤ L := one_le_log_of_three_le hN3
  have hL : 0 < L := by linarith
  have hAbs : L ^ (2 : ℕ) ≤ Y * L ^ (-R) := by
    have hh : L ^ (R + 2) ≤ Y := (hN2 N hN2').trans hYp
    have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hL.le (-R))
    rw [← Real.rpow_add hL, show R + 2 + -R = 2 by ring, Real.rpow_two] at hh'
    exact hh'
  have hOne : 1 ≤ Y * L ^ (-R) := by
    have hsq : (1 : ℝ) ≤ L ^ (2 : ℕ) := one_le_pow₀ hL1
    exact hsq.trans hAbs
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqB : (q : ℝ) ≤ L ^ B :=
    (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hac : a.Coprime q := (mem_filter.mp ha).2
  let s := N - Y
  let m := ⌊s⌋₊
  let M := ⌊N⌋₊
  let P := M - m
  let e := LeanLab.PNTPort.LargeSieve.e
  let α := ((a : ℤ) : ℝ) / q
  let c := ((μ q : ℂ) / (q.totient : ℂ))
  let f (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * n) - c
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsN : s ≤ N := by dsimp [s]; linarith
  have hmM : m ≤ M := Nat.floor_mono hsN
  have hmP : m + P = M := by dsimp [P]; omega
  have hmL : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hmU : s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMN : (M : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hPN : (P : ℝ) ≤ 2 * Y := by
    have hcast : (m : ℝ) + P = (M : ℝ) := by exact_mod_cast hmP
    dsimp [s] at hmL hmU
    linarith
  have hc : ‖c‖ ≤ 1 := by
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hμ : (|(μ q : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    rw [show c = (μ q : ℂ) / (q.totient : ℂ) from rfl, norm_div, Complex.norm_intCast,
      Complex.norm_natCast, div_le_one (by linarith)]
    exact hμ.trans hφ
  have hPsiBad (t : ℕ) (ht : (t : ℝ) ≤ N) :
      LeanLab.PNTPort.BV.psiBad (t : ℝ) q ≤ (B / Real.log 2) * (Y * L ^ (-R)) := by
    have hmono : LeanLab.PNTPort.BV.psiBad (t : ℝ) q ≤ LeanLab.PNTPort.BV.psiBad N q := by
      unfold LeanLab.PNTPort.BV.psiBad
      apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
        (Icc_subset_Icc_right (Nat.floor_mono ht)))
      exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hqlog : Real.log (q : ℝ) ≤ B * L := by
      have hh := Real.log_le_log (show (0 : ℝ) < q by linarith) hqB
      rw [Real.log_rpow hL] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hL]) hB.le)
    calc
      _ ≤ LeanLab.PNTPort.BV.psiBad N q := hmono
      _ ≤ Real.log (q : ℝ) / Real.log 2 * L :=
        LeanLab.PNTPort.BV.psiBad_le (by linarith) hq1
      _ ≤ B * L / Real.log 2 * L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqlog hlog2.le) hL.le
      _ = (B / Real.log 2) * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAbs (by positivity)
  have hPrefix (j : ℕ) (hj : j ≤ P) : ‖∑ k ∈ Ioc m (m + j), f k‖ ≤ C * Y * L ^ (-R) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [add_zero, Ioc_self, sum_empty, norm_zero]
      positivity
    let t : ℕ := m + j
    have htN : (t : ℝ) ≤ N := by
      have h : t ≤ M := by dsimp [t]; omega
      exact (Nat.cast_le.mpr h).trans hMN
    have hst : s ≤ (t : ℝ) := by
      have h : (m : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (by dsimp [t]; omega : m + 1 ≤ t)
      exact hmU.le.trans h
    have htw (χ : DirichletCharacter ℂ q) :=
      hpref N Y t q χ hN1 hY hYN hst htN hq1 hqB
    simp only [Nat.floor_natCast] at htw
    have he (χ : DirichletCharacter ℂ q) :
        ‖(∑ n ∈ Ioc ⌊s⌋₊ ⌊(t : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          deltaChi χ * ((t - s : ℝ) : ℂ)‖ ≤ K * Y * L ^ (-D) := by
      simpa only [s, L, Nat.floor_natCast] using htw χ
    have h := rational_interval_error_le hst q a hq1 hac he
    simp only [Nat.floor_natCast] at h
    have hsum : (∑ k ∈ Ioc m t, f k) =
        LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) t -
          LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) m - c * (j : ℂ) := by
      unfold f LeanLab.PNTPort.Vinogradov.Aq
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc,
        show t - m = j by dsimp [t]; omega]
      have hI (k : ℕ) : Ioc 0 k = Icc 1 k := by
        ext n
        simp only [mem_Ioc, mem_Icc]
        omega
      have hcomb := sum_Ioc_consecutive (fun n : ℕ =>
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          LeanLab.PNTPort.LargeSieve.e (((a : ℤ) : ℝ) * n / q))
        (Nat.zero_le m) (show m ≤ t by dsimp [t]; omega)
      rw [hI, hI] at hcomb
      have heq (n : ℕ) : e (α * n) =
          LeanLab.PNTPort.LargeSieve.e (((a : ℤ) : ℝ) * n / q) := by
        dsimp [α, e]
        congr 1
        ring
      simp_rw [heq]
      rw [← hcomb]
      ring
    have herr : ‖((t - s : ℝ) : ℂ) - (j : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have ht : (t : ℝ) = (m : ℝ) + j := by dsimp [t]; push_cast; rfl
      rw [ht, abs_le]
      constructor <;> linarith
    have hdecomp : (∑ k ∈ Ioc m t, f k) =
        (LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) t -
          LeanLab.PNTPort.Vinogradov.Aq q (a : ℤ) m - c * ((t - s : ℝ) : ℂ)) +
          c * (((t - s : ℝ) : ℂ) - (j : ℂ)) := by rw [hsum]; ring
    have hqsave : (q : ℝ) * (K * Y * L ^ (-D)) ≤ K * Y * L ^ (-R) := by
      calc
        _ ≤ L ^ B * (K * Y * L ^ (-D)) := mul_le_mul_of_nonneg_right hqB (by positivity)
        _ = K * Y * (L ^ B * L ^ (-D)) := by ring
        _ = _ := by rw [← Real.rpow_add hL, show B + -D = -R by dsimp [D]; ring]
    change ‖∑ k ∈ Ioc m t, f k‖ ≤ _
    have hround : ‖c * (((t - s : ℝ) : ℂ) - (j : ℂ))‖ ≤ 1 := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hc herr (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [hdecomp]
    refine (norm_add_le _ _).trans ((add_le_add h hround).trans ?_)
    dsimp [C]
    nlinarith [hPsiBad t htN, hqsave, hOne]
  have hset : kRange (N - Y) Y = Ioc m M := by
    ext k
    simp only [kRange, mem_filter, mem_Icc, zero_le, true_and, mem_Ioc, m, M, s,
      show N - Y + Y = N by ring, Nat.floor_lt hs0, Nat.le_floor_iff hNpos.le]
    constructor
    · exact fun h => h.2
    · rintro ⟨hl, hr⟩
      exact ⟨Nat.cast_le.mp (hr.trans (Nat.le_ceil _)), hl, hr⟩
  have hform : firstR N Y q a η = ∑ n ∈ Ioc m (m + P), f n * phase ((n : ℝ) * η) := by
    unfold firstR LeanLab.Halupczok2012.Decomp398a.firstPoly firstT
    rw [hset, hmP, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have he : phase ((k : ℝ) * ((a : ℝ) / q + η)) = e (α * k) * phase ((k : ℝ) * η) := by
      change e ((k : ℝ) * ((a : ℝ) / q + η)) = e (α * k) * e ((k : ℝ) * η)
      dsimp only [e]
      rw [← LeanLab.PNTPort.LargeSieve.e_add]
      congr 1
      dsimp [α]
      push_cast
      ring
    rw [he]
    dsimp only [f, c]
    ring
  have hVar : 1 + 2 * Real.pi * |η| * P ≤ (1 + 4 * Real.pi) * L ^ (2 * B) := by
    have hη' : |η| ≤ L ^ (2 * B) / ((q : ℝ) * Y) := (abs_lt.mpr hη).le
    have hη'' : |η| ≤ L ^ (2 * B) / Y := hη'.trans
      (div_le_div_of_nonneg_left (by positivity) hYpos (le_mul_of_one_le_left hYpos.le hqR))
    have hp := mul_le_mul hη'' hPN (Nat.cast_nonneg P) (by positivity)
    have he : L ^ (2 * B) / Y * (2 * Y) = 2 * L ^ (2 * B) := by field_simp
    rw [he] at hp
    have hL2 : 1 ≤ L ^ (2 * B) := Real.one_le_rpow hL1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * Real.pi by positivity)]
  rw [hform]
  refine (abel_on_interval f m P η (C * Y * L ^ (-R)) hPrefix).trans ?_
  calc
    _ ≤ C * Y * L ^ (-R) * ((1 + 4 * Real.pi) * L ^ (2 * B)) :=
      mul_le_mul_of_nonneg_left hVar (by positivity)
    _ = C * (1 + 4 * Real.pi) * Y * (L ^ (-R) * L ^ (2 * B)) := by ring
    _ = _ := by rw [← Real.rpow_add hL, show -R + 2 * B = 2 * B - R by ring]

/-- Perelli Pintz 1993 page 41, the binary singular series. For a positive
even index, the lab prime product and the odd prime correction formula
have the same value. -/
theorem sing_eq_product_corrections {m : ℕ} (hm : 0 < m) (he : Even m) :
    LeanLab.Perelli1996.Sing m = S m := by
  let two : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  let F := m.primeFactors.filter (· ≠ 2)
  let P := F.subtype Nat.Prime
  let c (p : {p : ℕ // p.Prime}) : ℝ := if p ∈ P then ((p.1 : ℝ) - 1) / ((p.1 : ℝ) - 2) else 1
  let b := LeanLab.Perelli1996.Triad22.twinC_factor
  have hmem (p : {p : ℕ // p.Prime}) : p ∈ P ↔ p.1 ∣ m ∧ p.1 ≠ 2 := by
    change p ∈ F.subtype Nat.Prime ↔ _
    rw [Finset.mem_subtype]
    change p.1 ∈ m.primeFactors.filter (· ≠ 2) ↔ _
    simp only [mem_filter, Nat.mem_primeFactors, p.2, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hm.ne'⟩, h.2⟩⟩
  have hfac (p : {p : ℕ // p.Prime}) :
      LeanLab.Perelli1996.singF m p = (if p = two then (2 : ℝ) else 1) * b p * c p := by
    by_cases hp : p.1 = 2
    · have htwo : p = two := Subtype.ext hp
      subst p
      have hP2 : two ∉ P := fun h => ((hmem two).mp h).2 rfl
      have hd : two.1 ∣ m := he.two_dvd
      rw [LeanLab.Perelli1996.singF, if_pos hd, if_pos rfl]
      dsimp only [b, LeanLab.Perelli1996.Triad22.twinC_factor, c]
      rw [if_pos (show two.1 = 2 from rfl), if_neg hP2]
      norm_num [two]
    · have htwo : p ≠ two := fun h => hp (congrArg Subtype.val h)
      have hp' : (2 : ℝ) < p.1 := by
        have hpN : 2 < p.1 := lt_of_le_of_ne p.2.two_le (Ne.symm hp)
        exact_mod_cast hpN
      by_cases hd : p.1 ∣ m
      · have hpP : p ∈ P := (hmem p).mpr ⟨hd, hp⟩
        rw [LeanLab.Perelli1996.singF, if_pos hd, if_neg htwo, one_mul]
        dsimp only [b, LeanLab.Perelli1996.Triad22.twinC_factor, c]
        rw [if_neg hp, if_pos hpP]
        have hp1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
        have hp2 : (p.1 : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hp1, hp2]
        ring
      · have hpP : p ∉ P := fun h => hd ((hmem p).mp h).1
        rw [LeanLab.Perelli1996.singF, if_neg hd, if_neg htwo, one_mul]
        dsimp only [b, LeanLab.Perelli1996.Triad22.twinC_factor, c]
        rw [if_neg hp, if_neg hpP, mul_one]
  have hc : HasProd c (∏ p ∈ P, c p) :=
    hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
  have hp := ((hasProd_ite_eq two (2 : ℝ)).mul
    LeanLab.Perelli1996.Triad22.twinC_multipliable.hasProd).mul hc
  have heq : (∏ p ∈ P, c p) = ∏ p ∈ F, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    calc
      _ = ∏ p ∈ P, (((p.1 : ℝ) - 1) / ((p.1 : ℝ) - 2)) :=
        prod_congr rfl fun p hp => if_pos hp
      _ = _ := prod_subtype_of_mem (s := F) (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))
        (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  calc
    LeanLab.Perelli1996.Sing m = ∏' p : {p : ℕ // p.Prime},
        (if p = two then (2 : ℝ) else 1) * b p * c p := by
      rw [LeanLab.Perelli1996.sing_eq]
      exact tprod_congr hfac
    _ = 2 * twinC * (∏ p ∈ P, c p) := hp.tprod_eq
    _ = S m := by rw [S, if_pos he, heq]

/-- Perelli Pintz 1993 pages 43 and 45. The signed Ramanujan coefficient
agrees with the absolutely summable coefficient at the corresponding
positive frequency. -/
theorem signed_ramanujan_coefficient_eq (m q : ℕ) :
    ((μ q : ℂ)) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ)) =
      LeanLab.Perelli1996.Series320.coefficient m q := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp [LeanLab.Perelli1996.Series320.coefficient_zero]
  unfold LeanLab.Perelli1996.Series320.coefficient
  congr 1
  rw [← show LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q (-(m : ℤ)) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m by
    rw [LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs _ _ hq]
    simp]
  by_cases hq1 : q = 1
  · subst q
    have hres : redRes 1 = {1} := by simp [redRes]
    have hzero : (range 1).filter (fun a : ℕ => a.Coprime 1) = {0} := by simp
    rw [ramanujanSum, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt,
      hres, hzero, sum_singleton, sum_singleton]
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, mul_zero, div_one, phase,
      LeanLab.PNTPort.LargeSieve.e, LeanLab.Perelli1996.Kernel.e, Complex.ofReal_zero, Complex.exp_zero]
    convert Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ)) using 1
    push_cast
    ring
  · have hq2 : 2 ≤ q := by omega
    have hres : redRes q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [redRes, mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨ha, haq⟩, hc⟩
        refine ⟨lt_of_le_of_ne haq ?_, hc⟩
        rintro rfl
        simp at hc
        omega
      · rintro ⟨haq, hc⟩
        refine ⟨⟨?_, haq.le⟩, hc⟩
        by_contra! ha
        have ha0 : a = 0 := by omega
        simp [ha0] at hc
        omega
    rw [ramanujanSum, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt, hres]
    refine sum_congr rfl fun a _ => ?_
    unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring

/-- Perelli Pintz 1993 page 45, the decomposition of the full binary
Ramanujan series into moduli at most X and the tail above X. -/
theorem singular_series_ramanujan_split (k : ℕ) (hk : 0 < k) (X : ℝ) (hX : 0 ≤ X) :
    (S (2 * k) : ℂ) =
      (∑ q ∈ Icc 1 ⌊X⌋₊, ((μ q : ℂ)) ^ 2 / (q.totient : ℂ) ^ 2 *
        ramanujanSum q (-((2 * k : ℕ) : ℤ))) + ramanujanTail (2 * k) X := by
  let m : ℕ := 2 * k
  let P := Icc 1 ⌊X⌋₊
  let f := LeanLab.Perelli1996.Series320.coefficient m
  have hm : 0 < m := by dsimp [m]; omega
  have he : Even m := ⟨k, by dsimp [m]; omega⟩
  have hs := (LeanLab.Perelli1996.Series320.summable_norm_coefficient m hm).of_norm
  have hdecomp := hs.sum_add_tsum_subtype_compl P
  have htail : ramanujanTail m X = ∑' q : {q : ℕ // q ∉ P}, f q := by
    change ramanujanTail m X = ∑' q : ↑({q : ℕ | q ∉ P} : Set ℕ), f q
    rw [_root_.tsum_subtype ({q : ℕ | q ∉ P} : Set ℕ) f]
    unfold ramanujanTail
    refine tsum_congr fun q => ?_
    simp only [Set.indicator]
    rw [signed_ramanujan_coefficient_eq]
    by_cases hq0 : q = 0
    · subst q
      simp [f, LeanLab.Perelli1996.Series320.coefficient_zero]
    · have hq : q ∉ P ↔ X < (q : ℝ) := by
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        simpa only [P, mem_Icc, hq1, true_and, not_le] using
          (Nat.floor_lt (a := X) (n := q) hX)
      simp only [Set.mem_ofPred_eq, hq, f]
  change (S m : ℂ) = (∑ q ∈ P, _) + ramanujanTail m X
  simp_rw [signed_ramanujan_coefficient_eq]
  rw [htail, hdecomp, LeanLab.Perelli1996.Series320.tsum_coefficient _ hm,
    sing_eq_product_corrections hm he]

/-- Perelli Pintz 1993 page 45, the two displays after display 7.
This proves the full A4 estimate using the established main integral. -/
theorem a4_sigma1_proved_t833 : A4Stmt :=
  sigma1_of_ramanujan_split a3_T_integral singular_series_ramanujan_split

/-- Perelli Pintz 1993 page 45, the tail above the modulus cutoff.
The existing squarefree Euler tail bound applies to the signed series. -/
theorem ramanujan_tail_rankin {σ X : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) (hX : 0 < X)
    (k : ℕ) (hk : 0 < k) :
    ‖ramanujanTail (2 * k) X‖ ≤ X ^ (-σ) * (Kc σ * Hs σ (2 * k)) := by
  let m : ℕ := 2 * k
  have hm : 0 < m := by dsimp [m]; omega
  let f : ArithmeticFunction ℂ := ⟨LeanLab.Perelli1996.Series320.coefficient m,
    LeanLab.Perelli1996.Series320.coefficient_zero m⟩
  have hfm : f.IsMultiplicative :=
    ⟨LeanLab.Perelli1996.Series320.coefficient_one m,
      fun {_ _} h => LeanLab.Perelli1996.Series320.coefficient_mul m _ _ h⟩
  have hp (q : ℕ) (hq : q.Prime) : f q =
      ((cPZ q (m : ℤ) / ((q : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    have hh := LeanLab.Perelli1996.Series320.coefficient_prime m q hq
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      linarith
    rw [LeanLab.Perelli1996.singF] at hh
    change LeanLab.Perelli1996.Series320.coefficient m q = _
    unfold cPZ
    by_cases hd : q ∣ m
    · have hd' : (q : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hd
      rw [if_pos hd] at hh
      rw [if_pos hd']
      rw [show ((q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 = 1 / ((q : ℝ) - 1) by
        field_simp [hq1.ne']]
      push_cast at hh ⊢
      linear_combination hh
    · have hd' : ¬ (q : ℤ) ∣ (m : ℤ) := fun h => hd (Int.natCast_dvd_natCast.mp h)
      rw [if_neg hd] at hh
      rw [if_neg hd']
      push_cast at hh ⊢
      linear_combination hh
  have hsq (q : ℕ) (hq : Squarefree q) : f q = (gS m q 0 : ℂ) := by
    rw [← hfm.prod_primeFactors hq, gS, gW, Complex.ofReal_prod]
    apply prod_congr rfl
    intro p hp'
    simpa only [Nat.cast_zero, sub_zero] using hp p (Nat.prime_of_mem_primeFactors hp')
  have hcut : (∑ q ∈ Icc 1 ⌊X⌋₊, f q) = (∑ q ∈ Zsq X X, gS m q 0 : ℝ) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊X⌋₊) Squarefree]
    have hz : (∑ q ∈ (Icc 1 ⌊X⌋₊).filter (fun q => ¬ Squarefree q), f q) = 0 :=
      sum_eq_zero fun q hq => LeanLab.Perelli1996.Series320.coefficient_nonsquarefree m q
        (mem_filter.mp hq).2
    rw [hz, add_zero, Complex.ofReal_sum]
    have hset : (Icc 1 ⌊X⌋₊).filter Squarefree = Zsq X X := by
      ext q
      simp only [Zsq, mem_filter]
      constructor
      · rintro ⟨hq, hsq'⟩
        exact ⟨hq, hsq', (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hX.le)⟩
      · rintro ⟨hq, hsq', _⟩
        exact ⟨hq, hsq'⟩
    refine sum_congr hset ?_
    intro q hq
    exact hsq q (mem_filter.mp hq).2.1
  have htail : ramanujanTail m X = ((S m - ∑ q ∈ Zsq X X, gS m q 0 : ℝ) : ℂ) := by
    have hs := singular_series_ramanujan_split k hk X hX.le
    change (S m : ℂ) = (∑ q ∈ Icc 1 ⌊X⌋₊, _) + ramanujanTail m X at hs
    simp_rw [signed_ramanujan_coefficient_eq] at hs
    change (S m : ℂ) = (∑ q ∈ Icc 1 ⌊X⌋₊, f q) + ramanujanTail m X at hs
    rw [hcut] at hs
    rw [Complex.ofReal_sub, hs]
    ring
  change ‖ramanujanTail m X‖ ≤ _
  rw [htail, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Nat.sub_zero] using
    (tail_pointwise hσ hσ2 (n := m) (m := 0) hm hX le_rfl)

/-- Perelli Pintz 1993 page 45, the local mean square tail.
The divisor weight of exponent one twelfth has bounded second moment
on the even integers in the paper's window. -/
theorem even_window_Hs_sq_le {N Y ε : ℝ} (hN : 3 ≤ N) (hε : 0 < ε)
    (hεmax : ε ≤ 5 / 12) (hY : N ^ (1 / 2 : ℝ) ≤ Y) (hYN : Y ≤ N) :
    ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2), Hs (1 / 12) (2 * k) ^ 2 ≤
      5 * Kc (1 / 12) * Y ^ (1 / 3 + ε) := by
  let H := Y ^ (1 / 3 + ε)
  let W := kRange (N / 2) (H / 2)
  let n := ⌈N + H⌉₊ + 1
  let R := W.image (fun k => n - 2 * k)
  have hN1 : 1 ≤ N := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1 (by norm_num)).trans hY
  have hH1 : 1 ≤ H := Real.one_le_rpow hY1 (by linarith)
  have hHN : H ≤ N :=
    (Real.rpow_le_self_of_one_le hY1 (by linarith : (1 / 3 : ℝ) + ε ≤ 1)).trans hYN
  have hHN16 : N ^ (1 / 6 : ℝ) ≤ H := by
    calc
      N ^ (1 / 6 : ℝ) = (N ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_mul (by linarith : 0 ≤ N)]
        norm_num
      _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ H := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hnR : (n : ℝ) ≤ 3 * N := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ N + H by linarith)
    dsimp only [n]
    push_cast
    linarith
  have hn16 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ 3 * H := by
    calc
      _ ≤ (3 * N) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hnR (by norm_num)
      _ = 3 ^ (1 / 6 : ℝ) * N ^ (1 / 6 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * H := mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
        hHN16 (by positivity) (by norm_num)
  have hkn (k : ℕ) (hk : k ∈ W) : 0 < 2 * k ∧ 2 * k < n := by
    have hk' := (mem_filter.mp hk).2
    have hk0 : 0 < (k : ℝ) := by linarith [hk'.1]
    have hknR : (2 : ℝ) * k < n := by
      have hceil : N + H ≤ (⌈N + H⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [n]
      push_cast
      linarith [hk'.2]
    exact ⟨by exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) hk0),
      by exact_mod_cast hknR⟩
  have hR (r : ℕ) (hr : r ∈ R) :
      (n : ℝ) - (N + H) - 1 < r ∧
        (r : ℝ) ≤ ((n : ℝ) - (N + H) - 1) + (H + 1) ∧ r < n := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    have hk' := (mem_filter.mp hk).2
    have hkn' := hkn k hk
    refine ⟨?_, ?_, by omega⟩ <;>
      rw [Nat.cast_sub hkn'.2.le] <;> push_cast <;> linarith [hk'.1, hk'.2]
  have hrel : (∑ k ∈ W, Hs (1 / 12) (2 * k) ^ 2) =
      ∑ r ∈ R, Hs (1 / 12) (n - r) ^ 2 := by
    rw [sum_image]
    · apply sum_congr rfl
      intro k hk
      have heq : n - (n - 2 * k) = 2 * k := by have := (hkn k hk).2; omega
      rw [heq]
    · intro k hk l hl heq
      change n - 2 * k = n - 2 * l at heq
      have := (hkn k hk).2
      have := (hkn l hl).2
      omega
  have hbound := sum_Hs_sq_le (σ := 1 / 12) (by norm_num) (by norm_num)
    (show 0 ≤ H + 1 by linarith) hR
  rw [show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num] at hbound
  change (∑ k ∈ W, Hs (1 / 12) (2 * k) ^ 2) ≤ _
  rw [hrel]
  refine hbound.trans ?_
  calc
    _ ≤ Kc (1 / 12) * (5 * H) :=
      mul_le_mul_of_nonneg_left (by linarith) (Kc_pos _).le
    _ = _ := by change _ = 5 * Kc (1 / 12) * H; ring

/-- Perelli Pintz 1993 page 45, the mean square of the Ramanujan tail
in the display before display 8. This has the exact type of A5. -/
theorem a5_tail_mean_square_proved_t833 : A5Stmt := by
  intro ε A hε hA
  let σ : ℝ := 1 / 12
  let K := Kc σ
  refine ⟨5 * K ^ 3, 3, ?_⟩
  intro N Y hN hY hYN
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hεmax : ε ≤ 5 / 12 := by
    by_contra! he
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (show 1 < N by linarith)
      (show (1 : ℝ) < 7 / 12 + ε by linarith)
    rw [Real.rpow_one] at hlt
    exact (not_lt_of_ge (hY.trans hYN)) hlt
  have hYhalf : N ^ (1 / 2 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 / 2 : ℝ) ≤ 7 / 12 + ε)).trans hY
  let H := Y ^ (1 / 3 + ε)
  let W := kRange (N / 2) (H / 2)
  let L := Real.log N
  let B := bigB ε A
  let X := L ^ B
  have hL1 : 1 ≤ L := one_le_log_of_three_le hN
  have hL : 0 < L := by linarith
  have hX : 0 < X := Real.rpow_pos_of_pos hL _
  have hE : -σ * 2 * B ≤ -A := by
    dsimp [σ, B, bigB]
    rw [show -(1 / 12 : ℝ) * 2 * (3 / ε * (2 * A + 25)) =
      -( (2 * A + 25) / (2 * ε)) by ring]
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA.le (show 0 ≤ 1 - ε by linarith)]
  have hbase : (X ^ (-σ)) ^ 2 ≤ L ^ (-A) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hX.le]
    change (L ^ B) ^ (-σ * 2) ≤ _
    rw [← Real.rpow_mul hL.le,
      show B * (-σ * 2) = -σ * 2 * B by ring]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hE
  have hterm (k : ℕ) (hk : k ∈ W) :
      ‖ramanujanTail (2 * k) X‖ ^ 2 ≤ L ^ (-A) * (K ^ 2 * Hs σ (2 * k) ^ 2) := by
    have hk' := (mem_filter.mp hk).2.1
    have hkpos : 0 < k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    have hb := ramanujan_tail_rankin (σ := σ) (by norm_num [σ]) (by norm_num [σ]) hX k hkpos
    calc
      _ ≤ (X ^ (-σ) * (K * Hs σ (2 * k))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (X ^ (-σ)) ^ 2 * (K ^ 2 * Hs σ (2 * k) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (by positivity)
  change (∑ k ∈ W, ‖ramanujanTail (2 * k) X‖ ^ 2) ≤ 5 * K ^ 3 * H * L ^ (-A)
  calc
    _ ≤ ∑ k ∈ W, L ^ (-A) * (K ^ 2 * Hs σ (2 * k) ^ 2) := sum_le_sum hterm
    _ = L ^ (-A) * (K ^ 2 * ∑ k ∈ W, Hs σ (2 * k) ^ 2) := by simp only [mul_sum]
    _ ≤ L ^ (-A) * (K ^ 2 * (5 * K * H)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (even_window_Hs_sq_le hN hε hεmax hYhalf hYN) (by positivity))
        (Real.rpow_nonneg hL.le _)
    _ = _ := by ring

/-- Perelli Pintz 1993 page 46, display 11. The long prime model
on a major arc implies the mean square estimate for the second remainder.
The long model uses the lab proof of Siegel Walfisz. -/
theorem a8_R2_mean_square_proved_t833 : A8Stmt := by
  intro ε A R hε hA hR
  let B := bigB ε A
  let D := B + R
  let E := 2 * B + 1
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨C, Y0, hC, _, hmodel⟩ :=
    LeanLab.Perelli1996.ArcModel320.leaf_arc_pointwise 1 one_pos D E hD hE
  have hlogRatio : ∀ N : ℝ, 3 ≤ N → ∀ Y : ℝ,
      N ^ (1 / 2 : ℝ) ≤ Y → Real.log N / 2 ≤ Real.log Y := by
    intro N hN Y hY
    have hNp : 0 < N := by linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNp (1 / 2)) hY
    rw [Real.log_rpow hNp] at hlog
    linarith
  have hgrow := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hgrow
  let C1 := C * 2 ^ D + 1
  let N0 := max N1 (max 3 (max ((max Y0 1) ^ 2) (Real.exp (2 ^ E))))
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  refine ⟨2 * C1 ^ 2, N0, ?_⟩
  intro N Y q a hN hY hYN hq ha
  have hN1' : N1 ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (max Y0 1) ^ 2 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNe : Real.exp (2 ^ E) ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNpos : 0 < N := by linarith
  have hY2 : N ^ (1 / 2 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
      (by linarith : (1 / 2 : ℝ) ≤ 7 / 12 + ε)).trans hY
  have hY0 : max Y0 1 ≤ Y := by
    have hroot := Real.sqrt_le_sqrt hN2
    rw [Real.sqrt_sq (show 0 ≤ max Y0 1 from zero_le_one.trans (le_max_right _ _)),
      Real.sqrt_eq_rpow] at hroot
    exact hroot.trans hY2
  have hYpos : 0 < Y := zero_lt_one.trans_le ((le_max_right _ _).trans hY0)
  let L := Real.log N
  let l := Real.log Y
  have hL1 : 1 ≤ L := one_le_log_of_three_le hN3
  have hL : 0 < L := by linarith
  have hlLo : L / 2 ≤ l := hlogRatio N hN3 Y hY2
  have hl : 0 < l := by linarith
  have hLbig : 2 ^ E ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hNe
    rwa [Real.log_exp] at h
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  have hqB : (q : ℝ) ≤ L ^ B :=
    (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hwidthLog : L ^ (2 * B) ≤ l ^ E := by
    calc
      _ = (L ^ E) / L := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL]
        congr 1
        dsimp only [E]
        ring
      _ ≤ L ^ E / (2 ^ E) := div_le_div_of_nonneg_left (by positivity) (by positivity) hLbig
      _ = (L / 2) ^ E := (Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2) E).symm
      _ ≤ l ^ E := Real.rpow_le_rpow (by positivity) hlLo hE.le
  have hqE := hqB.trans ((Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) |>.trans hwidthLog)
  have hmodelNorm : ‖((μ q : ℂ) / (q.totient : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_le_one]
    · have hμ : (|(μ q : ℤ)| : ℝ) ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      have hφ : (1 : ℝ) ≤ q.totient := by
        exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
      exact hμ.trans hφ
    · exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hWin : kRange 0 Y = Icc 1 ⌊Y⌋₊ := by
    ext n
    simp only [kRange, zero_add, mem_filter, mem_Icc, zero_le, true_and]
    rw [Nat.le_floor_iff hYpos.le]
    constructor
    · rintro ⟨_, hn0, hn⟩
      exact ⟨by exact_mod_cast hn0, hn⟩
    · rintro ⟨hn0, hn⟩
      exact ⟨Nat.cast_le.mp (hn.trans (Nat.le_ceil _)), by exact_mod_cast hn0, hn⟩
  let w := arcWidth N Y ε A q
  have hw : 0 < w := by dsimp [w, arcWidth, B, L]; positivity
  have hwbound : w ≤ L ^ (2 * B) / Y := by
    exact div_le_div_of_nonneg_left (by positivity) hYpos
      (le_mul_of_one_le_left hYpos.le hqR)
  have hpoint (η : ℝ) (hη : η ∈ xiArc N Y ε A q) :
      ‖secondR Y q a η‖ ≤ C1 * Y * L ^ (-D) := by
    have hη0 : |η| ≤ w := (abs_lt.mpr hη).le
    have hη1 : |η| ≤ l ^ E / Y :=
      hη0.trans (hwbound.trans (div_le_div_of_nonneg_right hwidthLog hYpos.le))
    have hh := hmodel Y ((le_max_left _ _).trans hY0) q hq1 hqE a (mem_filter.mp ha).2 η hη1
    simp only [one_mul] at hh
    have hprime : secondPoly Y ((a : ℝ) / q + η) =
        LeanLab.Perelli1996.Decomp88.primeSum ⌊Y⌋₊ ((a : ℝ) / q + η) := by
      rw [secondPoly, hWin, LeanLab.Perelli1996.Decomp88.primeSum]
      apply sum_subset
      · intro n hn
        exact mem_range.mpr (by have := (mem_Icc.mp hn).2; omega)
      · intro n hn hnot
        have hn0 : n = 0 := by
          have hlt := mem_range.mp hn
          simp only [mem_Icc, not_and_or] at hnot
          omega
        subst n
        simp
    have hT : LeanLab.Perelli1996.Kernel.T 0 (⌊Y⌋₊ + 1) η = 1 + secondT Y η := by
      unfold LeanLab.Perelli1996.Kernel.T secondT
      rw [hWin]
      simp only [zero_add]
      have hRange : range (⌊Y⌋₊ + 1) = insert 0 (Icc 1 ⌊Y⌋₊) := by
        ext n
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      rw [hRange, sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, LeanLab.Perelli1996.Kernel.e, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
      rfl
    have hEq : secondR Y q a η =
        (LeanLab.Perelli1996.Decomp88.primeSum ⌊Y⌋₊ ((a : ℝ) / q + η) -
          ((μ q : ℂ) / (q.totient : ℂ)) * LeanLab.Perelli1996.Kernel.T 0 (⌊Y⌋₊ + 1) η) +
          (μ q : ℂ) / (q.totient : ℂ) := by
      rw [secondR, hprime, hT]
      ring
    have hf : l ^ (-D) ≤ 2 ^ D * L ^ (-D) := by
      calc
        _ ≤ (L / 2) ^ (-D) := Real.rpow_le_rpow_of_nonpos (by positivity) hlLo (by linarith)
        _ = _ := by
          rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
    have hOne : 1 ≤ Y * L ^ (-D) := by
      have h := hN1 N hN1'
      have hg : L ^ D ≤ Y := by
        change ‖L ^ D‖ ≤ 1 * ‖N ^ (1 / 2 : ℝ)‖ at h
        have hp : 0 ≤ L ^ D := Real.rpow_nonneg hL.le _
        have hn : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
        simp only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hn, one_mul] at h
        exact h.trans hY2
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hg
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ C * Y * l ^ (-D) + 1 := add_le_add hh hmodelNorm
      _ ≤ C * Y * (2 ^ D * L ^ (-D)) + Y * L ^ (-D) :=
        add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) hOne
      _ = _ := by dsimp [C1]; ring
  have hcont : Continuous (fun η : ℝ => ‖secondR Y q a η‖ ^ 2) := by
    unfold secondR secondPoly secondT phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hvol : volume.real (xiArc N Y ε A q) = 2 * w := by
    rw [xiArc, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by change 0 ≤ w - -w; linarith)]
    change w - -w = _
    ring
  have hint : (∫ η in xiArc N Y ε A q, ‖secondR Y q a η‖ ^ 2) ≤
      (2 * w) * (C1 * Y * L ^ (-D)) ^ 2 := by
    have hfin : volume (xiArc N Y ε A q) ≠ ⊤ := by rw [xiArc, Real.volume_Ioo]; simp
    rw [← hvol, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on ?_ (integrableOn_const hfin) measurableSet_Ioo ?_
    · exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · intro η hη
      exact pow_le_pow_left₀ (norm_nonneg _) (hpoint η hη) 2
  refine hint.trans ?_
  calc
    _ ≤ 2 * (L ^ (2 * B) / Y) * (C1 * Y * L ^ (-D)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwbound (by norm_num)) (by positivity)
    _ = 2 * C1 ^ 2 * Y * L ^ (2 * B - 2 * D) := by
      have hpow : (L ^ (-D)) ^ 2 = L ^ (-(2 * D)) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hL.le]
        congr 1
        ring
      rw [mul_pow, mul_pow, hpow, mul_assoc, show 2 * B - 2 * D = 2 * B + -(2 * D) by ring,
        Real.rpow_add hL]
      field_simp
    _ ≤ 2 * C1 ^ 2 * Y * L ^ (-R) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [D]; linarith))
        (by positivity)
    _ = _ := by ring

/-! The assembly is not restated in this file. After the merge with main,
`LeanLab.Halupczok2012.Split398aMajor.major_energy_of_shortSW` already exists in
`Split398aMajor.lean`, with the same statement: it also has type
`type_of%` the `major_energy` proposition, with the `ShortSW` input as its
hypothesis. A second copy in the same namespace is a duplicate declaration, so
this file keeps only the helpers above. OMOS-fix codex task833, 2026-12-13. -/

end LeanLab.Halupczok2012.Split398aMajor
