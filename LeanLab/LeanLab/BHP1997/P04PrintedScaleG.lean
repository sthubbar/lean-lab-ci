/-
P0069 page 53. Recut of the g coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperCoefficientCore
import LeanLab.BHP1997.S64LowExcCharNonprincipal
import LeanLab.BHP1997.MeanValue132
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 43, proof of Lemma 29. Absorb the summed finite Perron error using
the sieve modulus growth from page 3. The proof follows the arithmetic in Prep1121LowExcLemma29. -/
theorem p04_printed_51_error_arith {ε : ℝ} (hε : 0 < ε) :
    ∀ A : ℝ, 0 < A → ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      q ≤ sieveQ ε x →
      ((q : ℝ) + 1) * (K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ)) ≤
        ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have eventuallyLogLe {A p R : ℝ} (hp : 0 < p) :
      ∀ᶠ x : ℝ in Filter.atTop, R * Real.log x ^ A ≤ x ^ p := by
    have hx1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x := Filter.eventually_ge_atTop 1
    rcases le_or_gt R 0 with hR | hR
    · filter_upwards [hx1] with x hx
      have h0 : 0 ≤ Real.log x ^ A := Real.rpow_nonneg (Real.log_nonneg hx) A
      have h1 : 0 ≤ x ^ p := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) p
      nlinarith
    · have hRpos : 0 < R := hR
      have ho := Asymptotics.isLittleO_iff.1
        (isLittleO_log_rpow_rpow_atTop A hp) (inv_pos.2 hRpos)
      filter_upwards [ho, hx1] with x hx hx1'
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) p)] at hx
      have h0 : 0 ≤ Real.log x ^ A := Real.rpow_nonneg (Real.log_nonneg hx1') A
      rw [abs_of_nonneg h0] at hx
      have h2 : R * (R⁻¹ * x ^ p) = x ^ p := by field_simp
      linarith [mul_le_mul_of_nonneg_left hx hRpos.le, h2]
  intro A hA K hK
  set c : ℝ := 1 / 16 - 1 / 10 ^ 5 with hcdef
  clear_value c
  have hc0 : 0 < c := by rw [hcdef]; norm_num
  have hhalf : 0 < 2 * c - 1 / 50 := by rw [hcdef]; norm_num
  have hp : 0 < (11 / 20 + ε) * (2 * c - 1 / 50) := by
    have h : 0 < 11 / 20 + ε := by linarith
    positivity
  -- the Perron error times `log^A` is eventually below `x^((11/20+ε)(2c-1/50))`
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 32 * K * Real.log x ^ A ≤
      x ^ ((11 / 20 + ε) * (2 * c - 1 / 50)) := eventuallyLogLe hp
  -- `Q ≈ Y^c` is eventually at least `8`
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (8 : ℝ) ≤ x ^ ((11 / 20 + ε) * c) :=
    (tendsto_rpow_atTop (show 0 < (11 / 20 + ε) * c by positivity)).eventually
      (Filter.eventually_ge_atTop 8)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x := Filter.eventually_ge_atTop 1
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨max C 2, ?_⟩
  intro x hx q hq1 hqQ
  obtain ⟨hxC, hx8, hx1⟩ := hC x (le_trans (le_max_left _ _) hx)
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set L : ℝ := Real.log x ^ (-A) with hLdef
  clear_value Y L
  have hY0 : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLpos : 0 < L := by rw [hLdef]; exact Real.rpow_pos_of_pos hlogpos _
  have hLaL : Real.log x ^ A * L = 1 := by
    rw [hLdef, ← Real.rpow_add hlogpos]
    simp
  have hq2 : ((q : ℝ) + 1) ≤ 2 * q := by
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  -- `sieveQ` is the floor of `Y^c / 2`
  have hQeq : (sieveQ ε x : ℝ) = ⌊Y ^ c / 2⌋₊ := by
    unfold sieveQ
    rw [← hYdef]
    have hpow : (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) = Y ^ c := by
      rw [← Real.rpow_mul hY0.le,
        show (2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2) = c by rw [hcdef]; ring]
    rw [hpow]
  have h8 : 8 ≤ Y ^ c := by
    have h := hx8
    rw [Real.rpow_mul hx0.le, ← hYdef] at h
    exact h
  -- the lower bound for the sieve modulus
  have hQlow : Y ^ c / 4 ≤ (sieveQ ε x : ℝ) := by
    rw [hQeq]
    have hfloor := Nat.sub_one_lt_floor (Y ^ c / 2)
    linarith
  have hQpos : 0 < (sieveQ ε x : ℝ) := lt_of_lt_of_le (by positivity) hQlow
  have hYcsq : Y ^ c * Y ^ c = Y ^ (2 * c) := by
    rw [← Real.rpow_add hY0, show c + c = 2 * c by ring]
  have hQsq : Y ^ (2 * c) ≤ 16 * (sieveQ ε x : ℝ) ^ 2 := by
    have h4 : Y ^ c ≤ 4 * (sieveQ ε x : ℝ) := by linarith
    have h5 : Y ^ c * Y ^ c ≤ (4 * (sieveQ ε x : ℝ)) * (4 * (sieveQ ε x : ℝ)) :=
      mul_self_le_mul_self (by positivity) h4
    rw [← hYcsq]
    nlinarith [h5]
  -- the `log^A` chunk is below `Y^(2c) / Y^(1/50)`
  have hlogc : 32 * K * Real.log x ^ A ≤ Y ^ (2 * c - 1 / 50) := by
    have h := hxC
    rw [Real.rpow_mul hx0.le, ← hYdef] at h
    exact h
  have hYb : 0 < Y ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hY0 _
  rw [Real.rpow_sub hY0] at hlogc
  have hstep1 : 32 * K * Real.log x ^ A * Y ^ (1 / 50 : ℝ) ≤ Y ^ (2 * c) := by
    have h := mul_le_mul_of_nonneg_right hlogc hYb.le
    rwa [div_mul_cancel₀ _ hYb.ne'] at h
  have hstep2 : 2 * K * Real.log x ^ A * Y ^ (1 / 50 : ℝ) ≤ (sieveQ ε x : ℝ) ^ 2 := by
    nlinarith [hstep1, hQsq]
  -- multiply by `log^(-A)`, which cancels the `log^A`
  have hstep3 : 2 * K * Y ^ (1 / 50 : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) ^ 2 * L := by
    have hmul := mul_le_mul_of_nonneg_right hstep2 hLpos.le
    have he : 2 * K * Real.log x ^ A * Y ^ (1 / 50 : ℝ) * L = 2 * K * Y ^ (1 / 50 : ℝ) := by
      calc 2 * K * Real.log x ^ A * Y ^ (1 / 50 : ℝ) * L
          = 2 * K * Y ^ (1 / 50 : ℝ) * (Real.log x ^ A * L) := by ring
        _ = 2 * K * Y ^ (1 / 50 : ℝ) := by rw [hLaL, mul_one]
    rw [he] at hmul
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hQ2L : 0 ≤ (sieveQ ε x : ℝ) ^ 2 * L := by positivity
    nlinarith [hmul, hQ2L, hq1']
  calc ((q : ℝ) + 1) * (K * Y * Y ^ (1 / 50 : ℝ))
      ≤ (2 * q) * (K * Y * Y ^ (1 / 50 : ℝ)) := by
        have hKY : 0 ≤ K * Y * Y ^ (1 / 50 : ℝ) := by positivity
        nlinarith [hq2, hKY]
    _ = 2 * (q : ℝ) * K * Y * Y ^ (1 / 50 : ℝ) := by ring
    _ ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * L := by
        rw [show 2 * (q : ℝ) * K * Y * Y ^ (1 / 50 : ℝ)
              = 2 * K * Y ^ (1 / 50 : ℝ) * ((q : ℝ) * Y) by ring]
        have hqY : 0 ≤ (q : ℝ) * Y := by positivity
        calc 2 * K * Y ^ (1 / 50 : ℝ) * ((q : ℝ) * Y)
            ≤ ((q : ℝ) * (sieveQ ε x : ℝ) ^ 2 * L) * ((q : ℝ) * Y) :=
              mul_le_mul_of_nonneg_right hstep3 hqY
          _ = ((q : ℝ) * sieveQ ε x) ^ 2 * Y * L := by ring

/-- LEAF: P0069 pages 43 and 44, proof of Lemma 29 and display 5.3.
The squared window norm for one nonprincipal character is controlled by its weighted moment
and the Perron truncation error. The existing proof in
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves` reduces to this statement by simplifying
the delta of a nonprincipal character. -/
theorem p04_nonprincipal_perron_energy (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                  ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
  obtain ⟨K, hK, C, hC⟩ := S64LowExcCharNP.leaf_char_nonprincipal_of_leaves b hε hb
  refine ⟨K, hK, C, fun x hx q hq hqQ z hzlo hzhi χ hχ => ?_⟩
  simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, sub_zero] using
    hC x hx q hq hqQ z hzlo hzhi χ hχ

/-- P0069 pages 43 and 44. The nonprincipal part of Lemma 29 with the printed moment scale.
CONDITIONAL on the moment hypothesis and `p04_nonprincipal_perron_energy`. -/
theorem p04_window_from_printed_51
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK, CP, hP⟩ := p04_nonprincipal_perron_energy b hε hb
  obtain ⟨CV, hV⟩ := h51 A hA A hA
  obtain ⟨CE, hE⟩ := p04_printed_51_error_arith hε A hA K hK
  let T := max CE (max (K * CV + 1) 2)
  let C := max (max CP CV) T
  refine ⟨C, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxP : CP ≤ x := (le_max_left CP CV).trans ((le_max_left _ _).trans hx)
  have hxV : CV ≤ x := (le_max_right CP CV).trans ((le_max_left _ _).trans hx)
  have hxE : CE ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx2 : 2 ≤ x :=
    (le_max_right (K * CV + 1) 2).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  let Y := x ^ (11 / 20 + ε)
  let P := (q : ℝ) * sieveQ ε x
  let L := Real.log x ^ (-A)
  let R := P ^ 2 * Y * L
  let e := K * Y * Y ^ (1 / 50 : ℝ)
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q
  let F := S.filter (· ≠ 1)
  let W := fun χ : DirichletCharacter ℂ q =>
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2
  let V := fun χ : DirichletCharacter ℂ q =>
    ∫ t in (-Y)..Y,
      ‖∑ m ∈ rightInterval ε x,
          (b x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((Y / P) ^ 2 + t ^ 2)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hP0 : 0 < P :=
    mul_pos (lt_of_lt_of_le zero_lt_one hq') (lt_of_lt_of_le zero_lt_one hQ')
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (sq_nonneg _) hY0.le) hL0
  have he0 : 0 ≤ e :=
    mul_nonneg (mul_nonneg hK hY0.le) (Real.rpow_nonneg hY0.le _)
  have hF : S.erase 1 = F := by
    ext χ
    simp [F, and_comm]
  change (∑ χ ∈ S.erase 1, W χ) ≤ C * P ^ 2 * Y * L
  rw [hF]
  have hPer (χ : DirichletCharacter ℂ q) (hχF : χ ∈ F) :
      W χ ≤ K * Y ^ 2 * V χ + e := by
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχF).2
    simpa only [W, V, e, Y, P] using hP x hxP q hq hqQ z hz1 hz2 χ hχ
  have hV' : (∑ χ ∈ F, V χ) ≤ CV * (Y / (Y / P) ^ 2) * L :=
    hV x hxV q hq hqQ
  have hVert := mul_le_mul_of_nonneg_left hV' (mul_nonneg hK (sq_nonneg Y))
  have hscale : K * Y ^ 2 * (CV * (Y / (Y / P) ^ 2) * L) = (K * CV) * R := by
    calc
      _ = K * CV * (Y ^ 2 * (Y / (Y / P) ^ 2)) * L := by ring
      _ = _ := by
        have hscale' : Y ^ 2 * (Y / (Y / P) ^ 2) = P ^ 2 * Y := by field_simp
        dsimp [R]
        rw [← hscale']
        ring
  rw [hscale] at hVert
  have hcard : ((F.card : ℕ) : ℝ) ≤ q :=
    calc
      (F.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by
        exact_mod_cast Finset.card_le_univ F
      _ ≤ q := by
        have : NeZero q := ⟨by omega⟩
        have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
        have hcount := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        rw [Nat.card_eq_fintype_card] at hcount
        rw [hcount]
        exact_mod_cast Nat.totient_le q
  have hError : ((F.card : ℕ) : ℝ) * e ≤ R :=
    (mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) he0).trans
      (hE x hxE q hq hqQ)
  have hC : K * CV + 1 ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  calc
    _ ≤ ∑ χ ∈ F, (K * Y ^ 2 * V χ + e) :=
      Finset.sum_le_sum fun χ hχ => hPer χ hχ
    _ = K * Y ^ 2 * (∑ χ ∈ F, V χ) + ((F.card : ℕ) : ℝ) * e := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * CV) * R + R := add_le_add hVert hError
    _ = (K * CV + 1) * R := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right hC hR0
    _ = C * P ^ 2 * Y * L := by dsimp [R]; ring

/-- P0069 pages 43 and 44. Use one common threshold and constant for the two estimates.
CONDITIONAL on the display 5.1 estimate and `p04_nonprincipal_perron_energy`. -/
theorem p04_piece_from_printed_51
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (h51 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h51
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := p04_window_from_printed_51 b hε hb E
    (fun A hA A' hA' => (hE A hA A' hA').imp
      fun C hC x hx q hq hqQ => (hC x hx q hq hqQ).2) A hA
  refine ⟨max (max C1 C2) 3, fun x hx q hq hqQ => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have h1x : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2x : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1M : C1 ≤ max (max C1 C2) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : C2 ≤ max (max C1 C2) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · refine le_trans (hC1 x h1x q hq hqQ).1 ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _)
  · refine le_trans (hC2 x h2x q hq hqQ z hz1 hz2) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M (sq_nonneg _)) hY0) hLA

/-- LEAF: the g-piece coefficient equals the displayed convolution sum with the indicator of n = 1 weighted by the sifting indicator of k divided by n, which is the identity needed to feed it into the display 5.1 estimate. -/
theorem p04_piece_g_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperG ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hexp : 0 ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    norm_num at hε8 ⊢
    linarith
  rw [Finset.sum_eq_single 1]
  · simp [upperG]
  · intro n _ hn
    simp [hn]
  · intro h1
    exfalso
    apply h1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd k, hk0⟩, ?_⟩
    have h1le : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
    have := Real.one_le_rpow h1le hexp
    simpa using this

/-- LEAF: P0069 pages 43 and 49. Lemma 34 applies with the coefficient supported at one.
The weighted moment uses the printed prefactor. The exceptional set obeys the page 3 count.
CONDITIONAL on Theorem 4, Lemma 9 and the open Lemma 34 estimates
l34s_f_lemma30, l34s_g_big_lemma33 and l34s_g_small_iterate. -/
theorem p04_g_printed_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperG ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine l34s_lemma34_51 h4 h9 hε hε8
    (fun _ n => if n = 1 then 1 else 0)
    (fun x m => upperG ε (x ^ (11 / 20 + ε)) m) (B := 0) ⟨1, ?_⟩ ?_
  · intro x n
    split_ifs <;> simp
  · exact p04_piece_g_convolution hε8

/-- P0069 page 53. The unchanged g window statement follows from the printed moment and Lemma 29.
CONDITIONAL on `p04_g_printed_51` and `p04_nonprincipal_perron_energy`. -/
theorem p04_g_mean_square_printed_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  apply p04_piece_from_printed_51 (fun x m => upperG ε (x ^ (11 / 20 + ε)) m) (B := 0) hε
  · refine ⟨1, fun x m => ?_⟩
    rw [Real.rpow_zero, mul_one, upperG, abs_of_nonneg (upperRough_nonneg _ _)]
    unfold upperRough
    split_ifs <;> norm_num
  · exact p04_g_printed_51 h4 h9 hε hε8

end LeanLab.BHP1997.DecompC165d
