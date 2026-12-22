import LeanLab.Halupczok2012.ShortSWPrincipal
import LeanLab.Halupczok2012.CharExpansion398c
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
Perelli, Pintz and Salerno 1985 page 2 theorem gives the nonprincipal
case of PP1993 page 45 display 6 via progression errors.
https://doi.org/10.1007/BF01388653
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.ShortSiegelWalfisz

open Filter Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Subdivision of the window in PPS1985 page 1 display 1.1.
Each complete step is charged by its length. The final step is charged by the
largest allowed length. -/
theorem abs_sub_le_of_interval_steps {F step : ℝ → ℝ} {a b C M : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hstep : ∀ x, a ≤ x → x ≤ b → 1 ≤ step x ∧ step x ≤ M)
    (hlocal : ∀ x, a ≤ x → x ≤ b → ∀ h, 0 ≤ h → h ≤ step x →
      |F (x + h) - F x| ≤ C * step x) :
    |F b - F a| ≤ C * (b - a + M) := by
  have hM : 0 ≤ M := zero_le_one.trans ((hstep a le_rfl hab).1.trans (hstep a le_rfl hab).2)
  have aux (n : ℕ) : ∀ x, a ≤ x → x ≤ b → b - x ≤ (n : ℝ) →
      |F b - F x| ≤ C * (b - x + M) := by
    induction n with
    | zero =>
        intro x _ hxb hlen
        have h : x = b := by push_cast at hlen; linarith
        simp only [h, sub_self, abs_zero, zero_add]
        exact mul_nonneg hC hM
    | succ n ih =>
        intro x hax hxb hlen
        obtain ⟨hs1, hsM⟩ := hstep x hax hxb
        by_cases hlast : b - x ≤ step x
        · have ht := hlocal x hax hxb (b - x) (sub_nonneg.mpr hxb) hlast
          rw [show x + (b - x) = b by ring] at ht
          exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
        · let z := x + step x
          have hxz : x ≤ z := by dsimp [z]; linarith
          have hzb : z ≤ b := by dsimp [z]; linarith only [lt_of_not_ge hlast]
          have hrem : b - z ≤ (n : ℝ) := by
            rw [Nat.cast_succ] at hlen
            dsimp [z]
            linarith only [hlen, hs1]
          have hright := ih z (hax.trans hxz) hzb hrem
          have hleft := hlocal x hax hxb (step x) (by linarith) le_rfl
          calc
            _ = |(F b - F z) + (F z - F x)| := by congr 1; ring
            _ ≤ |F b - F z| + |F z - F x| := abs_add_le ..
            _ ≤ C * (b - z + M) + C * step x := add_le_add hright hleft
            _ = _ := by dsimp [z]; ring
  exact aux ⌈b - a⌉₊ a le_rfl hab (Nat.le_ceil _)

/-- LEAF: HARD. Perelli, Pintz and Salerno 1985 page 2 theorem and page 1
display 1.1. The three maxima are encoded by arbitrary choices for each modulus.
https://doi.org/10.1007/BF01388653 -/
def PPS1985Printed : Prop :=
  ∀ θ A : ℝ, 7 / 12 < θ → θ ≤ 1 → 0 < A →
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
        (∀ q, 0 < h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊, ppsTerm (z q) (h q) q (a q) ≤
          C * x ^ θ * log x ^ (-A)

/-- PPS1985 page 1 display 1.1 restricted to one modulus.
CONDITIONAL ON the PPS1985 theorem. -/
theorem pps1985_one_progression (hpps : PPS1985Printed)
    {θ A : ℝ} (hθ : 7 / 12 < θ) (hθ₁ : θ ≤ 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x ^ (1 / 40 : ℝ) →
      ∀ a : ℤ, Int.gcd a q = 1 → ∀ z : ℝ, x / 2 < z → z ≤ x →
      ∀ h : ℝ, 0 ≤ h → h ≤ x ^ θ →
        ppsTerm z h q a ≤ C * x ^ θ * log x ^ (-A) := by
  obtain ⟨C, hC, hmean⟩ := hpps θ A hθ hθ₁ hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmean] with x hx hmean q hq hqx a ha z hzx hzx' h hh hh'
  classical
  rcases hh.eq_or_lt with rfl | hh
  · simp [ppsTerm]
    have := log_nonneg hx
    positivity
  let reps : ℕ → ℤ := Function.update (fun _ => 1) q a
  have hreps (r : ℕ) : Int.gcd (reps r) r = 1 := by
    by_cases hr : r = q
    · subst r
      simpa [reps] using ha
    · simp [reps, Function.update_of_ne hr]
  have hqmem : q ∈ Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊ :=
    mem_Icc.mpr ⟨hq, Nat.le_floor hqx⟩
  have hs := hmean reps (fun _ => h) (fun _ => z) hreps (fun _ => ⟨hh, hh'⟩)
    (fun _ => ⟨hzx, hzx'⟩)
  have hsingle := single_le_sum
    (f := fun r => ppsTerm z h r (reps r))
    (fun r (_ : r ∈ Icc 1 ⌊x ^ (1 / 40 : ℝ)⌋₊) => abs_nonneg _) hqmem
  simpa only [reps, Function.update_self] using hsingle.trans hs

/-- The elementary initial segment bound used before applying PPS1985 page 1
display 1.1 at a large left endpoint. -/
theorem ppsTerm_le_const_mul_endpoint {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    ppsTerm x (z - x) q a ≤ (log 4 + 5) * z := by
  have hz := hx.trans hxz
  have hw := Resplit398c.psiAP_add_sub (z := x) (sub_nonneg.mpr hxz) q a
  rw [show x + (z - x) = z by ring] at hw
  have hmono : 0 ≤ psiAP z q a - psiAP x q a := by
    rw [hw]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hψ : psiAP z q a - psiAP x q a ≤ Chebyshev.psi z := by
    rw [hw, Chebyshev.psi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hn, _⟩ := mem_filter.mp hn
      obtain ⟨hnl, hnu⟩ := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hnl, hnu⟩
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hφ : 1 ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hdiv : (z - x) / (q.totient : ℝ) ≤ z :=
    (div_le_self (sub_nonneg.mpr hxz) hφ).trans (sub_le_self _ hx)
  unfold ppsTerm
  rw [show x + (z - x) = z by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hmono, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxz) (by positivity))]
  linarith only [hψ, Chebyshev.psi_le_const_mul_self hz, hdiv]

/-- A fixed exponent in PPS1985 page 2 gives the progression estimate uniformly
over the window lengths in PP1993 page 45 display 6.
CONDITIONAL ON the PPS1985 theorem. -/
theorem pps1985_uniform_progression (hpps : PPS1985Printed)
    {ε D A : ℝ} (hε : 0 < ε) (_hD : 0 < D) (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ log N ^ D → ∀ a : ℤ, Int.gcd a q = 1 →
        ppsTerm (N - Y) Y q a ≤ K * Y * log N ^ (-A) := by
  let θ := 7 / 12 + min (ε / 2) (1 / 12 : ℝ)
  have hθ : 7 / 12 < θ := by dsimp [θ]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 12)]
  have hθpos : 0 < θ := (by norm_num : (0 : ℝ) < 7 / 12).trans hθ
  have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith [min_le_right (ε / 2) (1 / 12 : ℝ)]
  have hθε : θ ≤ 7 / 12 + ε := by dsimp [θ]; linarith [min_le_left (ε / 2) (1 / 12 : ℝ)]
  obtain ⟨C, hC, hCbound⟩ := pps1985_one_progression hpps hθ hθ₁ hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp hCbound
  obtain ⟨Q₀, hQ₀⟩ := eventually_log_rpow_le D (by norm_num : (0 : ℝ) < 1 / 80)
  obtain ⟨R₀, hR₀⟩ := eventually_log_rpow_le A (by norm_num : (0 : ℝ) < 1 / 12)
  let J := C * (1 / 2 : ℝ) ^ (-A)
  have hJ : 0 < J := mul_pos hC (rpow_pos_of_pos (by norm_num) _)
  refine ⟨2 * J + (log 4 + 5), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (exp 1), eventually_ge_atTop Q₀, eventually_ge_atTop R₀,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop T]
    with N hN hNQ hNR hRT Y hY hYN q hq hqN a ha
  have hNpos := (exp_pos 1).trans_le hN
  have hN1 := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hL : 1 ≤ log N := (le_log_iff_exp_le hNpos).mpr hN
  have hLp := zero_lt_one.trans_le hL
  let x := N - Y
  let R := N ^ (1 / 2 : ℝ)
  let z := max x R
  have hx : 0 ≤ x := sub_nonneg.mpr hYN
  have hYpos := (rpow_pos_of_pos hNpos (7 / 12 + ε)).trans_le hY
  have hR1 : 1 ≤ R := one_le_rpow hN1 (by norm_num)
  have hRpos := zero_lt_one.trans_le hR1
  have hxz : x ≤ z := le_max_left _ _
  have hRz : R ≤ z := le_max_right _ _
  have hzN : z ≤ N := max_le (sub_le_self _ hYpos.le) (by
    simpa only [R, rpow_one] using
      (rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have hqR : (q : ℝ) ≤ R ^ (1 / 40 : ℝ) := by
    calc
      _ ≤ log N ^ D := hqN
      _ ≤ N ^ (1 / 80 : ℝ) := hQ₀ N hNQ
      _ = _ := by rw [show (1 / 80 : ℝ) = (1 / 2) * (1 / 40) by norm_num, rpow_mul hNpos.le]
  have hRsave : R ≤ Y * log N ^ (-A) := by
    rw [rpow_neg hLp.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (rpow_pos_of_pos hLp _)).mpr
    calc
      _ ≤ R * N ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left (hR₀ N hNR) hRpos.le
      _ = N ^ (7 / 12 : ℝ) := by dsimp [R]; rw [← rpow_add hNpos]; norm_num
      _ ≤ N ^ (7 / 12 + ε) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ Y := hY
  let F : ℝ → ℝ := fun u => psiAP u q a - u / q.totient
  have hsteps (u : ℝ) (hzu : z ≤ u) (huN : u ≤ N) : 1 ≤ u ^ θ ∧ u ^ θ ≤ N ^ θ :=
    ⟨one_le_rpow (hR1.trans (hRz.trans hzu)) hθpos.le,
      rpow_le_rpow (hRpos.le.trans (hRz.trans hzu)) huN hθpos.le⟩
  have hlocal (u : ℝ) (hzu : z ≤ u) (_huN : u ≤ N) (h : ℝ) (hh : 0 ≤ h) (hhu : h ≤ u ^ θ) :
      |F (u + h) - F u| ≤ (J * log N ^ (-A)) * u ^ θ := by
    have hRu := hRz.trans hzu
    have hup := hRpos.trans_le hRu
    have hlog : (1 / 2 : ℝ) * log N ≤ log u := by
      have hl := log_le_log hRpos hRu
      rw [show log R = (1 / 2 : ℝ) * log N from log_rpow hNpos _] at hl
      exact hl
    have hqU := hqR.trans (rpow_le_rpow hRpos.le hRu (by norm_num : (0 : ℝ) ≤ 1 / 40))
    have hu0 : T ≤ u := hRT.trans hRu
    have hs := hT u hu0 q hq hqU a ha u (by linarith) le_rfl h hh hhu
    have heq : F (u + h) - F u = psiAP (u + h) q a - psiAP u q a - h / q.totient := by
      dsimp [F]
      ring
    rw [heq]
    refine hs.trans ?_
    calc
      _ ≤ C * u ^ θ * (((1 / 2 : ℝ) * log N) ^ (-A)) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hlog (neg_nonpos.mpr hA.le))
          (by positivity)
      _ = _ := by rw [mul_rpow (by norm_num) hLp.le]; dsimp [J]; ring
  have hbulk := abs_sub_le_of_interval_steps hzN (by positivity : 0 ≤ J * log N ^ (-A)) hsteps hlocal
  have hbulk' : |F N - F z| ≤ (2 * J) * (Y * log N ^ (-A)) := by
    have hM := (rpow_le_rpow_of_exponent_le hN1 hθε).trans hY
    calc
      _ ≤ (J * log N ^ (-A)) * (N - z + N ^ θ) := hbulk
      _ ≤ (J * log N ^ (-A)) * (2 * Y) :=
        mul_le_mul_of_nonneg_left (by dsimp only [x] at hxz; linarith only [hM, hxz]) (by positivity)
      _ = _ := by ring
  have htail : |F z - F x| ≤ (log 4 + 5) * (Y * log N ^ (-A)) := by
    rcases le_or_gt R x with hl | hl
    · rw [show z = x from max_eq_left hl, sub_self, abs_zero]
      positivity
    · rw [show z = R from max_eq_right hl.le]
      have heq : |F R - F x| = ppsTerm x (R - x) q a := by
        unfold ppsTerm
        rw [show x + (R - x) = R by ring]
        congr 1
        dsimp [F]
        ring
      rw [heq]
      exact (ppsTerm_le_const_mul_endpoint hq a hx hl.le).trans
        (mul_le_mul_of_nonneg_left hRsave (by positivity))
  have heq : ppsTerm x Y q a = |(F N - F z) + (F z - F x)| := by
    unfold ppsTerm
    rw [show x + Y = N by dsimp [x]; ring]
    congr 1
    dsimp [F, x]
    ring
  change ppsTerm x Y q a ≤ _
  rw [heq]
  exact (abs_add_le ..).trans ((add_le_add hbulk' htail).trans_eq (by ring))

/-- A character interval error is the weighted sum of the progression
errors from PPS1985 display 1.1. Nonunits contribute zero. -/
theorem character_interval_eq_sum_pps_errors {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z h : ℝ} (hh : 0 ≤ h) :
    (∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊, (Λ n : ℂ) * χ (n : ZMod q)) -
      Split398aMajor.deltaChi χ * (h : ℂ) =
      ∑ a : ZMod q, χ a * ((psiAP (z + h) q a.val - psiAP z q a.val - h / q.totient : ℝ) : ℂ) := by
  let s : Finset ℕ := Ioc ⌊z⌋₊ ⌊z + h⌋₊
  have hsum : ∑ a : ZMod q, χ a = Split398aMajor.deltaChi χ * (q.totient : ℂ) := by
    by_cases hχ : χ = 1
    · subst χ
      rw [Split398aMajor.deltaChi, ite_eq_left rfl, one_mul,
        MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · rw [MulChar.sum_eq_zero_of_ne_one hχ, Split398aMajor.deltaChi, ite_eq_right hχ, zero_mul]
  have hfiber (a : ZMod q) :
      ((psiAP (z + h) q a.val - psiAP z q a.val : ℝ) : ℂ) =
        ∑ n ∈ s with ((n : ℕ) : ZMod q) = a, (Λ n : ℂ) := by
    rw [Resplit398c.psiAP_add_sub hh, Complex.ofReal_sum]
    congr 1
    ext n
    simp only [s, mem_filter]
    simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsplit (a : ZMod q) :
      ((psiAP (z + h) q a.val - psiAP z q a.val - h / q.totient : ℝ) : ℂ) =
        ((psiAP (z + h) q a.val - psiAP z q a.val : ℝ) : ℂ) -
          ((h / q.totient : ℝ) : ℂ) := Complex.ofReal_sub _ _
  simp_rw [hsplit, mul_sub]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hmain :
      Split398aMajor.deltaChi χ * (q.totient : ℂ) * ((h / q.totient : ℝ) : ℂ) =
        Split398aMajor.deltaChi χ * (h : ℂ) := by
    push_cast
    field_simp
  rw [sum_sub_distrib, ← sum_mul, hsum, hmain, sub_left_inj]
  simp_rw [hfiber, mul_sum]
  symm
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun n : ℕ => (n : ZMod q))
    (fun n (_ : n ∈ s) => mem_univ (n : ZMod q))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun n hn => ?_
  rw [(mem_filter.mp hn).2, mul_comm]

/-- The character estimate in PP1993 page 45 display 6.
CONDITIONAL ON the PPS1985 theorem. The number of residue classes costs
at most an extra factor of log N to the power D. -/
theorem character_interval_of_pps1985 (hpps : PPS1985Printed)
    {ε D A : ℝ} (hε : 0 < ε) (hD : 0 < D) (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ log N ^ D →
      ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ kRange (N - Y) Y, (Λ n : ℂ) * χ (n : ZMod q)) -
        Split398aMajor.deltaChi χ * (Y : ℂ)‖ ≤ K * Y * log N ^ (-A) := by
  obtain ⟨K, hK, hPPS⟩ := pps1985_uniform_progression hpps hε hD (add_pos hA hD)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hPPS, eventually_ge_atTop (exp 1)] with N hPPS hN Y hY hYN q hq hqN χ
  let : NeZero q := ⟨by omega⟩
  have hNp := (exp_pos 1).trans_le hN
  have hLp := zero_lt_one.trans_le ((le_log_iff_exp_le hNp).mpr hN)
  have hYp := (rpow_pos_of_pos hNp (7 / 12 + ε)).trans_le hY
  let z := N - Y
  have hz : 0 ≤ z := sub_nonneg.mpr hYN
  rw [Split398aMajorLeaves.kRange_eq_floor_Ioc hz hYp.le,
    character_interval_eq_sum_pps_errors χ hYp.le]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _a : ZMod q, K * Y * log N ^ (-(A + D)) := sum_le_sum (fun a _ => ?_)
    _ ≤ _ := ?_
  · by_cases ha : IsUnit a
    · have hacop : a.val.Coprime q := (ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)
      have hgc : Int.gcd (a.val : ℤ) q = 1 := by exact hacop
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one a)).trans
        (hPPS Y hY hYN q hq hqN a.val hgc)
    · rw [MulChar.map_nonunit χ ha, zero_mul, norm_zero]
      positivity
  · rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    calc
      _ ≤ log N ^ D * (K * Y * log N ^ (-(A + D))) :=
        mul_le_mul_of_nonneg_right hqN (by positivity)
      _ = K * Y * (log N ^ D * log N ^ (-(A + D))) := by ring
      _ = _ := by rw [← rpow_add hLp, show D + -(A + D) = -A by ring]

/-- The sealed ShortSW of PP1993 page 45 display 6 follows from its principal
and nonprincipal cases. CONDITIONAL ON HuxleyPsiInterval and PPS1985Printed. -/
theorem shortSW_of_huxley_and_pps1985 (huxley : HuxleyPsiInterval) (hpps : PPS1985Printed) :
    Split398aMajor.ShortSW := by
  intro ε D A hε hD hA
  obtain ⟨KP, hKP, hP⟩ := principal_window_of_huxley huxley hε hD hA
  obtain ⟨KN, hKN, hN⟩ := character_interval_of_pps1985 hpps hε hD hA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hP.and (hN.and (eventually_ge_atTop (exp 1))))
  refine ⟨max KP KN, N₀, ?_⟩
  intro N Y q χ hN0 hY hYN hq hqN
  obtain ⟨hP, hN, hlarge⟩ := hN₀ N hN0
  have hNp := (exp_pos 1).trans_le hlarge
  have hLp := zero_lt_one.trans_le ((le_log_iff_exp_le hNp).mpr hlarge)
  have hYp := (rpow_pos_of_pos hNp (7 / 12 + ε)).trans_le hY
  by_cases hχ : χ = 1
  · subst χ
    simp [Split398aMajor.deltaChi]
    exact (hP Y hY hYN q hq hqN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hYp.le)
        (rpow_nonneg hLp.le _))
  · exact (hN Y hY hYN q hq hqN χ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hYp.le)
        (rpow_nonneg hLp.le _))

/-- The PPS1985 theorem alone also gives the exact PP1993 display 6 for
every character, including the principal one. CONDITIONAL ON PPS1985Printed. -/
theorem shortSW_of_pps1985 (hpps : PPS1985Printed) : Split398aMajor.ShortSW := by
  intro ε D A hε hD hA
  obtain ⟨K, _, hK⟩ := character_interval_of_pps1985 hpps hε hD hA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hK
  exact ⟨K, N₀, fun N Y q χ hN hY hYN hq hqN => hN₀ N hN Y hY hYN q hq hqN χ⟩

end LeanLab.Halupczok2012.ShortSiegelWalfisz
