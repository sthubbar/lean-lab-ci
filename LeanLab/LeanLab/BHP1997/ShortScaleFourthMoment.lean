/-
P0069 pages 11 and 12, displays 3.3 and 3.4.
A centered fourth moment supplies the large-value bound in a subrange.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165c

namespace LeanLab.BHP1997.Decomp513a
open Classical Finset MeanSquareC165 SplitDecomp513a829 DecompC165c
open scoped BigOperators

/-- The energy of the truncated square is bounded by the squared original energy
times any fixed positive power of the length. The fiber bound pays for repeated products. -/
theorem truncated_square_energy_bound {c1 c2 δ : ℝ}
    (hc1 : 0 < c1) (hc2 : c1 < c2) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (F : ℝ), 0 < F →
      energy (truncatedCoeffs a c1 c2 F ^ 2).coeff (c1 ^ 2) (c2 ^ 2) (F ^ 2) ≤
        C * F ^ δ * energy a c1 c2 F ^ 2 := by
  obtain ⟨K, hK, hk⟩ := PerelliPintz1992.Section6.divisors_card_le_rpow (δ / 2) (by positivity)
  have hc2pos : 0 < c2 := hc1.trans hc2
  refine ⟨K * c2 ^ δ, by positivity, ?_⟩
  intro a F hF
  let S := (Finset.range (⌊c2 * F⌋₊ + 1)).filter
    (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let Y := S ×ˢ S
  let p (t : ℕ × ℕ) := t.1 * t.2
  let U := Y.image p
  let b := (truncatedCoeffs a c1 c2 F ^ 2).coeff
  let α (n : ℕ) := a n / (n : ℂ) ^ (1 / 2 : ℂ)
  let w (t : ℕ × ℕ) := α t.1 * α t.2
  let S' := (Finset.range (⌊c2 ^ 2 * F ^ 2⌋₊ + 1)).filter
    (fun n : ℕ => c1 ^ 2 * F ^ 2 < n ∧ (n : ℝ) < c2 ^ 2 * F ^ 2)
  have hlo : 0 < c1 * F := mul_pos hc1 hF
  have hab (n : ℕ) (hn : n ∈ S) : c1 * F < n ∧ (n : ℝ) < c2 * F :=
    (Finset.mem_filter.mp hn).2
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < (n : ℝ) := hlo.trans (hab n hn).1
  have hU (n : ℕ) (hn : n ∈ U) : c1 ^ 2 * F ^ 2 < n ∧ (n : ℝ) < c2 ^ 2 * F ^ 2 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ht
    dsimp only [p]
    push_cast
    rw [← mul_pow, ← mul_pow, pow_two, pow_two]
    exact ⟨mul_lt_mul_of_pos (hab _ h₁).1 (hab _ h₂).1 hlo (hpos _ h₂),
      mul_lt_mul_of_pos (hab _ h₁).2 (hab _ h₂).2 (hpos _ h₁) (mul_pos hc2pos hF)⟩
  have hsub : U ⊆ S' := by
    intro n hn
    have h := hU n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor h.2.le)), h⟩
  have hb (n : ℕ) : b n = ∑ t ∈ Y.filter (fun t => p t = n), a t.1 * a t.2 := by
    change ((∑ i ∈ S, MonoidAlgebra.single i (a i)) ^ 2).coeff n = _
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    rw [← Finset.sum_product' S S (fun i j => (MonoidAlgebra.single (i * j) (a i * a j)).coeff n),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    change (MonoidAlgebra.single (p t) (a t.1 * a t.2)).coeff n =
      if p t = n then a t.1 * a t.2 else 0
    by_cases he : p t = n
    · rw [he]
      simp
    · simp [MonoidAlgebra.coeff_single, he, Ne.symm he]
  have hbW (n : ℕ) : ∑ t ∈ Y.filter (fun t => p t = n), w t =
      b n / (n : ℂ) ^ (1 / 2 : ℂ) := by
    rw [hb, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2]
    dsimp [w, α, p]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hE : ∑ n ∈ S, ‖α n‖ ^ 2 = energy a c1 c2 F :=
    Finset.sum_congr rfl fun n hn => critical_line_coefficient_norm_sq n (hpos n hn) (a n)
  have hW : ∑ t ∈ Y, ‖w t‖ ^ 2 = energy a c1 c2 F ^ 2 := by
    simp only [Y, w, norm_mul, mul_pow]
    rw [Finset.sum_product' S S (fun i j => ‖α i‖ ^ 2 * ‖α j‖ ^ 2),
      ← Finset.sum_mul_sum, ← pow_two, hE]
  have hcard (n : ℕ) (hn : n ∈ U) :
      ((Y.filter fun t => p t = n).card : ℝ) ≤ K * (c2 * F) ^ δ := by
    have hnpos : 0 < (n : ℝ) := (mul_pos (pow_pos hc1 2) (pow_pos hF 2)).trans (hU n hn).1
    have hn0 : 0 < n := by exact_mod_cast hnpos
    have hncard : (Y.filter fun t => p t = n).card ≤ n.divisors.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro t ht
        have h := (Finset.mem_filter.mp ht).2
        exact Nat.mem_divisors.mpr ⟨⟨t.2, h.symm⟩, hn0.ne'⟩
      · intro t ht r hr he
        have ht' := (Finset.mem_filter.mp ht).2
        have hr' := (Finset.mem_filter.mp hr).2
        have ht₁ : 0 < t.1 := by
          by_contra! ht0
          have ht0' : t.1 = 0 := by omega
          simp [p, ht0'] at ht'
          exact hn0.ne' ht'.symm
        refine Prod.ext he (Nat.eq_of_mul_eq_mul_left ht₁ ?_)
        simpa only [p, ← he] using ht'.trans hr'.symm
    calc
      _ ≤ (n.divisors.card : ℝ) := Nat.cast_le.mpr hncard
      _ ≤ K * (n : ℝ) ^ (δ / 2) := hk n hn0.ne'
      _ ≤ K * ((c2 * F) ^ (2 : ℕ)) ^ (δ / 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hU n hn).2.le (by positivity)) hK.le
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity), show ((2 : ℕ) : ℝ) * (δ / 2) = δ by push_cast; ring]
  change (∑ n ∈ S', ‖b n‖ ^ 2 / (n : ℝ)) ≤ _
  rw [← Finset.sum_subset hsub (by
    intro n _ hn
    rw [hb, Finset.filter_eq_empty_iff.mpr (fun t ht ht' => hn (Finset.mem_image.mpr ⟨t, ht, ht'⟩))]
    simp)]
  have henergy : (∑ n ∈ U, ‖b n‖ ^ 2 / (n : ℝ)) =
      ∑ n ∈ U, ‖∑ t ∈ Y.filter (fun t => p t = n), w t‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hbW, critical_line_coefficient_norm_sq n
      ((mul_pos (pow_pos hc1 2) (pow_pos hF 2)).trans (hU n hn).1)]
  rw [henergy]
  exact (finite_fiber_square_energy Y p w hcard).trans_eq
    (by rw [hW, Real.mul_rpow hc2pos.le hF.le]; ring)

/-- The fourth moment gives the cubic term when both the conductor-height term and
the squared support length absorb the divisor loss. P0069 pages 11 and 12. -/
theorem large_values_of_fourth_moment_scale {c1 c2 K δ : ℝ}
    (hc1 : 0 < c1) (hc2 : c1 < c2) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {x F T V : ℝ},
      1 ≤ F → 1 ≤ T → 1 ≤ Real.log x → 0 < V →
      F ^ δ * Real.sqrt (q : ℝ) ≤ F * Real.log x →
      F * (F ^ δ * Real.sqrt (q : ℝ)) ≤ (q : ℝ) * T * Real.log x →
      ∀ (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q)),
      Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
      (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
      V ^ 4 ≤ 8 * K ^ 2 * energy a c1 c2 F ^ 2 * (q : ℝ) * Real.log x ^ 2 →
      (S.card : ℝ) ≤ C * Real.log x ^ 2 * (energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  obtain ⟨D, hD, henergy⟩ := truncated_square_energy_bound hc1 hc2 hδ
  obtain ⟨M, hM, hmean⟩ := hybrid_mean_square_without_log_of_continuous
    (by
      intro q _ a l u F T hlo hT
      exact dirPoly_integral_square_sum a hlo hT)
    (pow_pos hc1 2) (pow_lt_pow_left₀ hc2 hc1.le (by decide : (2 : ℕ) ≠ 0))
  refine ⟨6 * K * M * D, by positivity, ?_⟩
  intro q _ x F T V hF hT hL hV hq hFT a S hs ht hv hshort
  let Q := (q : ℝ) * T
  let G := energy a c1 c2 F
  let L := Real.log x
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hQ : 0 ≤ Q := mul_nonneg (Nat.cast_nonneg _) hT0
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hL0 : 0 ≤ L := (zero_le_one : (0 : ℝ) ≤ 1).trans hL
  let b := (truncatedCoeffs a c1 c2 F ^ 2).coeff
  have hVb (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) :
      V ^ 2 ≤ ‖Thm4.dirPoly b (c1 ^ 2) (c2 ^ 2) (F ^ 2) p.2 (Thm4.half p.1)‖ := by
    rw [show Thm4.dirPoly b (c1 ^ 2) (c2 ^ 2) (F ^ 2) p.2 (Thm4.half p.1) =
        Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1) ^ 2 from
      (dirPoly_pow a hc1 hc2 hFpos p.2 (Thm4.half p.1) 2 (by decide)).symm, norm_pow]
    exact pow_le_pow_left₀ hV.le (hv p hp) 2
  have hc := cardinal_of_square_sum S
    (fun p => Thm4.dirPoly b (c1 ^ 2) (c2 ^ 2) (F ^ 2) p.2 (Thm4.half p.1))
    (sq_pos_of_pos hV) hVb (hmean (sq_pos_of_pos hFpos) hT b S hs ht)
  have hfourth : (S.card : ℝ) ≤ (M * D * ((Q + F ^ 2) * F ^ δ) * G ^ 2) / (V ^ 2) ^ 2 := by
    refine hc.trans ?_
    calc
      _ ≤ M * (Q + F ^ 2) * (D * F ^ δ * G ^ 2) / (V ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (henergy a F hFpos) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hVroot : V ^ 2 ≤ 3 * K * G * L * Real.sqrt (q : ℝ) := by
    apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
    calc
      (V ^ 2) ^ 2 = V ^ 4 := by ring
      _ ≤ 8 * K ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 := hshort
      _ ≤ 9 * K ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 := by
        have hh : 0 ≤ K ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 := by positivity
        nlinarith only [hh]
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hscale : (Q + F ^ 2) * (F ^ δ * Real.sqrt (q : ℝ)) ≤ 2 * F * Q * L := by
    calc
      _ = Q * (F ^ δ * Real.sqrt (q : ℝ)) +
          F * (F * (F ^ δ * Real.sqrt (q : ℝ))) := by ring
      _ ≤ Q * (F * L) + F * (Q * L) :=
        add_le_add (mul_le_mul_of_nonneg_left hq hQ)
          (mul_le_mul_of_nonneg_left hFT hFpos.le)
      _ = _ := by ring
  have hnum : ((Q + F ^ 2) * F ^ δ) * G ^ 2 * V ^ 2 ≤ 6 * K * L ^ 2 * G ^ 3 * F * Q := by
    calc
      _ ≤ ((Q + F ^ 2) * F ^ δ) * G ^ 2 * (3 * K * G * L * Real.sqrt (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hVroot (by positivity)
      _ = (3 * K * G ^ 3 * L) * ((Q + F ^ 2) * (F ^ δ * Real.sqrt (q : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq (by ring)
  calc
    _ ≤ _ := hfourth
    _ = M * D * (((Q + F ^ 2) * F ^ δ) * G ^ 2 * V ^ 2) / V ^ 6 := by
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
      (pow_nonneg hV.le 6)).trans_eq (by dsimp [G, L, Q]; ring)

/-- P0069 pages 11 and 12, a range where the fourth moment supplies the
cubic energy term. The upper threshold compensates for the fiber loss
when the modulus is at most the length to the power two minus four delta. -/
theorem large_values_in_fourth_moment_range {c1 c2 K δ : ℝ}
    (hc1 : 0 < c1) (hc2 : c1 < c2) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {x F T V : ℝ},
      1 ≤ F → 1 ≤ T → 1 ≤ Real.log x → 0 < V →
      (q : ℝ) ≤ F ^ (2 - 4 * δ) → F ^ (2 - δ) ≤ (q : ℝ) * T →
      ∀ (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q)),
      Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
      (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
      V ^ 4 ≤ 8 * K ^ 2 * energy a c1 c2 F ^ 2 * (q : ℝ) * Real.log x ^ 2 →
      (S.card : ℝ) ≤ C * Real.log x ^ 2 * (energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  obtain ⟨C, hC, h⟩ := large_values_of_fourth_moment_scale hc1 hc2 hK hδ
  refine ⟨C, hC, ?_⟩
  intro q _ x F T V hF hT hL hV hq hFT
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hroot : Real.sqrt (q : ℝ) ≤ F ^ (1 - 2 * δ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (F ^ (2 - 4 * δ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hFpos.le]; congr 1; ring
  have hscale1 : F ^ δ * Real.sqrt (q : ℝ) ≤ F * Real.log x := by
    calc
      _ ≤ F ^ δ * F ^ (1 - 2 * δ) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = F ^ (1 - δ) := by rw [← Real.rpow_add hFpos]; congr 1; ring
      _ ≤ F := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hF (show 1 - δ ≤ 1 by linarith)
      _ ≤ _ := le_mul_of_one_le_right hFpos.le hL
  have hscale2 : F * (F ^ δ * Real.sqrt (q : ℝ)) ≤ (q : ℝ) * T * Real.log x := by
    calc
      _ ≤ F * (F ^ δ * F ^ (1 - 2 * δ)) := by gcongr
      _ = F ^ (1 : ℝ) * (F ^ δ * F ^ (1 - 2 * δ)) := by rw [Real.rpow_one]
      _ = F ^ (2 - δ) := by
        rw [← Real.rpow_add hFpos, ← Real.rpow_add hFpos]
        congr 1
        ring
      _ ≤ _ := hFT.trans (le_mul_of_one_le_right (by positivity) hL)
  exact h hF hT hL hV hscale1 hscale2

/-- P0069 pages 11 and 12. The cubic term also suffices when the number of sampled
characters is at most the energy times the length divided by the squared threshold. -/
theorem large_values_of_small_character_support {c1 c2 K x F T V : ℝ} {q : ℕ}
    (hF : 0 ≤ F) (hT : 1 ≤ T) (hV : 0 < V)
    (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q))
    (hs : Thm4.WellSpaced S) (ht : ∀ p ∈ S, |p.1| ≤ T)
    (hM : ((S.image Prod.snd).card : ℝ) ≤ energy a c1 c2 F * F / V ^ 2)
    (hshort : V ^ 4 ≤ 8 * K ^ 2 * energy a c1 c2 F ^ 2 * (q : ℝ) * Real.log x ^ 2) :
    (S.card : ℝ) ≤ 24 * K ^ 2 * Real.log x ^ 2 *
      (energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  let M := ((S.image Prod.snd).card : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hlocal (u : ℝ) :
      ((S.filter (fun p : ℝ × DirichletCharacter ℂ q =>
          u ≤ p.1 ∧ p.1 < u + 1)).card : ℝ) ≤ M := by
    let U := S.filter (fun p : ℝ × DirichletCharacter ℂ q => u ≤ p.1 ∧ p.1 < u + 1)
    have hinj : Set.InjOn Prod.snd (U : Set (ℝ × DirichletCharacter ℂ q)) := by
      intro p hp r hr he
      obtain ⟨hpS, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨hrS, hrU⟩ := Finset.mem_filter.mp hr
      by_contra! hne
      have hgap : |p.1 - r.1| < 1 :=
        abs_lt.mpr ⟨by linarith [hpU.1, hrU.2], by linarith [hpU.2, hrU.1]⟩
      exact (not_lt_of_ge (hs p hpS r hrS hne he)) hgap
    have hsub : U.image Prod.snd ⊆ S.image Prod.snd :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    change (U.card : ℝ) ≤ ((S.image Prod.snd).card : ℝ)
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hT0 : 0 ≤ T := (zero_le_one : (0 : ℝ) ≤ 1).trans hT
  have hcount : (S.card : ℝ) ≤ (2 * T + 1) * M := by
    simpa only [div_one] using
      Decomp492b.card_le_of_local_intervals S Prod.fst hT0 (H := 1) one_pos hM0 ht hlocal
  let G := energy a c1 c2 F
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hscale : (G * F / V ^ 2) * T ≤ 8 * K ^ 2 * Real.log x ^ 2 *
      (G ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
    have hh := mul_le_mul_of_nonneg_right hshort
      (show 0 ≤ G * F * T / V ^ 6 by positivity)
    dsimp [G] at hh ⊢
    convert hh using 1 <;> field_simp
  calc
    _ ≤ (2 * T + 1) * M := hcount
    _ ≤ (3 * T) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    _ ≤ (3 * T) * (G * F / V ^ 2) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 3 * ((G * F / V ^ 2) * T) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

end LeanLab.BHP1997.Decomp513a
