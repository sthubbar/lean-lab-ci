import LeanLab.AlmostPrimeSums.Decomp1527c
import LeanLab.AlmostPrimeSums.TogashiUchiyamaScale

/-!
AI wrote this Lean code. Goldbach is open.
Elementary inputs for the Brun sieve estimates of Togashi and Uchiyama.
-/

open Filter Real Finset LeanLab.ChenExplicit LeanLab.AlmostPrimeSums.Decomp1527c
open scoped Topology

namespace LeanLab.AlmostPrimeSums
open TogashiUchiyamaScale

/-- The unrestricted odd prime product for dimension two has the Mertens
limit used on p. 62 of Togashi and Uchiyama. -/
private theorem brun_odd_product_limit875 :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 2 / (p : ℝ))) * (log z) ^ 2)
      atTop (𝓝 (4 * exp (-eulerMascheroniConstant) ^ 2 * twinC)) := by
  have hlim := ((mertens_euler_product.pow 2).mul chen_twin_truncation_tendsto).const_mul 4
  rw [← mul_assoc] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  have hc : 2 < ⌈z⌉₊ := Nat.lt_ceil.mpr hz
  have hx : 2 ≤ ⌈z⌉₊ - 1 := by omega
  have he : ⌈z⌉₊ - 1 + 1 = ⌈z⌉₊ := by omega
  have h := TogashiUchiyamaConvex.lemma2_prod_identity hx
  simp only [TogashiUchiyamaConvex.oddPr, TogashiUchiyamaConvex.pr, he] at h
  have hf : ∀ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (p : ℝ) * (p - 2) / (p - 1) ^ 2 = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [h, Finset.prod_congr rfl hf, Finset.prod_pow]
  ring

/-- The paper's infinite normalization product is the reciprocal of
the odd prime twin product. Togashi and Uchiyama p. 61. -/
private theorem brun_normalization875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    a T = 4 * exp (-eulerMascheroniConstant) ^ 2 * twinC := by
  have hi := hTpaper.inv₀ hT.ne'
  have he : T⁻¹ = twinC := by
    apply HasProd.unique _ twinC_multipliable.hasProd
    refine hi.congr_fun ?_
    intro p
    have hp : (2 : ℝ) < p := by exact_mod_cast p.property.2
    rw [inv_div]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [a, he, ← exp_nat_mul]
  push_cast
  ring_nf

/-- At the paper's inclusive prime cutoff the finite density product
normalized by the main volume tends to one. This is the qualitative
limit of Togashi and Uchiyama p. 62 Lemma 2 along the cutoffs on p. 63. -/
theorem brun_seed_volume_limit875 {T u : ℝ} (hT : 0 < T) (hu : 0 < u)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter
        (fun p => ¬ p ∣ N), (1 - 2 / (p : ℝ))) *
        (log ((⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1)) ^ 2 / Apaper T N) atTop (𝓝 1) := by
  classical
  let θ : ℝ := 1 / u
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ θ⌋₊ : ℝ) + 1
  let g (p : ℕ) : ℝ := 1 - 2 / (p : ℝ)
  let Odd (N : ℕ) := (range ⌈z N⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  let Tail (N : ℕ) := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z N ≤ p)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hzu (N : ℕ) : (N : ℝ) ^ θ < z N := Nat.lt_floor_add_one _
  have hz : Tendsto z atTop atTop := tendsto_atTop_mono (fun N => (hzu N).le) hpow
  have hlim : Tendsto (fun N : ℕ => ∏ p ∈ Tail N, g p) atTop (𝓝 1) := by
    have hlog : Tendsto (fun N : ℕ => log (N : ℝ) / (N : ℝ) ^ θ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have he : Tendsto (fun N : ℕ => 1 - 2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hlog.const_mul (2 / log 2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
    · filter_upwards [hpow.eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hN hN1
      have hNp : 0 < (N : ℝ) ^ θ := by linarith
      have hcard : ((Tail N).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le N.primeFactors (fun p : ℕ => 2 < p ∧ z N ≤ p)
      have hbound : ∑ p ∈ Tail N, 2 / (p : ℝ) ≤ 2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ) := by
        calc
          _ ≤ ∑ p ∈ Tail N, 2 / (N : ℝ) ^ θ := by
            refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left (by norm_num) hNp ?_
            exact (hzu N).le.trans (mem_filter.mp hp).2.2
          _ = (Tail N).card * (2 / (N : ℝ) ^ θ) := by simp
          _ ≤ (log N / log 2) * (2 / (N : ℝ) ^ θ) := by
            exact mul_le_mul_of_nonneg_right
              (hcard.trans (chen_primeFactors_card_log N hN1))
              (div_nonneg (by norm_num) hNp.le)
          _ = _ := by ring
      refine (sub_le_sub_left hbound 1).trans (chen_product_union_bound (Tail N) _ ?_ ?_)
      · intro p hp
        exact div_nonneg (by norm_num) (Nat.cast_nonneg p)
      · intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
        exact (div_le_one (by linarith)).mpr hp2.le
    · apply Filter.Eventually.of_forall
      intro N
      apply Finset.prod_le_one₀
      · intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp2.le)
      · intro p _
        exact sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg p))
  have hmain := ((brun_odd_product_limit875.comp hz).mul hlim).div_const (a T)
  rw [← brun_normalization875 hT hTpaper, mul_one, div_self (a_pos hT).ne'] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : N ≠ 0 := by omega
  have hsplit : (Odd N).filter (fun p => p ∣ N) =
      N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z N) := by
    ext p
    simp only [Odd, mem_filter, mem_range, Nat.lt_ceil,
      Nat.mem_primeFactors_of_ne_zero hN0]
    tauto
  have hQ : Q N = (∏ p ∈ (Odd N).filter (fun p => p ∣ N), g p) *
      ∏ p ∈ Tail N, g p := by
    rw [hsplit]
    have he : N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < z N) =
        (N.primeFactors.filter (2 < ·)).filter (fun p : ℕ => (p : ℝ) < z N) := by
      ext p
      simp only [mem_filter]
      tauto
    have hf : Tail N = (N.primeFactors.filter (2 < ·)).filter
        (fun p : ℕ => ¬ (p : ℝ) < z N) := by
      ext p
      simp only [Tail, mem_filter, not_lt]
      tauto
    rw [he, hf, Finset.prod_filter_mul_prod_filter_not]
    unfold Q
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [g]
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    field_simp [show (p : ℝ) ≠ 0 by linarith]
  have hfull := Finset.prod_filter_mul_prod_filter_not (Odd N) (fun p => p ∣ N) g
  have hA := TogashiUchiyamaConvex.lemma2_constant hT (Q_bounds N).1
  change a T * (Q N)⁻¹ = Apaper T N at hA
  have hzN : ⌈z N⌉₊ = ⌊(N : ℝ) ^ (1 / u)⌋₊ + 1 := by
    simpa only [z, θ, Nat.cast_add, Nat.cast_one] using
      (Nat.ceil_natCast (R := ℝ) (⌊(N : ℝ) ^ (1 / u)⌋₊ + 1))
  have hOdd : Odd N = TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊ := by
    simp only [Odd, TogashiUchiyamaConvex.oddPr, hzN]
  change ((∏ p ∈ Odd N, g p) * (log (z N)) ^ 2 * (∏ p ∈ Tail N, g p)) / a T =
    (∏ p ∈ (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter
      (fun p => ¬ p ∣ N), g p) * (log (z N)) ^ 2 / Apaper T N
  rw [← hOdd, ← hA, div_mul_eq_div_div, div_inv_eq_mul, hQ, ← hfull]
  ring

/-- The density product times the size of the input divided by the
paper scale tends to the square of the cutoff exponent. This is the
main volume used on p. 63 of Togashi and Uchiyama. -/
theorem brun_seed_scaled_volume_limit875 {T u : ℝ} (hT : 0 < T) (hu : 0 < u)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter
        (fun p => ¬ p ∣ N), (1 - 2 / (p : ℝ))) * (N.totient : ℝ) / M T N)
      atTop (𝓝 (u ^ 2)) := by
  let θ : ℝ := 1 / u
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ θ⌋₊ : ℝ) + 1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun N : ℕ => (log (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hupper : Tendsto (fun N : ℕ => θ + log 2 * (log (N : ℝ))⁻¹) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.add (hi.const_mul (log 2))
  have hratio : Tendsto (fun N : ℕ => log (z N) / log (N : ℝ)) atTop (𝓝 θ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hN0 : (0 : ℝ) < N := by linarith
      have hL := log_pos hN1
      have hX := rpow_pos_of_pos hN0 θ
      have hle := log_le_log hX (Nat.lt_floor_add_one ((N : ℝ) ^ θ)).le
      rw [log_rpow hN0] at hle
      exact (le_div_iff₀ hL).mpr hle
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hN0 : (0 : ℝ) < N := by linarith
      have hL := log_pos hN1
      have hX := rpow_pos_of_pos hN0 θ
      have hz : 0 < z N := by dsimp [z]; positivity
      have hb : z N ≤ 2 * (N : ℝ) ^ θ := by
        dsimp [z]
        linarith [Nat.floor_le hX.le, one_le_rpow hN1.le hθ.le]
      have hle := log_le_log hz hb
      rw [log_mul (by norm_num) hX.ne', log_rpow hN0] at hle
      calc
        _ ≤ (log 2 + θ * log (N : ℝ)) / log (N : ℝ) :=
          div_le_div_of_nonneg_right hle hL.le
        _ = _ := by field_simp; ring
  have hsq := (hratio.inv₀ hθ.ne').pow 2
  have hθu : θ⁻¹ = u := by simp [θ]
  rw [hθu] at hsq
  have h := (brun_seed_volume_limit875 hT hu hTpaper).mul hsq
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := log_pos hN1
  have hz1 : 1 < z N := lt_of_le_of_lt (one_le_rpow hN1.le hθ.le) (Nat.lt_floor_add_one _)
  have hZ := log_pos hz1
  have hφ : (0 : ℝ) < N.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  have hA : 0 < Apaper T N := (a_pos hT).trans_le (a_le_Apaper hT N)
  have hZ' : log ((⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1) ≠ 0 := hZ.ne'
  simp only [M, z, θ, inv_div]
  field_simp [hL.ne', hZ', hφ.ne', hA.ne']

/-- The dimension two product on p. 62 cannot obey a uniform linear
sieve density bound from a fixed lower endpoint. -/
theorem brun_odd_not_linear_density875 (C : ℝ) :
    ∀ᶠ z : ℝ in atTop,
      C * log z <
        ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
          (1 - 2 / (p : ℝ))⁻¹ := by
  let V (z : ℝ) := ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
    (1 - 2 / (p : ℝ))
  have hv : Tendsto (fun z => V z * log z) atTop (𝓝 0) := by
    have h := brun_odd_product_limit875.mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    change V z * log z ^ 2 * (log z)⁻¹ = V z * log z
    field_simp [(log_pos hz).ne']
  have hc : Tendsto (fun z => C * (V z * log z)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.const_mul C
  have hsmall := hc.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall] with z hz
  have hvz : 0 < V z := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp2)
  rw [Finset.prod_inv_distrib, ← one_div]
  exact (lt_div_iff₀ hvz).mpr (by convert hz using 1 <;> ring)

/-- P0072 pp. 62 to 63. Over any sufficiently large prime band
whose log ratio is at most h to the power m, the inverse density
product is at most K to the power m when K exceeds h squared.
The reciprocal prime sum is at most m times log K. -/
theorem brun_prime_band875 {h K : ℝ} (hh : 1 < h) (hK : h ^ 2 < K) :
    ∃ Y : ℝ, 2 < Y ∧ ∀ (x z : ℝ) (m : ℕ), Y ≤ x → x ≤ z → 0 < m →
      log z ≤ h ^ m * log x → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < z) →
      (∏ p ∈ S, (1 - 2 / (p : ℝ))⁻¹) ≤ K ^ m ∧
      (∑ p ∈ S, 2 / (p : ℝ)) ≤ m * log K := by
  let P (x : ℝ) := (range ⌈x⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  let g (p : ℕ) : ℝ := 1 - 2 / (p : ℝ)
  let V (x : ℝ) := ∏ p ∈ P x, g p
  let L := 4 * exp (-eulerMascheroniConstant) ^ 2 * twinC
  let B := K / h ^ 2
  have hh0 : 0 < h := by linarith
  have hB : 1 < B := (lt_div_iff₀ (sq_pos_of_pos hh0)).mpr (by simpa using hK)
  have hL : 0 < L := by have := twinC_pos; dsimp [L]; positivity
  let η := L * (B - 1) / (2 * (B + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηL : η < L := by
    dsimp [η]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hratio : (L + η) / (L - η) ≤ B := by
    apply (div_le_iff₀ (sub_pos.mpr hηL)).mpr
    have he : η * (2 * (B + 1)) = L * (B - 1) := by
      dsimp [η]
      field_simp
    nlinarith
  have lim : Tendsto (fun x => V x * log x ^ 2) atTop (𝓝 L) := brun_odd_product_limit875
  have he := (lim.eventually (eventually_lt_nhds (show L < L + η by linarith))).and
    (lim.eventually (eventually_gt_nhds (show L - η < L by linarith)))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp he
  refine ⟨max Y 3, by norm_num, ?_⟩
  intro x z m hx hxz hm hlog S hS
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hYx : Y ≤ x := (le_max_left _ _).trans hx
  have hLx := hY x hYx
  have hLz := hY z (hYx.trans hxz)
  have hlx : 0 < log x := log_pos (by linarith)
  have hlz : 0 < log z := log_pos (by linarith)
  have hg (p : ℕ) (hp : 2 < p) : 0 < g p := by
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hpR)
  have hg1 (p : ℕ) : g p ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg p))
  have hv (a : ℝ) : 0 < V a := prod_pos fun p hp => hg p (mem_filter.mp hp).2.2
  have hsP : S ⊆ (P z).filter (fun p : ℕ => ¬ p ∈ P x) := by
    intro p hp
    obtain ⟨hprime, hp2, hpx, hpz⟩ := hS p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpz), hprime, hp2⟩,
      fun h => (not_lt.mpr hpx) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1))⟩
  have hP : P x ⊆ P z := by
    intro p hp
    obtain ⟨hpr, hprime, hp2⟩ := mem_filter.mp hp
    have hpz := (Nat.lt_ceil.mp (mem_range.mp hpr)).trans_le hxz
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpz), hprime, hp2⟩
  have hBand : (∏ p ∈ (P z).filter (fun p : ℕ => ¬ p ∈ P x), g p) = V z / V x := by
    have H := prod_filter_mul_prod_filter_not (P z) (fun p => p ∈ P x) g
    have heq : (P z).filter (fun p => p ∈ P x) = P x := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun hp => hP hp))
    rw [heq] at H
    exact (eq_div_iff (hv x).ne').mpr (mul_comm _ _ |>.trans H)
  have hinv : (∏ p ∈ S, (g p)⁻¹) ≤ K ^ m := by
    have hsub := prod_le_prod_of_subset_of_one_le₀ hsP
      (fun p hp => inv_nonneg.mpr (hg p (hS p hp).2.1).le) (fun p hp _ =>
      (one_le_inv₀ (hg p (mem_filter.mp (mem_filter.mp hp).1).2.2)).mpr (hg1 p))
    have heBand : (∏ p ∈ (P z).filter (fun p : ℕ => ¬ p ∈ P x), (g p)⁻¹) = V x / V z := by
      rw [prod_inv_distrib, hBand, inv_div]
    have hvol : V x / V z ≤ B * (log z / log x) ^ 2 := by
      have h₁ : V x * log x ^ 2 / (V z * log z ^ 2) ≤ (L + η) / (L - η) := by
        exact div_le_div₀ (by positivity) hLx.1.le (sub_pos.mpr hηL) hLz.2.le
      have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hratio) (sq_nonneg (log z / log x))
      have heq : V x * log x ^ 2 / (V z * log z ^ 2) * (log z / log x) ^ 2 = V x / V z := by
        field_simp [hlx.ne', hlz.ne', (hv z).ne']
      simpa only [heq] using h₂
    calc
      _ ≤ _ := hsub
      _ = V x / V z := heBand
      _ ≤ B * (log z / log x) ^ 2 := hvol
      _ ≤ B * (h ^ m) ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hlz.le hlx.le) ((div_le_iff₀ hlx).mpr hlog) 2)
          (le_trans zero_le_one hB.le)
      _ ≤ B ^ m * (h ^ m) ^ 2 := by
        gcongr
        simpa using pow_le_pow_right₀ hB.le (show 1 ≤ m by omega)
      _ = K ^ m := by
        rw [pow_right_comm, ← mul_pow, show B * h ^ 2 = K by
          dsimp [B]
          exact div_mul_cancel₀ _ (pow_ne_zero _ hh0.ne')]
  refine ⟨hinv, ?_⟩
  have hpos : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p hp => inv_pos.mpr (hg p (hS p hp).2.1)
  have hi := log_le_log hpos hinv
  rw [log_prod (fun p hp => (inv_pos.mpr (hg p (hS p hp).2.1)).ne'), log_pow] at hi
  refine (sum_le_sum (fun p hp => ?_)).trans hi
  have h := log_le_sub_one_of_pos (hg p (hS p hp).2.1)
  simpa only [log_inv, g] using (show 2 / (p : ℝ) ≤ -log (g p) by dsimp [g] at h ⊢; linarith)

end LeanLab.AlmostPrimeSums
