import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunBounds875
import LeanLab.AlmostPrimeSums.DecompJ1062
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrun
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrun14
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunVolume875
import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunRemainder875

/-!
AI wrote this Lean code. Goldbach is open.
Elementary inputs for the Brun sieve estimates of Togashi and Uchiyama.
-/

open Filter Finset Real LeanLab.PNTSieve.Bonferroni
open scoped Topology
namespace LeanLab.AlmostPrimeSums
open TogashiUchiyamaScale
attribute [local instance] Classical.propDecidable

/-- The nested Brun relative error has the factorial majorant of p. 63
when the large-prime prefixes follow the geometric log cutoffs and
their lower endpoints exceed the uniform prime band threshold. -/
theorem brun_geometric_dev875 {h K : ℝ} (hh : 1 < h) (hK : h ^ 2 < K) :
    ∃ Y : ℝ, 2 < Y ∧ ∀ (z : ℝ) (r n : ℕ) (P : ℕ → Finset ℕ),
      1 < z → Monotone P → (∀ j ∈ range (n + 1), Y ≤ z ^ (h⁻¹ ^ (j + 1))) →
      (∀ j ∈ range (n + 1), ∀ p ∈ P j,
        p.Prime ∧ 2 < p ∧ z ^ (h⁻¹ ^ (j + 1)) ≤ (p : ℝ) ∧ (p : ℝ) < z) →
      |wMain (P n) (fun S =>
        if ∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0)
        (fun p => if 2 < p then 2 / (p : ℝ) else 0) /
        (∏ p ∈ P n, (1 - 2 / (p : ℝ))) - 1| ≤
      ∑ j ∈ range (n + 1), K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (r + 2 * j + 1) /
        ((r + 2 * j + 1).factorial : ℝ) := by
  obtain ⟨Y, hY, hband⟩ := brun_prime_band875 hh hK
  refine ⟨Y, hY, ?_⟩
  intro z r n P hz hP hlarge hmembers
  let x (p : ℕ) : ℝ := if 2 < p then 2 / (p : ℝ) else 0
  have hx0 (p : ℕ) : 0 ≤ x p := by
    by_cases hp : 2 < p <;> simp [x, hp, div_nonneg]
  have hx1 (p : ℕ) : x p < 1 := by
    by_cases hp : 2 < p
    · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
      simpa only [x, ite_eq_left hp] using (div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp'
    · simp [x, hp]
  have hx (j : ℕ) (hj : j ∈ range (n + 1)) (p : ℕ) (hp : p ∈ P j) : x p = 2 / (p : ℝ) :=
    ite_eq_left (hmembers j hj p hp).2.1
  have hV (j : ℕ) (hj : j ∈ range (n + 1)) :
      (∏ p ∈ P j, (1 - x p)) = ∏ p ∈ P j, (1 - 2 / (p : ℝ)) :=
    prod_congr rfl fun p hp => by rw [hx j hj p hp]
  have hrel := brun_nested_main875 x hx0 hx1 P hP r n
  rw [hV n (mem_range.mpr (by omega))] at hrel
  apply hrel.trans
  apply sum_le_sum
  intro j hj
  let k := r + 2 * j + 1
  have hh0 : 0 < h := lt_trans zero_lt_one hh
  have hq : h⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hh).le
  have hb : z ^ (h⁻¹ ^ (j + 1)) ≤ z := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hz.le (pow_le_one₀ (inv_nonneg.mpr hh0.le) hq)
  have hr : log z ≤ h ^ (j + 1) * log (z ^ (h⁻¹ ^ (j + 1))) := by
    rw [log_rpow (lt_trans zero_lt_one hz), inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hh0.ne'), one_mul]
  obtain ⟨hprod, hmass⟩ := hband (z ^ (h⁻¹ ^ (j + 1))) z (j + 1)
    (hlarge j hj) hb (by omega) hr (P j) (hmembers j hj)
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hmassx : (∑ p ∈ P j, x p) ≤ ((j : ℝ) + 1) * log K := by
    rw [sum_congr rfl (hx j hj)]
    simpa using hmass
  have hVpos : 0 < ∏ p ∈ P j, (1 - x p) :=
    prod_pos fun p _ => sub_pos.mpr (hx1 p)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : esymm x (P j) k ≤ (∑ p ∈ P j, x p) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hf).mpr (by
      rw [mul_comm]
      exact factorial_mul_esymm_le x hx0 (P j) k)
  calc
    _ = esymm x (P j) k * (∏ p ∈ P j, (1 - x p))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (((j : ℝ) + 1) * log K) ^ k / (k.factorial : ℝ) * K ^ (j + 1) := by
      refine mul_le_mul ?_ ?_ (inv_nonneg.mpr hVpos.le) (by positivity)
      · exact he.trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun p _ => hx0 p) hmassx k) hf.le)
      · simpa only [hV j hj, prod_inv_distrib] using hprod
    _ = _ := by dsimp [k]; ring

set_option maxHeartbeats 1300000 in
/-- Any supported Brun cap family with a relative main bound yields
the corresponding one-sided count for the exact paper cutoff. -/
theorem brun_count_of_supported875 {T u δ R η : ℝ} (r : ℕ)
    (hT : 0 < T) (hu : 0 < u) (hδ : 0 < δ) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T)
    (hWeights : ∀ᶠ N : ℕ in atTop, ∃ (J : Finset ℕ) (c : ℕ → ℕ),
      let Q := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
      let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
      let U := Q.powerset.filter A
      (∀ S ⊆ Q, A S → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) ∧
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) /
        (∏ p ∈ Q, (1 - 2 / (p : ℝ))) - 1| ≤ R) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -(η * M T N) ≤ (-1 : ℝ) ^ r *
        ((1 + (-1 : ℝ) ^ r * R) * u ^ 2 * M T N -
          (#{i ∈ TogashiUchiyamaSection5.Aset N |
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) →
              ¬ p ∣ i * (N - i)} : ℝ)) := by
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1
  let Q (N : ℕ) := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
  let V (N : ℕ) := ∏ p ∈ Q N, (1 - 2 / (p : ℝ))
  let s := (-1 : ℝ) ^ r
  obtain ⟨C, hC, hcount⟩ := brun_indexed_count875 δ hδ
  have hpower := brun_power_error_eventually_le875 hT (show 0 < δ / 2 by positivity)
    (show 0 < η / 2 by positivity) hC
  have hVol : Tendsto (fun N : ℕ => V N * (N.totient : ℝ) / M T N) atTop (𝓝 (u ^ 2)) :=
    brun_seed_scaled_volume_limit875 hT hu hTpaper
  have hconst : Tendsto (fun _ : ℕ => u ^ 2) atTop (𝓝 (u ^ 2)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun N : ℕ => s * (1 + s * R) * (V N * (N.totient : ℝ) / M T N - u ^ 2))
      atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hVol.sub hconst).const_mul (s * (1 + s * R))
  filter_upwards [hWeights, hpower,
    hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)),
    eventually_ge_atTop (2 : ℕ)] with N hWeightsN hErr hvol hN hEven
  obtain ⟨J, c, hsup, hrel⟩ := hWeightsN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQ (p : ℕ) (hp : p ∈ Q N) :
      p.Prime ∧ 2 < p ∧ (p : ℝ) < z N ∧ ¬ p ∣ N := by
    simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range] at hp
    have hcut : (p : ℝ) < z N := by dsimp [z]; exact_mod_cast hp.1.1
    exact ⟨hp.1.2.1, hp.1.2.2, hcut, hp.2⟩
  let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
  let U := (Q N).powerset.filter A
  let W := ∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)
  let Ycount : ℝ :=
    (#{i ∈ TogashiUchiyamaSection5.Aset N | ∀ p ∈ Q N, ¬ p ∣ i * (N - i)} : ℝ)
  have hvpos : 0 < V N := by
    apply prod_pos
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (hQ p hp).2.1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp2)
  have hphi : 0 ≤ (N.totient : ℝ) := Nat.cast_nonneg _
  have hmain : 0 ≤ s * ((1 + s * R) * (V N * (N.totient : ℝ)) - (N.totient : ℝ) * W) := by
    have hl : 1 - R ≤ W / V N := by linarith [(abs_le.mp hrel).1]
    have hu' : W / V N ≤ 1 + R := by linarith [(abs_le.mp hrel).2]
    rcases Nat.even_or_odd r with he | ho
    · simp only [s, he.neg_one_pow, one_mul]
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hvpos).mp hu') hphi
      nlinarith only [h]
    · simp only [s, ho.neg_one_pow, neg_one_mul, neg_nonneg]
      have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hvpos).mp hl) hphi
      nlinarith only [h]
  have hcount' : -(C * (N : ℝ) ^ (1 - δ / 2)) ≤ s * ((N.totient : ℝ) * W - Ycount) :=
    hcount N (by omega) (Q N) J c r
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).1.coprime_iff_not_dvd.mpr (hQ p hp).2.2.2⟩) hsup
  have hM : 0 < M T N := by
    have hL0 := log_pos hN1
    have ha := a_pos hT
    have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
    exact (by positivity : 0 < a T * (N.totient : ℝ) / log N ^ 2).trans_le (M_lower hT N)
  have habsorb := (div_lt_iff₀ hM).mp
    (show (s * (1 + s * R) * (V N * (N.totient : ℝ) - u ^ 2 * M T N)) / M T N < η / 2 by
      convert hvol using 1
      field_simp [hM.ne'])
  have hcountEq : Ycount = (#{i ∈ TogashiUchiyamaSection5.Aset N |
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) → ¬ p ∣ i * (N - i)} : ℝ) := by
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    apply filter_congr
    intro i hi
    have hnot (p : ℕ) (hp : p.Prime) (hdiv : p ∣ i * (N - i)) : ¬ p ∣ N := by
      intro hpN
      have hi' := TogashiUchiyamaSection5.mem_Aset.mp hi
      have hpi : p ∣ i := (hp.dvd_mul.mp hdiv).elim id (fun h =>
        by simpa [Nat.sub_sub_self hi'.2.1] using Nat.dvd_sub hpN h)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi hpN hi'.2.2
    constructor
    · intro hi p hp hz' hd
      have hpN := hnot p hp hd
      have hp2 : 2 < p := by
        have := hp.two_le
        by_contra! h
        have he : p = 2 := by omega
        subst p
        exact hpN (even_iff_two_dvd.mp hEven)
      refine hi p ?_ hd
      simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range, Nat.lt_succ_iff]
      exact ⟨⟨Nat.le_floor hz', hp, hp2⟩, hpN⟩
    · intro hi p hp
      obtain ⟨hp', _, hpz, _⟩ := hQ p hp
      have hpZ := (show p < ⌊(N : ℝ) ^ (1 / u)⌋₊ + 1 by dsimp [z] at hpz; exact_mod_cast hpz)
      have hpN := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hpZ)).trans (Nat.floor_le (rpow_nonneg hN0.le _))
      exact hi p hp' hpN
  rw [← hcountEq]
  change -(η * M T N) ≤ s * ((1 + s * R) * u ^ 2 * M T N - Ycount)
  nlinarith only [hmain, hcount', hErr, habsorb]

set_option maxHeartbeats 2500000 in
/-- The geometric Brun truncation on the P0072 product sequence gives
an eventual one-sided normalized bound with the scalar error series.
Odd starting cap gives the lower bound and even cap the upper bound. -/
theorem brun_geometric_counts875 {T u h K R : ℝ} (r : ℕ)
    (hT : 0 < T) (hu : 0 < u) (hh : 1 < h) (hK : h ^ 2 < K)
    (hlevel : (r : ℝ) + 2 / (h - 1) < u)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T)
    (hseries : ∀ n : ℕ, (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (r + 2 * j + 1) /
        ((r + 2 * j + 1).factorial : ℝ)) ≤ R)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -(η * M T N) ≤ (-1 : ℝ) ^ r *
        ((1 + (-1 : ℝ) ^ r * R) * u ^ 2 * M T N -
          (#{i ∈ TogashiUchiyamaSection5.Aset N |
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) →
              ¬ p ∣ i * (N - i)} : ℝ)) := by
  let L := (r : ℝ) + 2 / (h - 1)
  let z (N : ℕ) : ℝ := (⌊(N : ℝ) ^ (1 / u)⌋₊ : ℝ) + 1
  let Q (N : ℕ) := (TogashiUchiyamaConvex.oddPr ⌊(N : ℝ) ^ (1 / u)⌋₊).filter (fun p => ¬ p ∣ N)
  have hL : 0 < L := by
    dsimp [L]
    have : 0 < h - 1 := by linarith
    positivity
  obtain ⟨θ, hθu, hθL⟩ := exists_between (one_div_lt_one_div_of_lt hL hlevel)
  have hθ : 0 < θ := (one_div_pos.mpr hu).trans hθu
  have hθL' : θ * L < 1 := (lt_div_iff₀ hL).mp hθL
  let δ := (1 - θ * L) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Y, hY, hdev⟩ := brun_geometric_dev875 hh hK
  let B : ℝ := ∏ p ∈ Nat.primesLE ⌈Y ^ h⌉₊, (p : ℝ)
  have hB : 0 ≤ B := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hinv : 0 < h⁻¹ := inv_pos.mpr (by linarith)
  have hzlow (N : ℕ) : (N : ℝ) ^ (1 / u) < z N := Nat.lt_floor_add_one _
  have hzlarge : ∀ᶠ N : ℕ in atTop, Y ≤ z N ^ h⁻¹ := by
    have H := (tendsto_rpow_atTop (mul_pos (one_div_pos.mpr hu) hinv)).comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop Y] with N hN
    change Y ≤ (N : ℝ) ^ (1 / u * h⁻¹) at hN
    rw [rpow_mul (Nat.cast_nonneg N)] at hN
    exact hN.trans (rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg N) _) (hzlow N).le hinv.le)
  have hzupper : ∀ᶠ N : ℕ in atTop, z N ≤ (N : ℝ) ^ θ := by
    have H := (tendsto_rpow_atTop (sub_pos.mpr hθu)).comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN0 : (0 : ℝ) < N := by linarith
    have hpow : 1 ≤ (N : ℝ) ^ (1 / u) := one_le_rpow hN1' (one_div_pos.mpr hu).le
    calc
      _ ≤ 2 * (N : ℝ) ^ (1 / u) := by
        dsimp [z]
        linarith [Nat.floor_le (rpow_nonneg hN0.le (1 / u))]
      _ ≤ (N : ℝ) ^ (θ - 1 / u) * (N : ℝ) ^ (1 / u) :=
        mul_le_mul_of_nonneg_right hN (rpow_nonneg hN0.le _)
      _ = _ := by rw [← rpow_add hN0, sub_add_cancel]
  have hBupper := ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

  have hWeights : ∀ᶠ N : ℕ in atTop, ∃ (J : Finset ℕ) (c : ℕ → ℕ),
      let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
      let U := (Q N).powerset.filter A
      (∀ S ⊆ Q N, A S → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ)) ∧
      |(∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)) /
        (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ R := by
    filter_upwards [hzlarge, hzupper, hBupper, eventually_ge_atTop (2 : ℕ)]
      with N hYz hzN hBN hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hz1 : 1 < z N :=
      (one_le_rpow hN1.le (one_div_pos.mpr hu).le).trans_lt (hzlow N)
    obtain ⟨n, hlarge, hlast⟩ := brun_terminal_cutoff875 hz1 hh (by linarith) hYz
    let t (j : ℕ) := z N ^ (h⁻¹ ^ (j + 1))
    let P (j : ℕ) := (Q N).filter (fun p : ℕ => t j ≤ (p : ℝ))
    let c (j : ℕ) := ⌈t j⌉₊ - 1
    let J := range (n + 1)
    have hmon : Monotone P := by
      intro i j hij
      have hpow : h⁻¹ ^ (j + 1) ≤ h⁻¹ ^ (i + 1) := by
        rw [show j + 1 = (i + 1) + (j - i) by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hinv.le _) (pow_le_one₀ hinv.le (inv_lt_one_of_one_lt₀ hh).le)
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
        (rpow_le_rpow_of_exponent_le hz1.le hpow).trans (mem_filter.mp hp).2⟩
    have hQ (p : ℕ) (hp : p ∈ Q N) :
        p.Prime ∧ 2 < p ∧ (p : ℝ) < z N ∧ ¬ p ∣ N := by
      simp only [Q, TogashiUchiyamaConvex.oddPr, mem_filter, mem_range] at hp
      have hcut : (p : ℝ) < z N := by dsimp [z]; exact_mod_cast hp.1.1
      exact ⟨hp.1.2.1, hp.1.2.2, hcut, hp.2⟩
    have hce (j : ℕ) (hj : j ∈ J) (p : ℕ) : c j < p ↔ t j ≤ (p : ℝ) := by
      have ht := hlarge j (by have := mem_range.mp hj; omega)
      have hceil : 0 < ⌈t j⌉₊ := Nat.ceil_pos.mpr (show 0 < t j by linarith)
      exact (show c j < p ↔ ⌈t j⌉₊ ≤ p by dsimp [c]; omega).trans Nat.ceil_le
    have hm (j : ℕ) (hj : j ∈ J) (p : ℕ) (hp : p ∈ P j) :
        p.Prime ∧ 2 < p ∧ t j ≤ (p : ℝ) ∧ (p : ℝ) < z N := by
      obtain ⟨hpQ, hpt⟩ := mem_filter.mp hp
      obtain ⟨hp', hp2, hpz, _⟩ := hQ p hpQ
      exact ⟨hp', hp2, hpt, hpz⟩
    have hsup (S : Finset ℕ) (hSQ : S ⊆ Q N)
        (hC : ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j) :
        ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
      have hs := brun_small_support875 hz1 hh (show 1 < Y by linarith) S r n hlast
        (fun p hp => ⟨(hQ p (hSQ hp)).1, (hQ p (hSQ hp)).2.2.1.le⟩)
        (fun j hj => by
          rw [filter_congr (fun p _ => (hce j hj p).symm)]
          exact hC j hj)
      calc
        _ ≤ B * z N ^ L := hs
        _ ≤ (N : ℝ) ^ δ * ((N : ℝ) ^ θ) ^ L :=
          mul_le_mul hBN (rpow_le_rpow (by linarith) hzN hL.le) (rpow_nonneg (by linarith) _)
            (rpow_nonneg hN0.le _)
        _ = _ := by
          rw [← rpow_mul hN0.le, ← rpow_add hN0]
          congr 1
          dsimp [δ]
          ring
    let A (S : Finset ℕ) := ∀ j ∈ J, (S.filter (c j < ·)).card ≤ r + 2 * j
    let U := (Q N).powerset.filter A
    let X (p : ℕ) : ℝ := if 2 < p then 2 / (p : ℝ) else 0
    let W := ∑ S ∈ U, (-1 : ℝ) ^ S.card * ∏ p ∈ S, 2 / (p : ℝ)
    have hXp (p : ℕ) (hp : p ∈ Q N) : X p = 2 / (p : ℝ) := ite_eq_left (hQ p hp).2.1
    have hX0 (p : ℕ) : 0 ≤ X p := by by_cases hp : 2 < p <;> simp [X, hp, div_nonneg]
    have hX1 (p : ℕ) : X p < 1 := by
      by_cases hp : 2 < p
      · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
        simpa only [X, ite_eq_left hp] using (div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp'
      · simp [X, hp]
    have hPW : wMain (Q N) (fun S => if
        (∀ j ∈ J, ((S ∩ P n) ∩ P j).card ≤ r + 2 * j) then (-1 : ℝ) ^ S.card else 0) X = W := by
      simp only [wMain, W, U, sum_filter]
      apply sum_congr rfl
      intro S hS
      have hsub := mem_powerset.mp hS
      have hcap : (∀ j ∈ J, ((S ∩ P n) ∩ P j).card ≤ r + 2 * j) ↔ A S := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have hPj : P j ⊆ P n := hmon (by have := mem_range.mp hj; omega)
        rw [inter_assoc, inter_eq_right.mpr hPj]
        have hf : S ∩ P j = S.filter (c j < ·) := by
          ext p
          simp only [P, mem_inter, mem_filter, hce j hj p]
          exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, hsub hp.1, hp.2⟩⟩
        rw [hf]
      simp only [hcap, ite_mul, zero_mul]
      rw [prod_congr rfl (fun p hp => hXp p (hsub hp))]
    have hVQ : (∏ p ∈ Q N, (1 - X p)) = ∏ p ∈ Q N, (1 - 2 / (p : ℝ)) := prod_congr rfl fun p hp => by rw [hXp p hp]
    have hPsub : P n ⊆ Q N := filter_subset _ _
    have hfull := brun_full_relative875 X hX0 hX1 hPsub
      (fun S => ∀ j ∈ J, (S ∩ P j).card ≤ r + 2 * j)
    rw [hPW, hVQ] at hfull
    have hdev' := (hdev (z N) r n P hz1 hmon
      (fun j hj => hlarge j (by have := mem_range.mp hj; omega)) hm).trans (hseries n)
    have hPn : (∏ p ∈ P n, (1 - X p)) = ∏ p ∈ P n, (1 - 2 / (p : ℝ)) :=
      prod_congr rfl fun p hp => by rw [hXp p (hPsub hp)]
    rw [hPn] at hfull
    have hwEq :
        (fun S : Finset ℕ => if ∀ j ∈ J, (S ∩ P j).card ≤ r + 2 * j then (-1 : ℝ) ^ S.card else 0) =
        (fun S : Finset ℕ => @ite ℝ (∀ j ∈ range (n + 1), (S ∩ P j).card ≤ r + 2 * j)
          (Classical.propDecidable _) ((-1 : ℝ) ^ S.card) 0) := by
      funext S
      split_ifs <;> rfl
    rw [hwEq] at hfull
    have hrel : |W / (∏ p ∈ Q N, (1 - 2 / (p : ℝ))) - 1| ≤ R := by
      rw [hfull]
      exact hdev'
    exact ⟨J, c, hsup, hrel⟩
  exact brun_count_of_supported875 r hT hu hδ hη hTpaper hWeights

/-- Strict rounded mass and product margins permit an increase in
the geometric ratio, giving a strict power saving in the level. -/
private theorem brun_rounded_parameters875 {b lam τ : ℝ} (hb : 1 < b)
    (hlam : b ^ 2 < lam) (hτ : 2 * log b < τ) :
    ∃ h K : ℝ, b < h ∧ h ^ 2 < K ∧ K < lam ∧ log K < τ := by
  have hb0 : 0 < b := by linarith
  have hτ' : b ^ 2 < exp τ := by
    rw [← log_lt_log_iff (pow_pos hb0 2) (exp_pos τ), log_pow, log_exp]
    exact_mod_cast hτ
  obtain ⟨K, hK, hKU⟩ := exists_between (lt_min hlam hτ')
  have hK0 : 0 < K := (sq_pos_of_pos hb0).trans hK
  have hs : b < sqrt K := (lt_sqrt hb0.le).mpr hK
  obtain ⟨h, hh, hhK⟩ := exists_between hs
  refine ⟨h, K, hh, ?_, hKU.trans_le (min_le_left _ _), ?_⟩
  · have hh0 : 0 ≤ h := by linarith
    nlinarith [sq_sqrt hK0.le, mul_pos (sub_pos.mpr hhK) (show 0 < sqrt K + h by positivity)]
  · rw [← log_exp τ]
    exact log_lt_log hK0 (hKU.trans_le (min_le_right _ _))

/-- The lower count with exponent fifteen and the constant printed
in P0072 p. 63, with a positive margin in the coefficient. -/
theorem brun_seed_lower15_strict875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N → 224.9997 * M T N <
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 15 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) := by
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := brun_rounded_parameters875
    (by norm_num : (1 : ℝ) < 5 / 4)
    (show (5 / 4 : ℝ) ^ 2 < (TogashiUchiyamaBrun.lamq : ℝ) by
      norm_num [TogashiUchiyamaBrun.lamq])
    (show 2 * log (5 / 4 : ℝ) < (TogashiUchiyamaBrun.τq : ℝ) by
      have hz := TogashiUchiyamaBrun.tau_at_zero
      norm_num [TogashiUchiyamaBrun.τq] at hz ⊢
      exact hz)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hlam0 : 0 ≤ (TogashiUchiyamaBrun.lamq : ℝ) := hK0.trans hlam.le
  have hτ0 : 0 ≤ (TogashiUchiyamaBrun.τq : ℝ) := hlogK.trans hτ.le
  have hband : (7 : ℝ) + 2 / (h - 1) < 15 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 8 * (h - 1) by linarith)
    linarith
  let S := ∑' m, TogashiUchiyamaBrun.T m
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (7 + 2 * j + 1) /
        ((7 + 2 * j + 1).factorial : ℝ)) ≤ S := by
    refine (sum_le_sum (fun j hj => ?_)).trans
      (TogashiUchiyamaBrun.T_summable.sum_le_tsum _ (fun j _ => TogashiUchiyamaBrun.T_nonneg j))
    rw [TogashiUchiyamaBrun.T, show 7 + 2 * j + 1 = 2 * j + 8 by omega]
    gcongr
  let η : ℝ := (225 * (1 - S) - 224.9997) / 2
  have hη : 0 < η := by dsimp [η, S]; linarith [TogashiUchiyamaBrun.brun15_const]
  have hc := brun_geometric_counts875 7 hT (by norm_num : (0 : ℝ) < 15)
    hh1 hK (by norm_num; exact hband) hTpaper hs hη
  filter_upwards [hc, section5_size_inputs hT hη] with N hN hsize hEven
  have hM : 0 < M T N := by linarith [hsize.2]
  have hb := hN hEven
  norm_num at hb
  have hg : 225 * (1 - S) * M T N - 224.9997 * M T N = 2 * η * M T N := by
    dsimp [η]
    ring
  nlinarith only [hb, hg, mul_pos hη hM]

/-- The same count with an arbitrary positive relative error at exponent 15. -/
theorem brun_seed_lower15_count875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N → 224.9997 * M T N ≤
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 15 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) + η * M T N := by
  filter_upwards [brun_seed_lower15_strict875 hT hTpaper, lower_sieve_setup T hT] with N hN hM hEven
  have hb := hN hEven
  nlinarith only [hb, mul_nonneg hη.le hM]

/-- The upper count with exponent fourteen and the constant printed
in P0072 p. 63, with a positive margin in the coefficient. -/
theorem brun_seed_upper14_strict875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) < 196.0022 * M T N := by
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := brun_rounded_parameters875
    (by norm_num : (1 : ℝ) < 5 / 4)
    (show (5 / 4 : ℝ) ^ 2 < (TogashiUchiyamaBrun.lamq : ℝ) by
      norm_num [TogashiUchiyamaBrun.lamq])
    (show 2 * log (5 / 4 : ℝ) < (TogashiUchiyamaBrun.τq : ℝ) by
      have hz := TogashiUchiyamaBrun.tau_at_zero
      norm_num [TogashiUchiyamaBrun.τq] at hz ⊢
      exact hz)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hlam0 : 0 ≤ (TogashiUchiyamaBrun.lamq : ℝ) := hK0.trans hlam.le
  have hτ0 : 0 ≤ (TogashiUchiyamaBrun.τq : ℝ) := hlogK.trans hτ.le
  have hband : (6 : ℝ) + 2 / (h - 1) < 14 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 8 * (h - 1) by linarith)
    linarith
  let S := ∑' m, TogashiUchiyamaBrun14.T m
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (6 + 2 * j + 1) /
        ((6 + 2 * j + 1).factorial : ℝ)) ≤ S := by
    refine (sum_le_sum (fun j hj => ?_)).trans
      (TogashiUchiyamaBrun14.T_summable.sum_le_tsum _ (fun j _ => TogashiUchiyamaBrun14.T_nonneg j))
    rw [TogashiUchiyamaBrun14.T, show 6 + 2 * j + 1 = 2 * j + 7 by omega]
    change _ ≤ (TogashiUchiyamaBrun.lamq : ℝ) ^ _ *
      (((j : ℝ) + 1) * (TogashiUchiyamaBrun.τq : ℝ)) ^ _ / _
    gcongr
  let η : ℝ := (196.0022 - 196 * (1 + S)) / 2
  have hη : 0 < η := by dsimp [η, S]; linarith [TogashiUchiyamaBrun14.brun14_upper_const]
  have hc := brun_geometric_counts875 6 hT (by norm_num : (0 : ℝ) < 14)
    hh1 hK (by norm_num; exact hband) hTpaper hs hη
  filter_upwards [hc, section5_size_inputs hT hη] with N hN hsize hEven
  have hM : 0 < M T N := by linarith [hsize.2]
  have hb := hN hEven
  norm_num at hb
  have hg : 196.0022 * M T N - 196 * (1 + S) * M T N = 2 * η * M T N := by
    dsimp [η]
    ring
  nlinarith only [hb, hg, mul_pos hη hM]

/-- The same count with an arbitrary positive relative error at exponent 14. -/
theorem brun_seed_upper14_count875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) ≤ (196.0022 + η) * M T N := by
  filter_upwards [brun_seed_upper14_strict875 hT hTpaper, lower_sieve_setup T hT] with N hN hM hEven
  have hb := hN hEven
  nlinarith only [hb, mul_nonneg hη.le hM]

/-- The upper count of P0072 p. 63 at exponent twelve. -/
theorem brun_seed_upper12_strict875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) < 144.1328 * M T N := by
  let lam : ℚ := 1.5630
  let τ : ℚ := 0.4463
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := brun_rounded_parameters875
    (by norm_num : (1 : ℝ) < 5 / 4)
    (show (5 / 4 : ℝ) ^ 2 < (lam : ℝ) by norm_num [lam])
    (show 2 * log (5 / 4 : ℝ) < (τ : ℝ) by
      have hz := TogashiUchiyamaBrun.tau_at_zero
      norm_num [τ] at hz ⊢
      exact hz)
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hlam0 : 0 ≤ (lam : ℝ) := hK0.trans hlam.le
  have hτ0 : 0 ≤ (τ : ℝ) := hlogK.trans hτ.le
  have hband : (4 : ℝ) + 2 / (h - 1) < 12 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 8 * (h - 1) by linarith)
    linarith
  have hsum := brun_series_certificate875 5 40 (by norm_num) (lam := lam) (τ := τ)
    (c := 0.6066) (R := 0.00081) (by norm_num [lam]) (by norm_num [τ]) (by norm_num)
    (by
      have h := exp_one_lt_d9
      norm_num [τ]
      linarith)
    (by norm_num [lam]) (by decide +kernel)
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (4 + 2 * j + 1) /
        ((4 + 2 * j + 1).factorial : ℝ)) ≤ (0.00081 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (lam : ℝ) ^ (j + 1) *
        (((j : ℝ) + 1) * (τ : ℝ)) ^ (2 * j + 5) / ((2 * j + 5).factorial : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [show 4 + 2 * j + 1 = 2 * j + 5 by omega]
        gcongr
      _ ≤ _ := by
        have h := hsum (n + 1)
        norm_num at h ⊢
        exact h
  let η : ℝ := 0.01
  have hη : 0 < η := by norm_num [η]
  have hc := brun_geometric_counts875 4 hT (by norm_num : (0 : ℝ) < 12)
    hh1 hK (by norm_num; exact hband) hTpaper hs hη
  filter_upwards [hc, section5_size_inputs hT hη] with N hN hsize hEven
  have hM : 0 < M T N := by linarith [hsize.2]
  have hb := hN hEven
  norm_num at hb
  nlinarith only [hb, hM]

/-- The same count with an arbitrary positive relative error at exponent 12. -/
theorem brun_seed_upper12_count875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) ≤ (144.1328 + η) * M T N := by
  filter_upwards [brun_seed_upper12_strict875 hT hTpaper, lower_sieve_setup T hT] with N hN hM hEven
  have hb := hN hEven
  nlinarith only [hb, mul_nonneg hη.le hM]

/-- The lower count of P0072 p. 63 at exponent ten. -/
theorem brun_seed_lower10_strict875 {T : ℝ} (hT : 0 < T)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N → 98 * M T N <
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) := by
  let lam : ℚ := 1.6532
  let τ : ℚ := 0.5027
  have hτb : 2 * log (9 / 7 : ℝ) < (τ : ℝ) := by
    have h := log_div_le_sum_range_add (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 3
    norm_num [sum_range_succ, τ] at h ⊢
    linarith
  obtain ⟨h, K, hh, hK, hlam, hτ⟩ := brun_rounded_parameters875
    (by norm_num : (1 : ℝ) < 9 / 7)
    (show (9 / 7 : ℝ) ^ 2 < (lam : ℝ) by norm_num [lam]) hτb
  have hh1 : 1 < h := by linarith
  have hK0 : 0 ≤ K := le_trans (sq_nonneg h) hK.le
  have hlogK : 0 ≤ log K := log_nonneg (by nlinarith [sq_nonneg (h - 1)])
  have hlam0 : 0 ≤ (lam : ℝ) := hK0.trans hlam.le
  have hτ0 : 0 ≤ (τ : ℝ) := hlogK.trans hτ.le
  have hband : (3 : ℝ) + 2 / (h - 1) < 10 := by
    have hh' := (div_lt_iff₀ (sub_pos.mpr hh1)).mpr (show (2 : ℝ) < 7 * (h - 1) by linarith)
    linarith
  have hsum := brun_series_certificate875 4 40 (by norm_num) (lam := lam) (τ := τ)
    (c := 0.6833) (R := 0.01995) (by norm_num [lam]) (by norm_num [τ]) (by norm_num)
    (by
      have h := exp_one_lt_d9
      norm_num [τ]
      linarith)
    (by norm_num [lam]) (by decide +kernel)
  have hs (n : ℕ) : (∑ j ∈ range (n + 1),
      K ^ (j + 1) * (((j : ℝ) + 1) * log K) ^ (3 + 2 * j + 1) /
        ((3 + 2 * j + 1).factorial : ℝ)) ≤ (0.01995 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (lam : ℝ) ^ (j + 1) *
        (((j : ℝ) + 1) * (τ : ℝ)) ^ (2 * j + 4) / ((2 * j + 4).factorial : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [show 3 + 2 * j + 1 = 2 * j + 4 by omega]
        gcongr
      _ ≤ _ := by
        have h := hsum (n + 1)
        norm_num at h ⊢
        exact h
  let η : ℝ := 0.001
  have hη : 0 < η := by norm_num [η]
  have hc := brun_geometric_counts875 3 hT (by norm_num : (0 : ℝ) < 10)
    hh1 hK (by norm_num; exact hband) hTpaper hs hη
  filter_upwards [hc, section5_size_inputs hT hη] with N hN hsize hEven
  have hM : 0 < M T N := by linarith [hsize.2]
  have hb := hN hEven
  norm_num at hb
  nlinarith only [hb, hM]

/-- The same count with an arbitrary positive relative error at exponent 10. -/
theorem brun_seed_lower10_count875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hTpaper : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T) :
    ∀ᶠ N : ℕ in atTop, Even N → 98 * M T N ≤
      (#{i ∈ TogashiUchiyamaSection5.Aset N |
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
          ¬ p ∣ i * (N - i)} : ℝ) + η * M T N := by
  filter_upwards [brun_seed_lower10_strict875 hT hTpaper, lower_sieve_setup T hT] with N hN hM hEven
  have hb := hN hEven
  nlinarith only [hb, mul_nonneg hη.le hM]

end LeanLab.AlmostPrimeSums
