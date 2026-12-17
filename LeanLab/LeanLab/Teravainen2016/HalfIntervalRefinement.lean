/-
Teräväinen, page 11. The shorter interval estimate from the dyadic Proposition 3.2,
with a quantitatively refined modulus and a Fourier cutoff.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SingularLower1122d
import LeanLab.Teravainen2016.GT42SmallSet1122d
import LeanLab.AlmostPrimes.Decomp1528b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Definition 3.1 and display 5.1. Each admissible refined residue gives a bounded
amenable shift for the product modulus. -/
theorem amenable_refined_residue {W b : ℤ} {D r : ℕ}
    (hA : Amenable W b) (hb₀ : 0 ≤ b) (hbW : b < W) (hr : r ∈ QRes D W b) :
    0 ≤ W * r + b ∧ W * r + b < W * D ∧ Amenable (W * D) (W * r + b) := by
  obtain ⟨hrD, hcopD, hlocalD⟩ := mem_filter.mp hr
  have hrD' : r < D := mem_range.mp hrD
  have hrD'' : (r : ℤ) + 1 ≤ D := by exact_mod_cast Nat.succ_le_of_lt hrD'
  have hW : 0 < W := by have := hA.1; omega
  have hD : (0 : ℤ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hrD')
  have hnonneg : (0 : ℤ) ≤ W * r := mul_nonneg hW.le (Int.natCast_nonneg r)
  have hlt := mul_le_mul_of_nonneg_left hrD'' hW.le
  have hshift : Amenable W (W * r + b) := by
    simpa only [add_comm] using amenable_add_mul hA (r : ℤ)
  obtain ⟨_, h6, hcopW, hlocalW, j, t, a, he, h3, hdiv⟩ := hshift
  refine ⟨by linarith, by linarith, ?_, dvd_mul_of_dvd_left h6 _,
    hcopW.mul_right hcopD, ?_, j, t, a, he, h3, dvd_mul_of_dvd_left hdiv _⟩
  · have : 0 < W * (D : ℤ) := mul_pos hW hD
    omega
  · intro p hp hp4 hp3 hpWD
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hpWD with hpW | hpD
    · exact hlocalW p hp hp4 hp3 hpW
    · exact hlocalD p hp hp4 hp3 (Int.natCast_dvd_natCast.mp hpD)

/-- Display 3.3. Raising the sieve cutoff appends the intervening primes to the
modulus. -/
theorem ww_refinement {w w' : ℕ} (hww' : w ≤ w') (J : ℕ) :
    let D := ∏ p ∈ Sw w' \ Sw w, p
    0 < D ∧ D.primeFactors = Sw w' \ Sw w ∧ WW J w' = WW J w * D := by
  dsimp only
  have hsub : Sw w ⊆ Sw w' := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, (mem_Icc.mp hpI).2.trans hww'⟩,
      hprime⟩
  have hp (p : ℕ) (hp : p ∈ Sw w' \ Sw w) : p.Prime :=
    (Sw_spec w' p (mem_sdiff.mp hp).1).1
  refine ⟨prod_pos (fun p hp' => (hp p hp').pos), Nat.primeFactors_prod hp, ?_⟩
  simp only [WW, Wmod, Nat.cast_prod]
  rw [← prod_sdiff (f := fun p : ℕ => (p : ℤ)) hsub]
  ring

/-- Display 2.2. Multiplying two Fourier tests after affine substitutions
costs the product of their complexities. -/
theorem fourierComplexity_mul_affine {χ ψ : ℤ → ℝ} {c d : ℕ}
    (hχ : FourierComplexityLE χ c) (hψ : FourierComplexityLE ψ d)
    (a b u v : ℤ) :
    FourierComplexityLE (fun n => χ (a * n + b) * ψ (u * n + v)) (c * d) := by
  obtain ⟨cχ, α, hcχ, hrepχ⟩ := hχ
  obtain ⟨cψ, β, hcψ, hrepψ⟩ := hψ
  let e : Fin c × Fin d ≃ Fin (c * d) := finProdFinEquiv
  let C (p : Fin c × Fin d) := cχ p.1 * cψ p.2 * eC (α p.1 * b + β p.2 * v)
  let A (p : Fin c × Fin d) := α p.1 * a + β p.2 * u
  refine ⟨C ∘ e.symm, A ∘ e.symm, ?_, ?_⟩
  · intro k
    simp only [Function.comp_apply, C, norm_mul, GT42SmallSet1122d.gt42d_norm_eC, mul_one, Nat.cast_mul]
    gcongr
    · exact hcχ _
    · exact hcψ _
  · intro n
    rw [Complex.ofReal_mul, hrepχ, hrepψ, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type (fun p : Fin c × Fin d =>
        cχ p.1 * eC (α p.1 * (a * n + b : ℤ)) * (cψ p.2 * eC (β p.2 * (u * n + v : ℤ))))]
    refine Fintype.sum_equiv e _ _ (fun p => ?_)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, C, A]
    rw [mul_mul_mul_comm (cχ p.1), mul_assoc (cχ p.1 * cψ p.2)]
    rw [← Lemma53Port.eC_add_l, ← Lemma53Port.eC_add_l]
    push_cast
    congr 2
    ring

/-- The number of natural points in a finite interval is at most its length plus one. -/
private theorem card_le_of_real_interval (s : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ n ∈ s, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) : (s.card : ℝ) ≤ b - a + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    linarith
  have hmin := s.min'_mem hne
  have hmax := s.max'_mem hne
  have hsub : s ⊆ Icc (s.min' hne) (s.max' hne) := fun n hn =>
    mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcast : (s.card : ℝ) ≤ ((s.max' hne + 1 - s.min' hne : ℕ) : ℝ) := by
    exact_mod_cast hc
  rw [Nat.cast_sub (by have := s.min'_le _ hmax; omega), Nat.cast_add, Nat.cast_one] at hcast
  linarith [(hs _ hmin).1, (hs _ hmax).2]

/-- Page 11. Trimming the shorter interval by a margin on each side discards
at most the total length of the two margins plus two integer endpoints. -/
theorem half_interval_trim_card (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (#((half N).filter (fun n : ℕ => (n : ℝ) < N / 3 + 2 * h * N ∨
      N / 2 - 2 * h * N < (n : ℝ))) : ℝ) ≤ 4 * h * N + 2 := by
  let l := (half N).filter (fun n : ℕ => (n : ℝ) < N / 3 + 2 * h * N)
  let r := (half N).filter (fun n : ℕ => (N : ℝ) / 2 - 2 * h * N < (n : ℝ))
  rw [Finset.filter_or]
  have hlen : 0 ≤ 2 * h * (N : ℝ) := by positivity
  have hl := card_le_of_real_interval l (a := (N : ℝ) / 3) (b := (N : ℝ) / 3 + 2 * h * N)
    (by linarith) (fun n hn => by
      obtain ⟨hn, hleft⟩ := mem_filter.mp hn
      exact ⟨(mem_filter.mp hn).2.1.le, hleft.le⟩)
  have hr := card_le_of_real_interval r (a := (N : ℝ) / 2 - 2 * h * N) (b := (N : ℝ) / 2)
    (by linarith) (fun n hn => by
      obtain ⟨hn, hright⟩ := mem_filter.mp hn
      exact ⟨hright.le, (mem_filter.mp hn).2.2.le⟩)
  have hc : ((l ∪ r).card : ℝ) ≤ (l.card : ℝ) + r.card := by
    exact_mod_cast card_union_le l r
  change ((l ∪ r).card : ℝ) ≤ _
  linarith

/-- Page 11. A trimmed point of the half interval has a dyadic quotient at
the refined scale. -/
theorem half_interval_refined_index {N D n : ℕ} {h : ℝ}
    (hD : 0 < D) (hh : 0 ≤ h) (hh' : h ≤ 1 / 24) (hDN : (D : ℝ) ≤ h * N)
    (hleft : (N : ℝ) / 3 + 2 * h * N ≤ n) (hright : (n : ℝ) ≤ N / 2 - 2 * h * N) :
    n / D ∈ dyad (N / D) := by
  have hNr : (0 : ℝ) < N := by
    by_contra! hzero
    have hN0 : (N : ℝ) = 0 := le_antisymm hzero (Nat.cast_nonneg N)
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    rw [hN0, mul_zero] at hDN
    linarith
  have hsmall : (D : ℝ) ≤ (N : ℝ) / 24 :=
    hDN.trans (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hh' hNr.le)
  have hdivN : (D : ℝ) * ((N / D : ℕ) : ℝ) ≤ N := by
    exact_mod_cast Nat.mul_div_le N D
  have hdivN' : (N : ℝ) < (D : ℝ) * ((N / D : ℕ) : ℝ) + D := by
    have hmod := Nat.mod_lt N hD
    have hdecomp := Nat.mod_add_div N D
    exact_mod_cast (show N < D * (N / D) + D by omega)
  have hdivn : (D : ℝ) * ((n / D : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n D
  have hdivn' : (n : ℝ) < (D : ℝ) * ((n / D : ℕ) : ℝ) + D := by
    have hmod := Nat.mod_lt n hD
    have hdecomp := Nat.mod_add_div n D
    exact_mod_cast (show n < D * (n / D) + D by omega)
  have hlo : ((N / D : ℕ) : ℝ) / 3 ≤ ((n / D : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hD : (0 : ℝ) < D)
    nlinarith [mul_nonneg hh hNr.le]
  have hhi : ((n / D : ℕ) : ℝ) < 2 * ((N / D : ℕ) : ℝ) / 3 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ D)
    nlinarith [mul_nonneg hh hNr.le]
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hlo, hhi⟩
  exact_mod_cast (show ((n / D : ℕ) : ℝ) < ((N / D : ℕ) : ℝ) by
    linarith [Nat.cast_nonneg (α := ℝ) (N / D)])

/-- Displays 3.3 and 5.2. Enlarging the sieve cutoff to its eighty-first power
retains a positive fraction of the residues, uniformly in the original cutoff. -/
theorem refined_residue_density {J w : ℕ} {b : ℤ} (hJ : 5 ≤ J) (hw : 100 ≤ w)
    (hb : Amenable (WW J w) b) :
    let D := ∏ p ∈ Sw (w ^ 81) \ Sw w, p
    (Real.exp (-5) / 81) ^ 3 * D ≤ (#(QRes D (WW J w) b) : ℝ) := by
  let S := Sw (w ^ 81) \ Sw w
  let D := ∏ p ∈ S, p
  change (Real.exp (-5) / 81) ^ 3 * (D : ℝ) ≤ _
  have hwR : (100 : ℝ) ≤ w := by exact_mod_cast hw
  have hW : (1 : ℝ) < w := by linarith
  have hpow : w ≤ w ^ 81 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < w) (show 1 ≤ 81 by decide))
  obtain ⟨hD, hDF, _⟩ := ww_refinement hpow J
  change 0 < D at hD
  change D.primeFactors = S at hDF
  rw [SingularLower1122d.qres_card_eq hJ hb hD, hDF]
  have hS : S = (Ioc w (w ^ 81)).filter Nat.Prime := by
    ext p
    simp only [S, Sw, mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h5, hp⟩, hprime⟩, hout⟩
      exact ⟨⟨by by_contra! hwp; exact hout ⟨⟨h5, hwp⟩, hprime⟩, hp⟩, hprime⟩
    · rintro ⟨⟨hpw, hp⟩, hprime⟩
      exact ⟨⟨⟨by omega, hp⟩, hprime⟩, by omega⟩
  have hp₅ (p : ℕ) (hp : p ∈ S) : (5 : ℝ) ≤ p := by
    have hp' := (mem_Ioc.mp (mem_filter.mp (hS ▸ hp)).1).1
    exact_mod_cast (show 5 ≤ p by omega)
  let P := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  have hP0 : 0 < P := prod_pos (fun p hp => by
    have h5 := hp₅ p hp
    rw [sub_pos, div_lt_one (by linarith)]
    linarith)
  have hlogw : (1 : ℝ) ≤ Real.log w := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 100).trans hwR)
  have hbound := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block
    (show (2 : ℝ) ≤ w by linarith) (show (w : ℝ) ≤ ((w ^ 81 : ℕ) : ℝ) by exact_mod_cast hpow)
  rw [Nat.floor_natCast, Nat.floor_natCast, ← hS] at hbound
  have hlogdiff : Real.log (Real.log (((w ^ 81 : ℕ) : ℝ))) - Real.log (Real.log w) =
      Real.log 81 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by linarith : Real.log (w : ℝ) ≠ 0)]
    ring
  rw [hlogdiff] at hbound
  have hcost : 4 / Real.log (w : ℝ) + 1 / (2 * (w : ℝ)) ≤ 5 := by
    have ha : 4 / Real.log (w : ℝ) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hsmall : (1 : ℝ) / (2 * (w : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hP : Real.exp (-5) / 81 ≤ P := by
    apply (Real.log_le_log_iff (by positivity) hP0).mp
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
    have hlow := (neg_le_abs (Real.log P + Real.log 81)).trans (hbound.trans hcost)
    linarith
  have hprod : P ^ 3 ≤
      ∏ p ∈ S, (if p ∣ (WW J w).toNat then (1 : ℝ) else SingularLower1122d.gLoc p)⁻¹ := by
    rw [show P ^ 3 = ∏ p ∈ S, (1 - (1 : ℝ) / p) ^ 3 by rw [← prod_pow]]
    apply prod_le_prod₀
    · intro p hp
      have := hp₅ p hp
      have hpos : 0 ≤ 1 - (1 : ℝ) / p := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      positivity
    · intro p hp
      have hpR := hp₅ p hp
      let u : ℝ := 1 / (p : ℝ)
      have hu₀ : 0 ≤ u := by dsimp [u]; positivity
      have hu₁ : u ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpR
      have hfactor : (1 - u) ^ 3 ≤ 1 - 2 * u := by
        have hh : 0 ≤ u * (1 - 3 * u + u ^ 2) := mul_nonneg hu₀ (by nlinarith)
        nlinarith
      change (1 - u) ^ 3 ≤ _
      by_cases hpW : p ∣ (WW J w).toNat
      · simp only [if_pos hpW, inv_one]
        linarith
      · rw [if_neg hpW]
        unfold SingularLower1122d.gLoc
        have hp3 : p ≠ 3 := by
          intro hp3
          rw [hp3] at hpR
          norm_num at hpR
        split_ifs with hp4
        · rw [inv_inv]
          simpa only [u, div_eq_mul_inv, one_mul] using hfactor
        · rw [inv_inv]
          change (1 - u) ^ 3 ≤ 1 - u
          linarith
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (-5) / 81) hP 3
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hcube.trans hprod) (Nat.cast_nonneg D)

/-- Display 3.3. The extra prime factors of the refined modulus are coprime
to the original modulus. -/
theorem ww_refinement_coprime {J w w' : ℕ} (hJ : 5 ≤ J) (hww' : w ≤ w') :
    (WW J w).toNat.Coprime (∏ p ∈ Sw w' \ Sw w, p) := by
  let D := ∏ p ∈ Sw w' \ Sw w, p
  obtain ⟨hD, hDF, _⟩ := ww_refinement hww' J
  apply Nat.coprime_of_dvd
  intro p hp hpW hpD
  have hW : 0 < WW J w := WW_pos' J w
  have hWn : (WW J w).toNat ≠ 0 := by omega
  have hpW' := Nat.mem_primeFactors.mpr ⟨hp, hpW, hWn⟩
  have hpD' := Nat.mem_primeFactors.mpr ⟨hp, hpD, hD.ne'⟩
  rw [SingularLower1122d.WW_primeFactors hJ] at hpW'
  rw [hDF] at hpD'
  have hp5 := (Sw_spec w' p (mem_sdiff.mp hpD').1).2
  simp only [mem_insert] at hpW'
  rcases hpW' with rfl | rfl | hpW'
  · omega
  · omega
  · exact (mem_sdiff.mp hpD').2 hpW'

/-- Display 3.4. On the shorter interval the weight at the original scale
dominates the weight at a coprime modulus refinement. -/
theorem fW_le_of_refinement {W b : ℤ} {D r L N k : ℕ}
    (hW : 0 < W) (hD : 0 < D) (hC : W.toNat.Coprime D) (hL : 1 ≤ L) (hLN : L ≤ N)
    (hn : D * k + r ∈ half N) :
    fW (W * D) (W * r + b) L k ≤ fW W b N (D * k + r) := by
  have hWreal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hzero : fW (W * D) (W * r + b) L k = 0
  · rw [hzero]
    exact fW_nonneg W b hW N (D * k + r)
  obtain ⟨hl, hu, hG⟩ := fW_ne_zero hzero
  have hform : (W * (D : ℤ)) * (k : ℤ) + (W * (r : ℤ) + b) =
      W * ((D * k + r : ℕ) : ℤ) + b := by push_cast; ring
  have hn' := (mem_filter.mp hn).2
  unfold fW
  rw [if_pos ⟨hl, hu, hG⟩, if_pos ⟨hn'.1, by linarith [Nat.cast_nonneg (α := ℝ) N], hform ▸ hG⟩]
  have hratio : (Nat.totient (W * (D : ℤ)).toNat : ℝ) / ((W * (D : ℤ) : ℤ) : ℝ) ≤
      (Nat.totient W.toNat : ℝ) / W := by
    rw [Int.toNat_mul hW.le (Int.natCast_nonneg D), Int.toNat_natCast,
      Nat.totient_mul hC, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_div_mul_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hDreal).mpr (by exact_mod_cast (Nat.totient_le D)))
  have hlog : Real.log (L : ℝ) ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (show 0 < L by omega) : (0 : ℝ) < L) (by exact_mod_cast hLN)
  have hlogpow := Real.rpow_le_rpow (Real.log_natCast_nonneg L) hlog (by norm_num : (0 : ℝ) ≤ 3/2)
  have hratio0 : 0 ≤ (Nat.totient (W * (D : ℤ)).toNat : ℝ) / ((W * (D : ℤ) : ℤ) : ℝ) := by positivity
  have hRpow := Real.rpow_le_rpow hratio0 hratio (by norm_num : (0 : ℝ) ≤ 3/2)
  exact mul_le_mul hlogpow hRpow (by positivity) (by positivity)

private theorem sum_refined_bump_le {W b : ℤ} {D N L : ℕ} {Q : Finset ℕ}
    (hW : 0 < W) (hD : 0 < D) (hC : W.toNat.Coprime D) (hL : 1 ≤ L)
    (hDL : D * L ≤ N) (hQ : Q ⊆ range D)
    (χ ψ : ℤ → ℝ) (t : ℤ) {B e K : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hχ : ∀ n, 0 ≤ χ n ∧ χ n ≤ B) (hψ : ∀ n, ψ n ≤ 1)
    (hψe : ∀ n : ℕ, n < N → n ∉ half N → ψ n ≤ e)
    (hM : ∀ r ∈ Q, ∑ k ∈ range L, fW (W * D) (W * r + b) L k ≤ K * L) :
    (∑ r ∈ Q, ∑ k ∈ dyad L,
        fW (W * D) (W * r + b) L k * (χ (t - (D * k + r : ℕ)) * ψ (D * k + r : ℕ))) ≤
      (∑ n ∈ half N, fW W b N n * χ (t - n)) + e * B * K * N := by
  let T := Q ×ˢ dyad L
  let ind (p : ℕ × ℕ) := D * p.2 + p.1
  let F (p : ℕ × ℕ) := fW (W * D) (W * p.1 + b) L p.2
  let U (n : ℕ) := if n ∈ half N then fW W b N n * χ (t - n) else 0
  have hWD : 0 < W * (D : ℤ) := mul_pos hW (by exact_mod_cast hD)
  have hF (p : ℕ × ℕ) : 0 ≤ F p := fW_nonneg _ _ hWD _ _
  have hU (n : ℕ) : 0 ≤ U n := by
    dsimp [U]
    split_ifs
    · exact mul_nonneg (fW_nonneg _ _ hW _ _) (hχ _).1
    · exact le_rfl
  have hLn : L ≤ N := (by simpa using Nat.mul_le_mul_right L hD : L ≤ D * L).trans hDL
  have hlt (p : ℕ × ℕ) (hp : p ∈ T) : ind p < N := by
    have hr := mem_range.mp (hQ (mem_product.mp hp).1)
    have hk := mem_range.mp (filter_subset _ _ (mem_product.mp hp).2)
    have hmul := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hk)
    dsimp [ind]
    rw [Nat.mul_succ] at hmul
    omega
  have hmod (p : ℕ × ℕ) (hp : p ∈ T) : ind p % D = p.1 := by
    simp [ind, Nat.mod_eq_of_lt (mem_range.mp (hQ (mem_product.mp hp).1))]
  have hinj : Set.InjOn ind T := by
    intro p hp q hq heq
    have hr : p.1 = q.1 := by rw [← hmod p hp, ← hmod q hq, heq]
    have hk : p.2 = q.2 := by
      apply Nat.eq_of_mul_eq_mul_left hD
      apply Nat.add_right_cancel (m := q.1)
      simpa only [ind, hr] using heq
    exact Prod.ext hr hk
  have hsumU : ∑ p ∈ T, U (ind p) ≤ ∑ n ∈ half N, fW W b N n * χ (t - n) := by
    calc
      _ ≤ ∑ n ∈ range N, U n :=
        sum_le_sum_of_injOn ind hinj (by
          intro n hn
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
          exact mem_range.mpr (hlt p hp)) (fun _ _ => le_rfl) (fun n _ _ => hU n)
      _ = _ := by
        simp only [U, ← sum_filter]
        congr 1
        exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  have hsumF : ∑ p ∈ T, F p ≤ K * N := by
    rw [show (∑ p ∈ T, F p) = ∑ r ∈ Q, ∑ k ∈ dyad L, F (r, k) from sum_product ..]
    calc
      _ ≤ ∑ _r ∈ Q, K * L := by
        refine sum_le_sum (fun r hr => ?_)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hF (r,k))).trans
          (hM r hr)
      _ ≤ K * N := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (Q.card : ℝ) ≤ D := by exact_mod_cast (card_le_card hQ).trans_eq (card_range D)
        have hDL' : (D : ℝ) * L ≤ N := by exact_mod_cast hDL
        nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ K * L by positivity),
          mul_le_mul_of_nonneg_left hDL' hK]
  have hpoint (p : ℕ × ℕ) (hp : p ∈ T) :
      F p * (χ (t - ind p) * ψ (ind p)) ≤ U (ind p) + (e * B) * F p := by
    by_cases hhalf : ind p ∈ half N
    · have hle := fW_le_of_refinement (b := b) hW hD hC hL hLn hhalf
      rw [show U (ind p) = _ from if_pos hhalf]
      have hcut := mul_le_mul_of_nonneg_left (hψ (ind p))
        (mul_nonneg (hF p) (hχ (t - ind p)).1)
      have hweight := mul_le_mul_of_nonneg_right hle (hχ (t - ind p)).1
      have hter : 0 ≤ (e * B) * F p := mul_nonneg (mul_nonneg he hB) (hF p)
      change F p * χ (t - ind p) ≤ _ at hweight
      nlinarith
    · rw [show U (ind p) = 0 from if_neg hhalf, zero_add]
      have hcut := mul_le_mul_of_nonneg_left (hψe (ind p) (hlt p hp) hhalf)
        (mul_nonneg (hF p) (hχ (t - ind p)).1)
      have htest := mul_le_mul_of_nonneg_left (hχ (t - ind p)).2
        (mul_nonneg he (hF p))
      nlinarith
  rw [← sum_product (f := fun p => F p * (χ (t - ind p) * ψ (ind p)))]
  calc
    _ ≤ ∑ p ∈ T, (U (ind p) + (e * B) * F p) := sum_le_sum hpoint
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have htail := mul_le_mul_of_nonneg_left hsumF (mul_nonneg he hB)
      linarith

private theorem half_trimmed_le_refined_bump {D N : ℕ} {Q : Finset ℕ} {h : ℝ}
    (hD : 0 < D) (hN : 0 < N) (hh : 0 ≤ h) (hh' : h ≤ 1 / 24)
    (hDN : (D : ℝ) ≤ h * N) (χ ψ : ℤ → ℝ) (t : ℤ) (hχ : ∀ z, 0 ≤ χ z)
    (hψ0 : ∀ z, 0 ≤ ψ z)
    (hflat : ∀ n : ℤ, |(n : ℝ) / N - 5 / 12| ≤ 1 / 12 - 2 * h → 1 / 2 ≤ ψ n) :
    (1 / 2 : ℝ) * (∑ n ∈ (half N).filter (fun n => n % D ∈ Q ∧
      (N : ℝ) / 3 + 2 * h * N ≤ n ∧ (n : ℝ) ≤ N / 2 - 2 * h * N), χ (t - n)) ≤
      ∑ r ∈ Q, ∑ k ∈ dyad (N / D), χ (t - (D * k + r : ℕ)) * ψ (D * k + r : ℕ) := by
  let S := (half N).filter (fun n => n % D ∈ Q ∧
    (N : ℝ) / 3 + 2 * h * N ≤ n ∧ (n : ℝ) ≤ N / 2 - 2 * h * N)
  let inj (n : ℕ) := (n % D, n / D)
  let ind (p : ℕ × ℕ) := D * p.2 + p.1
  have hleft (n : ℕ) : ind (inj n) = n := by
    simpa only [inj, ind, add_comm] using Nat.mod_add_div n D
  have hinj : Function.Injective inj := fun _ _ heq => by
    simpa only [hleft] using congrArg ind heq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_sum, ← sum_product (f := fun p => χ (t - ind p) * ψ (ind p))]
  refine sum_le_sum_of_injOn inj hinj.injOn ?_ ?_ (fun _ _ _ => mul_nonneg (hχ _) (hψ0 _))
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨_, hq, hl, hr⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨hq, half_interval_refined_index hD hh hh' hDN hl hr⟩
  · intro n hn
    obtain ⟨_, _, hl, hr⟩ := mem_filter.mp hn
    have hb : |(n : ℝ) / N - 5 / 12| ≤ 1 / 12 - 2 * h := by
      rw [abs_le]
      constructor
      · have h := (le_div_iff₀ hNr).mpr (show (1 / 3 + 2 * h) * N ≤ (n : ℝ) by nlinarith)
        linarith
      · have h := (div_le_iff₀ hNr).mpr (show (n : ℝ) ≤ (1 / 2 - 2 * h) * N by nlinarith)
        linarith
    change (1 / 2 : ℝ) * χ (t - n) ≤ χ (t - ind (inj n)) * ψ (ind (inj n))
    rw [hleft, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hflat n (by simpa using hb)) (hχ _)

set_option maxHeartbeats 2000000 in
/-- Page 11. The shorter interval form follows from the dyadic weighted
estimate. A refined modulus pays for the Fourier complexity of the cutoff. -/
theorem prop32Half_of_prop32 (h32 : Prop32) : Prop32Half := by
  obtain ⟨δ, C, hδ, hC, H32⟩ := h32
  obtain ⟨E, hE, H52⟩ := lemma52_half
  obtain ⟨K, hK, hMass⟩ := paper_prime_weight_mass_bound
  let d₀ : ℝ := (Real.exp (-5) / 81) ^ 3
  let δ' : ℝ := δ * d₀ / 2
  let C' : ℝ := (δ * (E + 3 + C) + K) / δ'
  have hδ' : 0 < δ' := by dsimp [δ', d₀]; positivity
  refine ⟨δ', C', hδ', by dsimp [C']; positivity, ?_⟩
  intro Cc J w hJ hw hwC
  have hw576 : 576 ≤ w := by
    have hb : (3 : ℝ) ≤ (10 : ℝ) ^ (10 : ℝ) :=
      (by norm_num : (3 : ℝ) ≤ 10).trans
        (by simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
            (by norm_num : (1 : ℝ) ≤ 10)))
    have hb' : (576 : ℝ) ≤ wBig :=
      (by rw [Real.rpow_ofNat]; norm_num : (576 : ℝ) ≤ (10 : ℝ) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb)
    exact_mod_cast hb'.trans hw
  have hwR : (576 : ℝ) ≤ w := by exact_mod_cast hw576
  have hw₁ : (1 : ℝ) ≤ w := by linarith
  have hw₀ : (0 : ℝ) < w := by linarith
  let w' : ℕ := w ^ 81
  let m : ℕ := w ^ 2
  let D : ℕ := ∏ p ∈ Sw w' \ Sw w, p
  let h : ℝ := 1 / Real.sqrt (w : ℝ)
  let eps : ℝ := (w : ℝ) ^ (-(1 : ℝ) / 3)
  let B : ℝ := (Cc : ℝ) ^ 2
  have hww' : w ≤ w' :=
    (Nat.pow_one w).symm.le.trans (Nat.pow_le_pow_right (show 0 < w by omega) (by decide))
  have hw' : wBig ≤ w' := hw.trans (by exact_mod_cast hww')
  obtain ⟨hD, _, hWD⟩ := ww_refinement hww' J
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDcop := ww_refinement_coprime hJ hww'
  have hm : 1 ≤ m := pow_pos (show 0 < w by omega) _
  have hsqrt : (24 : ℝ) ≤ Real.sqrt (w : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact hw576)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : h ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) hsqrt
  have heps : 0 < eps := Real.rpow_pos_of_pos hw₀ _
  have hB : 0 ≤ B := sq_nonneg _
  have hBpow : B ≤ (w : ℝ) ^ ((1 : ℝ) / 10) := by
    have H := Real.rpow_le_rpow (by positivity) hwC (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg Cc)] at H
    rw [show ((20 : ℕ) : ℝ) * (1 / 10) = 2 by norm_num, Real.rpow_two] at H
    exact H
  have hhB : h * B ≤ eps := by
    have hhpow : h = (w : ℝ) ^ (-(1 : ℝ) / 2) := by
      change 1 / Real.sqrt (w : ℝ) = _
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hw₀.le]
      congr 1
      ring
    rw [hhpow]
    refine (mul_le_mul_of_nonneg_left hBpow (by positivity)).trans ?_
    rw [← Real.rpow_add hw₀]
    exact Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
  have hcomplex : ((Cc * (m * m) : ℕ) : ℝ) ^ 20 ≤ w' := by
    push_cast
    rw [show (w' : ℝ) = (w : ℝ) ^ 81 by simp [w']]
    calc
      _ = (Cc : ℝ) ^ 20 * (w : ℝ) ^ 80 := by simp only [m, Nat.cast_pow]; ring
      _ ≤ (w : ℝ) ^ 81 := by
        convert mul_le_mul_of_nonneg_right hwC (by positivity : 0 ≤ (w : ℝ) ^ 80) using 1
        ring
  obtain ⟨L₀, H⟩ := H32 (Cc * (m * m)) J w' hJ hw' hcomplex
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ((D : ℝ) / h)
  obtain ⟨R₁, hR₁⟩ := exists_nat_ge (((D : ℝ) * B / eps) ^ 2)
  refine ⟨max (D * max L₀ 6) (max (6 * D ^ 2) (max R₀ R₁)), ?_⟩
  intro χ hχ hcχ b hb₀ hbW hb N hN t ht₁ ht₂
  let L : ℕ := N / D
  have hL : max L₀ 6 ≤ L := (Nat.le_div_iff_mul_le hD).mpr
    (by simpa only [mul_comm] using (show D * max L₀ 6 ≤ N by omega))
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL₆ : 6 ≤ L := (le_max_right _ _).trans hL
  have hDL : D * L ≤ N := Nat.mul_div_le N D
  have hN₀ : 0 < N := (Nat.mul_pos hD (show 0 < L by omega)).trans_le hDL
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hDN : (D : ℝ) ≤ h * N := by
    have hR : (R₀ : ℝ) ≤ N := by exact_mod_cast (show R₀ ≤ N by omega)
    have HH := (div_le_iff₀ hh).mp (hR₀.trans hR)
    linarith
  have hhN : 1 ≤ h * (N : ℝ) := (by exact_mod_cast (show 1 ≤ D by omega) : (1 : ℝ) ≤ D).trans hDN
  have hroot : (D : ℝ) * B * Real.sqrt (N : ℝ) ≤ eps * N := by
    have hR : (R₁ : ℝ) ≤ N := by exact_mod_cast (show R₁ ≤ N by omega)
    have hq : 0 ≤ (D : ℝ) * B / eps := by positivity
    have HS := (Real.le_sqrt hq hNR.le).mpr (hR₁.trans hR)
    have hmul := (div_le_iff₀ heps).mp HS
    have hmul' := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (N : ℝ))
    refine hmul'.trans_eq ?_
    rw [mul_comm (Real.sqrt (N : ℝ)) eps, mul_assoc, Real.mul_self_sqrt hNR.le]
  obtain ⟨ψ, hcψ, hψ, hflat, htail⟩ := half_interval_bump_quantitative m N hm hN₀ h hh hh'
  have htailVal : 1 / ((m : ℝ) * (2 * h) ^ 2) = 1 / (4 * (w : ℝ)) := by
    dsimp [m, h]
    rw [Nat.cast_pow]
    have hsq : (2 * (1 / Real.sqrt (w : ℝ))) ^ 2 = 4 / (w : ℝ) := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hw₀.le]
      ring
    rw [hsq]
    field_simp <;> ring
  have hsmall : 1 / (4 * (w : ℝ)) ≤ h := by
    have hsw : Real.sqrt (w : ℝ) ≤ w := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by linarith
      simpa only [one_mul, Real.mul_self_sqrt hw₀.le] using
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (w : ℝ))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hw₀) (by linarith)
  have hflat' (n : ℤ) (hn : |(n : ℝ) / N - 5 / 12| ≤ 1 / 12 - 2 * h) : 1 / 2 ≤ ψ n := by
    rw [htailVal] at hflat
    have he : (1 : ℝ) / (4 * (w : ℝ)) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [hflat n hn]
  have hψtail (n : ℕ) (hn : n < N) (hnh : n ∉ half N) : ψ n ≤ 1 / (4 * (w : ℝ)) := by
    simpa only [htailVal] using htail n hn hnh
  have htest (n : ℤ) : 0 ≤ χ n ∧ χ n ≤ B :=
    ⟨hχ n, (le_abs_self _).trans (fourierComplexity_abs_le hcχ n)⟩
  let W := WW J w
  let Q := QRes D W b
  have hQ : Q ⊆ range D := filter_subset _ _
  have hQne : Q.Nonempty := qres_nonempty J w hJ hw b hb D hD
  have hQ₀ : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQne
  have hQle : (Q.card : ℝ) ≤ D := by exact_mod_cast (card_le_card hQ).trans_eq (card_range D)
  have hQmass : d₀ * (D : ℝ) ≤ Q.card := refined_residue_density hJ (by omega) hb
  let V := (half N).filter (fun n => n % D ∈ Q)
  let T := V.filter (fun n : ℕ => (N : ℝ) / 3 + 2 * h * N ≤ n ∧ (n : ℝ) ≤ N / 2 - 2 * h * N)
  let test (n : ℕ) := χ (t - n)
  have havg := H52 Cc χ hχ hcχ N D hD (show 6 * D ^ 2 ≤ N by omega) Q hQ hQne
    ((w : ℝ) ^ (-(1 : ℝ) / 2))
  have H53 := lemma53 J w hJ hw b hb D
  have hA := havg (by positivity) (fun q a hq hq1 ha hcop => H53 q a hD hq hq1 ha hcop) t
  have hfibre : ∑ r ∈ Q, ∑ n ∈ (half N).filter (fun n => n % D = r), test n =
      ∑ n ∈ V, test n := by
    rw [← sum_fiberwise_of_maps_to (s := V) (t := Q) (g := fun n => n % D)
      (fun n hn => (mem_filter.mp hn).2)]
    refine sum_congr rfl (fun r hr => sum_congr ?_ (fun _ _ => rfl))
    ext n
    simp only [V, mem_filter]
    constructor
    · rintro ⟨hn, rfl⟩; exact ⟨⟨hn, hr⟩, rfl⟩
    · rintro ⟨⟨hn, _⟩, he⟩; exact ⟨hn, he⟩
  have hA' : (∑ n ∈ half N, test n) - 2 * E * eps * N ≤
      (D : ℝ) / Q.card * ∑ n ∈ V, test n := by
    have hhpow : (w : ℝ) ^ (-(1 : ℝ) / 2) = h := by
      symm
      change 1 / Real.sqrt (w : ℝ) = _
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hw₀.le]
      congr 1
      ring
    change (∑ n ∈ half N, test n) - E * ((w : ℝ) ^ (-(1 : ℝ) / 2) * B * N +
      D * B * Real.sqrt N) ≤ (D : ℝ) / Q.card *
        (∑ r ∈ Q, ∑ n ∈ (half N).filter (fun n => n % D = r), test n) at hA
    rw [hhpow, hfibre] at hA
    have H₁ := mul_le_mul_of_nonneg_right hhB hNR.le
    have H₂ := mul_le_mul_of_nonneg_left (add_le_add H₁ hroot) hE.le
    nlinarith
  have hadm : d₀ * (∑ n ∈ half N, test n) - 2 * E * eps * N ≤ ∑ n ∈ V, test n := by
    have hq : (0 : ℝ) ≤ (Q.card : ℝ) / D := by positivity
    have hq₁ : (Q.card : ℝ) / D ≤ 1 := (div_le_one hDR).mpr hQle
    have hqd : d₀ ≤ (Q.card : ℝ) / D := (le_div_iff₀ hDR).mpr hQmass
    have hA'' := mul_le_mul_of_nonneg_left hA' hq
    have heq : (Q.card : ℝ) / D * ((D : ℝ) / Q.card * ∑ n ∈ V, test n) = ∑ n ∈ V, test n := by
      field_simp
    rw [heq] at hA''
    have hM := mul_le_mul_of_nonneg_right hqd (sum_nonneg (fun n _ => (htest _).1) :
      0 ≤ ∑ n ∈ half N, test n)
    have hErr := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 2 * E * eps * (N : ℝ) by positivity)
    nlinarith
  have htrim : d₀ * (∑ n ∈ half N, test n) - (2 * E + 6) * eps * N ≤ ∑ n ∈ T, test n := by
    have hsub : T ⊆ V := filter_subset _ _
    have hband : V \ T ⊆ (half N).filter (fun n : ℕ => (n : ℝ) < N / 3 + 2 * h * N ∨
        N / 2 - 2 * h * N < (n : ℝ)) := by
      intro n hn
      obtain ⟨hnV, hnT⟩ := mem_sdiff.mp hn
      refine mem_filter.mpr ⟨(mem_filter.mp hnV).1, ?_⟩
      by_contra! hcore
      exact hnT (mem_filter.mpr ⟨hnV, hcore⟩)
    have hcnt : ((V \ T).card : ℝ) ≤ 4 * h * N + 2 :=
      (Nat.cast_le.mpr (card_le_card hband)).trans (half_interval_trim_card N hh.le)
    have hloss : ∑ n ∈ V \ T, test n ≤ 6 * eps * N := by
      calc
        _ ≤ ∑ _n ∈ V \ T, B := sum_le_sum (fun n _ => (htest _).2)
        _ ≤ B * (6 * h * N) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) hB
        _ ≤ _ := by
          have HU := mul_le_mul_of_nonneg_right hhB (show 0 ≤ (6 : ℝ) * N by positivity)
          nlinarith
    have hsplit := sum_sdiff hsub (f := test)
    linarith
  have htrimSum := half_trimmed_le_refined_bump (Q := Q) hD hN₀ hh.le hh' hDN χ ψ t hχ
    (fun n => (hψ n).1) hflat'
  have hT : T = (half N).filter (fun n : ℕ => n % D ∈ Q ∧
      (N : ℝ) / 3 + 2 * h * N ≤ n ∧ (n : ℝ) ≤ N / 2 - 2 * h * N) := by
    ext n
    simp only [T, V, mem_filter, and_assoc]
  rw [← hT] at htrimSum
  change (1 / 2 : ℝ) * (∑ n ∈ T, test n) ≤ _ at htrimSum
  let s : ℤ := (L / 2 : ℕ)
  have hs₁ : (L : ℝ) / 3 < s := by
    have hs' : (L : ℝ) < 3 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (show L < 3 * (L / 2) by omega)
    change (L : ℝ) / 3 < (((L / 2 : ℕ) : ℤ) : ℝ)
    rw [Int.cast_natCast]
    linarith only [hs']
  have hs₂ : (s : ℝ) < 2 * L / 3 := by
    have hs' : 3 * ((L / 2 : ℕ) : ℝ) < 2 * (L : ℝ) := by exact_mod_cast (show 3 * (L / 2) < 2 * L by omega)
    change (((L / 2 : ℕ) : ℤ) : ℝ) < 2 * (L : ℝ) / 3
    rw [Int.cast_natCast]
    linarith only [hs']
  have hErrDyad : C * (L : ℝ) / (w' : ℝ) ^ ((1 : ℝ) / 3) ≤ C * L * eps := by
    change C * (L : ℝ) / (w' : ℝ) ^ ((1 : ℝ) / 3) ≤
      C * L * (w : ℝ) ^ (-(1 : ℝ) / 3)
    rw [show -(1 : ℝ) / 3 = -(1 / 3) by ring, Real.rpow_neg hw₀.le, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (Real.rpow_pos_of_pos hw₀ _) (Real.rpow_le_rpow hw₀.le
      (by exact_mod_cast hww') (by norm_num))
  have hclasses (r : ℕ) (hr : r ∈ Q) :
      δ * ((∑ k ∈ dyad L, test (D * k + r) * ψ (D * k + r : ℕ)) - C * L * eps) ≤
      ∑ k ∈ dyad L, fW (W * D) (W * r + b) L k *
        (test (D * k + r) * ψ (D * k + r : ℕ)) := by
    obtain ⟨hb'₀, hb'W, hb'⟩ := amenable_refined_residue hb hb₀ hbW hr
    let newTest (n : ℤ) := χ (t - (D * (s - n) + r)) * ψ (D * (s - n) + r)
    have hnew : FourierComplexityLE newTest (Cc * (m * m)) := by
      convert fourierComplexity_mul_affine hcχ hcψ (D : ℤ) (t - (D * s + r)) (-(D : ℤ))
        (D * s + r) using 1
      ext n
      dsimp [newTest]
      congr 2 <;> ring
    have h := H newTest (fun n => mul_nonneg (hχ _) (hψ _).1) hnew (W * r + b)
      hb'₀ (by rwa [hWD]) (by rwa [hWD]) L hL₀ s hs₁ hs₂
    have heval (k : ℕ) : newTest (s - k) = test (D * k + r) * ψ (D * k + r : ℕ) := by
      simp only [newTest, test, sub_sub_cancel, Nat.cast_add, Nat.cast_mul]
    rw [hWD] at h
    simp only [heval] at h
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hErrDyad _) hδ.le).trans h
  have hLpos : 1 ≤ L := by omega
  have hmassr (r : ℕ) (hr : r ∈ Q) : ∑ k ∈ range L, fW (W * D) (W * r + b) L k ≤ K * L := by
    obtain ⟨hb'₀, hb'W, hb'⟩ := amenable_refined_residue hb hb₀ hbW hr
    rw [← hWD]
    exact hMass J w' hJ hw' (W * r + b) hb'₀ (by rwa [hWD]) (by rwa [hWD]) L hLpos
  have hWpos : 0 < W := zero_lt_one.trans_le hb.1
  have hUp := sum_refined_bump_le hWpos hD hDcop hLpos hDL hQ χ ψ t hB
    (by positivity) hK.le htest (fun n => (hψ n).2) hψtail hmassr
  change _ ≤ (∑ n ∈ half N, fW W b N n * test n) + _ at hUp
  have hTailErr : (1 / (4 * (w : ℝ))) * B * K * N ≤ K * eps * N := by
    have h1 := (mul_le_mul_of_nonneg_right hsmall hB).trans hhB
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * N by positivity)]
  have hlow := sum_le_sum (s := Q) hclasses
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hlow
  have hcost : (Q.card : ℝ) * (C * L * eps) ≤ C * eps * N := by
    have hPL : (Q.card : ℝ) * L ≤ N := by
      exact (mul_le_mul_of_nonneg_right hQle (Nat.cast_nonneg L)).trans (by exact_mod_cast hDL)
    nlinarith [mul_le_mul_of_nonneg_left hPL (show 0 ≤ C * eps by positivity)]
  have hLow := mul_le_mul_of_nonneg_left (sub_le_sub (le_trans
    (mul_le_mul_of_nonneg_left htrim (by norm_num : (0 : ℝ) ≤ 1 / 2)) htrimSum) hcost) hδ.le
  have hCE : δ' * C' = δ * (E + 3 + C) + K := by dsimp [C']; field_simp [hδ'.ne']
  change δ' * ((∑ n ∈ half N, test n) - C' * N / (w : ℝ) ^ ((1 : ℝ) / 3)) ≤ _
  rw [div_eq_mul_inv, ← Real.rpow_neg hw₀.le, show -(1 / 3 : ℝ) = -(1 : ℝ) / 3 by ring]
  change δ' * ((∑ n ∈ half N, test n) - C' * N * eps) ≤ _
  rw [mul_sub, show δ' * (C' * N * eps) = (δ' * C') * (eps * N) by ring, hCE]
  rw [show C * (L : ℝ) * ((Q.card : ℝ) * eps) = (Q.card : ℝ) * (C * L * eps) by ring] at hlow
  dsimp only [δ']
  nlinarith only [hLow.trans hlow, hUp, hTailErr]

/-- Page 11. The half interval estimate is CONDITIONAL ON the dyadic Proposition 3.2. -/
theorem paper_half_interval_input : Prop32Half := prop32Half_of_prop32 paper_weighted_prime_input

#print axioms amenable_refined_residue
#print axioms ww_refinement
#print axioms fourierComplexity_mul_affine
#print axioms card_le_of_real_interval
#print axioms half_interval_trim_card
#print axioms half_interval_refined_index
#print axioms refined_residue_density
#print axioms ww_refinement_coprime
#print axioms fW_le_of_refinement
#print axioms sum_refined_bump_le
#print axioms half_trimmed_le_refined_bump
#print axioms prop32Half_of_prop32
#print axioms paper_half_interval_input

end LeanLab.Teravainen2016
