import LeanLab.ChenDoubleSieve.Decomp349bAux1_a7m4

/-!
Auxiliary identity for the switched finite upper bound of `Decomp349b`.
The five abbreviations reproduce the target definitions so the proof body from
the in-tree split `Decomp349bSplitFinite` applies verbatim.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- LEAF: Wu 2004 pages 40 and 41, equations 10.6 to 10.8 and 10.11: the linear
sieve upper bound with s equal 2 applied to the switched sequence at level D and
sifting level D to one half, with F 2 equal e to gamma, the Mertens product for
the local density and the prime number theorem for pi of N over p q, which gives
8 C_N N over log N times the switched sum. Class HARD. -/
theorem leaf_switched_sieve_a7m4 :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedCountAux_a7m4 N i ≤ switchedMainAux_a7m4 N i + η * Θ N + switchedRemainderAux_a7m4 N i B := by
  intro η hη B hB
  obtain ⟨K, hKnonneg, hKprod⟩ := linearDensity_prod_f_a7m4
  obtain ⟨C, hCpos, hCjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hKnonneg
  obtain ⟨NM, hNM⟩ := sws_main_bound_a7m4 C hCpos (η / 2) (by positivity) B hB
  obtain ⟨NE, hNE⟩ := sws_exception_bound_a7m4 η hη B hB
  obtain ⟨Nz, hNz⟩ := sws_z_bounds_a7m4 B hB
  refine ⟨max 2 (max NM (max NE Nz)), fun N hEven hN i hi => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNge2, hNM', hNE', hNz'⟩ := hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  have hThetaPos : 0 < Θ N := Θ_pos hNge2
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  obtain ⟨hz2, hzNk, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  obtain ⟨s, hs_sup, hs_P, hs_w, hs_X, hs_nu_p, hs_nu_d, hs_V⟩ := sws_sieve_instance_a7m4 N i z hEven
  have hLD := sws_LinearDensity_a7m4 K hKprod s N z hEven hs_P hs_nu_p
  have hPz : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hs_P, sws_PS_primeFactors_a7m4 N z] at hp
    exact (Wu41.mem_PS.mp hp).2.2.1
  have hX0 : 0 ≤ s.totalMass := by
    rw [hs_X]
    apply Finset.sum_nonneg
    intro q _
    positivity
  have hz1 : (1 : ℝ) ≤ z := by linarith [hz2]
  have hzz : z ≤ z ^ 2 := by nlinarith [hz2, hzpos]
  have hz25 : z ^ 2 ≤ z ^ 5 := by
    have hz3 : (1 : ℝ) ≤ z ^ 3 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hz1 3
      simpa using this
    have := pow_le_pow_right₀ hz1 (by norm_num : 2 ≤ 5)
    exact this
  have hjr := hCjr s z (z ^ 2) hz2 hzz hz25 hPz hLD hX0
  have hlogz2 : Real.log (z ^ 2) = 2 * Real.log z := by
    rw [show z ^ 2 = z * z by ring, Real.log_mul hzpos.ne' hzpos.ne']
    ring
  have hratio : Real.log (z ^ 2) / Real.log z = 2 := by
    rw [hlogz2]
    exact mul_div_cancel_right₀ 2 hlogzpos.ne'
  have hlogz2Q : Real.log (z ^ 2) = Real.log Q := by rw [hzsq]
  have hjr2 := hjr
  rw [hs_X, hs_V, hratio, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two, hlogz2Q] at hjr2
  have hjr3 : s.siftedSum ≤
      (∑ q ∈ switchedPairsAux_a7m4 N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ))) +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d| := by
    have heq : (∑ q ∈ switchedPairsAux_a7m4 N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        (Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant + C * (Real.log Q) ^ (-(1 / 3 : ℝ))))
        = (∑ q ∈ switchedPairsAux_a7m4 N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ))) := by ring
    rwa [heq] at hjr2
  have hmain0 := hNM N hEven hNM' i hi
  have hmain : (∑ q ∈ switchedPairsAux_a7m4 N i,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
        Task363.localDensity N z *
          (Real.exp eulerMascheroniConstant +
            C * (Real.log Q) ^ (-(1 / 3 : ℝ)))
      ≤ switchedMainAux_a7m4 N i + (η / 2) * Θ N := by
    simpa [hzdef, hQdef, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two] using hmain0
  have hrem := sws_rem_sum_le_a7m4 N i z s B hs_sup hs_P hs_w hs_X hs_nu_d (hzsq.trans hQdef)
  have hsift := sws_siftedSum_eq_a7m4 N i z s hs_sup hs_P hs_w
  have hcount := sws_switchedCount_le_card_a7m4 N i z
  have hexc := hNE N hNE' hEven i hi
  have hexc' : ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairsAux_a7m4 N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ)
      ≤ (η / 2) * Θ N := by
    simpa [hzdef, hQdef] using hexc
  have hcount' : switchedCountAux_a7m4 N i ≤ s.siftedSum +
      ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
        ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
      (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
        (Finset.product (switchedPairsAux_a7m4 N i)
          (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
    rw [hsift]
    exact hcount
  calc switchedCountAux_a7m4 N i
      ≤ s.siftedSum +
          ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairsAux_a7m4 N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := hcount'
    _ ≤ ((∑ q ∈ switchedPairsAux_a7m4 N i,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
          Task363.localDensity N z *
            (Real.exp eulerMascheroniConstant +
              C * (Real.log Q) ^ (-(1 / 3 : ℝ))) +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2), |s.rem d|) +
          ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
            ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
          (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
            (Finset.product (switchedPairsAux_a7m4 N i)
              (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
        linarith [hjr3]
    _ ≤ (switchedMainAux_a7m4 N i + (η / 2) * Θ N + switchedRemainderAux_a7m4 N i B) + (η / 2) * Θ N := by linarith [hmain, hrem, hexc']
    _ = switchedMainAux_a7m4 N i + η * Θ N + switchedRemainderAux_a7m4 N i B := by ring


lemma sw349_erase_univ_congr_inst_a7m4 {α : Type*} [Fintype α] (a : α)
    (i1 i2 : DecidableEq α) :
    @Finset.erase α i1 Finset.univ a = @Finset.erase α i2 Finset.univ a := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

lemma sw349_sum_erase_univ_congr_inst_a7m4 {α : Type*} [Fintype α] (a : α)
    (i1 i2 : DecidableEq α) (f : α → ℝ) :
    (∑ x ∈ @Finset.erase α i1 Finset.univ a, f x) =
      ∑ x ∈ @Finset.erase α i2 Finset.univ a, f x := by
  rw [sw349_erase_univ_congr_inst_a7m4 a i1 i2]

/-! ### Basic bounds for switched pairs -/

lemma sw349_i_cases_a7m4 {i : Fin 12} (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    i = 6 ∨ i = 7 ∨ i = 9 := by
  fin_cases i <;> simp_all

lemma sw349_pair_props_a7m4 {N : ℕ} (hN : 2 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) {q : ℕ × ℕ}
    (hq : q ∈ switchedPairsAux_a7m4 N i) :
    q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧
      q.1 < q.2 ∧ (q.2 : ℝ) < Real.sqrt ((N : ℝ) / q.1) ∧
      (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) ∧
      (q.1 : ℝ) ^ 3 < (N : ℝ) ∧
      ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) ∧
      (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) ∧
      q.1 * q.2 ≤ N := by
  have hmem := hq
  simp only [switchedPairsAux_a7m4, Wu08Sum.P2, Finset.mem_filter, Finset.mem_product] at hmem
  rcases hmem with ⟨_, hP1, hP2, hc1, hc2, hcond, hlt, hsqrt⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hP1.pos
  have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hP2.pos
  have hltR : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
  -- coordinate lower bounds and m lower bound
  have hcoord : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) ∧ (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) ∧
      (N : ℝ) ^ (199 / 500 : ℝ) ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
    rcases sw349_i_cases_a7m4 hi with rfl | rfl | rfl
    · simp at hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma1 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma1])
      have h1 : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) := le_trans hs hcond
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans h1 hltR.le
      have hsq : ((N : ℝ) ^ sigma1) ^ 2 ≤ (q.1 : ℝ) * (q.1 : ℝ) := by
        have := mul_le_mul hcond hcond (by positivity) (by positivity)
        nlinarith [hq1pos]
      have hlow : ((N : ℝ) ^ sigma1) ^ 2 = (N : ℝ) ^ (2 * sigma1) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        congr 1; ring
      have hmul : (q.1 : ℝ) * (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul_of_nonneg_left hltR.le hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hexp : (199 / 500 : ℝ) ≤ 2 * sigma1 := by norm_num [sigma1]
      have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      exact ⟨h1, h2, le_trans hpow (le_trans (by rw [← hlow]; exact hsq) hmul)⟩
    · simp at hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma2 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma2])
      have h1 : (N : ℝ) ^ kappa2 ≤ (q.1 : ℝ) := le_trans hs hcond
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans h1 hltR.le
      have hsq : ((N : ℝ) ^ sigma2) ^ 2 ≤ (q.1 : ℝ) * (q.1 : ℝ) := by
        have := mul_le_mul hcond hcond (by positivity) (by positivity)
        nlinarith [hq1pos]
      have hlow : ((N : ℝ) ^ sigma2) ^ 2 = (N : ℝ) ^ (2 * sigma2) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        congr 1; ring
      have hmul : (q.1 : ℝ) * (q.1 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul_of_nonneg_left hltR.le hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hexp : (199 / 500 : ℝ) ≤ 2 * sigma2 := by norm_num [sigma2]
      have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      exact ⟨h1, h2, le_trans hpow (le_trans (by rw [← hlow]; exact hsq) hmul)⟩
    · simp at hcond
      obtain ⟨h1, -, h2'⟩ := hcond
      have hs : (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ sigma2 :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa2, sigma2])
      have h2 : (N : ℝ) ^ kappa2 ≤ (q.2 : ℝ) := le_trans hs h2'
      have hprod : (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
        mul_le_mul h1 h2' (by positivity) hq1pos.le
      have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
      rw [hcast]
      have hprod_eq : (N : ℝ) ^ (199 / 500 : ℝ) = (N : ℝ) ^ kappa2 * (N : ℝ) ^ sigma2 := by
        rw [show (199 / 500 : ℝ) = kappa2 + sigma2 by norm_num [kappa2, sigma2], Real.rpow_add hNpos]
      exact ⟨h1, h2, le_trans hprod_eq.le hprod⟩
  obtain ⟨hκ1, hκ2, hprod_ge⟩ := hcoord
  -- cube bound
  have hq2sq : ((q.2 : ℝ)) ^ 2 < (N : ℝ) / q.1 :=
    (Real.lt_sqrt hq2pos.le).mp hsqrt
  have hq1sq : (q.1 : ℝ) ^ 2 < (q.2 : ℝ) ^ 2 := by
    have := pow_lt_pow_left₀ hltR hq1pos.le (by norm_num : (2:ℕ) ≠ 0)
    simpa using this
  have hq1cube : (q.1 : ℝ) ^ 3 < (N : ℝ) := by
    have h2 : (q.1 : ℝ) ^ 2 < (N : ℝ) / q.1 := lt_trans hq1sq hq2sq
    have h3 : (q.1 : ℝ) ^ 2 * q.1 < (N : ℝ) := (lt_div_iff₀ hq1pos).mp h2
    have he : (q.1 : ℝ) ^ 2 * q.1 = (q.1 : ℝ) ^ 3 := by ring
    linarith
  -- upper bound on product
  have hprod_lt : ((q.1 * q.2 : ℕ) : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hcast : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast <;> ring
    rw [hcast]
    have h1 : (q.1 : ℝ) * (q.2 : ℝ) < (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) :=
      mul_lt_mul_of_pos_left hsqrt hq1pos
    have h2 : (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1) = Real.sqrt ((N : ℝ) * q.1) := by
      calc (q.1 : ℝ) * Real.sqrt ((N : ℝ) / q.1)
          = Real.sqrt ((q.1 : ℝ) ^ 2) * Real.sqrt ((N : ℝ) / q.1) := by
              rw [Real.sqrt_sq hq1pos.le]
        _ = Real.sqrt ((q.1 : ℝ) ^ 2 * ((N : ℝ) / q.1)) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt ((N : ℝ) * q.1) := by
              congr 1; field_simp
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hcubeR : (q.1 : ℝ) ^ (3 : ℝ) < (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hq1cube
      have hlt3 := (Real.lt_rpow_inv_iff_of_pos (x := (q.1 : ℝ)) (y := (N : ℝ))
        (z := (3 : ℝ)) hq1pos.le hNpos.le (by norm_num)).mpr hcubeR
      have hinv : (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
      rwa [hinv] at hlt3
    have h3 : Real.sqrt ((N : ℝ) * q.1) < Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by
      apply Real.sqrt_lt_sqrt (by positivity)
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hq1_lt) hNpos
    have h4 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [pow_two]
      have e1 : (N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_one]
      rw [e1, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      norm_num
    have h5 : Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [h4, Real.sqrt_sq (by positivity)]
    linarith
  have hprod_le_N : ((q.1 * q.2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hle : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact le_trans hprod_lt.le hle
  have hprod_le_Nnat : q.1 * q.2 ≤ N := by exact_mod_cast hprod_le_N
  exact ⟨hP1, hP2, hc1, hc2, hlt, hsqrt, hκ1, hκ2, hq1cube, hprod_lt, hprod_ge, hprod_le_Nnat⟩

lemma sw349_pair_X_bounds_a7m4 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) {q : ℕ × ℕ}
    (hq : q ∈ switchedPairsAux_a7m4 N i) :
    let X := N / (q.1 * q.2)
    (N : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ∧ (X : ℝ) ≤ (N : ℝ) ∧
      X ≤ N ∧ 1 ≤ X := by
  intro X
  have hN2 : 2 ≤ N := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hprod_lt, -, hprod_le⟩ := sw349_pair_props_a7m4 hN2 hi hq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hprod_pos : 0 < q.1 * q.2 := by
    have hq1 : 0 < q.1 := (sw349_pair_props_a7m4 hN2 hi hq).1.pos
    have hq2 : 0 < q.2 := (sw349_pair_props_a7m4 hN2 hi hq).2.1.pos
    positivity
  -- X equals the floor of the real quotient
  have hXfloor : (X : ℕ) = ⌊(N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_div_eq_div]
  have hXeq : (X : ℝ) = ((⌊(N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
    rw [← hXfloor]
  have hlt_floor := Nat.lt_floor_add_one ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ))
  -- real quotient exceeds N^(1/4)
  have hdivreal : (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ))]
    have h4 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have hle : (N : ℝ) ^ (11 / 12 : ℝ) ≤ (N : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 12 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have hmul := mul_lt_mul_of_pos_left hprod_lt (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ))
    rw [h4] at hmul
    linarith
  have hX1 : (N : ℝ) ^ (1 / 4 : ℝ) < (X : ℝ) + 1 := by
    rw [hXeq]
    exact lt_trans hdivreal hlt_floor
  -- N^(1/3) ≥ 2 N^(1/4)
  have hN12 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hpow : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
      have h2 : (2 : ℝ) ^ (12 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
      have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^12) h2 (by norm_num : (0:ℝ) ≤ 1/12)
      have e : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) = (2 : ℝ) := by
        rw [← Real.rpow_natCast (2:ℝ) 12, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at h
    exact hpow
  have hN13 : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hsplit : (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hN12 (by positivity : (0:ℝ) ≤ (N:ℝ)^(1/4:ℝ))
    linarith
  have hbig : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ))]
    have h2 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have := mul_le_mul_of_nonneg_left hprod_lt.le (by positivity : (0:ℝ) ≤ (N:ℝ)^(1/3:ℝ))
    rwa [h2] at this
  have hXle : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) := by
    have hbound : (N : ℝ) ^ (1 / 3 : ℝ) < (X : ℝ) + 1 := by
      rw [hXeq]; exact lt_of_le_of_lt hbig hlt_floor
    have hN14ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h2 : (1 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 1 ≤ N by omega)
      have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1:ℝ)^4) h2 (by norm_num : (0:ℝ) ≤ 1/4)
      have e : ((1 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (1 : ℝ) := by
        rw [← Real.rpow_natCast (1:ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at h
    linarith
  have hXleN : (X : ℝ) ≤ (N : ℝ) := by
    have : X ≤ N := Nat.div_le_self N (q.1 * q.2)
    exact_mod_cast this
  have hXge1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : ((1 : ℝ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h2 : (1 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast (show 1 ≤ N by omega)
        have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1:ℝ)^4) h2 (by norm_num : (0:ℝ) ≤ 1/4)
        have e : ((1 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (1 : ℝ) := by
          rw [← Real.rpow_natCast (1:ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [e] at h
      simpa using hpow
    have : (1 : ℝ) ≤ (X : ℝ) := le_trans h1 hXle
    exact_mod_cast this
  exact ⟨hXle, hXleN, Nat.div_le_self N _, hXge1⟩

lemma sw349_card_switchedPairs_le_a7m4 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    ((switchedPairsAux_a7m4 N i).card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsub : switchedPairsAux_a7m4 N i ⊆
      (Finset.range (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1)) ×ˢ
        (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)) := by
    intro q hq
    obtain ⟨-, -, -, -, hlt, hsqrt, -, -, hcube, -, -, -⟩ := sw349_pair_props_a7m4 hN2 hi hq
    have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (sw349_pair_props_a7m4 hN2 hi hq).1.pos
    have hq1_lt : (q.1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hcubeR : (q.1 : ℝ) ^ (3 : ℝ) < (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hcube
      have hlt3 := (Real.lt_rpow_inv_iff_of_pos (x := (q.1 : ℝ)) (y := (N : ℝ))
        (z := (3 : ℝ)) hq1pos.le hNpos.le (by norm_num)).mpr hcubeR
      have hinv : (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
      rwa [hinv] at hlt3
    have hq1lt : q.1 < ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq1_lt.le)) (Nat.lt_floor_add_one _)
    have hq2_lt : (q.2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv : (N : ℝ) / (q.1 : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hq1pos]
        have hq1ge : (1 : ℝ) ≤ (q.1 : ℝ) := by
          exact_mod_cast (sw349_pair_props_a7m4 hN2 hi hq).1.one_lt.le
        nlinarith
      have hs := Real.sqrt_le_sqrt hdiv
      have hsqN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      exact lt_of_lt_of_le hsqrt (by rwa [hsqN] at hs)
    have hq2lt : q.2 < ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 := by
      exact lt_of_le_of_lt (Nat.le_floor (by exact_mod_cast hq2_lt.le)) (Nat.lt_floor_add_one _)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq1lt, Finset.mem_range.mpr hq2lt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have h1 : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have h2 : ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    push_cast
    linarith
  have hmul : ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
      ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
      4 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
    calc _ ≤ (2 * (N : ℝ) ^ (1 / 3 : ℝ)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hcardR : ((switchedPairsAux_a7m4 N i).card : ℝ) ≤
      ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [hpow] at hmul
  exact le_trans hcardR hmul

/-! ### Elementary summatory bounds -/

lemma sw349_log_ne_zero_a7m4 {N : ℕ} (hN : 2 ≤ N) :
    (Real.log (N : ℝ) : ℂ) ≠ 0 := by
  have h : Real.log (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  exact_mod_cast h

lemma sw349_prime_recip_le_a7m4 (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  refine le_trans ?_ h
  have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆ Finset.Icc 1 N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.one_lt.le, Nat.lt_succ_iff.mp hp.1⟩
  have h1 : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro p _
    rw [one_div]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma sw349_totient_restricted_a7m4 :
    ∃ C : ℝ, 0 < C ∧ ∀ D r : ℕ, 1 ≤ r →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d), (1 : ℝ) / (d.totient : ℝ)) ≤
        C * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by
  obtain ⟨C0, hC0, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨C0, hC0, fun D r hr => ?_⟩
  calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d), (1 : ℝ) / (d.totient : ℝ))
      ≤ (1 / (r.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m.totient : ℝ) :=
        LeanLab.PNTPort.BV.sum_dvd_inv_totient_le hr D
    _ ≤ (1 / (r.totient : ℝ)) * (C0 * (1 + Real.log (D : ℝ))) := by
        apply mul_le_mul_of_nonneg_left (hsum D) (by positivity)
    _ = C0 * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by ring

lemma sw349_sum_range_prime_eq_a7m4 (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ (Finset.range (X + 1)).filter Nat.Prime, f n) =
      ∑ n ∈ Finset.Icc 2 X, if n.Prime then f n else 0 := by
  have hset : (Finset.range (X + 1)).filter Nat.Prime =
      (Finset.Icc 2 X).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    · rintro ⟨⟨h2, hle⟩, hp⟩; exact ⟨by omega, hp⟩
  calc (∑ n ∈ (Finset.range (X + 1)).filter Nat.Prime, f n)
      = ∑ n ∈ (Finset.Icc 2 X).filter Nat.Prime, f n := by rw [hset]
    _ = ∑ n ∈ Finset.Icc 2 X, if n.Prime then f n else 0 := by
        rw [Finset.sum_filter]

lemma sw349_tele_a7m4 {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Ico 2 N,
        ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1))) =
      1 / Real.log 2 - 1 / Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top (a := 2) (b := N) hN, ih]
      push_cast <;> ring

lemma sw349_theta_abel_identity_a7m4 (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N, a n) =
      (∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ) +
      ∑ n ∈ Finset.Ico 2 N,
        (∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
          (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
      have hlog2 : (Real.log ((2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
        have : Real.log ((2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        exact_mod_cast this
      simp only [Finset.Icc_self, Finset.Ico_self, Finset.sum_singleton, Finset.sum_empty,
        add_zero]
      field_simp
  | succ N hN ih =>
      have hp : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast <;> ring
      have hlogN : (Real.log (N : ℝ) : ℂ) ≠ 0 := sw349_log_ne_zero_a7m4 hN
      have hlogN1 : (Real.log ((N : ℝ) + 1) : ℂ) ≠ 0 := by
        have h : Real.log ((N : ℝ) + 1) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < N + 1 by omega)))
        exact_mod_cast h
      have hT : (∑ n ∈ Finset.Icc 2 (N + 1), a n * (Real.log n : ℂ)) =
          (∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) +
            a (N + 1) * (Real.log ((N : ℝ) + 1) : ℂ) := by
        rw [Finset.sum_Icc_succ_top (a := 2) (b := N) (by omega), hp]
      have hS : (∑ n ∈ Finset.Icc 2 (N + 1), a n) =
          (∑ n ∈ Finset.Icc 2 N, a n) + a (N + 1) := by
        rw [Finset.sum_Icc_succ_top (a := 2) (b := N) (by omega)]
      rw [hT, hS, Finset.sum_Ico_succ_top (a := 2) (b := N) hN, ih]
      field_simp [hlogN, hlogN1]
      push_cast <;> ring

lemma sw349_abel_bound_a7m4 (a : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : ∀ n ∈ Finset.Icc 2 N, ‖∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc 2 N, a n‖ ≤ M / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hdiff : ∀ n ∈ Finset.Ico 2 N,
      0 ≤ (1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hle : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hl hle
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : ∀ n ∈ Finset.Ico 2 N,
      ‖(1 : ℂ) / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ)‖ =
        (1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hl : Real.log n ≠ 0 := ne_of_gt (Real.log_pos (by linarith : (1 : ℝ) < n))
    have hl1 : Real.log ((n : ℝ) + 1) ≠ 0 :=
      ne_of_gt (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ) + 1))
    have hcast : (1 : ℂ) / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ) =
        Complex.ofReal ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff n hn)]
  rw [sw349_theta_abel_identity_a7m4 a hN]
  have hterm : ∀ n ∈ Finset.Ico 2 N,
      ‖(∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
        (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖ ≤
      M * ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    intro n hn
    rw [norm_mul, hcoef n hn]
    have hn' : n ∈ Finset.Icc 2 N := by
      rw [Finset.mem_Ico] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.le⟩
    exact mul_le_mul_of_nonneg_right (hM n hn') (hdiff n hn)
  calc ‖(∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ) +
        ∑ n ∈ Finset.Ico 2 N, (∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
          (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖
      ≤ ‖(∑ n ∈ Finset.Icc 2 N, a n * (Real.log n : ℂ)) / (Real.log N : ℂ)‖ +
          ∑ n ∈ Finset.Ico 2 N, ‖(∑ k ∈ Finset.Icc 2 n, a k * (Real.log k : ℂ)) *
            (1 / (Real.log n : ℂ) - 1 / (Real.log ((n : ℝ) + 1) : ℂ))‖ := by
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ M / Real.log N + ∑ n ∈ Finset.Ico 2 N,
          M * ((1 : ℝ) / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
        refine add_le_add ?_ (Finset.sum_le_sum hterm)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN]
        exact div_le_div_of_nonneg_right (hM N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)) hlogN.le
    _ = M / Real.log 2 := by
        rw [← Finset.mul_sum, sw349_tele_a7m4 hN]
        field_simp <;> ring

lemma sw349_theta_psi_diff_a7m4 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
      LeanLab.PNTPort.BV.psiChi x χ‖ ≤ 2 * Real.sqrt x * Real.log x := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hpsi : LeanLab.PNTPort.BV.psiChi x χ =
      ∑ n ∈ Finset.Icc 2 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) := by
    unfold LeanLab.PNTPort.BV.psiChi
    have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    symm
    refine Finset.sum_subset hsub (fun n hn hn2 => ?_)
    simp only [Finset.mem_Icc] at hn hn2
    have hn1 : n = 1 := by omega
    subst hn1
    simp
  rw [hpsi, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ Finset.Icc 2 N,
        ((if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d))‖
      ≤ ∑ n ∈ Finset.Icc 2 N, ‖(if n.Prime then χ (n : ZMod d) * (Real.log n : ℂ) else 0) -
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 N,
        (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hp : n.Prime
        · rw [if_pos hp, if_neg (not_not.mpr hp)]
          have hΛ : ArithmeticFunction.vonMangoldt n = Real.log n :=
            ArithmeticFunction.vonMangoldt_apply_prime hp
          rw [hΛ, mul_comm (Real.log n : ℂ) (χ (n : ZMod d)), sub_self, norm_zero]
        · rw [if_neg hp, if_pos hp, zero_sub, norm_neg]
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n :=
            ArithmeticFunction.vonMangoldt_nonneg
          have hχ : ‖χ (n : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod d)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
          calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod d)‖
              ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                mul_le_mul_of_nonneg_left hχ hΛ0
            _ = ArithmeticFunction.vonMangoldt n := mul_one _
    _ ≤ ∑ n ∈ Finset.Ioc 0 N with ¬ n.Prime, ArithmeticFunction.vonMangoldt n := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
        · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime x]
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le (by linarith)

lemma sw349_exp_decay_self_a7m4 {c : ℝ} (hc : 0 < c) {X n : ℝ}
    (hX : 2 ≤ X) (hn2 : 2 ≤ n) (hnX : n ≤ X) (hu : c ^ 2 ≤ Real.log X) :
    n * Real.exp (-c * Real.sqrt (Real.log n)) ≤
      X * Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
  have hn0 : 0 < n := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog_le : Real.log n ≤ Real.log X := Real.log_le_log hn0 hnX
  have hsqn : 0 ≤ Real.sqrt (Real.log n) := Real.sqrt_nonneg _
  have hsqX : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hmain : Real.log n - c * Real.sqrt (Real.log n) ≤
      Real.log X - (c / 2) * Real.sqrt (Real.log X) := by
    rcases le_or_gt (Real.log n) (Real.log X / 2) with hle | hgt
    · have hc_le : c ≤ Real.sqrt (Real.log X) := (Real.le_sqrt hc.le (by positivity)).mpr hu
      have h1 : Real.log n - c * Real.sqrt (Real.log n) ≤ Real.log n := by
        nlinarith [mul_nonneg hc.le hsqn]
      have h2 : (c / 2) * Real.sqrt (Real.log X) ≤ Real.log X / 2 := by
        have h3 : c * Real.sqrt (Real.log X) ≤ Real.log X := by
          calc c * Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log X) * Real.sqrt (Real.log X) :=
                mul_le_mul_of_nonneg_right hc_le hsqX
            _ = Real.log X := by rw [← pow_two, Real.sq_sqrt hlogX0]
        linarith
      linarith
    · have hsqrt_le : Real.sqrt (Real.log X / 2) ≤ Real.sqrt (Real.log n) :=
        Real.sqrt_le_sqrt hgt.le
      have h1 : Real.log n - c * Real.sqrt (Real.log n) ≤
          Real.log X - c * Real.sqrt (Real.log X / 2) := by
        have := mul_le_mul_of_nonneg_left hsqrt_le hc.le
        linarith
      have h2 : (c / 2) * Real.sqrt (Real.log X) ≤ c * Real.sqrt (Real.log X / 2) := by
        have hhalf : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log X / 2) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (Real.log X) / 2)]
          apply Real.sqrt_le_sqrt
          have hsX : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X := by
            rw [← pow_two, Real.sq_sqrt hlogX0]
          nlinarith
        calc (c / 2) * Real.sqrt (Real.log X) = c * (Real.sqrt (Real.log X) / 2) := by ring
          _ ≤ c * Real.sqrt (Real.log X / 2) :=
              mul_le_mul_of_nonneg_left hhalf hc.le
      linarith
  have hn_exp : n = Real.exp (Real.log n) := (Real.exp_log hn0).symm
  have hX_exp : X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
  rw [hn_exp, hX_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmain' : Real.log n + -(c * Real.sqrt (Real.log n)) ≤
      Real.log X + -((c / 2) * Real.sqrt (Real.log X)) := by linarith [hmain]
  simpa [Real.log_exp] using hmain'

lemma sw349_numeric_aux_a7m4 {c : ℝ} (hc : 0 < c) :
    ∃ U0 : ℝ, 0 ≤ U0 ∧ c ^ 2 ≤ U0 ∧ ∀ u : ℝ, U0 ≤ u → 0 ≤ u →
      (u ^ (9 / 10 : ℝ) ≤ u - (c / 2) * Real.sqrt u) ∧
      ((c / 2) * Real.sqrt u ≤ u / 4) ∧
      (2 * Real.sqrt (Real.exp u) * u ≤ Real.exp u * Real.exp (-(c / 2) * Real.sqrt u)) := by
  set B1 : ℝ := (2 : ℝ) ^ (10 : ℕ) with hB1
  set B2 : ℝ := max (c ^ 2) (max ((2 * c) ^ 2) 112) with hB2
  set U0 : ℝ := max B1 B2 with hU0
  have hB1pos : (0 : ℝ) ≤ B1 := by rw [hB1]; positivity
  have hB2ge1 : (1 : ℝ) ≤ 112 := by norm_num
  have hB2pos : (0 : ℝ) ≤ B2 := by
    rw [hB2]
    exact le_trans (le_trans (by norm_num : (0:ℝ) ≤ 112) (le_max_right ((2*c)^2) 112))
      (le_max_right (c^2) (max ((2*c)^2) 112))
  refine ⟨U0, le_trans hB1pos (le_max_left _ _), ?_, ?_⟩
  · rw [hU0, hB2]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · intro u hu hu0
    have hB1le : B1 ≤ u := le_trans (le_max_left B1 B2) hu
    have hB2le : B2 ≤ u := le_trans (le_max_right B1 B2) hu
    rw [hB2] at hB2le
    have hu2 : (2 : ℝ) ^ (10 : ℕ) ≤ u := by rwa [hB1] at hB1le
    have huc : c ^ 2 ≤ u := le_trans (le_max_left (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le
    have hu2c : (2 * c) ^ 2 ≤ u :=
      le_trans (le_max_left ((2 * c) ^ 2) 112)
        (le_trans (le_max_right (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le)
    have hu112 : (112 : ℝ) ≤ u :=
      le_trans (le_max_right ((2 * c) ^ 2) 112)
        (le_trans (le_max_right (c ^ 2) (max ((2 * c) ^ 2) 112)) hB2le)
    have hsqrt_ge_c : c ≤ Real.sqrt u := (Real.le_sqrt hc.le (by positivity)).mpr huc
    have hsqrt_ge_2c : 2 * c ≤ Real.sqrt u :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hu2c
    have hsq : Real.sqrt u * Real.sqrt u = u := by
      rw [← pow_two, Real.sq_sqrt hu0]
    have h10 : (2 : ℝ) ≤ u ^ (1 / 10 : ℝ) := by
      have hpow : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ u ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hu2 (by norm_num)
      have e : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (2 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [e] at hpow
    have hpow1 : u ^ (9 / 10 : ℝ) ≤ u / 2 := by
      have hmul : u ^ (9 / 10 : ℝ) * u ^ (1 / 10 : ℝ) = u := by
        rw [← Real.rpow_add (by linarith), show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
          Real.rpow_one]
      have hpos : 0 < u ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hle : 2 * u ^ (9 / 10 : ℝ) ≤ u ^ (9 / 10 : ℝ) * u ^ (1 / 10 : ℝ) := by
        rw [hmul]
        nlinarith
      linarith
    have hpart1 : u ^ (9 / 10 : ℝ) ≤ u - (c / 2) * Real.sqrt u := by
      have h2 : (c / 2) * Real.sqrt u ≤ u / 2 := by
        have h3 : c * Real.sqrt u ≤ u := by
          calc c * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u :=
                mul_le_mul_of_nonneg_right hsqrt_ge_c (Real.sqrt_nonneg u)
            _ = u := hsq
        linarith
      linarith
    have hpart2 : (c / 2) * Real.sqrt u ≤ u / 4 := by
      have h3 : c * Real.sqrt u ≤ u / 2 := by
        have h := mul_le_mul_of_nonneg_right hsqrt_ge_2c (Real.sqrt_nonneg u)
        rw [hsq] at h
        nlinarith [Real.sqrt_nonneg u]
      linarith
    have hpart3 : 2 * Real.sqrt (Real.exp u) * u ≤
        Real.exp u * Real.exp (-(c / 2) * Real.sqrt u) := by
      rw [← Real.exp_half u, ← Real.exp_add]
      have hsplit : u + -(c / 2) * Real.sqrt u =
          u / 2 + (u / 2 - (c / 2) * Real.sqrt u) := by ring
      have hge : u / 4 ≤ u / 2 - (c / 2) * Real.sqrt u := by linarith
      have hexp1 : Real.exp (u / 4) ≤ Real.exp (u / 2 - (c / 2) * Real.sqrt u) :=
        Real.exp_le_exp.mpr hge
      have h2u : 2 * u ≤ Real.exp (u / 4) := by
        have h1 : u / 8 + 1 ≤ Real.exp (u / 8) := Real.add_one_le_exp (u / 8)
        have h1pos : 0 ≤ u / 8 + 1 := by positivity
        have h1' : 1 + u / 8 ≤ Real.exp (u / 8) := by linarith
        have hsqexp : (1 + u / 8) ^ 2 ≤ (Real.exp (u / 8)) ^ 2 := by
          have h1pos' : 0 ≤ 1 + u / 8 := by positivity
          exact pow_le_pow_left₀ h1pos' h1' 2
        have hexp : (Real.exp (u / 8)) ^ 2 = Real.exp (u / 4) := by
          rw [pow_two, ← Real.exp_add]
          congr 1; ring
        have hquad : 2 * u ≤ (1 + u / 8) ^ 2 := by
          have hmul : 0 ≤ u * (u - 112) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
      calc 2 * Real.exp (u / 2) * u = Real.exp (u / 2) * (2 * u) := by ring
        _ ≤ Real.exp (u / 2) * Real.exp (u / 4) :=
              mul_le_mul_of_nonneg_left h2u (Real.exp_pos _).le
        _ ≤ Real.exp (u / 2) * Real.exp (u / 2 - (c / 2) * Real.sqrt u) :=
              mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
        _ = Real.exp (u / 2 + (u / 2 - (c / 2) * Real.sqrt u)) := by rw [Real.exp_add]
        _ = Real.exp (u + -(c / 2) * Real.sqrt u) := by rw [hsplit]
    exact ⟨hpart1, hpart2, hpart3⟩

lemma sw349_piChi_le_a7m4 :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N0 : ℝ, ∀ X : ℝ, N0 ≤ X → ∀ d : ℕ, 1 ≤ d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → (d : ℝ) ≤ Real.log X ^ (9 : ℝ) →
        ‖∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, χ (n : ZMod d)‖ ≤
          K * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨c₁, K₁, hc₁, hbound⟩ :=
    LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound (10 : ℝ) (by norm_num)
  obtain ⟨U0, hU0, hUc, hnum⟩ := sw349_numeric_aux_a7m4 hc₁
  set U := max U0 112 with hUdef
  have hU : 0 ≤ U := le_trans hU0 (le_max_left _ _)
  have hUc : c₁ ^ 2 ≤ U := le_trans hUc (le_max_left _ _)
  have hU112 : (112 : ℝ) ≤ U := le_max_right U0 112
  refine ⟨c₁ / 2, by positivity, (max K₁ 0 + 8) / Real.log 2, Real.exp U, ?_⟩
  intro X hX0 d hd χ hχ hdle
  have hX2 : 2 ≤ X := by
    have h1 : U + 1 ≤ Real.exp U := Real.add_one_le_exp U
    have hU1 : (1 : ℝ) ≤ U := by linarith
    linarith
  have hXpos : 0 < X := by linarith
  have hlogX : U ≤ Real.log X := by
    rw [← Real.log_exp U]
    exact Real.log_le_log (Real.exp_pos U) hX0
  have hu0 : 0 ≤ Real.log X := by linarith
  have hd2 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have hd0 : d = 1 := by omega
      subst hd0
      haveI : NeZero (1 : ℕ) := ⟨by norm_num⟩
      have hcond1 : χ.conductor = 1 := Nat.dvd_one.mp χ.conductor_dvd_level
      exact (hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 hcond1)).elim
    · exact h
  haveI : NeZero d := ⟨by omega⟩
  set N := ⌊X⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor hX2
  have hpsi_six : ∀ t : ℝ, 0 ≤ t → Chebyshev.psi t ≤ 6 * t := by
    intro t ht
    have h := Chebyshev.psi_le_const_mul_self ht
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    nlinarith
  have hnumX := hnum (Real.log X) (le_trans (le_max_left U0 112) hlogX) hu0
  obtain ⟨hnum1, hnum2, hnum3⟩ := hnumX
  have hMbound : ∀ n ∈ Finset.Icc 2 N,
      ‖∑ k ∈ Finset.Icc 2 n,
        (if k.Prime then (χ (k : ZMod d) : ℂ) else 0) * (Real.log k : ℂ)‖ ≤
        (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
    intro n hn
    have hn2N : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2N
    have hnX : (n : ℝ) ≤ X := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact this.trans (Nat.floor_le hXpos.le)
    have heq : (∑ k ∈ Finset.Icc 2 n,
        (if k.Prime then (χ (k : ZMod d) : ℂ) else 0) * (Real.log k : ℂ)) =
        ∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    rw [heq]
    have hbase : 0 ≤ X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by positivity
    have hmulc : (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) =
        (max K₁ 0 + 8) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by ring
    rw [hmulc]
    by_cases hSW : (d : ℝ) ≤ Real.log (n : ℝ) ^ (10 : ℝ)
    · have hdiff := sw349_theta_psi_diff_a7m4 χ hnR2
      rw [Nat.floor_natCast] at hdiff
      have hpsi_bound := hbound (n : ℝ) hnR2 d χ hχ hSW
      have hdecay := sw349_exp_decay_self_a7m4 hc₁ hX2 hnR2 hnX
        (le_trans hUc hlogX)
      have hpsi' : ‖LeanLab.PNTPort.BV.psiChi (n : ℝ) χ‖ ≤
          max K₁ 0 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        have h1 : K₁ * (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) ≤
            max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := by
          have hpos : 0 ≤ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          have h := mul_le_mul_of_nonneg_right (le_max_left K₁ 0) hpos
          calc K₁ * (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))
              = K₁ * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := by ring
            _ ≤ max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) := h
        have h2 : max K₁ 0 * ((n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ)))) ≤
            max K₁ 0 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdecay (le_max_right K₁ 0)
        exact le_trans (le_trans hpsi_bound h1) h2
      have hdiff' : ‖(∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0) -
            LeanLab.PNTPort.BV.psiChi (n : ℝ) χ‖ ≤
          X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hnX
        have hlog_le : Real.log (n : ℝ) ≤ Real.log X :=
          Real.log_le_log (by positivity) hnX
        have hmul1 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
            2 * Real.sqrt X * Real.log X := by
          have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith : (1:ℝ) ≤ n)
          have hsqrt0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
          nlinarith
        have hXeq : X = Real.exp (Real.log X) := (Real.exp_log hXpos).symm
        have hmain : 2 * Real.sqrt X * Real.log X ≤
            X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
          rwa [← hXeq] at hnum3
        exact le_trans (le_trans hdiff hmul1) hmain
      have htheta' : ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖ ≤
          (max K₁ 0 + 1) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
        set T := ∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0
        set P := LeanLab.PNTPort.BV.psiChi (n : ℝ) χ
        have htri : ‖T‖ ≤ ‖T - P‖ + ‖P‖ := by
          have h := norm_add_le (T - P) P
          simpa [sub_add_cancel] using h
        have hdiff'' : ‖T - P‖ ≤ 1 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
          simpa using hdiff'
        have hpsi'' : ‖P‖ ≤ max K₁ 0 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
          simpa [mul_assoc] using hpsi'
        calc ‖T‖ ≤ ‖T - P‖ + ‖P‖ := htri
          _ ≤ 1 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) +
                max K₁ 0 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) :=
              add_le_add hdiff'' hpsi''
          _ = (max K₁ 0 + 1) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by ring
      have hle8 : (max K₁ 0 + 1) ≤ (max K₁ 0 + 8) := by linarith
      have := mul_le_mul_of_nonneg_right hle8 hbase
      linarith
    · -- trivial bound
      have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith : (1:ℝ) < n)
      have hltpow : (Real.log (n : ℝ)) ^ (10 : ℝ) < (d : ℝ) := not_le.mp hSW
      have hdnonneg : (0 : ℝ) ≤ d := by positivity
      have hrpow : Real.log (n : ℝ) < (d : ℝ) ^ (1 / 10 : ℝ) := by
        have h1 : ((Real.log (n : ℝ)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) <
            (d : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hltpow (by norm_num)
        have e : ((Real.log (n : ℝ)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) = Real.log (n : ℝ) := by
          rw [← Real.rpow_mul hlogpos.le]
          norm_num
        rwa [e] at h1
      have hd_le : (d : ℝ) ^ (1 / 10 : ℝ) ≤ (Real.log X) ^ (9 / 10 : ℝ) := by
        have h1 : (d : ℝ) ^ (1 / 10 : ℝ) ≤ (Real.log X ^ (9 : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hdnonneg hdle (by norm_num)
        have e : (Real.log X ^ (9 : ℝ)) ^ (1 / 10 : ℝ) = (Real.log X) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_mul hu0]
          norm_num
        rwa [e] at h1
      have hn_lt : (n : ℝ) ≤ Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) := by
        have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by positivity)).symm
        rw [hn_exp]
        apply Real.exp_le_exp.mpr
        exact le_trans hrpow.le hd_le
      have hexp_le : Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤
          X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
        calc Real.exp ((Real.log X) ^ (9 / 10 : ℝ))
            ≤ Real.exp (Real.log X - (c₁ / 2) * Real.sqrt (Real.log X)) :=
              Real.exp_le_exp.mpr hnum1
          _ = Real.exp (Real.log X) * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by rw [Real.exp_log hXpos]
      have hpsi6 := hpsi_six (n : ℝ) (by positivity)
      have htheta_le : ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖ ≤
          Chebyshev.theta (n : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hsub : (Finset.Icc 2 n) = Finset.Icc 2 n := rfl
        calc ∑ k ∈ Finset.Icc 2 n,
            ‖if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖
            ≤ ∑ k ∈ Finset.Icc 2 n,
              if k.Prime then Real.log (k : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro k _
              by_cases hk : k.Prime
              · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
                simp only [hk, if_true]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (Real.log_nonneg hk1)]
                exact mul_le_of_le_one_left (Real.log_nonneg hk1)
                  (DirichletCharacter.norm_le_one χ (k : ZMod d))
              · simp only [hk, if_false, norm_zero, le_refl]
          _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊(n : ℝ)⌋₊ with k.Prime, Real.log (k : ℝ) := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                simp only [Finset.mem_filter, Finset.mem_Ioc]
                have : k ≤ ⌊(n : ℝ)⌋₊ := by simpa [Nat.floor_natCast] using hk.1.2
                exact ⟨⟨by omega, this⟩, hk.2⟩
              · intro _ _ _; positivity
          _ = Chebyshev.theta (n : ℝ) := by
              simp [Chebyshev.theta, Nat.floor_natCast]
      have hpsi6' : Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := hpsi6
      have hθψ : Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
        Chebyshev.theta_le_psi (n : ℝ)
      calc ‖∑ k ∈ Finset.Icc 2 n,
          if k.Prime then χ (k : ZMod d) * (Real.log k : ℂ) else 0‖
          ≤ Chebyshev.theta (n : ℝ) := htheta_le
        _ ≤ Chebyshev.psi (n : ℝ) := hθψ
        _ ≤ 6 * (n : ℝ) := hpsi6'
        _ ≤ 6 * Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) := by gcongr
        _ ≤ 6 * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by gcongr
        _ ≤ (max K₁ 0 + 8) * (X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X))) := by
            have hle8 : (6 : ℝ) ≤ max K₁ 0 + 8 := by
              have := le_max_right K₁ 0; linarith
            exact mul_le_mul_of_nonneg_right hle8 hbase
  -- Abel bound for piChi
  have hpi := sw349_abel_bound_a7m4
    (fun n : ℕ => (if n.Prime then χ (n : ZMod d) else 0))
    hN2 (M := (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)))
    (fun n hn => hMbound n hn)
  have hpi_eq : (∑ n ∈ Finset.Icc 2 N,
      (if n.Prime then χ (n : ZMod d) else 0)) =
      ∑ n ∈ (Finset.range (N + 1)).filter Nat.Prime, χ (n : ZMod d) := by
    rw [sw349_sum_range_prime_eq_a7m4 N (fun n => χ (n : ZMod d))]
  rw [hpi_eq] at hpi
  have hN_eq : N = ⌊X⌋₊ := rfl
  rw [hN_eq] at hpi
  calc ‖∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, χ (n : ZMod d)‖
      ≤ (max K₁ 0 + 8) * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) /
          Real.log 2 := hpi
    _ = (max K₁ 0 + 8) / Real.log 2 * X * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log X)) := by ring


/-! ### Character orthogonality and the per-pair count decomposition -/

lemma sw349_filter_prime_mul_eq_a7m4 {N m : ℕ} (hm : 0 < m) :
    (Finset.range (N + 1)).filter (fun k => k.Prime ∧ m * k ≤ N) =
      (Finset.range (N / m + 1)).filter Nat.Prime := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hklt, hp, hle⟩
    refine ⟨?_, hp⟩
    have hk : k ≤ N / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hle)
    omega
  · rintro ⟨hklt, hp⟩
    have hk : k ≤ N / m := by omega
    have hle : k * m ≤ N := (Nat.le_div_iff_mul_le hm).mp hk
    have hmul : m * k ≤ N := by simpa [mul_comm] using hle
    have hk_le_N : k ≤ N := by
      have h1 : k ≤ m * k := Nat.le_mul_of_pos_left k hm
      omega
    exact ⟨by omega, hp, hmul⟩

lemma sw349_dvd_sub_iff_zmod_a7m4 {N n d : ℕ} (hnd : n ≤ N) :
    d ∣ N - n ↔ (n : ZMod d) = (N : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hnd]

lemma sw349_indicator_char_a7m4 {N n d : ℕ} [NeZero d] (hnd : n ≤ N)
    (hcop : Nat.Coprime d N) :
    (if d ∣ N - n then (1 : ℂ) else 0) =
      (1 / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) * χ (n : ZMod d) := by
  have hNunit : IsUnit (N : ZMod d) :=
    (ZMod.isUnit_iff_coprime N d).2 hcop.symm
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d) hNunit (n : ZMod d)
  have hφ0 : (d.totient : ℂ) ≠ 0 := by
    have : d.totient ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
    exact_mod_cast this
  by_cases h : d ∣ N - n
  · rw [if_pos h]
    have hEq : (N : ZMod d) = (n : ZMod d) :=
      ((sw349_dvd_sub_iff_zmod_a7m4 hnd).mp h).symm
    rw [horth, if_pos hEq, one_div]
    field_simp
  · rw [if_neg h, horth]
    have hne : (N : ZMod d) ≠ (n : ZMod d) := by
      intro he
      exact h ((sw349_dvd_sub_iff_zmod_a7m4 hnd).mpr he.symm)
    rw [if_neg hne, mul_zero]

lemma sw349_card_filter_complex_a7m4 {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ((s.filter p).card : ℂ) = ∑ x ∈ s, (if p x then (1 : ℂ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma sw349_principal_char_apply_a7m4 {d : ℕ} [NeZero d] (x : ZMod d) :
    (1 : DirichletCharacter ℂ d) x = if IsUnit x then (1 : ℂ) else 0 := by
  by_cases hx : IsUnit x
  · rw [if_pos hx, MulChar.one_apply hx]
  · rw [if_neg hx, MulChar.map_nonunit _ hx]

lemma sw349_perq_identity_a7m4 {N d : ℕ} [NeZero d] (q : ℕ × ℕ)
    (hq : 0 < q.1 * q.2) (hcop : Nat.Coprime d N) :
    (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℂ) -
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℂ) /
        (d.totient : ℂ) =
    (1 / (d.totient : ℂ)) *
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
          χ ((N : ZMod d)⁻¹) *
            (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) -
        ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ)) := by
  set m0 : ℕ := q.1 * q.2 with hm0def
  set T : Finset ℕ := (Finset.range (N / m0 + 1)).filter Nat.Prime with hTdef
  have hm0pos : 0 < m0 := by rw [hm0def]; exact hq
  have hAeq : (Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m) =
      T.filter (fun m => d ∣ N - m0 * m) := by
    ext m
    simp only [T, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp, hle, hd⟩
      have hle' : m * m0 ≤ N := by simpa [mul_comm] using hle
      have hmle : m ≤ N / m0 := (Nat.le_div_iff_mul_le hm0pos).mpr hle'
      exact ⟨⟨by omega, hp⟩, hd⟩
    · rintro ⟨⟨hlt, hp⟩, hd⟩
      have hmle : m ≤ N / m0 := by omega
      have hle' : m * m0 ≤ N := (Nat.le_div_iff_mul_le hm0pos).mp hmle
      have hle : m0 * m ≤ N := by simpa [mul_comm] using hle'
      have hmN : m ≤ N := by
        have h1 : m ≤ m0 * m := Nat.le_mul_of_pos_left m hm0pos
        omega
      exact ⟨by omega, hp, hle, hd⟩
  have hmlt_le : ∀ m ∈ T, m0 * m ≤ N := by
    intro m hm
    simp only [T, Finset.mem_filter, Finset.mem_range] at hm
    have hmle : m ≤ N / m0 := by omega
    have hle' : m * m0 ≤ N := (Nat.le_div_iff_mul_le hm0pos).mp hmle
    simpa [mul_comm] using hle'
  have hAcomplex : (((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m)).card : ℂ) =
      ∑ m ∈ T, (if d ∣ N - m0 * m then (1 : ℂ) else 0) := by
    rw [hAeq]
    exact sw349_card_filter_complex_a7m4 T (fun m => d ∣ N - m0 * m)
  have hstep : (((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ m0 * m ≤ N ∧ d ∣ N - m0 * m)).card : ℂ) =
      (1 / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [hAcomplex]
    calc ∑ m ∈ T, (if d ∣ N - m0 * m then (1 : ℂ) else 0)
        = ∑ m ∈ T, (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          apply Finset.sum_congr rfl
          intro m hm
          exact sw349_indicator_char_a7m4 (hmlt_le m hm) hcop
      _ = (1 / (d.totient : ℂ)) *
            ∑ m ∈ T, ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          rw [Finset.mul_sum]
      _ = (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, ∑ m ∈ T, χ ((N : ZMod d)⁻¹) *
              χ (((m0 * m : ℕ)) : ZMod d) := by
          rw [Finset.sum_comm]
      _ = (1 / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
          congr 1
          apply Finset.sum_congr rfl
          intro χ _
          rw [Finset.mul_sum]
  have hsplit : (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ T,
        χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d)) =
      (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
          (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) +
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
          ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
  have hNunit : IsUnit (N : ZMod d) :=
    (ZMod.isUnit_iff_coprime N d).2 hcop.symm
  have hNinvt : IsUnit ((N : ZMod d)⁻¹) := by
    obtain ⟨u, hu⟩ := hNunit
    refine ⟨u⁻¹, ?_⟩
    rw [← hu]
    simp
  have honeN : (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) = 1 := by
    rw [sw349_principal_char_apply_a7m4, if_pos hNinvt]
  have hprin : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
      (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) =
      ((T.filter (fun m => Nat.Coprime (m0 * m) d)).card : ℂ) := by
    have hcg : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
        (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) =
        ∑ m ∈ T, (if Nat.Coprime (m0 * m) d then (1 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [honeN, one_mul, sw349_principal_char_apply_a7m4]
      by_cases hc : IsUnit (((m0 * m : ℕ)) : ZMod d)
      · have hc' : Nat.Coprime (m0 * m) d := (ZMod.isUnit_iff_coprime (m0 * m) d).mp hc
        rw [if_pos hc, if_pos hc']
      · have hc' : ¬ Nat.Coprime (m0 * m) d := fun h => hc ((ZMod.isUnit_iff_coprime (m0 * m) d).mpr h)
        rw [if_neg hc, if_neg hc']
    rw [hcg]
    exact (sw349_card_filter_complex_a7m4 T (fun m => Nat.Coprime (m0 * m) d)).symm
  have hcardT : ((T.card : ℂ)) =
      ((T.filter (fun m => Nat.Coprime (m0 * m) d)).card : ℂ) +
      ((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun m => Nat.Coprime (m0 * m) d)
    exact_mod_cast h.symm
  have hbad : (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
      (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) =
      -((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) := by
    rw [hprin, hcardT]
    ring
  -- assemble
  have hTdef2 : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime) = T := by
    rw [hTdef, hm0def]
  have hbad2 : (T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)) =
      ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
        (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) := by
    rw [hTdef, hm0def]
  have hsumχ : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
      χ ((N : ZMod d)⁻¹) *
        (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          χ (((q.1 * q.2 * m : ℕ)) : ZMod d))) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
        ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [hTdef2, Finset.mul_sum]
  have hsplit_f : (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
        ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) =
      (∑ m ∈ T, (1 : DirichletCharacter ℂ d) ((N : ZMod d)⁻¹) *
          (1 : DirichletCharacter ℂ d) (((m0 * m : ℕ)) : ZMod d)) +
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
            (1 : DirichletCharacter ℂ d)),
          χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d))
      (Finset.mem_univ (1 : DirichletCharacter ℂ d))]
    congr 1
    rw [Finset.mul_sum]
  have hsumχT : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        ∑ m ∈ T, χ ((N : ZMod d)⁻¹) * χ (((m0 * m : ℕ)) : ZMod d)) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.mul_sum]
  have hsumχ' : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) * ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
        (1 : DirichletCharacter ℂ d)),
        χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            χ (((q.1 * q.2 * m : ℕ)) : ZMod d) :=
    hsumχT.symm.trans hsumχ.symm
  have hcardB : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card =
      T.card := by rw [hTdef2]
  have hinner :
      (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) =
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase
            (1 : DirichletCharacter ℂ d)),
            χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) -
          ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ) := by
    rw [hsplit_f, hprin, hcardT, hsumχ']
    have hbadcard : ((T.filter (fun m => ¬ Nat.Coprime (m0 * m) d)).card : ℂ) =
        ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
          (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℂ) := by rw [hbad2]
    rw [hbadcard]
    ring
  rw [hcardB, hstep]
  rw [show (1 / (d.totient : ℂ)) *
        (∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ) / (d.totient : ℂ) =
      (1 / (d.totient : ℂ)) *
        ((∑ χ : DirichletCharacter ℂ d, χ ((N : ZMod d)⁻¹) *
          ∑ m ∈ T, χ (((m0 * m : ℕ)) : ZMod d)) - (T.card : ℂ)) by ring]
  rw [hinner]

lemma sw349_Sd_bound_a7m4 {N d : ℕ} [NeZero d] (hcop : Nat.Coprime d N)
    (P : Finset (ℕ × ℕ)) (hPpos : ∀ q ∈ P, 0 < q.1 * q.2)
    (hPle : ∀ q ∈ P, q.1 * q.2 ≤ N) :
    |(∑ q ∈ P, (((Finset.range (N + 1)).filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|
      ≤ (1 / (d.totient : ℝ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d))‖) +
          ∑ q ∈ P, ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℝ)) := by
  set A : ℕ × ℕ → ℕ := fun q =>
    ((Finset.range (N + 1)).filter
      (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card with hAdef
  set B : ℕ × ℕ → ℕ := fun q =>
    ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card with hBdef
  set Bad : ℕ × ℕ → ℕ := fun q =>
    (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
      (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card with hBaddef
  set S : ℕ × ℕ → DirichletCharacter ℂ d → ℂ := fun q χ =>
    ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
      χ (((q.1 * q.2 * m : ℕ)) : ZMod d) with hSdef
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by
    have : 0 < d.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    exact_mod_cast this
  -- per-q identity summed over P in ℂ
  have hsumC : ((∑ q ∈ P, (A q : ℝ)) : ℂ) -
      ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ) =
      (1 / (d.totient : ℂ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
          ∑ q ∈ P, (Bad q : ℂ)) := by
    have hstep : ∀ q ∈ P,
        ((A q : ℝ) : ℂ) - ((B q : ℝ) : ℂ) / (d.totient : ℂ) =
          (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) := by
      intro q hq
      have := sw349_perq_identity_a7m4 (N := N) (d := d) q (hPpos q hq) hcop
      simpa [hAdef, hBdef, hBaddef, hSdef] using this
    calc ((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)
        = ∑ q ∈ P, (((A q : ℝ) : ℂ) - ((B q : ℝ) : ℂ) / (d.totient : ℂ)) := by
          push_cast
          rw [Finset.sum_sub_distrib, Finset.sum_div]
      _ = ∑ q ∈ P, (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) :=
          Finset.sum_congr rfl hstep
      _ = (1 / (d.totient : ℂ)) *
            ∑ q ∈ P, ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                χ ((N : ZMod d)⁻¹) * S q χ) - (Bad q : ℂ)) := by
          rw [Finset.mul_sum]
      _ = (1 / (d.totient : ℂ)) *
            ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
                ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
              ∑ q ∈ P, (Bad q : ℂ)) := by
          congr 1
          rw [Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_comm
  -- take norms and bound
  have hnorm : ‖((∑ q ∈ P, (A q : ℝ)) : ℂ) -
      ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)‖ ≤
      (1 / (d.totient : ℝ)) *
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d)),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖) +
          ∑ q ∈ P, (Bad q : ℝ)) := by
    rw [hsumC]
    have h1 : ‖(1 / (d.totient : ℂ)) *
        ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d), ∑ q ∈ P, χ (N⁻¹) * S q χ) -
          ∑ q ∈ P, (Bad q : ℂ))‖ ≤
        (1 / (d.totient : ℝ)) *
          (‖(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
            ∑ q ∈ P, (Bad q : ℂ)‖) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : ‖(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ) -
            ∑ q ∈ P, (Bad q : ℂ)‖ ≤
        ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ +
          ‖∑ q ∈ P, (Bad q : ℂ)‖ := norm_sub_le _ _
    refine htri.trans ?_
    have h2 : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
              ∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase (1 : DirichletCharacter ℂ d),
          ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) * S q χ‖ := norm_sum_le _ _
    have h3 : ‖∑ q ∈ P, (Bad q : ℂ)‖ ≤ ∑ q ∈ P, (Bad q : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q _
      rw [Complex.norm_natCast]
    linarith
  have hreal : ((∑ q ∈ P, (A q : ℝ)) - (∑ q ∈ P, (B q : ℝ)) / (d.totient : ℝ) : ℝ) =
      ((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ) := by
    push_cast <;> rfl
  have habs : |(∑ q ∈ P, (A q : ℝ)) - (∑ q ∈ P, (B q : ℝ)) / (d.totient : ℝ)| =
      ‖((∑ q ∈ P, (A q : ℝ)) : ℂ) - ((∑ q ∈ P, (B q : ℝ)) : ℂ) / (d.totient : ℂ)‖ := by
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  refine hnorm.trans ?_
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply add_le_add
  · apply Finset.sum_le_sum
    intro χ _
    simp [hSdef]
  · apply Finset.sum_le_sum
    intro q _
    exact le_rfl

lemma sw349_mul_prime_unique_a7m4 {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (hab : a < b) (hcd : c < d)
    (heq : a * b = c * d) : a = c ∧ b = d := by
  have hadvd : a ∣ c * d := by
    rw [← heq]
    exact dvd_mul_right a b
  rcases ha.dvd_mul.mp hadvd with hac | had
  · have h1 : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp hac
    subst h1
    have hpos : a ≠ 0 := ha.pos.ne'
    have h2 : b = d := by
      have := mul_left_cancel₀ (show (a : ℕ) ≠ 0 from hpos) heq
      exact this
    exact ⟨rfl, h2⟩
  · have h1 : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp had
    subst h1
    have h2 : b = c := by
      rw [mul_comm c a] at heq
      exact mul_left_cancel₀ (show (a : ℕ) ≠ 0 from ha.pos.ne') heq
    omega

lemma sw349_char_eq_prim_a7m4 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ (n : ZMod d) =
      if Nat.Coprime n d then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  by_cases hc : Nat.Coprime n d
  · rw [if_pos hc]
    have hd : χ.conductor ∣ d := χ.conductor_dvd_level
    have hcast : DirichletCharacter.changeLevel hd χ.primitiveCharacter = χ :=
      χ.changeLevel_primitiveCharacter
    have hcopInt : IsCoprime (n : ℤ) (d : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact hc
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ.primitiveCharacter) hd
      (a := (n : ℤ)) (m := d) ?_
    · rw [hcast] at h
      -- both sides integer casts; convert to ZMod casts
      simpa using h
    · exact hcopInt
  · rw [if_neg hc]
    have hnu : ¬ IsUnit (n : ZMod d) := fun hu => hc ((ZMod.isUnit_iff_coprime n d).mp hu)
    exact MulChar.map_nonunit χ hnu

lemma sw349_char_zero_of_not_coprime_a7m4 {p : ℕ} [NeZero p]
    (ψ : DirichletCharacter ℂ p) {n : ℕ} (h : ¬ Nat.Coprime n p) :
    ψ (n : ZMod p) = 0 := by
  apply MulChar.map_nonunit ψ
  intro hu
  exact h ((ZMod.isUnit_iff_coprime n p).mp hu)

lemma sw349_char_sum_eq_prim_sum_a7m4 {N d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (q : ℕ × ℕ) :
    (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
      if Nat.Coprime (q.1 * q.2) (d / χ.conductor) then
        χ.primitiveCharacter (((q.1 * q.2 : ℕ)) : ZMod χ.conductor) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m (d / χ.conductor) then
              χ.primitiveCharacter ((m : ℕ) : ZMod χ.conductor) else 0
      else 0 := by
  have hpne : χ.conductor ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero χ.conductor := ⟨hpne⟩
  set p : ℕ := χ.conductor with hpdef
  set e : ℕ := d / p with hedef
  have hdvd : p ∣ d := χ.conductor_dvd_level
  have hde : p * e = d := by
    rw [hedef]; exact Nat.mul_div_cancel' hdvd
  set ψ : DirichletCharacter ℂ p := χ.primitiveCharacter with hψdef
  have hchar : ∀ n : ℕ, χ (n : ZMod d) =
      if Nat.Coprime n d then ψ (n : ZMod p) else 0 := by
    intro n
    have := sw349_char_eq_prim_a7m4 χ n
    simpa [p, ψ] using this
  have hmul : ∀ a b : ℕ, ψ (((a * b : ℕ)) : ZMod p) =
      ψ ((a : ℕ) : ZMod p) * ψ ((b : ℕ) : ZMod p) := by
    intro a b
    rw [← map_mul]
    congr 1
    push_cast <;> ring
  have hcop_de : ∀ n : ℕ, Nat.Coprime n d ↔
      Nat.Coprime n p ∧ Nat.Coprime n e := by
    intro n
    rw [← hde, Nat.coprime_mul_iff_right]
  have hcop_e_mul : ∀ a b : ℕ, Nat.Coprime (a * b) e ↔
      Nat.Coprime a e ∧ Nat.Coprime b e := by
    intro a b
    exact Nat.coprime_mul_iff_left
  set qp : ℕ := q.1 * q.2 with hqpdef
  set T : Finset ℕ := (Finset.range (N / qp + 1)).filter Nat.Prime with hTdef
  have hT_statement : (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime = T := by
    rw [hTdef, hqpdef]
  by_cases hqe : Nat.Coprime qp e
  · rw [if_pos (by simpa [qp] using hqe)]
    have hterm : ∀ m ∈ T,
        χ (((qp * m : ℕ)) : ZMod d) =
          ψ ((qp : ℕ) : ZMod p) *
            (if Nat.Coprime m e then ψ ((m : ℕ) : ZMod p) else 0) := by
      intro m hm
      rw [hchar]
      by_cases hme : Nat.Coprime m e
      · have hcdeq : Nat.Coprime (qp * m) d ↔ Nat.Coprime (qp * m) p := by
          rw [hcop_de]
          constructor
          · intro h; exact h.1
          · intro hp
            exact ⟨hp, by rw [hcop_e_mul]; exact ⟨hqe, hme⟩⟩
        rw [if_congr hcdeq rfl rfl, if_pos hme, hmul]
        by_cases hcp : Nat.Coprime (qp * m) p
        · rw [if_pos hcp]
        · rw [if_neg hcp]
          have hnot : ¬ (Nat.Coprime qp p ∧ Nat.Coprime m p) :=
            fun h => hcp (Nat.coprime_mul_iff_left.mpr h)
          by_cases h1 : Nat.Coprime qp p
          · have h2 : ¬ Nat.Coprime m p := fun h2 => hnot ⟨h1, h2⟩
            rw [sw349_char_zero_of_not_coprime_a7m4 ψ h2, mul_zero]
          · rw [sw349_char_zero_of_not_coprime_a7m4 ψ h1, zero_mul]
      · rw [if_neg hme, mul_zero]
        have hnc : ¬ Nat.Coprime (qp * m) d := by
          intro hc
          have he := ((hcop_de _).mp hc).2
          rw [hcop_e_mul] at he
          exact hme he.2
        rw [if_neg hnc]
    have hsum : (∑ m ∈ T, χ (((qp * m : ℕ)) : ZMod d)) =
        ∑ m ∈ T, ψ ((qp : ℕ) : ZMod p) *
          (if Nat.Coprime m e then ψ ((m : ℕ) : ZMod p) else 0) :=
      Finset.sum_congr rfl hterm
    rw [hsum, ← Finset.mul_sum]
  · rw [if_neg (by simpa [qp] using hqe)]
    apply Finset.sum_eq_zero
    intro m hm
    rw [hchar]
    have hnc : ¬ Nat.Coprime (qp * m) d := by
      intro hc
      have he := ((hcop_de _).mp hc).2
      rw [hcop_e_mul] at he
      exact hqe he.1
    rw [if_neg hnc]

lemma sw349_sum_Ioc_int_zero_a7m4 {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (N : ℕ) :
    (∑ m ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℕ)), f m) =
      ∑ t ∈ Finset.Ioc 0 N, f (t : ℤ) := by
  have h := LeanLab.PNTPort.BV.sum_Ioc_int f 0 N
  simpa using h

/-! ### One bilinear block from the hyperbolic large sieve -/

set_option maxHeartbeats 1000000 in
lemma sw349_HSL_block_a7m4 :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ {N u Q : ℕ} {A B : ℕ → ℂ},
      (4096 ≤ N) → (1 ≤ u) → (1 ≤ Q) → (((Q : ℕ) : ℝ) ^ 2 ≤ 16 * (N : ℝ)) →
      (∀ r : ℕ, ‖A r‖ ≤ 1) → (∀ m : ℕ, ‖B m‖ ≤ 1) →
      (∀ r : ℕ, A r ≠ 0 → (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ m : ℕ, B m ≠ 0 → 1 ≤ m ∧ m ≤ N) →
      (∃ r : ℕ, u < r ∧ r ≤ u + u ∧ A r ≠ 0) →
      (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
        ((p.1 : ℝ) / (p.1.totient : ℝ)) *
          ‖∑ r ∈ Finset.Ioc u (u + u),
              ∑ m ∈ Finset.Ioc 0 (N / u),
                if r * m ≤ N then
                  A r * B m * p.2 ((r * m : ℕ) : ZMod p.1)
                else 0‖)
        ≤ Cb * (1 + Real.log (N : ℝ)) *
            ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
  obtain ⟨C₀, hC₀, hHSL⟩ := LeanLab.PNTPort.BV.hyperbolic_large_sieve
  refine ⟨1000 * C₀, by positivity, ?_⟩
  intro N u Q A B hN hu1 hQ1 hQ2N hA1 hB1 hAsup hBsup hwit
  have hN2 : 2 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  -- the witness gives the exponent bounds on u
  obtain ⟨rw, hrw1, hrw2, hArw⟩ := hwit
  have hsuprw := hAsup rw hArw
  have hu_low : (N : ℝ) ^ (199 / 500 : ℝ) ≤ 2 * (u : ℝ) := by
    have h1 : (rw : ℝ) ≤ 2 * (u : ℝ) := by
      have h2 : (rw : ℝ) ≤ (u : ℝ) + (u : ℝ) := by exact_mod_cast hrw2
      linarith
    linarith [hsuprw.1]
  have hu_high : (u : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (u : ℝ) < (rw : ℝ) := by exact_mod_cast hrw1
    linarith [hsuprw.2]
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  -- L = N / u
  set L : ℕ := N / u with hL
  have hL1 : 1 ≤ L := by
    have huN : u ≤ N := by
      have h1 : (u : ℝ) ≤ (N : ℝ) := by
        refine le_trans hu_high ?_
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using this
      exact_mod_cast h1
    rw [hL]
    exact (Nat.one_le_div_iff (by omega : 0 < u)).mpr huN
  have hLu : (u : ℕ) * L ≤ N := by
    rw [hL]
    exact Nat.mul_div_le N u
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ub : (L : ℝ) ≤ 2 * (N : ℝ) ^ (301 / 500 : ℝ) := by
    have hfl : (L : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      rw [hL]
      exact le_trans (Nat.cast_div_le) (by norm_num)
    have hu_low' : (N : ℝ) ^ (199 / 500 : ℝ) ≤ 2 * (u : ℝ) := hu_low
    have hdiv : (N : ℝ) / (u : ℝ) ≤ 2 * (N : ℝ) ^ (301 / 500 : ℝ) := by
      have h1 : (u : ℝ) ≥ (N : ℝ) ^ (199 / 500 : ℝ) / 2 := by linarith
      have h2 : (N : ℝ) / (u : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ (199 / 500 : ℝ) / 2) := by
        apply div_le_div_of_nonneg_left hNpos.le (by positivity) h1
      refine h2.trans ?_
      have hsplit : (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (199 / 500 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        have : (301 / 500 : ℝ) + 199 / 500 = 1 := by norm_num
        rw [this, Real.rpow_one]
      rw [div_div_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      have he : 2 * (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (199 / 500 : ℝ) = 2 * (N : ℝ) := by
        rw [mul_assoc, hsplit]
      rw [he]
      linarith
    linarith
  -- w = N^(1/3)/4
  set w : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) / 4 with hw
  have hwpos : 0 < w := by rw [hw]; positivity
  have hwle : (u : ℝ) * w ≤ (N : ℝ) := by
    rw [hw]
    have h1 : (u : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hu_high (Real.rpow_pos_of_pos hNpos _).le
    have h2 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [hNpos]
  have hLw : (L : ℝ) * w ≤ (N : ℝ) := by
    rw [hw]
    have h1 : (L : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hL_ub (Real.rpow_pos_of_pos hNpos _).le
    have h2 : (N : ℝ) ^ (301 / 500 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
        (N : ℝ) ^ (1403 / 1500 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h3 : (N : ℝ) ^ (1403 / 1500 : ℝ) ≤ (N : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1403 / 1500 : ℝ) ≤ 1)
      simpa using this
    nlinarith [h1, h2, h3, hNpos]
  -- the sqrt estimate from TypeIIAux
  have huL : (u : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLu
  have hsqrt := LeanLab.PNTPort.BV.sqrt_block_le
    (M := (u : ℝ)) (N₂ := (L : ℝ)) (R := (Q : ℝ)) (x := (N : ℝ)) (w := w)
    (Sa := (u : ℝ)) (Sb := (L : ℝ)) (c := 1) (ℓ := 1)
    (by positivity) (by positivity) (by positivity) hwpos (by norm_num) (by norm_num)
    (by positivity) (by positivity)
    (by nlinarith) (by nlinarith) huL hwle hLw
  have hsqrt' : Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ 2 * ((N : ℝ) + 4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    rw [show 4 * (Q : ℝ) * (N : ℝ) / Real.sqrt w =
      4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) by ring] at hsqrt
    simpa using hsqrt
  have hsqrtw : Real.sqrt w = (N : ℝ) ^ (1 / 6 : ℝ) / 2 := by
    have hpos6 : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) / 2 := by positivity
    have hsq : ((N : ℝ) ^ (1 / 6 : ℝ) / 2) ^ 2 = w := by
      rw [hw]
      have e : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [pow_two, ← Real.rpow_add hNpos]
        norm_num
      rw [div_pow, e]
      norm_num
    rw [← hsq, Real.sqrt_sq hpos6]
  have hdivw : (N : ℝ) / Real.sqrt w = 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [hsqrtw]
    have h2 : (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne']
      rw [← Real.rpow_add hNpos]
      norm_num
    calc (N : ℝ) / ((N : ℝ) ^ (1 / 6 : ℝ) / 2)
        = 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ)) := by field_simp
      _ = 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by rw [h2]
  have hsqrtfin : Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ 20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    calc _ ≤ 2 * ((N : ℝ) + 4 * (Q : ℝ) * ((N : ℝ) / Real.sqrt w) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := hsqrt'
      _ = 2 * ((N : ℝ) + 4 * (Q : ℝ) * (2 * (N : ℝ) ^ (5 / 6 : ℝ)) +
          4 * (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by rw [hdivw]
      _ ≤ 20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
          have hq0 : 0 ≤ (Q : ℝ) := by positivity
          have hM0 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
          have hs0 : 0 ≤ Real.sqrt (N : ℝ) := by positivity
          have hQM : 0 ≤ (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := mul_nonneg hq0 hM0
          have hQ2s : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
          nlinarith [hNpos, hQM, hQ2s]
  -- the block sums in the two index sets
  set a : ℤ → ℂ := fun z => if 0 ≤ z then A z.toNat else 0 with ha
  set b : ℤ → ℂ := fun z => if 0 ≤ z then B z.toNat else 0 with hb
  set H : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)),
      ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
        if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then a m * b n * p.2 (((m * n : ℤ) : ZMod p.1)) else 0 with hH
  set T : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ r ∈ Finset.Ioc u (u + u),
      ∑ m ∈ Finset.Ioc 0 (N / u),
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hT
  have hH_eq : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d, T p = H p := by
    intro p
    simp only [hT, hH]
    rw [LeanLab.PNTPort.BV.sum_Ioc_int
      (fun m : ℤ => ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
        if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then
          a m * b n * p.2 (((m * n : ℤ) : ZMod p.1)) else 0) u u]
    apply Finset.sum_congr rfl
    intro r hr
    rw [sw349_sum_Ioc_int_zero_a7m4
      (fun n : ℤ => if ((((r : ℤ) * n : ℤ) : ℝ) ≤ (N : ℝ)) then
        a (r : ℤ) * b n * p.2 ((((r : ℤ) * n : ℤ) : ZMod p.1)) else 0) L]
    have hrL : r ∈ Finset.Ioc u (u + u) := hr
    apply Finset.sum_congr
    · rw [hL]
    · intro m hm
      have hposr : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
      have hposm : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
      have har : a (r : ℤ) = A r := by
        rw [ha]
        simp [hposr]
      have hbm : b (m : ℤ) = B m := by
        rw [hb]
        simp [hposm]
      have hcut : ((((r : ℤ) * (m : ℤ) : ℤ) : ℝ) ≤ (N : ℝ)) ↔ r * m ≤ N := by
        have h1 : ((((r : ℤ) * (m : ℤ) : ℤ) : ℝ)) = ((r * m : ℕ) : ℝ) := by
          push_cast <;> ring
        rw [h1, Nat.cast_le]
      have hchar : p.2 ((((r : ℤ) * (m : ℤ) : ℤ) : ZMod p.1)) =
          p.2 ((r * m : ℕ) : ZMod p.1) := by
        congr 1
        push_cast <;> rfl
      rw [har, hbm, hchar]
      by_cases hc : r * m ≤ N
      · rw [if_pos (hcut.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hcut.mp h)), if_neg hc]
  -- bounds on the two sequences
  have hA_sq : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖ ^ 2) ≤ (u : ℝ) := by
    rw [LeanLab.PNTPort.BV.sum_Ioc_int (fun z : ℤ => ‖a z‖ ^ 2) u u]
    calc (∑ t ∈ Finset.Ioc u (u + u), ‖a (t : ℤ)‖ ^ 2)
        ≤ ∑ _t ∈ Finset.Ioc u (u + u), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have haz : a (t : ℤ) = A t := by
            rw [ha]
            simp [ht0]
          rw [haz]
          have h := hA1 t
          have hn := norm_nonneg (A t)
          nlinarith
      _ = (u : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc u (u + u)).card = u := by
            rw [Nat.card_Ioc]
            omega
          rw [hcard]
          norm_num
  have hA_abs : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) ≤ (u : ℝ) := by
    rw [LeanLab.PNTPort.BV.sum_Ioc_int (fun z : ℤ => ‖a z‖) u u]
    calc (∑ t ∈ Finset.Ioc u (u + u), ‖a (t : ℤ)‖)
        ≤ ∑ _t ∈ Finset.Ioc u (u + u), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have haz : a (t : ℤ) = A t := by rw [ha]; simp [ht0]
          rw [haz]
          exact hA1 t
      _ = (u : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc u (u + u)).card = u := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  have hB_sq : (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖ ^ 2) ≤ (L : ℝ) := by
    rw [sw349_sum_Ioc_int_zero_a7m4 (fun z : ℤ => ‖b z‖ ^ 2) L]
    calc (∑ t ∈ Finset.Ioc 0 L, ‖b (t : ℤ)‖ ^ 2)
        ≤ ∑ _t ∈ Finset.Ioc 0 L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have hbz : b (t : ℤ) = B t := by rw [hb]; simp [ht0]
          rw [hbz]
          have h := hB1 t
          have hn := norm_nonneg (B t)
          nlinarith
      _ = (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc 0 L).card = L := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  have hB_abs : (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) ≤ (L : ℝ) := by
    rw [sw349_sum_Ioc_int_zero_a7m4 (fun z : ℤ => ‖b z‖) L]
    calc (∑ t ∈ Finset.Ioc 0 L, ‖b (t : ℤ)‖)
        ≤ ∑ _t ∈ Finset.Ioc 0 L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
          have hbz : b (t : ℤ) = B t := by rw [hb]; simp [ht0]
          rw [hbz]
          exact hB1 t
      _ = (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Ioc 0 L).card = L := by
            rw [Nat.card_Ioc]; omega
          rw [hcard]; norm_num
  -- the large sieve bound
  have hM1 : (0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast Nat.zero_le u
  have hls := hHSL (N : ℝ) hNr2 Q hQ1 (u : ℤ) 0 u L hM1 le_rfl a b
  have hH_eq_prim : (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
        ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖T p‖) =
      ∑ i ∈ LeanLab.PNTPort.LargeSieve.primIdx Q,
        (((i.1 + 1 : ℕ) : ℝ) / ((i.1 + 1).totient : ℝ)) *
          ‖∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)),
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)),
              if (((m * n : ℤ) : ℝ) ≤ (N : ℝ)) then
                a m * b n * i.2 (((m * n : ℤ) : ZMod (i.1 + 1))) else 0‖ := by
    simp_rw [hH_eq]
    rw [← LeanLab.PNTPort.BV.sum_primIdx_eq Q
      (fun p : Σ d : ℕ, DirichletCharacter ℂ d =>
        ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖H p‖)]
  rw [hH_eq_prim]
  -- bound the logarithmic factor
  have hlogfac : (1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)))
      ≤ 10 * (1 + Real.log (N : ℝ)) := by
    have huN : (u : ℝ) ≤ (N : ℝ) := by
      refine le_trans hu_high ?_
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      simpa using this
    have hLN : (L : ℝ) ≤ 2 * (N : ℝ) := by
      refine le_trans hL_ub ?_
      have hle1 : (N : ℝ) ^ (301 / 500 : ℝ) ≤ (N : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (301 / 500 : ℝ) ≤ 1)
        simpa using this
      nlinarith [hNpos]
    have harg0 : (1 : ℝ) + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) ≤ 6 * (N : ℝ) := by
      push_cast
      nlinarith [hNpos, huN, hLN]
    have hargpos : 0 < (1 : ℝ) + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) := by positivity
    have hlogarg : Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))
        ≤ 5 + Real.log (N : ℝ) := by
      have h1 : Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))
          ≤ Real.log (6 * (N : ℝ)) := Real.log_le_log hargpos harg0
      have h2 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
      have hlog6 : Real.log 6 ≤ 5 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
        linarith
      linarith
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    linarith
  -- assemble the bound
  have hstep := hls
  refine hstep.trans ?_
  -- replace the large sieve terms by their numerical upper bounds
  have hA_sq0 : 0 ≤ ∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖ ^ 2 := by positivity
  have hB_sq0 : 0 ≤ ∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖ ^ 2 := by positivity
  have hsqrt_le := hsqrtfin
  have h1 : C₀ * (1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
      Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)))
      ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) *
         (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
           (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by
    have hLf0 : 0 ≤ 1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hlogarg0 : 0 ≤ Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
        apply Real.log_nonneg
        push_cast
        have : (0 : ℝ) ≤ (u : ℝ) := by positivity
        nlinarith
      linarith
    have hsq0 : 0 ≤ Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hlogfac hC₀.le
    have hB0 : 0 ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      positivity
    exact mul_le_mul h1 hsqrt_le hsq0 hB0
  have h2 : C₀ * (Q : ℝ) ^ 2 *
      (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
      (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
      ≤ C₀ * (Q : ℝ) ^ 2 := by
    have hAB : (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
        (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) ≤ (N : ℝ) := by
      have hm := mul_le_mul hA_abs hB_abs (by positivity) (by positivity)
      have hcast : (u : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLu
      linarith
    have hnum : C₀ * (Q : ℝ) ^ 2 *
        ((∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
         (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖)) ≤
        C₀ * (Q : ℝ) ^ 2 * (N : ℝ) := by
      apply mul_le_mul_of_nonneg_left hAB (by positivity)
    calc C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
        = C₀ * (Q : ℝ) ^ 2 * ((∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
            (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖)) / (N : ℝ) := by ring
      _ ≤ C₀ * (Q : ℝ) ^ 2 * (N : ℝ) / (N : ℝ) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = C₀ * (Q : ℝ) ^ 2 := by field_simp
  have hQ2le : C₀ * (Q : ℝ) ^ 2 ≤
      C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
    have hbase_ge : (N : ℝ) ≤ (N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      have hM0 : 0 ≤ (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
      have hSQ0 : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
      linarith
    have h1 : (Q : ℝ) ^ 2 ≤ 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
      exact le_trans hQ2N (mul_le_mul_of_nonneg_left hbase_ge (by norm_num))
    have := mul_le_mul_of_nonneg_left h1 hC₀.le
    simpa [mul_assoc] using this
  have hLf0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg hN1
    linarith
  have hbase0 : 0 ≤ (N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
      (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
  have hlogarg0 : 0 ≤ 1 + Real.log (N : ℝ) +
      Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) := by
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have harg1 : (1 : ℝ) ≤ 1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ) := by
      push_cast
      have hup0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
      have hLp0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
      linarith
    have hlogarg0 : 0 ≤ Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) :=
      Real.log_nonneg harg1
    linarith
  have hbridge : C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2))
      ≤ C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) := by
    have hsA : (0 : ℝ) ≤ (u : ℝ) + 2 * (Q : ℝ) ^ 2 := by positivity
    have hsB : (0 : ℝ) ≤ (L : ℝ) + 2 * (Q : ℝ) ^ 2 := by positivity
    have hprod_le : (((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
          ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2)
      ≤ (((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
        (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hA_sq hsA
      · exact mul_le_mul_of_nonneg_left hB_sq hsB
      · exact mul_nonneg hsB hB_sq0
      · exact mul_nonneg hsA hupos.le
    have hsqle := Real.sqrt_le_sqrt hprod_le
    exact mul_le_mul_of_nonneg_left hsqle (mul_nonneg hC₀.le hlogarg0)
  calc C₀ * (1 + Real.log (N : ℝ) +
        Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
        Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a m‖ ^ 2) *
          (((L : ℝ) + 2 * (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b n‖ ^ 2)) +
        C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ)
      ≤ C₀ * (1 + Real.log (N : ℝ) +
          Real.log (1 + (u : ℝ) + (L : ℝ) + ((u : ℤ) : ℝ) + ((0 : ℤ) : ℝ))) *
          Real.sqrt ((((u : ℝ) + 2 * (Q : ℝ) ^ 2) * (u : ℝ)) *
            (((L : ℝ) + 2 * (Q : ℝ) ^ 2) * (L : ℝ))) +
        C₀ * (Q : ℝ) ^ 2 *
          (∑ z ∈ Finset.Ioc (u : ℤ) ((u : ℤ) + (u : ℕ)), ‖a z‖) *
          (∑ z ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (L : ℕ)), ‖b z‖) / (N : ℝ) := by
        exact add_le_add hbridge le_rfl
    _ ≤ C₀ * (10 * (1 + Real.log (N : ℝ))) *
          (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) + C₀ * (Q : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ 1000 * C₀ * (1 + Real.log (N : ℝ)) *
          ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
        have hmain : C₀ * (10 * (1 + Real.log (N : ℝ))) *
            (20 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) =
            200 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
        rw [hmain]
        have hrem : C₀ * (Q : ℝ) ^ 2 ≤
            16 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
          refine hQ2le.trans ?_
          have h1 : 1 ≤ 1 + Real.log (N : ℝ) := by
            have := Real.log_nonneg hN1
            linarith
          have h2 : 0 ≤ C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
              (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by positivity
          calc C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))
              = C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * 1 := by ring
            _ ≤ C₀ * 16 * ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * (1 + Real.log (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_left h1 h2
            _ = 16 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
        calc 200 * C₀ * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) + C₀ * (Q : ℝ) ^ 2
            ≤ 200 * C₀ * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) +
                16 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := add_le_add_right hrem _
            _ = 216 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring
            _ ≤ 1000 * C₀ * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
                have hpos : 0 ≤ C₀ * (1 + Real.log (N : ℝ)) *
                    ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                      (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by positivity
                calc 216 * C₀ * (1 + Real.log (N : ℝ)) *
                      ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                        (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))
                    = 216 * (C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by ring
                  _ ≤ 1000 * (C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) :=
                      mul_le_mul_of_nonneg_right (by norm_num) hpos
                  _ = 1000 * C₀ * (1 + Real.log (N : ℝ)) *
                        ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                          (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by ring

/-! ### Universal primitive character bound for the pair-product times prime sequence -/

set_option maxHeartbeats 1000000 in
lemma sw349_bilinear_prim_le_a7m4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N D : ℕ} {U Bexp : ℝ} {A B : ℕ → ℂ},
        (4096 ≤ N) → (1 ≤ D) → ((D : ℝ) ^ 2 ≤ 4 * (N : ℝ)) →
        (1 ≤ U) → (0 < Bexp) →
        ((D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) →
        (∀ r : ℕ, ‖A r‖ ≤ 1) → (∀ m : ℕ, ‖B m‖ ≤ 1) →
        (∀ r : ℕ, A r ≠ 0 → (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧
          (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ)) →
        (∀ m : ℕ, B m ≠ 0 → 1 ≤ m ∧ m ≤ N) →
        (∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => U < (p.1 : ℝ)),
            (1 / (p.1.totient : ℝ)) *
              ‖∑ r ∈ Finset.Ioc 1 N,
                  ∑ m ∈ Finset.Ioc 0 N,
                    if r * m ≤ N then
                      A r * B m * p.2 ((r * m : ℕ) : ZMod p.1)
                    else 0‖)
          ≤ C * (Real.log (N : ℝ)) ^ 3 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
  obtain ⟨Cb, hCb, hBlock⟩ := sw349_HSL_block_a7m4
  refine ⟨5000 * Cb, by positivity, ?_⟩
  intro N D U Bexp A B hN hD1 hD2 hU1 hBexp hDle hA1 hB1 hAsup hBsup
  have hN2 : 2 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    -- exp 1 < 2.9 < 4096 ≤ N
    have hN4096 : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := by linarith
  classical
  set S : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    (LeanLab.PNTPort.BV.primSigma D).filter (fun p => U < (p.1 : ℝ)) with hS
  set Full : (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun p =>
    ∑ r ∈ Finset.Ioc 1 N,
      ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hFull
  -- dyadic blocks in the pair product
  set Jr : ℕ := Nat.log 2 N + 1 with hJr
  have hNle : N ≤ 2 ^ Jr := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    rw [hJr]
    exact le_of_lt (by simpa [Nat.succ_eq_add_one] using this)
  set Block : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun j p =>
    ∑ r ∈ Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j),
      ∑ m ∈ Finset.Ioc 0 (N / 2 ^ j),
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hBlockdef
  have hFull_split : ∀ p, Full p = ∑ j ∈ Finset.range Jr, Block j p := by
    intro p
    rw [hFull, hBlockdef]
    beta_reduce
    set f : ℕ → ℂ := fun r =>
      ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then A r * B m * p.2 ((r * m : ℕ) : ZMod p.1) else 0 with hf
    have hsub : Finset.Ioc 1 N ⊆ Finset.Ioc 1 (2 ^ Jr) :=
      Finset.Ioc_subset_Ioc le_rfl hNle
    have hzero : ∀ r ∈ Finset.Ioc 1 (2 ^ Jr), r ∉ Finset.Ioc 1 N → f r = 0 := by
      intro r hr hrN
      have hmem := Finset.mem_Ioc.mp hr
      have hrgt : N < r := by
        by_contra h
        exact hrN (Finset.mem_Ioc.mpr ⟨hmem.1, le_of_not_gt h⟩)
      simp only [hf]
      apply Finset.sum_eq_zero
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hm).1
      have hcut : ¬ r * m ≤ N := by nlinarith
      rw [if_neg hcut]
    rw [Finset.sum_subset hsub hzero]
    have hdyad := LeanLab.PNTPort.BV.sum_Ioc_dyadic f 1 Jr
    have hleft : (1 : ℕ) * 2 ^ Jr = 2 ^ Jr := by omega
    rw [hleft] at hdyad
    rw [hdyad]
    simp only [one_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hMj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    apply Finset.sum_congr rfl
    intro r hr
    have hrM : 2 ^ j < r := (Finset.mem_Ioc.mp hr).1
    rw [hf]
    symm
    have hsubm : Finset.Ioc 0 (N / 2 ^ j) ⊆ Finset.Ioc 0 N := by
      apply Finset.Ioc_subset_Ioc le_rfl
      exact Nat.div_le_self N (2 ^ j)
    refine Finset.sum_subset hsubm ?_
    intro m hmBig hmSmall
    have hmN : m ≤ N := (Finset.mem_Ioc.mp hmBig).2
    have hmNot : ¬ m ≤ N / 2 ^ j := by
      intro hle
      exact hmSmall (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hmBig).1, hle⟩)
    have hmgt : N / 2 ^ j < m := Nat.lt_of_not_ge hmNot
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmgt
    have hmge : N / 2 ^ j + 1 ≤ m := hmgt
    have hprod : N < r * m := by
      have hdiv := Nat.div_add_mod N (2 ^ j)
      have hmodlt := Nat.mod_lt N (Nat.pos_of_ne_zero (by positivity : (2 ^ j : ℕ) ≠ 0))
      have h1 : N = 2 ^ j * (N / 2 ^ j) + N % (2 ^ j) := (Nat.div_add_mod N (2 ^ j)).symm
      have h2 : N % (2 ^ j) < 2 ^ j := hmodlt
      calc N = 2 ^ j * (N / 2 ^ j) + N % (2 ^ j) := h1
        _ < 2 ^ j * (N / 2 ^ j) + 2 ^ j := Nat.add_lt_add_left h2 _
        _ = 2 ^ j * (N / 2 ^ j + 1) := by ring
        _ ≤ 2 ^ j * m := Nat.mul_le_mul_left _ hmge
        _ < r * m := Nat.mul_lt_mul_of_pos_right hrM hmpos
    have hcut : ¬ r * m ≤ N := not_le.mpr hprod
    rw [if_neg hcut]
  -- triangle inequality over product blocks
  have hstep1 : (∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Full p‖) ≤
      ∑ j ∈ Finset.range Jr, ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := by
    calc ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Full p‖
        ≤ ∑ p ∈ S, (1 / (p.1.totient : ℝ)) *
            ∑ j ∈ Finset.range Jr, ‖Block j p‖ := by
          apply Finset.sum_le_sum
          intro p hp
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hFull_split p]
          exact norm_sum_le _ _
      _ = ∑ p ∈ S, ∑ j ∈ Finset.range Jr,
            (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range Jr, ∑ p ∈ S,
            (1 / (p.1.totient : ℝ)) * ‖Block j p‖ := Finset.sum_comm
  -- modulus dyadic blocks and the block estimate
  set Jm : ℕ := Nat.log 2 D + 1 with hJm
  set ModBlk : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → Prop := fun k p =>
    U * (2 : ℝ) ^ k < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) with hModBlk
  have hcov : ∀ p ∈ S, ∃ k < Jm, ModBlk k p := by
    intro p hp
    have hps : p ∈ S := hp
    rw [hS, Finset.mem_filter] at hps
    have hpI : p.1 ∈ Finset.Icc 1 D := by
      have hp_sig : p ∈ LeanLab.PNTPort.BV.primSigma D := hps.1
      unfold LeanLab.PNTPort.BV.primSigma at hp_sig
      exact (Finset.mem_sigma.mp hp_sig).1
    have hpD : p.1 ≤ D := (Finset.mem_Icc.mp hpI).2
    obtain ⟨k, hk, h1, h2⟩ :=
      LeanLab.PNTPort.BV.dyadic_exists hU1 hps.2 (by exact_mod_cast hpD)
    exact ⟨k, by rw [hJm]; exact hk, by rw [hModBlk]; exact ⟨h1, h2⟩⟩
  have hJmle : (Jm : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
    have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
      have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      apply Real.log_le_log hDreal
      have hDsq : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1 : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hNpos.le]
          nlinarith [hD2]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]
        nlinarith
      have hsN : 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        have h := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (N : ℝ))
        nlinarith [h, hsq]
      exact le_trans hDsq hsN
    have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast hD1
    have hnd := LeanLab.PNTPort.BV.natLog_two_le hD1 (y := (D : ℝ)) (le_refl _)
    rw [hJm]; push_cast
    linarith
  have hblock_bound : ∀ j ∈ Finset.range Jr,
      ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
        54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
    intro j hj
    set u : ℕ := 2 ^ j with hu
    have hu1 : 1 ≤ u := Nat.one_le_two_pow
    by_cases hwit : ∃ r : ℕ, u < r ∧ r ≤ u + u ∧ A r ≠ 0
    · have hdyad := LeanLab.PNTPort.BV.sum_le_sum_blocks S
        (fun p => (1 / (p.1.totient : ℝ)) * ‖Block j p‖)
        (fun p _ => by positivity) Jm ModBlk hcov
      refine hdyad.trans ?_
      have hperk : ∀ k ∈ Finset.range Jm,
          ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
            Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        intro k hk
        set V : ℝ := U * (2 : ℝ) ^ k with hV
        have hV1 : 1 ≤ V := by
          rw [hV]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hVpos : 0 < V := by linarith
        by_cases hne : (S.filter (ModBlk k)).Nonempty
        · obtain ⟨p0, hp0⟩ := hne
          have hp0' := Finset.mem_filter.mp hp0
          have hp0B := hp0'.2
          have hp0S := hp0'.1
          rw [hS, Finset.mem_filter] at hp0S
          have hp0I : p0.1 ∈ Finset.Icc 1 D := by
            have hp_sig : p0 ∈ LeanLab.PNTPort.BV.primSigma D := hp0S.1
            unfold LeanLab.PNTPort.BV.primSigma at hp_sig
            exact (Finset.mem_sigma.mp hp_sig).1
          have hVD : V ≤ (D : ℝ) := by
            rw [hV]; exact le_trans hp0B.1.le
              (by exact_mod_cast (Finset.mem_Icc.mp hp0I).2)
          set Q : ℕ := max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ with hQ
          have hQ1 : 1 ≤ Q := le_max_left _ _
          have hQfloor : ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ ≤ Q := le_max_right _ _
          have hQle : (Q : ℝ) ≤ 1 + 2 * V := by
            have hfl : (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) :=
              Nat.floor_le (by positivity)
            have h2V : U * (2 : ℝ) ^ (k + 1) = 2 * V := by
              rw [hV, pow_succ]; ring
            have hQle' : (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := by
              exact_mod_cast (show Q ≤ max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ from le_rfl)
            calc (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := hQle'
              _ ≤ 1 + U * (2 : ℝ) ^ (k + 1) := by
                  apply max_le
                  · linarith
                  · have : (0 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) := by positivity
                    linarith
              _ = 1 + 2 * V := by rw [h2V]
          have hQ3 : (Q : ℝ) ≤ 3 * V := by nlinarith
          have hQ2V : (Q : ℝ) ≤ 2 * V := by
            have hfl : (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) ≤ 2 * V := by
              have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1))
              have h2V : U * (2 : ℝ) ^ (k + 1) = 2 * V := by rw [hV, pow_succ]; ring
              linarith
            have hQle' : (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := by
              exact_mod_cast (show Q ≤ max 1 ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ from le_rfl)
            calc (Q : ℝ) ≤ max (1 : ℝ) (⌊U * (2 : ℝ) ^ (k + 1)⌋₊ : ℝ) := hQle'
              _ ≤ 2 * V := max_le (by linarith) hfl
          have hQ2N : ((Q : ℕ) : ℝ) ^ 2 ≤ 16 * (N : ℝ) := by
            have h1 : (Q : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
              apply pow_le_pow_left₀ (by positivity) (le_trans hQ2V (by nlinarith))
            nlinarith [h1, hD2]
          have hbound := hBlock (N := N) (u := u) (Q := Q) (A := A) (B := B)
            hN hu1 hQ1 hQ2N hA1 hB1 hAsup hBsup hwit
          have hsum_le : ∑ p ∈ S.filter (ModBlk k),
                (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
              (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖ := by
            have hterm : ∀ p ∈ S.filter (ModBlk k),
                (1 / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
                  (1 / V) * (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
              intro p hp
              have hp' := Finset.mem_filter.mp hp
              have hpV : V < (p.1 : ℝ) := hp'.2.1
              have hp1 : 1 ≤ p.1 := by
                have hps2 : p ∈ S := hp'.1
                rw [hS, Finset.mem_filter] at hps2
                have hp_sig : p ∈ LeanLab.PNTPort.BV.primSigma D := hps2.1
                unfold LeanLab.PNTPort.BV.primSigma at hp_sig
                exact (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp_sig).1).1
              have hφ : (0 : ℝ) < (p.1.totient : ℝ) := by
                exact_mod_cast Nat.totient_pos.2 (by omega)
              have h1 : (1 : ℝ) / (p.1.totient : ℝ) =
                  ((p.1 : ℝ) / (p.1.totient : ℝ)) * (1 / (p.1 : ℝ)) := by
                field_simp
              have h2 : (1 / (p.1 : ℝ)) ≤ 1 / V :=
                one_div_le_one_div_of_le hVpos hpV.le
              have hc0 : (0 : ℝ) ≤ (p.1 : ℝ) / (p.1.totient : ℝ) := by positivity
              have hn0 : 0 ≤ ‖Block j p‖ := norm_nonneg _
              have hmul := mul_le_mul_of_nonneg_left h2 hc0
              have hmul2 := mul_le_mul_of_nonneg_right hmul hn0
              rw [h1]
              linarith
            calc ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖
                ≤ ∑ p ∈ S.filter (ModBlk k),
                    (1 / V) * (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) :=
                  Finset.sum_le_sum hterm
              _ = (1 / V) * ∑ p ∈ S.filter (ModBlk k),
                    (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
                  rw [Finset.mul_sum]
              _ ≤ (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                    (((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
                  intro p hp
                  have hp' := Finset.mem_filter.mp hp
                  have hpsigma : p ∈ LeanLab.PNTPort.BV.primSigma D :=
                    (Finset.mem_filter.mp hp'.1).1
                  have hpQ : p.1 ≤ Q := by
                    have hle : (p.1 : ℝ) ≤ U * (2 : ℝ) ^ (k + 1) := hp'.2.2
                    have hleN : p.1 ≤ ⌊U * (2 : ℝ) ^ (k + 1)⌋₊ := Nat.le_floor hle
                    exact le_trans hleN hQfloor
                  unfold LeanLab.PNTPort.BV.primSigma at hpsigma ⊢
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨
                    (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpsigma).1).1, hpQ⟩,
                    (Finset.mem_sigma.mp hpsigma).2⟩
          refine hsum_le.trans ?_
          have h1 : (1 / V) * ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q,
                ((p.1 : ℝ) / (p.1.totient : ℝ)) * ‖Block j p‖ ≤
              (1 / V) * (Cb * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hbound (by positivity)
          refine h1.trans ?_
          have hQsqrt : (Q : ℝ) * Real.sqrt (N : ℝ) ≤
              (3 * (D : ℝ)) * Real.sqrt (N : ℝ) := by
            exact mul_le_mul_of_nonneg_right (le_trans hQ3 (by nlinarith)) (Real.sqrt_nonneg _)
          have hDsqrt : (D : ℝ) * Real.sqrt (N : ℝ) ≤
              2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by
            have h := mul_le_mul_of_nonneg_right hDle (Real.sqrt_nonneg (N : ℝ))
            have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNpos.le
            calc (D : ℝ) * Real.sqrt (N : ℝ)
                ≤ (2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) * Real.sqrt (N : ℝ) := h
              _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) /
                    (Real.log (N : ℝ)) ^ Bexp := by ring
              _ = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by rw [hsq]
          have hVsqrt : (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V ≤
              18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
            have hQ2V : (Q : ℝ) ^ 2 / V ≤ 9 * (D : ℝ) := by
              have h1 : (Q : ℝ) ^ 2 / V = ((Q : ℝ) / V) * (Q : ℝ) := by
                field_simp
              rw [h1]
              have h2 : (Q : ℝ) / V ≤ 3 := by
                rw [div_le_iff₀ hVpos]; nlinarith
              have h3 : (Q : ℝ) ≤ 3 * (D : ℝ) := by
                refine le_trans hQ3 ?_
                nlinarith
              calc ((Q : ℝ) / V) * (Q : ℝ) ≤ 3 * (3 * (D : ℝ)) := by
                    apply mul_le_mul h2 h3 (by positivity) (by norm_num)
                _ = 9 * (D : ℝ) := by ring
            have h2 : (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V =
                ((Q : ℝ) ^ 2 / V) * Real.sqrt (N : ℝ) := by ring
            rw [h2]
            calc ((Q : ℝ) ^ 2 / V) * Real.sqrt (N : ℝ)
                ≤ (9 * (D : ℝ)) * Real.sqrt (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hQ2V (Real.sqrt_nonneg _)
              _ = 9 * ((D : ℝ) * Real.sqrt (N : ℝ)) := by ring
              _ ≤ 9 * (2 * (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) :=
                  mul_le_mul_of_nonneg_left hDsqrt (by norm_num)
              _ = 18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
          have hUV : U ≤ V := by
            rw [hV]
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            calc U = U * 1 := by ring
              _ ≤ U * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow (by linarith)
          have hNV : (N : ℝ) / V ≤ (N : ℝ) / U := by
            apply div_le_div_of_nonneg_left hNpos.le (by linarith : (0 : ℝ) < U) hUV
          have hM0 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
          have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          have hpowpos : 0 < (Real.log (N : ℝ)) ^ Bexp :=
            Real.rpow_pos_of_pos (by linarith) Bexp
          -- expand the bracket divided by V
          have hexp : ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) / V =
              (N : ℝ) / V + ((Q : ℝ) / V) * (N : ℝ) ^ (5 / 6 : ℝ) +
                ((Q : ℝ) ^ 2 * Real.sqrt (N : ℝ) / V) := by
            field_simp
          calc 1 / V * (Cb * (1 + Real.log (N : ℝ)) *
                ((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                  (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)))
              = Cb * (1 + Real.log (N : ℝ)) *
                  (((N : ℝ) + (Q : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) +
                    (Q : ℝ) ^ 2 * Real.sqrt (N : ℝ)) / V) := by ring
            _ ≤ Cb * (1 + Real.log (N : ℝ)) *
                  ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                    18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [hexp]
                have hq := mul_le_mul_of_nonneg_right (show (Q : ℝ) / V ≤ 3 by
                  rw [div_le_iff₀ hVpos]; nlinarith) hM0
                linarith
        · have hempty : S.filter (ModBlk k) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty, Finset.sum_empty]
          positivity
      have hbr : (N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
            18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) ≤
          18 * ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
        have h10 : 0 ≤ (N : ℝ) / U := by positivity
        have h20 : 0 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
        have h30 : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by positivity
        nlinarith
      calc ∑ k ∈ Finset.range Jm,
            ∑ p ∈ S.filter (ModBlk k), (1 / (p.1.totient : ℝ)) * ‖Block j p‖
          ≤ ∑ k ∈ Finset.range Jm, Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) :=
              Finset.sum_le_sum hperk
        _ = (Jm : ℝ) * (Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * (1 + Real.log (N : ℝ))) * (Cb * (1 + Real.log (N : ℝ)) *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp))) := by
              apply mul_le_mul_of_nonneg_right hJmle (by positivity)
        _ = 3 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) / U + 3 * (N : ℝ) ^ (5 / 6 : ℝ) +
                18 * ((N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by ring
        _ ≤ 3 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              (18 * ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
              apply mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = 54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
    · -- no witness: Block j is zero
      have hzero : ∀ p, Block j p = 0 := by
        intro p
        rw [hBlockdef]
        apply Finset.sum_eq_zero
        intro r hr
        apply Finset.sum_eq_zero
        intro m _
        have hrA : A r = 0 := by
          by_contra hne
          have hrM : u < r := (Finset.mem_Ioc.mp hr).1
          have hrle : r ≤ u + u := (Finset.mem_Ioc.mp hr).2
          exact hwit ⟨r, hrM, hrle, hne⟩
        simp [hrA]
      have hz : ∑ p ∈ S, (1 / (p.1.totient : ℝ)) * ‖Block j p‖ = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [hzero p, norm_zero, mul_zero]
      rw [hz]
      positivity
  -- sum the product blocks
  refine hstep1.trans ?_
  calc ∑ j ∈ Finset.range Jr, ∑ p ∈ S,
        (1 / (p.1.totient : ℝ)) * ‖Block j p‖
      ≤ ∑ j ∈ Finset.range Jr, 54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) :=
        Finset.sum_le_sum hblock_bound
    _ = (Jr : ℝ) * (54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * (1 + Real.log (N : ℝ))) * (54 * Cb * (1 + Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)) := by
        have hJrle : (Jr : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
          have hnd := LeanLab.PNTPort.BV.natLog_two_le (show 1 ≤ N by omega)
            (y := (N : ℝ)) le_rfl
          rw [hJr]; push_cast
          linarith
        apply mul_le_mul_of_nonneg_right hJrle (by positivity)
    _ = 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
    _ ≤ 5000 * Cb * (Real.log (N : ℝ)) ^ 3 *
          ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
        have hbase0 : 0 ≤ (N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp := by positivity
        have hcube : (1 + Real.log (N : ℝ)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
          have h2 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
          have hpos : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          calc (1 + Real.log (N : ℝ)) ^ 3 ≤ (2 * Real.log (N : ℝ)) ^ 3 :=
                pow_le_pow_left₀ hpos h2 3
            _ = 8 * (Real.log (N : ℝ)) ^ 3 := by ring
        have h1 : 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 ≤
            162 * Cb * (8 * (Real.log (N : ℝ)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hcube (by positivity)
        calc 162 * Cb * (1 + Real.log (N : ℝ)) ^ 3 *
              ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp)
            ≤ 162 * Cb * (8 * (Real.log (N : ℝ)) ^ 3) *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
              exact mul_le_mul_of_nonneg_right h1 hbase0
          _ = 1296 * Cb * (Real.log (N : ℝ)) ^ 3 *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by ring
          _ ≤ 5000 * Cb * (Real.log (N : ℝ)) ^ 3 *
                ((N : ℝ) / U + (N : ℝ) ^ (5 / 6 : ℝ) +
                  (N : ℝ) / (Real.log (N : ℝ)) ^ Bexp) := by
              apply mul_le_mul_of_nonneg_right ?_ hbase0
              have hl3 : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
              nlinarith

/-! ### Principal-character bad terms -/

lemma sw349_two_le_rpow_kappa2_a7m4 {N : ℕ} (hN : 4096 ≤ N) :
    (2 : ℝ) ≤ (N : ℝ) ^ kappa2 := by
  have hNr : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase : ((4096 : ℝ)) ^ kappa2 = (2 : ℝ) ^ ((12 : ℝ) * kappa2) := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
  have h1 : (4096 : ℝ) ^ kappa2 ≤ (N : ℝ) ^ kappa2 :=
    Real.rpow_le_rpow (by norm_num) hNr (by norm_num [kappa2])
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((12 : ℝ) * kappa2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    norm_num [kappa2]
  have h3 : (2 : ℝ) ^ ((12 : ℝ) * kappa2) = (4096 : ℝ) ^ kappa2 := hbase.symm
  rw [Real.rpow_one] at h2
  linarith

lemma sw349_harmonic_le_a7m4 (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simpa using h

lemma sw349_prime_recip_shift_le_a7m4 (N : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / ((m : ℝ) - 1)) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  set S := (Finset.range (N + 1)).filter Nat.Prime with hS
  have h1 : (∑ m ∈ S, (1 : ℝ) / ((m : ℝ) - 1)) ≤
      ∑ m ∈ S, 2 * ((1 : ℝ) / (m : ℝ)) := by
    apply Finset.sum_le_sum
    intro m hm
    have hmP := (Finset.mem_filter.mp hm).2
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 1)]
    have heq : 2 * ((1 : ℝ) / (m : ℝ)) * ((m : ℝ) - 1) = 2 - 2 / (m : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := hm0.ne'
      field_simp
    rw [heq]
    have h2 : 2 / (m : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hm0]
      linarith
    linarith
  calc (∑ m ∈ S, (1 : ℝ) / ((m : ℝ) - 1))
      ≤ ∑ m ∈ S, 2 * ((1 : ℝ) / (m : ℝ)) := h1
    _ = 2 * ∑ m ∈ S, (1 : ℝ) / (m : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 + Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sw349_prime_recip_le_a7m4 N

lemma sw349_pair_recip_bounds_a7m4 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) ≤
        4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) ∧
    (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) ≤
        4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hX2 : (2 : ℝ) ≤ (N : ℝ) ^ kappa2 := sw349_two_le_rpow_kappa2_a7m4 hN
  set a : ℕ := ⌈(N : ℝ) ^ kappa2⌉₊ with ha
  have hceil : (N : ℝ) ^ kappa2 ≤ (a : ℝ) := Nat.le_ceil _
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hX2 hceil
    exact_mod_cast this
  have har2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
  have hXpos : (0 : ℝ) < (N : ℝ) ^ kappa2 := by linarith
  have htail : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) ≤
      2 / (N : ℝ) ^ kappa2 := by
    have h := LeanLab.ChenExplicit.sum_inv_sq_le a (N + 1) ha2
    have hden : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hge : (N : ℝ) ^ kappa2 / 2 ≤ (a : ℝ) - 1 := by linarith
    have h1 : 1 / ((a : ℝ) - 1) ≤ 2 / (N : ℝ) ^ kappa2 := by
      rw [div_le_div_iff₀ hden hXpos]
      nlinarith
    exact le_trans h h1
  have hharm : (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) ≤
      1 + Real.log (N : ℝ) := by
    have hsub : Finset.Ico a (N + 1) ⊆ Finset.Icc 1 N := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
      omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)) (sw349_harmonic_le_a7m4 N)
  have hsubset : switchedPairsAux_a7m4 N i ⊆
      Finset.Ico a (N + 1) ×ˢ Finset.Ico a (N + 1) := by
    intro q hq
    obtain ⟨-, -, -, -, hlt, hsqrt, hκ, -, -, -, -, hprodN⟩ :=
      sw349_pair_props_a7m4 hN2 hi hq
    have hq1a : a ≤ q.1 := Nat.ceil_le.mpr hκ
    have hq2a : a ≤ q.2 := le_trans hq1a hlt.le
    have hq1N : q.1 ≤ N := by
      have h1 : q.1 * q.2 ≤ N := hprodN
      have hq2 : 1 ≤ q.2 := (sw349_pair_props_a7m4 hN2 hi hq).2.1.one_lt.le
      calc q.1 = q.1 * 1 := (Nat.mul_one q.1).symm
        _ ≤ q.1 * q.2 := Nat.mul_le_mul_left q.1 hq2
        _ ≤ N := h1
    have hq2N : q.2 ≤ N := by
      have hq1p : (0 : ℝ) < (q.1 : ℝ) := by
        exact_mod_cast (sw349_pair_props_a7m4 hN2 hi hq).1.pos
      have hle : Real.sqrt ((N : ℝ) / (q.1 : ℝ)) ≤ (N : ℝ) := by
        have hq1ge1 : (1 : ℝ) ≤ (q.1 : ℝ) := by
          exact_mod_cast (sw349_pair_props_a7m4 hN2 hi hq).1.one_lt.le
        have hdiv : (N : ℝ) / (q.1 : ℝ) ≤ (N : ℝ) := by
          rw [div_le_iff₀ hq1p]
          calc (N : ℝ) = (N : ℝ) * 1 := by ring
            _ ≤ (N : ℝ) * (q.1 : ℝ) := mul_le_mul_of_nonneg_left hq1ge1 hNpos.le
        have hsN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_iff]
          constructor
          · exact hNpos.le
          · calc (N : ℝ) = (N : ℝ) * 1 := by ring
              _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 hNpos.le
              _ = (N : ℝ) ^ 2 := by ring
        exact le_trans (Real.sqrt_le_sqrt hdiv) hsN
      have : (q.2 : ℝ) < (N : ℝ) := lt_of_lt_of_le hsqrt hle
      exact_mod_cast this.le
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hq1a, by omega⟩, Finset.mem_Ico.mpr ⟨hq2a, by omega⟩⟩
  have hprod1 : (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) ≤
      (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have : 1 ≤ x := by
        have := (Finset.mem_Ico.mp hx).1
        omega
      positivity
    have hy0 : (y : ℝ) ≠ 0 := by
      have : 1 ≤ y := by
        have := (Finset.mem_Ico.mp hy).1
        omega
      positivity
    have heq : (1 : ℝ) / ((x : ℝ) ^ 2 * (y : ℝ)) =
        (1 : ℝ) / ((x : ℝ) * (x : ℝ)) * (1 / (y : ℝ)) := by
      rw [pow_two]
      field_simp
    exact le_of_eq heq
  have hprod2 : (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) ≤
      (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((y : ℝ) * (y : ℝ))) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have : 1 ≤ x := by
        have := (Finset.mem_Ico.mp hx).1
        omega
      positivity
    have hy0 : (y : ℝ) ≠ 0 := by
      have : 1 ≤ y := by
        have := (Finset.mem_Ico.mp hy).1
        omega
      positivity
    have heq : (1 : ℝ) / ((x : ℝ) * (y : ℝ) ^ 2) =
        (1 : ℝ) / (x : ℝ) * (1 / ((y : ℝ) * (y : ℝ))) := by
      rw [pow_two]
      field_simp
    exact le_of_eq heq
  constructor
  · refine hprod1.trans ?_
    calc (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((x : ℝ) * (x : ℝ))) *
          (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / (y : ℝ))
        ≤ (2 / (N : ℝ) ^ kappa2) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul htail hharm (by positivity) (by positivity)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by
          rw [div_mul_eq_mul_div]
          have hpos : 0 < (N : ℝ) ^ kappa2 := hXpos
          gcongr <;> norm_num
  · refine hprod2.trans ?_
    calc (∑ x ∈ Finset.Ico a (N + 1), (1 : ℝ) / (x : ℝ)) *
          (∑ y ∈ Finset.Ico a (N + 1), (1 : ℝ) / ((y : ℝ) * (y : ℝ)))
        ≤ (1 + Real.log (N : ℝ)) * (2 / (N : ℝ) ^ kappa2) :=
          mul_le_mul hharm htail (by positivity) (by positivity)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by
          rw [mul_comm, div_mul_eq_mul_div]
          have hpos : 0 < (N : ℝ) ^ kappa2 := hXpos
          gcongr <;> norm_num


end LeanLab.ChenDoubleSieve.Task349
