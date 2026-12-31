import LeanLab.Cai2002.SPLIT_leaf_sum_ricci_fixed_modulus

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- Lower bound for log factorial from Stirling. -/
private theorem log_factorial_lower_k7q2 (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have h := Stirling.le_log_factorial_stirling hm0
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    norm_num
    linarith
  have h1 : 0 ≤ Real.log m / 2 := by positivity
  have h2 : 0 ≤ Real.log (2 * Real.pi) / 2 := by positivity
  linarith

/-- Upper bound for log factorial. -/
private theorem log_factorial_upper_k7q2 (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := by
  rw [← Real.sum_log_eq_log_factorial]
  calc
    ∑ n ∈ Finset.Ioc 0 m, Real.log (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc 0 m, Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
          have hnm : n ≤ m := (Finset.mem_Ioc.mp hn).2
          exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnm)
    _ = (m : ℝ) * Real.log m := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          simp

/-- Double counting identity relating floor divisions of von Mangoldt to log factorial. -/
private theorem vonMangoldt_floor_identity_k7q2 (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m,
      ArithmeticFunction.vonMangoldt n * ((m / n : ℕ) : ℝ)) =
      Real.log (m.factorial : ℝ) := by
  have hI : Finset.Ioc 0 m = Finset.Icc 1 m := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hlogeq : (∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)) =
      ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n * ((m / n : ℕ) : ℝ) := by
    calc
    ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ)
        = ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ k.divisors,
            ArithmeticFunction.vonMangoldt d := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
    _ = ∑ k ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m,
          (if d ∣ k then ArithmeticFunction.vonMangoldt d else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hset : k.divisors = (Finset.Icc 1 m).filter (fun d => d ∣ k) := by
            ext d
            constructor
            · intro hdmem
              rw [Nat.mem_divisors] at hdmem
              have hdk := hdmem.1
              have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (by omega)
              have hkd : d ≤ k := Nat.le_of_dvd (by omega) hdk
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hd1, hkd.trans hkm⟩, hdk⟩
            · intro hdmem
              obtain ⟨hdI, hdk⟩ := Finset.mem_filter.mp hdmem
              exact Nat.mem_divisors.mpr ⟨hdk, by omega⟩
          rw [hset, Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
          (if d ∣ k then ArithmeticFunction.vonMangoldt d else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.Icc 1 m,
          ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter]
          have hcard : ((Finset.Icc 1 m).filter (fun k => d ∣ k)).card = m / d := by
            have := Nat.Ioc_filter_dvd_card_eq_div m d
            rwa [hI] at this
          calc
            ∑ k ∈ (Finset.Icc 1 m).filter (fun k => d ∣ k),
                ArithmeticFunction.vonMangoldt d
                = (((Finset.Icc 1 m).filter (fun k => d ∣ k)).card : ℝ) *
                    ArithmeticFunction.vonMangoldt d := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((m / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
                  rw [hcard]
            _ = ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ) := by
                  rw [mul_comm]
  rw [← Real.sum_log_eq_log_factorial, hI]
  exact hlogeq.symm

/-- Partial sum bounds for von Mangoldt divided by n. -/
private theorem partial_sum_vonMangoldt_bounds_k7q2 (m : ℕ) (hm : 1 ≤ m) :
    Real.log m - 1 ≤ ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ Real.log m + 6 := by
  set S : ℝ := ∑ n ∈ Finset.Icc 1 m,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) with hS
  have hlogfac := vonMangoldt_floor_identity_k7q2 m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  -- pointwise floor bounds
  have hfloor_le : ∀ n ∈ Finset.Icc 1 m,
      ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [le_div_iff₀ hnpos]
    have hcast : ((m / n : ℕ) : ℝ) * n ≤ (m : ℝ) := by
      have hle : (m / n) * n ≤ m := Nat.div_mul_le_self m n
      exact_mod_cast hle
    linarith
  have hfloor_ge : ∀ n ∈ Finset.Icc 1 m,
      (m : ℝ) / (n : ℝ) - 1 ≤ ((m / n : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    -- m/n <= m/n floor + 1 because m = (m/n)*n + m%n < ((m/n)+1)*n
    have hmod : m < (m / n + 1) * n := by
      have := Nat.div_add_mod m n
      have hlt : m % n < n := Nat.mod_lt m (by omega)
      nlinarith
    have hcast : (m : ℝ) < (((m / n : ℕ) : ℝ) + 1) * (n : ℝ) := by
      exact_mod_cast hmod
    have hlt : (m : ℝ) / (n : ℝ) < ((m / n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hnpos]
      linarith
    linarith
  have hfloor_sum_le : (∑ n ∈ Finset.Icc 1 m,
      ArithmeticFunction.vonMangoldt n * ((m / n : ℕ) : ℝ)) ≤
      (m : ℝ) * S := by
    have h1 : (m : ℝ) * S = ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n * ((m : ℝ) / (n : ℝ)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      ring
    rw [h1]
    refine Finset.sum_le_sum fun n hn => ?_
    exact mul_le_mul_of_nonneg_left (hfloor_le n hn) ArithmeticFunction.vonMangoldt_nonneg
  have hfloor_sum_ge : (m : ℝ) * S - Chebyshev.psi (m : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n * ((m / n : ℕ) : ℝ) := by
    have hI : Finset.Ioc 0 m = Finset.Icc 1 m := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hpsi : Chebyshev.psi (m : ℝ) =
        ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi]
      have hfl : ⌊(m : ℝ)⌋₊ = m := by simp
      rw [hfl, hI]
    have h1 : (m : ℝ) * S = ∑ n ∈ Finset.Icc 1 m,
        ArithmeticFunction.vonMangoldt n * ((m : ℝ) / (n : ℝ)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      ring
    rw [h1, hpsi, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have h := hfloor_ge n hn
    have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    nlinarith
  have hupperS : S ≤ Real.log m + 6 := by
    have hlogup := log_factorial_upper_k7q2 m
    have hdivlog : Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := hlogup
    have hpsi := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (by positivity)
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      linarith
    have hpsi6 : Chebyshev.psi (m : ℝ) ≤ 6 * (m : ℝ) := by
      have hc : Real.log 4 + 4 ≤ 6 := by linarith
      nlinarith [hpsi]
    have hlogfac_le : Real.log (m.factorial : ℝ) + Chebyshev.psi (m : ℝ) ≤
        (m : ℝ) * (Real.log m + 6) := by nlinarith
    have hmul : (m : ℝ) * S ≤ (m : ℝ) * (Real.log m + 6) := by
      linarith [hfloor_sum_le, hlogfac, hfloor_sum_ge]
    exact le_of_mul_le_mul_left hmul hmpos
  have hlowerS : Real.log m - 1 ≤ S := by
    have hloglow := log_factorial_lower_k7q2 m hm
    have hmul : (m : ℝ) * (Real.log m - 1) ≤ (m : ℝ) * S := by
      have : (m : ℝ) * (Real.log m - 1) ≤ Real.log (m.factorial : ℝ) := by
        have : (m : ℝ) * (Real.log m - 1) = (m : ℝ) * Real.log m - m := by ring
        linarith
      linarith [hfloor_sum_le, hlogfac]
    exact le_of_mul_le_mul_left hmul hmpos
  exact ⟨hlowerS, hupperS⟩

/-- Real-variable form of the partial sum bounds for von Mangoldt divided by n. -/
private theorem real_partial_sum_vonMangoldt_bounds_k7q2 (u : ℝ) (hu : 2 ≤ u) :
    Real.log u - 2 ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ Real.log u + 6 := by
  set m : ℕ := ⌊u⌋₊ with hmdef
  have hm2 : 2 ≤ m := Nat.le_floor hu
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hlow, hup⟩ := partial_sum_vonMangoldt_bounds_k7q2 m hm1
  have hfl_le : (m : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmhalf : u / 2 ≤ (m : ℝ) := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_two]
  have hlogm_ge : Real.log u - 1 ≤ Real.log (m : ℝ) := by
    have hpos : 0 < u / 2 := by linarith
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hmhalf
    have h := Real.log_le_log hpos hmhalf
    rw [Real.log_div (by linarith) (by norm_num)] at h
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log u := by
    apply Real.log_le_log (by exact_mod_cast hm1) hfl_le
  constructor
  · linarith
  · linarith

/-- Lower bound for the von Mangoldt weight over a multiplicative band. -/
private theorem band_vonMangoldt_div_lower_k7q2 (u v : ℝ) (hv : 2 ≤ v) (hvu : v ≤ u) :
    Real.log (u / v) - 8 ≤
      ∑ n ∈ Finset.Ioc ⌊v⌋₊ ⌊u⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
  have hu : 2 ≤ u := le_trans hv hvu
  have hnv : 2 ≤ ⌊v⌋₊ := Nat.le_floor hv
  have hnu : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu
  have hle : ⌊v⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hvu
  have hlowu := (real_partial_sum_vonMangoldt_bounds_k7q2 u hu).1
  have hupv := (real_partial_sum_vonMangoldt_bounds_k7q2 v hv).2
  have hI : ∀ N : ℕ, Finset.Ioc 0 N = Finset.Icc 1 N := by
    intro N
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsplit := Finset.sum_Ioc_consecutive
    (fun k : ℕ => ArithmeticFunction.vonMangoldt k / (k : ℝ))
    (Nat.zero_le ⌊v⌋₊) hle
  rw [hI, hI] at hsplit
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
      (∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ)) +
      ∑ n ∈ Finset.Ioc ⌊v⌋₊ ⌊u⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) := hsplit.symm
  have hlog : Real.log u - Real.log v = Real.log (u / v) := by
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

/-- Orthogonality projection: summing a double character-weighted finite sum over all
Dirichlet characters modulo a prime p picks out the terms with `l * n ≡ 1`. -/
private theorem sum_chars_projection_k7q2 (p : ℕ) (hp : p.Prime)
    (S : Finset ℕ) (T : ℕ → Finset ℕ) (a : ℕ → ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ p,
        ∑ l ∈ S, ∑ n ∈ T l, a l n * χ (l : ZMod p) * χ (n : ZMod p)) =
      ((p - 1 : ℕ) : ℂ) *
        ∑ l ∈ S, ∑ n ∈ T l,
          (if ((l * n : ℕ) : ZMod p) = 1 then a l n else 0) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcomm1 : (∑ χ : DirichletCharacter ℂ p,
        ∑ l ∈ S, ∑ n ∈ T l, a l n * χ (l : ZMod p) * χ (n : ZMod p)) =
      ∑ l ∈ S, ∑ χ : DirichletCharacter ℂ p,
        ∑ n ∈ T l, a l n * χ (l : ZMod p) * χ (n : ZMod p) := by
    rw [Finset.sum_comm]
  have hcomm2 : (∑ l ∈ S, ∑ χ : DirichletCharacter ℂ p,
        ∑ n ∈ T l, a l n * χ (l : ZMod p) * χ (n : ZMod p)) =
      ∑ l ∈ S, ∑ n ∈ T l, ∑ χ : DirichletCharacter ℂ p,
        a l n * χ (l : ZMod p) * χ (n : ZMod p) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    exact Finset.sum_comm
  rw [hcomm1, hcomm2]
  have hinner : ∀ l n,
      (∑ χ : DirichletCharacter ℂ p,
        a l n * χ (l : ZMod p) * χ (n : ZMod p)) =
      a l n * (if (((l * n : ℕ) : ZMod p) = 1) then ((p - 1 : ℕ) : ℂ) else 0) := by
    intro l n
    have hχ : ∀ χ : DirichletCharacter ℂ p,
        a l n * χ (l : ZMod p) * χ (n : ZMod p) =
        a l n * χ (((l * n : ℕ) : ZMod p)) := by
      intro χ
      rw [mul_assoc, ← map_mul]
      congr 2
      push_cast
      ring
    simp_rw [hχ]
    rw [← Finset.mul_sum, DirichletCharacter.sum_characters_eq (R := ℂ) (n := p)]
    have htot : (p.totient : ℂ) = ((p - 1 : ℕ) : ℂ) := by
      rw [Nat.totient_prime hp]
    simp only [htot]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs <;> simp [mul_comm]

/-- The trivial character has norm at most one. -/
private theorem trivial_char_norm_le_one_k7q2 (p : ℕ) [NeZero p] (x : ZMod p) :
    ‖(1 : DirichletCharacter ℂ p) x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · rw [MulChar.one_apply hx]
    simp
  · rw [MulChar.map_nonunit _ hx]
    simp

/-- Norm bound for a double sum weighted by the trivial character. -/
private theorem norm_trivial_double_sum_k7q2 (p : ℕ) [NeZero p]
    (S : Finset ℕ) (T : ℕ → Finset ℕ) (a : ℕ → ℕ → ℂ) :
    ‖∑ l ∈ S, ∑ n ∈ T l,
        a l n * (1 : DirichletCharacter ℂ p) (l : ZMod p) *
          (1 : DirichletCharacter ℂ p) (n : ZMod p)‖ ≤
      ∑ l ∈ S, ∑ n ∈ T l, ‖a l n‖ := by
  calc
    ‖∑ l ∈ S, ∑ n ∈ T l,
        a l n * (1 : DirichletCharacter ℂ p) (l : ZMod p) *
          (1 : DirichletCharacter ℂ p) (n : ZMod p)‖
        ≤ ∑ l ∈ S, ‖∑ n ∈ T l,
            a l n * (1 : DirichletCharacter ℂ p) (l : ZMod p) *
              (1 : DirichletCharacter ℂ p) (n : ZMod p)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ S, ∑ n ∈ T l,
          ‖a l n * (1 : DirichletCharacter ℂ p) (l : ZMod p) *
              (1 : DirichletCharacter ℂ p) (n : ZMod p)‖ := by
        refine Finset.sum_le_sum fun l hl => norm_sum_le _ _
    _ ≤ ∑ l ∈ S, ∑ n ∈ T l, ‖a l n‖ := by
        refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_mul]
        have h1 := trivial_char_norm_le_one_k7q2 p (l : ZMod p)
        have h2 := trivial_char_norm_le_one_k7q2 p (n : ZMod p)
        calc ‖a l n‖ * ‖(1 : DirichletCharacter ℂ p) (l : ZMod p)‖ *
              ‖(1 : DirichletCharacter ℂ p) (n : ZMod p)‖
            ≤ ‖a l n‖ * 1 * 1 := by gcongr
          _ = ‖a l n‖ := by ring

/-- For a prime modulus, the primitive characters are exactly the nonprincipal ones. -/
private theorem isPrimitive_iff_ne_one_prime_k7q2 (p : ℕ) (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) : χ.IsPrimitive ↔ χ ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hprim heq
    rw [heq, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
    exact hp.ne_one hprim.symm
  · intro hne
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : χ.conductor ∣ p := DirichletCharacter.conductor_dvd_level χ
    have hcases := (Nat.dvd_prime hp).mp hdvd
    rcases hcases with h1 | hp'
    · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1) hne
    · exact hp'

private theorem count_residue_ge_k7q2 (A B : ℝ) (L p r : ℕ)
    (hA : 0 ≤ A) (hAB : A < B) (hBL : B ≤ (L : ℝ))
    (hp : 0 < p) (hr : r < p) :
    (B - A) / (p : ℝ) - 1 ≤
      (((Finset.Icc 1 L).filter (fun l : ℕ =>
          A < (l : ℝ) ∧ (l : ℝ) ≤ B ∧ l % p = r)).card : ℝ) := by
  classical
  set m : ℕ := ⌊(B - A) / (p : ℝ)⌋₊ with hm
  set T : ℕ := ⌊A⌋₊ with hT
  set s : ℕ := T + 1 with hs
  set q : ℕ := (s + p - 1 - r) / p with hq
  set l0 : ℕ := r + p * q with hl0
  have hs1 : 1 ≤ s := by omega
  have hD : p * q + (s + p - 1 - r) % p = s + p - 1 - r := by
    have := Nat.div_add_mod (s + p - 1 - r) p
    rw [hq]
    linarith [this]
  have hrem : (s + p - 1 - r) % p ≤ p - 1 := by
    have := Nat.mod_lt (s + p - 1 - r) hp
    omega
  have hAmid : A < (s : ℝ) := by
    have h2 : A < (T : ℝ) + 1 := Nat.lt_floor_add_one A
    have hs' : (s : ℝ) = (T : ℝ) + 1 := by rw [hs]; push_cast; ring
    rw [hs']
    exact h2
  have hl0_ge_s : s ≤ l0 := by
    rcases lt_or_ge r s with hrs | hrs
    · have hDr : s + p - 1 - r = (s - r) + (p - 1) := by omega
      have hq' : p * q = (s + p - 1 - r) - (s + p - 1 - r) % p := by omega
      have : s - r ≤ p * q := by omega
      omega
    · have : s ≤ r := hrs
      omega
  have hl0_le : l0 ≤ s + p - 1 := by
    have hp_le : p * q ≤ s + p - 1 - r := by omega
    omega
  have hl0_mod : l0 % p = r := by
    rw [hl0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hl0_pos : A < (l0 : ℝ) := lt_of_lt_of_le hAmid (by exact_mod_cast hl0_ge_s)
  have hmp : ((m * p : ℕ) : ℝ) ≤ B - A := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hnonneg : 0 ≤ (B - A) / (p : ℝ) :=
      div_nonneg (le_of_lt (sub_pos.mpr hAB)) (le_of_lt hpR)
    have hfl : (m : ℝ) ≤ (B - A) / (p : ℝ) := Nat.floor_le hnonneg
    have hmul : (m : ℝ) * (p : ℝ) ≤ B - A := by
      have := mul_le_mul_of_nonneg_right hfl (le_of_lt hpR)
      rw [div_mul_cancel₀ _ (ne_of_gt hpR)] at this
      exact this
    push_cast
    exact hmul
  let f : ℕ → ℕ := fun k => l0 + k * p
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    have h1 : a * p = b * p := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_right hp h1
  have hsubset : (Finset.range m).image f ⊆
      (Finset.Icc 1 L).filter (fun l : ℕ =>
          A < (l : ℝ) ∧ (l : ℝ) ≤ B ∧ l % p = r) := by
    intro l hl
    rw [Finset.mem_image] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hAk : A < (f k : ℝ) := by
      have : l0 ≤ f k := by simp [f]
      exact lt_of_lt_of_le hl0_pos (by exact_mod_cast this)
    have hBk : (f k : ℝ) ≤ B := by
      have hk1 : k ≤ m - 1 := by omega
      have hkp : k * p ≤ (m - 1) * p := Nat.mul_le_mul_right p hk1
      have hfk : f k ≤ l0 + (m - 1) * p := by
        simp only [f]
        exact Nat.add_le_add_left hkp l0
      have hl0l : l0 ≤ T + p := by omega
      have hfk2 : f k ≤ T + m * p := by
        have h2 : l0 + (m - 1) * p ≤ (T + p) + (m - 1) * p :=
          Nat.add_le_add_right hl0l _
        have hpm : p + (m - 1) * p = m * p := by
          calc p + (m - 1) * p = 1 * p + (m - 1) * p := by rw [one_mul]
            _ = (1 + (m - 1)) * p := by rw [← Nat.add_mul]
            _ = m * p := by rw [show 1 + (m - 1) = m by omega]
        calc f k ≤ (T + p) + (m - 1) * p := le_trans hfk h2
          _ = T + (p + (m - 1) * p) := by omega
          _ = T + m * p := by rw [hpm]
      have hTle : (T : ℝ) ≤ A := Nat.floor_le (by linarith)
      have hfk3 : (f k : ℝ) ≤ A + (m * p : ℕ) := by
        have : (f k : ℝ) ≤ (T : ℝ) + (m * p : ℕ) := by exact_mod_cast hfk2
        linarith
      linarith
    have hmod : f k % p = r := by
      simp only [f]
      have : l0 + k * p = r + p * (q + k) := by
        simp only [l0]; ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hfk1 : 1 ≤ f k := by
      have : (0 : ℝ) < (f k : ℝ) := lt_of_le_of_lt hA hAk
      exact_mod_cast this
    have hfkL : f k ≤ L := by
      have hR : (f k : ℝ) ≤ (L : ℝ) := le_trans hBk hBL
      exact_mod_cast hR
    exact ⟨⟨hfk1, hfkL⟩, hAk, hBk, hmod⟩
  have hcard : m ≤ ((Finset.Icc 1 L).filter (fun l : ℕ =>
          A < (l : ℝ) ∧ (l : ℝ) ≤ B ∧ l % p = r)).card := by
    rw [← Finset.card_range m, ← Finset.card_image_of_injective (Finset.range m) hf_inj]
    exact Finset.card_le_card hsubset
  have hmreal : ((m : ℕ) : ℝ) ≤ ((((Finset.Icc 1 L).filter (fun l : ℕ =>
          A < (l : ℝ) ∧ (l : ℝ) ≤ B ∧ l % p = r)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hxm : (B - A) / (p : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- A constant is eventually below any positive real power. -/
private theorem eventually_const_le_rpow_k7q2 (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ δ :=
  (tendsto_rpow_atTop hδ).eventually (Filter.eventually_ge_atTop C)

/-- A constant times a power of log is eventually below any larger real power. -/
private theorem eventually_const_mul_log_rpow_le_rpow_k7q2
    (C s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ s ≤ x ^ δ := by
  by_cases hC : C ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hpow : 0 ≤ (Real.log x) ^ s := Real.rpow_nonneg hlog s
    have hleft : C * (Real.log x) ^ s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hpow
    have hright : 0 ≤ x ^ δ := Real.rpow_nonneg (by linarith) δ
    linarith
  · have hCpos : 0 < C := lt_of_not_ge hC
    have hs1 : 0 < s + 1 := by linarith
    set ε : ℝ := δ / (s + 1) with hεdef
    have hε : 0 < ε := div_pos hδ hs1
    have hεpowpos : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
    have hδ2 : 0 < δ - ε * s := by
      have hEq : δ - ε * s = δ / (s + 1) := by
        rw [hεdef]
        field_simp [ne_of_gt hs1]
        ring
      rw [hEq]
      positivity
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      eventually_const_le_rpow_k7q2 (C / ε ^ s) (δ - ε * s) hδ2] with x hx h2
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
    have hpow_le : (Real.log x) ^ s ≤ (x ^ ε / ε) ^ s :=
      Real.rpow_le_rpow hlog hlog_le hs
    have hsplit : (x ^ ε / ε) ^ s = x ^ (ε * s) / ε ^ s := by
      rw [Real.div_rpow (Real.rpow_nonneg hx0.le ε) hε.le s,
        ← Real.rpow_mul hx0.le ε s]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le (ε * s))
    have hright : x ^ (δ - ε * s) * x ^ (ε * s) = x ^ δ := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc
      C * (Real.log x) ^ s
          ≤ C * (x ^ ε / ε) ^ s :=
            mul_le_mul_of_nonneg_left hpow_le hCpos.le
      _ = C * (x ^ (ε * s) / ε ^ s) := by rw [hsplit]
      _ = (C / ε ^ s) * x ^ (ε * s) := by ring
      _ ≤ x ^ δ := by rw [← hright]; exact hmul

/-- Bound the von Mangoldt sum over a windowed set of n by the window length. -/
private theorem sum_N_vonMangoldt_le_k7q2
    (N : ℕ → Finset ℕ) (x : ℝ) (hxB : 1 ≤ x) (l : ℕ) (hl : 1 ≤ l)
    (hNsub : ∀ n, n ∈ N l → ((l * n : ℕ) : ℝ) ≤ 7 * x / 4) :
    ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n ≤
      (7 * x / (4 * (l : ℝ)) + 1) * Real.log (7 * x / 4) := by
  classical
  have hxpos : 0 < x := by linarith
  have hBpos : 0 < 7 * x / 4 := by positivity
  have hBge1 : 1 ≤ 7 * x / 4 := by linarith
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  -- every n in N l lies in Icc 0 floor(7x/(4l))
  have hsub : N l ⊆ Finset.Icc 0 ⌊7 * x / (4 * (l : ℝ))⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc]
    have hle : ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 := hNsub n hn
    have hcast : (l : ℝ) * (n : ℝ) ≤ 7 * x / 4 := by
      push_cast at hle
      simpa only [mul_comm] using hle
    have hdiv : (n : ℝ) ≤ 7 * x / (4 * (l : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * l)]
      nlinarith
    exact ⟨Nat.zero_le n, Nat.le_floor hdiv⟩
  have hcard : (N l).card ≤ ⌊7 * x / (4 * (l : ℝ))⌋₊ + 1 := by
    calc (N l).card ≤ (Finset.Icc 0 ⌊7 * x / (4 * (l : ℝ))⌋₊).card :=
          Finset.card_le_card hsub
      _ = ⌊7 * x / (4 * (l : ℝ))⌋₊ + 1 := by
          rw [Nat.card_Icc]
          simp
  have hpoint : ∀ n ∈ N l, ArithmeticFunction.vonMangoldt n ≤ Real.log (7 * x / 4) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [ArithmeticFunction.vonMangoldt_apply_one]
      exact Real.log_nonneg hBge1
    · have hn1 : 1 ≤ n := by omega
      have hle := ArithmeticFunction.vonMangoldt_le_log (n := n)
      have hle_n : (n : ℝ) ≤ 7 * x / 4 := by
        have h := hNsub n hn
        have h1 : (l : ℝ) * (n : ℝ) ≤ 7 * x / 4 := by
          push_cast at h
          simpa only [mul_comm] using h
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        calc (n : ℝ) = 1 * (n : ℝ) := by ring
          _ ≤ (l : ℝ) * (n : ℝ) := by gcongr
          _ ≤ 7 * x / 4 := h1
      have hlog := Real.log_le_log (by exact_mod_cast hn1) hle_n
      linarith
  calc
    ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ N l, Real.log (7 * x / 4) :=
          Finset.sum_le_sum hpoint
    _ = ((N l).card : ℝ) * Real.log (7 * x / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊7 * x / (4 * (l : ℝ))⌋₊ + 1 : ℕ) : ℝ) * Real.log (7 * x / 4) := by
          have hcl : ((N l).card : ℝ) ≤
              ((⌊7 * x / (4 * (l : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcl (Real.log_nonneg hBge1)
    _ ≤ (7 * x / (4 * (l : ℝ)) + 1) * Real.log (7 * x / 4) := by
          have hfl : (⌊7 * x / (4 * (l : ℝ))⌋₊ : ℝ) ≤ 7 * x / (4 * (l : ℝ)) :=
            Nat.floor_le (by positivity)
          have : ((⌊7 * x / (4 * (l : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤
              7 * x / (4 * (l : ℝ)) + 1 := by
            push_cast
            linarith
          exact mul_le_mul_of_nonneg_right this (Real.log_nonneg hBge1)

/-- Chebyshev bound for a von Mangoldt sum over a multiplicative band. -/
private theorem band_vonMangoldt_le_k7q2
    (x a b : ℝ) (hx0 : 0 ≤ x) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊,
        ArithmeticFunction.vonMangoldt n ≤ 6 * x ^ b := by
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx0 a
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx0 b
  have hsub : Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ ⊆ Finset.Ioc 0 ⌊x ^ b⌋₊ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨by omega, hn.2⟩
  have hsum : ∑ n ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊,
        ArithmeticFunction.vonMangoldt n ≤ Chebyshev.psi (x ^ b) := by
    rw [Chebyshev.psi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi := Chebyshev.psi_le_const_mul_self (x := x ^ b) hxb
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    linarith
  have h6 : Real.log 4 + 4 ≤ 6 := by linarith
  have : (Real.log 4 + 4) * x ^ b ≤ 6 * x ^ b :=
    mul_le_mul_of_nonneg_right h6 hxb
  linarith

/-- Double counting the windowed residue-1 weight in the band. -/
private theorem band_weight_double_count_k7q2
    (x : ℝ) (a b : ℝ) (p L : ℕ) :
    (∑ l ∈ Finset.Icc 1 L,
        ∑ n ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter (fun n =>
          (3 * x / 4 < ((l * n : ℕ) : ℝ)) ∧
            (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1),
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊,
        ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 L).filter (fun l =>
            3 * x / 4 < ((l * n : ℕ) : ℝ) ∧
              (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1)).card : ℝ) := by
  classical
  have h1 : (∑ l ∈ Finset.Icc 1 L,
        ∑ n ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter (fun n =>
          (3 * x / 4 < ((l * n : ℕ) : ℝ)) ∧
            (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1),
          ArithmeticFunction.vonMangoldt n) =
      ∑ l ∈ Finset.Icc 1 L,
        ∑ n ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊,
          if (3 * x / 4 < ((l * n : ℕ) : ℝ)) ∧
              (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1
          then ArithmeticFunction.vonMangoldt n else 0 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    exact Finset.sum_filter _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_filter]
  calc
    ∑ l ∈ (Finset.Icc 1 L).filter (fun l =>
        3 * x / 4 < ((l * n : ℕ) : ℝ) ∧
          (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1),
        ArithmeticFunction.vonMangoldt n
        = (((Finset.Icc 1 L).filter (fun l =>
            3 * x / 4 < ((l * n : ℕ) : ℝ) ∧
              (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1)).card : ℝ) *
            ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 L).filter (fun l =>
            3 * x / 4 < ((l * n : ℕ) : ℝ) ∧
              (((l * n : ℕ) : ℝ) ≤ 7 * x / 4) ∧ (l * n) % p = 1)).card : ℝ) := by
          rw [mul_comm]

/-- A nonzero von Mangoldt value is at least log 2. -/
private theorem log_two_le_vonMangoldt_k7q2 {n : ℕ}
    (hn : ArithmeticFunction.vonMangoldt n ≠ 0) :
    Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hn
  have hmin := Nat.minFac_prime hn1
  rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin.two_le)



private theorem zmod_eq_one_of_mod_one_k7q2 {p a : ℕ} (hp : 1 < p) (h : a % p = 1) :
    (a : ZMod p) = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hp]

set_option maxHeartbeats 2000000 in
/-- Core counterexample lower bound: for a band `(x^a, x^b]` of von Mangoldt
weights and a prime `p` near `x^{1/3}`, there is a coefficient function `g`
supported above `x^{2/7+1/100}` whose primitive-character sum is at least
`K x / (log x)^6`. -/
private theorem core_lower_k7q2
    (p : ℕ) (hp : p.Prime) (x a b K : ℝ) (hx4 : 4 ≤ x)
    (hp_lo : x ^ (1 / 3 : ℝ) / 2 ≤ (p : ℝ))
    (hp_hi : (p : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ))
    (ha : 0 < a) (hab : a < b) (hxa2 : 2 ≤ x ^ a)
    (h_b_lt : x ^ b < x ^ (1 / 3 : ℝ) / 2)
    (h_supp : x ^ ((2 : ℝ) / 7 + 1 / 100) < (3 * x / 4) / x ^ b)
    (h_upperL : (7 * x / 4) / x ^ a + 1 ≤ x ^ (99 / 100 : ℝ))
    (h_Ubound : 5 * x ^ b * Real.log (7 * x / 4) ≤
      ((x ^ (1 / 3 : ℝ) / 2) - 1) * Real.log 2 / 2)
    (h_weight : 16 ≤ (b - a) * Real.log x)
    (h_error : 6 * x ^ b ≤ (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x)
    (h_cmp : K < (b - a) / 64 * (Real.log x) ^ (7 : ℕ))
    (N : ℕ → Finset ℕ)
    (hNsub : ∀ l n, n ∈ N l →
      3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 7 * x / 4)
    (hNband : ∀ (l n : ℕ), x ^ a < (n : ℝ) → (n : ℝ) ≤ x ^ b →
      3 * x / 4 < ((l * n : ℕ) : ℝ) → ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 →
      n ∈ N l) :
    ∃ g : ℕ → ℝ, (∀ l, |g l| ≤ 1) ∧
      (∀ l : ℕ, (l : ℝ) ≤ x ^ ((2 : ℝ) / 7 + 1 / 100) → g l = 0) ∧
      K * x / (Real.log x) ^ (6 : ℕ) <
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter
            (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ Finset.Icc 1 ⌊x ^ (99 / 100 : ℝ)⌋₊,
            (g l : ℂ) * χ (l : ZMod p) *
              ∑ n ∈ N l,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod p)‖ := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpRpos : (0 : ℝ) < p := by linarith
  set L : ℕ := ⌊x ^ (99 / 100 : ℝ)⌋₊ with hL
  set Z : ℝ := 3 * x / 4 with hZ
  set Ztop : ℝ := 7 * x / 4 with hZtop
  have hLle : (L : ℝ) ≤ x ^ (99 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hLpos : 0 < L := by
    have : (1 : ℝ) ≤ x ^ (99 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have : 1 ≤ ⌊x ^ (99 / 100 : ℝ)⌋₊ := Nat.le_floor (by linarith)
    omega
  set band : Finset ℕ := Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ with hband
  have hband_lower : ∀ n ∈ band, x ^ a < (n : ℝ) := by
    intro n hn
    rw [hband, Finset.mem_Ioc] at hn
    have hlt : x ^ a < ((⌊x ^ a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn1 : (⌊x ^ a⌋₊ : ℕ) + 1 ≤ n := by omega
    have hcast : ((⌊x ^ a⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hband_upper : ∀ n ∈ band, (n : ℝ) ≤ x ^ b := by
    intro n hn
    rw [hband, Finset.mem_Ioc] at hn
    have hle : (n : ℝ) ≤ (⌊x ^ b⌋₊ : ℝ) := by exact_mod_cast hn.2
    exact le_trans hle (Nat.floor_le (Real.rpow_nonneg hx0.le _))
  have hband_pos : ∀ n ∈ band, 0 < n := by
    intro n hn
    have h1 := hband_lower n hn
    have hxa2' : (0 : ℝ) < (n : ℝ) := lt_trans (by linarith [hxa2]) h1
    exact_mod_cast hxa2'
  -- define the residue-1 band weight W and the indicator g
  set W : ℕ → ℝ := fun l =>
    ∑ n ∈ band.filter (fun n => Z < ((l * n : ℕ) : ℝ) ∧
      ((l * n : ℕ) : ℝ) ≤ Ztop ∧ (l * n) % p = 1),
      ArithmeticFunction.vonMangoldt n with hW
  set g : ℕ → ℝ := fun l => if 0 < W l then 1 else 0 with hg
  have hW_nonneg : ∀ l, 0 ≤ W l := by
    intro l
    simp only [hW]
    exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hg_abs : ∀ l, |g l| ≤ 1 := by
    intro l
    simp only [hg]
    split_ifs <;> norm_num
  have hW_pos_iff : ∀ l, g l = 1 ↔ 0 < W l := by
    intro l
    simp only [hg]
    by_cases h : 0 < W l <;> simp [h]
  -- support property
  have hsupp : ∀ l : ℕ, (l : ℝ) ≤ x ^ ((2 : ℝ) / 7 + 1 / 100) → g l = 0 := by
    intro l hl
    by_contra hne
    have hgl : 0 < W l := by
      have : g l ≠ 0 := hne
      rw [hg] at this
      by_contra hW
      push_neg at hW
      simp [hW] at this
    have hpos := (Finset.sum_pos_iff_of_nonneg
      (s := band.filter (fun n => Z < ((l * n : ℕ) : ℝ) ∧
        ((l * n : ℕ) : ℝ) ≤ Ztop ∧ (l * n) % p = 1))
      (f := fun n => ArithmeticFunction.vonMangoldt n)
      (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)).mp (by simpa only [hW] using hgl)
    obtain ⟨n, hnmem, hΛpos⟩ := hpos
    rw [Finset.mem_filter] at hnmem
    obtain ⟨hnband, hnwin⟩ := hnmem
    obtain ⟨hZlt, hZle, hmod⟩ := hnwin
    have hnle : (n : ℝ) ≤ x ^ b := hband_upper n hnband
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hband_pos n hnband
    have hZpos : 0 < Z := by rw [hZ]; positivity
    have hfrac : Z / x ^ b ≤ Z / (n : ℝ) := by
      exact div_le_div_of_nonneg_left hZpos.le hnpos hnle
    have hZlt' : Z / (n : ℝ) < (l : ℝ) := by
      rw [div_lt_iff₀ hnpos]
      have h := hZlt
      push_cast at h
      linarith
    have : x ^ ((2 : ℝ) / 7 + 1 / 100) < (l : ℝ) :=
      lt_of_lt_of_le h_supp (le_trans hfrac hZlt'.le)
    linarith
  -- key facts about W and g
  have hW_band_bound : ∀ l, 0 < W l → ∃ n ∈ band,
      Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧ (l * n) % p = 1 ∧
      ArithmeticFunction.vonMangoldt n ≠ 0 := by
    intro l hl
    have hpos := (Finset.sum_pos_iff_of_nonneg
      (s := band.filter (fun n => Z < ((l * n : ℕ) : ℝ) ∧
        ((l * n : ℕ) : ℝ) ≤ Ztop ∧ (l * n) % p = 1))
      (f := fun n => ArithmeticFunction.vonMangoldt n)
      (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)).mp (by simpa only [hW] using hl)
    obtain ⟨n, hnmem, hΛpos⟩ := hpos
    rw [Finset.mem_filter] at hnmem
    exact ⟨n, hnmem.1, hnmem.2.1, hnmem.2.2.1, hnmem.2.2.2, ne_of_gt hΛpos⟩
  have hg_l_lower : ∀ l, 0 < W l → Z / x ^ b ≤ (l : ℝ) := by
    intro l hl
    obtain ⟨n, hnband, hZlt, -, -, -⟩ := hW_band_bound l hl
    have hnle : (n : ℝ) ≤ x ^ b := hband_upper n hnband
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hband_pos n hnband
    have hZpos : 0 < Z := by rw [hZ]; positivity
    have hfrac : Z / x ^ b ≤ Z / (n : ℝ) :=
      div_le_div_of_nonneg_left hZpos.le hnpos hnle
    have hZlt' : Z / (n : ℝ) < (l : ℝ) := by
      rw [div_lt_iff₀ hnpos]
      have h := hZlt
      push_cast at h
      linarith
    exact le_trans hfrac hZlt'.le
  have hg_l_low : ∀ l, 0 < W l → 0 < (l : ℝ) := by
    intro l hl
    have hZb : 0 < Z / x ^ b := by
      rw [hZ]; positivity
    have h1 := hg_l_lower l hl
    linarith
  have hg_l_pos_int : ∀ l, 0 < W l → 1 ≤ l := by
    intro l hl
    have h := hg_l_low l hl
    exact_mod_cast h
  -- V and A
  set V : ℕ → ℝ := fun l =>
    ∑ n ∈ N l, if ((l * n : ℕ) : ZMod p) = 1 then
      ArithmeticFunction.vonMangoldt n else 0 with hV
  set A : ℝ := ∑ l ∈ Finset.Icc 1 L, g l * V l with hA
  have hV_nonneg : ∀ l, 0 ≤ V l := by
    intro l
    simp only [hV]
    exact Finset.sum_nonneg (fun n _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
  have hW_le_V : ∀ l, 0 < W l → W l ≤ V l := by
    intro l hl
    simp only [hW, hV]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    obtain ⟨hnband, hZlt, hZle, hmod⟩ := hn
    exact ⟨hNband l n (hband_lower n hnband) (hband_upper n hnband) hZlt hZle,
      zmod_eq_one_of_mod_one_k7q2 hp.one_lt hmod⟩
  have hA_nonneg : 0 ≤ A := by
    simp only [hA]
    refine Finset.sum_nonneg fun l hl => ?_
    have hgl : 0 ≤ g l := by simp only [hg]; split_ifs <;> norm_num
    exact mul_nonneg hgl (hV_nonneg l)
  -- lower bound on A via double counting
  have hA_ge_T : ∑ l ∈ Finset.Icc 1 L, W l ≤ A := by
    have h1 : ∑ l ∈ Finset.Icc 1 L, W l ≤ ∑ l ∈ Finset.Icc 1 L, g l * V l := by
      refine Finset.sum_le_sum fun l hl => ?_
      by_cases h : 0 < W l
      · have hg1 : g l = 1 := (hW_pos_iff l).mpr h
        rw [hg1]
        simpa using hW_le_V l h
      · have hWzero : W l = 0 := le_antisymm (not_lt.mp h) (hW_nonneg l)
        rw [hWzero]
        have hgl : 0 ≤ g l := by simp only [hg]; split_ifs <;> norm_num
        exact mul_nonneg hgl (hV_nonneg l)
    simpa only [hA] using h1
  have hW_identity : ∀ l, 0 < W l → (l : ℝ) ≤ (L : ℝ) := by
    intro l hl
    obtain ⟨n, hnband, hZlt, hZle, -, -⟩ := hW_band_bound l hl
    have hnlow := hband_lower n hnband
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hband_pos n hnband
    have hZtop_pos : 0 < Ztop := by rw [hZtop]; positivity
    have hcast : (l : ℝ) * (n : ℝ) ≤ Ztop := by
      have h := hZle
      push_cast at h
      simpa only [mul_comm] using h
    have hl_le : (l : ℝ) ≤ Ztop / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]; nlinarith
    have hratio : Ztop / (n : ℝ) ≤ Ztop / x ^ a :=
      div_le_div_of_nonneg_left hZtop_pos.le (by linarith [hxa2]) hnlow.le
    have hupper : Ztop / x ^ a ≤ x ^ (99 / 100 : ℝ) - 1 := by linarith [h_upperL]
    have hfl : x ^ (99 / 100 : ℝ) - 1 < (L : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (99 / 100 : ℝ))
      rw [hL]
      linarith
    linarith
  have hW_sum_eq : ∑ l ∈ Finset.Icc 1 L, W l =
      ∑ l ∈ Finset.Icc 1 L,
        ∑ n ∈ band.filter (fun n => Z < ((l * n : ℕ) : ℝ) ∧
          ((l * n : ℕ) : ℝ) ≤ Ztop ∧ (l * n) % p = 1),
          ArithmeticFunction.vonMangoldt n := by
    rfl
  have hW_nonzero_support : ∀ l, W l ≠ 0 → l ∈ Finset.Icc 1 L := by
    intro l hne
    have hlpos : 0 < W l := lt_of_le_of_ne (hW_nonneg l) (Ne.symm hne)
    have h1 : 1 ≤ l := hg_l_pos_int l hlpos
    have h2 : l ≤ L := by exact_mod_cast hW_identity l hlpos
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  -- double counting gives the lower bound on the total band weight
  have hdouble : ∑ l ∈ Finset.Icc 1 L, W l =
      ∑ n ∈ band, ArithmeticFunction.vonMangoldt n *
        (((Finset.Icc 1 L).filter (fun l =>
          Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
            (l * n) % p = 1)).card : ℝ) := by
    have h := band_weight_double_count_k7q2 x a b p L
    rw [hZ, hZtop]
    simpa only [hW] using h
  have hTlower : (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x ≤
      ∑ l ∈ Finset.Icc 1 L, W l := by
    rw [hdouble]
    have hcount : ∀ n ∈ band,
        x / ((n : ℝ) * (p : ℝ)) - 1 ≤
          (((Finset.Icc 1 L).filter (fun l : ℕ =>
            Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
              (l * n) % p = 1)).card : ℝ) := by
      intro n hn
      have hnlow : x ^ a < (n : ℝ) := hband_lower n hn
      have hnup : (n : ℝ) ≤ x ^ b := hband_upper n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hband_pos n hn
      have hn_ne : n ≠ 0 := ne_of_gt (hband_pos n hn)
      have hn_lt_p : n < p := by
        have h1 : (n : ℝ) < x ^ (1 / 3 : ℝ) / 2 := lt_of_le_of_lt hnup h_b_lt
        have h2 : x ^ (1 / 3 : ℝ) / 2 ≤ (p : ℝ) := hp_lo
        exact_mod_cast (lt_of_lt_of_le h1 h2)
      have hcop : Nat.Coprime n p :=
        Nat.coprime_comm.mp (Nat.coprime_of_lt_prime hn_ne hn_lt_p hp)
      have hZpos : 0 < Z := by rw [hZ]; positivity
      have hZtpos : 0 < Ztop := by rw [hZtop]; positivity
      have hA0 : 0 ≤ Z / (n : ℝ) := div_nonneg hZpos.le hnpos.le
      have hAB : Z / (n : ℝ) < Ztop / (n : ℝ) := by
        apply div_lt_div_of_pos_right _ hnpos
        rw [hZ, hZtop]; linarith
      have hBL : Ztop / (n : ℝ) ≤ (L : ℝ) := by
        have h1 : Ztop / (n : ℝ) ≤ Ztop / x ^ a :=
          div_le_div_of_nonneg_left hZtpos.le (by linarith [hxa2]) hnlow.le
        have h2 : Ztop / x ^ a ≤ x ^ (99 / 100 : ℝ) - 1 := by linarith [h_upperL]
        have hfl : x ^ (99 / 100 : ℝ) - 1 < (L : ℝ) := by
          have := Nat.lt_floor_add_one (x ^ (99 / 100 : ℝ))
          rw [hL]
          linarith
        linarith
      -- choose the residue r = n^{-1} mod p
      set r : ℕ := ((n : ZMod p)⁻¹).val with hrdef
      have hr_lt : r < p := ZMod.val_lt _
      have hrn : (r * n) % p = 1 := by
        have hcast : ((r * n : ℕ) : ZMod p) = 1 := by
          push_cast
          have hrv : (r : ZMod p) = (n : ZMod p)⁻¹ := by
            rw [hrdef]
            exact ZMod.natCast_zmod_val _
          rw [hrv]
          have hn_ne_z : (n : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
            have := Nat.le_of_dvd (by omega) hdvd
            omega
          exact inv_mul_cancel₀ hn_ne_z
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hcast
        rw [Nat.mod_eq_of_lt hp.one_lt] at hcast
        exact hcast
      have hc := count_residue_ge_k7q2 (Z / (n : ℝ)) (Ztop / (n : ℝ)) L p r
        hA0 hAB hBL hp.pos hr_lt
      have hdiff : Ztop / (n : ℝ) - Z / (n : ℝ) = x / (n : ℝ) := by
        rw [hZ, hZtop]; field_simp; ring
      rw [hdiff] at hc
      have hre : (x / (n : ℝ)) / (p : ℝ) - 1 =
          x / ((n : ℝ) * (p : ℝ)) - 1 := by
        field_simp
      rw [hre] at hc
      -- compare the count set with the target window set
      have hsub_count : (Finset.Icc 1 L).filter (fun l : ℕ =>
          Z / (n : ℝ) < (l : ℝ) ∧ (l : ℝ) ≤ Ztop / (n : ℝ) ∧ l % p = r) ⊆
          (Finset.Icc 1 L).filter (fun l : ℕ =>
            Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
              (l * n) % p = 1) := by
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        obtain ⟨hlI, hA, hB, hmod⟩ := hl
        refine ⟨hlI, ?_, ?_, ?_⟩
        · have h1 := (div_lt_iff₀ hnpos).mp hA
          push_cast
          linarith
        · have h1 := (le_div_iff₀ hnpos).mp hB
          push_cast
          linarith
        · rw [Nat.mul_mod, hmod, Nat.mul_mod_mod]
          exact hrn
      have hcardle := Finset.card_le_card hsub_count
      have hcardleR : (((Finset.Icc 1 L).filter (fun l : ℕ =>
          Z / (n : ℝ) < (l : ℝ) ∧ (l : ℝ) ≤ Ztop / (n : ℝ) ∧ l % p = r)).card : ℝ) ≤
          (((Finset.Icc 1 L).filter (fun l : ℕ =>
            Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
              (l * n) % p = 1)).card : ℝ) := by exact_mod_cast hcardle
      linarith
    have hsumge : ∑ n ∈ band,
        ArithmeticFunction.vonMangoldt n * (x / ((n : ℝ) * (p : ℝ)) - 1) ≤
        ∑ n ∈ band, ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 L).filter (fun l : ℕ =>
            Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
              (l * n) % p = 1)).card : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      exact mul_le_mul_of_nonneg_left (hcount n hn) ArithmeticFunction.vonMangoldt_nonneg
    -- evaluate the left side
    have hsplit : ∑ n ∈ band,
        ArithmeticFunction.vonMangoldt n * (x / ((n : ℝ) * (p : ℝ)) - 1) =
        (x / (p : ℝ)) * (∑ n ∈ band,
          ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
        ∑ n ∈ band, ArithmeticFunction.vonMangoldt n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnpos : (n : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (hband_pos n hn))
      have hpRne : (p : ℝ) ≠ 0 := ne_of_gt hpRpos
      field_simp [hnpos, hpRne]
    -- band weight lower bound
    have hxa_le_xb : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx1 hab.le
    have hbandw := band_vonMangoldt_div_lower_k7q2 (x ^ b) (x ^ a) hxa2 hxa_le_xb
    have hlogratio : Real.log (x ^ b / x ^ a) - 8 =
        (b - a) * Real.log x - 8 := by
      rw [Real.log_div (Real.rpow_pos_of_pos hx0 b).ne'
        (Real.rpow_pos_of_pos hx0 a).ne',
        Real.log_rpow hx0, Real.log_rpow hx0]
      ring
    have hhalf : (b - a) / 2 * Real.log x ≤
        ∑ n ∈ band, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
      have hbapos : 0 < b - a := by linarith
      have hbandw' : (b - a) * Real.log x - 8 ≤
          ∑ n ∈ band, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
        rw [hlogratio] at hbandw
        exact hbandw
      have hxlog : (b - a) / 2 * Real.log x ≤ (b - a) * Real.log x - 8 := by
        have h2 : (b - a) / 2 * Real.log x = ((b - a) * Real.log x) / 2 := by ring
        rw [h2]
        linarith [h_weight]
      linarith
    have herr := band_vonMangoldt_le_k7q2 x a b hx0.le hab.le
    -- x/p >= x^(2/3)/2
    have hxpow : x / (p : ℝ) ≥ x ^ ((2 : ℝ) / 3) / 2 := by
      have hxp : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      have h13pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
      have hdiv : x / x ^ ((1 : ℝ) / 3) = x ^ ((2 : ℝ) / 3) := by
        field_simp [h13pos.ne']
        linarith [hxp]
      calc x / (p : ℝ) ≥ x / (2 * x ^ ((1 : ℝ) / 3)) := by
            gcongr
        _ = x ^ ((2 : ℝ) / 3) / 2 := by
            rw [← hdiv]; field_simp
    have hstep1 : x / (p : ℝ) * ((b - a) / 2 * Real.log x) ≥
        (b - a) / 4 * x ^ ((2 : ℝ) / 3) * Real.log x := by
      have hlogpos : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hbapos : 0 < b - a := by linarith
      have hmulexp : 0 ≤ (b - a) / 2 * Real.log x :=
        mul_nonneg (div_nonneg hbapos.le (by norm_num)) hlogpos
      have hmul := mul_le_mul_of_nonneg_right hxpow hmulexp
      calc x / (p : ℝ) * ((b - a) / 2 * Real.log x)
          ≥ (x ^ ((2 : ℝ) / 3) / 2) * ((b - a) / 2 * Real.log x) := hmul
        _ = (b - a) / 4 * x ^ ((2 : ℝ) / 3) * Real.log x := by ring
    have hstep2 : ∑ n ∈ band, ArithmeticFunction.vonMangoldt n ≤
        (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x := by
      linarith [herr, h_error]
    calc (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x
        = (b - a) / 4 * x ^ ((2 : ℝ) / 3) * Real.log x -
          (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x := by ring
      _ ≤ (x / (p : ℝ)) * (∑ n ∈ band,
            ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
          ∑ n ∈ band, ArithmeticFunction.vonMangoldt n := by
            have h1 : (b - a) / 4 * x ^ ((2 : ℝ) / 3) * Real.log x ≤
                x / (p : ℝ) * ((b - a) / 2 * Real.log x) := hstep1
            have h2 : (b - a) / 2 * Real.log x ≤
                ∑ n ∈ band, ArithmeticFunction.vonMangoldt n / (n : ℝ) := hhalf
            have h3 : (x / (p : ℝ)) * ((b - a) / 2 * Real.log x) ≤
                (x / (p : ℝ)) * (∑ n ∈ band,
                  ArithmeticFunction.vonMangoldt n / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hx0.le hpRpos.le)
            linarith
      _ = ∑ n ∈ band,
            ArithmeticFunction.vonMangoldt n * (x / ((n : ℝ) * (p : ℝ)) - 1) :=
            hsplit.symm
      _ ≤ ∑ n ∈ band, ArithmeticFunction.vonMangoldt n *
            (((Finset.Icc 1 L).filter (fun l : ℕ =>
              Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Ztop ∧
                (l * n) % p = 1)).card : ℝ) := hsumge
  have hA_ge : (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x ≤ A :=
    le_trans hTlower hA_ge_T
  -- character sums: projection, principal bound, and primitive lower bound
  set aFun : ℕ → ℕ → ℂ := fun l n =>
    (g l : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) with haFun
  set Ebest : DirichletCharacter ℂ p → ℂ := fun χ =>
    ∑ l ∈ Finset.Icc 1 L, ∑ n ∈ N l,
      aFun l n * χ (l : ZMod p) * χ (n : ZMod p) with hEdef
  set Fbest : DirichletCharacter ℂ p → ℂ := fun χ =>
    ∑ l ∈ Finset.Icc 1 L, (g l : ℂ) * χ (l : ZMod p) *
      ∑ n ∈ N l,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod p) with hFdef
  have hFE : ∀ χ, Fbest χ = Ebest χ := by
    intro χ
    simp only [hFdef, hEdef, haFun]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    ring
  have hproj : (∑ χ : DirichletCharacter ℂ p, Ebest χ) =
      ((p - 1 : ℕ) : ℂ) * (A : ℂ) := by
    have h := sum_chars_projection_k7q2 p hp (Finset.Icc 1 L) N aFun
    have hleft : (∑ χ : DirichletCharacter ℂ p, Ebest χ) =
        ∑ χ : DirichletCharacter ℂ p,
          ∑ l ∈ Finset.Icc 1 L, ∑ n ∈ N l,
            aFun l n * χ (l : ZMod p) * χ (n : ZMod p) := by
      simp only [hEdef]
    rw [hleft, h]
    congr 1
    rw [hA, hV]
    push_cast
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [haFun]
    split_ifs <;> simp
  have hg_nonneg : ∀ l, 0 ≤ g l := by
    intro l
    simp only [hg]
    split_ifs <;> norm_num
  have hnorma : ∀ l n, ‖aFun l n‖ = g l * ArithmeticFunction.vonMangoldt n := by
    intro l n
    rw [haFun]
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hg_nonneg l), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hprincipal : ‖Ebest 1‖ ≤ ((p - 1 : ℕ) : ℝ) / 2 * A := by
    have hnorm1 := norm_trivial_double_sum_k7q2 p (Finset.Icc 1 L) N aFun
    have hnorm1' : ‖Ebest 1‖ ≤ ∑ l ∈ Finset.Icc 1 L, ∑ n ∈ N l, ‖aFun l n‖ := by
      simpa only [hEdef] using hnorm1
    have hnorm_eq : ∑ l ∈ Finset.Icc 1 L, ∑ n ∈ N l, ‖aFun l n‖ =
        ∑ l ∈ Finset.Icc 1 L, g l * ∑ n ∈ N l,
          ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      exact hnorma l n
    have hperl : ∀ l ∈ Finset.Icc 1 L,
        g l * (∑ n ∈ N l, ArithmeticFunction.vonMangoldt n) ≤
          ((p - 1 : ℕ) : ℝ) / 2 * (g l * V l) := by
      intro l hlI
      by_cases hgl0 : g l = 0
      · rw [hgl0]; simp
      · have hWpos : 0 < W l := by
          simp only [hg] at hgl0 ⊢
          split_ifs at hgl0 ⊢ with hw
          · exact hw
          · contradiction
        have hg1 : g l = 1 := (hW_pos_iff l).mpr hWpos
        rw [hg1, one_mul, one_mul]
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
        have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
        have hNsub_raw : ∀ n, n ∈ N l → ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 := by
          intro n hn
          have := (hNsub l n hn).2
          rw [hZtop] at this
          exact this
        have hU := sum_N_vonMangoldt_le_k7q2 N x hx1 l hl1 hNsub_raw
        have hl_low : Z / x ^ b ≤ (l : ℝ) := hg_l_lower l hWpos
        have hZpos : 0 < Z := by rw [hZ]; positivity
        have hxbpos : 0 < x ^ b := Real.rpow_pos_of_pos hx0 b
        have hlogZtop_nonneg : 0 ≤ Real.log Ztop := by
          rw [hZtop]
          exact Real.log_nonneg (by nlinarith)
        have h7x4l_le : 7 * x / (4 * (l : ℝ)) + 1 ≤ 5 * x ^ b := by
          have hratio : 7 * x / (4 * (l : ℝ)) ≤ (7 / 3) * x ^ b := by
            have h1 : 7 * x / (4 * (l : ℝ)) ≤ 7 * x / (4 * (Z / x ^ b)) := by
              have hden : 0 < 4 * (Z / x ^ b) :=
                mul_pos (by norm_num) (div_pos hZpos hxbpos)
              refine div_le_div_of_nonneg_left (by nlinarith) hden ?_
              exact mul_le_mul_of_nonneg_left hl_low (by norm_num)
            have h3 : 7 * x / (4 * (Z / x ^ b)) = (7 / 3) * x ^ b := by
              rw [hZ]
              field_simp [hx0.ne', hxbpos.ne']
            linarith
          have hxb1 : 1 ≤ x ^ b := Real.one_le_rpow hx1 (le_of_lt (lt_trans ha hab))
          nlinarith [hratio, hxb1, hxbpos]
        have hU5 : ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n ≤
            5 * x ^ b * Real.log Ztop := by
          have hstep := mul_le_mul_of_nonneg_right h7x4l_le hlogZtop_nonneg
          have hraw : Real.log (7 * x / 4) = Real.log Ztop := by rw [hZtop]
          rw [hraw] at hU
          linarith [hU, hstep]
        have hp1cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p)]
          norm_num
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hUb : 5 * x ^ b * Real.log Ztop ≤ ((p : ℝ) - 1) * Real.log 2 / 2 := by
          have h1 : ((x ^ (1 / 3 : ℝ) / 2) - 1) ≤ (p : ℝ) - 1 := by linarith [hp_lo]
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h2 := mul_le_mul_of_nonneg_right h1
            (by positivity : 0 ≤ Real.log 2 / 2)
          linarith [h_Ubound, h2]
        have hVge : Real.log 2 ≤ V l := by
          obtain ⟨n, hnband, hZlt, hZle, hmod, hΛne⟩ := hW_band_bound l hWpos
          have hnmem : n ∈ N l :=
            hNband l n (hband_lower n hnband) (hband_upper n hnband) hZlt hZle
          have hzmod := zmod_eq_one_of_mod_one_k7q2 hp.one_lt hmod
          have hΛge : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n :=
            log_two_le_vonMangoldt_k7q2 hΛne
          have hVle : ArithmeticFunction.vonMangoldt n ≤ V l := by
            rw [hV]
            calc ArithmeticFunction.vonMangoldt n
                = (if ((l * n : ℕ) : ZMod p) = 1 then
                    ArithmeticFunction.vonMangoldt n else 0) := by rw [if_pos hzmod]
              _ ≤ ∑ m ∈ N l, (if ((l * m : ℕ) : ZMod p) = 1 then
                    ArithmeticFunction.vonMangoldt m else 0) := by
                  refine Finset.single_le_sum (f := fun m =>
                    if ((l * m : ℕ) : ZMod p) = 1 then
                      ArithmeticFunction.vonMangoldt m else 0)
                    (fun m _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
                    ?_
                  exact hnmem
          linarith
        have hhalfnonneg : 0 ≤ ((p : ℝ) - 1) / 2 := by linarith [hpR]
        have hVbound : ((p : ℝ) - 1) * Real.log 2 / 2 ≤
            ((p : ℝ) - 1) / 2 * V l := by
          calc ((p : ℝ) - 1) * Real.log 2 / 2
              = ((p : ℝ) - 1) / 2 * Real.log 2 := by ring
            _ ≤ ((p : ℝ) - 1) / 2 * V l :=
                mul_le_mul_of_nonneg_left hVge hhalfnonneg
        rw [hp1cast]
        linarith [hU5, hUb, hVbound]
    have hsum_bound : ∑ l ∈ Finset.Icc 1 L,
        g l * ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n ≤
        ((p - 1 : ℕ) : ℝ) / 2 * A := by
      calc ∑ l ∈ Finset.Icc 1 L,
            g l * ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n
          ≤ ∑ l ∈ Finset.Icc 1 L, ((p - 1 : ℕ) : ℝ) / 2 * (g l * V l) :=
              Finset.sum_le_sum hperl
        _ = ((p - 1 : ℕ) : ℝ) / 2 * ∑ l ∈ Finset.Icc 1 L, g l * V l := by
              rw [Finset.mul_sum]
        _ = ((p - 1 : ℕ) : ℝ) / 2 * A := by rw [hA]
    calc ‖Ebest 1‖ ≤ ∑ l ∈ Finset.Icc 1 L, ∑ n ∈ N l, ‖aFun l n‖ := hnorm1'
      _ = ∑ l ∈ Finset.Icc 1 L,
            g l * ∑ n ∈ N l, ArithmeticFunction.vonMangoldt n := hnorm_eq
      _ ≤ ((p - 1 : ℕ) : ℝ) / 2 * A := hsum_bound
  -- splitting off the principal character in the projection identity
  have hsingle : (∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ p => χ = 1), Ebest χ) = Ebest 1 := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro χ hχ hne
      rw [Finset.mem_filter] at hχ
      exact absurd hχ.2 hne
    · intro h
      simp at h
  have hfilter_eq : Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1) =
      Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isPrimitive_iff_ne_one_prime_k7q2 p hp χ).symm
  have hA_eq_norm : (((p - 1 : ℕ) : ℝ) * A) =
      ‖∑ χ : DirichletCharacter ℂ p, Ebest χ‖ := by
    rw [hproj]
    rw [norm_mul]
    have h1 : ‖((p - 1 : ℕ) : ℂ)‖ = ((p - 1 : ℕ) : ℝ) := by simp
    have hAnorm : ‖(A : ℂ)‖ = A := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA_nonneg]
    rw [h1, hAnorm]
  have htri : ‖∑ χ : DirichletCharacter ℂ p, Ebest χ‖ ≤
      ‖Ebest 1‖ + ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ p => χ ≠ 1), ‖Ebest χ‖ := by
    have hsplit : (∑ χ : DirichletCharacter ℂ p, Ebest χ) =
        Ebest 1 + ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ p => χ ≠ 1), Ebest χ := by
      have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun χ : DirichletCharacter ℂ p => χ = 1) Ebest).symm
      rw [h, hsingle]
    rw [hsplit]
    calc ‖Ebest 1 + ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ p => χ ≠ 1), Ebest χ‖
        ≤ ‖Ebest 1‖ + ‖∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ p => χ ≠ 1), Ebest χ‖ := norm_add_le _ _
      _ ≤ ‖Ebest 1‖ + ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ p => χ ≠ 1), ‖Ebest χ‖ := by
            gcongr
            exact norm_sum_le _ _
  have hlower_prim : ((p - 1 : ℕ) : ℝ) / 2 * A ≤
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1),
        ‖Ebest χ‖ := by
    have h := htri
    rw [← hA_eq_norm] at h
    linarith [h, hprincipal]
  have hlower_F : ((p - 1 : ℕ) : ℝ) / 2 * A ≤
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive),
        ‖Fbest χ‖ := by
    rw [← hfilter_eq]
    refine le_trans hlower_prim ?_
    refine Finset.sum_le_sum fun χ hχ => ?_
    rw [← hFE χ]
  have hA_lower : (b - a) / 64 * x * Real.log x ≤
      ((p - 1 : ℕ) : ℝ) / 2 * A := by
    have hxp : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hp1_min : x ^ ((1 : ℝ) / 3) / 8 ≤ ((p - 1 : ℕ) : ℝ) / 2 := by
      have hp1cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]
        norm_num
      rw [hp1cast]
      have h1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith [hpR]
      have h2 : x ^ ((1 : ℝ) / 3) / 4 ≤ (p : ℝ) / 2 := by linarith [hp_lo]
      linarith
    have h1 : (x ^ ((1 : ℝ) / 3) / 8) *
        ((b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x) ≤
        (x ^ ((1 : ℝ) / 3) / 8) * A := by
      refine mul_le_mul_of_nonneg_left hA_ge ?_
      positivity
    have h2 : (x ^ ((1 : ℝ) / 3) / 8) * A ≤
        ((p - 1 : ℕ) : ℝ) / 2 * A :=
      mul_le_mul_of_nonneg_right hp1_min hA_nonneg
    have h3 : (x ^ ((1 : ℝ) / 3) / 8) *
        ((b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x) =
        (b - a) / 64 * x * Real.log x := by
      calc (x ^ ((1 : ℝ) / 3) / 8) *
            ((b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x)
          = (b - a) / 64 * (x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) *
              Real.log x := by ring
        _ = (b - a) / 64 * x * Real.log x := by rw [hxp]
    linarith
  have hfinal : K * x / (Real.log x) ^ (6 : ℕ) <
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive),
        ‖Fbest χ‖ := by
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hRHS : K * x / (Real.log x) ^ (6 : ℕ) <
        (b - a) / 64 * x * Real.log x := by
      rw [div_lt_iff₀ (pow_pos hlogpos 6)]
      have hlt1 := mul_lt_mul_of_pos_right h_cmp hx0
      have heq : (b - a) / 64 * x * Real.log x * (Real.log x) ^ (6 : ℕ) =
          (b - a) / 64 * (Real.log x) ^ (7 : ℕ) * x := by ring
      rw [heq]
      linarith [hlt1]
    exact lt_of_lt_of_le hRHS (le_trans hA_lower hlower_F)
  refine ⟨g, hg_abs, hsupp, ?_⟩
  simpa only [hFdef] using hfinal


private theorem eventually_log_ge_k7q2 (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C ≤ Real.log x :=
  (tendsto_log_atTop).eventually (Filter.eventually_ge_atTop C)

private theorem eventually_const_mul_rpow_le_rpow_k7q2
    (C s t : ℝ) (hC : 0 ≤ C) (hst : s < t) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ s ≤ x ^ t := by
  have h := eventually_const_le_rpow_k7q2 C (t - s) (by linarith)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hpos : 0 < x := by linarith
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hpos.le s
  calc C * x ^ s ≤ x ^ (t - s) * x ^ s :=
        mul_le_mul_of_nonneg_right hx hxs
    _ = x ^ ((t - s) + s) := by rw [← Real.rpow_add hpos]
    _ = x ^ t := by congr 1; ring

private theorem eventually_const_mul_log_rpow_mul_rpow_le_rpow_k7q2
    (C s b δ : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) (hb : 0 ≤ b) (hbd : b < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ s * x ^ b ≤ x ^ δ := by
  set η : ℝ := δ - b with hηdef
  have hη : 0 < η := by linarith
  have h := eventually_const_mul_log_rpow_le_rpow_k7q2 C s η hs hη
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hpos : 0 < x := by linarith
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hpos.le b
  calc C * (Real.log x) ^ s * x ^ b
      ≤ x ^ η * x ^ b := mul_le_mul_of_nonneg_right hx hxb
    _ = x ^ (η + b) := by rw [← Real.rpow_add hpos]
    _ = x ^ δ := by congr 1; dsimp [η]; ring

private theorem three_quarters_div_rpow_k7q2 (x b : ℝ) (hx : 0 < x) :
    (3 * x / 4) / x ^ b = (3 / 4) * x ^ (1 - b) := by
  have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hxeq : x = x ^ (1 - b) * x ^ b := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [div_eq_iff hxb.ne']
  calc (3 * x / 4) = (3 / 4) * x := by ring
    _ = (3 / 4) * (x ^ (1 - b) * x ^ b) := by
          conv_lhs => rw [hxeq]
    _ = (3 / 4) * x ^ (1 - b) * x ^ b := by ring

private theorem seven_quarters_div_rpow_k7q2 (x a : ℝ) (hx : 0 < x) :
    (7 * x / 4) / x ^ a = (7 / 4) * x ^ (1 - a) := by
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have hxeq : x = x ^ (1 - a) * x ^ a := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [div_eq_iff hxa.ne']
  calc (7 * x / 4) = (7 / 4) * x := by ring
    _ = (7 / 4) * (x ^ (1 - a) * x ^ a) := by
          conv_lhs => rw [hxeq]
    _ = (7 / 4) * x ^ (1 - a) * x ^ a := by ring

private theorem one_le_cube_root_of_64_le_k7q2 {x : ℝ} (hx : 64 ≤ x) :
    4 ≤ x ^ ((1 : ℝ) / 3) := by
  have h1 : ((4 : ℝ) ^ (3 : ℕ)) ≤ x := by norm_num; linarith
  have h2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4 ^ (3 : ℕ)) h1
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  have h3 : ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  linarith


private theorem eventually_good_k7q2
    (B r K x0 a b : ℝ) (hB : 0 < B) (hr : 0 < r)
    (ha : 0 < a) (hab : a < b) (ha100 : 1 / 100 < a)
    (hbU : b < 1 / 3)
    (hbsupp : (2 : ℝ) / 7 + 1 / 100 + b < 1) :
    ∀ᶠ x : ℝ in Filter.atTop,
      64 ≤ x ∧ 2 ≤ x ^ a ∧ x ^ b < x ^ ((1 : ℝ) / 3) / 2 ∧
      x ^ ((2 : ℝ) / 7 + 1 / 100) < (3 * x / 4) / x ^ b ∧
      (7 * x / 4) / x ^ a + 1 ≤ x ^ (99 / 100 : ℝ) ∧
      5 * x ^ b * Real.log (7 * x / 4) ≤
        (x ^ ((1 : ℝ) / 3) / 2 - 1) * Real.log 2 / 2 ∧
      16 ≤ (b - a) * Real.log x ∧
      6 * x ^ b ≤ (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x ∧
      K < (b - a) / 64 * (Real.log x) ^ (7 : ℕ) ∧
      x0 ≤ x ∧
      1 ≤ x ^ ((1 : ℝ) / 2) / Real.log x ^ B ∧
      Real.log x ^ r ≤ x ^ ((1 : ℝ) / 3) / 3 ∧
      4 / 3 * x ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) / Real.log x ^ B := by
  have hba_pos : 0 < b - a := by linarith
  have e64 : ∀ᶠ x : ℝ in Filter.atTop, 64 ≤ x := Filter.eventually_ge_atTop 64
  have e2a : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ a :=
    eventually_const_le_rpow_k7q2 2 a ha
  have eblt : ∀ᶠ x : ℝ in Filter.atTop, 3 * x ^ b ≤ x ^ ((1 : ℝ) / 3) :=
    eventually_const_mul_rpow_le_rpow_k7q2 3 b ((1 : ℝ) / 3) (by norm_num) hbU
  have esupp : ∀ᶠ x : ℝ in Filter.atTop,
      2 * x ^ ((2 : ℝ) / 7 + 1 / 100) ≤ x ^ (1 - b) :=
    eventually_const_mul_rpow_le_rpow_k7q2 2 ((2 : ℝ) / 7 + 1 / 100) (1 - b)
      (by norm_num) (by linarith [hbsupp])
  have eupper : ∀ᶠ x : ℝ in Filter.atTop,
      (7 / 2) * x ^ (1 - a) ≤ x ^ (99 / 100 : ℝ) :=
    eventually_const_mul_rpow_le_rpow_k7q2 (7 / 2) (1 - a) (99 / 100 : ℝ)
      (by norm_num) (by linarith [ha100])
  have e2pow : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ (99 / 100 : ℝ) :=
    eventually_const_le_rpow_k7q2 2 (99 / 100 : ℝ) (by norm_num)
  have eU : ∀ᶠ x : ℝ in Filter.atTop,
      2000 * (Real.log x) ^ (1 : ℝ) * x ^ b ≤ x ^ ((1 : ℝ) / 3) :=
    eventually_const_mul_log_rpow_mul_rpow_le_rpow_k7q2 2000 1 b ((1 : ℝ) / 3)
      (by norm_num) (by norm_num) (le_of_lt (lt_trans ha hab)) hbU
  have elogw : ∀ᶠ x : ℝ in Filter.atTop, 16 / (b - a) ≤ Real.log x :=
    eventually_log_ge_k7q2 (16 / (b - a))
  have elogerr : ∀ᶠ x : ℝ in Filter.atTop, 48 / (b - a) ≤ Real.log x :=
    eventually_log_ge_k7q2 (48 / (b - a))
  have ecmp : ∀ᶠ x : ℝ in Filter.atTop,
      max 1 (64 * K / (b - a)) < Real.log x :=
    tendsto_log_atTop.eventually
      (Filter.eventually_gt_atTop (max 1 (64 * K / (b - a))))
  have ex0 : ∀ᶠ x : ℝ in Filter.atTop, x0 ≤ x := Filter.eventually_ge_atTop x0
  have eM : ∀ᶠ x : ℝ in Filter.atTop,
      1 * (Real.log x) ^ B ≤ x ^ ((1 : ℝ) / 2) :=
    eventually_const_mul_log_rpow_le_rpow_k7q2 1 B ((1 : ℝ) / 2)
      (le_of_lt hB) (by norm_num)
  have eQlo : ∀ᶠ x : ℝ in Filter.atTop,
      3 * (Real.log x) ^ r ≤ x ^ ((1 : ℝ) / 3) :=
    eventually_const_mul_log_rpow_le_rpow_k7q2 3 r ((1 : ℝ) / 3)
      (le_of_lt hr) (by norm_num)
  have eQhi : ∀ᶠ x : ℝ in Filter.atTop,
      (4 / 3) * (Real.log x) ^ B * x ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
    eventually_const_mul_log_rpow_mul_rpow_le_rpow_k7q2 (4 / 3) B ((1 : ℝ) / 3)
      ((1 : ℝ) / 2) (by norm_num) (le_of_lt hB) (by norm_num) (by norm_num)
  filter_upwards [e64, e2a, eblt, esupp, eupper, e2pow, eU, elogw, elogerr,
    ecmp, ex0, eM, eQlo, eQhi] with x hx64 hxa2 hblt hsupp hupper h2pow hU
    hlogw hlogerr hcmp hx0 hM hQlo hQhi
  refine ⟨hx64, hxa2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx0, ?_, ?_, ?_⟩
  · have hxpos : 0 < x := by linarith
    have hxbpos : 0 < x ^ b := Real.rpow_pos_of_pos hxpos b
    have h13pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
    nlinarith [hblt, hxbpos, h13pos]
  · have hxpos : 0 < x := by linarith
    rw [three_quarters_div_rpow_k7q2 x b hxpos]
    have hpowpos : 0 < x ^ (1 - b) := Real.rpow_pos_of_pos hxpos _
    nlinarith [hsupp, hpowpos]
  · have hxpos : 0 < x := by linarith
    rw [seven_quarters_div_rpow_k7q2 x a hxpos]
    have h1 : 7 / 4 * x ^ (1 - a) ≤ x ^ (99 / 100 : ℝ) / 2 := by linarith [hupper]
    have h2 : 1 ≤ x ^ (99 / 100 : ℝ) / 2 := by linarith [h2pow]
    linarith
  · have hxpos : 0 < x := by linarith
    have hroot4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := one_le_cube_root_of_64_le_k7q2 hx64
    have hlog7 : Real.log (7 * x / 4) ≤ 2 * Real.log x := by
      have hle : 7 * x / 4 ≤ x ^ (2 : ℕ) := by nlinarith [hx64]
      have hpos1 : 0 < 7 * x / 4 := by positivity
      have h := Real.log_le_log hpos1 hle
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    have hLHS : 5 * x ^ b * Real.log (7 * x / 4) ≤ 10 * x ^ b * Real.log x := by
      have h := mul_le_mul_of_nonneg_left hlog7
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (Real.rpow_nonneg hxpos.le b))
      nlinarith [h]
    have hU' : 2000 * Real.log x * x ^ b ≤ x ^ ((1 : ℝ) / 3) := by
      simpa [Real.rpow_one] using hU
    have h10 : 10 * x ^ b * Real.log x ≤ x ^ ((1 : ℝ) / 3) / 200 := by
      have hEq : 10 * x ^ b * Real.log x = (2000 * Real.log x * x ^ b) / 200 := by ring
      rw [hEq]
      exact div_le_div_of_nonneg_right hU' (by norm_num)
    have hlogtwo := Real.log_two_gt_d9
    have hRHSge : x ^ ((1 : ℝ) / 3) / 200 ≤
        (x ^ ((1 : ℝ) / 3) / 2 - 1) * Real.log 2 / 2 := by
      nlinarith [hlogtwo, hroot4]
    exact le_trans hLHS (le_trans h10 hRHSge)
  · have h := mul_le_mul_of_nonneg_left hlogw hba_pos.le
    have heq : (b - a) * (16 / (b - a)) = 16 := by
      field_simp [hba_pos.ne']
    linarith [h, heq]
  · have hxpos : 0 < x := by linarith
    have Cpos : 0 < 48 / (b - a) := div_pos (by norm_num) hba_pos
    have hlogpos : 0 ≤ Real.log x := le_trans Cpos.le hlogerr
    have hpow1 : 1 ≤ x ^ ((2 : ℝ) / 3 - b) :=
      Real.one_le_rpow (by linarith) (by linarith [hbU])
    have hC_le : 48 / (b - a) ≤ x ^ ((2 : ℝ) / 3 - b) * Real.log x := by
      calc 48 / (b - a) ≤ Real.log x := hlogerr
        _ = 1 * Real.log x := by ring
        _ ≤ x ^ ((2 : ℝ) / 3 - b) * Real.log x :=
            mul_le_mul_of_nonneg_right hpow1 hlogpos
    have hxbpos : 0 < x ^ b := Real.rpow_pos_of_pos hxpos b
    have hmul := mul_le_mul_of_nonneg_right hC_le hxbpos.le
    have heq : x ^ ((2 : ℝ) / 3 - b) * Real.log x * x ^ b =
        x ^ ((2 : ℝ) / 3) * Real.log x := by
      have hpow : x ^ ((2 : ℝ) / 3 - b) * x ^ b = x ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      calc x ^ ((2 : ℝ) / 3 - b) * Real.log x * x ^ b
          = x ^ ((2 : ℝ) / 3 - b) * (Real.log x * x ^ b) := by rw [mul_assoc]
        _ = x ^ ((2 : ℝ) / 3 - b) * (x ^ b * Real.log x) := by rw [mul_comm (Real.log x)]
        _ = (x ^ ((2 : ℝ) / 3 - b) * x ^ b) * Real.log x := by rw [← mul_assoc]
        _ = x ^ ((2 : ℝ) / 3) * Real.log x := by rw [hpow]
    have hCx : 48 / (b - a) * x ^ b ≤ x ^ ((2 : ℝ) / 3) * Real.log x := by
      rwa [heq] at hmul
    have h1 := mul_le_mul_of_nonneg_left hCx
      (by positivity : (0 : ℝ) ≤ (b - a) / 8)
    calc 6 * x ^ b = (b - a) / 8 * (48 / (b - a) * x ^ b) := by
          field_simp [hba_pos.ne']; ring
      _ ≤ (b - a) / 8 * (x ^ ((2 : ℝ) / 3) * Real.log x) := h1
      _ = (b - a) / 8 * x ^ ((2 : ℝ) / 3) * Real.log x := by ring
  · have hlog1 : 1 < Real.log x :=
      lt_of_le_of_lt (le_max_left 1 (64 * K / (b - a))) hcmp
    have hlogK : 64 * K / (b - a) < Real.log x :=
      lt_of_le_of_lt (le_max_right 1 (64 * K / (b - a))) hcmp
    have hpow7 : Real.log x ≤ (Real.log x) ^ (7 : ℕ) := by
      have h := pow_le_pow_right₀ hlog1.le (by norm_num : 1 ≤ 7)
      simpa using h
    have h1 : 64 * K / (b - a) < (Real.log x) ^ (7 : ℕ) :=
      lt_of_lt_of_le hlogK hpow7
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (b - a) / 64)
    calc K = (b - a) / 64 * (64 * K / (b - a)) := by
          field_simp [hba_pos.ne']
      _ < (b - a) / 64 * (Real.log x) ^ (7 : ℕ) := h2
  · have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
    rw [le_div_iff₀ hlogB]
    simpa using hM
  · have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [hQlo]
  · have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos B
    rw [le_div_iff₀ hlogB]
    nlinarith [hQhi]


set_option maxHeartbeats 2000000 in
/-- The upper leaf `leaf_sum_ricci_fixed_modulus_high` is false. -/
theorem not_leaf_sum_ricci_fixed_modulus_high :
    ¬ (type_of% @leaf_sum_ricci_fixed_modulus_high) := by
  intro h
  obtain ⟨B, hB, r, hr, K, hK, x0, hx0, hcore⟩ :=
    h 1 (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set a : ℝ := 3 / 100 with ha_def
  set b : ℝ := 1 / 20 with hb_def
  have ha : 0 < a := by rw [ha_def]; norm_num
  have hab : a < b := by rw [ha_def, hb_def]; norm_num
  have ha100 : 1 / 100 < a := by rw [ha_def]; norm_num
  have hbU : b < 1 / 3 := by rw [hb_def]; norm_num
  have hbsupp : (2 : ℝ) / 7 + 1 / 100 + b < 1 := by rw [hb_def]; norm_num
  have hgood := eventually_good_k7q2 B r K x0 a b hB hr ha hab ha100 hbU hbsupp
  rw [Filter.eventually_atTop] at hgood
  obtain ⟨X, hX⟩ := hgood
  set x : ℝ := max (max X x0) 0 + 64 with hxdef
  have hxX : X ≤ x := by
    have h1 : X ≤ max (max X x0) 0 :=
      le_trans (le_max_left X x0) (le_max_left (max X x0) 0)
    rw [hxdef]; linarith
  have hx0x : x0 ≤ x := by
    have h1 : x0 ≤ max (max X x0) 0 :=
      le_trans (le_max_right X x0) (le_max_left (max X x0) 0)
    rw [hxdef]; linarith
  have hx64 : 64 ≤ x := by
    rw [hxdef]
    linarith [le_max_right (max X x0) 0]
  obtain ⟨hx64', hxa2, hblt, hsupp, hupper, hUbound, hweight, herror, hcmp,
    _, hM, hQlo, hQhi⟩ := hX x hxX
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  set n : ℕ := ⌊x ^ (1 / 3 : ℝ)⌋₊ with hn_def
  have hroot4 : (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := one_le_cube_root_of_64_le_k7q2 hx64
  have hn0 : n ≠ 0 := by
    have h4 : 4 ≤ n := Nat.le_floor (by linarith)
    omega
  obtain ⟨p, hpprime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hpRpos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  have hpR2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
  have hp_hi : (p : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    have h1 : (n : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
    have h2 : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2n
    linarith
  have hp_lo : x ^ (1 / 3 : ℝ) / 2 ≤ (p : ℝ) := by
    have hfl : x ^ (1 / 3 : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnp' : (n : ℝ) < (p : ℝ) := by exact_mod_cast hnp
    linarith
  let Nhi : ℕ → Finset ℕ := fun l =>
    (Finset.range (⌊7 * x / 4⌋₊ + 1)).filter (fun n : ℕ =>
      3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 ∧
        Nat.Coprime n 1 ∧ x ^ (1 / 50 : ℝ) < (n : ℝ))
  have hNsub : ∀ l n, n ∈ Nhi l →
      3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 := by
    intro l n hn
    simp only [Nhi, Finset.mem_filter] at hn
    exact ⟨hn.2.1, hn.2.2.1⟩
  have hNband : ∀ (l n : ℕ), x ^ a < (n : ℝ) → (n : ℝ) ≤ x ^ b →
      3 * x / 4 < ((l * n : ℕ) : ℝ) → ((l * n : ℕ) : ℝ) ≤ 7 * x / 4 →
      n ∈ Nhi l := by
    intro l n hna hnb h1 h2
    have hl1 : 1 ≤ l := by
      by_contra hcon
      have hl0 : l = 0 := by omega
      rw [hl0] at h1
      simp at h1
      linarith
    have hle7 : (n : ℝ) ≤ 7 * x / 4 := by
      have h2' : (l : ℝ) * (n : ℝ) ≤ 7 * x / 4 := by
        have hh := h2
        push_cast at hh
        simpa only [mul_comm] using hh
      have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith [h2', hlR]
    have hfl : n ≤ ⌊7 * x / 4⌋₊ := Nat.le_floor (by exact hle7)
    have hcut : x ^ (1 / 50 : ℝ) < (n : ℝ) := by
      have ha_le : x ^ (1 / 50 : ℝ) ≤ x ^ a :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by rw [ha_def]; norm_num)
      exact lt_of_le_of_lt ha_le hna
    simp only [Nhi, Finset.mem_range, Finset.mem_filter]
    exact ⟨by omega, h1, h2, by simp, hcut⟩
  obtain ⟨g, hgabs, hgsupp, hlower⟩ :=
    core_lower_k7q2 p hpprime x a b K (by linarith) hp_lo hp_hi ha hab hxa2 hblt
      hsupp hupper hUbound hweight herror hcmp Nhi hNsub hNband
  let Mfun : (f : ℕ) → DirichletCharacter ℂ f → ℕ := fun _ _ => 1
  let Hfun : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun _ _ => x
  let Zfun : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun _ _ => 3 * x / 4
  let Q' : ℝ := 2 * (p : ℝ) / 3
  have hMHZ : ∀ f χ, 1 ≤ Mfun f χ ∧
      (Mfun f χ : ℝ) ≤ x ^ ((1 : ℝ) - 1 / 2) / Real.log x ^ B ∧
      0 ≤ Hfun f χ ∧ Hfun f χ ≤ x ^ (1 : ℝ) ∧
      x / 2 < Zfun f χ ∧ Zfun f χ ≤ x := by
    intro f χ
    have hexp : (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Mfun]
      rw [hexp]
      simpa using hM
    · dsimp only [Hfun]; linarith
    · dsimp only [Hfun]; rw [Real.rpow_one]
    · dsimp only [Zfun]; linarith
    · dsimp only [Zfun]; linarith
  have hQlo' : Real.log x ^ r ≤ Q' := by
    have h1 : x ^ ((1 : ℝ) / 3) / 3 ≤ Q' := by
      dsimp only [Q']; linarith [hp_lo]
    linarith [hQlo]
  have hQhi' : Q' ≤ x ^ ((1 : ℝ) - 1 / 2) / Real.log x ^ B := by
    have h1 : Q' ≤ (4 / 3) * x ^ ((1 : ℝ) / 3) := by
      dsimp only [Q']; linarith [hp_hi]
    have hexp : (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
    rw [hexp]
    linarith [hQhi]
  have hfilt : p ∈ (Finset.Icc 2 ⌊2 * Q'⌋₊).filter (fun f : ℕ => Q' < (f : ℝ)) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpprime.two_le, ?_⟩, ?_⟩
    · apply Nat.le_floor
      dsimp only [Q']
      linarith [hpRpos]
    · dsimp only [Q']
      linarith [hpRpos]
  have hleaf := hcore x hx0x g hgabs hgsupp Mfun Hfun Zfun hMHZ Q' hQlo' hQhi' p hfilt
  have hsum_eq : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ (Finset.Icc 1 ⌊x ^ ((5 * (1 : ℝ) - 3) / 2 - 1 / 100)⌋₊).filter
              (fun l => l.Coprime (Mfun p χ)),
            (g l : ℂ) * χ (l : ZMod p) *
              ∑ n ∈ (Finset.range (⌊Zfun p χ + Hfun p χ⌋₊ + 1)).filter
                (fun n => Zfun p χ < ((l * n : ℕ) : ℝ) ∧
                  ((l * n : ℕ) : ℝ) ≤ Zfun p χ + Hfun p χ ∧
                  n.Coprime (Mfun p χ) ∧
                  x ^ ((5 - 5 * (1 : ℝ)) / 2 + 2 * (1 / 100)) < (n : ℝ)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod p)‖) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ Finset.Icc 1 ⌊x ^ (99 / 100 : ℝ)⌋₊,
          (g l : ℂ) * χ (l : ZMod p) *
            ∑ n ∈ Nhi l,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod p)‖ := by
    refine Finset.sum_congr rfl fun χ hχ => ?_
    congr 1
    have hexpL : (5 * (1 : ℝ) - 3) / 2 - 1 / 100 = 99 / 100 := by norm_num
    have hexpN : (5 - 5 * (1 : ℝ)) / 2 + 2 * (1 / 100) = 1 / 50 := by norm_num
    rw [hexpL]
    have hM1 : Mfun p χ = 1 := rfl
    have hlfilter : (Finset.Icc 1 ⌊x ^ (99 / 100 : ℝ)⌋₊).filter
        (fun l => l.Coprime (Mfun p χ)) = Finset.Icc 1 ⌊x ^ (99 / 100 : ℝ)⌋₊ := by
      rw [hM1]
      ext l
      simp
    rw [hlfilter]
    refine Finset.sum_congr rfl fun l hl => ?_
    congr 1
    have hZsum : Zfun p χ + Hfun p χ = 7 * x / 4 := by
      dsimp only [Zfun, Hfun]; ring
    rw [hZsum, hexpN, hM1]
  have hRHS : K * x ^ (1 : ℝ) / Real.log x ^ ((1 : ℝ) + 5) =
      K * x / (Real.log x) ^ (6 : ℕ) := by
    have hpow6 : Real.log x ^ ((1 : ℝ) + 5) = (Real.log x) ^ (6 : ℕ) := by
      have h6 : (1 : ℝ) + 5 = (6 : ℕ) := by norm_num
      rw [h6, Real.rpow_natCast]
    rw [Real.rpow_one, hpow6]
  rw [hsum_eq, hRHS] at hleaf
  exact not_lt_of_ge hleaf hlower


end LeanLab.Cai2002
