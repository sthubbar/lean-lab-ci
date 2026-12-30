/- Self-contained refutation for leaf_window_bound561, chat c431x6178.
The even-support phase counterexample is imported from LocalEnergyFalse512.
No target sorry proof is used. -/
import LeanLab.BHP1997.SPLIT_leaf_local_energy_from_characters561
import LeanLab.BHP1997.LocalEnergyFalse512

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set
open scoped ComplexConjugate

private theorem card_divisors_mul_le_c431x6178 (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private theorem card_divisors_pos_c431x6178 {n : ℕ} (hn : n ≠ 0) : 1 ≤ n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩

private theorem card_divisors_le_of_dvd_c431x6178 {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    a.divisors.card ≤ b.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hb h)

private theorem card_divisors_prime_c431x6178 {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

private theorem squarefree_half_c431x6178 : ∀ s : ℕ, Squarefree s →
    ∃ d : ℕ, d ∣ s ∧ d * d ≤ s ∧ s.divisors.card ≤ 2 * d.divisors.card ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    by_cases h1 : s = 1
    · subst h1
      exact ⟨1, one_dvd _, by norm_num, by simp⟩
    have hp : (Nat.minFac s).Prime := Nat.minFac_prime h1
    have hmin : ∀ q : ℕ, q.Prime → q ∣ s → Nat.minFac s ≤ q :=
      fun q hq hqs => Nat.minFac_le_of_dvd hq.two_le hqs
    obtain ⟨t, ht⟩ := Nat.minFac_dvd s
    generalize Nat.minFac s = p at hp hmin ht
    subst ht
    by_cases ht1 : t = 1
    · subst ht1
      refine ⟨1, one_dvd _, ?_, ?_⟩
      · have := hp.two_le
        omega
      · rw [mul_one, card_divisors_prime_c431x6178 hp]
        simp
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hs
    have hq : (Nat.minFac t).Prime := Nat.minFac_prime ht1
    have hpq : p ≤ Nat.minFac t := hmin _ hq (dvd_mul_of_dvd_right (Nat.minFac_dvd t) p)
    obtain ⟨u, hu⟩ := Nat.minFac_dvd t
    generalize Nat.minFac t = q at hq hu hpq
    subst hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at ht0
    have hsu : Squarefree u := (Squarefree.of_mul_right hs).of_mul_right
    have hlt : u < p * (q * u) := by
      have h4 : 2 * (2 * u) ≤ p * (q * u) :=
        Nat.mul_le_mul hp.two_le (Nat.mul_le_mul hq.two_le le_rfl)
      have := Nat.pos_of_ne_zero hu0
      omega
    obtain ⟨d, hdu, hdd, hτ⟩ := ih u hlt hsu
    have hpd : ¬ p ∣ d := by
      intro h
      have h2 : p * p ∣ p * (q * u) :=
        mul_dvd_mul_left p (dvd_mul_of_dvd_right (h.trans hdu) q)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hs p h2))
    have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
    refine ⟨p * d, mul_dvd_mul_left p (dvd_mul_of_dvd_right hdu q), ?_, ?_⟩
    · calc p * d * (p * d) = p * p * (d * d) := by ring
        _ ≤ p * q * u := Nat.mul_le_mul (Nat.mul_le_mul_left p hpq) hdd
        _ = p * (q * u) := by ring
    · rw [hcop.card_divisors_mul, card_divisors_prime_c431x6178 hp]
      calc (p * (q * u)).divisors.card
          ≤ p.divisors.card * (q * u).divisors.card := card_divisors_mul_le_c431x6178 _ _
        _ ≤ p.divisors.card * (q.divisors.card * u.divisors.card) :=
            Nat.mul_le_mul_left _ (card_divisors_mul_le_c431x6178 _ _)
        _ = 4 * u.divisors.card := by
            rw [card_divisors_prime_c431x6178 hp, card_divisors_prime_c431x6178 hq]; ring
        _ ≤ 4 * (2 * d.divisors.card ^ 2) := Nat.mul_le_mul_left _ hτ
        _ = 2 * (2 * d.divisors.card) ^ 2 := by ring

private theorem exists_small_divisor_c431x6178 (n : ℕ) (hn : n ≠ 0) :
    ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ n.divisors.card ≤ 2 * d.divisors.card ^ 4 := by
  obtain ⟨m, s, hsm, hs⟩ := exists_sq_mul_squarefree n
  subst hsm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hn
  have hs0 : s ≠ 0 := hs.ne_zero
  obtain ⟨d1, hd1, hdd, hτ⟩ := squarefree_half_c431x6178 s hs
  have hd10 : d1 ≠ 0 := by
    rintro rfl
    exact hs0 (zero_dvd_iff.mp hd1)
  have hd0 : d1 * m ≠ 0 := mul_ne_zero hd10 hm0
  have h3 : m.divisors.card ≤ (d1 * m).divisors.card :=
    card_divisors_le_of_dvd_c431x6178 (dvd_mul_left m d1) hd0
  have h4 : d1.divisors.card ≤ (d1 * m).divisors.card :=
    card_divisors_le_of_dvd_c431x6178 (dvd_mul_right d1 m) hd0
  refine ⟨d1 * m, ?_, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hd1
    exact ⟨m * e, by ring⟩
  · calc d1 * m * (d1 * m) = m ^ 2 * (d1 * d1) := by ring
      _ ≤ m ^ 2 * s := Nat.mul_le_mul_left _ hdd
  · calc (m ^ 2 * s).divisors.card
        ≤ (m ^ 2).divisors.card * s.divisors.card := card_divisors_mul_le_c431x6178 _ _
      _ ≤ (m.divisors.card * m.divisors.card) * (2 * d1.divisors.card ^ 2) :=
          Nat.mul_le_mul (by rw [pow_two]; exact card_divisors_mul_le_c431x6178 m m) hτ
      _ ≤ ((d1 * m).divisors.card * (d1 * m).divisors.card)
            * (2 * (d1 * m).divisors.card ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h3 h3)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 2))
      _ = 2 * (d1 * m).divisors.card ^ 4 := by ring

private theorem term_le_c431x6178 (M e f : ℕ) (he : e ≠ 0) (hf : f ≠ 0) :
    (((e * f).divisors.card : ℕ) : ℝ) ^ M / ((e * f : ℕ) : ℝ)
      ≤ ((e.divisors.card : ℕ) : ℝ) ^ M / (e : ℝ)
        * (((f.divisors.card : ℕ) : ℝ) ^ M / (f : ℝ)) := by
  rw [div_mul_div_comm, ← mul_pow, Nat.cast_mul]
  have h : (((e * f).divisors.card : ℕ) : ℝ)
      ≤ ((e.divisors.card : ℕ) : ℝ) * ((f.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast card_divisors_mul_le_c431x6178 e f
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  have hf' : (0:ℝ) < f := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf)
  have hef : (0:ℝ) ≤ (e:ℝ) * f := (mul_pos he' hf').le
  have h0 : (0:ℝ) ≤ (((e * f).divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h M) hef

private theorem sum_antidiag_le_c431x6178 (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (z : ℕ) :
    ∑ d ∈ Finset.Icc 1 z, ∑ x ∈ d.divisorsAntidiagonal, g x.1 * g x.2
      ≤ (∑ d ∈ Finset.Icc 1 z, g d) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 z) : Set ℕ)
      (fun d : ℕ => d.divisorsAntidiagonal) := by
    intro d _ d' _ hne
    show Disjoint d.divisorsAntidiagonal d'.divisorsAntidiagonal
    refine Finset.disjoint_left.mpr (fun x hx hx' => hne ?_)
    rw [Nat.mem_divisorsAntidiagonal] at hx hx'
    exact hx.1.symm.trans hx'.1
  have hprod : (∑ d ∈ Finset.Icc 1 z, g d) ^ 2
      = ∑ x ∈ Finset.Icc 1 z ×ˢ Finset.Icc 1 z, g x.1 * g x.2 := by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
  rw [← Finset.sum_biUnion hdisj, hprod]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => mul_nonneg (hg _) (hg _))
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨d, hd, hx⟩ := hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [Finset.mem_Icc] at hd
  obtain ⟨hxd, hd0⟩ := hx
  have h1 : x.1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hxd
    exact hd0 hxd.symm
  have h2 : x.2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxd
    exact hd0 hxd.symm
  have h3 : x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
  have h4 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨Nat.pos_of_ne_zero h1, by omega⟩, ⟨Nat.pos_of_ne_zero h2, by omega⟩⟩

private theorem harmonic_divisor_pow_sum_c431x6178 (M z : ℕ) :
    ∑ d ∈ Finset.Icc 1 z, ((d.divisors.card : ℕ) : ℝ) ^ M / (d : ℝ)
      ≤ (1 + Real.log z) ^ (2 ^ M) := by
  induction M with
  | zero =>
    have h := harmonic_le_one_add_log z
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa using h
  | succ M ih =>
    have h1 : ∀ d ∈ Finset.Icc 1 z, ((d.divisors.card : ℕ) : ℝ) ^ (M + 1) / (d : ℝ)
        ≤ ∑ x ∈ d.divisorsAntidiagonal,
            (((x.1.divisors.card : ℕ) : ℝ) ^ M / (x.1 : ℝ))
              * (((x.2.divisors.card : ℕ) : ℝ) ^ M / (x.2 : ℝ)) := by
      intro d hd
      have hd0 : d ≠ 0 := by
        rw [Finset.mem_Icc] at hd
        omega
      have hanti := Nat.sum_divisorsAntidiagonal (n := d)
        (f := fun a b : ℕ => (((a.divisors.card : ℕ) : ℝ) ^ M / (a : ℝ))
              * (((b.divisors.card : ℕ) : ℝ) ^ M / (b : ℝ)))
      rw [hanti]
      calc ((d.divisors.card : ℕ) : ℝ) ^ (M + 1) / (d : ℝ)
          = ∑ _e ∈ d.divisors, ((d.divisors.card : ℕ) : ℝ) ^ M / (d : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring
        _ ≤ _ := by
            refine Finset.sum_le_sum (fun e he => ?_)
            have hed : e ∣ d := Nat.dvd_of_mem_divisors he
            obtain ⟨f, rfl⟩ := hed
            have he0 : e ≠ 0 := left_ne_zero_of_mul hd0
            have hf0 : f ≠ 0 := right_ne_zero_of_mul hd0
            rw [Nat.mul_div_cancel_left f (Nat.pos_of_ne_zero he0)]
            exact term_le_c431x6178 M e f he0 hf0
    have key := sum_antidiag_le_c431x6178
      (fun n : ℕ => ((n.divisors.card : ℕ) : ℝ) ^ M / (n : ℝ)) (fun n => by positivity) z
    beta_reduce at key
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 z, ((d.divisors.card : ℕ) : ℝ) ^ M / (d : ℝ) :=
      Finset.sum_nonneg (fun d _ => by positivity)
    calc ∑ d ∈ Finset.Icc 1 z, ((d.divisors.card : ℕ) : ℝ) ^ (M + 1) / (d : ℝ)
        ≤ _ := Finset.sum_le_sum h1
      _ ≤ _ := key
      _ ≤ ((1 + Real.log z) ^ (2 ^ M)) ^ 2 := pow_le_pow_left₀ hnn ih 2
      _ = (1 + Real.log z) ^ (2 ^ (M + 1)) := by rw [← pow_mul, pow_succ]

private theorem divisor_pow_sum_le_c431x6178 (k N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℕ) : ℝ) ^ k
      ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := by
  have h := harmonic_divisor_pow_sum_c431x6178 k N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hN)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have hdN : (d:ℝ) ≤ N := by exact_mod_cast hd.2
  have hp : (0:ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) ^ k := by positivity
  rw [mul_div_assoc', le_div_iff₀ hd0]
  nlinarith

private theorem short_variable_moment_c431x6178 (B : ℝ) :
    ∃ c C : ℝ, ∀ Y : ℝ, C ≤ Y →
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤
        C * Y * Real.log Y ^ c := by
  set k : ℕ := ⌈2 * B⌉₊ with hk
  refine ⟨((2 ^ k : ℕ) : ℝ), max 3 (2 * 3 ^ (2 ^ k)), fun Y hY => ?_⟩
  have hY3 : (3:ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hC2 : (2:ℝ) * 3 ^ (2 ^ k) ≤ max 3 (2 * 3 ^ (2 ^ k)) := le_max_right _ _
  have hY0 : (0:ℝ) < Y := by linarith
  have hlogY : (1:ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; apply Nat.le_floor; push_cast; linarith
  have hNle : (N:ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    exact Real.log_le_log hN0 hNle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ N,
      ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤ ((m.divisors.card : ℕ) : ℝ) ^ k := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Ioc] at hm; omega
    have h1 : (1:ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  have hsub : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    omega
  have hpow : (1 + Real.log N) ^ (2 ^ k) ≤ (3 * Real.log Y) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLp : (0:ℝ) ≤ Real.log Y ^ (2 ^ k) := by positivity
  calc ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B)
      ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℕ) : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := divisor_pow_sum_le_c431x6178 k N
    _ ≤ (2 * Y) * (3 * Real.log Y) ^ (2 ^ k) :=
        mul_le_mul hNle hpow (by positivity) (by linarith)
    _ = (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) := by rw [mul_pow]; ring
    _ ≤ max 3 (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_right hC2 (mul_nonneg hY0.le hLp)
    _ = max 3 (2 * 3 ^ (2 ^ k)) * Y * Real.log Y ^ (((2 ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring

private theorem principal_small_real_c431x6178 (cn v φ q Y P w : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 1 ≤ φ) (hq : 0 ≤ q) (hqP : q ≤ P) (hP : 0 < P) (hY : 0 ≤ Y)
    (hwP : 1 ≤ w * P) :
    2 * (cn ^ 2 / φ ^ 2) * (q * Y / (2 * P ^ 2)) ≤ v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hφ2 : (1:ℝ) ≤ φ ^ 2 := by nlinarith
  have h1 : cn ^ 2 / φ ^ 2 ≤ v ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hφ2)]
  have h2 : q * Y / (2 * P ^ 2) ≤ Y * w / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : q ≤ w * P ^ 2 := by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hwP)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hY]
  have h0 : 0 ≤ q * Y / (2 * P ^ 2) := div_nonneg (mul_nonneg hq hY) (by positivity)
  have := mul_le_mul h1 h2 h0 (sq_nonneg v)
  linarith

private theorem principal_large_real_c431x6178 (cn v φ q lg l Y P w cJ : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 0 < φ) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hP : 0 < P) (hPq : P ≤ q)
    (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hw : 0 ≤ w) (hlw : l ^ 2 ≤ w * P ^ 2) :
    2 * (cn ^ 2 / φ ^ 2) * cJ ≤ 36 * v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hPφ : P ≤ 3 * l * φ := by nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have h1 : P ^ 2 ≤ (3 * l * φ) ^ 2 := pow_le_pow_left₀ hP.le hPφ 2
  have h2 : 1 ≤ 9 * w * φ ^ 2 := by
    have h3 : 1 * P ^ 2 ≤ (9 * w * φ ^ 2) * P ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlw (sq_nonneg φ)]
    exact le_of_mul_le_mul_right h3 (pow_pos hP 2)
  have h4 : cn ^ 2 / φ ^ 2 ≤ 9 * v ^ 2 * w := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg v)]
  have h5 : 0 ≤ 9 * v ^ 2 * w := by positivity
  have := mul_le_mul h4 hcJ hcJ0 h5
  linarith

private theorem exceptional_real_c431x6178 (cn v φ q lg l Y w cJ cE C5 e4 S S2 lc : ℝ)
    (hcn : 0 ≤ cn) (hcv : cn ≤ |v|) (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg)
    (hlg : lg ≤ 3 * l) (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hY : 0 ≤ Y)
    (hE : cE ^ 2 ≤ C5 ^ 2 * q * e4) (he4 : 0 ≤ e4) (hS : 0 ≤ S) (hS2 : S2 ≤ S * Y * lc)
    (hS20 : 0 ≤ S2) (hlc : 1 ≤ lc) (hw : l ^ 2 * e4 * lc ≤ w) :
    4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2) ≤
      36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hr2 : (q / φ) ^ 2 ≤ 9 * l ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2; linarith
  have hin : 2 * S2 + 2 * cJ * cn ^ 2 ≤ (2 * S + 4 * v ^ 2) * Y * lc := by
    have h1 : cJ * cn ^ 2 ≤ 2 * Y * v ^ 2 := mul_le_mul hcJ hcv2 (sq_nonneg _) (by linarith)
    have h2 : Y * v ^ 2 ≤ Y * v ^ 2 * lc :=
      le_mul_of_one_le_right (mul_nonneg hY (sq_nonneg _)) hlc
    linarith
  have hin0 : 0 ≤ 2 * S2 + 2 * cJ * cn ^ 2 := by
    have := mul_nonneg hcJ0 (sq_nonneg cn); linarith
  have hqφ0 : 0 ≤ 4 * (q / φ ^ 2) := by
    have := div_nonneg hq.le (sq_nonneg φ); linarith
  have hC5e : 0 ≤ C5 ^ 2 * e4 := mul_nonneg (sq_nonneg _) he4
  have hout : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have h1 : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) :=
      mul_le_mul_of_nonneg_left hE hqφ0
    have h2 : 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) = (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) := by
      field_simp
    have h3 : (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) ≤ (9 * l ^ 2) * (4 * (C5 ^ 2 * e4)) :=
      mul_le_mul_of_nonneg_right hr2 (by linarith)
    linarith
  have hout0 : 0 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have := mul_nonneg (sq_nonneg l) hC5e; linarith
  have hK0 : 0 ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y := by
    have h1 : 0 ≤ 2 * S + 4 * v ^ 2 := by have := sq_nonneg v; linarith
    have := mul_nonneg (mul_nonneg (sq_nonneg C5) h1) hY; linarith
  calc 4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2)
      ≤ (36 * l ^ 2 * C5 ^ 2 * e4) * ((2 * S + 4 * v ^ 2) * Y * lc) :=
        mul_le_mul hout hin hin0 hout0
    _ = 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * (l ^ 2 * e4 * lc) := by ring
    _ ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := mul_le_mul_of_nonneg_left hw hK0

private theorem complement_real_c431x6178 (φ q lg l Y w CE Cch eA : ℝ)
    (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hY : 0 ≤ Y)
    (hCE : CE ≤ Cch * Y * eA) (heA : 0 ≤ eA) (hw : l * eA ≤ w) :
    4 * (q / φ) * CE ≤ 12 * |Cch| * Y * w := by
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hYe : 0 ≤ Y * eA := mul_nonneg hY heA
  have h1 : CE ≤ |Cch| * (Y * eA) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cch) hYe; linarith
  have h10 : 0 ≤ |Cch| * (Y * eA) := mul_nonneg (abs_nonneg _) hYe
  have h2 : 4 * (q / φ) * CE ≤ 4 * (q / φ) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (q / φ) * (|Cch| * (Y * eA)) ≤ (3 * l) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_right hr h10
  have h4 : (|Cch| * Y) * (l * eA) ≤ (|Cch| * Y) * w :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) hY)
  linarith

private theorem prod_le_card_succ_mul_prod_pred_c431x6178 :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, 2 ≤ p) →
      ∏ p ∈ s, p ≤ (k + 1) * ∏ p ∈ s, (p - 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs h2
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨m, hmem, hmax⟩ : ∃ m, m ∈ s ∧ ∀ p ∈ s, p ≤ m :=
      ⟨s.max' hne, Finset.max'_mem s hne, fun p hp => Finset.le_max' s p hp⟩
    have hsub : s ⊆ Finset.Icc 2 m := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨h2 p hp, hmax p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, hs] at hcard
    have hm2 : 2 ≤ m := h2 m hmem
    have hmk : k + 2 ≤ m := by omega
    have hec : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmem, hs]; rfl
    have ih' := ih (s.erase m) hec (fun p hp => h2 p (Finset.mem_of_mem_erase hp))
    rw [← Finset.mul_prod_erase s (fun p => p) hmem,
      ← Finset.mul_prod_erase s (fun p => p - 1) hmem]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (d + 1) * ∏ p ∈ s.erase (d + 1), p
        ≤ (d + 1) * ((k + 1) * ∏ p ∈ s.erase (d + 1), (p - 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = ((d + 1) * (k + 1)) * ∏ p ∈ s.erase (d + 1), (p - 1) := by ring
      _ ≤ ((k + 1 + 1) * d) * ∏ p ∈ s.erase (d + 1), (p - 1) := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (k + 1 + 1) * (d * ∏ p ∈ s.erase (d + 1), (p - 1)) := by ring

private theorem totient_ratio_c431x6178 (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
  have hkey := prod_le_card_succ_mul_prod_pred_c431x6178 q.primeFactors.card q.primeFactors rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have htot := Nat.totient_mul_prod_primeFactors q
  have hPpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hnat : q ≤ q.totient * (q.primeFactors.card + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hPpos
    calc q * ∏ p ∈ q.primeFactors, p
        ≤ q * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hkey
      _ = (q.primeFactors.card + 1) * (q * ∏ p ∈ q.primeFactors, (p - 1)) := by ring
      _ = (q.primeFactors.card + 1) * (q.totient * ∏ p ∈ q.primeFactors, p) := by rw [htot]
      _ = q.totient * (q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, p := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq), Real.rpow_natCast]
    exact_mod_cast hpow
  have hnatR : (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast hnat
  calc (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := hnatR
    _ ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith

/-- LEAF. The rational arc term bound. With the exceptional cardinality, the
coefficient energy and the complementary character energy bounds, every
modulus at most the Farey order has its principal, exceptional and
complementary character arc contribution bounded by a uniform constant times
length times a fixed power of log x. OPEN. -/

private theorem arc_sum_fixed_c431x6178 (ε D L A c x v S C5 Cch : ℝ) (b : ℕ → ℂ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hε : 0 < ε) (he : ε < 1 / 100) (hD : L / 2 + 2 ≤ D) (hL : 0 < L) (hc : 0 ≤ c)
    (hA1 : 2 + c + L ≤ 4 * A) (hA2 : L + 1 ≤ A) (hx1 : 1 < x) (hl : 2 ≤ Real.log x)
    (hS : 0 ≤ S)
    (hS2 : ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 ≤
      S * length512 ε x * Real.log x ^ c)
    (h5 : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ((E q).card : ℝ) ≤ C5 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (hch : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q) ≤
        Cch * length512 ε x * Real.log x ^ (-A)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) + 12 * |Cch|) *
            length512 ε x * Real.log x ^ (-L) := by
  intro q hq1 hqQ
  have hx0 : 0 < x := by linarith
  have hθ : (order512 ε x : ℝ) ≤ x := by
    unfold order512 length512
    refine le_trans (Nat.floor_le (by positivity)) ?_
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    refine le_trans (half_le_self (Real.rpow_nonneg hx0.le _)) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num; nlinarith)).trans_eq
      (Real.rpow_one x)
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hch' := hch q hq1 hqQ
  have hE := h5 q hq1 hqQ
  generalize characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
    = CE at hch' ⊢
  have hcJ : ((support561 (length512 ε x)).card : ℝ) ≤ 2 * length512 ε x := by
    unfold support561; rw [Nat.card_Ioc]
    refine le_trans ?_ (Nat.floor_le (by linarith))
    exact_mod_cast Nat.sub_le _ _
  have hS20 : 0 ≤ ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 :=
    Finset.sum_nonneg (fun m _ => sq_nonneg _)
  generalize ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 = S2 at hS2 hS20 ⊢
  have hcJ0 : (0:ℝ) ≤ ((support561 (length512 ε x)).card : ℝ) := Nat.cast_nonneg _
  generalize ((support561 (length512 ε x)).card : ℝ) = cJ at hcJ hcJ0 ⊢
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hcn0 : 0 ≤ ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ := norm_nonneg _
  have hcnv : ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ≤ |v| := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (le_trans hlogY1 (le_abs_self _))
  generalize ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ = cn at hcn0 hcnv ⊢
  have hY0 : 0 ≤ length512 ε x := by linarith
  generalize length512 ε x = Y at *
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hφ1 : (1:ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0:ℝ) < (q.totient : ℝ) := by linarith
  have hqφ := totient_ratio_c431x6178 q hq1
  have hqx : (q:ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hθ
  have hl0 : 0 < Real.log x := by linarith
  have hl1 : 1 ≤ Real.log x := by linarith
  have hlg : 1 + Real.logb 2 q ≤ 3 * Real.log x := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlq : Real.log q ≤ Real.log x := Real.log_le_log hq0 hqx
    have : Real.logb 2 q ≤ 2 * Real.log x := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hl0 (sub_pos.mpr h2)]
    linarith
  generalize (1 + Real.logb 2 q) = lg at hqφ hlg
  generalize (q.totient : ℝ) = φ at *
  have hw0 : 0 ≤ Real.log x ^ (-L) := Real.rpow_nonneg hl0.le _
  have hP0 : 0 < Real.log x ^ (2 * D) := Real.rpow_pos_of_pos hl0 _
  have hP4 : Real.log x ^ (4 * D) = (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hwP : 1 ≤ Real.log x ^ (-L) * Real.log x ^ (2 * D) := by
    rw [← Real.rpow_add hl0]; exact Real.one_le_rpow hl1 (by linarith)
  have hlw : Real.log x ^ 2 ≤ Real.log x ^ (-L) * (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← hP4, ← Real.rpow_add hl0]
    calc Real.log x ^ 2 = Real.log x ^ (2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have he40 : 0 ≤ Real.log x ^ (-4 * A) := Real.rpow_nonneg hl0.le _
  have he4sq : (Real.log x ^ (-2 * A)) ^ 2 = Real.log x ^ (-4 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hlc : 1 ≤ Real.log x ^ c := Real.one_le_rpow hl1 hc
  have hw2 : Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c ≤ Real.log x ^ (-L) := by
    calc Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c
        = Real.log x ^ ((2:ℝ) + -4 * A + c) := by
          rw [Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have heA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hl0.le _
  have hw3 : Real.log x * Real.log x ^ (-A) ≤ Real.log x ^ (-L) := by
    calc Real.log x * Real.log x ^ (-A) = Real.log x ^ ((1:ℝ) + -A) := by
          rw [Real.rpow_add hl0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hE2 : ((E q).card : ℝ) ^ 2 ≤ C5 ^ 2 * q * Real.log x ^ (-4 * A) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
    rw [mul_pow, mul_pow, he4sq] at this
    have hs : ((q:ℝ) ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    rw [hs] at this; exact this
  have T2 := exceptional_real_c431x6178 cn v φ q lg (Real.log x) Y (Real.log x ^ (-L)) cJ
    ((E q).card : ℝ) C5 (Real.log x ^ (-4 * A)) S S2 (Real.log x ^ c)
    hcn0 hcnv hφ0 hq0 hqφ hlg hcJ0 hcJ hY0 hE2 he40 hS hS2 hS20 hlc hw2
  have T3 := complement_real_c431x6178 φ q lg (Real.log x) Y (Real.log x ^ (-L)) CE Cch
    (Real.log x ^ (-A)) hφ0 hq0 hqφ hlg hY0 hch' heA0 hw3
  have hvYw : 0 ≤ v ^ 2 * Y * Real.log x ^ (-L) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY0) hw0
  by_cases hsmall : q ≤ ⌊Real.log x ^ (2 * D)⌋₊
  · rw [ite_eq_left hsmall]
    have hqP : (q:ℝ) ≤ Real.log x ^ (2 * D) :=
      le_trans (by exact_mod_cast hsmall) (Nat.floor_le hP0.le)
    have T1 := principal_small_real_c431x6178 cn v φ q Y (Real.log x ^ (2 * D)) (Real.log x ^ (-L))
      hcn0 hcnv hφ1 hq0.le hqP hP0 hY0 hwP
    rw [hP4]; linarith
  · rw [ite_eq_right hsmall]
    have hPq : Real.log x ^ (2 * D) ≤ q := (Nat.lt_of_floor_lt (not_le.mp hsmall)).le
    have T1 := principal_large_real_c431x6178 cn v φ q lg (Real.log x) Y (Real.log x ^ (2 * D))
      (Real.log x ^ (-L)) cJ hcn0 hcnv hφ0 hqφ hlg hP0 hPq hcJ0 hcJ hw0 hlw
    linarith

private theorem split_of_window_c431x6178
    (hwindow_leaf : type_of% @leaf_window_bound561) :
    type_of% @leaf_local_energy_from_characters561_split := by
  intro B
  obtain ⟨c1, C1, hmom⟩ := short_variable_moment_c431x6178 B
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hchar L hL
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨L / 2 + 2, fun D hD => ?_⟩
  have hA : 0 < L + 3 + |c1| := by have := abs_nonneg c1; linarith
  obtain ⟨C5, hC5⟩ := h5 _ hA
  obtain ⟨Cch, hCch⟩ := hchar _ hA
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact mul_pos (mul_pos (by linarith) (by norm_num)) (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, 6 * Real.log x ^ (2 * D) ≤ x ^ θ := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * D) hθ0).bound (show (0:ℝ) < 1 / 6 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx2) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop, C1 ≤ x ^ (11 / 20 + ε : ℝ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (ev1.and ev2)
  let K : ℝ := 36 * v ^ 2 + 36 * C5 ^ 2 * (2 * (C2 ^ 2 * |C1|) + 4 * v ^ 2) + 12 * |Cch|
  refine ⟨max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))), fun x hx ζ => ?_⟩
  have hx' := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hxX0, hxe, hx5, hxch, hxK⟩ := hx'
  obtain ⟨hev1, hev2⟩ := hX0 x hxX0
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hx1 : 1 < x := by
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
  have hl : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hY0 : 0 ≤ length512 ε x := by linarith
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hlogYle : Real.log (length512 ε x) ≤ Real.log x := by rw [hlogY]; nlinarith
  have hS2 : ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2 ≤
      C2 ^ 2 * |C1| * length512 ε x * Real.log x ^ |c1| := by
    have hm := hmom (length512 ε x) hev2
    have a1 : Real.log (length512 ε x) ^ c1 ≤ Real.log x ^ |c1| :=
      (Real.rpow_le_rpow_of_exponent_le hlogY1 (le_abs_self c1)).trans
        (Real.rpow_le_rpow (by linarith) hlogYle (abs_nonneg _))
    have a0 : 0 ≤ Real.log (length512 ε x) ^ c1 := Real.rpow_nonneg (by linarith) _
    have a2 : C1 * length512 ε x * Real.log (length512 ε x) ^ c1 ≤
        |C1| * length512 ε x * Real.log x ^ |c1| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0) a0).trans
        (mul_le_mul_of_nonneg_left a1 (mul_nonneg (abs_nonneg _) hY0))
    calc ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            C2 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have := pow_le_pow_left₀ (norm_nonneg _) (hC2 x m).2 2
          rw [mul_pow] at this
          have e : (((m.divisors.card : ℕ) : ℝ) ^ B) ^ 2 =
              ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
          rw [e] at this; exact this
      _ = C2 ^ 2 * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := (Finset.mul_sum _ _ _).symm
      _ ≤ C2 ^ 2 * (C1 * length512 ε x * Real.log (length512 ε x) ^ c1) :=
          mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ ≤ C2 ^ 2 * (|C1| * length512 ε x * Real.log x ^ |c1|) :=
          mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ = _ := by ring
  have harc := arc_sum_fixed_c431x6178 ε D L (L + 3 + |c1|) |c1| x v (C2 ^ 2 * |C1|) C5 Cch (b x)
    (E (L + 3 + |c1|) x) hε he hD hL (abs_nonneg _) (by linarith [abs_nonneg c1])
    (by linarith [abs_nonneg c1]) hx1 hl (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hS2
    (fun q hq1 hqQ => (hC5 x hx5 q hq1 hqQ).1) (fun q hq1 hqQ => hCch x hxch q hq1 hqQ)
  have hQeq : order512 ε x = ⌊x ^ θ / 2⌋₊ := by
    unfold order512 length512
    rw [hθ, Real.rpow_mul hx0.le, Real.rpow_mul hx0.le]
  have hP1 : 1 ≤ Real.log x ^ (2 * D) := Real.one_le_rpow (by linarith) (by linarith)
  have hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x := by
    rw [hQeq, Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le (le_trans zero_le_one hP1)
    linarith
  have hQ2 : 2 ≤ order512 ε x := by omega
  have hwin := hwindow_leaf ε D x (b x) v (E (L + 3 + |c1|) x) ζ _ hx1 hQ2 hQD harc
  refine hwin.trans ?_
  have hYw : 0 ≤ length512 ε x * Real.log x ^ (-L) :=
    mul_nonneg hY0 (Real.rpow_nonneg (by linarith) _)
  have hKle : 2 * K ≤ max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))) :=
    (le_max_right Cch (2 * K)).trans ((le_max_right C5 _).trans
      ((le_max_right (Real.exp 2) _).trans (le_max_right X0 _)))
  have := mul_le_mul_of_nonneg_right hKle hYw
  linarith

/-- FALSE as stated: the rational arc window bound lacks the coprimality support
hypothesis. The even-support oscillatory family from LocalEnergyFalse512 satisfies
the arc inputs but has unbounded local minor energy. -/
theorem not_leaf_window_bound561 :
    ¬ (type_of% @leaf_window_bound561) := by
  intro hwindow_leaf
  apply Section2MS.leaf_minor_local_energy512_false
  intro B
  obtain ⟨ε₀, hε₀, hlocal⟩ := split_of_window_c431x6178 hwindow_leaf B
  obtain ⟨G, hG, hGall⟩ := leaf_gallagher561
  obtain ⟨V, hV, hSV⟩ := leaf_saffari_vaughan561_split
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he
  unfold Section2MS.Theorem2With
  intro a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5
  refine hlocal ε hε he a b u v E h1 h2 h3 h4 h5 ?_
  intro A hA
  obtain ⟨C₀, hC₀⟩ := h5 A hA
  let C : ℝ := max (max C₀ 3) (G * V * |C₀|)
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hxC : C₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hY : 1 ≤ length512 ε x :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hQ : 1 ≤ order512 ε x := hq.trans hqQ
  let Y := length512 ε x
  let T : ℝ := (q : ℝ) * order512 ε x
  have hY0 : 0 ≤ Y := by dsimp [Y]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)) (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hTY : T ≤ Y := by
    calc
      T ≤ (order512 ε x : ℝ) ^ 2 := by
        dsimp [T]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
      _ ≤ Y := order_square_le_length561 ε x hY
  let M : ℝ := |C₀| * T ^ 2 * Y * Real.log x ^ (-A)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmulti (z : ℝ) (hz0 : T / (6 * Y) ≤ z) (hz1 : z ≤ 6 * T / Y) :
      multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤ M := by
    have hh := (hC₀ x hxC q hq hqQ).2 z hz0 (by simpa [T, Y, length512, order512, mul_assoc] using hz1)
    change multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤
      C₀ * T ^ 2 * Y * Real.log x ^ (-A) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg T)) hY0)
      (Real.rpow_nonneg hlog0.le _))
  have hfixed := hSV Y T hY hT hTY (b x) v q (E A x q) M hM hmulti
  have henergy := hGall Y T hY hT hTY (b x) v q (E A x q)
  calc
    characterEnergy561 Y T (b x) v q (E A x q) ≤ G / T ^ 2 * fixedWindowMoment561 Y T (b x) v q (E A x q) := henergy
    _ ≤ G / T ^ 2 * (V * M) := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = (G * V * |C₀|) * Y * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp [ne_of_gt hT]
    _ ≤ C * Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)
        (Real.rpow_nonneg hlog0.le _)

end LeanLab.BHP1997.Decomp561d
