import LeanLab.KumchevLiu2007.SecondDyadicCases1122

namespace LeanLab.KumchevLiu2007.SecondDyadicCases1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED, S154. Three distinct primes at least z dividing m force z^3 at most m, so if
m < Y^(1/2) at most z^3, at most two such primes divide m. -/
private theorem three_primes_le (z Y : ℝ) (hz : Y ^ (1 / 2 : ℝ) ≤ z ^ 3) (hz0 : 0 ≤ z)
    (m : ℕ) (hm : (m : ℝ) < Real.sqrt Y) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ z ≤ (p : ℝ) ∧ p ∣ m) (hm0 : m ≠ 0) : s.card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  obtain ⟨pa, za, da⟩ := hs a ha
  obtain ⟨pb, zb, db⟩ := hs b hb
  obtain ⟨pc, zc, dc⟩ := hs c hc
  have cab : Nat.Coprime a b := (Nat.coprime_primes pa pb).2 hab
  have cac : Nat.Coprime a c := (Nat.coprime_primes pa pc).2 hac
  have cbc : Nat.Coprime b c := (Nat.coprime_primes pb pc).2 hbc
  have hd : a * b * c ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_mul_iff_left.2 ⟨cac, cbc⟩)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd cab da db) dc
  have hle : a * b * c ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
  have hle' : (a : ℝ) * b * c ≤ m := by exact_mod_cast hle
  have h3 : z ^ 3 ≤ (a : ℝ) * b * c := by
    have h1 : z * z ≤ (a : ℝ) * b := mul_le_mul za zb hz0 (by linarith)
    calc z ^ 3 = z * z * z := by ring
      _ ≤ (a : ℝ) * b * c := mul_le_mul h1 zc hz0 (by positivity)
  rw [Real.sqrt_eq_rpow] at hm
  linarith

/-- PROVED, S1 burst-20261127. A finite set of naturals inside an open real interval of
length l has at most l + 1 elements. -/
private theorem card_le_of_mem_Ioo (T : Finset ℕ) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ∀ m ∈ T, a < (m : ℝ) ∧ (m : ℝ) < a + ℓ) : (T.card : ℝ) ≤ ℓ + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp; linarith
  have hsub : T ⊆ Finset.Icc (T.min' hT) (T.max' hT) := fun m hm =>
    Finset.mem_Icc.mpr ⟨T.min'_le m hm, T.le_max' m hm⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hle : T.min' hT ≤ T.max' hT := T.min'_le _ (T.max'_mem hT)
  have h1 := h _ (T.min'_mem hT)
  have h2 := h _ (T.max'_mem hT)
  have hc' : (T.card : ℝ) ≤ ((T.max' hT : ℕ) : ℝ) + 1 - (T.min' hT : ℕ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  linarith

/-- PROVED, S1 burst-20261127. The multiples of d at least one inside an open real interval
of length l number at most l / d + 1. -/
private theorem card_mult_le (T : Finset ℕ) (d : ℕ) (hd : 1 ≤ d) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ∀ m ∈ T, d ∣ m ∧ a < (m : ℝ) ∧ (m : ℝ) < a + ℓ) :
    (T.card : ℝ) ≤ ℓ / d + 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hinj : Set.InjOn (fun m : ℕ => m / d) T := by
    intro x hx y hy hxy
    simp only at hxy
    rw [← Nat.div_mul_cancel (h x hx).1, ← Nat.div_mul_cancel (h y hy).1, hxy]
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_of_mem_Ioo _ (a / d) (ℓ / d) (div_nonneg hℓ hd0.le)
  intro k hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hdm, h1, h2⟩ := h m hm
  have hm' : ((m / d : ℕ) : ℝ) = (m : ℝ) / d := by
    rw [Nat.cast_div hdm hd0.ne']
  rw [hm']
  constructor
  · exact div_lt_div_of_pos_right h1 hd0
  · rw [← add_div]; exact div_lt_div_of_pos_right h2 hd0

/-- PROVED, S1 burst-20261127. Every divisor of m is at most K or a cofactor m / e of a
divisor e at most K, when d * d at most m forces d at most K, so tau of m is at most twice
the number of divisors of m in [1, K]. -/
private theorem divisors_card_le (m K : ℕ) (hm : m ≠ 0) (hK : ∀ d : ℕ, d * d ≤ m → d ≤ K) :
    m.divisors.card ≤ 2 * ((Finset.Icc 1 K).filter (· ∣ m)).card := by
  set S := (Finset.Icc 1 K).filter (· ∣ m)
  have hsub : m.divisors ⊆ S ∪ S.image (fun e => m / e) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hdm; exact hm hdm)
    by_cases hsq : d * d ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hK d hsq⟩, hdm⟩)
    · replace hsq := not_le.mp hsq
      apply Finset.mem_union_right
      obtain ⟨e, he⟩ := hdm
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at he; exact hm he)
      have hed : e < d := by
        by_contra hc; replace hc := not_lt.mp hc
        have : d * d ≤ d * e := Nat.mul_le_mul_left d hc
        omega
      have hee : e * e ≤ m := by
        rw [he]; exact Nat.mul_le_mul_right e hed.le
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨he1, hK e hee⟩, ⟨d, by rw [he]; ring⟩⟩, ?_⟩
      rw [he, Nat.mul_div_cancel _ (by omega)]
  calc m.divisors.card ≤ (S ∪ S.image (fun e => m / e)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun e => m / e)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by ring

/-- PROVED, S1 burst-20261127. The hyperbola bound for tau over a short interval: the sum
of tau over the naturals of an interval of length l whose small divisors are at most K is at
most 2 (l (1 + log K) + K), by swapping the sums and the harmonic bound. -/
private theorem tau_sum_le (T : Finset ℕ) (K : ℕ) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ∀ m ∈ T, m ≠ 0 ∧ a < (m : ℝ) ∧ (m : ℝ) < a + ℓ ∧ ∀ d : ℕ, d * d ≤ m → d ≤ K) :
    (∑ m ∈ T, (m.divisors.card : ℝ)) ≤ 2 * (ℓ * (1 + Real.log K) + K) := by
  have h1 : (∑ m ∈ T, (m.divisors.card : ℝ)) ≤
      ∑ m ∈ T, (2 * (((Finset.Icc 1 K).filter (· ∣ m)).card : ℝ)) := by
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hm0, -, -, hK⟩ := h m hm
    exact_mod_cast divisors_card_le m K hm0 hK
  have h2 : (∑ m ∈ T, (((Finset.Icc 1 K).filter (· ∣ m)).card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 K, ((T.filter (d ∣ ·)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have h3 : ∀ d ∈ Finset.Icc 1 K, ((T.filter (d ∣ ·)).card : ℝ) ≤ ℓ / d + 1 := by
    intro d hd
    apply card_mult_le _ d (Finset.mem_Icc.mp hd).1 a ℓ hℓ
    intro m hm
    obtain ⟨hmT, hdm⟩ := Finset.mem_filter.mp hm
    obtain ⟨-, h1, h2, -⟩ := h m hmT
    exact ⟨hdm, h1, h2⟩
  have h4 : (∑ d ∈ Finset.Icc 1 K, (ℓ / d + 1 : ℝ)) ≤ ℓ * (1 + Real.log K) + K := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    have hh : (∑ d ∈ Finset.Icc 1 K, (ℓ / d : ℝ)) = ℓ * (harmonic K : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [hh]
    have := harmonic_le_one_add_log K
    nlinarith
  rw [← Finset.mul_sum, h2] at h1
  have := Finset.sum_le_sum h3
  linarith

/-- PROVED, S1 burst-20261127. On the edge stretch t in [Y - 2H, Y], every m of the short sum
lies in (sqrt Y - 2H / sqrt Y, sqrt Y) with small divisors at most Y^(1/4), so by tau_sum_le
the squared tau sum is at most 32 H^2 (1 + log Y)^2 / Y + 8 sqrt Y. -/
private theorem edge_tau_core (Y H t : ℝ) (hY : 1 ≤ Y) (hH : 0 ≤ H) (ht : Y - 2 * H ≤ t) :
    (∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (m.divisors.card : ℝ)) ^ 2 ≤
      32 * H ^ 2 * (1 + Real.log Y) ^ 2 / Y + 8 * Real.sqrt Y := by
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hsY2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by linarith)
  set ℓ := 2 * H / Real.sqrt Y with hℓdef
  have hℓ : 0 ≤ ℓ := div_nonneg (by linarith) hsY.le
  set K := ⌊Real.sqrt (Real.sqrt Y)⌋₊ with hKdef
  have hsum := tau_sum_le ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)) K (Real.sqrt Y - ℓ) ℓ hℓ ?_
  rotate_left
  · intro m hm
    obtain ⟨hmw, htm, -⟩ := Finset.mem_filter.mp hm
    obtain ⟨-, hlo, hhi⟩ := Finset.mem_filter.mp hmw
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hlo
    refine ⟨by exact_mod_cast hm0.ne', ?_, by linarith, ?_⟩
    · -- sqrt Y - m < 2H / sqrt Y
      have hmY : (m : ℝ) ^ 2 > Y - 2 * H := lt_of_le_of_lt ht htm
      have key : (Real.sqrt Y - m) * Real.sqrt Y < 2 * H := by
        nlinarith
      have : Real.sqrt Y - m < ℓ := by
        rw [hℓdef, lt_div_iff₀ hsY]; exact key
      linarith
    · intro d hd
      apply Nat.le_floor
      have hdm : ((d : ℝ)) * d ≤ m := by exact_mod_cast hd
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      rw [Real.le_sqrt hd0 hsY.le]
      nlinarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKle : (K : ℝ) ≤ Real.sqrt (Real.sqrt Y) := Nat.floor_le (Real.sqrt_nonneg _)
  have hss : Real.sqrt (Real.sqrt Y) ^ 2 = Real.sqrt Y := Real.sq_sqrt hsY.le
  have hlogK : Real.log K ≤ Real.log Y := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]; simp; exact Real.log_nonneg hY
    · apply Real.log_le_log (by exact_mod_cast h0)
      have h1 : Real.sqrt (Real.sqrt Y) ≤ Real.sqrt Y := by
        rw [Real.sqrt_le_left]
        · nlinarith [Real.sqrt_nonneg Y, Real.one_le_sqrt.mpr hY]
        · exact hsY.le
      have h2 : Real.sqrt Y ≤ Y := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  set S := (∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (m.divisors.card : ℝ))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : S ≤ 2 * ℓ * (1 + Real.log Y) + 2 * Real.sqrt (Real.sqrt Y) := by
    have : ℓ * (1 + Real.log K) ≤ ℓ * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ
    linarith
  have hℓ2 : ℓ ^ 2 = 4 * H ^ 2 / Y := by
    rw [hℓdef, div_pow, hsY2]; ring
  have hfin : (2 * ℓ * (1 + Real.log Y) + 2 * Real.sqrt (Real.sqrt Y)) ^ 2 ≤
      8 * ℓ ^ 2 * (1 + Real.log Y) ^ 2 + 8 * Real.sqrt Y := by
    nlinarith [sq_nonneg (2 * ℓ * (1 + Real.log Y) - 2 * Real.sqrt (Real.sqrt Y))]
  calc S ^ 2 ≤ (2 * ℓ * (1 + Real.log Y) + 2 * Real.sqrt (Real.sqrt Y)) ^ 2 :=
        pow_le_pow_left₀ hS0 hS 2
    _ ≤ 8 * ℓ ^ 2 * (1 + Real.log Y) ^ 2 + 8 * Real.sqrt Y := hfin
    _ = 32 * H ^ 2 * (1 + Real.log Y) ^ 2 / Y + 8 * Real.sqrt Y := by
        rw [hℓ2]; ring

/-- LEAF: Bound each block coefficient by twice the divisor count, using the size
of the square window to allow at most two large prime factors. -/
theorem case2_edge_coef_norm_le (X ε B M D : ℝ) (hX : 1 ≤ X) (hε : 0 < ε) (m : ℕ)
    (hm : m ∈ squareWindow (windowY X ε)) :
    ‖∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
        (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
        p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
          (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 2 * (m.divisors.card : ℝ) := by
  set Y := windowY X ε with hYdef
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by linarith)
  have hmw := (Finset.mem_filter.1 hm).2
  have hsq : 0 < Real.sqrt Y := Real.sqrt_pos.2 (by linarith)
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hmw; simp at hmw; linarith [hmw.1]
  set z := Y ^ (1 / 6 + ε / 2) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg (by linarith) _
  have hz3 : Y ^ (1 / 2 : ℝ) ≤ z ^ 3 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hY (by push_cast; linarith)
  set P := ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧
        (p : ℝ) < Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) with hP
  have hcard : P.card ≤ 2 := by
    refine three_primes_le z Y hz3 hz0 m hmw.2 P (fun p hp => ?_) hm0
    have h := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ P, ‖∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime →
      r ∣ d → (r : ℝ) < z)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ (m.divisors.card : ℝ) := by
    intro p hp
    have hpm : p ∣ m := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.2.2.2
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime →
        r ∣ d → (r : ℝ) < z)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      intro d _
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime →
        r ∣ d → (r : ℝ) < z)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) ⊆
        m.divisors :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        (Nat.divisors_subset_of_dvd hm0 (Nat.div_dvd_of_dvd hpm)))
    exact_mod_cast Finset.card_le_card hsub
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (P.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have h0 : (0 : ℝ) ≤ m.divisors.card := Nat.cast_nonneg _
  nlinarith
/-- LEAF: Estimate the square of the divisor-count sum on the short edge
interval, uniformly on the stated edge stretch. -/
theorem case2_edge_tau_sum (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ t : ℝ, windowY X ε - 2 * H ≤ t → t ≤ windowY X ε →
        (∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (m.divisors.card : ℝ)) ^ 2 ≤ C * H / Real.log X ^ A := by
  refine ⟨(A + 2) / 4, by positivity, fun B hB ε hε hε6 => ?_⟩
  have ho := (isLittleO_log_rpow_rpow_atTop (A + 4 * B)
    (by norm_num : (0 : ℝ) < 7 / 72)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp ho
  refine ⟨136, max 3 X1, by norm_num, (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _), fun X H hX hlo hhi t ht1 _ => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < L := by linarith
  set P := L ^ B with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 B
  have hP4 : P ^ (-4 : ℤ) = 1 / P ^ 4 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  have hP4' : P ^ 4 = L ^ (4 * B) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  set Y := windowY X ε with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hX0 _)
    (zpow_pos hP0 _)) hlo
  have hcore := edge_tau_core Y H t hY1 hHpos.le ht1
  refine hcore.trans ?_
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  -- log Y ≤ L
  have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := by
    rw [hYdef, windowY, Real.log_rpow hX0]
  have h1lY : 1 + Real.log Y ≤ 2 * L := by rw [hlogY]; nlinarith
  have hlY0 : 0 ≤ 1 + Real.log Y := by linarith [Real.log_nonneg hY1]
  -- H / Y ≤ 1 / P^4
  have hHY : H / Y ≤ 1 / P ^ 4 := by
    rw [div_le_iff₀ (by linarith)]; rw [hP4] at hhi; linarith
  -- L^A * L^2 ≤ P^4
  have hpow : L ^ A * L ^ 2 ≤ P ^ 4 := by
    rw [hP4', ← Real.rpow_natCast, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast; linarith
  have hP4pos : 0 < P ^ 4 := by positivity
  have hterm1 : 32 * H ^ 2 * (1 + Real.log Y) ^ 2 / Y ≤ 128 * H / L ^ A := by
    have e1 : 32 * H ^ 2 * (1 + Real.log Y) ^ 2 / Y = 32 * H * (H / Y) * (1 + Real.log Y) ^ 2 := by
      field_simp
    rw [e1]
    have hsq : (1 + Real.log Y) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have : H / Y * (L ^ A * L ^ 2) ≤ 1 := by
      calc H / Y * (L ^ A * L ^ 2) ≤ 1 / P ^ 4 * P ^ 4 :=
            mul_le_mul hHY hpow (by positivity) (by positivity)
        _ = 1 := by field_simp
    rw [le_div_iff₀ hLA]
    have hHY0 : 0 ≤ H / Y := div_nonneg hHpos.le (by linarith)
    calc 32 * H * (H / Y) * (1 + Real.log Y) ^ 2 * L ^ A
        ≤ 32 * H * (H / Y) * (4 * L ^ 2) * L ^ A := by gcongr
      _ = 128 * H * (H / Y * (L ^ A * L ^ 2)) := by ring
      _ ≤ 128 * H * 1 := by gcongr
      _ = 128 * H := by ring
  -- sqrt Y * L^A ≤ H
  have hsqY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, hYdef, windowY, ← Real.rpow_mul hX0.le]; ring_nf
  have hlit := hX1 X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
    abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hlit
  have hLsplit : L ^ (A + 4 * B) = L ^ A * P ^ 4 := by
    rw [hP4', Real.rpow_add hL0]
  rw [hLsplit] at hlit
  have hterm2 : 8 * Real.sqrt Y ≤ 8 * H / L ^ A := by
    rw [le_div_iff₀ hLA]
    have hHlo : X ^ (7 / 18 + ε) ≤ H * P ^ 4 := by
      rw [hP4] at hlo
      have := mul_le_mul_of_nonneg_right hlo hP4pos.le
      rwa [mul_assoc, one_div, inv_mul_cancel₀ hP4pos.ne', mul_one] at this
    have hXe : X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 : ℝ) ≤ X ^ (7 / 18 + ε) := by
      rw [← Real.rpow_add hX0]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      linarith
    have hs0 : 0 ≤ X ^ (7 / 24 + ε / 4) := (Real.rpow_pos_of_pos hX0 _).le
    have : Real.sqrt Y * L ^ A * P ^ 4 ≤ H * P ^ 4 := by
      rw [hsqY]
      calc X ^ (7 / 24 + ε / 4) * L ^ A * P ^ 4
          = X ^ (7 / 24 + ε / 4) * (L ^ A * P ^ 4) := by ring
        _ ≤ X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hlit hs0
        _ ≤ X ^ (7 / 18 + ε) := hXe
        _ ≤ H * P ^ 4 := hHlo
    have h' := le_of_mul_le_mul_right this hP4pos
    linarith
  have : 128 * H / L ^ A + 8 * H / L ^ A = 136 * H / L ^ A := by ring
  linarith
private theorem case2_edge_pointwise_of_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α M D : ℝ, ∀ t : ℝ, windowY X ε - 2 * H ≤ t → t ≤ windowY X ε →
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 ≤
            C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_tau_sum A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  refine ⟨4 * C, X0, by linarith, hX0, ?_⟩
  intro X H hX hlo hhi α M D t ht1 ht2
  have hX1 : 1 ≤ X := by linarith
  have hk := k X H hX hlo hhi t ht1 ht2
  set S := (squareWindow (windowY X ε)).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) with hS
  set T := ∑ m ∈ S, (m.divisors.card : ℝ) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun m _ => Nat.cast_nonneg _
  have hnorm : ‖∑ m ∈ S,
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
          (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
            (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ≤ 2 * T := by
    refine (norm_sum_le _ _).trans ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hf : ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hf, mul_one]
    exact case2_edge_coef_norm_le X ε B M D hX1 hε m (Finset.mem_filter.1 hm).1
  have hn0 := norm_nonneg (∑ m ∈ S,
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
          (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
            (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
  calc _ ≤ (2 * T) ^ 2 := pow_le_pow_left₀ hn0 hnorm 2
    _ = 4 * T ^ 2 := by ring
    _ ≤ 4 * (C * H / Real.log X ^ A) := by linarith [hk]
    _ = 4 * C * H / Real.log X ^ A := by ring

private theorem case2_edge_integral_le (S : Finset ℕ) (c : ℕ → ℂ) (Y H K : ℝ) (hH : 0 ≤ H)
    (h : ∀ t : ℝ, Y - 2 * H ≤ t → t ≤ Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤ K) :
    (∫ t in Y - 2 * H..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      2 * H * K := by
  have hab : Y - 2 * H ≤ Y := by linarith
  calc (∫ t in Y - 2 * H..Y,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)
      ≤ ∫ _t in Y - 2 * H..Y, K :=
        intervalIntegral.integral_mono_on hab
          (short_sum_sq_intervalIntegrable _ _ _ _ _) intervalIntegrable_const
          (fun t ht => h t ht.1 ht.2)
    _ = 2 * H * K := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem case2_edge_H_nonneg (X H B ε : ℝ) (hX : 2 ≤ X)
    (hlo : X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H) : 0 ≤ H := by
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h1 : 0 ≤ X ^ (7 / 18 + ε) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (Real.log X ^ B) ^ (-4 : ℤ) := zpow_nonneg (Real.rpow_nonneg hL _) _
  exact (mul_nonneg h1 h2).trans hlo

private theorem case2_edge_integral_of_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α M D : ℝ,
        (∫ t in windowY X ε - 2 * H..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_pointwise_of_leaves A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  refine ⟨2 * C, X0, by linarith, hX0, ?_⟩
  intro X H hX hlo hhi α M D
  have hH : 0 ≤ H := case2_edge_H_nonneg X H B ε (hX0.trans hX) hlo
  refine (case2_edge_integral_le _ _ _ H _ hH
    (fun t ht1 ht2 => k X H hX hlo hhi α M D t ht1 ht2)).trans (le_of_eq ?_)
  ring

/-- Assemble the coefficient, divisor-sum, and interval-integration steps. -/
theorem case2_edge_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        ∀ D : ℝ, Real.log X ^ B < D →
        D ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        (∫ t in windowY X ε - 2 * H..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_integral_of_leaves A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α _ _ _ _ _ _ M _ _ _ D _ _ =>
    k X H hX hlo hhi α M D⟩

end LeanLab.KumchevLiu2007.SecondDyadicCases1122

#print axioms LeanLab.KumchevLiu2007.SecondDyadicCases1122.case2_edge_split
