import LeanLab.Zhan1991.SPLIT_major_1122

/-!
P0068 Zhan 1991, page 271, step 4 of SPLIT_major_1122, the truncated singular series
`Σ_{q ≤ Q₁} μ(q) c_q(N)/φ(q)³ = 𝔖(N) + O(L⁻¹)`, split into the full series identity and the tail
bound; `singTruncEval_of_parts` is PROVED from the two. burst-20261122, session S80.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Zhan1991
open Real
open scoped ArithmeticFunction.Moebius

/-- The term `μ(q) c_q(N)/φ(q)³` of the singular series, page 271, `0` at `q = 0`. -/
noncomputable def singTerm (N q : ℕ) : ℝ :=
  if q = 0 then 0 else (μ q : ℝ) / (Nat.totient q : ℝ) ^ 3 * ramanujanC q N

/-- Page 271, the singular series as a series: `Σ_q μ(q) c_q(N)/φ(q)³ = 𝔖(N)` for odd `N`. -/
def SingSeriesIdentity : Prop := ∀ N : ℕ, Odd N → HasSum (singTerm N) (Sing N)

/-- Page 271, the tail beyond `Q₁ = L^d` is `O(L⁻¹)`, with the series absolutely convergent. -/
def SingSeriesTail : Prop :=
  ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d → ∃ K N₀ : ℝ, ∀ N : ℕ, Odd N → N₀ ≤ N →
    Summable (fun q => |singTerm N q|) ∧
    ∑' q : ℕ, (if ⌊Real.log N ^ d⌋₊ < q then |singTerm N q| else 0) ≤ K / Real.log N

/-- `singTrunc` is the partial sum of `singTerm` up to `⌊Q⌋`. PROVED. -/
theorem singTrunc_eq (N : ℕ) (Q : ℝ) :
    singTrunc N Q = ∑ q ∈ Finset.range (⌊Q⌋₊ + 1), singTerm N q := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  have h0 : singTerm N 0 = 0 := by simp [singTerm]
  rw [h0, zero_add]
  unfold singTrunc
  apply Finset.sum_congr
  · ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  intro q hq
  have : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  simp [singTerm, this]

set_option maxHeartbeats 800000 in
/-- Page 271, step 4 from the series identity and the tail bound. PROVED. -/
theorem singTruncEval_of_parts (hI : SingSeriesIdentity) (hT : SingSeriesTail) :
    SingTruncEval := by
  obtain ⟨d₀, hd₀, hT'⟩ := hT
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  obtain ⟨K, N₀, h⟩ := hT' d hd
  refine ⟨K, N₀, fun N hN hN0 => ?_⟩
  obtain ⟨hsum, htail⟩ := h N hN hN0
  set Q := ⌊Real.log N ^ d⌋₊
  have hS := hI N hN
  have hsf : Summable (singTerm N) := hS.summable
  -- Sing N = partial + tail
  have hsplit := hsf.sum_add_tsum_nat_add (Q + 1)
  have htrunc : singTrunc N (Real.log N ^ d) = ∑ q ∈ Finset.range (Q + 1), singTerm N q :=
    singTrunc_eq N _
  have heq : singTrunc N (Real.log N ^ d) - Sing N = -∑' q : ℕ, singTerm N (q + (Q + 1)) := by
    rw [htrunc, ← hS.tsum_eq, ← hsplit]; ring
  rw [heq, abs_neg]
  have hsabs : Summable (fun q : ℕ => |singTerm N (q + (Q + 1))|) :=
    (summable_nat_add_iff (Q + 1)).mpr hsum
  calc |∑' q : ℕ, singTerm N (q + (Q + 1))| ≤ ∑' q : ℕ, |singTerm N (q + (Q + 1))| := by
        have hs' : Summable (fun q : ℕ => ‖singTerm N (q + (Q + 1))‖) := by
          simpa [Real.norm_eq_abs] using hsabs
        have := norm_tsum_le_tsum_norm hs'
        simpa [Real.norm_eq_abs] using this
    _ = ∑' q : ℕ, (if Q < q then |singTerm N q| else 0) := by
        have hind : Summable (fun q : ℕ => if Q < q then |singTerm N q| else 0) :=
          hsum.of_nonneg_of_le (fun q => by split_ifs <;> simp [abs_nonneg])
            (fun q => by split_ifs <;> simp [abs_nonneg])
        rw [← hind.sum_add_tsum_nat_add (Q + 1)]
        have : ∑ q ∈ Finset.range (Q + 1), (if Q < q then |singTerm N q| else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro q hq
          have : ¬ Q < q := by have := Finset.mem_range.mp hq; omega
          simp [this]
        rw [this, zero_add]
        apply tsum_congr
        intro q
        have : Q < q + (Q + 1) := by omega
        simp [this]
    _ ≤ K / Real.log N := htail

/-- LEAF: Page 271, the singular series identity: `μ(q) c_q(N)/φ(q)³` is multiplicative with Euler
factor `1 - 1/(p-1)²` for `p ∣ N` and `1 + 1/(p-1)³` otherwise, absolutely summable since
`|c_q(N)| ≤ (q, N)`, so its sum is `Sing N`. MEDIUM. -/
theorem singSeriesIdentity_leaf : SingSeriesIdentity := by
  have card_coprime_l : ∀ q : ℕ,
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
    intro q
    rw [Nat.totient]
    congr 1
    apply Finset.filter_congr
    intro a _
    exact Nat.coprime_comm
  have abs_ramanujanC_le_l : ∀ q N : ℕ, |ramanujanC q N| ≤ Nat.totient q := by
    intro q N
    unfold ramanujanC
    calc _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          |Real.cos (2 * π * (a : ℝ) * N / q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => Real.abs_cos_le_one _)
      _ = Nat.totient q := by rw [Finset.sum_const, card_coprime_l]; simp
  have ramanujanC_one_l : ∀ N : ℕ, ramanujanC 1 N = 1 := by
    intro N
    unfold ramanujanC
    simp
  have sum_cos_range_l : ∀ q N : ℕ, 1 ≤ q →
      ∑ a ∈ Finset.range q, Real.cos (2 * π * (a : ℝ) * N / q) = if q ∣ N then (q : ℝ) else 0 := by
    intro q N hq
    have hq0 : (q : ℝ) ≠ 0 := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      exact this.ne'
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      have : ∀ a ∈ Finset.range q,
          Real.cos (2 * π * (a : ℝ) * ((q * k : ℕ) : ℝ) / q) = 1 := by
        intro a _
        have e : 2 * π * (a : ℝ) * ((q * k : ℕ) : ℝ) / q = ((a * k : ℕ) : ℝ) * (2 * π) := by
          push_cast; field_simp
        rw [e, Real.cos_nat_mul_two_pi]
      rw [Finset.sum_congr rfl this]; simp
    · set ζ : ℂ := Complex.exp (2 * π * Complex.I * N / q) with hζ
      have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
      have hpow : ∀ a : ℕ,
          ζ ^ a = Complex.exp (((2 * π * (a : ℝ) * N / q : ℝ) : ℂ) * Complex.I) := by
        intro a
        rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hre : ∑ a ∈ Finset.range q, Real.cos (2 * π * (a : ℝ) * N / q) =
          (∑ a ∈ Finset.range q, ζ ^ a).re := by
        rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro a _
        rw [hpow, Complex.exp_ofReal_mul_I_re]
      have hq1 : ζ ^ q = 1 := by
        rw [hζ, ← Complex.exp_nat_mul]
        have : (q : ℂ) * (2 * π * Complex.I * N / q) = (N : ℂ) * (2 * π * Complex.I) := by
          field_simp
        rw [this, Complex.exp_nat_mul_two_pi_mul_I]
      have hne : ζ ≠ 1 := by
        intro h1
        rw [hζ, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hI : (2 * π * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have e1 : (N : ℂ) = k * q := by
          have e2 : (N : ℂ) = (2 * π * Complex.I * N / q) * q / (2 * π * Complex.I) := by
            field_simp
          rw [e2, hk]; field_simp
        apply h
        have e3 : (N : ℤ) = k * q := by exact_mod_cast e1
        exact Int.natCast_dvd_natCast.mp ⟨k, by rw [e3]; ring⟩
      rw [hre, geom_sum_eq hne, hq1]; simp
  have ramanujanC_prime_l : ∀ p N : ℕ, p.Prime →
      ramanujanC p N = if p ∣ N then (p : ℝ) - 1 else -1 := by
    intro p N hp
    have hp1 := hp.one_le
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range p)
      (fun a => Nat.Coprime a p) (fun a : ℕ => Real.cos (2 * π * (a : ℝ) * N / p))
    have hnot : (Finset.range p).filter (fun a => ¬ Nat.Coprime a p) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hc⟩
        by_contra h0
        apply hc
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        omega
      · rintro rfl
        exact ⟨hp.pos, by simp [hp.ne_one]⟩
    rw [hnot, Finset.sum_singleton, sum_cos_range_l p N hp1] at hsplit
    unfold ramanujanC
    have h0 : Real.cos (2 * π * ((0 : ℕ) : ℝ) * N / p) = 1 := by simp
    rw [h0] at hsplit
    split_ifs at hsplit ⊢ <;> linarith
  have ramanujanC_mul_l : ∀ m n N : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      ramanujanC (m * n) N = ramanujanC m N * ramanujanC n N := by
    intro m n N hm hn hmn
    set A := (Finset.range m).filter (fun a => Nat.Coprime a m) with hA
    set B := (Finset.range n).filter (fun b => Nat.Coprime b n) with hB
    set C := (Finset.range (m * n)).filter (fun c => Nat.Coprime c (m * n)) with hC
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      exact this.ne'
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact this.ne'
    have hcm : ramanujanC m N = ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * N / m) := rfl
    have hcn : ramanujanC n N = ∑ b ∈ B, Real.cos (2 * π * (b : ℝ) * N / n) := rfl
    have hcmn : ramanujanC (m * n) N =
        ∑ c ∈ C, Real.cos (2 * π * (c : ℝ) * N / ((m * n : ℕ) : ℝ)) := rfl
    have hs : ∑ a ∈ A, Real.sin (2 * π * (a : ℝ) * N / m) = 0 :=
      ramanujan_sin_zero_z1122 m N hm
    have hR : ramanujanC m N * ramanujanC n N =
        ∑ x ∈ A ×ˢ B, Real.cos (2 * π * (x.1 : ℝ) * N / m + 2 * π * (x.2 : ℝ) * N / n) := by
      rw [hcm, hcn, Finset.sum_product, Finset.sum_mul_sum]
      have : ∀ a ∈ A, ∑ b ∈ B, Real.cos (2 * π * (a : ℝ) * N / m) *
            Real.cos (2 * π * (b : ℝ) * N / n)
          = ∑ b ∈ B, Real.cos (2 * π * (a : ℝ) * N / m + 2 * π * (b : ℝ) * N / n)
            + Real.sin (2 * π * (a : ℝ) * N / m) *
              ∑ b ∈ B, Real.sin (2 * π * (b : ℝ) * N / n) := by
        intro a _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _; rw [Real.cos_add]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hs, zero_mul,
        add_zero]
    rw [hR, hcmn]
    let i : ℕ × ℕ → ℕ := fun x => (x.1 * n + x.2 * m) % (m * n)
    have hmnpos : 0 < m * n := by positivity
    have hi : ∀ x ∈ A ×ˢ B, i x ∈ C := by
      intro x hx
      rw [Finset.mem_product] at hx
      have ha := (Finset.mem_filter.mp hx.1).2
      have hb := (Finset.mem_filter.mp hx.2).2
      rw [hC, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hmnpos, ?_⟩
      have h1 : Nat.Coprime m (x.1 * n + x.2 * m) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right ha.symm hmn
      have h2 : Nat.Coprime n (x.1 * n + x.2 * m) := by
        rw [add_comm, Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right hb.symm hmn.symm
      have h3 : Nat.Coprime (m * n) (x.1 * n + x.2 * m) :=
        (Nat.Coprime.mul_right h1.symm h2.symm).symm
      unfold Nat.Coprime
      rw [← Nat.gcd_rec]
      exact h3
    have hinj : Set.InjOn i (A ×ˢ B : Finset (ℕ × ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
      have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp hx.1).1
      have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hx.2).1
      have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp hy.1).1
      have hb2 := Finset.mem_range.mp (Finset.mem_filter.mp hy.2).1
      have hE : x.1 * n + x.2 * m ≡ y.1 * n + y.2 * m [MOD m * n] := hxy
      have hEm := hE.of_mul_right n
      have hEn := hE.of_mul_left m
      have e1 : x.1 * n ≡ y.1 * n [MOD m] := by
        unfold Nat.ModEq at hEm ⊢
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hEm
      have e2 : x.2 * m ≡ y.2 * m [MOD n] := by
        unfold Nat.ModEq at hEn ⊢
        rwa [add_comm, Nat.add_mul_mod_self_right, add_comm,
          Nat.add_mul_mod_self_right] at hEn
      have f1 := Nat.ModEq.cancel_right_of_coprime hmn e1
      have f2 := Nat.ModEq.cancel_right_of_coprime hmn.symm e2
      unfold Nat.ModEq at f1 f2
      rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at f1
      rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at f2
      exact Prod.ext f1 f2
    have himg : (A ×ˢ B).image i = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact hi x hx
      · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA, hB, hC,
          card_coprime_l, card_coprime_l, card_coprime_l, Nat.totient_mul hmn]
    rw [← himg, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro x _
    set c := x.1 * n + x.2 * m with hc
    have hdiv := Nat.mod_add_div c (m * n)
    have hcast : ((c % (m * n) : ℕ) : ℝ) = (c : ℝ) - (m * n : ℝ) * ((c / (m * n) : ℕ) : ℝ) := by
      have : ((c % (m * n) : ℕ) : ℝ) + ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ) = (c : ℝ) := by
        exact_mod_cast hdiv
      push_cast at this ⊢
      linarith
    have e : 2 * π * (x.1 : ℝ) * N / m + 2 * π * (x.2 : ℝ) * N / n =
        2 * π * ((c % (m * n) : ℕ) : ℝ) * N / ((m * n : ℕ) : ℝ) +
          ((c / (m * n) * N : ℕ) : ℝ) * (2 * π) := by
      rw [hcast, hc]; push_cast; field_simp; ring
    rw [e, Real.cos_add_nat_mul_two_pi]
  have singTerm_mul_l : ∀ N : ℕ, ∀ {m n : ℕ}, Nat.Coprime m n →
      singTerm N (m * n) = singTerm N m * singTerm N n := by
    intro N m n h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [singTerm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [singTerm]
    have hmn : m * n ≠ 0 := by positivity
    simp only [singTerm, hmn, hm.ne', hn.ne', ite_false]
    rw [ramanujanC_mul_l m n N hm hn h, Nat.totient_mul h,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]
    push_cast; ring
  have singTerm_one_l : ∀ N : ℕ, singTerm N 1 = 1 := by
    intro N
    simp [singTerm, ramanujanC_one_l]
  have singTerm_prime_pow_l : ∀ N : ℕ, ∀ {p : ℕ}, p.Prime → ∀ {e : ℕ}, 2 ≤ e →
      singTerm N (p ^ e) = 0 := by
    intro N p hp e he
    have hne : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [singTerm, hne, ite_false]
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    have : e ≠ 1 := by omega
    simp [this]
  have singTerm_prime_l : ∀ N : ℕ, ∀ {p : ℕ}, p.Prime →
      singTerm N p = -ramanujanC p N / ((p : ℝ) - 1) ^ 3 := by
    intro N p hp
    simp only [singTerm, hp.ne_zero, ite_false]
    rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_le]
    push_cast; ring
  have abs_singTerm_le_l : ∀ N q : ℕ, 1 ≤ q →
      |singTerm N q| ≤ 1 / (Nat.totient q : ℝ) ^ 2 := by
    intro N q hq
    have hq0 : q ≠ 0 := by omega
    have ht : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    simp only [singTerm, hq0, ite_false]
    rw [abs_mul, abs_div, abs_pow, abs_of_pos ht]
    have hmu : |((μ q : ℤ) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := q)
      exact_mod_cast this
    have hc := abs_ramanujanC_le_l q N
    calc |((μ q : ℤ) : ℝ)| / (Nat.totient q : ℝ) ^ 3 * |ramanujanC q N|
        ≤ 1 / (Nat.totient q : ℝ) ^ 3 * (Nat.totient q : ℝ) := by
          apply mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity)) hc (abs_nonneg _)
            (by positivity)
      _ = 1 / (Nat.totient q : ℝ) ^ 2 := by field_simp
  have abs_singTerm_prime_le_l : ∀ N : ℕ, ∀ {p : ℕ}, p.Prime →
      |singTerm N p| ≤ 4 / (p : ℝ) ^ 2 := by
    intro N p hp
    have h := abs_singTerm_le_l N p hp.one_le
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at h
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    refine h.trans ?_
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have tsum_prime_pow_l : ∀ (g : ℕ → ℝ), g 1 = 1 → ∀ {p : ℕ}, (∀ e, 2 ≤ e → g (p ^ e) = 0) →
      ∑' e : ℕ, g (p ^ e) = 1 + g p := by
    intro g hg1 p hpe
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, hg1]
    · intro e he
      simp only [Finset.mem_range, not_lt] at he
      exact hpe e he
  have summable_four_div_sq_l : Summable (fun m : ℕ => 4 / (m : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    exact this.congr (fun m => by ring)
  have sum_range_le_of_mult_l : ∀ (g : ℕ → ℝ), g 1 = 1 →
      (∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n) →
      (∀ q, 0 ≤ g q) → g 0 = 0 →
      (∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖g (p ^ e)‖)) → ∀ n : ℕ,
      ∑ i ∈ Finset.range n, g i ≤ ∏ p ∈ n.primesBelow, ∑' e, g (p ^ e) := by
    intro g hg1 hgmul hg0 hgz hpsum n
    obtain ⟨_, hhas⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg1 hgmul hpsum n
    have hind := hasSum_subtype_iff_indicator.mp hhas
    have heq : ∑ i ∈ Finset.range n, g i =
        ∑ i ∈ Finset.range n, (Set.indicator (Nat.smoothNumbers n) g) i := by
      apply Finset.sum_congr rfl; intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hgz]; by_cases h0 : (0 : ℕ) ∈ Nat.smoothNumbers n
        · rw [Set.indicator_of_mem h0, hgz]
        · rw [Set.indicator_of_notMem h0]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (Finset.mem_range.mp hi))]
    rw [heq]
    exact sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hg0 j) i) hind
  have prod_primesBelow_le_l : ∀ (g : ℕ → ℝ), (∀ q, 0 ≤ g q) →
      (∀ {p : ℕ}, p.Prime → g p ≤ 4 / (p : ℝ) ^ 2) → ∀ n : ℕ,
      ∏ p ∈ n.primesBelow, (1 + g p) ≤ Real.exp (∑' m : ℕ, 4 / (m : ℝ) ^ 2) := by
    intro g hg0 hgp n
    have h1 : ∏ p ∈ n.primesBelow, (1 + g p) ≤ ∏ p ∈ n.primesBelow, Real.exp (4 / (p : ℝ) ^ 2) := by
      apply Finset.prod_le_prod₀ (fun p _ => by linarith [hg0 p])
      intro p hp
      have h1 := hgp (Nat.prime_of_mem_primesBelow hp)
      have h2 := Real.add_one_le_exp (4 / (p : ℝ) ^ 2)
      linarith
    refine h1.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsub : n.primesBelow ⊆ Finset.range n := fun p hp => (Finset.mem_filter.mp hp).1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)) ?_
    exact summable_four_div_sq_l.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
  have summable_abs_singTerm_l : ∀ N : ℕ, Summable (fun q => |singTerm N q|) := by
    intro N
    have hg1 : |singTerm N 1| = 1 := by rw [singTerm_one_l, abs_one]
    have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n →
        |singTerm N (m * n)| = |singTerm N m| * |singTerm N n| := by
      intro m n h; rw [singTerm_mul_l N h, abs_mul]
    have hgz : |singTerm N 0| = 0 := by simp [singTerm]
    have hpe : ∀ {p : ℕ}, p.Prime → ∀ e, 2 ≤ e → |singTerm N (p ^ e)| = 0 := by
      intro p hp e he; rw [singTerm_prime_pow_l N hp he, abs_zero]
    have hpsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖|singTerm N (p ^ e)|‖) := by
      intro p hp
      apply summable_of_ne_finset_zero (s := Finset.range 2)
      intro e he
      simp only [Finset.mem_range, not_lt] at he
      rw [hpe hp e he, norm_zero]
    refine summable_of_sum_range_le (fun q => abs_nonneg _)
      (c := Real.exp (∑' m : ℕ, 4 / (m : ℝ) ^ 2)) ?_
    intro n
    refine (sum_range_le_of_mult_l (fun q => |singTerm N q|) hg1 hgmul
      (fun q => abs_nonneg _) hgz hpsum n).trans ?_
    have hfac : ∏ p ∈ n.primesBelow, ∑' e, |singTerm N (p ^ e)| =
        ∏ p ∈ n.primesBelow, (1 + |singTerm N p|) :=
      Finset.prod_congr rfl (fun p hp =>
        tsum_prime_pow_l (fun q => |singTerm N q|) hg1
          (hpe (Nat.prime_of_mem_primesBelow hp)))
    rw [hfac]
    exact prod_primesBelow_le_l (fun q => |singTerm N q|) (fun q => abs_nonneg _)
      (fun hp => abs_singTerm_prime_le_l N hp) n
  have singTerm_euler_factor_l : ∀ N : ℕ, ∀ {p : ℕ}, p.Prime →
      ∑' e : ℕ, singTerm N (p ^ e) =
        if p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
    intro N p hp
    rw [tsum_prime_pow_l (singTerm N) (singTerm_one_l N)
      (fun e he => singTerm_prime_pow_l N hp he), singTerm_prime_l N hp,
      ramanujanC_prime_l p N hp]
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
    split_ifs <;> field_simp <;> ring
  intro N _
  have hsum : Summable (fun q => ‖singTerm N q‖) := by
    simpa [Real.norm_eq_abs] using summable_abs_singTerm_l N
  have hf0 : singTerm N 0 = 0 := by simp [singTerm]
  have hE := EulerProduct.eulerProduct_tprod (singTerm_one_l N)
    (fun h => singTerm_mul_l N h) hsum hf0
  have hS : Sing N = ∑' n, singTerm N n := by
    rw [← hE]
    unfold Sing
    exact tprod_congr (fun p => (singTerm_euler_factor_l N p.2).symm)
  rw [hS]
  exact hsum.of_norm.hasSum

/-- LEAF: Page 271, the tail of the singular series beyond `Q₁ = L^d`:
`Σ_{q > Q₁} |μ(q) c_q(N)|/φ(q)³ ≪ Q₁^{-1+ε} (log log N)³ ≪ L⁻¹` for `d ≥ 2`. MEDIUM. -/
theorem singSeriesTail_leaf : SingSeriesTail := by
  sorry

/-- Step 4 of the major arc split through its two LEAFs. -/
theorem singTruncEval_split : SingTruncEval :=
  singTruncEval_of_parts singSeriesIdentity_leaf singSeriesTail_leaf

end LeanLab.Zhan1991
