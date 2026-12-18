/-
P0069 pages 24 and 42. Cofactor structure in the ordered C7 envelope.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp529a
import LeanLab.BHP1997.Decomp312c
import LeanLab.BHP1997.Decomp528g
import LeanLab.BHP1997.Rough308

namespace LeanLab.BHP1997.T131C7Factor866

open LeanLab.BHP1997.Task308

/-- P0069 page 42. In the ordered seven-factor envelope at the
right endpoint, a rough cofactor with at least three prime occurrences
forces a prime tenth power at the endpoint. -/
theorem ordered_seven_rough_cofactor {x : ℝ} (hx : 1 < x) (p : Fin 7 → ℕ)
    (hp : ∀ i, (p i).Prime)
    (hα : (fun i => Real.log (p i : ℝ) / Real.log x) ∈ Decomp529a.orderedSevenRegion)
    {n : ℕ} (hn : 0 < n) (hr : roughIndicator n (p 6) = 1)
    (hprod : (∏ i, (p i : ℝ)) * (n : ℝ) ≤ x) :
    n = 1 ∨ n.Prime ∨ (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p 6 ≤ a ∧ p 6 ≤ b ∧ n = a * b) ∨
      (x = (p 0 : ℝ) ^ (10 : ℕ) ∧ (∀ i, p i = p 0) ∧ n = p 0 ^ (3 : ℕ)) := by
  let r := x ^ (1 / 10 : ℝ)
  let P := ∏ i, (p i : ℝ)
  let α : Fin 7 → ℝ := fun i => Real.log (p i : ℝ) / Real.log x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hr1 : 1 < r := Real.one_lt_rpow hx (by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hαi (i : Fin 7) : (1 / 10 : ℝ) ≤ α i := by
    obtain ⟨h0, h01, h12, h23, h34, h45, h56, _⟩ := hα
    change (0.1 : ℝ) ≤ α 0 at h0
    change α 0 ≤ α 1 at h01
    change α 1 ≤ α 2 at h12
    change α 2 ≤ α 3 at h23
    change α 3 ≤ α 4 at h34
    change α 4 ≤ α 5 at h45
    change α 5 ≤ α 6 at h56
    fin_cases i
    · change (1 / 10 : ℝ) ≤ α 0
      linarith
    · change (1 / 10 : ℝ) ≤ α 1
      linarith
    · change (1 / 10 : ℝ) ≤ α 2
      linarith
    · change (1 / 10 : ℝ) ≤ α 3
      linarith
    · change (1 / 10 : ℝ) ≤ α 4
      linarith
    · change (1 / 10 : ℝ) ≤ α 5
      linarith
    · change (1 / 10 : ℝ) ≤ α 6
      linarith
  have hpi (i : Fin 7) : r ≤ (p i : ℝ) := by
    have hi : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
    apply (Real.log_le_log_iff hr0 hi).mp
    rw [show Real.log r = (1 / 10 : ℝ) * Real.log x by exact Real.log_rpow hx0 _]
    exact (le_div_iff₀ hL).mp (hαi i)
  let l := n.primeFactorsList
  have hlProd : l.prod = n := Nat.prod_primeFactorsList hn.ne'
  have hprime (q : ℕ) (hq : q ∈ l) : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have hrough (q : ℕ) (hq : q ∈ l) : p 6 ≤ q := by
    by_contra! hq'
    exact (rough_indicator_support n (p 6)).mp hr q (hprime q hq) hq'
      (Nat.dvd_of_mem_primeFactorsList hq)
  by_cases h3 : 3 ≤ l.length
  · right
    right
    right
    have hbelow : ∀ (L : List ℕ), (∀ q ∈ L, r ≤ (q : ℝ)) → r ^ L.length ≤ (L.prod : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons q L ih =>
        intro hL
        have ht := ih (fun k hk => hL k (List.mem_cons_of_mem q hk))
        simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ, mul_comm (r ^ L.length) r]
        exact mul_le_mul (hL q (List.mem_cons_self)) ht (by positivity) (by positivity)
    have hN : r ^ (3 : ℕ) ≤ n := by
      have h := hbelow l (fun q hq => (hpi 6).trans (by exact_mod_cast hrough q hq))
      rw [hlProd] at h
      exact (pow_le_pow_right₀ hr1.le h3).trans h
    have hP : r ^ (7 : ℕ) ≤ P := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, P] using
        Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 7 => r)
          (fun _ _ => hr0.le) (fun i _ => hpi i)
    have hr10 : r ^ (10 : ℕ) = x := by
      change (x ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = x
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have hPower : r ^ (7 : ℕ) * r ^ (3 : ℕ) = x := by rw [← pow_add]; exact hr10
    have hAll (i : Fin 7) : (p i : ℝ) = r := by
      refine le_antisymm ?_ (hpi i)
      by_contra! hi
      have hstrict : r ^ (7 : ℕ) < P := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, P] using
          Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun _ : Fin 7 => r)
            (fun _ _ => hr0) (fun j _ => hpi j) ⟨i, Finset.mem_univ i, hi⟩
      have hh := mul_lt_mul_of_pos_right hstrict (pow_pos hr0 3)
      rw [hPower] at hh
      have hb : P * r ^ (3 : ℕ) ≤ x :=
        (mul_le_mul_of_nonneg_left hN ((pow_pos hr0 7).le.trans hP)).trans hprod
      exact (not_lt_of_ge hb) hh
    have hPeq : P = r ^ (7 : ℕ) := by simp [P, hAll]
    have hNeq : (n : ℝ) = r ^ (3 : ℕ) := by
      refine le_antisymm ?_ hN
      apply (mul_le_mul_iff_right₀ (pow_pos hr0 7)).mp
      change P * (n : ℝ) ≤ x at hprod
      simpa only [hPeq, hPower] using hprod
    refine ⟨by rw [hAll 0, hr10], ?_, ?_⟩
    · intro i
      exact_mod_cast (hAll i).trans (hAll 0).symm
    · exact_mod_cast hNeq.trans (by rw [hAll 0] : r ^ (3 : ℕ) = (p 0 : ℝ) ^ (3 : ℕ))
  · have hs : l.length = 0 ∨ l.length = 1 ∨ l.length = 2 := by omega
    rcases hs with h0 | h1 | h2
    · left
      rw [List.length_eq_zero_iff.mp h0, List.prod_nil] at hlProd
      exact hlProd.symm
    · right
      left
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp h1
      have hqp := hprime q (by rw [hq]; simp)
      rw [hq, List.prod_singleton] at hlProd
      exact hlProd ▸ hqp
    · right
      right
      left
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h2
      have ha : a ∈ l := by rw [hab]; simp
      have hb : b ∈ l := by rw [hab]; simp
      refine ⟨a, b, hprime a ha, hprime b hb, hrough a ha, hrough b hb, ?_⟩
      simpa [hab] using hlProd.symm

/-- P0069 page 42. In the reference interval the C7 cofactor is a
prime, a product of two admissible primes, or the prime cube at
the unique possible tenth-power endpoint. -/
theorem ordered_seven_rough_cofactor_on_reference {x : ℝ} (hx : 256 ≤ x)
    (p : Fin 7 → ℕ) (hp : ∀ i, (p i).Prime)
    (hα : (fun i => Real.log (p i : ℝ) / Real.log x) ∈ Decomp529a.orderedSevenRegion)
    {n k : ℕ} (hn : 0 < n) (hr : roughIndicator n (p 6) = 1)
    (hk : k ∈ Finset.Ioc ⌊x - Decomp312c.referenceWidth x⌋₊ ⌊x⌋₊)
    (hprod : (∏ i, p i) * n = k) :
    n.Prime ∨ (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p 6 ≤ a ∧ p 6 ≤ b ∧ n = a * b) ∨
      ((k : ℝ) = x ∧ x = (p 0 : ℝ) ^ (10 : ℕ) ∧ (∀ i, p i = p 0) ∧ n = p 0 ^ (3 : ℕ)) := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  obtain ⟨hkLo, hkHi⟩ := Finset.mem_Ioc.mp hk
  have hkR : (k : ℝ) ≤ x := (Nat.cast_le.mpr hkHi).trans (Nat.floor_le hx0.le)
  have hProdR : (∏ i, (p i : ℝ)) * (n : ℝ) = (k : ℝ) := by exact_mod_cast hprod
  rcases ordered_seven_rough_cofactor hx1 p hp hα hn hr (hProdR.trans_le hkR) with
    h1 | hp' | htwo | ⟨hxpow, hpEq, hnEq⟩
  · exfalso
    have hnear : x / 2 < (k : ℝ) := by
      have hw := Decomp312c.referenceWidth_lt_half_x (x := x) (by linarith)
      exact (by linarith : x / 2 ≤ x - Decomp312c.referenceWidth x).trans_lt
        (Nat.lt_of_floor_lt hkLo)
    let α : Fin 7 → ℝ := fun i => Real.log (p i : ℝ) / Real.log x
    obtain ⟨_, h01, h12, h23, h34, h45, h56, h6⟩ := hα
    have hmono : Monotone α := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34
      · exact h45
      · exact h56
    have hsum : ∑ i, α i ≤ 7 * α 6 := by
      calc
        _ ≤ ∑ _i : Fin 7, α 6 := Finset.sum_le_sum fun i _ => hmono (Fin.le_last i)
        _ = _ := by simp [nsmul_eq_mul]
    have hsum8 : ∑ i, α i ≤ 7 / 8 := by
      change α 6 ≤ 1 - ∑ i, α i at h6
      linarith
    have hprod_pos : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast (hp i).pos
    have hlog (i : Fin 7) : α i * Real.log x = Real.log (p i : ℝ) :=
      div_mul_cancel₀ _ hL.ne'
    have hprod8 : (∏ i, (p i : ℝ)) ≤ x ^ (7 / 8 : ℝ) := by
      apply (Real.log_le_log_iff hprod_pos (Real.rpow_pos_of_pos hx0 _)).mp
      rw [Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero), Real.log_rpow hx0]
      simp_rw [← hlog]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum8 hL.le
    have hscale : 2 ≤ x ^ (1 / 8 : ℝ) := by
      have hbase : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num
      rw [← hbase]
      exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    have hpow : x ^ (7 / 8 : ℝ) ≤ x / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        _ ≤ x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = x := by rw [← Real.rpow_add hx0]; norm_num
    rw [← hProdR, h1, Nat.cast_one, mul_one] at hnear
    exact (not_lt_of_ge (hprod8.trans hpow)) hnear
  · exact Or.inl hp'
  · exact Or.inr (Or.inl htwo)
  · right
    right
    refine ⟨?_, hxpow, hpEq, hnEq⟩
    rw [← hProdR, hxpow, hnEq, Nat.cast_pow]
    simp only [hpEq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]

/-- P0069 page 42. Any collection of C7 terms with a cofactor
containing at least three prime occurrences has at most one term
in the whole reference interval. -/
theorem ordered_seven_triple_endpoint_card_le_one {x : ℝ} (hx : 256 ≤ x)
    (S : Finset ((Fin 7 → ℕ) × ℕ × ℕ))
    (hS : ∀ z ∈ S, (∀ i, (z.1 i).Prime) ∧
      (fun i => Real.log (z.1 i : ℝ) / Real.log x) ∈ Decomp529a.orderedSevenRegion ∧
      0 < z.2.1 ∧ roughIndicator z.2.1 (z.1 6) = 1 ∧
      z.2.2 ∈ Finset.Ioc ⌊x - Decomp312c.referenceWidth x⌋₊ ⌊x⌋₊ ∧
      (∏ i, z.1 i) * z.2.1 = z.2.2 ∧ 3 ≤ z.2.1.primeFactorsList.length) :
    S.card ≤ 1 := by
  classical
  have hcase (z : (Fin 7 → ℕ) × ℕ × ℕ) (hz : z ∈ S) :
      (z.2.2 : ℝ) = x ∧ x = (z.1 0 : ℝ) ^ (10 : ℕ) ∧
        (∀ i, z.1 i = z.1 0) ∧ z.2.1 = z.1 0 ^ (3 : ℕ) := by
    obtain ⟨hp, hα, hn, hr, hk, hprod, hlen⟩ := hS z hz
    rcases ordered_seven_rough_cofactor_on_reference hx z.1 hp hα hn hr hk hprod with
      hprime | ⟨a, b, ha, hb, -, -, hab⟩ | hex
    · rw [Nat.primeFactorsList_prime hprime] at hlen
      simp at hlen
    · have hl : ([a, b] : List ℕ).Perm z.2.1.primeFactorsList :=
        Nat.primeFactorsList_unique (by simpa using hab.symm)
          (by intro q hq; simp at hq; rcases hq with rfl | rfl; exacts [ha, hb])
      have htwo := hl.length_eq
      simp at htwo
      omega
    · exact hex
  apply Finset.card_le_one.mpr
  intro z hz w hw
  obtain ⟨hzk, hzx, hzp, hzn⟩ := hcase z hz
  obtain ⟨hwk, hwx, hwp, hwn⟩ := hcase w hw
  have hprim : z.1 0 = w.1 0 := by
    have h := (pow_left_inj₀ (by positivity : 0 ≤ (z.1 0 : ℝ))
      (by positivity : 0 ≤ (w.1 0 : ℝ)) (by norm_num : (10 : ℕ) ≠ 0)).mp (hzx.symm.trans hwx)
    exact_mod_cast h
  apply Prod.ext
  · funext i
    exact (hzp i).trans (hprim.trans (hwp i).symm)
  · apply Prod.ext
    · rw [hzn, hwn, hprim]
    · exact_mod_cast hzk.trans hwk.symm

/-- P0069 pages 24 and 42. For any selected family in the ordered
envelope, the C7 terms with at least three prime occurrences in the
cofactor have zero reference density. -/
theorem ordered_seven_triple_endpoint_density_zero (S : ℝ → ℕ → Finset ((Fin 7 → ℕ) × ℕ))
    (hS : ∀ x : ℝ, 256 ≤ x → ∀ k ∈ Finset.Ioc ⌊x - Decomp312c.referenceWidth x⌋₊ ⌊x⌋₊,
      ∀ z ∈ S x k, (∀ i, (z.1 i).Prime) ∧
        (fun i => Real.log (z.1 i : ℝ) / Real.log x) ∈ Decomp529a.orderedSevenRegion ∧
        0 < z.2 ∧ roughIndicator z.2 (z.1 6) = 1 ∧ (∏ i, z.1 i) * z.2 = k ∧
        3 ≤ z.2.primeFactorsList.length) :
    Decomp312c.ReferenceDensity 0 (fun x k => ((S x k).card : ℝ)) := by
  classical
  intro A hA
  have h := Decomp528g.referenceWidth_absorbs_power_log
    (ρ := 0) (by norm_num) 0 A 1
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  refine ⟨1, max X 256, fun x hx q hq hqA χ => ?_⟩
  have hx256 : 256 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hwidth : 0 < Decomp312c.referenceWidth x := by
    unfold Decomp312c.referenceWidth
    positivity
  let I := Finset.Ioc ⌊x - Decomp312c.referenceWidth x⌋₊ ⌊x⌋₊
  let e : (Σ _ : ℕ, (Fin 7 → ℕ) × ℕ) ↪ ((Fin 7 → ℕ) × ℕ × ℕ) :=
    ⟨fun z => (z.2.1, z.2.2, z.1), by
      rintro ⟨k, p, n⟩ ⟨k', p', n'⟩ he
      have h : p = p' ∧ n = n' ∧ k = k' := by simpa only [Prod.mk.injEq] using he
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl⟩
  let T := (I.sigma (S x)).map e
  have hcard := ordered_seven_triple_endpoint_card_le_one hx256 T (by
    intro z hz
    have hmapped : z ∈ (I.sigma (S x)).map e := hz
    obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hmapped
    rcases w with ⟨k, p, n⟩
    obtain ⟨hk, hpn⟩ := Finset.mem_sigma.mp hw
    subst z
    obtain ⟨hp, ha, hn, hr, hpkn, hlen⟩ := hS x hx256 k hk (p, n) hpn
    exact ⟨hp, ha, hn, hr, hk, hpkn, hlen⟩)
  rw [show T.card = ∑ k ∈ I, (S x k).card by simp [T, Finset.card_sigma]] at hcard
  have hmass : ∑ k ∈ I, ((S x k).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hsum : ‖∑ k ∈ I, ((S x k).card : ℂ) * χ (k : ZMod q)‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans hmass)
    rw [norm_mul]
    simpa only [Complex.norm_natCast] using
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (S x k).card)
        (DirichletCharacter.norm_le_one χ (k : ZMod q))
  have hdecay : 1 ≤ Decomp312c.referenceWidth x * Real.log x ^ (-A) := by
    simpa only [abs_one, Real.rpow_zero, one_mul, mul_one] using hX x ((le_max_left _ _).trans hx)
  unfold Decomp312c.referenceAverage
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, Complex.ofReal_natCast, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwidth, one_mul]
  rw [div_le_iff₀ hwidth, mul_comm]
  exact hsum.trans hdecay

end LeanLab.BHP1997.T131C7Factor866
