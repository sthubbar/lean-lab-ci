/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termD_low_theta for
FREE-nv-10 task10680. The target is the fourth term of display 28 on the
low theta2 slice: the integral over the inner major arcs of the product of
the prime discrepancy and the square model S2*.

This file imports the target's module, opens the same namespaces and
variables, and provides a set of LEAF declarations (each ending in
sorry with a doc comment starting with LEAF) plus one assembly declaration
leaf_termD_low_theta_F10680 proved from the leaves with no sorry.

AI wrote this Lean code. Lean's kernel checked it. Binary Goldbach is OPEN.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem F10680_ee_add_nat (x : ℝ) (m : ℕ) :
    U1534.ee (x + (m : ℝ)) = U1534.ee x := by
  unfold U1534.ee
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((x + (m : ℝ) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * (x : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem F10680_ramanujan_one {q : ℕ} (hq : 1 ≤ q) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      U1534.ee ((b : ℝ) / q)) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  classical
  let c : ℕ → ℂ := fun n =>
    ∑ b ∈ (Finset.range n).filter (fun b => Nat.Coprime b n), U1534.ee ((b : ℝ) / n)
  have hfiber : ∀ n : ℕ, 0 < n → ∀ d ∈ n.divisors,
      (∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), U1534.ee ((b : ℝ) / n)) =
        c (n / d) := by
    intro n hn d hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    obtain ⟨r, rfl⟩ := Nat.dvd_of_mem_divisors hd
    rw [Nat.mul_div_cancel_left r hd0]
    dsimp [c]
    symm
    apply Finset.sum_bij (fun b _ => d * b)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨by nlinarith [hb.1], ?_⟩
      rw [Nat.gcd_mul_left, show Nat.gcd r b = 1 from hb.2.symm, mul_one]
    · intro b _ b' _ he
      exact Nat.eq_of_mul_eq_mul_left hd0 he
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      have hdb : d ∣ b := hb.2 ▸ Nat.gcd_dvd_right (d * r) b
      obtain ⟨u, rfl⟩ := hdb
      refine ⟨u, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact (Nat.mul_lt_mul_left hd0).mp hb.1
      · rw [Nat.gcd_mul_left] at hb
        have hg : Nat.gcd r u = 1 := by nlinarith [hb.2]
        exact (show Nat.Coprime r u from hg).symm
    · intro b _
      have hr0 : r ≠ 0 := by intro hr; subst r; simp at hn
      have hd0' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      unfold U1534.ee
      congr 1
      push_cast
      field_simp
      exact (mul_div_cancel_right₀ _ (by exact_mod_cast hd0.ne')).symm
  have hgroup : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, c d) =
      ∑ b ∈ Finset.range n, U1534.ee ((b : ℝ) / n) := by
    intro n hn
    rw [← Nat.sum_div_divisors n c]
    calc (∑ d ∈ n.divisors, c (n / d)) = ∑ d ∈ n.divisors,
        ∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), U1534.ee ((b : ℝ) / n) := by
          apply Finset.sum_congr rfl
          intro d hd; exact (hfiber n hn d hd).symm
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun b hb => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n b, by omega⟩) _
  have htotal : ∀ n : ℕ, 0 < n → n ∣ q →
      (∑ b ∈ Finset.range n, U1534.ee ((b : ℝ) / n)) = if n = 1 then 1 else 0 := by
    intro n hn _
    by_cases hn1 : n = 1
    · subst n; simp [U1534.ee]
    · rw [ite_eq_right hn1]
      have hp : IsPrimitiveRoot (U1534.ee ((1 : ℝ) / n)) n := by
        convert Complex.isPrimitiveRoot_exp_of_coprime 1 n (by omega) (Nat.coprime_one_left n)
          using 1
        unfold U1534.ee; push_cast; congr 1
      have hepow : ∀ b : ℕ, U1534.ee ((b : ℝ) / n) = U1534.ee ((1 : ℝ) / n) ^ b := by
        intro b
        unfold U1534.ee
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      simp_rw [hepow]
      exact hp.geom_sum_eq_zero (by omega)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := c) (g := fun n => if n = 1 then (1 : ℂ) else 0) {n | n ∣ q}
    (fun m n hmn hn => hmn.trans hn)).mp
      (fun n hn hnq => (hgroup n hn).trans (htotal n hn hnq)) q (by omega) (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal
    (fun d r => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if r = 1 then 1 else 0))] at hinv
  have hs : (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if q / d = 1 then 1 else 0)) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega), ite_eq_left rfl, mul_one]
    · intro d hd hdq
      have hd' := Nat.dvd_of_mem_divisors hd
      have hneq : q / d ≠ 1 := by
        intro h
        have := Nat.div_mul_cancel hd'
        rw [h, one_mul] at this
        exact hdq this
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact False.elim (h (Nat.mem_divisors_self q (by omega)))
  rw [hs] at hinv
  exact hinv.symm

private theorem F10680_coprime_of_mul_modEq {a b c q : ℕ} (_ha : Nat.Coprime a q)
    (h : a * b % q = c % q) (hc : Nat.Coprime c q) : Nat.Coprime b q := by
  rw [Nat.Coprime]
  set d := Nat.gcd b q with hd
  have hdq : d ∣ q := Nat.gcd_dvd_right b q
  have hdb : d ∣ b := Nat.gcd_dvd_left b q
  have hmod : a * b ≡ c [MOD q] := h
  have hdvdZ : (q : ℤ) ∣ (c : ℤ) - (a * b : ℤ) := hmod.dvd
  have hdvdC : d ∣ c := by
    have h1 : (d : ℤ) ∣ (q : ℤ) := by exact_mod_cast hdq
    have h2 : (d : ℤ) ∣ (c : ℤ) - (a * b : ℤ) := h1.trans hdvdZ
    have h3 : (d : ℤ) ∣ (a * b : ℤ) := by
      obtain ⟨k, hk⟩ := hdb
      exact ⟨a * k, by rw [hk]; push_cast; ring⟩
    have h4 : (d : ℤ) ∣ (c : ℤ) := by
      have := dvd_add h2 h3
      simpa using this
    exact Int.natCast_dvd_natCast.mp h4
  have hgc : Nat.gcd c q = 1 := hc
  have hd1 : d ∣ 1 := by
    rw [← hgc]
    exact Nat.dvd_gcd hdvdC hdq
  exact Nat.dvd_one.mp hd1

/-- LEAF: Ramanujan sum at a coprime numerator. For all q ≥ 1 and a ∈ ℕ with gcd(a, q) = 1,
∑_{0 ≤ b < q, gcd(b, q) = 1} e(ab/q) = μ(q). -/
theorem LEAF_ramanujan_sum_coprime (q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      U1534.ee ((a * b : ℕ) / q : ℝ)) = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  rw [← F10680_ramanujan_one (q := q) hq]
  set S : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q) with hS
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hterm : ∀ b ∈ S, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) =
      U1534.ee ((((a * b) % q : ℕ) : ℝ) / (q : ℝ)) := by
    intro b hb
    have hdiv := Nat.div_add_mod (a * b) q
    have hdivR : (q : ℝ) * ((a * b / q : ℕ) : ℝ) + (((a * b) % q : ℕ) : ℝ) =
        ((a * b : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hcast : (((a * b : ℕ) : ℝ) / (q : ℝ)) =
        ((((a * b) % q : ℕ) : ℝ) / (q : ℝ)) + (((a * b) / q : ℕ) : ℝ) := by
      calc (((a * b : ℕ) : ℝ) / (q : ℝ))
          = ((q : ℝ) * (((a * b) / q : ℕ) : ℝ) + (((a * b) % q : ℕ) : ℝ)) / (q : ℝ) := by
              rw [hdivR]
        _ = ((((a * b) % q : ℕ) : ℝ) / (q : ℝ)) + (((a * b) / q : ℕ) : ℝ) := by
              field_simp [hqR]
              ring
    rw [hcast, F10680_ee_add_nat ((((a * b) % q : ℕ) : ℝ) / (q : ℝ)) ((a * b) / q)]
  calc (∑ b ∈ S, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)))
      = ∑ b ∈ S, U1534.ee ((((a * b) % q : ℕ) : ℝ) / (q : ℝ)) :=
          Finset.sum_congr rfl hterm
    _ = ∑ c ∈ S, U1534.ee ((c : ℝ) / (q : ℝ)) := by
        refine Finset.sum_bij (fun b hb => (a * b) % q) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          have h1 : Nat.gcd ((a * b) % q) q = 1 := by
            rw [← Nat.gcd_rec q (a * b), Nat.gcd_comm]
            exact Nat.Coprime.gcd_eq_one ((Nat.coprime_mul_iff_left).mpr ⟨ha, hb.2⟩)
          exact h1
        · intro b hb c hc hbc
          have hbq : b < q := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
          have hcq : c < q := (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
          have hcancel : b ≡ c [MOD q] := by
            apply Nat.ModEq.cancel_left_of_coprime ?_ (show a * b ≡ a * c [MOD q] from hbc)
            show Nat.gcd q a = 1
            rw [Nat.gcd_comm]
            exact ha
          exact Nat.ModEq.eq_of_lt_of_lt hcancel hbq hcq
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          have hc_lt : c < q := Finset.mem_range.mp hc'.1
          have hc_cop : Nat.Coprime c q := hc'.2
          obtain ⟨b, hb_lt, hb_eq⟩ :=
            Nat.exists_mul_mod_eq_of_coprime (k := q) (n := a) c ha hq0
          have hb_eq' : a * b % q = c := by
            rw [hb_eq, Nat.mod_eq_of_lt hc_lt]
          refine ⟨b, ?_, hb_eq'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt,
            F10680_coprime_of_mul_modEq ha hb_eq hc_cop⟩
        · intro b hb
          rfl


/-- LEAF: Siegel–Walfisz on subintervals of the window, counting form. For all A > 0, B > 0,
0 < ε ≤ 5/6 there exist C₂ > 0 and X₂ such that for all X ≥ X₂, all q ∈ ℕ with 1 ≤ q ≤ log^B X,
all b with gcd(b, q) = 1, and all real X - Y ≤ u ≤ v ≤ X:
|#{p prime : u ≤ p < v, p ≡ b (q)} - 1/φ(q) ∑_{n ∈ ℕ, u ≤ n < v} 1/log n| ≤ C₂ Y log^{-A} X. -/
theorem LEAF_siegel_walfisz_subinterval (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (u v : ℝ), X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C₂ * windowY X ε * (Real.log X) ^ (-A) := by sorry


private theorem F10680_ee_mul_div_mod_q9x2 (a q n : ℕ) (hq : 0 < q) :
    U1534.ee (((a * n : ℕ) : ℝ) / (q : ℝ)) =
      U1534.ee (((a * (n % q) : ℕ) : ℝ) / (q : ℝ)) := by
  have hnat : a * n = q * (a * (n / q)) + a * (n % q) := by
    calc a * n = a * (q * (n / q) + n % q) := by rw [Nat.div_add_mod n q]
      _ = q * (a * (n / q)) + a * (n % q) := by ring
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hreal : (((a * n : ℕ) : ℝ) / (q : ℝ)) =
      (((a * (n % q) : ℕ) : ℝ) / (q : ℝ)) + ((a * (n / q) : ℕ) : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hnat
    push_cast at h
    field_simp [hqR]
    push_cast
    rw [h]
    ring
  rw [hreal, F10680_ee_add_nat]

private theorem F10680_coprime_mod_left_q9x2 (q n : ℕ) :
    Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
  rw [Nat.Coprime, Nat.Coprime]
  rw [Nat.gcd_comm (n % q) q, Nat.gcd_comm n q, Nat.gcd_rec q n,
    Nat.gcd_comm q (n % q)]

private theorem F10680_ceil_sub_one_lt_q9x2 {X : ℝ} (hX : 0 < X) :
    ((⌈X⌉₊ - 1 : ℕ) : ℝ) < X := by
  have hceil1 : 1 ≤ ⌈X⌉₊ := by
    have h : (0 : ℝ) < (⌈X⌉₊ : ℝ) := lt_of_lt_of_le hX (Nat.le_ceil X)
    exact_mod_cast h
  have hlt := Nat.ceil_lt_add_one hX.le
  have hcast : ((⌈X⌉₊ - 1 : ℕ) : ℝ) = (⌈X⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1]
    norm_num
  linarith


private theorem F10680_eventually_big_q9x2 (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 0 < X0 ∧ ∀ X : ℝ, X0 ≤ X →
      1 ≤ X ∧ 1 ≤ Real.log X ∧ 1 ≤ Real.log X ^ B ∧ 0 < Real.log X ^ B ∧
      0 < windowY X ε ∧
      2 * (Real.log X ^ B) ^ 6 < windowY X ε ^ (2 / 3 + η) ∧
      (Real.log X ^ B) ^ 3 < windowY X ε := by
  let α : ℝ := 7 / 12 + ε / 2
  let e1 : ℝ := (2 / 3 + η) * α
  let e2 : ℝ := α
  have hα : 0 < α := by dsimp [α]; linarith
  have he1 : 0 < e1 := by
    dsimp [e1]
    exact mul_pos (by linarith) hα
  have he2 : 0 < e2 := by dsimp [e2]; exact hα
  have hδ : 0 < min e1 e2 / 2 := by
    exact div_pos (lt_min he1 he2) (by norm_num)
  have hlt1 : min e1 e2 / 2 < e1 := by
    have := min_le_left e1 e2
    linarith
  have hlt2 : min e1 e2 / 2 < e2 := by
    have := min_le_right e1 e2
    linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (6 * B) hδ).bound (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max X1 (Real.exp 1), lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _), ?_⟩
  intro X hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hXgt1 : 1 < X := by linarith [hXe, Real.exp_one_gt_two]
  have hXpos : 0 < X := by linarith
  have hXge1 : 1 ≤ X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hXe
  have hLpos : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL hB.le
  have hPpos : 0 < Real.log X ^ B := by linarith
  have hYpos : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  have hsmall := hX1 X hX1'
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLpos _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _)] at hsmall
  have hpow6 : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  have hpow3 : (Real.log X ^ B) ^ 3 = Real.log X ^ (3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  refine ⟨hXge1, hL, hP1, hPpos, hYpos, ?_, ?_⟩
  · rw [hpow6]
    have hYeq : windowY X ε ^ (2 / 3 + η) = X ^ e1 := by
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      dsimp [e1, α]
      ring
    rw [hYeq]
    have hlt : X ^ (min e1 e2 / 2) < X ^ e1 :=
      Real.rpow_lt_rpow_of_exponent_lt hXgt1 hlt1
    have hhalf : 2 * Real.log X ^ (6 * B) ≤ X ^ (min e1 e2 / 2) := by
      have : 2 * ((1 / 2 : ℝ) * X ^ (min e1 e2 / 2)) = X ^ (min e1 e2 / 2) := by ring
      linarith [hsmall]
    exact lt_of_le_of_lt hhalf hlt
  · rw [hpow3]
    have h36 : Real.log X ^ (3 * B) ≤ Real.log X ^ (6 * B) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith
    have hYeq : windowY X ε = X ^ e2 := by
      unfold windowY
      dsimp [e2, α]
    rw [hYeq]
    have hlt : X ^ (min e1 e2 / 2) < X ^ e2 :=
      Real.rpow_lt_rpow_of_exponent_lt hXgt1 hlt2
    have hlog_lt : Real.log X ^ (6 * B) < X ^ (min e1 e2 / 2) := by
      have hpos : 0 < X ^ (min e1 e2 / 2) := Real.rpow_pos_of_pos hXpos _
      linarith [hsmall]
    exact lt_of_le_of_lt h36 (lt_trans hlog_lt hlt)


private theorem F10680_sum_log_filter_eq_q9x2 (L : ℕ) (u : ℝ) :
    (∑ n ∈ (Finset.Icc L (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u),
        1 / Real.log (n : ℝ))
      = ∑ n ∈ Finset.Icc L (⌈u⌉₊ - 1), 1 / Real.log (n : ℝ) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : (n : ℝ) < u
  · simp [h]
  · have hn0 : n = 0 := by
      by_contra hne
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hne
      have hle : n ≤ ⌈u⌉₊ - 1 := (Finset.mem_Icc.mp hn).2
      have hceil2 : 2 ≤ ⌈u⌉₊ := by omega
      have hu_pos : 0 < u := by
        by_contra hle0
        push_neg at hle0
        have : ⌈u⌉₊ = 0 := Nat.ceil_eq_zero.mpr hle0
        omega
      have hlt := F10680_ceil_sub_one_lt_q9x2 hu_pos
      have hlt' : (n : ℝ) ≤ ((⌈u⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    subst n
    simp [h]

private theorem F10680_ee_norm_q9x2 (x : ℝ) : ‖U1534.ee x‖ = 1 := by
  unfold U1534.ee
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem F10680_prime_card_fiber_q9x2 {X Y u : ℝ} {q b : ℕ}
    (hb : b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q)) :
    Nat.card {p : ℕ | p.Prime ∧ X - Y ≤ (p : ℝ) ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]}
      = ((((Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u)).filter
            (fun n => n.Prime)).filter (fun n => n % q = b)).card := by
  classical
  have hbq : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  apply Nat.subtype_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨⟨hN0, hN1⟩, hpu⟩, hp⟩, hmod⟩
    have hXp : X - Y ≤ (p : ℝ) := by
      have hceil : X - Y ≤ ((⌈X - Y⌉₊ : ℕ) : ℝ) := Nat.le_ceil (X - Y)
      have hcast : ((⌈X - Y⌉₊ : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hN0
      linarith
    have hmod_eq : p % q = b := hmod
    exact ⟨hp, hXp, hpu, Int.natCast_modEq_iff.mpr
      (by rw [Nat.ModEq, hmod_eq, Nat.mod_eq_of_lt hbq])⟩
  · rintro ⟨hp, hXp, hpu, hmod⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, hpu⟩, hp⟩, ?_⟩
    · exact Nat.ceil_le.mpr hXp
    · have hltceil : p < ⌈u⌉₊ := Nat.lt_ceil.mpr hpu
      omega
    · have hmodq : p ≡ b [MOD q] := Int.natCast_modEq_iff.mp hmod
      have h := hmodq
      rw [Nat.ModEq] at h
      rwa [Nat.mod_eq_of_lt hbq] at h

/-- LEAF: Partial sums of the discrepancy coefficients. Under the hypotheses of the
Siegel–Walfisz lemma, for (a, q) = 1, 0 ≤ a ≤ q, and all real u ∈ [X - Y, X]:
|∑_{n ∈ W, n < u} (1_prime(n) e(an/q) - μ(q)/(φ(q) log n))| ≤ φ(q) C₂ Y log^{-A} X + log₂ q
≤ 2 q C₂ Y log^{-A} X for large X. -/
theorem LEAF_partial_sum_discrepancy (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (a : ℕ), Nat.Coprime a q → a ≤ q → ∀ (u : ℝ), X - windowY X ε ≤ u → u ≤ X →
        ‖∑ n ∈ (Finset.Icc ⌈X - windowY X ε⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u),
            ((if n.Prime then (U1534.ee ((a * n : ℕ) / q : ℝ) : ℂ) else 0)
            - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (1 / Real.log (n : ℝ) : ℂ))‖ ≤
            2 * (q : ℝ) * C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨Csw, Xsw, hCsw, hSW⟩ := LEAF_siegel_walfisz_subinterval A hA B hB ε hε hε'
  let B0 : ℝ := max (A / 3) 1
  have hB0 : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Xbig, hXbigpos, hbig⟩ := F10680_eventually_big_q9x2 B0 ε 1 hB0 hε (by norm_num)
  let C₂ : ℝ := max Csw 1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₂, max Xsw Xbig, hC₂, ?_⟩
  intro X hX q hq hqPraw a ha haq u huL huU
  let Y : ℝ := windowY X ε
  have hXsw : Xsw ≤ X := (le_max_left _ _).trans hX
  have hXbig : Xbig ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX1, hL1, hP1, hPpos, hYpos, h2P6, hP3Y⟩ := hbig X hXbig
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hY : 0 < Y := by simpa [Y] using hYpos
  have hY1 : 1 ≤ Y := by
    dsimp [Y]
    unfold windowY
    exact Real.one_le_rpow hX1 (by positivity)
  have hQ3 : (Real.log X ^ B0) ^ 3 < Y := by simpa [Y] using hP3Y
  have hB0ge : A ≤ 3 * B0 := by
    have h : A / 3 ≤ B0 := le_trans (le_max_left _ _) (le_refl B0)
    nlinarith
  have hlogA_le_Y : (Real.log X) ^ A ≤ Y := by
    have hQeq : (Real.log X ^ B0) ^ 3 = (Real.log X) ^ (3 * B0) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      ring
    rw [hQeq] at hQ3
    have hle : (Real.log X) ^ A ≤ (Real.log X) ^ (3 * B0) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith [hB0ge])
    exact hle.trans hQ3.le
  have hLAneg : (Real.log X) ^ (-A) = ((Real.log X) ^ A)⁻¹ :=
    Real.rpow_neg hLpos.le A
  have hlogApos : 0 < (Real.log X) ^ A := Real.rpow_pos_of_pos hLpos A
  have hLA_nonneg : 0 ≤ (Real.log X) ^ (-A) := by
    rw [hLAneg]
    exact inv_nonneg.mpr hlogApos.le
  have hprod : 1 ≤ C₂ * Y * (Real.log X) ^ (-A) := by
    have h1Y : 1 ≤ Y * (Real.log X) ^ (-A) := by
      rw [hLAneg]
      have hmul := mul_le_mul_of_nonneg_right hlogA_le_Y (inv_nonneg.mpr hlogApos.le)
      rwa [mul_inv_cancel₀ hlogApos.ne'] at hmul
    have hC2ge1 : 1 ≤ C₂ := le_max_right _ _
    have h := mul_le_mul hC2ge1 h1Y zero_le_one hC₂.le
    simpa [mul_assoc] using h
  let W : Finset ℕ :=
    (Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u)
  let Bset : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q)
  let πf : ℕ → ℝ := fun b =>
    (Nat.card {p : ℕ | p.Prime ∧ X - Y ≤ (p : ℝ) ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ)
  let g : ℕ → ℂ := fun n => U1534.ee (((a * n : ℕ) : ℝ) / (q : ℝ))
  let coeff : ℂ := (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)
  let Lreal : ℝ := ∑ n ∈ W, 1 / Real.log (n : ℝ)
  let Lc : ℂ := ∑ n ∈ W, (1 / Real.log (n : ℝ) : ℂ)
  have hSWb : ∀ b ∈ Bset, |πf b - (1 / (Nat.totient q : ℝ)) * Lreal| ≤
      C₂ * Y * (Real.log X) ^ (-A) := by
    intro b hb
    have hbq : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hbcop : Nat.Coprime b q := (Finset.mem_filter.mp hb).2
    have hsw := hSW X hXsw q hq hqPraw b hbcop (X - Y) u (by simp [Y]) huL huU
    have hsum_eq : (∑ n ∈ Finset.Icc ⌈X - windowY X ε⌉₊ (⌈u⌉₊ - 1),
        (Real.log (n : ℝ))⁻¹) = Lreal := by
      have h0 : (∑ n ∈ Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1), 1 / Real.log (n : ℝ)) =
          Lreal := by
        dsimp [Lreal, W]
        exact (F10680_sum_log_filter_eq_q9x2 ⌈X - Y⌉₊ u).symm
      rw [show ⌈X - windowY X ε⌉₊ = ⌈X - Y⌉₊ from rfl] at h0
      simpa [one_div] using h0
    have hsw' : |πf b - (1 / (Nat.totient q : ℝ)) * Lreal| ≤
        Csw * Y * (Real.log X) ^ (-A) := by
      simpa [Y, πf, hsum_eq] using hsw
    refine hsw'.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Csw 1) hY.le) hLA_nonneg
  let WF : Finset ℕ := W.filter (fun n => n.Prime)
  let WFcop : Finset ℕ := WF.filter (fun n => Nat.Coprime n q)
  let WFnon : Finset ℕ := WF.filter (fun n => ¬ Nat.Coprime n q)
  have hPsum : (∑ n ∈ W, (if n.Prime then g n else 0)) = ∑ n ∈ WF, g n := by
    symm
    dsimp [WF]
    rw [Finset.sum_filter]
  have hsplit : ∑ n ∈ WF, g n = (∑ n ∈ WFcop, g n) + ∑ n ∈ WFnon, g n := by
    dsimp [WFcop, WFnon]
    exact (Finset.sum_filter_add_sum_filter_not WF (fun n => Nat.Coprime n q) g).symm
  have hPcop_eq : (∑ n ∈ WFcop, g n) =
      ∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) * (πf b : ℂ) := by
    have hmap : ∀ n ∈ WFcop, n % q ∈ Bset := by
      intro n hn
      dsimp only [WFcop] at hn
      have hn' := Finset.mem_filter.mp hn
      have hncop : Nat.Coprime n q := hn'.2
      have hnq : n % q < q := Nat.mod_lt n hq
      have hmemb : n % q ∈ Finset.range q := Finset.mem_range.mpr hnq
      have hcopmod : Nat.Coprime (n % q) q :=
        (F10680_coprime_mod_left_q9x2 q n).mpr hncop
      exact Finset.mem_filter.mpr ⟨hmemb, hcopmod⟩
    have hfib := Finset.sum_fiberwise_of_maps_to' (s := WFcop) (t := Bset)
      (g := fun n => n % q) (f := fun b => U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ))) hmap
    have hgmod : (∑ n ∈ WFcop, g n) =
        ∑ n ∈ WFcop, U1534.ee (((a * (n % q) : ℕ) : ℝ) / (q : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [g]
      exact F10680_ee_mul_div_mod_q9x2 a q n hq
    rw [hgmod, ← hfib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardEqNat : (WFcop.filter (fun n => n % q = b)).card =
        (WF.filter (fun n => n % q = b)).card := by
      congr 1
      ext n
      dsimp only [WFcop]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnW, hncop⟩, hmod⟩
        exact ⟨hnW, hmod⟩
      · rintro ⟨hnW, hmod⟩
        exact ⟨⟨hnW, by
          rw [← F10680_coprime_mod_left_q9x2 q n, hmod]
          exact (Finset.mem_filter.mp hb).2⟩, hmod⟩
    have hcardPi : ((WFcop.filter (fun n => n % q = b)).card : ℝ) = πf b := by
      dsimp [πf, WF, W]
      rw [hcardEqNat, ← F10680_prime_card_fiber_q9x2 (X := X) (Y := Y) (u := u) hb]
      simp only [Nat.card_coe_set_eq]
    have hccard : ((WFcop.filter (fun n => n % q = b)).card : ℂ) = (πf b : ℂ) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hcardPi
      simpa using h
    rw [hccard]
    ring
  have hPnon_bound : ‖∑ n ∈ WFnon, g n‖ ≤ (q : ℝ) := by
    have hnorm : ‖∑ n ∈ WFnon, g n‖ ≤ (WFnon.card : ℝ) := by
      calc ‖∑ n ∈ WFnon, g n‖ ≤ ∑ n ∈ WFnon, ‖g n‖ := norm_sum_le _ _
        _ = ∑ _n ∈ WFnon, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            dsimp [g]
            exact F10680_ee_norm_q9x2 _
        _ = (WFnon.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : WFnon.card ≤ q := by
      have hsub : WFnon ⊆ Finset.Icc 1 q := by
        intro n hn
        dsimp only [WFnon] at hn
        have hnWF : n ∈ WF := (Finset.mem_filter.mp hn).1
        have hncop : ¬ Nat.Coprime n q := (Finset.mem_filter.mp hn).2
        dsimp only [WF] at hnWF
        have hp : n.Prime := (Finset.mem_filter.mp hnWF).2
        rw [Finset.mem_Icc]
        constructor
        · exact hp.one_lt.le
        · have hg : Nat.gcd n q ≠ 1 := by
            intro h
            exact hncop (Nat.coprime_iff_gcd_eq_one.mpr h)
          have hg_eq : Nat.gcd n q = n := by
            rcases hp.eq_one_or_self_of_dvd (Nat.gcd n q) (Nat.gcd_dvd_left n q) with h1 | h2
            · exact absurd h1 hg
            · exact h2
          have hnd : n ∣ q := hg_eq ▸ Nat.gcd_dvd_right n q
          exact Nat.le_of_dvd (by omega : 0 < q) hnd
      calc WFnon.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
        _ = q := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact hnorm.trans (by exact_mod_cast hcard)
  have hLc_cast : Lc = (Lreal : ℂ) := by
    have h1 : ∀ n ∈ W, (1 / Real.log (n : ℝ) : ℂ) =
        ((1 / Real.log (n : ℝ) : ℝ) : ℂ) := by
      intro n hn
      rw [Complex.ofReal_div, Complex.ofReal_one]
    calc Lc = ∑ n ∈ W, ((1 / Real.log (n : ℝ) : ℝ) : ℂ) :=
          Finset.sum_congr rfl h1
      _ = (Lreal : ℂ) := by
          dsimp [Lreal]
          push_cast
          rfl
  have hmain : ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * (Lreal : ℂ) =
      ∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
        (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ) := by
    have hram := LEAF_ramanujan_sum_coprime q (by omega) a ha
    rw [← Finset.sum_mul, hram]
    have hφne : (Nat.totient q : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < Nat.totient q := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      exact_mod_cast hp.ne'
    push_cast
    field_simp [hφne] <;> ring
  have hRHS : (∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
        ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))) =
      (∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) * (πf b : ℂ)) -
        ∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have hS_decomp :
      (∑ n ∈ W, ((if n.Prime then g n else 0)
          - coeff * (1 / Real.log (n : ℝ) : ℂ)))
      = (∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
            ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))) +
          (∑ n ∈ WFnon, g n) := by
    have hS1 : (∑ n ∈ W, ((if n.Prime then g n else 0)
        - coeff * (1 / Real.log (n : ℝ) : ℂ)))
        = (∑ n ∈ W, (if n.Prime then g n else 0)) - coeff * Lc := by
      dsimp [Lc, coeff]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hS1, hPsum, hsplit, hLc_cast]
    dsimp [coeff]
    rw [hmain, hPcop_eq, hRHS]
    abel
  have hsumB_bound :
      ‖∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖ ≤
        (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) := by
    have hcardB : Bset.card = Nat.totient q := by
      dsimp [Bset]
      rw [Nat.totient_eq_card_coprime]
      congr 1
      apply Finset.filter_congr
      intro b hb
      exact Nat.coprime_comm
    have hstep1 : ‖∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖ ≤
        ∑ b ∈ Bset, (C₂ * Y * (Real.log X) ^ (-A)) := by
      calc ‖∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
            ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖
          ≤ ∑ b ∈ Bset, ‖U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
              ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _b ∈ Bset, (C₂ * Y * (Real.log X) ^ (-A)) := by
            apply Finset.sum_le_sum
            intro b hb
            have hbsw := hSWb b hb
            rw [norm_mul, F10680_ee_norm_q9x2 _, one_mul, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
            exact hbsw
    calc ‖∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖
        ≤ ∑ b ∈ Bset, (C₂ * Y * (Real.log X) ^ (-A)) := hstep1
      _ = ((Bset.card : ℝ) * (C₂ * Y * (Real.log X) ^ (-A))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) := by rw [hcardB]
      _ ≤ (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast Nat.totient_le q
          · exact mul_nonneg (mul_nonneg hC₂.le hY.le) hLA_nonneg
  have hsmall : (q : ℝ) ≤ (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) := by
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have h1 := mul_le_mul_of_nonneg_left hprod hq0
    simpa [mul_assoc] using h1
  change ‖(∑ n ∈ W, ((if n.Prime then g n else 0)
      - coeff * (1 / Real.log (n : ℝ) : ℂ)))‖ ≤
    2 * (q : ℝ) * C₂ * windowY X ε * (Real.log X) ^ (-A)
  rw [hS_decomp]
  calc ‖(∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))) +
        (∑ n ∈ WFnon, g n)‖
      ≤ ‖∑ b ∈ Bset, U1534.ee (((a * b : ℕ) : ℝ) / (q : ℝ)) *
          ((πf b : ℂ) - (((1 / (Nat.totient q : ℝ)) * Lreal : ℝ) : ℂ))‖ +
        ‖∑ n ∈ WFnon, g n‖ := norm_add_le _ _
    _ ≤ (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) + (q : ℝ) :=
        add_le_add hsumB_bound hPnon_bound
    _ ≤ (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) +
        (q : ℝ) * (C₂ * Y * (Real.log X) ^ (-A)) :=
        add_le_add (le_refl _) hsmall
    _ = 2 * (q : ℝ) * C₂ * windowY X ε * (Real.log X) ^ (-A) := by
        dsimp [Y]
        ring

private theorem F10680_phase_step (β : ℝ) (n : ℕ) :
    ‖Complex.exp (Complex.I * ((2 * Real.pi * β * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ))‖ ≤
      2 * Real.pi * |β| := by
  have hfactor :
      Complex.exp (Complex.I * ((2 * Real.pi * β * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]

private theorem F10680_sum_range_shift (a b : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ Finset.range (b + 1 - a), f (a + i) = ∑ k ∈ Finset.Icc a b, f k := by
  rw [← Finset.sum_Ico_eq_sum_range f a (b + 1)]
  refine Finset.sum_congr ?_ (fun k hk => rfl)
  ext k
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private theorem F10680_abel_summation_aux {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) (c : ℕ → ℂ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc N₀ N₁,
        c n * Complex.exp (Complex.I * ((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ))‖ ≤
      (1 + 2 * Real.pi * |β| * (N₁ - N₀ : ℝ)) *
        (Finset.sup' (Finset.Icc N₀ N₁) (Finset.nonempty_Icc.mpr hN)
          fun k => ‖∑ n ∈ Finset.Icc N₀ k, c n‖) := by
  classical
  set z : ℕ → ℂ := fun n => Complex.exp (Complex.I * ((2 * Real.pi * β * (n : ℝ) : ℝ) : ℂ)) with hz
  set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc N₀ k, c n with hS
  set M : ℝ := Finset.sup' (Finset.Icc N₀ N₁) (Finset.nonempty_Icc.mpr hN)
    (fun k => ‖S k‖) with hM
  have hM0 : 0 ≤ M := by
    have hmem : N₀ ∈ Finset.Icc N₀ N₁ := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    exact (norm_nonneg (S N₀)).trans (Finset.le_sup' (fun k => ‖S k‖) hmem)
  have hSle : ∀ k ∈ Finset.Icc N₀ N₁, ‖S k‖ ≤ M := by
    intro k hk
    exact Finset.le_sup' (fun k => ‖S k‖) hk
  set m : ℕ := N₁ + 1 - N₀ with hm
  have hm1 : N₀ + (m - 1) = N₁ := by omega
  have hmm : m - 1 = N₁ - N₀ := by omega
  have hIccIco : Finset.Icc N₀ N₁ = Finset.Ico N₀ (N₁ + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hident : (∑ n ∈ Finset.Icc N₀ N₁, c n * z n) =
      S N₁ * z N₁ - ∑ i ∈ Finset.range (N₁ - N₀),
        S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i)) := by
    have hLHS : (∑ n ∈ Finset.Icc N₀ N₁, c n * z n) =
        ∑ i ∈ Finset.range m, c (N₀ + i) * z (N₀ + i) := by
      rw [hIccIco, Finset.sum_Ico_eq_sum_range]
    have hbp := Finset.sum_range_by_parts' (fun i => c (N₀ + i)) (fun i => z (N₀ + i)) m
    simp only [smul_eq_mul] at hbp
    have h1 : (∑ i ∈ Finset.range m, c (N₀ + i)) = S N₁ := by
      dsimp [S]
      rw [show m = N₁ + 1 - N₀ from rfl, F10680_sum_range_shift]
    have h4 : ∀ i : ℕ, (∑ j ∈ Finset.range (i + 1), c (N₀ + j)) = S (N₀ + i) := by
      intro i
      dsimp [S]
      have h := F10680_sum_range_shift N₀ (N₀ + i) c
      have hidx : N₀ + i + 1 - N₀ = i + 1 := by omega
      rw [hidx] at h
      exact h
    have h3 : ∀ i : ℕ, N₀ + (i + 1) = N₀ + i + 1 := fun i => by omega
    calc (∑ n ∈ Finset.Icc N₀ N₁, c n * z n)
        = ∑ i ∈ Finset.range m, c (N₀ + i) * z (N₀ + i) := hLHS
      _ = (∑ i ∈ Finset.range m, c (N₀ + i)) * z (N₀ + (m - 1)) -
            ∑ i ∈ Finset.range (m - 1),
              (∑ j ∈ Finset.range (i + 1), c (N₀ + j)) *
                (z (N₀ + (i + 1)) - z (N₀ + i)) := hbp
      _ = S N₁ * z N₁ - ∑ i ∈ Finset.range (N₁ - N₀),
            S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i)) := by
          rw [hm1, h1, hmm]
          simp_rw [h4, h3]
  have hzN : ‖z N₁‖ = 1 := by
    dsimp [z]
    exact Complex.norm_exp_I_mul_ofReal _
  have hb1 : ‖S N₁‖ ≤ M := hSle N₁ (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
  have hsumle : ‖∑ i ∈ Finset.range (N₁ - N₀),
        S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i))‖ ≤
      (N₁ - N₀ : ℝ) * (M * (2 * Real.pi * |β|)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (N₁ - N₀),
          ‖S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i))‖
        ≤ ∑ _i ∈ Finset.range (N₁ - N₀), M * (2 * Real.pi * |β|) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi_lt : i < N₁ - N₀ := Finset.mem_range.mp hi
          have hmem : N₀ + i ∈ Finset.Icc N₀ N₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [norm_mul]
          exact mul_le_mul (hSle (N₀ + i) hmem) (F10680_phase_step β (N₀ + i))
            (norm_nonneg _) hM0
      _ = (N₁ - N₀ : ℝ) * (M * (2 * Real.pi * |β|)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hN]
  calc ‖∑ n ∈ Finset.Icc N₀ N₁, c n * z n‖
      = ‖S N₁ * z N₁ - ∑ i ∈ Finset.range (N₁ - N₀),
          S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i))‖ := by rw [hident]
    _ ≤ ‖S N₁ * z N₁‖ + ‖∑ i ∈ Finset.range (N₁ - N₀),
          S (N₀ + i) * (z (N₀ + i + 1) - z (N₀ + i))‖ := norm_sub_le _ _
    _ ≤ M + (N₁ - N₀ : ℝ) * (M * (2 * Real.pi * |β|)) := by
        refine add_le_add ?_ hsumle
        rw [norm_mul, hzN, mul_one]
        exact hb1
    _ = (1 + 2 * Real.pi * |β| * (N₁ - N₀ : ℝ)) * M := by ring

/-- LEAF: Abel summation. For integers N₀ ≤ N₁, complex c_{N₀},...,c_{N₁} and real β:
|∑_{n=N₀}^{N₁} c_n e(nβ)| ≤ (1 + 2π |β| (N₁ - N₀)) max_{N₀ ≤ k ≤ N₁} |∑_{n=N₀}^k c_n|. -/
theorem LEAF_abel_summation {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) (c : ℕ → ℂ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc N₀ N₁, c n * Complex.exp (Complex.I * (2 * Real.pi * β * (n : ℝ)))‖ ≤
      (1 + 2 * Real.pi * |β| * (N₁ - N₀ : ℝ)) *
        (Finset.sup' (Finset.Icc N₀ N₁) (Finset.nonempty_Icc.mpr hN)
          fun k => ‖∑ n ∈ Finset.Icc N₀ k, c n‖) := by
  have h := F10680_abel_summation_aux hN c β
  simpa [mul_comm, mul_left_comm, mul_assoc] using h


private theorem F10680_eventually_big (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 0 < X0 ∧ ∀ X : ℝ, X0 ≤ X →
      1 ≤ X ∧ 1 ≤ Real.log X ∧ 1 ≤ Real.log X ^ B ∧ 0 < Real.log X ^ B ∧
      0 < windowY X ε ∧
      2 * (Real.log X ^ B) ^ 6 < windowY X ε ^ (2 / 3 + η) ∧
      (Real.log X ^ B) ^ 3 < windowY X ε := by
  let α : ℝ := 7 / 12 + ε / 2
  let e1 : ℝ := (2 / 3 + η) * α
  let e2 : ℝ := α
  have hα : 0 < α := by dsimp [α]; linarith
  have he1 : 0 < e1 := by
    dsimp [e1]
    exact mul_pos (by linarith) hα
  have he2 : 0 < e2 := by dsimp [e2]; exact hα
  have hδ : 0 < min e1 e2 / 2 := by
    exact div_pos (lt_min he1 he2) (by norm_num)
  have hlt1 : min e1 e2 / 2 < e1 := by
    have := min_le_left e1 e2
    linarith
  have hlt2 : min e1 e2 / 2 < e2 := by
    have := min_le_right e1 e2
    linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (6 * B) hδ).bound (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max X1 (Real.exp 1), lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _), ?_⟩
  intro X hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hXgt1 : 1 < X := by linarith [hXe, Real.exp_one_gt_two]
  have hXpos : 0 < X := by linarith
  have hXge1 : 1 ≤ X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hXe
  have hLpos : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL hB.le
  have hPpos : 0 < Real.log X ^ B := by linarith
  have hYpos : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  have hsmall := hX1 X hX1'
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLpos _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _)] at hsmall
  have hpow6 : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  have hpow3 : (Real.log X ^ B) ^ 3 = Real.log X ^ (3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  refine ⟨hXge1, hL, hP1, hPpos, hYpos, ?_, ?_⟩
  · rw [hpow6]
    have hYeq : windowY X ε ^ (2 / 3 + η) = X ^ e1 := by
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      dsimp [e1, α]
      ring
    rw [hYeq]
    have hlt : X ^ (min e1 e2 / 2) < X ^ e1 :=
      Real.rpow_lt_rpow_of_exponent_lt hXgt1 hlt1
    have hhalf : 2 * Real.log X ^ (6 * B) ≤ X ^ (min e1 e2 / 2) := by
      have : 2 * ((1 / 2 : ℝ) * X ^ (min e1 e2 / 2)) = X ^ (min e1 e2 / 2) := by ring
      linarith [hsmall]
    exact lt_of_le_of_lt hhalf hlt
  · rw [hpow3]
    have h36 : Real.log X ^ (3 * B) ≤ Real.log X ^ (6 * B) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith
    have hYeq : windowY X ε = X ^ e2 := by
      unfold windowY
      dsimp [e2, α]
    rw [hYeq]
    have hlt : X ^ (min e1 e2 / 2) < X ^ e2 :=
      Real.rpow_lt_rpow_of_exponent_lt hXgt1 hlt2
    have hlog_lt : Real.log X ^ (6 * B) < X ^ (min e1 e2 / 2) := by
      have hpos : 0 < X ^ (min e1 e2 / 2) := Real.rpow_pos_of_pos hXpos _
      linarith [hsmall]
    exact lt_of_le_of_lt h36 (lt_trans hlog_lt hlt)

private theorem F10680_arcPairs_unique {P r1 r2 α : ℝ} {v w : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hw : w ∈ arcPairs P) (h1 : |(v.1 : ℝ) * α - v.2| ≤ r1)
    (h2 : |(w.1 : ℝ) * α - w.2| ≤ r2) (hr : P * (r1 + r2) < 1) : v = w := by
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv hw
  obtain ⟨⟨⟨hv1, hvP⟩, -⟩, -, hvc⟩ := hv
  obtain ⟨⟨⟨hw1, hwP⟩, -⟩, -, hwc⟩ := hw
  have hP1 : 1 ≤ P := Nat.floor_pos.mp (lt_of_lt_of_le Nat.one_pos (hv1.trans hvP))
  have hvP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvP).trans (Nat.floor_le (by linarith))
  have hwP' : (w.1 : ℝ) ≤ P := (Nat.cast_le.mpr hwP).trans (Nat.floor_le (by linarith))
  have hr1 : 0 ≤ r1 := (abs_nonneg _).trans h1
  have hr2 : 0 ≤ r2 := (abs_nonneg _).trans h2
  set d : ℤ := (w.2 : ℤ) * v.1 - (v.2 : ℤ) * w.1 with hd
  have hdr : (d : ℝ) = (w.1 : ℝ) * ((v.1 : ℝ) * α - v.2) - (v.1 : ℝ) * ((w.1 : ℝ) * α - w.2) := by
    rw [hd]; push_cast; ring
  have hdabs : |(d : ℝ)| < 1 := by
    rw [hdr]
    have e1 : |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| ≤ P * r1 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hwP' h1 (abs_nonneg _) (by linarith)
    have e2 : |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| ≤ P * r2 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hvP' h2 (abs_nonneg _) (by linarith)
    calc _ ≤ |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| + |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| :=
          abs_sub _ _
      _ ≤ P * r1 + P * r2 := add_le_add e1 e2
      _ < 1 := by linarith
  have hd0 : d = 0 := by
    have : |d| < 1 := by exact_mod_cast (Int.cast_abs (R := ℝ) (a := d)) ▸ hdabs
    rw [abs_lt] at this; omega
  have heq : v.2 * w.1 = w.2 * v.1 := by
    have : (v.2 : ℤ) * w.1 = (w.2 : ℤ) * v.1 := by omega
    exact_mod_cast this
  have hd1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [heq, mul_comm]⟩
    exact (Nat.Coprime.symm hvc).dvd_of_dvd_mul_left this
  have hd2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hwc).dvd_of_dvd_mul_left this
  have hq : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  exact Prod.ext hq ha

/-- LEAF: Arc identification on the inner arcs. For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₅ such
that for X ≥ X₅: if Y^{2/3+η} P^{-4} ≤ H ≤ Y P^{-4}, and α ∈ (0,1], q ∈ ℕ, 1 ≤ q ≤ P, a ∈ ℤ,
gcd(a, q) = 1, |qα - a| ≤ P³/Y, then 0 ≤ a ≤ q, (q, a) ∈ arcPairs P, and for every
v' ∈ arcPairs P: α ∈ arc(H/P, v') ↔ v' = (q, a). Consequently S₁*(α) = μ(q)/φ(q) T₁(α - a/q)
and S₂*(α) = S(q, a)/φ(q) T₂(α - a/q). -/
theorem LEAF_arc_identification (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (η : ℝ) (hη : 0 < η) :
    ∃ X₅ : ℝ, ∀ X : ℝ, X₅ ≤ X → ∀ (H : ℝ),
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ (α : ℝ), 0 < α → α ≤ 1 →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
          ∀ (a : ℤ), Int.gcd a q = 1 → |(q : ℝ) * α - a| ≤ (Real.log X ^ B : ℝ) ^ 3 / windowY X ε →
            (0 : ℝ) ≤ a ∧ (a : ℝ) ≤ q ∧ (q, a.natAbs) ∈ arcPairs (Real.log X ^ B) ∧
              (∀ (v : ℕ × ℕ), v ∈ arcPairs (Real.log X ^ B) →
                (α ∈ arc (H / Real.log X ^ B) v ↔ v = (q, a.natAbs))) := by
  obtain ⟨X₅, hX5pos, hbig⟩ := F10680_eventually_big B ε η hB hε hη
  refine ⟨X₅, ?_⟩
  intro X hX H hlo hhi α hα0 hα1 q hq hqP a hg hqa
  obtain ⟨hX1, hL1, hP1', hPpos', hYpos', h2P6', hP3Y'⟩ := hbig X hX
  set P : ℝ := Real.log X ^ B with hPdef
  set Y : ℝ := windowY X ε with hYdef
  have hP1 : 1 ≤ P := by simpa [P] using hP1'
  have hPpos : 0 < P := by simpa [P] using hPpos'
  have hYpos : 0 < Y := by simpa [Y] using hYpos'
  have h2P6 : 2 * P ^ 6 < Y ^ (2 / 3 + η) := by simpa [P, Y] using h2P6'
  have hP3Y : P ^ 3 < Y := by simpa [P, Y] using hP3Y'
  have hHpos : 0 < H := by
    have h1 : 0 < Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) :=
      mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos _)
    exact lt_of_lt_of_le h1 hlo
  have hPm4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hHgt : 2 * P ^ 2 < H := by
    have h2 : 2 * P ^ 6 * P ^ (-4 : ℤ) = 2 * P ^ 2 := by
      rw [hPm4]
      field_simp [hPpos.ne']
    have hstep : 2 * P ^ 6 * P ^ (-4 : ℤ) < Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) :=
      mul_lt_mul_of_pos_right h2P6 (zpow_pos hPpos _)
    rw [h2] at hstep
    exact lt_of_lt_of_le hstep hlo
  have h2P2H : 2 * P ^ 2 / H < 1 := by
    rw [div_lt_one hHpos]
    exact hHgt
  have hHP2 : H * P ^ 2 ≤ Y := by
    have h1 : H * P ^ 2 ≤ Y * P ^ (-4 : ℤ) * P ^ 2 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    have h2 : Y * P ^ (-4 : ℤ) * P ^ 2 = Y / P ^ 2 := by
      rw [hPm4]
      field_simp [hPpos.ne']
    rw [h2] at h1
    exact h1.trans (div_le_self hYpos.le (by nlinarith [hP1]))
  have hPH : P ^ 3 / Y ≤ P / H := by
    rw [div_le_iff₀ hYpos, div_mul_eq_mul_div, le_div_iff₀ hHpos]
    have h2 := mul_le_mul_of_nonneg_right hHP2 hPpos.le
    nlinarith
  have hP3lt1 : P ^ 3 / Y < 1 := by
    rw [div_lt_one hYpos]
    exact hP3Y
  have hle := abs_le.mp hqa
  have hqα_le : (q : ℝ) * α ≤ q := by
    calc (q : ℝ) * α ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hα1 (by positivity)
      _ = q := mul_one _
  have hqα_nonneg : 0 ≤ (q : ℝ) * α := mul_nonneg (by positivity) hα0.le
  have ha_gt : (-1 : ℝ) < (a : ℝ) := by
    nlinarith [hle.1, hle.2, hqα_nonneg, hP3lt1]
  have ha_lt : (a : ℝ) < (q : ℝ) + 1 := by
    nlinarith [hle.1, hle.2, hqα_le, hP3lt1]
  have ha0 : 0 ≤ a := by
    have : (-1 : ℤ) < a := by exact_mod_cast ha_gt
    omega
  have haq : a ≤ q := by
    have : a < (q : ℤ) + 1 := by exact_mod_cast ha_lt
    omega
  have hcast_a : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg ha0
  have hcast_aR : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hcast_a
    simpa using this
  have hmemarc : α ∈ arc (H / P) (q, a.natAbs) := by
    show |(q : ℝ) * α - ((a.natAbs : ℕ) : ℝ)| ≤ (H / P)⁻¹
    rw [hcast_aR, inv_div]
    exact hqa.trans hPH
  have hmem : (q, a.natAbs) ∈ arcPairs P := by
    have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have hcop : Nat.Coprime a.natAbs q := by
      have hgInt : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hg
      have h2 : IsCoprime ((a.natAbs : ℕ) : ℤ) ((q : ℕ) : ℤ) := by
        rwa [hcast_a]
      exact Nat.isCoprime_iff_coprime.mp h2
    have ha'leq : a.natAbs ≤ q := by
      have : ((a.natAbs : ℕ) : ℤ) ≤ (q : ℤ) := by rw [hcast_a]; exact haq
      exact_mod_cast this
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨hq, hqfl⟩, by omega⟩, ha'leq, hcop⟩
  have huniq : ∀ v ∈ arcPairs P, (α ∈ arc (H / P) v ↔ v = (q, a.natAbs)) := by
    intro v hv
    constructor
    · intro hvα
      have hvα' : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
        have := hvα
        unfold arc at this
        rw [inv_div] at this
        exact this
      have hqv : |(q : ℝ) * α - ((a.natAbs : ℕ) : ℝ)| ≤ P / H := by
        have := hmemarc
        unfold arc at this
        rw [inv_div] at this
        exact this
      have hs : P * (P / H + P / H) < 1 := by
        have heq : P * (P / H + P / H) = 2 * P ^ 2 / H := by
          field_simp [hHpos.ne']
          ring
        rw [heq]
        exact h2P2H
      exact F10680_arcPairs_unique hv hmem hvα' hqv hs
    · intro hveq
      rw [hveq]
      exact hmemarc
  exact ⟨by exact_mod_cast ha0, by exact_mod_cast haq, hmem, huniq⟩


private theorem F10680_f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  set L := Real.log z0
  set M := Real.log (Real.sqrt u)
  have hLM : 0 < L * M := by nlinarith
  have hpt : ∀ t ∈ Set.Icc z0 (Real.sqrt u),
      1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (L * M) * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    have h1 : L ≤ Real.log t := Real.log_le_log hz0 ht.1
    have hut : Real.sqrt u ≤ u / t := by
      rw [le_div_iff₀ ht0]
      have hs := Real.mul_self_sqrt hu.le
      nlinarith [ht.2]
    have h2 : M ≤ Real.log (u / t) := Real.log_le_log hsu hut
    have hk : t * L * M ≤ t * Real.log t * Real.log (u / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) h2 (by linarith)
        (mul_nonneg ht0.le (by linarith))
    calc 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (t * L * M) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) hk
      _ = 1 / (L * M) * (1 / t) := by field_simp
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (L * M) * (1 / t)) MeasureTheory.volume
      z0 (Real.sqrt u) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hzu] at hx
    exact ne_of_gt (lt_of_lt_of_le hz0 hx.1)
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) ≤ 1 / L := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hLM (by linarith)]
    nlinarith
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg zero_le_one (by linarith)

private theorem F10680_f2Weight_nonneg (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    0 ≤ f2Weight z0 u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  unfold f2Weight
  refine add_nonneg (div_nonneg zero_le_one (by linarith)) ?_
  refine intervalIntegral.integral_nonneg hzu (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
  have h1 : 1 ≤ Real.log t := hL.trans (Real.log_le_log hz0 ht.1)
  have hut : Real.sqrt u ≤ u / t := by
    rw [le_div_iff₀ ht0]
    have hs := Real.mul_self_sqrt hu.le
    nlinarith [ht.2]
  have h2 : 1 ≤ Real.log (u / t) := (hL.trans hM).trans (Real.log_le_log hsu hut)
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))

private theorem F10680_f2Weight_le_half (z0 u : ℝ) (hz : Real.exp 4 ≤ z0)
    (hzu : z0 ≤ Real.sqrt u) : f2Weight z0 u ≤ 1 / 2 := by
  have hz0pos : 0 < z0 := lt_of_lt_of_le (Real.exp_pos 4) hz
  have hlogz : 4 ≤ Real.log z0 := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) hz
  have hsqrtu : Real.exp 4 ≤ Real.sqrt u := hz.trans hzu
  have hupos : 0 < u := by
    have : 0 < Real.sqrt u := lt_of_lt_of_le (Real.exp_pos 4) hsqrtu
    exact Real.sqrt_pos.mp this
  have hlogu : 8 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 4) hsqrtu
    rw [Real.log_exp, Real.log_sqrt hupos.le] at h
    linarith
  have h1 : 1 / Real.log u ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log u)]
    nlinarith
  have h2 : 1 / Real.log z0 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log z0)]
    nlinarith
  have hint := F10680_f2_integral_le z0 u
    (le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)) hz) hzu
  unfold f2Weight
  linarith

private theorem F10680_squareWindow_card_le (Y : ℝ) :
    ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
  have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    unfold squareWindow
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h' : ((squareWindow Y).card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (Real.sqrt_nonneg Y)]

private theorem F10680_ee_norm (x : ℝ) : ‖U1534.ee x‖ = 1 := by
  unfold U1534.ee
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem F10680_gaussS_norm_le (q a : ℕ) :
    ‖U1534.gaussS q a‖ ≤ (Nat.totient q : ℝ) := by
  unfold U1534.gaussS
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
      ‖U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ))‖ = 1 := fun x _ => F10680_ee_norm _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.totient]
  have : (Finset.range q).filter (fun x => Nat.Coprime x q) =
      (Finset.range q).filter (Nat.Coprime q) := by
    apply Finset.filter_congr
    intro x _
    exact Nat.coprime_comm
  rw [this]

private theorem F10680_T2_norm_le {Y P : ℝ} (hY1 : 1 ≤ Y) (hP2 : 2 ≤ P)
    (hz0 : Real.exp 4 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :
    ∀ β : ℝ, ‖T2 Y P β‖ ≤ Real.sqrt Y := by
  have hYpos : 0 < Y := by linarith
  have hPpos : 0 < P := by linarith
  set z0 : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0def
  have hz0pos : 0 < z0 := lt_of_lt_of_le (Real.exp_pos 4) hz0
  have hPm2 : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hz0_sq : z0 ^ 2 = Y ^ (1 / 2 : ℝ) / P ^ 4 := by
    dsimp [z0]
    rw [hPm2, mul_pow]
    have hYsq : (Y ^ (1 / 4 : ℝ)) ^ 2 = Y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      norm_num
    have hPsq : ((P ^ 2)⁻¹) ^ 2 = (P ^ 4)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [hYsq, hPsq]
    rfl
  have hz0sq_le : z0 ^ 2 ≤ Y ^ (1 / 2 : ℝ) / 16 := by
    rw [hz0_sq]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    have hP4 : (2 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
    norm_num at hP4 ⊢
    exact hP4
  intro β
  unfold T2
  change ‖∑ m ∈ squareWindow Y,
    ((f2Weight z0 (m : ℝ) : ℝ) : ℂ) *
      fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ≤ Real.sqrt Y
  calc ‖∑ m ∈ squareWindow Y,
        ((f2Weight z0 (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖
      ≤ ∑ m ∈ squareWindow Y,
          ‖((f2Weight z0 (m : ℝ) : ℝ) : ℂ) *
            fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ squareWindow Y, (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm_ge : Real.sqrt Y / 2 ≤ (m : ℝ) := hm'.2.1
        have hz0_le_sqrt : z0 ≤ Real.sqrt (m : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          have hm_ge' : Y ^ (1 / 2 : ℝ) / 16 ≤ (m : ℝ) := by
            have hsY : Real.sqrt Y = Y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Y
            have hYhalf : 0 ≤ Y ^ (1 / 2 : ℝ) := by positivity
            nlinarith [hm_ge]
          exact hz0sq_le.trans hm_ge'
        have hz0_exp1 : Real.exp 1 ≤ z0 :=
          le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)) hz0
        have hf2nonneg := F10680_f2Weight_nonneg z0 (m : ℝ) hz0_exp1 hz0_le_sqrt
        have hf2le := F10680_f2Weight_le_half z0 (m : ℝ) hz0 hz0_le_sqrt
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf2nonneg,
          fourier_apply, Circle.norm_coe, mul_one]
        exact hf2le
    _ = ((squareWindow Y).card : ℝ) * (1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt Y := by
        have hcard := F10680_squareWindow_card_le Y
        have hs : 1 ≤ Real.sqrt Y := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hY1
        nlinarith

private theorem F10680_s2star_eventually (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, 0 < X0 ∧ ∀ X : ℝ, X0 ≤ X →
      1 ≤ X ∧ 1 ≤ Real.log X ∧ 1 ≤ Real.log X ^ B ∧ 0 < Real.log X ^ B ∧
      0 < windowY X ε ∧
      2 * (Real.log X ^ B) ^ 6 < windowY X ε ^ (2 / 3 + (1 : ℝ)) ∧
      (Real.log X ^ B) ^ 3 < windowY X ε ∧
      2 ≤ Real.log X ^ B ∧
      Real.exp 4 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
      Real.exp 4 ≤ Real.sqrt (windowY X ε) / 2 := by
  obtain ⟨X1, hX1pos, hbig⟩ := F10680_eventually_big B ε 1 hB hε (by norm_num)
  have htP : Filter.Tendsto (fun X : ℝ => Real.log X ^ B) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  obtain ⟨X2, hX2⟩ := Filter.tendsto_atTop_atTop.mp htP 2
  let α : ℝ := 7 / 12 + ε / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have htY : Filter.Tendsto (fun X : ℝ => X ^ (α / 2)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by positivity)
  obtain ⟨X3, hX3⟩ := Filter.tendsto_atTop_atTop.mp htY (2 * Real.exp 4)
  have htZ : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X ^ (2 * B) ≤ (1 / Real.exp 4) * X ^ (α / 4) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * B) (show (0 : ℝ) < α / 4 by positivity)).bound
      (show (0 : ℝ) < 1 / Real.exp 4 by positivity)
    filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with X hX hXgt
    have hLpos : 0 < Real.log X := Real.log_pos hXgt
    have hXpos : 0 < X := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _),
      abs_of_pos (Real.rpow_pos_of_pos hXpos _)] at hX
    exact hX
  obtain ⟨X4, hX4⟩ := Filter.eventually_atTop.mp htZ
  let X0 : ℝ := max (max (max X1 X2) (max X3 X4)) 1
  refine ⟨X0, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro X hX
  obtain ⟨hX12, hXge1⟩ := max_le_iff.mp hX
  obtain ⟨hX34, hXmax⟩ := max_le_iff.mp hX12
  obtain ⟨hX1', hX2'⟩ := max_le_iff.mp hX34
  obtain ⟨hX3', hX4'⟩ := max_le_iff.mp hXmax
  obtain ⟨hX1, hL1, hP1, hPpos, hYpos, h2P6, hP3Y⟩ := hbig X hX1'
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hP2 : 2 ≤ Real.log X ^ B := hX2 X hX2'
  have hsqrt : Real.exp 4 ≤ Real.sqrt (windowY X ε) / 2 := by
    have hx := hX3 X hX3'
    have hYeq : Real.sqrt (windowY X ε) = X ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow]
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      dsimp [α]
      ring
    rw [hYeq]
    linarith
  have hz0 : Real.exp 4 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    have hx := hX4 X hX4'
    have hPm2 : (Real.log X ^ B) ^ (-2 : ℤ) = ((Real.log X ^ B) ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hPpow2 : (Real.log X ^ B) ^ 2 = Real.log X ^ (2 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      ring
    have hYeq : windowY X ε ^ (1 / 4 : ℝ) = X ^ (α / 4) := by
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      dsimp [α]
      ring
    rw [hYeq, hPm2, hPpow2, ← div_eq_mul_inv]
    have hlogpos : 0 < Real.log X ^ (2 * B) := Real.rpow_pos_of_pos hLpos _
    have hmul : Real.exp 4 * Real.log X ^ (2 * B) ≤ X ^ (α / 4) := by
      have hExpPos : 0 < Real.exp 4 := Real.exp_pos 4
      have h1 := mul_le_mul_of_nonneg_left hx hExpPos.le
      field_simp [hExpPos.ne'] at h1
      simpa [mul_comm] using h1
    rw [le_div_iff₀ hlogpos]
    exact hmul
  exact ⟨hXge1, hL1, hP1, hPpos, hYpos, h2P6, hP3Y, hP2, hz0, hsqrt⟩

/-- LEAF: The square-side weight and T₂. For large X, 0 ≤ f₂(m) ≤ 1 on squareWindow Y,
whose cardinality is ≤ √Y. Hence |S₂*(α)| ≤ |T₂(β)| ≤ √Y. -/
theorem LEAF_s2star_bound (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ X₆ : ℝ, ∀ X : ℝ, X₆ ≤ X → ∀ (H : ℝ),
      windowY X ε ^ (2 / 3 + (1 : ℝ)) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ (v : ℕ × ℕ), v ∈ arcPairs (Real.log X ^ B) → ∀ (α : ℝ), α ∈ arc (H / Real.log X ^ B) v →
        ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ≤ Real.sqrt (windowY X ε) := by
  obtain ⟨X₆, hX6pos, hbig⟩ := F10680_s2star_eventually B ε hB hε
  refine ⟨X₆, ?_⟩
  intro X hX H hlo hhi v hv α hα
  obtain ⟨hX1, hL1, hP1', hPpos', hYpos', h2P6', hP3Y', hP2', hz0exp', hsqrtYexp'⟩ := hbig X hX
  set P : ℝ := Real.log X ^ B with hPdef
  set Y : ℝ := windowY X ε with hYdef
  have hYpos : 0 < Y := by simpa [Y] using hYpos'
  have hPpos : 0 < P := by simpa [P] using hPpos'
  have h2P6 : 2 * P ^ 6 < Y ^ (2 / 3 + (1 : ℝ)) := by simpa [P, Y] using h2P6'
  have hP2 : 2 ≤ P := by simpa [P] using hP2'
  have hz0exp : Real.exp 4 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    simpa [P, Y] using hz0exp'
  have hsqrtYexp : Real.exp 4 ≤ Real.sqrt Y / 2 := by simpa [Y] using hsqrtYexp'
  have hY1 : 1 ≤ Y := by
    dsimp [Y]
    unfold windowY
    exact Real.one_le_rpow hX1 (by linarith [hε])
  have hHpos : 0 < H := by
    have h1 : 0 < Y ^ (2 / 3 + (1 : ℝ)) * P ^ (-4 : ℤ) :=
      mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos _)
    exact lt_of_lt_of_le h1 hlo
  have hPm4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have h2P2H : 2 * P ^ 2 / H < 1 := by
    have hHgt : 2 * P ^ 2 < H := by
      have h2 : 2 * P ^ 6 * P ^ (-4 : ℤ) = 2 * P ^ 2 := by
        rw [hPm4]
        field_simp [hPpos.ne']
      have hstep : 2 * P ^ 6 * P ^ (-4 : ℤ) < Y ^ (2 / 3 + (1 : ℝ)) * P ^ (-4 : ℤ) :=
        mul_lt_mul_of_pos_right h2P6 (zpow_pos hPpos _)
      rw [h2] at hstep
      exact lt_of_lt_of_le hstep hlo
    rw [div_lt_one hHpos]
    exact hHgt
  have hcollapse : S2star Y H P α =
      U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P (α - v.2 / v.1) := by
    unfold S2star
    rw [Finset.sum_eq_single v]
    · exact Set.indicator_of_mem hα _
    · intro w hw hne
      apply Set.indicator_of_notMem
      intro hαw
      have h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
        have := hα
        unfold arc at this
        rw [inv_div] at this
        exact this
      have h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H := by
        have := hαw
        unfold arc at this
        rw [inv_div] at this
        exact this
      have hs : P * (P / H + P / H) < 1 := by
        have heq : P * (P / H + P / H) = 2 * P ^ 2 / H := by
          field_simp [hHpos.ne']
          ring
        rw [heq]
        exact h2P2H
      exact hne (F10680_arcPairs_unique hv hw h1 h2 hs).symm
    · intro h
      exact absurd hv h
  have hv1 : 1 ≤ v.1 := by
    have := hv
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at this
    exact this.1.1.1
  have hφpos : (0 : ℝ) < Nat.totient v.1 := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [hcollapse, norm_mul, norm_div, Complex.norm_natCast]
  have hT2 := F10680_T2_norm_le hY1 hP2 hz0exp (α - v.2 / v.1)
  calc ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ) * ‖T2 Y P (α - v.2 / v.1)‖
      ≤ 1 * Real.sqrt Y := by
        apply mul_le_mul
        · rw [div_le_one hφpos]
          exact F10680_gaussS_norm_le v.1 v.2
        · exact hT2
        · exact norm_nonneg _
        · norm_num
    _ = Real.sqrt Y := by ring



private theorem F10680_ee_eq_exp_z8m3 (x : ℝ) :
    U1534.ee x = Complex.exp (Complex.I * (2 * Real.pi * x)) := by
  unfold U1534.ee
  congr 1
  ring

private theorem F10680_T1_apply_z8m3 (X Y β : ℝ) :
    T1 X Y β = ∑ m ∈ primeWindow X Y,
      ((1 / Real.log (m : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * β * (m : ℝ))) := by
  unfold T1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring_nf

private theorem F10680_primeSum_apply_z8m3 (X Y α : ℝ) :
    primeSum X Y α = ∑ m ∈ primeWindow X Y,
      if m.Prime then Complex.exp (Complex.I * (2 * Real.pi * α * (m : ℝ))) else 0 := by
  unfold primeSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs with h
  · rw [fourier_coe_apply]
    congr 1
    push_cast
    ring_nf
  · simp

private theorem F10680_arcPairs_card_le_z8m3 (P : ℝ) (hP1 : 1 ≤ P) :
    ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP1)
  have hcard : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hfloor : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hfloor0 : (0 : ℝ) ≤ ⌊P⌋₊ := by positivity
  have hcast : ((arcPairs P).card : ℝ) ≤ (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by
    exact_mod_cast hcard
  have hstep : (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ P * (2 * P) := by
    apply mul_le_mul hfloor
    · linarith [hfloor]
    · positivity
    · linarith
  nlinarith

private theorem F10680_S1star_collapse_z8m3 {X Y H P : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hP2H : 2 * P ^ 2 < H)
    {v : ℕ × ℕ} (hv : v ∈ arcPairs P) {α : ℝ}
    (hα : α ∈ arc (H / P) v) :
    S1star X Y H P α =
      ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
        T1 X Y (α - v.2 / v.1) := by
  classical
  unfold S1star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem hα _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    have h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
      have := hα
      unfold arc at this
      rw [inv_div] at this
      exact this
    have h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H := by
      have := hαw
      unfold arc at this
      rw [inv_div] at this
      exact this
    have hs : P * (P / H + P / H) < 1 := by
      have heq : P * (P / H + P / H) = 2 * P ^ 2 / H := by
        field_simp [hH.ne']
        ring
      rw [heq]
      exact (div_lt_one hH).mpr hP2H
    have huv : v = w := F10680_arcPairs_unique (P := P) (r1 := P / H) (r2 := P / H)
      (α := α) (v := v) (w := w) hv hw h1 h2 hs
    exact hne huv.symm
  · intro h
    exact absurd hv h

private theorem F10680_S2star_collapse_z8m3 {Y H P : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hP2H : 2 * P ^ 2 < H)
    {v : ℕ × ℕ} (hv : v ∈ arcPairs P) {α : ℝ}
    (hα : α ∈ arc (H / P) v) :
    S2star Y H P α =
      U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
        T2 Y P (α - v.2 / v.1) := by
  classical
  unfold S2star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem hα _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    have h1 : |(v.1 : ℝ) * α - (v.2 : ℝ)| ≤ P / H := by
      have := hα
      unfold arc at this
      rw [inv_div] at this
      exact this
    have h2 : |(w.1 : ℝ) * α - (w.2 : ℝ)| ≤ P / H := by
      have := hαw
      unfold arc at this
      rw [inv_div] at this
      exact this
    have hs : P * (P / H + P / H) < 1 := by
      have heq : P * (P / H + P / H) = 2 * P ^ 2 / H := by
        field_simp [hH.ne']
        ring
      rw [heq]
      exact (div_lt_one hH).mpr hP2H
    have huv : v = w := F10680_arcPairs_unique (P := P) (r1 := P / H) (r2 := P / H)
      (α := α) (v := v) (w := w) hv hw h1 h2 hs
    exact hne huv.symm
  · intro h
    exact absurd hv h

private theorem F10680_s2_norm_le_gen_z8m3 {Y H P : ℝ} (hY1 : 1 ≤ Y) (hP2 : 2 ≤ P)
    (hz0 : Real.exp 4 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hH : 0 < H) (hP2H : 2 * P ^ 2 < H)
    {v : ℕ × ℕ} (hv : v ∈ arcPairs P) {α : ℝ}
    (hα : α ∈ arc (H / P) v) :
    ‖S2star Y H P α‖ ≤ Real.sqrt Y := by
  have hPpos : 0 < P := by linarith
  have hv1 : 1 ≤ v.1 := by
    have := hv
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at this
    exact this.1.1.1
  have hφpos : (0 : ℝ) < Nat.totient v.1 := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [F10680_S2star_collapse_z8m3 (Y := Y) hPpos hH hP2H hv hα,
    norm_mul, norm_div, Complex.norm_natCast]
  have hT2 := F10680_T2_norm_le hY1 hP2 hz0 (α - v.2 / v.1)
  calc ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ) * ‖T2 Y P (α - v.2 / v.1)‖
      ≤ 1 * Real.sqrt Y := by
        apply mul_le_mul
        · rw [div_le_one hφpos]
          exact F10680_gaussS_norm_le v.1 v.2
        · exact hT2
        · exact norm_nonneg _
        · norm_num
    _ = Real.sqrt Y := by ring

private theorem F10680_ceil_sub_one_lt_z8m3 {X : ℝ} (hX : 0 < X) :
    ((⌈X⌉₊ - 1 : ℕ) : ℝ) < X := by
  have hceil1 : 1 ≤ ⌈X⌉₊ := by
    have h : (0 : ℝ) < (⌈X⌉₊ : ℝ) := lt_of_lt_of_le hX (Nat.le_ceil X)
    exact_mod_cast h
  have hlt := Nat.ceil_lt_add_one hX.le
  have hcast : ((⌈X⌉₊ - 1 : ℕ) : ℝ) = (⌈X⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1]
    norm_num
  linarith

private theorem F10680_primeWindow_eq_Icc_z8m3 {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hN : ⌈X - Y⌉₊ ≤ ⌈X⌉₊ - 1) :
    primeWindow X Y = Finset.Icc ⌈X - Y⌉₊ (⌈X⌉₊ - 1) := by
  ext n
  simp only [primeWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hnrange, hlo, hlt⟩
    refine ⟨Nat.ceil_le.mpr hlo, ?_⟩
    have hltceil : n < ⌈X⌉₊ := by
      have h1 : (n : ℝ) < (⌈X⌉₊ : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil X)
      exact_mod_cast h1
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_, ?_⟩
    · have hleX : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr hhi).trans (F10680_ceil_sub_one_lt_z8m3 hX).le
      have hnfloor : n ≤ ⌊X⌋₊ := Nat.le_floor hleX
      omega
    · exact Nat.ceil_le.mp hlo
    · have hle : (n : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hhi
      have hlt : ((⌈X⌉₊ - 1 : ℕ) : ℝ) < X := F10680_ceil_sub_one_lt_z8m3 hX
      linarith

private theorem F10680_prefix_bound_z8m3 {X Y A C₂ : ℝ} {q : ℕ} {c : ℕ → ℂ}
    (hX : 0 < X) (hY : 0 < Y)
    (hbound : ∀ u : ℝ, X - Y ≤ u → u ≤ X →
      ‖∑ n ∈ (Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u), c n‖ ≤
        2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A)) :
    ∀ k ∈ Finset.Icc ⌈X - Y⌉₊ (⌈X⌉₊ - 1),
      ‖∑ n ∈ Finset.Icc ⌈X - Y⌉₊ k, c n‖ ≤
        2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hklo, hkhi⟩ := hk
  by_cases hkmax : k = ⌈X⌉₊ - 1
  · subst k
    have hb := hbound X (by linarith) le_rfl
    have hflt : ∀ n ∈ Finset.Icc ⌈X - Y⌉₊ (⌈X⌉₊ - 1), (n : ℝ) < X := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hn.2
      exact hle.trans_lt (F10680_ceil_sub_one_lt_z8m3 hX)
    rw [Finset.filter_true_of_mem hflt] at hb
    exact hb
  · have hklt : k < ⌈X⌉₊ - 1 := Nat.lt_of_le_of_ne hkhi hkmax
    have hk1le : k + 1 ≤ ⌈X⌉₊ - 1 := by omega
    set u : ℝ := (k : ℝ) + 1 with hudef
    have huX : u ≤ X := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by
        exact_mod_cast hk1le
      have h2 := F10680_ceil_sub_one_lt_z8m3 hX
      have hu : u = ((k + 1 : ℕ) : ℝ) := by dsimp [u]; push_cast; ring
      rw [hu]
      linarith
    have huL : X - Y ≤ u := by
      have h1 : X - Y ≤ (((⌈X - Y⌉₊ : ℕ) : ℝ)) := Nat.le_ceil (X - Y)
      have h2 : ((⌈X - Y⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
      dsimp [u]
      linarith
    have hb := hbound u huL huX
    have hceilu : ⌈u⌉₊ = k + 1 := by
      have hu : u = ((k + 1 : ℕ) : ℝ) := by dsimp [u]; push_cast; ring
      rw [hu]
      exact Nat.ceil_natCast (k + 1)
    have hflt : ∀ n ∈ Finset.Icc ⌈X - Y⌉₊ k, (n : ℝ) < u := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn.2
      dsimp [u]
      linarith
    have hIcc : Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1) = Finset.Icc ⌈X - Y⌉₊ k := by
      rw [hceilu]
      simp
    rw [hIcc, Finset.filter_true_of_mem hflt] at hb
    exact hb

private theorem F10680_prime_term_exp_z8m3 {α β : ℝ} {a q n : ℕ}
    (hq : (q : ℝ) ≠ 0) (hβ : β = α - (a : ℝ) / (q : ℝ)) :
    Complex.exp (Complex.I * (2 * Real.pi * α * (n : ℝ))) =
      U1534.ee ((a * n : ℕ) / q : ℝ) *
        Complex.exp (Complex.I * (2 * Real.pi * β * (n : ℝ))) := by
  rw [F10680_ee_eq_exp_z8m3, ← Complex.exp_add]
  congr 1
  rw [hβ]
  push_cast
  field_simp
  ring

private theorem F10680_discrepancy_pointwise_z8m3
    {X Y H P A C₂ : ℝ} {q a : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hP1 : 1 ≤ P) (hPpos : 0 < P) (hH : 0 < H)
    (hP2H : 2 * P ^ 2 < H)
    (hHle : H ≤ Y * P ^ (-4 : ℤ))
    (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (ha : Nat.Coprime a q) (haq : a ≤ q)
    (hC₂ : 0 < C₂) (hLpos : 0 < Real.log X)
    (hbound : ∀ u : ℝ, X - Y ≤ u → u ≤ X →
      ‖∑ n ∈ (Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u),
          ((if n.Prime then (U1534.ee ((a * n : ℕ) / q : ℝ) : ℂ) else 0)
            - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) *
              (1 / Real.log (n : ℝ) : ℂ))‖ ≤
        2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A))
    (α : ℝ) (hα : |(q : ℝ) * α - (a : ℝ)| ≤ P ^ 3 / Y) :
    ‖primeSum X Y α - S1star X Y H P α‖ ≤
      4 * (1 + 2 * Real.pi) * (q : ℝ) * C₂ * P ^ 3 * Y * (Real.log X) ^ (-A) := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hRpos : 0 < P ^ 3 / Y := by positivity
  have hqfloor : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
  have hmem : (q, a) ∈ arcPairs P := by
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨⟨hq, hqfloor⟩, ?_⟩, haq, ha⟩
    have : a ≤ ⌊P⌋₊ := haq.trans hqfloor
    omega
  have hH4 : H * P ^ 4 ≤ Y := by
    have h1 : H ≤ Y * (P ^ 4)⁻¹ := by
      have h2 := hHle
      rwa [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hPpos.le 4)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hPpos.ne'), mul_one] at h3
    exact h3
  have hPH : P ^ 3 / Y ≤ P / H := by
    rw [div_le_div_iff₀ hY hH]
    have hP3H : P ^ 3 * H ≤ Y := by
      have hsq : H * P ^ 3 ≤ H * P ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num)) hH.le
      rw [mul_comm (P ^ 3) H]
      exact hsq.trans hH4
    exact hP3H.trans (le_mul_of_one_le_left hY.le hP1)
  have harc : α ∈ arc (H / P) (q, a) := by
    unfold arc
    rw [inv_div]
    exact hα.trans hPH
  have hS1 := F10680_S1star_collapse_z8m3 (X := X) (Y := Y) hPpos hH hP2H hmem harc
  set N0 : ℕ := ⌈X - Y⌉₊ with hN0
  set N1 : ℕ := ⌈X⌉₊ - 1 with hN1
  set β : ℝ := α - (a : ℝ) / (q : ℝ) with hβdef
  set cc : ℕ → ℂ := fun n =>
    (if n.Prime then U1534.ee ((a * n : ℕ) / q : ℝ) else 0)
      - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) *
        (1 / Real.log (n : ℝ) : ℂ) with hcc
  set zz : ℕ → ℂ := fun n =>
    Complex.exp (Complex.I * (2 * Real.pi * β * (n : ℝ))) with hzz
  have hident : primeSum X Y α - S1star X Y H P α =
      ∑ n ∈ primeWindow X Y, cc n * zz n := by
    rw [hS1, F10680_primeSum_apply_z8m3, F10680_T1_apply_z8m3]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    have hβval : β = α - (a : ℝ) / (q : ℝ) := rfl
    by_cases hp : n.Prime
    · dsimp only [cc, zz]
      simp only [hp, ↓reduceIte]
      have hexp := F10680_prime_term_exp_z8m3 (a := a) (q := q) (n := n) hqne hβval
      rw [hexp, sub_mul, Complex.ofReal_div]
      simp only [Complex.ofReal_one, one_mul]
      ring
    · dsimp only [cc, zz]
      simp only [hp, ↓reduceIte]
      rw [sub_mul, Complex.ofReal_div]
      simp only [Complex.ofReal_one, one_mul]
      ring
  by_cases hN : N0 ≤ N1
  · have hwin : primeWindow X Y = Finset.Icc N0 N1 :=
      F10680_primeWindow_eq_Icc_z8m3 hX hY (by simpa [N0, N1] using hN)
    rw [hwin] at hident
    have hpre := F10680_prefix_bound_z8m3 hX hY hbound
    have hpre' : ∀ k ∈ Finset.Icc N0 N1,
        ‖∑ n ∈ Finset.Icc N0 k, cc n‖ ≤
          2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A) := by
      intro k hk
      exact hpre k (by simpa [N0, N1] using hk)
    have habel := F10680_abel_summation_aux hN cc β
    set SS : Finset ℕ := Finset.Icc N0 N1 with hSS
    set M : ℝ := Finset.sup' SS (Finset.nonempty_Icc.mpr hN)
      fun k => ‖∑ n ∈ Finset.Icc N0 k, cc n‖ with hMdef
    have hMle : M ≤ 2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A) := by
      apply Finset.sup'_le
      intro k hk
      exact hpre' k hk
    have hMnonneg : 0 ≤ M := by
      have hmem0 : N0 ∈ SS := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      exact (norm_nonneg _).trans (Finset.le_sup' (fun k => ‖∑ n ∈ Finset.Icc N0 k, cc n‖) hmem0)
    have hβabs : |β| ≤ P ^ 3 / ((q : ℝ) * Y) := by
      have hβeq : β = ((q : ℝ) * α - (a : ℝ)) / (q : ℝ) := by
        dsimp [β]
        field_simp [hqpos.ne']
      rw [hβeq, abs_div, abs_of_pos hqpos]
      calc |(q : ℝ) * α - (a : ℝ)| / (q : ℝ) ≤ (P ^ 3 / Y) / (q : ℝ) :=
            div_le_div_of_nonneg_right hα hqpos.le
        _ = P ^ 3 / ((q : ℝ) * Y) := by
            field_simp [hqpos.ne', hY.ne']
    have hN1lt : ((N1 : ℕ) : ℝ) < X := by
      dsimp [N1]
      exact F10680_ceil_sub_one_lt_z8m3 hX
    have hN0ge : X - Y ≤ ((N0 : ℕ) : ℝ) := by
      dsimp [N0]
      exact Nat.le_ceil (X - Y)
    have hgap : ((N1 - N0 : ℕ) : ℝ) ≤ Y := by
      rw [Nat.cast_sub hN]
      linarith
    have hgap0 : 0 ≤ ((N1 - N0 : ℕ) : ℝ) := by positivity
    have hprod1 : 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ) ≤
        2 * Real.pi * (P ^ 3 / ((q : ℝ) * Y)) * Y := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left hβabs
        positivity
      · exact hgap
      · exact hgap0
      · positivity
    have hsimp : 2 * Real.pi * (P ^ 3 / ((q : ℝ) * Y)) * Y =
        2 * Real.pi * P ^ 3 / (q : ℝ) := by
      field_simp [hqpos.ne', hY.ne']
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hdiv : 2 * Real.pi * P ^ 3 / (q : ℝ) ≤ 2 * Real.pi * P ^ 3 := by
      apply div_le_self
      · positivity
      · exact hq1
    have hP3 : 1 ≤ P ^ 3 := by
      have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hP1 3
      simpa using h
    have hprod2 : 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ) ≤ 2 * Real.pi * P ^ 3 := by
      have h1 := hprod1
      rw [hsimp] at h1
      exact h1.trans hdiv
    have hfactor : 1 + 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ) ≤
        2 * (1 + 2 * Real.pi) * P ^ 3 := by
      nlinarith [hprod2, hP3, Real.pi_pos]
    have hLA : 0 ≤ (Real.log X) ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
    have hBnd_nonneg : 0 ≤ 2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A) := by
      have hq0 : (0:ℝ) ≤ q := hqpos.le
      have hC2 : 0 ≤ C₂ := hC₂.le
      have hY0 : 0 ≤ Y := hY.le
      positivity
    have hfactor_nonneg : 0 ≤ 2 * (1 + 2 * Real.pi) * P ^ 3 := by
      have := Real.pi_pos
      positivity
    have habel_sum : ‖∑ n ∈ Finset.Icc N0 N1, cc n * zz n‖ ≤
        (1 + 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ)) * M := by
      have hcg : ((N1 - N0 : ℕ) : ℝ) = (N1 : ℝ) - (N0 : ℝ) := Nat.cast_sub hN
      have := habel
      simpa [zz, M, SS, hcg] using this
    have hstep1 : (1 + 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ)) * M ≤
        (2 * (1 + 2 * Real.pi) * P ^ 3) *
          (2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A)) := by
      exact mul_le_mul hfactor hMle hMnonneg hfactor_nonneg
    calc ‖primeSum X Y α - S1star X Y H P α‖
        = ‖∑ n ∈ Finset.Icc N0 N1, cc n * zz n‖ := by rw [hident]
      _ ≤ (1 + 2 * Real.pi * |β| * ((N1 - N0 : ℕ) : ℝ)) * M := habel_sum
      _ ≤ (2 * (1 + 2 * Real.pi) * P ^ 3) *
            (2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A)) := hstep1
      _ = 4 * (1 + 2 * Real.pi) * (q : ℝ) * C₂ * P ^ 3 * Y *
            (Real.log X) ^ (-A) := by ring
  · have hempty : primeWindow X Y = ∅ := by
      ext n
      simp only [Finset.notMem_empty, iff_false]
      intro hn
      rw [primeWindow] at hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨_, hlo, hlt⟩ := hn
      have h1 : N0 ≤ n := by
        dsimp [N0]
        exact Nat.ceil_le.mpr hlo
      have h2 : n ≤ N1 := by
        have hltceil : n < ⌈X⌉₊ := by
          have h3 : (n : ℝ) < (⌈X⌉₊ : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil X)
          exact_mod_cast h3
        dsimp [N1]
        omega
      have hltN : N1 < N0 := Nat.lt_of_not_ge hN
      omega
    rw [hempty] at hident
    rw [hident]
    simp only [Finset.sum_empty, norm_zero]
    have hLA : 0 ≤ (Real.log X) ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
    have hq0 : (0:ℝ) ≤ q := hqpos.le
    have hC2 : 0 ≤ C₂ := hC₂.le
    have hY0 : 0 ≤ Y := hY.le
    have hP0 : 0 ≤ P ^ 3 := by positivity
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity

/-- LEAF: Integration over the major arcs. 𝒟 ⊆ ⋃_{v ∈ arcPairs P} A_v, with A_v = {α ∈ (0,1] :
|qα - a| ≤ P³/Y} and |A_v| ≤ 2P³/(qY). On A_v ∩ 𝒟, steps 1–5 give
‖Δ S₂*‖ ≤ 16 q C₂ P³ Y log^{-A} √Y. Therefore the integral is ≤ ∑_v 2P³/(qY) · 16 q C₂ P³ Y^{3/2} log^{-A}
= #arcPairs(P) · 32 C₂ P⁶ √Y log^{-A} ≤ 64 C₂ P⁸ √Y log^{-A}. -/
theorem LEAF_integral_bound (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (η : ℝ) (hη : 0 < η) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X H : ℝ, X₀ ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  let A : ℝ := 10 * B
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C₂, X₂, hC₂, hPS⟩ := LEAF_partial_sum_discrepancy A hA B hB ε hε hε'
  obtain ⟨X₅, hX5⟩ := LEAF_arc_identification B hB ε hε hε' η hη
  obtain ⟨X₀big, hX0bigpos, hbig⟩ := F10680_eventually_big B ε η hB hε hη
  obtain ⟨X₀s2, hX0s2, hs2⟩ := F10680_s2star_eventually B ε hB hε
  let X₀ : ℝ := max (max (max X₂ X₅) (max X₀big X₀s2)) 3
  refine ⟨16 * (1 + 2 * Real.pi) * C₂, X₀, by positivity, ?_⟩
  intro X H hX hlo hmid hhi
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXM : max (max X₂ X₅) (max X₀big X₀s2) ≤ X := (le_max_left _ _).trans hX
  have hXa : max X₂ X₅ ≤ X := (le_max_left _ _).trans hXM
  have hXb : max X₀big X₀s2 ≤ X := (le_max_right _ _).trans hXM
  have hX2 : X₂ ≤ X := (le_max_left _ _).trans hXa
  have hX5' : X₅ ≤ X := (le_max_right _ _).trans hXa
  have hXbig : X₀big ≤ X := (le_max_left _ _).trans hXb
  have hXs2 : X₀s2 ≤ X := (le_max_right _ _).trans hXb
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let P : ℝ := Real.log X ^ B
  let Y : ℝ := windowY X ε
  obtain ⟨hXb1, hL1, hP1b, hPposb, hYposb, h2P6b, hP3Yb⟩ := hbig X hXbig
  obtain ⟨_, hL1s, hP1s, hPposs, hYposs, h2P6s, hP3Ys, hP2b, hz0b, hsqrtb⟩ := hs2 X hXs2
  have hP1 : 1 ≤ P := by simpa [P] using hP1b
  have hPpos : 0 < P := by simpa [P] using hPposb
  have hYpos : 0 < Y := by simpa [Y] using hYposb
  have h2P6 : 2 * P ^ 6 < Y ^ (2 / 3 + η) := by simpa [P, Y] using h2P6b
  have hP3Y : P ^ 3 < Y := by simpa [P, Y] using hP3Yb
  have hP2 : 2 ≤ P := by simpa [P] using hP2b
  have hz0 : Real.exp 4 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by simpa [P, Y] using hz0b
  have hLpos : 0 < Real.log X := by linarith
  have hHpos : 0 < H := by
    have h1 : 0 < Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) :=
      mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos _)
    exact lt_of_lt_of_le h1 hlo
  have h2P2 : 2 * P ^ 2 < H := by
    have hPm4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hstep : 2 * P ^ 6 * P ^ (-4 : ℤ) < Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) :=
      mul_lt_mul_of_pos_right h2P6 (zpow_pos hPpos _)
    have h2 : 2 * P ^ 6 * P ^ (-4 : ℤ) = 2 * P ^ 2 := by
      rw [hPm4]
      field_simp [hPpos.ne']
    rw [h2] at hstep
    exact lt_of_lt_of_le hstep hlo
  have hHle : H ≤ Y * P ^ (-4 : ℤ) := by simpa [Y, P] using hhi
  have hbound_q : ∀ (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ)
      (ha : Nat.Coprime a q) (haq : a ≤ q) (u : ℝ),
      X - Y ≤ u → u ≤ X →
      ‖∑ n ∈ (Finset.Icc ⌈X - Y⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u),
          ((if n.Prime then (U1534.ee ((a * n : ℕ) / q : ℝ) : ℂ) else 0)
            - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) *
              (1 / Real.log (n : ℝ) : ℂ))‖ ≤
        2 * (q : ℝ) * C₂ * Y * (Real.log X) ^ (-A) := by
    intro q hq hqP a ha haq u huL huU
    exact hPS X hX2 q hq (by simpa [P] using hqP) a ha haq u
      (by simpa [Y] using huL) (by simpa [Y] using huU)
  let S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  let f : ℝ → ℝ := fun α =>
    ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖
  have hPH : P ^ 3 / Y ≤ P / H := by
    rw [div_le_div_iff₀ hYpos hHpos]
    have hH4 : H * P ^ 4 ≤ Y := by
      have h1 : H ≤ Y * (P ^ 4)⁻¹ := by
        have h2 := hHle
        rwa [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] at h2
      have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hPpos.le 4)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hPpos.ne'), mul_one] at h3
      exact h3
    have hP3H : P ^ 3 * H ≤ Y := by
      have hsq : H * P ^ 3 ≤ H * P ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num)) hHpos.le
      rw [mul_comm (P ^ 3) H]
      exact hsq.trans hH4
    exact hP3H.trans (le_mul_of_one_le_left hYpos.le hP1)
  have hH0P : ((Y * P ^ (-2 : ℤ)) / P)⁻¹ = P ^ 3 / Y := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    field_simp [hPpos.ne', hYpos.ne']
  have hwit : ∀ α ∈ S, ∃ (q a : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Nat.Coprime a q ∧
      a ≤ q ∧ (q, a) ∈ arcPairs P ∧ |(q : ℝ) * α - (a : ℝ)| ≤ P ^ 3 / Y := by
    intro α hαS
    obtain ⟨hαIoc, hαarcs⟩ := hαS
    obtain ⟨hα0, hα1⟩ := hαIoc
    obtain ⟨q, hq, hqPraw, a, ha, hexp⟩ := hαarcs
    have hqa : |(q : ℝ) * α - (a : ℝ)| ≤ P ^ 3 / Y := by
      have h1 := hexp
      rwa [hH0P] at h1
    obtain ⟨ha0, haqR, hmemv, huniq⟩ := hX5 X hX5' H
      (by simpa [Y, P] using hlo) (by simpa [Y, P] using hhi) α hα0 hα1 q hq
      (by simpa [P] using hqPraw) a (Int.isCoprime_iff_gcd_eq_one.mp ha)
      (by simpa [Y, P] using hqa)
    have ha0' : (0 : ℤ) ≤ a := by exact_mod_cast ha0
    have hcast : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
      have := Int.natAbs_of_nonneg ha0'
      have h2 : ((a.natAbs : ℕ) : ℤ) = a := this
      have h3 : (((a.natAbs : ℕ) : ℤ) : ℝ) = (a : ℝ) :=
        congrArg (fun z : ℤ => (z : ℝ)) h2
      simpa using h3
    have haq : a.natAbs ≤ q := by
      have h := hmemv
      simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at h
      exact h.2.1
    have hcop : Nat.Coprime a.natAbs q := by
      have h := hmemv
      simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at h
      exact h.2.2
    have hqP : (q : ℝ) ≤ P := by simpa [P] using hqPraw
    have hmemvP : (q, a.natAbs) ∈ arcPairs P := by simpa [P] using hmemv
    refine ⟨q, a.natAbs, hq, hqP, hcop, haq, hmemvP, ?_⟩
    rwa [hcast]
  have hpt : ∀ α ∈ S, ‖f α‖ ≤
      4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
        (Real.log X) ^ (-A) := by
    intro α hαS
    obtain ⟨q, a, hq, hqP, hcop, haq, hmemv, hαn⟩ := hwit α hαS
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hΔ := F10680_discrepancy_pointwise_z8m3 hXpos hYpos hP1 hPpos hHpos h2P2
      hHle hq hqP hcop haq hC₂ hLpos (hbound_q q hq hqP a hcop haq) α hαn
    have harcH : α ∈ arc (H / P) (q, a) := by
      unfold arc
      rw [inv_div]
      exact hαn.trans hPH
    have hY1 : 1 ≤ Y := by
      dsimp [Y]
      unfold windowY
      exact Real.one_le_rpow hX1 (by positivity)
    have hS2b := F10680_s2_norm_le_gen_z8m3 hY1 hP2 hz0 hHpos h2P2 hmemv harcH
    have hLA : 0 ≤ (Real.log X) ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
    have hf_nonneg : 0 ≤ f α := norm_nonneg _
    have hf_eq : f α = ‖primeSum X Y α - S1star X Y H P α‖ *
        ‖S2star Y H P α‖ := by
      dsimp [f]
      rw [norm_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg, hf_eq]
    calc ‖primeSum X Y α - S1star X Y H P α‖ * ‖S2star Y H P α‖
        ≤ (4 * (1 + 2 * Real.pi) * (q : ℝ) * C₂ * P ^ 3 * Y *
            (Real.log X) ^ (-A)) * Real.sqrt Y :=
          mul_le_mul hΔ hS2b (norm_nonneg _) (by positivity)
      _ ≤ 4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
            (Real.log X) ^ (-A) := by
          have hqP3 : (q : ℝ) * P ^ 3 ≤ P ^ 4 := by
            have h1 := mul_le_mul_of_nonneg_right hqP (pow_nonneg hPpos.le 3)
            have h2 : P * P ^ 3 = P ^ 4 := by ring
            rwa [h2] at h1
          have hK : 0 ≤ 4 * (1 + 2 * Real.pi) * C₂ * Y * (Real.log X) ^ (-A) := by
            have := Real.pi_pos
            positivity
          have h1 := mul_le_mul hqP3 (le_refl (4 * (1 + 2 * Real.pi) * C₂ * Y *
            (Real.log X) ^ (-A))) hK (by positivity)
          -- h1 : (q*P^3) * K ≤ P^4 * K
          calc 4 * (1 + 2 * Real.pi) * (q : ℝ) * C₂ * P ^ 3 * Y *
                (Real.log X) ^ (-A) * Real.sqrt Y
              = ((q : ℝ) * P ^ 3) * (4 * (1 + 2 * Real.pi) * C₂ * Y *
                  (Real.log X) ^ (-A)) * Real.sqrt Y := by ring
            _ ≤ (P ^ 4) * (4 * (1 + 2 * Real.pi) * C₂ * Y *
                  (Real.log X) ^ (-A)) * Real.sqrt Y := by
                exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Y)
            _ = 4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
                  (Real.log X) ^ (-A) := by ring
  -- volume bound
  let Iv : ℕ × ℕ → Set ℝ := fun v =>
    Set.Icc (((v.2 : ℝ) - P ^ 3 / Y) / (v.1 : ℝ))
      (((v.2 : ℝ) + P ^ 3 / Y) / (v.1 : ℝ))
  have hcover : S ⊆ ⋃ v ∈ arcPairs P, Iv v := by
    intro α hαS
    obtain ⟨q, a, hq, hqP, hcop, haq, hmemv, hαn⟩ := hwit α hαS
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    refine Set.mem_iUnion₂.mpr ⟨(q, a), hmemv, ?_⟩
    dsimp only [Iv]
    constructor
    · rw [div_le_iff₀ hqpos]
      have h1 := (abs_le.mp hαn).1
      nlinarith
    · rw [le_div_iff₀ hqpos]
      have h1 := (abs_le.mp hαn).2
      nlinarith
  have hfin : volume (⋃ v ∈ arcPairs P, Iv v) ≠ ⊤ := by
    refine ne_of_lt ?_
    calc volume (⋃ v ∈ arcPairs P, Iv v)
        ≤ ∑ v ∈ arcPairs P, volume (Iv v) := measure_biUnion_finset_le _ _
      _ < ⊤ := by
          refine ENNReal.sum_lt_top.mpr ?_
          intro v hv
          dsimp only [Iv]
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top
  have hvol1 : volume.real S ≤ ∑ v ∈ arcPairs P, volume.real (Iv v) := by
    refine (measureReal_mono hcover hfin).trans (measureReal_biUnion_finset_le _ _)
  have hvol : volume.real S ≤ 4 * P ^ 5 / Y := by
    have hRpos : 0 < P ^ 3 / Y := by positivity
    have hterm : ∀ v ∈ arcPairs P, volume.real (Iv v) ≤ 2 * (P ^ 3 / Y) := by
      intro v hv
      have hv1 : 1 ≤ v.1 := by
        have h := hv
        simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        exact h.1.1.1
      have hv1pos : (0 : ℝ) < v.1 := by exact_mod_cast hv1
      have hlo : (((v.2 : ℝ) - P ^ 3 / Y) / (v.1 : ℝ)) ≤
          (((v.2 : ℝ) + P ^ 3 / Y) / (v.1 : ℝ)) := by
        apply div_le_div_of_nonneg_right ?_ hv1pos.le
        linarith
      calc volume.real (Iv v)
          = (((v.2 : ℝ) + P ^ 3 / Y) / (v.1 : ℝ)) -
              (((v.2 : ℝ) - P ^ 3 / Y) / (v.1 : ℝ)) := by
            dsimp only [Iv]
            exact Real.volume_real_Icc_of_le hlo
        _ = 2 * (P ^ 3 / Y) / (v.1 : ℝ) := by
            field_simp [hv1pos.ne']
            ring
        _ ≤ 2 * (P ^ 3 / Y) := by
            apply div_le_self (by positivity)
            exact_mod_cast hv1
    calc volume.real S ≤ ∑ v ∈ arcPairs P, volume.real (Iv v) := hvol1
      _ ≤ ∑ _v ∈ arcPairs P, (2 * (P ^ 3 / Y)) := Finset.sum_le_sum hterm
      _ = ((arcPairs P).card : ℝ) * (2 * (P ^ 3 / Y)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * P ^ 2) * (2 * (P ^ 3 / Y)) := by
          apply mul_le_mul_of_nonneg_right (F10680_arcPairs_card_le_z8m3 P hP1)
          positivity
      _ = 4 * P ^ 5 / Y := by
          field_simp [hYpos.ne']
          ring
  have hSfin : volume S < ⊤ := by
    have hmono : volume S ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono Set.inter_subset_left
    exact lt_of_le_of_lt hmono measure_Ioc_lt_top
  have hnn : 0 ≤ ∫ α in S, f α := integral_nonneg (fun α => norm_nonneg _)
  have hint : ∫ α in S, f α ≤
      (4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
        (Real.log X) ^ (-A)) * volume.real S := by
    have h := norm_setIntegral_le_of_norm_le_const (f := f)
      (C := 4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
        (Real.log X) ^ (-A)) hSfin hpt
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at h
  have hCpt0 : 0 ≤ 4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
      (Real.log X) ^ (-A) := by
    have hLA : 0 ≤ (Real.log X) ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
    have := Real.pi_pos
    positivity
  have hP9 : P ^ 9 * (Real.log X) ^ (-A) ≤ P ^ (-(1 / 4 : ℝ)) := by
    have hstep1 : P ^ 9 = (Real.log X) ^ ((9 : ℝ) * B) := by
      dsimp [P]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      ring
    have hcomb : P ^ 9 * (Real.log X) ^ (-A) = (Real.log X) ^ (-B) := by
      rw [hstep1, show -A = -(10 * B) from rfl, ← Real.rpow_add hLpos]
      congr 1
      ring
    have hstep2 : (Real.log X) ^ (-B) = P ^ (-1 : ℝ) := by
      dsimp [P]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      ring
    rw [hcomb, hstep2]
    apply Real.rpow_le_rpow_of_exponent_le hP1
    norm_num
  change ∫ α in S, f α ≤ (16 * (1 + 2 * Real.pi) * C₂) * Real.sqrt Y *
    P ^ (-(1 / 4 : ℝ))
  calc ∫ α in S, f α
      ≤ (4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
          (Real.log X) ^ (-A)) * volume.real S := hint
    _ ≤ (4 * (1 + 2 * Real.pi) * P ^ 4 * C₂ * Y * Real.sqrt Y *
          (Real.log X) ^ (-A)) * (4 * P ^ 5 / Y) :=
        mul_le_mul_of_nonneg_left hvol hCpt0
    _ = (16 * (1 + 2 * Real.pi) * C₂) * Real.sqrt Y *
          (P ^ 9 * (Real.log X) ^ (-A)) := by
        field_simp [hYpos.ne']
        ring
    _ ≤ (16 * (1 + 2 * Real.pi) * C₂) * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
        have hcoef : 0 ≤ (16 * (1 + 2 * Real.pi) * C₂) * Real.sqrt Y := by
          have := Real.pi_pos
          positivity
        exact mul_le_mul_of_nonneg_left hP9 hcoef
    _ = (16 * (1 + 2 * Real.pi) * C₂) * Real.sqrt (windowY X ε) *
          (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
        dsimp [Y, P]

/-- Assembly declaration: leaf_termD_low_theta_F10680. The exact statement of the target
declaration leaf_termD_low_theta, proved from the LEAF declarations above with no sorry. -/
theorem leaf_termD_low_theta_F10680 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  have h₁ : ∃ C X₀ : ℝ, 0 < C ∧ ∀ X H : ℝ, X₀ ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
    -- Use the integral bound leaf directly
    exact LEAF_integral_bound B hB ε hε hε56 η hη
  obtain ⟨C, X₀, hC, h₂⟩ := h₁
  exact ⟨C, X₀, hC, h₂⟩

end LeanLab.KumchevLiu2007.Task768e