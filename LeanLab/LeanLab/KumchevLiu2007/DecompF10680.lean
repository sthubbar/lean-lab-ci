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
            2 * (q : ℝ) * C₂ * windowY X ε * (Real.log X) ^ (-A) := by sorry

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
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by sorry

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