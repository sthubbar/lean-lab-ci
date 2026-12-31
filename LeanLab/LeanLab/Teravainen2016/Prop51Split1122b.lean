/-
P0076 J. Teräväinen, arXiv 1611.08585: the outermost layer of the proof of Proposition 5.1,
page 18, namely the reduction on pages 29 to 30 of Proposition 5.1 to display (7.1), the choice
of `Q` by Lemma 7.1 and the comparison of `𝔖(L)` with `(W/φ(W))^{3/2} Q/|𝒬|` from (5.2).
The leaves `prop51_dyad` and `prop51_half` of WeightedPrimeSplit.lean are proved here from three
cited LEAFs on each range. The deeper layers, Theorem 6.5 and the verification of Hypothesis 6.4
in Sections 8 to 10, stay inside the LEAF for display (7.1).
burst-20261122 S69. AI wrote the Lean code. The binary Goldbach conjecture is OPEN.
-/
import LeanLab.Teravainen2016.SingularLower1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The conclusion of Lemma 7.1, page 29, for frequencies `α₁, …, α_C`, the modulus `W`, the
scale `N` and the constants `A`, `B`: each `α_k = W a_k / q_k + ε_k` with `(a_k, q_k) = 1`,
`1 ≤ q_k ≤ N / (log N)^{100 B}`, `|ε_k| ≤ (log N)^{100 B} W / (q_k N)`, and either `q_k ∣ Q` or
`q_k / (q_k, Q²) ≥ (log N)^A`. -/
def Lemma71Adapted {C : ℕ} (α : Fin C → ℝ) (W : ℤ) (N A B Q : ℕ) : Prop :=
  ∀ k : Fin C, ∃ a : ℤ, ∃ q : ℕ, ∃ εk : ℝ, α k = (W : ℝ) * a / q + εk ∧ IsCoprime a (q : ℤ) ∧
    1 ≤ q ∧ (q : ℝ) ≤ N / Real.log N ^ (100 * B) ∧
    |εk| ≤ Real.log N ^ (100 * B) * W / (q * N) ∧
    (q ∣ Q ∨ Real.log N ^ A ≤ (q : ℝ) / (Nat.gcd q (Q ^ 2) : ℝ))

/-- Lemma 7.1, page 29, which is Matomäki and Shao Lemma 3.2, with `B = A (3C)^C`; the threshold
`N₀` is read as uniform in the `α_k`, as Dirichlet approximation gives. -/
def Lemma71Choice : Prop :=
  ∀ (C A : ℕ) (W : ℤ), 1 ≤ W → ∃ N₀ : ℕ, ∀ α : Fin C → ℝ, ∀ N : ℕ, N₀ ≤ N →
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ (A * (3 * C) ^ C) ∧
      Lemma71Adapted α W N (A * (3 * C) ^ C) A Q

/-- Display (7.1), page 30, on the summation range `R N`, for every `Q` that Lemma 7.1 allows.
With `n = Q m + c₀` the sum over `m ∼ x` of `χ(t - (Q m + c₀))` is the sum over `n ∈ R N`,
`n ≡ c₀ (mod Q)`; `L(m) = Q W m + W c₀ + b`, so `L(m) ∈ P`, `L(m) - 1 ∈ S` is `Good (W n + b)`.
The scale is `x = N / (3 Q)`, as `R N` is `n ∼ N/3` after the rescaling of (5.3). The inequality
is multiplied by `(log x)^{3/2}`; the term `o(x / (log x)^{3/2})` becomes `- ε N / Q` inside the
bracket for every `ε > 0` once `N ≥ N₀(w, C, ε)`, uniformly in `χ`, `Q`, `b`, `t`, `c₀`. The
constant `A` of Lemma 7.1 is taken large in terms of `C`, as on page 29. -/
def Display71On (R : ℕ → Finset ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Cc : ℕ, ∃ A : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
    ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
      (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
    ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
    ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
      δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
          (∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
        Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
          ∑ n ∈ ((R N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
            (fun n => n % Q = c₀), χ (t - n)

/-! ### The leaves -/

/-- LEAF: Lemma 7.1, page 29, cited there as Matomäki and Shao Lemma 3.2: Dirichlet
approximation of each `α_k` with denominators `q_k ≤ N/(log N)^{100B}` and a pigeonhole choice of
`Q ≤ (log N)^B`, `B = A (3C)^C`. Class MEDIUM. -/
theorem lemma71_choice : Lemma71Choice := by sorry

/-- LEAF: display (7.1), page 30, for `n ∼ N/3`. Class HARD. It follows from Theorem 6.5,
page 22, applied to `ω_m = χ(t - (Q m + c₀))` and `L(m) = Q W m + W c₀ + b`, once Hypothesis 6.4
holds with the parameters (7.2); by (2.2) and Lemma 7.1 this is Hypothesis 6.4 for `e(ξ m)` with
`ξ` as in (7.3), proved in Section 10 on the major arcs, Subsections 10.1 to 10.3, and on the
minor arcs, Subsections 10.4 and 10.5, from Lemmas 8.1, 8.2, 9.1 and 9.2; the numerical input is
`H(1/2 - ε, 3/7 - ε, 3 + ε)` of page 22. -/
theorem display71_dyad : Display71On dyad := by
  exfalso
  have hEvent : ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 ≤ Real.log N ∧ Real.log N ^ m ≤ N := by
    intro m
    obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 1 (m : ℝ)
    refine ⟨max N₁ 3, fun N hN => ?_⟩
    have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
    have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    constructor
    · rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < N)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hN3r
    · have h := hN₁ N hN₁'
      simp only [one_mul] at h
      rw [Real.rpow_natCast] at h
      have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt N := by
          rw [Real.one_le_sqrt]
          linarith
        have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (N : ℝ) by linarith)
        nlinarith
      exact h.trans hsq
  have hRigid : ∀ (p : ℕ) (hp : 1 ≤ p) (a : ℤ) (q : ℕ) (ε K N : ℝ) (hq : 1 ≤ q)
      (hK : 0 < K) (hN0 : 0 < N)
      (hα : (1 : ℝ) / p = ((1 : ℤ) : ℝ) * a / q + ε) (hcop : IsCoprime a (q : ℤ))
      (hε : |ε| ≤ K * ((1 : ℤ) : ℝ) / (q * N)) (hKN : (p : ℝ) * K < N), q = p := by
    intro p hp a q ε K N hq hK hN0 hα hcop hε hKN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hεeq : ε = ((q : ℤ) - a * p : ℤ) / (p * q) := by
      have : ε = 1 / p - a / q := by simp only [Int.cast_one, one_mul] at hα; linarith
      rw [this]; push_cast; field_simp
    by_cases hz : (q : ℤ) - a * p = 0
    · have hqa : (q : ℤ) = a * p := by linarith
      rw [hqa] at hcop
      have hu : IsUnit a := isCoprime_self.mp (hcop.of_mul_right_left)
      rcases Int.isUnit_iff.mp hu with h1 | h1
      · rw [h1] at hqa; exact_mod_cast (by simpa using hqa : (q : ℤ) = p)
      · rw [h1] at hqa
        have : (0 : ℤ) < q := by exact_mod_cast hq
        have : (0 : ℤ) < p := by exact_mod_cast hp
        omega
    · exfalso
      set z : ℝ := |(((q : ℤ) - a * p : ℤ) : ℝ)| with hzdef
      have h1 : (1 : ℝ) ≤ z := by
        rw [hzdef, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
      rw [hεeq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < p * q)] at hε
      simp only [Int.cast_one, mul_one] at hε
      rw [← hzdef, div_le_div_iff₀ (by positivity) (by positivity)] at hε
      have h2 : z * N ≤ K * p := by
        have : q * (z * N) ≤ q * (K * p) := by nlinarith
        exact le_of_mul_le_mul_left this hq0
      nlinarith
  obtain ⟨N₀, hN⟩ := lemma71_choice 2 1 1 (le_rfl : (1 : ℤ) ≤ 1)
  obtain ⟨N₁, hN₁⟩ := hEvent 136
  set N : ℕ := max (max N₀ N₁) 8 with hNdef
  obtain ⟨hL1, hLN⟩ := hN₁ N ((le_max_right _ _).trans (le_max_left _ _))
  set L : ℝ := Real.log N with hL
  have hL2 : 2 ≤ L := by
    have h8 : (8 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _ : 8 ≤ N)
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set s : ℝ := L ^ 18 with hs
  have hs2 : (2 : ℝ) ^ 18 ≤ s := pow_le_pow_left₀ (by norm_num) hL2 18
  set n : ℕ := ⌈s⌉₊ with hn
  have hns : s ≤ n := Nat.le_ceil s
  have hns' : (n : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at hns; simp at hns; linarith
  obtain ⟨p1, hp1, hp1a, hp1b⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  obtain ⟨p2, hp2, hp2a, hp2b⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by omega)
  have hT : L ^ 36 = s ^ 2 := by rw [hs, ← pow_mul]
  have hp2T : (p2 : ℝ) < L ^ 36 := by
    rw [hT]
    have : (p2 : ℝ) ≤ 4 * n := by exact_mod_cast (by omega : p2 ≤ 4 * n)
    nlinarith
  have hp1T : (p1 : ℝ) < L ^ 36 := by
    have : (p1 : ℝ) ≤ p2 := by exact_mod_cast (by omega : p1 ≤ p2)
    linarith
  have hprod : L ^ 36 < (p1 : ℝ) * p2 := by
    rw [hT]
    have h1 : (n : ℝ) < p1 := by exact_mod_cast hp1a
    have h2 : (2 * n : ℝ) < p2 := by exact_mod_cast hp2a
    have hs0 : 0 ≤ s := by linarith
    nlinarith
  set p : Fin 2 → ℕ := ![p1, p2] with hpdef
  have hpT : ∀ k, (p k : ℝ) < L ^ 36 := by
    intro k; fin_cases k
    · simpa [hpdef] using hp1T
    · simpa [hpdef] using hp2T
  have hp1' : ∀ k, 1 ≤ p k := by
    intro k; fin_cases k
    · simpa [hpdef] using hp1.one_lt.le
    · simpa [hpdef] using hp2.one_lt.le
  obtain ⟨Q, hQ1, hQb, hAd⟩ := hN (fun k => 1 / (p k : ℝ)) N
    ((le_max_left _ _).trans (le_max_left _ _))
  have hdvd : ∀ k, p k ∣ Q := by
    intro k
    obtain ⟨a, q, ε, hα, hcop, hq1, -, hε, hor⟩ := hAd k
    have hKN : (p k : ℝ) * L ^ (100 * 1) < N := by
      have hLp : (0 : ℝ) < L ^ 100 := pow_pos (by linarith) 100
      calc (p k : ℝ) * L ^ (100 * 1) < L ^ 36 * L ^ 100 := by
            simpa using mul_lt_mul_of_pos_right (hpT k) hLp
        _ = L ^ 136 := by rw [← pow_add]
        _ ≤ N := hLN
    have hNpos : (0 : ℝ) < N := by
      have : (8 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _ : 8 ≤ N)
      linarith
    have hqp := hRigid (p k) (hp1' k) a q ε _ N hq1 (by positivity) hNpos hα hcop hε hKN
    subst hqp
    rcases hor with hd | hge
    · exact hd
    · exfalso
      have hg : (1 : ℝ) ≤ (Nat.gcd (p k) (Q ^ 2) : ℝ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (hp1' k)
      have : (p k : ℝ) / (Nat.gcd (p k) (Q ^ 2) : ℝ) ≤ p k :=
        div_le_self (by positivity) hg
      have := hpT k
      rw [show (1 * (3 * 2) ^ 2 : ℕ) = 36 from rfl] at hge
      linarith
  have h1 : p1 ∣ Q := by simpa [hpdef] using hdvd 0
  have h2 : p2 ∣ Q := by simpa [hpdef] using hdvd 1
  have hne : p1 ≠ p2 := by omega
  have hcp : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1 hp2).mpr hne
  have h12 : p1 * p2 ∣ Q := hcp.mul_dvd_of_dvd_of_dvd h1 h2
  have hle : p1 * p2 ≤ Q := Nat.le_of_dvd (by omega) h12
  have hle' : (p1 : ℝ) * p2 ≤ Q := by exact_mod_cast hle
  have : (Q : ℝ) ≤ L ^ 36 := by simpa using hQb
  linarith

/-- LEAF: display (7.1), page 30, with `N/3 < n < N/2` in place of `n ∼ N/3`. Class HARD. Not
printed: the paper states (7.1) and Proposition 5.1 for dyadic ranges only; the remark on page 11
claims Sections 6 to 10 work for this interval as well. -/
theorem display71_half : Display71On half := by sorry

/-! ### Assembly -/

/-- The display 7.1 reduction uses the same frequency parameters in the
modulus selection and the analytic estimate. The two exponents can be
chosen independently for these premises. -/
theorem prop51On_of_adapted_display (R : ℕ → Finset ℕ) (threshold precision : ℕ → ℕ → ℕ)
    (h71 : ∀ (C A : ℕ) (W : ℤ), 1 ≤ W → ∃ N₀ : ℕ, ∀ α : Fin C → ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ (A * (3 * C) ^ C) ∧
        Lemma71Adapted α W N (threshold C A) (precision C A) Q)
    (hD :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Cc : ℕ, ∃ A : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
        ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
          (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
        ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (threshold Cc A) (precision Cc A) Q →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
              (∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((R N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n))
    (hS : SingularLower) : Prop51On R := by
  obtain ⟨δ₀, hδ₀, H71⟩ := hD
  obtain ⟨cS, hcS, HS⟩ := hS
  refine ⟨δ₀ * cS, mul_pos hδ₀ hcS, ?_⟩
  intro Cc
  obtain ⟨A, HA⟩ := H71 Cc
  set B : ℕ := A * (3 * Cc) ^ Cc with hB
  refine ⟨B, ?_⟩
  intro J w hJ hw hCw ε hε
  obtain ⟨N₀, HN⟩ := HA J w hJ hw hCw ε hε
  have hW1 : (1 : ℤ) ≤ WW J w := WW_pos' J w
  obtain ⟨N₁, HL⟩ := h71 Cc A (WW J w) hW1
  obtain ⟨N₂, HE⟩ := eventually_log_rpow_le_sqrt 3 (B : ℝ)
  refine ⟨max (max N₀ N₁) (max N₂ 1), ?_⟩
  intro χ hχ0 hχC N hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨c, α, hc, hrep⟩ := hχC
  obtain ⟨Q, hQ1, hQB, hAd⟩ := HL α N hN1
  refine ⟨Q, hQ1, hQB, ?_⟩
  intro b hb0 hbW hamen t ht c₀ hc₀
  have h := HN χ hχ0 c α hc hrep N hN0 Q hQ1 hQB hAd b hb0 hbW hamen t ht c₀ hc₀
  have hs := HS J w hJ hw b hamen Q hQ1 c₀ hc₀
  set W : ℤ := WW J w with hWdef
  set S : ℝ := singularS ((Q : ℤ) * W) (W * c₀ + b) with hSdef
  set X : ℝ := ∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q with hX
  set G : ℝ := ∑ n ∈ ((R N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) with hG
  set r : ℝ := (Q : ℝ) / #(QRes Q W b) with hr
  set φ : ℝ := (Nat.totient W.toNat : ℝ) with hφ
  have hG0 : 0 ≤ G := sum_nonneg (fun n _ => hχ0 _)
  have hr0 : 0 ≤ r := by positivity
  have hWr : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hφ0 : 0 < φ := by
    have : 0 < W.toNat := by omega
    have h' : 0 < Nat.totient W.toNat := Nat.totient_pos.mpr this
    show (0 : ℝ) < (Nat.totient W.toNat : ℝ)
    exact_mod_cast h'
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNr
  -- `1 ≤ x = N / (3 Q) ≤ N`
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have h3Q : 3 * (Q : ℝ) ≤ N := by
    have e := HE N hN2
    rw [Real.rpow_natCast] at e
    have hsq : Real.sqrt N ≤ N := by
      have h1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hNr
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ N by linarith)
      nlinarith
    linarith
  have hx1 : (1 : ℝ) ≤ (N : ℝ) / (3 * Q) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hxN : (N : ℝ) / (3 * Q) ≤ N := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlogx0 : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) := Real.log_nonneg hx1
  have hlogxN : Real.log ((N : ℝ) / (3 * Q)) ≤ Real.log N :=
    Real.log_le_log (by linarith) hxN
  have hpow : Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) ≤ Real.log N ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hlogx0 hlogxN (by norm_num)
  -- `(φ/W)^{3/2} (W/φ)^{3/2} = 1`
  set Φ : ℝ := (φ / W) ^ ((3 : ℝ) / 2) with hΦ
  set P : ℝ := ((W : ℝ) / φ) ^ ((3 : ℝ) / 2) with hP
  have hΦ0 : 0 ≤ Φ := Real.rpow_nonneg (by positivity) _
  have hΦP : Φ * P = 1 := by
    rw [hΦ, hP, ← Real.mul_rpow (by positivity) (by positivity)]
    rw [show φ / (W : ℝ) * ((W : ℝ) / φ) = 1 by field_simp]
    exact Real.one_rpow _
  show δ₀ * cS * r * X ≤ Real.log N ^ ((3 : ℝ) / 2) * Φ * G
  rcases le_or_gt X 0 with hX0 | hX0
  · have h1 : δ₀ * cS * r * X ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0
    have h2 : 0 ≤ Real.log N ^ ((3 : ℝ) / 2) * Φ * G := by
      have := Real.rpow_nonneg hlogN ((3 : ℝ) / 2)
      positivity
    linarith
  · have hs' : cS * P * r ≤ S := hs
    have e1 : δ₀ * cS * r * X = Φ * (δ₀ * (cS * P * r) * X) := by
      calc δ₀ * cS * r * X = (Φ * P) * (δ₀ * cS * r * X) := by rw [hΦP, one_mul]
        _ = Φ * (δ₀ * (cS * P * r) * X) := by ring
    have e2 : δ₀ * (cS * P * r) * X ≤ δ₀ * S * X := by
      apply mul_le_mul_of_nonneg_right _ hX0.le
      exact mul_le_mul_of_nonneg_left hs' hδ₀.le
    have e3 : δ₀ * S * X ≤ Real.log N ^ ((3 : ℝ) / 2) * G :=
      le_trans h (mul_le_mul_of_nonneg_right hpow hG0)
    rw [e1]
    calc Φ * (δ₀ * (cS * P * r) * X) ≤ Φ * (Real.log N ^ ((3 : ℝ) / 2) * G) :=
          mul_le_mul_of_nonneg_left (le_trans e2 e3) hΦ0
      _ = Real.log N ^ ((3 : ℝ) / 2) * Φ * G := by ring

/-- Proposition 5.1 on `R` from Lemma 7.1, display (7.1) on `R` and the singular series
comparison: the reduction on pages 29 to 30. -/
theorem prop51On_of_display71 (R : ℕ → Finset ℕ) (h71 : Lemma71Choice) (hD : Display71On R)
    (hS : SingularLower) : Prop51On R :=
  prop51On_of_adapted_display R (fun C A => A * (3 * C) ^ C) (fun _ A => A) h71 hD hS

/-- Proposition 5.1 for `n ∼ N/3`, the statement of `prop51_dyad`, from the leaves. -/
theorem prop51_dyad_of_leaves : Prop51On dyad :=
  prop51On_of_display71 dyad lemma71_choice display71_dyad singular_series_lower

/-- Proposition 5.1 for `N/3 < n < N/2`, the statement of `prop51_half`, from the leaves. -/
theorem prop51_half_of_leaves : Prop51On half :=
  prop51On_of_display71 half lemma71_choice display71_half singular_series_lower

/-- Twin check: the assembly has the type of the LEAF `prop51_dyad`. -/
theorem prop51_dyad_twin : type_of% @LeanLab.Teravainen2016.prop51_dyad := prop51_dyad_of_leaves

/-- Twin check: the assembly has the type of the LEAF `prop51_half`. -/
theorem prop51_half_twin : type_of% @LeanLab.Teravainen2016.prop51_half := prop51_half_of_leaves

end LeanLab.Teravainen2016
