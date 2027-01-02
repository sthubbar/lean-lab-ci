import LeanLab.MissingDigit.Burst4Split

/-!
# Self-contained proof of `main_term_bound` for AGY task394

AI wrote this Lean code. Binary Goldbach is OPEN.
This file contains helper lemmas (all ending in `_t394`) proving `Burst8P2.main_term_bound`
from scratch without external citations:
1. Exact simplification of `mainK ε X H n` to `∑_{m ≤ ⌊R4^6⌋, m ∣ n} I_m(n)`.
2. Integration-by-parts bound `|I_m(n)| ≤ C_ε * dk 3 m`.
3. Divisor bounds `dk 3 (a * b) ≤ dk 3 a * dk 3 b`, `∑ dk 3 m / m ≤ (1 + log M)^3`,
   and `dk 3 q ≤ C_d * q^(1/4)`.
4. Orthogonality mod `m`, dyadic Gallagher-Sobolev, and base-`g` `L¹` bounds for `E_L` and `E_L'`.
-/

namespace LeanLab.MissingDigit.MainTermHelpers_t394

open Finset Real MeasureTheory Filter
open LeanLab.MissingDigit LeanLab.MissingDigit.Burst4Split

attribute [local instance] Classical.propDecidable

/-! ### Step 1: Exact algebraic simplification of the `mainK` sum -/

theorem norm_eC_t394 (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : 2 * (π : ℂ) * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem eC_nat_mul_t394 (d : ℕ) (θ : ℝ) : eC (d * θ) = eC θ ^ d := by
  induction d with
  | zero => simp [eC]
  | succ d ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring

theorem eC_eq_one_iff_t394 (x : ℝ) : eC x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (x : ℂ) = n := by
      apply mul_left_cancel₀ h2
      rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem sum_b_eC_t394 {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) (m : ℕ) :
    ∑ b ∈ range q, eC ((a : ℝ) * m * b / q) = if q ∣ m then (q : ℂ) else 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : ∀ b : ℕ, eC ((a : ℝ) * m * b / q) = eC ((a : ℝ) * m / q) ^ b := by
    intro b; rw [← eC_nat_mul_t394]; congr 1; field_simp
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have : eC ((a : ℝ) * ((q * t : ℕ) : ℝ) / q) = 1 := by
      rw [eC_eq_one_iff_t394]; refine ⟨a * t, ?_⟩; push_cast; field_simp
    rw [this]; simp
  · have hz : eC ((a : ℝ) * m / q) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (eC_eq_one_iff_t394 _).1 h
      have h1 : ((a * m : ℕ) : ℤ) = q * n := by
        have : (a : ℝ) * m = q * n := by
          field_simp at hn; linarith
        exact_mod_cast this
      have h2 : (q : ℤ) ∣ ((a * m : ℕ) : ℤ) := ⟨n, h1⟩
      have h3 : q ∣ a * m := by exact_mod_cast h2
      exact hdvd ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h3)
    rw [geom_sum_eq hz]
    have : eC ((a : ℝ) * m / q) ^ q = 1 := by
      rw [← eC_nat_mul_t394, eC_eq_one_iff_t394]; refine ⟨a * m, ?_⟩; push_cast; field_simp
    simp [this]

/-- Orthogonality of `e(-rn/m)` over `r ∈ Icc 1 m`: equals `m` if `m ∣ n`, else `0`. -/
theorem sum_Icc_eC_neg_t394 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ r ∈ Icc 1 m, eC (-((r : ℝ) * n / m)) = if m ∣ n then (m : ℂ) else 0 := by
  have hshift : ∑ r ∈ Icc 1 m, eC (-((r : ℝ) * n / m)) =
      ∑ r ∈ range m, eC (-((r : ℝ) * n / m)) := by
    have h1 : Icc 1 m = insert m (Ico 1 m) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have h2 : range m = insert 0 (Ico 1 m) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hm_not : m ∉ Ico 1 m := by simp
    have h0_not : 0 ∉ Ico 1 m := by simp
    rw [h1, h2, sum_insert hm_not, sum_insert h0_not]
    congr 1
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmeq : -((m : ℝ) * n / m) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; field_simp
    rw [hmeq, eC_int]
    simp [eC]
  rw [hshift]
  have hpow : ∀ r : ℕ, eC (-((r : ℝ) * n / m)) = eC (-((n : ℝ) / m)) ^ r := by
    intro r; rw [← eC_nat_mul_t394]; congr 1; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have : eC (-(((m * t : ℕ) : ℝ) / m)) = 1 := by
      rw [eC_eq_one_iff_t394]; refine ⟨-(t : ℤ), ?_⟩; push_cast; field_simp
    rw [this]; simp
  · have hz : eC (-((n : ℝ) / m)) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (eC_eq_one_iff_t394 _).1 h
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have h1 : (n : ℤ) = m * (-k) := by
        have : (n : ℝ) = m * (-k : ℤ) := by
          push_cast; field_simp at hk; linarith
        exact_mod_cast this
      have h2 : (m : ℤ) ∣ (n : ℤ) := ⟨-k, h1⟩
      exact hdvd (by exact_mod_cast h2)
    rw [geom_sum_eq hz]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have : eC (-((n : ℝ) / m)) ^ m = 1 := by
      rw [← eC_nat_mul_t394, eC_eq_one_iff_t394]; refine ⟨-(n : ℤ), ?_⟩; push_cast; field_simp
    simp [this]

/-- Bijection between `{(q, a) : q ∣ m, 1 ≤ a ≤ q, (a, q) = 1}` and `Icc 1 m`:
`∑_{q ∣ m} ∑*_{a (q)} e(-an/q) = ∑_{r=1}^m e(-rn/m) = m · 1_{m ∣ n}`. -/
theorem sum_divisors_ramanujan_t394 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ q ∈ m.divisors, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      eC (-((a : ℝ) * n / q)) = if m ∣ n then (m : ℂ) else 0 := by
  rw [← sum_Icc_eC_neg_t394 hm n]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : ℕ, ℕ) _ => p.2 * (m / p.1))
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun r hr => ?_)
    (fun p hp => ?_)
  · simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc] at hp ⊢
    obtain ⟨⟨hqm, hm0⟩, ⟨ha1, haq⟩, _⟩ := hp
    have hqpos : 0 < p.1 := Nat.pos_of_dvd_of_pos hqm (by omega)
    have hmqpos : 0 < m / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hqpos
    constructor
    · exact Nat.mul_pos (by omega) hmqpos
    · calc p.2 * (m / p.1) ≤ p.1 * (m / p.1) := Nat.mul_le_mul_right _ haq
        _ = m := Nat.mul_div_cancel' hqm
  · simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc] at hp₁ hp₂
    obtain ⟨⟨hq1, _⟩, ⟨ha1, haq1⟩, hcop1⟩ := hp₁
    obtain ⟨⟨hq2, _⟩, ⟨ha2, haq2⟩, hcop2⟩ := hp₂
    have hq1p : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hq1 (by omega)
    have hq2p : 0 < p₂.1 := Nat.pos_of_dvd_of_pos hq2 (by omega)
    have hg1 : Nat.gcd (p₁.2 * (m / p₁.1)) m = m / p₁.1 := by
      have hm1 : p₁.1 * (m / p₁.1) = m := Nat.mul_div_cancel' hq1
      calc Nat.gcd (p₁.2 * (m / p₁.1)) m
          = Nat.gcd (p₁.2 * (m / p₁.1)) (p₁.1 * (m / p₁.1)) := by rw [hm1]
        _ = Nat.gcd p₁.2 p₁.1 * (m / p₁.1) := Nat.gcd_mul_right _ _ _
        _ = m / p₁.1 := by rw [hcop1.gcd_eq_one, one_mul]
    have hg2 : Nat.gcd (p₂.2 * (m / p₂.1)) m = m / p₂.1 := by
      have hm2 : p₂.1 * (m / p₂.1) = m := Nat.mul_div_cancel' hq2
      calc Nat.gcd (p₂.2 * (m / p₂.1)) m
          = Nat.gcd (p₂.2 * (m / p₂.1)) (p₂.1 * (m / p₂.1)) := by rw [hm2]
        _ = Nat.gcd p₂.2 p₂.1 * (m / p₂.1) := Nat.gcd_mul_right _ _ _
        _ = m / p₂.1 := by rw [hcop2.gcd_eq_one, one_mul]
    have hd_eq : m / p₁.1 = m / p₂.1 := by rw [← hg1, ← hg2, heq]
    have hq_eq : p₁.1 = p₂.1 := by
      have hm1 : p₁.1 * (m / p₁.1) = m := Nat.mul_div_cancel' hq1
      have hm2 : p₂.1 * (m / p₂.1) = m := Nat.mul_div_cancel' hq2
      have hmqp : 0 < m / p₁.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hq1) hq1p
      rw [← hd_eq] at hm2
      exact Nat.eq_of_mul_eq_mul_right hmqp (hm1.trans hm2.symm)
    have ha_eq : p₁.2 = p₂.2 := by
      have hmqp : 0 < m / p₁.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hq1) hq1p
      rw [← hd_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right hmqp heq
    cases p₁; cases p₂; simp only at hq_eq ha_eq; subst hq_eq; subst ha_eq; rfl
  · simp only [mem_Icc] at hr
    set d := Nat.gcd r m
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
    have hdm : d ∣ m := Nat.gcd_dvd_right r m
    have hdr : d ∣ r := Nat.gcd_dvd_left r m
    set q := m / d
    set a := r / d
    refine ⟨⟨q, a⟩, ?_, ?_⟩
    · simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc]
      have hqm : q ∣ m := Nat.div_dvd_of_dvd hdm
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos
      have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) hdr) hd_pos
      have haq : a ≤ q := Nat.div_le_div_right hr.2
      have hcop : Nat.Coprime a q := Nat.coprime_div_gcd_div_gcd hd_pos
      exact ⟨⟨hqm, by omega⟩, ⟨ha_pos, haq⟩, hcop⟩
    · have hmq : m / q = d :=
        Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos)
          (Nat.mul_div_cancel' hdm).symm
      rw [hmq]
      exact Nat.div_mul_cancel hdr
  · simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc] at hp
    obtain ⟨⟨hqm, _⟩, _, _⟩ := hp
    have hqR : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hqm (by omega)).ne'
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hcast : ((p.2 * (m / p.1) : ℕ) : ℝ) / m = (p.2 : ℝ) / p.1 := by
      have hm_eq : (p.1 : ℝ) * ((m / p.1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hqm
      push_cast
      rw [div_eq_div_iff hmR hqR]
      linear_combination (p.2 : ℝ) * hm_eq
    congr 1
    have : -(((p.2 * (m / p.1) : ℕ) : ℝ) * (n : ℝ) / (m : ℝ)) =
        -((((p.2 * (m / p.1) : ℕ) : ℝ) / (m : ℝ)) * (n : ℝ)) := by ring
    rw [this, hcast]
    ring

/-- Exact simplification of `mainK`: when `⌊R4 ε X ^ 6⌋₊ ≤ ⌊Qpar ε X⌋₊`, the quadruple sum
collapses to a single sum over `m ≤ ⌊R4 ε X ^ 6⌋₊` with `m ∣ n`. -/
theorem mainK_eq_sum_dvd_t394 {ε : ℝ} {X : ℕ} {H : ℝ} {n : ℕ}
    (hMQ : ⌊R4 ε X ^ 6⌋₊ ≤ ⌊Qpar ε X⌋₊) :
    (∑ q ∈ Icc 1 ⌊Qpar ε X⌋₊, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∑ m ∈ Icc 1 ⌊R4 ε X ^ 6⌋₊, ∑ b ∈ range q,
        (1 / ((m : ℂ) * q)) * eC ((a : ℝ) * ((m : ℝ) * b - n) / q) *
          (((∫ u in (X : ℝ)..(X + H), Pm (R4 ε X) m (Real.log u) *
              Real.sin (2 * π * betaDelta ε X H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)) =
    ∑ m ∈ (Icc 1 ⌊R4 ε X ^ 6⌋₊).filter (fun m => m ∣ n),
      (((∫ u in (X : ℝ)..(X + H), Pm (R4 ε X) m (Real.log u) *
          Real.sin (2 * π * betaDelta ε X H * (u - n)) / (π * (u - n))) : ℝ) : ℂ) := by
  set M := ⌊R4 ε X ^ 6⌋₊
  set Q := ⌊Qpar ε X⌋₊
  set I : ℕ → ℂ := fun m =>
    (((∫ u in (X : ℝ)..(X + H), Pm (R4 ε X) m (Real.log u) *
        Real.sin (2 * π * betaDelta ε X H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)
  -- First evaluate the inner sum over `b`
  have hb_eval : ∀ q ∈ Icc 1 Q, ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∀ m ∈ Icc 1 M,
      ∑ b ∈ range q, (1 / ((m : ℂ) * q)) * eC ((a : ℝ) * ((m : ℝ) * b - n) / q) * I m =
      (if q ∣ m then (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0) := by
    intro q hq a ha m hm
    have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hcop : Nat.Coprime a q := (mem_filter.1 ha).2
    have hsplit : ∀ b : ℕ,
        (1 / ((m : ℂ) * q)) * eC ((a : ℝ) * ((m : ℝ) * b - n) / q) * I m =
        ((1 / ((m : ℂ) * q)) * eC (-((a : ℝ) * n / q)) * I m) * eC ((a : ℝ) * m * b / q) := by
      intro b
      have harg : (a : ℝ) * ((m : ℝ) * b - n) / q =
          -((a : ℝ) * n / q) + (a : ℝ) * m * b / q := by ring
      rw [harg, eC_add]; ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, sum_b_eC_t394 hq1 hcop m]
    split_ifs with hdvd
    · field_simp
    · simp
  trans ∑ q ∈ Icc 1 Q, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∑ m ∈ Icc 1 M, if q ∣ m then (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0
  · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun m hm => hb_eval q hq a ha m hm
  -- Swap `m` to the outside
  trans ∑ m ∈ Icc 1 M, ∑ q ∈ Icc 1 Q, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      if q ∣ m then (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
  have hmM : m ≤ M := (mem_Icc.1 hm).2
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hq_filt : ∑ q ∈ Icc 1 Q, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      (if q ∣ m then (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0) =
      ∑ q ∈ m.divisors, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m := by
    have h1 : ∀ q ∈ Icc 1 Q,
        (∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          if q ∣ m then (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0) =
        if q ∣ m then ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m else 0 := by
      intro q _; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    congr 1
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hqm⟩; exact ⟨hqm, by omega⟩
    · rintro ⟨hqm, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hqm (by omega), le_trans (Nat.le_of_dvd (by omega) hqm) (le_trans hmM hMQ)⟩, hqm⟩
  rw [hq_filt]
  have hpull : ∑ q ∈ m.divisors, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      (1 / (m : ℂ)) * eC (-((a : ℝ) * n / q)) * I m =
      ((1 / (m : ℂ)) * I m) *
        ∑ q ∈ m.divisors, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          eC (-((a : ℝ) * n / q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hpull, sum_divisors_ramanujan_t394 hm1 n]
  split_ifs
  · rw [mul_comm (1 / (m : ℂ)), mul_assoc, one_div_mul_cancel hmC, mul_one]
  · simp

/-! ### Step 2: Sharp `Pm` bound by `dk 3 m` and integration-by-parts bound on `I_m(n)` -/

theorem card_triples_le_dk3_t394 (N m : ℕ) :
    ((Fintype.piFinset fun _ : Fin 3 => Icc 1 N).filter (fun v => v 0 * v 1 * v 2 = m)).card ≤
      dk 3 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · suffices h : ((Fintype.piFinset fun _ : Fin 3 => Icc 1 N).filter
        (fun v => v 0 * v 1 * v 2 = 0)) = ∅ by rw [h]; simp
    ext v
    simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, notMem_empty, iff_false, not_and]
    intro hv hprod
    have h0 : 0 < v 0 := (hv 0).1
    have h1 : 0 < v 1 := (hv 1).1
    have h2 : 0 < v 2 := (hv 2).1
    have : 0 < v 0 * v 1 * v 2 := Nat.mul_pos (Nat.mul_pos h0 h1) h2
    omega
  -- Map `v` into `Σ d ∈ m.divisors, (m / d).divisors` via `v ↦ ⟨v 0, v 1⟩`
  have hdk3 : dk 3 m = ∑ d ∈ m.divisors, (m / d).divisors.card := by
    simp only [dk]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_mem_divisors hd)
    have hdk1 : ∀ x ∈ (m / d).divisors,
        (∑ y ∈ ((m / d) / x).divisors, if ((m / d) / x) / y = 1 then 1 else 0) = 1 := by
      intro x hx
      have hx_dvd : x ∣ m / d := Nat.dvd_of_mem_divisors hx
      have hpos : 0 < (m / d) / x := Nat.div_pos (Nat.le_of_dvd hmd_pos hx_dvd) (Nat.pos_of_mem_divisors hx)
      rw [Finset.sum_eq_single ((m / d) / x)]
      · rw [Nat.div_self hpos]; rfl
      · intro y hy hne
        have hy_dvd : y ∣ (m / d) / x := Nat.dvd_of_mem_divisors hy
        have hyle : y ≤ (m / d) / x := Nat.le_of_dvd hpos hy_dvd
        have hylt : y < (m / d) / x := lt_of_le_of_ne hyle hne
        have hge2 : 2 ≤ ((m / d) / x) / y := by
          obtain ⟨k, hk⟩ := hy_dvd
          have hypos : 0 < y := Nat.pos_of_mem_divisors hy
          rw [hk, Nat.mul_div_cancel_left k hypos]
          by_contra hk2
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> omega
        simp only [show ((m / d) / x) / y ≠ 1 by omega, ↓reduceIte]
      · intro hnot
        exact absurd (Nat.mem_divisors.2 ⟨dvd_refl _, hpos.ne'⟩) hnot
    rw [Finset.sum_congr rfl hdk1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hdk3, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun v => ⟨v 0, v 1⟩) (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ heq => ?_)
  · simp only [Finset.mem_coe, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_sigma, Nat.mem_divisors] at hv ⊢
    obtain ⟨hmem, hprod⟩ := hv
    have hd0 : v 0 ∣ m := ⟨v 1 * v 2, by linarith [hprod]⟩
    have hq0 : m / v 0 = v 1 * v 2 := by
      have h0p : 0 < v 0 := (hmem 0).1
      rw [← hprod, mul_assoc, Nat.mul_div_cancel_left _ h0p]
    have hd1 : v 1 ∣ m / v 0 := ⟨v 2, hq0⟩
    have hmd0 : m / v 0 ≠ 0 := by rw [hq0]; exact (Nat.mul_pos (hmem 1).1 (hmem 2).1).ne'
    exact ⟨⟨hd0, hm.ne'⟩, ⟨hd1, hmd0⟩⟩
  · simp only [Finset.mem_coe, mem_filter, Fintype.mem_piFinset, mem_Icc, Sigma.mk.inj_iff, heq_eq_eq] at hv₁ hv₂ heq
    obtain ⟨h0, h1⟩ := heq
    have h2 : v₁ 2 = v₂ 2 := by
      have hp : 0 < v₁ 0 * v₁ 1 := Nat.mul_pos (hv₁.1 0).1 (hv₁.1 1).1
      have : v₁ 0 * v₁ 1 * v₁ 2 = v₁ 0 * v₁ 1 * v₂ 2 := by rw [hv₁.2, ← hv₂.2, h0, h1]
      exact Nat.eq_of_mul_eq_mul_left hp this
    funext i; fin_cases i <;> assumption

/-- Sharp `Pm` and `Pmd` bounds with `dk 3 m` instead of `R⁶`. -/
theorem Pm_bounds_dk3_t394 {R : ℝ} (hR : 3 ≤ R) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : |t| ≤ T)
    (m : ℕ) :
    |Pm R m t| ≤ 15 * (dk 3 m : ℝ) * ((T + 10 * Real.log R) / Real.log R) ^ 3 ∧
      |∑ j ∈ range 4, (Nat.choose 4 j : ℝ) *
        ∑ v ∈ (Fintype.piFinset fun _ : Fin 3 => Icc 1 ⌊R ^ 2⌋₊).filter
          (fun v => v 0 * v 1 * v 2 = m ∧ (∀ i : Fin 3, i.val < j → (v i : ℝ) ≤ R) ∧
            (∀ i : Fin 3, j ≤ i.val → R < (v i : ℝ) ∧ (v i : ℝ) ≤ R ^ 2)),
          ((3 - j : ℕ) : ℝ) * (t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) *
            R ^ (4 - j))) ^ (3 - j - 1) /
          ((Nat.factorial (3 - j) : ℝ) * Real.log R ^ (3 - j))| ≤
        45 * (dk 3 m : ℝ) * ((T + 10 * Real.log R) / Real.log R) ^ 3 := by
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hℓ : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) hR
  set ℓ := Real.log R
  set K := (T + 10 * ℓ) / ℓ with hK
  have hℓp : 0 < ℓ := by linarith
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hℓp]; linarith
  set V : ℕ → Finset (Fin 3 → ℕ) := fun j =>
    (Fintype.piFinset fun _ : Fin 3 => Icc 1 ⌊R ^ 2⌋₊).filter
      (fun v => v 0 * v 1 * v 2 = m ∧ (∀ i : Fin 3, i.val < j → (v i : ℝ) ≤ R) ∧
        (∀ i : Fin 3, j ≤ i.val → R < (v i : ℝ) ∧ (v i : ℝ) ≤ R ^ 2))
  have hVcard : ∀ j, ((V j).card : ℝ) ≤ (dk 3 m : ℝ) := by
    intro j
    have hsub : V j ⊆ (Fintype.piFinset fun _ : Fin 3 => Icc 1 ⌊R ^ 2⌋₊).filter
        (fun v => v 0 * v 1 * v 2 = m) := by
      intro v hv; simp only [V, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (card_triples_le_dk3_t394 ⌊R ^ 2⌋₊ m)
  have hLsh : ∀ j < 4, ∀ v ∈ V j,
      0 ≤ Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j)) ∧
      Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j)) ≤ 10 * ℓ := by
    intro j hj v hv
    have hvi : ∀ i, 1 ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ R ^ 2 := by
      intro i
      simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc] at hv
      have h := hv.1 i
      exact ⟨by exact_mod_cast h.1, le_trans (by exact_mod_cast h.2) (Nat.floor_le (by positivity))⟩
    set P := ∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)
    have hP1 : 1 ≤ P := Finset.one_le_prod₀ (fun i _ => (hvi i).1)
    have hP2 : P ≤ (R ^ 2) ^ 3 := by
      calc P ≤ ∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), R ^ 2 :=
            Finset.prod_le_prod₀ (fun i _ => by linarith [(hvi i).1]) (fun i _ => (hvi i).2)
        _ = (R ^ 2) ^ ((univ : Finset (Fin 3)).filter (fun i => i.val < j)).card := by rw [Finset.prod_const]
        _ ≤ (R ^ 2) ^ 3 := pow_le_pow_right₀ (by nlinarith) (le_trans (Finset.card_filter_le _ _) (by simp))
    have hR4 : 1 ≤ R ^ (4 - j) := one_le_pow₀ hR1
    have hR4' : R ^ (4 - j) ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by omega)
    constructor
    · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hP1 hR4)
    · have : P * R ^ (4 - j) ≤ R ^ 10 := by
        calc P * R ^ (4 - j) ≤ (R ^ 2) ^ 3 * R ^ 4 := mul_le_mul hP2 hR4' (by positivity) (by positivity)
          _ = R ^ 10 := by ring
      calc Real.log (P * R ^ (4 - j)) ≤ Real.log (R ^ 10) := Real.log_le_log (by positivity) this
        _ = 10 * ℓ := by rw [Real.log_pow]; push_cast; rfl
  have hdiff : ∀ j < 4, ∀ v ∈ V j,
      |t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j))| ≤ K * ℓ := by
    intro j hj v hv
    obtain ⟨h0, h1⟩ := hLsh j hj v hv
    rw [hK, div_mul_cancel₀ _ hℓp.ne']
    rw [abs_le] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  have hpow : ∀ p : ℕ, p ≤ 3 → ∀ x : ℝ, |x| ≤ K * ℓ →
      |x ^ p / ((Nat.factorial p : ℝ) * ℓ ^ p)| ≤ K ^ 3 := by
    intro p hp x hx
    have hfac : (1 : ℝ) ≤ Nat.factorial p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero p)
    have hd : 0 < (Nat.factorial p : ℝ) * ℓ ^ p := mul_pos (by linarith) (pow_pos hℓp p)
    rw [abs_div, abs_of_pos hd, abs_pow, div_le_iff₀ hd]
    calc |x| ^ p ≤ (K * ℓ) ^ p := pow_le_pow_left₀ (abs_nonneg _) hx p
      _ = K ^ p * ℓ ^ p := by ring
      _ ≤ K ^ 3 * ℓ ^ p := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hp) (by positivity)
      _ ≤ K ^ 3 * ((Nat.factorial p : ℝ) * ℓ ^ p) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith [pow_pos hℓp p]
  have hsum_choose : ∑ j ∈ range 4, (Nat.choose 4 j : ℝ) = 15 := by
    simp [Finset.sum_range_succ, Nat.choose]; norm_num
  have hdouble : ∀ (B : ℝ) (f : ℕ → (Fin 3 → ℕ) → ℝ), 0 ≤ B →
      (∀ j < 4, ∀ v ∈ V j, |f j v| ≤ B) →
      |∑ j ∈ range 4, (Nat.choose 4 j : ℝ) * ∑ v ∈ V j, f j v| ≤ 15 * (dk 3 m : ℝ) * B := by
    intro B f hB hf
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h : ∀ j ∈ range 4, |(Nat.choose 4 j : ℝ) * ∑ v ∈ V j, f j v| ≤
        (Nat.choose 4 j : ℝ) * ((dk 3 m : ℝ) * B) := by
      intro j hj
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun v hv => hf j (Finset.mem_range.1 hj) v hv) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hVcard j) hB
    refine le_trans (Finset.sum_le_sum h) ?_
    rw [← Finset.sum_mul, hsum_choose]; ring_nf; rfl
  constructor
  · unfold Pm
    exact hdouble (K ^ 3) _ (by positivity) fun j hj v hv => hpow (3 - j) (by omega) _ (hdiff j hj v hv)
  · have h3 := hdouble (3 * K ^ 3)
      (fun j v => ((3 - j : ℕ) : ℝ) * (t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) *
        R ^ (4 - j))) ^ (3 - j - 1) / ((Nat.factorial (3 - j) : ℝ) * ℓ ^ (3 - j)))
      (by positivity) fun j hj v hv => by
      have hx := hdiff j hj v hv
      rcases Nat.lt_or_ge j 3 with hj3 | hj3
      · obtain ⟨p, hp⟩ : ∃ p, 3 - j = p + 1 := ⟨3 - j - 1, by omega⟩
        rw [hp, show p + 1 - 1 = p by omega]
        have hfac : (Nat.factorial (p + 1) : ℝ) = (p + 1) * Nat.factorial p := by
          push_cast [Nat.factorial_succ]; ring
        have e : ((p + 1 : ℕ) : ℝ) * (t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j))) ^ p /
            ((Nat.factorial (p + 1) : ℝ) * ℓ ^ (p + 1)) =
            ((t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j))) ^ p /
              ((Nat.factorial p : ℝ) * ℓ ^ p)) / ℓ := by
          rw [hfac]; push_cast
          have : (Nat.factorial p : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
          field_simp; ring
        rw [e, abs_div, abs_of_pos hℓp]
        have h1 := hpow p (by omega) _ hx
        have h2 : |(t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j))) ^ p /
            ((Nat.factorial p : ℝ) * ℓ ^ p)| / ℓ ≤
            |(t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j))) ^ p /
            ((Nat.factorial p : ℝ) * ℓ ^ p)| := div_le_self (abs_nonneg _) hℓ
        have h3 : 0 ≤ K ^ 3 := by positivity
        linarith
      · have : 3 - j = 0 := by omega
        rw [this]; simp; positivity
    linarith

/-- Continuous sinc function `sin t / t` with `sinc 0 = 1`. -/
noncomputable def sinc_t394 (t : ℝ) : ℝ := if t = 0 then 1 else Real.sin t / t

theorem continuous_sinc_t394 : Continuous sinc_t394 := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min ε 1, lt_min hε one_pos, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    by_cases hx0 : x = 0
    · simp [sinc_t394, hx0, hε]
    · simp only [sinc_t394, if_neg hx0, if_true]
      -- `|sin x / x - 1| ≤ |x|² / 6 ≤ |x|`
      have h1 : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
        rcases le_or_gt 0 x with hxp | hxn
        · rw [abs_of_nonneg hxp]
          have ha := Real.sin_le hxp
          have hb := Real.sin_ge_sub_cube hxp
          rw [abs_le]; constructor <;> linarith
        · have hxp : 0 ≤ -x := by linarith
          rw [abs_of_neg hxn]
          have ha := Real.sin_le hxp
          have hb := Real.sin_ge_sub_cube hxp
          rw [Real.sin_neg] at ha hb
          rw [abs_le]; constructor <;> linarith
      have hxa : 0 < |x| := abs_pos.2 hx0
      have h2 : |Real.sin x / x - 1| ≤ |x| ^ 2 / 6 := by
        rw [show Real.sin x / x - 1 = (Real.sin x - x) / x by field_simp]
        rw [abs_div, div_le_iff₀ hxa]
        nlinarith [h1]
      have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
      have hxε : |x| < ε := lt_of_lt_of_le hx (min_le_left _ _)
      nlinarith
  · have hcont : ContinuousAt (fun x : ℝ => Real.sin x / x) t :=
      Real.continuous_sin.continuousAt.div continuousAt_id ht
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds ht] with x hx
    simp [sinc_t394, hx]

theorem abs_sinc_le_one_t394 (t : ℝ) : |sinc_t394 t| ≤ 1 := by
  unfold sinc_t394
  split_ifs with ht
  · norm_num
  · rw [abs_div, div_le_one (abs_pos.2 ht)]
    exact Real.abs_sin_le_abs

theorem abs_integral_sinc_le_t394 (A : ℝ) : |∫ y in (0 : ℝ)..A, sinc_t394 y| ≤ 3 := by
  -- Reduce to `0 ≤ A` by evenness of `sinc_t394`
  suffices hnonneg : ∀ B : ℝ, 0 ≤ B → |∫ y in (0 : ℝ)..B, sinc_t394 y| ≤ 3 by
    rcases le_or_gt 0 A with hA | hA
    · exact hnonneg A hA
    · have heven : ∀ y, sinc_t394 (-y) = sinc_t394 y := by
        intro y; unfold sinc_t394; by_cases hy : y = 0 <;> simp [hy, Real.sin_neg]
      have hcomp := intervalIntegral.integral_comp_neg (f := sinc_t394) (a := (0 : ℝ)) (b := -A)
      simp only [neg_zero, neg_neg, heven] at hcomp
      rw [intervalIntegral.integral_symm A 0, ← hcomp, abs_neg]
      exact hnonneg (-A) (by linarith)
  intro B hB
  rcases le_or_gt B 1 with hB1 | hB1
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := B)
      (C := 1) (f := sinc_t394) (fun y _ => by simpa [Real.norm_eq_abs] using abs_sinc_le_one_t394 y)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hB] at hle
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc_t394.intervalIntegrable (0 : ℝ) 1)
      (continuous_sinc_t394.intervalIntegrable (1 : ℝ) B)
    rw [← hsplit]
    have h1 : |∫ y in (0 : ℝ)..1, sinc_t394 y| ≤ 1 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := 1) (f := sinc_t394) (fun y _ => by simpa [Real.norm_eq_abs] using abs_sinc_le_one_t394 y)
      simpa [Real.norm_eq_abs] using this
    -- Integration by parts on `[1, B]`: `∫_1^B (1/y) sin y dy = [-cos y / y]_1^B - ∫_1^B cos y / y^2 dy`
    have h2 : |∫ y in (1 : ℝ)..B, sinc_t394 y| ≤ 2 := by
      have heq : ∫ y in (1 : ℝ)..B, sinc_t394 y =
          ∫ y in (1 : ℝ)..B, (1 / y) * Real.sin y := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hB1.le] at hy
        have hy0 : y ≠ 0 := by linarith [hy.1]
        simp [sinc_t394, hy0, div_eq_mul_inv, mul_comm]
      rw [heq]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (1 : ℝ)) (b := B)
        (u := fun y => 1 / y) (u' := fun y => -(1 / y ^ 2))
        (v := fun y => -Real.cos y) (v' := fun y => Real.sin y)
        (fun y hy => by
          rw [Set.uIcc_of_le hB1.le] at hy
          have hy0 : y ≠ 0 := by linarith [hy.1]
          simpa [one_div] using (hasDerivAt_inv hy0))
        (fun y _ => by simpa using (Real.hasDerivAt_cos y).neg)
        (ContinuousOn.intervalIntegrable (by
          intro y hy; rw [Set.uIcc_of_le hB1.le] at hy
          have hy0 : y ≠ 0 := by linarith [hy.1]
          exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).neg).continuousWithinAt))
        (Real.continuous_sin.intervalIntegrable _ _)
      rw [hibp]
      have hterm : |1 / B * -Real.cos B - 1 / 1 * -Real.cos 1| ≤ 1 / B + 1 := by
        refine le_trans (abs_sub _ _) ?_
        have ha : |1 / B * -Real.cos B| ≤ 1 / B := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
          calc 1 / B * |Real.cos B| ≤ 1 / B * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one B) (by positivity)
            _ = 1 / B := mul_one _
        have hb : |1 / (1 : ℝ) * -Real.cos 1| ≤ 1 := by
          rw [one_div_one, one_mul, abs_neg]; exact Real.abs_cos_le_one 1
        linarith
      have hint : |∫ y in (1 : ℝ)..B, -(1 / y ^ 2) * -Real.cos y| ≤ 1 - 1 / B := by
        have hpos : ∫ y in (1 : ℝ)..B, (1 / y ^ 2 : ℝ) = 1 - 1 / B := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (1 : ℝ)) (b := B) (f := fun y => -(1 / y)) (f' := fun y => 1 / y ^ 2)
            (fun y hy => by
              rw [Set.uIcc_of_le hB1.le] at hy
              have hy0 : y ≠ 0 := by linarith [hy.1]
              simpa [one_div] using (hasDerivAt_inv hy0).neg)
            (ContinuousOn.intervalIntegrable (by
              intro y hy; rw [Set.uIcc_of_le hB1.le] at hy
              have hy0 : y ≠ 0 := by linarith [hy.1]
              exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).continuousWithinAt))
          rw [hftc]; ring
        rw [← hpos]
        refine le_trans (intervalIntegral.abs_integral_le_integral_abs hB1.le) ?_
        refine intervalIntegral.integral_mono_on hB1.le ?_ ?_ fun y hy => ?_
        · exact (ContinuousOn.abs (by
            intro y hy; rw [Set.uIcc_of_le hB1.le] at hy
            have hy0 : y ≠ 0 := by linarith [hy.1]
            exact (((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).neg).mul
              Real.continuous_cos.continuousAt.neg).continuousWithinAt)).intervalIntegrable
        · exact (ContinuousOn.intervalIntegrable (by
            intro y hy; rw [Set.uIcc_of_le hB1.le] at hy
            have hy0 : y ≠ 0 := by linarith [hy.1]
            exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0)).continuousWithinAt))
        · rw [abs_mul, abs_neg, abs_neg, abs_of_nonneg (by positivity)]
          calc 1 / y ^ 2 * |Real.cos y| ≤ 1 / y ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (by positivity)
            _ = 1 / y ^ 2 := mul_one _
      have htri := abs_sub (1 / B * -Real.cos B - 1 / 1 * -Real.cos 1)
        (∫ y in (1 : ℝ)..B, -(1 / y ^ 2) * -Real.cos y)
      linarith
    have htri := abs_add_le (∫ y in (0 : ℝ)..1, sinc_t394 y) (∫ y in (1 : ℝ)..B, sinc_t394 y)
    linarith

/-- Integration-by-parts bound on the kernel integral `I_m(n)`:
`|∫_X^{X+H} P_m(log u) sin(2πβ(u-n)) / (π(u-n)) du| ≤ 75 * K^3 * dk 3 m`,
where `K = (2 * log X + 10 * log R) / log R` depends only on `ε`. -/
theorem abs_kernel_integral_le_t394 {ε : ℝ} {X : ℕ} {H : ℝ} {n m : ℕ}
    (hX : 2 ≤ X) (hR : 3 ≤ R4 ε X) (hH0 : 0 ≤ H) (hHX : H ≤ (X : ℝ)) :
    |∫ u in (X : ℝ)..(X + H), Pm (R4 ε X) m (Real.log u) *
        Real.sin (2 * π * betaDelta ε X H * (u - n)) / (π * (u - n))| ≤
      75 * (dk 3 m : ℝ) * ((2 * Real.log X + 10 * Real.log (R4 ε X)) / Real.log (R4 ε X)) ^ 3 := by
  set R := R4 ε X
  set β := betaDelta ε X H
  set K := (2 * Real.log X + 10 * Real.log R) / Real.log R
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hXle : (X : ℝ) ≤ X + H := by linarith
  -- Replace the integrand by the continuous version `Pm(log u) * (2 * β * sinc(2πβ(u-n)))`
  set g : ℝ → ℝ := fun u => 2 * β * sinc_t394 (2 * π * β * (u - n))
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_const.mul (continuous_sinc_t394.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hae : ∀ u : ℝ, u ≠ (n : ℝ) →
      Pm R m (Real.log u) * Real.sin (2 * π * β * (u - n)) / (π * (u - n)) =
      Pm R m (Real.log u) * g u := by
    intro u hun
    have hsub : u - (n : ℝ) ≠ 0 := sub_ne_zero.2 hun
    by_cases hβ0 : β = 0
    · simp [g, hβ0, sinc_t394]
    · have harg : 2 * π * β * (u - n) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ0) hsub
      simp only [g, sinc_t394, if_neg harg]
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
  have hint_eq : ∫ u in (X : ℝ)..(X + H), Pm R m (Real.log u) *
      Real.sin (2 * π * β * (u - n)) / (π * (u - n)) =
      ∫ u in (X : ℝ)..(X + H), Pm R m (Real.log u) * g u := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ (n : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hu _
    exact hae u hu
  rw [hint_eq]
  -- Define antiderivative `G(u) = ∫_n^u g(t) dt` and bound `|G(u)| ≤ 1`
  set G : ℝ → ℝ := fun u => ∫ t in (n : ℝ)..u, g t
  have hG_deriv : ∀ u, HasDerivAt G (g u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hG_bound : ∀ u, |G u| ≤ 1 := by
    intro u
    by_cases hβ0 : β = 0
    · have : G u = 0 := by simp [G, g, hβ0]
      rw [this]; norm_num
    · have hsub : G u = (1 / π) * ∫ y in (0 : ℝ)..(2 * π * β * (u - n)), sinc_t394 y := by
        unfold G g
        have hc : 2 * π * β ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ0
        have h1 := intervalIntegral.integral_comp_mul_sub (f := sinc_t394) (a := (n : ℝ)) (b := u)
          (c := 2 * π * β) (d := 2 * π * β * n) hc
        have heq1 : (fun t => sinc_t394 (2 * π * β * t - 2 * π * β * n)) =
            (fun t => sinc_t394 (2 * π * β * (t - n))) := by funext t; congr 1; ring
        rw [heq1, sub_self, show 2 * π * β * u - 2 * π * β * n = 2 * π * β * (u - n) by ring] at h1
        rw [intervalIntegral.integral_const_mul, h1, smul_eq_mul]
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
      have h3 := abs_integral_sinc_le_t394 (2 * π * β * (u - n))
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      rw [div_mul_eq_mul_div, one_mul, div_le_one Real.pi_pos]
      linarith
  -- Derivative of `Pm R m (log u)`
  set Pmd_loc : ℝ → ℝ := fun t => ∑ j ∈ range 4, (Nat.choose 4 j : ℝ) *
    ∑ v ∈ (Fintype.piFinset fun _ : Fin 3 => Icc 1 ⌊R ^ 2⌋₊).filter
      (fun v => v 0 * v 1 * v 2 = m ∧ (∀ i : Fin 3, i.val < j → (v i : ℝ) ≤ R) ∧
        (∀ i : Fin 3, j ≤ i.val → R < (v i : ℝ) ∧ (v i : ℝ) ≤ R ^ 2)),
      ((3 - j : ℕ) : ℝ) * (t - Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) *
        R ^ (4 - j))) ^ (3 - j - 1) /
      ((Nat.factorial (3 - j) : ℝ) * Real.log R ^ (3 - j))
  have hPm_deriv : ∀ t, HasDerivAt (Pm R m) (Pmd_loc t) t := by
    intro t
    unfold Pm Pmd_loc
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro v _
    have h := (((hasDerivAt_id t).sub_const
      (Real.log ((∏ i ∈ (univ : Finset (Fin 3)).filter (fun i => i.val < j), (v i : ℝ)) * R ^ (4 - j)))).pow (3 - j)).div_const
      ((Nat.factorial (3 - j) : ℝ) * Real.log R ^ (3 - j))
    simp only [id, mul_one] at h
    exact h
  have hf_deriv : ∀ u ∈ Set.uIcc (X : ℝ) (X + H),
      HasDerivAt (fun u => Pm R m (Real.log u)) (Pmd_loc (Real.log u) * u⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hXle] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (hPm_deriv (Real.log u)).comp u (Real.hasDerivAt_log hu0)
  have hf_cont : ContinuousOn (fun u => Pmd_loc (Real.log u) * u⁻¹) (Set.uIcc (X : ℝ) (X + H)) := by
    intro u hu
    rw [Set.uIcc_of_le hXle] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hPmd_c : Continuous Pmd_loc := by
      unfold Pmd_loc
      refine continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_finset_sum _ fun v _ => ?_)
      exact (continuous_const.mul ((continuous_id.sub continuous_const).pow _)).div_const _
    exact ((hPmd_c.continuousAt.comp (Real.continuousAt_log hu0)).mul (continuousAt_inv₀ hu0)).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (X : ℝ)) (b := X + H)
    (u := fun u => Pm R m (Real.log u)) (u' := fun u => Pmd_loc (Real.log u) * u⁻¹)
    (v := G) (v' := g)
    hf_deriv (fun u _ => hG_deriv u) hf_cont.intervalIntegrable (hg_cont.intervalIntegrable _ _)
  rw [hibp]
  -- Pointwise bounds on `[X, X+H]`
  have hlog_bound : ∀ u ∈ Set.Icc (X : ℝ) (X + H), |Real.log u| ≤ 2 * Real.log X := by
    intro u hu
    have hu1 : 1 ≤ u := by linarith [hu.1]
    have hu2X : u ≤ 2 * X := by linarith [hu.2]
    rw [abs_of_nonneg (Real.log_nonneg hu1)]
    calc Real.log u ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hu2X
      _ = Real.log 2 + Real.log X := Real.log_mul two_ne_zero hXp.ne'
      _ ≤ Real.log X + Real.log X := by linarith [Real.log_le_log (by norm_num) hXR]
      _ = 2 * Real.log X := by ring
  have hB : ∀ u ∈ Set.Icc (X : ℝ) (X + H),
      |Pm R m (Real.log u)| ≤ 15 * (dk 3 m : ℝ) * K ^ 3 ∧
      |Pmd_loc (Real.log u)| ≤ 45 * (dk 3 m : ℝ) * K ^ 3 :=
    fun u hu => Pm_bounds_dk3_t394 hR (by positivity) (hlog_bound u hu) m
  have hK3 : 0 ≤ (dk 3 m : ℝ) * K ^ 3 := by
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    positivity
  have h1 : |Pm R m (Real.log (X + H)) * G (X + H)| ≤ 15 * (dk 3 m : ℝ) * K ^ 3 := by
    rw [abs_mul]
    calc |Pm R m (Real.log (X + H))| * |G (X + H)|
        ≤ (15 * (dk 3 m : ℝ) * K ^ 3) * 1 :=
          mul_le_mul (hB _ ⟨hXle, le_rfl⟩).1 (hG_bound _) (abs_nonneg _) (by linarith)
      _ = 15 * (dk 3 m : ℝ) * K ^ 3 := mul_one _
  have h2 : |Pm R m (Real.log X) * G X| ≤ 15 * (dk 3 m : ℝ) * K ^ 3 := by
    rw [abs_mul]
    calc |Pm R m (Real.log X)| * |G X|
        ≤ (15 * (dk 3 m : ℝ) * K ^ 3) * 1 :=
          mul_le_mul (hB _ ⟨le_rfl, hXle⟩).1 (hG_bound _) (abs_nonneg _) (by linarith)
      _ = 15 * (dk 3 m : ℝ) * K ^ 3 := mul_one _
  have h3 : |∫ u in (X : ℝ)..(X + H), Pmd_loc (Real.log u) * u⁻¹ * G u| ≤
      45 * (dk 3 m : ℝ) * K ^ 3 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (X : ℝ)) (b := X + H)
      (C := 45 * (dk 3 m : ℝ) * K ^ 3 / X) (f := fun u => Pmd_loc (Real.log u) * u⁻¹ * G u)
      (fun u hu => by
        rw [Set.uIoc_of_le hXle] at hu
        have huI : u ∈ Set.Icc (X : ℝ) (X + H) := ⟨hu.1.le, hu.2⟩
        have hup : 0 < u := by linarith [huI.1]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hup]
        have hinv : u⁻¹ ≤ (X : ℝ)⁻¹ := inv_anti₀ hXp huI.1
        calc |Pmd_loc (Real.log u)| * u⁻¹ * |G u|
            ≤ (45 * (dk 3 m : ℝ) * K ^ 3) * (X : ℝ)⁻¹ * 1 := by
              apply mul_le_mul _ (hG_bound u) (abs_nonneg _) (mul_nonneg (by linarith) (by positivity))
              exact mul_le_mul (hB u huI).2 hinv (by positivity) (by linarith)
          _ = 45 * (dk 3 m : ℝ) * K ^ 3 / X := by rw [mul_one, div_eq_mul_inv])
    rw [Real.norm_eq_abs, show (X : ℝ) + H - X = H by ring, abs_of_nonneg hH0] at hle
    refine le_trans hle ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hXp]
    nlinarith
  have htri1 := abs_sub (Pm R m (Real.log (X + H)) * G (X + H) - Pm R m (Real.log X) * G X)
    (∫ u in (X : ℝ)..(X + H), Pmd_loc (Real.log u) * u⁻¹ * G u)
  have htri2 := abs_sub (Pm R m (Real.log (X + H)) * G (X + H)) (Pm R m (Real.log X) * G X)
  linarith

/-! ### Step 3: Divisor bounds and orthogonality reduction -/

theorem dk_mul_le_t394 : ∀ (k a b : ℕ), dk k (a * b) ≤ dk k a * dk k b := by
  intro k
  induction k with
  | zero =>
    intro a b
    simp only [dk]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have hab : a * b ≠ 1 := by
        intro h; have := Nat.eq_one_of_mul_eq_one_right h; exact ha this
      simp [hab]
  | succ k ih =>
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [dk]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [dk]
    simp only [dk]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    set f : ℕ → ℕ × ℕ := fun d => (Nat.gcd d a, d / Nat.gcd d a)
    have hf_maps : ∀ d ∈ (a * b).divisors, f d ∈ a.divisors ×ˢ b.divisors := by
      intro d hd
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d ha
      have hg_a : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
      have hg_d : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
      have hcop : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      have hdvd_mul : (d / Nat.gcd d a) ∣ (a / Nat.gcd d a) * b := by
        obtain ⟨t, ht⟩ := hd_dvd
        refine ⟨t, ?_⟩
        have h1 : Nat.gcd d a * (d / Nat.gcd d a * t) = Nat.gcd d a * (a / Nat.gcd d a * b) := by
          calc Nat.gcd d a * (d / Nat.gcd d a * t)
              = (Nat.gcd d a * (d / Nat.gcd d a)) * t := by ring
            _ = d * t := by rw [Nat.mul_div_cancel' hg_d]
            _ = a * b := ht.symm
            _ = (Nat.gcd d a * (a / Nat.gcd d a)) * b := by rw [Nat.mul_div_cancel' hg_a]
            _ = Nat.gcd d a * (a / Nat.gcd d a * b) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1.symm
      have hd2_b : d / Nat.gcd d a ∣ b := hcop.dvd_of_dvd_mul_left hdvd_mul
      exact Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨hg_a, ha.ne'⟩, Nat.mem_divisors.2 ⟨hd2_b, hb.ne'⟩⟩
    have hf_inj : Set.InjOn f ((a * b).divisors : Set ℕ) := by
      intro d₁ _ d₂ _ hfeq
      have h1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst hfeq
      have h2 : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congrArg Prod.snd hfeq
      calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)).symm
        _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
        _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
    have hstep : ∀ d ∈ (a * b).divisors,
        dk k (a * b / d) ≤ dk k (a / (f d).1) * dk k (b / (f d).2) := by
      intro d hd
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hg_d : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
      have hg_a : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
      have hmem := hf_maps d hd
      have hd2_b : d / Nat.gcd d a ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_product.1 hmem).2
      have hquot : a * b / d = (a / (f d).1) * (b / (f d).2) := by
        apply Nat.div_eq_of_eq_mul_left hd_pos
        calc a * b = (Nat.gcd d a * (a / Nat.gcd d a)) * ((d / Nat.gcd d a) * (b / (d / Nat.gcd d a))) := by
              rw [Nat.mul_div_cancel' hg_a, Nat.mul_div_cancel' hd2_b]
          _ = (a / (f d).1) * (b / (f d).2) * (Nat.gcd d a * (d / Nat.gcd d a)) := by simp [f]; ring
          _ = (a / (f d).1) * (b / (f d).2) * d := by rw [Nat.mul_div_cancel' hg_d]
      rw [hquot]
      exact ih _ _
    calc ∑ d ∈ (a * b).divisors, dk k (a * b / d)
        ≤ ∑ d ∈ (a * b).divisors, dk k (a / (f d).1) * dk k (b / (f d).2) := Finset.sum_le_sum hstep
      _ = ∑ p ∈ (a * b).divisors.image f, dk k (a / p.1) * dk k (b / p.2) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => dk k (a / p.1) * dk k (b / p.2)) (fun x hx y hy h => hf_inj hx hy h)).symm
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, dk k (a / p.1) * dk k (b / p.2) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hf_maps)

theorem dk_sum_step_t394 (k M : ℕ) :
    ∑ m ∈ Icc 1 M, (dk (k + 1) m : ℝ) / m ≤
      (∑ d ∈ Icc 1 M, (1 : ℝ) / d) * ∑ e ∈ Icc 1 M, (dk k e : ℝ) / e := by
  set F : ℕ × ℕ → ℝ := fun x => (1 : ℝ) / x.1 * ((dk k x.2 : ℝ) / x.2) with hF
  have h1 : ∀ m ∈ Icc 1 M, (dk (k + 1) m : ℝ) / m = ∑ x ∈ m.divisorsAntidiagonal, F x := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    simp only [dk]
    rw [Nat.cast_sum, Finset.sum_div, ← Nat.map_div_right_divisors, Finset.sum_map]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, rfl⟩ := hdm
    have he0 : e ≠ 0 := by rintro rfl; simp at hm0
    have hd' : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm0)
    show (dk k (d * e / d) : ℝ) / ((d * e : ℕ) : ℝ) =
      1 / (d : ℝ) * ((dk k (d * e / d) : ℝ) / ((d * e / d : ℕ) : ℝ))
    rw [Nat.mul_div_cancel_left _ hd']
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
    push_cast; field_simp
  set S := (Icc 1 M ×ˢ Icc 1 M).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ M) with hS
  have h2 : ∑ m ∈ Icc 1 M, ∑ x ∈ m.divisorsAntidiagonal, F x = ∑ x ∈ S, F x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Icc 1 M) (g := fun x => x.1 * x.2)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := mem_Icc.1 hm
      congr 1
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, hS, mem_filter, mem_product, mem_Icc]
      constructor
      · rintro ⟨hab, -⟩
        have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
        have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
        refine ⟨⟨⟨⟨ha, le_trans (Nat.le_mul_of_pos_right a hb) (by omega)⟩,
          ⟨hb, le_trans (Nat.le_mul_of_pos_left b ha) (by omega)⟩⟩, by omega⟩, hab⟩
      · rintro ⟨-, hab⟩; exact ⟨hab, by omega⟩
    · intro x hx
      simp only [hS, mem_filter, mem_product, mem_Icc] at hx ⊢
      exact ⟨Nat.mul_pos (by omega) (by omega), hx.2⟩
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => by simp only [hF]; positivity)

theorem sum_dk3_div_le_t394 (M : ℕ) :
    ∑ m ∈ Icc 1 M, (dk 3 m : ℝ) / m ≤ (1 + Real.log M) ^ 3 := by
  have hstep : ∀ k, ∑ m ∈ Icc 1 M, (dk k m : ℝ) / m ≤ (∑ d ∈ Icc 1 M, (1 : ℝ) / d) ^ k := by
    intro k
    induction k with
    | zero =>
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · rw [Finset.sum_eq_single 1]
        · simp [dk]
        · intro m _ hm; simp [dk, hm]
        · intro h; exact absurd (mem_Icc.2 ⟨le_rfl, hM⟩) h
    | succ k ih =>
      have hH : 0 ≤ ∑ d ∈ Icc 1 M, (1 : ℝ) / d := Finset.sum_nonneg fun _ _ => by positivity
      calc _ ≤ _ := dk_sum_step_t394 k M
        _ ≤ (∑ d ∈ Icc 1 M, (1 : ℝ) / d) * (∑ d ∈ Icc 1 M, (1 : ℝ) / d) ^ k :=
            mul_le_mul_of_nonneg_left ih hH
        _ = _ := by ring
  have hharm : ∑ d ∈ Icc 1 M, (1 : ℝ) / d ≤ 1 + Real.log M := by
    have := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at this
    have h : ((∑ i ∈ Icc 1 M, (i : ℚ)⁻¹ : ℚ) : ℝ) = ∑ d ∈ Icc 1 M, (1 : ℝ) / d := by
      push_cast; simp [one_div]
    rw [← h]; exact this
  have hH0 : 0 ≤ ∑ d ∈ Icc 1 M, (1 : ℝ) / d := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans (hstep 3) (pow_le_pow_left₀ hH0 hharm 3)

theorem dk2_eq_card_divisors_t394 (n : ℕ) : dk 2 n = n.divisors.card := by
  simp only [dk]
  have h1 : ∀ d ∈ n.divisors, (∑ x ∈ (n / d).divisors, if (n / d) / x = 1 then 1 else 0) = 1 := by
    intro d hd
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [Finset.sum_eq_single (n / d)]
    · rw [Nat.div_self hpos]; simp
    · intro x hx hne
      have hx_dvd : x ∣ n / d := Nat.dvd_of_mem_divisors hx
      have hx_le : x ≤ n / d := Nat.le_of_dvd hpos hx_dvd
      have hx_lt : x < n / d := lt_of_le_of_ne hx_le hne
      obtain ⟨k, hk⟩ := hx_dvd
      have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
      rw [hk, Nat.mul_div_cancel_left k hx_pos]
      have : k ≠ 1 := by rintro rfl; omega
      simp [this]
    · intro hnot; exact absurd (Nat.mem_divisors.2 ⟨dvd_refl _, hpos.ne'⟩) hnot
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

theorem dk3_le_rpow_quarter_t394 {q : ℕ} (hq : 1 ≤ q) :
    (dk 3 q : ℝ) ≤ (12 : ℝ) ^ 512 * (q : ℝ) ^ ((1 : ℝ) / 4) := by
  have hq0 : q ≠ 0 := by omega
  -- First show `dk 3 q ≤ (dk 2 q)^2`
  have h32 : dk 3 q ≤ (dk 2 q) ^ 2 := by
    simp only [dk]
    have hle : ∀ d ∈ q.divisors, dk 2 (q / d) ≤ dk 2 q := by
      intro d hd
      rw [dk2_eq_card_divisors_t394, dk2_eq_card_divisors_t394]
      apply Finset.card_le_card
      intro x hx
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨dvd_trans hx.1 (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)), hq0⟩
    calc ∑ d ∈ q.divisors, dk 2 (q / d)
        ≤ ∑ _d ∈ q.divisors, dk 2 q := Finset.sum_le_sum hle
      _ = q.divisors.card * dk 2 q := by rw [Finset.sum_const, smul_eq_mul]
      _ = (dk 2 q) ^ 2 := by rw [← dk2_eq_card_divisors_t394, sq]
  -- Next show `(dk 2 q : ℝ) ≤ 12^256 * q^(1/8)`
  have h2bound : (dk 2 q : ℝ) ≤ (12 : ℝ) ^ 256 * (q : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [dk2_eq_card_divisors_t394, Nat.card_divisors hq0]
    have hq_prod : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) := by
      have h := Nat.prod_factorization_pow_eq_self hq0
      rw [Finsupp.prod, Nat.support_factorization] at h
      conv_lhs => rw [← h]
      push_cast; rfl
    have hq_rpow : (q : ℝ) ^ ((1 : ℝ) / 8) =
        ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) ^ ((1 : ℝ) / 8) := by
      rw [hq_prod, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    rw [hq_rpow]
    have hpf : (∏ p ∈ q.primeFactors, (q.factorization p + 1) : ℕ) =
        ∏ p ∈ q.primeFactors, (q.factorization p + 1) := rfl
    rw [Nat.cast_prod]
    -- Compare factor by factor
    have hfac : ∀ p ∈ q.primeFactors,
        ((q.factorization p + 1 : ℕ) : ℝ) ≤
          (if p < 256 then (12 : ℝ) else 1) * ((p : ℝ) ^ (q.factorization p)) ^ ((1 : ℝ) / 8) := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      set e := q.factorization p
      have he_rpow : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 8) = (p : ℝ) ^ ((e : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
      rw [he_rpow]
      split_ifs with hlt
      · -- `p < 256`, use `e + 1 ≤ 12 * 2^(e/8) ≤ 12 * p^(e/8)`
        have h2p : (2 : ℝ) ^ ((e : ℝ) / 8) ≤ (p : ℝ) ^ ((e : ℝ) / 8) :=
          Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
        have hlog2 : (1 : ℝ) / 12 ≤ Real.log 2 / 8 := by
          have := Real.log_two_gt_d9; linarith
        have hexp : 1 + (e : ℝ) * (Real.log 2 / 8) ≤ (2 : ℝ) ^ ((e : ℝ) / 8) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : Real.log 2 * ((e : ℝ) / 8) = (e : ℝ) * (Real.log 2 / 8) := by ring
          rw [this]
          linarith [Real.add_one_le_exp ((e : ℝ) * (Real.log 2 / 8))]
        have hlin : ((e + 1 : ℕ) : ℝ) ≤ 12 * (1 + (e : ℝ) * (Real.log 2 / 8)) := by
          push_cast
          have : (e : ℝ) * (1 / 12) ≤ (e : ℝ) * (Real.log 2 / 8) :=
            mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
          linarith
        calc ((e + 1 : ℕ) : ℝ) ≤ 12 * (2 : ℝ) ^ ((e : ℝ) / 8) := by linarith
          _ ≤ 12 * (p : ℝ) ^ ((e : ℝ) / 8) := by linarith
      · -- `256 ≤ p`, use `e + 1 ≤ 2^e = 256^(e/8) ≤ p^(e/8)`
        rw [one_mul]
        have hp256 : (256 : ℝ) ≤ p := by exact_mod_cast (show 256 ≤ p by omega)
        have h2e : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
          have : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
          exact_mod_cast this
        have h256 : (2 : ℝ) ^ e = (256 : ℝ) ^ ((e : ℝ) / 8) := by
          rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          rw [show (8 : ℝ) * ((e : ℝ) / 8) = (e : ℝ) by ring, Real.rpow_natCast]
        have hle : (256 : ℝ) ^ ((e : ℝ) / 8) ≤ (p : ℝ) ^ ((e : ℝ) / 8) :=
          Real.rpow_le_rpow (by norm_num) hp256 (by positivity)
        linarith
    calc ∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ q.primeFactors, ((if p < 256 then (12 : ℝ) else 1) * ((p : ℝ) ^ (q.factorization p)) ^ ((1 : ℝ) / 8)) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
      _ = (∏ p ∈ q.primeFactors, if p < 256 then (12 : ℝ) else 1) *
            ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) ^ ((1 : ℝ) / 8) := Finset.prod_mul_distrib
      _ ≤ (12 : ℝ) ^ 256 * ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) ^ ((1 : ℝ) / 8) := by
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
          rw [← Finset.prod_filter, Finset.prod_const]
          apply pow_le_pow_right₀ (by norm_num)
          have hsub : q.primeFactors.filter (· < 256) ⊆ range 256 := by
            intro p hp; exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
          exact le_trans (Finset.card_le_card hsub) (by simp)
  have h32R : (dk 3 q : ℝ) ≤ (dk 2 q : ℝ) ^ 2 := by exact_mod_cast h32
  have hsq : (dk 2 q : ℝ) ^ 2 ≤ ((12 : ℝ) ^ 256 * (q : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2bound 2
  have hpow : ((12 : ℝ) ^ 256 * (q : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (12 : ℝ) ^ 512 * (q : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 8)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  linarith

/-- Orthogonality mod `m`: `#{n ∈ S : m ∣ n} ≤ |S|/m + (1/m) ∑_{1 ≤ a < m} |∑_{n ∈ S} e(an/m)|`. -/
theorem card_filter_dvd_le_t394 (S : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((S.filter (fun n => m ∣ n)).card : ℝ) ≤
      (S.card : ℝ) / m + (1 / (m : ℝ)) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have horth : ∀ n : ℕ, ∑ a ∈ range m, eC ((a : ℝ) * n / m) = if m ∣ n then (m : ℂ) else 0 := by
    intro n
    have hpow : ∀ a : ℕ, eC ((a : ℝ) * n / m) = eC ((n : ℝ) / m) ^ a := by
      intro a; rw [← eC_nat_mul_t394]; congr 1; ring
    simp_rw [hpow]
    split_ifs with hdvd
    · obtain ⟨t, rfl⟩ := hdvd
      have : eC (((m * t : ℕ) : ℝ) / m) = 1 := by
        rw [eC_eq_one_iff_t394]; refine ⟨t, ?_⟩; push_cast; field_simp
      rw [this]; simp
    · have hz : eC ((n : ℝ) / m) ≠ 1 := by
        intro h
        obtain ⟨k, hk⟩ := (eC_eq_one_iff_t394 _).1 h
        have h1 : (n : ℤ) = m * k := by
          have : (n : ℝ) = m * k := by field_simp at hk; linarith
          exact_mod_cast this
        exact hdvd (Int.ofNat_dvd.1 ⟨k, h1⟩)
      rw [geom_sum_eq hz]
      have : eC ((n : ℝ) / m) ^ m = 1 := by
        rw [← eC_nat_mul_t394, eC_eq_one_iff_t394]; refine ⟨n, ?_⟩; push_cast; field_simp
      simp [this]
  have hsum_eq : ((S.filter (fun n => m ∣ n)).card : ℂ) * (m : ℂ) =
      (S.card : ℂ) + ∑ a ∈ Ico 1 m, ∑ n ∈ S, eC ((a : ℝ) * n / m) := by
    have h1 : ((S.filter (fun n => m ∣ n)).card : ℂ) * (m : ℂ) =
        ∑ n ∈ S, if m ∣ n then (m : ℂ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    simp_rw [← horth]
    rw [Finset.sum_comm]
    have hrange : range m = insert 0 (Ico 1 m) := by
      ext a; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    simp [eC]
  have hnorm : ((S.filter (fun n => m ∣ n)).card : ℝ) * (m : ℝ) ≤
      (S.card : ℝ) + ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ := by
    have hL : ‖((S.filter (fun n => m ∣ n)).card : ℂ) * (m : ℂ)‖ =
        ((S.filter (fun n => m ∣ n)).card : ℝ) * (m : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [← hL, hsum_eq]
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_natCast]
    linarith [norm_sum_le (Ico 1 m) (fun a => ∑ n ∈ S, eC ((a : ℝ) * n / m))]
  rw [show (S.card : ℝ) / m + 1 / (m : ℝ) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ =
      ((S.card : ℝ) + ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖) / m by ring]
  exact (le_div_iff₀ hmR).2 hnorm

/-- Grouping `∑_{m ≤ M} (dk 3 m / m) ∑_{1 ≤ a < m} |F(a/m)|` by reduced fractions `r/q`:
bounded by `(1 + log M)^3 * ∑_{2 ≤ q ≤ M} (dk 3 q / q) ∑*_{r (q)} |F(r/q)|`. -/
theorem sum_dk3_orth_group_t394 (S : Finset ℕ) (M : ℕ) :
    ∑ m ∈ Icc 1 M, ((dk 3 m : ℝ) / m) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ ≤
      (1 + Real.log M) ^ 3 *
        ∑ q ∈ Icc 2 M, ((dk 3 q : ℝ) / q) *
          ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ := by
  set F : ℝ → ℝ := fun α => ‖∑ n ∈ S, eC (α * n)‖
  have hrewrite : ∀ m a : ℕ, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ = F ((a : ℝ) / m) := by
    intro m a; simp only [F]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_; congr 1; ring
  simp_rw [hrewrite]
  -- Rewrite LHS as a sum over `Σ m ∈ Icc 1 M, Ico 1 m`
  have hL : ∑ m ∈ Icc 1 M, ((dk 3 m : ℝ) / m) * ∑ a ∈ Ico 1 m, F ((a : ℝ) / m) =
      ∑ p ∈ (Icc 1 M).sigma (fun m => Ico 1 m), ((dk 3 p.1 : ℝ) / p.1) * F ((p.2 : ℝ) / p.1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  rw [hL]
  -- Map `(m, a) ↦ (m / gcd a m, a / gcd a m)` into `T = Σ q ∈ Icc 2 M, (Ico 1 q).filter (Coprime · q)`
  set T := (Icc 2 M).sigma (fun q => (Ico 1 q).filter (fun r => Nat.Coprime r q))
  set proj : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1⟩
  have hmaps : ∀ p ∈ (Icc 1 M).sigma (fun m => Ico 1 m), proj p ∈ T := by
    intro p hp
    simp only [mem_sigma, mem_Icc, mem_Ico, mem_filter, T, proj] at hp ⊢
    obtain ⟨⟨hm1, hmM⟩, ⟨ha1, ham⟩⟩ := hp
    set d := Nat.gcd p.2 p.1
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.2 (by omega)
    have hdm : d ∣ p.1 := Nat.gcd_dvd_right p.2 p.1
    have hda : d ∣ p.2 := Nat.gcd_dvd_left p.2 p.1
    have hq_le : p.1 / d ≤ M := le_trans (Nat.div_le_self p.1 d) hmM
    have hr_pos : 0 < p.2 / d := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hd_pos
    have hr_lt : p.2 / d < p.1 / d := by
      have h1 : d * (p.2 / d) < d * (p.1 / d) := by
        rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdm]; exact ham
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le d)
    have hq2 : 2 ≤ p.1 / d := by omega
    have hcop : Nat.Coprime (p.2 / d) (p.1 / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    exact ⟨⟨hq2, hq_le⟩, ⟨hr_pos, hr_lt⟩, hcop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ x ∈ T,
      ∑ p ∈ ((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x),
        ((dk 3 p.1 : ℝ) / p.1) * F ((p.2 : ℝ) / p.1) ≤
      (1 + Real.log M) ^ 3 * (((dk 3 x.1 : ℝ) / x.1) * F ((x.2 : ℝ) / x.1)) := by
    intro x hx
    simp only [mem_sigma, mem_Icc, mem_filter, mem_Ico, T] at hx
    obtain ⟨⟨hq2, hqM⟩, ⟨hr1, hrq⟩, hcop⟩ := hx
    -- Each `p` in the fiber has `p.1 = x.1 * d` and `p.2 = x.2 * d` for `d ∈ Icc 1 M`
    have hbound : ∀ p ∈ ((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x),
        ((dk 3 p.1 : ℝ) / p.1) * F ((p.2 : ℝ) / p.1) ≤
        ((dk 3 (Nat.gcd p.2 p.1) : ℝ) / (Nat.gcd p.2 p.1)) *
          (((dk 3 x.1 : ℝ) / x.1) * F ((x.2 : ℝ) / x.1)) := by
      intro p hp
      simp only [mem_filter, mem_sigma, mem_Icc, mem_Ico] at hp
      obtain ⟨⟨⟨hm1, _⟩, ⟨ha1, _⟩⟩, hproj⟩ := hp
      set d := Nat.gcd p.2 p.1
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.2 (by omega)
      have hdm : d ∣ p.1 := Nat.gcd_dvd_right p.2 p.1
      have hda : d ∣ p.2 := Nat.gcd_dvd_left p.2 p.1
      have hx1 : p.1 / d = x.1 := by simpa [proj] using congrArg Sigma.fst hproj
      have hx2 : p.2 / d = x.2 := by
        have h := congrArg Sigma.snd hproj
        simpa [proj] using h
      have hp1 : p.1 = d * x.1 := by rw [← hx1, Nat.mul_div_cancel' hdm]
      have hp2 : p.2 = d * x.2 := by rw [← hx2, Nat.mul_div_cancel' hda]
      have hfrac : (p.2 : ℝ) / p.1 = (x.2 : ℝ) / x.1 := by
        rw [hp1, hp2]; push_cast
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hx1R : (x.1 : ℝ) ≠ 0 := by exact_mod_cast (show x.1 ≠ 0 by omega)
        field_simp
      rw [hfrac]
      have hdk : (dk 3 (d * x.1) : ℝ) ≤ (dk 3 d : ℝ) * (dk 3 x.1 : ℝ) := by
        exact_mod_cast dk_mul_le_t394 3 d x.1
      have hF0 : 0 ≤ F ((x.2 : ℝ) / x.1) := norm_nonneg _
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hx1R : (0 : ℝ) < x.1 := by exact_mod_cast (show 0 < x.1 by omega)
      have hmul : (dk 3 p.1 : ℝ) / (p.1 : ℝ) ≤ ((dk 3 d : ℝ) / d) * ((dk 3 x.1 : ℝ) / x.1) := by
        rw [hp1, Nat.cast_mul, div_mul_div_comm]
        exact div_le_div_of_nonneg_right hdk (by positivity)
      calc ((dk 3 p.1 : ℝ) / p.1) * F ((x.2 : ℝ) / x.1)
          ≤ (((dk 3 d : ℝ) / d) * ((dk 3 x.1 : ℝ) / x.1)) * F ((x.2 : ℝ) / x.1) :=
            mul_le_mul_of_nonneg_right hmul hF0
        _ = ((dk 3 d : ℝ) / d) * (((dk 3 x.1 : ℝ) / x.1) * F ((x.2 : ℝ) / x.1)) := by ring
    refine le_trans (Finset.sum_le_sum hbound) ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    -- Map `p ↦ Nat.gcd p.2 p.1` injectively into `Icc 1 M`
    have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => Nat.gcd p.2 p.1)
        ((((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x)) : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hg
      dsimp only at hg
      simp only [Finset.mem_coe, mem_filter, mem_sigma, mem_Icc, mem_Ico] at hp₁ hp₂
      have hx1₁ : p₁.1 / Nat.gcd p₁.2 p₁.1 = x.1 := by simpa [proj] using congrArg Sigma.fst hp₁.2
      have hx2₁ : p₁.2 / Nat.gcd p₁.2 p₁.1 = x.2 := by simpa [proj] using congrArg Sigma.snd hp₁.2
      have hx1₂ : p₂.1 / Nat.gcd p₂.2 p₂.1 = x.1 := by simpa [proj] using congrArg Sigma.fst hp₂.2
      have hx2₂ : p₂.2 / Nat.gcd p₂.2 p₂.1 = x.2 := by simpa [proj] using congrArg Sigma.snd hp₂.2
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = Nat.gcd p₁.2 p₁.1 * x.1 := by rw [← hx1₁, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
          _ = Nat.gcd p₂.2 p₂.1 * x.1 := by rw [hg]
          _ = p₂.1 := by rw [← hx1₂, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      have h2 : p₁.2 = p₂.2 := by
        calc p₁.2 = Nat.gcd p₁.2 p₁.1 * x.2 := by rw [← hx2₁, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
          _ = Nat.gcd p₂.2 p₂.1 * x.2 := by rw [hg]
          _ = p₂.2 := by rw [← hx2₂, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
    have hsub : (((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x)).image
        (fun p => Nat.gcd p.2 p.1) ⊆ Icc 1 M := by
      intro d hd
      rw [mem_image] at hd
      obtain ⟨p, hp, rfl⟩ := hd
      simp only [mem_filter, mem_sigma, mem_Icc, mem_Ico] at hp
      exact mem_Icc.2 ⟨Nat.gcd_pos_of_pos_right p.2 (by omega),
        le_trans (Nat.gcd_le_right p.2 (by omega)) hp.1.1.2⟩
    calc ∑ p ∈ ((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x),
            (dk 3 (Nat.gcd p.2 p.1) : ℝ) / (Nat.gcd p.2 p.1)
        = ∑ d ∈ (((Icc 1 M).sigma (fun m => Ico 1 m)).filter (fun p => proj p = x)).image
            (fun p => Nat.gcd p.2 p.1), (dk 3 d : ℝ) / d :=
          (Finset.sum_image (f := fun d => (dk 3 d : ℝ) / d) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ Icc 1 M, (dk 3 d : ℝ) / d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log M) ^ 3 := sum_dk3_div_le_t394 M
  refine le_trans (Finset.sum_le_sum hfiber) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [Finset.mul_sum]
  simp only [T]
  rw [Finset.sum_sigma']

/-! ### Step 4: Base-`g` `L¹` bounds, Gallagher-Sobolev, block factorization, and dyadic sum -/

noncomputable def fD_t394 (g b : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ (range g).filter (fun d => d ≠ b), eC (d * θ)

noncomputable def EL_t394 (g b L : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (range (g ^ L)).filter (NoDigit g b), eC (m * α)

noncomputable def ELd_t394 (g b L : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (range (g ^ L)).filter (NoDigit g b), (2 * (π : ℂ) * Complex.I * (m : ℂ)) * eC (m * α)

theorem hasDerivAt_eC_mul_t394 (m : ℕ) (α : ℝ) :
    HasDerivAt (fun x : ℝ => eC (m * x)) ((2 * (π : ℂ) * Complex.I * (m : ℂ)) * eC (m * α)) α := by
  have h1 : (fun x : ℝ => eC (m * x)) =
      fun x : ℝ => Complex.exp ((2 * (π : ℂ) * Complex.I * (m : ℂ)) * (x : ℂ)) := by
    funext x; unfold eC; congr 1; push_cast; ring
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ => (2 * (π : ℂ) * Complex.I * (m : ℂ)) * (x : ℂ))
      (2 * (π : ℂ) * Complex.I * (m : ℂ)) α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (2 * (π : ℂ) * Complex.I * (m : ℂ))
  have h3 := h2.cexp
  simpa [mul_comm, eC, mul_assoc] using h3

theorem hasDerivAt_EL_t394 (g b L : ℕ) (α : ℝ) :
    HasDerivAt (EL_t394 g b L) (ELd_t394 g b L α) α := by
  unfold EL_t394 ELd_t394
  exact HasDerivAt.fun_sum fun m _ => hasDerivAt_eC_mul_t394 m α

theorem sum_range_mul_t394 (g q : ℕ) (F : ℕ → ℂ) :
    ∑ m ∈ range (g * q), F m = ∑ y ∈ range q, ∑ x ∈ range g, F (x + g * y) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show g * (q + 1) = g * q + g by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [add_comm]

theorem EL_succ_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (L : ℕ) (α : ℝ) :
    EL_t394 g b (L + 1) α = fD_t394 g b α * EL_t394 g b L (g * α) := by
  unfold EL_t394 fD_t394
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [show g ^ (L + 1) = g * g ^ L by rw [pow_succ, mul_comm]]
  rw [sum_range_mul_t394, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
  have hiff := md_add_mul (y := y) hg hb (Finset.mem_range.1 hx)
  by_cases h1 : x = b
  · subst h1
    have : ¬ NoDigit g x (x + g * y) := fun h => (hiff.1 h).1 rfl
    simp [this]
  · by_cases h2 : NoDigit g b y
    · have : NoDigit g b (x + g * y) := hiff.2 ⟨h1, h2⟩
      simp only [this, h1, h2, if_true, ne_eq, not_false_eq_true]
      rw [← eC_add]; congr 1; push_cast; ring
    · have : ¬ NoDigit g b (x + g * y) := fun h => h2 (hiff.1 h).2
      simp [this, h2]

theorem ELd_succ_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (L : ℕ) (α : ℝ) :
    ELd_t394 g b (L + 1) α =
      (∑ d ∈ (range g).filter (fun d => d ≠ b), (2 * (π : ℂ) * Complex.I * (d : ℂ)) * eC (d * α)) *
        EL_t394 g b L (g * α) +
      fD_t394 g b α * ((g : ℂ) * ELd_t394 g b L (g * α)) := by
  have h1 := hasDerivAt_EL_t394 g b (L + 1) α
  have hfun : EL_t394 g b (L + 1) = fun x => fD_t394 g b x * EL_t394 g b L (g * x) := by
    funext x; exact EL_succ_t394 hg hb L x
  rw [hfun] at h1
  have hfD : HasDerivAt (fD_t394 g b)
      (∑ d ∈ (range g).filter (fun d => d ≠ b), (2 * (π : ℂ) * Complex.I * (d : ℂ)) * eC (d * α)) α := by
    unfold fD_t394
    exact HasDerivAt.fun_sum fun d _ => hasDerivAt_eC_mul_t394 d α
  have hELg : HasDerivAt (fun x : ℝ => EL_t394 g b L (g * x))
      ((g : ℂ) * ELd_t394 g b L (g * α)) α := by
    have hmul : HasDerivAt (fun x : ℝ => (g : ℝ) * x) (g : ℝ) α := by
      simpa using (hasDerivAt_id α).const_mul (g : ℝ)
    have hc := (hasDerivAt_EL_t394 g b L (g * α)).scomp α hmul
    simpa [Function.comp_def, Complex.real_smul] using hc
  exact h1.unique (hfD.mul hELg)

theorem norm_eC_sub_one_t394 (θ : ℝ) : ‖eC θ - 1‖ = 2 * |Real.sin (π * θ)| := by
  have : eC θ = Complex.exp (Complex.I * ((2 * π * θ : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num; congr 2; ring

theorem sum_norm_fD_le_t394 {g b : ℕ} (hg : 2 ≤ g) (hbg : b < g) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∑ c ∈ range g, ‖fD_t394 g b ((β + c) / g)‖ ≤ g * (Real.log g + 4) := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0 : ℝ) < g := by linarith
  have hinv_sin : ∀ x : ℝ, 0 < x → x < 1 → 1 / Real.sin (π * x) ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
    intro x h0 h1
    have hA : 0 < 1 / (2 * x) := by positivity
    have hB : 0 < 1 / (2 * (1 - x)) := div_pos one_pos (by linarith)
    rcases le_or_gt x (1 / 2) with hx | hx
    · have hs : 2 * x ≤ Real.sin (π * x) := by
        have := Real.mul_le_sin (x := π * x) (by positivity) (by nlinarith [Real.pi_pos])
        have e : 2 / π * (π * x) = 2 * x := by field_simp
        linarith
      linarith [one_div_le_one_div_of_le (by positivity) hs]
    · have hs : 2 * (1 - x) ≤ Real.sin (π * x) := by
        have e1 : Real.sin (π * x) = Real.sin (π * (1 - x)) := by
          rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
        have := Real.mul_le_sin (x := π * (1 - x)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have e : 2 / π * (π * (1 - x)) = 2 * (1 - x) := by field_simp
        linarith
      linarith [one_div_le_one_div_of_le (by nlinarith) hs]
  have hG_inv : ∀ θ : ℝ, 0 < θ → θ < 1 → ‖∑ d ∈ range g, eC (d * θ)‖ ≤ 1 / Real.sin (π * θ) := by
    intro θ h0 h1
    have hs : 0 < Real.sin (π * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hne : eC θ - 1 ≠ 0 := by
      intro h; have := norm_eC_sub_one_t394 θ; rw [h, norm_zero, abs_of_pos hs] at this; linarith
    have hz : eC θ ≠ 1 := fun h => hne (by rw [h, sub_self])
    simp_rw [eC_nat_mul_t394]
    rw [geom_sum_eq hz, norm_div, norm_eC_sub_one_t394, abs_of_pos hs,
      div_le_div_iff₀ (by positivity) hs]
    have h2 : ‖eC θ ^ g - 1‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_pow, norm_eC_t394]; simp; norm_num
    nlinarith
  have h1 : ∀ c ∈ range g, ‖fD_t394 g b ((β + c) / g)‖ ≤
      ((if c = 0 then (g : ℝ) else 0) + (if c = g - 1 then (g : ℝ) else 0) +
        (g : ℝ) / 2 * (1 / (c : ℝ)) + (g : ℝ) / 2 * (1 / ((g - 1 - c : ℕ) : ℝ))) + 1 := by
    intro c hc
    have hsplit : fD_t394 g b ((β + c) / g) = (∑ d ∈ range g, eC (d * ((β + c) / g))) - eC (b * ((β + c) / g)) := by
      unfold fD_t394; rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_range.2 hbg)]
    rw [hsplit]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_eC_t394]
    have htriv : ‖∑ d ∈ range g, eC (d * ((β + c) / g))‖ ≤ g := by
      refine le_trans (norm_sum_le _ _) ?_; simp [norm_eC_t394]
    have hnn1 : 0 ≤ (g : ℝ) / 2 * (1 / (c : ℝ)) := by positivity
    have hnn2 : 0 ≤ (g : ℝ) / 2 * (1 / ((g - 1 - c : ℕ) : ℝ)) := by positivity
    by_cases h0 : c = 0
    · subst h0; simp only [↓reduceIte]; split_ifs <;> linarith
    by_cases hlast : c = g - 1
    · subst hlast; simp only [h0, ↓reduceIte]; linarith
    simp only [h0, hlast, ↓reduceIte, zero_add]
    have hc_lt : c < g := Finset.mem_range.1 hc
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 h0)
    have hcgR : (c : ℝ) + 2 ≤ g := by exact_mod_cast (show c + 2 ≤ g by omega)
    have hcast : ((g - 1 - c : ℕ) : ℝ) = (g : ℝ) - 1 - c := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hcast]
    set x := (β + c) / g with hx
    have hx0 : 0 < x := by rw [hx]; positivity
    have hx1 : x < 1 := by rw [hx, div_lt_one hgp]; linarith
    have hxc : (c : ℝ) / g ≤ x := by rw [hx]; exact div_le_div_of_nonneg_right (by linarith) hgp.le
    have hxc' : ((g : ℝ) - 1 - c) / g ≤ 1 - x := by rw [hx]; field_simp; linarith
    have hb := le_trans (hG_inv x hx0 hx1) (hinv_sin x hx0 hx1)
    have e1 : 1 / (2 * x) ≤ (g : ℝ) / 2 * (1 / (c : ℝ)) := by
      rw [show (g : ℝ) / 2 * (1 / (c : ℝ)) = (g : ℝ) / (2 * c) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ hgp] at hxc; nlinarith
    have e2 : 1 / (2 * (1 - x)) ≤ (g : ℝ) / 2 * (1 / ((g : ℝ) - 1 - c)) := by
      have hpos : 0 < (g : ℝ) - 1 - c := by linarith
      rw [show (g : ℝ) / 2 * (1 / ((g : ℝ) - 1 - c)) = (g : ℝ) / (2 * ((g : ℝ) - 1 - c)) by field_simp,
        div_le_div_iff₀ (by nlinarith) (by positivity)]
      rw [div_le_iff₀ hgp] at hxc'; nlinarith
    linarith
  refine le_trans (Finset.sum_le_sum h1) ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Finset.sum_ite_eq' (range g) 0 (fun _ => (g : ℝ)),
    Finset.sum_ite_eq' (range g) (g - 1) (fun _ => (g : ℝ)), ← Finset.mul_sum, ← Finset.mul_sum]
  have hr : ∑ c ∈ range g, (1 : ℝ) / ((g - 1 - c : ℕ) : ℝ) = ∑ c ∈ range g, (1 : ℝ) / (c : ℝ) :=
    Finset.sum_range_reflect (fun c => (1 : ℝ) / (c : ℝ)) g
  rw [hr]
  have h0 : (0 : ℕ) ∈ range g := Finset.mem_range.2 (by omega)
  have hg1 : g - 1 ∈ range g := Finset.mem_range.2 (by omega)
  simp only [h0, hg1, ↓reduceIte]
  have hs : ∑ c ∈ range g, (1 : ℝ) / c ≤ 1 + Real.log g := by
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = ((harmonic n : ℚ) : ℝ) := by
      unfold harmonic; push_cast; simp [one_div]
    simp only [Nat.cast_zero, div_zero, add_zero]; rw [e]
    refine le_trans (harmonic_le_one_add_log n) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · linarith [Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith : (n : ℝ) ≤ (n + 1 : ℕ))]
  nlinarith

theorem integral_mul_comp_le_t394 {g : ℕ} (hg : 1 ≤ g) (h k : ℝ → ℝ) (hh : Continuous h)
    (hk : Continuous k) (hk0 : ∀ x, 0 ≤ k x) (hkper : Function.Periodic k 1) {D : ℝ}
    (hD : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∑ c ∈ range g, h ((β + c) / g) ≤ g * D) :
    ∫ α in (0 : ℝ)..1, h α * k (g * α) ≤ D * ∫ β in (0 : ℝ)..1, k β := by
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  set F : ℝ → ℝ := fun α => h α * k (g * α) with hFdef
  have hF : Continuous F := hh.mul (hk.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ α in (0 : ℝ)..1, F α =
      ∑ c ∈ range g, ∫ α in ((c : ℝ) / g)..(((c + 1 : ℕ) : ℝ) / g), F α := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun c : ℕ => (c : ℝ) / g) (fun _ _ => hF.intervalIntegrable _ _)]
    simp [hgp.ne']
  have hpiece : ∀ c : ℕ, ∫ α in ((c : ℝ) / g)..(((c + 1 : ℕ) : ℝ) / g), F α =
      (1 / (g : ℝ)) * ∫ β in (0 : ℝ)..1, h ((β + c) / g) * k β := by
    intro c
    have e1 : (fun β : ℝ => h ((β + c) / g) * k β) = fun β => F ((β + c) / g) := by
      funext β; simp only [hFdef]; congr 1
      rw [mul_div_cancel₀ _ hgp.ne']
      have := hkper.nat_mul c β; simp only [mul_one] at this; rw [this]
    rw [e1, intervalIntegral.integral_comp_add_right (fun y => F (y / g)),
      intervalIntegral.integral_comp_div F hgp.ne']
    rw [smul_eq_mul, ← mul_assoc, one_div_mul_cancel hgp.ne', one_mul]
    push_cast; ring_nf
  show ∫ α in (0 : ℝ)..1, F α ≤ _
  rw [hsplit]; simp_rw [hpiece]
  have hsum : ∑ c ∈ range g, ∫ β in (0 : ℝ)..1, h ((β + c) / g) * k β =
      ∫ β in (0 : ℝ)..1, ∑ c ∈ range g, h ((β + c) / g) * k β := by
    rw [intervalIntegral.integral_finsetSum]
    intro c _
    exact ((hh.comp ((continuous_id.add continuous_const).div_const _)).mul hk).intervalIntegrable _ _
  rw [← Finset.mul_sum, hsum]; simp_rw [← Finset.sum_mul]
  have hmono : ∫ β in (0 : ℝ)..1, (∑ c ∈ range g, h ((β + c) / g)) * k β ≤
      ∫ β in (0 : ℝ)..1, (g * D) * k β := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact ((continuous_finset_sum _ fun c _ =>
        hh.comp ((continuous_id.add continuous_const).div_const _)).mul hk).intervalIntegrable _ _
    · exact (continuous_const.mul hk).intervalIntegrable _ _
    · intro β hβ; exact mul_le_mul_of_nonneg_right (hD β hβ) (hk0 β)
  rw [intervalIntegral.integral_const_mul] at hmono
  calc 1 / (g : ℝ) * ∫ β in (0 : ℝ)..1, (∑ c ∈ range g, h ((β + c) / g)) * k β
      ≤ 1 / (g : ℝ) * ((g * D) * ∫ β in (0 : ℝ)..1, k β) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = D * ∫ β in (0 : ℝ)..1, k β := by field_simp

theorem periodic_EL_t394 (g b L : ℕ) : Function.Periodic (fun α => ‖EL_t394 g b L α‖) 1 := by
  intro α
  unfold EL_t394
  apply congrArg norm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_add, mul_one, eC_add]
  have := eC_int m; push_cast at this; rw [this, mul_one]

theorem periodic_ELd_t394 (g b L : ℕ) : Function.Periodic (fun α => ‖ELd_t394 g b L α‖) 1 := by
  intro α
  unfold ELd_t394
  apply congrArg norm
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [mul_add, mul_one, eC_add]
  have := eC_int m; push_cast at this; rw [this, mul_one]

theorem continuous_EL_t394 (g b L : ℕ) : Continuous (EL_t394 g b L) := by
  unfold EL_t394
  exact continuous_finset_sum _ fun m _ => continuous_eC.comp (continuous_const.mul continuous_id)

theorem continuous_ELd_t394 (g b L : ℕ) : Continuous (ELd_t394 g b L) := by
  unfold ELd_t394
  exact continuous_finset_sum _ fun m _ =>
    continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))

theorem int_EL_le_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (hbg : b < g) (L : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖EL_t394 g b L α‖ ≤ (Real.log g + 4) ^ L := by
  induction L with
  | zero =>
    have h0 : ∀ α, ‖EL_t394 g b 0 α‖ = 1 := by
      intro α; unfold EL_t394
      have : (range (g ^ 0)).filter (NoDigit g b) = {0} := by
        ext m; simp only [pow_zero, mem_filter, mem_range, mem_singleton]
        exact ⟨fun h => by omega, fun h => by subst h; exact ⟨by omega, md_zero g b⟩⟩
      rw [this, Finset.sum_singleton]; simp [eC]
    simp [h0]
  | succ L ih =>
    have hrew : (fun α => ‖EL_t394 g b (L + 1) α‖) =
        fun α => ‖fD_t394 g b α‖ * ‖EL_t394 g b L (g * α)‖ := by
      funext α; rw [EL_succ_t394 hg hb L α, norm_mul]
    rw [hrew]
    have hcv := integral_mul_comp_le_t394 (g := g) (by omega)
      (fun α => ‖fD_t394 g b α‖) (fun α => ‖EL_t394 g b L α‖)
      (continuous_finset_sum _ fun d _ => continuous_eC.comp (continuous_const.mul continuous_id)).norm
      (continuous_EL_t394 g b L).norm (fun _ => norm_nonneg _) (periodic_EL_t394 g b L)
      (D := Real.log g + 4) (fun β hβ => sum_norm_fD_le_t394 hg hbg hβ.1 hβ.2)
    have hlog : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
    calc ∫ α in (0 : ℝ)..1, ‖fD_t394 g b α‖ * ‖EL_t394 g b L (g * α)‖
        ≤ (Real.log g + 4) * ∫ β in (0 : ℝ)..1, ‖EL_t394 g b L β‖ := hcv
      _ ≤ (Real.log g + 4) * (Real.log g + 4) ^ L := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (Real.log g + 4) ^ (L + 1) := by ring

theorem int_ELd_le_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (hbg : b < g) (L : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖ELd_t394 g b L α‖ ≤
      2 * π * (g : ℝ) ^ 2 * ((g : ℝ) ^ L - 1) * (Real.log g + 4) ^ L := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hlog : 0 ≤ Real.log g := Real.log_nonneg (by linarith)
  induction L with
  | zero =>
    have h0 : ∀ α, ‖ELd_t394 g b 0 α‖ = 0 := by
      intro α; unfold ELd_t394
      have : (range (g ^ 0)).filter (NoDigit g b) = {0} := by
        ext m; simp only [pow_zero, mem_filter, mem_range, mem_singleton]
        exact ⟨fun h => by omega, fun h => by subst h; exact ⟨by omega, md_zero g b⟩⟩
      rw [this, Finset.sum_singleton]; simp
    simp [h0]
  | succ L ih =>
    have hfDd_bound : ∀ α,
        ‖∑ d ∈ (range g).filter (fun d => d ≠ b), (2 * (π : ℂ) * Complex.I * (d : ℂ)) * eC (d * α)‖ ≤
          2 * π * (g : ℝ) ^ 2 := by
      intro α
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ d ∈ (range g).filter (fun d => d ≠ b),
          ‖(2 * (π : ℂ) * Complex.I * (d : ℂ)) * eC (d * α)‖ ≤ 2 * π * (g : ℝ) := by
        intro d hd
        have hdg : (d : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 (Finset.mem_filter.1 hd).1).le
        rw [norm_mul, norm_eC_t394, mul_one, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_I, mul_one, Complex.norm_natCast]
        nlinarith [Real.pi_pos]
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (((range g).filter (fun d => d ≠ b)).card : ℝ) ≤ g := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
      have h2pg : 0 ≤ 2 * π * (g : ℝ) := by positivity
      calc (((range g).filter (fun d => d ≠ b)).card : ℝ) * (2 * π * (g : ℝ))
          ≤ (g : ℝ) * (2 * π * (g : ℝ)) := mul_le_mul_of_nonneg_right hcard h2pg
        _ = 2 * π * (g : ℝ) ^ 2 := by ring
    have hpt : ∀ α, ‖ELd_t394 g b (L + 1) α‖ ≤
        (2 * π * (g : ℝ) ^ 2) * ‖EL_t394 g b L (g * α)‖ +
          (g : ℝ) * (‖fD_t394 g b α‖ * ‖ELd_t394 g b L (g * α)‖) := by
      intro α
      rw [ELd_succ_t394 hg hb L α]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := mul_le_mul_of_nonneg_right (hfDd_bound α) (norm_nonneg (EL_t394 g b L (g * α)))
      linarith
    have hc1 : Continuous (fun α => (2 * π * (g : ℝ) ^ 2) * ‖EL_t394 g b L (g * α)‖) :=
      continuous_const.mul ((continuous_EL_t394 g b L).norm.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun α => (g : ℝ) * (‖fD_t394 g b α‖ * ‖ELd_t394 g b L (g * α)‖)) :=
      continuous_const.mul (((continuous_finset_sum _ fun d _ =>
        continuous_eC.comp (continuous_const.mul continuous_id)).norm).mul
        ((continuous_ELd_t394 g b L).norm.comp (continuous_const.mul continuous_id)))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_ELd_t394 g b (L + 1)).norm.intervalIntegrable _ _)
      ((hc1.add hc2).intervalIntegrable _ _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hI1 : ∫ α in (0 : ℝ)..1, ‖EL_t394 g b L (g * α)‖ ≤ (Real.log g + 4) ^ L := by
      have hcv := integral_mul_comp_le_t394 (g := g) (by omega)
        (fun _ => (1 : ℝ)) (fun α => ‖EL_t394 g b L α‖) continuous_const
        (continuous_EL_t394 g b L).norm (fun _ => norm_nonneg _) (periodic_EL_t394 g b L)
        (D := 1) (fun _ _ => by simp)
      simp only [one_mul] at hcv
      exact le_trans hcv (int_EL_le_t394 hg hb hbg L)
    have hI2 : ∫ α in (0 : ℝ)..1, ‖fD_t394 g b α‖ * ‖ELd_t394 g b L (g * α)‖ ≤
        (Real.log g + 4) * (2 * π * (g : ℝ) ^ 2 * ((g : ℝ) ^ L - 1) * (Real.log g + 4) ^ L) := by
      have hcv := integral_mul_comp_le_t394 (g := g) (by omega)
        (fun α => ‖fD_t394 g b α‖) (fun α => ‖ELd_t394 g b L α‖)
        (continuous_finset_sum _ fun d _ => continuous_eC.comp (continuous_const.mul continuous_id)).norm
        (continuous_ELd_t394 g b L).norm (fun _ => norm_nonneg _) (periodic_ELd_t394 g b L)
        (D := Real.log g + 4) (fun β hβ => sum_norm_fD_le_t394 hg hbg hβ.1 hβ.2)
      exact le_trans hcv (mul_le_mul_of_nonneg_left ih (by linarith))
    have hA : 2 * π * (g : ℝ) ^ 2 * ∫ α in (0 : ℝ)..1, ‖EL_t394 g b L (g * α)‖ ≤
        2 * π * (g : ℝ) ^ 2 * (Real.log g + 4) ^ L :=
      mul_le_mul_of_nonneg_left hI1 (by positivity)
    have hB : (g : ℝ) * ∫ α in (0 : ℝ)..1, ‖fD_t394 g b α‖ * ‖ELd_t394 g b L (g * α)‖ ≤
        (g : ℝ) * ((Real.log g + 4) * (2 * π * (g : ℝ) ^ 2 * ((g : ℝ) ^ L - 1) * (Real.log g + 4) ^ L)) :=
      mul_le_mul_of_nonneg_left hI2 (by positivity)
    have hC : 0 ≤ 2 * π * (g : ℝ) ^ 2 * (Real.log g + 4) ^ L := by positivity
    have hgl : 1 + (g : ℝ) * (Real.log g + 4) * ((g : ℝ) ^ L - 1) ≤
        ((g : ℝ) ^ (L + 1) - 1) * (Real.log g + 4) := by
      rw [pow_succ]
      nlinarith
    have hcomb := mul_le_mul_of_nonneg_left hgl hC
    nlinarith

/-- Gallagher-Sobolev inequality on a single interval `(x₀ - δ, x₀ + δ]`. -/
theorem gallagher_sobolev_single_t394 {f f' : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f) (hf'c : Continuous f') :
    ‖f x₀‖ ≤ (1 / (2 * δ)) * (∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f x‖) +
      ∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f' x‖ := by
  have hle : x₀ - δ ≤ x₀ + δ := by linarith
  have hpt : ∀ x ∈ Set.Icc (x₀ - δ) (x₀ + δ),
      ‖f x₀‖ ≤ ‖f x‖ + ∫ t in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f' t‖ := by
    intro x hx
    have hdiff : f x₀ - f x = ∫ t in x..x₀, f' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hf'c.intervalIntegrable _ _)).symm
    have hsub_le : ‖f x₀ - f x‖ ≤ ∫ t in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f' t‖ := by
      rw [hdiff]
      rcases le_or_gt x x₀ with hxx₀ | hx₀x
      · refine le_trans (intervalIntegral.norm_integral_le_integral_norm hxx₀) ?_
        rw [intervalIntegral.integral_of_le hxx₀]
        refine MeasureTheory.setIntegral_mono_set (hf'c.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, le_trans ht.2 (by linarith)⟩)
      · rw [intervalIntegral.integral_symm, norm_neg]
        refine le_trans (intervalIntegral.norm_integral_le_integral_norm hx₀x.le) ?_
        rw [intervalIntegral.integral_of_le hx₀x.le]
        refine MeasureTheory.setIntegral_mono_set (hf'c.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt (by linarith) ht.1, le_trans ht.2 hx.2⟩)
    have htri := norm_add_le (f x) (f x₀ - f x)
    rw [add_sub_cancel] at htri
    linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) hle (continuous_const.intervalIntegrable _ _)
    ((hfc.norm.intervalIntegrable _ _).add (continuous_const.intervalIntegrable _ _)) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hle, smul_eq_mul, smul_eq_mul,
    show x₀ + δ - (x₀ - δ) = 2 * δ by ring] at hint
  have h2δ : 0 < 2 * δ := by positivity
  rw [show (1 / (2 * δ)) * (∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f x‖) +
      ∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f' x‖ =
      ((∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f x‖) +
        (2 * δ) * ∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), ‖f' x‖) / (2 * δ) by field_simp]
  rw [le_div_iff₀ h2δ]
  linarith

/-- Dyadic sum of `|E_L(r/q)|` over `Q₀ < q ≤ 2 Q₀`, `1 ≤ r < q`, `(r, q) = 1`. -/
theorem sum_coprime_EL_le_t394 {g b L Q₀ : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (hbg : b < g)
    (hQ₀ : 1 ≤ Q₀) :
    ∑ q ∈ Ioc Q₀ (2 * Q₀), ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
      ‖EL_t394 g b L ((r : ℝ) / q)‖ ≤
      (4 * (Q₀ : ℝ) ^ 2 + 2 * π * (g : ℝ) ^ 2 * (g : ℝ) ^ L) * (Real.log g + 4) ^ L := by
  set S := (Ioc Q₀ (2 * Q₀)).sigma (fun q => (Ico 1 q).filter (fun r => Nat.Coprime r q))
  set δ : ℝ := 1 / (8 * (Q₀ : ℝ) ^ 2)
  have hQ₀R : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hδ : 0 < δ := by positivity
  set J : (Σ _ : ℕ, ℕ) → Set ℝ := fun p => Set.Ioc ((p.2 : ℝ) / p.1 - δ) ((p.2 : ℝ) / p.1 + δ)
  have hsub01 : ∀ p ∈ S, J p ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro p hp x hx
    simp only [S, mem_sigma, mem_Ioc, mem_filter, mem_Ico] at hp
    obtain ⟨⟨hqlo, hqhi⟩, ⟨hr1, hrq⟩, _⟩ := hp
    have hqR : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
    have hqhiR : (p.1 : ℝ) ≤ 2 * Q₀ := by exact_mod_cast hqhi
    have h1 : 1 / (2 * (Q₀ : ℝ)) ≤ (p.2 : ℝ) / p.1 := by
      rw [div_le_div_iff₀ (by positivity) hqR]
      have hr1R : (1 : ℝ) ≤ p.2 := by exact_mod_cast hr1
      nlinarith
    have h2 : (p.2 : ℝ) / p.1 ≤ 1 - 1 / (2 * (Q₀ : ℝ)) := by
      have hrle : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast (show p.2 + 1 ≤ p.1 by omega)
      have hdiv : 1 / (2 * (Q₀ : ℝ)) ≤ 1 / (p.1 : ℝ) := one_div_le_one_div_of_le hqR hqhiR
      have : (p.2 : ℝ) / p.1 ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hqR]; exact hrle
      linarith
    have hδle : δ ≤ 1 / (2 * (Q₀ : ℝ)) := by
      unfold δ; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Σ _ : ℕ, ℕ)) J := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, S, mem_sigma, mem_Ioc, mem_filter, mem_Ico] at hp₁ hp₂
    obtain ⟨⟨_, hq1hi⟩, ⟨_, _⟩, hcop1⟩ := hp₁
    obtain ⟨⟨_, hq2hi⟩, ⟨_, _⟩, hcop2⟩ := hp₂
    have hq1p : (0 : ℝ) < p₁.1 := by exact_mod_cast (show 0 < p₁.1 by omega)
    have hq2p : (0 : ℝ) < p₂.1 := by exact_mod_cast (show 0 < p₂.1 by omega)
    have hfrac_ne : (p₁.2 : ℝ) / p₁.1 ≠ (p₂.2 : ℝ) / p₂.1 := by
      intro heq
      have hmul : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by
        have : (p₁.2 : ℝ) * p₂.1 = (p₂.2 : ℝ) * p₁.1 := by
          rw [div_eq_div_iff hq1p.ne' hq2p.ne'] at heq; exact heq
        exact_mod_cast this
      have h1 : p₁.1 ∣ p₂.1 := (Nat.Coprime.symm hcop1).dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
      have h2 : p₂.1 ∣ p₁.1 := (Nat.Coprime.symm hcop2).dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
      have hqeq : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2
      have hreq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.1) (by rw [← hqeq] at hmul; exact hmul)
      cases p₁; cases p₂; simp only at hqeq hreq; subst hqeq; subst hreq; exact hne rfl
    have hsep : 2 * δ ≤ |(p₁.2 : ℝ) / p₁.1 - (p₂.2 : ℝ) / p₂.1| := by
      have hneZ : (p₁.2 : ℤ) * p₂.1 - (p₂.2 : ℤ) * p₁.1 ≠ 0 := by
        intro h0
        apply hfrac_ne
        rw [div_eq_div_iff hq1p.ne' hq2p.ne']
        have : ((p₁.2 : ℤ) * p₂.1 : ℝ) = ((p₂.2 : ℤ) * p₁.1 : ℝ) := by exact_mod_cast (sub_eq_zero.1 h0)
        push_cast at this; exact this
      have habs1 : (1 : ℝ) ≤ |(p₁.2 : ℝ) * p₂.1 - (p₂.2 : ℝ) * p₁.1| := by
        have h1 : (1 : ℤ) ≤ |(p₁.2 : ℤ) * p₂.1 - (p₂.2 : ℤ) * p₁.1| := Int.one_le_abs hneZ
        have h2 : (1 : ℝ) ≤ ((|(p₁.2 : ℤ) * p₂.1 - (p₂.2 : ℤ) * p₁.1| : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; exact h2
      have hsub_eq : |(p₁.2 : ℝ) / p₁.1 - (p₂.2 : ℝ) / p₂.1| =
          |(p₁.2 : ℝ) * p₂.1 - (p₂.2 : ℝ) * p₁.1| / ((p₁.1 : ℝ) * p₂.1) := by
        rw [div_sub_div _ _ hq1p.ne' hq2p.ne', abs_div, abs_of_pos (mul_pos hq1p hq2p)]
        congr 2; ring
      rw [hsub_eq]
      have hq12 : (p₁.1 : ℝ) * p₂.1 ≤ 4 * (Q₀ : ℝ) ^ 2 := by
        have h1 : (p₁.1 : ℝ) ≤ 2 * Q₀ := by exact_mod_cast hq1hi
        have h2 : (p₂.1 : ℝ) ≤ 2 * Q₀ := by exact_mod_cast hq2hi
        nlinarith
      have h2δ : 2 * δ = 1 / (4 * (Q₀ : ℝ) ^ 2) := by unfold δ; ring
      rw [h2δ]
      calc 1 / (4 * (Q₀ : ℝ) ^ 2) ≤ 1 / ((p₁.1 : ℝ) * p₂.1) :=
            one_div_le_one_div_of_le (mul_pos hq1p hq2p) hq12
        _ ≤ |(p₁.2 : ℝ) * p₂.1 - (p₂.2 : ℝ) * p₁.1| / ((p₁.1 : ℝ) * p₂.1) :=
            div_le_div_of_nonneg_right habs1 (mul_pos hq1p hq2p).le
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases le_total ((p₁.2 : ℝ) / p₁.1) ((p₂.2 : ℝ) / p₂.1) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)] at hsep; linarith [hx₁.2, hx₂.1]
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at hsep; linarith [hx₁.1, hx₂.2]
  have hsum_int : ∀ (F : ℝ → ℝ), Continuous F → (∀ x, 0 ≤ F x) →
      ∑ p ∈ S, ∫ x in J p, F x ≤ ∫ x in (0 : ℝ)..1, F x := by
    intro F hFc hF0
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hbi := MeasureTheory.integral_biUnion_finset (μ := volume) S (fun p _ => measurableSet_Ioc) hdisj
      (f := F) (fun p hp => (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set (hsub01 p hp))
    rw [← hbi]
    refine MeasureTheory.setIntegral_mono_set (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ hF0) (Eventually.of_forall fun x hx => ?_)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact hsub01 p hp hxp
  rw [Finset.sum_sigma']
  have hgs : ∀ p ∈ S, ‖EL_t394 g b L ((p.2 : ℝ) / p.1)‖ ≤
      (4 * (Q₀ : ℝ) ^ 2) * (∫ x in J p, ‖EL_t394 g b L x‖) +
        ∫ x in J p, ‖ELd_t394 g b L x‖ := by
    intro p _
    have h := gallagher_sobolev_single_t394 hδ (hasDerivAt_EL_t394 g b L)
      (continuous_EL_t394 g b L) (continuous_ELd_t394 g b L) (x₀ := (p.2 : ℝ) / p.1)
    have h12 : 1 / (2 * δ) = 4 * (Q₀ : ℝ) ^ 2 := by unfold δ; field_simp; ring
    rwa [h12] at h
  refine le_trans (Finset.sum_le_sum hgs) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hI1 := hsum_int (fun x => ‖EL_t394 g b L x‖) (continuous_EL_t394 g b L).norm (fun _ => norm_nonneg _)
  have hI2 := hsum_int (fun x => ‖ELd_t394 g b L x‖) (continuous_ELd_t394 g b L).norm (fun _ => norm_nonneg _)
  have hE1 := le_trans hI1 (int_EL_le_t394 hg hb hbg L)
  have hE2 := le_trans hI2 (int_ELd_le_t394 hg hb hbg L)
  have hE2' : 2 * π * (g : ℝ) ^ 2 * ((g : ℝ) ^ L - 1) * (Real.log g + 4) ^ L ≤
      2 * π * (g : ℝ) ^ 2 * (g : ℝ) ^ L * (Real.log g + 4) ^ L := by
    have h1 : 0 ≤ 2 * π * (g : ℝ) ^ 2 * (Real.log g + 4) ^ L := by
      have : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
      positivity
    nlinarith
  have hQ0nn : 0 ≤ 4 * (Q₀ : ℝ) ^ 2 := by positivity
  nlinarith

theorem md_add_pow_mul_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) :
    ∀ L v u : ℕ, v < g ^ L → (NoDigit g b (v + g ^ L * u) ↔ NoDigit g b v ∧ NoDigit g b u) := by
  intro L
  induction L with
  | zero =>
    intro v u hv
    have hv0 : v = 0 := by simpa using hv
    subst hv0; simp [md_zero]
  | succ L ih =>
    intro v u hv
    have hg0 : 0 < g := by omega
    set v0 := v % g
    set v1 := v / g
    have hv_eq : v = v0 + g * v1 := by rw [add_comm]; exact (Nat.div_add_mod v g).symm
    have hv0_lt : v0 < g := Nat.mod_lt v hg0
    have hv1_lt : v1 < g ^ L := by
      rw [Nat.div_lt_iff_lt_mul hg0]; rwa [← pow_succ]
    have h1 : v + g ^ (L + 1) * u = v0 + g * (v1 + g ^ L * u) := by
      rw [hv_eq, pow_succ']; ring
    rw [h1, md_add_mul hg hb hv0_lt, ih v1 u hv1_lt]
    conv_rhs => rw [hv_eq, md_add_mul hg hb hv0_lt]
    tauto

theorem card_noDigit_range_pow_t394 {g b : ℕ} (hg : 2 ≤ g) (hb : 1 ≤ b) (hbg : b < g) (L : ℕ) :
    ((range (g ^ L)).filter (NoDigit g b)).card = (g - 1) ^ L := by
  induction L with
  | zero =>
    have : (range (g ^ 0)).filter (NoDigit g b) = {0} := by
      ext m; simp only [pow_zero, mem_filter, mem_range, mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; exact ⟨by omega, md_zero g b⟩⟩
    rw [this]; simp
  | succ L ih =>
    have hbij : ((range (g ^ (L + 1))).filter (NoDigit g b)).card =
        (((range g).filter (fun d => d ≠ b)) ×ˢ ((range (g ^ L)).filter (NoDigit g b))).card := by
      refine Finset.card_bij (fun m _ => (m % g, m / g)) (fun m hm => ?_)
        (fun m₁ _ m₂ _ heq => ?_) (fun p hp => ?_)
      · simp only [mem_filter, mem_range, mem_product] at hm ⊢
        have hg0 : 0 < g := by omega
        have hm0 : m % g < g := Nat.mod_lt m hg0
        have hm1 : m / g < g ^ L := by rw [Nat.div_lt_iff_lt_mul hg0, ← pow_succ]; exact hm.1
        have hmd := (md_add_mul hg hb hm0).1 (by rw [add_comm, Nat.div_add_mod]; exact hm.2)
        exact ⟨⟨hm0, hmd.1⟩, ⟨hm1, hmd.2⟩⟩
      · have h1 : m₁ % g = m₂ % g := congrArg Prod.fst heq
        have h2 : m₁ / g = m₂ / g := congrArg Prod.snd heq
        calc m₁ = g * (m₁ / g) + m₁ % g := (Nat.div_add_mod m₁ g).symm
          _ = g * (m₂ / g) + m₂ % g := by rw [h1, h2]
          _ = m₂ := Nat.div_add_mod m₂ g
      · simp only [mem_product, mem_filter, mem_range] at hp
        obtain ⟨⟨hp1, hpb⟩, ⟨hp2, hpn⟩⟩ := hp
        refine ⟨p.1 + g * p.2, ?_, ?_⟩
        · simp only [mem_filter, mem_range]
          refine ⟨?_, (md_add_mul hg hb hp1).2 ⟨hpb, hpn⟩⟩
          rw [pow_succ']
          have : p.2 + 1 ≤ g ^ L := hp2
          nlinarith
        · ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1]
          · simp [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hp1]
    rw [hbij, Finset.card_product, ih]
    have hcard_d : ((range g).filter (fun d => d ≠ b)).card = g - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_range.2 hbg), Finset.card_range]
    rw [hcard_d, pow_succ']

/-- Block factorization of `∑_{n ∈ starSet} e(nα)` into `EL_t394 g b L α` plus boundary error. -/
theorem norm_sum_starSet_block_le_t394 {g b k L : ℕ} (hg : 2 ≤ g) (hb : 2 ≤ b) (hbg : b < g)
    {H : ℝ} (hH1 : 1 ≤ H) (hHX : H < ((g ^ k : ℕ) : ℝ)) (α : ℝ) :
    ‖∑ n ∈ starSet g b (g ^ k) H, eC (n * α)‖ ≤
      2 * ((starSet g b (g ^ k) H).card : ℝ) / ((g : ℝ) - 1) ^ L * ‖EL_t394 g b L α‖ +
        2 * ((g : ℝ) - 1) ^ L := by
  set M := ⌊H⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hH1)
  have hMk : M < g ^ k := (Nat.floor_lt (by linarith)).2 hHX
  have hstar_eq : starSet g b (g ^ k) H =
      ((Ioc 0 M).filter (NoDigit g b)).map (addLeftEmbedding (g ^ k)) := by
    have hS : ∀ m, m ≤ M → (NoDigit g b (g ^ k + m) ↔ NoDigit g b m) :=
      fun m hm => md_pow_add hg hb k m (by omega)
    ext n
    simp only [starSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨n - g ^ k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [← hS _ (by omega), show g ^ k + (n - g ^ k) = n by omega]; exact h3
    · rintro ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (hS m h2).2 h3⟩
  have hcard_pos : 1 ≤ (starSet g b (g ^ k) H).card := by
    rw [hstar_eq, Finset.card_map]
    refine Finset.card_pos.2 ⟨1, ?_⟩
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨by omega, hM1⟩, ?_⟩
    have h1 := (md_add_mul (x := 1) (y := 0) hg (by omega) (by omega)).2 ⟨by omega, md_zero g b⟩
    simpa using h1
  rw [hstar_eq, Finset.sum_map]
  simp only [addLeftEmbedding_apply]
  have efact : ∀ m : ℕ, eC (((g ^ k + m : ℕ) : ℝ) * α) =
      eC (((g ^ k : ℕ) : ℝ) * α) * eC (m * α) := by
    intro m; rw [← eC_add]; congr 1; push_cast; ring
  simp_rw [efact]
  rw [← Finset.mul_sum, norm_mul, norm_eC_t394, one_mul]
  -- Write `Ioc 0 M` via `range (M + 1)` minus `{0}`
  have h0_eq : (∑ m ∈ (Ioc 0 M).filter (NoDigit g b), eC (m * α)) =
      (∑ m ∈ (range (M + 1)).filter (NoDigit g b), eC (m * α)) - 1 := by
    have hset : (range (M + 1)).filter (NoDigit g b) =
        insert 0 ((Ioc 0 M).filter (NoDigit g b)) := by
      ext m; simp only [mem_filter, mem_range, mem_insert, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; rcases Nat.eq_zero_or_pos m with rfl | hp
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hp, by omega⟩, h2⟩
      · rintro (rfl | ⟨⟨_, _⟩, h3⟩)
        · exact ⟨by omega, md_zero g b⟩
        · exact ⟨by omega, h3⟩
    rw [hset, Finset.sum_insert (by simp only [mem_filter, mem_Ioc]; omega)]
    have : eC (((0 : ℕ) : ℝ) * α) = 1 := by simp [eC]
    rw [this]; ring
  rw [h0_eq]
  -- Split `range (M + 1)` into `U * g^L` full blocks and remainder `R < g^L`
  have hgL_pos : 0 < g ^ L := pow_pos (by omega) L
  set U := (M + 1) / g ^ L
  set R := (M + 1) % g ^ L
  have hM1_eq : M + 1 = g ^ L * U + R := (Nat.div_add_mod (M + 1) (g ^ L)).symm
  have hR_lt : R < g ^ L := Nat.mod_lt _ hgL_pos
  have hsplit_sum : (∑ m ∈ (range (M + 1)).filter (NoDigit g b), eC (m * α)) =
      (∑ u ∈ (range U).filter (NoDigit g b), eC ((u : ℝ) * (g ^ L * α))) * EL_t394 g b L α +
      ∑ v ∈ (range R).filter (fun v => NoDigit g b (v + g ^ L * U)),
        eC (((v + g ^ L * U : ℕ) : ℝ) * α) := by
    rw [Finset.sum_filter, hM1_eq, Finset.sum_range_add]
    congr 1
    · rw [sum_range_mul_t394]
      unfold EL_t394
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
      have hiff := md_add_pow_mul_t394 (b := b) hg (by omega) L v u (Finset.mem_range.1 hv)
      by_cases h1 : NoDigit g b u <;> by_cases h2 : NoDigit g b v
      · have h3 : NoDigit g b (v + g ^ L * u) := hiff.2 ⟨h2, h1⟩
        simp only [h1, h2, h3, ↓reduceIte]
        rw [← eC_add]; congr 1; push_cast; ring
      · have h3 : ¬ NoDigit g b (v + g ^ L * u) := fun h => h2 (hiff.1 h).1
        simp [h1, h2, h3]
      · have h3 : ¬ NoDigit g b (v + g ^ L * u) := fun h => h1 (hiff.1 h).2
        simp [h1, h2, h3]
      · have h3 : ¬ NoDigit g b (v + g ^ L * u) := fun h => h1 (hiff.1 h).2
        simp [h1, h2, h3]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by rw [add_comm]
  rw [hsplit_sum]
  have hgR2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgm1_pos : (0 : ℝ) < ((g : ℝ) - 1) ^ L := pow_pos (by linarith) L
  have hgm1_ge1 : (1 : ℝ) ≤ ((g : ℝ) - 1) ^ L := one_le_pow₀ (by linarith)
  -- Bound the number of full blocks `U`
  have hU_card : (((range U).filter (NoDigit g b)).card : ℝ) ≤
      2 * ((starSet g b (g ^ k) H).card : ℝ) / ((g : ℝ) - 1) ^ L := by
    have hprod_card : ((range U).filter (NoDigit g b)).card * (g - 1) ^ L ≤
        (starSet g b (g ^ k) H).card + 1 := by
      rw [← card_noDigit_range_pow_t394 hg (by omega) hbg L]
      have hprod_eq : (((range U).filter (NoDigit g b)) ×ˢ ((range (g ^ L)).filter (NoDigit g b))).card =
          ((range (g ^ L * U)).filter (NoDigit g b)).card := by
        refine Finset.card_bij (fun p _ => p.2 + g ^ L * p.1) (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun m hm => ?_)
        · simp only [mem_product, mem_filter, mem_range] at hp ⊢
          obtain ⟨⟨hu, hnu⟩, ⟨hv, hnv⟩⟩ := hp
          refine ⟨?_, (md_add_pow_mul_t394 hg (by omega) L p.2 p.1 hv).2 ⟨hnv, hnu⟩⟩
          have : p.1 + 1 ≤ U := hu
          nlinarith
        · simp only [mem_product, mem_filter, mem_range] at hp₁ hp₂
          have h1 : p₁.2 = p₂.2 := by
            have := congrArg (· % g ^ L) heq
            simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₁.2.1, Nat.mod_eq_of_lt hp₂.2.1] at this
            exact this
          have h2 : p₁.1 = p₂.1 := by
            have := congrArg (· / g ^ L) heq
            simp only [Nat.add_mul_div_left _ _ hgL_pos, Nat.div_eq_of_lt hp₁.2.1, Nat.div_eq_of_lt hp₂.2.1, zero_add] at this
            exact this
          exact Prod.ext h2 h1
        · simp only [mem_filter, mem_range] at hm
          refine ⟨(m / g ^ L, m % g ^ L), ?_, ?_⟩
          · simp only [mem_product, mem_filter, mem_range]
            have hmv : m % g ^ L < g ^ L := Nat.mod_lt m hgL_pos
            have hmu : m / g ^ L < U := (Nat.div_lt_iff_lt_mul hgL_pos).2 (by rw [mul_comm]; exact hm.1)
            have hmd := (md_add_pow_mul_t394 (b := b) hg (by omega) L (m % g ^ L) (m / g ^ L) hmv).1
              (by rw [add_comm, Nat.div_add_mod]; exact hm.2)
            exact ⟨⟨hmu, hmd.2⟩, ⟨hmv, hmd.1⟩⟩
          · rw [add_comm]; exact Nat.div_add_mod m (g ^ L)
      rw [← Finset.card_product, hprod_eq]
      have hsub1 : (range (g ^ L * U)).filter (NoDigit g b) ⊆ (range (M + 1)).filter (NoDigit g b) := by
        intro m hm; simp only [mem_filter, mem_range] at hm ⊢
        exact ⟨lt_of_lt_of_le hm.1 (by rw [hM1_eq]; exact Nat.le_add_right _ _), hm.2⟩
      have hcard_M1 : ((range (M + 1)).filter (NoDigit g b)).card = (starSet g b (g ^ k) H).card + 1 := by
        rw [hstar_eq, Finset.card_map]
        have hset : (range (M + 1)).filter (NoDigit g b) = insert 0 ((Ioc 0 M).filter (NoDigit g b)) := by
          ext m; simp only [mem_filter, mem_range, mem_insert, mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩; rcases Nat.eq_zero_or_pos m with rfl | hp
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hp, by omega⟩, h2⟩
          · rintro (rfl | ⟨⟨_, _⟩, h3⟩)
            · exact ⟨by omega, md_zero g b⟩
            · exact ⟨by omega, h3⟩
        rw [hset, Finset.card_insert_of_notMem (by simp only [mem_filter, mem_Ioc]; omega)]
      exact le_trans (Finset.card_le_card hsub1) (le_of_eq hcard_M1)
    have hprodR : (((range U).filter (NoDigit g b)).card : ℝ) * ((g : ℝ) - 1) ^ L ≤
        2 * ((starSet g b (g ^ k) H).card : ℝ) := by
      have h1 : ((((range U).filter (NoDigit g b)).card * (g - 1) ^ L : ℕ) : ℝ) ≤
          ((starSet g b (g ^ k) H).card + 1 : ℕ) := by exact_mod_cast hprod_card
      push_cast [show 1 ≤ g by omega] at h1
      have hcp : (1 : ℝ) ≤ (starSet g b (g ^ k) H).card := by exact_mod_cast hcard_pos
      linarith
    exact (le_div_iff₀ hgm1_pos).2 hprodR
  -- Bound the remainder sum
  have hrem_norm : ‖∑ v ∈ (range R).filter (fun v => NoDigit g b (v + g ^ L * U)),
      eC (((v + g ^ L * U : ℕ) : ℝ) * α)‖ ≤ ((g : ℝ) - 1) ^ L := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_eC_t394, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (range R).filter (fun v => NoDigit g b (v + g ^ L * U)) ⊆
        (range (g ^ L)).filter (NoDigit g b) := by
      intro v hv; simp only [mem_filter, mem_range] at hv ⊢
      have hvL : v < g ^ L := lt_trans hv.1 hR_lt
      exact ⟨hvL, ((md_add_pow_mul_t394 hg (by omega) L v U hvL).1 hv.2).1⟩
    have hcard := le_trans (Finset.card_le_card hsub) (le_of_eq (card_noDigit_range_pow_t394 hg (by omega) hbg L))
    have hR : (((range R).filter (fun v => NoDigit g b (v + g ^ L * U))).card : ℝ) ≤ (((g - 1) ^ L : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast [show 1 ≤ g by omega] at hR; exact hR
  -- Combine all three terms
  have hU_norm : ‖∑ u ∈ (range U).filter (NoDigit g b), eC ((u : ℝ) * (g ^ L * α))‖ ≤
      (((range U).filter (NoDigit g b)).card : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_eC_t394]
  have h1 := norm_sub_le ((∑ u ∈ (range U).filter (NoDigit g b), eC ((u : ℝ) * (g ^ L * α))) * EL_t394 g b L α +
      ∑ v ∈ (range R).filter (fun v => NoDigit g b (v + g ^ L * U)), eC (((v + g ^ L * U : ℕ) : ℝ) * α)) 1
  have h2 := norm_add_le ((∑ u ∈ (range U).filter (NoDigit g b), eC ((u : ℝ) * (g ^ L * α))) * EL_t394 g b L α)
      (∑ v ∈ (range R).filter (fun v => NoDigit g b (v + g ^ L * U)), eC (((v + g ^ L * U : ℕ) : ℝ) * α))
  rw [norm_one] at h1
  rw [norm_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (le_trans hU_norm hU_card) (norm_nonneg (EL_t394 g b L α))
  rw [← hstar_eq]
  linarith

/-- Existence of `g₀ ≥ 4` such that `g * (log g + 4) / (g - 1) ≤ g^(1/4)` for all `g ≥ g₀`. -/
theorem exists_g0_main_t394 : ∃ g₀ : ℕ, 4 ≤ g₀ ∧ ∀ g : ℕ, g₀ ≤ g →
    (g : ℝ) * (Real.log g + 4) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 16
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop (4 : ℝ))))
  refine ⟨max 4 ⌈T⌉₊, le_max_left _ _, fun g hg => ?_⟩
  have hgT : T ≤ (g : ℝ) := le_trans (Nat.le_ceil T) (by exact_mod_cast le_trans (le_max_right 4 ⌈T⌉₊) hg)
  obtain ⟨hlog, hrpow, hg4⟩ := hT (g : ℝ) hgT
  have hlog0 : 0 ≤ Real.log g := Real.log_nonneg (by linarith)
  have hgp : (0 : ℝ) < g := by linarith
  have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hrp0 : 0 ≤ (g : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hgp.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hrp0] at hlog
  rw [div_le_iff₀ hgm]
  -- `g * (log g + 4) ≤ g * (1/4 * g^(1/4) + 1/4 * g^(1/4)) = 1/2 * g * g^(1/4) ≤ (g - 1) * g^(1/4)`
  have h4 : (4 : ℝ) ≤ (1 / 4 : ℝ) * (g : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hsum : Real.log g + 4 ≤ (1 / 2 : ℝ) * (g : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hmul : (g : ℝ) * (Real.log g + 4) ≤ (1 / 2 : ℝ) * (g : ℝ) * (g : ℝ) ^ ((1 : ℝ) / 4) := by
    nlinarith
  have hhalf : (1 / 2 : ℝ) * (g : ℝ) ≤ (g : ℝ) - 1 := by linarith
  nlinarith

/-- Self-contained proof of `Burst8P2.main_term_bound`! -/
set_option maxHeartbeats 600000 in
theorem main_term_bound_t394 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ g₀ : ℕ, ∀ g b : ℕ,
    g₀ ≤ g → 2 ≤ b → b ≤ g - 1 → ∃ C : ℝ, ∃ K₀ : ℕ, ∀ (k : ℕ) (H : ℝ), K₀ ≤ k →
      ((g ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 5 + ε) ≤ H → H ≤ ((g ^ k : ℕ) : ℝ) ^ (1 - ε) →
      ‖∑ n ∈ starSet g b (g ^ k) H,
        ∑ q ∈ Icc 1 ⌊Qpar ε (g ^ k)⌋₊, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∑ m ∈ Icc 1 ⌊R4 ε (g ^ k) ^ 6⌋₊, ∑ b' ∈ range q,
            (1 / ((m : ℂ) * q)) * eC ((a : ℝ) * ((m : ℝ) * b' - n) / q) *
              (((∫ u in ((g ^ k : ℕ) : ℝ)..(((g ^ k : ℕ) : ℝ) + H), Pm (R4 ε (g ^ k)) m (Real.log u) *
                  Real.sin (2 * π * betaDelta ε (g ^ k) H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)‖ ≤
        C * Real.log ((g ^ k : ℕ) : ℝ) ^ 7 * (starSet g b (g ^ k) H).card := by
  refine ⟨1 / 20, by norm_num, fun ε hε hε20 => ?_⟩
  obtain ⟨g₀, hg₀4, hg₀⟩ := exists_g0_main_t394
  refine ⟨g₀, fun g b hg hb2 hbg => ?_⟩
  have hg4 : 4 ≤ g := le_trans hg₀4 hg
  have hgR : (4 : ℝ) ≤ g := by exact_mod_cast hg4
  have hgp : (0 : ℝ) < g := by linarith
  have hgm1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hgratio := hg₀ g hg
  -- Constants depending only on `ε` and `g`
  set Kε : ℝ := (2 + 10 * (ε / 40)) / (ε / 40)
  set Cker : ℝ := 75 * Kε ^ 3
  obtain ⟨Cd, hCd_pos, hdk3_Cd⟩ : ∃ Cd : ℝ, 0 < Cd ∧ ∀ q : ℕ, 1 ≤ q →
      (dk 3 q : ℝ) ≤ Cd * (q : ℝ) ^ ((1 : ℝ) / 4) :=
    ⟨(12 : ℝ) ^ 512, by positivity, fun _ hq => dk3_le_rpow_quarter_t394 hq⟩
  set Cdyad : ℝ := 2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * 7
  set Ctot : ℝ := Cker * (8 + 8 * (Cdyad + 1))
  -- Choose `K₀` so `X = g^k` is large enough for all asymptotic inequalities
  have hX_tend : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    have : Tendsto (fun k : ℕ => (g : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    simpa using this
  have h1 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 40)).comp hX_tend).eventually_ge_atTop 3
  have h2 := hX_tend.eventually_ge_atTop 3
  have h5 := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 / 10 - 39 * ε / 80 - 1 / 10)).comp hX_tend).eventually_ge_atTop
    (128 * Cd * (g : ℝ) ^ 2)
  have h6 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp_tendsto hX_tend).bound one_pos
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (h5.and (h6.and (eventually_ge_atTop 1)))))
  refine ⟨Ctot, K₀, fun k H hk hlo hhi => ?_⟩
  obtain ⟨hR3, hX3, hXbig, hlog_le, hk1⟩ := hK₀ k hk
  set X : ℝ := ((g ^ k : ℕ) : ℝ) with hXdef
  have hXp : 0 < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  have hX2 : 2 ≤ g ^ k := by
    have : (2 : ℝ) ≤ ((g ^ k : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hlogX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXp]
    exact le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) hX3
  have hH1 : 1 ≤ H := le_trans (Real.one_le_rpow hX1.le (by linarith)) hlo
  have hHX : H < X := by
    calc H ≤ X ^ (1 - ε) := hhi
      _ < X ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
      _ = X := Real.rpow_one _
  have hHp : 0 < H := by linarith
  set M := ⌊R4 ε (g ^ k) ^ 6⌋₊ with hMdef
  set Q := ⌊Qpar ε (g ^ k)⌋₊ with hQdef
  have hR6 : R4 ε (g ^ k) ^ 6 = X ^ (3 * ε / 20) := by
    unfold R4; rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num; ring_nf
  have hMQ : M ≤ Q := by
    apply Nat.floor_mono
    rw [hR6]; unfold Qpar
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  -- Step 1: Simplify `mainK` to `∑_{m ≤ M, m ∣ n} I_m(n)`
  have hstep1 : (∑ n ∈ starSet g b (g ^ k) H,
        ∑ q ∈ Icc 1 Q, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∑ m ∈ Icc 1 M, ∑ b' ∈ range q,
            (1 / ((m : ℂ) * q)) * eC ((a : ℝ) * ((m : ℝ) * b' - n) / q) *
              (((∫ u in X..(X + H), Pm (R4 ε (g ^ k)) m (Real.log u) *
                  Real.sin (2 * π * betaDelta ε (g ^ k) H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)) =
      ∑ n ∈ starSet g b (g ^ k) H, ∑ m ∈ (Icc 1 M).filter (fun m => m ∣ n),
        (((∫ u in X..(X + H), Pm (R4 ε (g ^ k)) m (Real.log u) *
            Real.sin (2 * π * betaDelta ε (g ^ k) H * (u - n)) / (π * (u - n))) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun n _ => mainK_eq_sum_dvd_t394 hMQ
  rw [hstep1]
  -- Step 2: Bound each `|I_m(n)| ≤ Cker * dk 3 m` and swap sums
  have hKeq : (2 * Real.log X + 10 * Real.log (R4 ε (g ^ k))) / Real.log (R4 ε (g ^ k)) = Kε := by
    have hlogR : Real.log (R4 ε (g ^ k)) = (ε / 40) * Real.log X := by
      unfold R4; rw [Real.log_rpow hXp]
    rw [hlogR]
    have hlX : Real.log X ≠ 0 := by linarith
    have hε0 : ε / 40 ≠ 0 := by positivity
    simp only [Kε]; field_simp
  have hstep2 : ‖∑ n ∈ starSet g b (g ^ k) H, ∑ m ∈ (Icc 1 M).filter (fun m => m ∣ n),
      (((∫ u in X..(X + H), Pm (R4 ε (g ^ k)) m (Real.log u) *
          Real.sin (2 * π * betaDelta ε (g ^ k) H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)‖ ≤
      Cker * ∑ m ∈ Icc 1 M, (dk 3 m : ℝ) * (((starSet g b (g ^ k) H).filter (fun n => m ∣ n)).card : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hinner : ∀ n ∈ starSet g b (g ^ k) H,
        ‖∑ m ∈ (Icc 1 M).filter (fun m => m ∣ n),
          (((∫ u in X..(X + H), Pm (R4 ε (g ^ k)) m (Real.log u) *
              Real.sin (2 * π * betaDelta ε (g ^ k) H * (u - n)) / (π * (u - n))) : ℝ) : ℂ)‖ ≤
        ∑ m ∈ Icc 1 M, if m ∣ n then Cker * (dk 3 m : ℝ) else 0 := by
      intro n _
      refine le_trans (norm_sum_le _ _) ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := abs_kernel_integral_le_t394 (ε := ε) (X := g ^ k) (H := H) (n := n) (m := m)
        hX2 hR3 hHp.le hHX.le
      rw [hKeq] at hb
      simp only [Cker]; linarith
    refine le_trans (Finset.sum_le_sum hinner) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 3: Orthogonality + reduced-fraction grouping
  set S := starSet g b (g ^ k) H
  set N : ℝ := (S.card : ℝ)
  have hlogM_le : 1 + Real.log M ≤ 2 * Real.log X := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMp
    · rw [hM0]; simp; linarith
    · have hMle : (M : ℝ) ≤ X ^ (3 * ε / 20) := by
        rw [hMdef, ← hR6]; exact Nat.floor_le (by rw [hR6]; positivity)
      have h1 : Real.log M ≤ (3 * ε / 20) * Real.log X := by
        calc Real.log M ≤ Real.log (X ^ (3 * ε / 20)) := Real.log_le_log (by exact_mod_cast hMp) hMle
          _ = (3 * ε / 20) * Real.log X := Real.log_rpow hXp _
      have h2 : (3 * ε / 20) * Real.log X ≤ Real.log X := by
        have := mul_le_mul_of_nonneg_right (show 3 * ε / 20 ≤ 1 by linarith) (by linarith : 0 ≤ Real.log X)
        linarith
      linarith
  have hlogM3 : (1 + Real.log M) ^ 3 ≤ 8 * Real.log X ^ 3 := by
    have h0 : 0 ≤ 1 + Real.log M := by
      rcases Nat.eq_zero_or_pos M with hM0 | hMp
      · rw [hM0]; simp
      · linarith [Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hMp)]
    calc (1 + Real.log M) ^ 3 ≤ (2 * Real.log X) ^ 3 := pow_le_pow_left₀ h0 hlogM_le 3
      _ = 8 * Real.log X ^ 3 := by ring
  have hstep3 : ∑ m ∈ Icc 1 M, (dk 3 m : ℝ) * ((S.filter (fun n => m ∣ n)).card : ℝ) ≤
      8 * Real.log X ^ 3 * N +
        8 * Real.log X ^ 3 * ∑ q ∈ Icc 2 M, ((dk 3 q : ℝ) / q) *
          ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ := by
    have h1 : ∀ m ∈ Icc 1 M, (dk 3 m : ℝ) * ((S.filter (fun n => m ∣ n)).card : ℝ) ≤
        N * ((dk 3 m : ℝ) / m) +
          ((dk 3 m : ℝ) / m) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ := by
      intro m hm
      have hcard := card_filter_dvd_le_t394 S (mem_Icc.1 hm).1
      have hmul := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (dk 3 m))
      calc (dk 3 m : ℝ) * ((S.filter (fun n => m ∣ n)).card : ℝ)
          ≤ (dk 3 m : ℝ) * (N / m + 1 / (m : ℝ) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖) := hmul
        _ = N * ((dk 3 m : ℝ) / m) +
              ((dk 3 m : ℝ) / m) * ∑ a ∈ Ico 1 m, ‖∑ n ∈ S, eC ((a : ℝ) * n / m)‖ := by ring
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha := mul_le_mul_of_nonneg_left (le_trans (sum_dk3_div_le_t394 M) hlogM3) (Nat.cast_nonneg S.card)
    have hb := le_trans (sum_dk3_orth_group_t394 S M)
      (mul_le_mul_of_nonneg_right hlogM3 (Finset.sum_nonneg fun q _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => norm_nonneg _)))
    linarith
  -- Step 4: Dyadic bound on `∑_{2 ≤ q ≤ M} (dk 3 q / q) ∑*_{r (q)} |F(r/q)| ≤ (Cdyad + 1) * N`
  -- First get lower bound `N ≥ X^(3/10) / g`
  have hN_lower : X ^ ((3 : ℝ) / 10) / g ≤ N := by
    set j := Nat.log g ⌊H⌋₊
    have hfl0 : ⌊H⌋₊ ≠ 0 := by have : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH1); omega
    have hj : g ^ j ≤ ⌊H⌋₊ := Nat.pow_log_le_self g hfl0
    have hflk : ⌊H⌋₊ < g ^ k := (Nat.floor_lt hHp.le).2 hHX
    have hjk : j < k := (Nat.pow_lt_pow_iff_right (by omega)).1 (lt_of_le_of_lt hj hflk)
    have hcard_ge : (g - 1) ^ j ≤ S.card := by
      rw [← card_starSet_pow (by omega) hb2 (by omega) hjk]
      apply Finset.card_le_card
      apply starSet_mono_H
      have : ((g ^ j : ℕ) : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hj
      exact le_trans this (Nat.floor_le hHp.le)
    have hNj : ((g : ℝ) - 1) ^ j ≤ N := by
      have : (((g - 1) ^ j : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
      push_cast [show 1 ≤ g by omega] at this; exact this
    have hHlt : H < (g : ℝ) ^ (j + 1) := by
      have h1 : ⌊H⌋₊ + 1 ≤ g ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h2 : ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ ((g ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith [Nat.lt_floor_add_one H]
    -- `H^(1/2) / g ≤ (g-1)^j ≤ N` since `g^(1/2) ≤ g - 1` for `g ≥ 4`!
    have hsq : (g : ℝ) ^ ((1 : ℝ) / 2) ≤ (g : ℝ) - 1 := by
      have h1 : (g : ℝ) ≤ ((g : ℝ) - 1) ^ 2 := by
        have : 0 ≤ ((g : ℝ) - 3) * (g : ℝ) := mul_nonneg (by linarith) hgp.le
        linarith
      calc (g : ℝ) ^ ((1 : ℝ) / 2) ≤ (((g : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hgp.le h1 (by norm_num)
        _ = (g : ℝ) - 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hgm1.le]; norm_num
    have hHhalf : H ^ ((1 : ℝ) / 2) / g ≤ ((g : ℝ) - 1) ^ j := by
      have h1 : H ^ ((1 : ℝ) / 2) ≤ ((g : ℝ) ^ (j + 1)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hHp.le hHlt.le (by norm_num)
      have h2 : ((g : ℝ) ^ (j + 1)) ^ ((1 : ℝ) / 2) = (g : ℝ) ^ ((1 : ℝ) / 2) * ((g : ℝ) ^ ((1 : ℝ) / 2)) ^ j := by
        rw [pow_succ', Real.mul_rpow hgp.le (pow_nonneg hgp.le j), ← Real.rpow_natCast,
          ← Real.rpow_mul hgp.le, ← Real.rpow_natCast ((g : ℝ) ^ ((1 : ℝ) / 2)) j,
          ← Real.rpow_mul hgp.le]; congr 1; ring
      have h3 : ((g : ℝ) ^ ((1 : ℝ) / 2)) ^ j ≤ ((g : ℝ) - 1) ^ j :=
        pow_le_pow_left₀ (Real.rpow_nonneg hgp.le _) hsq j
      have h4 : (g : ℝ) ^ ((1 : ℝ) / 2) ≤ g := by
        calc (g : ℝ) ^ ((1 : ℝ) / 2) ≤ (g : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = g := Real.rpow_one _
      rw [div_le_iff₀ hgp]
      calc H ^ ((1 : ℝ) / 2) ≤ (g : ℝ) ^ ((1 : ℝ) / 2) * ((g : ℝ) ^ ((1 : ℝ) / 2)) ^ j := by linarith
        _ ≤ g * ((g : ℝ) - 1) ^ j := mul_le_mul h4 h3 (pow_nonneg (Real.rpow_nonneg hgp.le _) j) hgp.le
        _ = ((g : ℝ) - 1) ^ j * g := by ring
    have hX310 : X ^ ((3 : ℝ) / 10) ≤ H ^ ((1 : ℝ) / 2) := by
      calc X ^ ((3 : ℝ) / 10) = (X ^ ((3 : ℝ) / 5)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hXp.le]; norm_num
        _ ≤ H ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity)
            (le_trans (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)) hlo) (by norm_num)
    calc X ^ ((3 : ℝ) / 10) / g ≤ H ^ ((1 : ℝ) / 2) / g := div_le_div_of_nonneg_right hX310 hgp.le
      _ ≤ ((g : ℝ) - 1) ^ j := hHhalf
      _ ≤ N := hNj
  -- Now bound each dyadic block `Ioc (2^t) (2^(t+1))`
  have hdyad_block : ∀ t : ℕ, 2 ^ t ≤ M →
      ∑ q ∈ Ioc (2 ^ t) (2 * 2 ^ t), ((dk 3 q : ℝ) / q) *
        ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
      2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) *
        N * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t +
      64 * Cd * g * X ^ (39 * ε / 80) := by
    intro t htM
    set Q₀ := 2 ^ t
    have hQ₀1 : 1 ≤ Q₀ := Nat.one_le_pow t 2 (by norm_num)
    have hQ₀R : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀1
    have hQ₀p : (0 : ℝ) < Q₀ := by linarith
    set L := Nat.log g (4 * Q₀ ^ 2) + 1
    have hgL_ge : 4 * (Q₀ : ℝ) ^ 2 ≤ (g : ℝ) ^ L := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < g) (4 * Q₀ ^ 2)
      have hR : ((4 * Q₀ ^ 2 : ℕ) : ℝ) ≤ ((g ^ L : ℕ) : ℝ) := by exact_mod_cast h.le
      push_cast at hR; exact hR
    have hgL_le : (g : ℝ) ^ L ≤ 4 * (g : ℝ) * (Q₀ : ℝ) ^ 2 := by
      have h := Nat.pow_log_le_self g (show 4 * Q₀ ^ 2 ≠ 0 by positivity)
      have hR : ((g ^ Nat.log g (4 * Q₀ ^ 2) : ℕ) : ℝ) ≤ ((4 * Q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR
      rw [show L = Nat.log g (4 * Q₀ ^ 2) + 1 from rfl, pow_succ]
      linarith [mul_le_mul_of_nonneg_right hR hgp.le]
    -- Pointwise bound on `dk 3 q / q` for `q ∈ Ioc Q₀ (2 * Q₀)`
    have hdkq : ∀ q ∈ Ioc Q₀ (2 * Q₀),
        (dk 3 q : ℝ) / q ≤ Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4) := by
      intro q hq
      have hq1 : 1 ≤ q := le_trans hQ₀1 (mem_Ioc.1 hq).1.le
      have hqlo : (Q₀ : ℝ) ≤ q := by exact_mod_cast (mem_Ioc.1 hq).1.le
      have hqhi : (q : ℝ) ≤ 2 * Q₀ := by exact_mod_cast (mem_Ioc.1 hq).2
      have hq0 : (0 : ℝ) < q := by linarith
      have hd := hdk3_Cd q hq1
      have hqr : (q : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (Q₀ : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hq0.le hqhi (by norm_num)
      rw [Real.mul_rpow (by norm_num) hQ₀p.le] at hqr
      calc (dk 3 q : ℝ) / q ≤ (Cd * (q : ℝ) ^ ((1 : ℝ) / 4)) / Q₀ :=
            div_le_div₀ (by positivity) hd hQ₀p hqlo
        _ ≤ (Cd * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 4))) / Q₀ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqr (by positivity)) hQ₀p.le
        _ = Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4) := by
            have e : (Q₀ : ℝ) ^ ((1 : ℝ) / 4) / Q₀ = (Q₀ : ℝ) ^ (-(3 : ℝ) / 4) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQ₀p]; norm_num
            rw [← e]; ring
    -- Apply block factorization to each `(q, r)`
    have hinner : ∀ q ∈ Ioc Q₀ (2 * Q₀),
        ((dk 3 q : ℝ) / q) * ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
        (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ((2 * N / ((g : ℝ) - 1) ^ L) *
              ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖EL_t394 g b L ((r : ℝ) / q)‖ +
            2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ))) := by
      intro q hq
      apply mul_le_mul (hdkq q hq) _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      have hterm : ∀ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
          2 * N / ((g : ℝ) - 1) ^ L * ‖EL_t394 g b L ((r : ℝ) / q)‖ + 2 * ((g : ℝ) - 1) ^ L := by
        intro r _
        have hrew : ∑ n ∈ S, eC ((r : ℝ) * n / q) = ∑ n ∈ S, eC (n * ((r : ℝ) / q)) :=
          Finset.sum_congr rfl fun n _ => by congr 1; ring
        rw [hrew]
        exact norm_sum_starSet_block_le_t394 (by omega) hb2 (by omega) hH1 hHX ((r : ℝ) / q)
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hcard_r : (((Ico 1 q).filter (fun r => Nat.Coprime r q)).card : ℝ) ≤ 2 * (Q₀ : ℝ) := by
        have h1 : ((Ico 1 q).filter (fun r => Nat.Coprime r q)).card ≤ q :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        exact_mod_cast le_trans h1 (mem_Ioc.1 hq).2
      have hgm0 : 0 ≤ 2 * ((g : ℝ) - 1) ^ L := by positivity
      linarith [mul_le_mul_of_nonneg_right hcard_r hgm0]
    refine le_trans (Finset.sum_le_sum hinner) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    -- Bound the `EL` sum using `sum_coprime_EL_le_t394`
    have hEL := sum_coprime_EL_le_t394 (g := g) (b := b) (L := L) (Q₀ := Q₀) (by omega) (by omega) (by omega) hQ₀1
    have hEL' : (4 * (Q₀ : ℝ) ^ 2 + 2 * π * (g : ℝ) ^ 2 * (g : ℝ) ^ L) * (Real.log g + 4) ^ L ≤
        (1 + 2 * π * (g : ℝ) ^ 2) * (g : ℝ) ^ L * (Real.log g + 4) ^ L := by
      have h1 : 0 ≤ (Real.log g + 4) ^ L := by
        have : 0 ≤ Real.log g := Real.log_nonneg (by linarith); positivity
      exact mul_le_mul_of_nonneg_right (by linarith [hgL_ge]) h1
    have hratioL : ((g : ℝ) ^ L * (Real.log g + 4) ^ L) / ((g : ℝ) - 1) ^ L ≤
        (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
      have e : ((g : ℝ) ^ L * (Real.log g + 4) ^ L) / ((g : ℝ) - 1) ^ L =
          ((g : ℝ) * (Real.log g + 4) / ((g : ℝ) - 1)) ^ L := by
        rw [div_pow, mul_pow]
      rw [e]
      have hbase0 : 0 ≤ (g : ℝ) * (Real.log g + 4) / ((g : ℝ) - 1) := by
        have : 0 ≤ Real.log g := Real.log_nonneg (by linarith); positivity
      calc ((g : ℝ) * (Real.log g + 4) / ((g : ℝ) - 1)) ^ L
          ≤ ((g : ℝ) ^ ((1 : ℝ) / 4)) ^ L := pow_le_pow_left₀ hbase0 hgratio L
        _ = ((g : ℝ) ^ L) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le, ← Real.rpow_natCast ((g : ℝ) ^ L),
              ← Real.rpow_mul hgp.le]; congr 1; ring
        _ ≤ (4 * (g : ℝ) * (Q₀ : ℝ) ^ 2) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (pow_nonneg hgp.le L) hgL_le (by norm_num)
        _ = (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Q₀ : ℝ) 2,
              ← Real.rpow_mul hQ₀p.le]; norm_num
    -- First part bound
    have hpart1 : (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
        ((2 * N / ((g : ℝ) - 1) ^ L) *
          ∑ q ∈ Ioc Q₀ (2 * Q₀), ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
            ‖EL_t394 g b L ((r : ℝ) / q)‖) ≤
        2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) *
          N * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t := by
      have hQpow : (Q₀ : ℝ) ^ (-(3 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2) =
          ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t := by
        rw [← Real.rpow_add hQ₀p]
        have hQ2 : (Q₀ : ℝ) = (2 : ℝ) ^ t := by simp only [Q₀]; push_cast; rfl
        rw [hQ2, ← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-((1 : ℝ) / 4))) t, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have h1 := le_trans hEL hEL'
      have h2 : (2 * N / ((g : ℝ) - 1) ^ L) *
          ((1 + 2 * π * (g : ℝ) ^ 2) * (g : ℝ) ^ L * (Real.log g + 4) ^ L) =
          2 * (1 + 2 * π * (g : ℝ) ^ 2) * N *
            (((g : ℝ) ^ L * (Real.log g + 4) ^ L) / ((g : ℝ) - 1) ^ L) := by ring
      have h3 : (2 * N / ((g : ℝ) - 1) ^ L) *
          ∑ q ∈ Ioc Q₀ (2 * Q₀), ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
            ‖EL_t394 g b L ((r : ℝ) / q)‖ ≤
          2 * (1 + 2 * π * (g : ℝ) ^ 2) * N * ((4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2)) := by
        refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
        rw [h2]
        exact mul_le_mul_of_nonneg_left hratioL (by positivity)
      calc (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
            ((2 * N / ((g : ℝ) - 1) ^ L) *
              ∑ q ∈ Ioc Q₀ (2 * Q₀), ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q),
                ‖EL_t394 g b L ((r : ℝ) / q)‖)
          ≤ (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
            (2 * (1 + 2 * π * (g : ℝ) ^ 2) * N * ((4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) *
              N * ((Q₀ : ℝ) ^ (-(3 : ℝ) / 4) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = _ := by rw [hQpow]
    -- Second part (boundary error) bound
    have hpart2 : (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
        (((Ioc Q₀ (2 * Q₀)).card : ℝ) * (2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ)))) ≤
        64 * Cd * g * X ^ (39 * ε / 80) := by
      have hcard_q : ((Ioc Q₀ (2 * Q₀)).card : ℝ) ≤ Q₀ := by
        rw [Nat.card_Ioc]; exact_mod_cast (show 2 * Q₀ - Q₀ ≤ Q₀ by omega)
      have hgm_le : ((g : ℝ) - 1) ^ L ≤ 4 * (g : ℝ) * (Q₀ : ℝ) ^ 2 :=
        le_trans (pow_le_pow_left₀ hgm1.le (by linarith) L) hgL_le
      have h2q : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      have hQ0_le_X : (Q₀ : ℝ) ≤ X ^ (3 * ε / 20) := by
        have h1 : (Q₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast htM
        have h2 : (M : ℝ) ≤ X ^ (3 * ε / 20) := by
          rw [hMdef, ← hR6]; exact Nat.floor_le (by rw [hR6]; positivity)
        linarith
      have hQ13 : (Q₀ : ℝ) ^ ((13 : ℝ) / 4) ≤ X ^ (39 * ε / 80) := by
        calc (Q₀ : ℝ) ^ ((13 : ℝ) / 4) ≤ (X ^ (3 * ε / 20)) ^ ((13 : ℝ) / 4) :=
              Real.rpow_le_rpow hQ₀p.le hQ0_le_X (by norm_num)
          _ = X ^ (39 * ε / 80) := by rw [← Real.rpow_mul hXp.le]; ring_nf
      have hQpow2 : (Q₀ : ℝ) ^ (-(3 : ℝ) / 4) * ((Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ))) =
          (Q₀ : ℝ) ^ ((13 : ℝ) / 4) := by
        have e : (Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ)) = (Q₀ : ℝ) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [e, ← Real.rpow_add hQ₀p]; norm_num
      have hA : ((Ioc Q₀ (2 * Q₀)).card : ℝ) * (2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ))) ≤
          16 * (g : ℝ) * ((Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ))) := by
        have h1 : 2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ)) ≤ 16 * (g : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hgm_le (show 0 ≤ 4 * (Q₀ : ℝ) by positivity)
          linarith
        calc ((Ioc Q₀ (2 * Q₀)).card : ℝ) * (2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ)))
            ≤ (Q₀ : ℝ) * (16 * (g : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ))) :=
              mul_le_mul hcard_q h1 (by positivity) hQ₀p.le
          _ = 16 * (g : ℝ) * ((Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ))) := by ring
      calc (Cd * (2 : ℝ) ^ ((1 : ℝ) / 4) * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
            (((Ioc Q₀ (2 * Q₀)).card : ℝ) * (2 * ((g : ℝ) - 1) ^ L * (2 * (Q₀ : ℝ))))
          ≤ (Cd * 2 * (Q₀ : ℝ) ^ (-(3 : ℝ) / 4)) *
            (16 * (g : ℝ) * ((Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ)))) := by
            apply mul_le_mul _ hA (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by positivity)) (by positivity)
        _ = 32 * Cd * g * ((Q₀ : ℝ) ^ (-(3 : ℝ) / 4) * ((Q₀ : ℝ) * ((Q₀ : ℝ) ^ 2 * (Q₀ : ℝ)))) := by ring
        _ = 32 * Cd * g * (Q₀ : ℝ) ^ ((13 : ℝ) / 4) := by rw [hQpow2]
        _ ≤ 64 * Cd * g * X ^ (39 * ε / 80) := by
            have h1 := mul_le_mul_of_nonneg_left hQ13 (show 0 ≤ 32 * Cd * g by positivity)
            have h2 : 0 ≤ 32 * Cd * g * X ^ (39 * ε / 80) := by positivity
            linarith
    rw [mul_add]
    linarith
  -- Sum over all dyadic blocks `t ∈ range (Nat.log 2 M + 1)`
  have hstep4 : ∑ q ∈ Icc 2 M, ((dk 3 q : ℝ) / q) *
        ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
      (Cdyad + 1) * N := by
    rcases lt_or_ge M 2 with hM2 | hM2
    · have hemp : Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ Cdyad := by positivity
      positivity
    set T := Nat.log 2 M + 1
    have hcov : Icc 2 M ⊆ (range T).biUnion (fun t => Ioc (2 ^ t) (2 * 2 ^ t)) := by
      intro q hq
      rw [mem_Icc] at hq
      rw [mem_biUnion]
      have hq1 : 1 ≤ q - 1 := by omega
      set t := Nat.log 2 (q - 1)
      have htT : t < T := by
        have hle : Nat.log 2 (q - 1) ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
        omega
      refine ⟨t, mem_range.2 htT, mem_Ioc.2 ⟨?_, ?_⟩⟩
      · have := Nat.pow_log_le_self 2 (by omega : q - 1 ≠ 0)
        omega
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q - 1)
        rw [pow_succ'] at this
        omega
    have hsum_dyad : ∑ q ∈ Icc 2 M, ((dk 3 q : ℝ) / q) *
          ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
        ∑ t ∈ range T, ∑ q ∈ Ioc (2 ^ t) (2 * 2 ^ t), ((dk 3 q : ℝ) / q) *
          ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ := by
      have hdisj_dyad : Set.PairwiseDisjoint (range T : Set ℕ) (fun t => Ioc (2 ^ t) (2 * 2 ^ t)) := by
        intro t₁ _ t₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq₁ hq₂
        rw [mem_Ioc] at hq₁ hq₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 * 2 ^ t₁ ≤ 2 ^ t₂ := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 * 2 ^ t₂ ≤ 2 ^ t₁ := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
          omega
      rw [← Finset.sum_biUnion hdisj_dyad]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    refine le_trans hsum_dyad ?_
    have hterm : ∀ t ∈ range T,
        ∑ q ∈ Ioc (2 ^ t) (2 * 2 ^ t), ((dk 3 q : ℝ) / q) *
          ∑ r ∈ (Ico 1 q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ S, eC ((r : ℝ) * n / q)‖ ≤
        2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) *
          N * ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t +
        64 * Cd * g * X ^ (39 * ε / 80) := by
      intro t ht
      apply hdyad_block t
      have ht_le : t ≤ Nat.log 2 M := by rw [mem_range] at ht; omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) ht_le) (Nat.pow_log_le_self 2 (by omega))
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Geometric series `∑_{t < T} (2^(-1/4))^t ≤ 7`
    have hgeom : ∑ t ∈ range T, ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t ≤ 7 := by
      set r := (2 : ℝ) ^ (-((1 : ℝ) / 4))
      have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
      have hr_lt : r ≤ 6 / 7 := by
        have h4 : r ^ 4 = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra h
        push_neg at h
        have : (6 / 7 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        rw [h4] at this; norm_num at this
      have h1r : 1 - r ≠ 0 := by linarith
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have hrT : 0 ≤ r ^ T := pow_nonneg hr0.le T
      rw [show (r ^ T - 1) / (r - 1) = (1 - r ^ T) / (1 - r) by field_simp; ring]
      rw [div_le_iff₀ (by linarith)]
      linarith
    -- Boundary error `T * 64 * Cd * g * X^(39*ε/80) ≤ N`
    have hT_le : (T : ℝ) ≤ 2 * Real.log X := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2T' : (2 : ℝ) ^ (Nat.log 2 M) ≤ X ^ (3 * ε / 20) := by
        have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
        have h2 : (M : ℝ) ≤ X ^ (3 * ε / 20) := by
          rw [hMdef, ← hR6]; exact Nat.floor_le (by rw [hR6]; positivity)
        exact le_trans (by exact_mod_cast h1) h2
      have hlog2M' : (Nat.log 2 M : ℝ) * Real.log 2 ≤ (3 * ε / 20) * Real.log X := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 M)) h2T'
        rwa [Real.log_pow, Real.log_rpow hXp] at h
      simp only [T]; push_cast
      have h1 : (Nat.log 2 M : ℝ) * (1 / 2) ≤ (Nat.log 2 M : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      have h2 : (3 * ε / 20) * Real.log X ≤ (1 / 2) * Real.log X :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hbdry : (T : ℝ) * (64 * Cd * g * X ^ (39 * ε / 80)) ≤ N := by
      have hlog_bound : Real.log X ≤ X ^ ((1 : ℝ) / 10) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg (Real.rpow_nonneg hXp.le _), one_mul] at hlog_le
        exact hlog_le
      have hsplitX : X ^ ((3 : ℝ) / 10) =
          X ^ (39 * ε / 80) * X ^ ((1 : ℝ) / 10) * X ^ (3 / 10 - 39 * ε / 80 - 1 / 10) := by
        rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; ring_nf
      have hle_N : (T : ℝ) * (64 * Cd * g * X ^ (39 * ε / 80)) ≤ X ^ ((3 : ℝ) / 10) / g := by
        rw [le_div_iff₀ hgp, hsplitX]
        have h1 : (T : ℝ) * (64 * Cd * g * X ^ (39 * ε / 80)) * g ≤
            (2 * X ^ ((1 : ℝ) / 10)) * (64 * Cd * g * X ^ (39 * ε / 80)) * g := by
          have hT2 : (T : ℝ) ≤ 2 * X ^ ((1 : ℝ) / 10) := by linarith
          have hpos : 0 ≤ (64 * Cd * g * X ^ (39 * ε / 80)) * g := by positivity
          have := mul_le_mul_of_nonneg_right hT2 hpos
          linarith
        have h2 : (2 * X ^ ((1 : ℝ) / 10)) * (64 * Cd * g * X ^ (39 * ε / 80)) * g =
            (128 * Cd * (g : ℝ) ^ 2) * (X ^ (39 * ε / 80) * X ^ ((1 : ℝ) / 10)) := by ring
        have h3 : 0 ≤ X ^ (39 * ε / 80) * X ^ ((1 : ℝ) / 10) := by positivity
        have h4 := mul_le_mul_of_nonneg_right hXbig h3
        linarith
      exact le_trans hle_N hN_lower
    have hmain_dyad : 2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) *
        N * ∑ t ∈ range T, ((2 : ℝ) ^ (-((1 : ℝ) / 4))) ^ t ≤ Cdyad * N := by
      have hpos : 0 ≤ 2 * (1 + 2 * π * (g : ℝ) ^ 2) * Cd * 2 ^ ((1 : ℝ) / 4) * (4 * (g : ℝ)) ^ ((1 : ℝ) / 4) * N := by
        positivity
      have h := mul_le_mul_of_nonneg_left hgeom hpos
      simp only [Cdyad]; linarith
    linarith
  -- Final assembly: combine Steps 2, 3, 4 and use `log X ^ 3 ≤ log X ^ 7`
  have hlog37 : Real.log X ^ 3 ≤ Real.log X ^ 7 := pow_le_pow_right₀ hlogX1 (by norm_num)
  have hCker0 : 0 ≤ Cker := by simp only [Cker, Kε]; positivity
  have hCdyad0 : 0 ≤ Cdyad := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hcomb : Cker * ∑ m ∈ Icc 1 M, (dk 3 m : ℝ) * ((S.filter (fun n => m ∣ n)).card : ℝ) ≤
      Ctot * Real.log X ^ 3 * N := by
    have h34 : ∑ m ∈ Icc 1 M, (dk 3 m : ℝ) * ((S.filter (fun n => m ∣ n)).card : ℝ) ≤
        (8 + 8 * (Cdyad + 1)) * Real.log X ^ 3 * N := by
      have h := mul_le_mul_of_nonneg_left hstep4 (by positivity : 0 ≤ 8 * Real.log X ^ 3)
      linarith
    have h := mul_le_mul_of_nonneg_left h34 hCker0
    simp only [Ctot]; linarith
  have hfinal : Ctot * Real.log X ^ 3 * N ≤ Ctot * Real.log X ^ 7 * N := by
    have hCtot0 : 0 ≤ Ctot := by simp only [Ctot]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog37 hCtot0) hN0
  exact le_trans hstep2 (le_trans hcomb hfinal)

end LeanLab.MissingDigit.MainTermHelpers_t394
