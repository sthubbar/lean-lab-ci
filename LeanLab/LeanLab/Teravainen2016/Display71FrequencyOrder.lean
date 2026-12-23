/-
Teräväinen, Lemma 7.1 and display 7.3, pages 29 to 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Lemma71Choice1122d

namespace LeanLab.Teravainen2016

/-- At arbitrarily large scales the transposed frequency hypothesis of the
sealed half display does not imply the printed hypothesis at the same Q.
The example has Q = 2 and a frequency near W/4. -/
theorem lemma71_transposed_does_not_imply_paper (A B : ℕ) (hA : 0 < A) (hAB : A < B)
    (W : ℤ) (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (2 : ℝ) ≤ Real.log N ^ B ∧
      ∃ α : Fin 1 → ℝ, Lemma71Adapted α W N B A 2 ∧ ¬ Lemma71Adapted α W N A B 2 := by
  obtain ⟨N₁, h₁⟩ := eventually_log_rpow_le_sqrt 16 ((100 * A + B : ℕ) : ℝ)
  obtain ⟨N₂, h₂⟩ := eventually_log_rpow_le_sqrt 9 ((100 * B : ℕ) : ℝ)
  refine ⟨max 8 (max N₁ N₂), fun N hN => ?_⟩
  have hN8 : 8 ≤ N := (le_max_left _ _).trans hN
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hNp : (0 : ℝ) < N := by linarith
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set L := Real.log (N : ℝ)
  have hL : (2 : ℝ) ≤ L := by
    rw [show L = Real.log (N : ℝ) by rfl, Real.le_log_iff_exp_le hNp]
    have hexp : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hLpos : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hLB : (2 : ℝ) ≤ L ^ B := by
    exact hL.trans (by simpa using pow_le_pow_right₀ hLone (show 1 ≤ B by omega))
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have hs₁ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [Real.sq_sqrt hNp.le]
  let X := (N : ℝ) / L ^ (100 * A)
  let D := (N : ℝ) / L ^ (100 * B)
  have hX : 16 * L ^ B ≤ X := by
    have h := h₁ N ((le_max_left N₁ N₂).trans ((le_max_right 8 _).trans hN))
    rw [Real.rpow_natCast, ← show L = Real.log (N : ℝ) by rfl, pow_add] at h
    apply (le_div_iff₀ (pow_pos hLpos _)).mpr
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h.trans hsqrt
  have hD : 9 ≤ D := by
    have h := h₂ N ((le_max_right N₁ N₂).trans ((le_max_right 8 _).trans hN))
    rw [Real.rpow_natCast, ← show L = Real.log (N : ℝ) by rfl] at h
    exact (le_div_iff₀ (pow_pos hLpos _)).mpr (h.trans hsqrt)
  have hDp : 0 < D := by linarith
  have hXD : 4 * D ≤ X := by
    have hpow : 4 * L ^ (100 * A) ≤ L ^ (100 * B) := by
      calc
        _ ≤ L ^ 2 * L ^ (100 * A) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = L ^ (2 + 100 * A) := by rw [pow_add]
        _ ≤ L ^ (100 * B) := pow_le_pow_right₀ hLone (by omega)
    dsimp [D, X]
    apply (le_div_iff₀ (pow_pos hLpos _)).mpr
    calc
      _ = (N : ℝ) * (4 * L ^ (100 * A)) / L ^ (100 * B) := by ring
      _ ≤ N := (div_le_iff₀ (pow_pos hLpos _)).mpr (mul_le_mul_of_nonneg_left hpow hNp.le)
  let m := ⌈X / 8⌉₊
  let q := 4 * m + 1
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hXq : X / 2 ≤ q := by
    have hlo := Nat.le_ceil (X / 8)
    dsimp [q]
    push_cast
    linarith
  have hqX : (q : ℝ) ≤ X := by
    have hhi : (m : ℝ) < X / 8 + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp [q]
    push_cast
    linarith
  have hqD : 2 * D ≤ q := by linarith
  have hqeq : (q : ℝ) = 4 * (m : ℝ) + 1 := by simp [q]
  have hqcop : IsCoprime (m : ℤ) (q : ℤ) := by
    refine ⟨-4, 1, ?_⟩
    simp [q]
  have hqg : q.gcd (2 ^ 2) = 1 := by
    rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.gcd_comm, Nat.gcd_rec]
    simp [q, Nat.mul_comm 4]
  refine ⟨hLB, fun _ => (W : ℝ) * m / q, ?_, ?_⟩
  · intro k
    refine ⟨m, q, 0, by simp, hqcop, hq, hqX, ?_, Or.inr ?_⟩
    · rw [abs_zero]
      positivity
    · rw [hqg, Nat.cast_one, div_one]
      linarith
  · intro h
    obtain ⟨a, r, ε, hrep, hcop, hr, hrD, herr, harc⟩ := h (0 : Fin 1)
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hgap : (1 : ℝ) / 4 - m / q = 1 / (4 * q) := by
      field_simp
      linarith [hqeq]
    have hrep' : (1 : ℝ) / 4 = (1 : ℝ) * a / r + (1 / (4 * q) + ε / W) := by
      rw [← hgap]
      have heq : (m : ℝ) / q = a / r + ε / W := by
        apply (mul_left_cancel₀ hWr.ne')
        calc
          _ = (W : ℝ) * m / q := by ring
          _ = (W : ℝ) * a / r + ε := hrep
          _ = _ := by field_simp
      rw [one_mul]
      linarith
    have herr' : |ε / W| ≤ (1 : ℝ) / (r * D) := by
      rw [abs_div, abs_of_pos hWr, div_le_iff₀ hWr]
      refine herr.trans_eq ?_
      dsimp [D, L]
      field_simp
    let K := D ^ 2 / (4 * q) + 1
    have hεK : |(1 : ℝ) / (4 * q) + ε / W| ≤ K * (↑(1 : ℤ) : ℝ) / (r * D) := by
      calc
        _ ≤ 1 / (4 * q) + 1 / (r * D) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * q))]
          exact add_le_add_right herr' _
        _ ≤ _ := by
          rw [Int.cast_one, mul_one, le_div_iff₀ (mul_pos hrR hDp)]
          calc
            _ = (r * D) / (4 * q) + 1 := by field_simp
            _ ≤ K := by
              rw [show K = D ^ 2 / (4 * q) + 1 by rfl]
              gcongr
              simpa only [pow_two] using mul_le_mul_of_nonneg_right hrD hDp.le
    have hKD : (4 : ℝ) * K < D := by
      have hq' : D / q ≤ 1 / 2 := by
        rw [div_le_iff₀ hqR]
        linarith
      calc
        _ = D * (D / q) + 4 := by dsimp [K]; ring
        _ ≤ D * (1 / 2) + 4 := by gcongr
        _ < D := by linarith
    have hr4 := lemma71_rigid 4 (by decide) a r _ K D hr (by dsimp [K]; positivity) hDp
      (by simpa only [Int.cast_one, Nat.cast_ofNat] using hrep') hcop hεK hKD
    subst r
    rcases harc with hdiv | hratio
    · norm_num at hdiv
    · norm_num at hratio
      have hpow : L ≤ L ^ A := by simpa using pow_le_pow_right₀ hLone hA
      linarith


/-- With the transposed exponents, even the minor arc alternative can
place the rescaled phase within a vanishing fraction of one period
over the entire sieve interval. -/
theorem lemma71_transposed_minor_near_integer (A B : ℕ) (hB : 100 * A + 1 < B)
    (W : ℤ) (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Q q : ℕ, ∃ a : ℤ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ B ∧
        IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧ (q : ℝ) ≤ N / Real.log N ^ (100 * A) ∧
        Real.log N ^ B ≤ (q : ℝ) / (q.gcd (Q ^ 2) : ℝ) ∧ ¬ q ∣ Q ∧
        Lemma71Adapted (fun _ : Fin 1 => (W : ℝ) * a / q) W N B A Q ∧
        distInt (-(Q : ℝ) * ((W : ℝ) * a / q)) * ((N : ℝ) / (4 * Q)) ≤
          (W : ℝ) / (2 * Real.log N) := by
  obtain ⟨N₁, H⟩ := eventually_log_rpow_le_sqrt 16 ((100 * A + B : ℕ) : ℝ)
  refine ⟨max N₁ 8, fun N hN => ?_⟩
  have hNr : (8 : ℝ) ≤ N := by
    exact_mod_cast (show 8 ≤ N from (le_max_right N₁ 8).trans hN)
  have hNp : (0 : ℝ) < N := by linarith
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set L := Real.log (N : ℝ)
  have hL : (2 : ℝ) ≤ L := by
    rw [show L = Real.log (N : ℝ) by rfl, Real.le_log_iff_exp_le hNp]
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let T := L ^ (100 * A)
  let X := (N : ℝ) / T
  have hTp : 0 < T := pow_pos hLp _
  have hX : 16 * L ^ B ≤ X := by
    have h := H N ((le_max_left N₁ 8).trans hN)
    rw [Real.rpow_natCast, ← show L = Real.log (N : ℝ) by rfl, pow_add] at h
    have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
      have hs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
      nlinarith [Real.sq_sqrt hNp.le]
    apply (le_div_iff₀ hTp).mpr
    simpa only [T, mul_left_comm, mul_comm, mul_assoc] using h.trans hsqrt
  let Y := L ^ (100 * A + 1)
  let Q := ⌈Y⌉₊
  have hY : 2 ≤ Y := by
    exact hL.trans (by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 100 * A + 1 by omega))
  have hYQ : Y ≤ Q := Nat.le_ceil Y
  have hQ2 : 2 ≤ Q := by exact_mod_cast hY.trans hYQ
  have hQp : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQcut : (Q : ℝ) ≤ L ^ B := by
    calc
      _ ≤ Y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ L * Y := by nlinarith [mul_nonneg (show 0 ≤ L - 2 by linarith) (show 0 ≤ Y - 1 by linarith)]
      _ = L ^ 1 * L ^ (100 * A + 1) := by simp [Y]
      _ = L ^ (100 * A + 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  let m := ⌈X / (2 * Q)⌉₊
  let q := Q * m + 1
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hqeq : (q : ℝ) = Q * (m : ℝ) + 1 := by simp [q]
  have hmScale : (Q : ℝ) * (X / (2 * Q)) = X / 2 := by field_simp
  have hqL : X / 2 ≤ q := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (X / (2 * Q))) hQp.le
    change (Q : ℝ) * (X / (2 * Q)) ≤ (Q : ℝ) * m at h
    rw [hmScale] at h
    linarith
  have hqU : (q : ℝ) ≤ X := by
    have h : (m : ℝ) < X / (2 * Q) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (div_nonneg hNp.le hTp.le) (by positivity))
    have h' := mul_lt_mul_of_pos_left h hQp
    rw [mul_add, hmScale, mul_one] at h'
    linarith [one_le_pow₀ hL1 (n := B)]
  have hcop : IsCoprime (m : ℤ) (q : ℤ) := by
    refine ⟨-(Q : ℤ), 1, ?_⟩
    simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul]
    ring
  have hqQcop : q.Coprime Q := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show q % Q = 1 by
      simp [q, Nat.mod_eq_of_lt (show 1 < Q by omega)]]
    simp
  have hgcd : q.gcd (Q ^ 2) = 1 := (hqQcop.pow_right 2).gcd_eq_one
  have hno : ¬ q ∣ Q := by
    intro h
    have hd := Nat.le_of_dvd (show 0 < Q by omega) h
    have hdr : (q : ℝ) ≤ Q := by exact_mod_cast hd
    linarith [one_le_pow₀ hL1 (n := B)]
  have hminor : L ^ B ≤ (q : ℝ) / (q.gcd (Q ^ 2) : ℝ) := by
    rw [hgcd, Nat.cast_one, div_one]
    linarith
  refine ⟨Q, q, m, by omega, hQcut, hcop, hq, hqU, hminor, hno, ?_, ?_⟩
  · intro _
    refine ⟨m, q, 0, by simp, hcop, hq, hqU, ?_, Or.inr hminor⟩
    rw [abs_zero]
    positivity
  · have hdist : distInt (-(Q : ℝ) * ((W : ℝ) * m / q)) ≤ (W : ℝ) / q := by
      refine (round_le _ (-W)).trans_eq ?_
      push_cast
      rw [show -(Q : ℝ) * ((W : ℝ) * m / q) - -(W : ℝ) = W / q by
        field_simp
        nlinarith [hqeq]]
      exact abs_of_nonneg (by positivity)
    have hNq : (N : ℝ) / q ≤ 2 * T := by
      apply (div_le_iff₀ hqp).mpr
      have hT := (div_le_iff₀ hTp).mp (show (N : ℝ) / T ≤ 2 * q by linarith)
      linarith only [hT, show 2 * (q : ℝ) * T = 2 * T * q by ring]
    have hTL : T * L ≤ Q := by
      simpa only [Y, T, pow_add, pow_one] using hYQ
    calc
      _ ≤ (W : ℝ) / q * ((N : ℝ) / (4 * Q)) :=
        mul_le_mul_of_nonneg_right hdist (by positivity)
      _ = ((W : ℝ) / (4 * Q)) * (N / q) := by ring
      _ ≤ ((W : ℝ) / (4 * Q)) * (2 * T) :=
        mul_le_mul_of_nonneg_left hNq (by positivity)
      _ = (W : ℝ) * T / (2 * Q) := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        convert mul_le_mul_of_nonneg_left hTL (by positivity : 0 ≤ 2 * (W : ℝ)) using 1 <;> ring

#print axioms lemma71_transposed_minor_near_integer
#print axioms lemma71_transposed_does_not_imply_paper

end LeanLab.Teravainen2016
