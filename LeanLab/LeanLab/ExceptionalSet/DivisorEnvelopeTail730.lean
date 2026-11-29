import LeanLab.ExceptionalSet.TotientPower730
import LeanLab.ExceptionalSet.Totient465

/-!
P0082 page 359 display 15 and page 361, the tail divisor envelope.
A convergent p series remains after extracting the desired power of P.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset
open LeanLab.ExceptionalSet.Feed1122DivisorEnvelope

/-- P0082 page 359 display 15. The tail envelope for coprime m and r, with a power loss. -/
theorem divisorError_tail_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  let e := min ε (1 / 2)
  have he : 0 < e := lt_min hε (by norm_num)
  have hele : e ≤ ε := min_le_left _ _
  have hehalf : e ≤ 1 / 2 := min_le_right _ _
  let s : ℝ := -1 - e / 2
  let w : ℕ → ℝ := fun j => (j : ℝ) ^ s
  have hwn (j : ℕ) : 0 ≤ w j := Real.rpow_nonneg (by positivity) _
  have hw : Summable w := Real.summable_nat_rpow.mpr (by dsimp [s]; linarith)
  let Z : ℝ := ∑' j : ℕ, w j
  have hZ : 0 ≤ Z := tsum_nonneg hwn
  obtain ⟨A, hA, hpow⟩ := totient_lower_power (e / 4) (by positivity)
  refine ⟨A ^ 2 * Z + 1, by positivity, ?_⟩
  intro r P m hP hr _hrP hm hcop
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let M : ℕ := m.toNat
  have hM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hM1 : 1 ≤ M := by exact_mod_cast (show (1 : ℤ) ≤ M by simpa only [hM] using hm)
  have hgcd (q : ℕ) : Int.gcd m (q : ℤ) = Nat.gcd M q := by rw [← hM]; simp
  have hcop' : Nat.Coprime M r := by simpa only [Nat.Coprime, ← hgcd] using hcop
  let K := A ^ 2 * P ^ (e - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hterm (q : ℕ) (hq : P < (q : ℝ)) :
      1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ)) ≤
        K * ((Nat.gcd M q : ℝ) * w q) := by
    have hq0 : (0 : ℝ) < q := hP0.trans hq
    have hq1 : 1 ≤ q := by exact_mod_cast hq0
    let L := A * (q : ℝ) ^ (e / 4)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have htot (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ q) : (n : ℝ) / n.totient ≤ L := by
      have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
      have hnR : (n : ℝ) ≤ q := by exact_mod_cast hnq
      have h := (div_le_iff₀ hφ).2 <| show
          (n : ℝ) ≤ (A * (n : ℝ) ^ (e / 4)) * (n.totient : ℝ) by
        simpa only [mul_assoc, mul_comm ((n : ℝ) ^ (e / 4))] using hpow n hn
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnR (by positivity)) hA)
    have hkernel := Supply465.totient_kernel_le q q hq1 le_rfl m L hL htot
    rw [hgcd] at hkernel
    let g := Nat.gcd M q
    have hremove : 1 / ((q.totient : ℝ) * ((q / g).totient : ℝ)) ≤ L ^ 2 * (g : ℝ) / q / q := by
      apply (le_div_iff₀ hq0).2
      calc _ = (q : ℝ) / ((q.totient : ℝ) * ((q / g).totient : ℝ)) := by ring
        _ ≤ _ := hkernel
    have hqpow : (q : ℝ) ^ (e - 1) ≤ P ^ (e - 1) :=
      Real.rpow_le_rpow_of_nonpos hP0 hq.le (by linarith)
    have hfactor :
        (q : ℝ) ^ (e / 4) * (q : ℝ) ^ (e / 4) * (q : ℝ) ^ (-2 : ℝ) =
          (q : ℝ) ^ (e - 1) * w q := by
      change _ = (q : ℝ) ^ (e - 1) * (q : ℝ) ^ s
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1
      dsimp [s]
      ring
    calc
      _ ≤ L ^ 2 * (g : ℝ) / q / q := hremove
      _ = A ^ 2 * (g : ℝ) * ((q : ℝ) ^ (e - 1) * w q) := by
        rw [← hfactor, Real.rpow_neg (by positivity), Real.rpow_two]
        dsimp [L]
        ring
      _ ≤ A ^ 2 * (g : ℝ) * (P ^ (e - 1) * w q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqpow (hwn q)) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hmultiples (a Q : ℕ) (ha : 1 ≤ a) :
      (∑ q ∈ (Icc 1 Q).filter (fun q => a ∣ q ∧ True), w q) ≤ Z / a := by
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have ha0 : (0 : ℝ) < a := by linarith
    have hs : s ≤ -1 := by dsimp [s]; linarith
    have hsa : (a : ℝ) ^ s ≤ (a : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le haR hs
    have hreindex := sum_filter_dvd_le a Q ha (fun _ => True) w hwn
    have hdil (j : ℕ) : w (a * j) = (a : ℝ) ^ s * w j := by
      dsimp [w]
      rw [Nat.cast_mul, Real.mul_rpow ha0.le (by positivity)]
    calc
      _ ≤ ∑ j ∈ (Icc 1 Q).filter (fun _ => True), w (a * j) := hreindex
      _ = (a : ℝ) ^ s * ∑ j ∈ (Icc 1 Q).filter (fun _ => True), w j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => hdil j
      _ ≤ (a : ℝ) ^ s * Z :=
        mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun j _ => hwn j)) (by positivity)
      _ ≤ (a : ℝ)⁻¹ * Z := mul_le_mul_of_nonneg_right hsa hZ
      _ = Z / a := by ring
  let V : ℕ → ℝ := fun q => 1 / ((q.totient : ℝ) * ((q / Nat.gcd M q).totient : ℝ))
  have hV (q : ℕ) : 0 ≤ V q := by dsimp [V]; positivity
  have hfin (Q : ℕ) :
      (∑ q ∈ (Icc 1 Q).filter (fun q : ℕ => P < (q : ℝ) ∧ r ∣ q), V q) ≤
        K * ((M.divisors.card : ℝ) * (Z / r)) := by
    let S := (Icc 1 Q).filter (fun q : ℕ => P < (q : ℝ) ∧ r ∣ q)
    have hgroup := sum_gcd_mul_le M r hM1 hcop' S (fun q hq => (mem_filter.mp hq).2.2) w hwn
    have hinner (d : ℕ) (hd : d ∈ M.divisors) :
        (d : ℝ) * ∑ q ∈ S.filter (fun q => d * r ∣ q), w q ≤ Z / r := by
      have hd1 := Nat.pos_of_mem_divisors hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdr : 1 ≤ d * r := Nat.one_le_iff_ne_zero.2 (by positivity)
      have hsub : S.filter (fun q => d * r ∣ q) ⊆ (Icc 1 Q).filter (fun q => d * r ∣ q ∧ True) := by
        intro q hq
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2, trivial⟩
      calc
        _ ≤ (d : ℝ) * (Z / ((d * r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => hwn j)).trans (hmultiples (d * r) Q hdr)) hd0.le
        _ = _ := by push_cast; field_simp
    calc
      _ ≤ K * ∑ q ∈ S, (Nat.gcd M q : ℝ) * w q := by
        rw [mul_sum]
        exact sum_le_sum fun q hq => hterm q (mem_filter.mp hq).2.1
      _ ≤ K * (∑ d ∈ M.divisors, (d : ℝ) * ∑ q ∈ S.filter (fun q => d * r ∣ q), w q) :=
        mul_le_mul_of_nonneg_left hgroup hK
      _ ≤ K * ∑ _ ∈ M.divisors, Z / r :=
        mul_le_mul_of_nonneg_left (sum_le_sum hinner) hK
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have htail : (∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then V q else 0) ≤
      K * ((M.divisors.card : ℝ) * (Z / r)) := by
    refine tsum_le_of_sum_le' (by positivity) (fun S => ?_)
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hV q)).trans (hfin (S.sup id))
    intro q hq
    obtain ⟨hqs, hPq, hrq⟩ := mem_filter.mp hq
    have hq0 : (0 : ℝ) < q := hP0.trans hPq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hq0, Finset.le_sup (f := id) hqs⟩, hPq, hrq⟩
  simp only [hgcd]
  change (r : ℝ) * (∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then V q else 0) ≤ _
  calc
    _ ≤ (r : ℝ) * (K * ((M.divisors.card : ℝ) * (Z / r))) :=
      mul_le_mul_of_nonneg_left htail hr0.le
    _ = A ^ 2 * Z * (M.divisors.card : ℝ) * P ^ (e - 1) := by
      dsimp [K]
      field_simp
    _ ≤ (A ^ 2 * Z + 1) * (M.divisors.card : ℝ) * P ^ (ε - 1) := by
      gcongr
      · linarith

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
