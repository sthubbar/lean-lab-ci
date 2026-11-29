import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise
import LeanLab.ExceptionalSet.Lu2010GaussBound

/-!
Montgomery and Vaughan 1975, pages 358, 359 and 365.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (ramanujan rem66_cchi mv_lemma54_case1)
open Lemma3MV617Integral
  (excWeight crossWeight ramanujanInd tauInd crossWeight_of_tau tauInd_of_not_dvd)

private theorem ramanujanInd_eq_cchi {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (m : ℕ) :
    ramanujanInd χ q m = rem66_cchi (changeLevel hrq χ) (-(m : ℤ)) := by
  rw [ramanujanInd, dif_pos hrq, rem66_cchi]
  apply sum_congr rfl
  intro k _
  congr 2
  push_cast
  ring

/-- P0015 page 355 display 2.1 and page 358 display 5.2. The signed
Ramanujan sum at a natural frequency agrees with the existing one. -/
theorem ramanujan_neg_nat731 (q m : ℕ) (hq : 0 < q) :
    ramanujan q (-(m : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m := by
  have h (n : ℤ) : ramanujan q n = LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q n := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply sum_congr rfl
    intro a _
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [h, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq]
  simp

/-- P0015 page 365 display 6.19. The squared exceptional Gauss
factor and the Ramanujan bound give the majorant for one coefficient. -/
theorem excWeight_norm_le731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {q : ℕ} (hq : 0 < q) (hrq : r ∣ q) (m : ℕ) :
    ‖excWeight χ q m‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (m : ℤ) q).totient : ℝ)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    simpa only [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, hq.ne'⟩)] using
      LeanLab.ExceptionalSet.Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg : Int.gcd (m : ℤ) q = Nat.gcd q m := by simp [Int.gcd, Nat.gcd_comm]
  rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, ramanujan_neg_nat731 q m hq, hg]
  calc
    _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
          ((q.totient : ℝ) / ((q / Nat.gcd q m).totient : ℝ)) := by
        gcongr
        exact LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q m hq
    _ = _ := by
      have hqg : 0 < q / Nat.gcd q m := Nat.div_pos
        (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
      have hφ' : 0 < ((q / Nat.gcd q m).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqg
      field_simp

/-- P0015 page 359 Lemma 5.4 and page 365 display 6.20. An individual mixed
coefficient vanishes when the frequency and primitive conductor share a
prime factor. For a squarefree modulus the prime is missing from the
quotient in Lemma 5.4. The Möbius factor handles the other moduli. -/
theorem crossWeight_eq_zero731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m : ℕ) (hg : 1 < Int.gcd (m : ℤ) r) (q : ℕ) :
    crossWeight χ q m = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact crossWeight_of_tau χ m (Lemma3MV617Integral.tauInd_zero χ)
  by_cases hrq : r ∣ q
  · by_cases hsq : Squarefree q
    · letI : NeZero q := ⟨hq.ne'⟩
      have hgr : 1 < Nat.gcd m r := by simpa [Int.gcd] using hg
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgr.ne'
      have hpm := hpg.trans (Nat.gcd_dvd_left m r)
      have hpr := hpg.trans (Nat.gcd_dvd_right m r)
      have hpgq : p ∣ Nat.gcd q m := Nat.dvd_gcd (hpr.trans hrq) hpm
      have hnd : ¬ r ∣ q / Nat.gcd q m := by
        intro h
        have hpair := Nat.mul_dvd_mul hpgq (hpr.trans h)
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)] at hpair
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hpair
      have hcond : (changeLevel hrq χ).conductor = r := by
        rw [conductor_changeLevel]
        exact hχ
      have hz := mv_lemma54_case1 q (changeLevel hrq χ) hq (-(m : ℤ))
        (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
      simp [crossWeight, ramanujanInd_eq_cchi χ hrq m, hz]
    · simp [crossWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  · exact crossWeight_of_tau χ m (tauInd_of_not_dvd χ hrq)

/-- P0015 page 365 display 6.19. The square and mixed coefficient
majorants together have the exact type of the existing weight leaf. -/
theorem mv_619_weights_proved731 : type_of% @Lemma3MV617Integral.mv_619_weights := by
  refine ⟨2, by norm_num, ?_⟩
  intro r hrz χ hp _ q n hq hd _
  letI : NeZero r := hrz
  letI : NeZero q := ⟨by omega⟩
  let F : ℝ := q.totient
  let G : ℝ := (q / Int.gcd (n : ℤ) q).totient
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.totient_pos.mpr hq
  have hG : 0 < G := by
    dsimp [G]
    have hg : Int.gcd (n : ℤ) q = Nat.gcd q n := by simp [Int.gcd, Nat.gcd_comm]
    rw [hg]
    exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos
      (Nat.le_of_dvd hq (Nat.gcd_dvd_left q n)) (Nat.gcd_pos_of_pos_left n hq))
  have ht₂ : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    simpa only [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hd, by omega⟩)] using
      LeanLab.ExceptionalSet.Lu2010GaussBound.induced_gauss_norm_sq_le χ hp hd
  have ht : ‖tauInd χ q‖ ≤ Real.sqrt r := (Real.le_sqrt (norm_nonneg _) (by positivity)).2 ht₂
  have hc := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 q (changeLevel hd χ) hq (-(n : ℤ))
  have hcond : (changeLevel hd χ).conductor = r := by rw [conductor_changeLevel]; exact hp
  have hg : Nat.gcd q (-(n : ℤ)).natAbs = Int.gcd (n : ℤ) q := by simp [Int.gcd, Nat.gcd_comm]
  rw [← ramanujanInd_eq_cchi χ hd n, hcond, hg] at hc
  have hc' : ‖ramanujanInd χ q n‖ ≤ Real.sqrt r * (F / G) := by
    exact hc.trans (by split_ifs; exact le_rfl; positivity)
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hcross : ‖crossWeight χ q n‖ ≤ (r : ℝ) / (F * G) := by
    rw [crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    change _ / F ^ 2 ≤ _
    calc
      _ ≤ (1 * (Real.sqrt r * (F / G)) * Real.sqrt r) / F ^ 2 := by gcongr
      _ = _ := by
        rw [show 1 * (Real.sqrt r * (F / G)) * Real.sqrt r =
          (Real.sqrt r * Real.sqrt r) * (F / G) by ring,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ r)]
        field_simp <;> ring
  change _ ≤ 2 * ((r : ℝ) * (1 / (F * G)))
  simpa only [two_mul, mul_one_div] using add_le_add (excWeight_norm_le731 χ hp hq hd n) hcross

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
