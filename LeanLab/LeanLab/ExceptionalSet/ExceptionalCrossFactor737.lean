import LeanLab.ExceptionalSet.ExceptionalWeights737

/-! Absolute coefficient comparison for P0015 page 365 display 6.20.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open DirichletCharacter UpJ200.Lemma2MVSplit UpJ200.Lemma3MV617Integral LeanLab.Perelli1996

/-- The mixed weight is bounded by the ordinary coefficient times the conductor factor. -/
theorem exceptional_cross_factor : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ n k : ℕ, 1 ≤ n → ‖crossWeight χ (r * k) n‖ ≤
        C * ‖χ (n : ZMod r)‖ ^ 2 * r / (r.totient : ℝ) ^ 2 * ‖Series320.coefficient n k‖ := by
  obtain ⟨C, hC, H⟩ := exceptional_weights
  refine ⟨C, hC, ?_⟩
  intro r hr χ hp hχ n k hn
  letI : NeZero r := hr
  by_cases hsq : Squarefree (r * k)
  · have hkn := (Nat.squarefree_mul_iff.mp hsq).2.2
    have hk : 0 < k := Nat.pos_of_ne_zero hkn.ne_zero
    have hq := Nat.mul_pos (NeZero.pos r) hk
    have hcop := (Nat.squarefree_mul_iff.mp hsq).1
    have hd : r ∣ r * k := dvd_mul_right _ _
    by_cases hnr : r.Coprime n
    · let l := k / k.gcd n
      have hld : l ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      have hrl := hcop.coprime_dvd_right hld
      have hφ : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk).ne'
      have hl : 0 < l := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ hk)
      have hlφ : (l.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hl).ne'
      have hm (j : ℕ) (hj : Squarefree j) : ‖((ArithmeticFunction.moebius j : ℤ) : ℂ)‖ = 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hj
      have hsize : ‖Series320.coefficient n k‖ = 1 / ((k.totient : ℝ) * l.totient) := by
        rw [Series320.coefficient, Ramanujan400.ramanujanSum_formula k n hk]
        simp only [norm_mul, norm_div, norm_pow, hm k hkn, hm l (hkn.squarefree_of_dvd hld),
          Complex.norm_natCast, one_pow, mul_one, l]
        change 1 / (k.totient : ℝ) ^ 2 * ((k.totient : ℝ) / l.totient) = _
        change 1 / (k.totient : ℝ) ^ 2 * ((k.totient : ℝ) / l.totient) = 1 / ((k.totient : ℝ) * l.totient)
        field_simp [hφ, hlφ]
        <;> ring
      have hg : r * k / (r * k).gcd n = r * l := by
        rw [hnr.gcd_mul_left_cancel k, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
      have hbound := (le_add_of_nonneg_left (norm_nonneg (excWeight χ (r*k) n))).trans
        (H r hr χ hp hχ (r*k) n hq hd hn)
      have hu : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr hnr.symm
      have hnorm : ‖χ (n : ZMod r)‖ = 1 := hu.unit_spec ▸ χ.unit_norm_eq_one hu.unit
      rw [hsize, hnorm, one_pow, mul_one]
      rw [Int.gcd_natCast_natCast, Nat.gcd_comm n (r*k), hg] at hbound
      simpa only [Int.gcd_natCast_natCast, Nat.gcd_comm n (r*k), hg, Nat.totient_mul hcop,
        Nat.totient_mul hrl, Nat.cast_mul, div_eq_mul_inv, mul_inv, inv_pow, one_mul, sq,
        mul_assoc, mul_comm, mul_left_comm] using hbound
    · let q := r * k
      let g := q.gcd n
      have hg : g ∣ q := Nat.gcd_dvd_left _ _
      have hgq : g * (q / g) = q := Nat.mul_div_cancel' hg
      have hsf : Squarefree (g * (q/g)) := hgq.symm ▸ (show Squarefree q from hsq)
      have hgc : g.Coprime (q/g) := (Nat.squarefree_mul_iff.mp hsf).1
      have hnot : ¬ r ∣ q / g := by
        intro hx
        have hr' : r.Coprime g := hgc.symm.coprime_dvd_left hx
        apply hnr
        change r.gcd g = 1 at hr'
        simpa only [g, q, ← Nat.gcd_assoc, Nat.gcd_mul_right_right] using hr'
      haveI : NeZero q := ⟨hq.ne'⟩
      let ψ := changeLevel hd χ
      have hc : ψ.conductor = r := (conductor_changeLevel χ hd).trans hp
      have hz := mv_lemma54_case1 q ψ hq (-(n : ℤ))
        (by simpa only [hc, Int.natAbs_neg, Int.natAbs_natCast] using hnot)
      have he : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
        simp [q, ramanujanInd, hd, rem66_cchi, ψ, mul_neg, neg_div]
      change ‖crossWeight χ q n‖ ≤ _
      rw [crossWeight, he, hz, mul_zero, zero_mul, zero_div, norm_zero]
      positivity
  · rw [crossWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

end LeanLab.ExceptionalSet.Task737
