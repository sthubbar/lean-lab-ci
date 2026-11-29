/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the Farey arc count before display 2.12.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Set


/-- P0069 page 9 before display 2.12, helper: two distinct fractions with denominators
`b`, `d` differ by at least `1/(bd)`, the basic Farey spacing. -/
theorem s4_farey_rat_gap (x y : ℚ) (h : x < y) :
    1 / ((x.den : ℝ) * (y.den : ℝ)) ≤ (y : ℝ) - (x : ℝ) := by
  have h1 : x.num * y.den + 1 ≤ y.num * x.den := (Rat.lt_iff x y).mp h
  have h2 : (x.num : ℝ) * (y.den : ℝ) + 1 ≤ (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h1
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  rw [Rat.cast_def x, Rat.cast_def y, div_sub_div _ _ hyd.ne' hxd.ne',
    div_le_div_iff₀ (mul_pos hxd hyd) (mul_pos hyd hxd)]
  nlinarith [mul_pos hxd hyd]

/-- P0069 page 9 before display 2.12, helper: among the fractions with denominator at most `Q`
there is a largest one not exceeding `ζ`, the left Farey neighbour of `ζ`. -/
theorem s4_farey_lower_neighbour (Q : ℕ) (hQ : 1 ≤ Q) (ζ : ℝ) :
    ∃ L : ℚ, L.den ≤ Q ∧ (L : ℝ) ≤ ζ ∧ ∀ x : ℚ, x.den ≤ Q → (x : ℝ) ≤ ζ → x ≤ L := by
  have hne : (Finset.Icc 1 Q).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hQ⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 Q)
    (fun k : ℕ => ((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ)) hne
  rw [Finset.mem_Icc] at hk
  refine ⟨((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ), ?_, ?_, ?_⟩
  · have hd := Rat.den_dvd ⌊ζ * (k : ℝ)⌋ (k : ℤ)
    rw [Rat.divInt_eq_div] at hd
    have hd' : (((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ)).den ∣ k := by exact_mod_cast hd
    exact (Nat.le_of_dvd (by omega) hd').trans hk.2
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    push_cast
    rw [div_le_iff₀ hk0]
    exact Int.floor_le _
  · intro x hx hxz
    have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
    have h1 : (x.num : ℝ) ≤ ζ * (x.den : ℝ) := by
      rw [Rat.cast_def x, div_le_iff₀ hxd] at hxz
      exact hxz
    have h2 : x.num ≤ ⌊ζ * (x.den : ℝ)⌋ := Int.le_floor.mpr h1
    have h3 := hmax x.den (Finset.mem_Icc.mpr ⟨x.den_pos, hx⟩)
    refine le_trans ?_ h3
    have hxdq : (0 : ℚ) < ((x.den : ℤ) : ℚ) := by exact_mod_cast x.den_pos
    have h4 : (x.num : ℚ) ≤ ((⌊ζ * (x.den : ℝ)⌋ : ℤ) : ℚ) := by exact_mod_cast h2
    calc x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
          have := Rat.num_div_den x
          push_cast
          exact this.symm
      _ ≤ _ := by gcongr

/-- P0069 page 9 before display 2.12 with page 5, helper: if `t` lies to the right of a
fraction `L` of denominator at most `Q`, and the Dirichlet approximation `x` of `t` of order
`Q` is not to the right of `L`, then `t` is within `1/(bQ)` of `L`, `b` the denominator of
`L`. -/
theorem s4_farey_key (Q : ℕ) (hQ : 1 ≤ Q) (x L : ℚ) (hL : L.den ≤ Q)
    (hxL : x ≤ L) (t : ℝ) (ht : (L : ℝ) ≤ t)
    (happ : |t - (x : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (x.den : ℝ))) :
    |t - (L : ℝ)| ≤ 1 / ((L.den : ℝ) * (Q : ℝ)) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hLd : (0 : ℝ) < L.den := by exact_mod_cast L.den_pos
  have hLQ : (L.den : ℝ) ≤ Q := by exact_mod_cast hL
  rcases hxL.eq_or_lt with h | h
  · subst h
    refine happ.trans ?_
    apply one_div_le_one_div_of_le (mul_pos hxd hQ0)
    nlinarith
  · exfalso
    have hgap := s4_farey_rat_gap x L h
    have h1 : 1 / ((x.den : ℝ) * (Q : ℝ)) ≤ 1 / ((x.den : ℝ) * (L.den : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hxd hLd) (by nlinarith)
    have h2 : 1 / (((Q : ℝ) + 1) * (x.den : ℝ)) < 1 / ((x.den : ℝ) * (Q : ℝ)) :=
      one_div_lt_one_div_of_lt (mul_pos hxd hQ0) (by nlinarith)
    have h3 : t - (x : ℝ) ≤ |t - (x : ℝ)| := le_abs_self _
    linarith

/-- P0069 page 9 before display 2.12, helper: the pair of numerator and denominator of a
rational is an admissible reduced fraction. -/
theorem s4_farey_pair_ok (Q : ℕ) (L : ℚ) (hL : L.den ≤ Q) :
    1 ≤ L.den ∧ L.den ≤ Q ∧ IsCoprime L.num (L.den : ℤ) := by
  refine ⟨L.den_pos, hL, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  have := L.reduced
  simpa [Int.gcd, Nat.Coprime] using this

/-- P0069 page 9 before display 2.12, "Since I_{q,r} has length at least 1/Q^2 > 2/H,
there are at most two punctured arcs with q ≤ Q and (r, q) = 1 which intersect
(ζ - 1/H, ζ + 1/H)", with the inclusion of the Farey arc I_{q,r} of order Q in
[r/q - 1/(qQ), r/q + 1/(qQ)] of page 5: a window of radius ρ with 2ρQ^2 ≤ 1 is covered by
at most two such neighbourhoods of reduced fractions. Class MEDIUM.
PROVED fable-20261129 S4. -/
theorem s4_farey_two_arcs (Q : ℕ) (hQ : 1 ≤ Q) (ρ : ℝ) (hρ : 2 * ρ * (Q : ℝ) ^ 2 ≤ 1)
    (ζ : ℝ) :
    ∃ F : Finset (ℕ × ℤ), F.card ≤ 2 ∧
      (∀ p ∈ F, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ IsCoprime p.2 (p.1 : ℤ)) ∧
      ∀ t ∈ Ioo (ζ - ρ) (ζ + ρ), ∃ p ∈ F,
        |t - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / ((p.1 : ℝ) * (Q : ℝ)) := by
  obtain ⟨L, hLd, hLz, hLmax⟩ := s4_farey_lower_neighbour Q hQ ζ
  obtain ⟨M, hMd, hMz, hMmax⟩ := s4_farey_lower_neighbour Q hQ (-ζ)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- a point of the window on the far side of a neighbour is within ρ of it
  have hfar : ∀ (b : ℕ), 1 ≤ b → b ≤ Q → ∀ s : ℝ, 0 ≤ s → s < ρ →
      s ≤ 1 / ((b : ℝ) * (Q : ℝ)) := by
    intro b hb1 hbQ s hs0 hsρ
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    have hbQ' : (b : ℝ) ≤ Q := by exact_mod_cast hbQ
    rw [le_div_iff₀ (mul_pos hb0 hQ0)]
    have hρ0 : 0 < ρ := lt_of_le_of_lt hs0 hsρ
    nlinarith [mul_le_mul_of_nonneg_left hbQ' (mul_pos hρ0 hQ0).le,
      mul_le_mul_of_nonneg_right hsρ.le (mul_pos hb0 hQ0).le]
  refine ⟨{(L.den, L.num), (M.den, -M.num)}, Finset.card_le_two, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact s4_farey_pair_ok Q L hLd
    · obtain ⟨h1, h2, h3⟩ := s4_farey_pair_ok Q M hMd
      exact ⟨h1, h2, h3.neg_left⟩
  · intro t ht
    obtain ⟨x, hx, hxd⟩ := Real.exists_rat_abs_sub_le_and_den_le t (lt_of_lt_of_le one_pos hQ)
    rcases le_total (x : ℝ) ζ with hxz | hxz
    · refine ⟨(L.den, L.num), by simp, ?_⟩
      show |t - (L.num : ℝ) / (L.den : ℝ)| ≤ 1 / ((L.den : ℝ) * (Q : ℝ))
      rw [← Rat.cast_def L]
      rcases le_total (L : ℝ) t with h | h
      · exact s4_farey_key Q hQ x L hLd (hLmax x hxd hxz) t h hx
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hfar L.den L.den_pos hLd _ (sub_nonneg.mpr h) (by linarith [ht.1])
    · refine ⟨(M.den, -M.num), by simp, ?_⟩
      show |t - ((-M.num : ℤ) : ℝ) / (M.den : ℝ)| ≤ 1 / ((M.den : ℝ) * (Q : ℝ))
      have e : t - ((-M.num : ℤ) : ℝ) / (M.den : ℝ) = -(-t - (M : ℝ)) := by
        rw [Rat.cast_def M]; push_cast; ring
      rw [e, abs_neg]
      rcases le_total (M : ℝ) (-t) with h | h
      · have hx' : |(-t) - ((-x : ℚ) : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * ((-x).den : ℝ)) := by
          have e2 : (-t) - ((-x : ℚ) : ℝ) = -(t - (x : ℝ)) := by push_cast; ring
          rw [e2, abs_neg, Rat.neg_den]
          exact hx
        refine s4_farey_key Q hQ (-x) M hMd (hMmax (-x) (by rw [Rat.neg_den]; exact hxd) ?_)
          (-t) h hx'
        push_cast; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hfar M.den M.den_pos hMd _ (sub_nonneg.mpr h) (by linarith [ht.2])

end LeanLab.BHP1997.S4LocalEnergy
