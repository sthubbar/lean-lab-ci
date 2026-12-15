import LeanLab.LanguascoPintzZaccagnini2007.ElazRelative1129

/-!
S18 elaz_split, 2026-11-29. First split of `ElazTheorem10Relative1129` along the printed proof.

Source: J. Pintz, A new explicit formula in the additive theory of primes with applications I,
arXiv 1804.05561 version 1, 49 pages. Read on page images of PDF pages 5, 7, 8, 9, 18, 19, 36, 37
and on the text layer of sections 1, 2, 7, 9, 10.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers.

Cut, two levels of the paper:
* the generalized singular series of displays 2.1 to 2.3, with its three facts: the value at the
  pole pair, display 1.20 which is the first part of display 7.7, and display 1.21 with 1.22;
* the explicit formula, display 2.10 of Pintz's Theorem-1, in the truncated form of display
  10.27, at P_0 = X^(41/100), for even m at most X.
Four LEAFs carry these. The assembly `elazTheorem10Relative_split1129` is proved: choice of the
constants, choice of P inside `AdmissibleP131`, the witness Sg with the cut [r_i, r_j] <= P, the
exception clause from display 1.22, and the absorption of the power saving term.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-! ### The paper's objects -/

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.1: c_chi(m), the sum over h from 1 to q
of chi(h) e(h m / q). The Gauss sum tau(chi) is the value at m = 1. -/
def pintzCsum1129 {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) : ℂ :=
  ∑ h ∈ Icc 1 q, χ ((h : ℕ) : ZMod q) * phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ))

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.2: for chi_i mod r_i and r_i dividing q,
c(chi_1, chi_2, q, m) = phi(q)^(-2) c_{chi_1 chi_2 chi_{0,q}}(-m) tau(conj chi_1 chi_{0,q})
tau(conj chi_2 chi_{0,q}). The product with the principal character mod q is the change of
level to q. The value is 0 when r_1 or r_2 does not divide q, which is the summation condition
[r_1, r_2] | q of display 2.3. -/
def pintzCterm1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (q : ℕ) (m : ℤ) : ℂ :=
  if h : r₁ ∣ q ∧ r₂ ∣ q then
    ((Nat.totient q : ℂ) ^ 2)⁻¹ *
      pintzCsum1129 (DirichletCharacter.changeLevel h.1 χ₁ *
        DirichletCharacter.changeLevel h.2 χ₂) (-m) *
      pintzCsum1129 (DirichletCharacter.changeLevel h.1 χ₁⁻¹) 1 *
      pintzCsum1129 (DirichletCharacter.changeLevel h.2 χ₂⁻¹) 1
  else 0

/-- Pintz, arXiv 1804.05561 version 1, page 8, display 2.3: the generalized singular series
S(chi_1, chi_2, m), the sum over q >= 1 with [r_1, r_2] | q of c(chi_1, chi_2, q, m). The term
q = 0 of the Lean sum is 0. -/
def pintzSing1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (m : ℕ) : ℂ :=
  ∑' q : ℕ, pintzCterm1129 χ₁ χ₂ q (m : ℤ)

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.22: U(chi_1, chi_2, m), the maximum of
r_1^2 / (r_1, r_2)^2, r_2^2 / (r_1, r_2)^2, r_1 / (|m|, r_1), r_2 / (|m|, r_2) and the conductor
of chi_1 chi_2. The product chi_1 chi_2 is taken at level [r_1, r_2]. -/
def pintzU1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (m : ℕ) : ℝ :=
  max ((r₁ : ℝ) ^ 2 / (Nat.gcd r₁ r₂ : ℝ) ^ 2) (max ((r₂ : ℝ) ^ 2 / (Nat.gcd r₁ r₂ : ℝ) ^ 2)
    (max ((r₁ : ℝ) / (Nat.gcd m r₁ : ℝ)) (max ((r₂ : ℝ) / (Nat.gcd m r₂ : ℝ))
      (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor : ℕ) : ℝ))))

/-- Pintz, arXiv 1804.05561 version 1, page 36 display 10.24 and page 37 display 10.27: the
coefficient of a pair of singularities in the truncated formula, S(chi_nu, chi_mu, m) under the
printed summation condition [r_nu, r_mu] <= P and 0 for the pairs the print does not sum. -/
def pintzSgCut1129 (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  if ((Nat.lcm w₁.1 w₂.1 : ℕ) : ℝ) ≤ P then pintzSing1129 w₁.2.1 w₂.2.1 n else 0

/-! ### Towards the pole value: the character sum at the trivial character -/

/-- `e(x) e(y) = e(x + y)`. -/
private theorem phase_mul_add1129 (x y : ℝ) : phase131 (x + y) = phase131 x * phase131 y := by
  unfold phase131
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e(x + k) = e(x)` at an integer `k`. -/
private theorem phase_add_int1129 (x : ℝ) (k : ℤ) : phase131 (x + (k : ℝ)) = phase131 x := by
  have h : (2 * (Real.pi : ℂ) * Complex.I * (((x + (k : ℝ) : ℝ)) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (x : ℂ) := by
    push_cast
    ring
  unfold phase131
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- `e(x + k M) = e(x)` for integers `k` and `M`. -/
private theorem phase_add_int_mul1129 (x : ℝ) (k : ℕ) (M : ℤ) :
    phase131 (x + (k : ℝ) * (M : ℝ)) = phase131 x := by
  rw [show (k : ℝ) * (M : ℝ) = ((((k : ℤ) * M : ℤ)) : ℝ) by push_cast; ring]
  exact phase_add_int1129 x ((k : ℤ) * M)

/-- Display 2.1 at the trivial character of level `q`: the character sum is the sum of `e(a m / q)`
over the reduced residues below `q`. -/
private theorem pintzCsum_one_eq1129 (q : ℕ) (m : ℤ) :
    pintzCsum1129 (1 : DirichletCharacter ℂ q) m =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase131 ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [pintzCsum1129]
  rcases Nat.eq_or_lt_of_le hq with h1 | h2
  · -- q = 1
    subst h1
    have hphase0 : phase131 ((0 : ℝ)) = 1 := by simp [phase131]
    have hphase : phase131 ((m : ℝ)) = 1 := by
      have h := phase_add_int1129 0 m
      rw [zero_add] at h
      exact h.trans hphase0
    rw [pintzCsum1129, Finset.Icc_self, Finset.sum_singleton,
      Finset.filter_true_of_mem (fun a _ => Nat.coprime_one_right a), Finset.range_one,
      Finset.sum_singleton]
    simp only [Nat.reduceSucc, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, div_one,
      map_one, one_mul]
    rw [hphase, hphase0]
  · -- q >= 2
    have hq2 : 2 ≤ q := h2
    have hzero : ¬ IsUnit (0 : ZMod q) := by
      rw [show (0 : ZMod q) = ((0 : ℕ) : ZMod q) from by simp, ZMod.isUnit_iff_coprime]
      simp only [Nat.coprime_zero_left]
      omega
    have hstep1 : ∑ h ∈ Finset.Icc 1 q, (1 : DirichletCharacter ℂ q) ((h : ℕ) : ZMod q) *
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
        ∑ h ∈ (Finset.Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 q) (fun h => Nat.Coprime h q)]
      have hoff : ∑ h ∈ (Finset.Icc 1 q).filter (fun h => ¬ Nat.Coprime h q),
          (1 : DirichletCharacter ℂ q) ((h : ℕ) : ZMod q) *
            phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        rw [Finset.mem_filter] at hh
        have hnu : ¬ IsUnit (((h : ℕ)) : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          exact hh.2
        rw [MulCharClass.map_nonunit (1 : DirichletCharacter ℂ q) hnu, zero_mul]
      have hon : ∑ h ∈ (Finset.Icc 1 q).filter (fun h => Nat.Coprime h q),
          (1 : DirichletCharacter ℂ q) ((h : ℕ) : ZMod q) *
            phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
          ∑ h ∈ (Finset.Icc 1 q).filter (fun h => Nat.Coprime h q),
            phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [Finset.mem_filter] at hh
        rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime h q).mpr hh.2), one_mul]
      rw [hon, hoff, add_zero]
    have hset : (Finset.Icc 1 q).filter (fun h => Nat.Coprime h q) =
        (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha1, ha2⟩, hc⟩
        have hlt : a < q := by
          rcases Nat.lt_or_ge a q with h | h
          · exact h
          · exfalso
            have haq : a = q := by omega
            rw [haq, Nat.coprime_self] at hc
            omega
        exact ⟨hlt, hc⟩
      · rintro ⟨hlt, hc⟩
        have ha1 : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · subst h0
            rw [Nat.coprime_zero_left] at hc
            omega
          · exact h0
        exact ⟨⟨ha1, by omega⟩, hc⟩
    rw [pintzCsum1129]
    exact hstep1.trans (by rw [hset])


/-- The number of reduced residues below `q` is `φ(q)`. -/
private theorem card_coprime1129 (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1
  apply Finset.filter_congr
  intro a _
  exact Nat.coprime_comm

/-- The character sum over the reduced residues below `q` is multiplicative in `q`, by the
Chinese remainder theorem. -/
private theorem ramanujan_mul1129 (m n : ℕ) (M : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) :
    (∑ c ∈ (Finset.range (m * n)).filter (fun c => Nat.Coprime c (m * n)),
        phase131 ((c : ℝ) * (M : ℝ) / ((m * n : ℕ) : ℝ))) =
      (∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        phase131 ((a : ℝ) * (M : ℝ) / (m : ℝ))) *
      (∑ b ∈ (Finset.range n).filter (fun b => Nat.Coprime b n),
        phase131 ((b : ℝ) * (M : ℝ) / (n : ℝ))) := by
  set A := (Finset.range m).filter (fun a => Nat.Coprime a m) with hA
  set B := (Finset.range n).filter (fun b => Nat.Coprime b n) with hB
  set C := (Finset.range (m * n)).filter (fun c => Nat.Coprime c (m * n)) with hC
  have hm0 : (m : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < m := by exact_mod_cast hm
    exact h.ne'
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < n := by exact_mod_cast hn
    exact h.ne'
  have hR : (∑ a ∈ A, phase131 ((a : ℝ) * (M : ℝ) / (m : ℝ))) *
        (∑ b ∈ B, phase131 ((b : ℝ) * (M : ℝ) / (n : ℝ))) =
      ∑ x ∈ A ×ˢ B, phase131 ((x.1 : ℝ) * (M : ℝ) / (m : ℝ) +
        (x.2 : ℝ) * (M : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact (phase_mul_add1129 _ _).symm
  let i : ℕ × ℕ → ℕ := fun x => (x.1 * n + x.2 * m) % (m * n)
  have hmnpos : 0 < m * n := by positivity
  have hi : ∀ x ∈ A ×ˢ B, i x ∈ C := by
    intro x hx
    rw [Finset.mem_product] at hx
    have ha := (Finset.mem_filter.mp hx.1).2
    have hb := (Finset.mem_filter.mp hx.2).2
    rw [hC, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hmnpos, ?_⟩
    have h1 : Nat.Coprime m (x.1 * n + x.2 * m) := by
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.Coprime.mul_right ha.symm hmn
    have h2 : Nat.Coprime n (x.1 * n + x.2 * m) := by
      rw [add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.Coprime.mul_right hb.symm hmn.symm
    have h3 : Nat.Coprime (m * n) (x.1 * n + x.2 * m) :=
      (Nat.Coprime.mul_right h1.symm h2.symm).symm
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact h3
  have hinj : Set.InjOn i (A ×ˢ B : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp hx.1).1
    have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hx.2).1
    have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp hy.1).1
    have hb2 := Finset.mem_range.mp (Finset.mem_filter.mp hy.2).1
    have hE : x.1 * n + x.2 * m ≡ y.1 * n + y.2 * m [MOD m * n] := hxy
    have hEm := hE.of_mul_right n
    have hEn := hE.of_mul_left m
    have e1 : x.1 * n ≡ y.1 * n [MOD m] := by
      unfold Nat.ModEq at hEm ⊢
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hEm
    have e2 : x.2 * m ≡ y.2 * m [MOD n] := by
      unfold Nat.ModEq at hEn ⊢
      rwa [add_comm, Nat.add_mul_mod_self_right, add_comm,
        Nat.add_mul_mod_self_right] at hEn
    have f1 := Nat.ModEq.cancel_right_of_coprime hmn e1
    have f2 := Nat.ModEq.cancel_right_of_coprime hmn.symm e2
    unfold Nat.ModEq at f1 f2
    rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at f1
    rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at f2
    exact Prod.ext f1 f2
  have himg : (A ×ˢ B).image i = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact hi x hx
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA, hB, hC,
        card_coprime1129, card_coprime1129, card_coprime1129, Nat.totient_mul hmn]
  have hangle : ∀ x ∈ A ×ˢ B, phase131 ((x.1 : ℝ) * (M : ℝ) / (m : ℝ) +
      (x.2 : ℝ) * (M : ℝ) / (n : ℝ)) =
      phase131 (((x.1 * n + x.2 * m) % (m * n) : ℕ) * (M : ℝ) / ((m * n : ℕ) : ℝ)) := by
    intro x _
    set c := x.1 * n + x.2 * m with hcdef
    have hcast : ((c % (m * n) : ℕ) : ℝ) = (c : ℝ) - ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ) := by
      have hdiv := Nat.mod_add_div c (m * n)
      have h2 : ((c % (m * n) : ℕ) : ℝ) + ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ) =
          (c : ℝ) := by
        exact_mod_cast hdiv
      linarith
    have hmnR : ((m * n : ℕ) : ℝ) ≠ 0 := by
      have h : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
        have : (0 : ℕ) < m * n := hmnpos
        exact_mod_cast this
      exact h.ne'
    have hmul : (c : ℝ) = (x.1 : ℝ) * (n : ℝ) + (x.2 : ℝ) * (m : ℝ) := by
      rw [hcdef]
      push_cast
      ring
    have hstep : (x.1 : ℝ) * (M : ℝ) / (m : ℝ) + (x.2 : ℝ) * (M : ℝ) / (n : ℝ) =
        (c : ℝ) * (M : ℝ) / ((m * n : ℕ) : ℝ) := by
      have hcastmn : (((m * n : ℕ)) : ℝ) = (m : ℝ) * (n : ℝ) := by push_cast; ring
      rw [hmul, hcastmn]
      field_simp
    have hcR : (c : ℝ) = ((c % (m * n) : ℕ) : ℝ) +
        ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ) := by
      have hdiv := Nat.mod_add_div c (m * n)
      have h2 : ((c % (m * n) : ℕ) : ℝ) + ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ) =
          (c : ℝ) := by
        exact_mod_cast hdiv
      linarith
    have h2 : (((c % (m * n) : ℕ) : ℝ) + ((m * n : ℕ) : ℝ) * ((c / (m * n) : ℕ) : ℝ)) *
        (M : ℝ) / ((m * n : ℕ) : ℝ) =
        ((c % (m * n) : ℕ) : ℝ) * (M : ℝ) / ((m * n : ℕ) : ℝ) +
          ((c / (m * n) : ℕ) : ℝ) * (M : ℝ) := by
      field_simp
    have h1 : (x.1 : ℝ) * (M : ℝ) / (m : ℝ) + (x.2 : ℝ) * (M : ℝ) / (n : ℝ) =
        ((c % (m * n) : ℕ) : ℝ) * (M : ℝ) / ((m * n : ℕ) : ℝ) +
          ((c / (m * n) : ℕ) : ℝ) * (M : ℝ) := by
      rw [hstep, hcR, h2]
    rw [h1, phase_add_int_mul1129]
  rw [hR, ← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl (fun x hx => (hangle x hx).symm)


/-- `e(a N / q)` is the `a`-th power of `e(N / q)`. -/
private theorem phase_pow1129 (N q a : ℕ) :
    phase131 ((a : ℝ) * (N : ℝ) / (q : ℝ)) =
      (phase131 ((N : ℝ) / (q : ℝ))) ^ a := by
  induction a with
  | zero => simp [phase131]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * (N : ℝ) / (q : ℝ) =
        (k : ℝ) * (N : ℝ) / (q : ℝ) + (N : ℝ) / (q : ℝ) by
      push_cast; ring]
    rw [phase_mul_add1129, ih, pow_succ]

/-- The full geometric sum `Σ_{a < q} e(a N / q)` vanishes when `q ∤ N`. -/
private theorem sum_phase_range1129 (q N : ℕ) (hq : 1 ≤ q) (hN : ¬ q ∣ N) :
    ∑ a ∈ Finset.range q, phase131 ((a : ℝ) * (N : ℝ) / (q : ℝ)) = 0 := by
  have hqR : (q : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < q := by exact_mod_cast hq
    exact h.ne'
  set ζ := phase131 ((N : ℝ) / (q : ℝ)) with hζ
  have hterm : ∀ a : ℕ, phase131 ((a : ℝ) * (N : ℝ) / (q : ℝ)) = ζ ^ a := by
    intro a
    rw [phase_pow1129 N q a, hζ]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  have hq1 : ζ ^ q = 1 := by
    rw [← hterm q]
    have hdiv : ((q : ℝ) * (N : ℝ) / (q : ℝ)) = (N : ℝ) := by field_simp
    rw [hdiv]
    have hexp : phase131 ((N : ℝ)) = 1 := by
      unfold phase131
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (((N : ℝ)) : ℂ)) =
        (N : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I N
    exact hexp
  have hne : ζ ≠ 1 := by
    intro h1
    rw [hζ] at h1
    unfold phase131 at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcancel : (((N : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      have hk' : (2 * (Real.pi : ℂ) * Complex.I) * ((((N : ℝ) / (q : ℝ) : ℝ)) : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
        rw [hk]
        ring
      exact mul_left_cancel₀ hI hk'
    have hxreal : (N : ℝ) / (q : ℝ) = (k : ℝ) := by
      have h2 : ((((N : ℝ) / (q : ℝ) : ℝ)) : ℂ) = (((k : ℝ)) : ℂ) := by
        rw [hcancel]
        push_cast
        ring
      exact_mod_cast h2
    have hNreal : (N : ℝ) = (k : ℝ) * (q : ℝ) := by
      rw [div_eq_iff hqR] at hxreal
      linarith [hxreal]
    have hNint : (N : ℤ) = k * (q : ℤ) := by exact_mod_cast hNreal
    exact hN (Int.natCast_dvd_natCast.mp ⟨k, by rw [hNint]; ring⟩)
  rw [geom_sum_eq hne, hq1]
  simp

/-- The full geometric sum at a prime: `p` terms when `p ∣ N`, and `0` otherwise. -/
private theorem sum_phase_prime1129 (p N : ℕ) (hp : p.Prime) :
    ∑ a ∈ Finset.range p, phase131 ((a : ℝ) * (N : ℝ) / (p : ℝ)) =
      if p ∣ N then (p : ℂ) else 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have hone : ∀ a : ℕ, phase131 ((a : ℝ) * (N : ℝ) / (p : ℝ)) = 1 := by
      intro a
      have harg : (a : ℝ) * (N : ℝ) / (p : ℝ) = (((a * k : ℕ)) : ℝ) := by
        rw [hk]; push_cast; field_simp
      rw [harg]
      unfold phase131
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((((a * k : ℕ)) : ℝ) : ℂ)) =
        (((a * k : ℕ)) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    rw [Finset.sum_congr rfl (fun a _ => hone a), Finset.sum_const, Finset.card_range]
    push_cast
    ring
  · exact sum_phase_range1129 p N hp1 h

/-- `c_p(N) = p - 1` if `p ∣ N` and `-1` otherwise, at a prime `p`. -/
private theorem csum_prime1129 (p N : ℕ) (hp : p.Prime) :
    ∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
        phase131 ((a : ℝ) * (N : ℝ) / (p : ℝ)) =
      if p ∣ N then ((p : ℂ) - 1) else (-1 : ℂ) := by
  have hset : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hc⟩
      refine ⟨?_, hlt⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hc
      exact hp.ne_one hc
    · rintro ⟨hne, hlt⟩
      refine ⟨hlt, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      exact hne (Nat.eq_zero_of_dvd_of_lt hd hlt)
  rw [hset]
  have hmem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hzero : phase131 (((0 : ℕ) : ℝ) * (N : ℝ) / (p : ℝ)) = 1 := by simp [phase131]
  have hsplit := Finset.add_sum_erase (Finset.range p)
    (fun a : ℕ => phase131 ((a : ℝ) * (N : ℝ) / (p : ℝ))) hmem
  rw [hzero, sum_phase_prime1129 p N hp] at hsplit
  have hE : ∑ x ∈ (Finset.range p).erase 0, phase131 ((x : ℝ) * (N : ℝ) / (p : ℝ)) =
      (if p ∣ N then (p : ℂ) else 0) - 1 := by
    rw [← hsplit]
    ring
  rw [hE]
  split_ifs
  · ring
  · ring

/-- `c_{p^e}(1) = 0` at a prime power with `e >= 2`. -/
private theorem csum_prime_pow1129 (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    ∑ a ∈ (Finset.range (p ^ e)).filter (fun a => Nat.Coprime a (p ^ e)),
        phase131 ((a : ℝ) * (1 : ℝ) / (((p ^ e) : ℕ) : ℝ)) = 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : ((p : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact h.ne'
  have hpp0 : ((p : ℝ)) ^ (e - 1) ≠ 0 := pow_ne_zero _ hp0
  have hq2 : 2 ≤ p ^ e := by
    have h1 : p ≤ p ^ e := Nat.le_self_pow (by omega : e ≠ 0) p
    omega
  have hnotdvd : ¬ p ^ e ∣ 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num : (0:ℕ) < 1) h
    omega
  have hppe : ∀ k : ℕ, 1 ≤ k → p ^ (k + 1) = p * p ^ k := by
    intro k _
    rw [pow_succ']
  have hfull : ∑ a ∈ Finset.range (p ^ e), phase131 ((a : ℝ) * (1 : ℝ) / (((p ^ e) : ℕ) : ℝ)) = 0 := by
    simpa using sum_phase_range1129 (p ^ e) 1 (by omega) hnotdvd
  have hnc : (Finset.range (p ^ e)).filter (fun a => ¬ Nat.Coprime a (p ^ e)) =
      (Finset.range (p ^ (e - 1))).image (fun b => p * b) := by
    have hes : p ^ e = p * p ^ (e - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hncop⟩
      have hpdvd : p ∣ a := by
        by_contra hnd
        exact hncop ((Nat.coprime_pow_right_iff (by omega : 0 < e) a p).mpr
          ((hp.coprime_iff_not_dvd).mpr hnd).symm)
      obtain ⟨b, rfl⟩ := hpdvd
      refine ⟨b, ?_, rfl⟩
      rw [hes] at hlt
      exact (Nat.mul_lt_mul_left hp.pos).mp hlt
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hes]
        exact (Nat.mul_lt_mul_left hp.pos).mpr hb
      · intro hc
        have h1 : Nat.Coprime (p * b) p :=
          (Nat.coprime_pow_right_iff (by omega : 0 < e) (p * b) p).mp hc
        rw [Nat.coprime_mul_iff_left, Nat.coprime_self] at h1
        exact hp.ne_one h1.1
  have hnc0 : ∑ a ∈ (Finset.range (p ^ e)).filter (fun a => ¬ Nat.Coprime a (p ^ e)),
      phase131 ((a : ℝ) * (1 : ℝ) / (((p ^ e) : ℕ) : ℝ)) = 0 := by
    rw [hnc]
    rw [Finset.sum_image]
    · have hterm : ∀ b : ℕ,
          phase131 (((p * b : ℕ) : ℝ) * (1 : ℝ) / (((p ^ e) : ℕ) : ℝ)) =
          phase131 ((b : ℝ) * (1 : ℝ) / (((p ^ (e - 1)) : ℕ) : ℝ)) := by
        intro b
        have hpe : ((p ^ e : ℕ) : ℝ) = (p : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) := by
          have h2 : p ^ e = p * p ^ (e - 1) := by
            rw [← Nat.pow_succ']
            congr 1
            omega
          rw [h2]
          push_cast
          ring
        rw [hpe]
        congr 1
        push_cast
        field_simp
      rw [Finset.sum_congr rfl (fun b _ => hterm b)]
      have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
      have h2 : ¬ (p ^ (e - 1)) ∣ 1 := by
        intro h
        have h3 := Nat.le_of_dvd (by norm_num : (0:ℕ) < 1) h
        have h4 : 2 ≤ p ^ (e - 1) := by
          have h5 : p ≤ p ^ (e - 1) := Nat.le_self_pow (by omega : e - 1 ≠ 0) p
          omega
        omega
      simpa using sum_phase_range1129 (p ^ (e - 1)) 1 h1 h2
    · intro b _ c _ hbc
      exact Nat.eq_of_mul_eq_mul_left hp.pos hbc
  have hnc0' : ∑ a ∈ (Finset.range (p ^ e)).filter (fun a => ¬ Nat.Coprime a (p ^ e)),
      phase131 ((a : ℝ) * (1 : ℝ) / (((p ^ e) : ℕ) : ℝ)) = 0 := by
    simpa using hnc0
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ e))
    (fun a => Nat.Coprime a (p ^ e))] at hfull
  rw [hnc0', add_zero] at hfull
  simpa using hfull


/-- The general geometric sum `Σ_{a < q} e(a M / q)` at an integer `M` vanishes unless `q ∣ M`. -/
private theorem sum_phase_range_int1129 (q : ℕ) (M : ℤ) (hq : 1 ≤ q) (hM : ¬ (q : ℤ) ∣ M) :
    ∑ a ∈ Finset.range q, phase131 ((a : ℝ) * (M : ℝ) / (q : ℝ)) = 0 := by
  have hqR : (q : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < q := by exact_mod_cast hq
    exact h.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqR
  set ζ := phase131 ((M : ℝ) / (q : ℝ)) with hζ
  have hpow : ∀ a : ℕ, phase131 ((a : ℝ) * (M : ℝ) / (q : ℝ)) = ζ ^ a := by
    intro a
    induction a with
    | zero => simp [phase131]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * (M : ℝ) / (q : ℝ) =
          (k : ℝ) * (M : ℝ) / (q : ℝ) + (M : ℝ) / (q : ℝ) by push_cast; ring]
      rw [phase_mul_add1129, ih, pow_succ]
  rw [Finset.sum_congr rfl (fun a _ => hpow a)]
  have hq1 : ζ ^ q = 1 := by
    rw [← hpow q]
    have hdiv : ((q : ℝ) * (M : ℝ) / (q : ℝ)) = (M : ℝ) := by field_simp
    rw [hdiv]
    unfold phase131
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((M : ℝ) : ℂ)) =
      (M : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I M
  have hne : ζ ≠ 1 := by
    intro h1
    rw [hζ] at h1
    unfold phase131 at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcancel : (((M : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      have hk' : (2 * (Real.pi : ℂ) * Complex.I) * ((((M : ℝ) / (q : ℝ) : ℝ)) : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
        rw [hk]; ring
      exact mul_left_cancel₀ hI hk'
    have hxreal : (M : ℝ) / (q : ℝ) = (k : ℝ) := by
      have h2 : ((((M : ℝ) / (q : ℝ) : ℝ)) : ℂ) = (((k : ℝ)) : ℂ) := by
        rw [hcancel]; push_cast; ring
      exact_mod_cast h2
    have hMreal : (M : ℝ) = (k : ℝ) * (q : ℝ) := by
      rw [div_eq_iff hqR] at hxreal
      linarith [hxreal]
    have hMint : M = k * (q : ℤ) := by exact_mod_cast hMreal
    exact hM ⟨k, by rw [hMint]; ring⟩
  rw [geom_sum_eq hne, hq1]
  simp

/-- The summand of display 2.2 at the pole pair, as a product of geometric sums. -/
private theorem pintzCterm_one_eq1129 (q n : ℕ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ) =
      ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase131 ((a : ℝ) * ((-(n : ℤ)) : ℝ) / (q : ℝ))) *
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase131 ((a : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          phase131 ((a : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) := by
  unfold pintzCterm1129
  rw [dif_pos ⟨one_dvd q, one_dvd q⟩]
  rw [inv_one, DirichletCharacter.changeLevel_one]
  simp only [one_mul]
  rw [pintzCsum_one_eq1129 q (-(n : ℤ)), pintzCsum_one_eq1129 q (1 : ℤ)]
  push_cast
  ring

/-- The summand of display 2.2 at the pole pair is multiplicative in `q`. -/
private theorem pintzCterm_one_mul1129 (n : ℕ) :
    ∀ {m q : ℕ}, Nat.Coprime m q →
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (m * q) (n : ℤ) =
        pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m (n : ℤ) *
          pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ) := by
  intro m q h
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    have hq1 : q = 1 := (Nat.coprime_zero_left q).mp h
    subst hq1
    simp [pintzCterm1129]
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1
    simp [pintzCterm1129]
  rw [pintzCterm_one_eq1129 (m * q) n, pintzCterm_one_eq1129 m n, pintzCterm_one_eq1129 q n,
    Nat.totient_mul h]
  rw [← Int.cast_neg]
  rw [ramanujan_mul1129 m q (-(n : ℤ)) hm hq h, ramanujan_mul1129 m q 1 hm hq h]
  push_cast
  ring


/-- The full geometric sum at a prime, for an integer argument. -/
private theorem sum_phase_prime_int1129 (p : ℕ) (M : ℤ) (hp : p.Prime) :
    ∑ a ∈ Finset.range p, phase131 ((a : ℝ) * (M : ℝ) / (p : ℝ)) =
      if (p : ℤ) ∣ M then (p : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have hone : ∀ a : ℕ, phase131 ((a : ℝ) * (M : ℝ) / (p : ℝ)) = 1 := by
      intro a
      have hp0 : ((p : ℝ)) ≠ 0 := by
        have h' : (0 : ℝ) < p := by exact_mod_cast hp.pos
        exact h'.ne'
      have harg : (a : ℝ) * (M : ℝ) / (p : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        rw [hk]
        push_cast
        field_simp
      rw [harg]
      unfold phase131
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (((((a : ℤ) * k : ℤ)) : ℝ) : ℂ)) =
        ((((a : ℤ) * k : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [Finset.sum_congr rfl (fun a _ => hone a), Finset.sum_const, Finset.card_range]
    push_cast
    ring
  · exact sum_phase_range_int1129 p M hp.one_le h

/-- `c_p(M) = p - 1` if `p ∣ M` and `-1` otherwise, for an integer argument. -/
private theorem csum_prime_int1129 (p : ℕ) (M : ℤ) (hp : p.Prime) :
    ∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
        phase131 ((a : ℝ) * (M : ℝ) / (p : ℝ)) =
      if (p : ℤ) ∣ M then ((p : ℂ) - 1) else (-1 : ℂ) := by
  have hset : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hc⟩
      refine ⟨?_, hlt⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hc
      exact hp.ne_one hc
    · rintro ⟨hne, hlt⟩
      refine ⟨hlt, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      exact hne (Nat.eq_zero_of_dvd_of_lt hd hlt)
  rw [hset]
  have hmem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hzero : phase131 (((0 : ℕ) : ℝ) * (M : ℝ) / (p : ℝ)) = 1 := by simp [phase131]
  have hsplit := Finset.add_sum_erase (Finset.range p)
    (fun a : ℕ => phase131 ((a : ℝ) * (M : ℝ) / (p : ℝ))) hmem
  rw [hzero, sum_phase_prime_int1129 p M hp] at hsplit
  have hE : ∑ x ∈ (Finset.range p).erase 0, phase131 ((x : ℝ) * (M : ℝ) / (p : ℝ)) =
      (if (p : ℤ) ∣ M then (p : ℂ) else 0) - 1 := by
    rw [← hsplit]
    ring
  rw [hE]
  split_ifs
  · ring
  · ring

/-- Display 1.20 at a prime, the summand of display 2.2 at the pole pair. -/
private theorem cterm_one_prime1129 (n p : ℕ) (hp : p.Prime) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) p (n : ℤ) =
      if p ∣ n then ((p : ℂ) - 1)⁻¹ else -(((p : ℂ) - 1) ^ 2)⁻¹ := by
  rw [pintzCterm_one_eq1129 p n]
  have hA : (∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
      phase131 ((a : ℝ) * ((-(n : ℤ)) : ℝ) / (p : ℝ))) =
      if p ∣ n then ((p : ℂ) - 1) else (-1 : ℂ) := by
    have h := csum_prime_int1129 p (-(n : ℤ)) hp
    rw [← Int.cast_neg, h]
    have hiff : ((p : ℤ) ∣ -(n : ℤ)) ↔ p ∣ n := by
      rw [Int.dvd_neg, Int.natCast_dvd_natCast]
    simp only [hiff]
  have hB : (∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
      phase131 ((a : ℝ) * ((1 : ℤ) : ℝ) / (p : ℝ))) = (-1 : ℂ) := by
    have h := csum_prime_int1129 p 1 hp
    rw [h]
    have h1 : ¬ ((p : ℤ) ∣ 1) := by
      intro hd
      have h3 : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
      have h4 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      omega
    rw [if_neg h1]
  have hphi : ((Nat.totient p : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    norm_num
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    intro h0
    have hre : ((p : ℝ) - 1) = 0 := by
      have h1 := congrArg Complex.re h0
      simpa using h1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  rw [hA, hB, hphi]
  split_ifs with h
  · field_simp
  · field_simp

/-- The summand of display 2.2 at the pole pair vanishes at prime powers `p^e`, `e >= 2`. -/
private theorem cterm_one_prime_pow1129 (n p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (p ^ e) (n : ℤ) = 0 := by
  rw [pintzCterm_one_eq1129 (p ^ e) n]
  have hB : (∑ a ∈ (Finset.range (p ^ e)).filter (fun a => Nat.Coprime a (p ^ e)),
      phase131 ((a : ℝ) * ((1 : ℤ) : ℝ) / (((p ^ e) : ℕ) : ℝ))) = 0 := by
    simpa using csum_prime_pow1129 p e hp he
  rw [hB]
  ring

/-- An Euler factor of a function vanishing on prime powers `p^e`, `e >= 2`. -/
private theorem tsum_prime_pow_eq1129 (g : ℕ → ℝ) (hg1 : g 1 = 1) {p : ℕ}
    (hpe : ∀ e, 2 ≤ e → g (p ^ e) = 0) : ∑' e : ℕ, g (p ^ e) = 1 + g p := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, hg1]
  · intro e he
    simp only [Finset.mem_range, not_lt] at he
    exact hpe e he

/-- Partial sums of a nonnegative multiplicative function are bounded by its Euler product. -/
private theorem sum_range_le_of_mult1129 (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hgmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n)
    (hg0 : ∀ q, 0 ≤ g q) (hgz : g 0 = 0)
    (hpsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖g (p ^ e)‖)) (N : ℕ) :
    ∑ i ∈ Finset.range N, g i ≤ ∏ p ∈ N.primesBelow, ∑' e, g (p ^ e) := by
  obtain ⟨_, hhas⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg1 hgmul hpsum N
  have hind := hasSum_subtype_iff_indicator.mp hhas
  have heq : ∑ i ∈ Finset.range N, g i =
      ∑ i ∈ Finset.range N, (Set.indicator (Nat.smoothNumbers N) g) i := by
    apply Finset.sum_congr rfl; intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hgz]; by_cases h0 : (0 : ℕ) ∈ Nat.smoothNumbers N
      · rw [Set.indicator_of_mem h0, hgz]
      · rw [Set.indicator_of_notMem h0]
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (Finset.mem_range.mp hi))]
  rw [heq]
  exact sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hg0 j) i) hind

/-- `∑ m, C / m^2` is summable. -/
private theorem summable_div_sq1129 (C : ℝ) : Summable (fun m : ℕ => C / (m : ℝ) ^ 2) := by
  have h1 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have h2 : Summable (fun m : ℕ => C * ((1 : ℝ) / (m : ℝ) ^ 2)) := h1.mul_left C
  refine h2.congr (fun m => ?_)
  simp only [mul_one_div]

/-- The Euler product over the primes below `N` is bounded by the exponential of the series. -/
private theorem prod_primesBelow_le_exp1129 (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg0 : ∀ q, 0 ≤ g q) (hgp : ∀ {p : ℕ}, p.Prime → g p ≤ C / (p : ℝ) ^ 2) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 + g p) ≤ Real.exp (∑' m : ℕ, C / (m : ℝ) ^ 2) := by
  have h1 : ∏ p ∈ N.primesBelow, (1 + g p) ≤ ∏ p ∈ N.primesBelow, Real.exp (C / (p : ℝ) ^ 2) := by
    apply Finset.prod_le_prod₀ (fun p _ => by linarith [hg0 p])
    intro p hp
    have h2 := hgp (Nat.prime_of_mem_primesBelow hp)
    have h3 := Real.add_one_le_exp (C / (p : ℝ) ^ 2)
    linarith
  refine h1.trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsub : N.primesBelow ⊆ Finset.range N := fun p hp => (Finset.mem_filter.mp hp).1
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => div_nonneg hC (by positivity))) ?_
  exact (summable_div_sq1129 C).sum_le_tsum (Finset.range N)
    (fun i _ => div_nonneg hC (by positivity))

/-- The prime factor of the summand of display 2.2 at the pole pair is `O(p^(-2))`. -/
private theorem cterm_one_prime_bound1129 (n : ℕ) (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) :
    ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) p (n : ℤ)‖ ≤
      (16 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
  rw [cterm_one_prime1129 n p hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hnp : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpr : ‖(((p : ℂ) - 1))‖ = (p : ℝ) - 1 := by
    have hcast : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  split_ifs with h
  · have hpn : (p : ℝ) ≤ (n : ℝ) := by
      have h1 : p ≤ n := Nat.le_of_dvd (by omega : 0 < n) h
      exact_mod_cast h1
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h1' : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have h2 : (p : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [norm_inv, hpr, inv_eq_one_div, div_le_div_iff₀ h1 hpos]
    have h3 : (p : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((p : ℝ) - 1) := by
      calc (p : ℝ) ^ 2 = (p : ℝ) ^ 2 * 1 := by ring
        _ ≤ (n : ℝ) ^ 2 * ((p : ℝ) - 1) :=
            mul_le_mul h2 h1' (by linarith) (by positivity)
    nlinarith
  · have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpr2 : ‖(((p : ℂ) - 1) ^ 2)‖ = ((p : ℝ) - 1) ^ 2 := by
      rw [norm_pow, hpr]
    have h6 : (p : ℝ) ^ 2 ≤ 16 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : (p : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 := by
      calc (p : ℝ) ^ 2 ≤ 16 * ((p : ℝ) - 1) ^ 2 := h6
        _ ≤ 16 * (n : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [norm_neg, norm_inv, hpr2, inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos]
    nlinarith

/-- The summand of display 2.2 at the pole pair is absolutely summable. -/
private theorem cterm_one_summable1129 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ =>
      ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)‖) := by
  have hsum1 : ∀ M : ℤ, (∑ a ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1),
      phase131 ((a : ℝ) * (M : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
    intro M
    simp [phase131]
  have hg1 : ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1
      (n : ℤ)‖ = 1 := by
    rw [pintzCterm_one_eq1129 1 n, ← Int.cast_neg]
    simp only [hsum1, Nat.totient_one]
    norm_num
  have hgmul : ∀ {m q : ℕ}, Nat.Coprime m q →
      ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (m * q)
          (n : ℤ)‖ =
        ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m (n : ℤ)‖ *
          ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)‖ := by
    intro m q h
    rw [pintzCterm_one_mul1129 n h, norm_mul]
  have hgz : ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 0
      (n : ℤ)‖ = 0 := by
    rw [show pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 0 (n : ℤ) = 0 by
      simp [pintzCterm1129]]
    simp
  have hpe : ∀ {p : ℕ}, p.Prime → ∀ e, 2 ≤ e →
      ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (p ^ e)
        (n : ℤ)‖ = 0 := by
    intro p hp e he
    rw [cterm_one_prime_pow1129 n p e hp he, norm_zero]
  have hpsum : ∀ {p : ℕ}, p.Prime →
      Summable (fun e : ℕ =>
        ‖‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (p ^ e)
          (n : ℤ)‖‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    rw [hpe hp e he, norm_zero]
  refine summable_of_sum_range_le
    (fun q => norm_nonneg (pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)))
    (c := Real.exp (∑' m : ℕ, 16 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2)) ?_
  intro N
  refine (sum_range_le_of_mult1129
    (fun q => ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)‖)
    hg1 hgmul (fun q => norm_nonneg _) hgz hpsum N).trans ?_
  have hfac : ∏ p ∈ N.primesBelow, ∑' e,
        ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (p ^ e) (n : ℤ)‖ =
      ∏ p ∈ N.primesBelow, (1 + ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1)
        (1 : DirichletCharacter ℂ 1) p (n : ℤ)‖) :=
    Finset.prod_congr rfl (fun p hp =>
      tsum_prime_pow_eq1129
        (fun q => ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)‖)
        hg1 (hpe (Nat.prime_of_mem_primesBelow hp)))
  rw [hfac]
  exact prod_primesBelow_le_exp1129 _ _
    (by positivity) (fun q => norm_nonneg _) (fun hp => cterm_one_prime_bound1129 n hn hp) N

/-! ### Transplants for displays 1.20 and 1.21

The five in-tree modules that prove `pintz_sing_bound758` and `pintz_sing_decay758` cannot be
imported: their import closure runs through this file (`PintzGauss758` imports
`SPLIT_elaz_sing_series1129`, which imports `SPLIT_elaz_sing_pole1129`, which imports this
file). Their proofs are copied here as private helpers, with the definitions the lab rules forbid
written out inline. The CRT and totient-ratio inputs are private theorems above. The later
`decay1129` helpers prove the lifted-Gauss bounds directly for `pintzCsum1129`, so the file keeps
exactly its original import.
-/

open DirichletCharacter
open LeanLab.ChenExplicit


open Finset ZMod DirichletCharacter

/-! ### Transplants for the import rule

`LeanLab.RieselVaughan1983.GaussImprim` and `LeanLab.Perelli1996.TotientRatio320` are Mathlib-only
modules, so their content that this file uses is restated here as private theorems, and the file
needs one added import instead of three. `crt` itself is not introduced as a definition -- the lab
forbids new definitions -- but written out as the term `x n₂ + y n₁` wherever it was used. -/

/-- The CRT parametrisation `(x, y) ↦ x n₂ + y n₁` of `ZMod (n₁ n₂)`, left component. -/
private theorem crt_cast_left1129 {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (p : ZMod n1 × ZMod n2) :
    ZMod.castHom (Dvd.intro n2 rfl) (ZMod n1) (((p.1.val * n2 + p.2.val * n1 : ℕ)) : ZMod (n1 * n2)) = p.1 * n2 := by
  simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self,
    mul_zero, add_zero, natCast_zmod_val]

private theorem crt_cast_right1129 {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (p : ZMod n1 × ZMod n2) :
    ZMod.castHom (Dvd.intro_left n1 rfl) (ZMod n2) (((p.1.val * n2 + p.2.val * n1 : ℕ)) : ZMod (n1 * n2)) = p.2 * n1 := by
  simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self,
    mul_zero, zero_add, natCast_zmod_val]

private theorem crt_bijective1129 {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (h : n1.Coprime n2) :
    Function.Bijective (fun p : ZMod n1 × ZMod n2 => (((p.1.val * n2 + p.2.val * n1 : ℕ)) : ZMod (n1 * n2))) := by
  have : NeZero (n1 * n2) := ⟨Nat.mul_ne_zero (NeZero.ne n1) (NeZero.ne n2)⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' hp => ?_, by simp [ZMod.card]⟩
  have u2 : IsUnit (n2 : ZMod n1) := (ZMod.isUnit_iff_coprime n2 n1).mpr h.symm
  have u1 : IsUnit (n1 : ZMod n2) := (ZMod.isUnit_iff_coprime n1 n2).mpr h
  have e1 := congrArg (ZMod.castHom (Dvd.intro n2 rfl) (ZMod n1)) hp
  have e2 := congrArg (ZMod.castHom (Dvd.intro_left n1 rfl) (ZMod n2)) hp
  rw [crt_cast_left1129, crt_cast_left1129] at e1
  rw [crt_cast_right1129, crt_cast_right1129] at e2
  exact Prod.ext (u2.mul_left_inj.mp e1) (u1.mul_left_inj.mp e2)

private theorem changeLevel_apply_split1129 {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (χ1 : DirichletCharacter ℂ n1)
    (a : ZMod (n1 * n2)) :
    changeLevel (Dvd.intro n2 rfl) χ1 a =
      χ1 (ZMod.castHom (Dvd.intro n2 rfl) (ZMod n1) a) *
        (1 : DirichletCharacter ℂ n2) (ZMod.castHom (Dvd.intro_left n1 rfl) (ZMod n2) a) := by
  have : NeZero (n1 * n2) := ⟨Nat.mul_ne_zero (NeZero.ne n1) (NeZero.ne n2)⟩
  by_cases ha : IsUnit a
  · have e := changeLevel_eq_cast_of_dvd χ1 (Dvd.intro n2 rfl) ha.unit
    rw [ha.unit_spec] at e
    rw [e, MulChar.one_apply (ha.map _), mul_one, ZMod.castHom_apply]
  · rw [MulChar.map_nonunit _ ha]
    have hv : a = ((a.val : ℕ) : ZMod (n1 * n2)) := (natCast_zmod_val a).symm
    by_cases u1 : IsUnit (ZMod.castHom (Dvd.intro n2 rfl) (ZMod n1) a)
    · by_cases u2 : IsUnit (ZMod.castHom (Dvd.intro_left n1 rfl) (ZMod n2) a)
      · exfalso; apply ha
        rw [hv, map_natCast] at u1 u2
        rw [hv, ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.mul_right ((ZMod.isUnit_iff_coprime _ _).mp u1)
          ((ZMod.isUnit_iff_coprime _ _).mp u2)
      · rw [MulChar.map_nonunit _ u2, mul_zero]
    · rw [MulChar.map_nonunit _ u1, zero_mul]


/-! ### The totient-ratio bound

Perelli 1996, page 481 equation 2: `n / φ(n) ≤ 2 (1 + log n)`, with the telescoping product and the
reciprocal Euler product it rests on. -/

/-- Telescoping: `∏_{p=3}^{M} (1 - 1/(p-1)²) = M / (2(M-1))` for `M ≥ 2`. -/
private theorem tele1129 (M : ℕ) (hM : 2 ≤ M) :
    ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) = (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.prod_insert (by simp), ih]
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : (M : ℝ) - 1 ≠ 0 := by intro h; linarith
    have h2 : ((M + 1 : ℕ) : ℝ) - 1 = M := by push_cast; ring
    rw [h2]
    have h3 : (M : ℝ) ≠ 0 := by intro h; linarith
    field_simp
    push_cast
    ring

/-- Over any finite set `T` of integers `≥ 3`, `∏ (1 - 1/(p-1)²) ≥ 1/2`. -/
private theorem prod_ge_half1129 (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set M := max 2 (T.sup id) with hMdef
  have hM : 2 ≤ M := le_max_left _ _
  have hsub : T ⊆ Icc 3 M := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨hT p hp, le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
  have hfac : ∀ p ∈ Icc 3 M, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    have h4 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one h4]; nlinarith
    exact ⟨by linarith, by linarith [one_div_pos.2 h4]⟩
  have hsplit := Finset.prod_sdiff hsub (f := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1) ^ 2)
  have hle : ∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (hfac p (Finset.sdiff_subset hp)).1)
      (fun p hp => (hfac p (Finset.sdiff_subset hp)).2)
  have hnn : 0 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    Finset.prod_nonneg (fun p hp => (hfac p (hsub hp)).1)
  have htele := tele1129 M hM
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hhalf : (1 : ℝ) / 2 ≤ (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  calc (1 : ℝ) / 2 ≤ ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by rw [htele]; exact hhalf
    _ = (∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := hsplit.symm
    _ ≤ 1 * ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by gcongr
    _ = _ := one_mul _

/-- The reciprocal Euler product for the positive totient ratio. -/
private theorem ratio_eq_product1129 (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hEuler : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  have hid : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
      (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  apply (div_eq_iff hφ.ne').mpr
  rw [hEuler]
  nlinarith [congrArg (fun x : ℝ => (n : ℝ) * x) hid]

/-- The totient ratio is at most twice one plus log n, for every positive n. -/
private theorem ratio_le_log1129 (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 2 * (1 + Real.log n) := by
  classical
  let s := n.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hshift : ∀ p ∈ s.image (fun p => p + 1), 3 ≤ p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have := (hs q hq).two_le
    omega
  have hC' := prod_ge_half1129 (s.image (fun p => p + 1)) hshift
  have hC : (1 : ℝ) / 2 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [Finset.prod_image (by intro a ha b hb h; dsimp at h; omega)] at hC'
    simpa using hC'
  have hid : (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) *
      (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) = ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  let D : ℕ := ∏ p ∈ s, p
  have hDsq : Squarefree D := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
    · intro p hp
      exact (hs p hp).squarefree
  have hDprime : D.primeFactors = s := Nat.primeFactors_prod_primeFactors n
  let af : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩
  have haf : af.IsMultiplicative := by
    refine ⟨by simp [af], fun {a b} _ => ?_⟩
    change ((a * b : ℕ) : ℝ)⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
    simp [mul_comm]
  have hsum : (∏ p ∈ s, (1 + 1 / (p : ℝ))) = ∑ d ∈ D.divisors, (d : ℝ)⁻¹ := by
    have h := haf.prodPrimeFactors_one_add_of_squarefree hDsq
    rw [hDprime] at h
    simpa [af, one_div] using h
  have hsub : D.divisors ⊆ Icc 1 n := by
    intro d hd
    have hdn : d ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.prod_primeFactors_dvd n)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn hdn⟩
  have hE : (∏ p ∈ s, (1 + 1 / (p : ℝ))) ≤ 1 + Real.log n := by
    rw [hsum]
    calc
      _ ≤ ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (harmonic n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_le_one_add_log n
  have hR : 0 ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hC hR
  rw [ratio_eq_product1129 n hn]
  change (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) ≤ _
  nlinarith [hid, hE, hmul]


variable {q r : ℕ} [NeZero q]

/-- A nonzero additive period of the character forces its primitive additive Gauss sum to zero. -/
private theorem gauss_zero_of_period (χ : DirichletCharacter ℂ q) {d : ZMod q} (hd : d ≠ 0)
    (hperiod : ∀ a : ZMod q, χ (a + d) = χ a) :
    gaussSum χ stdAddChar = 0 := by
  have hs : (∑ a : ZMod q, χ (a + d) * stdAddChar (a + d)) =
      ∑ a : ZMod q, χ a * stdAddChar a :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun a => rfl)
  have hmul : gaussSum χ stdAddChar * stdAddChar d = gaussSum χ stdAddChar := by
    unfold gaussSum
    rw [sum_mul]
    calc (∑ a : ZMod q, χ a * stdAddChar a * stdAddChar d)
        = ∑ a : ZMod q, χ (a + d) * stdAddChar (a + d) := by
          apply sum_congr rfl
          intro a _
          rw [hperiod, AddChar.map_add_eq_mul]
          ring
      _ = _ := hs
  have hne : stdAddChar d ≠ 1 := by
    intro he
    apply hd
    apply injective_stdAddChar
    simpa using he
  have hz : gaussSum χ stdAddChar * (stdAddChar d - 1) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

omit [NeZero q] in
/-- Nilpotent shifts do not change unit status. -/
private theorem isUnit_add_nilpotent (a : ZMod q) {d : ZMod q} (hd : IsNilpotent d) :
    IsUnit (a + d) ↔ IsUnit a := by
  constructor
  · intro ha
    have ht := hd.neg.isUnit_add_left_of_commute ha (Commute.all _ _)
    simpa using ht
  · intro ha
    exact hd.isUnit_add_left_of_commute ha (Commute.all _ _)

/-- A nilpotent shift that vanishes at the inducing level is a period of the induced character. -/
private theorem induced_period (hrq : r ∣ q) (χ : DirichletCharacter ℂ r) {d : ZMod q}
    (hnil : IsNilpotent d) (hcast : ZMod.castHom hrq (ZMod r) d = 0) (a : ZMod q) :
    changeLevel hrq χ (a + d) = changeLevel hrq χ a := by
  by_cases ha : IsUnit a
  · have had : IsUnit (a + d) := (isUnit_add_nilpotent a hnil).mpr ha
    have h1 := changeLevel_eq_cast_of_dvd χ hrq ha.unit
    have h2 := changeLevel_eq_cast_of_dvd χ hrq had.unit
    rw [ha.unit_spec] at h1
    rw [had.unit_spec] at h2
    rw [h1, h2]
    change χ (ZMod.castHom hrq (ZMod r) (a + d)) = χ (ZMod.castHom hrq (ZMod r) a)
    rw [map_add, hcast, add_zero]
  · have had : ¬ IsUnit (a + d) := fun h => ha ((isUnit_add_nilpotent a hnil).mp h)
    rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ had]

/-- The induced Gauss sum vanishes in the presence of such a nonzero shift. -/
private theorem induced_gauss_zero (hrq : r ∣ q) (χ : DirichletCharacter ℂ r) {d : ZMod q}
    (hd : d ≠ 0) (hnil : IsNilpotent d) (hcast : ZMod.castHom hrq (ZMod r) d = 0) :
    gaussSum (changeLevel hrq χ) stdAddChar = 0 :=
  gauss_zero_of_period _ hd (induced_period hrq χ hnil hcast)

/-- A shared prime of the inducing level and quotient gives a vanishing Gauss sum. -/
private theorem induced_gauss_zero_of_shared_prime (hrq : r ∣ q) (χ : DirichletCharacter ℂ r)
    {p k : ℕ} (hp : 1 < p) (hpr : p ∣ r) (hk : 0 < k) (hq : q = r * p * k) :
    gaussSum (changeLevel hrq χ) stdAddChar = 0 := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrq (NeZero.pos q)
  have hd0 : 0 < r * k := Nat.mul_pos hr0 hk
  have hdq : r * k < q := by rw [hq]; nlinarith
  have hne : ((r * k : ℕ) : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff (r * k) q).mp he
    have := Nat.le_of_dvd hd0 hdiv
    omega
  have hnil : IsNilpotent (((r * k : ℕ) : ZMod q)) := by
    refine ⟨2, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    obtain ⟨t, ht⟩ := hpr
    refine ⟨t * k, ?_⟩
    rw [hq, ht]
    ring
  apply induced_gauss_zero hrq χ hne hnil
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_right r k

/-- No coprimality between the conductor and quotient is needed for the vanishing direction. -/
private theorem induced_gauss_zero_of_not_coprime (hrq : r ∣ q) (χ : DirichletCharacter ℂ r)
    (hcop : ¬ r.Coprime (q / r)) :
    gaussSum (changeLevel hrq χ) stdAddChar = 0 := by
  obtain ⟨p, hp, hpr, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  obtain ⟨k, hk⟩ := hpm
  have hq : q = r * p * k := by
    have hmul := Nat.mul_div_cancel' hrq
    rw [hk] at hmul
    nlinarith
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hq
    exact NeZero.ne q hq
  exact induced_gauss_zero_of_shared_prime hrq χ hp.one_lt hpr hk0 hq

/-- A nonzero nilpotent shift kills the principal Gauss sum. -/
private theorem principal_gauss_zero_of_nilpotent {d : ZMod q} (hd : d ≠ 0) (hnil : IsNilpotent d) :
    gaussSum (1 : DirichletCharacter ℂ q) stdAddChar = 0 := by
  have h := induced_gauss_zero (r := 1) (Nat.one_dvd q) (1 : DirichletCharacter ℂ 1)
    hd hnil (by exact Subsingleton.elim _ _)
  simpa using h

/-- A repeated prime factor gives an explicit nonzero nilpotent shift. -/
private theorem principal_gauss_zero_of_prime_square {p : ℕ} (hp : p.Prime) (hdiv : p * p ∣ q) :
    gaussSum (1 : DirichletCharacter ℂ q) stdAddChar = 0 := by
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    exact NeZero.ne q hk
  have hd0 : 0 < p * k := Nat.mul_pos hp.pos hk0
  have hdq : p * k < q := by rw [hk]; nlinarith [hp.one_lt]
  have hne : ((p * k : ℕ) : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff (p * k) q).mp he
    have := Nat.le_of_dvd hd0 hdiv
    omega
  have hnil : IsNilpotent (((p * k : ℕ) : ZMod q)) := by
    refine ⟨2, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  exact principal_gauss_zero_of_nilpotent hne hnil

/-- The principal Gauss sum vanishes at every nonsquarefree nonzero modulus. -/
private theorem principal_gauss_zero_of_not_squarefree (hsq : ¬ Squarefree q) :
    gaussSum (1 : DirichletCharacter ℂ q) stdAddChar = 0 := by
  have h := mt Nat.squarefree_iff_prime_squarefree.mpr hsq
  push Not at h
  obtain ⟨p, hp, hdiv⟩ := h
  exact principal_gauss_zero_of_prime_square hp hdiv

/-- The shift 3 modulo 9 is nonzero and square zero, and the induced principal sum vanishes. -/
private theorem instance_mod_nine :
    (3 : ZMod 9) ≠ 0 ∧ (3 : ZMod 9) ^ 2 = 0 ∧
      gaussSum (changeLevel (show 3 ∣ 9 by norm_num) (1 : DirichletCharacter ℂ 3)) stdAddChar = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  exact induced_gauss_zero_of_shared_prime (by norm_num) _
    (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.1 at the principal character mod q:
c_{chi_0}(m) is the Ramanujan sum, the sum over h in [1, q] coprime to q of e(h m / q). -/
private theorem pintzCsum_principal1129 (q : ℕ) (m : ℤ) :
    pintzCsum1129 (1 : DirichletCharacter ℂ q) m =
      ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) := by
  unfold pintzCsum1129
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hc : Nat.Coprime h q
  · have hu : IsUnit ((h : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hc
    rw [if_pos hc, MulChar.one_apply hu, one_mul]
  · have hu : ¬ IsUnit ((h : ℕ) : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime h q).mp hu)
    rw [if_neg hc, MulChar.map_nonunit _ hu, zero_mul]

/-- Pintz, arXiv 1804.05561 version 1, page 7, display 2.2 at the pole pair chi_1 = chi_2 = the
character mod 1: the q-th term of the series of display 2.3 is c_q(-m) c_q(1)^2 / phi(q)^2 with
c_q the Ramanujan sum. Holds for every q; at q = 0 both sides are 0. -/
private theorem pintzCterm_pole_ramanujan1129 (q : ℕ) (m : ℤ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q m =
      ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-m : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) := by
  unfold pintzCterm1129
  rw [dif_pos ⟨one_dvd q, one_dvd q⟩]
  simp only [inv_one, DirichletCharacter.changeLevel_one, mul_one, pintzCsum_principal1129]

private lemma phase_zero : phase131 0 = 1 := by simp [phase131]

private lemma phase_add (x y : ℝ) : phase131 (x + y) = phase131 x * phase131 y := by
  unfold phase131
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_nat_mul (x : ℝ) (n : ℕ) : phase131 (n * x) = phase131 x ^ n := by
  unfold phase131
  rw [show ((2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) * x : ℝ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I * (x : ℝ)) by push_cast; ring]
  rw [Complex.exp_nat_mul]

private lemma phase_int (n : ℤ) : phase131 (n : ℝ) = 1 := by
  unfold phase131
  rw [show ((2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma phase_eq_one_iff {x : ℝ} : phase131 x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold phase131
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hne : ((2 : ℂ) * Real.pi * Complex.I) ≠ 0 := by
      simp [Complex.ext_iff, Real.pi_ne_zero]
    have h2 : ((2 : ℂ) * Real.pi * Complex.I) * (x : ℂ) =
        ((2 : ℂ) * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]
      push_cast
      ring
    have := mul_left_cancel₀ hne h2
    push_cast at this ⊢
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

private lemma phase_div_eq_one_iff_dvd (k : ℤ) {q : ℕ} (hq : 0 < q) :
    phase131 ((k : ℝ) / q) = 1 ↔ (q : ℤ) ∣ k := by
  rw [phase_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
    rw [div_eq_iff hq'] at hn
    refine ⟨n, ?_⟩
    have h2 : (k : ℝ) = (q : ℝ) * (n : ℝ) := by rw [mul_comm]; exact hn
    exact_mod_cast h2
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    push_cast
    field_simp

/-! ### Orthogonality of the exponential over a full residue system -/

private lemma sum_phase_mul_div (k : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ Finset.range q, phase131 ((k : ℝ) * (c : ℝ) / q) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have h1 : ∀ c ∈ Finset.range q, phase131 ((((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q) = 1 := by
      intro c _
      have : (((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q = ((t * c : ℤ) : ℝ) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        push_cast
        field_simp
      rw [this]
      exact phase_int _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : phase131 ((k : ℝ) / q) ≠ 1 := fun h => hdvd ((phase_div_eq_one_iff_dvd k hq).mp h)
    have hpow : ∀ c ∈ Finset.range q, phase131 ((k : ℝ) * (c : ℝ) / q) = phase131 ((k : ℝ) / q) ^ c := by
      intro c _
      rw [← phase_nat_mul]
      congr 1
      have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hpow]
    have hqpow : phase131 ((k : ℝ) / q) ^ q = 1 := by
      rw [← phase_nat_mul]
      have : ((q : ℝ)) * ((k : ℝ) / q) = ((k : ℝ)) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
      rw [this]
      exact phase_int k
    have hg := geom_sum_eq hne q
    rw [hqpow, sub_self, zero_div] at hg
    exact hg

/-! ### Möbius inversion over the divisors -/

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-! ### The divisor formula for the Ramanujan sum -/

private lemma ramanujan_range_eq_divisor_sum {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase131 ((a : ℝ) * (n : ℝ) / (q : ℝ)) = ∑ d ∈ (Nat.gcd q n.natAbs).divisors,
      (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rw [Nat.gcd_comm q n.natAbs]
  rw [Finset.sum_filter]
  have step1 : ∀ r ∈ Finset.range q,
      (if Nat.Coprime r q then phase131 ((r : ℝ) * (n : ℝ) / q) else 0) =
      ∑ d ∈ (Nat.gcd r q).divisors, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * phase131 ((r : ℝ) * (n : ℝ) / q)) := by
    intro r _
    rw [← Finset.sum_mul, sum_moebius_divisors]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_comm' (t' := q.divisors)
    (s' := fun d => (Finset.range q).filter (fun r => d ∣ r))]
  · have step2 : ∀ d ∈ q.divisors, ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r),
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) * phase131 ((r : ℝ) * (n : ℝ) / q)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (((q / d : ℕ) : ℤ)) ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
      intro d hd
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd0
      rw [← Finset.mul_sum, ← sum_phase_mul_div n hqd]
      congr 1
      refine Finset.sum_nbij' (fun r => r / d) (fun s => d * s) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range]
        exact Nat.div_lt_div_of_lt_of_dvd hdq hr.1
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d s⟩
        have := Nat.mul_lt_mul_of_pos_left hs hd0
        rwa [Nat.mul_div_cancel' hdq] at this
      · intro r hr
        rw [Finset.mem_filter] at hr
        exact Nat.mul_div_cancel' hr.2
      · intro s _; exact Nat.mul_div_cancel_left s hd0
      · intro r hr
        rw [Finset.mem_filter] at hr
        obtain ⟨s, rfl⟩ := hr.2
        rw [Nat.mul_div_cancel_left s hd0, Nat.cast_div hdq (by exact_mod_cast hd0.ne')]
        congr 1
        push_cast
        field_simp
    rw [Finset.sum_congr rfl step2]
    rw [← Finset.sum_filter_add_sum_filter_not q.divisors (fun d => (((q / d : ℕ) : ℤ)) ∣ n)]
    rw [Finset.sum_eq_zero (s := q.divisors.filter (fun d => ¬ (((q / d : ℕ) : ℤ)) ∣ n))
      (fun d hd => by rw [Finset.mem_filter] at hd; rw [if_neg hd.2, mul_zero]), add_zero]
    refine Finset.sum_nbij' (fun d => q / d) (fun e => q / e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mem_divisors]
      refine ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hd.2) (Nat.div_dvd_of_dvd hd.1.1), ?_⟩
      exact (Nat.gcd_pos_of_pos_right n.natAbs (by omega)).ne'
    · intro e he
      rw [Nat.mem_divisors] at he
      have heq : e ∣ q := (Nat.dvd_gcd_iff.1 he.1).2
      have hen : e ∣ n.natAbs := (Nat.dvd_gcd_iff.1 he.1).1
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq (by omega)
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd heq, by omega⟩, ?_⟩
      rw [Nat.div_div_self heq (by omega)]; exact Int.natCast_dvd.mpr hen
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro e he
      rw [Nat.mem_divisors] at he
      exact Nat.div_div_self (Nat.dvd_gcd_iff.1 he.1).2 (by omega)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [if_pos hd.2, Nat.div_div_self hd.1.1 (by omega)]
      ring
  · intro r d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, ⟨h2, h3⟩, by omega⟩


/-- The Ramanujan sum over h in [1, q] equals the one over residues in [0, q): the terms at
h = q and h = 0 agree. Davenport, chapter 26, page 149, the definition above display (6). -/
private lemma ramanujan_Icc_eq_range (q : ℕ) (m : ℤ) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase131 ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hI : Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_succ_top hq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq,
    add_comm]
  congr 1
  by_cases h1 : q = 1
  · subst h1
    have e1 : ((0 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((0 : ℤ) : ℝ) := by simp
    have e2 : ((1 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by simp
    rw [e1, e2, phase_int, phase_int]
    simp
  · rw [if_neg (fun h => h1 ((Nat.coprime_self q).mp h)),
      if_neg (fun h => h1 ((Nat.coprime_zero_left q).mp h))]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7), in Kluyver's
form: the Ramanujan sum c_q(m) over h in [1, q] coprime to q is the sum over d dividing
gcd(q, |m|) of d mu(q/d). -/
private theorem ramanujan_kluyver1129 {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
      ∑ d ∈ (Nat.gcd q m.natAbs).divisors,
        (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rw [ramanujan_Icc_eq_range, ramanujan_range_eq_divisor_sum hq m]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (6) at m = 1:
c_q(1) = mu(q). -/
private theorem ramanujan_one_eq_moebius1129 {q : ℕ} (hq : 1 ≤ q) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [ramanujan_kluyver1129 hq 1, Int.natAbs_one, Nat.gcd_one_right, Nat.divisors_one,
    Finset.sum_singleton, Nat.div_one, Nat.cast_one, one_mul]

/-- Pintz, arXiv 1804.05561 version 1, page 8, display 2.3 at the pole pair, after Davenport
chapter 26 page 149 displays (6) and (7): the q-th term c_q(-n) c_q(1)^2 / phi(q)^2 equals
mu(q)^2 c_q(n) / phi(q)^2 with c_q(n) in divisor form. Holds for every q; at q = 0 both sides
are 0. -/
private theorem pintz_pole_term_moebius1129 (q n : ℕ) :
    ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [ramanujan_kluyver1129 hq (-(n : ℤ)), ramanujan_one_eq_moebius1129 hq, Int.natAbs_neg,
    Int.natAbs_natCast]
  ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7) at a prime
modulus: c_p(n) is p - 1 when p divides n and -1 otherwise. -/
private theorem kluyver_prime_val1129 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ (Nat.gcd p n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (p / d) : ℤ) : ℂ) =
      if p ∣ n then (p : ℂ) - 1 else -1 := by
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.gcd_eq_left h, hp.divisors, Finset.sum_pair hp.one_lt.ne,
      Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one]
    push_cast
    ring
  · have hc : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr h
    rw [if_neg h, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.divisors_one, Finset.sum_singleton,
      Nat.div_one, ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (6): since
c_q(1) = mu(q), the q-th term of the pole series vanishes at every non squarefree q. -/
private theorem pintz_pole_term_not_squarefree1129 (q n : ℕ) (hq : ¬ Squarefree q) :
    ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7) at a
prime modulus: the local factor 1 + mu(p)^2 c_p(n) / phi(p)^2 of the pole series is the factor
of the lab's `Sing` at p, namely p/(p - 1) when p divides n and 1 - 1/(p - 1)^2 otherwise. -/
private theorem pintz_pole_factor_prime1129 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    1 + ((ArithmeticFunction.moebius p : ℤ) : ℂ) ^ 2 * ((Nat.totient p : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd p n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (p / d) : ℤ) : ℂ) =
      ((if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  rw [kluyver_prime_val1129 hp n, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_pred hp.pos]
  by_cases h : p ∣ n
  · rw [if_pos h, if_pos h]
    push_cast
    field_simp
    try ring
  · rw [if_neg h, if_neg h]
    push_cast
    field_simp
    try ring

/-- The term of the pole series at q = 1 is 1. Davenport, chapter 26, page 149, display (6). -/
private theorem pintz_pole_term_one1129 (n : ℕ) :
    ((ArithmeticFunction.moebius 1 : ℤ) : ℂ) ^ 2 * ((Nat.totient 1 : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd 1 n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (1 / d) : ℤ) : ℂ) = 1 := by
  simp

private lemma divisors_filter_dvd_gcd {q N : ℕ} (hq : 1 ≤ q) :
    q.divisors.filter (fun d => d ∣ N) = (Nat.gcd q N).divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q N) (by omega)).ne'⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7): c_q(n) in
Kluyver's divisor form is multiplicative in q, being the Dirichlet convolution of mu with the
multiplicative function d times the indicator of d dividing n. -/
private theorem kluyver_mul1129 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) (n : ℕ) :
    ∑ d ∈ (Nat.gcd (a * b) n).divisors,
        (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (∑ d ∈ (Nat.gcd a n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
        ∑ d ∈ (Nat.gcd b n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ) := by
  obtain ⟨h, hh⟩ : ∃ h : ArithmeticFunction ℂ, ∀ d, h d = if d ∣ n then (d : ℂ) else 0 :=
    ⟨⟨fun d => if d ∣ n then (d : ℂ) else 0, by simp⟩, fun d => rfl⟩
  have hmul : h.IsMultiplicative := by
    refine ⟨by rw [hh]; simp, ?_⟩
    intro x y hxy
    rw [hh, hh, hh]
    by_cases hx : x ∣ n
    · by_cases hy : y ∣ n
      · rw [if_pos hx, if_pos hy, if_pos (hxy.mul_dvd_of_dvd_of_dvd hx hy)]
        push_cast
        ring
      · rw [if_neg hy, if_neg (fun hd => hy (dvd_trans (dvd_mul_left y x) hd)), mul_zero]
    · rw [if_neg hx, if_neg (fun hd => hx (dvd_trans (dvd_mul_right x y) hd)), zero_mul]
  have key : ∀ q : ℕ, 1 ≤ q →
      ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) =
        (h * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) q := by
    intro q hq
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun i j => h i * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) j),
      ← divisors_filter_dvd_gcd hq, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hh]
    split_ifs <;> simp [ArithmeticFunction.intCoe_apply]
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [key _ hab1, key a ha, key b hb]
  exact (hmul.mul ArithmeticFunction.isMultiplicative_moebius.intCast).map_mul_of_coprime hab

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7): the
q-th term mu(q)^2 c_q(n) / phi(q)^2 of the pole series is multiplicative in q. Holds for
every coprime pair, including a zero entry, where both sides are 0. -/
private theorem pintz_pole_term_mul1129 {a b : ℕ} (hab : Nat.Coprime a b) (n : ℕ) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℂ) ^ 2 * ((Nat.totient (a * b) : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd (a * b) n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (((ArithmeticFunction.moebius a : ℤ) : ℂ) ^ 2 * ((Nat.totient a : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd a n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
      (((ArithmeticFunction.moebius b : ℤ) : ℂ) ^ 2 * ((Nat.totient b : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd b n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [kluyver_mul1129 ha hb hab n, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab]
  push_cast
  ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, the passage from the series
to the Euler product: if the series over q of mu(q)^2 c_q(n) / phi(q)^2 converges absolutely,
then its sum is the Euler product S(n), the lab's `Sing`. Uses Mathlib's
`EulerProduct.eulerProduct_hasProd`, multiplicativity and the local factor at primes. -/
private theorem sing_series_of_summable1129 (n : ℕ)
    (hs : Summable (fun q : ℕ => ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖)) :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = (Sing n : ℂ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, ∀ q, f q = ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hs' : Summable (fun q => ‖f q‖) := by
    simp only [hf]
    exact hs
  have f0 : f 0 = 0 := by rw [hf]; simp
  have f1 : f 1 = 1 := by rw [hf]; exact pintz_pole_term_one1129 n
  have fm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    rw [hf, hf, hf]
    exact pintz_pole_term_mul1129 hab n
  have hp := EulerProduct.eulerProduct_hasProd f1 fm hs' f0
  have hloc : ∀ p : Nat.Primes, ∑' e : ℕ, f ((p : ℕ) ^ e) = (((if (p : ℕ) ∣ n then ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 : ℝ) : ℝ) : ℂ) := by
    intro p
    rw [tsum_eq_sum (s := {0, 1}) ?_, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero,
      pow_one, f1, hf, pintz_pole_factor_prime1129 p.2 n]
    intro e he
    have he2 : 2 ≤ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      omega
    rw [hf, ArithmeticFunction.moebius_apply_prime_pow p.2 (by omega), if_neg (by omega)]
    simp
  simp only [hloc] at hp
  have hS : (∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)) = ∑' q, f q := tsum_congr (fun q => (hf q).symm)
  rw [hS]
  have hre : HasProd (fun p : Nat.Primes => (if (p : ℕ) ∣ n then ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 : ℝ)) (∑' q, f q).re := by
    have h1 := (Complex.continuous_re.tendsto (∑' q, f q)).comp hp
    unfold HasProd
    refine h1.congr (fun s => ?_)
    simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hc := hre.map Complex.ofRealHom Complex.continuous_ofReal
  have hSre : (∑' q, f q) = (((∑' q, f q).re : ℝ) : ℂ) := hp.unique hc
  have hSing : Sing n = (∑' q, f q).re := hre.tprod_eq
  rw [hSre, hSing]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7) and the
absolute convergence step below them, in the binary case used by Pintz, arXiv 1804.05561
version 1, page 19, the Remark after the Corollary to Main-Lemma-1: for n >= 1 the series over
q of mu(q)^2 c_q(n) / phi(q)^2, with c_q(n) in Kluyver's divisor form, converges absolutely.
Proof: the term is multiplicative and vanishes at prime powers p^e with e >= 2, its modulus at
a prime p is 1/(p - 1) when p divides n and 1/(p - 1)^2 otherwise, so by Mathlib's
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum` every sum over smooth q
is at most exp(n + 1 + 4 zeta(2)). False at n = 0, where the term is mu(q)^2 / phi(q). -/
private theorem pintz_pole_series_summable1129 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, ∀ q, f q = ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  have f0 : f 0 = 0 := by rw [hf]; simp
  have f1 : f 1 = 1 := by rw [hf]; exact pintz_pole_term_one1129 n
  have fm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    rw [hf, hf, hf]
    exact pintz_pole_term_mul1129 hab n
  suffices h : Summable (fun q => ‖f q‖) by
    simp only [hf] at h
    exact h
  have hprime : ∀ p : ℕ, p.Prime →
      ‖f p‖ ≤ (if p ∣ n then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2 := by
    intro p hp
    have h1 := pintz_pole_factor_prime1129 hp n
    rw [← hf p] at h1
    have hfp : f p = (((if p ∣ n then (p : ℝ) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2) - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← h1, Complex.ofReal_one]
      ring
    have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hfp, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : p ∣ n
    · rw [if_pos h, if_pos h]
      have e : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
        rw [div_sub_one hne]
        ring
      rw [e, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
      have h2 : 1 / ((p : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h3 : (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 := by positivity
      linarith
    · rw [if_neg h, if_neg h, zero_add]
      have e : (1 - 1 / ((p : ℝ) - 1) ^ 2 - 1) = -(1 / ((p : ℝ) - 1) ^ 2) := by ring
      rw [e, abs_neg, abs_of_nonneg (by positivity),
        div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
      nlinarith
  have hpow : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 2 ≤ e → f (p ^ e) = 0 := by
    intro p hp e he2
    rw [hf, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  have hmem : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → 2 ≤ e := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    omega
  have hloc : ∀ p : ℕ, p.Prime → ∑' e : ℕ, ‖f (p ^ e)‖ = 1 + ‖f p‖ := by
    intro p hp
    rw [tsum_eq_sum (s := {0, 1}) ?_, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero,
      pow_one, f1, norm_one]
    intro e he
    rw [hpow p hp e (hmem e he), norm_zero]
  have hsumm : ∀ p : ℕ, p.Prime → Summable (fun e : ℕ => ‖‖f (p ^ e)‖‖) := by
    intro p hp
    refine summable_of_ne_finset_zero (s := {0, 1}) (fun e he => ?_)
    rw [hpow p hp e (hmem e he)]
    simp
  have key : ∀ N : ℕ, HasSum (fun m : N.smoothNumbers => ‖f m‖)
      (∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖) := fun N =>
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := fun q : ℕ => ‖f q‖) (by simp [f1])
      (fun {a b} hab => by
        show ‖f (a * b)‖ = ‖f a‖ * ‖f b‖
        rw [fm hab, norm_mul])
      (fun {p} hp => hsumm p hp) N).2
  have hsum2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp ((n + 1 : ℝ) + 4 * ∑' k : ℕ, 1 / (k : ℝ) ^ 2) :=
    ⟨_, rfl⟩
  have hprod : ∀ N : ℕ, ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖ ≤ B := by
    intro N
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖
        = ∏ p ∈ N.primesBelow, (1 + ‖f p‖) :=
          Finset.prod_congr rfl (fun p hp => hloc p (Nat.prime_of_mem_primesBelow hp))
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (‖f p‖) := by
          gcongr with p hp
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ N.primesBelow, ‖f p‖) := (Real.exp_sum _ _).symm
      _ ≤ B := by
        rw [hB]
        apply Real.exp_le_exp.mpr
        calc ∑ p ∈ N.primesBelow, ‖f p‖
            ≤ ∑ p ∈ N.primesBelow, ((if p ∣ n then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum (fun p hp => hprime p (Nat.prime_of_mem_primesBelow hp))
          _ = (∑ p ∈ N.primesBelow, (if p ∣ n then (1 : ℝ) else 0)) +
                4 * ∑ p ∈ N.primesBelow, 1 / (p : ℝ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl (fun p _ => by ring)
          _ ≤ (n + 1 : ℝ) + 4 * ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left
                (hsum2.sum_le_tsum _ (fun k _ => by positivity)) (by norm_num))
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hsub : N.primesBelow.filter (fun p => p ∣ n) ⊆ Finset.range (n + 1) := by
                intro p hp
                rw [Finset.mem_filter] at hp
                rw [Finset.mem_range]
                exact Nat.lt_succ_of_le (Nat.le_of_dvd hn hp.2)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_range] at hc
              exact_mod_cast hc
  refine summable_of_sum_le (c := B) (fun q => norm_nonneg _) (fun u => ?_)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ u, m < N :=
    ⟨u.sup id + 1, fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
  have hind := (hasSum_subtype_iff_indicator (s := (N.smoothNumbers : Set ℕ))
    (f := fun q : ℕ => ‖f q‖)).mp (key N)
  calc ∑ m ∈ u, ‖f m‖
      ≤ ∑ m ∈ u, (N.smoothNumbers : Set ℕ).indicator (fun q : ℕ => ‖f q‖) m := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        by_cases hm0 : m = 0
        · subst hm0
          rw [f0, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
        · rw [Set.indicator_of_mem
            (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hm0) (hN m hm))]
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖ :=
        sum_le_hasSum u (fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) i) hind
    _ ≤ B := hprod N

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7), the
same argument as for the ternary series there: for n >= 1 the series over q of
mu(q)^2 c_q(n) / phi(q)^2, with c_q(n) in Kluyver's divisor form, is the Euler product S(n),
the lab's `Sing`. Proved from the Euler product step and the one statement of absolute
convergence `pintz_pole_series_summable1129`. -/
private theorem sing_series_moebius1129 (n : ℕ) (hn : 1 ≤ n) :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = (Sing n : ℂ) :=
  sing_series_of_summable1129 n (pintz_pole_series_summable1129 n hn)

/-- Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1,
in Ramanujan sum form: for even n >= 1 the series over q of c_q(-n) c_q(1)^2 / phi(q)^2 is the
Euler product S(n). Same statement as the cited `pintz_sing_pole_series1129`, proved in full
from the Kluyver formula, c_q(1) = mu(q), absolute convergence and the Euler product
step. The evenness hypothesis is kept to match the cited statement and is not used. -/
private theorem pintz_sing_pole_series1129_proved (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ∑' q : ℕ, ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) = (Sing n : ℂ) := by
  have _ := hev
  rw [← sing_series_moebius1129 n hn]
  exact tsum_congr (fun q => pintz_pole_term_moebius1129 q n)

/-- Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1:
S(chi_0, chi_0, n) = S(n) for even n >= 1. Same statement as the cited `pintz_sing_pole1129` of
SPLIT_elaz_relative1129.lean, now proved in full. -/
private theorem pintz_sing_pole1129_closed (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = (Sing n : ℂ) := by
  unfold pintzSing1129
  rw [← pintz_sing_pole_series1129_proved n hev hn]
  exact tsum_congr (fun q => pintzCterm_pole_ramanujan1129 q (n : ℤ))



/-- The Chinese remainder theorem factors the unit pair count. -/
private theorem residuePairCount_mul758 {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : a.Coprime b) (n : ℕ) :
    (∑ x : ZMod (a * b), if IsUnit x ∧ IsUnit ((n : ZMod (a * b)) - x) then (1 : ℝ) else 0) = (∑ x : ZMod a, if IsUnit x ∧ IsUnit ((n : ZMod a) - x) then (1 : ℝ) else 0) * (∑ x : ZMod b, if IsUnit x ∧ IsUnit ((n : ZMod b) - x) then (1 : ℝ) else 0) := by
  classical
  let e := ZMod.chineseRemainder hcop
  let f (x : ZMod a) : ℝ := if IsUnit x ∧ IsUnit ((n : ZMod a) - x) then 1 else 0
  let g (x : ZMod b) : ℝ := if IsUnit x ∧ IsUnit ((n : ZMod b) - x) then 1 else 0
  have hmap (x : ZMod (a * b)) : IsUnit (e x) ↔ IsUnit x :=
    ⟨fun h => by
        have hm := h.map e.symm.toRingHom
        change IsUnit (e.symm (e x)) at hm
        rwa [RingEquiv.symm_apply_apply] at hm,
      fun h => h.map e.toRingHom⟩
  change _ = (∑ x, f x) * ∑ y, g y
  calc
    _ = ∑ z : ZMod a × ZMod b, f z.1 * g z.2 := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
      have hx : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 :=
        (hmap x).symm.trans Prod.isUnit_iff
      have hy : IsUnit ((n : ZMod (a * b)) - x) ↔
          IsUnit ((n : ZMod a) - (e x).1) ∧ IsUnit ((n : ZMod b) - (e x).2) := by
        rw [← hmap, map_sub, map_natCast, Prod.isUnit_iff]
        rfl
      change (if IsUnit x ∧ IsUnit ((n : ZMod (a * b)) - x) then (1 : ℝ) else 0) =
        f (e x).1 * g (e x).2
      simp only [f, g, hx, hy]
      split_ifs <;> simp_all
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

/-- A prime modulus forbids zero and the target residue. -/
private theorem residuePairCount_prime758 {p : ℕ} (hp : p.Prime) [NeZero p] (n : ℕ) :
    (∑ x : ZMod p, if IsUnit x ∧ IsUnit ((n : ZMod p) - x) then (1 : ℝ) else 0) = (p : ℝ) - if p ∣ n then 1 else 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hs : ((univ : Finset (ZMod p)).filter
        (fun x => IsUnit x ∧ IsUnit ((n : ZMod p) - x))) =
      ((univ : Finset (ZMod p)).erase 0).erase (n : ZMod p) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, isUnit_iff_ne_zero, sub_ne_zero]
    tauto
  rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one]
  by_cases hn : p ∣ n
  · have hzero := (ZMod.natCast_eq_zero_iff n p).mpr hn
    rw [hzero, erase_idem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      ite_eq_left hn, Nat.cast_sub hp.pos]
    norm_num
  · have hzero := not_congr (ZMod.natCast_eq_zero_iff n p) |>.mpr hn
    have hm : (n : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 := mem_erase.mpr ⟨hzero, mem_univ _⟩
    rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      ite_eq_right hn, Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p - 1), Nat.cast_sub hp.pos]
    norm_num
    ring

/-- Each admissible pair at a prime has exactly one lift for every choice of the
first residue above it. The sum determines the second residue. -/
private theorem residuePairCount_prime_pow758 {p : ℕ} (hp : p.Prime) (k n : ℕ)
    [NeZero p] [NeZero (p ^ (k + 1))] :
    (∑ x : ZMod (p ^ (k + 1)), if IsUnit x ∧ IsUnit ((n : ZMod (p ^ (k + 1))) - x) then (1 : ℝ) else 0) = (p : ℝ) ^ k * (∑ x : ZMod p, if IsUnit x ∧ IsUnit ((n : ZMod p) - x) then (1 : ℝ) else 0) := by
  classical
  let d := p ^ (k + 1)
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  have hunit (x : ZMod d) : IsUnit x ↔ IsUnit (red x) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k),
      map_natCast, isUnit_iff_ne_zero]
    exact (not_congr (ZMod.natCast_eq_zero_iff x.val p)).symm
  let e : Fin (p ^ k) × Fin p ≃ ZMod d :=
    finProdFinEquiv.trans ((finCongr (pow_succ p k).symm).trans (ZMod.finEquiv d).toEquiv)
  have hred (z : Fin (p ^ k) × Fin p) : red (e z) = ZMod.finEquiv p z.2 := by
    have cast_eq {m : ℕ} [NeZero m] (t : Fin m) (hm : 0 < m) : ZMod.finEquiv m t = (t.val : ZMod m) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv m t)]
      congr 1
      cases m with
      | zero => exact (Nat.not_lt_zero _ hm).elim
      | succ m => rfl
    have hd : 0 < d := pow_pos hp.pos _
    change red (ZMod.finEquiv d _) = _
    rw [cast_eq _ hd, cast_eq _ hp.pos, map_natCast]
    simp [finProdFinEquiv_apply_val]
  have hf (z : Fin (p ^ k) × Fin p) :
      (if IsUnit (e z) ∧ IsUnit ((n : ZMod d) - e z) then (1 : ℝ) else 0) =
        if IsUnit (ZMod.finEquiv p z.2) ∧ IsUnit ((n : ZMod p) - ZMod.finEquiv p z.2)
          then 1 else 0 := by
    simp only [hunit (e z), hunit ((n : ZMod d) - e z), map_sub, map_natCast, hred]
  change (∑ x : ZMod d, if IsUnit x ∧ IsUnit ((n : ZMod d) - x) then (1 : ℝ) else 0) = _
  let f (t : ZMod p) : ℝ := if IsUnit t ∧ IsUnit ((n : ZMod p) - t) then 1 else 0
  have hf' : (∑ y : Fin p, f (ZMod.finEquiv p y)) = (∑ x : ZMod p, if IsUnit x ∧ IsUnit ((n : ZMod p) - x) then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      (fun y => f (ZMod.finEquiv p y)) f fun _ => rfl
  calc
    _ = ∑ z : Fin (p ^ k) × Fin p,
        if IsUnit (ZMod.finEquiv p z.2) ∧ IsUnit ((n : ZMod p) - ZMod.finEquiv p z.2)
        then (1 : ℝ) else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ fun z => (hf z).symm
    _ = _ := by
      change (∑ z : Fin (p ^ k) × Fin p, f (ZMod.finEquiv p z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [hf']
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- The classical local factors in Pintz page 21, displays 7.16 through 7.18
form the totient normalized count of two units with fixed sum at any modulus. -/
private theorem pintz_residue_density758 (q n : ℕ) [NeZero q] :
    (q : ℝ) * (∑ x : ZMod q, if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then (1 : ℝ) else 0) /
        (q.totient : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  classical
  let localFactor (p : ℕ) : ℝ :=
    if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  have claim : ∀ q : ℕ, ∀ [NeZero q],
      (q : ℝ) * (∑ x : ZMod q, if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then (1 : ℝ) else 0) / (q.totient : ℝ) ^ 2 =
        ∏ p ∈ q.primeFactors, localFactor p := by
    intro q
    induction q using Nat.recOnPosPrimePosCoprime with
    | zero =>
      intro h
      exact (h.out rfl).elim
    | one =>
      intro _
      have hunit (x : ZMod 1) : IsUnit x := by
        rw [Subsingleton.elim x 1]
        exact isUnit_one
      have h1 : ∀ x : ZMod 1, (if IsUnit x ∧ IsUnit ((n : ZMod 1) - x) then (1:ℝ) else 0) = 1 :=
        fun x => if_pos ⟨hunit x, hunit _⟩
      have hc : (∑ x : ZMod 1, if IsUnit x ∧ IsUnit ((n : ZMod 1) - x) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ, ZMod.card]
        norm_num
      rw [hc, Nat.primeFactors_one, Finset.prod_empty, Nat.totient_one]
      norm_num
    | prime_pow p k hp hk =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      intro _
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [residuePairCount_prime_pow758 hp, residuePairCount_prime758 hp,
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
        prod_singleton, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.pos, Nat.cast_one, pow_succ]
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hpR.ne'
      have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
      dsimp only [localFactor]
      push_cast
      split_ifs
      · field_simp
      · field_simp
        ring
    | coprime a b ha hb hab ih₁ ih₂ =>
      intro _
      have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      rw [residuePairCount_mul758 hab, Nat.totient_mul hab, hab.primeFactors_mul,
        Finset.prod_union hab.disjoint_primeFactors, ← ih₁, ← ih₂]
      push_cast
      ring
  exact claim q

/-- Pintz page 7, display 2.1. The complete character sum agrees with the Gauss sum
for the standard additive character shifted by the integer argument. -/
private theorem pintzCsum_eq_gaussSum758 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m : ℤ) :
    pintzCsum1129 χ m = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
  have hq := NeZero.pos q
  let f (n : ℕ) := χ (n : ZMod q) * phase131 ((n : ℝ) * (m : ℝ) / (q : ℝ))
  have heq : f q = f 0 := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have he : (q : ℝ) * (m : ℝ) / (q : ℝ) = (m : ℝ) := by field_simp
    have h0 : phase131 0 = 1 := by simpa using phase_int131 0
    simp only [f, he, ZMod.natCast_self, Nat.cast_zero, zero_mul, zero_div, phase_int131, h0]
  have hI : Icc 1 q = Ico 1 (q + 1) := by ext x; simp
  have hsum : (∑ n ∈ Icc 1 q, f n) = ∑ n ∈ range q, f n := by
    rw [hI, sum_Ico_succ_top hq, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, heq, add_comm]
  change (∑ n ∈ Icc 1 q, f n) = _
  rw [hsum, ← Fin.sum_univ_eq_sum_range, gaussSum]
  refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ (fun n => ?_)
  have hval : (ZMod.finEquiv q n).val = n.val := by
    cases q with
    | zero => exact (Nat.not_lt_zero 0 hq).elim
    | succ q => rfl
  have hcast : ZMod.finEquiv q n = (n.val : ZMod q) := by
    rw [← hval, ZMod.natCast_zmod_val]
  change f n.val = χ (ZMod.finEquiv q n) *
    (ZMod.stdAddChar.mulShift (m : ZMod q)) (ZMod.finEquiv q n)
  simp only [f, hcast, AddChar.mulShift_apply]
  have hchar := ZMod.stdAddChar_coe (N := q) (m * (n.val : ℤ))
  rw [Int.cast_mul, Int.cast_natCast] at hchar
  rw [hchar]
  congr 1
  unfold phase131
  congr 1
  push_cast
  ring

/-- Pintz page 19, display 7.9 and the deduction of coprimality in display 7.10.
At a multiple of the conductor lcm with a cofactor sharing a prime with that lcm,
one of the induced Gauss factors vanishes. -/
private theorem pintzCterm_zero_of_shared_lcm_prime758 {r₁ r₂ t : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (ht : 0 < t) (hcop : ¬ (Nat.lcm r₁ r₂).Coprime t) (m : ℤ) :
    pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂ * t) m = 0 := by
  let L := Nat.lcm r₁ r₂
  have : NeZero (L * t) := ⟨(Nat.mul_pos (Nat.lcm_pos hr₁ hr₂) ht).ne'⟩
  have hl : L ∣ L * t := dvd_mul_right _ _
  have h₁ : r₁ ∣ L := Nat.dvd_lcm_left _ _
  have h₂ : r₂ ∣ L := Nat.dvd_lcm_right _ _
  obtain ⟨p, hp, hpL, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hzero {r : ℕ} (χ : DirichletCharacter ℂ r) (hr : 0 < r) (hd : r ∣ L)
      (hpr : p ∣ r) :
      pintzCsum1129 (changeLevel (hd.trans hl) χ) 1 = 0 := by
    have hqr := hd.trans hl
    obtain ⟨k, hk⟩ := hd
    have hdiv : L * t / r = k * t := by
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hr]
    have hnc : ¬ r.Coprime (L * t / r) := Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpr, by rw [hdiv]; exact dvd_mul_of_dvd_right hpt k⟩
    rw [pintzCsum_eq_gaussSum758, Int.cast_one, AddChar.mulShift_one]
    exact induced_gauss_zero_of_not_coprime hqr χ hnc
  change pintzCterm1129 χ₁ χ₂ (L * t) m = 0
  unfold pintzCterm1129
  rw [dite_eq_left ⟨h₁.trans hl, h₂.trans hl⟩]
  rcases hp.dvd_lcm.mp hpL with hp₁ | hp₂
  · rw [hzero χ₁⁻¹ hr₁ h₁ hp₁, mul_zero, zero_mul]
  · rw [hzero χ₂⁻¹ hr₂ h₂ hp₂, mul_zero]

/-- For coprime factors q and t, Pintz page 20, displays 7.13 and 7.14 use the
factorization of the induced complete character sum. The second factor is the
principal complete sum at the new coprime part of the modulus. -/
private theorem pintzCsum_changeLevel_coprime758 {q t : ℕ} [NeZero q] [NeZero t]
    [NeZero (q * t)] (hcop : q.Coprime t) (χ : DirichletCharacter ℂ q) (m : ℤ) :
    pintzCsum1129 (changeLevel (dvd_mul_right q t) χ) m =
      χ (t : ZMod q) * pintzCsum1129 χ m * pintzCsum1129 (1 : DirichletCharacter ℂ t) m := by
  have hsplit (x : ZMod q) (y : ZMod t) :
      ZMod.stdAddChar ((m : ZMod (q * t)) * (((x.val * t + y.val * q : ℕ)) : ZMod (q * t))) =
        ZMod.stdAddChar ((m : ZMod q) * x) * ZMod.stdAddChar ((m : ZMod t) * y) := by
    have h₀ : (m : ZMod (q * t)) * (((x.val * t + y.val * q : ℕ)) : ZMod (q * t)) =
        ((m * ((x.val * t + y.val * q : ℕ) : ℤ) : ℤ) : ZMod (q * t)) := by
      simp only [Int.cast_mul, Int.cast_natCast]
    have h₁ : (m : ZMod q) * x = ((m * (x.val : ℤ) : ℤ) : ZMod q) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h₂ : (m : ZMod t) * y = ((m * (y.val : ℤ) : ℤ) : ZMod t) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h₀, h₁, h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have ht : (t : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
    field_simp
  have hunit : IsUnit (q : ZMod t) := (ZMod.isUnit_iff_coprime q t).mpr hcop
  simp only [pintzCsum_eq_gaussSum758, gaussSum, AddChar.mulShift_apply]
  rw [← Fintype.sum_bijective _ (crt_bijective1129 hcop) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [changeLevel_apply_split1129, crt_cast_left1129, crt_cast_right1129, hsplit, map_mul, map_mul,
    MulChar.one_apply hunit, mul_one]
  ring

/-- The coprime part of a generalized series term in Pintz page 20, display 7.14
factors as the classical pole series term. This is the identity before
evaluating the latter term by the Ramanujan sum. -/
private theorem pintzCterm_coprime_factor758 {r₁ r₂ q t : ℕ} [NeZero q] [NeZero t]
    [NeZero (q * t)] (hcop : q.Coprime t)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : r₁ ∣ q) (h₂ : r₂ ∣ q) (m : ℤ) :
    pintzCterm1129 χ₁ χ₂ (q * t) m =
      pintzCterm1129 χ₁ χ₂ q m *
        pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t m := by
  let χ := changeLevel h₁ χ₁
  let ψ := changeLevel h₂ χ₂
  have ht : q ∣ q * t := dvd_mul_right _ _
  have hu : IsUnit (t : ZMod q) := (ZMod.isUnit_iff_coprime t q).mpr hcop.symm
  have ha : χ (t : ZMod q) * χ⁻¹ (t : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hb : ψ (t : ZMod q) * ψ⁻¹ (t : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hprod : changeLevel (h₁.trans ht) χ₁ * changeLevel (h₂.trans ht) χ₂ =
      changeLevel ht (χ * ψ) := by
    rw [map_mul, ← changeLevel_trans χ₁ h₁ ht, ← changeLevel_trans χ₂ h₂ ht]
  have hχ : changeLevel (h₁.trans ht) χ₁⁻¹ = changeLevel ht χ⁻¹ := by
    simp only [map_inv, χ, changeLevel_trans χ₁ h₁ ht]
  have hψ : changeLevel (h₂.trans ht) χ₂⁻¹ = changeLevel ht ψ⁻¹ := by
    simp only [map_inv, ψ, changeLevel_trans χ₂ h₂ ht]
  unfold pintzCterm1129
  rw [dite_eq_left ⟨h₁.trans ht, h₂.trans ht⟩, dite_eq_left ⟨h₁, h₂⟩,
    dite_eq_left ⟨one_dvd t, one_dvd t⟩, hprod, hχ, hψ]
  simp only [pintzCsum_changeLevel_coprime758 hcop, changeLevel_one, inv_one, mul_one,
    MulChar.mul_apply, Nat.totient_mul hcop, Nat.cast_mul, mul_pow, mul_inv_rev]
  simp only [map_inv]
  have hfactor : χ (t : ZMod q) * ψ (t : ZMod q) * χ⁻¹ (t : ZMod q) * ψ⁻¹ (t : ZMod q) = 1 := by
    calc _ = (χ (t : ZMod q) * χ⁻¹ (t : ZMod q)) *
        (ψ (t : ZMod q) * ψ⁻¹ (t : ZMod q)) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  -- Group the unit multipliers before applying their cancellation.
  linear_combination (pintzCsum1129 (χ * ψ) (-m) *
    pintzCsum1129 (1 : DirichletCharacter ℂ t) (-m) *
    pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1 *
    pintzCsum1129 (1 : DirichletCharacter ℂ t) 1 ^ 2 *
    ((Nat.totient q : ℂ) ^ 2)⁻¹ * ((Nat.totient t : ℂ) ^ 2)⁻¹) * hfactor

/-- At the least common multiple of the two conductors, the product of the
shifted Gauss sums is supported on the units. This gives the additive orthogonality
step for the base term in Pintz page 19, display 7.9. -/
private theorem pintz_gauss_pair_nonunit_zero758 {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hq : Nat.lcm χ.conductor ψ.conductor = q)
    {a : ZMod q} (ha : ¬ IsUnit a) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) * gaussSum ψ (ZMod.stdAddChar.mulShift a) = 0 := by
  let e := ZMod.stdAddChar.mulShift a
  have he : ¬ e.IsPrimitive := AddChar.not_isPrimitive_mulShift _ ha
  obtain ⟨d, hd, hdq, hde⟩ := e.exists_divisor_of_not_isPrimitive he
  by_contra hn
  have hc := factorsThrough_of_gaussSum_ne_zero e hd hde (left_ne_zero_of_mul hn)
  have hp := factorsThrough_of_gaussSum_ne_zero e hd hde (right_ne_zero_of_mul hn)
  have hcd := conductor_dvd_of_mem_conductorSet χ hc
  have hpd := conductor_dvd_of_mem_conductorSet ψ hp
  have hqd : q ∣ d := hq ▸ Nat.lcm_dvd hcd hpd
  have hdpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  exact (not_le_of_gt hdq) (Nat.le_of_dvd hdpos hqd)

/-- Orthogonality for the base coefficient of Pintz display 7.9 on page 19.
At the least common multiple of the conductors the complete sum of the two
Gauss factors is the convolution of the inverse characters. -/
private theorem pintz_base_coefficient_convolution758 {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hq : Nat.lcm χ.conductor ψ.conductor = q) (m : ℤ) :
    pintzCsum1129 (χ * ψ) (-m) * pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1 =
      (q : ℂ) * ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((m : ZMod q) - x) := by
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let m₀ : ZMod q := m
  have hs (a : ZMod q) :
      ((χ * ψ) a * e (a * -m₀)) * gaussSum χ⁻¹ e * gaussSum ψ⁻¹ e =
        gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) * e (a * -m₀) := by
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      rw [gaussSum_mulShift_eq, gaussSum_mulShift_eq, inv_inv, inv_inv, MulChar.mul_apply]
      ring
    · have hc : Nat.lcm χ⁻¹.conductor ψ⁻¹.conductor = q := by
        rwa [conductor_inv, conductor_inv]
      have hz : gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) = 0 :=
        pintz_gauss_pair_nonunit_zero758 χ⁻¹ ψ⁻¹ hc ha
      rw [MulChar.map_nonunit _ ha, zero_mul, zero_mul, zero_mul, hz, zero_mul]
  have hexpand (a : ZMod q) :
      gaussSum χ⁻¹ (e.mulShift a) * gaussSum ψ⁻¹ (e.mulShift a) * e (a * -m₀) =
        ∑ x : ZMod q, ∑ y : ZMod q, (χ⁻¹ x * ψ⁻¹ y) * e (a * (x + y - m₀)) := by
    rw [gaussSum, gaussSum, sum_mul_sum]
    simp_rw [sum_mul, AddChar.mulShift_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have he : a * (x + y - m₀) = a * x + a * y + a * -m₀ := by ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hortho (x : ZMod q) :
      (∑ y : ZMod q, (χ⁻¹ x * ψ⁻¹ y) * ∑ a : ZMod q, e (a * (x + y - m₀))) =
        (q : ℂ) * (χ⁻¹ x * ψ⁻¹ (m₀ - x)) := by
    simp_rw [e, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    refine (sum_eq_single (m₀ - x) (fun y _ hy => ?_) (by simp)).trans ?_
    · have hne : x + y - m₀ ≠ 0 := by
        intro h
        apply hy
        linear_combination h
      rw [ite_eq_right hne, Nat.cast_zero, mul_zero]
    · have hzero : x + (m₀ - x) - m₀ = 0 := by ring
      rw [hzero, ite_eq_left rfl, mul_comm]
  calc
    _ = ∑ a : ZMod q, ((χ * ψ) a * e (a * -m₀)) * gaussSum χ⁻¹ e * gaussSum ψ⁻¹ e := by
      simp only [pintzCsum_eq_gaussSum758, Int.cast_one, Int.cast_neg, AddChar.mulShift_one,
        gaussSum, AddChar.mulShift_apply, e, m₀, mul_comm (-(m : ZMod q)), sum_mul]
    _ = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ⁻¹ x * ψ⁻¹ y) * e (a * (x + y - m₀)) := sum_congr rfl fun a _ => (hs a).trans (hexpand a)
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          (χ⁻¹ x * ψ⁻¹ y) * ∑ a : ZMod q, e (a * (x + y - m₀)) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => hortho x

/-- The absolute series in Pintz page 18, display 7.2 converges at every positive
index. The terms on multiples of the conductor lcm reduce to a constant times
a restricted subseries of the absolutely convergent pole series. -/
private theorem pintz_cTerm_absolutely_summable758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖) := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let f (q : ℕ) := ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖
  let pole (t : ℕ) :=
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
  have hpole : Summable (fun t : ℕ => ‖pole t‖) := by
    simpa only [pole, pintzCterm_pole_ramanujan1129, pintz_pole_term_moebius1129]
      using pintz_pole_series_summable1129 n hn
  have hm (t : ℕ) : f (L * t) ≤ f L * ‖pole t‖ := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [f, pole, pintzCterm1129, pintzCsum1129]
    by_cases hcop : L.Coprime t
    · have : NeZero t := ⟨ht.ne'⟩
      have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
      have he := pintzCterm_coprime_factor758 hcop χ₁ χ₂
        (Nat.dvd_lcm_left r₁ r₂) (Nat.dvd_lcm_right r₁ r₂) (n : ℤ)
      simp only [f, pole, he, norm_mul, le_refl]
    · have he := pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht hcop (n : ℤ)
      simp only [f, L, he, norm_zero]
      positivity
  have hcomp : Summable (fun t => f (L * t)) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (hpole.mul_left (f L))
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hzero (q : ℕ) (hq : q ∉ Set.range (fun t : ℕ => L * t)) : f q = 0 := by
    have hdiv : ¬ (r₁ ∣ q ∧ r₂ ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact hq ⟨t, ht.symm⟩
    simp [f, pintzCterm1129, hdiv]
  exact (Function.Injective.summable_iff hinj hzero).mp hcomp

/-- Pintz displays 7.2 and 7.14. The generalized series is the base term at the
conductor lcm times the classical pole series restricted to coprime moduli. -/
private theorem pintz_sing_factor758 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂) (n : ℕ) :
    let L := Nat.lcm r₁ r₂
    pintzSing1129 χ₁ χ₂ n =
      pintzCterm1129 χ₁ χ₂ L (n : ℤ) *
        ∑' t : ℕ, if L.Coprime t then
          pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
        else 0 := by
  dsimp only
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let term (q : ℕ) := pintzCterm1129 χ₁ χ₂ q (n : ℤ)
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hsupport : Function.support term ⊆ Set.range (fun t : ℕ => L * t) := by
    intro q hq
    by_contra h
    have hdiv : ¬ (r₁ ∣ q ∧ r₂ ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact h ⟨t, ht.symm⟩
    exact hq (by simp [term, pintzCterm1129, hdiv])
  change (∑' q : ℕ, term q) = _
  rw [← hinj.tsum_eq hsupport, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [term, pintzCterm1129, pintzCsum1129]
  by_cases hcop : L.Coprime t
  · have : NeZero t := ⟨ht.ne'⟩
    have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
    rw [ite_eq_left hcop]
    exact pintzCterm_coprime_factor758 hcop χ₁ χ₂
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) _
  · rw [ite_eq_right hcop, mul_zero]
    exact pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht hcop _

/-- Pintz page 21, displays 7.16 to 7.18. The norm of the base term is at most
the product of the local classical singular factors at primes dividing its modulus. -/
private theorem pintz_base_coefficient_le758 {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive)
    [NeZero (Nat.lcm r₁ r₂)] (n : ℕ) :
    ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂) (n : ℤ)‖ ≤
      ∏ p ∈ (Nat.lcm r₁ r₂).primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  let q := Nat.lcm r₁ r₂
  let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
  let ψ := changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hc : Nat.lcm χ.conductor ψ.conductor = q := by
    simp only [χ, ψ, conductor_changeLevel, show χ₁.conductor = r₁ from h₁,
      show χ₂.conductor = r₂ from h₂, q]
  have hz := pintz_base_coefficient_convolution758 χ ψ hc (n : ℤ)
  have hb : pintzCterm1129 χ₁ χ₂ q (n : ℤ) =
      ((q.totient : ℂ) ^ 2)⁻¹ * ((q : ℂ) *
        ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)) := by
    unfold pintzCterm1129
    rw [dite_eq_left ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩]
    simp only [← mul_assoc, map_inv]
    have he : ((Nat.totient q : ℂ) ^ 2)⁻¹ *
          (pintzCsum1129 (χ * ψ) (-(n : ℤ)) * pintzCsum1129 χ⁻¹ 1 * pintzCsum1129 ψ⁻¹ 1) =
        ((Nat.totient q : ℂ) ^ 2)⁻¹ * ((q : ℂ) *
          ∑ x : ZMod q, χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)) := by
      rw [hz, Int.cast_natCast]
    simpa only [χ, ψ, mul_assoc] using he
  have hnorm (x : ZMod q) :
      ‖χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)‖ =
        if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then (1 : ℝ) else 0 := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit ((n : ZMod q) - x)
      · have hu : ‖χ⁻¹ x‖ = 1 := by
          simpa only [hx.unit_spec] using DirichletCharacter.unit_norm_eq_one χ⁻¹ hx.unit
        have hv : ‖ψ⁻¹ ((n : ZMod q) - x)‖ = 1 := by
          simpa only [hy.unit_spec] using DirichletCharacter.unit_norm_eq_one ψ⁻¹ hy.unit
        rw [ite_eq_left ⟨hx, hy⟩, norm_mul, hu, hv, one_mul]
      · rw [ite_eq_right (not_and_of_not_right _ hy), MulChar.map_nonunit _ hy, mul_zero, norm_zero]
    · rw [ite_eq_right (not_and_of_not_left _ hx), MulChar.map_nonunit _ hx, zero_mul, norm_zero]
  change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤ _
  rw [hb, ← pintz_residue_density758 q n, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((q.totient : ℝ) ^ 2)⁻¹ *
        ((q : ℝ) * ∑ x : ZMod q, ‖χ⁻¹ x * ψ⁻¹ ((n : ZMod q) - x)‖) := by
      gcongr
      exact norm_sum_le _ _
    _ = _ := by simp_rw [hnorm]; ring

private theorem pintz_pole_coprime_factor758 (L n : ℕ) (hL : 0 < L) (hn : 1 ≤ n) :
    let a (p : ℕ) : ℝ := if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    (∏ p ∈ L.primeFactors, a p) *
      ‖∑' t : ℕ, if L.Coprime t then
          pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
        else 0‖ = Sing n := by
  dsimp only
  let a (p : ℕ) : ℝ := if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let f (q : ℕ) := ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
    ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
  let g (q : ℕ) := if L.Coprime q then f q else 0
  have hg0 : g 0 = 0 := by simp [g, f]
  have hg1 : g 1 = 1 := by simpa only [g, f, ite_eq_left (Nat.coprime_one_right L)] using pintz_pole_term_one1129 n
  have hgm {b c : ℕ} (hbc : b.Coprime c) : g (b * c) = g b * g c := by
    unfold g
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all [f, pintz_pole_term_mul1129 hbc n]
  have hgs : Summable (fun q => ‖g q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (pintz_pole_series_summable1129 n hn)
    change ‖g q‖ ≤ ‖f q‖
    unfold g
    split_ifs <;> simp
  have hloc (p : Nat.Primes) : (∑' e : ℕ, g ((p : ℕ) ^ e)) =
      (if (p : ℕ) ∣ L then (1 : ℝ) else a p : ℝ) := by
    rw [tsum_eq_sum (s := {0, 1}) ?_, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hg1]
    · by_cases h : (p : ℕ) ∣ L
      · have hncp : ¬ L.Coprime (p : ℕ) := fun hc => (p.2.coprime_iff_not_dvd.mp hc.symm) h
        simp [g, h, hncp]
      · have hcp : L.Coprime (p : ℕ) := (p.2.coprime_iff_not_dvd.mpr h).symm
        simpa only [g, ite_eq_right h, ite_eq_left hcp, f, a] using pintz_pole_factor_prime1129 p.2 n
    · intro e he
      have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
      have hv : ArithmeticFunction.moebius ((p : ℕ) ^ e) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow p.2 (by omega), ite_eq_right (by omega)]
      simp [g, f, hv]
  have hP := EulerProduct.eulerProduct_hasProd hg1 hgm hgs hg0
  simp only [hloc] at hP
  have hN := hP.map (normHom.toMonoidHom : ℂ →* ℝ) (by exact continuous_norm)
  have ha (p : Nat.Primes) : 0 ≤ a p := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    dsimp [a]
    split_ifs
    · exact div_nonneg (by positivity) (by linarith)
    · apply sub_nonneg.mpr
      rw [div_le_one (pow_pos (by linarith : 0 < ((p : ℕ) : ℝ) - 1) 2)]
      nlinarith
  have hN' : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then 1 else a p)
      ‖∑' q, g q‖ := by
    refine hN.congr_fun fun p => ?_
    change (if (p : ℕ) ∣ L then 1 else a p) =
      ‖((if (p : ℕ) ∣ L then 1 else a p : ℝ) : ℂ)‖
    by_cases h : (p : ℕ) ∣ L
    · simp [h]
    · simp [h, Complex.norm_real, Real.norm_of_nonneg (ha p)]
  let s := L.primeFactors.subtype Nat.Prime
  have hs (p : Nat.Primes) : p ∈ s ↔ (p : ℕ) ∣ L := by
    have hmem : p ∈ s ↔ (p : ℕ) ∈ L.primeFactors :=
      @Finset.mem_subtype ℕ Nat.Prime _ L.primeFactors p
    exact hmem.trans ⟨fun h => Nat.dvd_of_mem_primeFactors h,
      fun h => p.2.mem_primeFactors h hL.ne'⟩
  have hA : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then a p else 1)
      (∏ p ∈ L.primeFactors, a p) := by
    have hprod : (∏ p ∈ s, if (p : ℕ) ∣ L then a p else 1) = ∏ p ∈ L.primeFactors, a p := by
      calc
        _ = ∏ p ∈ s, a p := prod_congr rfl fun p hp => ite_eq_left ((hs p).mp hp)
        _ = _ := Finset.prod_subtype_of_mem a fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [← hprod]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right ((hs p).not.mp hp))
  have hfull : HasProd (fun p : Nat.Primes => a p)
      ((∏ p ∈ L.primeFactors, a p) * ‖∑' q, g q‖) := by
    apply (hA.mul hN').congr_fun
    intro p
    by_cases h : (p : ℕ) ∣ L <;> simp [h]
  have hge (t : ℕ) : g t = if L.Coprime t then
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ)
    else 0 := by
    simp only [g, f, pintzCterm_pole_ramanujan1129, pintz_pole_term_moebius1129]
  rw [← tsum_congr hge]
  exact hfull.tprod_eq.symm

/-- The sharp generalized singular series comparison of Pintz page 5 display 1.20
and page 19 display 7.7. Its Lean statement agrees with the existing cited input. -/
private theorem pintz_sing_bound758 (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) (_hev : Even n) (hn : 1 ≤ n) :
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  rw [pintz_sing_factor758 hr₁ hr₂, norm_mul, ← pintz_pole_coprime_factor758 L n hL hn]
  exact mul_le_mul_of_nonneg_right (pintz_base_coefficient_le758 χ₁ χ₂ h₁ h₂ n) (norm_nonneg _)

/-! ### The four leaves -/

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to
Main-Lemma-1, and page 38, the line S(chi_0, chi_0, m) = S(m) before display 11.10: at
r_1 = r_2 = 1 the generalized singular series of display 2.3 is the classical singular series of
display 1.13. Stated for even m >= 1, the range of display 1.10.
Class MEDIUM. Classical: the terms are mu(q)^2 c_q(m) / phi(q)^2 and the Euler product is the
one in `Sing`.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_pole1129 (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = (Sing n : ℂ) := by
  classical
  have hsum1 : ∀ M : ℤ, (∑ a ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1),
      phase131 ((a : ℝ) * (M : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
    intro M
    simp [phase131]
  have hf1 : pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 (n : ℤ) = 1 := by
    rw [pintzCterm_one_eq1129 1 n, ← Int.cast_neg]
    simp only [hsum1, Nat.totient_one]
    norm_num
  have hf0 : pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 0 (n : ℤ) = 0 := by
    simp [pintzCterm1129]
  have hsum : Summable (fun q : ℕ =>
      ‖pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)‖) :=
    cterm_one_summable1129 n hn
  have hE := EulerProduct.eulerProduct_tprod hf1 (pintzCterm_one_mul1129 n) hsum hf0
  have hfac : ∀ p : Nat.Primes, (∑' e : ℕ,
      pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) ((p : ℕ) ^ e) (n : ℤ)) =
      (((if (p : ℕ) ∣ n then ((p : ℝ)) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
    intro p
    have hts : (∑' e : ℕ,
        pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
          ((p : ℕ) ^ e) (n : ℤ)) =
        1 + pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (p : ℕ) (n : ℤ) := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hf1]
      · intro e he
        simp only [Finset.mem_range, not_lt] at he
        exact cterm_one_prime_pow1129 n (p : ℕ) e p.2 he
    rw [hts, cterm_one_prime1129 n (p : ℕ) p.2]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hp1 : ((p : ℂ) - 1) ≠ 0 := by
      intro h0
      have hre : ((p : ℝ) - 1) = 0 := by
        have h1 := congrArg Complex.re h0
        simpa using h1
      linarith
    split_ifs with h
    · push_cast
      field_simp
      ring
    · push_cast
      ring
  have hcast : (((∏' p : Nat.Primes, (if (p : ℕ) ∣ n then ((p : ℝ)) / ((p : ℝ) - 1)
      else 1 - 1 / ((p : ℝ) - 1) ^ 2) : ℝ)) : ℂ) =
      ∏' p : Nat.Primes, (((if (p : ℕ) ∣ n then ((p : ℝ)) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
    have hce : Topology.IsClosedEmbedding (algebraMap ℝ ℂ) :=
      Complex.isometry_ofReal.isClosedEmbedding
    have h := Topology.IsClosedEmbedding.map_tprod (L := SummationFilter.unconditional Nat.Primes)
      (fun p : Nat.Primes => (if (p : ℕ) ∣ n then ((p : ℝ)) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2)) hce
    simpa using h
  have hSing : (Sing n : ℝ) = ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then ((p : ℝ)) / ((p : ℝ) - 1)
      else 1 - 1 / ((p : ℝ) - 1) ^ 2) := rfl
  show (∑' q : ℕ, pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) q (n : ℤ)) = (Sing n : ℂ)
  rw [← hE, tprod_congr hfac, ← hcast, hSing]

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 5 display 1.20, proved there as the first
inequality of display 7.7 of Main-Lemma-1, page 19: |S(chi_1, chi_2, m)| <= S(m) for primitive
chi_1 mod r_1 and chi_2 mod r_2. Stated for even m >= 1.
Class HARD. It needs the evaluation 7.3 to 7.6 of the series.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_bound1129 (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n :=
  pintz_sing_bound758 r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn

/-! ### Finite Gauss-sum inputs for display 1.21 -/

/-- Multiplying a modulus by `m` increases its totient by at most a factor `m`. -/
private theorem totient_mul_le_decay1129 (m n : ℕ) : Nat.totient (m * n) ≤ m * Nat.totient n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m; simp
    by_cases hm1 : m = 1
    · subst m; simp
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hklt : m / p < m := Nat.div_lt_self hmpos hp.one_lt
    have hmk : p * (m / p) = m := Nat.mul_div_cancel' hpm
    have hrec := ih (m / p) hklt
    have hprime : Nat.totient (p * (m / p * n)) ≤ p * Nat.totient (m / p * n) := by
      by_cases hd : p ∣ m / p * n
      · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
        exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
    calc
      Nat.totient (m * n) = Nat.totient (p * (m / p * n)) := by rw [← mul_assoc, hmk]
      _ ≤ p * Nat.totient (m / p * n) := hprime
      _ ≤ p * (m / p * Nat.totient n) := Nat.mul_le_mul_left p hrec
      _ = m * Nat.totient n := by rw [← mul_assoc, hmk]

/-- Dividing a positive modulus by a positive divisor gives a totient ratio at most that divisor. -/
private theorem totient_divisor_ratio_decay1129 (q d : ℕ) (hq : 0 < q) (hd : d ∣ q)
    (hdpos : 0 < d) : (Nat.totient q : ℝ) / (Nat.totient (q / d) : ℝ) ≤ d := by
  have hquot : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
  have hphi : (0 : ℝ) < Nat.totient (q / d) := by exact_mod_cast Nat.totient_pos.mpr hquot
  apply (div_le_iff₀ hphi).mpr
  have h := totient_mul_le_decay1129 d (q / d)
  rw [Nat.mul_div_cancel' hd] at h
  exact_mod_cast h

/-- The totient quotient at a gcd-reduced modulus is at most the positive frequency. -/
private theorem totient_gcd_ratio_decay1129 (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    (Nat.totient q : ℝ) / (Nat.totient (q / Nat.gcd q N) : ℝ) ≤ N := by
  have h := totient_divisor_ratio_decay1129 q (Nat.gcd q N) hq
    (Nat.gcd_dvd_left q N) (Nat.gcd_pos_of_pos_left N hq)
  exact h.trans (by exact_mod_cast Nat.gcd_le_right q hN)

/-- Each unit fibre has cardinality equal to the target totient divided by the source totient. -/
private theorem unitsMap_fiber_card_mul_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (hd : m ∣ q) (u : (ZMod m)ˣ) :
    ((Finset.univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hd a = u)).card) *
      Nat.totient m = Nat.totient q := by
  classical
  have hk := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
  have hcard :
      ((Finset.univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hd a = 1)).card) *
        Nat.totient m = Nat.totient q := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, MonoidHom.mem_ker,
      ZMod.card_units_eq_totient] using hk
  have hu := MonoidHom.card_fiber_eq_of_mem_range (ZMod.unitsMap hd)
    (ZMod.unitsMap_surjective hd u) (ZMod.unitsMap_surjective hd 1)
  rw [hu]
  exact hcard

/-- The real unit-fibre count is the totient quotient. -/
private theorem unitsMap_fiber_card_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (hd : m ∣ q) (u : (ZMod m)ˣ) :
    (((Finset.univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hd a = u)).card) : ℝ) =
      (Nat.totient q : ℝ) / (Nat.totient m : ℝ) := by
  have hm : (Nat.totient m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  apply (eq_div_iff hm).mpr
  exact_mod_cast unitsMap_fiber_card_mul_decay1129 hd u

/-- Summing a pullback along unit reduction multiplies its sum by the fibre count. -/
private theorem unitsMap_sum_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (hd : m ∣ q) (F : (ZMod m)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, F (ZMod.unitsMap hd a)) =
      ((Nat.totient q : ℂ) / (Nat.totient m : ℂ)) * ∑ u : (ZMod m)ˣ, F u := by
  classical
  have hc (u : (ZMod m)ˣ) :
      (((Finset.univ.filter (fun a : (ZMod q)ˣ => ZMod.unitsMap hd a = u)).card) : ℂ) =
        (Nat.totient q : ℂ) / (Nat.totient m : ℂ) := by
    have h := congrArg Complex.ofReal (unitsMap_fiber_card_decay1129 hd u)
    push_cast at h
    exact h
  rw [← Finset.sum_fiberwise' Finset.univ (ZMod.unitsMap hd) F]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hc]
  rw [Finset.mul_sum]

/-- The additive phase descends when the modulus and frequency share the same factor.
Source: Montgomery Vaughan page 359, the first displayed equality. -/
private theorem stdAddChar_factor_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (hd : m ∣ q) (g : ℕ) (hq : q = m * g) (M : ℤ) (a : ZMod q) :
    ZMod.stdAddChar ((((g : ℤ) * M * (a.val : ℤ)) : ℤ) : ZMod q) =
      ZMod.stdAddChar ((M * (a.val : ℤ) : ℤ) : ZMod m) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hg : (g : ℂ) ≠ 0 := by
    have hg' : g ≠ 0 := by intro hg; simp [hg] at hq; exact NeZero.ne q hq
    exact_mod_cast hg'
  have hcq : (q : ℂ) = (m : ℂ) * (g : ℂ) := by exact_mod_cast hq
  rw [hcq]
  field_simp
  <;> ring


/-- A proper periodic pullback is orthogonal to the standard additive character.
Source: the residue cancellation used in Montgomery Vaughan page 359. -/
private theorem periodic_gauss_zero_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (hd : m ∣ q) (hlt : m < q) (F : ZMod m → ℂ) :
    ∑ a : ZMod q, F ((ZMod.castHom hd (ZMod m)) a) * ZMod.stdAddChar a = 0 := by
  let S := ∑ a : ZMod q, F ((ZMod.castHom hd (ZMod m)) a) * ZMod.stdAddChar a
  have hz : (m : ZMod q) ≠ 0 := by
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (NeZero.ne m)) hlt
      ((ZMod.natCast_eq_zero_iff m q).mp hz)
  have he : (ZMod.stdAddChar (m : ZMod q) : ℂ) ≠ 1 := by
    intro he
    apply hz
    apply ZMod.injective_stdAddChar (N := q)
    simpa using he
  have hshift : S = S * ZMod.stdAddChar (m : ZMod q) := by
    conv_lhs => rw [show S = ∑ a : ZMod q,
      F ((ZMod.castHom hd (ZMod m)) a) * ZMod.stdAddChar a from rfl,
      ← Equiv.sum_comp (Equiv.addRight (m : ZMod q))]
    simp only [Equiv.coe_addRight, map_add, map_natCast, ZMod.natCast_self, add_zero,
      AddChar.map_add_eq_mul]
    dsimp [S]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hprod : S * (1 - ZMod.stdAddChar (m : ZMod q)) = 0 := by
    rw [mul_sub, mul_one, ← hshift, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr (Ne.symm he))

/-- Removing residues divisible by a prime leaves the lifted character.
Source: Montgomery Vaughan page 358 Lemma 5.2, induced character restriction. -/
private theorem changeLevel_prime_value_decay1129 {m : ℕ} [NeZero m] (p : ℕ) (hp : p.Prime) [NeZero (m * p)]
    (χ : DirichletCharacter ℂ m) (a : ZMod (m * p)) :
    DirichletCharacter.changeLevel (Nat.dvd_mul_right m p) χ a =
      χ ((ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)) a) -
        if p ∣ a.val then χ ((ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)) a) else 0 := by
  haveI : NeZero (m * p) := ⟨mul_ne_zero (NeZero.ne m) hp.ne_zero⟩
  classical
  have hc : ((ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)) a) = (a.val : ZMod m) := by
    rw [← ZMod.natCast_zmod_val a]
    simp
  have hu : IsUnit a ↔ (a.val.Coprime m ∧ ¬p ∣ a.val) := by
    have hnat : IsUnit (a.val : ZMod (m * p)) ↔
        (a.val.Coprime m ∧ ¬p ∣ a.val) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
      exact and_congr Iff.rfl ⟨fun h => hp.coprime_iff_not_dvd.mp h.symm,
        fun h => (hp.coprime_iff_not_dvd.mpr h).symm⟩
    simpa only [ZMod.natCast_zmod_val] using hnat
  by_cases hunit : IsUnit a
  · have hd := (hu.mp hunit).2
    rw [if_neg hd, sub_zero]
    obtain ⟨u, rfl⟩ := hunit
    exact DirichletCharacter.changeLevel_eq_cast_of_dvd χ _ u
  · rw [MulChar.map_nonunit _ hunit]
    by_cases hd : p ∣ a.val
    · simp [hd]
    · rw [if_neg hd, sub_zero, hc]
      symm
      exact MulChar.map_nonunit χ (by
        rw [ZMod.isUnit_iff_coprime]
        intro hm
        exact hunit (hu.mpr ⟨hm, hd⟩))

/-- Summing over multiples of p in modulus m times p equals summing over modulus m.
Source: the residue grouping underlying Montgomery Vaughan page 358 Lemma 5.2. -/
private theorem sum_multiples_decay1129 (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m * p)] (F : ZMod (m * p) → ℂ) :
    (∑ a : ZMod (m * p), if p ∣ a.val then F a else 0) =
      ∑ b : ZMod m, F ((p * b.val : ℕ) : ZMod (m * p)) := by
  haveI : NeZero (m * p) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne p)⟩
  classical
  let f : ZMod m → ZMod (m * p) := fun b => ((p * b.val : ℕ) : ZMod (m * p))
  have hval (b : ZMod m) : (f b).val = p * b.val := by
    apply ZMod.val_natCast_of_lt
    rw [mul_comm m p]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) (Nat.pos_of_ne_zero (NeZero.ne p))
  have hinj : Function.Injective f := by
    intro a b h
    apply ZMod.val_injective
    have h' := congrArg ZMod.val h
    rw [hval, hval] at h'
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) h'
  symm
  apply Fintype.sum_of_injective f hinj (fun b => F (f b))
    (fun a => if p ∣ a.val then F a else 0) ?_ ?_
  · intro a ha
    apply if_neg
    intro hd
    obtain ⟨k, hk⟩ := hd
    have hklt : k < m := by
      have ht := ZMod.val_lt a
      rw [hk, mul_comm m p] at ht
      exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero (NeZero.ne p))).mp ht
    have hb : f (k : ZMod m) = a := by
      apply ZMod.val_injective
      rw [hval, ZMod.val_natCast_of_lt hklt]
      exact hk.symm
    exact ha ⟨k, hb⟩
  · intro b
    rw [hval, if_pos (dvd_mul_right p b.val)]

/-- The removed multiples contribute the prime character value times the original Gauss sum.
Source: Montgomery Vaughan page 358 Lemma 5.2. -/
private theorem prime_removed_gauss_decay1129 {m : ℕ} [NeZero m] (p : ℕ) (hp : p.Prime) [NeZero (m * p)]
    (χ : DirichletCharacter ℂ m) :
    (∑ a : ZMod (m * p), if p ∣ a.val then
      χ ((ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)) a) * ZMod.stdAddChar a else 0) =
      χ (p : ZMod m) * gaussSum χ (ZMod.stdAddChar (N := m)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (m * p) := ⟨mul_ne_zero (NeZero.ne m) hp.ne_zero⟩
  rw [sum_multiples_decay1129, gaussSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have he : ZMod.stdAddChar ((p * b.val : ℕ) : ZMod (m * p)) =
      ZMod.stdAddChar (b : ZMod m) := by
    have h := stdAddChar_factor_decay1129 (Nat.dvd_mul_right m p) p rfl 1
      ((b.val : ℕ) : ZMod (m * p))
    have hblt : b.val < m * p := lt_of_lt_of_le (ZMod.val_lt b)
      (Nat.le_mul_of_pos_right m hp.pos)
    simpa only [mul_one, one_mul, Int.cast_mul, Int.cast_one, Int.cast_natCast, Nat.cast_mul,
      ZMod.val_natCast_of_lt hblt, ZMod.natCast_zmod_val] using h
  rw [he]
  simp only [map_natCast, Nat.cast_mul, map_mul, ZMod.natCast_zmod_val]
  ring

/-- Lifting by one prime multiplies the Gauss sum by the negative character value of that prime.
Source: the induced Gauss formula in Montgomery Vaughan page 358 Lemma 5.2.
This identity holds without primitivity. -/
private theorem gaussSum_lift_prime_decay1129 {m : ℕ} [NeZero m] (p : ℕ) (hp : p.Prime) [NeZero (m * p)]
    (χ : DirichletCharacter ℂ m) :
    gaussSum (DirichletCharacter.changeLevel (Nat.dvd_mul_right m p) χ)
        (ZMod.stdAddChar (N := m * p)) =
      -χ (p : ZMod m) * gaussSum χ (ZMod.stdAddChar (N := m)) := by
  haveI : NeZero (m * p) := ⟨mul_ne_zero (NeZero.ne m) hp.ne_zero⟩
  unfold gaussSum
  simp_rw [changeLevel_prime_value_decay1129 p hp χ, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib,
    periodic_gauss_zero_decay1129 (Nat.dvd_mul_right m p)
      (by nlinarith [hp.two_le, Nat.pos_of_ne_zero (NeZero.ne m)]),
    prime_removed_gauss_decay1129 p hp χ]
  simp only [zero_sub, neg_mul, gaussSum]


/-- Lifting a character never increases its Gauss sum norm.
Source: Montgomery Vaughan page 358 Lemma 5.2, norm consequence.
The proof iterates the elementary prime lifting identity. -/
private theorem gaussSum_lift_norm_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) :
    ‖gaussSum (DirichletCharacter.changeLevel hd χ) (ZMod.stdAddChar (N := q))‖ ≤
      ‖gaussSum χ (ZMod.stdAddChar (N := r))‖ := by
  have aux : ∀ d : ℕ, d ≠ 0 → ∀ (q : ℕ) [NeZero q], q = r * d → ∀ hd : r ∣ q,
      ‖gaussSum (DirichletCharacter.changeLevel hd χ) (ZMod.stdAddChar (N := q))‖ ≤
        ‖gaussSum χ (ZMod.stdAddChar (N := r))‖ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd0 q hq0 hq hdq
      by_cases hd1 : d = 1
      · subst d
        simp only [mul_one] at hq
        subst q
        simp
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨k, hk⟩ := hpd
      have hk0 : k ≠ 0 := by intro h; simp [h] at hk; exact hd0 hk
      have hklt : k < d := by
        have := Nat.pos_of_ne_zero hk0
        nlinarith [hp.two_le]
      let m := r * k
      haveI : NeZero m := ⟨mul_ne_zero (NeZero.ne r) hk0⟩
      have hq' : q = m * p := by dsimp [m]; rw [hq, hk]; ring
      have hm : r ∣ m := Nat.dvd_mul_right r k
      have hi := ih k hklt hk0 m rfl hm
      clear hq
      subst q
      rw [DirichletCharacter.changeLevel_trans χ hm (Nat.dvd_mul_right m p),
        gaussSum_lift_prime_decay1129 p hp, norm_mul, norm_neg]
      exact (mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one (DirichletCharacter.changeLevel hm χ) (p : ZMod m))
        (norm_nonneg _)).trans (by simpa only [one_mul] using hi)
  obtain ⟨d, hqd⟩ := hd
  have hd0 : d ≠ 0 := by intro h; simp [h] at hqd; exact NeZero.ne q hqd
  exact aux d hd0 q hqd ⟨d, hqd⟩


/-- The shifted standard additive character is the exponential used in `pintzCsum1129`. -/
private theorem stdAddChar_mulShift_eq_phase_decay1129 {q : ℕ} [NeZero q]
    (N : ℤ) (a : ZMod q) :
    ZMod.stdAddChar.mulShift (N : ZMod q) a =
      phase131 ((a.val : ℝ) * (N : ℝ) / (q : ℝ)) := by
  rw [AddChar.mulShift_apply]
  have he : (N : ZMod q) * a = ((N * (a.val : ℤ) : ℤ) : ZMod q) := by simp
  rw [he, ZMod.stdAddChar_coe]
  unfold phase131
  congr 1
  push_cast
  ring

/-- Restrict a twisted character sum to units; every nonunit term vanishes. -/
private theorem pintzCsum_units_decay1129 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℤ) :
    pintzCsum1129 χ N = ∑ a : (ZMod q)ˣ,
      χ a * phase131 ((N : ℝ) * ((a : ZMod q).val : ℝ) / q) := by
  classical
  rw [pintzCsum_eq_gaussSum758]
  unfold gaussSum
  simp_rw [stdAddChar_mulShift_eq_phase_decay1129]
  simp only [mul_comm (N : ℝ)]
  symm
  apply Fintype.sum_of_injective (fun a : (ZMod q)ˣ => (a : ZMod q))
    Units.val_injective
    (fun a => χ a * phase131 (((a : ZMod q).val : ℝ) * N / q))
    (fun a => χ a * phase131 ((a.val : ℝ) * (N : ℝ) / q)) ?_ (fun _ => rfl)
  intro a ha
  rw [MulChar.map_nonunit χ (fun hu => ha ⟨hu.unit, hu.unit_spec⟩), zero_mul]

/-- Exact frequency reduction along unit residue fibres. -/
private theorem pintzCsum_factor_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (χ : DirichletCharacter ℂ m) (hd : m ∣ q)
    (g : ℕ) (hq : q = m * g) (M : ℤ) :
    pintzCsum1129 (DirichletCharacter.changeLevel hd χ) ((g : ℤ) * M) =
      ((Nat.totient q : ℂ) / (Nat.totient m : ℂ)) * pintzCsum1129 χ M := by
  rw [pintzCsum_units_decay1129, pintzCsum_units_decay1129]
  have hterm (a : (ZMod q)ˣ) :
      DirichletCharacter.changeLevel hd χ a *
          phase131 ((((g : ℤ) * M : ℤ) : ℝ) * ((a : ZMod q).val : ℝ) / q) =
        χ (ZMod.unitsMap hd a) *
          phase131 ((M : ℝ) * ((ZMod.unitsMap hd a : ZMod m).val : ℝ) / m) := by
    have hc : DirichletCharacter.changeLevel hd χ a = χ (ZMod.unitsMap hd a) := by
      simp [DirichletCharacter.changeLevel_def]
    rw [hc]
    congr 1
    have he := stdAddChar_factor_decay1129 hd g hq M (a : ZMod q)
    have hleft :
        ZMod.stdAddChar ((((g : ℤ) * M) * ((a : ZMod q).val : ℤ) : ℤ) : ZMod q) =
          phase131 (((((g : ℤ) * M : ℤ) : ℝ) * ((a : ZMod q).val : ℝ)) / q) := by
      rw [ZMod.stdAddChar_coe]
      unfold phase131
      congr 1
      push_cast
      ring
    rw [hleft] at he
    have hcast : (((a : ZMod q).val : ℕ) : ZMod m) = (ZMod.unitsMap hd a : ZMod m) := by
      simp [ZMod.unitsMap_val]
    have hr : ZMod.stdAddChar ((M * ((a : ZMod q).val : ℤ) : ℤ) : ZMod m) =
        phase131 ((M : ℝ) * ((ZMod.unitsMap hd a : ZMod m).val : ℝ) / m) := by
      have hz : ((M * ((a : ZMod q).val : ℤ) : ℤ) : ZMod m) =
          ((M * ((ZMod.unitsMap hd a : ZMod m).val : ℤ) : ℤ) : ZMod m) := by
        push_cast
        rw [hcast, ZMod.natCast_zmod_val]
      rw [hz, ZMod.stdAddChar_coe]
      unfold phase131
      congr 1
      push_cast
      ring
    exact he.trans hr
  simp_rw [hterm]
  exact unitsMap_sum_decay1129 hd (fun a : (ZMod m)ˣ =>
    χ a * phase131 ((M : ℝ) * ((a : ZMod m).val : ℝ) / m))

/-- Dividing the modulus and frequency by their gcd produces a unit frequency. -/
private theorem gcd_frequency_unit_decay1129 {q : ℕ} [NeZero q] (N : ℤ) :
    IsUnit ((N / (Nat.gcd q N.natAbs : ℤ) : ℤ) : ZMod (q / Nat.gcd q N.natAbs)) := by
  have hg : 0 < Nat.gcd q N.natAbs := Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_ne_zero (NeZero.ne q))
  have h := Int.gcd_ediv_gcd_ediv_gcd (i := (q : ℤ)) (j := N) (by
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using hg)
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
  simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.natCast_ediv] using h

/-- A unit frequency changes a Gauss sum only by a character value of norm one. -/
private theorem pintzCsum_unit_norm_decay1129 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M : ℤ) (hM : IsUnit (M : ZMod q)) :
    ‖pintzCsum1129 χ M‖ = ‖pintzCsum1129 χ 1‖ := by
  rw [pintzCsum_eq_gaussSum758, ← hM.unit_spec, gaussSum_mulShift_eq, norm_mul,
    DirichletCharacter.unit_norm_eq_one, one_mul, pintzCsum_eq_gaussSum758]
  simp

/-- Exact gcd-frequency reduction for a lifted character. -/
private theorem pintzCsum_gcd_factor_decay1129 {m q : ℕ} [NeZero m] [NeZero q]
    (χ : DirichletCharacter ℂ m) (N : ℤ)
    (hm : m = q / Nat.gcd q N.natAbs) :
    pintzCsum1129 (DirichletCharacter.changeLevel
        (hm ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N.natAbs)) χ) N =
      ((Nat.totient q : ℂ) / (Nat.totient m : ℂ)) *
        pintzCsum1129 χ (N / (Nat.gcd q N.natAbs : ℤ)) := by
  have hg : (Nat.gcd q N.natAbs : ℤ) ∣ N :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right q N.natAbs)
  have hq : q = m * Nat.gcd q N.natAbs := by
    rw [hm, Nat.div_mul_cancel (Nat.gcd_dvd_left q N.natAbs)]
  have hN : (Nat.gcd q N.natAbs : ℤ) * (N / (Nat.gcd q N.natAbs : ℤ)) = N :=
    Int.mul_ediv_cancel' hg
  convert pintzCsum_factor_decay1129 χ
    (hm ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N.natAbs))
    (Nat.gcd q N.natAbs) hq (N / (Nat.gcd q N.natAbs : ℤ)) using 1
  rw [hN]

/-- A primitive twisted Gauss sum has norm at most the square root of its modulus. -/
private theorem pintzCsum_primitive_bound_decay1129 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℤ) :
    ‖pintzCsum1129 χ N‖ ≤ Real.sqrt q := by
  have hnorm : ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hχ,
      Real.sqrt_sq (norm_nonneg _)]
  rw [pintzCsum_eq_gaussSum758, gaussSum_mulShift_of_isPrimitive _ hχ, norm_mul, hnorm]
  by_cases hu : IsUnit (N : ZMod q)
  · rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one, one_mul]
  · rw [MulChar.map_nonunit _ hu, norm_zero, zero_mul]
    exact Real.sqrt_nonneg _

/-- Residue-fibre cancellation when the primitive conductor misses the reduced modulus. -/
private theorem pintzCsum_fiber_vanish_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    (N : ℤ) (hbad : ¬ r ∣ q / Nat.gcd q N.natAbs) :
    pintzCsum1129 (DirichletCharacter.changeLevel hd χ) N = 0 := by
  by_contra hn
  rw [pintzCsum_eq_gaussSum758] at hn
  let d := q / Nat.gcd q N.natAbs
  have hdq : d ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N.natAbs)
  have hmul : q ∣ N.natAbs * d := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right q N.natAbs
    refine ⟨k, ?_⟩
    calc
      N.natAbs * d = (Nat.gcd q N.natAbs * k) * d := by conv_lhs => rw [hk]
      _ = (d * Nat.gcd q N.natAbs) * k := by ring
      _ = q * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q N.natAbs)]
  have hmulInt : (q : ℤ) ∣ N * (d : ℤ) := Int.natCast_dvd.mpr (by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hmul)
  have hz : (N : ZMod q) * (d : ZMod q) = 0 := by
    rw [← Int.cast_natCast d, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hmulInt
  have hp : ((ZMod.stdAddChar (N := q)).mulShift (N : ZMod q)).mulShift (d : ZMod q) = 1 := by
    ext a
    simp only [AddChar.mulShift_apply, ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one,
      AddChar.one_apply]
  have hf := factorsThrough_of_gaussSum_ne_zero
    ((ZMod.stdAddChar (N := q)).mulShift (N : ZMod q)) hdq hp hn
  have hc := DirichletCharacter.conductor_dvd_of_mem_conductorSet
    (DirichletCharacter.changeLevel hd χ) hf
  rw [DirichletCharacter.conductor_changeLevel, hχ] at hc
  exact hbad hc

/-- Lifting does not increase the norm of the frequency-one Gauss sum. -/
private theorem pintzCsum_lift_one_norm_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) :
    ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ) 1‖ ≤ ‖pintzCsum1129 χ 1‖ := by
  simpa only [pintzCsum_eq_gaussSum758, Int.cast_one, AddChar.mulShift_one] using
    gaussSum_lift_norm_decay1129 χ hd

/-- The residue-fibre norm at a primitive character. -/
private theorem pintzCsum_fiber_bound_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    (N : ℤ) (hgood : r ∣ q / Nat.gcd q N.natAbs) :
    ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ) N‖ ≤
      (Nat.totient q : ℝ) / (Nat.totient (q / Nat.gcd q N.natAbs) : ℝ) *
        Real.sqrt r := by
  let m := q / Nat.gcd q N.natAbs
  have hmpos : 0 < m := Nat.div_pos (Nat.gcd_le_left N.natAbs
    (Nat.pos_of_ne_zero (NeZero.ne q)))
      (Nat.gcd_pos_of_pos_left N.natAbs (Nat.pos_of_ne_zero (NeZero.ne q)))
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hmq : m ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N.natAbs)
  let ψ := DirichletCharacter.changeLevel hgood χ
  have he := pintzCsum_gcd_factor_decay1129 ψ N rfl
  rw [← DirichletCharacter.changeLevel_trans χ hgood hmq] at he
  have hnorm : ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ) N‖ =
      (Nat.totient q : ℝ) / (Nat.totient m : ℝ) *
        ‖pintzCsum1129 ψ (N / (Nat.gcd q N.natAbs : ℤ))‖ := by
    rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hunit := gcd_frequency_unit_decay1129 (q := q) N
  have hψ : ‖pintzCsum1129 ψ (N / (Nat.gcd q N.natAbs : ℤ))‖ ≤ Real.sqrt r := by
    rw [pintzCsum_unit_norm_decay1129 ψ _ hunit]
    exact (pintzCsum_lift_one_norm_decay1129 χ hgood).trans
      (pintzCsum_primitive_bound_decay1129 χ hχ 1)
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hψ (by positivity)

/-- The positive-frequency bound for a lifted primitive character. -/
private theorem pintzCsum_primitive_lift_bound_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    (N : ℤ) (hN : 1 ≤ N) :
    ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ) N‖ ≤
      (N.natAbs : ℝ) * Real.sqrt r := by
  by_cases hgood : r ∣ q / Nat.gcd q N.natAbs
  · exact (pintzCsum_fiber_bound_decay1129 χ hχ hd N hgood).trans
      (mul_le_mul_of_nonneg_right (totient_gcd_ratio_decay1129 q N.natAbs
        (Nat.pos_of_ne_zero (NeZero.ne q))
        (Int.natAbs_pos.mpr (by omega))) (Real.sqrt_nonneg _))
  · rw [pintzCsum_fiber_vanish_decay1129 χ hχ hd N hgood, norm_zero]
    positivity

/-- Passing to the primitive inducing character bounds any lifted twisted sum. -/
private theorem pintzCsum_lift_bound_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) (N : ℤ) (hN : 1 ≤ N) :
    ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ) N‖ ≤
      (N.natAbs : ℝ) * Real.sqrt r := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := pintzCsum_primitive_lift_bound_decay1129 χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive (χ.conductor_dvd_level.trans hd) N hN
  rw [DirichletCharacter.changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level hd,
    DirichletCharacter.changeLevel_primitiveCharacter] at h
  have hcr : (χ.conductor : ℝ) ≤ r := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne r)) χ.conductor_dvd_level
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcr) (by positivity))

/-- The lifted inverse-character Gauss sum at frequency one is bounded by the source level. -/
private theorem pintzCsum_inv_one_lift_bound_decay1129 {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) :
    ‖pintzCsum1129 (DirichletCharacter.changeLevel hd χ)⁻¹ 1‖ ≤ Real.sqrt r := by
  simpa using pintzCsum_lift_bound_decay1129 χ⁻¹ hd 1 (by norm_num)

/-- Pintz page 20 display 7.13. At the least common multiple of two
positive levels, a nonzero term satisfies the product conductor condition.
The norm is bounded by the square roots of the three conductors at the
corresponding totient scale. -/
private theorem pintz_base_term_gauss_bound758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    (¬ χ.conductor ∣ Q → pintzCterm1129 χ₁ χ₂ q (n : ℤ) = 0) ∧
      ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
        Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor /
          ((q.totient : ℝ) * (Q.totient : ℝ)) := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
    changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hq' : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have : NeZero r₁ := ⟨hr₁.ne'⟩
  have : NeZero r₂ := ⟨hr₂.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hc : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hvanish (h : ¬ χ.conductor ∣ Q) : pintzCsum1129 χ (-(n : ℤ)) = 0 := by
    have hz := pintzCsum_fiber_vanish_decay1129 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      χ.conductor_dvd_level (-(n : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using h)
    simpa only [changeLevel_primitiveCharacter] using hz
  have hid : pintzCterm1129 χ₁ χ₂ q (n : ℤ) =
      ((q.totient : ℂ) ^ 2)⁻¹ * pintzCsum1129 χ (-(n : ℤ)) *
        pintzCsum1129 (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁)⁻¹ 1 *
        pintzCsum1129 (changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂)⁻¹ 1 := by
    unfold pintzCterm1129
    rw [dite_eq_left ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩]
    simp only [map_inv, χ]
  refine ⟨fun h => by rw [hid, hvanish h, mul_zero, zero_mul, zero_mul], ?_⟩
  by_cases hd : χ.conductor ∣ Q
  · have hbound := pintzCsum_fiber_bound_decay1129 χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive χ.conductor_dvd_level (-(n : ℤ))
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hd)
    rw [changeLevel_primitiveCharacter, Int.natAbs_neg, Int.natAbs_natCast] at hbound
    have htot : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
    have htot' : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.mpr hq'
    change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
      Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor / ((q.totient : ℝ) * (Q.totient : ℝ))
    rw [hid]
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (((q.totient : ℝ) ^ 2)⁻¹ *
          ((q.totient : ℝ) / Q.totient * Real.sqrt χ.conductor)) *
          Real.sqrt r₁ * Real.sqrt r₂ := by
        gcongr
        · exact pintzCsum_inv_one_lift_bound_decay1129 χ₁ (Nat.dvd_lcm_left _ _)
        · exact pintzCsum_inv_one_lift_bound_decay1129 χ₂ (Nat.dvd_lcm_right _ _)
      _ = _ := by
        field_simp [htot.ne', htot'.ne']
  · rw [hid, hvanish hd, mul_zero, zero_mul, zero_mul, norm_zero]
    positivity

/-- Every finite product of the odd twin prime factors is at least one half.
This bounds the part of the local factor comparison in Pintz display 7.16. -/
private theorem twin_factor_product_ge_half758 (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  let f (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2
  let t := s.subtype (fun p => p.Prime ∧ 2 < p)
  have hprod : (∏ p ∈ t, f p) = ∏ p ∈ s, f p := Finset.prod_subtype_of_mem f hs
  have hle : twinC ≤ ∏ p ∈ t, f p := by
    change (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, f p) ≤ _
    have hp := twinC_multipliable.hasProd
    refine le_of_tendsto hp ((Filter.eventually_ge_atTop t).mono fun v hv => ?_)
    apply prod_le_prod_of_subset_of_le_one₀ hv
    · intro p _
      have hp₃ : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
      apply sub_nonneg.mpr
      rw [div_le_one (pow_pos (by linarith) 2)]
      nlinarith
    · intro p _ _
      exact sub_le_self _ (by positivity)
  exact (show (1 / 2 : ℝ) ≤ twinC by linarith [twinC_ge_065]).trans (hprod ▸ hle)

/-- The local product in the comparison of Pintz displays 7.16 to 7.18
is bounded below by one half times q over its totient times the totient
ratio of the reduced modulus. The index is even. -/
private theorem pintz_local_product_lower758 {q n : ℕ} (hq : 0 < q) (hn : Even n) :
    let Q := q / Nat.gcd q n
    (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤
      ∏ p ∈ q.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  dsimp only
  let Q := q / Nat.gcd q n
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  let u (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  let a (p : ℕ) : ℝ :=
    if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let s := q.primeFactors.filter (fun p => ¬ p ∣ n)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 2 < p := by
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpq
    refine ⟨hprime, lt_of_le_of_ne hprime.two_le ?_⟩
    intro hp
    exact hpn (hp ▸ even_iff_two_dvd.mp hn)
  have hsubset : s ⊆ Q.primeFactors := by
    intro p hp
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hp' := (hs p hp).1
    have he : Q * Nat.gcd q n = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q n)
    have hdiv : p ∣ Q * Nat.gcd q n := he.symm ▸ Nat.dvd_of_mem_primeFactors hpq
    exact hp'.mem_primeFactors
      ((hp'.dvd_mul.mp hdiv).resolve_right (fun h => hpn (h.trans (Nat.gcd_dvd_right _ _)))) hQ.ne'
  have hφ (m : ℕ) (hm : 0 < m) :
      (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, u p := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    change (m.totient : ℝ) = (m : ℝ) * _ at h
    rw [h, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')]
  have hbase : (Q.totient : ℝ) / Q ≤ ∏ p ∈ s, u p := by
    rw [hφ Q hQ]
    apply prod_le_prod_of_subset_of_le_one₀ hsubset
    · intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp [u]
      apply sub_nonneg.mpr
      exact inv_le_one_of_one_le₀ (by linarith)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hident :
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) =
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * ∏ p ∈ s, u p := by
    rw [hφ q hq, ← prod_mul_distrib, ← prod_mul_distrib]
    dsimp only [s]
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    dsimp only [a, u]
    by_cases h : p ∣ n
    · simp only [ite_eq_left h, ite_eq_right (not_not_intro h)]
      have hp₀ : (p : ℝ) ≠ 0 := by linarith
      have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · simp [h]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) / q := div_pos
    (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast hq)
  have hmul : (1 / 2 : ℝ) * ((Q.totient : ℝ) / Q) ≤
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) := by
    rw [hident]
    exact mul_le_mul (twin_factor_product_ge_half758 s hs) hbase (by positivity)
      ((show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (twin_factor_product_ge_half758 s hs))
  change (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ _
  apply (le_of_mul_le_mul_right _ hφpos)
  convert hmul using 1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  field_simp

/-- Canceling the gcd isolates the divisor in a product divisibility. -/
private theorem div_gcd_dvd_right758 {a b x : ℕ} (ha : 0 < a) (h : a ∣ x * b) :
    a / Nat.gcd a b ∣ x := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [mul_comm (Nat.gcd a b) (a / Nat.gcd a b), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    mul_left_comm, mul_comm (Nat.gcd a b) (b / Nat.gcd a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  exact h

/-- The first three comparisons of conductors used for Pintz page 5,
display 1.22. The reduced lcm is bounded by the product of the two reduced
levels, and each reduced level divides it. -/
private theorem pintz_reduced_lcm_bounds758 {r₁ r₂ n : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let d₁ := r₁ / Nat.gcd r₁ n
    let d₂ := r₂ / Nat.gcd r₂ n
    d₁ ∣ Q ∧ d₂ ∣ Q ∧ Q ∣ d₁ * d₂ := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  have hqpos : 0 < q := Nat.lcm_pos hr₁ hr₂
  have exact_mul {a : ℕ} : (a / Nat.gcd a n) * Nat.gcd a n = a :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd₁ : r₁ ∣ d₁ * n := by
    rw [← exact_mul (a := r₁)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hd₂ : r₂ ∣ d₂ * n := by
    rw [← exact_mul (a := r₂)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hQ : q ∣ Q * n := by
    rw [← exact_mul (a := q)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  refine ⟨div_gcd_dvd_right758 hr₁ ((Nat.dvd_lcm_left _ _).trans hQ),
    div_gcd_dvd_right758 hr₂ ((Nat.dvd_lcm_right _ _).trans hQ), ?_⟩
  apply div_gcd_dvd_right758 hqpos
  apply Nat.lcm_dvd
  · exact hd₁.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₁ * n) d₂)
  · exact hd₂.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₂ * n) d₁)

/-- The two conductor quotients in display 1.22 divide the product conductor
by the conductor of a product bound and cancellation of the common gcd. -/
private theorem pintz_conductor_quotients_dvd758 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) :
    let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
    let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    r₁ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor ∧ r₂ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor := by
  let q := Nat.lcm r₁ r₂
  have : NeZero q := ⟨(Nat.lcm_pos hr₁ hr₂).ne'⟩
  let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
  let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hc : χ.conductor = r₁ := (DirichletCharacter.conductor_changeLevel χ₁ _).trans h₁
  have hp : ψ.conductor = r₂ := (DirichletCharacter.conductor_changeLevel χ₂ _).trans h₂
  have hχ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  have hψ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) χ⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hc, hp] at hχ
  rw [mul_comm χ ψ, mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hp, hc] at hψ
  refine ⟨div_gcd_dvd_right758 hr₁ (hχ.trans (Nat.lcm_dvd_mul _ _)), ?_⟩
  rw [mul_comm ψ χ] at hψ
  rw [Nat.gcd_comm r₁ r₂]
  exact div_gcd_dvd_right758 hr₂ (hψ.trans (Nat.lcm_dvd_mul _ _))

/-- The five entries of Pintz's conductor parameter in display 1.22 are
controlled by the reduced modulus and the two conductor quotients. -/
private theorem pintz_conductor_scale758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let e₁ := r₁ / Nat.gcd r₁ r₂
    let e₂ := r₂ / Nat.gcd r₁ r₂
    let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
    let U := pintzU1129 χ₁ χ₂ n
    c ∣ Q → U ≤ (Q : ℝ) * e₁ * e₂ ∧ (Q : ℝ) ≤ U ^ 2 := by
  dsimp only
  intro hc
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
  have h₁₀ : 0 < e₁ := Nat.div_pos (Nat.gcd_le_left _ hr₁) hG
  have h₂₀ : 0 < e₂ := Nat.div_pos (Nat.gcd_le_right _ hr₂) hG
  obtain ⟨he₁, he₂⟩ := pintz_conductor_quotients_dvd758 hr₁ hr₂ χ₁ χ₂ h₁ h₂
  obtain ⟨hd₁, hd₂, hd₁₂⟩ := pintz_reduced_lcm_bounds758 (n := n) hr₁ hr₂
  have e₁Q : (e₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₁.trans hc)
  have e₂Q : (e₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₂.trans hc)
  have e₁one : (1 : ℝ) ≤ e₁ := by exact_mod_cast h₁₀
  have e₂one : (1 : ℝ) ≤ e₂ := by exact_mod_cast h₂₀
  have d₁Q : (d₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₁
  have d₂Q : (d₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₂
  have cQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
  have hM : (Q : ℝ) ≤ (d₁ : ℝ) * d₂ := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos
      (Nat.div_pos (Nat.gcd_le_left _ hr₁) (Nat.gcd_pos_of_pos_left _ hr₁))
      (Nat.div_pos (Nat.gcd_le_left _ hr₂) (Nat.gcd_pos_of_pos_left _ hr₂))) hd₁₂
  have cast_ratio {a b : ℕ} (ha : 0 < a) :
      ((a / Nat.gcd a b : ℕ) : ℝ) = (a : ℝ) / Nat.gcd a b := by
    apply (eq_div_iff (by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hU : pintzU1129 χ₁ χ₂ n =
      max ((e₁ : ℝ) ^ 2) (max ((e₂ : ℝ) ^ 2) (max (d₁ : ℝ) (max (d₂ : ℝ) (c : ℝ)))) := by
    have he₂' : (r₂ : ℝ) / (Nat.gcd r₁ r₂ : ℝ) = (e₂ : ℝ) := by
      simpa only [e₂, G, Nat.gcd_comm r₂ r₁] using (cast_ratio (b := r₁) hr₂).symm
    unfold pintzU1129
    rw [← div_pow, ← div_pow, Nat.gcd_comm n r₁, Nat.gcd_comm n r₂,
      ← cast_ratio (b := r₂) hr₁, he₂', ← cast_ratio (b := n) hr₁,
      ← cast_ratio (b := n) hr₂]
  rw [hU]
  constructor
  · have hQR : (0 : ℝ) ≤ Q := by positivity
    have h₀ : (Q : ℝ) ≤ (Q : ℝ) * e₁ * e₂ := by
      calc
        _ ≤ (Q : ℝ) * e₁ := le_mul_of_one_le_right hQR e₁one
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    refine max_le ?_ (max_le ?_ (max_le (d₁Q.trans h₀) (max_le (d₂Q.trans h₀) (cQ.trans h₀))))
    · calc
        (e₁ : ℝ) ^ 2 ≤ (Q : ℝ) * e₁ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₁Q (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    · calc
        (e₂ : ℝ) ^ 2 ≤ (Q : ℝ) * e₂ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₂Q (by positivity)
        _ = (Q : ℝ) * 1 * e₂ := by ring
        _ ≤ _ := by gcongr
  · rw [sq]
    exact hM.trans (mul_le_mul (by exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (by exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (by positivity) (by positivity))

/-- The decay comparison of Pintz page 5 display 1.21 with an explicit constant
and threshold. This supplies the sealed form of the existing cited input. -/
private theorem pintz_sing_decay758 :
    ∃ C U₁ : ℝ, 0 ≤ C ∧
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
  refine ⟨72, Real.exp 1, by norm_num, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn hU
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
  let U := pintzU1129 χ₁ χ₂ n
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hUR : 0 < U := (Real.exp_pos 1).trans_le hU
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hQφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUR
  obtain ⟨hvanish, hbound⟩ := pintz_base_term_gauss_bound758 hr₁ hr₂ χ₁ χ₂ n
  rw [pintz_sing_factor758 hr₁ hr₂, norm_mul]
  let R := ‖∑' t : ℕ, if q.Coprime t then
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ) else 0‖
  change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ * R ≤ 72 * Sing n * Real.log U ^ 2 / Real.sqrt U
  by_cases hc : c ∣ Q
  · obtain ⟨hupper, hlower⟩ := pintz_conductor_scale758 hr₁ hr₂ χ₁ χ₂ h₁ h₂ n hc
    have hcQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
    have hlogU : 1 ≤ Real.log U := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hU
    have hlogQ : Real.log Q ≤ 2 * Real.log U := by
      have h := Real.log_le_log hQR hlower
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hratiolog : (Q : ℝ) / Q.totient ≤ 6 * Real.log U := by
      have h := ratio_le_log1129 Q hQ
      linarith
    have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
    have hfactor₁ : (e₁ : ℝ) * G = r₁ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r₁ r₂)
    have hfactor₂ : (e₂ : ℝ) * G = r₂ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right r₁ r₂)
    have hfactor₃ : (G : ℝ) * q = (r₁ : ℝ) * r₂ := by exact_mod_cast Nat.gcd_mul_lcm r₁ r₂
    have hfactor₄ : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
    have hqq : (r₁ : ℝ) * r₂ * e₁ * e₂ = (q : ℝ) ^ 2 := by
      have h₀ : (q : ℝ) = (e₁ : ℝ) * e₂ * G := by
        apply mul_left_cancel₀ hfactor₄
        calc
          (G : ℝ) * q = (r₁ : ℝ) * r₂ := hfactor₃
          _ = ((e₁ : ℝ) * G) * ((e₂ : ℝ) * G) := by rw [hfactor₁, hfactor₂]
          _ = _ := by ring
      rw [← hfactor₁, ← hfactor₂, h₀]
      ring
    have harith : (r₁ : ℝ) * r₂ * c * U ≤ ((q : ℝ) * Q) ^ 2 := by
      calc
        _ ≤ (r₁ : ℝ) * r₂ * Q * (Q * e₁ * e₂) := by gcongr
        _ = ((r₁ : ℝ) * r₂ * e₁ * e₂) * Q ^ 2 := by ring
        _ = _ := by rw [hqq]; ring
    have hsize : Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
        ((q : ℝ) * Q) ≤ 1 / Real.sqrt U := by
      apply (div_le_div_iff₀ (mul_pos hqR hQR) hsU).mpr
      rw [one_mul]
      have hsq : (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c * Real.sqrt U) ^ 2 ≤
          ((q : ℝ) * Q) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hUR.le]
        exact harith
      exact le_of_sq_le_sq hsq (mul_nonneg hqR.le hQR.le)
    let L := ∏ p ∈ q.primeFactors,
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    have hlowerL : (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ L :=
      pintz_local_product_lower758 hq hev
    have hL : 0 ≤ L := (by positivity : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)).trans hlowerL
    have hterm : ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
        (72 * L * Real.log U ^ 2) / Real.sqrt U := by
      calc
        _ ≤ Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
            ((q.totient : ℝ) * (Q.totient : ℝ)) := hbound
        _ = ((1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)) *
            (2 * ((Q : ℝ) / Q.totient) ^ 2) *
            (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c / ((q : ℝ) * Q)) := by
          field_simp
        _ ≤ L * (2 * (6 * Real.log U) ^ 2) * (1 / Real.sqrt U) := by gcongr
        _ = _ := by ring
    have hfull : L * R = Sing n := pintz_pole_coprime_factor758 q n hq hn
    calc
      _ ≤ (72 * L * Real.log U ^ 2 / Real.sqrt U) * R :=
        mul_le_mul_of_nonneg_right hterm (norm_nonneg _)
      _ = _ := by rw [← hfull]; ring
  · rw [hvanish hc, norm_zero, zero_mul]
    exact div_nonneg (by positivity [Sing_nonneg131 n]) (Real.sqrt_nonneg _)

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 5 display 1.21 with display 1.22, the Corollary
to Main-Lemma-1 on page 19: |S(chi_1, chi_2, m)| <= S(m) (log_2 U)^2 / sqrt U.
The print has no constant and no threshold. Read literally it fails at the pole pair, where
U = 1 and log 1 = 0 while S(chi_0, chi_0, m) = S(m) > 0; so the leaf carries a constant C and a
threshold U_1, the usual meaning of such a bound. The symbol log_2 is not defined in the paper;
the leaf has the natural logarithm of U, which is at least the iterated logarithm and a constant
times the logarithm to base 2, so the leaf follows from either reading.
Class HARD. From display 7.5 and 7.6.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_sing_decay1129 :
    ∃ C U₁ : ℝ, 0 ≤ C ∧
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
  exact pintz_sing_decay758

/-! Reading notes for the LEAF `pintz_explicit_formula_truncated1129` below. The printed formula:
R_1(m) = sum over nu, mu in [0, K] with |gamma| <= T_0 and [r_nu, r_mu] <= P of
S(chi_nu, chi_mu, m) A(rho_nu) A(rho_mu) Gamma(rho_nu) Gamma(rho_mu) / Gamma(rho_nu + rho_mu)
m^(rho_nu + rho_mu - 1) + O(S(m) X e^(-c H)) + O(S(m) X / sqrt T_0) + O(X^(1 - eps_0 / 2)).
* R_1 is `elazMajor1762`, displays 1.7 to 1.11, with X_1 = X^(1 - eps_0); eps_0 is `ε₁`, chosen
  after H as in display 10.6, where it depends on the number of zeros.
* P lies in [P_0 X^(-eps'), P_0] for every small eps', display 10.5.
* The zeros are those of display 10.2 of height at most T_0, listed by multiplicity as on
  page 32; that is membership in `zeroBox481` and the multiplicity clause. The pole is index 0.
* The products A A agree with `elazSign1762` by `elazSign_mul1762`.
* Range: even m with 1 <= m <= X. Display 2.10 says all m <= X and display 10.27 has no further
  restriction; the window [X/4, X/2] of page 9 belongs to display 2.12 only.
* The constant of the power saving term may depend on H and T; c and B may not. -/

/-- The Gamma quotient at the pole pair: `gammaPair481 1 1 n = n`. -/
private theorem gammaPair_one_one1129 (n : ℕ) : gammaPair481 (1 : ℂ) (1 : ℂ) n = (n : ℂ) := by
  have hG2 : Complex.Gamma ((1 : ℂ) + 1) = 1 := by
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, one_mul]
  have h3 : (1 : ℂ) + 1 - 1 = 1 := by norm_num
  unfold gammaPair481
  rw [hG2, h3, Complex.Gamma_one, Complex.cpow_one]
  norm_num

/-! ### What the leaf still needs

The zero family of the leaf is existentially quantified, so the cheapest witness is the pole
alone. With `K = 0` the double sum collapses to the pole term `n * S(n)` by `pintzSgCut_pole1129`
and `gammaPair_one_one1129`, and the box clause, the multiplicity clause and the cut are then
vacuous. So the leaf below follows from the single estimate that the major arc integral of display
15.6 differs from its pole term `n * S(n)` by the printed remainder. That estimate is Pintz
displays 9.16, 10.24 and 10.27: it is sections 6, 8, 9 and 10 of the paper, and its three inputs
(Perron, a zero-free region, the zero count) are not in Mathlib. -/
private theorem pintz_truncated_of_major_arc1129
    (hmain : ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧
            P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ - (Sing n : ℂ) * (n : ℂ)‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2)) :
    ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
          ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
            z 0 = ⟨1, 1, 1⟩ ∧
            (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
            (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
              analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ -
                ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                  gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2)  := by
  classical
  obtain ⟨ε'₀, hε'₀, hL⟩ := hmain
  refine ⟨min ε'₀ (1 / 100), lt_min hε'₀ (by norm_num), fun ε' hε' hle => ?_⟩
  obtain ⟨c, B, H₀, T₀, hc, hB, hrest⟩ := hL ε' hε' (hle.trans (min_le_left _ _))
  refine ⟨c, B, H₀, T₀, hc, hB, fun H T hH hT => ?_⟩
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hrest H T hH hT
  refine ⟨ε₁, B', hε₁, hB', max X₀ 1, fun X hXge => ?_⟩
  obtain ⟨P, hP1, hP2, hb⟩ := hX X (le_trans (le_max_left _ _) hXge)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have h : 1 ≤ X := le_trans (le_max_right _ _) hXge
    exact_mod_cast h
  have hexp : (0 : ℝ) ≤ (41 : ℝ) / 100 - ε' := by
    have h : ε' ≤ 1 / 100 := hle.trans (min_le_right _ _)
    linarith
  have hP1' : (1 : ℝ) ≤ P := (Real.one_le_rpow hX1 hexp).trans hP1
  refine ⟨P, hP1, hP2, 0, fun _ => ⟨1, 1, 1⟩, rfl, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd (Fin.ext (by have h := i.isLt; omega)) hi
  · intro w
    have hempty : (univ.filter (fun i : Fin (0 + 1) => i ≠ 0 ∧
        (fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) i = w)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd (Fin.ext (by have h := i.isLt; omega)) hi.1
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · intro n hn1 hnX hev
    have hsum : (∑ i : Fin (0 + 1), ∑ j : Fin (0 + 1),
        pintzSgCut1129 P ((fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) i)
          ((fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) j) n *
          elazSign1762 i * elazSign1762 j *
          gammaPair481 (((fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) i).2.2)
            (((fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) j).2.2) n) =
        (Sing n : ℂ) * (n : ℂ) := by
      have hsign : elazSign1762 (0 : Fin (0 + 1)) = (-1 : ℂ) := by simp [elazSign1762]
      have hpole : pintzSgCut1129 P (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
          (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) n = (Sing n : ℂ) := by
        have h : ((Nat.lcm 1 1 : ℕ) : ℝ) ≤ P := by
          norm_num
          exact hP1'
        unfold pintzSgCut1129
        rw [if_pos h]
        exact pintz_sing_pole1129 n hev hn1
      rw [Fin.sum_univ_one, Fin.sum_univ_one, hsign, hpole, gammaPair_one_one1129 n]
      ring
    rw [hsum]
    exact hb n hn1 hnX hev

/-- Reduction of the truncated formula to one power-saving estimate. Since its
constants are existential, take `c = 1` and `B = 0`; the exponential and square-root remainder
channels then vanish. -/
private theorem pintz_truncated_of_power_saving1129
    (hpower : ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
    ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
          ‖elazMajor1762 X n P ε₁ - (Sing n : ℂ) * (n : ℂ)‖ ≤
            B' * (X : ℝ) ^ (1 - ε₁ / 2)) :
        ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
          ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
            z 0 = ⟨1, 1, 1⟩ ∧
            (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
            (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
              analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ -
                ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                  gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2) := by
  obtain ⟨ε'₀, hε'₀, hL⟩ := hpower
  apply pintz_truncated_of_major_arc1129
  refine ⟨ε'₀, hε'₀, ?_⟩
  intro ε' hε' hle
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hL ε' hε' hle
  refine ⟨1, 0, 0, 0, by norm_num, by norm_num, ?_⟩
  intro H T hH hT
  refine ⟨ε₁, B', hε₁, hB', X₀, ?_⟩
  intro X hXge
  obtain ⟨P, hP1, hP2, hb⟩ := hX X hXge
  refine ⟨P, hP1, hP2, ?_⟩
  intro n hn1 hnX hev
  simpa using hb n hn1 hnX hev

/-- LEAF: Pintz, arXiv 1804.05561 version 1, page 9, Pintz's Theorem-1, display 2.10, in the
truncated form that the proof ends with: page 32 display 9.16, page 36 display 10.24 and page 37
display 10.27, with the choice of P of page 33 displays 10.5 and 10.6, at P_0 = X^(41/100), for
even m with 1 <= m <= X. Reading notes are in the comment block above.
Class HARD. This is sections 6, 8, 9 and 10 of the paper.
WAITING COPY: Pintz, arXiv 1804.05561 v1, read from arXiv, not yet in papers. -/
theorem pintz_explicit_formula_truncated1129 :
    ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
          ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
            z 0 = ⟨1, 1, 1⟩ ∧
            (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
            (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
              analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ -
                ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                  gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2) := by
  apply pintz_truncated_of_power_saving1129
  sorry

/-! ### Elementary steps of the assembly, proved -/

/-- eps^(-3) as a cube. -/
theorem pintz_zpow_neg_three1129 (ε : ℝ) : ε ^ (-3 : ℤ) = (ε⁻¹) ^ 3 := by
  rw [zpow_neg, inv_pow]
  norm_cast

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.21, the size of the factor: for U large
and U >= eps^(-3), C (log U)^2 / sqrt U <= eps. This is how display 15.21 of the survey, the
bound eps unless the conductor is below eps^(-3), follows from display 1.21. -/
theorem pintz_log_decay1129 (C : ℝ) (hC : 0 ≤ C) :
    ∃ U₂ : ℝ, 1 ≤ U₂ ∧ ∀ U : ℝ, U₂ ≤ U → ∀ ε : ℝ, 0 < ε → ε ^ (-3 : ℤ) ≤ U →
      C * Real.log U ^ 2 / Real.sqrt U ≤ ε := by
  have hc : (0 : ℝ) < 1 / (C + 1) := by positivity
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound hc
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp h
  refine ⟨max b 1, le_max_right _ _, fun U hU ε hε hεU => ?_⟩
  have hU1 : (1 : ℝ) ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hbU := hb U (le_trans (le_max_left _ _) hU)
  set t : ℝ := U ^ ((1 : ℝ) / 6) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hU0 _
  have ht6 : t ^ 6 = U := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    norm_num
  have ht12 : (U ^ ((1 : ℝ) / 12)) ^ 2 = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    norm_num
  have hsqrt : Real.sqrt U = t ^ 3 := by
    rw [← ht6, show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog : Real.log U ^ 2 ≤ (1 / (C + 1)) ^ 2 * t := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hU0 _)] at hbU
    calc Real.log U ^ 2 = |Real.log U| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (C + 1) * U ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbU 2
      _ = (1 / (C + 1)) ^ 2 * t := by rw [mul_pow, ht12]
  have hCt : C * Real.log U ^ 2 ≤ t := by
    have h2 : C * (1 / (C + 1)) ^ 2 ≤ 1 := by
      have h3 : C * (1 / (C + 1)) ^ 2 = C / (C + 1) ^ 2 := by
        field_simp
      rw [h3, div_le_one (by positivity)]
      nlinarith
    calc C * Real.log U ^ 2 ≤ C * ((1 / (C + 1)) ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hlog hC
      _ = (C * (1 / (C + 1)) ^ 2) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2 ht0.le
      _ = t := one_mul t
  have hεt : 1 ≤ ε * t ^ 2 := by
    have h3 : (ε⁻¹) ^ 3 ≤ (t ^ 2) ^ 3 := by
      rw [← pintz_zpow_neg_three1129, show (t ^ 2) ^ 3 = t ^ 6 by ring, ht6]
      exact hεU
    have h4 : ε⁻¹ ≤ t ^ 2 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h5 := mul_le_mul_of_nonneg_left h4 hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h5
  rw [hsqrt, div_le_iff₀ (by positivity)]
  calc C * Real.log U ^ 2 ≤ t := hCt
    _ = 1 * t := (one_mul t).symm
    _ ≤ (ε * t ^ 2) * t := mul_le_mul_of_nonneg_right hεt ht0.le
    _ = ε * t ^ 3 := by ring

/-- Pintz, arXiv 1804.05561 version 1, page 5, display 1.22, third and fourth entries: if
r / (m, r) is below V then r divides V! m. This turns a small U into the divisibility of the
exception clause, display 15.21 of the survey. -/
theorem pintz_ratio_dvd1129 {r n : ℕ} (hr : 1 ≤ r) {V : ℝ}
    (h : (r : ℝ) / (Nat.gcd n r : ℝ) < V) : r ∣ (⌈V⌉₊).factorial * n := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right n r
  have hgpos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, mul_zero] at hd
      omega
    · exact h0
  have hrd : (r : ℝ) / (Nat.gcd n r : ℝ) = d := by
    have hg0 : ((Nat.gcd n r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hcast : (r : ℝ) = (Nat.gcd n r : ℝ) * d := by exact_mod_cast hd
    rw [div_eq_iff hg0, mul_comm]
    exact hcast
  have hdle : d ≤ ⌈V⌉₊ := by
    have h1 : (d : ℝ) ≤ (⌈V⌉₊ : ℝ) := by
      rw [← hrd]
      exact le_trans h.le (Nat.le_ceil V)
    exact_mod_cast h1
  have h1 : d ∣ (⌈V⌉₊).factorial := Nat.dvd_factorial hdpos hdle
  have h2 : Nat.gcd n r ∣ n := Nat.gcd_dvd_left n r
  have h3 : r = d * Nat.gcd n r := by rw [mul_comm]; exact hd
  exact (dvd_of_eq h3).trans (mul_dvd_mul h1 h2)

/-- Display 1.22: the third entry is at most U. -/
theorem pintzU_ge_left1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (r₁ : ℝ) / (Nat.gcd m r₁ : ℝ) ≤ pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Display 1.22: the fourth entry is at most U. -/
theorem pintzU_ge_right1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (r₂ : ℝ) / (Nat.gcd m r₂ : ℝ) ≤ pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Display 1.22: the conductor of chi_1 chi_2 is at most U. -/
theorem pintzU_ge_cond1129 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (m : ℕ) :
    (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor : ℕ) : ℝ) ≤
      pintzU1129 χ₁ χ₂ m :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Display 1.20 for the cut coefficient of display 10.27. -/
theorem pintzSgCut_bound1129 (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (h₁ : 1 ≤ w₁.1 ∧ w₁.2.1.IsPrimitive) (h₂ : 1 ≤ w₂.1 ∧ w₂.2.1.IsPrimitive)
    (n : ℕ) (hev : Even n) (hn : 1 ≤ n) : ‖pintzSgCut1129 P w₁ w₂ n‖ ≤ Sing n := by
  unfold pintzSgCut1129
  split_ifs
  · exact pintz_sing_bound1129 _ _ _ _ h₁.1 h₂.1 h₁.2 h₂.2 n hev hn
  · rw [norm_zero]
    exact Sing_nonneg131 n

/-- The pole pair of display 10.27: [1, 1] = 1 <= P, and the coefficient is S(m). -/
theorem pintzSgCut_pole1129 (P : ℝ) (hP : 1 ≤ P) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSgCut1129 P ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ n = (Sing n : ℂ) := by
  unfold pintzSgCut1129
  have h1 : ((Nat.lcm 1 1 : ℕ) : ℝ) ≤ P := by
    norm_num
    exact hP
  exact (if_pos h1).trans (pintz_sing_pole1129 n hev hn)

/-- Pintz, arXiv 1804.05561 version 1, displays 1.21 and 1.22 in the shape of the survey display
15.21: with C and U_1 from display 1.21 and V = max(U_1, U_2, eps^(-3)), the cut coefficient is
at most eps S(m) unless r_1 | V! m, r_2 | V! m and the conductor of chi_1 chi_2 is below V. -/
theorem pintzSgCut_small1129 {C U₁ U₂ : ℝ}
    (hdec : ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n))
    (hdecay : ∀ U : ℝ, U₂ ≤ U → ∀ ε : ℝ, 0 < ε → ε ^ (-3 : ℤ) ≤ U →
      C * Real.log U ^ 2 / Real.sqrt U ≤ ε)
    (P : ℝ) (w₁ w₂ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (h₁ : 1 ≤ w₁.1 ∧ w₁.2.1.IsPrimitive) (h₂ : 1 ≤ w₂.1 ∧ w₂.2.1.IsPrimitive)
    (n : ℕ) (hev : Even n) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ))
    (hnot : ¬ (w₁.1 ∣ (⌈ε ^ (-3 : ℤ)⌉₊).factorial * n ∧ w₂.1 ∣ (⌈ε ^ (-3 : ℤ)⌉₊).factorial * n ∧
      (((DirichletCharacter.changeLevel (Nat.dvd_lcm_left w₁.1 w₂.1) w₁.2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right w₁.1 w₂.1) w₂.2.1).conductor : ℕ) : ℝ)
        < ε ^ (-3 : ℤ))) :
    ‖pintzSgCut1129 P w₁ w₂ n‖ ≤ ε * Sing n := by
  have hS0 := Sing_nonneg131 n
  unfold pintzSgCut1129
  split_ifs with hl
  · have hUge : ε ^ (-3 : ℤ) ≤ pintzU1129 w₁.2.1 w₂.2.1 n := by
      by_contra hlt
      rw [not_le] at hlt
      exact hnot ⟨pintz_ratio_dvd1129 h₁.1 (lt_of_le_of_lt (pintzU_ge_left1129 _ _ n) hlt),
        pintz_ratio_dvd1129 h₂.1 (lt_of_le_of_lt (pintzU_ge_right1129 _ _ n) hlt),
        lt_of_le_of_lt (pintzU_ge_cond1129 _ _ n) hlt⟩
    have h3 := hdec _ _ w₁.2.1 w₂.2.1 h₁.1 h₂.1 h₁.2 h₂.2 n hev hn
      (le_trans (le_max_left _ _) (hεU.trans hUge))
    have h4 := hdecay _ (le_trans (le_max_right _ _) (hεU.trans hUge)) ε hε hUge
    calc ‖pintzSing1129 w₁.2.1 w₂.2.1 n‖
        ≤ C * Sing n * Real.log (pintzU1129 w₁.2.1 w₂.2.1 n) ^ 2 /
            Real.sqrt (pintzU1129 w₁.2.1 w₂.2.1 n) := h3
      _ = Sing n * (C * Real.log (pintzU1129 w₁.2.1 w₂.2.1 n) ^ 2 /
            Real.sqrt (pintzU1129 w₁.2.1 w₂.2.1 n)) := by ring
      _ ≤ Sing n * ε := mul_le_mul_of_nonneg_left h4 hS0
      _ = ε * Sing n := mul_comm _ _
  · rw [norm_zero]
    positivity

/-- Absorption of the power saving term of displays 2.10 and 10.27: once
B' e^(c H) <= X^(eps_0 / 2), the term B' X^(1 - eps_0 / 2) is at most X e^(-c H). -/
theorem pintz_power_absorb1129 {X B' c H ε₁ : ℝ} (hX : 0 < X)
    (hb : B' * Real.exp (c * H) ≤ X ^ (ε₁ / 2)) :
    B' * X ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) := by
  have hxe : 0 < X ^ (ε₁ / 2) := Real.rpow_pos_of_pos hX _
  have hexp := Real.exp_pos (c * H)
  have h1 : B' ≤ (Real.exp (c * H))⁻¹ * X ^ (ε₁ / 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hexp]
    exact hb
  rw [Real.rpow_sub hX, Real.rpow_one, show -c * H = -(c * H) by ring, Real.exp_neg,
    mul_div_assoc', div_le_iff₀ hxe]
  nlinarith [mul_le_mul_of_nonneg_left h1 hX.le]

/-! ### Checks on the definitions and on the literal reading of display 1.21 -/

/-- Check of display 2.1 at modulus 1: c_chi(m) = 1 for the character mod 1. -/
theorem pintzCsum_level_one1129 (χ : DirichletCharacter ℂ 1) (m : ℤ) :
    pintzCsum1129 χ m = 1 := by
  unfold pintzCsum1129 phase131
  have h1 : χ ((1 : ℕ) : ZMod 1) = 1 := by
    rw [Subsingleton.elim ((1 : ℕ) : ZMod 1) 1, map_one]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) : ℝ)) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [Finset.Icc_self, Finset.sum_singleton, h1, h2, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Check of display 2.2 at the pole pair: the term q = 1 of the series S(chi_0, chi_0, m) is 1,
the leading term of the classical singular series. -/
theorem pintzCterm_pole_one1129 (m : ℤ) :
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 m = 1 := by
  unfold pintzCterm1129
  rw [dif_pos ⟨dvd_refl 1, dvd_refl 1⟩]
  simp [pintzCsum_level_one1129]

/-- Display 1.22 at the pole pair: U(chi_0, chi_0, m) = 1. -/
theorem pintzU_pole1129 (n : ℕ) :
    pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = 1 := by
  unfold pintzU1129
  have hc : ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left 1 1) (1 : DirichletCharacter ℂ 1) *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right 1 1)
        (1 : DirichletCharacter ℂ 1)).conductor : ℕ) = 1 :=
    Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
  rw [hc]
  simp

/-- QUESTION check for display 1.21 read literally, with no constant and no threshold. At the
pole pair U = 1 by display 1.22, and any reading f of log_2 with f(1) = 0, such as the logarithm
to base 2, or Lean's iterated logarithm, makes the right side 0, while the left side is
S(m) >= 1 by the Remark of page 19. So display 1.21 needs a threshold on U; the leaf
`pintz_sing_decay1129` carries one. The pole value is a hypothesis here, so this check uses no
leaf. -/
theorem pintz_121_literal_fails_at_pole1129 (n : ℕ) (hev : Even n) (hn : 1 ≤ n)
    (hpole : pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n =
      (Sing n : ℂ)) (f : ℝ → ℝ) (hf : f 1 = 0) :
    ¬ (‖pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n‖ ≤
      Sing n / Real.sqrt (pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n) *
        f (pintzU1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n) ^ 2) := by
  intro h
  have h1 : 1 ≤ Sing n := audit2_sing_ge_one1129 hev (by omega)
  rw [pintzU_pole1129, hf, hpole, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h
  norm_num at h
  linarith

/-! ### The assembly -/

/-- SPLIT of `ElazTheorem10Relative1129` along Pintz, arXiv 1804.05561 version 1: from the
truncated explicit formula, displays 2.10 and 10.27, and the three facts on the generalized
singular series, the pole value, display 1.20 and display 1.21 with 1.22.
Constants: c and H_0, T_0 from the formula, B + 1, eps_0 = 1 / max(U_1, U_2),
C(eps) = ceil(eps^(-3))!. P_0 = X^(41/100) and eps' = min(eps'_0, 1/100) put P inside
`AdmissibleP131`. The witness Sg is the cut coefficient `pintzSgCut1129`; the conductor witness
is the conductor of chi_i chi_j. The power saving term is absorbed by the choice of X_0 after H.
CONDITIONAL ON the four LEAFs of this file. -/
theorem elazTheorem10Relative_split1129 : ElazTheorem10Relative1129 := by
  classical
  obtain ⟨ε'₀, hε'₀, hL⟩ := pintz_explicit_formula_truncated1129
  obtain ⟨c, B, H₀, T₀, hc, hB, hmain⟩ :=
    hL (min ε'₀ (1 / 100)) (by positivity) (min_le_left _ _)
  obtain ⟨C, U₁, hC, hdec⟩ := pintz_sing_decay1129
  obtain ⟨U₂, hU₂, hdecay⟩ := pintz_log_decay1129 C hC
  have hU₃1 : 1 ≤ max U₁ U₂ := le_trans hU₂ (le_max_right _ _)
  have hU₃0 : 0 < max U₁ U₂ := by linarith
  refine ⟨c, 1 / max U₁ U₂, B + 1, H₀, T₀, hc, by positivity, by linarith,
    fun ε => (⌈ε ^ (-3 : ℤ)⌉₊).factorial, fun ε => Nat.factorial_pos _, ?_⟩
  intro H T hH hT
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hmain H T hH hT
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε₁ / 2)).eventually_ge_atTop
      (B' * Real.exp (c * H)))
  refine ⟨ε₁, hε₁, max X₀ (max ⌈b⌉₊ 1), fun X hXge => ?_⟩
  have hX0 : X₀ ≤ X := by omega
  have hXb : b ≤ X := Nat.ceil_le.mp (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  obtain ⟨P, hP1, hP2, K, z, hz0, hbox, hmult, hrem⟩ := hX X hX0
  have hPadm : AdmissibleP131 X P := by
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_) hP1, hP2⟩
    have h1 : min ε'₀ (1 / 100 : ℝ) ≤ 1 / 100 := min_le_right _ _
    linarith
  have hP1' : (1 : ℝ) ≤ P :=
    le_trans (Real.one_le_rpow hX1 (by norm_num)) hPadm.1
  have hprim : ∀ i, 1 ≤ (z i).1 ∧ (z i).2.1.IsPrimitive := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hz0]
      exact ⟨le_rfl, DirichletCharacter.isPrimitive_one_level_one⟩
    · have h1 := hbox i hi
      exact ⟨h1.1, h1.2.2.1⟩
  refine ⟨P, hPadm, K, z, fun i j n => pintzSgCut1129 P (z i) (z j) n,
    fun i j => (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (z i).1 (z j).1) (z i).2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right (z i).1 (z j).1) (z j).2.1).conductor,
    by rw [hz0], by rw [hz0], hbox, hmult, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    show pintzSgCut1129 P (z 0) (z 0) n = (Sing n : ℂ)
    rw [hz0]
    exact pintzSgCut_pole1129 P hP1' n hev hn1
  · intro i j n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    exact pintzSgCut_bound1129 P (z i) (z j) (hprim i) (hprim j) n hev hn1
  · intro ε hε hεε₀ i j n hn hnot
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ) := by
      have h1 : max U₁ U₂ < ε⁻¹ := by
        rw [one_div] at hεε₀
        exact (lt_inv_comm₀ hε hU₃0).mp hεε₀
      have h2 : (1 : ℝ) ≤ ε⁻¹ := by linarith
      rw [pintz_zpow_neg_three1129]
      exact le_trans h1.le (le_self_pow₀ h2 (by norm_num))
    exact pintzSgCut_small1129 hdec hdecay P (z i) (z j) (hprim i) (hprim j) n hev hn1 ε hε
      hεU hnot
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have h := hrem n hn1 hnX hev
    have hE1 : 0 ≤ (X : ℝ) / Real.sqrt T := by positivity
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) := by positivity
    have hpow : B' * (X : ℝ) ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) :=
      pintz_power_absorb1129 hXpos (hb X hXb)
    have hSE : 1 * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) ≤
        Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
      mul_le_mul_of_nonneg_right hS1 (by linarith)
    calc ‖elazMajor1762 X n P ε₁ -
          ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
            gammaPair481 (z i).2.2 (z j).2.2 n‖
        ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            B' * (X : ℝ) ^ (1 - ε₁ / 2) := h
      _ ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by linarith
      _ = (B + 1) * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_log_decay1129
#print axioms LeanLab.LPZ2007.pintz_ratio_dvd1129
#print axioms LeanLab.LPZ2007.pintzSgCut_bound1129
#print axioms LeanLab.LPZ2007.pintzSgCut_pole1129
#print axioms LeanLab.LPZ2007.pintzSgCut_small1129
#print axioms LeanLab.LPZ2007.pintz_power_absorb1129
#print axioms LeanLab.LPZ2007.pintzCsum_level_one1129
#print axioms LeanLab.LPZ2007.pintzCterm_pole_one1129
#print axioms LeanLab.LPZ2007.pintzU_pole1129
#print axioms LeanLab.LPZ2007.pintz_121_literal_fails_at_pole1129
#print axioms LeanLab.LPZ2007.elazTheorem10Relative_split1129
#print axioms LeanLab.LPZ2007.pintz_sing_bound1129
#print axioms LeanLab.LPZ2007.pintz_sing_decay1129
