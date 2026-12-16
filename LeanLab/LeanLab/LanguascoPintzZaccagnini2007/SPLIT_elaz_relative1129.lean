import LeanLab.LanguascoPintzZaccagnini2007.ElazRelative1129
import LeanLab.LanguascoPintzZaccagnini2007.PintzSharp758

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
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n := by
  exact pintz_sing_bound758 r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn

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
  refine ⟨1, Real.exp 4, zero_le_one, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn hU
  have hbound := pintz_sing_bound1129 r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn
  have hS : 0 ≤ Sing n := Sing_nonneg131 n
  have hUpos : 0 < pintzU1129 χ₁ χ₂ n :=
    lt_of_lt_of_le (Real.exp_pos 4) hU
  have hfactor : Sing n ≤
      Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
        Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
    sorry
  simpa only [one_mul] using hbound.trans hfactor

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
