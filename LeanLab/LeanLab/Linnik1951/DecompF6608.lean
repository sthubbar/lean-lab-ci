/-
Decomposition of `fejer_arc_majorant1129` from
`LeanLab.Linnik1951.SPLIT_principal_arc_mass491`.

The argument has three steps. First the principal character prime series is represented
by real nonnegative coefficients. Second the finite Fejer majorant controls every finite
truncation. Third dominated convergence passes from finite truncations to the arc
integral.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Base280b
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

/-- The damped prime series of damped_prime_sum1129 is summable for N at least 1. -/
theorem summable_damped_prime1129 (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h := (Real.summable_exp_nat_mul_iff (a := -2 / (N : ℝ))).2
    (div_neg_of_neg_of_pos (by norm_num) hNr)
  have h2 := h.comp_injective Nat.Primes.coe_nat_injective
  refine h2.congr (fun p => ?_)
  show Real.exp _ = Real.exp _
  congr 1
  ring

/-- The series of exp(-p/N) over the primes is summable for N at least 1. This dominates
the prime series of P0093 page 159 before equation 5.1. -/
theorem summable_damped_prime_half1129 (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h := (Real.summable_exp_nat_mul_iff (a := -1 / (N : ℝ))).2
    (div_neg_of_neg_of_pos (by norm_num) hNr)
  have h2 := h.comp_injective Nat.Primes.coe_nat_injective
  refine h2.congr (fun p => ?_)
  show Real.exp _ = Real.exp _
  congr 1
  ring

/-- The coefficient of the principal character prime series of P0093 page 159 is a real
number between 0 and exp(-p/N): the principal character takes the values 0 and 1. -/
theorem principal_coeff1129 (q N : ℕ) (p : Nat.Primes) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ Real.exp (-((p : ℕ) : ℝ) / N) ∧
      (1 : DirichletCharacter ℂ q) (p : ℕ) * (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) = (c : ℂ) := by
  by_cases h : IsUnit (((p : ℕ) : ZMod q))
  · refine ⟨Real.exp (-((p : ℕ) : ℝ) / N), (Real.exp_pos _).le, le_rfl, ?_⟩
    rw [MulChar.one_apply h, one_mul]
  · refine ⟨0, le_rfl, (Real.exp_pos _).le, ?_⟩
    rw [MulChar.map_nonunit _ h, zero_mul, Complex.ofReal_zero]

/-- The weighted prime pair count on the right of fejer_arc_majorant1129 is summable. -/
theorem summable_pair_weight1129 (N : ℕ) (hN : 1 ≤ N) (H : ℕ) :
    Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (fun p => ?_) ((summable_damped_prime1129 N hN).mul_right ((H : ℝ) + 1))
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 := Finset.card_filter_le (Finset.Icc (p : ℕ) ((p : ℕ) + H)) Nat.Prime
  rw [Nat.card_Icc] at h1
  have h2 : ((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card ≤ H + 1 := by omega
  exact_mod_cast h2

/-- The finite form of the Fejer majorant, Gallagher 1970 Lemma 1 with the window
1 / (2T): for a finite set s of primes and real coefficients c_p between 0 and exp(-p/N),
the mean square over the arc of radius T is at most pi^2 T times the weighted prime pair
count. -/
theorem fejer_finite1129 (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 < T) (H : ℕ)
    (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hc1 : ∀ p, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N)) (s : Finset Nat.Primes) :
    (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHT : 1 ≤ (H : ℝ) * T := (div_le_iff₀ hT).1 hH
  -- the weights
  obtain ⟨w, hw⟩ : ∃ w : Nat.Primes → ℝ,
      w = fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) := ⟨_, rfl⟩
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : Nat.Primes → ℕ,
      cnt = fun p : Nat.Primes => ((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card := ⟨_, rfl⟩
  have hw0 : ∀ p, 0 ≤ w p := fun p => by rw [hw]; exact (Real.exp_pos _).le
  have hsum : Summable (fun p : Nat.Primes => w p * (cnt p : ℝ)) := by
    rw [hw, hcnt]; exact summable_pair_weight1129 N hN H
  have hcc : ∀ a b : Nat.Primes, (a : ℕ) ≤ (b : ℕ) → c a * c b ≤ w a := by
    intro a b hab
    have hab' : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
    have hE : Real.exp (-((b : ℕ) : ℝ) / N) ≤ Real.exp (-((a : ℕ) : ℝ) / N) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg hab') hNr.le)
    have h1 : c a * c b ≤ Real.exp (-((a : ℕ) : ℝ) / N) * Real.exp (-((a : ℕ) : ℝ) / N) :=
      mul_le_mul (hc1 a) ((hc1 b).trans hE) (hc0 b) (Real.exp_pos _).le
    have h2 : Real.exp (-((a : ℕ) : ℝ) / N) * Real.exp (-((a : ℕ) : ℝ) / N) = w a := by
      rw [hw, ← Real.exp_add]
      show Real.exp _ = Real.exp _
      congr 1
      ring
    linarith
  obtain ⟨g, hg⟩ : ∃ g : Nat.Primes → Nat.Primes → ℝ,
      g = fun (i j : Nat.Primes) => if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + H then w i else 0 := ⟨_, rfl⟩
  have hg0 : ∀ i j, 0 ≤ g i j := by
    intro i j; rw [hg]; show 0 ≤ ite _ _ _; split_ifs
    · exact hw0 i
    · exact le_rfl
  have htri0 : ∀ x : ℝ, 0 ≤ LeanLab.Linnik.U1394Fejer.tri x := fun x => le_max_left _ _
  have htri1 : ∀ x : ℝ, LeanLab.Linnik.U1394Fejer.tri x ≤ 1 := fun x =>
    max_le zero_le_one (by linarith [abs_nonneg x])
  have hterm : ∀ i j : Nat.Primes,
      c i * c j * LeanLab.Linnik.U1394Fejer.tri
        ((-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T))) ≤ g i j + g j i := by
    intro i j
    by_cases hx : 1 ≤ |(-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T))|
    · rw [LeanLab.Linnik.U1394Fejer.tri_eq_zero hx, mul_zero]
      exact add_nonneg (hg0 i j) (hg0 j i)
    · rw [not_le] at hx
      have hxe : (-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T)) =
          (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (2 * T) := by
        rw [div_div_eq_mul_div, div_one]; ring
      rw [hxe, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * T)] at hx
      have hd : |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ≤ (H : ℝ) := by
        have h1 : |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| * 2 * T < (H : ℝ) * T := by linarith
        have h2 := lt_of_mul_lt_mul_right h1 hT.le
        linarith [abs_nonneg (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))]
      have hprod : c i * c j * LeanLab.Linnik.U1394Fejer.tri
          ((-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T))) ≤ c i * c j := by
        have := mul_le_mul_of_nonneg_left (htri1 ((-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T))))
          (mul_nonneg (hc0 i) (hc0 j))
        linarith
      rcases le_total (i : ℕ) (j : ℕ) with hij | hji
      · have hjH : (j : ℕ) ≤ (i : ℕ) + H := by
          have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) + (H : ℝ) := by
            linarith [le_abs_self (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))]
          exact_mod_cast this
        have hgi : g i j = w i := by rw [hg]; exact if_pos ⟨hij, hjH⟩
        linarith [hcc i j hij, hg0 j i]
      · have hiH : (i : ℕ) ≤ (j : ℕ) + H := by
          have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) + (H : ℝ) := by
            linarith [neg_abs_le (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))]
          exact_mod_cast this
        have hgj : g j i = w j := by rw [hg]; exact if_pos ⟨hji, hiH⟩
        have := hcc j i hji
        rw [mul_comm] at this
        linarith [hg0 i j]
  have hrow : ∀ i : Nat.Primes, ∑ j ∈ s, g i j ≤ w i * (cnt i : ℝ) := by
    intro i
    have h1 : ∑ j ∈ s, g i j =
        ∑ j ∈ s.filter (fun j : Nat.Primes => (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + H),
          w i := by
      rw [hg, Finset.sum_filter]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 i)
    have h2 : (s.filter (fun j : Nat.Primes =>
        (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + H)).card ≤ cnt i := by
      rw [hcnt]
      refine Finset.card_le_card_of_injOn (fun j : Nat.Primes => (j : ℕ)) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        show (j : ℕ) ∈ _
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hj.2, j.prop⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
    exact_mod_cast h2
  have hQ : (∑ i ∈ s, ∑ j ∈ s, c i * c j * LeanLab.Linnik.U1394Fejer.tri
      ((-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T)))) ≤
      2 * ∑' p : Nat.Primes, w p * (cnt p : ℝ) := by
    calc (∑ i ∈ s, ∑ j ∈ s, c i * c j * LeanLab.Linnik.U1394Fejer.tri
          ((-((i : ℕ) : ℝ) - -((j : ℕ) : ℝ)) / (1 / (2 * T))))
        ≤ ∑ i ∈ s, ∑ j ∈ s, (g i j + g j i) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = ∑ i ∈ s, ∑ j ∈ s, g i j + ∑ i ∈ s, ∑ j ∈ s, g i j := by
          simp only [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ s, w i * (cnt i : ℝ) + ∑ i ∈ s, w i * (cnt i : ℝ) :=
          add_le_add (Finset.sum_le_sum fun i _ => hrow i) (Finset.sum_le_sum fun i _ => hrow i)
      _ ≤ ∑' p : Nat.Primes, w p * (cnt p : ℝ) + ∑' p : Nat.Primes, w p * (cnt p : ℝ) := by
          have h := hsum.sum_le_tsum s (fun i _ => mul_nonneg (hw0 i) (Nat.cast_nonneg _))
          exact add_le_add h h
      _ = 2 * ∑' p : Nat.Primes, w p * (cnt p : ℝ) := by ring
  have hδT : 1 / (2 * T) * T ≤ 1 / 2 := by
    have : 1 / (2 * T) * T = 1 / 2 := by field_simp
    exact this.le
  have hG := LeanLab.BHP1997.Gallagher605.gallagher_frequency_smoothing s
    (fun p : Nat.Primes => (c p : ℂ)) (fun p : Nat.Primes => -((p : ℕ) : ℝ))
    (δ := 1 / (2 * T)) (T := T) (by positivity) hT.le hδT
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re] at hG
  refine hG.trans ?_
  refine (mul_le_mul_of_nonneg_left hQ (by positivity)).trans (le_of_eq ?_)
  rw [hw, hcnt]
  field_simp
  ring

/-- LEAF: The coefficient representation step. The principal character prime series is
the sum of the damped exponential series with nonnegative real coefficients, and each
coefficient is at most the damping factor. -/
theorem leaf_character_expansion6608 (q N : ℕ) :
    ∃ c : Nat.Primes → ℝ,
      (∀ p : Nat.Primes, 0 ≤ c p) ∧
      (∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N)) ∧
      (∀ z : ℝ,
        characterPrime280 (1 : DirichletCharacter ℂ q) N z =
          ∑' p : Nat.Primes,
            (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff1129 q N p
  refine ⟨c, hc0, hc1, ?_⟩
  intro z
  unfold characterPrime280
  refine tsum_congr (fun p => ?_)
  have hA : ((-(2 * Real.pi * z * ((p : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi * (-((p : ℕ) : ℝ) * z) : ℝ) : ℂ) := by
    rw [mul_comm]
    congr 2
    ring
  rw [hc p, hA]
  rfl

/-- LEAF: The finite majorant step. For every finite set of primes, the arc mean square
of the corresponding finite exponential sum is at most the Fejer pair-count bound with
the constant pi squared. -/
theorem leaf_finite_fejer6608 (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 < T) (H : ℕ)
    (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ)
    (hc0 : ∀ p : Nat.Primes, 0 ≤ c p)
    (hc1 : ∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (s : Finset Nat.Primes) :
    (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  exact fejer_finite1129 N hN T hT H hH c hc0 hc1 s

/-- LEAF: The limit step. Dominated convergence passes the finite Fejer estimate to the
full principal character prime series on the arc. -/
theorem leaf_arc_limit6608 (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (T : ℝ) (hT : 0 < T)
    (H : ℕ) (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ)
    (hc0 : ∀ p : Nat.Primes, 0 ≤ c p)
    (hc1 : ∀ p : Nat.Primes, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (hchar : ∀ z : ℝ,
      characterPrime280 (1 : DirichletCharacter ℂ q) N z =
        ∑' p : Nat.Primes,
          (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z))
    (hfinite : ∀ s : Finset Nat.Primes,
      (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
          LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
        Real.pi ^ 2 * T * ∑' p : Nat.Primes,
          Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
            (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) :
    (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- 1. Summability of exp(-p/N) over the primes
  have hE : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := by
    have h := (Real.summable_exp_nat_mul_iff (a := -1 / (N : ℝ))).2
      (div_neg_of_neg_of_pos (by norm_num) hNr)
    have h2 := h.comp_injective Nat.Primes.coe_nat_injective
    refine h2.congr (fun p => ?_)
    show Real.exp _ = Real.exp _
    congr 1
    ring
  -- 2. Termwise norm bound: ‖c p * e(...)‖ ≤ exp(-p/N)
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hc0 p)]
    exact hc1 p
  -- 3. The complex series is summable at each z (norm-bounded by hE)
  have hsF : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
    intro z
    have h : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := hE
    refine Summable.of_norm_bounded h (fun p => hnorm p z)
  -- 4. Bound on finite partial sums by the tsum
  have hbound : ∀ (s : Finset Nat.Primes) (z : ℝ),
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro s z
    have h1 : ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) := by
      calc
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤ ∑ p ∈ s,
            ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ := by
          apply norm_sum_le
        _ ≤ ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) := by
          apply Finset.sum_le_sum
          intro p hp
          exact hnorm p z
    have h2 : ∑ p ∈ s, Real.exp (-((p : ℕ) : ℝ) / N) ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
      have h3 : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := hE
      exact h3.sum_le_tsum s (fun p _ => by positivity)
    linarith
  -- 5. Continuity of the norm squared of each finite sum
  have hcont : ∀ s : Finset Nat.Primes, Continuous (fun z : ℝ =>
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) := by
    intro s
    have h : Continuous (fun z : ℝ =>
        ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
      unfold LeanLab.PNTPort.LargeSieve.e; fun_prop
    exact h.norm.pow 2
  -- 6. Dominated convergence: the integrals of the finite sums tend to the integral of the limit
  have hlim : Tendsto (fun (s : Finset Nat.Primes) => ∫ z in -T..T,
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) atTop
      (𝓝 (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2)) := by
    have h₁ := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter (Finset Nat.Primes)))
      (F := fun (s : Finset Nat.Primes) (z : ℝ) =>
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2)
      (f := fun z : ℝ => ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2)
      (a := -T) (b := T) (μ := volume)
      (fun _ => (∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N)) ^ 2)
      (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun z _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound s z) 2)
      intervalIntegrable_const
      (Eventually.of_forall fun z _ => by
        have h : Tendsto (fun s : Finset Nat.Primes =>
            ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) atTop
            (𝓝 (characterPrime280 (1 : DirichletCharacter ℂ q) N z)) := by
          rw [hchar z]
          exact (hsF z).hasSum
        exact (h.norm).pow 2)
    exact h₁
  -- 7. Since every finite-sum integral is bounded by hfinite, the limit integral is too
  have hmain : (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
    have h₁ : ∀ (s : Finset Nat.Primes), (∫ z in -T..T,
        ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
        Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
          (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
      intro s
      exact hfinite s
    exact le_of_tendsto' hlim h₁
  exact hmain

/-- Assembly of the exact Fejer arc majorant statement from the coefficient, finite
majorant, and limit steps. -/
theorem fejer_arc_majorant1129_F6608 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 < T → ∀ H : ℕ, 1 / T ≤ (H : ℝ) → (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ C0 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro N hN q hq T hT H hH
  obtain ⟨c, hc0, hc1, hchar⟩ := leaf_character_expansion6608 q N
  apply leaf_arc_limit6608 N hN q T hT H hH c hc0 hc1 hchar
  intro s
  exact leaf_finite_fejer6608 N hN T hT H hH c hc0 hc1 s

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.leaf_character_expansion6608
#print axioms LeanLab.Linnik1951.leaf_finite_fejer6608
#print axioms LeanLab.Linnik1951.leaf_arc_limit6608
#print axioms LeanLab.Linnik1951.fejer_arc_majorant1129_F6608
