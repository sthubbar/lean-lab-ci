/-
P0093 page 160, the principal mass in equation 5.5: a full proof of the leaf
fejer_arc_majorant1129 of SPLIT_principal_arc_mass491, the Fejer kernel form of
Gallagher's inequality, Gallagher 1970, A large sieve density estimate near sigma = 1,
Lemma 1, and Montgomery, Topics in multiplicative number theory, Lemma 1.9.

Route. The finite frequency form is the lab theorem
LeanLab.BHP1997.Gallagher605.gallagher_frequency_smoothing, used with the window
delta = 1 / (2T), a finite set of primes, the frequencies -p and the real coefficients
c_p equal to the principal character value times exp(-p/N), between 0 and exp(-p/N).
The triangle quadratic form is bounded termwise: a pair p, p' enters only when
|p - p'| is below 1 / (2T), hence at most H, and then c_p c_p' is at most exp(-2p/N) for
the smaller of the two primes. The infinite series is reached by dominated convergence
over finite sets of primes. The constant is pi^2.

The twin fejer_arc_majorant1129_proved has exactly the statement of the leaf, read by
type_of%. The twin principal_arc_mass491_proved has exactly the statement of the leaf
principal_arc_mass491 of SPLIT_mixed_pair_repair491 and no open leaf: it repeats the
assembly of SPLIT_principal_arc_mass491 with the proved Fejer majorant.
No statement on main is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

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

/-- P0093 page 160 equation 5.5, the Fejer majorant step, Gallagher 1970, A large sieve
density estimate near sigma = 1, Lemma 1, and Montgomery, Topics in multiplicative number
theory, Lemma 1.9: a full proof of the leaf fejer_arc_majorant1129 with exactly its
statement and the constant pi^2. -/
theorem fejer_arc_majorant1129_proved : type_of% fejer_arc_majorant1129 := by
  refine ⟨Real.pi ^ 2, by positivity, fun N hN q _ T hT H hH => ?_⟩
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff1129 q N p
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hE := summable_damped_prime_half1129 N hN
  have hchar : ∀ z : ℝ, characterPrime280 (1 : DirichletCharacter ℂ q) N z =
      ∑' p : Nat.Primes, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z) := by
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
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hc0 p)]
    exact hc1 p
  have hsF : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) :=
    fun z => Summable.of_norm_bounded hE (fun p => hnorm p z)
  have hbound : ∀ (s : Finset Nat.Primes) (z : ℝ),
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ≤
        ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro s z
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hnorm p z).trans ?_)
    exact hE.sum_le_tsum s (fun p _ => (Real.exp_pos _).le)
  have hcont : ∀ s : Finset Nat.Primes, Continuous (fun z : ℝ =>
      ‖∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) := by
    intro s
    have h : Continuous (fun z : ℝ =>
        ∑ p ∈ s, (c p : ℂ) * LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)) := by
      unfold LeanLab.PNTPort.LargeSieve.e; fun_prop
    exact h.norm.pow 2
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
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
  exact le_of_tendsto' hlim (fun s => fejer_finite1129 N hN T hT H hH c hc0 hc1 s)

/-- P0093 page 160 equation 5.5, the principal arc mass: the exact statement of the leaf
principal_arc_mass491 of SPLIT_mixed_pair_repair491, now with no open leaf. The proof is
the assembly principal_arc_mass491_split of SPLIT_principal_arc_mass491 with the proved
Fejer majorant fejer_arc_majorant1129_proved in place of the leaf, together with the
proved Brun Titchmarsh bound and the proved damped Chebyshev bound. Gallagher 1970
Lemma 1, Montgomery and Vaughan 1973 Theorem 2 with a weaker constant. -/
theorem principal_arc_mass491_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
          C * (N : ℝ) / Real.log N ^ 2 := by
  obtain ⟨C0, hC0, hA⟩ := fejer_arc_majorant1129_proved
  obtain ⟨C1, hC1, hB⟩ := brun_titchmarsh_interval1129
  obtain ⟨C2, hC2, hCh⟩ := damped_prime_sum1129
  refine ⟨14 * C0 * C1 * C2, by positivity, 128, ?_⟩
  intro N hN q hq _hqQ
  have hNr : (128 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- N^(1/7) is at least 2
  have h128 : (128 : ℝ) ^ (1 / 7 : ℝ) = 2 := by
    have h7 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h7, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hroot : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    rw [← h128]
    exact Real.rpow_le_rpow (by norm_num) hNr.le (by norm_num)
  set R : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hR
  set X : ℝ := (q : ℝ) * R with hX
  have hRpos : 0 < R := by linarith
  have hXR : R ≤ X := by
    have := mul_le_mul_of_nonneg_right hqr hRpos.le
    simpa [hX] using this
  have hX2 : (2 : ℝ) ≤ X := le_trans hroot hXR
  have hXpos : 0 < X := by linarith
  have hT : 0 < 1 / X := by positivity
  set H : ℕ := ⌈X⌉₊ with hH
  have hHX : X ≤ (H : ℝ) := Nat.le_ceil X
  have hH1 : 1 / (1 / X) ≤ (H : ℝ) := by rw [one_div_one_div]; exact hHX
  have hHlt : (H : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos.le
  have hH2X : (H : ℝ) ≤ 2 * X := by linarith
  have hH2r : (2 : ℝ) ≤ (H : ℝ) := le_trans hX2 hHX
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  have hlogR : Real.log R = (1 / 7 : ℝ) * Real.log N := by
    rw [hR, Real.log_rpow hNpos]
  have hlogH : (1 / 7 : ℝ) * Real.log N ≤ Real.log H := by
    rw [← hlogR]
    exact Real.log_le_log hRpos (le_trans hXR hHX)
  have hlog7 : 0 < (1 / 7 : ℝ) * Real.log N := by positivity
  set K : ℝ := C1 * (2 * X) / ((1 / 7 : ℝ) * Real.log N) with hK
  have hKnn : 0 ≤ K := by positivity
  have hcount : ∀ x : ℕ,
      (((Finset.Icc x (x + H)).filter Nat.Prime).card : ℝ) ≤ K := by
    intro x
    refine le_trans (hB x H hH2) ?_
    refine div_le_div₀ (by positivity) ?_ hlog7 hlogH
    exact mul_le_mul_of_nonneg_left hH2X hC1.le
  have hg := summable_damped_prime1129 N hN1
  have hterm : ∀ p : Nat.Primes,
      Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
          (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) ≤
        Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K := fun p =>
    mul_le_mul_of_nonneg_left (hcount p) (Real.exp_pos _).le
  have hf : Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) :=
    Summable.of_nonneg_of_le (fun p => by positivity) hterm (hg.mul_right K)
  have hsum : (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) ≤
      (C2 * (N : ℝ) / Real.log N) * K := by
    calc _ ≤ ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K :=
          hf.tsum_le_tsum hterm (hg.mul_right K)
      _ = (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) * K := tsum_mul_right
      _ ≤ (C2 * (N : ℝ) / Real.log N) * K :=
          mul_le_mul_of_nonneg_right (hCh N hN2) hKnn
  have hmain := hA N hN1 q hq (1 / X) hT H hH1
  refine le_trans hmain ?_
  have hstep : C0 * (1 / X) * ((C2 * (N : ℝ) / Real.log N) * K) =
      14 * C0 * C1 * C2 * (N : ℝ) / Real.log N ^ 2 := by
    rw [hK]
    field_simp
    ring
  rw [← hstep]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.principal_arc_mass491_proved
#print axioms LeanLab.Linnik1951.fejer_arc_majorant1129_proved
#print axioms LeanLab.Linnik1951.fejer_finite1129
#print axioms LeanLab.Linnik1951.summable_pair_weight1129
#print axioms LeanLab.Linnik1951.principal_coeff1129
#print axioms LeanLab.Linnik1951.summable_damped_prime_half1129
