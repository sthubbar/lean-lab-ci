/-
Third level split of the MEDIUM LEAF `leaf_split118_wu_R1_principal`, Split118WuChar.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the bound
R1(Q, x, y) << y L^(-A) of the principal character part. ROUTE BURST burst-20261209,
session S4, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S4-01.

Wu derives 3.3 from "le theoreme des nombres premiers": E(z, h, l; chi_0) << (h/l) L^(-A') + L^2.
That bound needs an interval of length h/l, so it is available only for h not too small. The
review of the S4 split found that the statement is true by splitting on h at y / log^(A+3) x,
not on l, and the split is made here, one LEAF for each range of h at each modulus q:

* LEAF `leaf_split118_wu_R1_small_h`, class MEDIUM: the moduli q with h q below y / log^(A+3) x.
  Elementary: the interval contains at most h/l + 1 integers, Lambda is at most log (2 x), so
  |E0| is at most log (2 x) (h/l + 1) + h/l, and the sums over l and over q with weight 1/phi(q)
  give y log^(3 - (A+3)) x plus L log^3 x.
* LEAF `leaf_split118_wu_R1_large_h`, class HARD, cited: the moduli q with h q at least
  y / log^(A+3) x. For every l at most L the interval of length h/l is at least (z/l)^(7/12 + epsilon),
  so Huxley's short interval prime number theorem with a logarithmic power saving applies, the
  input already cited in Cai 2002 display 4.13, and the coprimality to q removes at most
  3 omega(q) log (2 x) per l.
* PROVED `wuR1_of_small_large`: the exact statement of `leaf_split118_wu_R1_principal` from the
  two LEAFs, by splitting the sum over q according to the size of h q.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuChar
import LeanLab.Cai2002.Split118WuR1Large

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-! ### Elementary counting helpers for the small-`h` leaf of Wu 1993 display 3.3 -/

/-- The window `z < l * n ≤ z + h` contains at most `h / l + 1` integers `n`. -/
private lemma card_window_le (z h : ℝ) (l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card ≤ h / (l : ℝ) + 1 := by
  classical
  set F := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hFdef
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rcases F.eq_empty_or_nonempty with hemp | ⟨n₀, hn₀F⟩
  · rw [hemp, card_empty]
    push_cast
    have : (0 : ℝ) ≤ h / (l : ℝ) := by positivity
    linarith
  · have key : ∀ n ∈ F, ∀ m ∈ F, n ≤ m → ((m - n : ℕ) : ℝ) ≤ h / (l : ℝ) := by
      intro n hn m hm hnm
      obtain ⟨-, hn1⟩ := mem_filter.mp hn
      obtain ⟨-, -, hm2⟩ := mem_filter.mp hm
      have hcn : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
      have hcm : ((l * m : ℕ) : ℝ) = (l : ℝ) * (m : ℝ) := by push_cast; ring
      have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      have hcast : (m : ℝ) - (n : ℝ) = ((m - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnm]
      rw [hcn] at hn1
      rw [hcm] at hm2
      rw [le_div_iff₀ hlR, ← hcast]
      nlinarith
    have hnne : F.Nonempty := ⟨n₀, hn₀F⟩
    have hminF : F.min' hnne ∈ F := F.min'_mem hnne
    have hle' : ∀ n ∈ F, F.min' hnne ≤ n := fun n hn => F.min'_le n hn
    have hbound : ∀ n ∈ F, n ≤ F.min' hnne + ⌊h / (l : ℝ)⌋₊ := by
      intro n hn
      have h1 : F.min' hnne ≤ n := hle' n hn
      have h2 : (n - F.min' hnne : ℕ) ≤ ⌊h / (l : ℝ)⌋₊ :=
        Nat.le_floor (key (F.min' hnne) hminF n hn h1)
      omega
    have hcard : (Icc (F.min' hnne) (F.min' hnne + ⌊h / (l : ℝ)⌋₊)).card =
        ⌊h / (l : ℝ)⌋₊ + 1 := by
      rw [Nat.card_Icc]; omega
    calc (F.card : ℝ)
        ≤ ((Icc (F.min' hnne) (F.min' hnne + ⌊h / (l : ℝ)⌋₊)).card : ℝ) := by
          exact_mod_cast card_le_card (fun n hn => mem_Icc.mpr ⟨hle' n hn, hbound n hn⟩)
      _ = (⌊h / (l : ℝ)⌋₊ : ℝ) + 1 := by rw [hcard]; push_cast; ring
      _ ≤ h / (l : ℝ) + 1 := by
          have h0 : (0 : ℝ) ≤ h / (l : ℝ) := by positivity
          have := Nat.floor_le h0
          linarith

/-- The principal character error `wuE0` is at most `log (2 x)` times the number of integers in
the window, plus the main term `h / l`. -/
private lemma abs_wuE0_le {x z h : ℝ} {q l : ℕ}
    (hh : 0 ≤ h) (hl : 1 ≤ l) (hz0 : 0 ≤ z) (hz : z ≤ x) (hhx : h ≤ x) (hx1 : 1 ≤ 2 * x) :
    |wuE0 z h q l| ≤ (h / (l : ℝ) + 1) * Real.log (2 * x) + h / (l : ℝ) := by
  classical
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg hx1
  set F := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) with hFdef
  have hgoal : wuE0 z h q l =
      (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) - h / (l : ℝ) := rfl
  have hpt : ∀ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (2 * x) := by
    intro n hn
    obtain ⟨-, hz1, hz2, -⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hz1
      simp only [mul_zero, Nat.cast_zero] at hz1
      linarith
    have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < l)
    calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
  have hS : (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ Real.log (2 * x) * F.card := by
    calc (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ ∑ _n ∈ F, Real.log (2 * x) :=
          sum_le_sum hpt
      _ = Real.log (2 * x) * F.card := by rw [sum_const, nsmul_eq_mul]; ring
  have hS0 : 0 ≤ ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) :=
    sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hcard : (F.card : ℝ) ≤ h / (l : ℝ) + 1 := by
    have hsub : F ⊆ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) := by
      intro n hn
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (card_window_le z h l hh hl)
  have hm0 : 0 ≤ h / (l : ℝ) := by positivity
  have hA0 : 0 ≤ Real.log (2 * x) * (h / (l : ℝ) + 1) := by positivity
  have hle1 : (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) - h / (l : ℝ) ≤
      Real.log (2 * x) * (h / (l : ℝ) + 1) := by nlinarith [hS, hcard]
  rw [hgoal]
  refine abs_le.mpr ⟨by nlinarith [hS0, hA0, hm0], by nlinarith [hle1, hm0]⟩

/-- Splitting a constant times `1 / l` plus a constant off a sum over `Icc 1 n`. -/
private lemma sum_inv_Icc (a b : ℝ) (n : ℕ) :
    ∑ l ∈ Icc 1 n, (a * (1 / (l : ℝ)) + b) =
      a * (∑ l ∈ Icc 1 n, (1 : ℝ) / (l : ℝ)) + b * (n : ℝ) := by
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hc : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by
    have h : n + 1 - 1 = n := by omega
    rw [h]
  rw [hc]; ring

/-- Constant bookkeeping for `leaf_split118_wu_R1_small_h`: with `H` the harmonic sum up to `K`,
`Cst * (C * (1 + L))` is at most `(12 C + 2) x^theta / L^A`. All the `rpow` rewriting lives here
so that the leaf itself stays within the default elaboration budget. -/
private lemma small_h_consts {x L H C : ℝ} {A θ ε : ℝ} {K : ℕ}
    (hx1 : 1 ≤ x) (hL1 : 1 ≤ L) (hLpos : 0 < L) (hC : 0 < C)
    (hθ : θ ≤ 1) (hM : Real.log (2 * x) ≤ 2 * L)
    (hbig : (12 * C + 2) * L ^ (A + 2) ≤ x ^ ε)
    (hKσ : (K : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε))
    (hxθpos : 0 < x ^ θ) (hH0 : 0 ≤ H) (hH2 : H ≤ 2 * L) :
    ((Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) + Real.log (2 * x) * (K : ℝ)) *
        (C * (1 + L)) ≤ (12 * C + 2) * (x ^ θ / L ^ A) := by
  have hA1 : L ^ (A + 1) = L ^ A * L := by
    rw [show A + 1 = A + (1 : ℝ) by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hA2 : L ^ (A + 2) = L ^ A * L ^ 2 := by
    have e1 : L ^ (A + 2) = L ^ A * L ^ (2 : ℝ) := by
      rw [show A + 2 = A + 2 by ring, Real.rpow_add hLpos]
    rw [e1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hA3 : L ^ (A + 3) = L ^ (A + 1) * L ^ 2 := by
    have e1 : L ^ (A + 3) = L ^ (A + 1) * L ^ (2 : ℝ) := by
      rw [show A + 3 = (A + 1) + 2 by ring, Real.rpow_add hLpos]
    rw [e1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLH : (Real.log (2 * x) + 1) * H ≤ 6 * L ^ 2 := by
    have ha : Real.log (2 * x) + 1 ≤ 3 * L := by linarith
    calc (Real.log (2 * x) + 1) * H ≤ (3 * L) * (2 * L) :=
          mul_le_mul ha hH2 hH0 (by linarith)
      _ = 6 * L ^ 2 := by ring
  have hSigEps : x ^ ((5 * θ - 3) / 2 - ε) * x ^ ε = x ^ ((5 * θ - 3) / 2) := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < x),
      show (5 * θ - 3) / 2 - ε + ε = (5 * θ - 3) / 2 by ring]
  have hSigLe : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ θ / x ^ ε := by
    have hp : (0 : ℝ) < x ^ ε := Real.rpow_pos_of_pos (by linarith) ε
    rw [le_div_iff₀ hp, hSigEps]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hkey : 4 * C * L ^ 2 / x ^ ε ≤ 1 / L ^ A := by
    have hLa : (0 : ℝ) < L ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : 4 * C * L ^ 2 / x ^ ε =
        (4 * C / (12 * C + 2)) * ((12 * C + 2) * L ^ (A + 2) / x ^ ε) / L ^ A := by
      rw [hA2]
      field_simp
    rw [h1]
    have h2 : 4 * C / (12 * C + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : (12 * C + 2) * L ^ (A + 2) / x ^ ε ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hbig
    have h4 : (0 : ℝ) ≤ 4 * C / (12 * C + 2) := by positivity
    have h5 : (0 : ℝ) ≤ (12 * C + 2) * L ^ (A + 2) / x ^ ε := by positivity
    calc (4 * C / (12 * C + 2)) * ((12 * C + 2) * L ^ (A + 2) / x ^ ε) / L ^ A
        ≤ 1 * 1 / L ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul h2 h3 h5 (by norm_num)) (le_of_lt hLa)
      _ = 1 / L ^ A := by ring
  have h1 : (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) ≤
      6 * (x ^ θ / L ^ (A + 1)) := by
    have h2 := mul_le_mul_of_nonneg_right hLH
      (by positivity : (0 : ℝ) ≤ x ^ θ / L ^ (A + 3))
    have h3 : (6 * L ^ 2) * (x ^ θ / L ^ (A + 3)) = 6 * (x ^ θ / L ^ (A + 1)) := by
      rw [hA3]
      field_simp
    linarith [h2, h3]
  have h2 : Real.log (2 * x) * (K : ℝ) ≤ 2 * L * x ^ ((5 * θ - 3) / 2 - ε) :=
    mul_le_mul hM hKσ (Nat.cast_nonneg _) (by linarith)
  have h3 : ((Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) + Real.log (2 * x) * (K : ℝ))
      ≤ 6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε) := by
    linarith
  have h4 : (0 : ℝ) ≤ 6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε) := by
    positivity
  have h5 : C * (1 + L) ≤ 2 * C * L := by nlinarith [hC, hLpos]
  have h7 : (0 : ℝ) ≤ 4 * C * L ^ 2 := by positivity
  have h8 : (0 : ℝ) ≤ x ^ θ := le_of_lt hxθpos
  have h9 : (0 : ℝ) ≤ x ^ θ / L ^ A := by positivity
  calc ((Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) + Real.log (2 * x) * (K : ℝ)) *
        (C * (1 + L))
      ≤ (6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε)) * (2 * C * L) :=
        mul_le_mul h3 h5 (by positivity) h4
    _ = 12 * C * (x ^ θ / L ^ A) + 4 * C * L ^ 2 * x ^ ((5 * θ - 3) / 2 - ε) := by
        rw [hA1]
        field_simp
        ring
    _ ≤ 12 * C * (x ^ θ / L ^ A) + 4 * C * L ^ 2 * (x ^ θ / x ^ ε) := by
        have hx := mul_le_mul_of_nonneg_left hSigLe h7
        linarith [hx]
    _ = 12 * C * (x ^ θ / L ^ A) + (4 * C * L ^ 2 / x ^ ε) * x ^ θ := by
        field_simp
    _ ≤ 12 * C * (x ^ θ / L ^ A) + (1 / L ^ A) * x ^ θ := by
        have hx := mul_le_mul_of_nonneg_right hkey h8
        linarith [hx]
    _ = (12 * C + 1) * (x ^ θ / L ^ A) := by
        field_simp
    _ ≤ (12 * C + 2) * (x ^ θ / L ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith : (12 * C + 1 : ℝ) ≤ 12 * C + 2) h9


/-- LEAF: Wu 1993 display 3.3, page 117, the moduli q at which h q is below y / log^(A+3) x,
y = x^theta. The interval z < l n <= z + h contains at most h/l + 1 integers n, each with
Lambda(n) at most log (2 x), so |E(z, h, l; chi_0)| is at most log (2 x) (h/l + 1) + h/l; sum
over l at most L = x^((5 theta - 3)/2 - epsilon), with weight 1/phi(q) and the sum of 1/phi(q)
at most a constant times log x over q at most x^(theta - 1/2). Class MEDIUM. -/
theorem leaf_split118_wu_R1_small_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨C, hCpos, hC⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hσpos : 0 < (5 * θ - 3) / 2 - ε := by linarith
  have hσ1 : (5 * θ - 3) / 2 - ε ≤ 1 := by linarith
  have hσθ : (5 * θ - 3) / 2 ≤ θ := by linarith
  have hC2 : (0 : ℝ) < 12 * C + 2 := by positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ 1 ≤ Real.log x ∧ (12 * C + 2) * Real.log x ^ (A + 2) ≤ x ^ ε := by
    have h1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
    have h2 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    have h3 : ∀ᶠ x : ℝ in atTop, (12 * C + 2) * Real.log x ^ (A + 2) ≤ x ^ ε := by
      have hdiv : Tendsto (fun x : ℝ => Real.log x ^ (A + 2) / x ^ ε) atTop (nhds 0) :=
        (isLittleO_log_rpow_rpow_atTop (A + 2) hε).tendsto_div_nhds_zero
      filter_upwards [hdiv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (12 * C + 2) by positivity)),
        eventually_gt_atTop (0 : ℝ)] with x hx hxpos
      have hp : (0 : ℝ) < x ^ ε := Real.rpow_pos_of_pos hxpos ε
      rw [div_lt_iff₀ hp] at hx
      have hxx : (12 * C + 2) * ((1 / (12 * C + 2)) * x ^ ε) = x ^ ε := by
        field_simp
      nlinarith [hx, hC2, hxx]
    exact h1.and (h2.and h3)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨12 * C + 2, hC2, x0, fun x hx g hg h z hh hz => ?_⟩
  obtain ⟨hx1, hlog1, hbig⟩ := hx0 x hx
  have hxpos : (0 : ℝ) < x := by linarith
  set L := Real.log x with hL
  have hLpos : (0 : ℝ) < L := by rw [hL]; linarith
  have hxθpos : (0 : ℝ) < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hxθx : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    simpa using h
  have hh0 : ∀ q, 0 ≤ h q := fun q => (hh q).1
  have hhx : ∀ q, h q ≤ x := fun q => (hh q).2.trans hxθx
  have hz0 : ∀ q, 0 ≤ z q := fun q => by linarith [(hz q).1]
  have hzle : ∀ q, z q ≤ x := fun q => (hz q).2
  have h12x : (1 : ℝ) ≤ 2 * x := by linarith
  have hlog2x : Real.log (2 * x) = L + Real.log 2 := by
    rw [hL, Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    ring
  have hlog2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg h12x
  have hlog2le : Real.log (2 * x) ≤ 2 * L := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    rw [hlog2x]; linarith
  set Q := ⌊x ^ (θ - 1 / 2) / L ^ B⌋₊ with hQdef
  set L0 := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL0def
  set H := ∑ l ∈ Icc 1 L0, (1 : ℝ) / (l : ℝ) with hHdef
  set S := (Icc 1 Q).filter (fun q => h q < x ^ θ / L ^ (A + 3)) with hSdef
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have hL0ge1 : 1 ≤ L0 := by
    rw [hL0def]
    refine Nat.le_floor ?_
    simpa using Real.one_le_rpow hx1 (le_of_lt hσpos)
  have hL0σ : (L0 : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
    rw [hL0def]
    exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hxpos _))
  have hL0x : (L0 : ℝ) ≤ x := by
    refine hL0σ.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hσ1
    simpa using h
  have hQx : (Q : ℝ) ≤ x := by
    have hLb : (0 : ℝ) < L ^ B := Real.rpow_pos_of_pos hLpos B
    have h1 : (Q : ℝ) ≤ x ^ (θ - 1 / 2) / L ^ B := by
      rw [hQdef]
      exact Nat.floor_le (by positivity)
    have h2 : x ^ (θ - 1 / 2) ≤ x := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
      simpa using h
    have h3 : (1 : ℝ) ≤ L ^ B := Real.one_le_rpow hlog1 (le_of_lt hB)
    have h4 : x ^ (θ - 1 / 2) / L ^ B ≤ x := by
      have hx2 : (0 : ℝ) ≤ x ^ (θ - 1 / 2) := le_of_lt (Real.rpow_pos_of_pos hxpos _)
      calc x ^ (θ - 1 / 2) / L ^ B ≤ x ^ (θ - 1 / 2) / 1 :=
            div_le_div_of_nonneg_left hx2 (by norm_num) h3
        _ = x ^ (θ - 1 / 2) := by ring
        _ ≤ x := h2
    exact h1.trans h4
  have hHle : H ≤ 1 + L := by
    have h1 : H = (harmonic L0 : ℝ) := by
      rw [hHdef, harmonic_eq_sum_Icc]
      simp [one_div]
    have h2 : (harmonic L0 : ℝ) ≤ 1 + Real.log (L0 : ℝ) := harmonic_le_one_add_log L0
    have h3 : Real.log (L0 : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos L0 with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · rw [hL]
        exact Real.log_le_log (by exact_mod_cast h0) hL0x
    rw [h1]; linarith
  have hPhi : ∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ≤ C * (1 + L) := by
    have hsub : S ⊆ Icc 1 Q := filter_subset _ _
    have h1 : ∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ≤
        ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    have h2 : ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤
        C * (1 + Real.log (Q : ℝ)) := hC Q
    have h3 : Real.log (Q : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · rw [hL]
        exact Real.log_le_log (by exact_mod_cast h0) hQx
    nlinarith [h1, h2, h3]
  have hTq : ∀ q : ℕ, |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
        g l * wuE0 (z q) (h q) q l|
      ≤ (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) := by
    intro q
    have hstep1 : |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
          g l * wuE0 (z q) (h q) q l|
        ≤ ∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
            ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l hl => ?_))
      have hl1 : 1 ≤ l := (mem_Icc.mp (mem_filter.mp hl).1).1
      have h3 : |wuE0 (z q) (h q) q l| ≤
          (h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ) :=
        abs_wuE0_le (hh0 q) hl1 (hz0 q) (hzle q) (hhx q) h12x
      calc |g l * wuE0 (z q) (h q) q l| = |g l| * |wuE0 (z q) (h q) q l| := abs_mul _ _
        _ ≤ 1 * |wuE0 (z q) (h q) q l| := mul_le_mul_of_nonneg_right (hg l) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h3
    have hstep2 : ∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
            ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
        ≤ ∑ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l hl _ => ?_)
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
      have ha : (0 : ℝ) ≤ h q / (l : ℝ) := div_nonneg (hh0 q) (le_of_lt hlR)
      have hb : (0 : ℝ) ≤ (h q / (l : ℝ) + 1) := by linarith
      exact add_nonneg (mul_nonneg hb hlog2x0) ha
    have hstep3 : ∑ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
        = (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) := by
      have hpt : ∀ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
          = (Real.log (2 * x) * h q + h q) * (1 / (l : ℝ)) + Real.log (2 * x) := by
        intro l hl; ring
      rw [sum_congr rfl hpt, sum_inv_Icc, hHdef]
      ring
    exact hstep1.trans (hstep2.trans (le_of_eq hstep3))
  set Cst := (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) +
      Real.log (2 * x) * (L0 : ℝ) with hCst
  have hCst0 : 0 ≤ Cst := by
    rw [hCst]
    have h1 : (0 : ℝ) ≤ (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) := by positivity
    have h2 : (0 : ℝ) ≤ Real.log (2 * x) * (L0 : ℝ) := by positivity
    linarith
  have hsum1 : ∑ q ∈ S, (1 / (q.totient : ℝ)) *
        |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
      ≤ Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := by
    have hstep : ∀ q ∈ S, (1 / (q.totient : ℝ)) *
          |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ (1 / (q.totient : ℝ)) * Cst := by
      intro q hqS
      have hφ : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
      have hlt : h q < x ^ θ / L ^ (A + 3) := (mem_filter.mp hqS).2
      have h1 : (Real.log (2 * x) + 1) * (h q) ≤
          (Real.log (2 * x) + 1) * (x ^ θ / L ^ (A + 3)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith)
      have hmono : (Real.log (2 * x) + 1) * (h q) * H ≤
          (Real.log (2 * x) + 1) * (x ^ θ / L ^ (A + 3)) * H :=
        mul_le_mul_of_nonneg_right h1 hH0
      have h2 : (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) ≤ Cst := by
        rw [hCst]; linarith
      calc (1 / (q.totient : ℝ)) *
            |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
          ≤ (1 / (q.totient : ℝ)) *
              ((Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hTq q) hφ
        _ ≤ (1 / (q.totient : ℝ)) * Cst := mul_le_mul_of_nonneg_left h2 hφ
    calc ∑ q ∈ S, (1 / (q.totient : ℝ)) *
          |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ ∑ q ∈ S, (1 / (q.totient : ℝ)) * Cst := sum_le_sum hstep
      _ = Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := by
          rw [mul_sum]
          exact sum_congr rfl (fun q _ => by ring)
  have hH2 : H ≤ 2 * L := by linarith
  have hfinal : Cst * (C * (1 + L)) ≤ (12 * C + 2) * (x ^ θ / L ^ A) := by
    rw [hCst]
    exact small_h_consts hx1 hlog1 hLpos hCpos hθ1 hlog2le hbig hL0σ hxθpos hH0 hH2
  calc ∑ q ∈ S, (1 / (q.totient : ℝ)) *
        |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
      ≤ Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := hsum1
    _ ≤ Cst * (C * (1 + L)) := mul_le_mul_of_nonneg_left hPhi hCst0
    _ ≤ (12 * C + 2) * (x ^ θ / L ^ A) := hfinal
    _ = (12 * C + 2) * x ^ θ / L ^ A := by ring

/-- LEAF: Wu 1993 display 3.3, page 117, the moduli q at which h q is at least
y / log^(A+3) x, y = x^theta. Then h/l is at least (z/l)^(7/12 + eps') for every l at most L and
a fixed eps' below epsilon / 10: the exponent gap is (1 - theta)/24 + 5 epsilon / 12 at the worst
l = L, the epsilon in L supplying the margin at theta = 1. Huxley's short interval prime number
theorem with a logarithmic power saving, as cited for Cai 2002 display 4.13, gives
E(z, h, l; chi_0) << (h/l) log^(-A-2) x, plus the loss of at most omega(q) log (2 x) per l from
removing the n not coprime to q. Class HARD, a cited input. -/
theorem leaf_split118_wu_R1_large_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => x ^ θ / log x ^ (A + 3) ≤ h q), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, P⟩ := leaf_wuE0_large_pointwise θ ε A hε hθ hθ1 hA
  refine ⟨12 * K1 + 1, by positivity, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 3) hε).bound
    (show (0 : ℝ) < 1 / (6 * K1) by positivity)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    ((hlo.and (eventually_ge_atTop (3 : ℝ))).and (eventually_ge_atTop x1))
  refine ⟨x0, fun x hx g hg h z hh hz => ?_⟩
  obtain ⟨⟨hbig, hx3⟩, hxx1⟩ := hx0 x hx
  have hx0' : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set lx := Real.log x with hlxdef
  have hlx : 1 ≤ lx := by
    rw [hlxdef, Real.le_log_iff_exp_le hx0']
    linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < lx := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0' ε
  have hbig' : 6 * K1 * lx ^ (A + 3) ≤ x ^ ε := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0.le _),
      Real.norm_of_nonneg hxe.le] at hbig
    have := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 6 * K1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  set Q := ⌊x ^ (θ - 1 / 2) / lx ^ B⌋₊ with hQ
  set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
  have hLx : (L : ℝ) ≤ x := by
    calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hlogL : 1 + Real.log L ≤ 2 * lx := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hLx
      linarith
  have hlogL0 : 0 ≤ 1 + Real.log L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ L := by exact_mod_cast h0
      linarith [Real.log_nonneg this]
  have hQx : (Q : ℝ) ≤ x := by
    calc (Q : ℝ) ≤ x ^ (θ - 1 / 2) / lx ^ B := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - 1 / 2) := div_le_self (by positivity) (Real.one_le_rpow hlx hB.le)
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hM1 : 1 ≤ max Q 1 := le_max_right _ -
  have hlogM : 1 + Real.log (max Q 1 : ℕ) ≤ 2 * lx := by
    have hMx : ((max Q 1 : ℕ) : ℝ) ≤ x := by
      rcases le_total Q 1 with hq | hq
      · rw [max_eq_right hq]; simpa using hx1
      · rw [max_eq_left hq]; exact hQx
    have := Real.log_le_log (by exact_mod_cast hM1) hMx
      linarith
  have htot : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ 6 * lx := by
    calc ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ ∑ q ∈ Icc 1 (max Q 1), 1 / (q.totient : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_left _ _))
            (fun _ _ _ => by positivity)
      _ ≤ 3 * (1 + Real.log (max Q 1 : ℕ)) := wuR1_sum_inv_totient_le _ hM1
      _ ≤ 6 * lx := by linarith
  have hlA2 : 0 < lx ^ (A + 2) := Real.rpow_pos_of_pos hlx0 _
  set T := K1 * x ^ θ * (2 * lx) / lx ^ (A + 2) + K1 * lx ^ 2 * L with hT
  have hT0 : 0 ≤ T := by positivity
  have hper : ∀ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      1 / (q.totient : ℝ) * T := by
    intro q hq
    obtain ⟨hqI, hhq⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
    have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hQx
    obtain ⟨hh0, hhθ⟩ := hh q
    obtain ⟨hz1, hz2⟩ := hz q
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hE : ∀ l ∈ Icc 1 L, |wuE0 (z q) (h q) q l| ≤
        K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) + K1 * lx ^ 2 := by
      intro l hl
      obtain ⟨hl1, hlL⟩ := mem_Icc.mp hl
      have hlx' : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
        le_trans (by exact_mod_cast hlL) (Nat.floor_le (by positivity))
      have := P x hxx1 (z q) (h q) q l hz1 hz2 hhq hhθ hq1 hqx hl1 hlx'
      have e : K1 * (h q / l) / Real.log x ^ (A + 2) =
          K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) := by rw [hlxdef]; ring
      linarith
    have hharm : ∑ l ∈ Icc 1 L, 1 / (l : ℝ) ≤ 1 + Real.log L := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div] using harmonic_le_one_add_log L
    calc |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |g l * wuE0 (z q) (h q) q l| :=
          abs_sum_le_sum_abs _ -
      _ ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |wuE0 (z q) (h q) q l| := by
          refine sum_le_sum (fun l _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hg l)
      _ ≤ ∑ l ∈ Icc 1 L, |wuE0 (z q) (h q) q l| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ l ∈ Icc 1 L, (K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) + K1 * lx ^ 2) :=
          sum_le_sum hE
      _ = K1 * h q / lx ^ (A + 2) * ∑ l ∈ Icc 1 L, 1 / (l : ℝ) + K1 * lx ^ 2 * L := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          ring
      _ ≤ K1 * x ^ θ / lx ^ (A + 2) * (2 * lx) + K1 * lx ^ 2 * L := by
          gcongr
          · exact hharm.trans hlogL
      _ = T := by rw [hT]; ring
  have hsum : ∑ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      6 * lx * T := by
    calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
          1 / (q.totient : ℝ) * T := sum_le_sum hper
      _ ≤ ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * T :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) * T := by rw [sum_mul]
      _ ≤ 6 * lx * T := mul_le_mul_of_nonneg_right htot hT0
  refine hsum.trans ?_
  have hrp2 : lx ^ (A + 2) = lx ^ A * lx ^ 2 := by
    rw [Real.rpow_add hlx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrp3 : lx ^ (A + 3) = lx ^ A * lx ^ 3 := by
    rw [Real.rpow_add hlx0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlA : 0 < lx ^ A := Real.rpow_pos_of_pos hlx0 A
  have hLx' : (L : ℝ) ≤ x ^ θ / x ^ ε := by
    rw [← Real.rpow_sub hx0']
    calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hfirst : 6 * lx * (K1 * x ^ θ * (2 * lx) / lx ^ (A + 2)) = 12 * K1 * (x ^ θ / lx ^ A) := by
    rw [hrp2]; field_simp; ring
  have hsecond : 6 * lx * (K1 * lx ^ 2 * L) ≤ x ^ θ / lx ^ A := by
    calc 6 * lx * (K1 * lx ^ 2 * L) ≤ 6 * K1 * lx ^ 3 * (x ^ θ / x ^ ε) := by
          have : 6 * lx * (K1 * lx ^ 2 * L) = 6 * K1 * lx ^ 3 * L := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hLx' (by positivity)
      _ = x ^ θ * (6 * K1 * lx ^ 3) / x ^ ε := by ring
      _ ≤ x ^ θ * (6 * K1 * lx ^ 3) / (6 * K1 * lx ^ (A + 3)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hbig'
      _ = x ^ θ / lx ^ A := by rw [hrp3]; field_simp
  calc 6 * lx * T = 6 * lx * (K1 * x ^ θ * (2 * lx) / lx ^ (A + 2)) +
        6 * lx * (K1 * lx ^ 2 * L) := by rw [hT]; ring
    _ ≤ 12 * K1 * (x ^ θ / lx ^ A) + x ^ θ / lx ^ A := by rw [hfirst]; linarith
    _ = (12 * K1 + 1) * x ^ θ / lx ^ A := by ring

/-- The exact statement of `leaf_split118_wu_R1_principal` from the two LEAFs of this file: the
sum over q splits according to whether h q is below y / log^(A+3) x. -/
theorem wuR1_of_small_large : type_of% leaf_split118_wu_R1_principal := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_R1_small_h θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_split118_wu_R1_large_h θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2, by positivity, max x1 x2, fun x hx g hg h z hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg h z hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg h z hh hz
  rw [← Finset.sum_filter_add_sum_filter_not
    (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊) (fun q => h q < x ^ θ / log x ^ (A + 3))]
  have hfil : (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => ¬ h q < x ^ θ / log x ^ (A + 3)) =
      (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => x ^ θ / log x ^ (A + 3) ≤ h q) :=
    Finset.filter_congr (fun q _ => not_lt)
  rw [hfil]
  calc _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

#print axioms wuR1_of_small_large

end LeanLab.Cai2002
