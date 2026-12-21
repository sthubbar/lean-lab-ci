import LeanLab.ExceptionalSet.Decomp553b
import LeanLab.ExceptionalSet.DQLemma9Decisions

/-!
Feed split of `Decomp553b.leaf_high_j0_large_phase_strip`, the localization of
the large values of the assigned upper block phase `indices_high_j0` into the
finite union of half integer strips.

Source: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), paper P0082, Lemma 9 on page 368, its proof in
section 7 on page 370, displays (40) and (41), and Theorem 2 on page 354.

The proof of Lemma 9 has two analytic inputs, which are the two leaves here.

  * `feed1122_high_j0_theorem2_block` is Theorem 2 of the paper, the
    Karacuba type bound for the plain sum `∑ e(β F(n))` over the block, used
    with `c = 3 δ` and `κ` below a fixed fraction of the constant of Theorem 2.
  * `feed1122_high_j0_parity_removal` is the Fourier removal of the parity
    condition `ν_n ≡ 0 mod 2`, displays (40) and (41) together with Lemma 4:
    if the plain sums at all shifts `t + h / 2` with `|h| ≤ X ^ δ` are small
    then the parity restricted block phase is small.

The proved assembly checks, by elementary inequalities taken from the already
proved window parameters, that every shift `t + h / 2` with `|h| ≤ X ^ δ` lies
in the range of Theorem 2 whenever `t` is off the strips, and then concludes as
in the last sentences of section 7.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a
open Filter Topology
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539 (expSumF norm_eC)
open LeanLab.ExceptionalSet.DQLemma9 (even_floor_iff_l9 leaf_trapezoid_fourier_l9 eC_add_l9 leaf_inv_sq_tail_l9 trapL9)



/-! ### Private helpers for the Theorem 2 block bound -/

/-- P0082 pages370 and371, derived higher derivative invariance for completion. -/
private theorem hj0_affine_iteratedDeriv_add (f : ℝ → ℝ) (n : ℕ) (x a b : ℝ)
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) :
    iteratedDeriv n (fun y => f y + a * y + b) x = iteratedDeriv n f x := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have haff : iteratedDeriv n (fun y : ℝ => a * y + b) x = 0 := by
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field]
    simp [iteratedDeriv_fun_id, iteratedDeriv_const, hn0, hn1]
  have he : (fun y => f y + a * y + b) = (fun y => f y + (a * y + b)) := by
    funext y
    ring
  rw [he, iteratedDeriv_fun_add hf (by fun_prop), haff, add_zero]

/-- P0082 page370 Lemma10, derived affine modulation stability.
Erasing derivative order one spends at most half the derivative budget. -/
private theorem hj0_KClass_add_affine (N k : ℕ) (θ Θ Θ₀ δ : ℝ) (f : ℝ → ℝ)
    (a b : ℝ) (hK : KClass N θ Θ Θ₀ δ f k) (hbudget : 2 ≤ δ * k) :
    KClass N θ Θ Θ₀ (δ / 2) (fun x => f x + a * x + b) k := by
  unfold KClass at hK ⊢
  rcases hK with ⟨hk, ⟨U, hU, hIU, hf⟩, hD, S, hS, hcard, hDS⟩
  refine ⟨hk, ⟨U, hU, hIU, ?_⟩, ?_, S.erase 1, (Finset.erase_subset _ _).trans hS, ?_, ?_⟩
  · have hlin : ContDiffOn ℝ k (fun x : ℝ => a * x + b) U := by fun_prop
    convert hf.add hlin using 1
    funext x
    ring
  · intro x hx
    rw [hj0_affine_iteratedDeriv_add f k x a b (hf.contDiffAt (hU.mem_nhds (hIU hx))) (by omega)]
    exact hD x hx
  · have hcNat : S.card ≤ (S.erase 1).card + 1 := by
      by_cases h1 : 1 ∈ S
      · exact (Finset.card_erase_add_one h1).symm.le
      · simp [h1]
    have hcR : (S.card : ℝ) ≤ ((S.erase 1).card : ℝ) + 1 := by exact_mod_cast hcNat
    nlinarith
  · intro s hs x hx
    have hsS : s ∈ S := (Finset.mem_erase.mp hs).2
    have hs1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
    have hsI := Finset.mem_Icc.mp (hS hsS)
    have hs2 : 2 ≤ s := by omega
    have hsk : s ≤ k := by omega
    have hAt : ContDiffAt ℝ s f x :=
      (hf.contDiffAt (hU.mem_nhds (hIU hx))).of_le (by exact_mod_cast hsk)
    rw [hj0_affine_iteratedDeriv_add f s x a b hAt hs2]
    exact hDS s hsS x hx

/-- P0082 page370 Lemma10, affine completion input from its cited bound.
CONDITIONAL ON the explicit Karacuba hypothesis h10. -/
private theorem hj0_bound_affine_twist_of_lemma10 (h10 : Lemma10) (θ Θ Θ₀ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hΘ : 0 < Θ) (hΘθ : Θ < θ)
    (hθΘ₀ : θ < Θ₀) (hΘ₀ : Θ₀ < 1) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ (f : ℝ → ℝ) (k : ℕ), KClass N θ Θ Θ₀ δ f k → 2 ≤ δ * k →
        ∀ a b : ℝ,
          ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n + a * n + b)‖ ≤
            B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  obtain ⟨B, c, hB, hc, hb⟩ := h10 θ Θ Θ₀ (δ / 2) (by positivity) (by linarith)
    hΘ hΘθ hθΘ₀ hΘ₀
  refine ⟨B, c, hB, hc, fun N hN f k hK hbudget a b => ?_⟩
  exact hb N hN (fun x => f x + a * x + b) k (hj0_KClass_add_affine N k θ Θ Θ₀ δ f a b hK hbudget)


/-- If m is above a power of N, the corresponding powers of their logarithms
compare with the same coefficient raised to that logarithm power. -/
private theorem hj0_log_power_le_of_rpow_le (N m : ℝ) (p q : ℝ) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hm : N ^ p ≤ m) :
    p ^ q * log N ^ q ≤ log m ^ q := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hlog : p * log N ≤ log m := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos p) hm
    rwa [Real.log_rpow hNpos] at h
  have hlogN : 0 ≤ log N := Real.log_nonneg hN
  rw [← Real.mul_rpow hp hlogN]
  exact Real.rpow_le_rpow (mul_nonneg hp hlogN) hlog hq


section Hj0Completion
open LeanLab.PNTPort.LargeSieve (e e_add e_zero norm_e e_int e_nat_mul dist0 dist0_nonneg
  four_dist0_le norm_geom_le dist0_neg)

/-- Private copy of the Fourier completion helper. -/
private theorem hj0_eC_eq_e (x : ℝ) : eC x = e x := by
  simp only [eC, e]; congr 1; push_cast; ring

/-- Orthogonality of the additive characters modulo `N` on `[1, N]`. -/
private theorem hj0_ortho (N : ℕ) (hN : 1 ≤ N) (n m : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m)
    (hmN : m ≤ N) :
    ∑ r ∈ range N, e (r * (((n : ℝ) - m) / N)) = if n = m then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set θ : ℝ := ((n : ℝ) - m) / N with hθ
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hθ1 : |θ| < 1 := by
      rw [hθ, abs_div, abs_of_pos hNpos, div_lt_one hNpos, abs_lt]
      constructor <;> linarith
    have hθ0 : θ ≠ 0 := by
      intro h0
      rw [hθ, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · apply h; exact_mod_cast (sub_eq_zero.mp h0)
      · linarith
    have hd : 0 < dist0 θ := by
      rcases (dist0_nonneg θ).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have h0 : θ - round θ = 0 := abs_eq_zero.mp heq.symm
        have hz : |((round θ : ℤ) : ℝ)| < 1 := by rw [← sub_eq_zero.mp h0]; exact hθ1
        have hz' : |round θ| < 1 := by exact_mod_cast hz
        have hz0 : round θ = 0 := by rw [abs_lt] at hz'; omega
        apply hθ0
        have := sub_eq_zero.mp h0
        rw [this, hz0]; simp
    have hne : e θ ≠ 1 := by
      intro h1
      have := four_dist0_le θ
      rw [h1, sub_self, norm_zero] at this
      linarith
    simp_rw [e_nat_mul]
    rw [geom_sum_eq hne]
    have hpow : e θ ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * θ = (((n : ℤ) - m : ℤ) : ℝ) := by
        rw [hθ]; push_cast; field_simp
      rw [this, e_int]
    rw [hpow, sub_self, zero_div]

/-- `min(x, 1 - x) ≤ ‖x‖` for `0 ≤ x ≤ 1`. -/
private theorem hj0_min_le_dist0 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : min x (1 - x) ≤ dist0 x := by
  unfold dist0
  rcases le_or_gt (round x) 0 with hz | hz
  · have : ((round x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz
    calc min x (1 - x) ≤ x := min_le_left _ _
      _ ≤ x - round x := by linarith
      _ ≤ |x - round x| := le_abs_self _
  · have : (1 : ℝ) ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast hz
    calc min x (1 - x) ≤ 1 - x := min_le_right _ _
      _ ≤ round x - x := by linarith
      _ ≤ |x - round x| := by rw [abs_sub_comm]; exact le_abs_self _

/-- The coefficient bound for `r` in `[1, N - 1]`. -/
private theorem hj0_coef_bound (N : ℕ) (u v r : ℕ) (hr0 : 1 ≤ r) (hrN : r < N) :
    ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ ≤ N / (2 * r) + N / (2 * (N - r)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrN' : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
  set x : ℝ := (r : ℝ) / N with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hNpos]; linarith
  have hd : min x (1 - x) ≤ dist0 (-x) := by rw [dist0_neg]; exact hj0_min_le_dist0 x hx0.le hx1.le
  have hmin : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hsum : ∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N)) =
      e (-((r : ℝ) * (u + 1) / N)) * ∑ k ∈ range (v - u), e (k * (-x)) := by
    have hI : Finset.Ioc u v = Finset.Ico (u + 1) (v + 1) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have : v + 1 - (u + 1) = v - u := by omega
    rw [this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← e_add]; congr 1; rw [hx]; push_cast; field_simp; ring
  rw [hsum, norm_mul, norm_e, one_mul]
  refine (norm_geom_le _ (lt_of_lt_of_le hmin hd)).trans ?_
  have h1 : 1 / (2 * dist0 (-x)) ≤ 1 / (2 * min x (1 - x)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine h1.trans ?_
  have h2 : 1 / (2 * min x (1 - x)) ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
    rcases min_choice x (1 - x) with h | h <;> rw [h]
    · have : 0 ≤ 1 / (2 * (1 - x)) := by
        have : 0 < 1 - x := by linarith
        positivity
      linarith
    · have : 0 ≤ 1 / (2 * x) := by positivity
      linarith
  refine h2.trans (le_of_eq ?_)
  rw [hx]
  have hNr : (0 : ℝ) < N - r := by linarith
  field_simp


/-- The `L¹` norm of the coefficients. -/
private theorem hj0_coef_sum (N : ℕ) (hN : 1 ≤ N) (u v : ℕ) (hv : v ≤ N) :
    ∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ ≤ N * (2 + Real.log N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hc0 : ‖∑ m ∈ Finset.Ioc u v, e (-(((0 : ℕ) : ℝ) * m / ((M + 1 : ℕ) : ℝ)))‖ ≤ (M + 1 : ℕ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact_mod_cast (by omega : v - u ≤ M + 1)
  have hcr : ∀ r ∈ range M, ‖∑ m ∈ Finset.Ioc u v, e (-(((r + 1 : ℕ) : ℝ) * m / ((M + 1 : ℕ) : ℝ)))‖ ≤
      ((M + 1 : ℕ) : ℝ) / 2 * (1 / ((r : ℝ) + 1) + 1 / ((M : ℝ) - r)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    refine (hj0_coef_bound (M + 1) u v (r + 1) (by omega) (by omega)).trans (le_of_eq ?_)
    have hr' : (r : ℝ) + 1 ≤ M := by exact_mod_cast hr
    have h1 : (0 : ℝ) < (M : ℝ) - r := by linarith
    push_cast
    rw [show (M : ℝ) + 1 - ((r : ℝ) + 1) = (M : ℝ) - r by ring]
    field_simp
  have hrefl : ∑ r ∈ range M, 1 / ((M : ℝ) - r) = ∑ r ∈ range M, 1 / ((r : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 1 / ((j : ℝ) + 1)) M]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hharm : ∑ r ∈ range M, 1 / ((r : ℝ) + 1) ≤ 1 + Real.log ((M + 1 : ℕ) : ℝ) := by
    have h := harmonic_le_one_add_log M
    have hcast : ((harmonic M : ℚ) : ℝ) = ∑ r ∈ range M, 1 / ((r : ℝ) + 1) := by
      simp [harmonic, Rat.cast_sum, one_div]
    have hlog : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp
      · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
    rw [← hcast]; linarith
  have hsum := Finset.sum_le_sum hcr
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrefl] at hsum
  have hN0 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc _ ≤ ((M + 1 : ℕ) : ℝ) / 2 *
        (∑ r ∈ range M, 1 / ((r : ℝ) + 1) + ∑ r ∈ range M, 1 / ((r : ℝ) + 1)) +
        ((M + 1 : ℕ) : ℝ) := add_le_add hsum hc0
    _ ≤ ((M + 1 : ℕ) : ℝ) / 2 * (2 * (1 + Real.log ((M + 1 : ℕ) : ℝ))) +
        ((M + 1 : ℕ) : ℝ) := by
        gcongr
        linarith
    _ = _ := by ring

/-- Completion: a sum over a sub-interval `(u, v]` of `(N/2, N]` is at most `2 + log N` times
the largest twisted sum `Σ_{N/2 < n ≤ N} e(f(n) + β n)`. Proved. -/
private theorem hj0_complete (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) (u v : ℕ) (hu : N / 2 ≤ u) (hv : v ≤ N)
    (B : ℝ) (hB : ∀ β : ℝ, ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (f n + β * n)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc u v, eC (f n)‖ ≤ (2 + Real.log N) * B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Finset.Ioc u v ⊆ Finset.Ioc (N / 2) N := by
    intro m; simp only [Finset.mem_Ioc]; omega
  have hexp : (N : ℂ) * ∑ n ∈ Finset.Ioc u v, e (f n) =
      ∑ r ∈ range N, (∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))) *
        (∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)) := by
    have step1 : ∀ r : ℕ, (∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))) *
        (∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)) =
        ∑ n ∈ Finset.Ioc (N / 2) N, ∑ m ∈ Finset.Ioc u v,
          e (f n) * e (r * (((n : ℝ) - m) / N)) := by
      intro r
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      rw [mul_comm (e _) (e (f n) * _), mul_assoc, ← e_add]
      congr 2; field_simp; ring
    rw [Finset.sum_congr rfl (fun r _ => step1 r), Finset.sum_comm]
    have step2 : ∀ n ∈ Finset.Ioc (N / 2) N, ∑ r ∈ range N, ∑ m ∈ Finset.Ioc u v,
        e (f n) * e (r * (((n : ℝ) - m) / N)) =
        if n ∈ Finset.Ioc u v then (N : ℂ) * e (f n) else 0 := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.sum_comm]
      have h3 : ∀ m ∈ Finset.Ioc u v, ∑ r ∈ range N, e (f n) * e (r * (((n : ℝ) - m) / N)) =
          if n = m then (N : ℂ) * e (f n) else 0 := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [← Finset.mul_sum, hj0_ortho N hN n m (by omega) hn.2 (by omega) (by omega)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl step2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
      Finset.mul_sum]
  have hT : ∀ r : ℕ, ‖∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)‖ ≤ B := by
    intro r
    have := hB ((r : ℝ) / N)
    refine le_of_eq_of_le ?_ this
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hj0_eC_eq_e, ← e_add]; congr 1; ring
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hS : ∑ n ∈ Finset.Ioc u v, eC (f n) = ∑ n ∈ Finset.Ioc u v, e (f n) :=
    Finset.sum_congr rfl (fun n _ => hj0_eC_eq_e _)
  rw [hS]
  have key : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ ≤ N * (2 + Real.log N) * B := by
    have h1 : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ =
        ‖(N : ℂ) * ∑ n ∈ Finset.Ioc u v, e (f n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [h1, hexp]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ * B := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hT r) (norm_nonneg _)
      _ = (∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖) * B := by
          rw [Finset.sum_mul]
      _ ≤ (N * (2 + Real.log N)) * B := mul_le_mul_of_nonneg_right (hj0_coef_sum N hN u v hv) hB0
  have : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ ≤ N * ((2 + Real.log N) * B) := by
    linarith
  exact le_of_mul_le_mul_left this hNpos

/-- `2 + log N ≤ K exp(μ (log N)^p)` for all `N ≥ 1`, when `p, μ > 0`. Proved. -/
private theorem hj0_log_absorb (p μ : ℝ) (hp : 0 < p) (hμ : 0 < μ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      2 + Real.log N ≤ K * Real.exp (μ * Real.log N ^ p) := by
  have ho := (isLittleO_log_rpow_atTop hp).bound (show 0 < μ / 2 by linarith)
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tP : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp tL
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tL.eventually ho)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop 2)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (tP.eventually_ge_atTop (2 * Real.log 2 / μ))
  set N₀ := max (max N₁ N₂) (max N₃ 1)
  refine ⟨2 + Real.log N₀, ?_, fun N hN => ?_⟩
  · have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
    have := Real.log_nonneg this; linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hE1 : 1 ≤ Real.exp (μ * Real.log N ^ p) :=
    Real.one_le_exp (mul_nonneg hμ.le (Real.rpow_nonneg hlogN _))
  rcases lt_or_ge N N₀ with hlt | hge
  · have : Real.log N ≤ Real.log N₀ :=
      Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hlt.le)
    have h0 : 0 ≤ 2 + Real.log N₀ := by
      have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have := Real.log_nonneg this; linarith
    nlinarith
  · have g1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
    have g2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
    have g3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    set t := Real.log (N : ℝ) with ht
    have ht2 : 2 ≤ t := hN₂ N g2
    have hb := hN₁ N g1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
    have hlogt : Real.log t ≤ μ / 2 * t ^ p := le_trans (le_abs_self _) hb
    have h3 := hN₃ N g3
    rw [div_le_iff₀ hμ] at h3
    have hl2t : Real.log (2 + t) ≤ Real.log 2 + Real.log t := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hK1 : 1 ≤ 2 + Real.log N₀ := by
      have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have := Real.log_nonneg this; linarith
    calc 2 + t = Real.exp (Real.log (2 + t)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (μ * t ^ p) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (2 + Real.log N₀) * Real.exp (μ * t ^ p) := by
          have := Real.exp_pos (μ * t ^ p); nlinarith

end Hj0Completion


/-- The dyadic sum of Theorem 2 keeps its saving with an arbitrary linear twist
when written with the open lower endpoint of Lemma 10. -/
private theorem hj0_twisted_double_block (γ c C : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hc0 : 0 < c) (hc1 : c < 1) (hC0 : 0 < C) (hC1 : C < γ - 1) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
      F γ (2 * N) ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
        ‖∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)‖ ≤
          A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  let θ := min (1 / 4 : ℝ) ((γ - 1 - C) / (2 * γ))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθ1 : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθC : 1 + C < γ * (1 - θ) := by
    have hm : θ ≤ (γ - 1 - C) / (2 * γ) := min_le_right _ _
    have hγθ : γ * θ ≤ (γ - 1 - C) / 2 := by
      calc γ * θ ≤ γ * ((γ - 1 - C) / (2 * γ)) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
        _ = (γ - 1 - C) / 2 := by
          have : γ ≠ 0 := by linarith
          field_simp
    nlinarith
  have hd1 : 1 / (1 - θ / 2) < 1 / (1 - θ) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hd2 : 1 / (1 - θ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hd3 : 0 < 1 / (1 - θ / 2) := div_pos one_pos (by linarith)
  have hδ0 : 0 < deltaK c θ := by
    unfold deltaK
    have : 0 < 1 / (1 - θ) - 1 / (1 - θ / 2) := by linarith
    have : 0 < 1 - c := by linarith
    positivity
  have hδ1 : deltaK c θ < 1 := by
    unfold deltaK
    have : (1 - c) * (1 / (1 - θ) - 1 / (1 - θ / 2)) < 2 := by nlinarith
    nlinarith
  obtain ⟨B, d, hB, hd, hK⟩ := hj0_bound_affine_twist_of_lemma10
    U1539.lemma10 θ (θ / 2) (3 / 4) (deltaK c θ)
    hδ0 hδ1 (by linarith) (by linarith) (by linarith) (by norm_num)
  obtain ⟨-, -, -, -, -, h16a, h16b⟩ := section8_derivative_inputs
  obtain ⟨N₀, hN₀⟩ := classMembership_of_leaves h16a h16b γ c C θ
    h1 h2 hc0 hc1 hC0 hC1 hθ0 hθ1 hθC
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNreal
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr h1)).comp hlog
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hpow.eventually_ge_atTop (2 / (9 * deltaK c θ)))
  let T := max N₀ (max N₁ 2)
  obtain ⟨B₀, hB₀⟩ := leaf_T2_small γ (d / 100) T
  refine ⟨d / 100, max B₀ B, by positivity, hB.trans_le (le_max_right _ _), ?_⟩
  intro N hN α hlo hhi β
  have hF : 0 < F γ (2 * N) ^ (-c) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hE : 0 ≤ (N : ℝ) * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  by_cases hbig : T ≤ N
  · have hlarge (a b : ℝ) (ha : 0 < a) (haLo : F γ (2 * N) ^ (-c) ≤ a)
        (haHi : a ≤ F γ N ^ C) :
        ‖∑ n ∈ Ioc N (2 * N), eC (a * F γ n + b * n)‖ ≤
          max B₀ B * N * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) := by
      have hn₀ : N₀ ≤ N := (le_max_left _ _).trans hbig
      have hn₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
      have hn₂ : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
      obtain ⟨hc, hk, hku⟩ := hN₀ N hn₀ a ha haLo haHi
      have hbudget : 2 ≤ deltaK c θ * (kN γ N : ℝ) := by
        have hpowN := hN₁ N hn₁
        change 2 / (9 * deltaK c θ) ≤ Real.log N ^ (γ - 1) at hpowN
        have hlog := (div_le_iff₀ (by positivity : 0 < 9 * deltaK c θ)).mp hpowN
        have hklo : 9 * Real.log N ^ (γ - 1) ≤ (kN γ N : ℝ) := by
          unfold kN
          push_cast
          exact (Nat.lt_floor_add_one _).le
        nlinarith [mul_le_mul_of_nonneg_left hklo hδ0.le]
      have hbound := hK N hN (fun x => a * F γ x) (kN γ N) hc hbudget b 0
      simp only [add_zero] at hbound
      refine hbound.trans ?_
      have hconv := leaf_T2_conv γ d h1 hd N hn₂ (kN γ N) hk hku
      calc
        B * (N : ℝ) ^ (1 - d / (kN γ N : ℝ) ^ 2) ≤
            B * ((N : ℝ) * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ))) :=
          mul_le_mul_of_nonneg_left hconv hB.le
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE
    rcases le_or_gt 0 α with hα | hα
    · rw [abs_of_nonneg hα] at hlo hhi
      exact hlarge α β (hF.trans_le hlo) hlo hhi
    · rw [abs_of_neg hα] at hlo hhi
      have heq : (∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)) =
          (starRingEnd ℂ) (∑ n ∈ Ioc N (2 * N), eC ((-α) * F γ n + (-β) * n)) := by
        rw [map_sum]
        apply sum_congr rfl
        intro n _
        rw [← eC_neg]
        congr 1
        ring
      rw [heq, Complex.norm_conj]
      exact hlarge (-α) (-β) (neg_pos.mpr hα) hlo hhi
  · calc
      _ ≤ ∑ n ∈ Ioc N (2 * N), ‖eC (α * F γ n + β * n)‖ := norm_sum_le _ _
      _ ≤ (N : ℝ) + 1 := by
        simp only [norm_eC, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc,
          show 2 * N - N = N by omega]
        linarith
      _ ≤ B₀ * N * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) :=
        hB₀ N hN (lt_of_not_ge hbig)
      _ ≤ _ := by
        simp only [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE

/-- The dyadic bound with an arbitrary linear twist on the upper half of
the first N integers. This is the common completion input in the parity routes. -/
private theorem hj0_twisted_half_block (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
          ‖∑ n ∈ Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc0 hc1 hC0 hC1
  let c' := (1 + c) / 2
  let C' := (γ - 1 + C) / 2
  have hc'0 : 0 < c' := by dsimp [c']; linarith
  have hc'1 : c' < 1 := by dsimp [c']; linarith
  have hc' : c < c' := by dsimp [c']; linarith
  have hC'0 : 0 < C' := by dsimp [C']; linarith
  have hC'1 : C' < γ - 1 := by dsimp [C']; linarith
  have hC' : C < C' := by dsimp [C']; linarith
  obtain ⟨κ, A, hκ, hA, hbound⟩ :=
    hj0_twisted_double_block γ c' C' h1 h2 hc'0 hc'1 hC'0 hC'1
  let t := max (c / c') (C / C')
  have ht0 : 0 < t := (div_pos hc0 hc'0).trans_le (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by rwa [div_lt_one hc'0]) (by rwa [div_lt_one hC'0])
  let p := (1 + t) / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hpHalf : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have htp : t ≤ p ^ γ := by
    have hP2 : t ≤ p ^ (2 : ℕ) := by
      dsimp [p]
      nlinarith [sq_nonneg (1 - t)]
    refine hP2.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by norm_num; linarith)
  have hcp : c ≤ c' * p ^ γ := by
    have ht' : c / c' ≤ t := le_max_left _ _
    simpa only [mul_comm] using (div_le_iff₀ hc'0).mp (ht'.trans htp)
  have hCp : C ≤ C' * p ^ γ := by
    have ht' : C / C' ≤ t := le_max_right _ _
    simpa only [mul_comm] using (div_le_iff₀ hC'0).mp (ht'.trans htp)
  have hq : 0 < 3 - 2 * γ := by linarith
  have hq1 : 3 - 2 * γ ≤ 1 := by linarith
  have hpq : (1 / 2 : ℝ) ≤ p ^ (3 - 2 * γ) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (3 - 2 * γ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hq1)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hpHalf hq.le
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (sub_pos.mpr hp1)).comp hNreal).eventually_ge_atTop 3)
  obtain ⟨N₁, hN₁⟩ := leaf_T2_large_one γ (κ / 2) h1 h2
  let T := max N₀ (max N₁ 2)
  obtain ⟨A₀, hA₀⟩ := leaf_T2_small γ (κ / 2) T
  refine ⟨κ / 2, max A₀ (A + 1), half_pos hκ, (by positivity : 0 ≤ A + 1).trans
    (le_max_right _ _), ?_⟩
  intro N hN α hlo hhi β
  let e := Real.exp (-(κ / 2) * Real.log N ^ (3 - 2 * γ))
  have he : 0 ≤ (N : ℝ) * e := by unfold e; positivity
  let f : ℕ → ℂ := fun n => eC (α * F γ n + β * n)
  let M := N / 2
  have hCard (u v : ℕ) : ‖∑ n ∈ Ioc u v, f n‖ ≤ ((v - u : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [f, norm_eC, Nat.card_Ioc]
  change ‖∑ n ∈ Ioc M N, f n‖ ≤ max A₀ (A + 1) * N * e
  by_cases hbig : T ≤ N
  · have hn₀ : N₀ ≤ N := (le_max_left _ _).trans hbig
    have hn₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
    have hn₂ : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
    have hm : 1 ≤ M := by dsimp [M]; omega
    have hmN : M ≤ 2 * M := by omega
    have htwo : 2 * M ≤ N := by dsimp [M]; omega
    have hlast : N - 2 * M ≤ 1 := by dsimp [M]; omega
    have hmR : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hR : (N : ℝ) ^ p ≤ M := by
      have hpN := hN₀ N hn₀
      change (3 : ℝ) ≤ (N : ℝ) ^ (1 - p) at hpN
      have heq : (N : ℝ) ^ p * (N : ℝ) ^ (1 - p) = N := by
        rw [← Real.rpow_add hNp]
        simp
      have h3 : (N : ℝ) ≤ 3 * (M : ℝ) := by
        exact_mod_cast (show N ≤ 3 * M by dsimp [M]; omega)
      have hmul := mul_le_mul_of_nonneg_left hpN (Real.rpow_nonneg hNp.le p)
      rw [heq] at hmul
      linarith
    have h2M : (M : ℝ) ≤ 2 * (M : ℝ) := by linarith [(show (0 : ℝ) ≤ M by positivity)]
    have hpM := hj0_log_power_le_of_rpow_le N M p γ hN1 hp0.le (by linarith) hR
    have hp2M := hj0_log_power_le_of_rpow_le N (2 * (M : ℝ)) p γ hN1
      hp0.le (by linarith) (hR.trans h2M)
    have hAlphaLo : F γ (2 * (M : ℝ)) ^ (-c') ≤ |α| := by
      refine le_trans ?_ hlo
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg hlogN γ)
      have h₂ := mul_le_mul_of_nonneg_left hp2M hc'0.le
      nlinarith only [h₁, h₂]
    have hAlphaHi : |α| ≤ F γ M ^ C' := by
      refine hhi.trans ?_
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hlogN γ)
      have h₂ := mul_le_mul_of_nonneg_left hpM hC'0.le
      nlinarith only [h₁, h₂]
    have hdecay : Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) ≤ e := by
      apply Real.exp_le_exp.mpr
      have h₁ := hj0_log_power_le_of_rpow_le N M p (3 - 2 * γ) hN1 hp0.le hq.le hR
      have h₂ := mul_le_mul_of_nonneg_right hpq (Real.rpow_nonneg hlogN (3 - 2 * γ))
      have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) hκ.le
      linarith
    have hRate : A * (M : ℝ) * Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) ≤ A * N * e := by
      refine mul_le_mul (by gcongr) hdecay (Real.exp_pos _).le (by positivity)
    have h1e : (1 : ℝ) ≤ N * e := hN₁ N hn₁
    rw [← sum_Ioc_consecutive f hmN htwo]
    calc
      _ ≤ ‖∑ n ∈ Ioc M (2 * M), f n‖ + ‖∑ n ∈ Ioc (2 * M) N, f n‖ := norm_add_le _ _
      _ ≤ A * (M : ℝ) * Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) + 1 := by
        exact add_le_add (hbound M hm α hAlphaLo hAlphaHi β)
          ((hCard _ _).trans (by exact_mod_cast hlast))
      _ ≤ (A + 1) * N * e := by linarith [hRate, h1e]
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right A₀ (A + 1)) he
  · calc
      _ ≤ ((N - M : ℕ) : ℝ) := hCard _ _
      _ ≤ (N : ℝ) + 1 := by
        have : ((N - M : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N M
        linarith
      _ ≤ A₀ * N * e := hA₀ N hN (lt_of_not_ge hbig)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left A₀ (A + 1)) he


/-- The full frequency range of the upper half bound transfers to every
subinterval of that half by finite Fourier completion. -/
private theorem hj0_upper_subblock_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C →
          ‖∑ n ∈ Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc hc1 hC hCγ
  obtain ⟨κ, A, hκ, hA, hTw⟩ := hj0_twisted_half_block γ h1 h2 c C hc hc1 hC hCγ
  obtain ⟨K, hK1, hK⟩ := hj0_log_absorb (3 - 2 * γ) (κ / 2) (by linarith) (half_pos hκ)
  refine ⟨κ / 2, K * A, half_pos hκ, by positivity, fun N hN u v hu hv α hlo hhi => ?_⟩
  have hc₁ := hj0_complete N hN (fun n => α * F γ n) u v hu hv
    (A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) (fun β => hTw N hN α hlo hhi β)
  refine hc₁.trans ?_
  have hexp : Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ)) *
      Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) =
      Real.exp (-(κ / 2) * Real.log N ^ (3 - 2 * γ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (K * Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ))) *
          (A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) :=
        mul_le_mul_of_nonneg_right (hK N hN) (by positivity)
    _ = K * A * N * (Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ)) *
          Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) := by ring
    _ = _ := by rw [hexp]


/-- Private bookkeeping helpers for the reduction to the upper block. -/
private theorem hj0_eventually_le_log_rpow (p s M : ℝ) (hp : 0 < p) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ s * Real.log N ^ p := by
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop (M / s))
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  rw [div_le_iff₀ hs] at this
  linarith

/-- `F(N)^r = exp(r (log N)^γ)`. -/
private theorem hj0_F_rpow (γ r : ℝ) (N : ℕ) : F γ N ^ r = Real.exp (r * Real.log N ^ γ) := by
  rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F, ← Real.exp_mul]; ring_nf

/-- `ℰ^r = exp(r κ (log N)^(3 - 2γ))`. -/
private theorem hj0_calE_rpow (γ κ r : ℝ) (N : ℕ) :
    calE γ κ N ^ r = Real.exp (r * (κ * Real.log N ^ (3 - 2 * γ))) := by
  rw [LeanLab.ExceptionalSet.U1539.calE, ← Real.exp_mul]; ring_nf

/-- The bookkeeping of the reduction, proved. Given Theorem 2 on sub-blocks, for a fixed
sub-block `(u N, v N]` of `(N/2, N]`, a lower range `F(N)^(δ - 1) < |β|` and an upper range
`|β| ≤ m ℰ^p` or `|β| ≤ m X^δ`, the bound `N ℰ^(-q)` holds for small `κ`. Here the upper range is
encoded by its logarithm `log m + w` with `w ≤ (C'/2) (log N)^γ`. -/
private theorem hj0_reduce (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) (m : ℝ) (hm : 0 < m)
    (W : ℝ → ℝ → ℕ → ℝ)
    (hW : ∀ δ κ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ → κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      W δ κ N ≤ ((γ - 1) / 4) * Real.log N ^ γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ m * Real.exp (W δ κ N) →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC (β * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-q) := by
  have hγ : 0 < γ - 1 := by linarith
  refine ⟨(γ - 1) / 4, by linarith, fun δ hδ hδ0 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  set C' : ℝ := (γ - 1) / 2 with hC'
  obtain ⟨κ', A, hκ', hA, hB⟩ := hT (1 - δ) C' (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨min (κ' / 4) ((γ - 1) / 16), lt_min (by linarith) (by linarith),
    fun κ hκ hκ0 => ?_⟩
  have hκa : κ ≤ κ' / 4 := hκ0.trans (min_le_left _ _)
  have hκb : κ ≤ (γ - 1) / 16 := hκ0.trans (min_le_right _ _)
  obtain ⟨Na, hNa⟩ := hj0_eventually_le_log_rpow (3 - 2 * γ) (κ' / 2) (Real.log (max A 1))
    (by linarith) (by linarith)
  obtain ⟨Nb, hNb⟩ := hj0_eventually_le_log_rpow γ ((γ - 1) / 4) (Real.log m)
    (by linarith) (by linarith)
  refine ⟨max (max Na Nb) 3, fun N hN β hlo hhi => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL : 0 ≤ L := Real.rpow_nonneg hL0 _
  set G : ℝ := Real.log N ^ γ with hGdef
  -- lower range
  have hlow : F γ N ^ (-(1 - δ)) ≤ |β| := by
    have : (-(1 - δ)) = δ - 1 := by ring
    rw [this]; exact hlo.le
  -- upper range
  have hup : |β| ≤ F γ N ^ C' := by
    refine hhi.trans ?_
    rw [hj0_F_rpow]
    have hw := hW δ κ hδ hδ0 hκ hκb N hN2
    have hmm := hNb N hNb'
    calc m * Real.exp (W δ κ N) = Real.exp (Real.log m + W δ κ N) := by
          rw [Real.exp_add, Real.exp_log hm]
      _ ≤ Real.exp (C' * G) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hC']; linarith
  have hmain := hB N (by omega) (u N) (v N) (hu N) (hv N) β hlow hup
  refine hmain.trans ?_
  -- absorption
  have hA1 : A ≤ Real.exp ((κ' / 2) * L) := by
    have h := hNa N hNa'
    calc A ≤ max A 1 := le_max_left _ _
      _ = Real.exp (Real.log (max A 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp ((κ' / 2) * L) := Real.exp_le_exp.mpr h
  rw [hj0_calE_rpow]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc A * N * Real.exp (-κ' * L) ≤ Real.exp ((κ' / 2) * L) * N * Real.exp (-κ' * L) := by
        gcongr
    _ = N * Real.exp (-(κ' / 2) * L) := by
        rw [mul_comm (Real.exp _) (N : ℝ), mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N * Real.exp (-q * (κ * L)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNn
        have : q * κ ≤ κ' / 2 := by nlinarith
        nlinarith

/-- `1 ≤ log N` for `N ≥ 3`. -/
private theorem hj0_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The upper range `X^δ`, proved. -/
private theorem hj0_W_F (γ : ℝ) (h1 : 1 < γ) : ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N → δ * Real.log N ^ γ ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ hδ _ _ N hN
  exact mul_le_mul_of_nonneg_right hδ.le
    (Real.rpow_nonneg (by linarith [hj0_one_le_log hN]) _)

/-- The upper range `ℰ^p`, `p ≤ 2`, proved. -/
private theorem hj0_W_E (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      p * (κ * Real.log N ^ (3 - 2 * γ)) ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ _ hκ hκb N hN
  have hl := hj0_one_le_log hN
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have hpk : p * κ ≤ (γ - 1) / 4 := by nlinarith
  have hpk0 : 0 ≤ p * κ := by positivity
  calc p * (κ * Real.log N ^ (3 - 2 * γ)) = (p * κ) * Real.log N ^ (3 - 2 * γ) := by ring
    _ ≤ (p * κ) * Real.log N ^ γ := mul_le_mul_of_nonneg_left hLG hpk0
    _ ≤ ((γ - 1) / 4) * Real.log N ^ γ :=
        mul_le_mul_of_nonneg_right hpk (by linarith [hL0, hLG])

/-- The upper block `(3N/4, N]` as a filter of `(N/2, N]`. -/
private theorem hj0_upper_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) = Finset.Ioc (3 * N / 4) N := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

/-- The lower block `(N/2, 3N/4]` as a filter of `(N/2, N]`. -/
private theorem hj0_lower_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) = Finset.Ioc (N / 2) (3 * N / 4) := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega


/-- LEAF: P0082 Theorem 2 on page 354, applied on the upper block
`3 N / 4 < n ≤ N` with `c = 3 δ`: for `X ^ (δ - 1) < |β| ≤ 2 X ^ δ` the plain sum
`∑ e(β F(n))` over the block is at most `N exp(-K (log N) ^ (3 - 2 γ))`, and
taking `κ` at most a fixed fraction of `K` this is at most `N E ^ (-2)`.
The block is a subinterval of the dyadic range of Theorem 2; the Karacuba
estimate Lemma 10 on page 370 that proves Theorem 2 holds uniformly over
subintervals. Class HARD, a cited analytic theorem. -/
theorem feed1122_high_j0_theorem2_block (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ) := by
  obtain ⟨δ₀, hδ₀, H⟩ := hj0_reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (hj0_upper_subblock_theorem2 γ h1 h2) 2 (by norm_num)
    le_rfl 2 (by norm_num) (fun δ _ N => δ * Real.log N ^ γ) (hj0_W_F γ h1)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 β hlo hhi => ?_⟩
  rw [hj0_upper_block]
  refine hN N hN0 β hlo ?_
  rw [← hj0_F_rpow]
  exact hhi

/-- Private transplant of P0082 Lemma 4 at `α = 1` from `U1539.lemma4`. -/
private theorem hj0_lemma4_unit_upper (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ := by
  obtain ⟨κ, B, hκ, hB⟩ := U1539.lemma4 γ h1 h2
  refine ⟨κ, hκ, fun k hk hkK => ⟨max B 0, le_max_right _ _, 2,
    fun N hN z₁ z₂ hz1 hz12 hz2 => ?_⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hEinv : 0 ≤ (calE γ k N)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  have hexp : Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤ (calE γ k N)⁻¹ := by
    unfold U1539.calE
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hC : 0 ≤ max B 0 := le_max_right _ _
  rcases eq_or_lt_of_le hz12 with heq | hlt
  · subst heq
    have hempty : (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₁) = ∅ :=
      Finset.filter_false_of_mem (fun n _ hn => lt_irrefl _ (lt_of_le_of_lt hn.1 hn.2))
    rw [hempty, Finset.card_empty, Nat.cast_zero, sub_self, zero_mul, zero_add]
    positivity
  · have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hF1 : 1 < F γ N := by
      unfold BrudernPerelli1998.F
      exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlog γ)
    have hF : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ)| := by
      rw [abs_one]; exact Real.rpow_lt_one_of_one_lt_of_neg hF1 (by norm_num)
    have hb := hB N hN1 1 hF (le_of_eq abs_one) z₂ z₁ hz1 hlt hz2
    simp only [one_mul] at hb
    have hup := (abs_le.mp hb).2
    have h3 : B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) ≤
        max B 0 * N * (calE γ k N)⁻¹ := by
      have hBm : B * N ≤ max B 0 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN0
      have hpos : 0 ≤ Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := (Real.exp_pos _).le
      calc B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))
          ≤ max B 0 * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) :=
            mul_le_mul_of_nonneg_right hBm hpos
        _ ≤ max B 0 * N * (calE γ k N)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hC hN0)
    have h4 : (z₂ - z₁) * N / 2 ≤ (z₂ - z₁) * N := by
      have : 0 ≤ (z₂ - z₁) * N := mul_nonneg (by linarith) hN0
      linarith
    linarith

/-- The parity smoothing error on an arbitrary block `B`. -/
private theorem hj0_smoothing_block (γ : ℝ) (B : Finset ℕ) (t Δ : ℝ) (ψ : ℝ → ℝ)
    (hψ01 : ∀ β : ℝ, 0 ≤ ψ β ∧ ψ β ≤ 1)
    (hψ0 : ∀ β : ℝ, 1 / 2 ≤ Int.fract β → ψ β = 0)
    (hψ1 : ∀ β : ℝ, Δ / 4 ≤ Int.fract β → Int.fract β ≤ 1 / 2 - Δ / 4 → ψ β = 1) :
    ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) -
      ∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)‖ ≤
      ((B.filter (fun n : ℕ =>
        (0 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < Δ / 4) ∨
        (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * F γ n) ∧
          Int.fract (1 / 2 * F γ n) < 1 / 2))).card : ℝ) := by
  classical
  have hP : (∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) =
      ∑ n ∈ B, ((if Even (nu γ n) then (1 : ℝ) else 0 : ℝ) : ℂ) * eC (t * F γ n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have h0 : nu γ n + (0 : ℤ) = nu γ n := by ring
    rw [h0]
    split_ifs <;> simp
  rw [hP, ← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [← sub_mul, norm_mul, U1539.norm_eC, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  set u := Int.fract (1 / 2 * F γ n) with hu
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hev : Even (nu γ n) ↔ u < 1 / 2 := by
    rw [hu]; exact even_floor_iff_l9 (F γ n)
  obtain ⟨hp0, hp1⟩ := hψ01 (1 / 2 * F γ n)
  by_cases hbad : (0 ≤ u ∧ u < Δ / 4) ∨ (1 / 2 - Δ / 4 ≤ u ∧ u < 1 / 2)
  · rw [if_pos hbad]
    push_cast
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [if_neg hbad]
    push_neg at hbad
    push_cast
    by_cases hhalf : 1 / 2 ≤ u
    · have hne : ¬ Even (nu γ n) := fun h => by linarith [hev.mp h]
      rw [if_neg hne, hψ0 _ hhalf]; simp
    · push_neg at hhalf
      have hlo : Δ / 4 ≤ u := hbad.1 hu0
      have hle : u ≤ 1 / 2 - Δ / 4 := by
        by_contra h
        push_neg at h
        linarith [hbad.2 h.le]
      rw [if_pos (hev.mpr hhalf), hψ1 _ hlo hle]; simp

/-- Display 41 on an arbitrary block `B`. -/
private theorem hj0_expansion_block (γ : ℝ) (B : Finset ℕ) (t : ℝ) (ψ : ℝ → ℝ) (c : ℤ → ℂ)
    (hser : ∀ β : ℝ, HasSum (fun h : ℤ => c h * eC (h * β)) (ψ β : ℂ)) :
    HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n))
      (∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)) := by
  have hsum := hasSum_sum (s := B)
    (fun n _ => (hser (1 / 2 * F γ n)).mul_right (eC (t * F γ n)))
  convert hsum using 1
  funext h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_assoc, ← DQLemma9.eC_add_l9]
  congr 2
  ring

/-- Truncated display 41 on an arbitrary block `B`. -/
private theorem hj0_truncated_block (γ : ℝ) (B : Finset ℕ) (N : ℕ) (hBcard : B.card ≤ N)
    (t Δ : ℝ) (hΔ0 : 0 < Δ) (c : ℤ → ℂ) (T : ℂ)
    (hT : HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n)) T)
    (hc0 : ∀ h : ℤ, ‖c h‖ ≤ 1 / 2)
    (hc : ∀ h : ℤ, h ≠ 0 → ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2))
    (K : ℕ) (Mb : ℝ)
    (hsmall : ∀ h : ℤ, |h| ≤ (K : ℤ) →
      ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖ ≤ Mb) :
    ‖T‖ ≤ (N : ℝ) * (41 / 100 / Δ) * (2 / ((K : ℝ) + 1 / 2)) +
      Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
  classical
  set g : ℤ → ℂ := fun h => c h * ∑ n ∈ B, eC ((t + h / 2) * F γ n) with hg
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) K with hS
  have hmem : ∀ h : ℤ, h ∈ S ↔ |h| ≤ (K : ℤ) := by
    intro h; rw [hS, Finset.mem_Icc, abs_le]
  have hgS : HasSum (fun h => if h ∈ S then g h else 0) (∑ h ∈ S, g h) := by
    have : HasSum (fun h => if h ∈ S then g h else 0)
        (∑ b ∈ S, (if b ∈ S then g b else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun b hb => by simp [hb])
    convert this using 1
    exact Finset.sum_congr rfl (fun h hh => by simp [hh])
  obtain ⟨hsum2, htail2⟩ := DQLemma9.leaf_inv_sq_tail_l9 K
  obtain ⟨hsum0, htail0⟩ := DQLemma9.leaf_inv_sq_tail_l9 0
  have hΦ : ∀ h : ℤ, ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖ ≤ (N : ℝ) := fun h => by
    calc ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖
        ≤ ∑ n ∈ B, ‖eC ((t + h / 2) * F γ n)‖ := norm_sum_le _ _
      _ = (B.card : ℝ) := by simp [U1539.norm_eC]
      _ ≤ (N : ℝ) := by exact_mod_cast hBcard
  have hA : 0 ≤ 41 / 100 / Δ := by positivity
  have htail : ‖T - ∑ h ∈ S, g h‖ ≤
      (N : ℝ) * (41 / 100 / Δ) * ∑' h : ℤ, (if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) := by
    have hb := (hsum2.hasSum.mul_left (((N : ℝ)) * (41 / 100 / Δ)))
    refine (hT.sub hgS).norm_le_of_bounded hb (fun h => ?_)
    by_cases hh : h ∈ S
    · simp only [if_pos hh, sub_self, norm_zero]
      have := (hmem h).mp hh
      rw [if_neg (not_lt.mpr this)]; simp
    · simp only [if_neg hh, sub_zero]
      have hK : (K : ℤ) < |h| := lt_of_not_ge (fun h' => hh ((hmem h).mpr h'))
      rw [if_pos hK]
      have hne : h ≠ 0 := by
        rintro rfl; simp at hK; omega
      rw [hg, norm_mul]
      have hc' := hc h hne
      have hpos : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
      calc ‖c h‖ * ‖∑ n ∈ B, eC ((t + h / 2) * F γ n)‖
          ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) * (N : ℝ) :=
            mul_le_mul hc' (hΦ h) (norm_nonneg _) (by positivity)
        _ = (N : ℝ) * (41 / 100 / Δ) * (1 / (h : ℝ) ^ 2) := by field_simp
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hsmall 0 (by simp))
  have hmain : ‖∑ h ∈ S, g h‖ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
    have h1 : ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h hh => ?_))
      rw [hg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hsmall h ((hmem h).mp hh)) (norm_nonneg _)
    have h2 : ∑ h ∈ S, ‖c h‖ ≤ ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      by_cases h0 : h = 0
      · subst h0; simpa using hc0 0
      · have hpos : ((0 : ℕ) : ℤ) < |h| := by simpa using h0
        rw [if_neg h0, if_pos hpos, zero_add]
        have hpos' : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
        calc ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) := hc h h0
          _ = 41 / 100 / Δ * (1 / (h : ℝ) ^ 2) := by field_simp
    have h3 : ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) ≤
        1 / 2 + 41 / 100 / Δ * 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      have h0S : (0 : ℤ) ∈ S := (hmem 0).mpr (by simp)
      rw [if_pos h0S]
      have hle : ∑ h ∈ S, (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) ≤ 4 := by
        refine (hsum0.sum_le_tsum S (fun h _ => ?_)).trans ?_
        · split_ifs <;> positivity
        · calc _ ≤ 2 / (((0 : ℕ) : ℝ) + 1 / 2) := htail0
            _ = 4 := by norm_num
      have := mul_le_mul_of_nonneg_left hle hA
      linarith
    calc ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := h1
      _ = Mb * ∑ h ∈ S, ‖c h‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := mul_le_mul_of_nonneg_left (h2.trans h3) hMb
  have htail' := mul_le_mul_of_nonneg_left htail2 (by positivity : (0 : ℝ) ≤ N * (41 / 100 / Δ))
  calc ‖T‖ = ‖(T - ∑ h ∈ S, g h) + ∑ h ∈ S, g h‖ := by ring_nf
    _ ≤ ‖T - ∑ h ∈ S, g h‖ + ‖∑ h ∈ S, g h‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Ramp sets under `y ↦ y / 2` land in the boundary bands of `Int.fract y`. -/
private theorem hj0_bad_fract (Δ y : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hb : (0 ≤ Int.fract (1 / 2 * y) ∧ Int.fract (1 / 2 * y) < Δ / 4) ∨
      (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * y) ∧ Int.fract (1 / 2 * y) < 1 / 2)) :
    Int.fract y < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract y := by
  set u := Int.fract (1 / 2 * y) with hu
  set m := ⌊1 / 2 * y⌋ with hm
  have hy : y = 2 * (m : ℝ) + 2 * u := by
    rw [hu, hm, Int.fract]; ring
  have h2u0 : 0 ≤ 2 * u := by
    have := Int.fract_nonneg (1 / 2 * y); rw [← hu] at this; linarith
  have h2u1 : 2 * u < 1 := by
    rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hfloor : ⌊y⌋ = 2 * m := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hy]
  have hfract : Int.fract y = 2 * u := by
    rw [Int.fract, hfloor]; rw [hy]; push_cast; ring
  rw [hfract]
  rcases hb with ⟨_, h⟩ | ⟨h, _⟩
  · left; linarith
  · right; linarith

/-- Numeric absorption for the parity removal bound. -/
private theorem hj0_parity_absorption (N E C4 Δ K : ℝ) (hN : 0 ≤ N) (hE : 1 ≤ E)
    (hE6 : 5 + 2 * C4 ≤ E ^ ((1 : ℝ) / 6))
    (hΔ : Δ = E⁻¹) (hK : E ^ 2 / 2 ≤ K + 1 / 2) :
    (Δ * N + 2 * C4 * N * E⁻¹) +
      ((N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) +
        (N * E ^ (-(2 : ℝ))) * (1 / 2 + 41 / 100 / Δ * 4)))
      ≤ N * E ^ (-(5 / 6 : ℝ)) := by
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hE2 : 0 < E ^ 2 := by positivity
  have hKpos : 0 < K + 1 / 2 := by linarith [hE2]
  have hKinv : 1 / (K + 1 / 2) ≤ 2 / E ^ 2 := by
    rw [div_le_div_iff₀ hKpos hE2]
    nlinarith
  have hKinv' : (K + 1 / 2)⁻¹ ≤ 2 * (E ^ 2)⁻¹ := by
    simpa [one_div, div_eq_mul_inv] using hKinv
  have hΔinv : Δ⁻¹ = E := by rw [hΔ]; exact inv_inv E
  have h6eq : 41 / 100 / Δ * 4 = (41 / 25 : ℝ) * E := by
    rw [div_eq_mul_inv, hΔinv]; ring
  have h5 : N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) ≤ (41 / 25 : ℝ) * N * E⁻¹ := by
    have hAux : 41 / 100 / Δ = (41 / 100 : ℝ) * E := by
      rw [div_eq_mul_inv, hΔinv]
    have hB : 2 / (K + 1 / 2) ≤ 4 / E ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc 2 * (K + 1 / 2)⁻¹ ≤ 2 * (2 * (E ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hKinv' (by norm_num)
        _ = 4 * (E ^ 2)⁻¹ := by ring
    calc N * (41 / 100 / Δ) * (2 / (K + 1 / 2))
        = N * ((41 / 100 : ℝ) * E) * (2 / (K + 1 / 2)) := by rw [hAux]
      _ ≤ N * ((41 / 100 : ℝ) * E) * (4 / E ^ 2) := by
            apply mul_le_mul_of_nonneg_left hB
            positivity
      _ = (41 / 25 : ℝ) * N * E⁻¹ := by
            field_simp [hE0.ne']; ring
  have h7 : (N * E ^ (-(2 : ℝ))) * (1 / 2 + (41 / 25) * E) ≤
      (1 / 2 + 41 / 25) * N * E⁻¹ := by
    have hEeq : E ^ (-(2 : ℝ)) * E = E⁻¹ := by
      rw [show (-(2 : ℝ)) = (-(1 : ℝ)) + (-(1 : ℝ)) by norm_num,
        Real.rpow_add hE0, Real.rpow_neg_one]
      field_simp
    have hEm2_le : E ^ (-(2 : ℝ)) ≤ E⁻¹ := by
      rw [← hEeq]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hE0.le _) hE
    have hcalc : (N * E ^ (-(2 : ℝ))) * (1 / 2 + (41 / 25) * E) =
        N * (E ^ (-(2 : ℝ)) * (1 / 2)) + (N * E ^ (-(2 : ℝ)) * E) * (41 / 25) := by ring
    rw [hcalc]
    have hEeqN : N * E ^ (-(2 : ℝ)) * E = N * E⁻¹ := by
      rw [mul_assoc, hEeq]
    rw [hEeqN]
    have h1 : N * (E ^ (-(2 : ℝ)) * (1 / 2)) ≤ N * (E⁻¹ * (1 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply mul_le_mul_of_nonneg_right hEm2_le (by norm_num)
    have h2 : N * (E⁻¹ * (1 / 2)) + (N * E⁻¹) * (41 / 25) =
        (1 / 2 + 41 / 25) * N * E⁻¹ := by ring
    linarith
  have htotal : (Δ * N + 2 * C4 * N * E⁻¹) +
      (N * (41 / 100 / Δ) * (2 / (K + 1 / 2)) +
        (N * E ^ (-(2 : ℝ))) * (1 / 2 + 41 / 100 / Δ * 4))
      ≤ N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹ := by
    rw [h6eq, hΔ]
    have h5' := h5
    rw [hΔ] at h5'
    linarith [h5', h7]
  have hcomb : N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹
      = (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹ := by ring
  have hcoef : (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) ≤ 5 + 2 * C4 := by linarith
  have hEinv_nonneg : 0 ≤ E⁻¹ := inv_nonneg.mpr hE0.le
  have h10 : (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹
      ≤ (5 + 2 * C4) * N * E⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hN hEinv_nonneg)
    calc (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * N * E⁻¹
        = (1 + 2 * C4 + (41 / 25 : ℝ) + (1 / 2 + 41 / 25)) * (N * E⁻¹) := by ring
      _ ≤ (5 + 2 * C4) * (N * E⁻¹) := h
      _ = (5 + 2 * C4) * N * E⁻¹ := by ring
  have h11 : (5 + 2 * C4) * N * E⁻¹ ≤ E ^ ((1 : ℝ) / 6) * N * E⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hE6 (mul_nonneg hN hEinv_nonneg)
    calc (5 + 2 * C4) * N * E⁻¹ = (5 + 2 * C4) * (N * E⁻¹) := by ring
      _ ≤ E ^ ((1 : ℝ) / 6) * (N * E⁻¹) := h
      _ = E ^ ((1 : ℝ) / 6) * N * E⁻¹ := by ring
  have h12 : E ^ ((1 : ℝ) / 6) * N * E⁻¹ = N * E ^ (-(5 / 6 : ℝ)) := by
    have hsplit : E ^ ((1 : ℝ) / 6) * E⁻¹ = E ^ (-(5 / 6 : ℝ)) := by
      rw [show (-(5 / 6 : ℝ)) = ((1 : ℝ) / 6) + (-1) by norm_num,
        Real.rpow_add hE0, Real.rpow_neg_one]
    calc E ^ ((1 : ℝ) / 6) * N * E⁻¹ = N * (E ^ ((1 : ℝ) / 6) * E⁻¹) := by ring
      _ = N * E ^ (-(5 / 6 : ℝ)) := by rw [hsplit]
  have h10' : N * E⁻¹ + 2 * C4 * N * E⁻¹ + (41 / 25 : ℝ) * N * E⁻¹ +
        (1 / 2 + 41 / 25) * N * E⁻¹ ≤ (5 + 2 * C4) * N * E⁻¹ := by
    rw [hcomb]; exact h10
  exact htotal.trans (h10'.trans (h11.trans_eq h12))

/-- LEAF: P0082 section 7 page 370, displays (40) and (41) with Lemma 4 on
page 359: the Fourier removal of the parity condition `ν_n ≡ 0 mod 2`. The
indicator of the condition is replaced by a smoothed periodic function with
Fourier coefficients `c_h ≪ min(1, A ^ (-1) h ^ (-2))`, `A = E ^ (-1)`; Lemma 4
counts the `n` where the smoothing differs from the indicator; the terms with
`|h| ≤ X ^ δ` are bounded by the hypothesis and the remaining terms by the
coefficient tail. The truncation is at `X ^ δ` rather than the paper's
`E ^ (2 / 3)`, since the threshold here is `N E ^ (-(5 / 6))`. Class HARD. -/
theorem feed1122_high_j0_parity_removal (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  obtain ⟨K4, hK4, hL4⟩ := hj0_lemma4_unit_upper γ h1 h2
  refine ⟨1, one_pos, fun δ hδ hδ1 => ?_⟩
  refine ⟨K4 / 2, by linarith, fun κ hκ hκle => ?_⟩
  have hκK4 : κ < K4 := lt_of_le_of_lt hκle (by linarith)
  obtain ⟨C4, hC4, N4, hN4⟩ := hL4 κ hκ hκK4
  set g : ℝ := 3 - 2 * γ with hgdef
  have hgpos : 0 < g := by rw [hgdef]; linarith
  have hγg : 0 < γ - g := by rw [hgdef]; linarith
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLp : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ g) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hgpos).comp hlog
  have hE : Filter.Tendsto (fun N : ℕ => calE γ κ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (hLp.const_mul_atTop hκ)
  have hE16 : Filter.Tendsto (fun N : ℕ => (calE γ κ N) ^ ((1 : ℝ) / 6)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)).comp hE
  have hratio : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (γ - g)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγg).comp hlog
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hE16.eventually_ge_atTop (5 + 2 * C4))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hE.eventually_ge_atTop 1)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (hratio.eventually_ge_atTop (2 * κ / δ))
  refine ⟨max (max (max N4 N1) (max N2 N3)) 2, fun N hN t hshift => ?_⟩
  simp only [Nat.max_le] at hN
  obtain ⟨⟨⟨hN4le, hN1le⟩, ⟨hN2le, hN3le⟩⟩, hNge2⟩ := hN
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set E : ℝ := calE γ κ N with hEdef
  have hN1pos : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < L := by
    rw [hLdef]; exact Real.log_pos hN1pos
  have hEeq : E = Real.exp (κ * L ^ g) := by
    rw [hEdef, hLdef, hgdef]; rfl
  have hEgt1 : 1 < E := by
    rw [hEeq]
    exact Real.one_lt_exp_iff.mpr (mul_pos hκ (Real.rpow_pos_of_pos hLpos g))
  have hE1 : 1 ≤ E := hEgt1.le
  have hE0 : 0 < E := lt_trans zero_lt_one hEgt1
  have hE6 : 5 + 2 * C4 ≤ E ^ ((1 : ℝ) / 6) := by
    have := hN1 N hN1le
    simpa [hEdef] using this
  have hratio_ge : 2 * κ / δ ≤ L ^ (γ - g) := by
    have := hN3 N hN3le
    simpa [hLdef] using this
  have hLg : 0 ≤ L ^ g := Real.rpow_nonneg hLpos.le g
  have h2κLg : 2 * κ * L ^ g ≤ δ * L ^ γ := by
    have h1 : 2 * κ ≤ δ * L ^ (γ - g) := by
      have := (div_le_iff₀ hδ).mp hratio_ge
      linarith
    have hm := mul_le_mul_of_nonneg_right h1 hLg
    calc 2 * κ * L ^ g ≤ (δ * L ^ (γ - g)) * L ^ g := by simpa [mul_comm] using hm
      _ = δ * (L ^ (γ - g) * L ^ g) := by ring
      _ = δ * L ^ γ := by
        rw [← Real.rpow_add hLpos]
        congr 2
        ring
  have hExp_le : E ^ 2 ≤ F γ N ^ δ := by
    rw [hj0_F_rpow, hEeq]
    have hexp2 : (Real.exp (κ * L ^ g)) ^ 2 = Real.exp (2 * (κ * L ^ g)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2, hLdef]
    apply Real.exp_le_exp.mpr
    linarith [h2κLg]
  set K : ℕ := Nat.floor (E ^ 2) with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    apply Nat.le_floor
    have : (1 : ℝ) ≤ E ^ 2 := by nlinarith [hEgt1]
    simpa using this
  have hKle : (K : ℝ) ≤ E ^ 2 := by
    rw [hKdef]; exact Nat.floor_le (by positivity)
  have hKlt : E ^ 2 < (K : ℝ) + 1 := by
    rw [hKdef]; exact Nat.lt_floor_add_one (E ^ 2)
  have hKF : (K : ℝ) ≤ F γ N ^ δ := hKle.trans hExp_le
  have hKlo : E ^ 2 / 2 ≤ (K : ℝ) + 1 / 2 := by
    have h1 : (1 : ℝ) ≤ E ^ 2 := by nlinarith [hEgt1]
    linarith
  set Δ : ℝ := E⁻¹ with hΔdef
  have hΔ0 : 0 < Δ := inv_pos.mpr hE0
  have hΔ1 : Δ < 1 := inv_lt_one_of_one_lt₀ hEgt1
  let B : Finset ℕ := (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4)
  have hBcard : B.card ≤ N := by
    have h1 : B.card ≤ (Finset.Ioc (N / 2) N).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Ioc (N / 2) N).card ≤ N := by rw [Nat.card_Ioc]; omega
    exact h1.trans h2
  obtain ⟨ψ, c, hψ01, hψ0, hψ1, hser, hc0, hc⟩ := leaf_trapezoid_fourier_l9 Δ hΔ0 hΔ1
  set Mb : ℝ := (N : ℝ) * E ^ (-(2 : ℝ)) with hMbdef
  have hsmall : ∀ h : ℤ, |h| ≤ (K : ℤ) →
      ‖∑ n ∈ B, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ Mb := by
    intro h hh
    have hhR : (|h| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hh
    have hres := hshift h (hhR.trans hKF)
    simpa [B, Mb, hEdef] using hres
  let T : ℂ := ∑ n ∈ B, (ψ (1 / 2 * F γ n) : ℂ) * eC (t * F γ n)
  have hTsum : HasSum (fun h : ℤ => c h * ∑ n ∈ B, eC ((t + (h : ℝ) / 2) * F γ n)) T :=
    hj0_expansion_block γ B t ψ c hser
  have htrunc := hj0_truncated_block γ B N hBcard t Δ hΔ0 c T hTsum hc0 hc K Mb hsmall
  have hsmooth := hj0_smoothing_block γ B t Δ ψ hψ01 hψ0 hψ1
  let badset : ℕ → Prop := fun n =>
    (0 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < Δ / 4) ∨
    (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * F γ n) ∧
      Int.fract (1 / 2 * F γ n) < 1 / 2)
  let low : Finset ℕ := (Finset.Ioc (N / 2) N).filter
    (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2)
  let high : Finset ℕ := (Finset.Ioc (N / 2) N).filter
    (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1)
  have hbadsub : B.filter badset ⊆
      (Finset.Ioc (N / 2) N).filter
        (fun n => Int.fract (F γ n) < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract (F γ n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnB, hnb⟩ := hn
    have hnIoc : n ∈ Finset.Ioc (N / 2) N :=
      (Finset.mem_filter.mp (by simpa [B] using hnB)).1
    exact Finset.mem_filter.mpr ⟨hnIoc, hj0_bad_fract Δ (F γ n) hΔ0 hΔ1 hnb⟩
  have hunion : (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨ 1 - Δ / 2 ≤ Int.fract (F γ n))
      ⊆ low ∪ high := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnIoc, hdisj⟩ := hn
    rw [Finset.mem_union]
    rcases hdisj with hlo | hhi
    · left
      change n ∈ (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2)
      exact Finset.mem_filter.mpr ⟨hnIoc, Int.fract_nonneg _, hlo⟩
    · right
      change n ∈ (Finset.Ioc (N / 2) N).filter
        (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1)
      exact Finset.mem_filter.mpr ⟨hnIoc, hhi, Int.fract_lt_one _⟩
  have hcard_bad : ((B.filter badset).card : ℝ) ≤ (low.card : ℝ) + (high.card : ℝ) := by
    have hsub := (Finset.card_le_card (hbadsub.trans hunion))
    have hu := Finset.card_union_le low high
    exact_mod_cast hsub.trans hu
  have hlow := hN4 N hN4le 0 (Δ / 2) (le_refl 0) (by linarith [hΔ0]) (by linarith [hΔ1])
  have hhigh := hN4 N hN4le (1 - Δ / 2) 1 (by linarith [hΔ1]) (by linarith [hΔ0]) le_rfl
  have hcalE : calE γ κ N = E := hEdef.symm
  have hlow' : (low.card : ℝ) ≤ (Δ / 2) * N + C4 * N * E⁻¹ := by
    have h := hlow
    simp only [low] at h ⊢
    rw [hcalE] at h
    simpa [sub_zero] using h
  have hhigh' : (high.card : ℝ) ≤ (Δ / 2) * N + C4 * N * E⁻¹ := by
    have h := hhigh
    simp only [high] at h ⊢
    rw [hcalE] at h
    have heq : (1 - (1 - Δ / 2)) * (N : ℝ) = (Δ / 2) * N := by ring
    rw [heq] at h
    exact h
  have hbad_bound : ((B.filter badset).card : ℝ) ≤ Δ * N + 2 * C4 * N * E⁻¹ := by
    have hsum_eq : (Δ / 2) * N + C4 * N * E⁻¹ + ((Δ / 2) * N + C4 * N * E⁻¹)
        = Δ * N + 2 * C4 * N * E⁻¹ := by ring
    linarith [hcard_bad, hlow', hhigh', hsum_eq]
  have hP_bound : ‖∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)‖ ≤
      (Δ * N + 2 * C4 * N * E⁻¹) +
        ((N : ℝ) * (41 / 100 / Δ) * (2 / ((K : ℝ) + 1 / 2)) +
          Mb * (1 / 2 + 41 / 100 / Δ * 4)) := by
    have htri : ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n))‖
        ≤ ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T‖ + ‖T‖ := by
      have := norm_add_le ((∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T) T
      simpa using this
    have hs : ‖(∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)) - T‖ ≤
        ((B.filter badset).card : ℝ) := by
      simpa [T, badset] using hsmooth
    linarith [htri, hs, htrunc, hbad_bound]
  have habs := hj0_parity_absorption (N : ℝ) E C4 Δ (K : ℝ) (Nat.cast_nonneg N) hE1 hE6 hΔdef hKlo
  have hfinal : ‖∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n)‖ ≤
      N * E ^ (-(5 / 6 : ℝ)) := hP_bound.trans (by simpa [Mb, hMbdef] using habs)
  have hblock : blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t
      = ∑ n ∈ B.filter (fun n => Even (nu γ n + (0 : ℤ))), eC (t * F γ n) := by
    unfold blockPhase
    have hidx : indices_high_j0 γ N = B.filter (fun n => Even (nu γ n + (0 : ℤ))) := by
      ext n
      simp only [indices_high_j0, B, Finset.mem_filter]
      tauto
    rw [hidx]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 1
    push_cast
    ring
  rw [hblock]
  simpa [hEdef] using hfinal

/-- Proved helper, P0082 page 370 proof of Lemma 9: for `t` off the strips every
shift `t + h / 2` with `|h| ≤ X ^ δ` lies in the range of Theorem 2. -/
theorem feed1122_j0_shift_range (E X δ t : ℝ) (h : ℤ)
    (ht : |t| ≤ 2 * E ^ (2 / 3 : ℝ)) (hW1 : 2 * E ^ (2 / 3 : ℝ) ≤ X ^ δ)
    (hW2 : 4 * E ^ (2 / 3 : ℝ) + 2 ≤ E ^ (3 / 4 : ℝ)) (hW3 : X ^ (δ - 1) ≤ 1)
    (hoff : ∀ h : ℤ, (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ) → X ^ (δ - 1) < |t - (h : ℝ) / 2|)
    (hh : (|h| : ℝ) ≤ X ^ δ) :
    X ^ (δ - 1) < |t + (h : ℝ) / 2| ∧ |t + (h : ℝ) / 2| ≤ 2 * X ^ δ := by
  have hh2 : |(h : ℝ) / 2| = (|h| : ℝ) / 2 := by
    rw [abs_div]; norm_num
  constructor
  · by_cases hc : (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ)
    · have := hoff (-h) (by push_cast; rwa [abs_neg])
      have he : t - (((-h : ℤ) : ℝ)) / 2 = t + (h : ℝ) / 2 := by push_cast; ring
      rwa [he] at this
    · push Not at hc
      have htri : |(h : ℝ) / 2| ≤ |t + (h : ℝ) / 2| + |t| := by
        have := abs_sub (t + (h : ℝ) / 2) t
        simpa using this
      linarith
  · calc |t + (h : ℝ) / 2| ≤ |t| + |(h : ℝ) / 2| := abs_add_le _ _
      _ ≤ 2 * X ^ δ := by
        rw [hh2]
        have : 0 ≤ (|h| : ℝ) := abs_nonneg _
        linarith

/-- Proved step, P0082 page 370 proof of Lemma 9: the block phase is small off
the half integer strips, from the two leaves. -/
theorem feed1122_high_j0_off_lattice (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δT, hδT, HT⟩ := feed1122_high_j0_theorem2_block γ h1 h2
  obtain ⟨δP, hδP, HP⟩ := feed1122_high_j0_parity_removal γ h1 h2
  refine ⟨min (min δT δP) 1, lt_min (lt_min hδT hδP) one_pos, ?_⟩
  intro δ hδ hδs
  have hδT' : δ < δT := hδs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδP' : δ < δP := hδs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := (hδs.trans_le (min_le_right _ _)).le
  obtain ⟨κT, hκT, HT⟩ := HT δ hδ hδT'
  obtain ⟨κP, hκP, HP⟩ := HP δ hδ hδP'
  refine ⟨min κT κP, lt_min hκT hκP, ?_⟩
  intro κ hκ hκs
  obtain ⟨NT, HT⟩ := HT κ hκ (hκs.trans (min_le_left _ _))
  obtain ⟨NP, HP⟩ := HP κ hκ (hκs.trans (min_le_right _ _))
  obtain ⟨NW, HW⟩ := phase_window_parameters γ δ κ h1 h2 hδ hδ1 hκ
  refine ⟨max (max NT NP) NW, ?_⟩
  intro N hN a ha b hb hoff
  have hNT : NT ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNP : NP ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNW : NW ≤ N := (le_max_right _ _).trans hN
  obtain ⟨-, -, -, -, -, -, hW1, hW2, hW3⟩ := HW N hNW
  simp only [oddDomain, Set.mem_inter_iff, Set.mem_Icc] at ha hb
  have hba : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  refine HP N hNP (b - a) (fun h hh => ?_)
  obtain ⟨hlo, hhi⟩ := feed1122_j0_shift_range (calE γ κ N) (F γ N) δ (b - a) h
    hba hW1 hW2 hW3 hoff hh
  exact HT N hNT _ hlo hhi

/-- Assembly, statement copied verbatim from
`Decomp553b.leaf_high_j0_large_phase_strip`. If `b` is outside the union of
strips, every bounded half integer is off the strips, the proved step above
bounds the block phase, and largeness is contradicted. -/
theorem leaf_high_j0_large_phase_strip_feed (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
                ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ →
              b ∈ strips (calE γ κ N) (F γ N) δ a := by
  obtain ⟨δa, hδa, hoff⟩ := feed1122_high_j0_off_lattice γ h1 h2
  refine ⟨δa, hδa, ?_⟩
  intro δ hδ hδs
  obtain ⟨κa, hκa, hoff⟩ := hoff δ hδ hδs
  refine ⟨κa, hκa, ?_⟩
  intro κ hκ hκs
  obtain ⟨Na, hoff⟩ := hoff κ hκ hκs
  refine ⟨Na, ?_⟩
  intro N hN a ha b hb hlarge
  by_contra hnot
  have hoffl : ∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
      F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2| := by
    intro h hh
    apply not_le.mp
    intro hle
    apply hnot
    refine Set.mem_iUnion₂.mpr ⟨h, mem_stripIndices (calE γ κ N) h hh, ?_⟩
    rw [Set.mem_Icc]
    have habs := abs_le.mp hle
    constructor <;> linarith [habs.1, habs.2]
  have hsmall := hoff N hN a ha b hb hoffl
  exact absurd hsmall (not_le.mpr hlarge)

end LeanLab.ExceptionalSet.Decomp553b
