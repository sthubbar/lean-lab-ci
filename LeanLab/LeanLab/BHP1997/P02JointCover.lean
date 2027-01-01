/-
P0069 pages 32 and 33, displays 4.24 and 4.25. Assembly of a joint retained cover.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Filter Decomp312c
open scoped BigOperators

/-- P0069 page 32, display 4.25. A finite sum of supplied families is supplied.
The empty sum has no retained pieces. CONDITIONAL on the supplied summands. -/
theorem supplied_finset_sum {ι : Type*} {ε : ℝ} (s : Finset ι)
    (P : ι → ℝ → ℕ → ℝ) (hP : ∀ i ∈ s, Supplied ε (P i)) :
    Supplied ε (fun x k => ∑ i ∈ s, P i x k) := by
  have hzero : Supplied ε 0 := by
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    filter_upwards with x k hk
    simp
  have hsum : Supplied ε (∑ i ∈ s, P i) :=
    Finset.sum_induction P (Supplied ε) (fun a b ha hb => supplied_add ha hb) hzero hP
  have hpointwise : (∑ i ∈ s, P i) = (fun x k => ∑ i ∈ s, P i x k) := by
    funext x k
    simp only [Finset.sum_apply]
  exact hpointwise ▸ hsum

/-- P0069 pages 32 and 33, displays 4.24 and 4.25. A joint identity with the same
cell count as the loss realization supplies the retained residual. CONDITIONAL
on the supplied pieces, the loss realization and the joint covering identity. -/
theorem supplied_joint_residual {ε : ℝ} {J : ℕ} (P : Fin J → ℝ → ℕ → ℝ)
    {total cells lost : ℝ → ℕ → ℝ}
    (hP : ∀ j, Supplied ε (P j))
    (hloss : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      cells x k = lost x k)
    (hcover : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      total x k = cells x k + ∑ j, P j x k) :
    Supplied ε (fun x k => total x k - lost x k) := by
  refine supplied_congr (supplied_finset_sum Finset.univ P fun j _ => hP j) ?_
  filter_upwards [hloss, hcover] with x hx hxc k hk
  rw [hxc k hk, hx k hk, add_sub_cancel_left]

/-- P0069 pages 32 and 33, display 4.25. The positive exponent floor forces any
realized loss to vanish eventually at multiples of a fixed prime. CONDITIONAL on
the affine cell realization and the positive exponent floor. -/
theorem eventually_loss_zero_at_fixed_prime {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (r : Fin N → ℕ) (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool))
    {lost : ℝ → ℕ → ℝ}
    (hrealize : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (∑ l, primeCellCount (r l) δ (rows l) x k) = lost x k)
    {p : ℕ} (hp : p.Prime) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      p ∣ k → lost x k = 0 := by
  filter_upwards [hrealize, Real.tendsto_log_atTop.eventually_gt_atTop
    (max 1 (Real.log (p : ℝ) / δ))] with x hx hlog k hk hpk
  have hL : 0 < Real.log x := zero_lt_one.trans ((le_max_left _ _).trans_lt hlog)
  have hpL := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hlog)
  have hsmall : Real.log (p : ℝ) / Real.log x < δ :=
    (div_lt_iff₀ hL).mpr (by simpa only [mul_comm] using hpL)
  rw [← hx k hk]
  exact Finset.sum_eq_zero fun l _ => primeCellCount_eq_zero (rows l) hp hpk hsmall

section

open Classical MinorantDefs1208 Task308

/-- P0069 page 32, display 4.24. Combining the second and third terms recovers
the negative one-step Buchstab sum with the prime-dependent cutoff. -/
theorem lowerC2_add_lowerC3_eq_negative_buchstab (x : ℝ) (k : ℕ) :
    lowerC2 x k + lowerC3 x k =
      -∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        roughIndicator (k / p) p := by
  unfold lowerC2 lowerC3
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := rough_buchstab_finite (k / p) (lowCut x) p (Finset.mem_filter.mp hp).2.1
  linarith

/-- P0069 pages 32 and 33, display 4.25. The unrestricted depth-six sum with zero
cutoffs cannot be represented eventually on the reference interval by affine
prime cells with a fixed positive exponent floor. -/
theorem unrestricted_depth_six_loss_not_realizable :
    ¬ ∃ (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool)),
      0 < δ ∧ ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l, primeCellCount (r l) δ (rows l) x k) =
          buchstabSum 6 (fun _ => True) (fun _ _ => 0) x k := by
  rintro ⟨δ, N, r, rows, hδ, hrealize⟩
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_loss_zero_at_fixed_prime hδ r rows hrealize Nat.prime_two)
  let k : ℕ := 2 * (⌈X⌉₊ + 1)
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hkX : X ≤ (k : ℝ) := (Nat.le_ceil X).trans (by
    dsimp [k]
    push_cast
    linarith [show (0 : ℝ) ≤ (⌈X⌉₊ : ℝ) by positivity])
  have hw : 0 < referenceWidth (k : ℝ) := referenceWidth_pos (by exact_mod_cast hk0)
  have hkI : k ∈ Finset.Ioc ⌊(k : ℝ) - referenceWidth k⌋₊ ⌊(k : ℝ)⌋₊ :=
    Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' hk0.ne').mpr (sub_lt_self _ hw), by simp⟩
  have hzero := hX (k : ℝ) hkX k hkI (dvd_mul_right 2 _)
  have hpos (D : (Fin 6 → ℝ) → Prop) (hD : ∀ a, D a) :
      0 < buchstabSum 6 D (fun _ _ => 0) (k : ℝ) k := by
    unfold buchstabSum
    refine Finset.sum_pos (fun n hn => by norm_num [roughIndicator]) ?_
    let n : Fin 7 → ℕ := Fin.cons k fun _ => 1
    have hprod : ∏ i, n i = k := by rw [Fin.prod_univ_succ]; simp [n]
    have hn : ∀ i, n i ∈ k.divisors := fun i => Nat.mem_divisors.mpr
      ⟨hprod ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i), hk0.ne'⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hn, hprod, hD _⟩⟩
  exact (ne_of_gt (hpos (fun _ => True) fun _ => trivial)) hzero

end

end LeanLab.BHP1997.P02Buchstab
