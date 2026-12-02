/-
AI wrote the Lean code. CODEX task760.
Yamada pages 22 to 24 and 28. The prime estimates below have an ineffective threshold.
-/
import LeanLab.ChenExplicit.Decomp1552bLarge
import LeanLab.PNTPort.BVMax.PrimesUncond

open Finset Real Filter
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.D1552
open Decomp324

/-- Yamada page 23 before eq 101. Uniform prime class errors bound any nonprincipal character sum. -/
theorem prime_character_of_class_errors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : Finset ℕ) (M E : ℝ) (hE : 0 ≤ E)
    (hAP : ∀ a : ZMod q, IsUnit a →
      |((P.filter (fun n : ℕ => (n : ZMod q) = a)).card : ℝ) - M| ≤ E) :
    ‖∑ p ∈ P, χ (p : ZMod q)‖ ≤ q * E := by
  classical
  let C (a : ZMod q) : ℝ := (P.filter (fun n : ℕ => (n : ZMod q) = a)).card
  have hgroup : (∑ p ∈ P, χ (p : ZMod q)) = ∑ a : ZMod q, (C a : ℂ) * χ a := by
    rw [← sum_fiberwise_of_maps_to (fun n (_ : n ∈ P) => mem_univ (n : ZMod q)) (fun n : ℕ => χ (n : ZMod q))]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ _p ∈ P.filter (fun n : ℕ => (n : ZMod q) = a), χ a := by
        apply sum_congr rfl
        intro n hn
        rw [(mem_filter.mp hn).2]
      _ = _ := by simp [C, nsmul_eq_mul]
  have hzero : (∑ a : ZMod q, (M : ℂ) * χ a) = 0 := by
    rw [← mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]
  rw [hgroup, ← sub_zero (∑ a : ZMod q, (C a : ℂ) * χ a), ← hzero, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _a : ZMod q, E := by
      apply norm_sum_le_of_le
      intro a _
      by_cases hu : IsUnit a
      · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ a) (abs_nonneg _)).trans
          (by simpa only [mul_one, C] using hAP a hu)
      · simpa [MulChar.map_nonunit χ hu] using hE
    _ = _ := by simp

/-- Yamada page 23 before eq 101. Aggregate the character errors over all primitive characters. -/
theorem primitive_prime_sum_of_class_errors {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (P : Finset ℕ) (M E : ℝ) (hE : 0 ≤ E)
    (hAP : ∀ a : ZMod q, IsUnit a →
      |((P.filter (fun n : ℕ => (n : ZMod q) = a)).card : ℝ) - M| ≤ E) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
      ‖∑ p ∈ P, χ (p : ZMod q)‖ ≤ (q : ℝ)^2 * E := by
  classical
  let A := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)
  have hcard : (A.card : ℝ) ≤ q := by
    exact_mod_cast (card_le_univ A).trans (by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le q)
  calc
    _ ≤ ∑ _χ ∈ A, (q:ℝ)*E := by
      refine sum_le_sum fun χ hχ => prime_character_of_class_errors χ ?_ P M E hE hAP
      exact LeanLab.Ternary78.Bennett.primitive_ne_one (by omega) χ (mem_filter.mp hχ).2
    _ = (A.card:ℝ)*((q:ℝ)*E) := by simp
    _ ≤ _ := by simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (q:ℝ)*E)

/-- Yamada page 23 before eq 101. The closed prime count in a fiber is the lab prime counting function. -/
theorem closed_class_eq_piAP (x : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) :
    (((Nat.primesLE ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod q) = a)).card : ℝ) =
      LeanLab.PNTPort.BVMax.piAP x q a.val := by
  classical
  unfold LeanLab.PNTPort.BVMax.piAP LeanLab.PNTPort.BVMax.piN
  congr 2
  ext n
  simp only [mem_filter, Nat.mem_primesLE, mem_Icc]
  have hres : (n : ZMod q) = a ↔ n % q = a.val % q := by
    rw [Nat.mod_eq_of_lt a.val_lt, ← ZMod.val_natCast q n]
    exact (ZMod.val_injective q).eq_iff.symm
  rw [hres]
  constructor
  · rintro ⟨⟨hn, hp⟩, ha⟩
    exact ⟨⟨hp.pos, hn⟩, ha, hp⟩
  · rintro ⟨⟨_, hn⟩, ha, hp⟩
    exact ⟨⟨hn, hp⟩, ha⟩

/-- Yamada page 23 before eq 101. The lab prime Bombieri Vinogradov theorem gives an ineffective threshold. -/
theorem eventually_primitive_prime_prefix :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (y : ℝ), 0 ≤ y → y ≤ x →
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → (q:ℝ) ≤ log x ^ 10 →
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ p ∈ Nat.primesLE ⌊y⌋₊, χ (p : ZMod q)‖ ≤ (1/10000:ℝ)*x/log x^20 := by
  classical
  obtain ⟨B,hB,K,hBV⟩ := LeanLab.PNTPort.BVMax.bvPi 42 (by norm_num)
  have hpow := (isLittleO_log_rpow_rpow_atTop (B+10) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hpow, Filter.eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 1 (10000 * max K 0))]
    with x hxpow hx2 ht y hy hyx q _ hq hqr
  let t := log x
  have hx : 0 < x := by linarith
  have ht1 : 1 ≤ t := (le_max_left ..).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hK : 10000*max K 0 ≤ t := (le_max_right ..).trans ht
  have ht20 : t^10 * t^B ≤ sqrt x := by
    change ‖t ^ (B+10)‖ ≤ 1*‖x ^ (1/2:ℝ)‖ at hxpow
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx _), one_mul, ← Real.sqrt_eq_rpow,
      Real.rpow_add ht0, show (10:ℝ)=(10:ℕ) by norm_num, Real.rpow_natCast, mul_comm] at hxpow
    exact hxpow
  have hqD : q ∈ Icc 1 ⌊sqrt x/log x^B⌋₊ := mem_Icc.mpr ⟨by omega,
    Nat.le_floor ((le_div_iff₀ (Real.rpow_pos_of_pos ht0 B)).mpr
      ((mul_le_mul_of_nonneg_right hqr (Real.rpow_pos_of_pos ht0 B).le).trans ht20))⟩
  let E := max K 0*x/t^42
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let M := LeanLab.PNTPort.BVMax.liD y/q.totient
  have hAP (a : ZMod q) (hu : IsUnit a) :
      |(((Nat.primesLE ⌊y⌋₊).filter (fun n : ℕ => (n : ZMod q) = a)).card : ℝ) - M| ≤ E := by
    rw [closed_class_eq_piAP]
    let res (d : ℕ) := if d=q then a.val else 1
    have hr (d : ℕ) : Nat.Coprime (res d) d := by
      by_cases hd : d=q
      · subst d
        simpa [res] using (ZMod.isUnit_iff_coprime a.val q).mp (by simpa using hu)
      · simp [res,hd]
    have hsum := hBV x hx2 res hr (fun _ => y) (fun _ => ⟨hy, hyx⟩)
    have hs := (single_le_sum (f := fun d => |LeanLab.PNTPort.BVMax.piAP y d (res d) -
      LeanLab.PNTPort.BVMax.liD y/d.totient|) (fun _ _ => abs_nonneg _) hqD).trans hsum
    have hk := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) hx.le)
      (pow_nonneg ht0.le 42)
    simpa only [res, if_true, ↓reduceIte, M, E, show (42:ℝ)=(42:ℕ) by norm_num, Real.rpow_natCast] using hs.trans (by
      simpa only [show (42:ℝ)=(42:ℕ) by norm_num, Real.rpow_natCast] using hk)
  have hchar := primitive_prime_sum_of_class_errors hq _ M E hE hAP
  refine hchar.trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hqr 2) hE).trans ?_
  have ht2 : 10000*max K 0 ≤ t^2 := hK.trans (by nlinarith [mul_le_mul_of_nonneg_left ht1 ht0.le])
  change (t^10)^2*(max K 0*x/t^42) ≤ 1/10000*x/t^20
  field_simp
  nlinarith only [ht2]

/-- Yamada page 28, eq 123. The corrected block bound holds without analytic hypotheses beyond an ineffective threshold. -/
theorem eventually_eq123 :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q₁ : ℕ, Adm N q₁ → ∀ (ε : ℝ), 0 < ε → ε < 1/100 →
      ∀ j < Jblk N ε, ∑ d ∈ Dset N q₁, |r1 N ε j d| ≤
        exp (-144)*(1+ε)*N/log (Yj N ε j)^4 := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 eventually_primitive_prime_prefix
  have hz : Filter.Tendsto z8 Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hz.eventually_ge_atTop (max T (exp 1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (exp (exp 36))] with N ht hN q₁ hq ε hε hε1 j hj
  obtain ⟨_,_,_,hY,hZ,_⟩ := eq123_block_sizes N hN ε hε hε1 j hj
  apply eq123_of_local_prefix_bounds N q₁ hN hq ε hε hε1 j hj
  intro x hx r _ hr hrx _
  have hxz : z8 N ≤ x := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hZ
    · exact hY.le
  have hxT := (le_max_left ..).trans (ht.trans hxz)
  have hxe : exp 1 ≤ x := (le_max_right ..).trans (ht.trans hxz)
  have hx0 := (exp_pos _).trans_le hxe
  have ht1 : 1 ≤ log x := by simpa using log_le_log (exp_pos _) hxe
  exact (hT x hxT x hx0.le le_rfl r hr hrx).trans (div_le_div_of_nonneg_left
    (by positivity) (pow_pos (zero_lt_one.trans_le ht1) _) (pow_le_pow_right₀ ht1 (by decide : 10 ≤ 20)))

end LeanLab.ChenExplicit.D1552
