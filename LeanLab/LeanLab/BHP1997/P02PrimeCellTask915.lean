/-
P0069 page 33. Prove2Me design for the lower affine prime cell density.
The principal main term uses the section approached from below. The reference
window ends at x. A separate estimate handles the nonprincipal characters.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P02PrimeCell
import LeanLab.BHP1997.SPLIT_P02_prime_density

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

/-- P0069 page 33. A cell whose minimum exponents sum above one has no
contributing tuples at indices at most x. -/
theorem primeCellCount_zero_of_exponent_sum_gt_one {r : ℕ} {δ x : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 1 < x)
    (hδ : 1 < (r : ℝ) * δ) {k : ℕ} (hk : (k : ℝ) ≤ x) :
    primeCellCount r δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hprod, hp, -⟩
  have hk0 : 0 < (k : ℝ) := by
    rw [← hprod, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (hp i).1.pos
  have hlog : Real.log (k : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hp i).1.ne_zero
  have hsum : (r : ℝ) * δ ≤ ∑ i, Real.log (p i : ℝ) / Real.log x := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hp i).2)
  rw [← Finset.sum_div, ← hlog] at hsum
  have hratio : Real.log (k : ℝ) / Real.log x ≤ 1 :=
    (div_le_iff₀ (Real.log_pos hx)).2 (by simpa only [one_mul] using Real.log_le_log hk0 hk)
  exact (not_le_of_gt hδ) (hsum.trans hratio)

/-- P0069 page 33. The principal mass of an affine prime cell in prime
coordinates. Approach the section of total exponent one from below to match I1.
The empty tuple has zero mass because its product is one. -/
noncomputable def cellMass (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) : ℝ :=
  match r with
  | 0 => 0
  | d + 1 =>
    ∫ a in {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)},
      max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))

private theorem exp_neg_rpow_le_target_z4q9m {lam p A : ℝ} (hlam : 0 < lam)
    (hp : 1 / 3 < p) (hA : 0 < A) (r : ℕ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x →
      Real.exp (-lam * Real.log x ^ p) ≤
        C * (referenceWidth x / x) * Real.log x ^ (-A) / (1 + Real.log x) ^ r := by
  have hp0 : 0 < p - 1 / 3 := by linarith
  have hpow : Tendsto (fun x : ℝ => Real.log x ^ (p - 1 / 3)) atTop atTop :=
    (tendsto_rpow_atTop hp0).comp Real.tendsto_log_atTop
  have hthr : ∀ᶠ x : ℝ in atTop, (6 / lam : ℝ) ≤ Real.log x ^ (p - 1 / 3) :=
    hpow.eventually (eventually_ge_atTop _)
  have hdec := LeanLab.BHP1997.P02PrimeDensity.t131_eventually_log_rpow_mul_exp_neg
    (lam / 2) (by positivity) p (by linarith) (A + r) 1 one_pos
  obtain ⟨Xthr, hXthr⟩ := eventually_atTop.mp hthr
  obtain ⟨Xdec, hXdec⟩ := eventually_atTop.mp hdec
  refine ⟨(2 : ℝ) ^ r, max (max Xthr Xdec) (Real.exp 1), by positivity, ?_⟩
  intro x hx
  have hxthr : (6 / lam : ℝ) ≤ Real.log x ^ (p - 1 / 3) :=
    hXthr x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hxdec : Real.log x ^ (A + ↑r) * Real.exp (-(lam / 2) * Real.log x ^ p) ≤ 1 :=
    hXdec x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have hxexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxexp
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxexp
  have hLpos : 0 < L := by linarith
  have hRw : referenceWidth x / x = Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    unfold referenceWidth
    rw [hLdef]
    field_simp [hx0.ne']
  set E : ℝ := Real.exp (-(lam / 2) * L ^ p) with hEdef
  have hhalf : Real.exp (-lam * L ^ p) = E * E := by
    rw [hEdef, ← Real.exp_add]
    congr 1
    ring
  have hE1 : E ≤ Real.exp (-3 * L ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hsplit : L ^ p = L ^ (p - 1 / 3) * L ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    have hL13pos : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hmul := mul_le_mul_of_nonneg_right hxthr hL13pos.le
    have hbound : 3 * L ^ (1 / 3 : ℝ) ≤ (lam / 2) * (L ^ (p - 1 / 3) * L ^ (1 / 3 : ℝ)) := by
      have hcoef : (lam / 2) * (6 / lam) = 3 := by
        field_simp
        ring
      calc 3 * L ^ (1 / 3 : ℝ) = ((lam / 2) * (6 / lam)) * L ^ (1 / 3 : ℝ) := by
            rw [hcoef]
        _ = (lam / 2) * ((6 / lam) * L ^ (1 / 3 : ℝ)) := by ring
        _ ≤ (lam / 2) * (L ^ (p - 1 / 3) * L ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    rw [← hsplit] at hbound
    linarith
  have hLApos : 0 < L ^ (A + r) := Real.rpow_pos_of_pos hLpos _
  have hE2 : E ≤ L ^ (-(A + r)) := by
    have h1 : E ≤ 1 / L ^ (A + r) := by
      rw [le_div_iff₀ hLApos]
      have hxdec' : L ^ (A + r) * E ≤ 1 := by simpa [L, hLdef] using hxdec
      linarith [hxdec']
    rw [show (1 : ℝ) / L ^ (A + r) = (L ^ (A + r))⁻¹ by ring] at h1
    rw [Real.rpow_neg hLpos.le]
    exact h1
  have hdenpos : 0 < (1 + L) ^ r := by positivity
  have hratio : ((1 + L) / L) ^ r ≤ (2 : ℝ) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hLpos]
    linarith
  have hkey : L ^ (-(A + r)) ≤ (2 : ℝ) ^ r * L ^ (-A) / (1 + L) ^ r := by
    rw [le_div_iff₀ hdenpos]
    have hnegr : L ^ (-(r : ℝ)) = (L ^ r)⁻¹ := by
      rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
    have hLneg : L ^ (-(A + (r : ℝ))) = L ^ (-A) * (L ^ r)⁻¹ := by
      rw [show -(A + (r : ℝ)) = -A + -(r : ℝ) by ring, Real.rpow_add hLpos, hnegr]
    calc L ^ (-(A + (r : ℝ))) * (1 + L) ^ r
        = L ^ (-A) * ((L ^ r)⁻¹ * (1 + L) ^ r) := by
          rw [hLneg]; ring
      _ = L ^ (-A) * (((1 + L) / L) ^ r) := by
          congr 1
          rw [div_pow]
          ring
      _ ≤ L ^ (-A) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 : ℝ) ^ r * L ^ (-A) := by ring
  calc Real.exp (-lam * L ^ p) = E * E := hhalf
    _ ≤ Real.exp (-3 * L ^ (1 / 3 : ℝ)) * L ^ (-(A + (r : ℝ))) :=
        mul_le_mul hE1 hE2 (show (0 : ℝ) ≤ E from (Real.exp_pos _).le)
          (show (0 : ℝ) ≤ Real.exp (-3 * L ^ (1 / 3 : ℝ)) from (Real.exp_pos _).le)
    _ ≤ Real.exp (-3 * L ^ (1 / 3 : ℝ)) *
          ((2 : ℝ) ^ r * L ^ (-A) / (1 + L) ^ r) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (2 : ℝ) ^ r * (referenceWidth x / x) * L ^ (-A) / (1 + L) ^ r := by
        rw [hRw]; ring

private theorem row_cond_affine_convex_z4q9m (v b c0 : ℝ) (s : Bool) {u z w : ℝ}
    (huz : u ≤ z) (hzw : z ≤ w)
    (hu : if s then c0 + v * u < b else c0 + v * u ≤ b)
    (hw : if s then c0 + v * w < b else c0 + v * w ≤ b) :
    (if s then c0 + v * z < b else c0 + v * z ≤ b) := by
  cases s
  · simp only [Bool.false_eq_true, ite_false] at hu hw ⊢
    rcases le_total 0 v with hv | hv
    · have hle : c0 + v * z ≤ c0 + v * w := by
        nlinarith [mul_le_mul_of_nonneg_left hzw hv]
      exact hle.trans hw
    · have hle : c0 + v * z ≤ c0 + v * u := by
        nlinarith [mul_le_mul_of_nonpos_left huz hv]
      exact hle.trans hu
  · simp only [ite_true] at hu hw ⊢
    rcases le_total 0 v with hv | hv
    · have hle : c0 + v * z ≤ c0 + v * w := by
        nlinarith [mul_le_mul_of_nonneg_left hzw hv]
      exact lt_of_le_of_lt hle hw
    · have hle : c0 + v * z ≤ c0 + v * u := by
        nlinarith [mul_le_mul_of_nonpos_left huz hv]
      exact lt_of_le_of_lt hle hu

private theorem fiber_sum_le_z4q9m {d : ℕ} {δ x M : ℝ} (hδ : 0 < δ) (hx : 4 ≤ x)
    (rows : List ((Fin (d + 1) → ℝ) × ℝ × Bool)) (a : Fin d → ℕ)
    (ha : ∀ i : Fin d, (a i).Prime ∧ δ ≤ Real.log (a i : ℝ) / Real.log x)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (hM : 0 ≤ M)
    (hinterval : ∀ m n : ℕ, m < n → x ^ δ ≤ ((m + 1 : ℕ) : ℝ) → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖ ≤ M * (n : ℝ)) :
    ‖∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n =>
        (∏ i : Fin (d + 1), (Fin.snoc (α := fun _ => ℕ) a n) i) ∈
            Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
          (∀ i, ((Fin.snoc (α := fun _ => ℕ) a n) i).Prime ∧
            δ ≤ Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x) ∧
          (∀ row ∈ rows,
            let α := ∑ i, row.1 i *
              (Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x)
            if row.2.2 then α < row.2.1 else α ≤ row.2.1)),
        χ (n : ZMod q)‖
      ≤ M * x / (∏ i, a i) := by
  classical
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let P : ℕ := ∏ i : Fin d, a i
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos fun i _ => (ha i).1.pos
  let B : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  let feas : ℕ → Prop := fun n =>
    (P * n ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) ∧
    (δ ≤ Real.log (n : ℝ) / Real.log x) ∧
    (∀ row ∈ rows,
      let α := ∑ i : Fin (d + 1), row.1 i *
        (Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x)
      if row.2.2 then α < row.2.1 else α ≤ row.2.1)
  let F : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter (fun n =>
    (∏ i : Fin (d + 1), (Fin.snoc (α := fun _ => ℕ) a n) i) ∈
        Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
      (∀ i, ((Fin.snoc (α := fun _ => ℕ) a n) i).Prime ∧
        δ ≤ Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1))
  have hprod_snoc : ∀ n : ℕ, (∏ i : Fin (d + 1), (Fin.snoc (α := fun _ => ℕ) a n) i) = P * n := by
    intro n
    dsimp [P]
    rw [Fin.prod_snoc]
  have hall_iff : ∀ n : ℕ,
      (∀ i : Fin (d + 1), ((Fin.snoc (α := fun _ => ℕ) a n) i).Prime ∧
        δ ≤ Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x) ↔
      (n.Prime ∧ δ ≤ Real.log (n : ℝ) / Real.log x) := by
    intro n
    constructor
    · intro h
      simpa using h (Fin.last d)
    · intro hn i
      cases i using Fin.lastCases with
      | last => simpa using hn
      | cast j => simpa using ha j
  have hQiff : ∀ n : ℕ,
      ((∏ i : Fin (d + 1), (Fin.snoc (α := fun _ => ℕ) a n) i) ∈
          Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
        (∀ i, ((Fin.snoc (α := fun _ => ℕ) a n) i).Prime ∧
          δ ≤ Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i *
            (Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)) ↔
      feas n ∧ n.Prime := by
    intro n
    dsimp [feas]
    constructor
    · rintro ⟨hprod, hcoord, hrow⟩
      rw [hprod_snoc] at hprod
      obtain ⟨hnprime, hnδ⟩ := (hall_iff n).mp hcoord
      exact ⟨⟨hprod, hnδ, hrow⟩, hnprime⟩
    · rintro ⟨⟨hprod, hnδ, hrow⟩, hnprime⟩
      refine ⟨?_, (hall_iff n).mpr ⟨hnprime, hnδ⟩, hrow⟩
      rwa [hprod_snoc]
  have hF_eq : F = (B.filter feas).filter (fun n => n.Prime) := by
    ext n
    dsimp [F, B]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hnrange, hQ⟩
      obtain ⟨hfeas, hprime⟩ := (hQiff n).mp hQ
      exact ⟨⟨hnrange, hfeas⟩, hprime⟩
    · rintro ⟨⟨hnrange, hfeas⟩, hprime⟩
      exact ⟨hnrange, (hQiff n).mpr ⟨hfeas, hprime⟩⟩
  change ‖∑ n ∈ F, χ (n : ZMod q)‖ ≤ M * x / (∏ i, a i)
  by_cases hFempty : F = ∅
  · rw [hFempty, Finset.sum_empty, norm_zero]
    exact div_nonneg (mul_nonneg hM hx0.le) (Nat.cast_nonneg _)
  · have hS0ne : (B.filter feas).Nonempty := by
      obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      rw [hF_eq] at hn
      exact ⟨n, (Finset.mem_filter.mp hn).1⟩
    set S0 : Finset ℕ := B.filter feas with hS0def
    have hS0ne' : S0.Nonempty := by simpa [S0] using hS0ne
    set m0 : ℕ := S0.min' hS0ne' with hm0def
    set M0 : ℕ := S0.max' hS0ne' with hM0def
    have hm0_mem : m0 ∈ S0 := by rw [hm0def]; exact Finset.min'_mem S0 hS0ne'
    have hM0_mem : M0 ∈ S0 := by rw [hM0def]; exact Finset.max'_mem S0 hS0ne'
    have hmin_le : ∀ n ∈ S0, m0 ≤ n := by
      intro n hn
      rw [hm0def]
      simpa using Finset.min'_le S0 n hn
    have hle_max : ∀ n ∈ S0, n ≤ M0 := by
      intro n hn
      rw [hM0def]
      exact Finset.le_max' S0 n hn
    have hsum_snoc : ∀ (row : (Fin (d + 1) → ℝ) × ℝ × Bool) (n : ℕ),
        (∑ i : Fin (d + 1), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a n) i : ℝ) / Real.log x)) =
        (∑ i : Fin d, row.1 i.castSucc * (Real.log (a i : ℝ) / Real.log x)) +
          row.1 (Fin.last d) * (Real.log (n : ℝ) / Real.log x) := by
      intro row n
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hconv : ∀ u w v : ℕ, u ≤ w → w ≤ v → feas u → feas v → feas w := by
      intro u w v huw hwv hu hv
      dsimp [feas] at hu hv ⊢
      obtain ⟨hprod_u, hδ_u, hrow_u⟩ := hu
      obtain ⟨hprod_v, hδ_v, hrow_v⟩ := hv
      rw [Finset.mem_Ioc] at hprod_u hprod_v ⊢
      have hupos : 0 < (u : ℝ) := by
        by_contra hnot
        have hule : (u : ℝ) ≤ 0 := le_of_not_gt hnot
        have hu0real : (u : ℝ) = 0 := le_antisymm hule (Nat.cast_nonneg u)
        have hu0 : u = 0 := by exact_mod_cast hu0real
        subst u
        simp at hδ_u
        linarith [hδ]
      have hwpos : 0 < (w : ℝ) := hupos.trans_le (by exact_mod_cast huw)
      have hlog_uw : Real.log (u : ℝ) ≤ Real.log (w : ℝ) :=
        Real.log_le_log hupos (by exact_mod_cast huw)
      have hδw : δ ≤ Real.log (w : ℝ) / Real.log x := by
        rw [le_div_iff₀ hL] at hδ_u ⊢
        exact hδ_u.trans hlog_uw
      refine ⟨⟨?_, ?_⟩, hδw, ?_⟩
      · exact lt_of_lt_of_le hprod_u.1 (Nat.mul_le_mul_left P huw)
      · exact le_trans (Nat.mul_le_mul_left P hwv) hprod_v.2
      · intro row hrow
        have hrowu := hrow_u row hrow
        have hrowv := hrow_v row hrow
        rw [hsum_snoc row u] at hrowu
        rw [hsum_snoc row v] at hrowv
        rw [hsum_snoc row w]
        have h1 : Real.log (u : ℝ) / Real.log x ≤ Real.log (w : ℝ) / Real.log x :=
          div_le_div_of_nonneg_right hlog_uw hL.le
        have h2 : Real.log (w : ℝ) / Real.log x ≤ Real.log (v : ℝ) / Real.log x := by
          have hvpos : 0 < (v : ℝ) := hwpos.trans_le (by exact_mod_cast hwv)
          exact div_le_div_of_nonneg_right
            (Real.log_le_log hwpos (by exact_mod_cast hwv)) hL.le
        exact row_cond_affine_convex_z4q9m (row.1 (Fin.last d)) row.2.1
          (∑ i : Fin d, row.1 i.castSucc * (Real.log (a i : ℝ) / Real.log x))
          row.2.2 h1 h2 hrowu hrowv
    have hm0_feas : feas m0 := (Finset.mem_filter.mp hm0_mem).2
    have hM0_feas : feas M0 := (Finset.mem_filter.mp hM0_mem).2
    have hm0_pos : 1 ≤ m0 := by
      by_contra hnot
      have hm0zero : m0 = 0 := by omega
      have hδm : δ ≤ Real.log (m0 : ℝ) / Real.log x := hm0_feas.2.1
      rw [hm0zero] at hδm
      simp at hδm
      linarith [hδ]
    have hS0_eq : S0 = Finset.Ioc (m0 - 1) M0 := by
      ext n
      constructor
      · intro hn
        rw [Finset.mem_Ioc]
        exact ⟨by have := hmin_le n hn; omega, hle_max n hn⟩
      · intro hn
        rw [Finset.mem_Ioc] at hn
        have hmn : m0 ≤ n := by omega
        have hnm : n ≤ M0 := hn.2
        have hfeas_m0 : feas m0 := (Finset.mem_filter.mp hm0_mem).2
        have hfeas_M0 : feas M0 := (Finset.mem_filter.mp hM0_mem).2
        have hM0B : M0 ∈ B := (Finset.mem_filter.mp hM0_mem).1
        have hM0_le_floor : M0 ≤ ⌊x⌋₊ := by
          dsimp [B] at hM0B
          rw [Finset.mem_range] at hM0B
          omega
        have hnB : n ∈ B := by
          dsimp [B]
          rw [Finset.mem_range]
          omega
        exact Finset.mem_filter.mpr ⟨hnB, hconv m0 n M0 hmn hnm hfeas_m0 hfeas_M0⟩
    have hF_eq2 : F = (Finset.Ioc (m0 - 1) M0).filter (fun n => n.Prime) := by
      rw [hF_eq, hS0_eq]
    have hm0pos : 0 < (m0 : ℝ) := by exact_mod_cast (by omega : 0 < m0)
    have hδm : δ ≤ Real.log (m0 : ℝ) / Real.log x := hm0_feas.2.1
    have hxδ_le_m0 : x ^ δ ≤ (m0 : ℝ) := by
      have hlog : Real.log (x ^ δ) ≤ Real.log (m0 : ℝ) := by
        rw [Real.log_rpow hx0 δ]
        exact (le_div_iff₀ hL).mp hδm
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 δ) hm0pos).mp hlog
    have hM0prod := Finset.mem_Ioc.mp hM0_feas.1
    have hprod_le_x : ((P * M0 : ℕ) : ℝ) ≤ x := by
      have h1 : ((P * M0 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hM0prod.2
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
      linarith
    have hM0_le_x : (M0 : ℝ) ≤ x := by
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPpos
      have hle : (M0 : ℝ) ≤ (P : ℝ) * (M0 : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg M0) hP1
      have hle2 : (P : ℝ) * (M0 : ℝ) = ((P * M0 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hm0_le_M0 : m0 ≤ M0 := hmin_le M0 hM0_mem
    have hbound_fiber := hinterval (m0 - 1) M0 (by omega) (by
      have hnat : (m0 - 1) + 1 = m0 := by omega
      rw [hnat]
      exact hxδ_le_m0) hM0_le_x
    have hPposR : 0 < (P : ℝ) := by exact_mod_cast hPpos
    have hM0_div : (M0 : ℝ) ≤ x / (P : ℝ) := by
      rw [le_div_iff₀ hPposR]
      calc (M0 : ℝ) * (P : ℝ) = ((P * M0 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ x := hprod_le_x
    calc ‖∑ n ∈ F, χ (n : ZMod q)‖
        = ‖∑ n ∈ (Finset.Ioc (m0 - 1) M0).filter (fun n => n.Prime),
            χ (n : ZMod q)‖ := by rw [hF_eq2]
      _ ≤ M * (M0 : ℝ) := hbound_fiber
      _ ≤ M * (x / (P : ℝ)) := mul_le_mul_of_nonneg_left hM0_div hM
      _ = M * x / (∏ i, a i) := by dsimp [P]; ring

private theorem sum_pi_snoc_split_z4q9m {d : ℕ} (B : Finset ℕ)
    (Q : (Fin (d + 1) → ℕ) → Prop) [DecidablePred Q]
    (F : (Fin (d + 1) → ℕ) → ℂ) :
    (∑ p ∈ (Fintype.piFinset fun _ : Fin (d + 1) => B).filter Q, F p) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin d => B),
        ∑ n ∈ B, if Q (Fin.snoc (α := fun _ => ℕ) a n) then F (Fin.snoc (α := fun _ => ℕ) a n) else 0 := by
  classical
  let Pd : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => B
  let Aall : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun _ : Fin (d + 1) => B
  have hconv : (∑ a ∈ Pd, ∑ n ∈ B,
      if Q (Fin.snoc (α := fun _ => ℕ) a n) then F (Fin.snoc (α := fun _ => ℕ) a n) else 0) =
      ∑ x ∈ Pd ×ˢ B, if Q (Fin.snoc x.1 x.2) then F (Fin.snoc x.1 x.2) else 0 := by
    rw [Finset.sum_product]
  change (∑ p ∈ Aall.filter Q, F p) = ∑ a ∈ Pd, ∑ n ∈ B,
    if Q (Fin.snoc (α := fun _ => ℕ) a n) then F (Fin.snoc (α := fun _ => ℕ) a n) else 0
  rw [hconv, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => Fin.snoc x.1 x.2) ?hmem ?hinj ?hsurj ?hval
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxAB, hxQ⟩ := hx
    rw [Finset.mem_product] at hxAB
    obtain ⟨hxA, hxB⟩ := hxAB
    rw [Finset.mem_filter]
    refine ⟨?_ , hxQ⟩
    rw [Fintype.mem_piFinset] at hxA ⊢
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hxB
    | cast j => simpa using hxA j
  · intro x1 _ x2 _ heq
    apply Prod.ext
    · funext i
      have h := congrFun heq i.castSucc
      simpa using h
    · have h := congrFun heq (Fin.last d)
      simpa using h
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpA, hpQ⟩ := hp
    rw [Fintype.mem_piFinset] at hpA
    have hinit : Fin.init p ∈ Pd := by
      dsimp [Pd]
      rw [Fintype.mem_piFinset]
      intro i
      exact hpA i.castSucc
    have hlast : p (Fin.last d) ∈ B := hpA (Fin.last d)
    refine ⟨(Fin.init p, p (Fin.last d)), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hinit, hlast⟩, ?_⟩
      simpa using hpQ
    · change Fin.snoc (α := fun _ => ℕ) (Fin.init p) (p (Fin.last d)) = p
      exact Fin.snoc_init_self p
  · intro x hx
    rfl

/-- LEAF: CITED. P0069 page 33. Principal reference asymptotic for one affine
prime cell. The paper states the Buchstab integral calculation for the selected
regions. This is its lab form in prime coordinates. It needs prime sum to integral
comparison on the left section. DOI 10.1017/CBO9780511526091.004. -/
theorem leaf_cell_principal_asymptotic (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  sorry

private theorem one_apply_primeCellCount_ne_zero_z4q9m {r : ℕ} {δ x : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 1 < x)
    (q : ℕ) (hq : 1 ≤ q) (hsmall : (q : ℝ) < x ^ δ) {k : ℕ}
    (hk : primeCellCount r δ rows x k ≠ 0) :
    (1 : DirichletCharacter ℂ q) (k : ZMod q) = 1 := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  unfold primeCellCount at hk
  have hpos : 0 < ((Fintype.piFinset fun _ : Fin r => k.divisors).filter
      (fun p : Fin r → ℕ =>
        (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card :=
    Nat.pos_of_ne_zero (by exact_mod_cast hk)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  obtain ⟨_, hprod, hconds, _⟩ := hp
  have hpi_gt_q : ∀ i : Fin r, (q : ℝ) < (p i : ℝ) := by
    intro i
    have hle : x ^ δ ≤ (p i : ℝ) := by
      have hlog : Real.log (x ^ δ) ≤ Real.log (p i : ℝ) := by
        rw [Real.log_rpow hx0 δ]
        exact (le_div_iff₀ hL).mp (hconds i).2
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 δ)
        (by exact_mod_cast (hconds i).1.pos)).mp hlog
    exact lt_of_lt_of_le hsmall hle
  have hcop : ∀ i : Fin r, Nat.Coprime (p i) q := by
    intro i
    rw [(hconds i).1.coprime_iff_not_dvd]
    intro hdvd
    have hle : p i ≤ q := Nat.le_of_dvd (by omega) hdvd
    have hle' : (p i : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
    linarith [hpi_gt_q i]
  have hkcop : Nat.Coprime k q := by
    rw [← hprod]
    exact Nat.coprime_fintype_prod_left_iff.mpr hcop
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hkcop)

/-- LEAF: EASY. Baker, Harman and Pintz, page 33. The modulus is below the smallest
prime in a contributing tuple. The principal character gives the unweighted
average. Use primeCellCount_eq_zero and ZMod.isUnit_iff_coprime. -/
theorem leaf_cell_principal_character (r : ℕ) {δ x : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 1 < x)
    (q : ℕ) (hq : 1 ≤ q) (hsmall : (q : ℝ) < x ^ δ) :
    referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ q) =
      (((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x : ℝ) : ℂ) := by
  unfold referenceAverage
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount r δ rows x k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q) =
        (primeCellCount r δ rows x k : ℂ) := by
    intro k hk
    by_cases h0 : primeCellCount r δ rows x k = 0
    · simp [h0]
    · rw [one_apply_primeCellCount_ne_zero_z4q9m rows hx q hq hsmall h0, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Complex.ofReal_div]

/-- LEAF: MEDIUM. Baker, Harman and Pintz, page 33. Cancel the character over
one terminal prime interval above the fixed power cutoff. The relative width
and the logarithmic factor allow for the later sum over the preceding primes.
Use t131_thetaChi_delta_bound and t131_abel_bound from P02PrimeDensity. -/
theorem leaf_terminal_prime_interval_cancel {δ : ℝ} (hδ : 0 < δ)
    (r : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ m n : ℕ, m < n → x ^ δ ≤ ((m + 1 : ℕ) : ℝ) → (n : ℝ) ≤ x →
        ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖ ≤
          (C * (referenceWidth x / x) * Real.log x ^ (-A) /
            (1 + Real.log x) ^ r) * (n : ℝ) := by
  obtain ⟨c, K, hc, hK, hθ⟩ :=
    LeanLab.BHP1997.P02PrimeDensity.t131_thetaChi_delta_bound (2 * A) (by linarith)
  have hlam : 0 < c * Real.sqrt (δ / 2) :=
    mul_pos hc (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨C1, X1, hC1, hE1⟩ :=
    exp_neg_rpow_le_target_z4q9m hlam (by norm_num : (1 / 3 : ℝ) < 1 / 2) hA r
  have hlam2 : 0 < δ / 2 := by linarith
  obtain ⟨C2, X2, hC2, hE2⟩ :=
    exp_neg_rpow_le_target_z4q9m (lam := δ / 2) (p := 1) hlam2 (by norm_num) hA r
  let C : ℝ := (2 * K / δ) * C1 + (4 / δ) * C2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hgood : ∀ᶠ x : ℝ in atTop,
      X1 ≤ x ∧ X2 ≤ x ∧ 4 ≤ x ∧ 1 ≤ Real.log x ∧ 4 / δ ^ 2 ≤ Real.log x ∧
        2 * Real.log 2 / δ ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop X1, eventually_ge_atTop X2, eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop
        (max (1 : ℝ) (max (4 / δ ^ 2) (2 * Real.log 2 / δ)))] with x hx1 hx2 hx4 hxL
    refine ⟨hx1, hx2, hx4, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) hxL
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxL
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxL
  obtain ⟨X, hX⟩ := eventually_atTop.mp hgood
  refine ⟨C, X, hC, ?_⟩
  intro x hx q hq hqlog χ hχ m n hmn hm hn
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨hxX1, hxX2, hx4, hxL1, hxL4, hxL2⟩ := hX x hx
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hL1 : 1 ≤ L := by simpa [L] using hxL1
  have hLge4 : 4 / δ ^ 2 ≤ L := by simpa [L] using hxL4
  have hLge2 : 2 * Real.log 2 / δ ≤ L := by simpa [L] using hxL2
  have hlog4 : Real.log (4 : ℝ) ≤ δ * L := by
    have hlog4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have hmult := mul_le_mul_of_nonneg_left hLge2 hδ.le
    have hleft : δ * (2 * Real.log 2 / δ) = 2 * Real.log 2 := by
      field_simp [hδ.ne']
    rw [hleft] at hmult
    linarith
  have hxδ_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hxδ4 : (4 : ℝ) ≤ x ^ δ := by
    have hlog : Real.log (4 : ℝ) ≤ Real.log (x ^ δ) := by
      rw [Real.log_rpow hx0 δ]
      exact hlog4
    exact (Real.log_le_log_iff (by norm_num) hxδ_pos).mp hlog
  have hm1_ge4 : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := hxδ4.trans hm
  have hm_ge3 : 3 ≤ m := by
    have hnat : 4 ≤ m + 1 := by exact_mod_cast hm1_ge4
    omega
  have hm_pos : 0 < m := by omega
  have hlogm1 : δ * L ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (x ^ δ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hxδ_pos hm
    rwa [Real.log_rpow hx0 δ] at h1
  have hlog2_le_half : Real.log 2 ≤ (δ / 2) * L := by
    have hmul := mul_le_mul_of_nonneg_left hLge2 (by positivity : (0 : ℝ) ≤ δ / 2)
    have hleft : (δ / 2) * (2 * Real.log 2 / δ) = Real.log 2 := by
      field_simp [hδ.ne']
    rwa [hleft] at hmul
  have hlogm : (δ / 2) * L ≤ Real.log (m : ℝ) := by
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hnat : m + 1 ≤ 2 * m := by omega
      exact_mod_cast hnat
    have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
      Real.log_le_log (by positivity) hm1_le
    have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hq_y : ∀ y : ℝ, 2 ≤ y → (δ / 2) * L ≤ Real.log y →
      (q : ℝ) ≤ Real.log y ^ (2 * A) := by
    intro y hy2 hlogy
    have hLbase : L ≤ ((δ / 2) * L) ^ 2 := by
      have hcoef : 1 ≤ (δ ^ 2 / 4) * L := by
        have hle := mul_le_mul_of_nonneg_left hLge4 (by positivity : (0 : ℝ) ≤ δ ^ 2 / 4)
        have hleft : (δ ^ 2 / 4) * (4 / δ ^ 2) = 1 := by
          field_simp [hδ.ne']
        rwa [hleft] at hle
      have hsq : ((δ / 2) * L) ^ 2 = (δ ^ 2 / 4) * L ^ 2 := by ring
      rw [hsq]
      calc L = L * 1 := by ring
        _ ≤ L * ((δ ^ 2 / 4) * L) :=
            mul_le_mul_of_nonneg_left hcoef hLpos.le
        _ = (δ ^ 2 / 4) * L ^ 2 := by ring
    have hbase_le : L ^ A ≤ (((δ / 2) * L) ^ 2) ^ A :=
      Real.rpow_le_rpow hLpos.le hLbase hA.le
    have hexp_eq : (((δ / 2) * L) ^ 2) ^ A = ((δ / 2) * L) ^ (2 * A) :=
      (Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ (δ / 2) * L) 2 A).symm
    have hpow_le : ((δ / 2) * L) ^ (2 * A) ≤ (Real.log y) ^ (2 * A) :=
      Real.rpow_le_rpow (by positivity) hlogy (by positivity)
    calc (q : ℝ) ≤ L ^ A := hqlog
      _ ≤ (((δ / 2) * L) ^ 2) ^ A := hbase_le
      _ = ((δ / 2) * L) ^ (2 * A) := hexp_eq
      _ ≤ (Real.log y) ^ (2 * A) := hpow_le
  let Theta : ℝ → ℂ := fun y =>
    ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => p.Prime),
      (Real.log (p : ℝ) : ℂ) * χ (p : ZMod q)
  let E : ℝ := Real.exp (-c * Real.sqrt ((δ / 2) * L))
  have hE_eq : E = Real.exp (-(c * Real.sqrt (δ / 2)) * Real.sqrt L) := by
    dsimp [E]
    congr 1
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ δ / 2) L]
    ring
  let Tgt : ℝ := (referenceWidth x / x) * L ^ (-A) / (1 + L) ^ r
  have hE1x : E ≤ C1 * Tgt := by
    have h := hE1 x hxX1
    rw [← hLdef] at h
    rw [← Real.sqrt_eq_rpow] at h
    rw [← hE_eq] at h
    calc E ≤ C1 * (referenceWidth x / x) * L ^ (-A) / (1 + L) ^ r := h
      _ = C1 * Tgt := by dsimp [Tgt]; ring
  have hE2x : Real.exp (-(δ / 2) * L) ≤ C2 * Tgt := by
    have h := hE2 x hxX2
    rw [Real.rpow_one, ← hLdef] at h
    calc Real.exp (-(δ / 2) * L) ≤
        C2 * (referenceWidth x / x) * L ^ (-A) / (1 + L) ^ r := h
      _ = C2 * Tgt := by dsimp [Tgt]; ring
  have htheta_y : ∀ y : ℝ, 2 ≤ y → (δ / 2) * L ≤ Real.log y → y ≤ (n : ℝ) →
      ‖Theta y‖ ≤ K * (n : ℝ) * E + 2 * Real.sqrt (n : ℝ) * L := by
    intro y hy2 hlogy hyn
    have h1 := hθ y hy2 q χ (hq_y y hy2 hlogy)
    have hdelta : Thm2.delta χ = 0 := by
      unfold Thm2.delta
      rw [if_neg hχ]
    rw [hdelta, zero_mul, sub_zero] at h1
    have hTheta_bound :
        ‖Theta y‖ ≤ K * y * Real.exp (-c * Real.sqrt (Real.log y)) +
          2 * Real.sqrt y * Real.log y := by
      simpa [Theta] using h1
    have hypos : 0 < y := by linarith
    have hynx : y ≤ x := hyn.trans hn
    have hEmono : Real.exp (-c * Real.sqrt (Real.log y)) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hs : Real.sqrt ((δ / 2) * L) ≤ Real.sqrt (Real.log y) :=
        Real.sqrt_le_sqrt hlogy
      have hcs : c * Real.sqrt ((δ / 2) * L) ≤ c * Real.sqrt (Real.log y) :=
        mul_le_mul_of_nonneg_left hs hc.le
      have hsqrtprod : Real.sqrt ((δ / 2) * L) =
          Real.sqrt (δ / 2) * Real.sqrt L := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ δ / 2) L]
      rw [hsqrtprod] at hcs
      rw [hsqrtprod]
      linarith
    have hE_nonneg : 0 ≤ E := (Real.exp_pos _).le
    have hfirst : K * y * Real.exp (-c * Real.sqrt (Real.log y)) ≤
        K * (n : ℝ) * E := by
      calc K * y * Real.exp (-c * Real.sqrt (Real.log y))
          ≤ K * y * E := mul_le_mul_of_nonneg_left hEmono (by positivity)
        _ ≤ K * (n : ℝ) * E := by
            apply mul_le_mul_of_nonneg_right _ hE_nonneg
            exact mul_le_mul_of_nonneg_left hyn hK.le
    have hsecond : 2 * Real.sqrt y * Real.log y ≤ 2 * Real.sqrt (n : ℝ) * L := by
      have hsqrt_le : Real.sqrt y ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hyn
      have hlog_le : Real.log y ≤ L := by
        have h := Real.log_le_log hypos hynx
        simpa [L] using h
      have hlog_nonneg : 0 ≤ Real.log y :=
        le_trans (mul_pos (by linarith : (0 : ℝ) < δ / 2) hLpos).le hlogy
      have h1' : 2 * Real.sqrt y ≤ 2 * Real.sqrt (n : ℝ) := by linarith
      have h2' : 2 * Real.sqrt y * Real.log y ≤
          2 * Real.sqrt (n : ℝ) * Real.log y :=
        mul_le_mul_of_nonneg_right h1' hlog_nonneg
      have h3' : 2 * Real.sqrt (n : ℝ) * Real.log y ≤ 2 * Real.sqrt (n : ℝ) * L :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    calc ‖Theta y‖ ≤ K * y * Real.exp (-c * Real.sqrt (Real.log y)) +
          2 * Real.sqrt y * Real.log y := hTheta_bound
      _ ≤ K * (n : ℝ) * E + 2 * Real.sqrt (n : ℝ) * L := add_le_add hfirst hsecond
  let b : ℕ → ℂ := fun j => if j.Prime then (Real.log (j : ℝ) : ℂ) * χ (j : ZMod q) else 0
  let w : ℕ → ℝ := fun j => 1 / Real.log (j : ℝ)
  let C0 : ℝ := 2 * K * (n : ℝ) * E + 4 * Real.sqrt (n : ℝ) * L
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  have hpartial : ∀ k : ℕ, m ≤ k → k ≤ n →
      ‖∑ j ∈ Finset.Ioc m k, b j‖ ≤ C0 := by
    intro k hmk hkn
    by_cases hkm : k = m
    · subst k
      have hzero : ∑ j ∈ Finset.Ioc m m, b j = 0 := by simp
      rw [hzero, norm_zero]
      exact hC0
    · have hk_gt : m < k := lt_of_le_of_ne hmk (Ne.symm hkm)
      have hk3 : 3 ≤ k := le_trans hm_ge3 hmk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hlogk_ge : (δ / 2) * L ≤ Real.log (k : ℝ) := by
        have hmk' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
        have hmono : Real.log (m : ℝ) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by exact_mod_cast hm_pos) hmk'
        linarith
      have hlogk_le : Real.log (k : ℝ) ≤ L := by
        have hmono : Real.log (k : ℝ) ≤ Real.log x :=
          Real.log_le_log hkpos (hkn'.trans hn)
        simpa [L] using hmono
      have hsplit_sum : Theta (k : ℝ) = Theta (m : ℝ) +
          ∑ j ∈ (Finset.Ioc m k).filter (fun j => j.Prime),
            (Real.log (j : ℝ) : ℂ) * χ (j : ZMod q) := by
        dsimp [Theta]
        rw [Nat.floor_natCast, Nat.floor_natCast]
        have hsplit : (Finset.Ioc 0 k).filter (fun j => j.Prime) =
            (Finset.Ioc 0 m).filter (fun j => j.Prime) ∪
              (Finset.Ioc m k).filter (fun j => j.Prime) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
          constructor
          · rintro ⟨⟨h0, hkj⟩, hp⟩
            by_cases hjm : j ≤ m
            · exact Or.inl ⟨⟨h0, hjm⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, hkj⟩, hp⟩
          · rintro (⟨⟨h0, hjm⟩, hp⟩ | ⟨⟨hmj, hkj⟩, hp⟩)
            · exact ⟨⟨h0, le_trans hjm hmk⟩, hp⟩
            · exact ⟨⟨by omega, hkj⟩, hp⟩
        have hdisj : Disjoint ((Finset.Ioc 0 m).filter (fun j => j.Prime))
            ((Finset.Ioc m k).filter (fun j => j.Prime)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hj1 hj2
          omega
        rw [hsplit, Finset.sum_union hdisj]
      have hbsum : ∑ j ∈ Finset.Ioc m k, b j =
          ∑ j ∈ (Finset.Ioc m k).filter (fun j => j.Prime),
            (Real.log (j : ℝ) : ℂ) * χ (j : ZMod q) := by
        rw [Finset.sum_filter]
      have hdiff : ∑ j ∈ (Finset.Ioc m k).filter (fun j => j.Prime),
            (Real.log (j : ℝ) : ℂ) * χ (j : ZMod q) =
          Theta (k : ℝ) - Theta (m : ℝ) := by
        rw [hsplit_sum]
        ring
      rw [hbsum, hdiff]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      have hthk := htheta_y (k : ℝ) hk2 hlogk_ge hkn'
      have hthm := htheta_y (m : ℝ) hm2 hlogm (by exact_mod_cast hmn.le)
      have htri := norm_sub_le (Theta (k : ℝ)) (Theta (m : ℝ))
      have hsum_bound : ‖Theta (k : ℝ)‖ + ‖Theta (m : ℝ)‖ ≤ C0 := by
        dsimp [C0]
        linarith
      exact htri.trans hsum_bound
  have hwpos : ∀ k, m < k → k ≤ n + 1 → 0 < w k := by
    intro k hmk hk
    have hk4 : 4 ≤ k := by omega
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    dsimp [w]
    exact one_div_pos.mpr (Real.log_pos hk1)
  have hwdec : ∀ k, m < k → k ≤ n → w (k + 1) ≤ w k := by
    intro k hmk hkn
    have hk4 : 4 ≤ k := by omega
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.le_succ k
    dsimp [w]
    exact one_div_le_one_div_of_le hlogk hle
  have habel := LeanLab.BHP1997.P02PrimeDensity.t131_abel_bound (b := b) (w := w)
    (m := m) (n := n) (M := C0) (le_of_lt hmn) hC0 hpartial hwpos hwdec
  have hsum_eq : (∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)) =
      ∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkp : k.Prime
    · have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hkp.one_lt)
      have hlogc : (Real.log (k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
      rw [if_pos hkp]
      dsimp [b]
      rw [if_pos hkp]
      have hcastw : ((w k : ℝ) : ℂ) = ((Real.log (k : ℝ) : ℂ))⁻¹ := by
        dsimp [w]
        rw [one_div, Complex.ofReal_inv]
      rw [hcastw]
      rw [mul_assoc, mul_comm (χ (k : ZMod q)) ((Real.log (k : ℝ) : ℂ))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ hlogc, one_mul]
    · simp [b, w, hkp]
  have hm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ hLpos) hlogm1
  have hstep1 : C0 * w (m + 1) ≤ C0 / (δ * L) := by
    have hposδL : 0 < δ * L := mul_pos hδ hLpos
    have hle : w (m + 1) ≤ 1 / (δ * L) := by
      dsimp [w]
      exact one_div_le_one_div_of_le hposδL hlogm1
    calc C0 * w (m + 1) ≤ C0 * (1 / (δ * L)) :=
          mul_le_mul_of_nonneg_left hle hC0
      _ = C0 / (δ * L) := by ring
  have hTgt_nonneg : 0 ≤ Tgt := by
    dsimp [Tgt]
    have hYpos : 0 < referenceWidth x := by
      unfold referenceWidth
      positivity
    have hLApos : 0 < L ^ (-A) := Real.rpow_pos_of_pos hLpos _
    positivity
  have hterm1 : (2 * K * (n : ℝ) * E) / (δ * L) ≤
      (2 * K / δ) * C1 * Tgt * (n : ℝ) := by
    have hEL : E / L ≤ E := by
      rw [div_le_iff₀ hLpos]
      have hEpos : 0 ≤ E := (Real.exp_pos _).le
      nlinarith [hL1, hEpos]
    have hcoef1 : 0 ≤ 2 * K / δ := by positivity
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (2 * K * (n : ℝ) * E) / (δ * L)
        = (2 * K / δ) * (n : ℝ) * (E / L) := by
          field_simp [hδ.ne', hLpos.ne']
      _ ≤ (2 * K / δ) * (n : ℝ) * E := by
          apply mul_le_mul_of_nonneg_left hEL (by positivity)
      _ ≤ (2 * K / δ) * (n : ℝ) * (C1 * Tgt) := by
          apply mul_le_mul_of_nonneg_left hE1x (by positivity)
      _ = (2 * K / δ) * C1 * Tgt * (n : ℝ) := by ring
  have hmn1 : m + 1 ≤ n := hmn
  have hxδ_le_n : x ^ δ ≤ (n : ℝ) :=
    hm.trans (by exact_mod_cast hmn1)
  have hsqrt_xδ : Real.sqrt (x ^ δ) = Real.exp ((δ / 2) * L) := by
    have hxδeq : x ^ δ = Real.exp (δ * L) := by
      rw [Real.rpow_def_of_pos hx0, ← hLdef]
      congr 1
      ring
    rw [Real.sqrt_eq_rpow, hxδeq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hsqrt_ge_exp : Real.exp ((δ / 2) * L) ≤ Real.sqrt (n : ℝ) := by
    rw [← hsqrt_xδ]
    exact Real.sqrt_le_sqrt hxδ_le_n
  have hinv_sqrt : 1 / Real.sqrt (n : ℝ) ≤ Real.exp (-(δ / 2) * L) := by
    calc 1 / Real.sqrt (n : ℝ) ≤ 1 / Real.exp ((δ / 2) * L) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hsqrt_ge_exp
      _ = Real.exp (-(δ / 2) * L) := by
          rw [one_div, show -(δ / 2) * L = -((δ / 2) * L) by ring, Real.exp_neg]
  have hsqrt_le_n_exp : Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.exp (-(δ / 2) * L) := by
    have hnpos : 0 < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hdiv : Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt (n : ℝ) := by
      rw [eq_div_iff hsqrtpos.ne']
      exact Real.mul_self_sqrt hnpos.le
    rw [hdiv]
    calc (n : ℝ) / Real.sqrt (n : ℝ) = (n : ℝ) * (1 / Real.sqrt (n : ℝ)) := by ring
      _ ≤ (n : ℝ) * Real.exp (-(δ / 2) * L) :=
          mul_le_mul_of_nonneg_left hinv_sqrt hnpos.le
  have hterm2 : (4 * Real.sqrt (n : ℝ) * L) / (δ * L) ≤
      (4 / δ) * C2 * Tgt * (n : ℝ) := by
    have h1 : (4 * Real.sqrt (n : ℝ) * L) / (δ * L) =
        (4 / δ) * Real.sqrt (n : ℝ) := by
      field_simp [hδ.ne', hLpos.ne']
    rw [h1]
    calc (4 / δ) * Real.sqrt (n : ℝ)
        ≤ (4 / δ) * ((n : ℝ) * Real.exp (-(δ / 2) * L)) :=
          mul_le_mul_of_nonneg_left hsqrt_le_n_exp (by positivity)
      _ ≤ (4 / δ) * ((n : ℝ) * (C2 * Tgt)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hE2x (Nat.cast_nonneg n)
          · positivity
      _ = (4 / δ) * C2 * Tgt * (n : ℝ) := by ring
  have hC0_div : C0 / (δ * L) =
      (2 * K * (n : ℝ) * E) / (δ * L) +
        (4 * Real.sqrt (n : ℝ) * L) / (δ * L) := by
    dsimp [C0]
    ring
  have hstep2 : C0 / (δ * L) ≤ C * Tgt * (n : ℝ) := by
    rw [hC0_div]
    calc (2 * K * (n : ℝ) * E) / (δ * L) +
          (4 * Real.sqrt (n : ℝ) * L) / (δ * L)
        ≤ (2 * K / δ) * C1 * Tgt * (n : ℝ) +
          (4 / δ) * C2 * Tgt * (n : ℝ) := add_le_add hterm1 hterm2
      _ = C * Tgt * (n : ℝ) := by dsimp [C]; ring
  calc ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖
      = ‖∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ)‖ := by rw [hsum_eq]
    _ ≤ C0 * w (m + 1) := habel
    _ ≤ C0 / (δ * L) := hstep1
    _ ≤ C * Tgt * (n : ℝ) := hstep2
    _ = (C * (referenceWidth x / x) * Real.log x ^ (-A) /
          (1 + Real.log x) ^ r) * (n : ℝ) := by
        dsimp [Tgt]
        rw [hLdef]
        ring

/-- LEAF: MEDIUM. Baker, Harman and Pintz, page 33. Fix all but the final prime coordinate.
The bottom exponent, the product window and each affine row cut out an interval
in the final coordinate. Sum the interval errors using the harmonic bound on each
preceding coordinate. Use Fin.snoc, Finset.sum_fiberwise and
harmonic_floor_le_one_add_log to compare the finite sums. -/
private theorem primeCellCount_zero_eq_zero_of_ne_one_z4q9m
    {δ x : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) {k : ℕ} (hk : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  unfold primeCellCount
  have hzero : ((Fintype.piFinset fun _ : Fin 0 => k.divisors).filter
      (fun p : Fin 0 → ℕ =>
        (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hpass
    apply hk
    have h := hpass.1
    simpa using h.symm
  rw [hzero]
  simp

theorem leaf_cell_average_from_terminal_intervals (r : ℕ) {δ x : ℝ}
    (hδ : 0 < δ) (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 4 ≤ x)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {M : ℝ} (hM : 0 ≤ M)
    (hinterval : ∀ m n : ℕ, m < n → x ^ δ ≤ ((m + 1 : ℕ) : ℝ) → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖ ≤
        M * (n : ℝ)) :
    ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
      M * x * (1 + Real.log x) ^ r / referenceWidth x := by
  classical
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hWpos : 0 < referenceWidth x := by
    unfold referenceWidth
    positivity
  have hmain : ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (primeCellCount r δ rows x k : ℂ) * χ (k : ZMod q)‖ ≤
      M * x * (1 + Real.log x) ^ r := by
    cases r with
    | zero =>
      have hzero : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount 0 δ rows x k = 0 := by
        intro k hk
        rw [Finset.mem_Ioc] at hk
        have hwidth := referenceWidth_lt_half_x (by linarith : 3 ≤ x)
        have hxhalf : (2 : ℝ) ≤ x / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hdiff : 0 < x / 2 - referenceWidth x := by linarith [hwidth]
        have hlin : x - referenceWidth x =
            x / 2 + (x / 2 - referenceWidth x) := by ring
        have hfloor : 2 ≤ ⌊x - referenceWidth x⌋₊ := by
          apply Nat.le_floor
          rw [hlin]
          linarith
        have hkne : k ≠ 1 := by omega
        exact primeCellCount_zero_eq_zero_of_ne_one_z4q9m rows hkne
      have hsum0 : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hzero k hk]
        simp
      rw [hsum0, norm_zero]
      exact mul_nonneg (mul_nonneg hM hx0.le) (pow_nonneg (by linarith) _)
    | succ d =>
      change ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q)‖ ≤
        M * x * (1 + Real.log x) ^ (d + 1)
      let W : Finset ℕ := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
      let B : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
      let Q : (Fin (d + 1) → ℕ) → Prop := fun p =>
        (∏ i, p i) ∈ W ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)
      let Pk : ℕ → (Fin (d + 1) → ℕ) → Prop := fun k p =>
        (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)
      let FEAS : Finset (Fin (d + 1) → ℕ) :=
        (Fintype.piFinset fun _ : Fin (d + 1) => B).filter Q
      have hk_pos : ∀ k ∈ W, 0 < k := by
        intro k hk
        rw [Finset.mem_Ioc] at hk
        have hwidth := referenceWidth_lt_half_x (by linarith : 3 ≤ x)
        have hxhalf : (2 : ℝ) ≤ x / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hdiff : 0 < x / 2 - referenceWidth x := by linarith [hwidth]
        have hlin : x - referenceWidth x =
            x / 2 + (x / 2 - referenceWidth x) := by ring
        have hfloor : 2 ≤ ⌊x - referenceWidth x⌋₊ := by
          apply Nat.le_floor
          rw [hlin]
          linarith
        omega
      have hk_le_floor : ∀ k ∈ W, k ≤ ⌊x⌋₊ := by
        intro k hk
        rw [Finset.mem_Ioc] at hk
        exact hk.2
      have hfiber : ∀ k ∈ W,
          ((Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter (Pk k)) =
            (FEAS.filter (fun p => (∏ i, p i) = k)) := by
        intro k hk
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hdiv, hPk⟩
          obtain ⟨hprod, hcoord, hrow⟩ := hPk
          have hpB : p ∈ (Fintype.piFinset fun _ : Fin (d + 1) => B) := by
            rw [Fintype.mem_piFinset] at hdiv ⊢
            intro i
            have hdvd : p i ∣ k := by
              rw [← hprod]
              exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
            have hpi_le : p i ≤ ⌊x⌋₊ := by
              have h := Nat.le_of_dvd (hk_pos k hk) hdvd
              exact le_trans h (hk_le_floor k hk)
            dsimp [B]
            rw [Finset.mem_range]
            omega
          refine ⟨⟨hpB, ?_⟩, hprod⟩
          refine ⟨?_, hcoord, hrow⟩
          dsimp [W]
          rw [hprod]
          exact hk
        · rintro ⟨⟨hpB, hQ⟩, hprod⟩
          refine ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset] at hpB ⊢
            intro i
            have hdvd : p i ∣ k := by
              rw [← hprod]
              exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
            exact Nat.mem_divisors.mpr ⟨hdvd, (hk_pos k hk).ne'⟩
          · exact ⟨hprod, hQ.2.1, hQ.2.2⟩
      have hterm_k : ∀ k ∈ W,
          (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q) =
            ∑ p ∈ (Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter (Pk k),
              ∏ i : Fin (d + 1), χ (p i : ZMod q) := by
        intro k hk
        let Fk : Finset (Fin (d + 1) → ℕ) :=
          (Fintype.piFinset fun _ : Fin (d + 1) => k.divisors).filter (Pk k)
        have hcard : (primeCellCount (d + 1) δ rows x k : ℂ) =
            ∑ p ∈ Fk, (1 : ℂ) := by
          unfold primeCellCount
          change ((Fk.card : ℝ) : ℂ) = ∑ p ∈ Fk, (1 : ℂ)
          push_cast
          rw [Finset.card_eq_sum_ones]
          push_cast
          apply Finset.sum_congr rfl
          intro p hp
          rfl
        calc (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q)
            = (∑ p ∈ Fk, (1 : ℂ)) * χ (k : ZMod q) := by rw [hcard]
          _ = ∑ p ∈ Fk, (1 : ℂ) * χ (k : ZMod q) := by rw [Finset.sum_mul]
          _ = ∑ p ∈ Fk, ∏ i : Fin (d + 1), χ (p i : ZMod q) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [one_mul]
              have hprod : (∏ i, p i) = k := (Finset.mem_filter.mp hp).2.1
              have hcastprod : (k : ZMod q) = ∏ i : Fin (d + 1), (p i : ZMod q) := by
                rw [← hprod]
                exact Nat.cast_prod p Finset.univ
              calc χ (k : ZMod q) =
                    χ (∏ i : Fin (d + 1), (p i : ZMod q)) := by rw [hcastprod]
                _ = ∏ i : Fin (d + 1), χ (p i : ZMod q) :=
                    map_prod χ (fun i : Fin (d + 1) => (p i : ZMod q)) Finset.univ
      have hS : (∑ k ∈ W, (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q))
          = ∑ p ∈ FEAS, ∏ i : Fin (d + 1), χ (p i : ZMod q) := by
        have hmap : ∀ p ∈ FEAS, (∏ i : Fin (d + 1), p i) ∈ W := by
          intro p hp
          have hq := (Finset.mem_filter.mp hp).2
          simpa [Q] using hq.1
        rw [← Finset.sum_fiberwise_of_maps_to (s := FEAS) (t := W)
          (g := fun p : Fin (d + 1) → ℕ => ∏ i, p i) hmap
          (f := fun p : Fin (d + 1) → ℕ => ∏ i : Fin (d + 1), χ (p i : ZMod q))]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← hfiber k hk]
        exact hterm_k k hk
      let Pd : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => B
      have hinner : ∀ a ∈ Pd,
          (∑ n ∈ B, if Q (Fin.snoc (α := fun _ => ℕ) a n) then
              (∏ i : Fin (d + 1), χ (((Fin.snoc (α := fun _ => ℕ) a n) i : ℕ) : ZMod q)) else 0) =
            (∏ i : Fin d, χ (a i : ZMod q)) *
              ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)),
                χ (n : ZMod q) := by
        intro a ha
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hQ : Q (Fin.snoc (α := fun _ => ℕ) a n)
        · rw [if_pos hQ, if_pos hQ]
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        · rw [if_neg hQ, if_neg hQ]
      have hterm_norm : ∀ a ∈ Pd,
          ‖(∏ i : Fin d, χ (a i : ZMod q)) *
            ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)),
              χ (n : ZMod q)‖ ≤ M * x / (∏ i : Fin d, a i) := by
        intro a ha
        by_cases hvalid : ∀ i : Fin d, (a i).Prime ∧
            δ ≤ Real.log (a i : ℝ) / Real.log x
        · have hfiber := fiber_sum_le_z4q9m hδ hx rows a hvalid q χ hM hinterval
          have hnormprefix : ‖∏ i : Fin d, χ (a i : ZMod q)‖ ≤ 1 := by
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
              (fun i _ => DirichletCharacter.norm_le_one χ (a i : ZMod q))
          calc ‖(∏ i : Fin d, χ (a i : ZMod q)) *
                ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)),
                  χ (n : ZMod q)‖
              = ‖∏ i : Fin d, χ (a i : ZMod q)‖ *
                  ‖∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter
                    (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)), χ (n : ZMod q)‖ := norm_mul _ _
            _ ≤ 1 * ‖∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter
                    (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)), χ (n : ZMod q)‖ :=
                mul_le_mul_of_nonneg_right hnormprefix (norm_nonneg _)
            _ = ‖∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter
                    (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)), χ (n : ZMod q)‖ := one_mul _
            _ ≤ M * x / (∏ i : Fin d, a i) := by
                simpa [W, Q] using hfiber
        · have hzero : (∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter
              (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)), χ (n : ZMod q)) = 0 := by
            apply Finset.sum_eq_zero
            intro n hn
            rw [Finset.mem_filter] at hn
            exfalso
            apply hvalid
            intro i
            have hcoord := hn.2.2.1 i.castSucc
            simpa [Fin.snoc_castSucc] using hcoord
          rw [hzero, mul_zero, norm_zero]
          exact div_nonneg (mul_nonneg hM hx0.le) (Nat.cast_nonneg _)
      have hnorm_bound : ‖∑ p ∈ FEAS, ∏ i : Fin (d + 1), χ (p i : ZMod q)‖ ≤
          ∑ a ∈ Pd, M * x / (∏ i : Fin d, a i) := by
        change ‖∑ p ∈ (Fintype.piFinset fun _ : Fin (d + 1) => B).filter Q,
          ∏ i : Fin (d + 1), χ (p i : ZMod q)‖ ≤
          ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B), M * x / (∏ i : Fin d, a i)
        rw [sum_pi_snoc_split_z4q9m (d := d) (B := B) (Q := Q)
          (F := fun p : Fin (d + 1) → ℕ => ∏ i : Fin (d + 1), χ (p i : ZMod q))]
        calc ‖∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
              ∑ n ∈ B, if Q (Fin.snoc (α := fun _ => ℕ) a n) then
                (∏ i : Fin (d + 1), χ (((Fin.snoc (α := fun _ => ℕ) a n) i : ℕ) : ZMod q)) else 0‖
            ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
                ‖∑ n ∈ B, if Q (Fin.snoc (α := fun _ => ℕ) a n) then
                  (∏ i : Fin (d + 1), χ (((Fin.snoc (α := fun _ => ℕ) a n) i : ℕ) : ZMod q)) else 0‖ :=
                norm_sum_le _ _
          _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
                ‖(∏ i : Fin d, χ (a i : ZMod q)) *
                  ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => Q (Fin.snoc (α := fun _ => ℕ) a n)),
                    χ (n : ZMod q)‖ := by
                apply Finset.sum_congr rfl
                intro a ha
                rw [hinner a ha]
          _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
                M * x / (∏ i : Fin d, a i) := Finset.sum_le_sum hterm_norm
      have hrecip_one : ∀ a : Fin d → ℕ,
          M * x / ((∏ i : Fin d, a i : ℕ) : ℝ) =
            M * x * ∏ i : Fin d, (1 / (a i : ℝ)) := by
        intro a
        have hcast : ((∏ i : Fin d, a i : ℕ) : ℝ) = ∏ i : Fin d, (a i : ℝ) := by
          rw [Nat.cast_prod]
        rw [hcast, div_eq_mul_inv]
        congr 1
        have hprod := (Finset.prod_inv_distrib (s := Finset.univ)
          (f := fun i : Fin d => (a i : ℝ))).symm
        rw [show (∏ i : Fin d, (a i : ℝ))⁻¹ =
            ∏ i : Fin d, (a i : ℝ)⁻¹ from hprod]
        apply Finset.prod_congr rfl
        intro i hi
        rw [one_div]
      have hprodsum : (∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
          ∏ i : Fin d, (1 / (a i : ℝ))) = (∑ n ∈ B, (1 / (n : ℝ))) ^ d := by
        have h := Finset.sum_prod_piFinset (ι := Fin d) (s := B)
          (g := fun (_ : Fin d) (n : ℕ) => (1 : ℝ) / (n : ℝ))
        simpa using h
      have hsum_recip : (∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
            M * x / (∏ i : Fin d, a i)) =
          M * x * (∑ n ∈ B, (1 / (n : ℝ))) ^ d := by
        calc ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
              M * x / (∏ i : Fin d, a i)
            = ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
                M * x * ∏ i : Fin d, (1 / (a i : ℝ)) := by
                apply Finset.sum_congr rfl
                intro a ha
                exact hrecip_one a
          _ = M * x * ∑ a ∈ Fintype.piFinset (fun _ : Fin d => B),
                ∏ i : Fin d, (1 / (a i : ℝ)) := by
                rw [Finset.mul_sum]
          _ = M * x * (∑ n ∈ B, (1 / (n : ℝ))) ^ d := by rw [hprodsum]
      have hsumB : (∑ n ∈ B, (1 / (n : ℝ))) ≤ 1 + Real.log x := by
        have hB_eq : B = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
          ext n
          simp only [B, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 ⌊x⌋₊ := by simp
        rw [hB_eq, Finset.sum_insert hnotmem]
        have hzero : (1 / ((0 : ℕ) : ℝ)) = 0 := by norm_num
        rw [hzero, zero_add]
        have hharm : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (n : ℝ))) =
            (harmonic ⌊x⌋₊ : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [one_div]
        rw [hharm]
        exact harmonic_floor_le_one_add_log x (by linarith)
      have hfin : (∑ a ∈ Pd, M * x / (∏ i : Fin d, a i)) ≤
          M * x * (1 + Real.log x) ^ (d + 1) := by
        calc (∑ a ∈ Pd, M * x / (∏ i : Fin d, a i))
            = M * x * (∑ n ∈ B, (1 / (n : ℝ))) ^ d := hsum_recip
          _ ≤ M * x * (1 + Real.log x) ^ d := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hx0.le)
              exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => by positivity) hsumB d
          _ ≤ M * x * (1 + Real.log x) ^ (d + 1) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + Real.log x) (Nat.le_succ d))
                (mul_nonneg hM hx0.le)
      calc ‖∑ k ∈ W, (primeCellCount (d + 1) δ rows x k : ℂ) * χ (k : ZMod q)‖
          = ‖∑ p ∈ FEAS, ∏ i : Fin (d + 1), χ (p i : ZMod q)‖ := by rw [hS]
        _ ≤ ∑ a ∈ Pd, M * x / (∏ i : Fin d, a i) := hnorm_bound
        _ ≤ M * x * (1 + Real.log x) ^ (d + 1) := hfin
  unfold referenceAverage
  rw [norm_div]
  have hnormw : ‖(referenceWidth x : ℂ)‖ = referenceWidth x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos]
  rw [hnormw]
  exact (div_le_div_iff_of_pos_right hWpos).mpr hmain

/-- P0069 page 33. The four leaf estimates give the reference density with
the specified principal mass. CONDITIONAL on those leaves. -/
theorem cellMass_reference_density (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ReferenceDensity (cellMass r δ rows) (primeCellCount r δ rows) := by
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := leaf_cell_principal_asymptotic r hδ rows A hA
  obtain ⟨Cn, Xn, hCn, hn⟩ := leaf_terminal_prime_interval_cancel hδ r A hA
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ^ A < x ^ δ := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A hδ).bound
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop (1 : ℝ)]
      with x hb hx
    have hL := (Real.log_pos hx).le
    have hx0 : 0 < x := by linarith
    have hr := Real.rpow_pos_of_pos hx0 δ
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
      Real.norm_of_nonneg hr.le] at hb
    linarith
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp hsmall
  refine ⟨max Cp Cn, max (max Xp Xn) (max Xq 4), ?_⟩
  intro x hx q hq hqlog χ
  have hxP : Xp ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxN : Xn ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxQ : Xq ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 < x := by linarith
  have hL := Real.log_pos hx1
  have hpow := Real.rpow_nonneg hL.le (-A)
  by_cases hχ : χ = 1
  · subst χ
    rw [leaf_cell_principal_character r rows hx1 q hq (hqlog.trans_lt (hXq x hxQ)),
      show Thm2.delta (1 : DirichletCharacter ℂ q) = 1 by simp [Thm2.delta],
      one_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (hp x hxP).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · let M := Cn * (referenceWidth x / x) * Real.log x ^ (-A) /
        (1 + Real.log x) ^ r
    have hY : 0 < referenceWidth x := by
      unfold referenceWidth
      positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hbound := leaf_cell_average_from_terminal_intervals r hδ rows hx4 χ hM
      (hn x hxN q hq hqlog χ hχ)
    have hden : (1 + Real.log x) ^ r ≠ 0 := by positivity
    have hx0 : x ≠ 0 := by linarith
    have heq : M * x * (1 + Real.log x) ^ r / referenceWidth x =
        Cn * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp
    rw [heq] at hbound
    simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, zero_div, sub_zero] using
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

/-- P0069 page 33. The exact prime cell reference density statement from job
P02. CONDITIONAL on the four design leaves. -/
theorem leaf_prime_cell_reference_density_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  refine ⟨cellMass r δ rows, ?_, cellMass_reference_density r hδ rows⟩
  cases r with
  | zero => simp [cellMass]
  | succ d =>
    unfold cellMass
    exact integral_nonneg fun _ => le_max_left _ _

end LeanLab.BHP1997.P02Buchstab.Task915
