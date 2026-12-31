/-
Mikawa, DOI 10.21099/tkbjm/1496164156, pages 359 to 360, display 24.
Used in Teräväinen, arXiv:1611.08585v2, display 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Vinogradov.Count
import LeanLab.Akeno2026.DecompJ267

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e e_neg e_add)

namespace LeanLab.Teravainen2016.P06

/-- A product of three positive indices has at most the square of its
divisor count many ordered representations with a fixed extra factor. -/
theorem typeII_sum_triple_product_le (S : Finset (ℕ × ℕ × ℕ)) (c T : ℕ)
    (hmaps : ∀ p ∈ S, c * p.1 * p.2.1 * p.2.2 ∈ Icc 1 T)
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    (∑ p ∈ S, F (c * p.1 * p.2.1 * p.2.2)) ≤
      ∑ n ∈ Icc 1 T, (n.divisors.card : ℝ) ^ 2 * F n := by
  let prod (p : ℕ × ℕ × ℕ) := c * p.1 * p.2.1 * p.2.2
  let τ (n : ℕ) : ℝ := n.divisors.card
  have hfiber (n : ℕ) (hn : n ∈ Icc 1 T) :
      ((S.filter fun p => prod p = n).card : ℝ) ≤ τ n ^ 2 := by
    have hn₀ : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hcard : (S.filter fun p => prod p = n).card ≤
        (n.divisors ×ˢ n.divisors).card := by
      refine card_le_card_of_injOn (fun p => (p.1, p.2.1)) ?_ ?_
      · intro p hp
        have he := (mem_filter.mp hp).2
        change c * p.1 * p.2.1 * p.2.2 = n at he
        apply mem_product.mpr
        constructor
        · exact Nat.mem_divisors.mpr ⟨⟨c * p.2.1 * p.2.2, by rw [← he]; ring⟩, hn₀⟩
        · exact Nat.mem_divisors.mpr ⟨⟨c * p.1 * p.2.2, by rw [← he]; ring⟩, hn₀⟩
      · intro p hp r hr he
        obtain ⟨hpm, hpe⟩ := mem_filter.mp hp
        have hre := (mem_filter.mp hr).2
        have hg := congrArg Prod.fst he
        have hj := congrArg Prod.snd he
        change p.1 = r.1 at hg
        change p.2.1 = r.2.1 at hj
        change c * p.1 * p.2.1 * p.2.2 = n at hpe
        change c * r.1 * r.2.1 * r.2.2 = n at hre
        have hpos : 0 < c * p.1 * p.2.1 := by
          have hp := (mem_Icc.mp (hmaps p hpm)).1
          by_contra! h
          simp [Nat.eq_zero_of_le_zero h] at hp
        have hh := Nat.eq_of_mul_eq_mul_left hpos (hpe.trans (by simpa only [← hg, ← hj] using hre.symm))
        exact Prod.ext hg (Prod.ext hj hh)
    rw [card_product, ← pow_two] at hcard
    dsimp [τ]
    exact_mod_cast hcard
  change (∑ p ∈ S, F (prod p)) ≤ ∑ n ∈ Icc 1 T, τ n ^ 2 * F n
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun n hn => ?_
  calc
    _ = ((S.filter fun p => prod p = n).card : ℝ) * F n := by
      rw [sum_congr rfl (fun p hp => congrArg F (mem_filter.mp hp).2),
        sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfiber n hn) (hF n)

/-- Group the three nonzero indices in the differenced quadratic kernel
by their product and apply the linear rational-frequency estimate. -/
theorem typeII_mikawa_triple_rational_sq_le {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (ha : IsCoprime a (q : ℤ)) {α Y : ℝ}
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (hY : 0 ≤ Y) (D J H : ℕ) :
    let T := 2 * D * J * H
    (∑ g ∈ Icc 1 D, ∑ j ∈ Icc 1 J, ∑ h ∈ Icc 1 H,
      G Y (α * (2 * g * j * h))) ^ 2 ≤
      ((T : ℝ) * (1 + Real.log T) ^ 16) *
        (Y * ((T : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q))) := by
  intro T
  let S := Icc 1 D ×ˢ (Icc 1 J ×ˢ Icc 1 H)
  let prod (p : ℕ × ℕ × ℕ) := 2 * p.1 * p.2.1 * p.2.2
  let τ (n : ℕ) : ℝ := n.divisors.card
  let F (n : ℕ) := G Y (α * n)
  have hF (n : ℕ) : 0 ≤ F n := G_nonneg hY _
  have hmaps (p : ℕ × ℕ × ℕ) (hp : p ∈ S) : prod p ∈ Icc 1 T := by
    obtain ⟨hg, hjh⟩ := mem_product.mp hp
    obtain ⟨hj, hh⟩ := mem_product.mp hjh
    obtain ⟨hg₀, hgD⟩ := mem_Icc.mp hg
    obtain ⟨hj₀, hjJ⟩ := mem_Icc.mp hj
    obtain ⟨hh₀, hhH⟩ := mem_Icc.mp hh
    refine mem_Icc.mpr ⟨Nat.succ_le_of_lt (by dsimp [prod]; positivity), ?_⟩
    dsimp [prod, T]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hgD) hjJ) hhH
  have hgroup :
      (∑ g ∈ Icc 1 D, ∑ j ∈ Icc 1 J, ∑ h ∈ Icc 1 H, G Y (α * (2 * g * j * h))) ≤
        ∑ n ∈ Icc 1 T, τ n ^ 2 * F n := by
    have he := typeII_sum_triple_product_le S 2 T hmaps F hF
    simpa only [S, sum_product, F, τ, Nat.cast_mul, Nat.cast_ofNat] using he
  have hmoment : (∑ n ∈ Icc 1 T, (τ n ^ 2) ^ 2) ≤ (T : ℝ) * (1 + Real.log T) ^ 16 := by
    calc
      _ ≤ ∑ n ∈ Icc 1 T, (T : ℝ) * (τ n ^ 4 / n) := by
        refine sum_le_sum fun n hn => ?_
        have hn₀ : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
        have hnT : (n : ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hn).2
        rw [← pow_mul]
        calc
          τ n ^ (2 * 2) = (n : ℝ) * (τ n ^ 4 / n) := by norm_num; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hnT (by positivity)
      _ = (T : ℝ) * LeanLab.Akeno2026.DecompJ267.divisorHarmonic221 4 T := by
        rw [← mul_sum]
        rfl
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (LeanLab.Akeno2026.DecompJ267.divisorHarmonic_log_bound221 4 T) (Nat.cast_nonneg _)
  have hkernel : (∑ n ∈ Icc 1 T, F n ^ 2) ≤
      Y * ((T : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q)) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 T, Y * F n := by
        refine sum_le_sum fun n _ => ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (G_le Y _) (hF n)
      _ = Y * ∑ n ∈ Icc 1 T, F n := (mul_sum _ _ _).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_G_le hq ha hα T hY) hY
  refine (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => G_nonneg hY _) hgroup 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq _ (fun n => τ n ^ 2) F).trans
    (mul_le_mul hmoment hkernel (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- Expanding the positive Fejér kernel and grouping the signed Fourier
indices bounds the sum by its diagonal and the positive-frequency norms. -/
theorem typeII_fejer_sum_le {ι : Type*} (P : Finset ι) (θ : ι → ℝ)
    (H : ℕ) (hH : 0 < H) :
    (∑ d ∈ P, ‖∑ n ∈ range H, e ((n : ℝ) * θ d)‖ ^ 2 / (H : ℝ)) ≤
      P.card + 2 * ∑ h ∈ Icc 1 H, ‖∑ d ∈ P, e ((h : ℝ) * θ d)‖ := by
  let S := range H ×ˢ range H
  let I := Ioc (-(H : ℤ) - 1) (H : ℤ)
  let diff (p : ℕ × ℕ) := (p.1 : ℤ) - (p.2 : ℤ)
  let Z (h : ℤ) := ∑ d ∈ P, e ((h : ℝ) * θ d)
  have hmaps (p : ℕ × ℕ) (hp : p ∈ S) : diff p ∈ I := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hl := mem_range.mp h₁
    have hr := mem_range.mp h₂
    exact mem_Ioc.mpr ⟨by dsimp [diff]; omega, by dsimp [diff]; omega⟩
  have hfiber (h : ℤ) : ((S.filter fun p => diff p = h).card : ℝ) ≤ H := by
    have hc := card_le_card_of_injOn (s := S.filter fun p => diff p = h)
      (t := range H) Prod.snd
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2)
      (by
        intro p hp r hr he
        have hp' := (mem_filter.mp hp).2
        have hr' := (mem_filter.mp hr).2
        dsimp [diff] at hp' hr'
        exact Prod.ext (by omega) he)
    rw [card_range] at hc
    exact_mod_cast hc
  have hid :
      (↑(∑ d ∈ P, ‖∑ n ∈ range H, e ((n : ℝ) * θ d)‖ ^ 2) : ℂ) = ∑ p ∈ S, Z (diff p) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum, S, Z, sum_product]
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun m _ => sum_congr rfl fun d _ => ?_
    rw [← e_neg, ← e_add]
    congr 1
    simp only [diff, Int.cast_sub, Int.cast_natCast]
    ring
  have hub : (∑ d ∈ P, ‖∑ n ∈ range H, e ((n : ℝ) * θ d)‖ ^ 2 / (H : ℝ)) ≤
      ∑ h ∈ I, ‖Z h‖ := by
    rw [← sum_div]
    apply (div_le_iff₀ (by exact_mod_cast hH)).mpr
    have he : ‖(↑(∑ d ∈ P, ‖∑ n ∈ range H, e ((n : ℝ) * θ d)‖ ^ 2) : ℂ)‖ =
        ∑ d ∈ P, ‖∑ n ∈ range H, e ((n : ℝ) * θ d)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← he, hid, ← sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun h _ => ?_
    rw [sum_congr rfl (fun p hp => congrArg Z (mem_filter.mp hp).2),
      sum_const, nsmul_eq_mul, norm_mul, norm_natCast, mul_comm _ (H : ℝ)]
    exact mul_le_mul_of_nonneg_right (hfiber h) (norm_nonneg _)
  have hsplit : I = Ioc (-(H : ℤ) - 1) (0 : ℤ) ∪ Ioc 0 (H : ℤ) :=
    (Ioc_union_Ioc_eq_Ioc (by omega) (Int.natCast_nonneg H)).symm
  have hsplit' : Ioc (-(H : ℤ) - 1) (0 : ℤ) =
      Ioc (-(H : ℤ) - 1) (-1 : ℤ) ∪ Ioc (-1) (0 : ℤ) :=
    (Ioc_union_Ioc_eq_Ioc (by omega) (by decide)).symm
  have hzero : Ioc (-1 : ℤ) 0 = {0} := by
    ext z
    simp only [mem_Ioc, mem_singleton]
    omega
  have hZneg (h : ℤ) : ‖Z (-h)‖ = ‖Z h‖ := by
    simp only [Z, Int.cast_neg, neg_mul, e_neg, ← map_sum, Complex.norm_conj]
  have hpos : (∑ h ∈ Ioc (0 : ℤ) (H : ℤ), ‖Z h‖) =
      ∑ h ∈ Icc 1 H, ‖∑ d ∈ P, e ((h : ℝ) * θ d)‖ := by
    symm
    refine sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
    · intro h hh
      have hm := mem_Icc.mp hh
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro h _ k _ he
      exact_mod_cast he
    · intro h hh
      have hm := mem_Ioc.mp hh
      exact ⟨h.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg hm.1.le⟩
    · intro h _
      simp [Z]
  have hneg : (∑ h ∈ Ioc (-(H : ℤ) - 1) (-1 : ℤ), ‖Z h‖) =
      ∑ h ∈ Ioc (0 : ℤ) (H : ℤ), ‖Z h‖ := by
    refine sum_bij (fun h _ => -h) ?_ ?_ ?_ (fun h _ => (hZneg h).symm)
    · intro h hh
      have hm := mem_Ioc.mp hh
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro h _ k _ he
      exact neg_inj.mp he
    · intro h hh
      have hm := mem_Ioc.mp hh
      exact ⟨-h, mem_Ioc.mpr ⟨by omega, by omega⟩, neg_neg h⟩
  refine hub.trans ?_
  rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), hsplit',
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl), hzero, sum_singleton, hneg, hpos]
  have hZ0 : ‖Z 0‖ = P.card := by simp [Z, e]
  rw [hZ0]
  ring_nf
  rfl

end LeanLab.Teravainen2016.P06
