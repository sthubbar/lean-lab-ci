import LeanLab.Teravainen2016.Prop51Split1122b
import LeanLab.Teravainen2016.SingularLower1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: the local factor identity. At a prime `p` dividing `K` for which `c` is nonzero mod `p`
and `c - 1` is nonzero mod `p` when `p ≡ -1 (mod 4)` and `p ≠ 3`, the local singular factor
`singularLocal K c p` has no residue solution and equals the elementary factor
`(1 - 2/p)^{-1}` or `(1 - 1/p)^{-1}`, and `1` at `p = 3`. -/
theorem leaf_singularLocal_eq_gLoc {K c : ℤ} {p : ℕ} (hp : p.Prime)
    (hK : (p : ℤ) ∣ K) (h0 : ¬ (p : ℤ) ∣ c)
    (h1 : p % 4 = 3 → p ≠ 3 → ¬ (p : ℤ) ∣ c - 1) :
    singularLocal K c p =
      (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
        else (1 - 1 / (p : ℝ))⁻¹) := by
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hz : ∀ n : ℕ, ¬ (K * n + c) % (p : ℤ) = 0 := by
    intro n h
    apply h0
    have h3 : (p : ℤ) ∣ K * n + c := Int.dvd_of_emod_eq_zero h
    have h2 : (p : ℤ) ∣ K * n := dvd_mul_of_dvd_left hK _
    exact (dvd_add_right h2).mp h3
  have ho : p % 4 = 3 → p ≠ 3 → ∀ n : ℕ, ¬ (K * n + c) % (p : ℤ) = 1 := by
    intro h4 h3 n h
    apply h1 h4 h3
    have e : (K * n + c - 1) % (p : ℤ) = 0 := by
      rw [Int.sub_emod, h, Int.emod_eq_of_lt (by norm_num) hp1]; simp
    have h5 : (p : ℤ) ∣ K * n + (c - 1) := by
      have := Int.dvd_of_emod_eq_zero e
      rwa [add_sub_assoc] at this
    have h2 : (p : ℤ) ∣ K * n := dvd_mul_of_dvd_left hK _
    exact (dvd_add_right h2).mp h5
  unfold singularLocal
  split_ifs with h4 h3
  · rfl
  · rw [filter_false_of_mem (fun n _ => by
      rintro (h | h)
      · exact hz n h
      · exact ho h4 h3 n h)]
    simp
  · rw [filter_false_of_mem (fun n _ => hz n)]; simp

/-- LEAF: the residue count formula for `𝒬 = QRes Q (WW J w) b`. Its cardinality is `Q` times,
over the primes dividing `Q`, the inverse local factor `1` for `p ∣ W` and the elementary local
factor for `p ∤ W`. -/
theorem leaf_qres_card_formula {J w : ℕ} (hJ : 5 ≤ J) {b : ℤ} (hb : Amenable (WW J w) b)
    {Q : ℕ} (hQ : 1 ≤ Q) :
    (#(QRes Q (WW J w) b) : ℝ) =
      (Q : ℝ) * ∏ p ∈ Q.primeFactors,
        (if p ∣ (WW J w).toNat then (1 : ℝ) else
          (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
            else (1 - 1 / (p : ℝ))⁻¹))⁻¹ := by
  simpa [SingularLower1122d.gLoc] using
    (SingularLower1122d.qres_card_eq hJ hb hQ)

/-- LEAF: the product over the primes dividing `W = WW J w` of the elementary local factors is at
least a positive absolute constant times `(W / φ(W))^(3/2)`, uniformly for `5 ≤ J` and
`wBig ≤ w`. -/
theorem leaf_W_product_gLoc_lower :
    ∃ cW : ℝ, 0 < cW ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      cW * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) ≤
        ∏ p ∈ (WW J w).toNat.primeFactors,
          (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
            else (1 - 1 / (p : ℝ))⁻¹) := by
  obtain ⟨cS, hcSpos, hSing⟩ := SingularLower1122d.singular_series_lower_proved
  refine ⟨cS, hcSpos, ?_⟩
  intro J w hJ hw
  have hSw : ∀ q ∈ Sw w, q.Prime ∧ 5 ≤ q := Sw_spec w
  obtain ⟨b, hb, -, -, -, -, -, -, -, -, -, hb⟩ :=
    local_split J hJ (Sw w) hSw 0 (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hc0 : (0 : ℕ) ∈ QRes 1 (WW J w) b := by
    simp [QRes]
  have hSing' := hSing J w hJ hw b hb 1 (by omega) 0 hc0
  sorry

private theorem split_WW_facts {J w : ℕ} (hJ : 5 ≤ J) :
    ((WW J w).toNat : ℤ) = WW J w ∧ 2 ∣ (WW J w).toNat ∧ 3 ∣ (WW J w).toNat := by
  have hpos := WW_pos' J w
  have e : ((WW J w).toNat : ℤ) = WW J w := Int.toNat_of_nonneg hpos.le
  have h2 : (2 : ℤ) ∣ WW J w := by
    unfold WW Wmod
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
  have h3 : (3 : ℤ) ∣ WW J w := by
    unfold WW Wmod
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by norm_num) _) _
  refine ⟨e, ?_, ?_⟩
  · have : ((2 : ℕ) : ℤ) ∣ ((WW J w).toNat : ℤ) := by rw [e]; exact_mod_cast h2
    exact Int.natCast_dvd_natCast.mp this
  · have : ((3 : ℕ) : ℤ) ∣ ((WW J w).toNat : ℤ) := by rw [e]; exact_mod_cast h3
    exact Int.natCast_dvd_natCast.mp this

private theorem singularS_eq_prod_leaves {J w : ℕ} (hJ : 5 ≤ J) {b : ℤ}
    (hb : Amenable (WW J w) b) {Q : ℕ} (hQ : 1 ≤ Q) {c₀ : ℕ}
    (hc : c₀ ∈ QRes Q (WW J w) b) :
    singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) =
      ∏ p ∈ (Q * (WW J w).toNat).primeFactors,
        (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
          else (1 - 1 / (p : ℝ))⁻¹) := by
  obtain ⟨e, -, -⟩ := split_WW_facts (w := w) hJ
  set Wn := (WW J w).toNat with hWn
  unfold singularS
  have hK : ((Q : ℤ) * WW J w).natAbs = Q * Wn := by
    rw [← e]; exact_mod_cast Int.natAbs_natCast (Q * Wn)
  rw [hK]
  refine prod_congr rfl (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hcop : IsCoprime b (WW J w) := hb.2.2.1
  simp only [QRes, mem_filter, mem_range] at hc
  obtain ⟨-, hc1, hc2⟩ := hc
  have hpZ : (p : ℤ) ∣ (Q : ℤ) * WW J w := by
    rw [← e]; exact_mod_cast hpd
  have hp2 : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have := hpp.one_lt; omega
  refine leaf_singularLocal_eq_gLoc hpp hpZ ?_ ?_
  · intro h
    rcases (Nat.Prime.dvd_mul hpp).mp hpd with hq | hw
    · exact hp2 (hc1.isUnit_of_dvd' h (by exact_mod_cast hq) |> fun u => by
        rw [Int.isUnit_iff] at u; rcases u with u | u <;> rw [u] <;> simp)
    · have hwZ : (p : ℤ) ∣ WW J w := by rw [← e]; exact_mod_cast hw
      have hbp : (p : ℤ) ∣ b := (dvd_add_right (dvd_mul_of_dvd_left hwZ _)).mp h
      exact hp2 (hcop.isUnit_of_dvd' hbp hwZ |> fun u => by
        rw [Int.isUnit_iff] at u; rcases u with u | u <;> rw [u] <;> simp)
  · intro h4 h3 h
    rcases (Nat.Prime.dvd_mul hpp).mp hpd with hq | hw
    · exact hc2 p hpp h4 h3 hq h
    · have hwZ : (p : ℤ) ∣ WW J w := by rw [← e]; exact_mod_cast hw
      have h' : (p : ℤ) ∣ WW J w * c₀ + (b - 1) := by rwa [add_sub_assoc] at h
      have hbp : (p : ℤ) ∣ b - 1 := (dvd_add_right (dvd_mul_of_dvd_left hwZ _)).mp h'
      exact hb.2.2.2.1 p hpp h4 h3 hwZ hbp

private theorem singularS_factor_leaves {J w : ℕ} (hJ : 5 ≤ J) {b : ℤ}
    (hb : Amenable (WW J w) b) {Q : ℕ} (hQ : 1 ≤ Q) {c₀ : ℕ}
    (hc : c₀ ∈ QRes Q (WW J w) b) :
    singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) =
      (Q : ℝ) / #(QRes Q (WW J w) b) *
        ∏ p ∈ (WW J w).toNat.primeFactors,
          (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
            else (1 - 1 / (p : ℝ))⁻¹) := by
  set g : ℕ → ℝ := fun p : ℕ =>
    (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
      else (1 - 1 / (p : ℝ))⁻¹) with hg
  obtain ⟨e, -, -⟩ := split_WW_facts (w := w) hJ
  set Wn := (WW J w).toNat with hWn
  have hprod : singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) =
      ∏ p ∈ (Q * Wn).primeFactors, g p := singularS_eq_prod_leaves hJ hb hQ hc
  have hcard : (#(QRes Q (WW J w) b) : ℝ) =
      (Q : ℝ) * ∏ p ∈ Q.primeFactors, (if p ∣ Wn then (1 : ℝ) else g p)⁻¹ :=
    leaf_qres_card_formula hJ hb hQ
  rw [hprod, hcard]
  have hWn0 : Wn ≠ 0 := by
    intro h; have := WW_pos' J w; rw [← e, h] at this; simp at this
  have hQ0 : (Q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    exact this.ne'
  rw [prod_inv_distrib, div_mul_eq_div_div, div_self hQ0, one_div, inv_inv]
  have hf : ∏ p ∈ Q.primeFactors, (if p ∣ Wn then (1 : ℝ) else g p) =
      ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ Wn), g p := by
    rw [prod_filter]
    refine prod_congr rfl (fun p _ => ?_)
    by_cases h : p ∣ Wn <;> simp [h]
  rw [hf, ← prod_union]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, Nat.primeFactors_mul (by omega : Q ≠ 0) hWn0]
    constructor
    · rintro (h | h)
      · by_cases hd : p ∣ Wn
        · exact Or.inr (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h, hd, hWn0⟩)
        · exact Or.inl ⟨h, hd⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
  · rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors hp')

theorem singular_series_lower_split : SingularLower := by
  obtain ⟨cW, hcWpos, hWbound⟩ := leaf_W_product_gLoc_lower
  refine ⟨cW, hcWpos, ?_⟩
  intro J w hJ hw b hb Q hQ c₀ hc₀
  rw [singularS_factor_leaves hJ hb hQ hc₀]
  set R : ℝ := (Q : ℝ) / #(QRes Q (WW J w) b) with hRdef
  have hR : 0 ≤ R := by
    rw [hRdef]
    exact div_nonneg (Nat.cast_nonneg Q) (Nat.cast_nonneg _)
  calc cW * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) * R
      = (cW * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2))) * R := by
        ring
    _ ≤ (∏ p ∈ (WW J w).toNat.primeFactors,
          (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
            else (1 - 1 / (p : ℝ))⁻¹)) * R :=
        mul_le_mul_of_nonneg_right (hWbound J w hJ hw) hR
    _ = R * ∏ p ∈ (WW J w).toNat.primeFactors,
          (if p % 4 = 3 then (if p = 3 then (1 : ℝ) else (1 - 2 / (p : ℝ))⁻¹)
            else (1 - 1 / (p : ℝ))⁻¹) := by ring

end LeanLab.Teravainen2016
