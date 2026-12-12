/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.PrimeProgressionTransfer
import LeanLab.Teravainen2016.Ternary36
import LeanLab.Teravainen2016.PrimitiveLocal

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- In a residue where p is three modulo four and two modulo three, every
representation allowed by the prime weight is primitive. Teräväinen, page 17,
the primitive lower count used before display 4.6. -/
theorem primitive_of_good_residues {p : ℕ} (hg : Good p) (h4 : (p:ℤ) ≡ 3 [ZMOD 4])
    (h3 : (p:ℤ) ≡ 2 [ZMOD 3]) : InPStar p := by
  obtain ⟨_,hp,x,y,hxy,k,hgcd⟩ := hg
  refine ⟨by simpa only [Int.toNat_natCast] using hp,x,y,?_,by linarith⟩
  by_contra hn
  let g := Int.gcd x y
  let q := g.minFac
  have hq : q.Prime := Nat.minFac_prime hn
  have hqd : (q:ℤ) ∣ g := by exact_mod_cast Nat.minFac_dvd g
  have hq6 : q ∣ 6 := hq.dvd_of_dvd_pow (by exact_mod_cast (hqd.trans hgcd) : q ∣ 6^k)
  have hq23 : q = 2 ∨ q = 3 := by
    have h := hq.dvd_mul.mp (show q ∣ 2*3 from hq6)
    exact h.imp (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
  obtain ⟨a,ha⟩ := hqd.trans (Int.gcd_dvd_left x y)
  obtain ⟨b,hb⟩ := hqd.trans (Int.gcd_dvd_right x y)
  rcases hq23 with h|h
  · rw [h] at ha hb
    have hd : (4:ℤ) ∣ (p:ℤ)-1 := ⟨a^2+b^2,by rw [hxy,ha,hb];ring⟩
    have hmod := h4.dvd
    omega
  · rw [h] at ha hb
    have hd : (3:ℤ) ∣ (p:ℤ)-1 := ⟨3*(a^2+b^2),by rw [hxy,ha,hb];ring⟩
    have hmod := h3.dvd
    omega

/-- A bounded amenable class forces the congruences at two and three needed
for primitivity. Teräväinen, page 17, the constant test in Proposition 3.2. -/
theorem primitive_amenable_shift {J w : ℕ} (hJ : 5 ≤ J) :
    ∃ b : ℤ, 0 ≤ b ∧ b < WW J w ∧ Amenable (WW J w) b ∧
      ∀ m : ℕ, WW J w*m+b ≡ 3 [ZMOD 4] ∧ WW J w*m+b ≡ 2 [ZMOD 3] := by
  obtain ⟨B,h2,h3,hP⟩ := crt_W J (Sw_spec w) 3 5 2
  have hW : 0 < WW J w := Wmod_pos (fun p hp => (Sw_spec w p hp).1)
  let b := B % WW J w
  have hbp (p) (hp : p ∈ Sw w) : ¬ (p:ℤ) ∣ B ∧ ¬ (p:ℤ) ∣ B-1 := by
    have he := hP.of_dvd (dvd_prod_of_mem (fun p : ℕ => (p:ℤ)) hp)
    have hp5 := (Sw_spec w p hp).2
    constructor
    · intro h
      have hh := dvd_of_modEq he h
      have hl := Int.le_of_dvd (by norm_num : 0 < (2:ℤ)) hh
      omega
    · intro h
      have hh := dvd_of_modEq (he.sub_right 1) h
      have hl := Int.le_of_dvd (by norm_num : 0 < (2:ℤ)-1) hh
      omega
  have ha := amenable_emod hJ (Sw_spec w) (B := B) (a := 1) (c := 2) (i := 0)
    (by omega) (by decide) (by simpa using h2) (by simpa using h3)
    (by decide) (by decide) (by decide) hbp
  refine ⟨b,Int.emod_nonneg _ hW.ne',Int.emod_lt_of_pos _ hW,ha,?_⟩
  intro m
  have he : WW J w*m+b ≡ B [ZMOD WW J w] := by
    apply Int.ModEq.trans _ (Int.mod_modEq _ _)
    exact Int.modEq_iff_dvd.mpr ⟨-(m:ℤ),by ring⟩
  have hd4 : (4:ℤ) ∣ (2:ℤ)^J := by simpa using pow_dvd_pow (2:ℤ) (show 2 ≤ J by omega)
  have he4 := he.of_dvd (hd4.trans (two_pow_dvd_Wmod (Sw w) le_rfl))
  have he3 := he.of_dvd ((by norm_num : (3:ℤ) ∣ 27).trans (dvd27_Wmod J (Sw w)))
  exact ⟨he4.trans (h2.of_dvd hd4),he3.trans ((h3.of_dvd (by norm_num : (3:ℤ) ∣ 27)).trans (by decide))⟩

end LeanLab.Teravainen2016
