import LeanLab.HelfgottMajor.ZetaTenCutoff748
import LeanLab.HelfgottMajor.ZetaFiveTerm748

/-! Rectangular enclosures of the five term Euler Maclaurin sum.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Real Set

/-- A half angle Taylor enclosure and a distance to that angle enclose a full phase. -/
theorem zeta_phase_cell {θ d e C S : ℝ} (k : ℕ) (hd : |d| ≤ 1)
    (hθ : |θ - (2*d+k*Real.pi)| ≤ e)
    (hc : let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
          |(-1:ℝ)^k*(2*p^2-1)-C| ≤ 0.000002)
    (hs : let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
          let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
          |(-1:ℝ)^k*(2*q*p)-S| ≤ 0.000002) :
    Real.cos θ ∈ Icc (C-e-0.00001) (C+e+0.00001) ∧
    Real.sin θ ∈ Icc (S-e-0.00001) (S+e+0.00001) := by
  let p := (362880 - 181440*d^2 + 15120*d^4 - 504*d^6 + 9*d^8)/362880
  let q := (362880*d - 60480*d^3 + 3024*d^5 - 72*d^7 + d^9)/362880
  obtain ⟨h1,h2⟩ := zeta_phase_taylor_nine hd
  have hp : |Real.cos d-p| ≤ 0.000001 := by rw [abs_le] at *; dsimp [p]; constructor <;> linarith
  have hq : |Real.sin d-q| ≤ 0.000001 := by rw [abs_le] at *; dsimp [q]; constructor <;> linarith
  have hpn : |p| ≤ 1.000001 := by rw [abs_le] at hp ⊢; constructor <;> linarith [Real.neg_one_le_cos d,Real.cos_le_one d]
  have hsign : |(-1:ℝ)^k|=1 := by simp
  have hcs : |Real.cos (2*d+k*Real.pi)-(-1:ℝ)^k*(2*p^2-1)| ≤ 0.000005 := by
    rw [Real.cos_add_nat_mul_pi,Real.cos_two_mul,←mul_sub,abs_mul,hsign,one_mul]
    rw [show 2*Real.cos d^2-1-(2*p^2-1)=2*(Real.cos d-p)*(Real.cos d+p) by ring,abs_mul,abs_mul]
    have hb := (abs_add_le (Real.cos d) p).trans (add_le_add (Real.abs_cos_le_one d) hpn)
    have hmul := mul_le_mul hp hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.000001)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hmul]
  have hss : |Real.sin (2*d+k*Real.pi)-(-1:ℝ)^k*(2*q*p)| ≤ 0.000005 := by
    rw [Real.sin_add_nat_mul_pi,Real.sin_two_mul,←mul_sub,abs_mul,hsign,one_mul]
    rw [show 2*Real.sin d*Real.cos d-2*q*p = 2*(Real.sin d*(Real.cos d-p)+(Real.sin d-q)*p) by ring,abs_mul]
    have h := abs_add_le (Real.sin d*(Real.cos d-p)) ((Real.sin d-q)*p)
    rw [abs_mul,abs_mul] at h
    calc _ ≤ 2*(|Real.sin d| * |Real.cos d-p|+|Real.sin d-q| * |p|) := by norm_num; linarith
         _ ≤ 2*(1*0.000001+0.000001*1.000001) := by gcongr; exact Real.abs_sin_le_one d
         _ ≤ _ := by norm_num
  have hcos := (Real.abs_cos_sub_cos_le θ (2*d+k*Real.pi)).trans hθ
  have hsin := (Real.abs_sin_sub_sin_le θ (2*d+k*Real.pi)).trans hθ
  change |(-1:ℝ)^k*(2*p^2-1)-C| ≤ _ at hc
  change |(-1:ℝ)^k*(2*q*p)-S| ≤ _ at hs
  rw [abs_le] at hc hs hcs hss hcos hsin
  exact ⟨⟨by linarith only [hc.1,hcs.1,hcos.1],by linarith only [hc.2,hcs.2,hcos.2]⟩,
    ⟨by linarith only [hs.1,hss.1,hsin.1],by linarith only [hs.2,hss.2,hsin.2]⟩⟩

/-- Rational powers certify amplitude enclosures between two grid lines. -/
theorem zeta_amplitude_cell {n i j : ℕ} {x l h : ℝ} (hn : 1 ≤ n)
    (hx : (i:ℝ)/64 ≤ x) (hx' : x ≤ (j:ℝ)/64) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hL : l^64*(n:ℝ)^j ≤ 1) (hH : 1 ≤ h^64*(n:ℝ)^i) :
    (n:ℝ)^(-x) ∈ Icc l h := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (m : ℕ) : ((n:ℝ)^(-((m:ℝ)/64)))^64 = ((n:ℝ)^m)⁻¹ := by
    rw [← Real.rpow_natCast _ 64, ← Real.rpow_mul hpos.le]
    norm_num

  constructor
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one (neg_le_neg hx'))
    apply (pow_le_pow_iff_left₀ hl (Real.rpow_nonneg hpos.le _) (by decide : 64 ≠ 0)).mp
    rw [he,←one_div]
    exact (le_div_iff₀ (pow_pos hpos j)).mpr hL
  · refine (Real.rpow_le_rpow_of_exponent_le one (neg_le_neg hx)).trans ?_
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hpos.le _) hh (by decide : 64 ≠ 0)).mp
    rw [he,←one_div]
    exact (div_le_iff₀ (pow_pos hpos i)).mpr hH

end LeanLab.HelfgottMajor
