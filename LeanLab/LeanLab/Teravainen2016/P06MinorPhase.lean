/-
Teräväinen, arXiv:1611.08585v2, displays 7.3 and 10.11 and Section 10.4, pages 29 and 41 to 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorVaughan
import LeanLab.Teravainen2016.Display71PhaseReplacement

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace LeanLab.Teravainen2016.P06

/-- Display 7.3 at the dyadic scale. Both scaled kernels use the same phase. -/
theorem phase_minor_common_frequency (A B : ℕ) {W : ℕ} (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      ∀ α : ℝ, FreqAdapted false α (W : ℤ) N A B Q →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 6 * X / Real.log X ^ (99 * B) ∧
        Real.log X ^ A / (W : ℝ) ^ 2 ≤ (q : ℝ) / (q.gcd ((Q * W) ^ 2) : ℝ) ∧
        ∃ θ : ℝ,
          (∀ n : ℝ, |n| ≤ 2 * ((Q * W : ℕ) : ℝ) * X →
            ‖eC (n * (-((Q : ℝ) * α) / ((Q * W : ℕ) : ℝ))) - eC (n * θ)‖ ≤
              4 * Real.pi * (Real.log X ^ (100 * B + 1)) ^ 2 * ((Q * W : ℕ) : ℝ) ^ 2 / X) ∧
          ∀ v : ℕ, 0 < v → v ≤ (Q * W) ^ 2 →
            ∃ a : ℤ, let d := q / q.gcd v
              1 ≤ d ∧ IsCoprime a (d : ℤ) ∧
                |(v : ℝ) * θ - a / d| ≤ 1 / (d : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := phase_scale_bounds B 0 (W : ℤ) (by exact_mod_cast hW)
  refine ⟨N₀, fun N Q X hN hQ hQlog hNX hXN α hfreq => ?_⟩
  obtain ⟨_, hX, _, _, _, hE⟩ := hN₀ N Q X hN hQ hQlog hNX hXN
  rw [mul_assoc] at hXN
  have hQX : Q * X ≤ N := by
    have h := Nat.le_mul_of_pos_right Q (show 0 < X by omega)
    omega
  have hXleN : X ≤ N := (Nat.le_mul_of_pos_left X hQ).trans hQX
  have hNX' : N ≤ 6 * Q * X := by
    calc
      _ ≤ 3 * Q * (X + 1) := hNX
      _ ≤ 3 * Q * (2 * X) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLogX : 0 < Real.log (X : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLog : Real.log (X : ℝ) ≤ Real.log N := Real.log_le_log hXR (by exact_mod_cast hXleN)
  have hLogN := hLogX.trans_le hLog
  have hNR : (0 : ℝ) < N := hXR.trans_le (by exact_mod_cast hXleN)
  obtain ⟨a, q, δ, hα, hcop, hq, hqN, hδ, hminor⟩ := hfreq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqX : (q : ℝ) ≤ 6 * X / Real.log X ^ (99 * B) := by
    calc
      _ ≤ (N : ℝ) / Real.log N ^ (100 * B) := hqN
      _ ≤ 6 * Real.log N ^ B * X / Real.log N ^ (100 * B) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hNQR : (N : ℝ) ≤ 6 * (Q : ℝ) * X := by exact_mod_cast hNX'
        exact hNQR.trans (by gcongr)
      _ = 6 * (X : ℝ) / Real.log N ^ (99 * B) := by
        rw [show 100 * B = B + 99 * B by omega, pow_add]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hLogX.le hLog _)
  have hqW : Real.log X ^ A / (W : ℝ) ^ 2 ≤ (q : ℝ) / (q.gcd ((Q * W) ^ 2) : ℝ) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hLogX.le hLog _) (by positivity)).trans ?_
    exact (div_le_div_of_nonneg_right (by simpa using hminor) (by positivity)).trans
      (typeII_reduced_denominator_lower hq hW)
  refine ⟨q, hq, hqX, hqW, ?_⟩
  have hE' : (W : ℝ) * Real.log N ^ (100 * B) ≤ Real.log X ^ (100 * B + 1) := by
    simpa only [Int.cast_natCast] using hE
  have hδ' : |δ| ≤ Real.log N ^ (100 * B) * (W : ℝ) / ((q : ℝ) * N) := by
    simpa only [Nat.cast_mul, Int.cast_natCast] using hδ
  have hδmul : (Q : ℝ) * |δ| ≤ Real.log X ^ (100 * B + 1) / ((q : ℝ) * X) := by
    calc
      _ ≤ (Q : ℝ) * (Real.log N ^ (100 * B) * W / ((q : ℝ) * N)) :=
        mul_le_mul_of_nonneg_left hδ' (by positivity)
      _ = ((W : ℝ) * Real.log N ^ (100 * B) / ((q : ℝ) * X)) * ((Q : ℝ) * X / N) := by
        field_simp
      _ ≤ (W : ℝ) * Real.log N ^ (100 * B) / ((q : ℝ) * X) := by
        exact mul_le_of_le_one_right (by positivity)
          ((div_le_one hNR).mpr (by exact_mod_cast hQX))
      _ ≤ _ := div_le_div_of_nonneg_right hE' (by positivity)
  have hnear :
      |-((Q : ℝ) * α) - ((Q * W : ℕ) : ℝ) * ((-a : ℤ) : ℝ) / q| ≤
        Real.log X ^ (100 * B + 1) / ((q : ℝ) * X) := by
    rw [show -((Q : ℝ) * α) - ((Q * W : ℕ) : ℝ) * ((-a : ℤ) : ℝ) / q =
        -((Q : ℝ) * δ) by rw [hα]; push_cast; ring,
      abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
    exact hδmul
  exact display71_minor_arc_common_phase (Nat.mul_pos hQ hW) hq hXR (by positivity) hcop.neg_left hnear

/-- At a sufficiently large scale, every rescaling by a divisor of the
squared progression modulus has a reduced denominator in the same
logarithmic range. The phase is common to all rescalings. -/
theorem phase_minor_rational_log_range (A B E : ℕ) (hAE : E + 1 ≤ A) (hBE : E + 1 ≤ 99 * B)
    {W : ℕ} (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      ∀ α : ℝ, FreqAdapted false α (W : ℤ) N A B Q →
      ∃ θ : ℝ,
        (∀ n : ℝ, |n| ≤ 2 * ((Q * W : ℕ) : ℝ) * X →
          ‖eC (n * (-((Q : ℝ) * α) / ((Q * W : ℕ) : ℝ))) - eC (n * θ)‖ ≤
            4 * Real.pi * (Real.log X ^ (100 * B + 1)) ^ 2 * ((Q * W : ℕ) : ℝ) ^ 2 / X) ∧
        ∀ s : ℕ, 0 < s → s ∣ (Q * W) ^ 2 →
          ∃ p : ℤ, ∃ q' : ℕ, 1 ≤ q' ∧ IsCoprime p (q' : ℤ) ∧
            Real.log X ^ E ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ X / Real.log X ^ E ∧
            |(s : ℝ) * θ - p / q'| ≤ 1 / (q' : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := phase_minor_common_frequency A B hW
  let M := ⌈Real.exp (max 6 ((W : ℝ) ^ 2))⌉₊
  obtain ⟨N₂, hN₂⟩ := phase_scale_bounds B M (W : ℤ) (by exact_mod_cast hW)
  refine ⟨max N₁ N₂, fun N Q X hN hQ hQlog hNX hXN α hα => ?_⟩
  obtain ⟨hM, hX₀, _, _, _, _⟩ := hN₂ N Q X ((le_max_right _ _).trans hN) hQ hQlog hNX hXN
  obtain ⟨q, hq, hqX, hqW, θ, hθ, happ⟩ :=
    hN₁ N Q X ((le_max_left _ _).trans hN) hQ hQlog hNX hXN α hα
  let L := Real.log X
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLM : max 6 ((W : ℝ) ^ 2) ≤ L := by
    dsimp [L]
    rw [← Real.log_exp (max 6 ((W : ℝ) ^ 2))]
    have hceil : (M : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hM
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans hceil)
  have hL₆ : 6 ≤ L := (le_max_left _ _).trans hLM
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hW₀ : (0 : ℝ) < W := by exact_mod_cast hW
  have hK : 0 < Q * W := Nat.mul_pos hQ hW
  refine ⟨θ, hθ, fun s hs hsd => ?_⟩
  let g := q.gcd s
  let G := q.gcd ((Q * W) ^ 2)
  let q' := q / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_left _ hq
  have hgg : g ≤ G := Nat.le_of_dvd hGpos
    (Nat.dvd_gcd (Nat.gcd_dvd_left q s) ((Nat.gcd_dvd_right q s).trans hsd))
  have hqlt : (q' : ℝ) = (q : ℝ) / (g : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast hgpos.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q s)
  obtain ⟨p, hq', hp, happrox⟩ := happ s hs (Nat.le_of_dvd (pow_pos hK 2) hsd)
  refine ⟨p, q', hq', hp, ?_, ?_, happrox⟩
  · calc
      L ^ E ≤ L ^ A / (W : ℝ) ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hW₀)).mpr
        calc
          _ ≤ L ^ E * L := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hLM) (by positivity)
          _ = L ^ (E + 1) := (pow_succ L E).symm
          _ ≤ _ := pow_le_pow_right₀ hL₁ hAE
      _ ≤ (q : ℝ) / (G : ℝ) := hqW
      _ ≤ (q : ℝ) / (g : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hgpos) (by exact_mod_cast hgg)
      _ = _ := hqlt.symm
  · calc
      (q' : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q g
      _ ≤ 6 * X / L ^ (99 * B) := hqX
      _ ≤ 6 * X / L ^ (E + 1) := div_le_div_of_nonneg_left (by positivity)
        (pow_pos hL₀ _) (pow_le_pow_right₀ hL₁ hBE)
      _ ≤ L * X / L ^ (E + 1) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL₆ hXR.le) (by positivity)
      _ = _ := by
        change L * (X : ℝ) / L ^ (E + 1) = (X : ℝ) / L ^ E
        rw [pow_succ]
        field_simp

/-- Replacing a phase in the Mangoldt prefix costs at most its pointwise error
times the number of moduli, the prefix length, and the largest logarithm. -/
theorem semArcMangoldtPrefix_phase_difference (D : Finset ℕ) (K b : ℤ) (X j T : ℕ)
    (u v : ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (ht : ∀ n ∈ Ico X (X + j), (K * (n : ℤ) + b).toNat ≤ T)
    (huv : ∀ n ∈ Ico X (X + j), ‖u n - v n‖ ≤ E) :
    ∑ d ∈ D, ‖semArcMangoldtPrefix K b X u d j - semArcMangoldtPrefix K b X v d j‖ ≤
      (D.card : ℝ) * (j * (Real.log T * E)) := by
  have hpoint (d : ℕ) : ‖semArcMangoldtPrefix K b X u d j - semArcMangoldtPrefix K b X v d j‖ ≤
      (j : ℝ) * (Real.log T * E) := by
    unfold semArcMangoldtPrefix
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ (Ico X (X + j)).filter (fun n : ℕ => (d : ℤ) ∣ K * (n : ℤ) + b - 1),
          Real.log T * E := by
        refine Finset.sum_le_sum fun n hn => ?_
        let t := (K * (n : ℤ) + b).toNat
        have hn' := (Finset.mem_filter.mp hn).1
        have hL : Λ t ≤ Real.log T := by
          rcases Nat.eq_zero_or_pos t with h | h
          · simp [h, Real.log_natCast_nonneg]
          · exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast ht n hn'))
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul hL (huv n hn') (norm_nonneg _) (Real.log_natCast_nonneg T)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by simp : (Ico X (X + j)).card = j))
  calc
    _ ≤ ∑ _ ∈ D, (j : ℝ) * (Real.log T * E) := Finset.sum_le_sum fun d _ => hpoint d
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end LeanLab.Teravainen2016.P06
