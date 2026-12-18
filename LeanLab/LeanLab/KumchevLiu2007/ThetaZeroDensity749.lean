/-
Derived estimates for the character sum on P0088 pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ThetaRealZero749
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open LeanLab.KumchevLiu2007 Task556a
open scoped Classical

/-- Partition the normalized zero gaps into strips of unit width. A cumulative
density estimate then bounds their exponentially weighted sum. Weights allow
zeros to be counted with their multiplicities. Source Huxley 1972 display 1.5
and the short interval application cited on P0088 page 15. -/
theorem weighted_zero_density_sum {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    {g L D η : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, g ≤ x i ∧ x i ≤ L)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (∑ i ∈ S.filter (fun i => x i ≤ t), w i) ≤ D * Real.exp ((1-η)*t)) :
    ∑ i ∈ S, w i * Real.exp (-x i) ≤ (L+1) * D * Real.exp (1-η*g) := by
  classical
  let b := fun i => ⌊x i⌋₊
  let R := Finset.range (⌊L⌋₊ + 1)
  have hmap (i : ι) (hi : i ∈ S) : b i ∈ R :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hx i hi).2))
  have hstrip (k : ℕ) : ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) ≤
      D * Real.exp (1-η*g) := by
    let F := S.filter (fun i => b i = k)
    have info (i : ι) (hi : i ∈ F) : i ∈ S ∧ (k : ℝ) ≤ x i ∧ x i < (k : ℝ) + 1 := by
      obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
      rw [← hik]
      exact ⟨his, Nat.floor_le (hg.trans (hx i his).1), Nat.lt_floor_add_one _⟩
    rcases F.eq_empty_or_nonempty with hempty | ⟨j, hj⟩
    · change ∑ i ∈ F, _ ≤ _
      rw [hempty, Finset.sum_empty]
      positivity
    have hsub : F ⊆ S.filter (fun i => x i ≤ (k : ℝ)+1) := fun i hi =>
      Finset.mem_filter.mpr ⟨(info i hi).1, (info i hi).2.2.le⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
    have hkg := (hx j (info j hj).1).1.trans (info j hj).2.2.le
    calc
      _ ≤ ∑ i ∈ F, w i * Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (info i hi).2.1))
          (hw i (info i hi).1)
      _ = (∑ i ∈ F, w i) * Real.exp (-(k : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ (D * Real.exp ((1-η)*((k : ℝ)+1))) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsum.trans (hcount _ (by positivity))) (Real.exp_pos _).le
      _ = D * Real.exp ((1-η)*((k : ℝ)+1)-(k : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; rfl
      _ ≤ D * Real.exp (1-η*g) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
        nlinarith [mul_le_mul_of_nonneg_left hkg hη]
  calc
    _ = ∑ k ∈ R, ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _k ∈ R, D * Real.exp (1-η*g) := Finset.sum_le_sum fun k _ => hstrip k
    _ = ((⌊L⌋₊ : ℝ)+1) * (D * Real.exp (1-η*g)) := by simp [R]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact Nat.floor_le hL

/-- A Huxley density estimate at height T and a zero free strip bound the sum
of the complex zero terms in the short interval explicit formula. T may include
the conductor. The assumptions concern only the given finite zero family. -/
theorem complex_zero_sum_of_huxley (Z : Finset ℂ) (m : ℂ → ℕ) {u v T D δ η s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 1 < u) (huv : u ≤ v) (hT : 0 < T) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hheight : T ^ (12 / 5 : ℝ) ≤ u ^ (1-η))
    (hstrip : ∀ ρ ∈ Z, s ≤ ρ.re ∧ ρ.re ≤ 1-δ)
    (hcount : ∀ σ ∈ Set.Icc s 1,
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        D * T ^ ((12/5)*(1-σ))) :
    ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ)‖ ≤
      (v-u) * (Real.log u + 1) * D * Real.exp (1-η*δ*Real.log u) := by
  classical
  let L := Real.log u
  let x := fun ρ : ℂ => (1-ρ.re)*L
  have hu0 : 0 < u := by linarith
  have hL : 0 < L := Real.log_pos hu
  have hx (ρ : ℂ) (hρ : ρ ∈ Z) : δ*L ≤ x ρ ∧ x ρ ≤ L := by
    obtain ⟨hl, hr⟩ := hstrip ρ hρ
    dsimp only [x]
    constructor <;> nlinarith
  have hd (t : ℝ) (ht : 0 ≤ t) :
      (∑ ρ ∈ Z.filter (fun ρ => x ρ ≤ t), (m ρ : ℝ)) ≤ D * Real.exp ((1-η)*t) := by
    let σ := max s (1-t/L)
    have hσ : σ ∈ Set.Icc s 1 :=
      ⟨le_max_left _ _, max_le hs1 (by linarith [div_nonneg ht hL.le])⟩
    have hsub : Z.filter (fun ρ => x ρ ≤ t) ⊆ Z.filter (fun ρ => σ ≤ ρ.re) := by
      intro ρ hρ
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hρ
      have ht' : 1-ρ.re ≤ t/L := (le_div_iff₀ hL).mpr he
      exact Finset.mem_filter.mpr ⟨hz, max_le (hstrip ρ hz).1 (by linarith)⟩
    have hs : (1-σ)*L ≤ t := by
      have hs' : 1-σ ≤ t/L := by linarith [le_max_right s (1-t/L)]
      exact (le_div_iff₀ hL).mp hs'
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    apply (hcount σ hσ).trans
    apply mul_le_mul_of_nonneg_left _ hD
    calc T ^ ((12/5)*(1-σ)) = (T ^ (12/5 : ℝ)) ^ (1-σ) := Real.rpow_mul hT.le _ _
         _ ≤ (u ^ (1-η)) ^ (1-σ) := Real.rpow_le_rpow (Real.rpow_nonneg hT.le _) hheight
           (sub_nonneg.mpr hσ.2)
         _ = Real.exp ((1-η)*((1-σ)*L)) := by
           rw [← Real.rpow_mul hu0.le, Real.rpow_def_of_pos hu0]
           dsimp [L]
           congr 1
           ring
         _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hη1))
  have hmass := weighted_zero_density_sum Z x (fun ρ => (m ρ : ℝ)) (mul_nonneg hδ hL.le)
    hL.le hD hη (by intros; positivity) hx hd
  have hterm (ρ : ℂ) (hρ : ρ ∈ Z) :
      ‖(m ρ : ℂ) * (((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ)‖ ≤
      (v-u) * ((m ρ : ℝ) * Real.exp (-x ρ)) := by
    rw [norm_mul, Complex.norm_natCast]
    have h := complex_zero_increment_le (by linarith [(hstrip ρ hρ).2] : ρ.re ≤ 1) hu0 huv
    have hpow : u ^ (ρ.re-1) = Real.exp (-x ρ) := by
      rw [Real.rpow_def_of_pos hu0]
      congr 1
      dsimp [x,L]
      ring
    rw [hpow] at h
    calc _ ≤ (m ρ : ℝ) * ((v-u)*Real.exp (-x ρ)) := by gcongr
         _ = _ := by ring
  calc
    _ ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) * (((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ Z, (v-u) * ((m ρ : ℝ) * Real.exp (-x ρ)) := Finset.sum_le_sum hterm
    _ = (v-u) * ∑ ρ ∈ Z, (m ρ : ℝ) * Real.exp (-x ρ) := (Finset.mul_sum ..).symm
    _ ≤ (v-u) * ((L+1)*D*Real.exp (1-η*(δ*L))) :=
      mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr huv)
    _ = _ := by dsimp only [L]; ring_nf

/-- P0088 page 15. A zero-free gap with any logarithm power below one
gives every fixed logarithmic saving in the weighted zero sum. -/
theorem complex_zero_log_saving_of_power_gap (A d η c s γ : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ (v T : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ),
      u ≤ v → 0 < T → T ^ (12/5 : ℝ) ≤ u ^ (1-η) →
      (∀ ρ ∈ Z, s ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log u ^ γ) →
      (∀ σ ∈ Set.Icc s 1, (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        Real.log u ^ d * T ^ ((12/5)*(1-σ))) →
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ)‖ ≤
        (v-u) * Real.log u ^ (-A) := by
  have hgap : 0 < 1 - γ := sub_pos.mpr hγ
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hη hc) (-(A + d + 1) / (1 - γ))).bound
    (show 0 < 1/(2*Real.exp 1) by positivity)
  have hlim := (tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (1 : ℝ)] with u hs h1 hu
  intro v T Z m huv hT hheight hstrip hcount
  let L := Real.log u
  have hL : 0 < L := Real.log_pos hu
  let t := L ^ (1 - γ)
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  change ‖Real.exp (-(η*c)*t)‖ ≤ 1/(2*Real.exp 1) * ‖t ^ (-(A + d + 1) / (1 - γ))‖ at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hs
  have hpow : t ^ (-(A + d + 1) / (1 - γ)) = L ^ (-(A+d+1)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hL.le]
    congr 1
    field_simp [hgap.ne']
  rw [hpow] at hs
  have hprod : L ^ γ * t = L := by
    dsimp only [t]
    rw [← Real.rpow_add hL, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  have heg : 1-η*(c / L ^ γ)*L = 1 + (-(η*c)*t) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hL γ)]
    nlinarith only [congrArg (fun y : ℝ => η*c*y) hprod]
  have hraw := complex_zero_sum_of_huxley Z m hs0 hs1 hu huv hT (Real.rpow_nonneg hL.le d)
    (div_nonneg hc.le (Real.rpow_nonneg hL.le _)) hη.le hη1 hheight hstrip hcount
  change _ ≤ (v-u)*(L+1)*L^d*Real.exp (1-η*(c / L ^ γ)*L) at hraw
  rw [heg, Real.exp_add] at hraw
  apply hraw.trans
  calc
    _ ≤ (v-u)*(2*L)*L^d*(Real.exp 1*(1/(2*Real.exp 1)*L^(-(A+d+1)))) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) (by positivity)
        (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huv)
      change 1 ≤ L at h1
      linarith
    _ = (v-u)*(L * L^d * L^(-(A+d+1))) := by field_simp
    _ = (v-u)*L^(-A) := by
      congr 1
      conv_lhs => lhs; lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
/-- A zero free gap c divided by log u to the three fourths suffices for every
logarithmic saving in the Huxley density sum. The constant in the final bound
is one after increasing the lower threshold on u. Source P0088 page 15. -/
theorem complex_zero_log_saving (A d η c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ (v T : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ),
      u ≤ v → 0 < T → T ^ (12/5 : ℝ) ≤ u ^ (1-η) →
      (∀ ρ ∈ Z, s ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log u ^ (3/4 : ℝ)) →
      (∀ σ ∈ Set.Icc s 1, (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        Real.log u ^ d * T ^ ((12/5)*(1-σ))) →
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ)‖ ≤
        (v-u) * Real.log u ^ (-A) := by
  exact complex_zero_log_saving_of_power_gap A d η c s (3 / 4) hs0 hs1 hη hη1 hc (by norm_num)

/-- The truncation height X over Y times any fixed logarithmic power has a
positive margin under the density exponent twelve fifths. The base u may be
any point of the whole P0088 page 15 window. -/
theorem huxley_height_margin (B ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7/18) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ u T : ℝ, X-windowY X ε-1 ≤ u → 0 ≤ T →
      T ≤ X/windowY X ε * Real.log X ^ B →
      T ^ (12/5 : ℝ) ≤ u ^ (1-ε/2) := by
  let a := 7/12 + ε/2
  have ha : 0 < 1-a := by dsimp [a]; linarith
  have hp := (isLittleO_log_rpow_rpow_atTop B (show 0 < ε/12 by positivity)).bound one_pos
  filter_upwards [hp, (tendsto_rpow_atTop ha).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually_ge_atTop 2,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hlog hdouble hsave hX
  intro u T hu hT ht
  have hx : 0 < X := by linarith
  let Y := windowY X ε
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hXY : X ^ (1-a) * Y = X := by
    change X ^ (1-a) * X ^ a = X
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX.le (by positivity)
  have h4Y : 4*Y ≤ X := (mul_le_mul_of_nonneg_right hdouble hY.le).trans_eq hXY
  change X-Y-1 ≤ u at hu
  have hu0 : 0 < u := by linarith
  have hL := Real.log_pos hX
  change ‖Real.log X ^ B‖ ≤ 1*‖X ^ (ε/12)‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hlog
  have hT' : T ≤ X ^ (5/12-5*ε/12) := by
    change T ≤ X/Y * _ at ht
    rw [← (eq_div_iff hY.ne').mpr hXY] at ht
    apply ht.trans
    calc _ ≤ X ^ (1-a) * X ^ (ε/12) :=
             mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.le _)
         _ = _ := by rw [← Real.rpow_add hx]; congr 1; dsimp [a]; ring
  have he : 0 ≤ 1-ε/2 := by linarith
  have hcmp : X ^ (1-ε/2) ≤ 2*u ^ (1-ε/2) := by
    calc X ^ (1-ε/2) ≤ (2*u) ^ (1-ε/2) := Real.rpow_le_rpow hx.le (by linarith) he
         _ = (2 : ℝ) ^ (1-ε/2) * u ^ (1-ε/2) := Real.mul_rpow (by norm_num) hu0.le
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le _)
           calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = _ := Real.rpow_one _
  have hsave' := mul_le_mul_of_nonneg_left hsave (Real.rpow_nonneg hx.le (1-ε))
  rw [← Real.rpow_add hx, show 1-ε+ε/2 = 1-ε/2 by ring] at hsave'
  calc
    _ ≤ (X ^ (5/12-5*ε/12)) ^ (12/5 : ℝ) := Real.rpow_le_rpow hT hT' (by norm_num)
    _ = X ^ (1-ε) := by rw [← Real.rpow_mul hx.le]; congr 1; ring
    _ ≤ _ := by linarith

/-- At polynomial height a gap of order one over log T leaves a constant
after exponentiation. It cannot yield the arbitrary log saving on P0088 page 15. -/
theorem classical_gap_no_log_saving (a c A : ℝ) (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X ^ (-A) < X ^ (-c/Real.log (X^a)) := by
  have hlim := (tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_gt_atTop (Real.exp (c/a)), Filter.eventually_gt_atTop (1 : ℝ)]
    with X hbig hX
  have hx : 0 < X := by linarith
  have hL := Real.log_pos hX
  have hident : X ^ (-c/Real.log (X^a)) = Real.exp (-(c/a)) := by
    rw [Real.rpow_def_of_pos hx, Real.log_rpow hx]
    congr 1
    field_simp
  rw [hident, Real.exp_neg, Real.rpow_neg hL.le]
  exact inv_lt_inv₀ (Real.rpow_pos_of_pos hL A) (Real.exp_pos _) |>.mpr hbig

/-- Choose the height in Davenport's formula at the P0088 scale. Its remainder
has the desired log saving and the conductor times the height still satisfies
the Huxley power constraint. The endpoints may be rounded down by one. -/
theorem davenport_window_height (A B ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 7/18) :
    ∀ᶠ X : ℝ in Filter.atTop, ∃ T : ℝ, 3 ≤ T ∧ T ≤ X ∧ ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ B → ∀ u : ℝ, X-windowY X ε-1 ≤ u →
      ((q : ℝ)*T) ^ (12/5 : ℝ) ≤ u ^ (1-ε/2) ∧
      ∀ b : ℕ, 2 ≤ b → (b : ℝ) ≤ X →
        (b : ℝ)/T * Real.log ((q : ℝ)*b*T)^2 + Real.log q + Real.log b ≤
          11 * windowY X ε * Real.log X ^ (-A) := by
  let a := 7/12 + ε/2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : 0 < 1-a := by dsimp [a]; linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop (A+3) ha).bound one_pos
  have hmod := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 by norm_num)).bound one_pos
  filter_upwards [hsmall, hmod, (tendsto_rpow_atTop ha').eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    huxley_height_margin (B+(A+3)) ε hε hε', Filter.eventually_gt_atTop (1 : ℝ)]
    with X hs hm hx2 hlog hh hX
  let L := Real.log X
  let Y := windowY X ε
  let P := L ^ (A+3)
  let T := X/Y*P
  have hx : 0 < X := by linarith
  have hL1 : 1 ≤ L := hlog
  have hL : 0 < L := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  change ‖P‖ ≤ 1*‖Y‖ at hs
  rw [Real.norm_of_nonneg hP.le, Real.norm_of_nonneg hY.le, one_mul] at hs
  change ‖L^B‖ ≤ 1*‖X ^ (1 : ℝ)‖ at hm
  rw [Real.rpow_one, Real.norm_of_nonneg hx.le, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hm
  have hXY : X/Y = X ^ (1-a) := by
    apply (div_eq_iff hY.ne').mpr
    change X = X ^ (1-a) * X ^ a
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hT2 : 3 ≤ T := by
    dsimp only [T]; rw [hXY]
    exact hx2.trans (le_mul_of_one_le_right (Real.rpow_nonneg hx.le _)
      (Real.one_le_rpow hL1 (by linarith)))
  have hTX : T ≤ X := by
    calc X/Y*P ≤ X/Y*Y := mul_le_mul_of_nonneg_left hs (div_nonneg hx.le hY.le)
         _ = X := div_mul_cancel₀ _ hY.ne'
  refine ⟨T,hT2,hTX,?_⟩
  intro q hq hqL u hu
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have ht0 : 0 < T := by linarith
  constructor
  · apply hh u _ hu (by positivity)
    calc (q : ℝ)*T ≤ L^B * (X/Y*P) := mul_le_mul_of_nonneg_right hqL ht0.le
         _ = X/Y * L^(B+(A+3)) := by rw [Real.rpow_add hL]; dsimp [P]; ring
  intro b hb hbX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hqX := hqL.trans hm
  have hc : (q : ℝ)*b*T ≤ X*X*X := mul_le_mul (mul_le_mul hqX hbX hb0.le hx.le)
    hTX ht0.le (mul_nonneg hx.le hx.le)
  have hlg0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq1 hb1) (by linarith : 1 ≤ T))
  have hlg := Real.log_le_log (mul_pos (mul_pos hq0 hb0) ht0) hc
  rw [Real.log_mul (mul_pos hx hx).ne' hx.ne', Real.log_mul hx.ne' hx.ne'] at hlg
  have hlogs : Real.log ((q : ℝ)*b*T)^2 ≤ (3*L)^2 := pow_le_pow_left₀ hlg0 (by dsimp [L]; linarith) _
  have hdiv : X/T = Y/P := by dsimp [T]; field_simp
  have hP2 : L^(A+2) ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hmul : L^A * L^2 = L^(A+2) := by rw [← Real.rpow_two, ← Real.rpow_add hL]
  have hmain : Y/P * (3*L)^2 ≤ 9*(Y*L^(-A)) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hL A)]
    calc _ = 9 * (Y/P) * L^(A+2) := by rw [← hmul]; ring
         _ ≤ 9 * (Y/P) * P := mul_le_mul_of_nonneg_left hP2 (by positivity)
         _ = _ := by field_simp
  have hLE : L ≤ Y*L^(-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL A)]
    calc _ = L^(A+1) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
         _ ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
         _ ≤ Y := hs
  have ha1 := (Real.log_le_log hq0 hqX).trans hLE
  have ha2 := (Real.log_le_log hb0 hbX).trans hLE
  have hm' := mul_le_mul (div_le_div_of_nonneg_right hbX ht0.le) hlogs
    (sq_nonneg _) (div_nonneg hx.le ht0.le)
  rw [hdiv] at hm'
  change _ ≤ 11*Y*L^(-A)
  linarith [hm'.trans hmain]

/-- The rounded endpoints for Davenport's formula stay in the upper half of
the ambient interval. Their difference is at most twice the paper width and
their logarithms are comparable to log X. Source P0088 pages 5 and 15. -/
theorem rounded_window_geometry (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7/18) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ u v : ℝ, X-windowY X ε ≤ u → u ≤ v → v ≤ X →
      let a := ⌈u⌉₊-1
      let b := ⌈v⌉₊-1
      X/2 ≤ (a : ℝ) ∧ a ≤ b ∧ (b : ℝ) ≤ X ∧ (b : ℝ)-(a : ℝ) ≤ 2*windowY X ε ∧
        Real.log X ≤ 2*Real.log (a : ℝ) := by
  let s := 7/12+ε/2
  have hs : 0 < 1-s := by dsimp [s]; linarith
  filter_upwards [(tendsto_rpow_atTop hs).eventually_ge_atTop 4,
    Filter.eventually_ge_atTop (8 : ℝ)] with X hpow hX
  intro u v hu huv hv
  have hx : 0 < X := by linarith
  let Y := windowY X ε
  have hy1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hy4 : 4*Y ≤ X := by
    have he : X^(1-s)*Y=X := by
      change X^(1-s)*X^s=X
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ Y)).trans_eq he
  change X-Y ≤ u at hu
  have hu0 : 0 < u := by linarith
  have ha := Nat.one_le_ceil_iff.mpr hu0
  have hb := ha.trans (Nat.ceil_mono huv)
  let a := ⌈u⌉₊-1
  let b := ⌈v⌉₊-1
  have hac : (a : ℝ) = (⌈u⌉₊ : ℝ)-1 := by dsimp [a]; rw [Nat.cast_sub ha]; norm_num
  have hbc : (b : ℝ) = (⌈v⌉₊ : ℝ)-1 := by dsimp [b]; rw [Nat.cast_sub hb]; norm_num
  have hloa : u-1 ≤ (a : ℝ) := by rw [hac]; linarith [Nat.le_ceil u]
  have hhib : (b : ℝ) ≤ v := by rw [hbc]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ v)]
  have hh : X/2 ≤ (a : ℝ) := by linarith
  refine ⟨hh, Nat.sub_le_sub_right (Nat.ceil_mono huv) _, hhib.trans hv, by change _ ≤ 2*Y; linarith, ?_⟩
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have hsquare : X ≤ (a : ℝ)*(a : ℝ) := by nlinarith
  have he := Real.log_le_log hx hsquare
  rwa [Real.log_mul (by linarith : (a : ℝ) ≠ 0) (by linarith : (a : ℝ) ≠ 0), ← two_mul] at he

end LeanLab.KumchevLiu2007.Split1122A12Corr
