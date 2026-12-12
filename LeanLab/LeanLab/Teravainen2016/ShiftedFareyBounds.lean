/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.RationalPairKernels
import LeanLab.Teravainen2016.GT42SmallSet1122d
import LeanLab.PNTPort.LargeSieve.Montgomery

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

open LeanLab.PNTPort.LargeSieve

/-- Split the interval kernel into the nearest Farey fraction and the remaining
fractions. At small denominators and short distances use the shifted near pair
counts of Green and Tao, page 157, display 4.5. -/
theorem farey_kernel_at_point {M Q H : ℕ} (hM : 0 < M) (hQ : 0 < Q) (hH : 0 < H)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (α : ℝ) :
    (∑ p ∈ farey Q, (p.1 : ℝ)^(t-1) *
      (1 / max 1 (2*M*distInt (α - fareyPt p)))) ≤
      (Q : ℝ)^4 / M + H^(t-1) + 1/H +
      (H : ℝ)^t * ∑ j ∈ Icc (-(H : ℤ)) (H : ℤ), 2/(1+|(j : ℝ)|) *
        ∑ q ∈ Icc 1 H, (q : ℝ)⁻¹ * ∑ a ∈ range q,
          if distInt (α - (j : ℝ)/M - a/q) ≤ 1/M then (1 : ℝ) else 0 := by
  classical
  let S := farey Q
  let F := fun p : ℕ × ℕ => (p.1 : ℝ)^(t-1)
  let U := fun p : ℕ × ℕ => 1 / max 1 (2*M*distInt (α - fareyPt p))
  let Z := Icc (-(H : ℤ)) (H : ℤ)
  let W := fun j : ℤ => 2/(1+|(j : ℝ)|)
  let A := fun (j : ℤ) (q a : ℕ) =>
    if distInt (α - (j : ℝ)/M - a/q) ≤ 1/M then (1 : ℝ) else 0
  let R := fun j : ℤ => ∑ q ∈ Icc 1 H, (q : ℝ)⁻¹ * ∑ a ∈ range q, A j q a
  have hA (j q a) : 0 ≤ A j q a := by dsimp [A]; split_ifs <;> norm_num
  have hR (j) : 0 ≤ R j := sum_nonneg (fun q _ => mul_nonneg (by positivity) (sum_nonneg fun a _ => hA j q a))
  have hW (j) : 0 ≤ W j := by dsimp [W]; positivity
  have hsum : 0 ≤ ∑ j ∈ Z, W j * R j := sum_nonneg fun j _ => mul_nonneg (hW j) (hR j)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hSne : S.Nonempty := ⟨(1,0), mem_farey.mpr ⟨le_rfl,hQ,by decide,by decide⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image S (fun p => dist0 (α-fareyPt p)) hSne
  have hsep (u : ℕ × ℕ) (hu : u ∈ S) (hne : u ≠ p) :
      1 / (Q : ℝ)^2 / 2 ≤ dist0 (α-fareyPt u) := by
    have hsp := farey_spaced Q u hu p hp hne
    have htri : dist0 (fareyPt u-fareyPt p) ≤ dist0 (α-fareyPt p) + dist0 (α-fareyPt u) := calc
      _ ≤ |fareyPt u - fareyPt p - ((round (α-fareyPt p) - round (α-fareyPt u) : ℤ) : ℝ)| :=
        round_le _ _
      _ = |(α-fareyPt p-round (α-fareyPt p)) - (α-fareyPt u-round (α-fareyPt u))| := by
        push_cast; congr 1; ring
      _ ≤ _ := abs_sub _ _
    linarith [hmin u hu]
  have hFle (u) (hu : u ∈ S) : F u ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (mem_farey.mp hu).1) (by linarith)
  have hoff : (∑ u ∈ S.erase p, F u * U u) ≤ (Q : ℝ)^4/M := by
    have hcard : (S.erase p).card ≤ Q^2 := calc
      _ ≤ S.card := card_le_card (erase_subset _ _)
      _ ≤ _ := by
        simpa [S, farey, sq] using (card_le_card
          (filter_subset (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1) (Icc 1 Q ×ˢ range Q)))
    calc
      _ ≤ ∑ _u ∈ S.erase p, (Q : ℝ)^2/M := by
        apply sum_le_sum
        intro u hu
        obtain ⟨hne, hu'⟩ := mem_erase.mp hu
        have hδ : 1/(Q : ℝ)^2/2 ≤ distInt (α-fareyPt u) := hsep u hu' hne
        have hnorm : 1 ≤ (2*distInt (α-fareyPt u))*(Q : ℝ)^2 := by
          exact (div_le_iff₀ (sq_pos_of_pos hQR)).mp (by linarith)
        have hmax := le_max_right (1:ℝ) (2*M*distInt (α-fareyPt u))
        have hU : U u ≤ (Q : ℝ)^2/M := by
          apply (div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hMR).mpr
          have h1 := mul_le_mul_of_nonneg_left hnorm hMR.le
          have h2 := mul_le_mul_of_nonneg_left hmax (sq_nonneg (Q : ℝ))
          nlinarith
        simpa only [one_mul] using mul_le_mul (hFle u hu') hU
          (by dsimp [U]; positivity) zero_le_one
      _ = ((S.erase p).card : ℝ)*((Q : ℝ)^2/M) := by simp
      _ ≤ (Q : ℝ)^2 * ((Q : ℝ)^2/M) := by gcongr; exact_mod_cast hcard
      _ = _ := by ring
  have hnear : F p * U p ≤ (H : ℝ)^(t-1) + 1/H + H^t * ∑ j ∈ Z, W j * R j := by
    have hU1 : U p ≤ 1 := div_le_self (by norm_num) (le_max_left _ _)
    have hU0 : 0 ≤ U p := by dsimp [U]; positivity
    have hterms := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) t) hsum
    by_cases hq : p.1 ≤ H
    · by_cases hd : M * distInt (α - fareyPt p) ≤ H
      · obtain ⟨j, hj, hdist, hker⟩ := nearest_grid_shift hM _ hd
        have haq := (mem_farey.mp hp).2.2.1
        have hqp := (mem_farey.mp hp).1
        have hqr : 0 < (p.1 : ℝ) := by exact_mod_cast hqp
        have hhit : A j p.1 p.2 = 1 := by
          apply ite_eq_left
          convert hdist using 2
          dsimp [fareyPt]
          ring
        have ha : 1 ≤ ∑ a ∈ range p.1, A j p.1 a := by
          rw [← hhit]; exact single_le_sum (fun a _ => hA j p.1 a) (mem_range.mpr haq)
        have hRj : (p.1 : ℝ)⁻¹ ≤ R j := calc
          _ ≤ (p.1 : ℝ)⁻¹ * ∑ a ∈ range p.1, A j p.1 a := le_mul_of_one_le_right (by positivity) ha
          _ ≤ _ := single_le_sum (f := fun q : ℕ => (q : ℝ)⁻¹ * ∑ a ∈ range q, A j q a)
            (fun q _ => mul_nonneg (by positivity) (sum_nonneg (fun a _ => hA j q a)))
            (mem_Icc.mpr ⟨hqp,hq⟩)
        have hwj : W j * (p.1 : ℝ)⁻¹ ≤ ∑ j ∈ Z, W j * R j :=
          (mul_le_mul_of_nonneg_left hRj (hW j)).trans
            (single_le_sum (fun j _ => mul_nonneg (hW j) (hR j)) hj)
        have hf : F p = (p.1 : ℝ)^t * (p.1 : ℝ)⁻¹ := by
          dsimp [F]; rw [Real.rpow_sub hqr, Real.rpow_one, div_eq_mul_inv]
        have hc : F p * U p ≤ (H : ℝ)^t * ∑ j ∈ Z, W j * R j := calc
          _ = (p.1 : ℝ)^t * (U p * (p.1 : ℝ)⁻¹) := by rw [hf]; ring
          _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) ht)
            ((mul_le_mul_of_nonneg_right hker (by positivity)).trans hwj)
            (mul_nonneg hU0 (by positivity)) (by positivity)
        linarith [Real.rpow_nonneg (Nat.cast_nonneg H) (t-1), (by positivity : 0 ≤ 1/(H : ℝ))]
      · have hk : U p ≤ 1/(H : ℝ) := by
          apply one_div_le_one_div_of_le hHR
          apply le_trans _ (le_max_right _ _)
          nlinarith [show 0 ≤ distInt (α-fareyPt p) from abs_nonneg _, hHR]
        have hsmall := mul_le_mul (hFle p hp) hk hU0 zero_le_one
        linarith [Real.rpow_nonneg (Nat.cast_nonneg H) (t-1)]
    · have hweight : F p ≤ (H : ℝ)^(t-1) := Real.rpow_le_rpow_of_nonpos hHR
        (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hq))) (by linarith)
      have hmain := mul_le_mul hweight hU1 hU0 (Real.rpow_nonneg (Nat.cast_nonneg H) _)
      linarith [(by positivity : 0 ≤ 1/(H : ℝ))]
  change (∑ p ∈ S, F p * U p) ≤ _
  rw [← sum_erase_add _ _ hp]
  linarith only [add_le_add hoff hnear]

/-- Green and Tao, pages 156 to 158. The Farey separation estimate and the
shifted small denominator estimate control the full interval kernel in the
lab reconstruction of display 4.4. -/
theorem interval_pair_main : type_of% @GT42SmallSet1122d.leaf_pair_main := by
  classical
  intro ε hε hε1
  let e := ε/4
  let t := ε/2
  have he : 0 < e := by dsimp [e]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  obtain ⟨K,hK,Hnear⟩ := small_denominator_near_pairs he
  obtain ⟨D,hD,Hshift⟩ := shift_harmonic_subpower he
  refine ⟨1/10, by norm_num, 32^4 + 3 + K*D, by positivity, ?_⟩
  intro M hM B hB hcard
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show 1 + ε ≠ 0 by linarith)]
  let H := B.card
  let Q := ⌊(M : ℝ)^((1 : ℝ)/5)⌋₊
  let Z := Icc (-(H : ℤ)) (H : ℤ)
  let W := fun j : ℤ => 2/(1+|(j : ℝ)|)
  let angle := fun (x y : ℕ) => ((y : ℝ)-x)/M
  let R := fun (j : ℤ) (x y : ℕ) => ∑ q ∈ Icc 1 H, (q : ℝ)⁻¹ * ∑ a ∈ range q,
    if distInt (((y : ℝ)-x-j)/M - a/q) ≤ 1/M then (1 : ℝ) else 0
  let val := fun (x y : ℕ) (p : ℕ × ℕ) => (p.1 : ℝ)^(t-1) *
    (1/max 1 (2*M*distInt (angle x y - fareyPt p)))
  let E := fun x y : ℕ => ∑ p ∈ farey Q, val x y p
  have hform (x y : ℕ) : ∑ p ∈ farey Q, val x y p =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q), val x y (q,a) := by
    rw [farey_sum_eq]
    apply sum_congr rfl
    intro q _
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp [U, Nat.coprime_comm]
  change (∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    val x y (q,a)) ≤ _
  simp_rw [← hform]
  change ∑ x ∈ B, ∑ y ∈ B, E x y ≤ _
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hne.card_pos
  have hH0 : (0 : ℝ) < H := by linarith
  have hQpos : 1 ≤ Q := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hMR (by norm_num : (0 : ℝ) ≤ 1/5))
  have hQle : (Q : ℝ) ≤ (M : ℝ)^((1 : ℝ)/5) := Nat.floor_le (by positivity)
  have hHle : (H : ℝ) ≤ (M : ℝ)^((1 : ℝ)/10) := hcard.le
  have hsize : H^2 ≤ M := by
    exact_mod_cast (show (H : ℝ)^2 ≤ M from calc
      _ ≤ ((M : ℝ)^((1 : ℝ)/10))^2 := by gcongr
      _ = (M : ℝ)^((1 : ℝ)/5) := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
      _ ≤ _ := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hMR (show (1 : ℝ)/5 ≤ 1 by norm_num))
  have hcost : (Q : ℝ)^4 * H ≤ M := calc
    _ ≤ ((M : ℝ)^((1 : ℝ)/5))^4 * (M : ℝ)^((1 : ℝ)/10) := by gcongr
    _ = (M : ℝ)^((9 : ℝ)/10) := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ _ := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hMR (show (9 : ℝ)/10 ≤ 1 by norm_num)
  have htarget : 1 ≤ (H : ℝ)^(1+ε) := Real.one_le_rpow hHR (by linarith)
  by_cases hlarge : 32 ≤ M
  · have hnear (j : ℤ) : ∑ x ∈ B, ∑ y ∈ B, R j x y ≤ K * (H : ℝ)^(1+e) := by
      have hv := Hnear M hlarge B hB hsize j
      apply le_trans (le_of_eq ?_) hv
      dsimp only [R,H]
      simp_rw [mul_sum]
      conv_rhs => rw [sum_comm]; arg 2; ext x; rw [sum_comm]
    let T := (Q : ℝ)^4/M + (H : ℝ)^(t-1) + 1/H
    have hpoint (x y : ℕ) : E x y ≤ T + (H : ℝ)^t * ∑ j ∈ Z, W j * R j x y := by
      have hh := farey_kernel_at_point (M := M) (Q := Q) (H := H) hM hQpos hne.card_pos ht.le ht1 (angle x y)
      have hs (j : ℤ) : angle x y - (j : ℝ)/M = ((y : ℝ)-x-j)/M := by dsimp [angle]; ring
      simpa only [E,val,T,Z,W,R,hs] using hh
    have hswap : (∑ x ∈ B, ∑ y ∈ B, ∑ j ∈ Z, W j * R j x y) =
        ∑ j ∈ Z, W j * ∑ x ∈ B, ∑ y ∈ B, R j x y := by
      simp_rw [mul_sum]
      conv_rhs => rw [sum_comm]; arg 2; ext x; rw [sum_comm]
    have hsum : (∑ x ∈ B, ∑ y ∈ B, E x y) ≤
        (H : ℝ)^2*T + (H : ℝ)^t * ∑ j ∈ Z, W j * ∑ x ∈ B, ∑ y ∈ B, R j x y := calc
      _ ≤ ∑ x ∈ B, ∑ y ∈ B, (T + (H : ℝ)^t * ∑ j ∈ Z, W j * R j x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
      _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        rw [hswap]; dsimp [H]; ring
    have hshift : (∑ j ∈ Z, W j * ∑ x ∈ B, ∑ y ∈ B, R j x y) ≤
        (D*(H : ℝ)^e)*(K*(H : ℝ)^(1+e)) := calc
      _ ≤ ∑ j ∈ Z, W j * (K*(H : ℝ)^(1+e)) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hnear j) (by dsimp [W]; positivity)
      _ = (∑ j ∈ Z, W j)*(K*(H : ℝ)^(1+e)) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Hshift H hne.card_pos) (by positivity)
    have herr : (H : ℝ)^2 * ((Q : ℝ)^4/M) ≤ H := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < M)]
      nlinarith only [mul_le_mul_of_nonneg_left hcost hH0.le]
    have hpow : (H : ℝ)^2 * (H : ℝ)^(t-1) ≤ (H : ℝ)^(1+ε) := calc
      _ = (H : ℝ)^(1+t) := by
        rw [← Real.rpow_two, ← Real.rpow_add hH0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hHR (by dsimp [t]; linarith)
    have hh : (H : ℝ) ≤ (H : ℝ)^(1+ε) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hHR (show (1 : ℝ) ≤ 1+ε by linarith)
    have hT : (H : ℝ)^2*T ≤ 3*(H : ℝ)^(1+ε) := by
      have hinv : (H : ℝ)^2*(1/H) = H := by field_simp
      dsimp [T]; nlinarith only [herr,hpow,hh,hinv]
    have hfinal : (H : ℝ)^t * ((D * (H : ℝ)^e)*(K * (H : ℝ)^(1+e))) =
        K*D*(H : ℝ)^(1+ε) := by
      calc
        _ = K*D*((H : ℝ)^t * (H : ℝ)^e * (H : ℝ)^(1+e)) := by ring
        _ = _ := by rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]; dsimp [e,t]; ring_nf
    have hrem := mul_le_mul_of_nonneg_left hshift (Real.rpow_nonneg hH0.le t)
    rw [hfinal] at hrem
    exact hsum.trans (by change _ ≤ (32^4 + 3 + K*D)*(H : ℝ)^(1+ε); nlinarith only [hT,hrem,htarget])
  · have hB32 : (H : ℝ) ≤ 32 := by exact_mod_cast (show H ≤ 32 from (card_le_card hB).trans (by simpa using (show M ≤ 32 by omega)))
    have hQ32 : (Q : ℝ) ≤ 32 := by
      apply hQle.trans
      have h := Real.rpow_le_rpow_of_exponent_le hMR (show (1 : ℝ)/5 ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      exact h.trans (by exact_mod_cast (show M ≤ 32 by omega))
    have hbd (x y : ℕ) : E x y ≤ 32^2 := calc
      _ ≤ ∑ _p ∈ farey Q, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hf := Real.rpow_le_one_of_one_le_of_nonpos
          (show 1 ≤ (p.1 : ℝ) by exact_mod_cast (mem_farey.mp hp).1) (show t-1 ≤ 0 by linarith)
        exact (mul_le_mul hf (div_le_self (by norm_num) (le_max_left _ _)) (by positivity) zero_le_one).trans_eq (one_mul _)
      _ ≤ (Q : ℝ)^2 := by
        have hc := card_le_card (filter_subset (fun p : ℕ × ℕ => p.2<p.1 ∧ p.2.Coprime p.1) (Icc 1 Q ×ˢ range Q))
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show (farey Q).card ≤ Q^2 by simpa [farey,sq] using hc)
      _ ≤ _ := by gcongr
    have hsmall : (∑ x ∈ B, ∑ y ∈ B, E x y) ≤ 32^4 := calc
      _ ≤ ∑ _x ∈ B, ∑ _y ∈ B, (32 : ℝ)^2 := sum_le_sum (fun x _ => sum_le_sum fun y _ => hbd x y)
      _ = (H : ℝ)^2 * 32^2 := by simp [H,sq]; ring
      _ ≤ _ := by nlinarith [mul_self_le_mul_self (Nat.cast_nonneg H) hB32]
    exact hsmall.trans (calc
      _ ≤ (32^4+3+K*D : ℝ) := by nlinarith [mul_pos hK hD]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) htarget)

end LeanLab.Teravainen2016
