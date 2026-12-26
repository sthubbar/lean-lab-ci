import LeanLab.HelfgottMajor.LowZeroUniqueAuxA_x9v4m

namespace LeanLab.HelfgottMajor.LowZeroUniqueAux_x9v4m

open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open MeasureTheory Set Filter Topology HurwitzZeta

variable {q : ℕ} [NeZero q]

/-- Mean value step copied from the proved isolation lemma (tag x9v4m). -/
theorem eq_of_zero_of_deriv_close_x9v4m (f : ℂ → ℂ) (c : ℂ) {r M : ℝ}
    (hf : ∀ s, ‖s - c‖ < r → DifferentiableAt ℂ f s)
    (hosc : ∀ s, ‖s - c‖ < r → ‖deriv f s - deriv f c‖ ≤ M) (hM : M < ‖deriv f c‖)
    (ρ₁ ρ₂ : ℂ) (h₁ : ‖ρ₁ - c‖ < r) (h₂ : ‖ρ₂ - c‖ < r) (hz₁ : f ρ₁ = 0) (hz₂ : f ρ₂ = 0) :
    ρ₁ = ρ₂ := by
  set a := deriv f c
  set S : Set ℂ := Metric.ball c r
  have hS : Convex ℝ S := convex_ball c r
  have hmemS : ∀ s, s ∈ S ↔ ‖s - c‖ < r := fun s => by
    simp [S, Metric.mem_ball, dist_eq_norm]
  have hg : ∀ s ∈ S, HasDerivWithinAt (fun z => f z - a * z) (deriv f s - a * 1) S s := by
    intro s hs
    exact (((hf s ((hmemS s).mp hs)).hasDerivAt).sub
      ((hasDerivAt_id s).const_mul a)).hasDerivWithinAt
  have hb : ∀ s ∈ S, ‖deriv f s - a * 1‖ ≤ M := by
    intro s hs
    rw [mul_one]
    exact hosc s ((hmemS s).mp hs)
  have key := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    ((hmemS ρ₁).mpr h₁) ((hmemS ρ₂).mpr h₂)
  have hcalc : (f ρ₂ - a * ρ₂) - (f ρ₁ - a * ρ₁) = -(a * (ρ₂ - ρ₁)) := by
    rw [hz₁, hz₂]; ring
  rw [hcalc, norm_neg, norm_mul] at key
  by_contra hne
  have hpos : 0 < ‖ρ₂ - ρ₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := le_of_mul_le_mul_right key hpos
  linarith

lemma Tpair_spec_local_x9v4m (q N a j : ℕ) (hq : 0 < q) (t : ℚ) (B : ℕ → ℚ × ℚ)
    (LC : ℕ → ℚ) (hj : j ≤ 3) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℚ × ℚ :=
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B M) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC M))^(j-r))) (Rc r))))
    TC Tpair =
      (Finset.range N).sum (fun n =>
          (((-(LC (q*n+a)) : ℚ) : ℂ)^j) * TC (B (q*n+a))) +
        TC (B M) * (Finset.range (j+1)).sum (fun r =>
          (((Nat.choose j r : ℚ) : ℂ) * (((-(LC M) : ℚ) : ℂ)^(j-r))) * TC (Rc r)) := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc Tpair
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (c : ℚ) (z : ℚ × ℚ), TC (gscale c z) = (c : ℂ) * TC z := by
    intro c z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 c z
  have Hsum : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) =
      sf.sum (fun n => TC (f n)) := by
    intro sf f; dsimp only [TC]; exact pair_sum_toC_z4q7 sf f
  dsimp only [Tpair]
  rw [Hadd, Hmul, Hsum, Hsum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro n hn; rw [Hscale]
    congr 1
    push_cast; ring
  · congr 1
    refine Finset.sum_congr rfl ?_
    intro r hr; rw [Hscale]
    congr 1
    push_cast; ring

lemma Terr_all_x9v4m (q N a : ℕ) (hq : 0 < q) (hN : N ≤ 3) (ha1 : 1 ≤ a)
    (haq : a ≤ q - 1) (t : ℚ) (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℚ × ℚ := fun j =>
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B M) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC M))^(j-r))) (Rc r))))
    let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-c)
    (∀ m, 1 ≤ m → m ≤ q*N+a → ‖((m:ℂ))^(-c) - TC (B m)‖ ≤ 1 / 50000) →
    (∀ m, 1 ≤ m → m ≤ q*N+a → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) →
    (∀ m, 1 ≤ m → m ≤ q*N+a → |Real.log m| ≤ 6) →
    (‖TC (Rc 0)‖ ≤ 10) → (‖TC (Rc 1)‖ ≤ 17) →
    (‖TC (Rc 2)‖ ≤ 64) → (‖TC (Rc 3)‖ ≤ 400) →
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 0) + P M 0 * TC (Rc 0) -
        TC (Tpair 0)‖ ≤ 1 / 1000) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 1) + P M 1 * TC (Rc 0) +
        P M 0 * TC (Rc 1) - TC (Tpair 1)‖ ≤ 3 / 1000) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 2) + P M 2 * TC (Rc 0) +
        2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) - TC (Tpair 2)‖ ≤ 1 / 40) ∧
    (‖ (Finset.range N).sum (fun n => P (q*n+a) 3) + P M 3 * TC (Rc 0) +
        3 * (P M 2 * TC (Rc 1)) + 3 * (P M 1 * TC (Rc 2)) +
        P M 0 * TC (Rc 3) - TC (Tpair 3)‖ ≤ 1 / 4) := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc Tpair c P
    hB hlog hlogabs hR0 hR1 hR2 hR3
  have hx : c - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
    norm_num at hre
  have hP_at : ∀ m, 1 ≤ m → m ≤ q*N+a →
      (‖((m:ℂ))^(-c) - TC (B m)‖ ≤ 1 / 50000) ∧
      (‖P m 1 - ((((-(LC m) : ℚ) : ℂ)^1)) * TC (B m)‖ ≤ 3 / 20000) ∧
      (‖P m 2 - ((((-(LC m) : ℚ) : ℂ)^2)) * TC (B m)‖ ≤ 7 / 6250) ∧
      (‖P m 3 - ((((-(LC m) : ℚ) : ℂ)^3)) * TC (B m)‖ ≤ 833 / 100000) := by
    intro m hm1 hmM
    have hlmabs : |(LC m : ℝ)| ≤ 7 := by
      have h1 := hlog m hm1 hmM
      have h2 := hlogabs m hm1 hmM
      have htri : |(LC m : ℝ)| ≤ |(LC m : ℝ) - Real.log m| + |Real.log m| := by
        simpa [sub_eq_add_neg] using abs_add_le ((LC m : ℝ) - Real.log m) (Real.log m)
      have h3 : |(LC m : ℝ) - Real.log m| = |Real.log m - (LC m : ℝ)| := abs_sub_comm _ _
      linarith
    have hlog7 : |Real.log m| ≤ 7 := by linarith [hlogabs m hm1 hmM]
    have hres := Pj_err_x9v4m m hm1 t (B m) (LC m) (hB m hm1 hmM)
      (hlog m hm1 hmM) hlog7 hlmabs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [P, TC, c] using hres.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.2.1
    · simpa [P, TC, c, Rat.cast_pow, pow_one] using hres.2.2.2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMle : M ≤ q*N+a := by dsimp [M]; exact le_rfl
  have hTe : ∀ j, j ≤ 3 → TC (Tpair j) =
      (Finset.range N).sum (fun n => ((((-(LC (q*n+a)) : ℚ) : ℂ)^j)) * TC (B (q*n+a))) +
      TC (B M) * (Finset.range (j+1)).sum (fun r =>
        (((Nat.choose j r : ℚ) : ℂ) * (((-(LC M) : ℚ) : ℂ)^(j-r))) * TC (Rc r)) := by
    intro j hj
    have h := Tpair_spec_local_x9v4m q N a j hq t B LC hj
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, Tpair] using h
  -- j = 0
  have hTe0 : TC (Tpair 0) =
      (Finset.range N).sum (fun n => TC (B (q*n+a))) + TC (B M) * TC (Rc 0) := by
    rw [hTe 0 (by norm_num)]
    simp only [Rat.cast_one, Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_mul,
      Finset.range_one, Finset.sum_singleton, Nat.zero_add]
    ring
  have hsum0 : ‖(Finset.range N).sum (fun n => P (q*n+a) 0 - TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (1/50000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n => ‖P (q*n+a) 0 - TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (1/50000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
            omega
          have hp := (hP_at (q*n+a) hm1 hmle).1
          have hP0 : P (q*n+a) 0 = ((q*n+a:ℕ):ℂ)^(-c) := by simp [P]
          rw [hP0]; exact hp
      _ = (N:ℝ) * (1/50000) := by simp
  have hbd0 : ‖P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0)‖ ≤ (1/50000) * 10 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0) =
        (P M 0 - TC (B M)) * TC (Rc 0) := by ring
    rw [hdiff, norm_mul]
    have h1 : ‖P M 0 - TC (B M)‖ ≤ 1 / 50000 := by rw [hP0]; exact hM.1
    exact mul_le_mul h1 hR0 (norm_nonneg _) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 0) + P M 0 * TC (Rc 0) -
        TC (Tpair 0)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 0) -
            (Finset.range N).sum (fun n => TC (B (q*n+a)))) +
            (P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0))‖ := by
          rw [hTe0]; congr 1; ring
      _ ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 0) -
            (Finset.range N).sum (fun n => TC (B (q*n+a)))‖ +
          ‖P M 0 * TC (Rc 0) - TC (B M) * TC (Rc 0)‖ := norm_add_le _ _
      _ ≤ (N:ℝ) * (1/50000) + (1/50000) * 10 := by
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 0) -
              (Finset.range N).sum (fun n => TC (B (q*n+a))) =
              (Finset.range N).sum (fun n => P (q*n+a) 0 - TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          rw [h1]; exact add_le_add hsum0 hbd0
      _ ≤ 1 / 1000 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 1
  have hTe1 : TC (Tpair 1) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)) := by
    rw [hTe 1 (by norm_num)]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.sub_zero, pow_zero, pow_one,
      Rat.cast_one, Complex.ofReal_one, one_mul, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.one_add, Nat.zero_add, add_zero]
    ring
  have hsum1 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (3/20000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (3/20000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          have hp := (hP_at (q*n+a) hm1 hmle).2.1
          exact hp
      _ = (N:ℝ) * (3/20000) := by simp
  have hbd1 : ‖P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1))‖ ≤
      (3/20000) * 10 + (1/50000) * 17 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)) =
        (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0) +
          (P M 0 - TC (B M)) * TC (Rc 1) := by ring
    rw [hdiff]
    have he1 : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    calc ‖(P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0) +
            (P M 0 - TC (B M)) * TC (Rc 1)‖
        ≤ ‖(P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 0)‖ +
            ‖(P M 0 - TC (B M)) * TC (Rc 1)‖ := norm_add_le _ _
      _ = ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 0)‖ +
            ‖P M 0 - TC (B M)‖ * ‖TC (Rc 1)‖ := by simp [norm_mul]
      _ ≤ (3/20000) * 10 + (1/50000) * 17 := by
          have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
          exact add_le_add
            (mul_le_mul he1' hR0 (norm_nonneg _) (by norm_num))
            (mul_le_mul he0 hR1 (norm_nonneg _) (by norm_num))
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P M 1 * TC (Rc 0) +
        P M 0 * TC (Rc 1) - TC (Tpair 1)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 1) -
            (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))) +
            (P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1)))‖ := by
          rw [hTe1]; congr 1; ring
      _ ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 1) -
            (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a)))‖ +
          ‖P M 1 * TC (Rc 0) + P M 0 * TC (Rc 1) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 0) + TC (Rc 1))‖ := norm_add_le _ _
      _ ≤ (N:ℝ) * (3/20000) + ((3/20000) * 10 + (1/50000) * 17) := by
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 1) -
              (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 1 - (((-(LC (q*n+a)) : ℚ) : ℂ)^1) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          rw [h1]; exact add_le_add hsum1 hbd1
      _ ≤ 3 / 1000 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 2
  have hTe2 : TC (Tpair 2) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
        2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)) := by
    rw [hTe 2 (by norm_num)]
    simp only [Nat.choose_two_right, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.sub_zero, pow_zero, pow_one, show (2-1:ℕ)=1 by norm_num, show (2-2:ℕ)=0 by norm_num,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, add_zero, mul_zero, zero_add,
      Rat.cast_ofNat, Rat.cast_one]
    ring
  have hsum2 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (7/6250) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (7/6250 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          exact (hP_at (q*n+a) hm1 hmle).2.2.1
      _ = (N:ℝ) * (7/6250) := by simp
  have hbd2 : ‖P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
          2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2))‖ ≤
      (7/6250) * 10 + 2 * (3/20000) * 17 + (1/50000) * 64 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
          2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)) =
        (P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 0) +
          2 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 1)) +
          (P M 0 - TC (B M)) * TC (Rc 2) := by ring
    rw [hdiff]
    have he2 : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ ≤ 7/6250 := hM.2.2.1
    have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have ht1 : ‖(P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 0)‖ ≤
        (7/6250) * 10 := by
      rw [norm_mul]; exact mul_le_mul he2 hR0 (norm_nonneg _) (by norm_num)
    have ht2 : ‖2 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 1))‖ ≤
        2 * (3/20000) * 17 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 1)‖ ≤
          (3/20000) * 17 := mul_le_mul he1' hR1 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)), norm_nonneg (TC (Rc 1))]
    have ht3 : ‖(P M 0 - TC (B M)) * TC (Rc 2)‖ ≤ (1/50000) * 64 := by
      rw [norm_mul]; exact mul_le_mul he0 hR2 (norm_nonneg _) (by norm_num)
    linarith
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P M 2 * TC (Rc 0) +
        2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) - TC (Tpair 2)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 2) -
            (Finset.range N).sum (fun n =>
              ((((-(LC (q*n+a)) : ℚ) : ℂ)^2)) * TC (B (q*n+a)))) +
            (P M 2 * TC (Rc 0) + 2 * (P M 1 * TC (Rc 1)) + P M 0 * TC (Rc 2) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^2) * TC (Rc 0) +
                2 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 1) + TC (Rc 2)))‖ := by
          rw [hTe2]; congr 1; ring
      _ ≤ (N:ℝ)*(7/6250) + ((7/6250) * 10 + 2 * (3/20000) * 17 + (1/50000) * 64) := by
          refine (norm_add_le _ _).trans ?_
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 2) -
              (Finset.range N).sum (fun n =>
                ((((-(LC (q*n+a)) : ℚ) : ℂ)^2)) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          have hsum2' : ‖(Finset.range N).sum (fun n =>
                P (q*n+a) 2 - (((-(LC (q*n+a)) : ℚ) : ℂ)^2) * TC (B (q*n+a)))‖ ≤
                (N:ℝ)*(7/6250) := hsum2
          rw [← h1] at hsum2'
          exact add_le_add hsum2' hbd2
      _ ≤ 1 / 40 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith
  -- j = 3
  have hTe3 : TC (Tpair 3) =
      (Finset.range N).sum (fun n => (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))) +
      TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
        3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
        3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)) := by
    rw [hTe 3 (by norm_num)]
    simp only [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right,
      show Nat.choose 3 2 = 3 by norm_num,
      show (3:ℕ) = 2+1 by norm_num, Nat.sub_zero, pow_zero, pow_one,
      show (3-1:ℕ)=2 by norm_num, show (3-2:ℕ)=1 by norm_num, show (3-3:ℕ)=0 by norm_num,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, add_zero, mul_zero, zero_add,
      Rat.cast_ofNat, Rat.cast_one]
    ring
  have hsum3 : ‖(Finset.range N).sum (fun n =>
        P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a)))‖ ≤
      (N:ℝ) * (833/100000) := by
    refine (norm_sum_le _ _).trans ?_
    calc (Finset.range N).sum (fun n =>
          ‖P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))‖)
        ≤ (Finset.range N).sum (fun _ => (833/100000 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hnN : n < N := Finset.mem_range.mp hn
          have hm1 : 1 ≤ q*n + a := by
            have hqn : 0 ≤ q*n := by positivity
            omega
          have hmle : q*n + a ≤ q*N + a := by
            have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN); omega
          exact (hP_at (q*n+a) hm1 hmle).2.2.2
      _ = (N:ℝ) * (833/100000) := by simp
  have hbd3 : ‖P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
        3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
          3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
          3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3))‖ ≤
      (833/100000) * 10 + 3 * (7/6250) * 17 + 3 * (3/20000) * 64 + (1/50000) * 400 := by
    have hM := hP_at M hM1 hMle
    have hP0 : P M 0 = ((M:ℕ):ℂ)^(-c) := by simp [P]
    have hdiff : P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
        3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
        TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
          3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
          3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)) =
        (P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)) * TC (Rc 0) +
          3 * ((P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 1)) +
          3 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 2)) +
          (P M 0 - TC (B M)) * TC (Rc 3) := by ring
    rw [hdiff]
    have he3 : ‖P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)‖ ≤ 833/100000 := hM.2.2.2
    have he2 : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ ≤ 7/6250 := hM.2.2.1
    have he1' : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ ≤ 3/20000 := hM.2.1
    have he0 : ‖P M 0 - TC (B M)‖ ≤ 1/50000 := by rw [hP0]; exact hM.1
    refine (norm_add4_le_x9v4m _ _ _ _).trans ?_
    have ht1 : ‖(P M 3 - (((-(LC M) : ℚ) : ℂ)^3) * TC (B M)) * TC (Rc 0)‖ ≤
        (833/100000) * 10 := by
      rw [norm_mul]; exact mul_le_mul he3 hR0 (norm_nonneg _) (by norm_num)
    have ht2 : ‖3 * ((P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)) * TC (Rc 1))‖ ≤
        3 * (7/6250) * 17 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)‖ * ‖TC (Rc 1)‖ ≤
          (7/6250) * 17 := mul_le_mul he2 hR1 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 2 - (((-(LC M) : ℚ) : ℂ)^2) * TC (B M)), norm_nonneg (TC (Rc 1))]
    have ht3 : ‖3 * ((P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)) * TC (Rc 2))‖ ≤
        3 * (3/20000) * 64 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hinner : ‖P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)‖ * ‖TC (Rc 2)‖ ≤
          (3/20000) * 64 := mul_le_mul he1' hR2 (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (P M 1 - (((-(LC M) : ℚ) : ℂ)^1) * TC (B M)), norm_nonneg (TC (Rc 2))]
    have ht4 : ‖(P M 0 - TC (B M)) * TC (Rc 3)‖ ≤ (1/50000) * 400 := by
      rw [norm_mul]; exact mul_le_mul he0 hR3 (norm_nonneg _) (by norm_num)
    linarith [ht1, ht2, ht3, ht4]
  · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P M 3 * TC (Rc 0) +
        3 * (P M 2 * TC (Rc 1)) + 3 * (P M 1 * TC (Rc 2)) +
        P M 0 * TC (Rc 3) - TC (Tpair 3)‖
        = ‖((Finset.range N).sum (fun n => P (q*n+a) 3) -
            (Finset.range N).sum (fun n =>
              ((((-(LC (q*n+a)) : ℚ) : ℂ)^3)) * TC (B (q*n+a)))) +
            (P M 3 * TC (Rc 0) + 3 * (P M 2 * TC (Rc 1)) +
              3 * (P M 1 * TC (Rc 2)) + P M 0 * TC (Rc 3) -
              TC (B M) * ((((-(LC M) : ℚ) : ℂ)^3) * TC (Rc 0) +
                3 * ((((-(LC M) : ℚ) : ℂ)^2)) * TC (Rc 1) +
                3 * (((-(LC M) : ℚ) : ℂ)^1) * TC (Rc 2) + TC (Rc 3)))‖ := by
          rw [hTe3]; congr 1; ring
      _ ≤ (N:ℝ)*(833/100000) + ((833/100000) * 10 + 3 * (7/6250) * 17 + 3 * (3/20000) * 64 + (1/50000) * 400) := by
          refine (norm_add_le _ _).trans ?_
          have h1 : (Finset.range N).sum (fun n => P (q*n+a) 3) -
              (Finset.range N).sum (fun n =>
                ((((-(LC (q*n+a)) : ℚ) : ℂ)^3)) * TC (B (q*n+a))) =
              (Finset.range N).sum (fun n =>
                P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a))) := by
            rw [Finset.sum_sub_distrib]
          have hsum3' : ‖(Finset.range N).sum (fun n =>
                P (q*n+a) 3 - (((-(LC (q*n+a)) : ℚ) : ℂ)^3) * TC (B (q*n+a)))‖ ≤
                (N:ℝ)*(833/100000) := hsum3
          rw [← h1] at hsum3'
          exact add_le_add hsum3' hbd3
      _ ≤ 1 / 4 := by
          have hNle : (N:ℝ) ≤ 3 := by exact_mod_cast hN
          norm_num; nlinarith

lemma finite_approx_bounds_x9v4m
    (q N mm : ℕ) (hq : 0 < q) (hN1 : 1 ≤ N) (hN : N ≤ 3)
    (hmm : mm = 12 ∨ mm = 16)
    (hqm : q = mm + 1) (t : ℚ) (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ)
    (e : ℕ → ℕ) (rootBox : ℚ × ℚ) (z : ℂ) (k : ℕ)
    (χ : DirichletCharacter ℂ q)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    (hχval : ∀ a ∈ Finset.Icc 1 (q - 1),
      χ ((a : ℕ) : ZMod q) = z ^ ((k * e a) % mm))
    (hznorm : ‖z‖ = 1)
    (hzboxerr : ‖z - (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000000)
    (hboxnorm : ‖(((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 100000)
    (hB : ∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m : ℂ)) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (((B m).1 : ℂ) + ((B m).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hlog : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - ((LC m : ℚ) : ℝ)| ≤ 1 / 100000)
    (hlogabs : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6)
    (hMle64 : q * N + (q - 1) ≤ 64) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let inv := ginv (gsub s (1, 0))
    let M : ℕ → ℕ := fun a => q*N + a
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(q : ℚ)
      let Bc : ℚ := (q : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => gpow rootBox ((k * e a) % mm)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 (q - 1)).sum (fun a => gmul (chiBox k a) (Tpair j a))
    let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-c)
    (∀ a ∈ Finset.Icc 1 (q - 1),
      ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
      ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400) →
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
            P (M a) 0 * TC (Rc a 0))) - TC (Pbox k 0)‖ ≤ 1 / 50) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
            P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) -
        TC (Pbox k 1)‖ ≤ 11 / 200) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
            P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
            P (M a) 0 * TC (Rc a 2))) - TC (Pbox k 2)‖ ≤ 1 / 2) ∧
    (‖ (Finset.Icc 1 q).sum (fun a =>
          χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
            P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
            3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) -
        TC (Pbox k 3)‖ ≤ 5) := by
  intro TC gadd gsub gmul gscale gpow ginv s inv M Rc chiBox Tpair Pbox c P hR
  have hqGe : 13 ≤ q := by rcases hmm with h | h <;> omega
  have hqLe : q ≤ 17 := by rcases hmm with h | h <;> omega
  have hm16 : mm ≤ 16 := by rcases hmm with h | h <;> omega
  have hcpow_norm : ∀ m : ℕ, 1 ≤ m → ‖((m : ℂ)) ^ (-c)‖ ≤ 1 := by
    intro m hm1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hbase : ((m : ℂ)) = ((m : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
    have hre : (-c).re = -(1 / 2 : ℝ) := by simp [c]
    rw [hre, Real.rpow_neg hmpos.le]
    rw [show (m : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (m : ℝ) from
      (Real.sqrt_eq_rpow (m : ℝ)).symm]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm1
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hsqrt
    simpa [one_div] using hle
  have hPnorm : ∀ m j : ℕ, 1 ≤ m → m ≤ 64 → j ≤ 3 → ‖P m j‖ ≤ (6 : ℝ) ^ j := by
    intro m j hm1 hm64 hj
    dsimp only [P]
    rw [norm_mul, norm_pow]
    have hlog : ‖-(Real.log m : ℂ)‖ ≤ 6 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (hlogabs m hm1 hm64) (by norm_num)
    have h1 : ‖-(Real.log m : ℂ)‖ ^ j ≤ (6 : ℝ) ^ j :=
      pow_le_pow_left₀ (norm_nonneg _) hlog j
    have h2 : ‖((m : ℂ)) ^ (-c)‖ ≤ 1 := hcpow_norm m hm1
    calc ‖-(Real.log m : ℂ)‖ ^ j * ‖((m : ℂ)) ^ (-c)‖
        ≤ (6 : ℝ) ^ j * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (6 : ℝ) ^ j := by ring
  have hMpos_le : ∀ a ∈ Finset.Icc 1 (q - 1), M a ≤ 64 := by
    intro a ha
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    dsimp only [M]
    omega
  have hm_le64 : ∀ m : ℕ, 1 ≤ m → m ≤ q * N + (q - 1) → m ≤ 64 := by
    intro m hm1 hmM; omega
  -- aligned Terr_all for each a
  have hTerr : ∀ a ∈ Finset.Icc 1 (q - 1),
      (‖((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0)) - TC (Tpair 0 a)‖ ≤ 1 / 1000) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1)) -
        TC (Tpair 1 a)‖ ≤ 3 / 1000) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2)) - TC (Tpair 2 a)‖ ≤ 1 / 40) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3)) -
        TC (Tpair 3 a)‖ ≤ 1 / 4) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    have hMle : q * N + a ≤ 64 := by dsimp only [M] at *; omega
    have hRloc : ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
        ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400 := hR a ha
    have hcall := Terr_all_x9v4m q N a hq hN ha1 haq t B LC
      (fun m hm1 hmM => hB m hm1 (by omega))
      (fun m hm1 hmM => hlog m hm1 (by omega))
      (fun m hm1 hmM => hlogabs m hm1 (by omega))
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.2.1)
      (by simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc] using hRloc.2.2.2)
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, Rc, Tpair, c, P]
      using hcall
  -- Pbox expansion
  have hPbox : ∀ j, TC (Pbox k j) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        TC (chiBox k a) * TC (Tpair j a)) := by
    intro j
    dsimp only [Pbox]
    have hsum := pair_sum_toC_z4q7 (Finset.Icc 1 (q - 1))
      (fun a => gmul (chiBox k a) (Tpair j a))
    have h1 : TC ((Finset.Icc 1 (q - 1)).sum
        (fun a => gmul (chiBox k a) (Tpair j a))) =
        (Finset.Icc 1 (q - 1)).sum (fun a => TC (gmul (chiBox k a) (Tpair j a))) := by
      simpa only [TC] using hsum
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hmul := pair_mul_toC_z4q7 (chiBox k a) (Tpair j a)
    simpa only [TC, gmul] using hmul
  -- chi box errors
  have hchi_err : ∀ a ∈ Finset.Icc 1 (q - 1),
      ‖χ a - TC (chiBox k a)‖ ≤ 1 / 500000 := by
    intro a ha
    have hpow : ‖z ^ ((k * e a) % mm) - (TC rootBox) ^ ((k * e a) % mm)‖ ≤
        1 / 500000 := by
      apply chi_pow_box_error_x9v4m (n := (k * e a) % mm)
      · have hmpos : 0 < mm := by rcases hmm with h | h <;> omega
        have hlt := Nat.mod_lt (k * e a) hmpos
        omega
      · exact hznorm
      · exact hboxnorm
      · exact hzboxerr
    have hbox : TC (chiBox k a) = (TC rootBox) ^ ((k * e a) % mm) := by
      dsimp only [chiBox]
      have h := TC_powBox_x9v4m rootBox ((k * e a) % mm)
      simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv] using h
    have hχ := hχval a ha
    rw [hχ, hbox]
    exact hpow
  -- generic crude bound on Terr_all A_j
  have hAnorm : ∀ a ∈ Finset.Icc 1 (q - 1),
      (‖((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))‖ ≤ 13) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))‖ ≤ 95) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))‖ ≤ 736) ∧
      (‖((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))‖ ≤ 6196) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q - 1 := (Finset.mem_Icc.mp ha).2
    have haM64 : M a ≤ 64 := hMpos_le a ha
    have hRloc := hR a ha
    have hP0 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 0‖ ≤ 1 := by
      intro m hm1 hm64
      simpa using hPnorm m 0 hm1 hm64 (by norm_num)
    have hP1 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 1‖ ≤ 6 := by
      intro m hm1 hm64
      simpa using hPnorm m 1 hm1 hm64 (by norm_num)
    have hP2 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 2‖ ≤ 36 := by
      intro m hm1 hm64
      have h := hPnorm m 2 hm1 hm64 (by norm_num)
      norm_num at h
      exact h
    have hP3 : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → ‖P m 3‖ ≤ 216 := by
      intro m hm1 hm64
      have h := hPnorm m 3 hm1 hm64 (by norm_num)
      norm_num at h
      exact h
    have hsum0 : ‖(Finset.range N).sum (fun n => P (q*n+a) 0)‖ ≤ 3 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 0‖)
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP0 (q*n+a) hm1 hm64
        _ = (N : ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hN
    have hsum1 : ‖(Finset.range N).sum (fun n => P (q*n+a) 1)‖ ≤ 18 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 1‖)
          ≤ ∑ _n ∈ Finset.range N, (6 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP1 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 6 := by simp
        _ ≤ 18 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have hsum2 : ‖(Finset.range N).sum (fun n => P (q*n+a) 2)‖ ≤ 108 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 2‖)
          ≤ ∑ _n ∈ Finset.range N, (36 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP2 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 36 := by simp
        _ ≤ 108 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have hsum3 : ‖(Finset.range N).sum (fun n => P (q*n+a) 3)‖ ≤ 648 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Finset.range N, ‖P (q*n+a) 3‖)
          ≤ ∑ _n ∈ Finset.range N, (216 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hnN := Finset.mem_range.mp hn
            have hm1 : 1 ≤ q*n + a := by
              have hqn0 : 0 ≤ q*n := Nat.zero_le _
              omega
            have hm64 : q*n + a ≤ 64 := by
              have : q*n ≤ q*N := Nat.mul_le_mul_left q (Nat.le_of_lt hnN)
              dsimp only [M] at haM64; omega
            exact hP3 (q*n+a) hm1 hm64
        _ = (N : ℝ) * 216 := by simp
        _ ≤ 648 := by
          have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN
          linarith
    have haM1 : 1 ≤ M a := by dsimp only [M]; omega
    have hPM0 := hP0 (M a) haM1 haM64
    have hPM1 := hP1 (M a) haM1 haM64
    have hPM2 := hP2 (M a) haM1 haM64
    have hPM3 := hP3 (M a) haM1 haM64
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 0)‖ + ‖P (M a) 0 * TC (Rc a 0)‖ := norm_add_le _ _
        _ ≤ 3 + 1 * 10 := by
            gcongr
            rw [norm_mul]; exact mul_le_mul hPM0 hRloc.1 (norm_nonneg _) (by norm_num)
        _ ≤ 13 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
            P (M a) 0 * TC (Rc a 1)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0)‖ +
              ‖P (M a) 0 * TC (Rc a 1)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 1)‖ + ‖P (M a) 1 * TC (Rc a 0)‖) +
              ‖P (M a) 0 * TC (Rc a 1)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 18 + (6 * 10 + 1 * 17) := by
            have h1 : ‖P (M a) 1 * TC (Rc a 0)‖ ≤ 6 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM1 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖P (M a) 0 * TC (Rc a 1)‖ ≤ 1 * 17 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.1 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 95 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
            2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
              2 * (P (M a) 1 * TC (Rc a 1))‖ + ‖P (M a) 0 * TC (Rc a 2)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0)‖ +
              ‖2 * (P (M a) 1 * TC (Rc a 1))‖) + ‖P (M a) 0 * TC (Rc a 2)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖(Finset.range N).sum (fun n => P (q*n+a) 2)‖ +
              ‖P (M a) 2 * TC (Rc a 0)‖) +
              ‖2 * (P (M a) 1 * TC (Rc a 1))‖) + ‖P (M a) 0 * TC (Rc a 2)‖ := by
            have h := norm_add_le ((Finset.range N).sum (fun n => P (q*n+a) 2))
              (P (M a) 2 * TC (Rc a 0))
            linarith
        _ ≤ 108 + (36 * 10 + 2 * (6 * 17) + 1 * 64) := by
            have h1 : ‖P (M a) 2 * TC (Rc a 0)‖ ≤ 36 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM2 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖2 * (P (M a) 1 * TC (Rc a 1))‖ ≤ 2 * (6 * 17) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM1 hRloc.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h3 : ‖P (M a) 0 * TC (Rc a 2)‖ ≤ 1 * 64 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.2.1 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 736 := by norm_num
    · calc ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
            3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
            P (M a) 0 * TC (Rc a 3)‖
          ≤ ‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
              3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2))‖ +
              ‖P (M a) 0 * TC (Rc a 3)‖ := norm_add_le _ _
        _ ≤ (‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
              3 * (P (M a) 2 * TC (Rc a 1))‖ +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖(Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0)‖ +
              ‖3 * (P (M a) 2 * TC (Rc a 1))‖) +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            have h := norm_add_le
              ((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0))
              (3 * (P (M a) 2 * TC (Rc a 1)))
            linarith
        _ ≤ (((‖(Finset.range N).sum (fun n => P (q*n+a) 3)‖ +
              ‖P (M a) 3 * TC (Rc a 0)‖) +
              ‖3 * (P (M a) 2 * TC (Rc a 1))‖) +
              ‖3 * (P (M a) 1 * TC (Rc a 2))‖) + ‖P (M a) 0 * TC (Rc a 3)‖ := by
            have h := norm_add_le ((Finset.range N).sum (fun n => P (q*n+a) 3))
              (P (M a) 3 * TC (Rc a 0))
            linarith
        _ ≤ 648 + (216 * 10 + 3 * (36 * 17) + 3 * (6 * 64) + 1 * 400) := by
            have h1 : ‖P (M a) 3 * TC (Rc a 0)‖ ≤ 216 * 10 := by
              rw [norm_mul]; exact mul_le_mul hPM3 hRloc.1 (norm_nonneg _) (by norm_num)
            have h2 : ‖3 * (P (M a) 2 * TC (Rc a 1))‖ ≤ 3 * (36 * 17) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM2 hRloc.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h3 : ‖3 * (P (M a) 1 * TC (Rc a 2))‖ ≤ 3 * (6 * 64) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              have := mul_le_mul hPM1 hRloc.2.2.1 (norm_nonneg _) (by norm_num)
              nlinarith [this]
            have h4 : ‖P (M a) 0 * TC (Rc a 3)‖ ≤ 1 * 400 := by
              rw [norm_mul]; exact mul_le_mul hPM0 hRloc.2.2.2 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 6196 := by norm_num
  -- TC(Tpair) bounds from A_j and Terr_all
  have hTp0 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 0 a)‖ ≤ 30 := by
    intro a ha
    have hA := (hTerr a ha).1
    have hAn := (hAnorm a ha).1
    have hsub : TC (Tpair 0 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0)) -
          TC (Tpair 0 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp1 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 1 a)‖ ≤ 100 := by
    intro a ha
    have hA := (hTerr a ha).2.1
    have hAn := (hAnorm a ha).2.1
    have hsub : TC (Tpair 1 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
          P (M a) 0 * TC (Rc a 1)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) +
          P (M a) 0 * TC (Rc a 1)) - TC (Tpair 1 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp2 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 2 a)‖ ≤ 800 := by
    intro a ha
    have hA := (hTerr a ha).2.2.1
    have hAn := (hAnorm a ha).2.2.1
    have hsub : TC (Tpair 2 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
          2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) +
          2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2)) -
          TC (Tpair 2 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTp3 : ∀ a ∈ Finset.Icc 1 (q - 1), ‖TC (Tpair 3 a)‖ ≤ 7000 := by
    intro a ha
    have hA := (hTerr a ha).2.2.2
    have hAn := (hAnorm a ha).2.2.2
    have hsub : TC (Tpair 3 a) =
        ((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
          3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
          P (M a) 0 * TC (Rc a 3)) -
        (((Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) +
          3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) +
          P (M a) 0 * TC (Rc a 3)) - TC (Tpair 3 a)) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  -- reduce sums over Icc 1 q to Icc 1 (q-1)
  have hχnorm : ∀ a ∈ Finset.Icc 1 (q - 1), ‖χ a‖ ≤ 1 := by
    intro a ha
    exact χ.norm_le_one a
  have hsum0q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 0) +
          P (M a) 0 * TC (Rc a 0))) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hsum1q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 1) +
          P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hsum2q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 2) +
          P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) +
          P (M a) 0 * TC (Rc a 2))) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hsum3q : (Finset.Icc 1 q).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) =
      (Finset.Icc 1 (q - 1)).sum (fun a =>
        χ a * ((Finset.range N).sum (fun n => P (q*n+a) 3) +
          P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) +
          3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hcard : ((Finset.Icc 1 (q - 1)).card : ℝ) ≤ 16 := by
    have hc : (Finset.Icc 1 (q - 1)).card = q - 1 := by
      rw [Nat.card_Icc]; omega
    rw [hc]; have : q ≤ 17 := hqLe; exact_mod_cast (show q - 1 ≤ 16 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum0q, hPbox 0]
    have h := sum_compare_x9v4m (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 0) + P (M a) 0 * TC (Rc a 0))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 0 a))
      (ε := 1 / 1000) (δ := 1 / 500000) (M := 30)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).1) hchi_err hTp0
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum1q, hPbox 1]
    have h := sum_compare_x9v4m (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 1) + P (M a) 1 * TC (Rc a 0) + P (M a) 0 * TC (Rc a 1))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 1 a))
      (ε := 3 / 1000) (δ := 1 / 500000) (M := 100)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.1) hchi_err hTp1
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum2q, hPbox 2]
    have h := sum_compare_x9v4m (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 2) + P (M a) 2 * TC (Rc a 0) + 2 * (P (M a) 1 * TC (Rc a 1)) + P (M a) 0 * TC (Rc a 2))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 2 a))
      (ε := 1 / 40) (δ := 1 / 500000) (M := 800)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.2.1) hchi_err hTp2
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]
  · rw [hsum3q, hPbox 3]
    have h := sum_compare_x9v4m (Finset.Icc 1 (q-1)) (fun a => χ a)
      (fun a => (Finset.range N).sum (fun n => P (q*n+a) 3) + P (M a) 3 * TC (Rc a 0) + 3 * (P (M a) 2 * TC (Rc a 1)) + 3 * (P (M a) 1 * TC (Rc a 2)) + P (M a) 0 * TC (Rc a 3))
      (fun a => TC (chiBox k a)) (fun a => TC (Tpair 3 a))
      (ε := 1 / 4) (δ := 1 / 500000) (M := 7000)
      (by norm_num) (by norm_num) (by norm_num) hχnorm
      (fun a ha => (hTerr a ha).2.2.2) hchi_err hTp3
    refine h.trans ?_
    have hc0 : ((Finset.Icc 1 (q-1)).card : ℝ) ≤ 16 := hcard
    nlinarith [hc0]

lemma log_le_four_of_le51_x9v4m {m : ℕ} (hm1 : 1 ≤ m) (hm51 : m ≤ 51) :
    Real.log m ≤ 4 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmono : Real.log (m : ℝ) ≤ Real.log 51 :=
    Real.log_le_log hmR (by exact_mod_cast hm51)
  have hexp4 : (51 : ℝ) < Real.exp 4 := by
    have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      norm_num at h ⊢
      linarith
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      simpa using Real.exp_nat_mul (1 : ℝ) 4
    rw [h4]
    have hpow : (51 : ℝ) < (2718281828 / 1000000000 : ℝ) ^ 4 := by norm_num
    have hpos : (0 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) := by norm_num
    have hpowmono : (2718281828 / 1000000000 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ hpos (le_of_lt h1) 4
    linarith
  have hlog51 : Real.log 51 < 4 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 51) hexp4
    rwa [Real.log_exp] at h
  linarith

lemma Ta2_norm_le_x9v4m (q N a : ℕ) (hq13 : 13 ≤ q) (hq17 : q ≤ 17)
    (hN1 : 1 ≤ N) (hN3 : N ≤ 3) (ha1 : 1 ≤ a) (haq : a ≤ q - 1)
    {z : ℂ} (hzre : 2 / 5 ≤ z.re) (hM51 : q*N + a ≤ 51)
    {r0 r1 r2 : ℝ} (hr0 : ‖(((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r0)
    (hr1 : ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r1)
    (hr2 : ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ r2)
    (hMpow : ‖((q*N+a:ℕ):ℂ)^(-z)‖ ≤ 1 / 3)
    (hr0n : 0 ≤ r0) (hr1n : 0 ≤ r1) (hr2n : 0 ≤ r2) :
    ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤
      (N : ℝ) * 16 + (16 * r0 + 8 * r1 + r2) / 3 := by
  have hm_le51 : ∀ n ∈ Finset.range N, 1 ≤ q*n + a ∧ q*n + a ≤ 51 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have h1 : 1 ≤ q*n + a := by
      have hqn0 : 0 ≤ q*n := Nat.zero_le _
      omega
    have h2 : q*n + a ≤ 51 := by
      have hn1 : n ≤ N - 1 := by omega
      have hq1 : q*n ≤ q*(N-1) := Nat.mul_le_mul_left q hn1
      have hq2 : q*(N-1) ≤ q*2 := Nat.mul_le_mul_left q (by omega)
      have hq3 : q*2 ≤ 34 := by omega
      omega
    exact ⟨h1, h2⟩
  have hmlog : ∀ n ∈ Finset.range N,
      ‖((-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ 16 := by
    intro n hn
    obtain ⟨hm1, hm51⟩ := hm_le51 n hn
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog : |Real.log (q*n+a)| ≤ 4 := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
      simpa only [Nat.cast_add, Nat.cast_mul] using log_le_four_of_le51_x9v4m (m := q*n+a) hm1 hm51
    have hpow : ‖((q*n+a:ℕ):ℂ)^(-z)‖ ≤ 1 :=
      nat_cpow_norm_le_one_z4q7 (q*n+a) hm1 z (by linarith)
    have hlog2 : |Real.log (q*n+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      norm_num at this ⊢
      exact this
    calc |Real.log (q*n+a)| ^ 2 * ‖((q*n+a:ℕ):ℂ)^(-z)‖
        ≤ 16 * 1 := mul_le_mul hlog2 hpow (norm_nonneg _) (by norm_num)
      _ = 16 := by ring
  have hsumb : ‖(Finset.range N).sum (fun n =>
        (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ (N : ℝ) * 16 := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ n ∈ Finset.range N,
          ‖(-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)‖)
        ≤ ∑ _n ∈ Finset.range N, (16 : ℝ) := Finset.sum_le_sum hmlog
      _ = (N : ℝ) * 16 := by simp
  have hlogM_le : Real.log (q*N+a) ≤ 4 := by
    have h1 : 1 ≤ q*N + a := by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      omega
    have h := log_le_four_of_le51_x9v4m (m := q*N+a) h1 hM51
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hlogMabs : |Real.log (q*N+a)| ≤ 4 := by
    rw [abs_of_nonneg (Real.log_nonneg (by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show 1 ≤ q*N+a by omega)))]
    exact hlogM_le
  have hMpow2 : ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z))‖ ≤
      16 * (1 / 3) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog2 : |Real.log (q*N+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 2
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog2 hMpow (norm_nonneg _) (by norm_num)
  have hterm1 : ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))‖ ≤ 16 * r0 / 3 := by
    rw [norm_mul]
    calc ‖((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z))‖ *
          ‖((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖
        ≤ (16 * (1 / 3)) * r0 := mul_le_mul hMpow2 hr0 (norm_nonneg _) (by norm_num)
      _ = 16 * r0 / 3 := by ring
  have hM1norm : ‖-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤ 4 * (1 / 3) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hlogMabs hMpow (norm_nonneg _) (by norm_num)
  have hterm2 : ‖2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))‖ ≤ 8 * r1 / 3 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc (2 : ℝ) * (‖-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)‖ *
          ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖)
        ≤ 2 * ((4 * (1 / 3)) * r1) := by
          gcongr
      _ = 8 * r1 / 3 := by ring
  have hterm3 : ‖(((q*N+a:ℕ):ℂ))^(-z) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤ r2 / 3 := by
    rw [norm_mul]
    calc ‖((q*N+a:ℕ):ℂ)^(-z)‖ *
          ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖
        ≤ (1 / 3) * r2 := mul_le_mul hMpow hr2 (norm_nonneg _) (by norm_num)
      _ = r2 / 3 := by ring
  have htri1 : ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
      2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
      (((q*N+a:ℕ):ℂ))^(-z) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)‖ ≤
      (N : ℝ) * 16 + 16 * r0 / 3 + 8 * r1 / 3 + r2 / 3 := by
    have h1 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      (2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
    have h2 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)))
      (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
    have h3 := norm_add_le
      (((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
      (((q*N+a:ℕ):ℂ)^(-z) * (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))
    linarith [hsumb, hterm1, hterm2, hterm3, h1, h2, h3]
  refine htri1.trans ?_
  ring_nf
  exact le_rfl

lemma Ta3_norm_le_x9v4m (q N a : ℕ) (hq13 : 13 ≤ q) (hq17 : q ≤ 17)
    (hN1 : 1 ≤ N) (hN3 : N ≤ 3) (ha1 : 1 ≤ a) (haq : a ≤ q - 1)
    {z : ℂ} (hzre : 2 / 5 ≤ z.re) (hM51 : q*N + a ≤ 51)
    {r0 r1 r2 r3 : ℝ}
    (hr0 : ‖(((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r0)
    (hr1 : ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ r1)
    (hr2 : ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ r2)
    (hr3 : ‖-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹‖ ≤ r3)
    (hMpow : ‖((q*N+a:ℕ):ℂ)^(-z)‖ ≤ 1 / 4) :
    ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤
      (N : ℝ) * 64 + (64 * r0 + 48 * r1 + 12 * r2 + r3) / 4 := by
  have hm_le51 : ∀ n ∈ Finset.range N, 1 ≤ q*n + a ∧ q*n + a ≤ 51 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have h1 : 1 ≤ q*n + a := by
      have hqn0 : 0 ≤ q*n := Nat.zero_le _
      omega
    have h2 : q*n + a ≤ 51 := by
      have hn1 : n ≤ N - 1 := by omega
      have hq1 : q*n ≤ q*(N-1) := Nat.mul_le_mul_left q hn1
      have hq2 : q*(N-1) ≤ q*2 := Nat.mul_le_mul_left q (by omega)
      have hq3 : q*2 ≤ 34 := by omega
      omega
    exact ⟨h1, h2⟩
  have hmlog : ∀ n ∈ Finset.range N,
      ‖((-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ 64 := by
    intro n hn
    obtain ⟨hm1, hm51⟩ := hm_le51 n hn
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog : |Real.log (q*n+a)| ≤ 4 := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
      simpa only [Nat.cast_add, Nat.cast_mul] using log_le_four_of_le51_x9v4m (m := q*n+a) hm1 hm51
    have hpow : ‖((q*n+a:ℕ):ℂ)^(-z)‖ ≤ 1 :=
      nat_cpow_norm_le_one_z4q7 (q*n+a) hm1 z (by linarith)
    have hlog3 : |Real.log (q*n+a)| ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlog 3
      norm_num at this ⊢; exact this
    calc |Real.log (q*n+a)| ^ 3 * ‖((q*n+a:ℕ):ℂ)^(-z)‖
        ≤ 64 * 1 := mul_le_mul hlog3 hpow (norm_nonneg _) (by norm_num)
      _ = 64 := by ring
  have hsumb : ‖(Finset.range N).sum (fun n =>
        (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z))‖ ≤ (N : ℝ) * 64 := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ n ∈ Finset.range N,
          ‖(-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)‖)
        ≤ ∑ _n ∈ Finset.range N, (64 : ℝ) := Finset.sum_le_sum hmlog
      _ = (N : ℝ) * 64 := by simp
  have hlogM_le : Real.log (q*N+a) ≤ 4 := by
    have h1 : 1 ≤ q*N + a := by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      omega
    have h := log_le_four_of_le51_x9v4m (m := q*N+a) h1 hM51
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hlogMabs : |Real.log (q*N+a)| ≤ 4 := by
    rw [abs_of_nonneg (Real.log_nonneg (by
      have hqNpos : 0 < q*N := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show 1 ≤ q*N+a by omega)))]
    exact hlogM_le
  have hMpow3 : ‖(((-(Real.log (q*N+a) : ℂ))^3) * (((q*N+a:ℕ):ℂ))^(-z))‖ ≤
      64 * (1 / 4) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog3 : |Real.log (q*N+a)| ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 3
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog3 hMpow (norm_nonneg _) (by norm_num)
  have hMpow2 : ‖((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤
      16 * (1 / 4) := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hlog2 : |Real.log (q*N+a)| ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlogMabs 2
      norm_num at this ⊢; exact this
    exact mul_le_mul hlog2 hMpow (norm_nonneg _) (by norm_num)
  have hMpow1 : ‖(-(Real.log (q*N+a) : ℂ)) * (((q*N+a:ℕ):ℂ))^(-z)‖ ≤
      4 * (1 / 4) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hlogMabs hMpow (norm_nonneg _) (by norm_num)
  have ht1 : ‖(((-(Real.log (q*N+a) : ℂ))^3) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))‖ ≤ 64 * r0 / 4 := by
    rw [norm_mul]
    calc _ ≤ (64 * (1 / 4)) * r0 := mul_le_mul hMpow3 hr0 (norm_nonneg _) (by norm_num)
      _ = 64 * r0 / 4 := by ring
  have ht2 : ‖3 * (((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))‖ ≤ 48 * r1 / 4 := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have hR1 := hr1
    have : ‖(((-(Real.log (q*N+a) : ℂ))^2) * (((q*N+a:ℕ):ℂ))^(-z))‖ *
        ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖ ≤ (16 * (1 / 4)) * r1 :=
      mul_le_mul hMpow2 hr1 (norm_nonneg _) (by norm_num)
    calc 3 * (‖((-(Real.log (q*N+a) : ℂ))^2 * ((q*N+a:ℕ):ℂ)^(-z))‖ *
          ‖-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))‖)
        ≤ 3 * ((16 * (1 / 4)) * r1) := by gcongr
      _ = 48 * r1 / 4 := by ring
  have ht3 : ‖3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))‖ ≤ 12 * r2 / 4 := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have : ‖(-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z))‖ *
        ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (4 * (1 / 4)) * r2 :=
      mul_le_mul hMpow1 hr2 (norm_nonneg _) (by norm_num)
    calc 3 * (‖-(Real.log (q*N+a) : ℂ) * ((q*N+a:ℕ):ℂ)^(-z)‖ *
          ‖2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹‖)
        ≤ 3 * ((4 * (1 / 4)) * r2) := by gcongr
      _ = 12 * r2 / 4 := by ring
  have ht4 : ‖(((q*N+a:ℕ):ℂ))^(-z) *
        (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤ r3 / 4 := by
    rw [norm_mul]
    calc _ ≤ (1 / 4) * r3 := mul_le_mul hMpow hr3 (norm_nonneg _) (by norm_num)
      _ = r3 / 4 := by ring
  have htri : ‖(Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹)‖ ≤
      (N : ℝ) * 64 + 64 * r0 / 4 + 48 * r1 / 4 + 12 * r2 / 4 + r3 / 4 := by
    have h1 := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      (3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
          (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
    have h2 := norm_add_le
      (((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))))
      (3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
        (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)))
    have h3 := norm_add_le
      ((((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)))
      (((q*N+a:ℕ):ℂ)^(-z) * (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^4)⁻¹))
    have hsplit := norm_add_le
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-z)))
      (((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-z)) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
    linarith [hsumb, ht1, ht2, ht3, ht4, h1, h2, h3]
  refine htri.trans ?_
  ring_nf
  exact le_rfl

lemma nat_cpow_norm_le_third_x9v4m {m : ℕ} (hm : 27 ≤ m) {z : ℂ}
    (hz : 2 / 5 ≤ z.re) : ‖((m : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 3 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbase : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
  have hpow3 : (3 : ℝ) ≤ (m : ℝ) ^ ((2 / 5 : ℝ)) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) hmpos]
    have hm27 : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm : Real.log 27 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 27) hm27
    have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hlog3pos : 0 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlogmge : 3 * Real.log 3 ≤ Real.log (m : ℝ) := by linarith
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow_sig : (m : ℝ) ^ ((2 / 5 : ℝ)) ≤ (m : ℝ) ^ z.re :=
    Real.rpow_le_rpow_of_exponent_le hm1 hz
  have hthree_le : (3 : ℝ) ≤ (m : ℝ) ^ z.re := hpow3.trans hpow_sig
  have hpossig : 0 < (m : ℝ) ^ z.re := Real.rpow_pos_of_pos hmpos z.re
  have hinv := (inv_le_inv₀ hpossig (by norm_num : (0 : ℝ) < 3)).2 hthree_le
  have hre : (-z).re = -z.re := by simp
  rw [hre, Real.rpow_neg hmpos.le z.re]
  simpa [one_div] using hinv

lemma nat_cpow_norm_le_quarter_x9v4m {m : ℕ} (hm : 35 ≤ m) {z : ℂ}
    (hz : 2 / 5 ≤ z.re) : ‖((m : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 4 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbase : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
  have hpow4 : (4 : ℝ) ≤ (m : ℝ) ^ ((2 / 5 : ℝ)) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 4) hmpos]
    have hm32 : (32 : ℝ) ≤ (m : ℝ) := by
      have : (32 : ℕ) ≤ m := by omega
      exact_mod_cast this
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hlogm : Real.log (32 : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 32) hm32
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow_sig : (m : ℝ) ^ ((2 / 5 : ℝ)) ≤ (m : ℝ) ^ z.re :=
    Real.rpow_le_rpow_of_exponent_le hm1 hz
  have hfour_le : (4 : ℝ) ≤ (m : ℝ) ^ z.re := hpow4.trans hpow_sig
  have hpossig : 0 < (m : ℝ) ^ z.re := Real.rpow_pos_of_pos hmpos z.re
  have hinv := (inv_le_inv₀ hpossig (by norm_num : (0 : ℝ) < 4)).2 hfour_le
  have hre : (-z).re = -z.re := by simp
  rw [hre, Real.rpow_neg hmpos.le z.re]
  simpa [one_div] using hinv

lemma q_log_le_29_tenths_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) :
    Real.log q ≤ 29 / 10 := by
  rcases hq with h | h
  · subst h
    have h13 : (13 : ℝ) ≤ 16 := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 13) h13
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  · subst h
    have h17 : (17 : ℝ) ≤ 18 := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 17) h17
    have h18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18 : ℝ) = 2 * (3 ^ 2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log 3 ≤ 11 / 10 := by linarith [Real.log_three_lt_d9]
    linarith

lemma R_bounds_general_x9v4m (A B s : ℂ) {Ab Bb Zb : ℝ}
    (hAb0 : 0 ≤ Ab) (hBb0 : 0 ≤ Bb)
    (hA : ‖A‖ ≤ Ab) (hB : ‖B‖ ≤ Bb) (hZ : ‖s‖ ≤ Zb)
    (hinv : ‖(s - 1)⁻¹‖ ≤ 2) :
    ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤ 2 * Ab + 1 / 2 + Zb * Bb ∧
      ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ ≤ 4 * Ab + Bb ∧
      ‖2 * A * ((s - 1) ^ 3)⁻¹‖ ≤ 16 * Ab ∧
      ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ ≤ 96 * Ab := by
  have hinv2 : ‖((s - 1) ^ 2)⁻¹‖ ≤ 4 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    simpa using h2
  have hinv3 : ‖((s - 1) ^ 3)⁻¹‖ ≤ 8 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h3 : ‖(s - 1)⁻¹‖ ^ 3 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ := by ring
    rw [h3]; nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
  have hinv4 : ‖((s - 1) ^ 4)⁻¹‖ ≤ 16 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h4 : ‖(s - 1)⁻¹‖ ^ 4 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ ^ 2 := by ring
    rw [h4]; nlinarith [pow_nonneg (norm_nonneg (s - 1)⁻¹) 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖A * (s - 1)⁻¹‖ ≤ 2 * Ab := by
      rw [norm_mul]
      exact (mul_le_mul hA hinv (norm_nonneg _) hAb0).trans_eq (by ring)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖B * s‖ ≤ Zb * Bb := by
      rw [norm_mul]
      exact (mul_le_mul hB hZ (norm_nonneg _) hBb0).trans_eq (by ring)
    have htri1 : ‖A * (s - 1)⁻¹ + 1 / 2‖ ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ :=
      norm_add_le _ _
    have htri2 : ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤
        ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
    linarith [h1, h2, h3, htri1, htri2]
  · have h1 : ‖A * ((s - 1) ^ 2)⁻¹‖ ≤ 4 * Ab := by
      rw [norm_mul]
      exact (mul_le_mul hA hinv2 (norm_nonneg _) hAb0).trans_eq (by ring)
    have htri : ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ = ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ := by ring_nf
    rw [htri]
    calc ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ ≤ ‖-(A * ((s - 1) ^ 2)⁻¹)‖ + ‖B‖ := norm_add_le _ _
      _ = ‖A * ((s - 1) ^ 2)⁻¹‖ + ‖B‖ := by rw [norm_neg]
      _ ≤ 4 * Ab + Bb := add_le_add h1 hB
  · calc ‖2 * A * ((s - 1) ^ 3)⁻¹‖ = ‖(2 : ℂ)‖ * ‖A‖ * ‖((s - 1) ^ 3)⁻¹‖ := by
          have hrew : 2 * A * ((s - 1) ^ 3)⁻¹ = (2 : ℂ) * A * ((s - 1) ^ 3)⁻¹ := by ring
          rw [hrew, norm_mul, norm_mul]
      _ ≤ 2 * Ab * 8 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hinv3 (norm_nonneg _)
            (by nlinarith [hAb0])
      _ = 16 * Ab := by ring
  · calc ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ = ‖(-6 : ℂ)‖ * ‖A‖ * ‖((s - 1) ^ 4)⁻¹‖ := by
          have hrew : -6 * A * ((s - 1) ^ 4)⁻¹ = (-6 : ℂ) * A * ((s - 1) ^ 4)⁻¹ := by ring
          rw [hrew, norm_mul, norm_mul]
      _ ≤ 6 * Ab * 16 := by
          have h6 : ‖(-6 : ℂ)‖ = 6 := by norm_num
          rw [h6]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hinv4 (norm_nonneg _)
            (by nlinarith [hAb0])
      _ = 96 * Ab := by ring

lemma deriv_eq_ball_x9v4m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ}
    (F0 F1 E : ℂ → ℂ)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    {z : ℂ} (hz : ‖z - c‖ < 1 / 5) :
    deriv (DirichletCharacter.LFunction χ) z = F1 z + deriv E z := by
  have hzball : z ∈ Metric.ball c (1 / 5) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hmem : Metric.ball c (1 / 5) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzball
  have heq_ev : (fun w => DirichletCharacter.LFunction χ w) =ᶠ[𝓝 z]
      fun w => F0 w + E w := by
    filter_upwards [hmem] with w hw
    have hwle : ‖w - c‖ ≤ 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this.le
    exact hLeq w hwle
  have hEderiv : HasDerivAt E (deriv E z) z :=
    (hEdiff.differentiableAt hmem).hasDerivAt
  have hsum : HasDerivAt (fun w => F0 w + E w) (F1 z + deriv E z) z :=
    (hFder0 z hz.le).add hEderiv
  rw [heq_ev.deriv_eq, hsum.deriv]

lemma deriv2_eq_ball_x9v4m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c : ℂ}
    (F0 F1 F2 E : ℂ → ℂ)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 100) :
    deriv (deriv (DirichletCharacter.LFunction χ)) z = F2 z + deriv (deriv E) z := by
  have hz2 : ‖z - c‖ < 1 / 5 := by linarith
  have hzball : z ∈ Metric.ball c (1 / 5) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz2
  have hmem : Metric.ball c (1 / 5) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzball
  have heq_ev : (fun w => deriv (DirichletCharacter.LFunction χ) w) =ᶠ[𝓝 z]
      fun w => F1 w + deriv E w := by
    filter_upwards [hmem] with w hw
    have hwlt : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact deriv_eq_ball_x9v4m χ F0 F1 E hLeq hFder0 hEdiff hwlt
  have hEderivDiff : DifferentiableAt ℂ (deriv E) z :=
    (hEdiff.deriv Metric.isOpen_ball).differentiableAt hmem
  have hsum : HasDerivAt (fun w => F1 w + deriv E w) (F2 z + deriv (deriv E) z) z :=
    (hFder1 z hz2.le).add hEderivDiff.hasDerivAt
  rw [heq_ev.deriv_eq, hsum.deriv]

lemma F3_cauchy_bound_x9v4m {c : ℂ} (F2 F3 : ℂ → ℂ)
    (hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z)
    {C3 : ℝ} (hC3 : ∀ z, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ C3)
    {z : ℂ} (hz : ‖z - c‖ ≤ 1 / 100) :
    ‖deriv F3 z‖ ≤ C3 * (1000 / 89) := by
  have hF2diff : DifferentiableOn ℂ F2 (Metric.ball c (1 / 5)) := by
    intro w hw
    have hwle : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact (hFder2 w hwle.le).differentiableAt.differentiableWithinAt
  have hderF2diff : DifferentiableOn ℂ (deriv F2) (Metric.ball c (1 / 5)) :=
    hF2diff.deriv Metric.isOpen_ball
  have hF3_eq : ∀ w ∈ Metric.ball c (1 / 5), F3 w = deriv F2 w := by
    intro w hw
    have hwle : ‖w - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    exact (hFder2 w hwle.le).deriv.symm
  have hF3diff : DifferentiableOn ℂ F3 (Metric.ball c (1 / 5)) := by
    refine hderF2diff.congr ?_
    intro w hw
    exact hF3_eq w hw
  let R : ℝ := 89 / 1000
  have hRpos : 0 < R := by norm_num [R]
  have hsub : Metric.closedBall z R ⊆ Metric.ball c (1 / 10) := by
    intro w hw
    have hwz : ‖w - z‖ ≤ R := by
      have := Metric.mem_closedBall.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      have hdecomp : w - c = (w - z) + (z - c) := by ring
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    have hlt : ‖w - c‖ < 1 / 10 := by
      dsimp only [R] at hwz; linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
  have hF3diff_closed : DifferentiableOn ℂ F3 (Metric.closedBall z R) := by
    refine hF3diff.mono ?_
    intro w hw
    have hwlt : ‖w - c‖ < 1 / 10 := by
      have := hsub hw
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ < 1 / 5 := by linarith
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hwc
  have hF3diffCont : DiffContOnCl ℂ F3 (Metric.ball z R) := by
    refine DifferentiableOn.diffContOnCl ?_
    exact hF3diff_closed.mono Metric.closure_ball_subset_closedBall
  have hsphere : ∀ w ∈ Metric.sphere z R, ‖F3 w‖ ≤ C3 := by
    intro w hw
    apply hC3 w
    have hwz : ‖w - z‖ = R := by
      have := Metric.mem_sphere.mp hw
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      have hdecomp : w - c = (w - z) + (z - c) := by ring
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    have hle : ‖w - c‖ ≤ 1 / 10 := by dsimp only [R] at hwz; linarith
    exact hle
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := R) (C := C3) (f := F3) hRpos hF3diffCont hsphere
  have hRdiv : C3 / R = C3 * (1000 / 89) := by dsimp only [R]; field_simp <;> ring
  rwa [hRdiv] at hcauchy

lemma thirteen_chi_value_local_x9v4m (χ : DirichletCharacter ℂ 13)
    (z : ℂ) (k : ℕ) (hk : χ (2 : ZMod 13) = z ^ k) (hzord : z ^ 12 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
      | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | _ => 6
    χ ((a : ℕ) : ZMod 13) = z ^ ((k * e a) % 12) := by
  intro e
  have hp : (2 : ZMod 13) ^ (e a) = ((a : ℕ) : ZMod 13) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_x9v4m hzord]

theorem table_data_13_local_x9v4m :
  ∃ (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ),
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let t : ℚ := 88396 / 100000
    let s : ℚ × ℚ := (1 / 2, t)
    let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0
      | 2 => 1
      | 3 => 4
      | 4 => 2
      | 5 => 9
      | 6 => 5
      | 7 => 11
      | 8 => 3
      | 9 => 8
      | 10 => 10
      | 11 => 7
      | _ => 6
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => powBox rootBox ((k * e a) % 12)
    let M : ℕ → ℕ := fun a => 13*3 + a
    let inv : ℚ × ℚ := ginv (gsub s (1, 0))
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(13 : ℚ)
      let Bc : ℚ := (13 : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range 3).sum (fun n => gscale ((-(LC (13*n+a)))^j) (B (13*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 12).sum (fun a => gmul (chiBox k a) (Tpair j a))
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) - TC (B m)‖ ≤ 1 / 50000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → k ≠ 5 → (9/20 : ℝ) ≤ ‖TC (Pbox k 0)‖) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → ‖TC (Pbox k 1)‖ ≤ 2) ∧
    (5/6 : ℝ) ≤ ‖TC (Pbox 5 1)‖ ∧
    ‖TC (Pbox 5 2)‖ ≤ 1 ∧
    ‖TC (Pbox 5 3)‖ ≤ 2 := by
  let B : ℕ → ℚ × ℚ := fun n => match n with
      | 1 => ((1 : ℚ), (0 : ℚ))
      | 2 => ((144619197 : ℚ) / 250000000, (-8133001 : ℚ) / 20000000)
      | 3 => ((10182427 : ℚ) / 31250000, (-476616119 : ℚ) / 1000000000)
      | 4 => ((84635603 : ℚ) / 500000000, (-235237689 : ℚ) / 500000000)
      | 5 => ((16499557 : ℚ) / 250000000, (-110579183 : ℚ) / 250000000)
      | 6 => ((-2663213 : ℚ) / 500000000, (-12756669 : ℚ) / 31250000)
      | 7 => ((-878509 : ℚ) / 15625000, (-373759073 : ℚ) / 1000000000)
      | 8 => ((-93399397 : ℚ) / 1000000000, (-42624169 : ℚ) / 125000000)
      | 9 => ((-60496381 : ℚ) / 500000000, (-155299539 : ℚ) / 500000000)
      | 10 => ((-141689727 : ℚ) / 1000000000, (-8834633 : ℚ) / 31250000)
      | 11 => ((-39324913 : ℚ) / 250000000, (-64306809 : ℚ) / 250000000)
      | 12 => ((-10567579 : ℚ) / 62500000, (-116988037 : ℚ) / 500000000)
      | 13 => ((-11120857 : ℚ) / 62500000, (-212750133 : ℚ) / 1000000000)
      | 14 => ((-184513807 : ℚ) / 1000000000, (-38669459 : ℚ) / 200000000)
      | 15 => ((-189310637 : ℚ) / 1000000000, (-87789667 : ℚ) / 500000000)
      | 16 => ((-192694407 : ℚ) / 1000000000, (-79637967 : ℚ) / 500000000)
      | 17 => ((-38989881 : ℚ) / 200000000, (-18035649 : ℚ) / 125000000)
      | 18 => ((-1962967 : ℚ) / 10000000, (-8154543 : ℚ) / 62500000)
      | 19 => ((-98455049 : ℚ) / 500000000, (-117719821 : ℚ) / 1000000000)
      | 20 => ((-98463803 : ℚ) / 500000000, (-52961033 : ℚ) / 500000000)
      | 21 => ((-39291949 : ℚ) / 200000000, (-11873411 : ℚ) / 125000000)
      | 22 => ((-19559573 : ℚ) / 100000000, (-42417053 : ℚ) / 500000000)
      | 23 => ((-1518813 : ℚ) / 7812500, (-18847641 : ℚ) / 250000000)
      | 24 => ((-192956033 : ℚ) / 1000000000, (-16648213 : ℚ) / 250000000)
      | 25 => ((-95644199 : ℚ) / 500000000, (-29192131 : ℚ) / 500000000)
      | 26 => ((-37889087 : ℚ) / 200000000, (-50714283 : ℚ) / 1000000000)
      | 27 => ((-18746059 : ℚ) / 100000000, (-43537797 : ℚ) / 1000000000)
      | 28 => ((-185361707 : ℚ) / 1000000000, (-4601799 : ℚ) / 125000000)
      | 29 => ((-183172073 : ℚ) / 1000000000, (-30507809 : ℚ) / 1000000000)
      | 30 => ((-11306951 : ℚ) / 62500000, (-24585407 : ℚ) / 1000000000)
      | 31 => ((-178595543 : ℚ) / 1000000000, (-9508877 : ℚ) / 500000000)
      | 32 => ((-44059717 : ℚ) / 250000000, (-13778249 : ℚ) / 1000000000)
      | 33 => ((-86926427 : ℚ) / 500000000, (-4421389 : ℚ) / 500000000)
      | 34 => ((-42861837 : ℚ) / 250000000, (-837891 : ℚ) / 200000000)
      | 35 => ((-6761227 : ℚ) / 40000000, (201631 : ℚ) / 1000000000)
      | 36 => ((-41652467 : ℚ) / 250000000, (2174317 : ℚ) / 500000000)
      | 37 => ((-20523861 : ℚ) / 125000000, (8268141 : ℚ) / 1000000000)
      | 38 => ((-40444687 : ℚ) / 250000000, (5987657 : ℚ) / 500000000)
      | 39 => ((-19922213 : ℚ) / 125000000, (483877 : ℚ) / 31250000)
      | 40 => ((-3924783 : ℚ) / 25000000, (3761433 : ℚ) / 200000000)
      | 41 => ((-1207989 : ℚ) / 7812500, (1097817 : ℚ) / 50000000)
      | 42 => ((-152274039 : ℚ) / 1000000000, (6235607 : ℚ) / 250000000)
      | 43 => ((-74973873 : ℚ) / 500000000, (13887697 : ℚ) / 500000000)
      | 44 => ((-29529087 : ℚ) / 200000000, (3808057 : ℚ) / 125000000)
      | 45 => ((-145368527 : ℚ) / 1000000000, (6603629 : ℚ) / 200000000)
      | 46 => ((-5724727 : ℚ) / 40000000, (8861091 : ℚ) / 250000000)
      | 47 => ((-70447651 : ℚ) / 500000000, (37750437 : ℚ) / 1000000000)
      | 48 => ((-69350311 : ℚ) / 500000000, (9985793 : ℚ) / 250000000)
      | 49 => ((-136534691 : ℚ) / 1000000000, (42028899 : ℚ) / 1000000000)
      | 50 => ((-33599477 : ℚ) / 250000000, (22006753 : ℚ) / 500000000)
      | 51 => ((-132290553 : ℚ) / 1000000000, (45902489 : ℚ) / 1000000000)
      | 52 => ((-130212803 : ℚ) / 1000000000, (47700973 : ℚ) / 1000000000)
      | 53 => ((-128164717 : ℚ) / 1000000000, (24706869 : ℚ) / 500000000)
      | 54 => ((-126146289 : ℚ) / 1000000000, (51045269 : ℚ) / 1000000000)
      | 55 => ((-31039363 : ℚ) / 250000000, (26299873 : ℚ) / 500000000)
      | 56 => ((-122198063 : ℚ) / 1000000000, (27040547 : ℚ) / 500000000)
      | 57 => ((-120267933 : ℚ) / 1000000000, (5549299 : ℚ) / 100000000)
      | 58 => ((-23673367 : ℚ) / 200000000, (56838891 : ℚ) / 1000000000)
      | 59 => ((-23298901 : ℚ) / 200000000, (1453051 : ℚ) / 25000000)
      | 60 => ((-28662659 : ℚ) / 250000000, (59345487 : ℚ) / 1000000000)
      | 61 => ((-28208729 : ℚ) / 250000000, (30256049 : ℚ) / 500000000)
      | 62 => ((-55523493 : ℚ) / 500000000, (2464983 : ℚ) / 40000000)
      | 63 => ((-21857299 : ℚ) / 200000000, (12537093 : ℚ) / 200000000)
      | 64 => ((-107553059 : ℚ) / 1000000000, (63697163 : ℚ) / 1000000000)
      | _ => (0, 0)
  let LC : ℕ → ℚ := fun n => match n with
      | 1 => (0 : ℚ) / 1
      | 2 => (34657359 : ℚ) / 50000000
      | 3 => (1098612287 : ℚ) / 1000000000
      | 4 => (34657359 : ℚ) / 25000000
      | 5 => (160943791 : ℚ) / 100000000
      | 6 => (1791759467 : ℚ) / 1000000000
      | 7 => (1945910147 : ℚ) / 1000000000
      | 8 => (103972077 : ℚ) / 50000000
      | 9 => (87888983 : ℚ) / 40000000
      | 10 => (230258509 : ℚ) / 100000000
      | 11 => (239789527 : ℚ) / 100000000
      | 12 => (2484906647 : ℚ) / 1000000000
      | 13 => (512989871 : ℚ) / 200000000
      | 14 => (2639057327 : ℚ) / 1000000000
      | 15 => (1354025099 : ℚ) / 500000000
      | 16 => (34657359 : ℚ) / 12500000
      | 17 => (2833213341 : ℚ) / 1000000000
      | 18 => (578074351 : ℚ) / 200000000
      | 19 => (46006859 : ℚ) / 15625000
      | 20 => (299573227 : ℚ) / 100000000
      | 21 => (1522261217 : ℚ) / 500000000
      | 22 => (61820849 : ℚ) / 20000000
      | 23 => (3135494213 : ℚ) / 1000000000
      | 24 => (3178053827 : ℚ) / 1000000000
      | 25 => (1609437911 : ℚ) / 500000000
      | 26 => (651619307 : ℚ) / 200000000
      | 27 => (3295836863 : ℚ) / 1000000000
      | 28 => (3332204507 : ℚ) / 1000000000
      | 29 => (3367295827 : ℚ) / 1000000000
      | 30 => (1700598689 : ℚ) / 500000000
      | 31 => (3433987201 : ℚ) / 1000000000
      | 32 => (34657359 : ℚ) / 10000000
      | 33 => (1748253779 : ℚ) / 500000000
      | 34 => (3526360521 : ℚ) / 1000000000
      | 35 => (1777674029 : ℚ) / 500000000
      | 36 => (716703787 : ℚ) / 200000000
      | 37 => (3610917909 : ℚ) / 1000000000
      | 38 => (909396539 : ℚ) / 250000000
      | 39 => (1831780821 : ℚ) / 500000000
      | 40 => (73777589 : ℚ) / 20000000
      | 41 => (3713572063 : ℚ) / 1000000000
      | 42 => (1868834807 : ℚ) / 500000000
      | 43 => (235075007 : ℚ) / 62500000
      | 44 => (378418963 : ℚ) / 100000000
      | 45 => (1903331243 : ℚ) / 500000000
      | 46 => (3828641393 : ℚ) / 1000000000
      | 47 => (1925073799 : ℚ) / 500000000
      | 48 => (3871201007 : ℚ) / 1000000000
      | 49 => (1945910147 : ℚ) / 500000000
      | 50 => (1956011501 : ℚ) / 500000000
      | 51 => (3931825629 : ℚ) / 1000000000
      | 52 => (790248743 : ℚ) / 200000000
      | 53 => (397029191 : ℚ) / 100000000
      | 54 => (3988984043 : ℚ) / 1000000000
      | 55 => (4007333181 : ℚ) / 1000000000
      | 56 => (4025351687 : ℚ) / 1000000000
      | 57 => (15793169 : ℚ) / 3906250
      | 58 => (4060443007 : ℚ) / 1000000000
      | 59 => (25484609 : ℚ) / 6250000
      | 60 => (2047172279 : ℚ) / 500000000
      | 61 => (205543693 : ℚ) / 50000000
      | 62 => (4127134381 : ℚ) / 1000000000
      | 63 => (4143134723 : ℚ) / 1000000000
      | 64 => (103972077 : ℚ) / 25000000
      | _ => 0
  refine ⟨B, LC, ?_⟩
  intro TC gadd gsub gmul gscale gpow ginv t s rootBox powBox e chiBox M inv Rc Tpair Pbox
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [TC, B]
    · have hm2 : 2 ≤ m := by omega
      have h := base_chain_approx32_z4q7 m hm2 hm64 (1/2) (88396/100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B m)
        (by interval_cases m <;> decide +kernel)
      simpa [TC, t] using h
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [LC]
    · have hm2 : 2 ≤ m := by omega
      have h := log_series_error_z4q7 (n := m) (by omega) (by omega)
      have heq : (let b := Nat.clog 2 m
        let x : ℚ := 1 - (m : ℚ) / 2^b
        let u : ℚ := b * (69314718 / 100000000 : ℚ) -
          ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
        let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
        l) = LC m := by
        interval_cases m <;> decide +kernel
      dsimp only at h
      dsimp only at heq
      rw [heq] at h
      linarith
  · intro m hm1 hm64
    exact log_le_six_nat_x9v4m hm1 hm64
  · intro k hk1 hk11 hk5
    have h := norm_ge_of_rat_sq_x9v4m (Pbox k 0) (L := (9 / 20 : ℚ)) (by norm_num)
      (by interval_cases k <;> first | (exfalso; exact hk5 rfl) | decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · intro k hk1 hk11
    have h := norm_le_of_rat_sq_x9v4m (Pbox k 1) (U := (2 : ℚ)) (by norm_num)
      (by interval_cases k <;> decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_ge_of_rat_sq_x9v4m (Pbox 5 1) (L := (5 / 6 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_x9v4m (Pbox 5 2) (U := (1 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_x9v4m (Pbox 5 3) (U := (2 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h

lemma leaf_aux_inj_x9v4m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (c : ℂ)
    (kspec k : ℕ) (F0 F1 F2 F3 E : ℂ → ℂ)
    (hχne1 : χ ≠ 1)
    (hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + E z)
    (hEdiff : DifferentiableOn ℂ E (Metric.ball c (1 / 5)))
    (hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z)
    (hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z)
    (hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z)
    (hF0low : k ≠ kspec → 43 / 100 ≤ ‖F0 c‖)
    (hF1up : ‖F1 c‖ ≤ 411 / 200)
    (hF1low : k = kspec → 233 / 300 ≤ ‖F1 c‖)
    (hF2up : k = kspec → ‖F2 c‖ ≤ 3 / 2)
    (hF3up : k = kspec → ‖F3 c‖ ≤ 7)
    (hEcenter : ‖deriv E c‖ ≤ 53 / 100)
    (hEdisk : ∀ z, ‖z - c‖ ≤ 1 / 5 → ‖deriv E z‖ ≤ 2)
    (hEvalue : ‖E c‖ ≤ 1 / 8)
    {C2 C3 : ℝ}
    (hC2 : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖F2 z‖ ≤ C2)
    (hC3 : ∀ z, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ C3)
    (hC2cap : C2 ≤ 2500) (hC3cap : C3 ≤ 10000) :
    (k ≠ kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 → DirichletCharacter.LFunction χ ρ ≠ 0) ∧
    (k = kspec → ∀ ρ₁ ρ₂, ‖ρ₁ - c‖ < 1 / 100 → ‖ρ₂ - c‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ₁ = 0 → DirichletCharacter.LFunction χ ρ₂ = 0 →
      ρ₁ = ρ₂) := by
  have hLdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχne1
  have hderivL_c : deriv (DirichletCharacter.LFunction χ) c = F1 c + deriv E c :=
    deriv_eq_ball_x9v4m χ F0 F1 E hLeq hFder0 hEdiff (by rw [sub_self, norm_zero]; norm_num)
  have hnc_mem : c ∈ Metric.closedBall c (1 / 100) := Metric.mem_closedBall_self (by norm_num)
  -- mean value estimate for F1 on closedBall radius 1/100
  have hF1_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖F1 z - F1 c‖ ≤ C2 * ‖z - c‖ := by
    intro z hz
    have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hdiff1 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F1 w := by
      intro w hw
      have hwle : ‖w - c‖ ≤ 1 / 5 := by
        have := Metric.mem_closedBall.mp hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by simpa [dist_eq_norm, norm_sub_rev] using this
        linarith
      exact (hFder1 w hwle).differentiableAt
    have hder1 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F1 w‖ ≤ C2 := by
      intro w hw
      have hwn : ‖w - c‖ ≤ 1 / 100 := by
        have := Metric.mem_closedBall.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
      rw [(hFder1 w hwle).deriv]
      exact hC2 w hwn
    exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
      hdiff1 hder1 hnc_mem hzmem
  -- nonspecial branch
  have hnon : k ≠ kspec → ∀ ρ, ‖ρ - c‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ ≠ 0 := by
    intro hkne ρ hρ
    have hL0low : 61 / 200 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
      have hLeq_c : DirichletCharacter.LFunction χ c = F0 c + E c := hLeq c (by rw [sub_self, norm_zero]; norm_num)
      have hF0 := hF0low hkne
      have htri : ‖F0 c + E c‖ ≥ ‖F0 c‖ - ‖E c‖ := by
        have hsplit : F0 c = (F0 c + E c) - E c := by ring
        have h1 : ‖F0 c‖ ≤ ‖F0 c + E c‖ + ‖E c‖ := by
          calc ‖F0 c‖ = ‖(F0 c + E c) - E c‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F0 c + E c‖ + ‖E c‖ := norm_sub_le _ _
        linarith
      rw [hLeq_c]
      linarith [hF0, hEvalue, htri]
    have hD : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤
        411 / 200 + C2 / 100 + 2 := by
      intro z hz
      have hlt : ‖z - c‖ < 1 / 5 := by linarith
      rw [deriv_eq_ball_x9v4m χ F0 F1 E hLeq hFder0 hEdiff hlt]
      have hF1z : ‖F1 z‖ ≤ 411 / 200 + C2 / 100 := by
        have htz := hF1_taylor z hz
        have hle : C2 * ‖z - c‖ ≤ C2 / 100 := by
          have hC2nn : 0 ≤ C2 := by
            have := hC2 c (by rw [sub_self, norm_zero]; norm_num); exact le_trans (norm_nonneg _) this
          nlinarith
        have htri : ‖F1 z‖ ≤ ‖F1 c‖ + ‖F1 z - F1 c‖ := by
          have hsplit : F1 z = F1 c + (F1 z - F1 c) := by ring
          calc ‖F1 z‖ = ‖F1 c + (F1 z - F1 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F1 c‖ + ‖F1 z - F1 c‖ := norm_add_le _ _
        linarith
      have hEz : ‖deriv E z‖ ≤ 2 := hEdisk z (by linarith)
      exact (norm_add_le _ _).trans (by linarith)
    have hLD : (1 / 100 : ℝ) * (411 / 200 + C2 / 100 + 2) < 61 / 200 := by
      nlinarith [hC2cap]
    have hLDc : (1 / 100 : ℝ) * (411 / 200 + C2 / 100 + 2) <
        ‖DirichletCharacter.LFunction χ c‖ := by linarith
    exact zero_free_on_ball_x9v4m (f := DirichletCharacter.LFunction χ) (c := c)
      (r := 1 / 100) (L := 0) (D := 411 / 200 + C2 / 100 + 2)
      (by norm_num) (fun z hz => hLdiff.differentiableAt) hD hLDc ρ hρ
  -- special branch
  have hspec : k = kspec → ∀ ρ₁ ρ₂, ‖ρ₁ - c‖ < 1 / 100 → ‖ρ₂ - c‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ₁ = 0 → DirichletCharacter.LFunction χ ρ₂ = 0 →
      ρ₁ = ρ₂ := by
    intro hkeq ρ₁ ρ₂ hρ₁ hρ₂ hL₁ hL₂
    have hF2diff : DifferentiableOn ℂ F2 (Metric.ball c (1 / 5)) := by
      intro w hw
      have hwle : ‖w - c‖ < 1 / 5 := by
        have := Metric.mem_ball.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      exact (hFder2 w hwle.le).differentiableAt.differentiableWithinAt
    have hderF2diff : DifferentiableOn ℂ (deriv F2) (Metric.ball c (1 / 5)) :=
      hF2diff.deriv Metric.isOpen_ball
    have hF3diff : DifferentiableOn ℂ F3 (Metric.ball c (1 / 5)) := by
      refine hderF2diff.congr ?_
      intro w hw
      have hwle : ‖w - c‖ < 1 / 5 := by
        have := Metric.mem_ball.mp hw
        simpa [dist_eq_norm, norm_sub_rev] using this
      exact (hFder2 w hwle.le).deriv.symm
    -- bound F4 = deriv F3 on closedBall radius 1/100
    have hF4bound : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv F3 z‖ ≤ C3 * (1000 / 89) :=
      fun z hz => F3_cauchy_bound_x9v4m F2 F3 hFder2 hC3 hz
    -- mean value bound for F3 on closedBall radius 1/100
    have hF3_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F3 z - F3 c‖ ≤ (C3 * (1000 / 89)) * ‖z - c‖ := by
      intro z hz
      have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdiff3 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F3 w := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwball : w ∈ Metric.ball c (1 / 5) := by
          have : ‖w - c‖ < 1 / 5 := by linarith
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
        exact hF3diff.differentiableAt (Metric.isOpen_ball.mem_nhds hwball)
      have hder3 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F3 w‖ ≤ C3 * (1000 / 89) := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        exact hF4bound w hwn
      exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
        hdiff3 hder3 hnc_mem hzmem
    have hF3ball : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F3 z‖ ≤ 7 + C3 * (10 / 89) := by
      intro z hz
      have h1 := hF3_taylor z hz
      have hF3c : ‖F3 c‖ ≤ 7 := hF3up hkeq
      have hle : (C3 * (1000 / 89)) * ‖z - c‖ ≤ (C3 * (1000 / 89)) * (1 / 100) := by
        have hnn : 0 ≤ C3 * (1000 / 89) := by
          have hc0 : 0 ≤ C3 := by
            have := hC3 c (by rw [sub_self, norm_zero]; norm_num)
            exact le_trans (norm_nonneg _) this
          exact mul_nonneg hc0 (by norm_num)
        exact mul_le_mul_of_nonneg_left hz hnn
      have htri : ‖F3 z‖ ≤ ‖F3 c‖ + ‖F3 z - F3 c‖ := by
        have hsplit : F3 z = F3 c + (F3 z - F3 c) := by ring
        calc ‖F3 z‖ = ‖F3 c + (F3 z - F3 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
          _ ≤ ‖F3 c‖ + ‖F3 z - F3 c‖ := norm_add_le _ _
      have hconst : (C3 * (1000 / 89)) * (1 / 100) = C3 * (10 / 89) := by ring
      linarith
    -- mean value bound for F2
    have hF2_taylor : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖F2 z - F2 c‖ ≤ (7 + C3 * (10 / 89)) * ‖z - c‖ := by
      intro z hz
      have hzmem : z ∈ Metric.closedBall c (1 / 100) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdiff2 : ∀ w ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ F2 w := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
        exact (hFder2 w hwle).differentiableAt
      have hder2 : ∀ w ∈ Metric.closedBall c (1 / 100), ‖deriv F2 w‖ ≤ 7 + C3 * (10 / 89) := by
        intro w hw
        have hwn : ‖w - c‖ ≤ 1 / 100 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwle : ‖w - c‖ ≤ 1 / 5 := by linarith
        rw [(hFder2 w hwle).deriv]
        exact hF3ball w hwn
      exact (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
        hdiff2 hder2 hnc_mem hzmem
    -- Cauchy bound on deriv (deriv E)
    have hE2bound : ∀ z, ‖z - c‖ ≤ 1 / 100 → ‖deriv (deriv E) z‖ ≤ 2000 / 189 := by
      intro z hz
      let R2 : ℝ := 189 / 1000
      have hR2pos : 0 < R2 := by norm_num [R2]
      have hEdiff2 : DifferentiableOn ℂ (deriv E) (Metric.ball c (1 / 5)) :=
        hEdiff.deriv Metric.isOpen_ball
      have hsub2 : Metric.closedBall z R2 ⊆ Metric.ball c (1 / 5) := by
        intro w hw
        have hwz : ‖w - z‖ ≤ R2 := by
          have := Metric.mem_closedBall.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
          have hdecomp : w - c = (w - z) + (z - c) := by ring
          calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
            _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        have hlt : ‖w - c‖ < 1 / 5 := by dsimp only [R2] at hwz; linarith
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
      have hclosed : DifferentiableOn ℂ (deriv E) (Metric.closedBall z R2) :=
        hEdiff2.mono hsub2
      have hdiffCont : DiffContOnCl ℂ (deriv E) (Metric.ball z R2) := by
        refine DifferentiableOn.diffContOnCl ?_
        exact hclosed.mono Metric.closure_ball_subset_closedBall
      have hsphere : ∀ w ∈ Metric.sphere z R2, ‖deriv E w‖ ≤ 2 := by
        intro w hw
        apply hEdisk
        have hwz : ‖w - z‖ = R2 := by
          have := Metric.mem_sphere.mp hw
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
          have hdecomp : w - c = (w - z) + (z - c) := by ring
          calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [hdecomp]
            _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        have hle : ‖w - c‖ ≤ 1 / 5 := by dsimp only [R2] at hwz; linarith
        exact hle
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (c := z) (R := R2) (C := 2) (f := deriv E) hR2pos hdiffCont hsphere
      have hRdiv : (2) / R2 = 2000 / 189 := by dsimp only [R2]; field_simp <;> ring
      rwa [hRdiv] at hcauchy
    -- derivative bound on closedBall
    have hD : ∀ z, ‖z - c‖ ≤ 1 / 100 →
        ‖deriv (deriv (DirichletCharacter.LFunction χ)) z‖ ≤
          3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189 := by
      intro z hz
      rw [deriv2_eq_ball_x9v4m χ F0 F1 F2 E hLeq hFder0 hFder1 hEdiff hz]
      have hF2z : ‖F2 z‖ ≤ 3 / 2 + (7 + C3 * (10 / 89)) / 100 := by
        have htz := hF2_taylor z hz
        have hle : (7 + C3 * (10 / 89)) * ‖z - c‖ ≤ (7 + C3 * (10 / 89)) / 100 := by
          have hnn : 0 ≤ 7 + C3 * (10 / 89) := by
            have hc0 : 0 ≤ C3 := by
              have := hC3 c (by rw [sub_self, norm_zero]; norm_num)
              exact le_trans (norm_nonneg _) this
            exact add_nonneg (by norm_num) (mul_nonneg hc0 (by norm_num))
          nlinarith
        have htri : ‖F2 z‖ ≤ ‖F2 c‖ + ‖F2 z - F2 c‖ := by
          have hsplit : F2 z = F2 c + (F2 z - F2 c) := by ring
          calc ‖F2 z‖ = ‖F2 c + (F2 z - F2 c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F2 c‖ + ‖F2 z - F2 c‖ := norm_add_le _ _
        have hF2c := hF2up hkeq
        linarith
      have hE2 := hE2bound z hz
      exact (norm_add_le _ _).trans (by linarith)
    -- lower bound for deriv L at c
    have hLlow : 37 / 150 ≤ ‖deriv (DirichletCharacter.LFunction χ) c‖ := by
      have hLeq_c : DirichletCharacter.LFunction χ c = F0 c + E c := hLeq c (by rw [sub_self, norm_zero]; norm_num)
      have htri : ‖F1 c + deriv E c‖ ≥ ‖F1 c‖ - ‖deriv E c‖ := by
        have hsplit : F1 c = (F1 c + deriv E c) - deriv E c := by ring
        have h1 : ‖F1 c‖ ≤ ‖F1 c + deriv E c‖ + ‖deriv E c‖ := by
          calc ‖F1 c‖ = ‖(F1 c + deriv E c) - deriv E c‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
            _ ≤ ‖F1 c + deriv E c‖ + ‖deriv E c‖ := norm_sub_le _ _
        linarith
      rw [hderivL_c]
      have hF1c := hF1low hkeq
      linarith [hF1c, hEcenter, htri]
    have hLD : (1 / 100 : ℝ) * (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) <
        37 / 150 := by
      nlinarith [hC3cap]
    have hDnn : 0 ≤ (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189 : ℝ) := by
      have hc0 : 0 ≤ C3 := by
        have := hC3 c (by rw [sub_self, norm_zero]; norm_num)
        exact le_trans (norm_nonneg _) this
      nlinarith
    have hosc : ∀ s, ‖s - c‖ < 1 / 100 →
        ‖deriv (DirichletCharacter.LFunction χ) s -
          deriv (DirichletCharacter.LFunction χ) c‖ ≤
          (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * (1 / 100) := by
      intro s hs
      have hmemc : c ∈ Metric.closedBall c (1 / 100) :=
        Metric.mem_closedBall_self (by norm_num)
      have hmems : s ∈ Metric.closedBall c (1 / 100) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hs.le
      have key := (convex_closedBall c (1 / 100)).norm_image_sub_le_of_norm_deriv_le
        (f := deriv (DirichletCharacter.LFunction χ))
        (fun z _ => hLdiff.deriv.differentiableAt)
        (fun z hz => by
          have hzle : ‖z - c‖ ≤ 1 / 100 := by
            have := Metric.mem_closedBall.mp hz
            simpa [dist_eq_norm, norm_sub_rev] using this
          exact hD z hzle)
        hmemc hmems
      calc ‖deriv (DirichletCharacter.LFunction χ) s -
            deriv (DirichletCharacter.LFunction χ) c‖
          ≤ (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * ‖s - c‖ := key
        _ ≤ (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * (1 / 100) :=
            mul_le_mul_of_nonneg_left hs.le hDnn
    have hM : (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * (1 / 100) <
        ‖deriv (DirichletCharacter.LFunction χ) c‖ := by
      have hLD' : (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * (1 / 100) <
          37 / 150 := by
        linarith [hLD]
      linarith [hLlow, hLD']
    exact eq_of_zero_of_deriv_close_x9v4m
      (DirichletCharacter.LFunction χ) c (r := 1 / 100)
      (M := (3 / 2 + (7 + C3 * (10 / 89)) / 100 + 2000 / 189) * (1 / 100))
      (fun s _ => hLdiff.differentiableAt)
      hosc hM ρ₁ ρ₂ hρ₁ hρ₂ hL₁ hL₂
  exact ⟨hnon, hspec⟩

set_option maxHeartbeats 4000000 in
theorem thirteen_zero_unique_core_x9v4m (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∀ ρ₁ ρ₂,
      ‖ρ₁ - (((1 / 2 : ℝ) : ℂ) + ((88396/100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 →
      ‖ρ₂ - (((1 / 2 : ℝ) : ℂ) + ((88396/100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 →
      DirichletCharacter.LFunction χ ρ₁ = 0 →
      DirichletCharacter.LFunction χ ρ₂ = 0 → ρ₁ = ρ₂ := by
  intro ρ₁ ρ₂ hρ₁ hρ₂ hL₁ hL₂
  let t : ℚ := (88396/100000 : ℚ)
  let e : ℕ → ℕ := fun a => match a with
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | 4 => 2
    | 5 => 9
    | 6 => 5
    | 7 => 11
    | 8 => 3
    | 9 => 8
    | 10 => 10
    | 11 => 7
    | _ => 6
  let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
  let zroot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  let kspec : ℕ := 5
  let c : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I
  have hcdef : c = ((1 / 2 : ℝ) : ℂ) + ((88396/100000 : ℚ) : ℂ) * Complex.I := by
    simp [c, t]
  obtain ⟨k, hk1, hk11, hχgen⟩ := thirteen_primitive_gen_exp_x9v4m χ hχ
  have hzord : zroot ^ 12 = 1 := by
    dsimp only [zroot]
    rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / (12 : ℂ)) 12]
    have harg : ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (12 : ℂ)) = 2 * Real.pi * Complex.I := by
      have hMM : ((12 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp <;> ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hχval : ∀ a ∈ Finset.Icc 1 (13 - 1),
      χ ((a : ℕ) : ZMod 13) = zroot ^ ((k * e a) % 12) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haQ : a ≤ 13 - 1 := (Finset.mem_Icc.mp ha).2
    have hup : a ≤ 12 := by omega
    have hv := thirteen_chi_value_local_x9v4m χ zroot k hχgen hzord a ha1 hup
    simpa only [e] using hv
  have hchiq : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [ZMod.natCast_self]
    exact χ.map_zero' (by norm_num)
  have hboxnorm : ‖(((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 + 1 / 100000 := by
    have h := norm_le_of_rat_sq_x9v4m rootBox (U := (100001 / 100000 : ℚ))
      (by norm_num) (by dsimp only [rootBox]; norm_num)
    norm_num at h ⊢
    exact h
  have hznorm : ‖zroot‖ = 1 := by
    dsimp only [zroot]
    have harg : (2 * Real.pi * Complex.I / (12:ℂ)) =
        (((2 * Real.pi / 12 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hroot_err_raw := root12_error_x9v4m
  have hroot_err : ‖zroot - (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I))‖ ≤ 1 / 10000000 := by
    have hrat : (((rootBox.1 : ℂ) + (rootBox.2 : ℂ) * Complex.I)) =
        ((((173205080 : ℚ) / (200000000 : ℚ) : ℚ) : ℂ) + (((1 : ℚ) / (2 : ℚ) : ℚ) : ℂ) * Complex.I) := by
      dsimp only [rootBox]
      apply Complex.ext <;> simp <;> norm_num
    rw [hrat]; simpa only [zroot] using hroot_err_raw
  obtain ⟨B, LC, hdata⟩ := table_data_13_local_x9v4m
  dsimp only at hdata
  rcases hdata with ⟨hB, hlog, hlogabs, hP0raw, hP1upr, hP1lowr, hP2r, hP3r⟩
  let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
  let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
  let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
  let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
  let gscale := fun (c0 : ℚ) (z : ℚ × ℚ) => (c0*z.1, c0*z.2)
  let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
  let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
  let sQ : ℚ × ℚ := (1 / 2, t)
  let invQ := ginv (gsub sQ (1, 0))
  let Mfun : ℕ → ℕ := fun a => 13*3 + a
  let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
    let A : ℚ := (Mfun a : ℚ)/(13 : ℚ)
    let Bc : ℚ := (13 : ℚ)/(12 * (Mfun a : ℚ))
    match r with
    | 0 => gadd (gadd (gscale A invQ) ((1/2, 0) : ℚ×ℚ)) (gscale Bc sQ)
    | 1 => gadd (gscale (-A) (gmul invQ invQ)) ((Bc, 0) : ℚ×ℚ)
    | 2 => gscale (2*A) (gpow invQ 3)
    | _ => gscale (-6*A) (gpow invQ 4)
  let chiBox : ℕ → ℕ → ℚ × ℚ := fun k0 a => gpow rootBox ((k0 * e a) % 12)
  let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
    gadd ((Finset.range 3).sum (fun n => gscale ((-(LC (13*n+a)))^j) (B (13*n+a))))
      (gmul (B (Mfun a)) ((Finset.range (j+1)).sum
        (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (Mfun a)))^(j-r))) (Rc a r))))
  let Pbox : ℕ → ℕ → ℚ × ℚ := fun k0 j =>
    (Finset.Icc 1 (13 - 1)).sum (fun a => gmul (chiBox k0 a) (Tpair j a))
  let cQ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let P : ℕ → ℕ → ℂ := fun m j => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-cQ)
  have hcQeqc : cQ = c := by simp [cQ, c]
  have hP0 : ∀ k0, 1 ≤ k0 → k0 ≤ 11 → k0 ≠ 5 →
      (9 / 20 : ℝ) ≤ ‖TC (Pbox k0 0)‖ := by
    intro k0 h1 h2 h3
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP0raw k0 h1 h2 h3
  have hP1up : ‖TC (Pbox k 1)‖ ≤ 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1upr k hk1 hk11
  have hP1low : k = 5 → (5 / 6 : ℝ) ≤ ‖TC (Pbox k 1)‖ := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP1lowr
  have hP2 : k = 5 → ‖TC (Pbox k 2)‖ ≤ 1 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP2r
  have hP3 : k = 5 → ‖TC (Pbox k 3)‖ ≤ 2 := by
    intro hk; rw [hk]
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, rootBox, e, t] using hP3r
  have hc1_ne : c - 1 ≠ 0 := by
    intro hzero; have hre := congrArg Complex.re hzero; simp [c] at hre <;> norm_num at hre
  have hcenter_ge : (3 / 5 : ℝ) ≤ ‖c - 1‖ := by
    have h := norm_ge_of_rat_sq_x9v4m (((-1 / 2 : ℚ), t) : ℚ × ℚ) (L := (3 / 5))
      (by norm_num) (by norm_num [t])
    have hc1 : (((-1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) = c - 1 := by
      simp only [c]; push_cast; ring
    rw [← hc1]
    norm_num at h ⊢
    exact h
  have hpc : ‖c * (c + 1) / 2‖ ≤ (9 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_x9v4m (((3 / 8 - t^2 / 2 : ℚ), t) : ℚ × ℚ) (U := (9/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c * (c + 1) / 2 =
        (((3 / 8 - t^2 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      have hcval : c = (((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
        simp only [c]; push_cast; ring
      have hval : ((3 / 8 - t^2 / 2 : ℚ) : ℂ) =
          (((3 / 8 - (t : ℝ) ^ 2 / 2 : ℝ)) : ℂ) := by push_cast; ring
      have htval : ((t : ℚ) : ℂ) = ((t : ℝ) : ℂ) := by push_cast; ring
      rw [hcval, hval, htval]
      apply Complex.ext <;> simp [pow_two] <;> ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hdpc : ‖c + 1 / 2‖ ≤ (27 / 20 : ℝ) := by
    have h := norm_le_of_rat_sq_x9v4m (((1 : ℚ), t) : ℚ × ℚ) (U := (135/100 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c + 1 / 2 = (((1 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hcnorm : ‖c‖ ≤ (11 / 10 : ℝ) := by
    have h := norm_le_of_rat_sq_x9v4m (((1 / 2 : ℚ), t) : ℚ × ℚ) (U := (11/10 : ℚ))
      (by norm_num) (by norm_num [t])
    have heq : c = (((1 / 2 : ℚ) : ℂ) + ((t : ℚ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    norm_num at h ⊢
    exact h
  have hqpow_c : (13 : ℝ) ^ (-((1 / 2 : ℝ))) ≤ (1 / 3 : ℝ) := by
    exact rpow_neg_le_third_x9v4m (by left; rfl) (by norm_num)
  have hqpow_half : ∀ σ : ℝ, 3 / 10 ≤ σ → (13 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro σ hσ; exact rpow_neg_le_half_x9v4m (by left; rfl) (by linarith)
  have hlogq_le : Real.log 13 ≤ 29 / 10 := by
    exact q_log_le_29_tenths_x9v4m (by left; rfl)
  have hz_center_re : c.re = 1 / 2 := by simp [c]
  have hc_pos : 0 < c.re := by rw [hz_center_re]; norm_num
  have hz1_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    have : ‖(1 : ℂ) - c‖ ≤ 1 / 5 := hz
    rw [norm_sub_rev] at this
    linarith [hcenter_ge]
  have hzre_of : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 5 → 0 < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hzre_2_5 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → (2 / 5 : ℝ) ≤ z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
    rw [hre] at h1
    have := (abs_le.mp h1).1
    linarith
  have hS0 : (∑ a ∈ Finset.Icc 1 (13 - 1),
      ((3 : ℝ) + ((a : ℕ) : ℝ) / (13 : ℝ)) ^ (-(3 / 2 : ℝ))) ≤ ((1854/1000 : ℝ)) := by
    simpa using sum_S13_x9v4m
  have hS13 : (∑ a ∈ Finset.Icc 1 (13 - 1),
      ((3 : ℝ) + ((a : ℕ) : ℝ) / (13 : ℝ)) ^ (-(13 / 10 : ℝ))) ≤ ((2376/1000 : ℝ)) := by
    simpa using sum_S13_13_x9v4m
  -- derivative functions
  let Ta0 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (((13*n+a:ℕ):ℂ))^(-z)) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ)))))
  let Ta1 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ)) * (((13*n+a:ℕ):ℂ))^(-z)) +
      (-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))
  let Ta2 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ))^2 * (((13*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^2 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      2 * ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (2 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^3)⁻¹)
  let Ta3 : ℕ → ℂ → ℂ := fun a z =>
    (Finset.range 3).sum (fun n => (-(Real.log (((13*n+a : ℕ)) : ℝ) : ℂ))^3 * (((13*n+a:ℕ):ℂ))^(-z)) +
      ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^3 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
          (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))) +
      3 * (((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ))^2 * (((13*3+a:ℕ):ℂ))^(-z)) *
        (-((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
          (13:ℂ) / (12 * ((((13*3+a:ℕ):ℂ)))))) +
      3 * ((-(Real.log (((13*3+a : ℕ)) : ℝ) : ℂ) * (((13*3+a:ℕ):ℂ))^(-z)) *
        (2 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^3)⁻¹)) +
      (((13*3+a:ℕ):ℂ))^(-z) *
        (-6 * ((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)^4)⁻¹)
  let β : ℕ → ℝ := fun a => (a : ℝ) / 13
  let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (3:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
      ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
  let Efun : ℂ → ℂ := fun z => (13:ℂ)^(-z) *
    (Finset.Icc 1 13).sum (fun a => χ ((a : ℕ) : ZMod 13) *
      (-(z * (z + 1) / 2) * J a z))
  let F0 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta0 a z)
  let F1 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta1 a z)
  let F2 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta2 a z)
  let F3 : ℂ → ℂ := fun z => (Finset.Icc 1 13).sum (fun a =>
    χ ((a : ℕ) : ZMod 13) * Ta3 a z)
  -- Rc norms and finite approximation
  have hRc_norm : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖TC (Rc a 0)‖ ≤ 10 ∧ ‖TC (Rc a 1)‖ ≤ 17 ∧
      ‖TC (Rc a 2)‖ ≤ 64 ∧ ‖TC (Rc a 3)‖ ≤ 400 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hMlo : 35 ≤ 13*3+a := by omega
    have hMhi : 13*3+a ≤ 4*13 := by omega
    have hr := Rc_norm_bounds_x9v4m 13 3 a (by norm_num) t (by norm_num) (by norm_num)
      hMlo hMhi (by norm_num [t])
    dsimp only at hr
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, t] using hr
  have hfin_raw := finite_approx_bounds_x9v4m 13 3 12 (by norm_num) (by norm_num) (by norm_num)
    (by left; rfl) (by norm_num) t B LC e rootBox zroot k χ hchiq hχval
    hznorm hroot_err hboxnorm hB hlog hlogabs (by norm_num) hRc_norm
  dsimp only at hfin_raw
  have hfin0 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
      TC (Pbox k 0)‖ ≤ 1 / 50 := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t] using hfin_raw.1
  have hfin1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ ≤ 11 / 200 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.1
  have hfin2 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) -
      TC (Pbox k 2)‖ ≤ 1 / 2 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.1
  have hfin3 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)‖ ≤ 5 := by
    simpa only [TC, gadd, gsub, gmul, gscale, gpow, ginv, chiBox, Tpair, Pbox, sQ, invQ, Mfun, Rc, cQ, P, rootBox, e, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul] using hfin_raw.2.2.2
  -- Rc equalities at center
  have hRc0 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 0) =
      (((13*3+a:ℕ):ℂ) / (13:ℂ)) * (c - 1)⁻¹ + 1 / 2 +
        (13:ℂ) * c / (12 * (((13*3+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_x9v4m 13 3 a 0 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c, div_mul_eq_mul_div] using hs
  have hRc1 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 1) =
      -(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^2)⁻¹ +
        (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ))) := by
    intro a ha
    have hs := Rc_spec_x9v4m 13 3 a 1 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc2 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 2) =
      2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^3)⁻¹ := by
    intro a ha
    have hs := Rc_spec_x9v4m 13 3 a 2 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hRc3 : ∀ a ∈ Finset.Icc 1 13, TC (Rc a 3) =
      -6 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((c - 1)^4)⁻¹ := by
    intro a ha
    have hs := Rc_spec_x9v4m 13 3 a 3 (by norm_num) t (by simpa [c] using hc1_ne) (by norm_num)
    dsimp only at hs
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, sQ, invQ, Mfun, Rc, c] using hs
  have hF0c : F0 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) := by
    dsimp only [F0]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta0, P, Mfun]
    rw [hRc0 a ha]
    simp only [hcQeqc, pow_zero, one_mul]
  have hF1c : F1 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
        P (Mfun a) 0 * TC (Rc a 1))) := by
    dsimp only [F1]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta1, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha]
    simp only [hcQeqc, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]
  have hF2c : F2 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
        2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) := by
    dsimp only [F2]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta2, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF3c : F3 c = (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
      ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
        3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
        P (Mfun a) 0 * TC (Rc a 3))) := by
    dsimp only [F3]
    refine Finset.sum_congr rfl ?_
    intro a ha
    dsimp only [Ta3, P, Mfun]
    rw [hRc0 a ha, hRc1 a ha, hRc2 a ha, hRc3 a ha]
    simp only [hcQeqc, pow_zero, pow_one, mul_one, one_mul]
  have hF0low : k ≠ 5 → (43 / 100 : ℝ) ≤ ‖F0 c‖ := by
    intro hkne
    rw [hF0c]
    have hp := hP0 k hk1 hk11 hkne
    have htri : ‖TC (Pbox k 0)‖ ≤
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0)))‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          TC (Pbox k 0)‖ := by
      have hsplit : TC (Pbox k 0) =
          (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
          ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 0) + P (Mfun a) 0 * TC (Rc a 0))) -
            TC (Pbox k 0)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    linarith
  have hF1up : ‖F1 c‖ ≤ 411 / 200 := by
    rw [hF1c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
          P (Mfun a) 0 * TC (Rc a 1)))‖ ≤
        ‖TC (Pbox k 1)‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) =
          TC (Pbox k 1) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_add_le _ _
    have hp := hP1up
    have hf := hfin1
    linarith
  have hF1low : k = 5 → (233 / 300 : ℝ) ≤ ‖F1 c‖ := by
    intro hkeq
    rw [hF1c]
    have hp := hP1low hkeq
    have htri : ‖TC (Pbox k 1)‖ ≤
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1)))‖ +
        ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
            P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)‖ := by
      have hsplit : TC (Pbox k 1) =
          (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) -
          ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 1) + P (Mfun a) 1 * TC (Rc a 0) +
              P (Mfun a) 0 * TC (Rc a 1))) - TC (Pbox k 1)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]; exact norm_sub_le _ _
    have hf := hfin1
    linarith
  have hF2up : k = 5 → ‖F2 c‖ ≤ 3 / 2 := by
    intro hkeq
    rw [hF2c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
          2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2)))‖ ≤
        ‖TC (Pbox k 2)‖ + 1 / 2 := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) =
          TC (Pbox k 2) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
              2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 2))
        ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 2) + P (Mfun a) 2 * TC (Rc a 0) +
            2 * (P (Mfun a) 1 * TC (Rc a 1)) + P (Mfun a) 0 * TC (Rc a 2))) - TC (Pbox k 2))
      linarith [hfin2]
    have hp := hP2 hkeq
    linarith
  have hF3up : k = 5 → ‖F3 c‖ ≤ 7 := by
    intro hkeq
    rw [hF3c]
    have h1 : ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
          3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
          P (Mfun a) 0 * TC (Rc a 3)))‖ ≤ ‖TC (Pbox k 3)‖ + 5 := by
      have hsplit : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) =
          TC (Pbox k 3) + ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
            ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
              3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
              P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3)) := by ring
      rw [congrArg (fun w : ℂ => ‖w‖) hsplit]
      have := norm_add_le (TC (Pbox k 3))
        ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
          ((Finset.range 3).sum (fun n => P (13*n+a) 3) + P (Mfun a) 3 * TC (Rc a 0) +
            3 * (P (Mfun a) 2 * TC (Rc a 1)) + 3 * (P (Mfun a) 1 * TC (Rc a 2)) +
            P (Mfun a) 0 * TC (Rc a 3))) - TC (Pbox k 3))
      linarith [hfin3]
    have hp := hP3 hkeq
    linarith
  -- derivatives of the finite parts
  have hFder0 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F0 (F1 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta0 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta1 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T0_x9v4m 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta0, Ta1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  have hFder1 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F1 (F2 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta1 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta2 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T1_x9v4m 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta1, Ta2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  have hFder2 : ∀ z, ‖z - c‖ ≤ 1 / 5 → HasDerivAt F2 (F3 z) z := by
    intro z hz
    have hzne1 := hz1_of z hz
    change HasDerivAt (fun w => (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * Ta2 a w))
      ((Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta3 a z)) z
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hd := hasDerivAt_T2_x9v4m 13 3 a (by norm_num) ha1 z hzne1
    simpa only [Ta2, Ta3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hd.const_mul (χ ((a:ℕ):ZMod 13))
  -- remainder identities
  have hLeq : ∀ z, ‖z - c‖ ≤ 1 / 5 → DirichletCharacter.LFunction χ z = F0 z + Efun z := by
    intro z hz
    have hzne1 := hz1_of z hz
    have hzre := hzre_of z hz
    have h := L_sub_P0_x9v4m χ (by norm_num) (N := 3) (s := z) hzre hzne1
    have hFinEq : (Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) *
        ((Finset.range 3).sum (fun n => (((13*n+a:ℕ):ℂ))^(-z)) +
          (((13*3+a:ℕ):ℂ))^(-z) *
            (((((13*3+a:ℕ):ℂ)) / (13:ℂ)) * ((z - 1)⁻¹) + 1 / 2 +
              (13:ℂ) * z / (12 * ((((13*3+a:ℕ):ℂ))))))) = F0 z := by
      simp only [F0, Ta0]
    have hEeq : (13:ℂ)^(-z) * (Finset.Icc 1 13).sum (fun a =>
        χ ((a:ℕ):ZMod 13) * (-(z * (z + 1) / 2) *
          ∫ u in Ioi (3:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / 13 : ℝ)) : ℂ) ^ (-z - 2))) = Efun z := by
      dsimp only [Efun, β, J]
    simp only [Nat.cast_ofNat] at h
    rw [hFinEq, hEeq] at h
    have h2 := congrArg (fun w : ℂ => w + F0 z) h
    simpa [sub_add_cancel, add_comm] using h2
  have hEdiff : DifferentiableOn ℂ Efun (Metric.ball c (1 / 5)) := by
    intro z hzball
    have hzlt : ‖z - c‖ < 1 / 5 := by
      have := Metric.mem_ball.mp hzball
      simpa [dist_eq_norm, norm_sub_rev] using this
    have hzre : -1 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - c)
      have hre : (z - c).re = z.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hd := hasDerivAt_Efun_x9v4m 13 3 (by norm_num) χ hzre
    dsimp only at hd
    have hdd : DifferentiableAt ℂ Efun z := by
      simpa [Efun, β, J] using hd.differentiableAt
    exact hdd.differentiableWithinAt
  -- E bounds
  have hEvalue : ‖Efun c‖ ≤ 1 / 8 := by
    have hEv := E_value_bound_x9v4m 13 3 (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 3 : ℝ)) (pb := ((9 / 10 : ℝ) : ℝ))
      (S := (((1854/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num)
      (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖Efun c‖ ≤ (1 / 3 : ℝ) * (((9 / 10 : ℝ) : ℝ) * ((1 / (6 * (1 / 2 + 1))) * (((1854/1000 : ℝ)) : ℝ))) := by
      simpa [Efun, β, J] using hEv
    exact h2.trans (by norm_num)
  have hp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s * (s + 1) / 2‖ ≤ (6 / 5 : ℝ) := by
    intro s hs
    have hsplit : s * (s + 1) / 2 = c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2 := by ring
    have h1 : ‖(s - c) * (c + 1 / 2)‖ = ‖s - c‖ * ‖c + 1 / 2‖ := norm_mul _ _
    have h2 : ‖(s - c) * (s - c) / 2‖ = ‖s - c‖ ^ 2 / 2 := by
      rw [norm_div, norm_mul]
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [h2n]
      ring
    calc ‖s * (s + 1) / 2‖
        = ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2) + (s - c) * (s - c) / 2‖ := by rw [hsplit]
      _ ≤ ‖c * (c + 1) / 2 + (s - c) * (c + 1 / 2)‖ + ‖(s - c) * (s - c) / 2‖ := norm_add_le _ _
      _ ≤ (‖c * (c + 1) / 2‖ + ‖(s - c) * (c + 1 / 2)‖) + ‖(s - c) * (s - c) / 2‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (9 / 10 : ℝ) + (1 / 5) * (27 / 20 : ℝ) + (1 / 5) ^ 2 / 2 := by
            rw [h1, h2]
            have hsc : ‖s - c‖ ≤ 1 / 5 := hs
            have hscn : 0 ≤ ‖s - c‖ := norm_nonneg _
            nlinarith [hpc, hdpc]
      _ ≤ (6 / 5 : ℝ) := by norm_num
  have hdp_disk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖s + 1 / 2‖ ≤ (31 / 20 : ℝ) := by
    intro s hs
    have hsplit : s + 1 / 2 = (c + 1 / 2) + (s - c) := by ring
    calc ‖s + 1 / 2‖ = ‖(c + 1 / 2) + (s - c)‖ := by rw [hsplit]
      _ ≤ ‖c + 1 / 2‖ + ‖s - c‖ := norm_add_le _ _
      _ ≤ (27 / 20 : ℝ) + 1 / 5 := by linarith [hdpc, hs]
      _ ≤ (31 / 20 : ℝ) := by norm_num
  have hEcenter : ‖deriv Efun c‖ ≤ 53 / 100 := by
    have hd0 := hasDerivAt_Efun_x9v4m 13 3 (by norm_num) χ (by rw [hz_center_re]; norm_num : -1 < c.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_x9v4m 13 3 (by norm_num) (by norm_num) (by norm_num) χ hc_pos hchiq
      (σmin := 1 / 2) (rhoS := 3 / 2) (qneg := (1 / 3 : ℝ)) (pb := ((9 / 10 : ℝ) : ℝ)) (dpb := ((27 / 20 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((1854/1000 : ℝ)) : ℝ))
      (by norm_num) (by rw [hz_center_re]) (by norm_num) (by norm_num) (by rw [hz_center_re]; exact hqpow_c) (by norm_num) hpc (by norm_num) hdpc
      (by norm_num) (by simpa using hlogq_le) (by norm_num) hS0
    dsimp only at hEv
    have h2 : ‖(deriv Efun) c‖ ≤ (1 / 3 : ℝ) *
        ((((27 / 20 : ℝ) : ℝ) + ((9 / 10 : ℝ) : ℝ) * (2 + 1 / (1 / 2 + 1)) +
          (29 / 10 : ℝ) * ((9 / 10 : ℝ) : ℝ)) * ((1 / (6 * (1 / 2 + 1))) * (((1854/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  have hEdisk : ∀ s : ℂ, ‖s - c‖ ≤ 1 / 5 → ‖deriv Efun s‖ ≤ 2 := by
    intro s hs
    have hre : (3 / 10 : ℝ) ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - c)
      have hre : (s - c).re = s.re - 1 / 2 := by simp [c]
      rw [hre] at h1
      have := (abs_le.mp h1).1
      linarith
    have hs0 : 0 < s.re := by linarith
    have hqpow_s : (13 : ℝ) ^ (-s.re) ≤ 1 / 2 := hqpow_half s.re hre
    have hd0 := hasDerivAt_Efun_x9v4m 13 3 (by norm_num) χ (by linarith : -1 < s.re)
    dsimp only at hd0
    have hEv := E_deriv_bound_x9v4m 13 3 (by norm_num) (by norm_num) (by norm_num) χ hs0 hchiq
      (σmin := 3 / 10) (rhoS := 13 / 10) (qneg := 1 / 2) (pb := ((6 / 5 : ℝ) : ℝ)) (dpb := ((31 / 20 : ℝ) : ℝ))
      (logqb := (29 / 10 : ℝ)) (S := (((2376/1000 : ℝ)) : ℝ))
      (by norm_num) hre (by norm_num) (by norm_num) hqpow_s
      (by nlinarith [hp_disk s hs]) (by nlinarith [hp_disk s hs]) (by norm_num)
      (by nlinarith [hdp_disk s hs]) (by norm_num) (by simpa using hlogq_le) (by norm_num) hS13
    dsimp only at hEv
    have h2 : ‖deriv Efun s‖ ≤ (1 / 2 : ℝ) *
        ((((31 / 20 : ℝ) : ℝ) + ((6 / 5 : ℝ) : ℝ) * (2 + 1 / (3 / 10 + 1)) +
          (29 / 10 : ℝ) * ((6 / 5 : ℝ) : ℝ)) * ((1 / (6 * (3 / 10 + 1))) * (((2376/1000 : ℝ)) : ℝ))) := by
      have heq := hd0.deriv
      simp only [Nat.cast_ofNat] at heq
      simp only [Efun, β, J]
      rw [heq]
      simpa [β, J] using hEv
    exact h2.trans (by norm_num)
  -- R bounds on the small discs
  have hAb_all : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖((13*3+a:ℕ):ℂ) / (13:ℂ)‖ ≤ (4 : ℝ) := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 13*3+a ≤ 4*13 := by omega
    have hnorm : ‖(((13*3+a:ℕ)):ℂ) / (13:ℂ)‖ = (((13*3+a:ℕ)):ℝ) / (13:ℝ) := by
      rw [norm_div]
      have hqnorm : ‖(13:ℂ)‖ = (13:ℝ) := by norm_num
      have hEnorm : ‖(((13*3+a:ℕ)):ℂ)‖ = (((13*3+a:ℕ)):ℝ) := by
        rw [show ((13*3+a:ℕ):ℂ) = ((((13*3+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, hEnorm]
    rw [hnorm, div_le_iff₀ (by norm_num : (0:ℝ) < 13)]
    have hR : (((13*3+a:ℕ)):ℝ) ≤ (4:ℝ) * (13:ℝ) := by exact_mod_cast hnat
    linarith
  have hBb_all : ∀ a ∈ Finset.Icc 1 (13 - 1),
      ‖(13:ℂ) / (12 * (((13*3+a:ℕ)):ℂ))‖ ≤ 1 / 10 := by
    intro a ha
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    have hnat : 10*13 ≤ 12*(13*3+a) := by omega
    have hnorm : ‖(13:ℂ) / (12 * (((13*3+a:ℕ)):ℂ))‖ =
        (13:ℝ) / (12 * (((13*3+a:ℕ)):ℝ)) := by
      rw [norm_div, norm_mul]
      have hqnorm : ‖(13:ℂ)‖ = (13:ℝ) := by norm_num
      have h12norm : ‖(12:ℂ)‖ = (12:ℝ) := by norm_num
      have hEnorm : ‖(((13*3+a:ℕ)):ℂ)‖ = (((13*3+a:ℕ)):ℝ) := by
        rw [show ((13*3+a:ℕ):ℂ) = ((((13*3+a:ℕ):ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hqnorm, h12norm, hEnorm]
    have hpos : (0 : ℝ) < 12 * (((13*3+a:ℕ)):ℝ) := by
      have hnatpos : (0 : ℝ) < (((13*3+a:ℕ)):ℝ) := by
        exact_mod_cast (show 0 < 13*3+a by omega)
      exact mul_pos (by norm_num) hnatpos
    rw [hnorm, div_le_iff₀ hpos]
    have hR : (10:ℝ)*(13:ℝ) ≤ 12*(((13*3+a:ℕ)):ℝ) := by exact_mod_cast hnat
    linarith
  have hInvBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖(z - 1)⁻¹‖ ≤ 2 := by
    intro z hz
    have hzc : ‖c - 1‖ ≤ ‖z - 1‖ + ‖z - c‖ := by
      have hdecomp : c - 1 = (z - 1) - (z - c) := by ring
      calc ‖c - 1‖ = ‖(z - 1) - (z - c)‖ := by rw [hdecomp]
        _ ≤ ‖z - 1‖ + ‖z - c‖ := norm_sub_le _ _
    have hzg : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by linarith [hcenter_ge, hz, hzc]
    have hpos : 0 < ‖z - 1‖ := by linarith
    rw [norm_inv]
    have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).2 hzg
    norm_num at hinv ⊢
    exact hinv
  have hZBall : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖z‖ ≤ (6 / 5 : ℝ) := by
    intro z hz
    have hsum : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      have hsplit : z = c + (z - c) := by ring
      calc ‖z‖ = ‖c + (z - c)‖ := congrArg (fun w : ℂ => ‖w‖) hsplit
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    have hnormc : ‖c‖ ≤ (11 / 10 : ℝ) := hcnorm
    have hzb : (11 / 10 : ℝ) + 1 / 10 ≤ (6 / 5 : ℝ) := by norm_num
    linarith
  have hC2 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 100 → ‖F2 z‖ ≤ 2500 := by
    intro z hz
    have hz10 : ‖z - c‖ ≤ 1 / 10 := by linarith
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz10
    change ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta2 a z)‖ ≤ 2500
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 13, ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖)
        = ∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖ := by
      apply sum_elim_last_real_x9v4m (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta2 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (13 - 1), (3956/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_x9v4m (((13*3+a:ℕ):ℂ) / (13:ℂ))
            ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) z (Ab := (4:ℝ)) (Bb := (1/10:ℝ)) (Zb := (6 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z hz10) (hInvBall z hz10)
          have h0 : ‖(((13*3+a:ℕ):ℂ) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (431 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) * z =
                (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
              (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (161 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (64 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have hM51 : 13*3+a ≤ 51 := by omega
          have hmp := nat_cpow_norm_le_third_x9v4m (m := 13*3+a) (by omega) hzre
          have hTa := Ta2_norm_le_x9v4m 13 3 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 hmp (by norm_num) (by norm_num) (by norm_num)
          have hTa' : ‖Ta2 a z‖ ≤ (3956 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta2]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((13 - 1 : ℕ) : ℝ) * (3956/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 2500 := by norm_num
  have hC3 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 10 → ‖F3 z‖ ≤ 10000 := by
    intro z hz
    have hzre : (2 / 5 : ℝ) ≤ z.re := hzre_2_5 z hz
    change ‖(Finset.Icc 1 13).sum (fun a => χ ((a:ℕ):ZMod 13) * Ta3 a z)‖ ≤ 10000
    refine (norm_sum_le _ _).trans ?_
    have hdrop : (∑ a ∈ Finset.Icc 1 13, ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖)
        = ∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖ := by
      apply sum_elim_last_real_x9v4m (by norm_num)
      rw [hchiq, zero_mul, norm_zero]
    rw [hdrop]
    calc (∑ a ∈ Finset.Icc 1 (13 - 1), ‖χ ((a:ℕ):ZMod 13) * Ta3 a z‖)
        ≤ ∑ _a ∈ Finset.Icc 1 (13 - 1), (20278/25 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have hmem := Finset.mem_Icc.mp ha
          have ha1 := hmem.1
          have haq := hmem.2
          have hM51 : 13*3+a ≤ 51 := by omega
          have hA := hAb_all a ha
          have hB := hBb_all a ha
          have hRb := R_bounds_general_x9v4m (((13*3+a:ℕ):ℂ) / (13:ℂ))
            ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) z (Ab := (4:ℝ)) (Bb := (1/10:ℝ)) (Zb := (6 / 5 : ℝ))
            (by norm_num) (by norm_num) hA hB (hZBall z (by linarith)) (hInvBall z hz)
          have h0 : ‖(((13*3+a:ℕ):ℂ) / (13:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
              (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (431 / 50 : ℝ) := by
            have := hRb.1
            have heq : ((13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))) * z =
                (13:ℂ) * z / (12 * (((13*3+a:ℕ):ℂ))) := by
              rw [div_mul_eq_mul_div]
            rw [← heq]
            norm_num at this ⊢
            exact this
          have h1 : ‖-(((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^2)⁻¹ +
              (13:ℂ) / (12 * (((13*3+a:ℕ):ℂ)))‖ ≤ (161 / 10 : ℝ) := by
            have := hRb.2.1; norm_num at this ⊢; exact this
          have h2 : ‖2 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^3)⁻¹‖ ≤ (64 / 1 : ℝ) := by
            have := hRb.2.2.1; norm_num at this ⊢; exact this
          have h3 : ‖-6 * (((13*3+a:ℕ):ℂ) / (13:ℂ)) * ((z - 1)^4)⁻¹‖ ≤ (384 / 1 : ℝ) := by
            have := hRb.2.2.2; norm_num at this ⊢; exact this
          have hmp := nat_cpow_norm_le_quarter_x9v4m (m := 13*3+a) (by omega) hzre
          have hTa := Ta3_norm_le_x9v4m 13 3 a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ha1 haq hzre hM51 h0 h1 h2 h3 hmp
          have hTa' : ‖Ta3 a z‖ ≤ (20278 / 25 : ℝ) := by
            have h := hTa
            simp only [Ta3]
            norm_num at h ⊢
            exact h
          rw [norm_mul]
          simpa using mul_le_mul (χ.norm_le_one _) hTa' (norm_nonneg _) (by norm_num)
      _ = ((13 - 1 : ℕ) : ℝ) * (20278/25 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ 10000 := by norm_num
  have hχne1 : χ ≠ 1 := thirteen_primitive_ne_one_x9v4m χ hχ
  have hconcl := leaf_aux_inj_x9v4m χ c 5 k F0 F1 F2 F3 Efun hχne1
    hLeq hEdiff hFder0 hFder1 hFder2 hF0low hF1up hF1low hF2up hF3up
    hEcenter hEdisk hEvalue hC2 hC3 (by norm_num : (2500:ℝ) ≤ 2500) (by norm_num : (10000:ℝ) ≤ 10000)
  by_cases hkeq : k = 5
  · exact (hconcl.2 hkeq) ρ₁ ρ₂ hρ₁ hρ₂ hL₁ hL₂
  · exact absurd hL₁ ((hconcl.1 hkeq) ρ₁ hρ₁)

theorem thirteen_low_zero_unique_x9v4m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) (ρ₁ ρ₂ : ℂ)
    (hL₁ : DirichletCharacter.LFunction χ ρ₁ = 0)
    (hL₂ : DirichletCharacter.LFunction χ ρ₂ = 0)
    (hd₁ : ‖ρ₁ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100)
    (hd₂ : ‖ρ₂ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) : ρ₁ = ρ₂ := by
  subst hq
  have hconv : ∀ z : ℂ, ‖z - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100 →
      ‖z - (((1 / 2 : ℝ) : ℂ) + ((88396 / 100000 : ℚ) : ℂ) * Complex.I)‖ < 1 / 100 := by
    intro z hz
    have hc : (⟨1 / 2, 88396 / 100000⟩ : ℂ) =
        (((1 / 2 : ℝ) : ℂ) + ((88396 / 100000 : ℚ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp <;> norm_num
    rwa [← hc]
  exact thirteen_zero_unique_core_x9v4m χ hχ ρ₁ ρ₂ (hconv ρ₁ hd₁) (hconv ρ₂ hd₂) hL₁ hL₂

end LeanLab.HelfgottMajor.LowZeroUniqueAux_x9v4m
