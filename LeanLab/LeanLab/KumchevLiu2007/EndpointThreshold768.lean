/-
Sieve estimates for the endpoint saving exponent in display 53.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SmallThreshold768
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter Finset Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 16 display 53, an auxiliary upper sieve estimate.
Both primes and integers without a prime factor up to X to one over 128
have count at most 257 times U over log X in any positive interval of
length U at least X to one eighth. -/
theorem uniform_sifted_interval :
    ∀ᶠ X : ℝ in atTop, ∀ a U : ℝ, 0 < a → X ^ (1 / 8 : ℝ) ≤ U →
      let z := X ^ (1 / 128 : ℝ)
      (((Finset.Icc ⌈a⌉₊ ⌊a + U⌋₊).filter fun k =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬p ∣ k).card : ℝ) ≤ 257 * U / Real.log X ∧
      (PNTSieve.BrunTitchmarsh.primesBetween a (a + U) : ℝ) ≤ 257 * U / Real.log X := by
  have hl := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/16)).bound
    (by norm_num : (0:ℝ)<1/48)
  filter_upwards [hl, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1 : ℝ)] with X hlog hL hX
  let L := Real.log X
  let z := X ^ (1/128 : ℝ)
  have hX0 := zero_lt_one.trans hX
  have hL0 : 0 < L := Real.log_pos hX
  have hz : 1 < z := Real.one_lt_rpow hX (by norm_num)
  have hzl : Real.log z = L / 128 := by dsimp [z,L]; rw [Real.log_rpow hX0]; ring
  have hlog' : L ^ (4 : ℕ) ≤ (1/48 : ℝ) * X ^ (1/16 : ℝ) := by
    change ‖L ^ (4 : ℝ)‖ ≤ _ at hlog
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le 4),
      abs_of_nonneg (Real.rpow_nonneg hX0.le _)] using hlog
  have hlogz := Real.log_pos hz
  have ht : 6 * z * (1 + Real.log z)^3 * L ≤ X ^ (1/8 : ℝ) := by
    have hh : 1 + Real.log z ≤ 2 * L := by rw [hzl]; change 1 ≤ L at hL; linarith
    calc
      _ ≤ 6 * z * (2 * L)^3 * L := by gcongr
      _ = z * (48 * L ^ (4:ℕ)) := by ring
      _ ≤ z * X ^ (1/16 : ℝ) := by gcongr; linarith
      _ = X ^ (1/128 + 1/16 : ℝ) := (Real.rpow_add hX0 _ _).symm
      _ ≤ X ^ (1/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  intro a U ha hU
  have hu0 : 0 < U := (Real.rpow_pos_of_pos hX0 _).trans_le hU
  have hs := PNTSieve.BrunTitchmarsh.siftedSum_le a U z ha hu0 hz
  rw [PNTSieve.BrunTitchmarsh.siftedSum_eq_card] at hs
  have hp := PNTSieve.BrunTitchmarsh.primesBetween_le a U z ha hu0 hz
  have htail : 6 * z * (1 + Real.log z)^3 ≤ U / L :=
    (le_div_iff₀ hL0).mpr (ht.trans hU)
  have hmain : 2 * U / Real.log z = 256 * U / L := by rw [hzl]; ring
  have hpos : 0 ≤ z * (1 + Real.log z)^3 := by positivity [Real.log_pos hz]
  have htail' : 5 * z * (1 + Real.log z)^3 ≤ U / L := by nlinarith only [htail, hpos]
  have hconst : 256 * U / L + U / L = 257 * U / L := by ring
  rw [hmain] at hp hs
  exact ⟨hs.trans ((add_le_add_right htail' _).trans_eq hconst),
    hp.trans ((add_le_add_right htail _).trans_eq hconst)⟩

/-- P0088 page 4 display 12 and page 16 display 53. Sum the actual rough
counts over an interval by first fixing the square root. Each prime
summand then belongs to a translated interval of length H. -/
theorem rough_interval_first_moment {X Y P H z K R : ℝ}
    (hXH : 0 ≤ X + H) (hT : 0 < Real.sqrt Y)
    (hz : z < Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ))
    (hroots : (((Finset.Icc ⌈Real.sqrt Y / 2⌉₊ ⌊Real.sqrt Y / 2 + Real.sqrt Y⌋₊).filter
      fun k => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬p ∣ k).card : ℝ) ≤ R)
    (hp : ∀ a : ℝ, 0 < a → (PNTSieve.BrunTitchmarsh.primesBetween a (a + H) : ℝ) ≤ K)
    (hK : 0 ≤ K) :
    (∑ n ∈ intervalNumbers X H, (roughCount X Y P n : ℝ)) ≤ R * K := by
  let T := Real.sqrt Y
  let J := intervalNumbers X H
  let S := (roughPairs X Y P).filter (fun v => v.1 + v.2 ^ 2 ∈ J)
  let D := (Finset.Icc ⌈T/2⌉₊ ⌊T/2+T⌋₊).filter
    (fun k => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬p ∣ k)
  have hsum : (∑ n ∈ J, roughCount X Y P n) = S.card := by
    simp only [roughCount_eq_fiber_card]
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ (fun v : ℕ × ℕ => v.1 + v.2 ^ 2)
  have hmaps : (S : Set (ℕ × ℕ)).MapsTo Prod.snd D := by
    intro v hv
    obtain ⟨hr, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, _, _, hvlo, hvhi, _, hvrough⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hvlo, Nat.le_floor ?_⟩, ?_⟩
    · change (v.2 : ℝ) ≤ T/2 + T
      change (v.2 : ℝ) < T at hvhi
      change 0 < T at hT
      linarith
    · intro p hpp hpz hd
      exact (hz.trans_le (hvrough p hpp hd)).not_ge hpz
  have hfiber (k : ℕ) : (((S.filter (fun v => v.2 = k)).card : ℕ) : ℝ) ≤ K := by
    let a := max 1 (X - (k : ℝ)^2)
    have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    apply le_trans _ (hp a ha)
    apply Nat.cast_le.mpr
    unfold PNTSieve.BrunTitchmarsh.primesBetween
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro v hv
      obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hv
      obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hs
      have hprime := (Finset.mem_filter.mp hr).2.2.2.2.2.1
      obtain ⟨hmem, hnlo⟩ := Finset.mem_filter.mp hj
      have hnhi := (Nat.le_floor_iff hXH).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hmem))
      rw [hk, Nat.cast_add, Nat.cast_pow] at hnhi hnlo
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, hprime⟩
      · exact max_le (by exact_mod_cast hprime.one_le) (by linarith)
      · have haa : X - (k : ℝ)^2 ≤ a := le_max_right _ _
        linarith
    · intro v hv w hw he
      exact Prod.ext he ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
  calc
    _ = (S.card : ℝ) := by exact_mod_cast hsum
    _ = ∑ k ∈ D, ((S.filter (fun v => v.2 = k)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ D, K := Finset.sum_le_sum fun k _ => hfiber k
    _ = (D.card : ℝ) * K := by simp
    _ ≤ R * K := mul_le_mul_of_nonneg_right hroots hK

/-- P0088 pages 2 and 15, displays 5 and 52. Split the first coordinates
at the square root of T, where T is the upper bound for the second
coordinates. Injectivity bounds the number of small first coordinates. -/
theorem window_prime_weight_sum (X Y : ℝ) (n : ℕ) (hT : 4 ≤ Real.sqrt Y) :
    let T := Real.sqrt Y
    (∑ v ∈ windowPairs X Y n, ‖1 / Real.log (v.1 : ℝ)‖) ≤
      (Real.sqrt T + 1) / Real.log 2 + 2 * (T + 1) / Real.log T := by
  let T := Real.sqrt Y
  let S := windowPairs X Y n
  let small := fun v : ℕ × ℕ => (v.1 : ℝ) < Real.sqrt T
  let D := S.filter small
  let E := S.filter (fun v => ¬small v)
  have hT0 : 0 < T := by change 4 ≤ T at hT; linarith
  have htlog : 0 < Real.log T := Real.log_pos (by change 4 ≤ T at hT; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : D.card ≤ ⌊Real.sqrt T⌋₊ + 1 := by
    rw [← Finset.card_range (⌊Real.sqrt T⌋₊ + 1)]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro v hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp hv).2.le))
    · intro v hv w hw he
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2.2.2
      have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2.2.2.2
      apply Prod.ext he
      apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      exact Nat.add_left_cancel (he ▸ h.trans h'.symm)
  have he : E.card ≤ ⌊T⌋₊ + 1 := by
    rw [← Finset.card_range (⌊T⌋₊ + 1)]
    apply window_card_le_roots E _ (Finset.filter_subset _ _)
    intro v hv
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2
  have hd' : (D.card : ℝ) ≤ Real.sqrt T + 1 := by
    have hd' : (D.card : ℝ) ≤ (⌊Real.sqrt T⌋₊ : ℝ) + 1 := by exact_mod_cast hd
    linarith [Nat.floor_le (Real.sqrt_nonneg T)]
  have he' : (E.card : ℝ) ≤ T + 1 := by
    have he' : (E.card : ℝ) ≤ (⌊T⌋₊ : ℝ) + 1 := by exact_mod_cast he
    linarith [Nat.floor_le hT0.le]
  have hsmall (v : ℕ × ℕ) : ‖1 / Real.log (v.1 : ℝ)‖ ≤ 1 / Real.log 2 := by
    by_cases hm : 2 ≤ v.1
    · have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ v.1 by exact_mod_cast hm)
      rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hl2.le.trans hl))]
      exact one_div_le_one_div_of_le hl2 hl
    · have hsmall : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases hsmall with h | h <;> simp [h, hl2.le]
  have hbig (v : ℕ × ℕ) (hv : v ∈ E) : ‖1 / Real.log (v.1 : ℝ)‖ ≤ 2 / Real.log T := by
    have hv' : Real.sqrt T ≤ (v.1 : ℝ) := not_lt.mp (Finset.mem_filter.mp hv).2
    have hl := Real.log_le_log (Real.sqrt_pos.mpr hT0) hv'
    rw [Real.log_sqrt hT0.le] at hl
    have hp : 0 < Real.log (v.1 : ℝ) := by linarith
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr hp.le)]
    exact (one_div_le_one_div_of_le (half_pos htlog) hl).trans_eq (by ring)
  change (∑ v ∈ S, _) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S small]
  calc
    _ ≤ (∑ _v ∈ D, 1 / Real.log 2) + ∑ _v ∈ E, 2 / Real.log T :=
      add_le_add (Finset.sum_le_sum fun v _ => hsmall v) (Finset.sum_le_sum hbig)
    _ = (D.card : ℝ) / Real.log 2 + 2 * (E.card : ℝ) / Real.log T := by simp; ring
    _ ≤ _ := by gcongr

/-- P0088 pages 2 and 15, displays 5 and 52. The singular integral gains
one logarithm from each coordinate even when the first interval reaches
zero. The estimate holds for every represented integer. -/
theorem singInt_two_log_upper (X Y P : ℝ) (n : ℕ) (hY : 0 < Y)
    (hT4 : 4 ≤ Real.sqrt Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :
    let T := Real.sqrt Y
    let z := Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)
    |singInt X Y P n| * Real.log T * Real.log z ≤ (8 / Real.log 2 + 8) * T := by
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let T := Real.sqrt Y
  have hP0 : 0 < P := by linarith
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hlog : 0 < Real.log z := Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans_le hz)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz0 : 0 < z := (Real.exp_pos 1).trans_le hz
  have hzsq : z ^ 2 ≤ T / 2 := by
    have hz' : z ≤ Y ^ (1 / 4 : ℝ) / 2 := by
      dsimp [z]
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hY.le _) (by norm_num)
        (by nlinarith [sq_nonneg (P-1)])
    have hq : (Y ^ (1 / 4 : ℝ)) ^ 2 = T := by
      dsimp [T]; rw [← Real.rpow_mul_natCast hY.le, Real.sqrt_eq_rpow]; norm_num
    have hs : z^2 ≤ (Y ^ (1 / 4 : ℝ) / 2)^2 := by gcongr
    rw [div_pow, hq] at hs
    linarith
  have hT : 1 ≤ T := by change 4 ≤ T at hT4; linarith
  have hlT : 0 < Real.log T := Real.log_pos (by change 4 ≤ T at hT4; linarith)
  have hW := window_prime_weight_sum X Y n hT4
  let S := windowPairs X Y n
  let W := ∑ v ∈ S, ‖1 / Real.log (v.1 : ℝ)‖
  have hw : |singInt X Y P n| ≤ W * (2 / Real.log z) := by
    change |∑ v ∈ S, (1 / Real.log (v.1 : ℝ)) * f2Weight z v.2| ≤ _
    rw [← Real.norm_eq_abs]
    change _ ≤ (∑ v ∈ S, _) * _
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro v hv
    have hvlo : T/2 ≤ (v.2 : ℝ) := (Finset.mem_filter.mp hv).2.2.2.1
    have hvz := Real.le_sqrt_of_sq_le (hzsq.trans hvlo)
    have hv0 := Real.sqrt_pos.mp (hz0.trans_le hvz)
    have hzu : z ≤ (v.2 : ℝ) := by
      have hz1 : 1 ≤ z := (Real.one_lt_exp_iff.mpr one_pos).le.trans hz
      have hs := (Real.le_sqrt hz0.le hv0.le).mp hvz
      nlinarith [sq_nonneg (z-1)]
    have hlogu := Real.log_le_log hz0 hzu
    have hf : ‖f2Weight z v.2‖ ≤ 2 / Real.log z := by
      rw [Real.norm_of_nonneg (BlockSplit628.f2Weight_nonneg _ _ hz hvz)]
      unfold f2Weight
      have h := BlockSplit628.f2_integral_le z (v.2 : ℝ) hz hvz
      have hu := one_div_le_one_div_of_le hlog hlogu
      exact (add_le_add hu h).trans_eq (by ring)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)
  have hs1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT
  have hs2 := Real.sq_sqrt hT0
  have hlogroot : Real.log T ≤ 2 * Real.sqrt T := by
    have hh := Real.log_le_rpow_div hT0 (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at hh
    linarith
  have hlim : (Real.sqrt T + 1) * Real.log T ≤ 4 * T := calc
    _ ≤ (2 * Real.sqrt T) * (2 * Real.sqrt T) := by gcongr; linarith
    _ = 4 * T := by nlinarith
  have hW' : W * Real.log T ≤ (4 / Real.log 2 + 4) * T := calc
    _ ≤ ((Real.sqrt T + 1) / Real.log 2 + 2 * (T+1) / Real.log T) * Real.log T :=
      mul_le_mul_of_nonneg_right hW hlT.le
    _ = (Real.sqrt T + 1) * Real.log T / Real.log 2 + 2 * (T+1) := by field_simp
    _ ≤ (4 * T) / Real.log 2 + 4 * T := add_le_add (div_le_div_of_nonneg_right hlim hl2.le) (by linarith)
    _ = _ := by ring
  calc
    _ ≤ W * (2 / Real.log z) * Real.log T * Real.log z := by gcongr
    _ = 2 * (W * Real.log T) := by field_simp
    _ ≤ 2 * ((4 / Real.log 2 + 4) * T) := by gcongr
    _ = _ := by ring

/-- P0088 page 16 display 53. Uniformly for intervals of length at least
X to one eighth, the first moment of the rough count gains two logarithms.
The smooth integral also gains two logarithms pointwise. -/
theorem two_log_component_bounds {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1/8 : ℝ) ≤ H →
      let Y := windowY X ε
      let L := Real.log X
      let P := L ^ B
      (∑ n ∈ intervalNumbers X H, (roughCount X Y P n : ℝ)) ≤
        (257 * Real.sqrt Y / L) * (257 * H / L) ∧
      ∀ n : ℕ, |singInt X Y P n| * L ^ (2 : ℕ) ≤
        (128 * (8 / Real.log 2 + 8)) * Real.sqrt Y := by
  let θ := 7 / 24 + ε / 4
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have ht := tendsto_rpow_atTop hθ
  have hp := (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  filter_upwards [uniform_sifted_interval, Task506b.prime_window_parameters B ε hB hε,
    ht.eventually (eventually_gt_atTop 4), hp.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (1 : ℝ)] with X hs hparams hT hP hX
  let Y := windowY X ε
  let L := Real.log X
  let T := Real.sqrt Y
  let z := Task506b.z0 X B ε
  have hX0 := zero_lt_one.trans hX
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hT0 : 0 < T := Real.sqrt_pos.mpr hY
  have he : T = X ^ θ := by
    dsimp [T,Y,windowY,θ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  change 4 < X ^ θ at hT
  rw [← he] at hT
  have hlT : L / 4 ≤ Real.log T := by
    rw [he, Real.log_rpow hX0]
    dsimp [θ]
    nlinarith [mul_pos hε hL]
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨_, hll, hf2, _, hflog, _⟩ := hparams
  change 2 ≤ ⌊z / 2⌋₊ at hf2
  have hf2' : (2 : ℝ) ≤ ⌊z / 2⌋₊ := by exact_mod_cast hf2
  have hz0 : 0 < z := by dsimp [z,Task506b.z0,Task506b.Y]; positivity
  have hfz := Nat.floor_le (by positivity : 0 ≤ z / 2)
  have hz4 : 4 ≤ z := by linarith
  have hez : Real.exp 1 ≤ z := by linarith [Real.exp_one_lt_d9]
  have hzlog : L/32 ≤ Real.log z :=
    hflog.trans (Real.log_le_log (by linarith : 0 < (⌊z / 2⌋₊ : ℝ)) (by linarith))
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  let Z := X ^ (1 / 128 : ℝ)
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hX0 _
  have hzZ : Z < z := by
    apply (Real.log_lt_log_iff hZ0 hz0).mp
    change Real.log (X ^ (1 / 128 : ℝ)) < Real.log z
    rw [Real.log_rpow hX0]
    change L/32 ≤ Real.log z at hzlog
    change (1/128) * L < Real.log z
    linarith
  have hroot : X ^ (1/8 : ℝ) ≤ T := by
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    dsimp [θ]; linarith
  intro H hH
  have hH0 : 0 < H := (Real.rpow_pos_of_pos hX0 _).trans_le hH
  constructor
  · have hr := (hs (T/2) T (half_pos hT0) hroot).1
    exact rough_interval_first_moment (z := Z) (by linarith) hT0 hzZ hr
      (fun a ha => (hs a H ha hH).2) (by positivity)
  · intro n
    have hi := singInt_two_log_upper X Y (L^B) n hY (le_of_lt hT) hP hez
    change |singInt X Y (L^B) n| * Real.log T * Real.log z ≤ (8 / Real.log 2 + 8) * T at hi
    calc
      _ = 128 * (|singInt X Y (L^B) n| * (L/4) * (L/32)) := by ring
      _ ≤ 128 * (|singInt X Y (L^B) n| * Real.log T * Real.log z) := by gcongr
      _ ≤ 128 * ((8 / Real.log 2 + 8) * T) := by gcongr
      _ = _ := by ring

/-- P0088 page 16 display 53. Below two logarithmic powers, the
singular series times the singular integral has norm at most half the
error threshold for all n and all sufficiently large X. -/
theorem subquadratic_model_half {A B ε : ℝ} (hA : A < 2) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
      let Y := windowY X ε
      let L := Real.log X
      let P := L ^ B
      ‖series2 n P‖ * |singInt X Y P n| ≤ Real.sqrt Y / (2 * L ^ A) := by
  let D := 128 * (8 / Real.log 2 + 8)
  let d := (2-A)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hA)
  obtain ⟨C, hC, hseries⟩ := series2_subpower (div_pos hd hB)
  have hP := (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  have hroot := (tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop
  filter_upwards [two_log_component_bounds hB hε, hP.eventually hseries,
    hroot.eventually (eventually_ge_atTop (2*C*D)), eventually_gt_atTop (1:ℝ)] with X hc hs hroom hX
  let Y := windowY X ε
  let T := Real.sqrt Y
  let L := Real.log X
  let P := L ^ B
  have hL : 0 < L := Real.log_pos hX
  have hX0 := zero_lt_one.trans hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hT : 0 < T := Real.sqrt_pos.mpr hY
  let M := L ^ A
  let N := L ^ (2-A)
  let R := L ^ d
  have hM : 0 < M := Real.rpow_pos_of_pos hL _
  have hN : 0 < N := Real.rpow_pos_of_pos hL _
  have hR : 0 < R := Real.rpow_pos_of_pos hL _
  have hpow : P ^ (d/B) = R := by
    dsimp [P,R]
    rw [← Real.rpow_mul hL.le, show B * (d/B) = d by field_simp]
  have hMN : M*N = L ^ (2:ℕ) := by
    dsimp [M,N]; rw [← Real.rpow_add hL, show A+(2-A) = 2 by ring, Real.rpow_two]
  have hRR : R*R = N := by
    dsimp [R,N]; rw [← Real.rpow_add hL, show d+d = 2-A by dsimp [d]; ring]
  change 2*C*D ≤ R at hroom
  have hint := (hc (X ^ (1/8 : ℝ)) le_rfl).2
  have hmodel (n : ℕ) : ‖series2 n P‖ * |singInt X Y P n| ≤ T / (2*M) := by
    have hsn : ‖series2 n P‖ ≤ C * R := (hs n).trans_eq (by rw [← hpow]; rfl)
    have hi : |singInt X Y P n| * L ^ (2:ℕ) ≤ D*T := hint n
    apply (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
    apply (mul_le_mul_iff_left₀ hN).mp
    calc
      _ = (2*‖series2 n P‖) * (|singInt X Y P n| * L ^ (2:ℕ))  := by rw [← hMN]; ring
      _ ≤ (2*(C*R))*(D*T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsn (by norm_num)) hi (by positivity) (by positivity)
      _ = T * (R * (2*C*D)) := by ring
      _ ≤ T * (R * R) := by gcongr
      _ = T * N := by rw [hRR]
  exact hmodel

/-- P0088 page 16 display 53, a derived first moment estimate. At every
saving exponent A below two, the number of exceptions on an interval of
length at least X to one eighth is at most 132098 times H divided by log X
to the power two minus A. -/
theorem first_moment_exception_bound {A B ε : ℝ} (hA : A < 2) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1/8 : ℝ) ≤ H →
      (cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
        err53 X ε B n) X H : ℝ) ≤ 132098 * H / Real.log X ^ (2-A) := by
  filter_upwards [two_log_component_bounds hB hε, subquadratic_model_half hA hB hε,
    eventually_gt_atTop (1:ℝ)] with X hc hmodel hX
  let Y := windowY X ε
  let T := Real.sqrt Y
  let L := Real.log X
  let P := L ^ B
  let M := L ^ A
  let N := L ^ (2-A)
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hT : 0 < T := Real.sqrt_pos.mpr hY
  have hM : 0 < M := Real.rpow_pos_of_pos hL _
  have hN : 0 < N := Real.rpow_pos_of_pos hL _
  have hMN : M*N = L ^ (2:ℕ) := by
    dsimp [M,N]; rw [← Real.rpow_add hL, show A+(2-A) = 2 by ring, Real.rpow_two]
  intro H hH
  have hrough := (hc H hH).1
  change ∀ n : ℕ, ‖series2 n P‖ * |singInt X Y P n| ≤ T / (2*M) at hmodel
  let exc := (Finset.range (⌊X+H⌋₊+1)).filter fun n : ℕ => X < (n : ℝ) ∧ InH2 n ∧
    T * L ^ (-A) < err53 X ε B n
  have hsub : exc ⊆ intervalNumbers X H := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩
  have hlarge (n : ℕ) (hn : n ∈ exc) : T / (2*M) ≤ (roughCount X Y P n : ℝ) := by
    have he := (Finset.mem_filter.mp hn).2.2.2
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv] at he
    have herr : err53 X ε B n ≤ (roughCount X Y P n : ℝ) + ‖series2 n P‖ * |singInt X Y P n| := by
      unfold err53
      simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] using
        (norm_sub_le (roughCount X Y P n : ℂ) (series2 n P * (singInt X Y P n : ℂ)))
    change T / M < err53 X ε B n at he
    have hsplit : T / M = T/(2*M) + T/(2*M) := by ring
    linarith [hmodel n]
  have hcount : (exc.card : ℝ) * (T/(2*M)) ≤ (257*T/L)*(257*H/L) := calc
    _ = ∑ _ ∈ exc, T / (2*M) := by simp
    _ ≤ ∑ n ∈ exc, (roughCount X Y P n : ℝ) := Finset.sum_le_sum hlarge
    _ ≤ ∑ n ∈ intervalNumbers X H, (roughCount X Y P n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := hrough
  have hcard : cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
      err53 X ε B n) X H = exc.card := by
    unfold cntIoc
    apply congrArg Finset.card
    ext n
    simp only [exc, Finset.mem_filter, T, Y, L]
  rw [hcard]
  change (exc.card : ℝ) ≤ 132098 * H / N
  calc
    _ = ((exc.card : ℝ) * (T/(2*M))) * (2*M/T) := by field_simp
    _ ≤ ((257*T/L)*(257*H/L)) * (2*M/T) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 132098 * H * M / L ^ (2:ℕ) := by field_simp; ring
    _ = _ := by rw [← hMN]; field_simp

/-- P0088 page 16 display 53, a derived endpoint case. At saving
exponent one the first moment gives the full requested logarithmic
saving on every interval of length at least X to one eighth. -/
theorem one_saving_exception_bound {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1/8 : ℝ) ≤ H →
      (cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-(1:ℝ)) <
        err53 X ε B n) X H : ℝ) ≤ 132098 * H / Real.log X := by
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one] using
    first_moment_exception_bound (by norm_num : (1:ℝ)<2) hB hε

/-- P0088 page 16 display 53. For every A below two, rough counts above
three halves of the threshold force an exception. Every exception has
rough count above half the threshold. Both inclusions hold for every H. -/
theorem subquadratic_exception_sandwich {A B ε : ℝ} (hA : A < 2) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      let Y := windowY X ε
      let L := Real.log X
      let P := L ^ B
      let t := Real.sqrt Y * L ^ (-A)
      cntIoc (fun n => InH2 n ∧ 3*t/2 < (roughCount X Y P n : ℝ)) X H ≤
        cntIoc (fun n => InH2 n ∧ t < err53 X ε B n) X H ∧
      cntIoc (fun n => InH2 n ∧ t < err53 X ε B n) X H ≤
        cntIoc (fun n => InH2 n ∧ t/2 < (roughCount X Y P n : ℝ)) X H := by
  filter_upwards [subquadratic_model_half hA hB hε, eventually_gt_atTop (1:ℝ)] with X hm hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let t := Real.sqrt Y * L ^ (-A)
  have hL : 0 < L := Real.log_pos hX
  have heq : t/2 = Real.sqrt Y / (2*L^A) := by
    dsimp [t]; rw [Real.rpow_neg hL.le]; ring
  have ha (n : ℕ) : |err53 X ε B n - (roughCount X Y P n : ℝ)| ≤ t/2 := by
    let c := (roughCount X Y P n : ℂ)
    let m := series2 n P * (singInt X Y P n : ℂ)
    have h := abs_norm_sub_norm_le (c-m) c
    have hh : (c-m)-c = -m := by abel
    rw [hh, norm_neg] at h
    rw [heq]
    apply le_trans _ (hm n)
    simpa only [c, m, err53, Y, L, P, Complex.norm_natCast, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] using h
  intro H
  constructor <;> unfold cntIoc <;> apply Finset.card_le_card <;> intro n hn <;> simp only [Finset.mem_filter] at hn ⊢
  · obtain ⟨hr, hx, hn, hs⟩ := hn
    refine ⟨hr, hx, hn, ?_⟩
    have hh := (abs_le.mp (ha n)).1
    change 3*t/2 < (roughCount X Y P n : ℝ) at hs
    change t < err53 X ε B n
    linarith
  · obtain ⟨hr, hx, hn, he⟩ := hn
    refine ⟨hr, hx, hn, ?_⟩
    have hh := (abs_le.mp (ha n)).2
    change t < err53 X ε B n at he
    change t/2 < (roughCount X Y P n : ℝ)
    linarith

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.uniform_sifted_interval

#print axioms LeanLab.KumchevLiu2007.Task768.rough_interval_first_moment

#print axioms LeanLab.KumchevLiu2007.Task768.window_prime_weight_sum

#print axioms LeanLab.KumchevLiu2007.Task768.singInt_two_log_upper

#print axioms LeanLab.KumchevLiu2007.Task768.two_log_component_bounds

#print axioms LeanLab.KumchevLiu2007.Task768.first_moment_exception_bound

#print axioms LeanLab.KumchevLiu2007.Task768.one_saving_exception_bound

#print axioms LeanLab.KumchevLiu2007.Task768.subquadratic_model_half

#print axioms LeanLab.KumchevLiu2007.Task768.subquadratic_exception_sandwich
