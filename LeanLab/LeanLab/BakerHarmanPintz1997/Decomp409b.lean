/-
P0069 pages 26 and 27, supply decomposition of the exact repaired Lemma 12.
The finite Moebius truncation and domination algebra are already proved in Decomp1518.
The three analytic displays remain explicit OPEN leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Decomp1518

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.Decomp409b
open Finset Filter Topology Decomp1518
attribute [local instance] Classical.propDecidable

/-- Page 26, gamma equals x to epsilon/12 for all large x.
The maximum with two only supplies harmless small x values for the global interface. -/
def cutoff (ε x : ℝ) : ℝ := max 2 (x ^ (ε / 12))

/-- Page 26, the regularized cutoff agrees eventually with the printed cutoff. -/
theorem cutoff_eventually_eq {ε : ℝ} (hε : 0 < ε) :
    Ev fun x => cutoff ε x = x ^ (ε / 12) := by
  have he : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (ε / 12) :=
    (tendsto_rpow_atTop (by linarith : 0 < ε / 12)).eventually_ge_atTop 2
  exact eventually_atTop.1 (he.mono fun x hx => max_eq_right hx)

/-- Page 27, both divisor cutoffs cost at most x to epsilon/8 in polynomial length. -/
theorem cutoff_inflation {ε : ℝ} (hε : 0 < ε) :
    Ev fun x => cutoff ε x ≤ x ^ (ε / 8) ∧
      cutoff ε x * wof x ≤ x ^ (ε / 8) := by
  obtain ⟨Xc, hc⟩ := cutoff_eventually_eq hε
  obtain ⟨Xw, hw⟩ := wof_le_rpow_ev (ε / 24) (by linarith)
  refine ⟨max Xc (max Xw 1), ?_⟩
  intro x hx
  have hxc : Xc ≤ x := (le_max_left _ _).trans hx
  have hxw : Xw ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  rw [hc x hxc]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hx1 (by linarith), ?_⟩
  calc
    _ ≤ x ^ (ε / 12) * x ^ (ε / 24) :=
      mul_le_mul_of_nonneg_left (hw x hxw) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (ε / 8) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring


/-! ### Inlined divisor-moment helper (from Tolev 2009 DivisorMoment, no new import) -/

private theorem d409b_divisor_expand (N : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (a ∣ ·), w n := by
  have he : ∀ n ∈ Finset.Icc 1 N, w n * (n.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, if a ∣ n then w n else 0 := by
    intro n hn
    rw [← Finset.sum_filter, ← LeanLab.HeathBrown1985.divisors_eq_filter N n hn,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm

private theorem d409b_sum_multiples_le (N a : ℕ) (ha : 1 ≤ a) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Finset.Icc 1 N).filter (a ∣ ·), f n ≤
      ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have hsub : (Finset.Icc 1 N).filter (a ∣ ·) ⊆
      (Finset.Icc 1 (N / a)).image (a * ·) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk, b, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)).trans_eq ?_
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

private theorem d409b_Hn_mono {M N : ℕ} (h : M ≤ N) :
    LeanLab.HeathBrown1985.Hn M ≤ LeanLab.HeathBrown1985.Hn N := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans h⟩

private theorem d409b_reciprocal_step (N r e : ℕ)
    (h : ∀ M ≤ N, ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n ≤
      LeanLab.HeathBrown1985.Hn M ^ e) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n ≤
      LeanLab.HeathBrown1985.Hn N ^ (2 * e) := by
  have hHN := LeanLab.HeathBrown1985.Hn_nonneg N
  have he : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (r + 1) / n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (a ∣ ·),
        (n.divisors.card : ℝ) ^ r / n := by
    rw [← d409b_divisor_expand]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ]
    ring
  rw [he]
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 N,
        ((a.divisors.card : ℝ) ^ r / a) * LeanLab.HeathBrown1985.Hn N ^ e := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha1 := (Finset.mem_Icc.mp ha).1
      refine (d409b_sum_multiples_le N a ha1 _ (fun _ => by positivity)).trans ?_
      calc
        _ ≤ ∑ b ∈ Finset.Icc 1 (N / a), ((a.divisors.card : ℝ) ^ r / a) *
            ((b.divisors.card : ℝ) ^ r / b) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hd : ((a * b).divisors.card : ℝ) ≤
              (a.divisors.card : ℝ) * b.divisors.card :=
            by exact_mod_cast LeanLab.HeathBrown1985.card_divisors_mul_le a b
          have hp := pow_le_pow_left₀ (by positivity) hd r
          calc
            _ ≤ ((a.divisors.card : ℝ) * b.divisors.card) ^ r / (a * b : ℕ) :=
              div_le_div_of_nonneg_right hp (by positivity)
            _ = _ := by push_cast; rw [mul_pow]; ring
        _ = ((a.divisors.card : ℝ) ^ r / a) *
            ∑ b ∈ Finset.Icc 1 (N / a), (b.divisors.card : ℝ) ^ r / b := by
          rw [Finset.mul_sum]
        _ ≤ ((a.divisors.card : ℝ) ^ r / a) * LeanLab.HeathBrown1985.Hn (N / a) ^ e :=
          mul_le_mul_of_nonneg_left (h _ (Nat.div_le_self _ _)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg _)
            (d409b_Hn_mono (Nat.div_le_self _ _)) e) (by positivity)
    _ = (∑ a ∈ Finset.Icc 1 N, (a.divisors.card : ℝ) ^ r / a) *
        LeanLab.HeathBrown1985.Hn N ^ e := by rw [Finset.sum_mul]
    _ ≤ LeanLab.HeathBrown1985.Hn N ^ e * LeanLab.HeathBrown1985.Hn N ^ e :=
      mul_le_mul_of_nonneg_right (h N le_rfl) (by positivity)
    _ = LeanLab.HeathBrown1985.Hn N ^ (2 * e) := by rw [two_mul, pow_add]

private theorem tau_one_le {k : ℕ} (hk : 0 < k) : 1 ≤ tau k := by
  have hc : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
  have h1 : (1 : ℕ) ≤ k.divisors.card := hc
  simp only [tau, ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast h1


private theorem zero_rpow_le_max (B : ℝ) : (0 : ℝ) ^ B ≤ (0 : ℝ) ^ max B 0 := by
  rcases lt_trichotomy B 0 with h | h | h
  · rw [max_eq_right h.le, Real.zero_rpow h.ne]
    have h1 : (0 : ℝ) ^ (0 : ℝ) = 1 := by simp
    rw [h1]
    norm_num
  · subst h; simp
  · rw [max_eq_left h.le]

private theorem card_multiples_Ioc_le (a b N : ℕ) (hle : a ≤ b) (hN : 1 ≤ N) :
    (((Finset.Ioc a b).filter (fun k => N ∣ k)).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / (N : ℝ) + 1 := by
  have h0N : 0 < N := hN
  have hfl : (a : ℝ) / (N : ℝ) < ((a / N : ℕ) : ℝ) + 1 := by
    have hmod : a < (a / N + 1) * N := by
      have h1 := Nat.mod_lt a h0N
      have h2 := Nat.div_add_mod a N
      calc a = N * (a / N) + a % N := h2.symm
        _ < N * (a / N) + N := by omega
        _ = (a / N + 1) * N := by ring
    rw [div_lt_iff₀ (by exact_mod_cast h0N)]
    exact_mod_cast hmod
  have key : ((Finset.Ioc a b).filter (fun k => N ∣ k)).card ≤ (Finset.Ioc (a / N) (b / N)).card := by
    refine Finset.card_le_card_of_injOn (fun k => k / N) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨⟨hak, hkb⟩, j, rfl⟩ := hk
      have hNj : N * j / N = j := by
        rw [Nat.mul_comm N j]
        exact Nat.mul_div_left j h0N
      show N * j / N ∈ Finset.Ioc (a / N) (b / N)
      rw [hNj]
      have hak' : a < j * N := by rw [Nat.mul_comm]; exact hak
      have hkb' : j * N ≤ b := by rw [Nat.mul_comm]; exact hkb
      exact Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul h0N).mpr hak', (Nat.le_div_iff_mul_le h0N).mpr hkb'⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hx' := Nat.mul_div_cancel' hx.2
      have hy' := Nat.mul_div_cancel' hy.2
      have hxy' : x / N = y / N := hxy
      rw [← hx', ← hy', hxy']
  rw [Nat.card_Ioc] at key
  have hdle : a / N ≤ b / N := Nat.div_le_div_right hle
  have hAc : ((a / N : ℕ) : ℝ) ≤ (a : ℝ) / (N : ℝ) := Nat.cast_div_le
  have hBc : ((b / N : ℕ) : ℝ) ≤ (b : ℝ) / (N : ℝ) := Nat.cast_div_le
  have hsub : ((b / N - a / N : ℕ) : ℝ) ≤ (b : ℝ) / (N : ℝ) - (a : ℝ) / (N : ℝ) + 1 := by
    rw [Nat.cast_sub hdle]
    linarith
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hle
  calc (((Finset.Ioc a b).filter (fun k => N ∣ k)).card : ℝ)
      ≤ ((b / N - a / N : ℕ) : ℝ) := by exact_mod_cast key
    _ ≤ (b : ℝ) / (N : ℝ) - (a : ℝ) / (N : ℝ) + 1 := hsub
    _ = ((b - a : ℕ) : ℝ) / (N : ℝ) + 1 := by rw [hba]; ring

/-- The first reciprocal divisor moment, `Σ τ(n)/n ≤ H_N²`. -/
private theorem recip_moment_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ)) / (n : ℝ) ≤
      LeanLab.HeathBrown1985.Hn N ^ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ((n.divisors.card : ℝ)) / (n : ℝ) =
        ∑ a ∈ Finset.Icc 1 N, (if a ∣ n then (1 : ℝ) else 0) * (1 / (n : ℝ)) := by
    intro n hn
    rw [LeanLab.HeathBrown1985.divisors_eq_filter N n hn, ← Finset.sum_mul, Finset.sum_boole]
    ring
  have hstep : ∀ a ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc 1 N, (if a ∣ n then (1 : ℝ) else 0) * (1 / (n : ℝ))) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => a ∣ n), (1 / (n : ℝ)) := by
    intro a _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun n _ => by split_ifs <;> simp)
  calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ)) / (n : ℝ)
      = ∑ n ∈ Finset.Icc 1 N,
          ∑ a ∈ Finset.Icc 1 N, (if a ∣ n then (1 : ℝ) else 0) * (1 / (n : ℝ)) :=
        Finset.sum_congr rfl hterm
    _ = ∑ a ∈ Finset.Icc 1 N,
          ∑ n ∈ Finset.Icc 1 N, (if a ∣ n then (1 : ℝ) else 0) * (1 / (n : ℝ)) :=
        Finset.sum_comm
    _ = ∑ a ∈ Finset.Icc 1 N,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => a ∣ n), (1 / (n : ℝ)) :=
        Finset.sum_congr rfl hstep
    _ ≤ ∑ a ∈ Finset.Icc 1 N, LeanLab.HeathBrown1985.Hn N / (a : ℝ) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        simpa only [one_div] using LeanLab.HeathBrown1985.sum_inv_multiples_le N a ha1
    _ = LeanLab.HeathBrown1985.Hn N * LeanLab.HeathBrown1985.Hn N := by
        rw [show LeanLab.HeathBrown1985.Hn N = ∑ a ∈ Finset.Icc 1 N, (a : ℝ)⁻¹ from rfl]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by rw [div_eq_mul_inv])
    _ = LeanLab.HeathBrown1985.Hn N ^ 2 := by ring

/-- All reciprocal divisor moments, `Σ τ(n)^k/n ≤ H_N^(2^k)`. -/
private theorem recip_moment : ∀ (k : ℕ), 1 ≤ k → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ)) ^ k / (n : ℝ) ≤
      LeanLab.HeathBrown1985.Hn N ^ (2 ^ k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro N; simpa using recip_moment_one N
  | succ r hr ih =>
      intro N
      have h := d409b_reciprocal_step N r (2 ^ r)
        (fun M _ => ih M)
      convert h using 2
      rw [pow_succ]
      ring

/-- `Σ tau(n)^B/n` is at most a power of `log N`. -/
private theorem sum_tau_pow_div_le (B : ℝ) (hB : 0 ≤ B) (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, tau n ^ B / (n : ℝ) ≤ (2 * Real.log N) ^ (2 ^ ⌈B⌉₊) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three.le
  have hlogN : (1 : ℝ) ≤ Real.log N := hlog3.trans (Real.log_le_log (by norm_num) hNr)
  have hHn : LeanLab.HeathBrown1985.Hn N ≤ 2 * Real.log N := by
    have := LeanLab.HeathBrown1985.Hn_le N
    linarith
  rcases eq_or_lt_of_le hB with h0 | hpos
  · subst h0
    have hsum : ∑ n ∈ Finset.Icc 1 N, tau n ^ (0 : ℝ) / (n : ℝ) = LeanLab.HeathBrown1985.Hn N := by
      rw [show LeanLab.HeathBrown1985.Hn N = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ from rfl]
      exact Finset.sum_congr rfl (fun n _ => by rw [Real.rpow_zero, one_div])
    rw [hsum, show ⌈(0 : ℝ)⌉₊ = 0 from by simp, pow_zero, pow_one]
    exact hHn
  · have hk1 : 1 ≤ ⌈B⌉₊ := Nat.ceil_pos.mpr hpos
    have hBk : B ≤ ((⌈B⌉₊ : ℕ) : ℝ) := Nat.le_ceil B
    have hkey : ∀ n ∈ Finset.Icc 1 N, tau n ^ B / (n : ℝ) ≤ tau n ^ ⌈B⌉₊ / (n : ℝ) := by
      intro n hn
      have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
      have h := Real.rpow_le_rpow_of_exponent_le (tau_one_le hn1) hBk
      have h' := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (n : ℝ))
      simpa only [Real.rpow_natCast] using h'
    calc ∑ n ∈ Finset.Icc 1 N, tau n ^ B / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 N, tau n ^ ⌈B⌉₊ / (n : ℝ) := Finset.sum_le_sum hkey
      _ = ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ)) ^ ⌈B⌉₊ / (n : ℝ) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          simp only [tau, ArithmeticFunction.sigma_zero_apply]
      _ ≤ LeanLab.HeathBrown1985.Hn N ^ (2 ^ ⌈B⌉₊) := recip_moment ⌈B⌉₊ hk1 N
      _ ≤ (2 * Real.log N) ^ (2 ^ ⌈B⌉₊) :=
          pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg N) hHn _

/-- A power of `log` is dominated by `x^c` for any `c > 0`, with a constant. -/
private theorem pow_two_log_le_mul_rpow (e : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x → (2 * Real.log x) ^ e ≤ C * x ^ c := by
  rcases Nat.eq_zero_or_pos e with h0 | he
  · subst h0
    exact ⟨1, 1, one_pos, fun x hx => by
      rw [pow_zero, one_mul]
      exact Real.one_le_rpow hx hc.le⟩
  · have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
    have hc2 : (0 : ℝ) < c / 2 := by positivity
    have hr : (0 : ℝ) < c / (2 * (e : ℝ)) := by positivity
    set r : ℝ := c / (2 * (e : ℝ)) with hrdef
    set A : ℝ := 2 / r with hAdef
    have hApos : 0 < A := by positivity
    refine ⟨1, max 1 ((A ^ e) ^ (2 / c)), ?_, fun x hx => ?_⟩
    · positivity
    · have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hX : (A ^ e) ^ (2 / c) ≤ x := le_trans (le_max_right _ _) hx
      have hT : A ^ e ≤ x ^ (c / 2) := by
        calc A ^ e = ((A ^ e) ^ (2 / c)) ^ (c / 2) := by
              rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A ^ e),
                show 2 / c * (c / 2) = 1 by field_simp, Real.rpow_one]
          _ ≤ x ^ (c / 2) := Real.rpow_le_rpow (by positivity) hX hc2.le
      have hlog : 2 * Real.log x ≤ A * x ^ r := by
        have h := Real.log_le_rpow_div hx0.le hr
        have heq : A * x ^ r = 2 * (x ^ r / r) := by
          rw [hAdef]
          field_simp
        linarith
      have hlog0 : 0 ≤ 2 * Real.log x := by
        have := Real.log_nonneg hx1
        linarith
      calc (2 * Real.log x) ^ e ≤ (A * x ^ r) ^ e := pow_le_pow_left₀ hlog0 hlog e
        _ = A ^ e * (x ^ r) ^ e := by rw [mul_pow]
        _ = A ^ e * x ^ (c / 2) := by
            rw [← Real.rpow_natCast (x ^ r) e, ← Real.rpow_mul hx0.le,
              show r * (e : ℝ) = c / 2 by rw [hrdef]; field_simp]
        _ ≤ x ^ (c / 2) * x ^ (c / 2) := by
            refine mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hx0.le _)
        _ = 1 * x ^ c := by rw [one_mul, ← Real.rpow_add hx0]; congr 1; ring

/-- `c''_k` is bounded by the triple sum over `m`, `n` and the window divisors `d | P(w)`. -/
private theorem conv2E_le_triple (a b : ℕ → ℂ) (M N w γ : ℝ) (k : ℕ) :
    conv2E a b M N w γ k ≤
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (if m * n * d ∣ k then ‖a m‖ * ‖b n‖ else 0) := by
  have hpsi : ∀ l : ℕ, psiErr l w γ =
      ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
        (if d ∣ l then (1 : ℝ) else 0) := by
    intro l
    have hFil : (siftingProduct w).divisors.filter
        (fun d => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)
        = ((siftingProduct w).divisors.filter
            (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).filter (fun d => d ∣ l) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr (fun d _ => by tauto)
    rw [psiErr, hFil]
    exact (Finset.sum_boole (fun d => d ∣ l) _).symm
  have hcoin : ∀ m n : ℕ,
      (if m * n ∣ k then (‖a m‖ * ‖b n‖) * psiErr (k / (m * n)) w γ else 0)
      ≤ ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (if m * n * d ∣ k then ‖a m‖ * ‖b n‖ else 0) := by
    intro m n
    by_cases hd : m * n ∣ k
    · rw [if_pos hd, hpsi (k / (m * n)), Finset.mul_sum]
      have hpt : ∀ d ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (‖a m‖ * ‖b n‖) * (if d ∣ k / (m * n) then (1 : ℝ) else 0)
            ≤ (if m * n * d ∣ k then ‖a m‖ * ‖b n‖ else 0) := by
        intro d hdm
        by_cases hdk : d ∣ k / (m * n)
        · rw [if_pos hdk, if_pos ((Nat.dvd_div_iff_mul_dvd hd).mp hdk)]
          exact le_of_eq (mul_one _)
        · rw [if_neg hdk, mul_zero]
          split_ifs <;> positivity
      exact Finset.sum_le_sum hpt
    · rw [if_neg hd]
      exact Finset.sum_nonneg (fun d _ => by split_ifs <;> positivity)
  simp only [conv2E]
  exact Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hcoin m n))

/-- The one `tau(n)^B` reduction used for the coefficient hypothesis. -/
private theorem tau_rpow_mono_hyp {B : ℝ} {u : ℕ → ℂ} (hu : ∀ k, ‖u k‖ ≤ tau k ^ B) :
    ∀ k, ‖u k‖ ≤ tau k ^ max B 0 := by
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : tau 0 = 0 := by simp [tau]
    have h := hu 0
    rw [h0] at h ⊢
    exact h.trans (zero_rpow_le_max B)
  · exact (hu n).trans (Real.rpow_le_rpow_of_exponent_le (tau_one_le hn) (le_max_left B 0))

private theorem triple_mul_sum (s t u : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ a ∈ s, f a) * (∑ b ∈ t, g b) * (∑ c ∈ u, h c) =
      ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a * g b * h c := by
  have e1 : ∑ p ∈ s ×ˢ t, f p.1 * g p.2 = (∑ a ∈ s, f a) * (∑ b ∈ t, g b) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [← e1, Finset.sum_mul_sum, Finset.sum_product]

private theorem pair_mul_sum (s t : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ a ∈ s, f a) * (∑ b ∈ t, g b) = ∑ a ∈ s, ∑ b ∈ t, f a * g b := by
  rw [Finset.sum_mul_sum]

/-- The (4.13) sum chain: the double-prime sum over `I₁` is bounded by the main term built
from the window reciprocal sum plus the crude remainder. -/
private theorem err_rearrange_chain (a b : ℕ → ℂ) (Mv Nv w γ yv x : ℝ)
    (hx0 : 0 < x) (hγ1 : 1 ≤ γ) (hyv : 0 ≤ yv) :
    ∑ k ∈ Finset.Ioc ⌊x - yv⌋₊ ⌊x⌋₊, conv2E a b Mv Nv w γ k ≤
      yv * ((∑ m ∈ Finset.Ioc ⌊Mv⌋₊ ⌊2 * Mv⌋₊, ‖a m‖ / (m : ℝ)) *
              (∑ n ∈ Finset.Ioc ⌊Nv⌋₊ ⌊2 * Nv⌋₊, ‖b n‖ / (n : ℝ)) *
              (∑ d ∈ (siftingProduct w).divisors.filter
                (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (1 / (d : ℝ))))
        + 2 * ((∑ m ∈ Finset.Ioc ⌊Mv⌋₊ ⌊2 * Mv⌋₊, ‖a m‖) *
              (∑ n ∈ Finset.Ioc ⌊Nv⌋₊ ⌊2 * Nv⌋₊, ‖b n‖) *
              (((siftingProduct w).divisors.filter
                (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℝ)) := by
  set Im := Finset.Ioc ⌊Mv⌋₊ ⌊2 * Mv⌋₊
  set In := Finset.Ioc ⌊Nv⌋₊ ⌊2 * Nv⌋₊
  set D := (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)
  set I1 := Finset.Ioc ⌊x - yv⌋₊ ⌊x⌋₊
  set T := (Im ×ˢ In) ×ˢ D
  have hle_fl : ⌊x - yv⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hwidth : (((⌊x⌋₊ - ⌊x - yv⌋₊ : ℕ)) : ℝ) ≤ yv + 1 := by
    have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
    have h2 : x - yv - 1 < ((⌊x - yv⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    rw [Nat.cast_sub hle_fl]
    linarith
  have hs1 : ∑ k ∈ I1, conv2E a b Mv Nv w γ k
      ≤ ∑ k ∈ I1, ∑ t ∈ T,
          (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0) := by
    refine le_trans (Finset.sum_le_sum (fun k _ => conv2E_le_triple a b Mv Nv w γ k)) ?_
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [show T = (Im ×ˢ In) ×ˢ D from rfl, Finset.sum_product, Finset.sum_product]
  have hs2 : ∑ k ∈ I1, ∑ t ∈ T,
        (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0)
      = ∑ t ∈ T, ∑ k ∈ I1,
        (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0) :=
    Finset.sum_comm
  have hs3 : ∀ t ∈ T, ∑ k ∈ I1,
        (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0)
      = ‖a t.1.1‖ * ‖b t.1.2‖ *
        (((I1.filter (fun k => t.1.1 * t.1.2 * t.2 ∣ k)).card : ℕ) : ℝ) := by
    intro t _
    have hpt : ∀ k : ℕ, (if t.1.1 * t.1.2 * t.2 ∣ k then
          ‖a t.1.1‖ * ‖b t.1.2‖ else 0)
        = (‖a t.1.1‖ * ‖b t.1.2‖) *
          (if t.1.1 * t.1.2 * t.2 ∣ k then (1 : ℝ) else 0) := fun k => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k)]
    rw [← Finset.mul_sum]
    rw [Finset.sum_boole (R := ℝ)]
  have hs4 : ∀ t ∈ T, (((I1.filter (fun k => t.1.1 * t.1.2 * t.2 ∣ k)).card : ℕ) : ℝ)
      ≤ yv / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 2 := by
    intro t ht
    obtain ⟨hpair, hd⟩ := Finset.mem_product.mp ht
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpair
    have hm1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hn1 : 1 ≤ t.1.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hd1 : 1 ≤ t.2 := by
      have h := (Finset.mem_filter.mp hd).2.1
      have h2 : (1 : ℝ) ≤ ((t.2 : ℕ) : ℝ) := le_trans hγ1 h
      exact_mod_cast h2
    have hN1 : 1 ≤ t.1.1 * t.1.2 * t.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hcast : ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) =
        ((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ) := by push_cast; ring
    have hNpos : (0 : ℝ) < ((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ) := by
      rw [← hcast]; exact_mod_cast hN1
    have hc := card_multiples_Ioc_le ⌊x - yv⌋₊ ⌊x⌋₊ (t.1.1 * t.1.2 * t.2) hle_fl hN1
    rw [hcast] at hc
    have hNge1 : (1 : ℝ) ≤ ((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ) := by
      rw [← hcast]
      exact_mod_cast hN1
    calc (((I1.filter (fun k => t.1.1 * t.1.2 * t.2 ∣ k)).card : ℕ) : ℝ)
        ≤ (((⌊x⌋₊ - ⌊x - yv⌋₊ : ℕ)) : ℝ) / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 1 := hc
      _ ≤ (yv + 1) / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 1 := by
          have h1 : (((⌊x⌋₊ - ⌊x - yv⌋₊ : ℕ)) : ℝ) / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ))
              ≤ (yv + 1) / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hwidth hNpos.le
          linarith
      _ ≤ yv / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 2 := by
          have hinv : 1 / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one hNpos]; exact hNge1
          have hEq : (yv + 1) / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ))
              = yv / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ))
                + 1 / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) := by
            rw [add_div]
          rw [hEq]
          linarith
  calc ∑ k ∈ I1, conv2E a b Mv Nv w γ k
      ≤ ∑ k ∈ I1, ∑ t ∈ T,
          (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0) := hs1
    _ = ∑ t ∈ T, ∑ k ∈ I1,
          (if t.1.1 * t.1.2 * t.2 ∣ k then ‖a t.1.1‖ * ‖b t.1.2‖ else 0) := hs2
    _ = ∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖ *
          (((I1.filter (fun k => t.1.1 * t.1.2 * t.2 ∣ k)).card : ℕ) : ℝ) :=
        Finset.sum_congr rfl hs3
    _ ≤ ∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖ *
          (yv / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 2) :=
        Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hs4 t ht) (by positivity))
    _ = yv * (∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖ /
          (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)))
        + 2 * (∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖) := by
        have h1 : ∀ t : (ℕ × ℕ) × ℕ,
            ‖a t.1.1‖ * ‖b t.1.2‖ *
              (yv / (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)) + 2)
              = yv * (‖a t.1.1‖ * ‖b t.1.2‖ /
                  (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)))
                + 2 * (‖a t.1.1‖ * ‖b t.1.2‖) := by
          intro t
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
        rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ = yv * ((∑ m ∈ Im, ‖a m‖ / (m : ℝ)) * (∑ n ∈ In, ‖b n‖ / (n : ℝ)) *
          (∑ d ∈ D, (1 / (d : ℝ)))) + 2 * ((∑ m ∈ Im, ‖a m‖) * (∑ n ∈ In, ‖b n‖) *
          ((D.card : ℕ) : ℝ)) := by
        have hf1 : (∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖ /
            (((t.1.1 : ℕ) : ℝ) * ((t.1.2 : ℕ) : ℝ) * ((t.2 : ℕ) : ℝ)))
            = ∑ m ∈ Im, ∑ n ∈ In, ∑ d ∈ D, (‖a m‖ / (m : ℝ)) * (‖b n‖ / (n : ℝ)) * (1 / (d : ℝ)) := by
          rw [show T = (Im ×ˢ In) ×ˢ D from rfl, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
            Finset.sum_congr rfl (fun d _ => ?_)))
          push_cast
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring
        have hf2 : (∑ t ∈ T, ‖a t.1.1‖ * ‖b t.1.2‖)
            = ∑ m ∈ Im, ∑ n ∈ In, ∑ d ∈ D, ‖a m‖ * ‖b n‖ * 1 := by
          rw [show T = (Im ×ˢ In) ×ˢ D from rfl, Finset.sum_product, Finset.sum_product]
          exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
            Finset.sum_congr rfl (fun d _ => by ring)))
        rw [hf1, hf2]
        have hDsum : ((D.card : ℕ) : ℝ) = ∑ d ∈ D, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hDsum]
        have hL1 : (∑ m ∈ Im, ∑ n ∈ In, ∑ d ∈ D,
              ‖a m‖ / (m : ℝ) * (‖b n‖ / (n : ℝ)) * (1 / (d : ℝ)))
            = ((∑ m ∈ Im, ‖a m‖ / (m : ℝ)) * (∑ n ∈ In, ‖b n‖ / (n : ℝ))) *
              (∑ d ∈ D, (1 / (d : ℝ))) := by
          rw [triple_mul_sum]
        have hL2 : (∑ m ∈ Im, ∑ n ∈ In, ∑ d ∈ D, ‖a m‖ * ‖b n‖ * 1)
            = ((∑ m ∈ Im, ‖a m‖) * (∑ n ∈ In, ‖b n‖)) * (∑ d ∈ D, (1 : ℝ)) := by
          rw [triple_mul_sum]
        rw [hL1, hL2]

/-- `(4.8)` gives `M ≤ x^0.55` and `N ≤ x^0.325`. -/
private theorem range48_bounds {x M N : ℝ} (hx : 1 ≤ x)
    (h : max (x ^ (0.45 : ℝ)) M * max (x ^ (0.225 : ℝ)) N ≤ x ^ (0.775 : ℝ)) :
    M ≤ x ^ (0.55 : ℝ) ∧ N ≤ x ^ (0.325 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ha : 0 < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hb : 0 < x ^ (0.225 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hA : max (x ^ (0.45 : ℝ)) M ≤ x ^ (0.55 : ℝ) := by
    have h1 : max (x ^ (0.45 : ℝ)) M
        ≤ x ^ (0.775 : ℝ) / max (x ^ (0.225 : ℝ)) N := by
      rw [le_div_iff₀ (lt_of_lt_of_le hb (le_max_left _ _))]
      exact h
    have h2 : x ^ (0.775 : ℝ) / max (x ^ (0.225 : ℝ)) N ≤ x ^ (0.775 : ℝ) / x ^ (0.225 : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hb
      exact le_max_left _ _
    have h3 : x ^ (0.775 : ℝ) / x ^ (0.225 : ℝ) = x ^ (0.55 : ℝ) := by
      rw [← Real.rpow_sub hx0]; norm_num
    linarith
  have hB : max (x ^ (0.225 : ℝ)) N ≤ x ^ (0.325 : ℝ) := by
    have h1 : max (x ^ (0.225 : ℝ)) N
        ≤ x ^ (0.775 : ℝ) / max (x ^ (0.45 : ℝ)) M := by
      rw [le_div_iff₀ (lt_of_lt_of_le ha (le_max_left _ _)),
        mul_comm (max (x ^ (0.225 : ℝ)) N)]
      exact h
    have h2 : x ^ (0.775 : ℝ) / max (x ^ (0.45 : ℝ)) M ≤ x ^ (0.775 : ℝ) / x ^ (0.45 : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) ha
      exact le_max_left _ _
    have h3 : x ^ (0.775 : ℝ) / x ^ (0.45 : ℝ) = x ^ (0.325 : ℝ) := by
      rw [← Real.rpow_sub hx0]; norm_num
    linarith
  exact ⟨le_trans (le_max_right _ _) hA, le_trans (le_max_right _ _) hB⟩

/-- From `x ≥ 256`, `x^0.45` already beats `6`. -/
private theorem six_le_rpow {x : ℝ} (hx : 256 ≤ x) : (6 : ℝ) ≤ x ^ (0.45 : ℝ) := by
  have h0 : (0 : ℝ) < x := by linarith
  have hbase : (6 : ℝ) ≤ (256 : ℝ) ^ (0.45 : ℝ) := by
    have e : (256 : ℝ) ^ (0.45 : ℝ) = ((2 : ℝ) ^ 8) ^ (0.45 : ℝ) := by norm_num
    rw [e, ← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (2 : ℝ) ^ ((8 : ℕ) * 0.45 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          norm_num
  calc (6 : ℝ) ≤ (256 : ℝ) ^ (0.45 : ℝ) := hbase
    _ ≤ x ^ (0.45 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)

/-- Under `x ≥ 256` the double range stays inside `[1, x]`. -/
private theorem two_mul_add_two_le {x M : ℝ} (hx : 256 ≤ x) (hM : M ≤ x ^ (0.55 : ℝ)) :
    2 * M + 2 ≤ x := by
  have h0 : (0 : ℝ) < x := by linarith
  have h1 : 2 * M + 2 ≤ 6 * max M 1 := by
    rcases le_total M 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : max M 1 ≤ max (x ^ (0.55 : ℝ)) 1 := max_le (le_trans hM (le_max_left _ _)) (le_max_right _ _)
  have h3 : max (x ^ (0.55 : ℝ)) 1 = x ^ (0.55 : ℝ) :=
    max_eq_left (Real.one_le_rpow (by linarith) (by norm_num))
  have h4 : 6 * x ^ (0.55 : ℝ) ≤ x := by
    have h6 := six_le_rpow hx
    have e : x ^ (0.55 : ℝ) = x / x ^ (0.45 : ℝ) := by
      rw [show (0.55 : ℝ) = 1 - 0.45 by norm_num, Real.rpow_sub h0, Real.rpow_one]
    rw [e, mul_div_assoc']
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h0 _)]
    calc 6 * x ≤ x ^ (0.45 : ℝ) * x := mul_le_mul_of_nonneg_right h6 h0.le
      _ = x * x ^ (0.45 : ℝ) := by ring
  linarith

/-- A finite set of naturals below `c` has at most `c + 1` elements. -/
private theorem card_nat_le_succ {s : Finset ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d ∈ s, (d : ℝ) < c) : ((s.card : ℕ) : ℝ) ≤ c + 1 := by
  have hsub : s ⊆ Finset.range (⌊c⌋₊ + 1) := by
    intro d hd
    have h1 : (d : ℝ) < c := h d hd
    have h2 : d ≤ ⌊c⌋₊ := Nat.le_floor (le_of_lt h1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2)
  have hcard : s.card ≤ ⌊c⌋₊ + 1 := by
    simpa using Finset.card_le_card hsub
  have h3 : ((⌊c⌋₊ : ℕ) : ℝ) ≤ c := Nat.floor_le hc
  have h4 : ((s.card : ℕ) : ℝ) ≤ ((⌊c⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have h5 : ((⌊c⌋₊ + 1 : ℕ) : ℝ) = ((⌊c⌋₊ : ℕ) : ℝ) + 1 := by push_cast; ring
  linarith

/-- The reciprocal divisor sum over `m ~ M` at most a power of `log x`, the input `(4.13)`
needs. -/
private theorem recip_sum_le_logpow (B : ℝ) (hB : 0 ≤ B) (u : ℕ → ℂ) (M x : ℝ)
    (hu : ∀ n, ‖u n‖ ≤ tau n ^ B) (hx3 : 3 ≤ x) (hM : 2 * M + 2 ≤ x) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖ / (m : ℝ) ≤ (2 * Real.log x) ^ (2 ^ ⌈B⌉₊) := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx3)
  have hsub : Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
    have h3 : ⌊2 * M⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, le_trans h2 h3⟩
  have hposm : (0 : ℝ) < ((⌊x⌋₊ : ℕ) : ℝ) := by
    have : (3 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN3
    linarith
  calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖ / (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, tau m ^ B / (m : ℝ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)) ?_
        exact Finset.sum_le_sum (fun m _ => div_le_div_of_nonneg_right (hu m) (by positivity))
    _ ≤ (2 * Real.log ((⌊x⌋₊ : ℕ) : ℝ)) ^ (2 ^ ⌈B⌉₊) := sum_tau_pow_div_le B hB ⌊x⌋₊ hN3
    _ ≤ (2 * Real.log x) ^ (2 ^ ⌈B⌉₊) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h := Real.log_le_log hposm (Nat.floor_le hx0.le)
        linarith

/-- A sum of norms over `m ~ M` is at most `max (2M+2) 0` times the reciprocal sum. -/
private theorem norm_sum_le_max_div (M : ℝ) (u : ℕ → ℂ) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖ ≤
      max (2 * M + 2) 0 * ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖ / (m : ℝ) := by
  have hpt : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖
      ≤ max (2 * M + 2) 0 * (‖u m‖ / (m : ℝ)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
    have hm1 : 1 ≤ m := by omega
    have hmx : ((m : ℕ) : ℝ) ≤ max (2 * M + 2) 0 := by
      have hmM : ((m : ℕ) : ℝ) ≤ ((⌊2 * M⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
      have hpos : (0 : ℝ) ≤ 2 * M := by
        by_contra hneg
        push_neg at hneg
        have hz : ⌊2 * M⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hfl : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le hpos
      have hmax : 2 * M + 2 ≤ max (2 * M + 2) 0 := le_max_left _ _
      linarith
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    rw [mul_div_assoc']
    rw [le_div_iff₀ hm0]
    nlinarith [norm_nonneg (u m)]
  calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖
      ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, max (2 * M + 2) 0 * (‖u m‖ / (m : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = max (2 * M + 2) 0 * ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖u m‖ / (m : ℝ) := by
        rw [Finset.mul_sum]

/-- `y^(2^k) * y^(2^k) = y^(2^(k+1))` at natural exponents. -/
private theorem rpow_two_pow_sq (y : ℝ) (hy : 0 < y) (k : ℕ) :
    y ^ ((((2 : ℕ) ^ k : ℕ)) : ℝ) * y ^ ((((2 : ℕ) ^ k : ℕ)) : ℝ) =
      y ^ ((((2 : ℕ) ^ (k + 1) : ℕ)) : ℝ) := by
  rw [← Real.rpow_add hy]
  congr 1
  rw [pow_succ]
  push_cast
  ring

/-- The window `gamma <= d < gamma w` has at most `gamma w + 1` elements. -/
private theorem window_card_le (w γ : ℝ) (hγ : 1 ≤ γ) (hw : 0 ≤ w) :
    ((((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).card : ℕ) : ℝ) ≤ γ * w + 1 := by
  refine card_nat_le_succ (c := γ * w) (by nlinarith) (fun d hd => ?_)
  exact (Finset.mem_filter.mp hd).2.2

/-- `(2 log x)^(2^k)` in the `C * L(x)^e` shape. -/
private theorem logpow_eq (x : ℝ) (k : ℕ) :
    (2 * Real.log x) ^ (2 ^ k) =
      (2 : ℝ) ^ (2 ^ k) * L x ^ ((((2 : ℕ) ^ k : ℕ)) : ℝ) := by
  rw [mul_pow, L, Real.rpow_natCast]

/-- The main part of the swap: the two reciprocal sums become `Ca^2` times `y L^K S`. -/
private theorem main_bound_arith {y S SA SB Cp Kk Ks : ℝ}
    (hy : 0 ≤ y) (hS : 0 ≤ S) (hSA0 : 0 ≤ SA) (hSB0 : 0 ≤ SB)
    (hCp : 0 ≤ Cp) (hKk : 0 ≤ Kk)
    (hSA : SA ≤ Cp * Kk) (hSB : SB ≤ Cp * Kk) (hkk : Kk * Kk = Ks) :
    y * (SA * SB * S) ≤ (Cp * Cp) * (y * Ks * S) := by
  have h1 : SA * SB ≤ (Cp * Kk) * (Cp * Kk) := mul_le_mul hSA hSB hSB0 (by positivity)
  have h2 : (Cp * Kk) * (Cp * Kk) = Cp * Cp * Ks := by
    rw [show (Cp * Kk) * (Cp * Kk) = Cp * Cp * (Kk * Kk) by ring, hkk]
  calc y * (SA * SB * S) = y * ((SA * SB) * S) := by ring
    _ ≤ y * (((Cp * Kk) * (Cp * Kk)) * S) := by
        refine mul_le_mul_of_nonneg_left ?_ hy
        exact mul_le_mul h1 le_rfl hS (by positivity)
    _ = (Cp * Cp) * (y * Ks * S) := by rw [h2]; ring

/-- The remainder part of the swap, `(4.13)`: `2 * M * N * gamma w` is below `x^0.96`. -/
private theorem rem_bound_arith {x na nb a b pr cd C1 Ca LK ε : ℝ}
    (hx0 : 0 < x) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hna0 : 0 ≤ na) (hnb0 : 0 ≤ nb) (hcd0 : 0 ≤ cd)
    (hpr0 : 0 ≤ pr) (hC1 : 0 ≤ C1) (hCa : 0 ≤ Ca) (hLK : 0 ≤ LK)
    (hna : na ≤ a * pr) (hnb : nb ≤ b * pr)
    (hab : a * b ≤ 36 * x ^ (0.92 + 5 * ε / 8))
    (hcd2 : cd ≤ 2 * x ^ (ε / 8))
    (hpp : pr * pr = Ca * Ca * LK)
    (hlp : LK ≤ C1 * x ^ (0.96 - (0.92 + 6 * ε / 8))) :
    2 * (na * nb * cd) ≤ 144 * (Ca * Ca * C1) * x ^ (0.96 : ℝ) := by
  set X := x ^ (0.92 + 5 * ε / 8) with hX
  set Y := x ^ (ε / 8) with hY
  set D := x ^ (0.96 - (0.92 + 6 * ε / 8)) with hD
  have hX0 : 0 ≤ X := Real.rpow_nonneg hx0.le _
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hx0.le _
  have hab' : a * b ≤ 36 * X := hab
  have hcd2' : cd ≤ 2 * Y := hcd2
  have h1 : na * nb ≤ (a * pr) * (b * pr) := mul_le_mul hna hnb hnb0 (by positivity)
  have h2 : na * nb * cd ≤ ((a * pr) * (b * pr)) * (2 * Y) :=
    mul_le_mul h1 hcd2' hcd0 (by positivity)
  have h3 : (a * pr) * (b * pr) = (a * b) * (pr * pr) := by ring
  have h4 : (a * b) * (pr * pr) ≤ (36 * X) * (Ca * Ca * LK) := by
    rw [hpp]
    exact mul_le_mul hab' le_rfl (by positivity) (by positivity)
  have step1 : na * nb * cd ≤ (36 * X) * (Ca * Ca * LK) * (2 * Y) := by
    rw [h3] at h2
    exact h2.trans (mul_le_mul h4 le_rfl (by positivity) (by positivity))
  have step2 : 2 * (na * nb * cd) ≤ 2 * ((36 * X) * (Ca * Ca * LK) * (2 * Y)) :=
    mul_le_mul_of_nonneg_left step1 (by norm_num)
  have e1 : 2 * ((36 * X) * (Ca * Ca * LK) * (2 * Y)) = 144 * (Ca * Ca) * (LK * (X * Y)) := by
    ring
  have e2 : X * Y = x ^ (0.92 + 6 * ε / 8) := by
    rw [hX, hY, ← Real.rpow_add hx0]
    congr 1
    ring
  have e3 : D * x ^ (0.92 + 6 * ε / 8) = x ^ (0.96 : ℝ) := by
    rw [hD, ← Real.rpow_add hx0]
    congr 1
    ring
  have step3 : LK * (X * Y) ≤ (C1 * D) * x ^ (0.92 + 6 * ε / 8) := by
    rw [e2]
    exact mul_le_mul hlp le_rfl (by positivity) (by positivity)
  calc 2 * (na * nb * cd) ≤ 2 * ((36 * X) * (Ca * Ca * LK) * (2 * Y)) := step2
    _ = 144 * (Ca * Ca) * (LK * (X * Y)) := e1
    _ ≤ 144 * (Ca * Ca) * ((C1 * D) * x ^ (0.92 + 6 * ε / 8)) :=
        mul_le_mul_of_nonneg_left step3 (by positivity)
    _ = 144 * (Ca * Ca) * (C1 * x ^ (0.96 : ℝ)) := by
        rw [mul_assoc (C1) D (x ^ (0.92 + 6 * ε / 8)), ← e3]
    _ = 144 * (Ca * Ca * C1) * x ^ (0.96 : ℝ) := by ring

/-- The `Finset` monad image of the natural coercions is the image. -/
private theorem bind_pure_eq_image (s : Finset ℕ) :
    (s >>= fun k : ℕ => (pure ((k : ℝ)) : Finset ℝ)) = s.image (fun k : ℕ => (k : ℝ)) :=
  Finset.sup_singleton_apply s _

/-- The window sum of the statement, taken over the real coercions of the divisors, is the
sum over the divisors themselves. -/
private theorem window_sum_eq (s : Finset ℕ) (γ w : ℝ) :
    (∑ d ∈ (s >>= fun k : ℕ => (pure ((k : ℝ)) : Finset ℝ)).filter
        (fun d : ℝ => γ ≤ d ∧ d < γ * w), (1 / d))
      = ∑ d ∈ s.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (1 / (d : ℝ)) := by
  rw [bind_pure_eq_image, Finset.filter_image, Finset.sum_image]
  · intro a _ b _ h
    exact Nat.cast_injective h

/-- Proof helper: display (4.13), first inequality. HARD but elementary.
Swap the sums: the sum of c double prime over I1 is the sum over m, n and d | P(w) with
gamma at most d below gamma w of |a_m b_n| times the number of l with d | l and mnl in I1,
which is at most y1/(mnd) + 1. The main part gives y1 L^K times the reciprocal sum over d,
using sum over m ~ M of tau(m)^B / m at most L^K. The remainder is at most M N gamma w
times x^o(1), below x^0.96 under (4.8) or (4.9) once epsilon is small.
Non-vacuity: a = b = 0 makes the left side zero. -/
private theorem d409b_err_rearrange :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      ∃ C K X0 : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ x : ℝ, X0 ≤ x →
        ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤
            C * (y1 x * L x ^ K *
              ∑ d ∈ (siftingProduct (wof x)).divisors.filter
                (fun d => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ))
              + x ^ (0.96 : ℝ)) := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro ε hε hεle B a b M N ha hb hcond
  have hB0 : (0 : ℝ) ≤ max B 0 := le_max_right B 0
  set k : ℕ := ⌈max B 0⌉₊ with hkdef
  have hc1 : (0 : ℝ) < 0.96 - (0.92 + 6 * ε / 8) := by
    have : ε < 1 / 20 := hεle
    linarith
  obtain ⟨C1, X1, hC1pos, hC1⟩ := pow_two_log_le_mul_rpow (2 ^ (k + 1)) hc1
  obtain ⟨Xc, hXc⟩ := cutoff_inflation hε
  set Ca : ℝ := (2 : ℝ) ^ (2 ^ k) with hCadef
  have hCapos : 0 < Ca := by rw [hCadef]; positivity
  set Ke : ℝ := ((((2 : ℕ) ^ k : ℕ)) : ℝ) with hKedef
  have hKe0 : 0 ≤ Ke := by rw [hKedef]; positivity
  set K : ℝ := ((((2 : ℕ) ^ (k + 1) : ℕ)) : ℝ) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨Ca * Ca + 144 * (Ca * Ca) * C1, K, max (max X1 Xc) 256, by positivity, hK0, ?_⟩
  intro x hx
  rw [window_sum_eq (siftingProduct (wof x)).divisors (cutoff ε x) (wof x)]
  have hxX1 : X1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxXc : Xc ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx256 : (256 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hcx := hXc x hxXc
  have hγ1 : 1 ≤ cutoff ε x := le_trans (by norm_num) (le_max_left 2 _)
  have hw0 : 0 ≤ wof x := (Real.exp_pos _).le
  have hLx : L x = Real.log x := rfl
  have hL0 : (0 : ℝ) < L x := by rw [hLx]; exact Real.log_pos (by linarith)
  -- the two range bounds
  have hMle : M x ≤ x ^ (0.55 : ℝ) := by
    rcases hcond x with h | h
    · exact (range48_bounds hx1 h).1
    · have h2 : x ^ (0.46 + ε / 8) ≤ x ^ (0.55 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hε.le])
      linarith [le_max_left (M x) (N x)]
  have hNle : N x ≤ x ^ (0.55 : ℝ) := by
    rcases hcond x with h | h
    · exact (range48_bounds hx1 h).2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    · have h2 : x ^ (0.46 + ε / 8) ≤ x ^ (0.55 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hε.le])
      linarith [le_max_right (M x) (N x)]
  have h2M : 2 * M x + 2 ≤ x := two_mul_add_two_le hx256 hMle
  have h2N : 2 * N x + 2 ≤ x := two_mul_add_two_le hx256 hNle
  -- the two reciprocal divisor sums, at most `Ca * L^Ke`
  have ha' : ∀ n, ‖a x n‖ ≤ tau n ^ max B 0 := tau_rpow_mono_hyp (ha x)
  have hb' : ∀ n, ‖b x n‖ ≤ tau n ^ max B 0 := tau_rpow_mono_hyp (hb x)
  have hsumA : ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ) ≤ Ca * L x ^ Ke := by
    rw [hCadef, hKedef, ← logpow_eq x k]
    exact recip_sum_le_logpow (max B 0) hB0 (a x) (M x) x ha' (by linarith) h2M
  have hsumB : ∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ) ≤ Ca * L x ^ Ke := by
    rw [hCadef, hKedef, ← logpow_eq x k]
    exact recip_sum_le_logpow (max B 0) hB0 (b x) (N x) x hb' (by linarith) h2N
  have hnormA : ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖
      ≤ max (2 * M x + 2) 0 * (Ca * L x ^ Ke) := by
    refine (norm_sum_le_max_div (M x) (a x)).trans ?_
    exact mul_le_mul_of_nonneg_left hsumA (le_max_right _ _)
  have hnormB : ∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖
      ≤ max (2 * N x + 2) 0 * (Ca * L x ^ Ke) := by
    refine (norm_sum_le_max_div (N x) (b x)).trans ?_
    exact mul_le_mul_of_nonneg_left hsumB (le_max_right _ _)
  -- the window
  set D : Finset ℕ := (siftingProduct (wof x)).divisors.filter
      (fun d : ℕ => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x) with hDdef
  set S : ℝ := ∑ d ∈ D, (1 / (d : ℝ)) with hSdef
  set cd : ℝ := ((D.card : ℕ) : ℝ) with hcddef
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun d _ => by positivity)
  have hcd0 : 0 ≤ cd := by rw [hcddef]; positivity
  have hcard : cd ≤ cutoff ε x * wof x + 1 := by
    rw [hcddef, hDdef]
    exact window_card_le (wof x) (cutoff ε x) hγ1 hw0
  have hδw : cd ≤ 2 * x ^ (ε / 8) := by
    have h2 : (1 : ℝ) ≤ x ^ (ε / 8) := Real.one_le_rpow hx1 (by positivity)
    linarith [hcx.2]
  -- the joint range bound
  have hmaxMN : max (M x) 1 * max (N x) 1 ≤ x ^ (0.92 + 5 * ε / 8) := by
    have h1le : (1 : ℝ) ≤ x ^ (0.55 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h1le' : (1 : ℝ) ≤ x ^ (0.325 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h1le'' : (1 : ℝ) ≤ x ^ (0.46 + ε / 8) := Real.one_le_rpow hx1 (by positivity)
    have h0le : (0 : ℝ) ≤ max (N x) 1 := le_trans zero_le_one (le_max_right _ _)
    rcases hcond x with h | h
    · obtain ⟨hM48, hN48⟩ := range48_bounds hx1 h
      have hA : max (M x) 1 ≤ x ^ (0.55 : ℝ) := max_le (by linarith) h1le
      have hB : max (N x) 1 ≤ x ^ (0.325 : ℝ) := max_le (by linarith) h1le'
      have := mul_le_mul hA hB h0le (by positivity)
      refine this.trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    · have hM49 : M x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_left _ _) h
      have hN49 : N x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_right _ _) h
      have hA : max (M x) 1 ≤ x ^ (0.46 + ε / 8) := max_le (by linarith) h1le''
      have hB : max (N x) 1 ≤ x ^ (0.46 + ε / 8) := max_le (by linarith) h1le''
      have := mul_le_mul hA hB h0le (by positivity)
      refine this.trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hMN : max (2 * M x + 2) 0 * max (2 * N x + 2) 0 ≤ 36 * x ^ (0.92 + 5 * ε / 8) := by
    have h1 : max (2 * M x + 2) 0 ≤ 6 * max (M x) 1 := by
      refine max_le ?_ ?_
      · rcases le_total (M x) 1 with h | h
        · linarith [le_max_right (M x) 1]
        · linarith [le_max_left (M x) 1]
      · linarith [le_max_right (M x) 1]
    have h2 : max (2 * N x + 2) 0 ≤ 6 * max (N x) 1 := by
      refine max_le ?_ ?_
      · rcases le_total (N x) 1 with h | h
        · linarith [le_max_right (N x) 1]
        · linarith [le_max_left (N x) 1]
      · linarith [le_max_right (N x) 1]
    calc max (2 * M x + 2) 0 * max (2 * N x + 2) 0
        ≤ (6 * max (M x) 1) * (6 * max (N x) 1) :=
          mul_le_mul h1 h2 (le_max_right _ _) (by positivity)
      _ = 36 * (max (M x) 1 * max (N x) 1) := by ring
      _ ≤ 36 * x ^ (0.92 + 5 * ε / 8) :=
          mul_le_mul_of_nonneg_left hmaxMN (by norm_num)
  -- the log power and the square of the per-factor bound
  have hlogpow : L x ^ K ≤ C1 * x ^ (0.96 - (0.92 + 6 * ε / 8)) := by
    have h0 : (0 : ℝ) ≤ L x := hL0.le
    have hle : L x ≤ 2 * Real.log x := by rw [hLx]; linarith
    have h1 : L x ^ K ≤ (2 * Real.log x) ^ (2 ^ (k + 1)) := by
      rw [hKdef, Real.rpow_natCast]
      exact pow_le_pow_left₀ h0 hle (2 ^ (k + 1))
    exact h1.trans (hC1 x hxX1)
  have hkk : L x ^ Ke * L x ^ Ke = L x ^ K := by
    rw [hKedef, hKdef, rpow_two_pow_sq (L x) hL0 k]
  have hpp : (Ca * L x ^ Ke) * (Ca * L x ^ Ke) = Ca * Ca * L x ^ K := by
    have h1 : (Ca * L x ^ Ke) * (Ca * L x ^ Ke) = Ca * Ca * (L x ^ Ke * L x ^ Ke) := by ring
    rw [h1, hkk]
  -- the chain and the two arithmetic bounds
  have hchain := err_rearrange_chain (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) (y1 x) x
    hx0 hγ1 (y1_pos hx0).le
  rw [← hDdef, ← hSdef, ← hcddef] at hchain
  have hmain : y1 x *
      ((∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
       (∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ)) * S)
      ≤ Ca * Ca * (y1 x * L x ^ K * S) :=
    main_bound_arith (y := y1 x) (S := S)
      (SA := ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ))
      (SB := ∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ))
      (Cp := Ca) (Kk := L x ^ Ke) (Ks := L x ^ K)
      (y1_pos hx0).le hSnn (by positivity) (by positivity) hCapos.le
      (Real.rpow_nonneg hL0.le Ke) hsumA hsumB hkk
  have hrem : 2 * ((∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
      (∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖) * cd)
      ≤ 144 * (Ca * Ca * C1) * x ^ (0.96 : ℝ) :=
    rem_bound_arith (x := x)
      (na := ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖)
      (nb := ∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)
      (a := max (2 * M x + 2) 0) (b := max (2 * N x + 2) 0)
      (pr := Ca * L x ^ Ke) (cd := cd) (C1 := C1) (Ca := Ca) (LK := L x ^ K)
      hx0 hε.le (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)
      hcd0 (mul_nonneg hCapos.le (Real.rpow_nonneg hL0.le Ke)) hC1pos.le hCapos.le
      (Real.rpow_nonneg hL0.le K)
      hnormA hnormB hMN hδw hpp hlogpow
  refine hchain.trans ?_
  have hY0 : (0 : ℝ) ≤ y1 x * L x ^ K * S :=
    mul_nonneg (mul_nonneg (y1_pos hx0).le (Real.rpow_nonneg hL0.le K)) hSnn
  have hZ0 : (0 : ℝ) ≤ x ^ (0.96 : ℝ) := by positivity
  calc y1 x *
      ((∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
       (∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ)) * S)
      + 2 * ((∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
        (∑ n ∈ Finset.Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖) * cd)
      ≤ Ca * Ca * (y1 x * L x ^ K * S) + 144 * (Ca * Ca * C1) * x ^ (0.96 : ℝ) :=
        add_le_add hmain hrem
    _ ≤ (Ca * Ca + 144 * (Ca * Ca) * C1) * (y1 x * L x ^ K * S + x ^ (0.96 : ℝ)) := by
        have hCA : (0 : ℝ) ≤ Ca * Ca := mul_nonneg hCapos.le hCapos.le
        have h144 : (0 : ℝ) ≤ 144 * (Ca * Ca) * C1 :=
          mul_nonneg (mul_nonneg (by norm_num) hCA) hC1pos.le
        have h1 : Ca * Ca ≤ Ca * Ca + 144 * (Ca * Ca) * C1 := by linarith
        have h2 : 144 * (Ca * Ca * C1) ≤ Ca * Ca + 144 * (Ca * Ca) * C1 := by linarith
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hY0)
          (mul_le_mul_of_nonneg_right h2 hZ0)

/-- A sum over the divisors of a product of coprime factors splits. -/
private theorem sum_divisors_mul_coprime {m n : ℕ} (h : m.Coprime n) (f : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, f d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image]
  · exact Finset.sum_product ..
  · exact fun x hx y hy hxy => h.mul_injOn_divisors hx hy hxy

/-- The divisor sum of `d^(-σ)` over a product of primes factorises over the primes. -/
private theorem sum_divisors_prod_rpow (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) (σ : ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (d : ℝ) ^ (-σ) = ∏ p ∈ S, (1 + (p : ℝ) ^ (-σ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have haP : a.Prime := hP a (mem_insert_self a S)
      have hSP : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      have hcop : a.Coprime (∏ p ∈ S, p) := by
        refine Nat.Coprime.prod_right (fun p hp => ?_)
        exact (Nat.coprime_primes haP (hSP p hp)).mpr (fun h => ha (h ▸ hp))
      rw [Finset.prod_insert ha, sum_divisors_mul_coprime hcop]
      have hpt : ∀ x ∈ a.divisors, ∀ y ∈ (∏ p ∈ S, p).divisors,
          (((x * y : ℕ) : ℝ) ^ (-σ)) = (x : ℝ) ^ (-σ) * (y : ℝ) ^ (-σ) := by
        intro x hx y hy
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      have hsplit : ∑ x ∈ a.divisors, ∑ y ∈ (∏ p ∈ S, p).divisors,
            (((x * y : ℕ) : ℝ) ^ (-σ)) =
          (∑ x ∈ a.divisors, (x : ℝ) ^ (-σ)) *
            (∑ y ∈ (∏ p ∈ S, p).divisors, (y : ℝ) ^ (-σ)) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun x hx =>
          Finset.sum_congr rfl (fun y hy => hpt x hx y hy))
      rw [hsplit, ih hSP]
      rw [Nat.Prime.divisors haP, Finset.sum_insert (by simp [show (1 : ℕ) ≠ a from haP.ne_one.symm]),
        Finset.sum_singleton, Nat.cast_one, Real.one_rpow, Finset.prod_insert ha]

/-- The Rankin step for the `(4.13)` window: the reciprocal sum over the divisors in
`[γ, γz)` is at most `γ^(σ-1)` times the full divisor sum. -/
private theorem window_le_rankin (z γ σ : ℝ) (hσ1 : σ ≤ 1) (hγ0 : 0 < γ) :
    ∑ d ∈ (siftingProduct z).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z), (1 / (d : ℝ))
      ≤ γ ^ (σ - 1) * ∏ p ∈ primesBelow z, (1 + (p : ℝ) ^ (-σ)) := by
  have hpt : ∀ d ∈ (siftingProduct z).divisors.filter
      (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z),
      (1 / (d : ℝ)) ≤ γ ^ (σ - 1) * (d : ℝ) ^ (-σ) := by
    intro d hd
    obtain ⟨hdmem, hge, _⟩ := Finset.mem_filter.mp hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hdmem
    have hexp : (d : ℝ) ^ (σ - 1) ≤ γ ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hγ0 hge (by linarith)
    calc (1 / (d : ℝ)) = (d : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ = (d : ℝ) ^ (-σ) * (d : ℝ) ^ (σ - 1) := by
          rw [← Real.rpow_add hd0, show -σ + (σ - 1) = (-1 : ℝ) by ring]
      _ ≤ (d : ℝ) ^ (-σ) * γ ^ (σ - 1) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hd0.le _)
      _ = γ ^ (σ - 1) * (d : ℝ) ^ (-σ) := by ring
  calc ∑ d ∈ (siftingProduct z).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z), (1 / (d : ℝ))
      ≤ ∑ d ∈ (siftingProduct z).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z), γ ^ (σ - 1) * (d : ℝ) ^ (-σ) :=
        Finset.sum_le_sum hpt
    _ = γ ^ (σ - 1) * ∑ d ∈ (siftingProduct z).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z), (d : ℝ) ^ (-σ) := by
        rw [Finset.mul_sum]
    _ ≤ γ ^ (σ - 1) * ∑ d ∈ (siftingProduct z).divisors, (d : ℝ) ^ (-σ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hγ0.le _)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro i _ _; positivity
    _ = γ ^ (σ - 1) * ∏ p ∈ primesBelow z, (1 + (p : ℝ) ^ (-σ)) := by
        rw [show siftingProduct z = ∏ p ∈ primesBelow z, p from rfl,
          sum_divisors_prod_rpow (primesBelow z) (fun p hp => (mem_primesBelow.mp hp).1) σ]

/-! ### The dyadic bound for the prime sum -/

/-- A dyadic block of the sieve primes is counted by `π`. -/
private theorem card_fiber_le_pi (w : ℝ) (j : ℕ) :
    ((primesBelow w).filter (fun p => Nat.log 2 p = j)).card ≤
      Nat.primeCounting (2 ^ (j + 1)) := by
  have hblocksub : ((primesBelow w).filter (fun p => Nat.log 2 p = j)) ⊆
      Nat.primesBelow (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hpw, hpj⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := (mem_primesBelow.mp hpw).1
    have hlt : p < 2 ^ (j + 1) := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rwa [hpj] at h
    exact Nat.mem_primesBelow.mpr ⟨hlt, hpp⟩
  have h1 : ((primesBelow w).filter (fun p => Nat.log 2 p = j)).card ≤
      (Nat.primesBelow (2 ^ (j + 1))).card := Finset.card_le_card hblocksub
  have h2 : (Nat.primesBelow (2 ^ (j + 1))).card ≤ Nat.primeCounting (2 ^ (j + 1)) := by
    have hsub : Nat.primesBelow (2 ^ (j + 1)) ⊆ Nat.primesBelow (2 ^ (j + 1) + 1) := by
      intro p hp
      obtain ⟨h1', h2'⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by omega, h2'⟩
    have hc := Finset.card_le_card hsub
    rwa [show Nat.primesBelow (2 ^ (j + 1) + 1) = Nat.primesLE (2 ^ (j + 1)) from rfl,
      Nat.primesLE_card_eq_primeCounting] at hc
  exact le_trans h1 h2

/-- One dyadic block of the prime sum. -/
private theorem fiber_sum_le (w σ : ℝ) (hσ0 : 0 ≤ σ) (j : ℕ) :
    ∑ p ∈ (primesBelow w).filter (fun p => Nat.log 2 p = j), (p : ℝ) ^ (-σ)
      ≤ (2 : ℝ) ^ (-(σ * (j : ℝ))) * ((Nat.primeCounting (2 ^ (j + 1)) : ℕ) : ℝ) := by
  have hpt : ∀ p ∈ (primesBelow w).filter (fun p => Nat.log 2 p = j),
      (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(σ * (j : ℝ))) := by
    intro p hp
    obtain ⟨hpw, hpj⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := (mem_primesBelow.mp hpw).1
    have h2 : 2 ^ j ≤ p := hpj ▸ Nat.pow_log_le_self 2 hpp.ne_zero
    have h2r : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hle : (p : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hpos h2r (by linarith)
    have hmul : ((2 : ℝ) ^ j) ^ (-σ) = (2 : ℝ) ^ (-(σ * (j : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (j : ℝ) * -σ = -(σ * (j : ℝ)) by ring]
    rw [hmul] at hle
    exact hle
  calc ∑ p ∈ (primesBelow w).filter (fun p => Nat.log 2 p = j), (p : ℝ) ^ (-σ)
      ≤ ∑ p ∈ (primesBelow w).filter (fun p => Nat.log 2 p = j),
          (2 : ℝ) ^ (-(σ * (j : ℝ))) := Finset.sum_le_sum hpt
    _ = (2 : ℝ) ^ (-(σ * (j : ℝ))) *
          (((primesBelow w).filter (fun p => Nat.log 2 p = j)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ (-(σ * (j : ℝ))) * ((Nat.primeCounting (2 ^ (j + 1)) : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        exact_mod_cast card_fiber_le_pi w j

/-- Chebyshev's explicit bound in the shape the dyadic sum needs. -/
private theorem pi_pow_two_le (j : ℕ) :
    (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤
      4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) + (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2) := by
  have hx1 : (1 : ℝ) < (2 : ℝ) ^ (j + 1) := by
    have h := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.zero_lt_succ j)
    simpa using h
  have h := Chebyshev.pi_le_log4_mul_div (x := (2 : ℝ) ^ (j + 1)) hx1
  have hxcast : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; ring
  have hfloor : ⌊(2 : ℝ) ^ (j + 1)⌋₊ = 2 ^ (j + 1) := by
    rw [← hxcast]; exact Nat.floor_natCast _
  rw [hfloor] at h
  have hlogsqrt : Real.log (Real.sqrt ((2 : ℝ) ^ (j + 1))) = ((j : ℝ) + 1) / 2 * Real.log 2 := by
    have hsq : Real.sqrt ((2 : ℝ) ^ (j + 1)) = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (j + 1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    push_cast
    ring
  rw [hlogsqrt] at h
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at h
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hfrac : 2 * Real.log 2 * (2 : ℝ) ^ (j + 1) / (((j : ℝ) + 1) / 2 * Real.log 2) =
      4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) := by
    field_simp
    ring
  rw [hfrac] at h
  have hsqrtval : Real.sqrt ((2 : ℝ) ^ (j + 1)) = (2 : ℝ) ^ (((j : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (j + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hsqrtval] at h
  have hexp : ((j : ℝ) + 1) / 2 = (j : ℝ) / 2 + 1 / 2 := by ring
  rw [hexp] at h
  exact h

/-- The main dyadic block sum: the `w^(1-σ) log log w` part. -/
private theorem sum_geom_part_le (J : ℕ) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ∑ j ∈ Finset.range J,
        (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))
      ≤ 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * (harmonic J : ℝ) := by
  have hharm : (harmonic J : ℝ) = ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹ := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Rat.cast_inv, Rat.cast_natCast]; push_cast; ring
  have hpt : ∀ j ∈ Finset.range J,
      (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))
        ≤ 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) / ((j : ℝ) + 1) := by
    intro j hj
    have hjJ : j ≤ J := by have := Finset.mem_range.mp hj; omega
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hcomb : (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1)) =
        8 * (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) := by
      have h1 : (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ (j + 1) =
          (2 : ℝ) ^ ((j : ℝ) * (1 - σ) + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      have h2 : (4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (1 - σ) + 1) =
          8 * (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
      calc (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1))
          = 4 * ((2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ (j + 1)) := by ring
        _ = 4 * (2 : ℝ) ^ ((j : ℝ) * (1 - σ) + 1) := by rw [h1]
        _ = 8 * (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) := h2
    have hmono : (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) ≤ (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hjJ' : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
      nlinarith
    calc (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))
        = ((2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1))) / ((j : ℝ) + 1) := by ring
      _ = 8 * (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) / ((j : ℝ) + 1) := by rw [hcomb]
      _ ≤ 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) / ((j : ℝ) + 1) := by gcongr
  calc ∑ j ∈ Finset.range J,
        (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.range J, 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) / ((j : ℝ) + 1) :=
        Finset.sum_le_sum hpt
    _ = 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    _ = 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * (harmonic J : ℝ) := by rw [hharm]

/-- The `sqrt` remainder of the dyadic block sum is bounded. -/
private theorem sum_sqrt_part_le (J : ℕ) (σ : ℝ) (hσ : 3 / 4 ≤ σ) :
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2) ≤ 12 := by
  set r : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) - σ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hrle : r ≤ 7 / 8 := by
    have hbase : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ 7 / 8 := by
      have hpow : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      have hcmp : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 ≤ (7 / 8) ^ 4 := by rw [hpow]; norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).mp hcmp
    calc r = (2 : ℝ) ^ ((1 / 2 : ℝ) - σ) := rfl
      _ ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          linarith
      _ ≤ 7 / 8 := hbase
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2) =
      Real.sqrt 2 * r ^ j := by
    intro j
    have h1 : (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2) =
        (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - σ) + 1 / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have h2 : (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - σ)) = r ^ j := by
      rw [hr, ← Real.rpow_natCast r j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow, h2]
    ring
  have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ (1 - r)⁻¹ := by
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · have h1r : (0 : ℝ) < 1 - r := by linarith
      simp only [hJ, Finset.range_zero, Finset.sum_empty]
      positivity
    · have hr1 : r ≠ 1 := by
        intro h; rw [h] at hrle; norm_num at hrle
      rw [geom_sum_eq hr1]
      have hrw : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
        have h1r : (1 : ℝ) - r ≠ 0 := by linarith
        have hr1' : r - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hrw]
      have h1r : (0 : ℝ) < 1 - r := by linarith
      have hgoal : (1 - r ^ J) / (1 - r) ≤ 1 / (1 - r) := by
        rw [div_le_div_iff_of_pos_right h1r]
        have : (0 : ℝ) ≤ r ^ J := by positivity
        linarith
      simpa [one_div] using hgoal
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h1r : (1 / 8 : ℝ) ≤ 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 8 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) h1r
    simpa using this
  calc ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2)
      = ∑ j ∈ Finset.range J, Real.sqrt 2 * r ^ j := Finset.sum_congr rfl fun j _ => hterm j
    _ = Real.sqrt 2 * ∑ j ∈ Finset.range J, r ^ j := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt 2 * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg 2)
    _ ≤ 12 := by nlinarith [hsqrt2, hinv, Real.sqrt_nonneg 2]

/-- The `w^(1-σ)` and harmonic factors of the dyadic sum. -/
private theorem geom_harm_le (w : ℝ) (J : ℕ) (σ : ℝ) (hw : 64 ≤ w) (hJ1 : 0 < J)
    (hJ : (2 : ℝ) ^ J ≤ 8 * w) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * (harmonic J : ℝ) + 12 ≤
      400 * w ^ (1 - σ) * (1 + Real.log (Real.log w)) := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogw : (4 : ℝ) ≤ Real.log w := by
    have h : Real.log 64 ≤ Real.log w := Real.log_le_log (by norm_num) hw
    have h64 : (4 : ℝ) ≤ Real.log 64 := by
      have e : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [e, Real.log_pow]; push_cast; linarith
    linarith
  have hloglog : (1 : ℝ) ≤ Real.log (Real.log w) := by
    have h : Real.log 4 ≤ Real.log (Real.log w) := Real.log_le_log (by norm_num) hlogw
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have e : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.log_pow]; push_cast; linarith
    linarith
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hJlog : (J : ℝ) * Real.log 2 ≤ Real.log 8 + Real.log w := by
    have h1 : Real.log ((2 : ℝ) ^ J) ≤ Real.log (8 * w) :=
      Real.log_le_log (by positivity) hJ
    rwa [← Real.rpow_natCast (2 : ℝ) J, Real.log_rpow (by norm_num),
      Real.log_mul (by norm_num) (ne_of_gt hw0)] at h1
  have hlog8 : Real.log 8 ≤ 3 := by
    have e : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [e, Real.log_pow]; push_cast; nlinarith
  have hJle : (J : ℝ) ≤ 4 * Real.log w := by
    have h1 : (J : ℝ) * 0.69 ≤ Real.log 8 + Real.log w := by
      calc (J : ℝ) * 0.69 ≤ (J : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hlog2) (le_of_lt hJpos)
        _ ≤ Real.log 8 + Real.log w := hJlog
    have h2 : Real.log 8 + Real.log w ≤ (7 / 4) * Real.log w := by linarith
    have h3 : (J : ℝ) * 0.69 ≤ (7 / 4) * Real.log w := le_trans h1 h2
    have h4 : (J : ℝ) ≤ (7 / 4) * Real.log w / 0.69 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.69)]; linarith
    have h5 : (7 / 4) * Real.log w / 0.69 ≤ 4 * Real.log w := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.69)]
      nlinarith
    linarith
  have hlogJ : Real.log (J : ℝ) ≤ Real.log 4 + Real.log (Real.log w) := by
    calc Real.log (J : ℝ) ≤ Real.log (4 * Real.log w) := Real.log_le_log hJpos hJle
      _ = Real.log 4 + Real.log (Real.log w) := Real.log_mul (by norm_num) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]; push_cast; nlinarith
  have hharm : (harmonic J : ℝ) ≤ 3 * (1 + Real.log (Real.log w)) := by
    have h := harmonic_le_one_add_log J
    linarith
  have hE : (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) ≤ 8 * w ^ (1 - σ) := by
    have hstep : (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) = ((2 : ℝ) ^ J) ^ (1 - σ) := by
      rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hstep]
    have h1 : ((2 : ℝ) ^ J) ^ (1 - σ) ≤ (8 * w) ^ (1 - σ) :=
      Real.rpow_le_rpow (by positivity) hJ (by linarith)
    have h2 : (8 * w) ^ (1 - σ) = (8 : ℝ) ^ (1 - σ) * w ^ (1 - σ) :=
      Real.mul_rpow (by norm_num) hw0.le
    have h3 : (8 : ℝ) ^ (1 - σ) ≤ 8 := by
      calc (8 : ℝ) ^ (1 - σ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := Real.rpow_one 8
    calc ((2 : ℝ) ^ J) ^ (1 - σ) ≤ (8 * w) ^ (1 - σ) := h1
      _ = (8 : ℝ) ^ (1 - σ) * w ^ (1 - σ) := h2
      _ ≤ 8 * w ^ (1 - σ) := by
          have hp := Real.rpow_nonneg hw0.le (1 - σ)
          nlinarith [h3, hp]
  have hwpow : (1 : ℝ) ≤ w ^ (1 - σ) := Real.one_le_rpow hw1 (by linarith)
  have hp0 : (0 : ℝ) ≤ w ^ (1 - σ) := Real.rpow_nonneg hw0.le (1 - σ)
  have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) := Real.rpow_nonneg (by norm_num) _
  have hh0 : (0 : ℝ) ≤ (harmonic J : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Rat.cast_inv, Rat.cast_natCast]
      positivity
  -- the three pieces
  have step1 : 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * (harmonic J : ℝ) ≤
      8 * (8 * w ^ (1 - σ)) * (3 * (1 + Real.log (Real.log w))) := by
    have hW : (0 : ℝ) ≤ 8 * w ^ (1 - σ) := by linarith
    have hH : (0 : ℝ) ≤ 3 * (1 + Real.log (Real.log w)) := by linarith
    have h1 : 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) ≤ 8 * (8 * w ^ (1 - σ)) := by linarith
    exact mul_le_mul h1 hharm hh0 (by linarith)
  have step2 : 8 * (8 * w ^ (1 - σ)) * (3 * (1 + Real.log (Real.log w))) + 12 ≤
      400 * w ^ (1 - σ) * (1 + Real.log (Real.log w)) := by
    have hlogW : (0 : ℝ) ≤ 1 + Real.log (Real.log w) := by linarith
    have h12 : (12 : ℝ) ≤ 12 * (w ^ (1 - σ) * (1 + Real.log (Real.log w))) := by
      nlinarith [mul_le_mul hwpow (le_refl (1 + Real.log (Real.log w))) hlogW hp0]
    nlinarith [h12, hp0, hlogW, hwpow]
  linarith [step1, step2]

/-- The prime sum on the sieve range: `Σ_{p < w} p^(-σ) ≪ w^(1-σ) log log w`. -/
private theorem sum_prime_rpow_le (w σ : ℝ) (hw : 64 ≤ w) (hσ34 : 3 / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∑ p ∈ primesBelow w, (p : ℝ) ^ (-σ) ≤
      400 * w ^ (1 - σ) * (1 + Real.log (Real.log w)) := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  set N : ℕ := ⌈w⌉₊ with hNdef
  set J : ℕ := Nat.log 2 N + 2 with hJdef
  have hNpos : 0 < N := by rw [hNdef]; exact Nat.ceil_pos.mpr hw0
  have hJ1 : 0 < J := by rw [hJdef]; omega
  have hpowJ : (2 : ℝ) ^ J ≤ 8 * w := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
    have h1' : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
    have h2 : (2 : ℝ) ^ J = 4 * (2 : ℝ) ^ (Nat.log 2 N) := by
      rw [hJdef, pow_add]; norm_num; ring
    have h3 : (N : ℝ) ≤ w + 1 := by
      rw [hNdef]; exact Nat.ceil_lt_add_one hw0.le |>.le
    rw [h2]
    nlinarith
  have hmaps : ∀ p ∈ primesBelow w, Nat.log 2 p ∈ Finset.range J := by
    intro p hp
    have hpw : (p : ℝ) < w := (mem_primesBelow.mp hp).2
    have hpN : p ≤ N := by rw [hNdef]; exact_mod_cast hpw.le.trans (Nat.le_ceil w)
    have hlog : Nat.log 2 p ≤ Nat.log 2 N := Nat.log_mono_right hpN
    simp only [Finset.mem_range, hJdef]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => (p : ℝ) ^ (-σ))]
  refine le_trans ?_ (geom_harm_le w J σ hw hJ1 hpowJ hσ0 hσ1)
  calc ∑ j ∈ Finset.range J,
        ∑ p ∈ (primesBelow w).filter (fun p => Nat.log 2 p = j), (p : ℝ) ^ (-σ)
      ≤ ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(σ * (j : ℝ))) *
          (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) + (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine (fiber_sum_le w σ hσ0 j).trans ?_
        exact mul_le_mul_of_nonneg_left (pi_pow_two_le j) (Real.rpow_nonneg (by norm_num) _)
    _ = (∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-(σ * (j : ℝ))) * (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) +
        ∑ j ∈ Finset.range J,
          (2 : ℝ) ^ (-(σ * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) / 2 + 1 / 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 8 * (2 : ℝ) ^ ((J : ℝ) * (1 - σ)) * (harmonic J : ℝ) + 12 :=
        add_le_add (sum_geom_part_le J σ hσ0 hσ1) (sum_sqrt_part_le J σ hσ34)

/-- `exp (K log u) * exp (-a u^(1/10))` decays faster than any power of `u`. -/
private theorem exp_domination (a K A : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hA : 0 < A) :
    ∃ X0 : ℝ, ∀ u : ℝ, X0 ≤ u →
      Real.exp (K * (1 + Real.log u)) * Real.exp (-(a * u ^ (1 / 10 : ℝ))) ≤
        Real.exp (-(A * Real.log u)) := by
  set c : ℝ := max 1 (40 * (K + A) / a) with hcdef
  refine ⟨max (Real.exp 1) (c ^ 20), fun u hu => ?_⟩
  have hu01 : Real.exp 1 ≤ u := (le_max_left _ _).trans hu
  have huc : c ^ 20 ≤ u := (le_max_right _ _).trans hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (Real.exp_pos 1) hu01
  have hu1 : (1 : ℝ) ≤ u := by
    have h2 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    linarith
  have hc1 : (1 : ℝ) ≤ c := le_max_left _ _
  have hcpos : (0 : ℝ) < c := by linarith
  have hcKA : 40 * (K + A) / a ≤ c := by rw [hcdef]; exact le_max_right _ _
  have hu20 : c ≤ u ^ (1 / 20 : ℝ) := by
    calc c = (c ^ 20) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_natCast c 20, ← Real.rpow_mul (le_of_lt hcpos)]
          norm_num
      _ ≤ u ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) huc (by norm_num)
  have hu20pos : (0 : ℝ) < u ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hu10pos : (0 : ℝ) < u ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hsplit : u ^ (1 / 10 : ℝ) = u ^ (1 / 20 : ℝ) * u ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have hlogu : Real.log u ≤ 20 * u ^ (1 / 20 : ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt hu0) (by norm_num : (0 : ℝ) < 1 / 20)
    calc Real.log u ≤ u ^ (1 / 20 : ℝ) / (1 / 20) := h
      _ = 20 * u ^ (1 / 20 : ℝ) := by ring
  have hKA0 : (0 : ℝ) ≤ K + A := by linarith
  have hstep2 : (K + A) * (20 * u ^ (1 / 20 : ℝ)) ≤ a / 2 * u ^ (1 / 10 : ℝ) := by
    have hg : 20 * (K + A) ≤ a / 2 * u ^ (1 / 20 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (le_trans hcKA hu20) (le_of_lt ha)
      have e : a * (40 * (K + A) / a) = 40 * (K + A) := by field_simp
      rw [e] at h
      linarith
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hg (le_of_lt hu20pos)]
  have hstep1 : (K + A) * Real.log u ≤ a / 2 * u ^ (1 / 10 : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogu hKA0).trans hstep2
  have hKle : K ≤ a / 2 * u ^ (1 / 10 : ℝ) := by
    have h1 : (1 : ℝ) ≤ u ^ (1 / 10 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h2 : (2 : ℝ) * K / a ≤ c ^ 2 := by
      have h3 : 2 * K ≤ 40 * (K + A) := by nlinarith
      have h4 : 2 * K / a ≤ 40 * (K + A) / a := by
        apply div_le_div_of_nonneg_right h3 (le_of_lt ha) |>.trans_eq rfl
      nlinarith [hc1]
    have h5 : (2 : ℝ) * K / a ≤ u ^ (1 / 10 : ℝ) := by
      have h6 : c ^ 2 ≤ u ^ (1 / 10 : ℝ) := by
        rw [hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hu20 (le_of_lt hu20pos), hu20]
      linarith
    rw [div_le_iff₀ ha] at h5
    linarith
  have hexp : K * (1 + Real.log u) - a * u ^ (1 / 10 : ℝ) ≤ -(A * Real.log u) := by
    nlinarith [hstep1, hKle]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp

#check @Real.exp_log
#check @Real.exp_nat_mul
#check @Real.rpow_def_of_pos

/-- `∏ (1 + f) ≤ exp (Σ f)` for nonnegative `f`. -/
private theorem prod_one_add_le_exp_sum (t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ t, 0 ≤ f p) :
    ∏ p ∈ t, (1 + f p) ≤ Real.exp (∑ p ∈ t, f p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : (0 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : ∀ p ∈ s, (0 : ℝ) ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
      have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
      have h2 : ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := ih hs0
      have h4 : (0 : ℝ) ≤ ∏ p ∈ s, (1 + f p) :=
        Finset.prod_nonneg (fun p hp => by linarith [hs0 p hp])
      calc (1 + f a) * ∏ p ∈ s, (1 + f p) ≤ Real.exp (f a) * Real.exp (∑ p ∈ s, f p) :=
            mul_le_mul h1 h2 h4 (Real.exp_pos _).le
        _ = Real.exp (f a + ∑ p ∈ s, f p) := (Real.exp_add _ _).symm

/-- Display (4.13), second inequality: the reciprocal sum over the `w`-smooth divisors in
`[gamma, gamma w)` is below any power of `L`. PROVED here from Mathlib alone, replacing the
cited Hildebrand smooth-number estimate: the Rankin step bounds the window by
`gamma^(sigma-1)` times the Euler product over the sieve primes, and the prime sum at
`sigma = 1 - 1/log w` is a dyadic split with Chebyshev's explicit bound on the prime counting
function, which gives `sum p^(-sigma) <= 400 w^(1-sigma)(1 + log log w)`. Non-vacuity: the sum
is nonnegative and the statement has content for every A. -/
private theorem d409b_hildebrand_tail (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 < A) :
    ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      ∑ d ∈ (siftingProduct (wof x)).divisors.filter
          (fun d => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ)) ≤
        C / L x ^ A := by
  obtain ⟨X1, hX1⟩ := exp_domination (ε / 12) (400 * Real.exp 1) A (by positivity)
    (by linarith [Real.exp_pos 1]) hA
  obtain ⟨Xc, hXc⟩ := cutoff_eventually_eq hε
  refine ⟨1, max Xc (max (Real.exp (max X1 0)) (Real.exp 100)), ?_⟩
  intro x hx
  rw [window_sum_eq (siftingProduct (wof x)).divisors (cutoff ε x) (wof x)]
  have hxXc : Xc ≤ x := (le_max_left _ _).trans hx
  have hxX1 : Real.exp (max X1 0) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxE : Real.exp 100 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 100) hxE
  have hL : L x = Real.log x := rfl
  have hlogX1 : X1 ≤ L x := by
    have h : Real.log (Real.exp (max X1 0)) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos _) hxX1
    rw [Real.log_exp] at h
    rw [hL]
    exact (le_max_left _ _).trans h
  have hlog100 : (100 : ℝ) ≤ L x := by
    have h : Real.log (Real.exp 100) ≤ Real.log x := Real.log_le_log (Real.exp_pos 100) hxE
    rw [Real.log_exp] at h
    rw [hL]
    exact h
  have hu1 : (1 : ℝ) ≤ L x := by linarith
  have hu0 : (0 : ℝ) < L x := by linarith
  set W : ℝ := (L x) ^ (9 / 10 : ℝ) with hWdef
  have hWpos : (0 : ℝ) < W := by
    rw [hWdef]; exact Real.rpow_pos_of_pos hu0 _
  have hlogw : Real.log (wof x) = W := by
    rw [wof, hWdef, hL, Real.log_exp]
  have hW10 : (10 : ℝ) ≤ W := by
    rw [hWdef]
    have h1 : (L x) ^ (1 / 2 : ℝ) ≤ (L x) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have h100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have h2 : (100 : ℝ) ^ (1 / 2 : ℝ) ≤ (L x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hlog100 (by norm_num)
    linarith
  have hw64 : (64 : ℝ) ≤ wof x := by
    have hlog64 : Real.log 64 ≤ W := by
      have e : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [e, Real.log_pow]; push_cast
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp W := Real.exp_le_exp.mpr hlog64
      _ = wof x := by rw [wof, hWdef, hL]
  set σ : ℝ := 1 - 1 / W with hσdef
  have hσ34 : (3 / 4 : ℝ) ≤ σ := by
    have h : 1 / W ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith)
    rw [hσdef]; linarith
  have hσ1 : σ ≤ 1 := by
    have h : (0 : ℝ) < 1 / W := by positivity
    rw [hσdef]; linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hγeq : cutoff ε x = x ^ (ε / 12) := hXc x hxXc
  have hγ0 : (0 : ℝ) < cutoff ε x := by
    rw [hγeq]; exact Real.rpow_pos_of_pos hx0 _
  have hrankin := window_le_rankin (wof x) (cutoff ε x) σ hσ1 hγ0
  -- the gain
  have hgain : (cutoff ε x) ^ (σ - 1) = Real.exp (-((ε / 12) * (L x) ^ (1 / 10 : ℝ))) := by
    rw [hγeq, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hlogg : Real.log (x ^ (ε / 12)) = (ε / 12) * L x := by
      rw [Real.log_rpow hx0, hL]
    rw [hlogg]
    have hσm : σ - 1 = -(1 / W) := by rw [hσdef]; ring
    have hkey : (1 / W) * L x = (L x) ^ (1 / 10 : ℝ) := by
      have h1 : (1 / W) * L x = (L x) ^ (1 : ℝ) / (L x) ^ (9 / 10 : ℝ) := by
        rw [hWdef, Real.rpow_one, one_div, div_eq_mul_inv]
        ring
      rw [h1, ← Real.rpow_sub hu0]
      congr 1
      norm_num
    rw [hσm, show (ε / 12 * L x) * -(1 / W) = -((ε / 12) * ((1 / W) * L x)) by ring,
      hkey]
  -- the window product
  have hprod : ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) ≤
      Real.exp (400 * Real.exp 1 * (1 + Real.log (L x))) := by
    have h1 : ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) ≤
        Real.exp (∑ p ∈ primesBelow (wof x), (p : ℝ) ^ (-σ)) :=
      prod_one_add_le_exp_sum _ _ (fun p _ => Real.rpow_nonneg (by positivity) _)
    have h3 : ∑ p ∈ primesBelow (wof x), (p : ℝ) ^ (-σ) ≤
        400 * (wof x) ^ (1 - σ) * (1 + Real.log (Real.log (wof x))) :=
      sum_prime_rpow_le (wof x) σ hw64 hσ34 hσ1
    have h4 : (wof x) ^ (1 - σ) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by positivity), hlogw]
      congr 1
      have h1m : 1 - σ = 1 / W := by rw [hσdef]; ring
      rw [h1m, one_div, mul_inv_cancel₀ (ne_of_gt hWpos)]
    have h5 : Real.log (Real.log (wof x)) ≤ Real.log (L x) := by
      rw [hlogw]
      have hWle : W ≤ L x := by
        rw [hWdef]
        calc (L x) ^ (9 / 10 : ℝ) ≤ (L x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
          _ = L x := Real.rpow_one (L x)
      exact Real.log_le_log hWpos hWle
    have hloglog0 : (0 : ℝ) ≤ Real.log (Real.log (wof x)) := by
      rw [hlogw]
      exact (Real.log_pos (by linarith)).le
    calc ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ))
        ≤ Real.exp (∑ p ∈ primesBelow (wof x), (p : ℝ) ^ (-σ)) := h1
      _ ≤ Real.exp (400 * (wof x) ^ (1 - σ) * (1 + Real.log (Real.log (wof x)))) :=
          Real.exp_le_exp.mpr h3
      _ ≤ Real.exp (400 * Real.exp 1 * (1 + Real.log (L x))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [h4]
          have h400 : (0 : ℝ) ≤ 400 * Real.exp 1 := by positivity
          nlinarith [h5]
  calc ∑ d ∈ (siftingProduct (wof x)).divisors.filter
        (fun d : ℕ => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ))
      ≤ (cutoff ε x) ^ (σ - 1) * ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) := hrankin
    _ = Real.exp (-((ε / 12) * (L x) ^ (1 / 10 : ℝ))) *
          ∏ p ∈ primesBelow (wof x), (1 + (p : ℝ) ^ (-σ)) := by rw [hgain]
    _ ≤ Real.exp (-((ε / 12) * (L x) ^ (1 / 10 : ℝ))) *
          Real.exp (400 * Real.exp 1 * (1 + Real.log (L x))) := by
        refine mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ ≤ Real.exp (-(A * Real.log (L x))) := by
        rw [mul_comm]
        exact hX1 (L x) hlogX1
    _ = 1 / L x ^ A := by
        have hLpos : (0 : ℝ) < L x := hu0
        rw [one_div, ← Real.rpow_neg hLpos.le, Real.rpow_def_of_pos hLpos]
        congr 1
        ring

/-- Proof helper: page 24, y1 x = x exp(-3 L^(1/3)) exceeds x^0.96 L^A for large x. MEDIUM.
Equivalent to 0.04 L x at least 3 L^(1/3) + A log L, a routine growth comparison.
Non-vacuity: a single eventual inequality, true for every A. -/
private theorem d409b_y1_dominates (A : ℝ) (hA : 0 < A) :
    ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → x ^ (0.96 : ℝ) ≤ y1 x / L x ^ A := by
  refine ⟨Real.exp ((25 * (3 + 2 * A)) ^ 2 + 1), fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x with hu
  have hu1 : (25 * (3 + 2 * A)) ^ 2 + 1 ≤ u := by
    rw [hu, Real.le_log_iff_exp_le hxpos]; exact hx
  have hupos : 0 < u := by nlinarith
  have hu1' : 1 ≤ u := by nlinarith
  have hL : L x = u := rfl
  -- key inequality on the log scale
  have hsq : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hupos _
  have hsq2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hupos]; norm_num
  have hlog : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hupos.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [show u ^ (1 / 2 : ℝ) / (1 / 2) = 2 * u ^ (1 / 2 : ℝ) by ring]
  have hthird : u ^ (1 / 3 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)
  have hbig : 25 * (3 + 2 * A) ≤ u ^ (1 / 2 : ℝ) := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ 25 * (3 + 2 * A) := by linarith
    have : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) < (25 * (3 + 2 * A)) ^ 2 := by
      rw [sq]; exact mul_self_lt_mul_self hsq.le h
    linarith
  have hkey : 0.96 * u + A * Real.log u ≤ u + -3 * u ^ (1 / 3 : ℝ) := by
    have h1 : (3 + 2 * A) * u ^ (1 / 2 : ℝ) ≤ 0.04 * u := by
      have := mul_le_mul_of_nonneg_right hbig hsq.le
      nlinarith
    nlinarith
  have hLA : 0 < L x ^ A := Real.rpow_pos_of_pos (by rw [hL]; exact hupos) _
  rw [le_div_iff₀ hLA]
  have e1 : x ^ (0.96 : ℝ) = Real.exp (0.96 * u) := by
    rw [Real.rpow_def_of_pos hxpos, hu, mul_comm]
  have e2 : L x ^ A = Real.exp (A * Real.log u) := by
    rw [hL, Real.rpow_def_of_pos hupos, mul_comm]
  have e3 : y1 x = Real.exp (u + -3 * u ^ (1 / 3 : ℝ)) := by
    rw [y1, Real.exp_add, Real.exp_log hxpos]
  rw [e1, e2, e3, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hkey


/-- Divisor count bounded by every positive power of `n` (transplanted from Akeno2026 Decomp86). -/
private theorem card_divisors_le_rpow_r4x9d {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let B : ℝ := 1 + 1 / (r - 1)
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [one_div_pos.mpr (sub_pos.mpr hr)]
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  have hlarge {p : ℕ} (hp : K ≤ p) : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity)
        (hK.trans (Nat.cast_le.mpr hp)) hε.le
  have hsmall (k : ℕ) : (k : ℝ) + 1 ≤ B * r ^ k := by
    have hk := k.cast_le_pow_div_sub hr
    have hpow : 1 ≤ r ^ k := one_le_pow₀ hr.le
    calc
      (k : ℝ) + 1 ≤ r ^ k / (r - 1) + r ^ k := add_le_add hk hpow
      _ = B * r ^ k := by dsimp [B]; ring
  let c : ℕ → ℝ := fun p => if p < K then B else 1
  have hc (p : ℕ) : 1 ≤ c p := by dsimp [c]; split_ifs <;> linarith
  have hfactor (p k : ℕ) (hp : p.Prime) :
      (k : ℝ) + 1 ≤ c p * ((p : ℝ) ^ k) ^ ε := by
    have hpe : r ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast hp.two_le) hε.le
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
    by_cases hpK : p < K
    · dsimp [c]
      rw [if_pos hpK]
      exact (hsmall k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hpe k) hB0.le)
    · dsimp [c]
      rw [if_neg hpK, one_mul]
      have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      exact hk.trans (pow_le_pow_left₀ (by norm_num) (hlarge (by omega)) k)
  refine ⟨B ^ K, pow_pos hB0 K, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (ne_of_gt hε)]
  have hprod : (∏ p ∈ n.primeFactors, c p) ≤ B ^ K := by
    calc
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < K), B := by
        simp [c, Finset.prod_ite]
      _ = B ^ (n.primeFactors.filter (fun p => p < K)).card := by simp
      _ ≤ B ^ K := pow_le_pow_right₀ hB (by
        have hh := Finset.card_le_card (show n.primeFactors.filter (fun p => p < K) ⊆
            Finset.range K from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        simpa using hh)
  have hpower : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p hp => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast (Nat.card_divisors hn)
    _ ≤ ∏ p ∈ n.primeFactors, c p * ((p : ℝ) ^ n.factorization p) ^ ε :=
      Finset.prod_le_prod₀ (fun p hp => by positivity)
        (fun p hp => hfactor p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpower]
    _ ≤ B ^ K * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- `tau n` is the divisor count, and inherits the power bound. -/
private theorem tau_eq_card_r4x9d (n : ℕ) : tau n = (n.divisors.card : ℝ) := by
  simp [tau, ArithmeticFunction.sigma_zero_apply]

private theorem tau_le_rpow_r4x9d {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, tau n ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨C, hC, hbd⟩ := card_divisors_le_rpow_r4x9d hδ
  exact ⟨C, hC, fun n => by rw [tau_eq_card_r4x9d]; exact hbd n⟩

/-- An even-cardinality finite set of positive naturals has a half-size subset whose
product squared is at most the whole product. -/
private theorem exists_half_subset_prod_sq_le_even_r4x9d (P : Finset ℕ)
    (hpos : ∀ p ∈ P, 0 < p) (heven : P.card = 2 * (P.card / 2)) :
    ∃ S ⊆ P, S.card = P.card / 2 ∧ (∏ p ∈ S, p) ^ 2 ≤ ∏ p ∈ P, p := by
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (show P.card / 2 ≤ P.card by omega)
  by_cases hle : (∏ p ∈ S, p) ^ 2 ≤ ∏ p ∈ P, p
  · exact ⟨S, hSsub, hScard, hle⟩
  · refine ⟨P \ S, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hSsub, hScard, heven]; omega
    · have hSpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => hpos p (hSsub hp))
      have hprod := Finset.prod_sdiff (f := fun p : ℕ => p) hSsub
      have hgt : (∏ p ∈ P, p) < (∏ p ∈ S, p) ^ 2 := lt_of_not_ge hle
      have hTS : (∏ p ∈ P \ S, p) < (∏ p ∈ S, p) := by
        apply (Nat.mul_lt_mul_right hSpos).mp
        calc (∏ p ∈ P \ S, p) * (∏ p ∈ S, p) = ∏ p ∈ P, p := hprod
          _ < (∏ p ∈ S, p) ^ 2 := hgt
          _ = (∏ p ∈ S, p) * (∏ p ∈ S, p) := by ring
      calc (∏ p ∈ P \ S, p) ^ 2 = (∏ p ∈ P \ S, p) * (∏ p ∈ P \ S, p) := by ring
        _ ≤ (∏ p ∈ P \ S, p) * (∏ p ∈ S, p) :=
            Nat.mul_le_mul_left _ hTS.le
        _ = ∏ p ∈ P, p := hprod

/-- A finite set of positive naturals has a half-size subset with product squared at
most the whole product. -/
private theorem exists_half_subset_prod_sq_le_r4x9d (P : Finset ℕ)
    (hpos : ∀ p ∈ P, 0 < p) :
    ∃ S ⊆ P, S.card = P.card / 2 ∧ (∏ p ∈ S, p) ^ 2 ≤ ∏ p ∈ P, p := by
  by_cases heven : P.card = 2 * (P.card / 2)
  · exact exists_half_subset_prod_sq_le_even_r4x9d P hpos heven
  · have hzero : P.card ≠ 0 := by
      intro h0; apply heven; simp [h0]
    have hmod : P.card % 2 = 1 := by
      have h1 := Nat.div_add_mod P.card 2
      have h2 : P.card % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    let P' := P.erase p0
    have hP'sub : P' ⊆ P := Finset.erase_subset _ _
    have hP'pos : ∀ p ∈ P', 0 < p := fun p hp => hpos p (hP'sub hp)
    have hP'card : P'.card = 2 * (P'.card / 2) := by
      rw [Finset.card_erase_of_mem hp0]
      omega
    obtain ⟨S, hSsub, hScard, hSprod⟩ :=
      exists_half_subset_prod_sq_le_even_r4x9d P' hP'pos hP'card
    have hScardP : S.card = P.card / 2 := by
      rw [hScard, show P'.card = P.card - 1 from Finset.card_erase_of_mem hp0]
      omega
    have hprodle : ∏ p ∈ P', p ≤ ∏ p ∈ P, p := by
      have hpe := Finset.prod_erase_mul P (fun x : ℕ => x) hp0
      have hp0ge : 1 ≤ p0 := hpos p0 hp0
      calc ∏ p ∈ P', p = (∏ p ∈ P', p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ P', p) * p0 := Nat.mul_le_mul_left _ hp0ge
        _ = ∏ p ∈ P, p := hpe
    exact ⟨S, hSsub.trans hP'sub, hScardP, hSprod.trans hprodle⟩

/-- Divisor count of a product of prime powers with distinct primes. -/
private theorem card_divisors_prod_prime_powers_r4x9d (S : Finset ℕ)
    (hP : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    (∏ p ∈ S, p ^ e p).divisors.card = ∏ p ∈ S, (e p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have haP : a.Prime := hP a (Finset.mem_insert_self a S)
      have hSP : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hbase : Nat.Coprime a (∏ p ∈ S, p ^ e p) := by
        refine Nat.Coprime.prod_right (fun p hp => ?_)
        exact ((Nat.coprime_primes haP (hSP p hp)).mpr (fun h => ha (h ▸ hp))).pow_right _
      have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ S, p ^ e p) := hbase.pow_left _
      rw [Finset.prod_insert ha, Nat.Coprime.card_divisors_mul hcop]
      have hcard_a : (a ^ e a).divisors.card = e a + 1 := by
        rw [Nat.divisors_prime_pow haP]
        simp
      rw [hcard_a, ih hSP, Finset.prod_insert ha]

/-- A small divisor carrying almost the whole divisor count: there is `d | n` with
`d * d ≤ n` and `tau n ≤ 2 * (tau d)^2`. -/
private theorem exists_small_divisor_tau_r4x9d (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ n.divisors.card ≤ 2 * (d.divisors.card) ^ 2 := by
  classical
  have hn_ne : n ≠ 0 := by omega
  let P : Finset ℕ := n.primeFactors
  let P1 : Finset ℕ := P.filter (fun p => n.factorization p = 1)
  let P2 : Finset ℕ := P.filter (fun p => 2 ≤ n.factorization p)
  have hprimeP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactor_pos : ∀ p ∈ P, 1 ≤ n.factorization p := by
    intro p hp
    have hpP : p.Prime := hprimeP p hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos := hpP.factorization_pos_of_dvd hn_ne hdvd
    omega
  have hPunion : P = P1 ∪ P2 := by
    ext p
    simp only [P1, P2, P, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have h1 := hfactor_pos p hp
      by_cases heq : n.factorization p = 1
      · exact Or.inl ⟨hp, heq⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hP1P2disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, Finset.mem_filter] at hp1
    simp only [P2, Finset.mem_filter] at hp2
    omega
  have hP1pos : ∀ p ∈ P1, 0 < p := by
    intro p hp
    simp only [P1, Finset.mem_filter] at hp
    exact (hprimeP p hp.1).pos
  obtain ⟨S, hSP1, hScard, hSprod⟩ := exists_half_subset_prod_sq_le_r4x9d P1 hP1pos
  have hSP : S ⊆ P := hSP1.trans (Finset.filter_subset _ _)
  have hSP2disj : Disjoint P2 S := by
    rw [Finset.disjoint_left]
    intro p hp2 hpS
    exact (Finset.disjoint_left.mp hP1P2disj) (hSP1 hpS) hp2
  let d2 : ℕ := ∏ p ∈ P2, p ^ (n.factorization p / 2)
  let d1 : ℕ := ∏ p ∈ S, p
  let d : ℕ := d2 * d1
  let e : ℕ → ℕ := fun p => if p ∈ P2 then n.factorization p / 2 else 1
  have hd_eq : d = ∏ p ∈ P2 ∪ S, p ^ e p := by
    have hunion : (∏ p ∈ P2 ∪ S, p ^ e p) =
        (∏ p ∈ P2, p ^ e p) * (∏ p ∈ S, p ^ e p) :=
      Finset.prod_union hSP2disj
    have h2 : (∏ p ∈ P2, p ^ e p) = d2 := by
      dsimp [d2]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp [e, hp]
    have h1 : (∏ p ∈ S, p ^ e p) = d1 := by
      dsimp [d1]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : p ∉ P2 := fun hp2mem => (Finset.disjoint_left.mp hSP2disj) hp2mem hp
      simp [e, hp2]
    rw [hunion, h2, h1]
  have hUsub : P2 ∪ S ⊆ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp2 | hpS
    · exact (Finset.mem_filter.mp hp2).1
    · exact hSP hpS
  have hdvd : d ∣ n := by
    rw [Nat.prod_primeFactors_pow_factorization hn_ne]
    rw [hd_eq]
    let e' : ℕ → ℕ := fun p => if p ∈ P2 ∪ S then e p else 0
    have hsubst : (∏ p ∈ P2 ∪ S, p ^ e p) = ∏ p ∈ P2 ∪ S, p ^ e' p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : e' p = e p := by
        dsimp [e']
        rw [if_pos hp]
      rw [h1]
    have heqprod : (∏ p ∈ P2 ∪ S, p ^ e p) = ∏ p ∈ P, p ^ e' p := by
      rw [hsubst]
      refine Finset.prod_subset hUsub ?_
      intro p hpP hpnotU
      have hz : e' p = 0 := by
        dsimp [e']
        rw [if_neg hpnotU]
      rw [hz, pow_zero]
    rw [heqprod]
    refine Finset.prod_dvd_prod_of_dvd (fun p => p ^ e' p)
      (fun p => p ^ n.factorization p) (fun p hp => ?_)
    have hpP := hp
    have hle : e' p ≤ n.factorization p := by
      by_cases hmem : p ∈ P2 ∪ S
      · rcases Finset.mem_union.mp hmem with hp2 | hpS
        · have hee : e' p = n.factorization p / 2 := by
            dsimp [e']
            rw [if_pos hmem]
            dsimp [e]
            rw [if_pos hp2]
          rw [hee]; exact Nat.div_le_self _ _
        · have hee : e' p = 1 := by
            have hp2 : p ∉ P2 := fun hp2mem => (Finset.disjoint_left.mp hSP2disj) hp2mem hpS
            have h1 : e' p = e p := by
              dsimp [e']; rw [if_pos hmem]
            have h2 : e p = 1 := by
              dsimp [e]; rw [if_neg hp2]
            rw [h1, h2]
          have hp1 := hSP1 hpS
          simp only [P1, Finset.mem_filter] at hp1
          rw [hee, hp1.2]
      · have hee : e' p = 0 := by
          dsimp [e']
          rw [if_neg hmem]
        rw [hee]
        exact Nat.zero_le _
    exact Nat.pow_dvd_pow p hle
  have hd2sq : d2 ^ 2 ≤ ∏ p ∈ P2, p ^ n.factorization p := by
    have hrew : d2 ^ 2 = ∏ p ∈ P2, (p ^ (n.factorization p / 2)) ^ 2 := by
      dsimp [d2]
      rw [Finset.prod_pow]
    rw [hrew]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hppos : 0 < p := (hprimeP p (Finset.mem_filter.mp hp).1).pos
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hppos (Nat.div_mul_le_self (n.factorization p) 2)
  have hd1sq : d1 ^ 2 ≤ ∏ p ∈ P1, p := by
    dsimp [d1]
    exact hSprod
  have hP1eq : (∏ p ∈ P1, p) = ∏ p ∈ P1, p ^ n.factorization p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    simp only [P1, Finset.mem_filter] at hp
    rw [hp.2, pow_one]
  have hdsq : d * d ≤ n := by
    have hsplit : (∏ p ∈ P, p ^ n.factorization p) =
        (∏ p ∈ P2, p ^ n.factorization p) * (∏ p ∈ P1, p ^ n.factorization p) := by
      conv_lhs => rw [hPunion, Finset.prod_union hP1P2disj]
      rw [mul_comm]
    rw [Nat.prod_primeFactors_pow_factorization hn_ne, hsplit, ← hP1eq]
    have hd_d : d * d = d2 ^ 2 * d1 ^ 2 := by dsimp [d]; ring
    rw [hd_d]
    exact Nat.mul_le_mul hd2sq hd1sq
  -- divisor count comparison
  have hUdisj : Disjoint P2 S := hSP2disj
  have hd_card_eq : d.divisors.card =
      (∏ p ∈ P2, (n.factorization p / 2 + 1)) * (∏ p ∈ S, (1 + 1)) := by
    rw [hd_eq]
    rw [card_divisors_prod_prime_powers_r4x9d (P2 ∪ S) ?_ e]
    · rw [Finset.prod_union hSP2disj]
      congr 1
      · refine Finset.prod_congr rfl (fun p hp => ?_)
        simp [e, hp]
      · refine Finset.prod_congr rfl (fun p hp => ?_)
        have hp2 : p ∉ P2 := fun hp2mem => (Finset.disjoint_left.mp hSP2disj) hp2mem hp
        simp [e, hp2]
    · intro p hp
      rcases Finset.mem_union.mp hp with hp2 | hpS
      · exact hprimeP p (Finset.mem_filter.mp hp2).1
      · exact hprimeP p (hSP hpS)
  have hn_card_eq : n.divisors.card =
      (∏ p ∈ P2, (n.factorization p + 1)) * (∏ p ∈ P1, (1 + 1)) := by
    rw [Nat.card_divisors hn_ne]
    change (∏ p ∈ P, (n.factorization p + 1)) =
      (∏ p ∈ P2, (n.factorization p + 1)) * (∏ p ∈ P1, (1 + 1))
    rw [hPunion, Finset.prod_union hP1P2disj, mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    simp only [P1, Finset.mem_filter] at hp
    rw [hp.2]
  have hA : (∏ p ∈ P2, (n.factorization p + 1)) ≤
      (∏ p ∈ P2, (n.factorization p / 2 + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod (fun p hp => ?_)
    set a := n.factorization p
    have ha : 2 ≤ a := (Finset.mem_filter.mp hp).2
    have hq : 1 ≤ a / 2 := by omega
    have hle : a ≤ 2 * (a / 2) + 1 := by
      have h := Nat.mod_lt a (by norm_num : 0 < 2)
      have h2 := Nat.div_add_mod a 2
      omega
    have h1 : a + 1 ≤ 2 * (a / 2 + 1) := by omega
    have h2 : 2 ≤ a / 2 + 1 := by omega
    have h3 : 2 * (a / 2 + 1) ≤ (a / 2 + 1) * (a / 2 + 1) := by
      nlinarith
    have h4 : (a / 2 + 1) * (a / 2 + 1) = (a / 2 + 1) ^ 2 := by ring
    exact h1.trans (h3.trans (le_of_eq h4))
  have hB : (∏ p ∈ P1, (1 + 1)) ≤ 2 * (∏ p ∈ S, (1 + 1)) ^ 2 := by
    have hP1card : (∏ p ∈ P1, (1 + 1)) = 2 ^ P1.card := by simp
    have hScard2 : (∏ p ∈ S, (1 + 1)) = 2 ^ S.card := by simp
    rw [hP1card, hScard2, hScard]
    have hle : P1.card ≤ 2 * (P1.card / 2) + 1 := by
      have h := Nat.mod_lt P1.card (by norm_num : 0 < 2)
      have h2 := Nat.div_add_mod P1.card 2
      omega
    calc 2 ^ P1.card ≤ 2 ^ (2 * (P1.card / 2) + 1) :=
          Nat.pow_le_pow_right (by norm_num) hle
      _ = (2 ^ (P1.card / 2)) ^ 2 * 2 := by
          rw [pow_succ]
          congr 1
          rw [show 2 * (P1.card / 2) = (P1.card / 2) * 2 by ring, pow_mul]
      _ = 2 * (2 ^ (P1.card / 2)) ^ 2 := by ring
  have hmul : n.divisors.card ≤
      2 * ((∏ p ∈ P2, (n.factorization p / 2 + 1)) *
        (∏ p ∈ S, (1 + 1))) ^ 2 := by
    rw [hn_card_eq]
    calc (∏ p ∈ P2, (n.factorization p + 1)) * (∏ p ∈ P1, (1 + 1))
        ≤ (∏ p ∈ P2, (n.factorization p / 2 + 1)) ^ 2 *
            (2 * (∏ p ∈ S, (1 + 1)) ^ 2) := Nat.mul_le_mul hA hB
      _ = 2 * ((∏ p ∈ P2, (n.factorization p / 2 + 1)) *
            (∏ p ∈ S, (1 + 1))) ^ 2 := by ring
  refine ⟨d, hdvd, hdsq, ?_⟩
  simpa [hd_card_eq] using hmul

/-- A divisor of a nonzero `k` has at most `tau k` divisors. -/
private theorem tau_le_of_dvd_r4x9d {m k : ℕ} (hk : k ≠ 0) (h : m ∣ k) : tau m ≤ tau k := by
  rw [tau_eq_card_r4x9d, tau_eq_card_r4x9d]
  exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk h)

/-- `tau m^B ≤ tau k^|B|` for `m | k`, `k ≠ 0`. -/
private theorem rpow_tau_le_of_dvd_r4x9d (B : ℝ) {m k : ℕ} (hk : k ≠ 0) (h : m ∣ k) :
    tau m ^ B ≤ tau k ^ |B| := by
  have hm : m ≠ 0 := by rintro rfl; exact hk (Nat.eq_zero_of_zero_dvd h)
  calc tau m ^ B ≤ tau m ^ |B| :=
        Real.rpow_le_rpow_of_exponent_le (tau_one_le (Nat.pos_of_ne_zero hm)) (le_abs_self B)
    _ ≤ tau k ^ |B| :=
        Real.rpow_le_rpow (by linarith [tau_one_le (Nat.pos_of_ne_zero hm)]) (tau_le_of_dvd_r4x9d hk h) (abs_nonneg B)

/-- Double sum over `m * n | k` bounded by `c * tau k^2`. -/
private theorem double_sum_dvd_le_r4x9d {k : ℕ} (hk : k ≠ 0) (S T : Finset ℕ)
    (f : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ m n, m * n ∣ k → f m n ≤ c) :
    ∑ m ∈ S, ∑ n ∈ T, (if m * n ∣ k then f m n else 0) ≤ c * tau k * tau k := by
  have hstep : ∀ m ∈ S, ∑ n ∈ T, (if m * n ∣ k then f m n else 0) ≤
      if m ∣ k then c * tau k else 0 := by
    intro m _
    by_cases hm : m ∣ k
    · rw [if_pos hm]
      calc ∑ n ∈ T, (if m * n ∣ k then f m n else 0)
          ≤ ∑ n ∈ T, (if n ∣ k then c else 0) := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hmn : m * n ∣ k
            · rw [if_pos hmn, if_pos (Dvd.dvd.trans (Dvd.intro_left m rfl) hmn)]
              exact hf m n hmn
            · rw [if_neg hmn]; split_ifs <;> linarith
        _ = ∑ n ∈ T.filter (· ∣ k), c := (Finset.sum_filter _ _).symm
        _ ≤ ∑ n ∈ k.divisors, c := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hc)
            intro n hn
            exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hn).2, hk⟩
        _ = c * tau k := by
            rw [Finset.sum_const, nsmul_eq_mul, tau_eq_card_r4x9d, mul_comm]
    · rw [if_neg hm]
      refine Finset.sum_eq_zero_iff_of_nonneg ?_ |>.mpr ?_ |>.le
      · intro n _; split_ifs with h
        · exact absurd (Dvd.dvd.trans (Dvd.intro n rfl) h) hm
        · exact le_rfl
      · intro n _; rw [if_neg]; exact fun h => hm (Dvd.dvd.trans (Dvd.intro n rfl) h)
  calc _ ≤ ∑ m ∈ S, (if m ∣ k then c * tau k else 0) := Finset.sum_le_sum hstep
    _ = ∑ m ∈ S.filter (· ∣ k), c * tau k := (Finset.sum_filter _ _).symm
    _ ≤ ∑ m ∈ k.divisors, c * tau k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
          have := tau_one_le (k := k) (by omega); positivity)
        intro n hn
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hn).2, hk⟩
    _ = c * tau k * tau k := by
        rw [Finset.sum_const, nsmul_eq_mul, tau_eq_card_r4x9d, mul_comm]

private theorem norm_psiTrunc_le_r4x9d (l : ℕ) (hl : l ≠ 0) (w γ : ℝ) :
    ‖psiTrunc l w γ‖ ≤ tau l := by
  unfold psiTrunc
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ d ∈ (siftingProduct w).divisors with d ∣ l ∧ (d : ℝ) < γ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ ≤ ∑ d ∈ l.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, hl⟩
    _ = tau l := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, tau_eq_card_r4x9d]

private theorem psiErr_le_r4x9d (l : ℕ) (hl : l ≠ 0) (w γ : ℝ) : psiErr l w γ ≤ tau l := by
  rw [psiErr, tau_eq_card_r4x9d]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro d hd
  simp only [Finset.mem_filter] at hd
  exact Nat.mem_divisors.mpr ⟨hd.2.1, hl⟩

private theorem rpow_combine_r4x9d {t : ℝ} (ht : 1 ≤ t) (B : ℝ) :
    t ^ |B| * t ^ |B| * t * t * t = t ^ (2 * |B| + 3) := by
  have ht0 : 0 < t := by linarith
  rw [show 2 * |B| + 3 = |B| + |B| + 1 + 1 + 1 by ring, Real.rpow_add ht0,
    Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]

private theorem div_dvd_ne_zero_r4x9d {k m n : ℕ} (hk : k ≠ 0) (h : m * n ∣ k) :
    k / (m * n) ∣ k ∧ k / (m * n) ≠ 0 :=
  ⟨Nat.div_dvd_of_dvd h, fun h0 => hk (by
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rw [h0] at h; exact Nat.eq_zero_of_zero_dvd h
    · exact absurd h0 (not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h)))⟩

private theorem conv2E_nonneg_r4x9d (a b : ℕ → ℂ) (M N w γ : ℝ) (k : ℕ) :
    0 ≤ conv2E a b M N w γ k := by
  unfold conv2E
  refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · have : 0 ≤ psiErr (k / (m * n)) w γ := by rw [psiErr]; positivity
    positivity
  · exact le_rfl

private theorem conv2E_pointwise_r4x9d (B : ℝ) (a b : ℕ → ℂ) (M N w γ : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ tau k ^ B) (hb : ∀ k, ‖b k‖ ≤ tau k ^ B)
    (k : ℕ) (hk : k ≠ 0) :
    conv2E a b M N w γ k ≤ tau k ^ (2 * |B| + 3) := by
  have ht := tau_one_le (k := k) (by omega)
  rw [← rpow_combine_r4x9d ht B]
  unfold conv2E
  have hstep := double_sum_dvd_le_r4x9d (k := k) hk
    (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (fun m n => ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ)
    (by positivity : (0 : ℝ) ≤ tau k ^ |B| * tau k ^ |B| * tau k) ?_
  · calc conv2E a b M N w γ k
        = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (if m * n ∣ k then ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ else 0) := by
          unfold conv2E
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
      _ ≤ (tau k ^ |B| * tau k ^ |B| * tau k) * tau k * tau k := hstep
      _ = tau k ^ |B| * tau k ^ |B| * tau k * tau k * tau k := by ring
  · intro m n hmn
    obtain ⟨hl, hl0⟩ := div_dvd_ne_zero_r4x9d hk hmn
    have hm : m ∣ k := (Dvd.intro n rfl).trans hmn
    have hn : n ∣ k := (Dvd.intro_left m rfl).trans hmn
    have h1 := (ha m).trans (rpow_tau_le_of_dvd_r4x9d B hk hm)
    have h2 := (hb n).trans (rpow_tau_le_of_dvd_r4x9d B hk hn)
    have h3 := (psiErr_le_r4x9d _ hl0 w γ).trans (tau_le_of_dvd_r4x9d hk hl)
    have hpsi : 0 ≤ psiErr (k / (m * n)) w γ := by rw [psiErr]; positivity
    have h0 : 0 ≤ tau k ^ |B| := Real.rpow_nonneg (by linarith) _
    calc ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ
        ≤ tau k ^ |B| * tau k ^ |B| * tau k := by gcongr

private theorem card_Ioc_floor_width_le_r4x9d {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    (((Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊).card : ℕ) : ℝ) ≤ H + 1 := by
  have hle : ⌊x - H⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x - H - 1 < ((⌊x - H⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor _
  rw [Nat.card_Ioc, Nat.cast_sub hle]
  linarith

private theorem card_multiples_Ioc_le_three_r4x9d {x H : ℝ} (hx : 0 ≤ x) (hH0 : 0 ≤ H)
    (d : ℕ) (hd : 1 ≤ d) (hdH : (d : ℝ) ≤ H) :
    (((Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊).filter (fun k : ℕ => d ∣ k)).card : ℝ) ≤
      3 * H / (d : ℝ) := by
  have hle : ⌊x - H⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hc := card_multiples_Ioc_le ⌊x - H⌋₊ ⌊x⌋₊ d hle hd
  have hw := card_Ioc_floor_width_le_r4x9d (x := x) (H := H) hx hH0
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hwle : (((⌊x⌋₊ - ⌊x - H⌋₊ : ℕ)) : ℝ) ≤ H + 1 := by
    have hcard : (Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊).card = ⌊x⌋₊ - ⌊x - H⌋₊ := Nat.card_Ioc ⌊x - H⌋₊ ⌊x⌋₊
    rw [hcard] at hw
    exact hw
  have hHd : 1 ≤ H / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]
    simpa using hdH
  calc (((Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊).filter (fun k : ℕ => d ∣ k)).card : ℝ)
      ≤ (((⌊x⌋₊ - ⌊x - H⌋₊ : ℕ)) : ℝ) / (d : ℝ) + 1 := hc
    _ ≤ (H + 1) / (d : ℝ) + 1 := by
        have := div_le_div_of_nonneg_right hwle hdpos.le
        linarith
    _ = H / (d : ℝ) + 1 / (d : ℝ) + 1 := by ring
    _ ≤ 3 * H / (d : ℝ) := by
        have hinv : 1 / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdpos]
          exact_mod_cast hd
        have : 3 * H / (d : ℝ) = 3 * (H / (d : ℝ)) := by ring
        rw [this]
        linarith

private theorem card_biUnion_le_sum_card_r4x9d {α β : Type*} [DecidableEq β]
    (D : Finset α) (A : α → Finset β) :
    (D.biUnion A).card ≤ ∑ d ∈ D, (A d).card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (Finset.card_union_le (A a) (s.biUnion A)).trans (Nat.add_le_add_left ih (A a).card)

private theorem conv2E_pos_imp_window_dvd_r4x9d (a b : ℕ → ℂ) (M N w γ : ℝ) (k : ℕ)
    (hk : 0 < conv2E a b M N w γ k) :
    ∃ d ∈ (siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), d ∣ k := by
  by_contra hno
  push_neg at hno
  have htri : 0 < ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (if m * n * d ∣ k then ‖a m‖ * ‖b n‖ else 0) :=
    lt_of_lt_of_le hk (conv2E_le_triple a b M N w γ k)
  have hzero : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (if m * n * d ∣ k then ‖a m‖ * ‖b n‖ else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ =>
      Finset.sum_eq_zero fun d hd => ?_
    have hnot : ¬ (m * n * d ∣ k) := by
      intro hdiv
      exact hno d hd (Dvd.dvd.trans (show d ∣ m * n * d from ⟨m * n, by ring⟩) hdiv)
    simp [hnot]
  rw [hzero] at htri
  exact lt_irrefl 0 htri

/-- Second moment of `tau` over an interval of length `H` above `sqrt x`. -/
private theorem interval_tau_moment_r4x9d (j : ℕ) (hj : 1 ≤ j) {x H : ℝ}
    (hx3 : 3 ≤ x) (hH0 : 0 ≤ H) (hHbig : x ≤ H * H) :
    ∑ k ∈ Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊, tau k ^ (((2 * j : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ (2 ^ (4 * j)) := by
  classical
  set I := Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊
  set Nx : ℕ := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hNx_ge3 : 3 ≤ Nx := Nat.le_floor hx3
  have hlogN_le : Real.log (Nx : ℝ) ≤ Real.log x := by
    have hNle : (Nx : ℝ) ≤ x := Nat.floor_le hx0.le
    have hNpos : (0 : ℝ) < (Nx : ℝ) := by exact_mod_cast (show 0 < Nx by omega)
    exact Real.log_le_log hNpos hNle
  have hbasele : (2 * Real.log (Nx : ℝ)) ^ (2 ^ (4 * j)) ≤
      (2 * Real.log x) ^ (2 ^ (4 * j)) := by
    have hN3 : (3 : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast hNx_ge3
    have hbn : 0 ≤ 2 * Real.log (Nx : ℝ) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (Nx : ℝ))
      linarith
    exact pow_le_pow_left₀ hbn (by linarith) _
  let f : ℕ → ℝ := fun d => tau d ^ (((4 * j : ℕ)) : ℝ)
  have hf_nonneg : ∀ d, 0 ≤ f d := by
    intro d
    dsimp [f]
    rw [tau_eq_card_r4x9d]
    exact Real.rpow_nonneg (by positivity) _
  have hstep : ∀ k ∈ I,
      tau k ^ (((2 * j : ℕ)) : ℝ) ≤
        (2 : ℝ) ^ (2 * j) *
          ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d := by
    intro k hk
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hk0 : k ≠ 0 := by omega
    obtain ⟨d0, hd0dvd, hd0sq, hd0card⟩ := exists_small_divisor_tau_r4x9d k hk1
    have hleR : (k.divisors.card : ℝ) ≤ 2 * (d0.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast hd0card
    have hpow : (k.divisors.card : ℝ) ^ (2 * j) ≤
        (2 : ℝ) ^ (2 * j) * (d0.divisors.card : ℝ) ^ (4 * j) := by
      have hcardn : (0 : ℝ) ≤ (k.divisors.card : ℝ) := by positivity
      calc (k.divisors.card : ℝ) ^ (2 * j)
          ≤ (2 * (d0.divisors.card : ℝ) ^ 2) ^ (2 * j) :=
              pow_le_pow_left₀ hcardn hleR _
        _ = (2 : ℝ) ^ (2 * j) * ((d0.divisors.card : ℝ) ^ 2) ^ (2 * j) := by
              rw [mul_pow]
        _ = (2 : ℝ) ^ (2 * j) * (d0.divisors.card : ℝ) ^ (4 * j) := by
              rw [← pow_mul]
              congr 2
              ring
    have htawk : tau k ^ (((2 * j : ℕ)) : ℝ) = (k.divisors.card : ℝ) ^ (2 * j) := by
      rw [Real.rpow_natCast, tau_eq_card_r4x9d]
    have htaud0 : tau d0 ^ (((4 * j : ℕ)) : ℝ) = (d0.divisors.card : ℝ) ^ (4 * j) := by
      rw [Real.rpow_natCast, tau_eq_card_r4x9d]
    have hmem : d0 ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd0dvd, hk0⟩, hd0sq⟩
    have hsingle : f d0 ≤ ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d := by
      refine Finset.single_le_sum (f := f) (fun d _ => hf_nonneg d) hmem
    have hd0f : f d0 = (d0.divisors.card : ℝ) ^ (4 * j) := by
      dsimp [f]
      exact htaud0
    calc tau k ^ (((2 * j : ℕ)) : ℝ)
        = (k.divisors.card : ℝ) ^ (2 * j) := htawk
      _ ≤ (2 : ℝ) ^ (2 * j) * (d0.divisors.card : ℝ) ^ (4 * j) := hpow
      _ = (2 : ℝ) ^ (2 * j) * f d0 := by rw [hd0f]
      _ ≤ (2 : ℝ) ^ (2 * j) *
            ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
  have hsum1 : ∑ k ∈ I, tau k ^ (((2 * j : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (2 * j) * ∑ k ∈ I,
        ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  let D : Finset ℕ := Finset.Icc 1 Nx
  have hsub : ∀ k ∈ I, k.divisors.filter (fun d : ℕ => d * d ≤ k) ⊆ D := by
    intro k hk d hd
    simp only [Finset.mem_filter] at hd
    have hdk : d ∣ k := (Nat.mem_divisors.mp hd.1).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd.1
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hdle : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk
    have hkN : k ≤ Nx := (Finset.mem_Ioc.mp hk).2
    exact Finset.mem_Icc.mpr ⟨hd1, hdle.trans hkN⟩
  have hinner_eq : ∀ k ∈ I,
      (∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d) =
        ∑ d ∈ D, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) := by
    intro k hk
    have hfilter_eq : D.filter (fun d : ℕ => d ∈ k.divisors ∧ d * d ≤ k) =
        k.divisors.filter (fun d : ℕ => d * d ≤ k) := by
      ext d
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hddiv, hdsq⟩
        exact ⟨hddiv, hdsq⟩
      · rintro ⟨hddiv, hdsq⟩
        exact ⟨hsub k hk (Finset.mem_filter.mpr ⟨hddiv, hdsq⟩), hddiv, hdsq⟩
    rw [← Finset.sum_filter, hfilter_eq]
  have hsum2 : ∑ k ∈ I,
        ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d =
      ∑ d ∈ D, ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) := by
    rw [Finset.sum_congr rfl hinner_eq]
    exact Finset.sum_comm
  have hinner_bound : ∀ d ∈ D,
      ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) ≤
        (3 * H / (d : ℝ)) * f d := by
    intro d hd
    by_cases hdH : (d : ℝ) ≤ H
    · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hset : ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) ≤
          ∑ k ∈ I, (if d ∣ k then f d else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        by_cases hcond : d ∈ k.divisors ∧ d * d ≤ k
        · rw [if_pos hcond]
          have hdk : d ∣ k := (Nat.mem_divisors.mp hcond.1).1
          rw [if_pos hdk]
        · rw [if_neg hcond]
          split_ifs
          · exact hf_nonneg d
          · exact le_rfl
      have hcount := card_multiples_Ioc_le_three_r4x9d (x := x) (H := H)
        hx0.le hH0 d hd1 hdH
      have hcount_le : ∑ k ∈ I, (if d ∣ k then f d else 0) ≤
          (3 * H / (d : ℝ)) * f d := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (hf_nonneg d)
      exact hset.trans hcount_le
    · have hHd : H < (d : ℝ) := lt_of_not_ge hdH
      have hdd_gt : x < (d : ℝ) * (d : ℝ) := by nlinarith
      have hzero : ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkN : k ≤ Nx := (Finset.mem_Ioc.mp hk).2
        have hk_le_x : (k : ℝ) ≤ x :=
          le_trans (by exact_mod_cast hkN) (Nat.floor_le hx0.le)
        have hnot : ¬ (d ∈ k.divisors ∧ d * d ≤ k) := by
          rintro ⟨_, hsq⟩
          have hsqR : ((d * d : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsq
          rw [Nat.cast_mul] at hsqR
          linarith
        rw [if_neg hnot]
      rw [hzero]
      exact mul_nonneg (by positivity) (hf_nonneg d)
  have hsum3 : ∑ d ∈ D, ∑ k ∈ I,
        (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) ≤
      (3 * H) * (2 * Real.log x) ^ (2 ^ (4 * j)) := by
    have hsum_le : ∑ d ∈ D, ∑ k ∈ I,
          (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) ≤
        ∑ d ∈ D, (3 * H / (d : ℝ)) * f d :=
      Finset.sum_le_sum hinner_bound
    have hrew : ∑ d ∈ D, (3 * H / (d : ℝ)) * f d =
        3 * H * ∑ d ∈ D, f d / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hDsub : D = Finset.Icc 1 Nx := rfl
    have hrecip : ∑ d ∈ D, f d / (d : ℝ) ≤
        (2 * Real.log (Nx : ℝ)) ^ (2 ^ (4 * j)) := by
      dsimp [f]
      have h := sum_tau_pow_div_le (((4 * j : ℕ)) : ℝ) (by positivity) Nx hNx_ge3
      have hceil : ⌈(((4 * j : ℕ)) : ℝ)⌉₊ = 4 * j := Nat.ceil_natCast _
      simpa only [hceil] using h
    have hDH : 0 ≤ 3 * H := by positivity
    calc ∑ d ∈ D, ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0)
        ≤ ∑ d ∈ D, (3 * H / (d : ℝ)) * f d := hsum_le
      _ = 3 * H * ∑ d ∈ D, f d / (d : ℝ) := hrew
      _ ≤ 3 * H * (2 * Real.log (Nx : ℝ)) ^ (2 ^ (4 * j)) :=
          mul_le_mul_of_nonneg_left hrecip hDH
      _ ≤ 3 * H * (2 * Real.log x) ^ (2 ^ (4 * j)) :=
          mul_le_mul_of_nonneg_left hbasele hDH
      _ = (3 * H) * (2 * Real.log x) ^ (2 ^ (4 * j)) := by ring
  calc ∑ k ∈ I, tau k ^ (((2 * j : ℕ)) : ℝ)
      ≤ (2 : ℝ) ^ (2 * j) * ∑ k ∈ I,
          ∑ d ∈ k.divisors.filter (fun d : ℕ => d * d ≤ k), f d := hsum1
    _ = (2 : ℝ) ^ (2 * j) * ∑ d ∈ D,
          ∑ k ∈ I, (if d ∈ k.divisors ∧ d * d ≤ k then f d else 0) := by rw [hsum2]
    _ ≤ (2 : ℝ) ^ (2 * j) * ((3 * H) * (2 * Real.log x) ^ (2 ^ (4 * j))) :=
        mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = (2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ (2 ^ (4 * j)) := by ring

/-- LEAF. OPEN. Page 26 display 4.10 and page 27 first paragraph.
This is the character transfer for the truncated coefficient family c prime only.
The missing MN below T0 case is retained in the range. No false large L leaf is used. -/
theorem truncated_transfer :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      Holds42 ε fun x k => conv2T (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k := by
  sorry


private theorem conv2E_short_sum_bound_r4x9d
    (ε : ℝ) (hε : 0 < ε) (hεs : ε < 1 / 20)
    (A : ℝ) (hA : 0 < A)
    (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ)
    (ha : ∀ x k, ‖a x k‖ ≤ tau k ^ B) (hb : ∀ x k, ‖b x k‖ ≤ tau k ^ B)
    (hcond : ∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) :
    ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X0 ≤ x → ∀ H : ℝ, 0 ≤ H → H ≤ x →
      ∑ k ∈ Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤
        C * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
  classical
  set B' : ℝ := 2 * |B| + 3 with hB'def
  have hB'pos : 0 < B' := by rw [hB'def]; positivity
  set j : ℕ := ⌈B'⌉₊ with hjdef
  have hj1 : 1 ≤ j := by
    have h0 : 0 < j := by
      rw [hjdef]
      exact Nat.ceil_pos.mpr hB'pos
    omega
  have hpoint_j : ∀ x k, k ≠ 0 →
      conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤ tau k ^ j := by
    intro x k hk
    have hkB' : conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤ tau k ^ B' :=
      conv2E_pointwise_r4x9d B (a x) (b x) (M x) (N x) (wof x) (cutoff ε x)
        (ha x) (hb x) k hk
    calc conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k
        ≤ tau k ^ B' := hkB'
      _ ≤ tau k ^ ((j : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (tau_one_le (by omega : 0 < k)) (Nat.le_ceil B')
      _ = tau k ^ j := Real.rpow_natCast _ _
  set δ : ℝ := ε / (24 * (j : ℝ)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨Cd, hCdpos, hCd⟩ := tau_le_rpow_r4x9d hδpos
  obtain ⟨Xc, hXc⟩ := cutoff_inflation hε
  set en : ℕ := 2 ^ (4 * j) with hend
  have h4jpos : 0 < 4 * j := by omega
  set em : ℕ := 2 ^ (4 * j - 1) with hem
  have hen_eq : en = 2 * em := by
    have h4 : 4 * j = (4 * j - 1) + 1 := by omega
    have hpow : 2 ^ (4 * j) = 2 ^ ((4 * j - 1) + 1) := congrArg (fun n => (2 : ℕ) ^ n) h4
    calc en = 2 ^ (4 * j) := rfl
      _ = 2 ^ ((4 * j - 1) + 1) := hpow
      _ = 2 ^ (4 * j - 1) * 2 := pow_succ _ _
      _ = 2 * em := by rw [hem]; ring
  set E : ℝ := (en : ℝ) with hEdef
  have hE_nonneg : 0 ≤ E := by rw [hEdef]; positivity
  obtain ⟨CtRaw, Xt, hCtRaw⟩ := d409b_hildebrand_tail ε hε (2 * A + E) (by linarith)
  set Ct : ℝ := max CtRaw 0 with hCtdef
  have hCt_nonneg : 0 ≤ Ct := le_max_right _ _
  set Cs : ℝ := 2 * Cd ^ j with hCsdef
  have hCs_nonneg : 0 ≤ Cs := by rw [hCsdef]; positivity
  set Cm : ℝ := Real.sqrt (9 * (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ en * Ct) with hCmdef
  have hCm_nonneg : 0 ≤ Cm := Real.sqrt_nonneg _
  refine ⟨Cs + Cm, max (max Xc Xt) 3, by positivity, ?_⟩
  intro x hx H hH0 hHx
  have hxXc : Xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxXt : Xt ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hLge1 : (1 : ℝ) ≤ L x := by
    have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three.le
    dsimp [L]
    exact hlog3.trans (Real.log_le_log (by norm_num) hx3)
  have hLpos : 0 < L x := by linarith
  set I := Finset.Ioc ⌊x - H⌋₊ ⌊x⌋₊ with hIdef
  set D : Finset ℕ := (siftingProduct (wof x)).divisors.filter
    (fun d : ℕ => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x) with hDdef
  set S : ℝ := ∑ d ∈ D, (1 / (d : ℝ)) with hSdef
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun d _ => by positivity)
  have hS_tail : S ≤ Ct / L x ^ (2 * A + E) := by
    have himg := Finset.filter_image (s := (siftingProduct (wof x)).divisors)
      (f := fun n : ℕ => (n : ℝ))
      (p := fun d : ℝ => cutoff ε x ≤ d ∧ d < cutoff ε x * wof x)
    have hconv : S = ∑ d ∈ (Finset.image (fun n : ℕ => (n : ℝ))
        (siftingProduct (wof x)).divisors).filter
          (fun d : ℝ => cutoff ε x ≤ d ∧ d < cutoff ε x * wof x), (1 / d) := by
      rw [hSdef, hDdef]
      calc (∑ d ∈ (siftingProduct (wof x)).divisors.filter
            (fun d : ℕ => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x),
              (1 / (d : ℝ)))
          = ∑ d ∈ ((siftingProduct (wof x)).divisors.filter
              (fun d : ℕ => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x)).image
                (fun n : ℕ => (n : ℝ)), (1 / d) := by
              exact (Finset.sum_image (g := fun n : ℕ => (n : ℝ))
                (f := fun d : ℝ => 1 / d)
                (fun a _ b _ h => by
                  change (a : ℝ) = (b : ℝ) at h
                  exact_mod_cast h)).symm
        _ = _ := by rw [himg]
    have hraw : S ≤ CtRaw / L x ^ (2 * A + E) := by
      rw [hconv]
      simpa [one_div] using hCtRaw x hxXt
    exact hraw.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hLpos.le _))
  let Efn : ℕ → ℝ := fun k =>
    conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k
  by_cases hHbig : x ≤ H * H
  · -- main case
    have hmom := interval_tau_moment_r4x9d j hj1 hx3 hH0 hHbig
    have hDleH : ∀ d ∈ D, (1 ≤ d) ∧ (d : ℝ) ≤ H := by
      intro d hd
      have hd' := hd
      simp only [hDdef, Finset.mem_filter] at hd'
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd'.1
      have hdlt : (d : ℝ) < cutoff ε x * wof x := hd'.2.2
      have hcx := hXc x hxXc
      have hle : (d : ℝ) ≤ x ^ (ε / 8) := le_trans hdlt.le hcx.2
      have hexp_le : x ^ (ε / 8) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hsqrt_le : Real.sqrt x ≤ H := by
        rw [Real.sqrt_le_iff]
        exact ⟨hH0, by simpa [sq] using hHbig⟩
      have hxhalf : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      exact ⟨hd1, by linarith⟩
    let supp := I.filter (fun k : ℕ => 0 < Efn k)
    have hE_nonneg : ∀ k, 0 ≤ Efn k := fun k => conv2E_nonneg_r4x9d _ _ _ _ _ _ k
    have hsum_supp : ∑ k ∈ supp, Efn k = ∑ k ∈ I, Efn k := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hknot
      have hnot : ¬ 0 < Efn k := by intro h; exact hknot (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hle : Efn k ≤ 0 := le_of_not_gt hnot
      linarith [hE_nonneg k]
    have hE2 : ∀ k ∈ supp, (Efn k) ^ 2 ≤ tau k ^ (((2 * j : ℕ)) : ℝ) := by
      intro k hk
      have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
      have hk0 : k ≠ 0 := by
        have := (Finset.mem_Ioc.mp hkI).1
        omega
      have h1 : Efn k ≤ tau k ^ j := hpoint_j x k hk0
      have hnn := hE_nonneg k
      calc (Efn k) ^ 2 ≤ (tau k ^ j) ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = tau k ^ (2 * j) := by
            conv_lhs => rw [← pow_mul]
            rw [show j * 2 = 2 * j by ring]
        _ = tau k ^ (((2 * j : ℕ)) : ℝ) := (Real.rpow_natCast (tau k) (2 * j)).symm
    have hM2 : ∑ k ∈ supp, (Efn k) ^ 2 ≤
        (2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ en := by
      calc ∑ k ∈ supp, (Efn k) ^ 2
          ≤ ∑ k ∈ supp, tau k ^ (((2 * j : ℕ)) : ℝ) := Finset.sum_le_sum hE2
        _ ≤ ∑ k ∈ I, tau k ^ (((2 * j : ℕ)) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro k _ _
            rw [tau_eq_card_r4x9d]
            exact Real.rpow_nonneg (by positivity) _
        _ ≤ (2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ en := by
            simpa [hend] using hmom
    let Awin : ℕ → Finset ℕ := fun d => I.filter (fun k : ℕ => d ∣ k)
    have hsupp_sub : supp ⊆ D.biUnion Awin := by
      intro k hk
      have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
      have hpos : 0 < Efn k := (Finset.mem_filter.mp hk).2
      obtain ⟨d, hdD, hdk⟩ := conv2E_pos_imp_window_dvd_r4x9d
        (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k hpos
      refine Finset.mem_biUnion.mpr ⟨d, hdD, ?_⟩
      exact Finset.mem_filter.mpr ⟨hkI, hdk⟩
    have hsupp_card : (supp.card : ℝ) ≤ 3 * H * S := by
      have h1 : supp.card ≤ ∑ d ∈ D, (Awin d).card :=
        (Finset.card_le_card hsupp_sub).trans (card_biUnion_le_sum_card_r4x9d D Awin)
      have h1R : (supp.card : ℝ) ≤ ((∑ d ∈ D, (Awin d).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h2 : ((∑ d ∈ D, (Awin d).card : ℕ) : ℝ) =
          ∑ d ∈ D, ((Awin d).card : ℝ) := by push_cast; rfl
      rw [h2] at h1R
      calc (supp.card : ℝ) ≤ ∑ d ∈ D, ((Awin d).card : ℝ) := h1R
        _ ≤ ∑ d ∈ D, 3 * H / (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hd1, hdH⟩ := hDleH d hd
            exact card_multiples_Ioc_le_three_r4x9d hx0.le hH0 d hd1 hdH
        _ = 3 * H * ∑ d ∈ D, 1 / (d : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
        _ = 3 * H * S := by rw [hSdef]
    have hsq : (∑ k ∈ supp, Efn k) ^ 2 ≤
        ((2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ en) * (3 * H * S) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq supp Efn (fun _ => (1 : ℝ))
      have hcs : (∑ k ∈ supp, Efn k) ^ 2 ≤
          (∑ k ∈ supp, (Efn k) ^ 2) * (supp.card : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using h
      refine hcs.trans ?_
      refine mul_le_mul hM2 hsupp_card ?_ ?_
      · exact_mod_cast Nat.zero_le supp.card
      · have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
        positivity
    have hbase_bound : (2 * Real.log x) ^ en * S ≤
        (2 : ℝ) ^ en * Ct / L x ^ (2 * A) := by
      have hbase_eq : (2 * Real.log x) ^ en = (2 : ℝ) ^ en * L x ^ en := by
        have hlogL : Real.log x = L x := rfl
        rw [hlogL, mul_pow]
      have hLpow_eq : L x ^ en = L x ^ E := by
        rw [hEdef, Real.rpow_natCast]
      calc (2 * Real.log x) ^ en * S
          = (2 : ℝ) ^ en * L x ^ E * S := by rw [hbase_eq, hLpow_eq]
        _ ≤ (2 : ℝ) ^ en * L x ^ E * (Ct / L x ^ (2 * A + E)) := by
            refine mul_le_mul_of_nonneg_left hS_tail ?_
            positivity
        _ = (2 : ℝ) ^ en * Ct / L x ^ (2 * A) := by
            rw [show 2 * A + E = 2 * A + E from rfl, Real.rpow_add hLpos]
            have h1 : (0 : ℝ) < L x ^ (2 * A) := Real.rpow_pos_of_pos hLpos _
            have h2 : (0 : ℝ) < L x ^ E := Real.rpow_pos_of_pos hLpos _
            field_simp [h1.ne', h2.ne']
    have hsq2 : (∑ k ∈ supp, Efn k) ^ 2 ≤ (Cm * (H / L x ^ A)) ^ 2 := by
      refine hsq.trans ?_
      have h23 : (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 := by
        rw [show 2 * j = j * 2 by ring, pow_mul]
      have h2e : (2 : ℝ) ^ en = ((2 : ℝ) ^ em) ^ 2 := by
        rw [hen_eq, show 2 * em = em * 2 by ring, pow_mul]
      calc ((2 : ℝ) ^ (2 * j) * (3 * H) * (2 * Real.log x) ^ en) * (3 * H * S)
          = ((2 : ℝ) ^ (2 * j)) * (3 * H) * ((2 * Real.log x) ^ en * S) * (3 * H) := by
              ring
        _ ≤ ((2 : ℝ) ^ (2 * j)) * (3 * H) *
              ((2 : ℝ) ^ en * Ct / L x ^ (2 * A)) * (3 * H) := by
              gcongr
        _ = (Cm * (H / L x ^ A)) ^ 2 := by
              rw [hCmdef, h23, h2e]
              have hsqrt : (Real.sqrt (9 * ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ em) ^ 2 * Ct)) ^ 2 =
                  9 * ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ em) ^ 2 * Ct :=
                Real.sq_sqrt (by positivity)
              have hL2 : (L x ^ A) ^ 2 = L x ^ (2 * A) := by
                rw [← Real.rpow_natCast (L x ^ A) 2, ← Real.rpow_mul hLpos.le]
                congr 1
                push_cast
                ring
              rw [mul_pow, div_pow, hsqrt, hL2]
              field_simp [Real.rpow_pos_of_pos hLpos (2 * A) |>.ne']
              ring
    have hsum_le : ∑ k ∈ supp, Efn k ≤ Cm * (H / L x ^ A) := by
      have hb_nonneg : 0 ≤ Cm * (H / L x ^ A) := by positivity
      have := le_of_sq_le_sq hsq2 hb_nonneg
      exact this
    have hsum_I : ∑ k ∈ I, Efn k ≤ Cm * (H / L x ^ A) := by rw [← hsum_supp]; exact hsum_le
    have hHterm : 0 ≤ H / L x ^ A := by positivity
    have hXterm : 0 ≤ x ^ (0.55 + 11 * ε / 12) := by positivity
    calc ∑ k ∈ I, Efn k ≤ Cm * (H / L x ^ A) := hsum_I
      _ ≤ (Cm) * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hCm_nonneg)
      _ ≤ (Cs + Cm) * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [hCs_nonneg]
  · -- small case
    have hHsmall : H * H < x := lt_of_not_ge hHbig
    have hHsqrt : H ≤ Real.sqrt x := by
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact le_of_lt hHsmall)
    have hδj : δ * (j : ℝ) = ε / 24 := by
      rw [hδdef]
      field_simp
    have hpt : ∀ k ∈ I,
        Efn k ≤ Cd ^ j * x ^ (ε / 24) := by
      intro k hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hkpos : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hklex : (k : ℝ) ≤ x := by
        have hkN : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
        exact le_trans (by exact_mod_cast hkN) (Nat.floor_le hx0.le)
      have h1 : Efn k ≤ tau k ^ j := hpoint_j x k hk0
      have h2 : tau k ^ j ≤ (Cd * (k : ℝ) ^ δ) ^ j :=
        pow_le_pow_left₀ (by rw [tau_eq_card_r4x9d]; positivity) (hCd k) j
      have h3 : (Cd * (k : ℝ) ^ δ) ^ j = Cd ^ j * ((k : ℝ) ^ δ) ^ j := by rw [mul_pow]
      have h4 : ((k : ℝ) ^ δ) ^ j = (k : ℝ) ^ (ε / 24) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ δ) j, ← Real.rpow_mul hkpos, hδj]
      have h5 : (k : ℝ) ^ (ε / 24) ≤ x ^ (ε / 24) :=
        Real.rpow_le_rpow hkpos hklex (by positivity)
      calc Efn k ≤ tau k ^ j := h1
        _ ≤ (Cd * (k : ℝ) ^ δ) ^ j := h2
        _ = Cd ^ j * ((k : ℝ) ^ δ) ^ j := h3
        _ = Cd ^ j * (k : ℝ) ^ (ε / 24) := by rw [h4]
        _ ≤ Cd ^ j * x ^ (ε / 24) := mul_le_mul_of_nonneg_left h5 (by positivity)
    have hcard := card_Ioc_floor_width_le_r4x9d hx0.le hH0
    have hsum : ∑ k ∈ I,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤
        (H + 1) * (Cd ^ j * x ^ (ε / 24)) := by
      calc ∑ k ∈ I, Efn k
          ≤ ∑ k ∈ I, (Cd ^ j * x ^ (ε / 24)) := Finset.sum_le_sum hpt
        _ = ((I.card : ℕ) : ℝ) * (Cd ^ j * x ^ (ε / 24)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (H + 1) * (Cd ^ j * x ^ (ε / 24)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have hHpow : H * x ^ (ε / 24) ≤ x ^ (0.55 + 11 * ε / 12) := by
      have hsqrtpow : Real.sqrt x * x ^ (ε / 24) = x ^ (1 / 2 + ε / 24 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      calc H * x ^ (ε / 24) ≤ Real.sqrt x * x ^ (ε / 24) :=
            mul_le_mul_of_nonneg_right hHsqrt (by positivity)
        _ = x ^ (1 / 2 + ε / 24 : ℝ) := hsqrtpow
        _ ≤ x ^ (0.55 + 11 * ε / 12) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hxpowle : x ^ (ε / 24) ≤ x ^ (0.55 + 11 * ε / 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hsum2 : (H + 1) * (Cd ^ j * x ^ (ε / 24)) ≤
        Cs * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
      have hterm : (H + 1) * x ^ (ε / 24) ≤
          2 * x ^ (0.55 + 11 * ε / 12) := by
        calc (H + 1) * x ^ (ε / 24) = H * x ^ (ε / 24) + x ^ (ε / 24) := by ring
          _ ≤ x ^ (0.55 + 11 * ε / 12) + x ^ (0.55 + 11 * ε / 12) :=
              add_le_add hHpow hxpowle
          _ = 2 * x ^ (0.55 + 11 * ε / 12) := by ring
      have hCdjnonneg : 0 ≤ Cd ^ j := by positivity
      have h1 : (H + 1) * (Cd ^ j * x ^ (ε / 24)) =
          Cd ^ j * ((H + 1) * x ^ (ε / 24)) := by ring
      rw [h1]
      calc Cd ^ j * ((H + 1) * x ^ (ε / 24))
          ≤ Cd ^ j * (2 * x ^ (0.55 + 11 * ε / 12)) :=
            mul_le_mul_of_nonneg_left hterm hCdjnonneg
        _ = Cs * x ^ (0.55 + 11 * ε / 12) := by rw [hCsdef]; ring
        _ ≤ Cs * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
            have hHnonneg : 0 ≤ H / L x ^ A := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) hCs_nonneg
    calc ∑ k ∈ I,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k
        ≤ (H + 1) * (Cd ^ j * x ^ (ε / 24)) := hsum
      _ ≤ Cs * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := hsum2
      _ ≤ (Cs + Cm) * (H / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [hCm_nonneg]


/-- LEAF. OPEN. Page 26 display 4.11 and page 27 second paragraph.
This is the transfer of the nonnegative truncation error coefficient c double prime.
Its divisor window is gamma at most d below gamma w as defined on page 26. -/
theorem error_transfer :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      Holds42 ε fun x k =>
        ((conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k : ℝ) : ℂ) := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro ε hε hεs B a b M N ha hb hrange
  unfold Holds42
  intro A hA
  obtain ⟨C, X0, hC, hbound⟩ :=
    conv2E_short_sum_bound_r4x9d ε hε hεs A hA B a b M N ha hb hrange
  refine ⟨2 * C, max X0 3, ?_⟩
  intro x hx q _hq hqA χ y hy hy1
  have hxX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L x := Real.log_pos (by linarith)
  have hy1pos : 0 < y1 x := y1_pos hx0
  have hy1_le_x : y1 x ≤ x := by
    have hexp_le : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
      calc Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr (by
              have hpow : 0 ≤ Real.log x ^ (1 / 3 : ℝ) :=
                Real.rpow_nonneg (Real.log_pos (by linarith)).le _
              linarith)
        _ = 1 := Real.exp_zero
    calc y1 x = x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := rfl
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hexp_le hx0.le
      _ = x := mul_one x
  have hypos : 0 < y := by linarith
  have hy_le_x : y ≤ x := le_trans hy1 hy1_le_x
  have hr_nonneg : 0 ≤ y / y1 x := div_nonneg hypos.le hy1pos.le
  have hr_le_one : y / y1 x ≤ 1 := (div_le_one hy1pos).mpr hy1
  let Efn : ℕ → ℝ := fun k =>
    conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k
  let c : ℕ → ℂ := fun k => ((Efn k : ℝ) : ℂ)
  have hE_nonneg : ∀ k, 0 ≤ Efn k := fun k => conv2E_nonneg_r4x9d _ _ _ _ _ _ k
  let Iy := Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊
  let I1 := Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊
  have hnorm_short : ‖∑ k ∈ Iy, c k * χ (k : ZMod q)‖ ≤ ∑ k ∈ Iy, Efn k := by
    calc ‖∑ k ∈ Iy, c k * χ (k : ZMod q)‖
        ≤ ∑ k ∈ Iy, ‖c k * χ (k : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Iy, Efn k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          have hc : ‖c k‖ = Efn k := by
            dsimp [c]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE_nonneg k)]
          rw [hc]
          have hχ : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (k : ZMod q)
          calc Efn k * ‖χ (k : ZMod q)‖ ≤ Efn k * 1 :=
                mul_le_mul_of_nonneg_left hχ (hE_nonneg k)
            _ = Efn k := mul_one _
  have hnorm_long : ‖∑ k ∈ I1, c k * χ (k : ZMod q)‖ ≤ ∑ k ∈ I1, Efn k := by
    calc ‖∑ k ∈ I1, c k * χ (k : ZMod q)‖
        ≤ ∑ k ∈ I1, ‖c k * χ (k : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ I1, Efn k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          have hc : ‖c k‖ = Efn k := by
            dsimp [c]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE_nonneg k)]
          rw [hc]
          have hχ : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (k : ZMod q)
          calc Efn k * ‖χ (k : ZMod q)‖ ≤ Efn k * 1 :=
                mul_le_mul_of_nonneg_left hχ (hE_nonneg k)
            _ = Efn k := mul_one _
  have hshort := hbound x hxX0 y hypos.le hy_le_x
  have hlong := hbound x hxX0 (y1 x) hy1pos.le hy1_le_x
  simp only [Efn, Iy, I1] at hshort hlong hnorm_short hnorm_long
  have hbound_short : ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ ≤
      C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) :=
    hnorm_short.trans hshort
  have hbound_long : ‖∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ ≤
      C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12)) :=
    hnorm_long.trans hlong
  have hrn : ‖((y / y1 x : ℝ) : ℂ)‖ = y / y1 x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
  have hstep1 : ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q) -
          ((y / y1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ ≤
      ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ +
          ‖((y / y1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ :=
    norm_sub_le _ _
  have hstep2 : ‖((y / y1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ ≤
          (y / y1 x) * (C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12))) := by
    rw [norm_mul, hrn]
    exact mul_le_mul_of_nonneg_left hbound_long hr_nonneg
  have hxadd : 0 ≤ x ^ (0.55 + 11 * ε / 12) := by positivity
  have hyL : 0 ≤ y / L x ^ A := by positivity
  have hmain : (y / y1 x) * (y1 x / L x ^ A) = y / L x ^ A := by
    field_simp [hy1pos.ne', hLpos.ne', Real.rpow_pos_of_pos hLpos A |>.ne']
  have hstep3 : C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
          (y / y1 x) * (C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12)))
      = C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
          (C * (y / L x ^ A) + (y / y1 x) * C * x ^ (0.55 + 11 * ε / 12)) := by
    calc C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
          (y / y1 x) * (C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12)))
        = C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
            (C * ((y / y1 x) * (y1 x / L x ^ A)) +
              (y / y1 x) * C * x ^ (0.55 + 11 * ε / 12)) := by ring
      _ = C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
            (C * (y / L x ^ A) +
              (y / y1 x) * C * x ^ (0.55 + 11 * ε / 12)) := by rw [hmain]
  have hCnonneg : 0 ≤ C := hC
  have hterm := mul_le_mul_of_nonneg_right hr_le_one hCnonneg
  have hterm2 : (y / y1 x) * C ≤ C := by simpa [one_mul] using hterm
  have hrterm : (y / y1 x) * C * x ^ (0.55 + 11 * ε / 12) ≤
      C * x ^ (0.55 + 11 * ε / 12) :=
    mul_le_mul_of_nonneg_right hterm2 hxadd
  have hfinal : C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
          (y / y1 x) * (C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12)))
      ≤ 2 * C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := by
    rw [hstep3]
    nlinarith [hrterm, hCnonneg, hxadd, hyL]
  calc ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q) -
          ((y / y1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖
      ≤ ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ +
          ‖((y / y1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c k * χ (k : ZMod q)‖ := hstep1
    _ ≤ C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) +
          (y / y1 x) * (C * (y1 x / L x ^ A + x ^ (0.55 + 11 * ε / 12))) :=
        add_le_add hbound_short hstep2
    _ ≤ 2 * C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12)) := hfinal

/-- LEAF. OPEN. Page 26 display 4.12, reduced by page 27 display 4.13.
This is an untwisted long interval average of c double prime only.
The source invokes Hildebrand reference 13 Theorem 1 for the reciprocal smooth tail. -/
theorem error_average :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
        ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤
            C * y1 x / L x ^ A := by
  obtain ⟨ε1, hε1, hre⟩ := d409b_err_rearrange
  refine ⟨ε1, hε1, ?_⟩
  intro ε hε hεs B a b M N ha hb hr A hA
  obtain ⟨C, K, X1, hC, hK, h1⟩ := hre ε hε hεs B a b M N ha hb hr
  obtain ⟨CB, X2, h2⟩ := d409b_hildebrand_tail ε hε (A + K) (by linarith)
  obtain ⟨X3, h3⟩ := d409b_y1_dominates A hA
  refine ⟨C * (CB + 1), max (max X1 X2) (max X3 3), ?_⟩
  intro x hx
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hL : 0 < L x := Real.log_pos (by linarith)
  have hy : 0 < y1 x := y1_pos (by linarith)
  have hLK : 0 < L x ^ K := Real.rpow_pos_of_pos hL _
  have hLA : 0 < L x ^ A := Real.rpow_pos_of_pos hL _
  set S := ∑ d ∈ (siftingProduct (wof x)).divisors.filter
    (fun d => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ)) with hS
  have hS2 : S ≤ CB / L x ^ (A + K) := h2 x hx2
  have hmain : y1 x * L x ^ K * S ≤ CB * y1 x / L x ^ A := by
    have e : y1 x * L x ^ K * (CB / L x ^ (A + K)) = CB * y1 x / L x ^ A := by
      rw [Real.rpow_add hL]
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hS2 (by positivity)
  have hsmall := h3 x hx3
  calc _ ≤ C * (y1 x * L x ^ K * S + x ^ (0.96 : ℝ)) := h1 x hx1
    _ ≤ C * (CB * y1 x / L x ^ A + y1 x / L x ^ A) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain hsmall) hC
    _ = C * (CB + 1) * y1 x / L x ^ A := by ring

/-- Pages 26 and 27, exact Lemma12 from the three smaller analytic displays.
CONDITIONAL ON truncated_transfer, error_transfer and error_average.
The pointwise Moebius truncation and the transfer domination are proved inputs. -/
theorem lemma12_decomposed : Lemma12 := by
  obtain ⟨εa, hεa, ha⟩ := truncated_transfer
  obtain ⟨εb, hεb, hb⟩ := error_transfer
  obtain ⟨εc, hεc, hc⟩ := error_average
  refine ⟨min εa (min εb εc), lt_min hεa (lt_min hεb hεc), ?_⟩
  intro ε hε hεsmall B a b M N z hca hcb hcond
  have hεa' : ε < εa := hεsmall.trans_le (min_le_left _ _)
  have hεb' : ε < εb := hεsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεc' : ε < εc := hεsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrange := fun x => (hcond x).2
  have h410 := ha ε hε hεa' B a b M N hca hcb hrange
  have h411 := hb ε hε hεb' B a b M N hca hcb hrange
  have h412 := hc ε hε hεc' B a b M N hca hcb hrange
  have hs := lemma12_of_410_411_412 a b M N (cutoff ε)
    (fun x => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)) h410 h411 h412
  have hz : z = wof := funext fun x => (hcond x).1
  subst z
  exact hs

#print axioms cutoff
#print axioms cutoff_eventually_eq
#print axioms cutoff_inflation
#print axioms truncated_transfer
#print axioms error_transfer
#print axioms error_average
#print axioms lemma12_decomposed

end LeanLab.BakerHarmanPintz1997.Decomp409b
