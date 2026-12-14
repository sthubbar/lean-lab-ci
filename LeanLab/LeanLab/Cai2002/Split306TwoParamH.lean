import LeanLab.Cai2002.Split306TwoParamG
import LeanLab.Cai2002.Split306TwoParamB

/-
Split306TwoParamH: the twin route of Split306TwoParamA, B and C re-run on the PROVED pieces of
E, F and G, ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
leaf306_stieltjes_tp_live306 has the type of leaf306_stieltjes_tp and is PROVED from the two
live LEAFs leaf306_abel_weights_tp (MEDIUM) and leaf306_stieltjes_small_tp (HARD) only, through
leaf306_stieltjes_large_tp_live306, F with the abstract LEAF replaced by the PROVED final306 of G.
leaf306_lemma11_tp_live306, tau_T_odd_bound_tp_live306, tau_T_even_bound_tp_live306,
T_odd_bound132_tp_live306 and T_even_bound135_tp_live306 are the proofs of Split306TwoParamA
and Split306TwoParamB with leaf306_stieltjes_tp replaced by leaf306_stieltjes_tp_live306; they
are CONDITIONAL ON those two LEAFs and on the LEAFs under leaf306_display18. No new LEAF.
AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The exact statement of leaf306_stieltjes_large_tp, PROVED from the PROVED pieces of F and the PROVED leaf306_abel_stieltjes_tp_final306 of G with
phi = f_(n-1) + B h. -/
theorem leaf306_stieltjes_large_tp_live306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  have hdom : ∀ x : ℝ, 2 ≤ x → (Odd (n - 1) ∧ 1 ≤ x) ∨ (Even (n - 1) ∧ 2 ≤ x) := fun x hx => by
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, hx⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hint_f := fshift_integrable_tp306 (n - 1) (by omega) (log D / log z) hs
  have hint_h := leaf306_hshift_integrable (log D / log z) (by linarith)
  exact leaf306_abel_stieltjes_tp_final306 P hP z hz g hgp K hK1 h29
    (fun x => bjsF306 (n - 1) x + B * LeanLab.ChenExplicit.hSieve x)
    (fun x y hx hxy => add_le_add (fn_antitone_tp306 (n - 1) (by omega) x y (hdom x hx) hxy)
      (mul_le_mul_of_nonneg_left (hSieve_antitone_tp306_split x y (by linarith) hxy) hB))
    (fun x hx => add_nonneg (leaf306_fn_nonneg (n - 1) x (hdom x hx))
      (mul_nonneg hB (hSieve_nonneg306 x (by linarith))))
    D hD0 hs (hint_f.add (hint_h.const_mul B))

open Classical in
/-- The exact statement of leaf306_stieltjes_tp_live306, PROVED from the live LEAFs: for s ≥ 3 the filter p ^ 3 < D is all of the primes below z and the large cases are leaf306_stieltjes_large_tp_live306 and leaf306_stieltjes_large_arith_tp_final306; s < 3 is leaf306_stieltjes_small_tp. Same type as leaf306_stieltjes_tp_live306.
s ≥ 3 the filter p ^ 3 < D is all of the primes below z, display 34 is
leaf306_stieltjes_large_tp with B = ε τ_(n-1) e ^ 2 ≥ 0, displays 35 to 38 are
leaf306_stieltjes_large_arith_tp and V(z) ≥ 0 carries the inequality across; s < 3 is
leaf306_stieltjes_small_tp. -/
theorem leaf306_stieltjes_tp_live306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  by_cases h3 : 3 ≤ log D / log z
  · have hlogz : 0 < log z := log_pos (by linarith)
    have hz0 : 0 < z := by linarith
    have hD3 : z ^ 3 ≤ D := by
      have h1 : 3 * log z ≤ log D := by rwa [le_div_iff₀ hlogz] at h3
      have h2 : log (z ^ 3) ≤ log D := by rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (by positivity) hD0).mp h2
    have hfilter : (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D) = LeanLab.ChenExplicit.primesBelowIn P z := by
      refine Finset.filter_true_of_mem (fun p hp _ => ?_)
      have hpz : (p : ℝ) < z := (mem_S_tp306.mp hp).1
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      calc (p : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hpz hp0 (by norm_num)
        _ ≤ D := hD3
    rw [hfilter]
    have hτ := tau_pos_tp306 c hc ε hε.le (n - 2)
    have hn1 : n - 2 + 1 = n - 1 := by omega
    rw [hn1] at hτ
    have hB : 0 ≤ ε * bjsTau306 c ε (n - 1) * exp 2 :=
      mul_nonneg (mul_nonneg hε.le hτ.le) (exp_pos _).le
    have h1 := leaf306_stieltjes_large_tp_live306 P hP z hz g hgp K hK1 h29 n hn
      (ε * bjsTau306 c ε (n - 1) * exp 2) hB D hD0 h3
    have h2 := leaf306_stieltjes_large_arith_tp_final306 ε hε K hK1 hKε c hc h18 n hn
      (log D / log z) h3
    have hV : 0 ≤ ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q) :=
      V_nonneg306 P z g hgp
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV)
  · exact leaf306_stieltjes_small_tp P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18 n hn D hD0 hs
      (lt_of_not_ge h3)


open Classical in
/-- BJS Lemma 11, pages 10 to 13, with display 29 at every upper end w at most z, so that the
induction at z' = p is available. The conclusion is that of leaf306_lemma11, verbatim. PROVED
by strong induction on n from the PROVED leaf306_lemma11_base, the PROVED recursion
rosserT306_rec_tp306 and the LEAF leaf306_stieltjes_tp_live306; the thresholds of the induction
hypothesis at p are s_p ≥ 2 from p ^ 3 < D for odd n, and s_p ≥ 1 from D ≥ z ^ 2 for even n. -/
theorem leaf306_lemma11_tp_live306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (hz : 2 ≤ z)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) :
    rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  have key : ∀ n : ℕ, 1 ≤ n → ∀ z : ℝ, 2 ≤ z →
      (∀ w u : ℝ, 1 < u → u < w → w ≤ z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
          (1 - g p)⁻¹ ≤ K * (log w / log u)) →
      ∀ D : ℝ, 0 < D →
      ((Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)) →
      rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn z hz h29 D hD0 hs
      rcases Nat.lt_or_ge n 2 with h1 | h2
      · have hn1 : n = 1 := by omega
        subst hn1
        have hs1 : 1 ≤ log D / log z := by
          rcases hs with h | h
          · exact h.2
          · exact absurd h.1 (by decide)
        have := leaf306_lemma11_base P hP z hz g hg hgp ε hε K hK1 hKε
          (fun u hu1 huz => h29 z u hu1 huz le_rfl) D hD0 hs1
        simpa [bjsTau306] using this
      · rw [rosserT306_rec_tp306 hP hg h2 z D]
        have hlogz : 0 < log z := log_pos (by linarith)
        have hsum : ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
              (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
            g p * rosserT306 P g (p : ℝ) (D / (p : ℝ)) (n - 1) ≤
            ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
              (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
            g p * ((∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
              (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                ε * bjsTau306 c ε (n - 1) * exp 2 *
                  LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ)))) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_filter] at hp
          obtain ⟨hpS, hodd'⟩ := hp
          have hpp : p.Prime := hP p (mem_S_tp306.mp hpS).2
          have hpz : (p : ℝ) < z := (mem_S_tp306.mp hpS).1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (0 : ℝ) < p := by linarith
          have hlogp : 0 < log (p : ℝ) := log_pos (by linarith)
          have hD'0 : 0 < D / (p : ℝ) := div_pos hD0 hp0
          have hs' : (Odd (n - 1) ∧ 1 ≤ log (D / (p : ℝ)) / log (p : ℝ)) ∨
              (Even (n - 1) ∧ 2 ≤ log (D / (p : ℝ)) / log (p : ℝ)) := by
            rcases hs with ⟨hodd, h1⟩ | ⟨hev, h2'⟩
            · right
              refine ⟨?_, ?_⟩
              · obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
              · rw [le_div_iff₀ hlogp, Real.log_div hD0.ne' hp0.ne']
                have h3 : log ((p : ℝ) ^ 3) ≤ log D :=
                  log_le_log (by positivity) (hodd' hodd).le
                rw [Real.log_pow] at h3; push_cast at h3; linarith
            · left
              refine ⟨?_, ?_⟩
              · obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
              · rw [le_div_iff₀ hlogp, one_mul]
                have h3 : log (z ^ 2) ≤ log D := by
                  rw [Real.log_pow]; push_cast
                  rw [le_div_iff₀ hlogz] at h2'; linarith
                have h4 : z ^ 2 ≤ D := (Real.log_le_log_iff (by positivity) hD0).mp h3
                have h5 : (p : ℝ) ≤ D / (p : ℝ) := by
                  rw [le_div_iff₀ hp0]; nlinarith
                exact log_le_log hp0 h5
          have := ih (n - 1) (by omega) (by omega) (p : ℝ) (by linarith)
            (fun w u hu hw hwp => h29 w u hu hw (hwp.trans hpz.le)) (D / (p : ℝ)) hD'0 hs'
          exact mul_le_mul_of_nonneg_left this (hgp p (mem_S_tp306.mp hpS).2).1
        refine hsum.trans ?_
        calc ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
                (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
              g p * ((∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
                (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                  ε * bjsTau306 c ε (n - 1) * exp 2 *
                    LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))))
              = ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
                (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
              g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
                (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
                  ε * bjsTau306 c ε (n - 1) * exp 2 *
                    LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) :=
              Finset.sum_congr rfl (fun p _ => by ring)
            _ ≤ _ := leaf306_stieltjes_tp_live306 P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18 n h2 D hD0 hs
  exact key n hn z hz h29 D hD0 hs

/-- The τ route of BJS Proposition 13, pages 10 to 14, upper half, with display 29 at every upper end w at most z. Copy of tau_T_odd_bound_1122c with leaf306_lemma11_tp_live306. CONDITIONAL ON leaf306_stieltjes_tp_live306. -/
theorem tau_T_odd_bound_tp_live306 (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (C : ℝ) (htau : ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter Odd, bjsTau306 bjsC306 ε n ≤ C)
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (F (log D / log z) - 1 +
          ε * C * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  classical
  set s := log D / log z with hsdef
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hlogz, one_mul]; exact log_le_log (by linarith) hD
  have hV0 := V_nonneg306 P z g hgp
  have hh0 : 0 ≤ LeanLab.ChenExplicit.hSieve s := hSieve_nonneg306 s (by linarith)
  have hcpos : ∀ n, 0 < bjsC306 n := bjsC306_pos
  have hT : ∀ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact leaf306_lemma11_tp_live306 P hP g hg hgp ε hε K hK1 hKε bjsC306 hcpos
      (fun m hm s' hs' => leaf306_display18 m hm s' hs') n hn.1.1 z hz h29 D (by nlinarith) (Or.inl ⟨hn.2, hs1⟩)
  have hf : ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsF306 n s ≤ F s - 1 := by
    rw [Finset.sum_filter]
    refine sum_le_hasSum _ (fun n _ => ?_) (leaf306_display13_1122c F f hF s hs1)
    split_ifs with ho
    · exact leaf306_fn_nonneg n s (Or.inl ⟨ho, hs1⟩)
    · exact le_refl 0
  have hτ := htau (LeanLab.ChenExplicit.primesBelowIn P z).card
  have hco : 0 ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
      LeanLab.ChenExplicit.hSieve s :=
    mul_nonneg (mul_nonneg (mul_nonneg hV0 hε.le) (exp_pos _).le) hh0
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) :=
        Finset.sum_le_sum hT
    _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsF306 n s +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsTau306 bjsC306 ε n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
    _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * (F s - 1) +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * C :=
        add_le_add (mul_le_mul_of_nonneg_left hf hV0) (mul_le_mul_of_nonneg_left hτ hco)
    _ = _ := by ring

/-- The τ route of BJS Proposition 13, pages 10 to 14, lower half, with display 29 at every upper end w at most z. Copy of tau_T_even_bound_1122c with leaf306_lemma11_tp_live306. CONDITIONAL ON leaf306_stieltjes_tp_live306. -/
theorem tau_T_even_bound_tp_live306 (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (C : ℝ) (htau : ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter Even, bjsTau306 bjsC306 ε n ≤ C)
    (D : ℝ) (hD : z ^ 2 ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (1 - f (log D / log z) +
          ε * C * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  classical
  set s := log D / log z with hsdef
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 2 ≤ s := by
    rw [hsdef, le_div_iff₀ hlogz]
    have h2 : log (z ^ 2) ≤ log D := log_le_log (by positivity) hD
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hV0 := V_nonneg306 P z g hgp
  have hh0 : 0 ≤ LeanLab.ChenExplicit.hSieve s := hSieve_nonneg306 s (by linarith)
  have hcpos : ∀ n, 0 < bjsC306 n := bjsC306_pos
  have hT : ∀ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact leaf306_lemma11_tp_live306 P hP g hg hgp ε hε K hK1 hKε bjsC306 hcpos
      (fun m hm s' hs' => leaf306_display18 m hm s' hs') n hn.1.1 z hz h29 D (by nlinarith) (Or.inr ⟨hn.2, hs1⟩)
  have hf : ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsF306 n s ≤ 1 - f s := by
    rw [Finset.sum_filter]
    refine sum_le_hasSum _ (fun n _ => ?_) (leaf306_display14_1122c F f hF s hs1)
    split_ifs with ho
    · exact leaf306_fn_nonneg n s (Or.inr ⟨ho, hs1⟩)
    · exact le_refl 0
  have hτ := htau (LeanLab.ChenExplicit.primesBelowIn P z).card
  have hco : 0 ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
      LeanLab.ChenExplicit.hSieve s :=
    mul_nonneg (mul_nonneg (mul_nonneg hV0 hε.le) (exp_pos _).le) hh0
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) :=
        Finset.sum_le_sum hT
    _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsF306 n s +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsTau306 bjsC306 ε n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
    _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * (1 - f s) +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * C :=
        add_le_add (mul_le_mul_of_nonneg_left hf hV0) (mul_le_mul_of_nonneg_left hτ hco)
    _ = _ := by ring

/-- BJS Proposition 13, pages 10 to 14, upper half, with the recomputed constant 132 in place
of Table 1's C_1 = 106, for ε at most 1/100000, display 29 at every upper end w at most z.
CONDITIONAL ON leaf306_stieltjes_tp_live306 and on the LEAFs under leaf306_display18. -/
theorem T_odd_bound132_tp_live306 (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε) (hε5 : ε ≤ 1 / 100000)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (F (log D / log z) - 1 +
          ε * 132 * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) :=
  tau_T_odd_bound_tp_live306 F f hF ε hε P hP z hz g hg hgp K hK1 hKε h29 132
    (tau_odd_sum_final1122c ε hε hε5) D hD

/-- BJS Proposition 13, pages 10 to 14, lower half, with the recomputed constant 135 in place
of Table 1's C_2 = 107, for ε at most 1/100000, display 29 at every upper end w at most z.
CONDITIONAL ON leaf306_stieltjes_tp_live306 and on the LEAFs under leaf306_display18. -/
theorem T_even_bound135_tp_live306 (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε) (hε5 : ε ≤ 1 / 100000)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD : z ^ 2 ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (1 - f (log D / log z) +
          ε * 135 * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) :=
  tau_T_even_bound_tp_live306 F f hF ε hε P hP z hz g hg hgp K hK1 hKε h29 135
    (tau_even_sum_final1122c ε hε hε5) D hD

/-- Checks, not new statements: same types as the twins of Split306TwoParamA and B. -/
example : (type_of% @leaf306_stieltjes_tp) = (type_of% @leaf306_stieltjes_tp_live306) := rfl
example : (type_of% @leaf306_lemma11_tp) = (type_of% @leaf306_lemma11_tp_live306) := rfl
example : (type_of% @T_odd_bound132_tp) = (type_of% @T_odd_bound132_tp_live306) := rfl
example : (type_of% @T_even_bound135_tp) = (type_of% @T_even_bound135_tp_live306) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_stieltjes_tp_live306
#print axioms LeanLab.Cai2002.leaf306_lemma11_tp_live306
#print axioms LeanLab.Cai2002.T_odd_bound132_tp_live306
#print axioms LeanLab.Cai2002.T_even_bound135_tp_live306
