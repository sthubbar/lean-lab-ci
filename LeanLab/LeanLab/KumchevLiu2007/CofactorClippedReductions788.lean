/-
P0088 pages 10 to 12 and page 15 display 52.
The finite comparisons apply to the clipped support at a general endpoint.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_prime_cofactor_dyadic

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD Eq33RouteD.SplitB
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.3 and page 12 Case 3. Removing one rank comparison
costs the square of the rank separation budget in the mean square.
The coefficient functions are fixed before integration. -/
theorem cofactorEnergy_rank_cut_clipped {tEnd : ℝ}
    (Y H α R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ) (l r : ℕ → ℕ)
    (hab : Y / 4 ≤ tEnd) (hE : 0 ≤ E) (hJ : Real.sqrt Y < (2 : ℝ) ^ J)
    (hl : ∀ n : ℕ, n < 2 ^ J → l n < 2 ^ J)
    (hr : ∀ n : ℕ, n < 2 ^ J → r n < 2 ^ J)
    (hu : ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) tEnd
        (cofactorPairWeight R (fun e k f => F e k f * (a e * b f))) ≤ E)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    cofactorEnergy Y H α (Y / 4) tEnd
      (cofactorPairWeight R (fun e k f =>
        (if l e < r f then F e k f else 0) * (a e * b f))) ≤ (J : ℝ) ^ 2 * E := by
  obtain ⟨cs, hmass, hcs, hrepro⟩ := cofactor_rank_separator628 J
  let w (i : Fin cs.length) : ℝ := (cs.get i).1
  let F' (i : Fin cs.length) : ℕ → ℂ :=
    cofactorPairWeight R (fun e k f =>
      F e k f * (((cs.get i).2.1 (l e) : ℂ) * a e * (((cs.get i).2.2 (r f) : ℂ) * b f)))
  have hsum (g : (ℝ × (ℕ → ℝ) × (ℕ → ℝ)) → ℝ) :
      (∑ i : Fin cs.length, g (cs.get i)) = (cs.map g).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (g ∘ cs.get)).sum = (cs.map g).sum
    rw [← List.map_ofFn, List.ofFn_get]
  have hRepr (e f : ℕ) (he : e < 2 ^ J) (hf : f < 2 ^ J) :
      (if l e < r f then 1 else 0 : ℂ) =
        ∑ i : Fin cs.length, (w i : ℂ) *
          ((cs.get i).2.1 (l e) : ℂ) * ((cs.get i).2.2 (r f) : ℂ) := by
    have h := hrepro (l e) (r f) (hl e he) (hr f hf)
    rw [← hsum] at h
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at hc
    simpa only [w, mul_assoc, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using hc
  have hbound (i : Fin cs.length) :
      cofactorEnergy Y H α (Y / 4) tEnd (F' i) ≤ E := by
    refine hu (fun e => ((cs.get i).2.1 (l e) : ℂ) * a e)
      (fun f => ((cs.get i).2.2 (r f) : ℂ) * b f) ?_ ?_
    · intro e
      have hm := (hcs (cs.get i) (List.get_mem cs i) (l e)).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using ha e)
    · intro f
      have hm := (hcs (cs.get i) (List.get_mem cs i) (r f)).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hb f)
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) :
      cofactorPairWeight R (fun e k f => (if l e < r f then F e k f else 0) * (a e * b f)) n =
        ∑ i : Fin cs.length, (w i : ℂ) * F' i n := by
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans hJ
    have hnJ : n < 2 ^ J := by exact_mod_cast hn'
    simp only [F', cofactorPairWeight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    have heN := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
    have heJ := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero heN.2) heN.1) hnJ
    have hfN := Nat.mem_divisors.mp hf
    have hfJ := lt_of_le_of_lt
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hfN.2) hfN.1).trans (Nat.div_le_self _ _)) hnJ
    rw [show (if l e < r f then F e (n / e) f else 0) =
        (if l e < r f then 1 else 0 : ℂ) * F e (n / e) f by split_ifs <;> simp,
      hRepr e f heJ hfJ, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine Eq.trans_le ?_ ((cofactorEnergy_combination Finset.univ w F' Y H α
    (Y / 4) tEnd E hab (fun i _ => hbound i)).trans ?_)
  · unfold cofactorEnergy quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
    exact Finset.sum_congr rfl (fun n hn => congrArg (fun c => c *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) (hw n (Finset.mem_filter.mp hn).1))
  · have hnonneg : (0 : ℝ) ≤ ∑ i : Fin cs.length, |w i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hE
    apply pow_le_pow_left₀ hnonneg _ 2
    change (∑ i : Fin cs.length, (fun c => |c.1|) (cs.get i)) ≤ (J : ℝ)
    rw [hsum (fun c => |c.1|)]
    exact hmass

/-- P0088 page 12 Case 3. The product of comparison masks is removed
one at a time. Each comparison costs the same squared budget. -/
theorem cofactorEnergy_rank_cuts_clipped {tEnd : ℝ}
    (Y H α R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ)
    (cuts : List ((ℕ → ℕ) × (ℕ → ℕ))) (hab : Y / 4 ≤ tEnd) (hE : 0 ≤ E)
    (hJ : Real.sqrt Y < (2 : ℝ) ^ J)
    (hcuts : ∀ c ∈ cuts, ∀ n : ℕ, n < 2 ^ J → c.1 n < 2 ^ J ∧ c.2 n < 2 ^ J)
    (hu : ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) tEnd
        (cofactorPairWeight R (fun e k f => F e k f * (a e * b f))) ≤ E) :
    ∀ a b : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      cofactorEnergy Y H α (Y / 4) tEnd
        (cofactorPairWeight R (fun e k f =>
          (if ∀ c ∈ cuts, c.1 e < c.2 f then F e k f else 0) * (a e * b f))) ≤
        (J : ℝ) ^ (2 * cuts.length) * E := by
  induction cuts with
  | nil =>
    simpa using hu
  | cons c cs ih =>
    have hhead := hcuts c (List.mem_cons_self ..)
    have htail := ih (fun d hd => hcuts d (List.mem_cons_of_mem c hd))
    intro a b ha hb
    have h := cofactorEnergy_rank_cut_clipped Y H α R ((J : ℝ) ^ (2 * cs.length) * E) J
      (fun e k f => if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) c.1 c.2 hab
      (by positivity) hJ (fun n hn => (hhead n hn).1) (fun n hn => (hhead n hn).2)
      htail a b ha hb
    have hw (e k f : ℕ) :
        (if ∀ d ∈ c :: cs, d.1 e < d.2 f then F e k f else 0) =
          if c.1 e < c.2 f then (if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) else 0 := by
      simp only [List.forall_mem_cons]
      split_ifs <;> simp_all
    simp_rw [hw]
    refine h.trans_eq ?_
    rw [List.length_cons, Nat.mul_succ, pow_add]
    ring


/-- P0088 page 12 Case 3 and page 10 Lemma 3.3.
On one dyadic prefix block, remove the order comparison of prime factors,
the two ends of the product block, and the threshold crossing comparison.
The unrestricted weighted quadratic mean square is supplied uniformly in
the two coefficients. The squared loss pays for four comparisons of ranks.
The coefficient separating each comparison must be independent of t. -/
theorem cofactor_case3_perron_clipped {tEnd : ℝ} (Y H α z Z M D V R E : ℝ) (J : ℕ)
    (hY : 1 ≤ Y) (hab : Y / 4 ≤ tEnd) (hJ : Real.sqrt Y < (2 : ℝ) ^ J) (hE : 0 ≤ E)
    (hTypeII : ∀ a b : ℕ → ℂ, a 0 = 0 → (∀ m : ℕ, ‖a m‖ ≤ 1) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      cofactorEnergy Y H α (Y / 4) tEnd
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          a e * b (n / e)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (cofactorPrefixWeight z Z M D V R) ≤
      ((J : ℝ) + 2) ^ 8 * E := by
  let N : ℕ := 2 ^ J
  obtain ⟨cuts, hlen, hcutbound, hcuts⟩ := cofactor_prefix_cut_ranks N D V
  let eLocal (e : ℕ) : Prop := Squarefree e ∧
    (∀ r : ℕ, r.Prime → r ∣ e → (r : ℝ) < z) ∧ (e : ℝ) < V
  let fLocal (f : ℕ) : Prop := Squarefree f ∧
    (∀ r : ℕ, r.Prime → r ∣ f → (r : ℝ) < z) ∧ f.primeFactors.Nonempty
  let pWeight (e : ℕ) : ℂ :=
    if eLocal e then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0
  let fWeight (f : ℕ) : ℂ :=
    if fLocal f then ((ArithmeticFunction.moebius f : ℤ) : ℂ) else 0
  let F (e k f : ℕ) : ℂ :=
    pWeight e * (fWeight f * ((cofactorPrimes z Z M (k / f)).card : ℂ))
  have hmu (n : ℕ) : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hpu (e : ℕ) : ‖pWeight e‖ ≤ 1 := by
    dsimp [pWeight]
    split_ifs
    · exact hmu e
    · simp
  have hfu (f : ℕ) : ‖fWeight f‖ ≤ 1 := by
    dsimp [fWeight]
    split_ifs
    · exact hmu f
    · simp
  have htype (a b : ℕ → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (hb : ∀ f, ‖b f‖ ≤ 1) :
      cofactorEnergy Y H α (Y / 4) tEnd
        (cofactorPairWeight R (fun e k f => F e k f * (a e * b f))) ≤ E := by
    let a' (e : ℕ) := pWeight e * a e
    let b' (k : ℕ) := ∑ f ∈ k.divisors,
      (fWeight f * b f) * ((cofactorPrimes z Z M (k / f)).card : ℂ)
    have ha0 : a' 0 = 0 := by simp [a', pWeight, eLocal]
    have ha' (e : ℕ) : ‖a' e‖ ≤ 1 := by
      change ‖pWeight e * a e‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hpu e) (norm_nonneg _)).trans (by simpa using ha e)
    have hb' (k : ℕ) : ‖b' k‖ ≤ (k.divisors.card : ℝ) ^ 2 :=
      cofactor_second_coefficient_bound z Z M k (fun f => fWeight f * b f) (fun f => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hfu f) (norm_nonneg _)).trans (by simpa using hb f))
    refine Eq.trans_le ?_ (hTypeII a' b' ha0 ha' hb')
    congr 1
    funext n
    unfold cofactorPairWeight
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F, b', Finset.mul_sum, a']
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have hNb : N < 2 ^ (J + 2) := by
    dsimp [N]
    rw [pow_add]
    norm_num
  have hJ' : Real.sqrt Y < (2 : ℝ) ^ (J + 2) := by
    exact hJ.trans (by dsimp [N] at hNb; exact_mod_cast hNb)
  have hrank (c : (ℕ → ℕ) × (ℕ → ℕ)) (hc : c ∈ cuts) (n : ℕ) :
      c.1 (min n (N - 1)) < 2 ^ (J + 2) ∧ c.2 (min n (N - 1)) < 2 ^ (J + 2) := by
    have hn : min n (N - 1) < N := by
      have hp : 0 < N := by dsimp [N]; positivity
      exact (min_le_right _ _).trans_lt (by omega)
    exact ⟨(hcutbound c hc _ hn).1.trans_lt hNb, (hcutbound c hc _ hn).2.trans_lt hNb⟩
  let clips := cuts.map (fun c => (c.1 ∘ (fun n => min n (N - 1)),
    c.2 ∘ (fun n => min n (N - 1))))
  have hclipsBound (c : (ℕ → ℕ) × (ℕ → ℕ)) (hc : c ∈ clips) (n : ℕ) :
      c.1 n < 2 ^ (J + 2) ∧ c.2 n < 2 ^ (J + 2) := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hrank d hd n
  have hclipsEq (e f : ℕ) (he : e < N) (hf : f < N) :
      (∀ c ∈ clips, c.1 e < c.2 f) ↔ ∀ c ∈ cuts, c.1 e < c.2 f := by
    have heq : min e (N - 1) = e := min_eq_left (by omega)
    have hfq : min f (N - 1) = f := min_eq_left (by omega)
    simp only [clips, List.forall_mem_map, Function.comp_apply, heq, hfq]
  have hpair (e f : ℕ) (he : e ≠ 0) (hf : f ≠ 0) (heN : e < N) (hfN : f < N) :
      cofactorPrefixPair z D V e f =
        if ∀ c ∈ clips, c.1 e < c.2 f then pWeight e * fWeight f else 0 := by
    have hsmooth :
        (∀ r : ℕ, r.Prime → r ∣ e * f → (r : ℝ) < z) ↔
          (∀ r : ℕ, r.Prime → r ∣ e → (r : ℝ) < z) ∧
          (∀ r : ℕ, r.Prime → r ∣ f → (r : ℝ) < z) := by
      constructor
      · exact fun h => ⟨fun r hr hdiv => h r hr (hdiv.trans (dvd_mul_right e f)),
          fun r hr hdiv => h r hr (hdiv.trans (dvd_mul_left f e))⟩
      · rintro ⟨h1, h2⟩ r hr hdiv
        exact ((Nat.Prime.dvd_mul hr).mp hdiv).elim (h1 r hr) (h2 r hr)
    by_cases hfn : f.primeFactors.Nonempty
    · have hh := (hclipsEq e f heN hfN).trans (hcuts e f he hf heN hfN hfn)
      have heq :
          (Squarefree e ∧ Squarefree f ∧ (∀ r : ℕ, r.Prime → r ∣ e * f → (r : ℝ) < z) ∧
            (∀ r s : ℕ, r.Prime → s.Prime → r ∣ e → s ∣ f → s < r) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
            ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r) ↔
            eLocal e ∧ fLocal f ∧ (∀ c ∈ clips, c.1 e < c.2 f) := by
        rw [hsmooth, hh]
        constructor
        · rintro ⟨heS, hfS, ⟨heSm, hfSm⟩, hord, hD1, hD2, heV, hcross⟩
          exact ⟨⟨heS, heSm, heV⟩, ⟨hfS, hfSm, hfn⟩, hord, hD1, hD2, hcross⟩
        · rintro ⟨⟨heS, heSm, heV⟩, ⟨hfS, hfSm, _⟩, hord, hD1, hD2, hcross⟩
          exact ⟨heS, hfS, ⟨heSm, hfSm⟩, hord, hD1, hD2, heV, hcross⟩
      simp only [cofactorPrefixPair, heq]
      unfold pWeight fWeight
      by_cases heP : eLocal e <;> by_cases hfP : fLocal f <;> simp [heP, hfP]
    · have hx : ¬ ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r := by
        rintro ⟨r, hr, hrf, _⟩
        exact hfn ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrf, hf⟩⟩
      simp only [cofactorPrefixPair, hx, and_false, ite_false,
        fWeight, fLocal, hfn, mul_zero, ite_self]
  have hfull := cofactorEnergy_rank_cuts_clipped Y H α R E (J + 2) F clips
    hab hE hJ' (fun c hc n _ => hclipsBound c hc n) htype
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have hlen' : clips.length = 4 := by simp [clips, hlen]
  simp only [hlen', mul_one, show (2 * 4 : ℕ) = 8 by norm_num, Nat.cast_add,
    Nat.cast_ofNat] at hfull
  refine Eq.trans_le ?_ hfull
  unfold cofactorEnergy quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnY := Finset.mem_filter.mp hn |>.1
  have hn0 : 0 < n := by
    have hlo := (Finset.mem_filter.mp hnY).2.1
    have hpos : 0 < (n : ℝ) := (half_pos (Real.sqrt_pos.2 (by linarith))).trans_le hlo
    exact_mod_cast hpos
  have hnlt : n < N := by
    have h := (Finset.mem_filter.mp hnY).2.2.trans hJ
    exact_mod_cast h
  congr 1
  rw [cofactorPrefixWeight_reindex z Z M D V R n hn0]
  unfold cofactorPairWeight
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨hem, _⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
  obtain ⟨hfm, hquot⟩ := Nat.mem_divisors.mp hf
  have he0 := ne_zero_of_dvd_ne_zero hn0.ne' hem
  have hf0 := ne_zero_of_dvd_ne_zero hquot hfm
  have heN := (Nat.le_of_dvd hn0 hem).trans_lt hnlt
  have hfN := ((Nat.le_of_dvd (Nat.pos_of_ne_zero hquot) hfm).trans (Nat.div_le_self _ _)).trans_lt hnlt
  dsimp only
  rw [hpair e f he0 hf0 heN hfN]
  split_ifs <;> simp [F, mul_assoc]


/-- P0088 page 12 Case 3. Sum over the dyadic prefix blocks below V.
The block count costs two extra logarithmic powers after removing the
four comparisons by cofactor_case3_perron_clipped. CONDITIONAL ON the
supplied uniform type II estimate. -/
theorem cofactor_large_divisor_clipped {tEnd : ℝ} {X Y H α z Z M D V P P' E : ℝ}
    (hX : 3 ≤ X) (hY : 1 ≤ Y) (hab : Y / 4 ≤ tEnd) (hYX : Y ≤ X) (hz : 0 < z) (hV : 1 < V) (hVD : V ≤ D)
    (hPz : P * z ≤ V) (hP' : 2 * P' ≤ P) (hE : 0 ≤ E)
    (hTypeII : ∀ R : ℝ, P' < R → R ≤ V → ∀ a b : ℕ → ℂ, a 0 = 0 → (∀ m : ℕ, ‖a m‖ ≤ 1) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      cofactorEnergy Y H α (Y / 4) tEnd
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          a e * b (n / e)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (cofactorMoebiusWeight z Z M D) ≤
      (9 * 5 ^ (8 : ℕ)) * Real.log X ^ (10 : ℕ) * E := by
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < X)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hs : Real.sqrt Y < (2 : ℝ) ^ J := by
    apply lt_of_le_of_lt _ hJ
    apply (Real.sqrt_le_left (by linarith : 0 ≤ X)).2
    nlinarith
  have hnJ : ∀ n ∈ squareWindow Y, n < 2 ^ J := by
    intro n hn
    have hh : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans hs
    exact_mod_cast hh
  have hblocks : ∀ j : ℕ, cofactorEnergy Y H α (Y / 4) tEnd
      (cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j)) ≤ ((J : ℝ) + 2) ^ 8 * E := by
    intro j
    by_cases hR : P' < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < V
    · exact cofactor_case3_perron_clipped Y H α z Z M D V ((2 : ℝ) ^ j) E J hY hab hs hE
        (hTypeII _ hR.1 hR.2.le)
    · push Not at hR
      have hzero : ∀ n, cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j) n = 0 :=
        cofactorPrefixWeight_eq_zero hz hPz (by
          rcases le_or_gt ((2 : ℝ) ^ j) P' with hr | hr
          · left
            linarith
          · exact Or.inr (hR hr))
      simp only [cofactorEnergy, quadraticEnergy, hzero, zero_mul, Finset.sum_const_zero, norm_zero,
        zero_pow (show (2 : ℕ) ≠ 0 by norm_num), intervalIntegral.integral_zero]
      positivity
  have hsum : ∀ t : ℝ, (∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      cofactorMoebiusWeight z Z M D n *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ j ∈ Finset.range J, cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j) n) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cofactorMoebiusWeight_eq_prefix z Z M D V J n hV hVD
      (hnJ n (Finset.mem_filter.mp hn).1)]
  unfold cofactorEnergy quadraticEnergy
  simp only [hsum]
  refine (dyadic_mean_square_le (squareWindow Y) J
    (fun j => cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) tEnd (((J : ℝ) + 2) ^ 8 * E) hab
    (fun j _ => hblocks j)).trans ?_
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h1 : (J : ℝ) ^ 2 ≤ (3 * Real.log X) ^ 2 := by gcongr
  have h2 : ((J : ℝ) + 2) ^ 8 ≤ (5 * Real.log X) ^ 8 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  calc
    _ ≤ (3 * Real.log X) ^ 2 * ((5 * Real.log X) ^ 8 * E) := by gcongr
    _ = _ := by ring


/-- Class EASY. P0088 page 11 display 42 Case 1. On one dyadic divisor
block, group the prime and Möbius factors by their product. Apply the type I
estimate to the resulting divisor-bounded sequence. -/
theorem cofactor_small_divisor_clipped {tEnd : ℝ} (Y H α z Z M U E : ℝ) (j : ℕ)
    (hY : 0 < Y) (hU : Z * (2 * (2 : ℝ) ^ j) ≤ U)
    (hTypeI : ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ)) →
      (∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U) →
      cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ r ∈ n.divisors, b r) ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤ E := by
  let b (r : ℕ) : ℂ :=
    ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
      M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < z) ∧
        (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
      then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0
  have hb : ∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ) :=
    fun r => (leaf_case1_conv_bound z Z M j r).1
  have hbs : ∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U := fun r hr =>
    let hs := (leaf_case1_conv_bound z Z M j r).2 hr
    ⟨hs.1, hs.2.trans_le hU⟩
  refine Eq.trans_le ?_ (hTypeI b hb hbs)
  unfold cofactorEnergy quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : 0 < n := by
    have : 0 < (n : ℝ) := (half_pos (Real.sqrt_pos.2 hY)).trans_le hnm
    exact_mod_cast this
  rw [cofactorMoebiusWeight, cofactorPrimes, leaf_case1_convolution z Z M j n hn0]


/-- Class EASY. P0088 page 11 display 42 Case 2. Keep the Möbius factor
in the dyadic variable. The other coefficient counts prime divisors in the
chosen prime block and is bounded by the divisor count. -/
theorem cofactor_middle_divisor_clipped {tEnd : ℝ} (Y H α z Z M E : ℝ) (j : ℕ)
    (hY : 0 < Y)
    (hTypeII : ∀ a b : ℕ → ℂ, (∀ d : ℕ, ‖a d‖ ≤ (d.divisors.card : ℝ)) →
      (∀ d : ℕ, a d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
      cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ d ∈ n.divisors, a d * b (n / d)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤ E := by
  let a (d : ℕ) : ℂ :=
    if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z) ∧
      (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
    then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  let b (k : ℕ) : ℂ :=
    ((k.divisors.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
      M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ)
  have ⟨ha, has, hb⟩ := leaf_case2_coeff_bound z Z M j
  refine Eq.trans_le ?_ (hTypeII a b ha has hb)
  unfold cofactorEnergy quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : 0 < n := by
    have : 0 < (n : ℝ) := (half_pos (Real.sqrt_pos.2 hY)).trans_le hnm
    exact_mod_cast this
  rw [cofactorMoebiusWeight, cofactorPrimes, leaf_case2_convolution z Z M j n hn0]


/-- P0088 page 11 Case 1. Sum the type I bound over dyadic blocks of the
convolution variable. The squared dyadic count costs two logarithmic powers. -/
theorem cofactor_typeI_clipped_start {tEnd : ℝ} {X Y H α U E : ℝ} (c : ℕ → ℂ)
    (hX : 3 ≤ X) (hYX : Y ≤ X) (hab : Y / 4 ≤ tEnd) (hE : 0 ≤ E)
    (hsupp : ∀ n : ℕ, c n ≠ 0 → (n : ℝ) < U)
    (hI : ∀ R : ℝ, 1 ≤ R → R ≤ U →
      cofactorEnergy Y H α (Y / 4) tEnd
        (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => R ≤ (d : ℝ) ∧ (d : ℝ) < 2 * R), c d)
        ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ d ∈ n.divisors, c d) ≤
      9 * Real.log X ^ 2 * E := by
  let w (j n : ℕ) := ∑ d ∈ n.divisors.filter
    (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j), c d
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hs : Real.sqrt Y ≤ X := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) :
      (∑ d ∈ n.divisors, c d) = ∑ j ∈ Finset.range J, w j n := by
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans (hs.trans_lt hJ)
    have hnN : n < 2 ^ J := by exact_mod_cast hn'
    refine dyadic_partition _ J _ fun d hd => ?_
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    exact ⟨ne_zero_of_dvd_ne_zero hn0 hdvd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans_lt hnN⟩
  have hpiece (j : ℕ) : cofactorEnergy Y H α (Y / 4) tEnd (w j) ≤ E := by
    by_cases hj : (2 : ℝ) ^ j ≤ U
    · exact hI _ (one_le_pow₀ (by norm_num)) hj
    · have hzero (n : ℕ) : w j n = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        by_contra h
        exact hj (((Finset.mem_filter.mp hd).2.1.trans_lt (hsupp d h)).le)
      simpa only [cofactorEnergy, quadraticEnergy, hzero, zero_mul, Finset.sum_const_zero,
        norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num), intervalIntegral.integral_zero] using hE
  have heq : cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ d ∈ n.divisors, c d) =
      cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ j ∈ Finset.range J, w j n) := by
    unfold cofactorEnergy quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    rw [hw n (Finset.mem_filter.mp hn).1]
  rw [heq]
  refine (dyadic_mean_square_le (squareWindow Y) J w
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) tEnd E hab (fun j _ => hpiece j)).trans ?_
  have hpos : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hpos hJL 2
  apply mul_le_mul_of_nonneg_right _ hE
  linarith [show (3 * Real.log X) ^ 2 = 9 * Real.log X ^ 2 by ring]

end LeanLab.KumchevLiu2007.BlockSplit628
