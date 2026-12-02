/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorPrefixReindex628
import LeanLab.KumchevLiu2007.CofactorPrefixRanks628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 12 Case 3 and page 10 Lemma 3.3.
On one dyadic prefix block, remove the order comparison of prime factors,
the two ends of the product block, and the threshold crossing comparison.
The unrestricted weighted quadratic mean square is supplied uniformly in
the two coefficients. The squared loss pays for four comparisons of ranks.
The coefficient separating each comparison must be independent of t. -/
theorem cofactor_case3_perron628 (Y H α z Z M D V R E : ℝ) (J : ℕ)
    (hY : 1 ≤ Y) (hab : Y / 4 ≤ Y - H) (hJ : Real.sqrt Y < (2 : ℝ) ^ J) (hE : 0 ≤ E)
    (hTypeII : ∀ a b : ℕ → ℂ, a 0 = 0 → (∀ m : ℕ, ‖a m‖ ≤ 1) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          a e * b (n / e)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorPrefixWeight z Z M D V R) ≤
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
      cofactorEnergy Y H α (Y / 4) (Y - H)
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
  have hfull := cofactorEnergy_rank_cuts Y H α R E (J + 2) F clips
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

end LeanLab.KumchevLiu2007.BlockSplit628
