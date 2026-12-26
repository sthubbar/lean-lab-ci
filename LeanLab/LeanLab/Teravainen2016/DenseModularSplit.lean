/-
Split of `paper_dense_modular_progressions_input`, the modular output of the proof of
Theorem 1.3 on page 17 of Teravainen 2016, arXiv 1611.08585v2. Three LEAF lemmas follow the
three steps of the printed proof: the middle third density step, the pigeonhole display (4.6),
and the Green Tao transference step with the wraparound remark. The assembly
`paper_dense_modular_progressions_input_of_leaves` restates the sealed statement and chains the
leaves with no `sorry` of its own. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs
import LeanLab.Teravainen2016.SPLIT_P06_weighted_prime

namespace LeanLab.Teravainen2016

open Finset
open scoped Classical

/-! ### Counting helpers for the middle-third step (leaf 1)

`dms_win` is the integer window `{n | M < 3 n ∧ 3 n < 2 M}`, the middle third of the scale `M`;
it is the interval `[M/3 + 1, (2M-1)/3]`.  The density transfer runs down a halving chain of
scales `ch (k+1) = ⌈(3 ⌊ch k / 3⌋ + 1)/2⌉`, whose windows abut and overlap at most twice. -/

private theorem dms_hi_iff (M n : ℕ) (hn : 1 ≤ n) :
    3 * n < 2 * M ↔ n ≤ (2 * M - 1) / 3 := by
  omega

private theorem dms_lo_iff (M n : ℕ) (hn : 1 ≤ n) :
    M < 3 * n ↔ M / 3 + 1 ≤ n := by
  omega

/-- The window of scale `M` over a set `A`, written with an interval. -/
private theorem dms_win_eq (A : Set ℕ) (M : ℕ) :
    ((range M).filter (fun n => M < 3 * n ∧ 3 * n < 2 * M ∧ n ∈ A))
      = ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)) := by
  ext n
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, by omega, h3⟩

/-- The halving step of the scale chain. -/
private theorem dms_prev_lt {m : ℕ} (hm : 2 ≤ m) : (3 * (m / 3) + 2) / 2 < m := by
  omega

/-- The top of the next window down is the bottom of this window minus one. -/
private theorem dms_prev_top {m : ℕ} :
    (2 * ((3 * (m / 3) + 2) / 2) - 1) / 3 = m / 3 := by
  omega

/-- Every element of the next window down lies below the next scale's middle third. -/
private theorem dms_prev_bound {m n : ℕ} (hn : 1 ≤ n) :
    3 * n < 2 * ((3 * (m / 3) + 2) / 2) → n ≤ m / 3 := by
  intro h
  have := (dms_hi_iff _ _ hn).mp h
  omega

/-- The halving step, monotone. -/
private theorem dms_prev_le {m : ℕ} (hm : 1 ≤ m) : (3 * (m / 3) + 2) / 2 ≤ m := by
  omega

/-- Two halving steps shrink the scale by at least a factor two. -/
private theorem dms_two_step {m : ℕ} (hm : 2 ≤ m) :
    2 * ((3 * (((3 * (m / 3) + 2) / 2) / 3) + 2) / 2) ≤ m := by
  omega

/-- The scale chain is the iterate of the halving step. -/
private theorem dms_iter_succ (M k : ℕ) :
    ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      = (3 * ((((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3) + 2) / 2 := by
  rw [Function.iterate_succ_apply']

/-- The scale chain, composed form. -/
private theorem dms_iter_succ' (M k : ℕ) :
    ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) ((3 * (M / 3) + 2) / 2) := by
  rw [Function.iterate_succ_apply]

/-- The scale chain stays positive. -/
private theorem dms_iter_ge (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, 1 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k
  induction k with
  | zero => simpa using hM
  | succ k ih => rw [dms_iter_succ]; omega

/-- The scale chain is nonincreasing. -/
private theorem dms_iter_mono (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k
  rw [dms_iter_succ]
  exact dms_prev_le (dms_iter_ge M hM k)

/-- Two steps of the scale chain shrink it by a factor two. -/
private theorem dms_iter_two (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, 2 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M →
      2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 2]) M)
        ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k hk
  have e : ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 2]) M
      = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[2])
          (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) := by
    rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply]
  rw [e]
  have h2 : ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[2])
      (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M)
      = (3 * (((3 * ((((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3) + 2) / 2) / 3)
          + 2) / 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [h2]
  exact dms_two_step hk

/-- **The tiling of a middle third by halved scales.** Every `m` in the middle third of `M`
lies in the middle third of one of the halved scales `M, ⌊M/2⌋, …`. -/
private theorem dms_cover (M : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M - 1) / 3 →
      ∃ k : ℕ, k ≤ M ∧
        (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3 + 1 ≤ m ∧
        m ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) - 1) / 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro m hm1 hm2
    rcases Nat.lt_or_ge m (M / 3 + 1) with h | h
    · have hM2 : 2 ≤ M := by omega
      obtain ⟨k, hk, h1, h2⟩ := ih ((3 * (M / 3) + 2) / 2) (dms_prev_lt hM2) m hm1 (by
        rw [dms_prev_top]
        omega)
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [dms_iter_succ']; exact h1
      · rw [dms_iter_succ']; exact h2
    · refine ⟨0, by omega, ?_, ?_⟩
      · simpa using h
      · simpa using hm2

/-- The middle third of the scale `(3N+2)/2` ends at `N`. -/
private theorem dms_top (N : ℕ) (hN : 1 ≤ N) : (2 * ((3 * N + 2) / 2) - 1) / 3 = N := by
  omega

/-- `N` itself lies in that middle third. -/
private theorem dms_top_mem (N : ℕ) (hN : 1 ≤ N) : 3 * N < 2 * ((3 * N + 2) / 2) := by
  omega

/-- The scale chain is monotone in its index. -/
private theorem dms_iter_le_of_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ k k' : ℕ, k ≤ k' → ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k']) M
      ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k k' h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ ih
    rw [show k + (d + 1) = (k + d) + 1 by omega]
    exact dms_iter_mono M hM (k + d)

/-- Two middle thirds of scales at least two halving steps apart are disjoint. -/
private theorem dms_disj (M : ℕ) (hM : 1 ≤ M) (n i j : ℕ) (hn : 1 ≤ n) (hij : j + 2 ≤ i)
    (h1 : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) / 3 + 1 ≤ n)
    (h2 : n ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) - 1) / 3)
    (h3 : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) / 3 + 1 ≤ n)
    (h4 : n ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) - 1) / 3) : False := by
  have hA : 3 * n < 2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) :=
    (dms_hi_iff _ n hn).mpr h2
  have hB : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) < 3 * n :=
    (dms_lo_iff _ n hn).mpr h3
  have hB2 : 2 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M := by
    have := (dms_hi_iff _ n hn).mpr h4
    omega
  have hle := dms_iter_le_of_le M hM (j + 2) i hij
  have htwo := dms_iter_two M hM j hB2
  omega

/-- Elements of `𝒫*` are at least two. -/
private theorem dms_pStar_ge_two {n : ℕ} (hn : n ∈ PStar) : 2 ≤ n := by
  obtain ⟨hp, -⟩ := hn
  exact hp.two_le

/-- Initial-segment counts are monotone. -/
private theorem dms_seg_mono (S : Set ℕ) (M M' : ℕ) (h : M ≤ M') :
    ((Icc 1 M).filter (fun n => n ∈ S)).card ≤ ((Icc 1 M').filter (fun n => n ∈ S)).card := by
  apply Finset.card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

/-- LEAF: page 17, proof of Theorem 1.3, first sentence. If `A ⊆ 𝒫*` has positive upper density
in `𝒫*`, there is `δ > 0` with `|A ∩ (N/3, 2N/3)| ≥ δ |𝒫* ∩ (N/3, 2N/3)|` for `N` in an infinite
set of positive integers. Class HARD: passing from initial segments to middle thirds uses the
order of magnitude of the count of `𝒫*` up to `x`. -/
theorem leaf_middle_third_density_T13 (A : Set ℕ) (hA : A ⊆ PStar)
    (hδ : PosUpperDensityIn A PStar) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      δ * (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar} : ℝ) ≤
        (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A} : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := hδ
  set d : ℝ := min (c / 4) (1 / 2) with hd
  have hd0 : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
  have hdle : d ≤ c / 4 := by rw [hd]; exact min_le_left _ _
  have hd1 : d < 1 := by rw [hd]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcd : 0 < c - 2 * d := by linarith
  refine ⟨d, hd0, hd1, ?_⟩
  intro X
  by_contra hcon
  push_neg at hcon
  set winA : ℕ → ℕ := fun M => ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)).card with hwinA
  set winP : ℕ → ℕ := fun M => ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ PStar)).card with hwinP
  set segA : ℕ → ℕ := fun M => ((Icc 1 M).filter (fun n => n ∈ A)).card with hsegA
  set segP : ℕ → ℕ := fun M => ((Icc 1 M).filter (fun n => n ∈ PStar)).card with hsegP
  have hcntP : ∀ M : ℕ, countIn PStar M = segP M := fun M => by rw [hsegP]; rfl
  have hcntA : ∀ M : ℕ, countIn A M = segA M := fun M => by rw [hsegA]; rfl
  have hconA : ∀ M : ℕ, X ≤ M → (winA M : ℝ) < d * (winP M : ℝ) := by
    intro M hM
    have h1 := hcon M hM
    have eA : ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)).card = winA M := by
      rw [hwinA]
    have eP : ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ PStar)).card = winP M := by
      rw [hwinP]
    rw [dms_win_eq A M, dms_win_eq PStar M, eA, eP] at h1
    exact h1
  -- the main estimate at one scale
  have key : ∀ N : ℕ, 2 ≤ N → (segA N : ℝ) ≤ 2 * d * (segP N : ℝ) + 2 * X := by
    intro N hN
    set M0 : ℕ := (3 * N + 2) / 2 with hM0
    set ch : ℕ → ℕ := fun k => ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M0 with hch
    have hchk : ∀ k, ch k = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M0 := fun k => by rw [hch]
    have hM01 : 1 ≤ M0 := by omega
    set win : ℕ → Finset ℕ := fun M => Icc (M / 3 + 1) ((2 * M - 1) / 3) with hwin
    have hwinmem : ∀ (M n : ℕ), n ∈ win M ↔ M / 3 + 1 ≤ n ∧ n ≤ (2 * M - 1) / 3 := by
      intro M n
      rw [hwin]
      exact mem_Icc
    have hwinA' : ∀ M, winA M = ((win M).filter (fun n => n ∈ A)).card := by
      intro M; rw [hwinA, hwin]
    have hwinP' : ∀ M, winP M = ((win M).filter (fun n => n ∈ PStar)).card := by
      intro M; rw [hwinP, hwin]
    have htop : (2 * M0 - 1) / 3 = N := by rw [hM0]; exact dms_top N (by omega)
    have hsub : (Icc 1 N).filter (fun n => n ∈ A) ⊆
        (range (M0 + 1)).biUnion (fun k => (win (ch k)).filter (fun n => n ∈ A)) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨hn1, hn2⟩, hnA⟩ := hn
      obtain ⟨k, hk, h1, h2⟩ := dms_cover M0 n hn1 (by rw [htop]; exact hn2)
      have e1 : ch k / 3 + 1 ≤ n := by rw [hchk k]; exact h1
      have e2 : n ≤ (2 * ch k - 1) / 3 := by rw [hchk k]; exact h2
      refine mem_biUnion.mpr ⟨k, ?_, ?_⟩
      · simp only [mem_range]; omega
      · simp only [mem_filter, hwinmem]; exact ⟨⟨e1, e2⟩, hnA⟩
    have hstep1 : segA N ≤ ∑ k ∈ range (M0 + 1), winA (ch k) := by
      have h0 : segA N ≤
          ((range (M0 + 1)).biUnion (fun k => (win (ch k)).filter (fun n => n ∈ A))).card := by
        rw [hsegA]; exact Finset.card_le_card hsub
      refine le_trans h0 (le_trans (Finset.card_biUnion_le
        (s := range (M0 + 1)) (t := fun k => (win (ch k)).filter (fun n => n ∈ A))) ?_)
      exact le_of_eq (Finset.sum_congr rfl (fun k _ => (hwinA' (ch k)).symm))
    have hdw : ∀ a ∈ range (M0 + 1), ∀ b ∈ range (M0 + 1), a ≠ b → a % 2 = b % 2 →
        Disjoint (win (ch a)) (win (ch b)) := by
      intro a ha b hb hab hpar
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [hwinmem] at hn1 hn2
      obtain ⟨ha1, ha2⟩ := hn1
      obtain ⟨hb1, hb2⟩ := hn2
      rw [hchk a] at ha1 ha2
      rw [hchk b] at hb1 hb2
      have hch1 : 1 ≤ ch a := by
        have h := dms_iter_ge M0 hM01 a
        rwa [← hchk a] at h
      have hn1' : 1 ≤ n := by omega
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hp2 : a + 2 ≤ b := by
          rcases Nat.lt_or_ge b (a + 2) with h | h
          · have hb' : b = a + 1 := by omega
            omega
          · exact h
        exact dms_disj M0 hM01 n b a hn1' hp2 hb1 hb2 ha1 ha2
      · have hp2 : b + 2 ≤ a := by
          rcases Nat.lt_or_ge a (b + 2) with h | h
          · have ha' : a = b + 1 := by omega
            omega
          · exact h
        exact dms_disj M0 hM01 n a b hn1' hp2 ha1 ha2 hb1 hb2
    have hdisj : ∀ a ∈ range (M0 + 1), ∀ b ∈ range (M0 + 1), a ≠ b → a % 2 = b % 2 →
        Disjoint ((win (ch a)).filter (fun n => n ∈ PStar))
          ((win (ch b)).filter (fun n => n ∈ PStar)) := by
      intro a ha b hb hab hpar
      exact (hdw a ha b hb hab hpar).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hpar : ∀ S : Finset ℕ, S ⊆ range (M0 + 1) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a % 2 = b % 2) →
        ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) ≤ (segP N : ℝ) := by
      intro S hS hpp
      have hpd : (S : Set ℕ).PairwiseDisjoint (fun k => (win (ch k)).filter (fun n => n ∈ PStar)) := by
        intro a ha b hb hab
        exact hdisj a (hS ha) b (hS hb) hab (hpp a ha b hb hab)
      have h1 : (∑ k ∈ S, winP (ch k))
          = (S.biUnion (fun k => (win (ch k)).filter (fun n => n ∈ PStar))).card := by
        rw [Finset.card_biUnion hpd]
      have h2 : (S.biUnion (fun k => (win (ch k)).filter (fun n => n ∈ PStar))).card
          ≤ segP N := by
        rw [hsegP]
        apply Finset.card_le_card
        intro n hn
        simp only [mem_biUnion, mem_filter, hwinmem] at hn
        obtain ⟨k, -, ⟨hk1, hk2⟩, hnP⟩ := hn
        have hchge : 1 ≤ ch k := by
          have h := dms_iter_ge M0 hM01 k
          rwa [← hchk k] at h
        have hchle : ch k ≤ M0 := by
          have h := dms_iter_le_of_le M0 hM01 0 k (by omega)
          rw [hchk k]
          simpa using h
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hnP⟩
        calc n ≤ (2 * ch k - 1) / 3 := hk2
          _ ≤ (2 * M0 - 1) / 3 := by omega
          _ = N := htop
      rw [h1]
      exact_mod_cast h2
    have hthr : ∀ S : Finset ℕ, S ⊆ range (M0 + 1) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a % 2 = b % 2) →
        ((∑ k ∈ S, winA (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) + X := by
      intro S hS hpp
      have hsplit2 := Finset.sum_filter_add_sum_filter_not S (fun k => X ≤ ch k)
        (fun k => winA (ch k))
      have hbig : ((∑ k ∈ S.filter (fun k => X ≤ ch k), winA (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact le_of_lt (hconA (ch k) (mem_filter.mp hk).2)
      have hsmall : ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ) ≤ X := by
        have hlt : ∀ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), ch k < X := by
          intro k hk
          simpa using (mem_filter.mp hk).2
        have hle1 : (∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k))
            ≤ ∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card := by
          apply Finset.sum_le_sum
          intro k hk
          rw [hwinA']
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have hpd : ((S.filter (fun k => ¬ (X ≤ ch k)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun k => win (ch k)) := by
          intro a ha b hb hab
          have ha' : a ∈ S := (mem_filter.mp ha).1
          have hb' : b ∈ S := (mem_filter.mp hb).1
          exact hdw a (hS ha') b (hS hb') hab (hpp a ha' b hb' hab)
        have h2 : (∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card)
            = ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card := by
          rw [Finset.card_biUnion hpd]
        have h3 : ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card ≤ X := by
          have hsubx : (S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))
              ⊆ range X := by
            intro n hn
            simp only [mem_biUnion, hwinmem] at hn
            obtain ⟨k, hk, h1, h2⟩ := hn
            have hltk : ch k < X := hlt k hk
            have h2' : (2 * ch k - 1) / 3 ≤ ch k := by omega
            exact mem_range.mpr (lt_of_le_of_lt h2 (lt_of_le_of_lt h2' hltk))
          calc ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card
              ≤ (range X).card := Finset.card_le_card hsubx
            _ = X := Finset.card_range X
        calc ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ)
            ≤ ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card : ℕ) : ℝ) := by
              exact_mod_cast hle1
          _ = (((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card : ℝ) := by
              rw [h2]
          _ ≤ X := by exact_mod_cast h3
      have hsum : ((∑ k ∈ S, winA (ch k) : ℕ) : ℝ)
          = ((∑ k ∈ S.filter (fun k => X ≤ ch k), winA (ch k) : ℕ) : ℝ)
            + ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ) := by
        rw [← hsplit2, Nat.cast_add]
      have hmono : ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ)
          ≤ ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      have hmul : d * ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmono hd0.le
      linarith
    set Se : Finset ℕ := (range (M0 + 1)).filter (fun k => k % 2 = 0) with hSe
    set So : Finset ℕ := (range (M0 + 1)).filter (fun k => ¬ (k % 2 = 0)) with hSo
    have hsum2 : ((∑ k ∈ range (M0 + 1), winA (ch k) : ℕ) : ℝ)
        = ((∑ k ∈ Se, winA (ch k) : ℕ) : ℝ) + ((∑ k ∈ So, winA (ch k) : ℕ) : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not (range (M0 + 1)) (fun k => k % 2 = 0)
        (fun k => winA (ch k))
      rw [← hSe, ← hSo] at h
      rw [← h, Nat.cast_add]
    have hSeS : Se ⊆ range (M0 + 1) := by rw [hSe]; exact Finset.filter_subset _ _
    have hSoS : So ⊆ range (M0 + 1) := by rw [hSo]; exact Finset.filter_subset _ _
    have hSeP : ∀ a ∈ Se, ∀ b ∈ Se, a ≠ b → a % 2 = b % 2 := by
      intro a ha b hb _
      simp only [hSe, mem_filter] at ha hb
      rw [ha.2, hb.2]
    have hSoP : ∀ a ∈ So, ∀ b ∈ So, a ≠ b → a % 2 = b % 2 := by
      intro a ha b hb _
      simp only [hSo, mem_filter] at ha hb
      omega
    have hAe := hthr Se hSeS hSeP
    have hAo := hthr So hSoS hSoP
    have hPe := hpar Se hSeS hSeP
    have hPo := hpar So hSoS hSoP
    have hm1 : d * ((∑ k ∈ Se, winP (ch k) : ℕ) : ℝ) ≤ d * (segP N : ℝ) :=
      mul_le_mul_of_nonneg_left hPe hd0.le
    have hm2 : d * ((∑ k ∈ So, winP (ch k) : ℕ) : ℝ) ≤ d * (segP N : ℝ) :=
      mul_le_mul_of_nonneg_left hPo hd0.le
    have hcast : (segA N : ℝ) ≤ ((∑ k ∈ range (M0 + 1), winA (ch k) : ℕ) : ℝ) := by
      exact_mod_cast hstep1
    rw [hsum2] at hcast
    linarith
  -- the density points force the number of elements of `𝒫*` to be bounded
  set Kb : ℝ := 2 * X / (c - 2 * d) with hKb
  have hbdd : ∀ M : ℕ, (segP M : ℝ) < Kb := by
    intro M
    obtain ⟨N, hN, hNc⟩ := hc (max M (max 2 X))
    rw [hcntP, hcntA] at hNc
    have hNM : M ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hXN : X ≤ (3 * N + 2) / 2 := by
      have : X ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      omega
    have hkey := key N hN2
    have hseg : (segP M : ℝ) ≤ (segP N : ℝ) := by
      exact_mod_cast dms_seg_mono PStar M N hNM
    have hlt : (c - 2 * d) * (segP N : ℝ) < 2 * (X : ℝ) := by linarith
    have hres : (segP N : ℝ) < Kb := by
      rw [hKb, lt_div_iff₀ hcd]
      linarith
    linarith
  have hfin : PStar.Finite := by
    by_contra hinf
    have hinf' : PStar.Infinite := hinf
    obtain ⟨t, ht, htc⟩ := hinf'.exists_subset_card_eq ⌈Kb⌉₊
    have hcardle : (t.card : ℝ) < Kb := by
      have hbound : ∀ n ∈ t, 2 ≤ n := fun n hn => dms_pStar_ge_two (ht (by simpa using hn))
      have hsub2 : (t : Set ℕ) ⊆ Icc 1 (t.sup id) := by
        intro n hn
        simp only [Finset.mem_coe, mem_Icc]
        exact ⟨by have h := hbound n (by simpa using hn); omega,
          Finset.le_sup (f := id) (by simpa using hn)⟩
      have hle : t.card ≤ segP (t.sup id) := by
        rw [hsegP]
        apply Finset.card_le_card
        intro n hn
        rw [mem_filter]
        exact ⟨hsub2 (by simpa using hn), ht (by simpa using hn)⟩
      have h1 : (t.card : ℝ) ≤ (segP (t.sup id) : ℝ) := by exact_mod_cast hle
      have h2 := hbdd (t.sup id)
      linarith
    rw [htc] at hcardle
    have h2 : Kb ≤ ((⌈Kb⌉₊ : ℕ) : ℝ) := Nat.le_ceil Kb
    linarith
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove hfin
  have hpz : winP (max X (3 * B + 1)) = 0 := by
    rw [hwinP, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have h4 := hB h3
    have h5 : 3 * B + 1 ≤ max X (3 * B + 1) := le_max_right _ _
    omega
  have hlast := hconA (max X (3 * B + 1)) (le_max_left _ _)
  rw [hpz] at hlast
  push_cast at hlast
  have hnn : (0 : ℝ) ≤ (winA (max X (3 * B + 1)) : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### The amenable residue class of an element of `𝒫*` (input to display (4.6))

Page 17 of the paper: if `n = x² + y² + 1 ∈ (N/3, 2N/3)` is a prime with `(x, y) = 1` and
`N ≥ 10 W`, then `(n, W) = (n - 1, s(W)) = 1` and `4 ∤ n - 1`; consequently `n` lies in
exactly one amenable class `W n' + B` with `1 ≤ B ≤ W`.  That is the decomposition behind

`∑_{1 ≤ B ≤ W, W n + B amenable} |A_B ∩ (N/3, 2N/3)| = |A ∩ (N/3, 2N/3)|`

of the proof of Theorem 1.3.  Lemmas 1 to 5 below finish this step; display (4.6) itself still
needs the lower bound for `|𝒫* ∩ (N/3, 2N/3)|` (Proposition 3.2 with `χ ≡ 1`). -/

/-- `W = 2^J · 27 · ∏_{5 ≤ p ≤ w} p` is positive. -/
private theorem dms_W_pos (J w : ℕ) : 0 < WW J w := by
  have h2 : (0 : ℤ) < 2 ^ J := by positivity
  have hP : (0 : ℤ) < ∏ p ∈ Sw w, (p : ℤ) :=
    Finset.prod_pos (fun p hp => by have := (Sw_spec w p hp).2; positivity)
  rw [WW, Wmod]
  exact mul_pos (mul_pos h2 (by norm_num)) hP

/-- `27 ∣ W`. -/
private theorem dms_W_dvd_27 (J w : ℕ) : (27 : ℤ) ∣ WW J w :=
  ⟨2 ^ J * ∏ p ∈ Sw w, (p : ℤ), by rw [WW, Wmod]; ring⟩

/-- `3 ∣ W`. -/
private theorem dms_W_dvd_3 (J w : ℕ) : (3 : ℤ) ∣ WW J w :=
  (by norm_num : (3 : ℤ) ∣ 27).trans (dms_W_dvd_27 J w)

/-- `J ≥ 3` splits the factor `2^J` as `8 · 2^(J-3)`. -/
private theorem dms_two_pow_split (J : ℕ) (hJ : 3 ≤ J) :
    ∃ c : ℤ, (2 : ℤ) ^ J = 8 * c := by
  have h1 : (2 : ℤ) ^ J = 2 ^ (3 + (J - 3)) := by
    congr 1
    omega
  refine ⟨2 ^ (J - 3), ?_⟩
  rw [h1, pow_add]
  norm_num

/-- `8 ∣ W`. -/
private theorem dms_W_dvd_8 (J w : ℕ) (hJ : 5 ≤ J) : (8 : ℤ) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  exact ⟨c * 27 * ∏ p ∈ Sw w, (p : ℤ), by rw [WW, Wmod, hc]; ring⟩

/-- `(6 : ℤ)^3 = 216 ∣ W`, the hypothesis (i) of amenability. -/
private theorem dms_W_dvd_216 (J w : ℕ) (hJ : 5 ≤ J) : ((6 : ℤ) ^ 3) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  refine ⟨c * ∏ p ∈ Sw w, (p : ℤ), ?_⟩
  have h216 : ((6 : ℤ) ^ 3) = 8 * 27 := by norm_num
  rw [h216, WW, Wmod, hc]
  ring

/-- `24 ∣ W`, the `2^(j+2) 3^(2t+1)` of amenability for `j = 1`, `t = 0`. -/
private theorem dms_W_dvd_24 (J w : ℕ) (hJ : 5 ≤ J) : (24 : ℤ) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  refine ⟨c * 9 * ∏ p ∈ Sw w, (p : ℤ), ?_⟩
  rw [WW, Wmod, hc]
  ring

/-- A primitive sum of two squares is not divisible by `4`. -/
private theorem dms_not_four_dvd {x y : ℤ} (hxy : Int.gcd x y = 1) :
    ¬ (4 : ℤ) ∣ x ^ 2 + y ^ 2 := by
  intro hd
  have hm := Int.emod_eq_zero_of_dvd hd
  rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four] at hm
  have hx : x % 2 = 0 := by omega
  have hy : y % 2 = 0 := by omega
  have hdg := Int.dvd_gcd (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
  rw [hxy] at hdg
  norm_num at hdg

/-- A prime `≡ 3 (mod 4)` does not divide a primitive sum of two squares. -/
private theorem dms_no_sq_sum_dvd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℤ} (hxy : Int.gcd x y = 1) : ¬ (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hzero : ((x : ZMod p)) ^ 2 + ((y : ZMod p)) ^ 2 = 0 := by
    have h : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    simpa using h
  have hxsq : ((x : ZMod p)) ^ 2 = -(((y : ZMod p)) ^ 2) := by
    linear_combination hzero
  by_cases hy : (y : ZMod p) = 0
  · have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    have hy2 : (p : ℤ) ∣ y ^ 2 := by
      obtain ⟨c, hc⟩ := hpy
      exact ⟨c * y, by rw [hc]; ring⟩
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      obtain ⟨c1, h1⟩ := hdvd
      obtain ⟨c2, h2⟩ := hy2
      exact ⟨c1 - c2, by linear_combination h1 - h2⟩
    have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx2
    have hg : (p : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := by
      exact_mod_cast Int.dvd_gcd hpx hpy
    rw [hxy] at hg
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by simpa using hg
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
  · exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxsq) hp4

/-- The predecessor of an element of `𝒫*` is not divisible by `3`. -/
private theorem dms_pstar_three_not_dvd {n : ℕ} (hn : n ∈ PStar) :
    ¬ (3 : ℤ) ∣ (n : ℤ) - 1 := by
  obtain ⟨-, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  rw [hpred]
  exact dms_no_sq_sum_dvd (p := 3) (by norm_num) (by norm_num) hxy

/-- The predecessor of a large element of `𝒫*` is `2` mod `8`. -/
private theorem dms_pstar_pred_mod_eight {n : ℕ} (hn : n ∈ PStar) (hn3 : 3 ≤ n) :
    (n : ℤ) - 1 ≡ 2 [ZMOD 8] := by
  obtain ⟨hp, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  have hnd4 := dms_not_four_dvd hxy
  have hnodd : (n : ℤ) % 2 = 1 := by
    have h2 : n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have heven : (x ^ 2 + y ^ 2) % 2 = 0 := by
    rw [← hpred]
    omega
  have hfour : (x ^ 2 + y ^ 2) % 4 = 2 := by
    have hne : (x ^ 2 + y ^ 2) % 4 ≠ 0 := fun h =>
      hnd4 (Int.dvd_of_emod_eq_zero h)
    omega
  have hsum : (x % 2 + y % 2) % 4 = 2 := by
    have h3 : (x ^ 2 + y ^ 2) % 4 = (x % 2 + y % 2) % 4 := by
      rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four]
    omega
  have hx1 : x % 2 = 1 := by
    have := Int.emod_two_eq_zero_or_one x
    have := Int.emod_two_eq_zero_or_one y
    omega
  have hy1 : y % 2 = 1 := by
    have := Int.emod_two_eq_zero_or_one x
    have := Int.emod_two_eq_zero_or_one y
    omega
  rw [hpred]
  have h8 : (8 : ℤ) ∣ x ^ 2 + y ^ 2 - 2 := by
    obtain ⟨a, ha⟩ := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hx1)
    obtain ⟨b, hb⟩ := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hy1)
    exact ⟨a + b, by linear_combination ha + hb⟩
  have h2 : (8 : ℤ) ∣ 2 - (x ^ 2 + y ^ 2) := by
    have := dvd_neg.mpr h8
    simpa [neg_sub] using this
  exact Int.modEq_iff_dvd.mpr h2

/-- **The amenable class of an element of `𝒫*`.** Every `n ∈ 𝒫*` above `W = WW J w` is
`W m + B` with `1 ≤ m`, `1 ≤ B ≤ W` and `W n' + B` amenable.  This is the decomposition behind
`∑_{1 ≤ B ≤ W, W n + B amenable} |A_B ∩ (N/3, 2N/3)| = |A ∩ (N/3, 2N/3)|` in the proof of
Theorem 1.3 on page 17. -/
private theorem dms_class (J w : ℕ) (hJ : 5 ≤ J) {n : ℕ} (hn : n ∈ PStar)
    (hnW : WW J w < n) :
    ∃ m : ℕ, ∃ B : ℤ, 1 ≤ m ∧ 1 ≤ B ∧ B ≤ WW J w ∧ (n : ℤ) = WW J w * m + B ∧
      Amenable (WW J w) B := by
  obtain ⟨hnp, x, y, hxy, he⟩ := hn
  have hPn : n ∈ PStar := ⟨hnp, x, y, hxy, he⟩
  have hW0 : (0 : ℤ) < WW J w := dms_W_pos J w
  have hW216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hW0 (dms_W_dvd_216 J w hJ)
  have hn3 : 3 ≤ n := by
    have h1 : (3 : ℤ) < (n : ℤ) := by linarith
    omega
  set K : ℕ := (WW J w).toNat with hK
  have hKW : (K : ℤ) = WW J w := by rw [hK]; exact Int.toNat_of_nonneg hW0.le
  have hKpos : 0 < K := by
    have h1 : (0 : ℤ) < (K : ℤ) := by rw [hKW]; exact hW0
    omega
  have hKn : K < n := by
    have h1 : (K : ℤ) < (n : ℤ) := by rw [hKW]; exact hnW
    omega
  set B : ℕ := n % K with hB
  have hBlt : B < K := by rw [hB]; exact Nat.mod_lt _ hKpos
  have hBne : B ≠ 0 := by
    intro h0
    rw [hB] at h0
    have hdvd : K ∣ n := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hnp).mp hdvd with h1 | h1
    · omega
    · omega
  have hB1 : 1 ≤ B := by omega
  have hBK : (B : ℤ) ≤ WW J w := by
    have h1 : B ≤ K := by omega
    have h2 : (B : ℤ) ≤ (K : ℤ) := by exact_mod_cast h1
    rwa [hKW] at h2
  have hdec : n = K * (n / K) + B := by
    rw [hB]
    exact (Nat.div_add_mod n K).symm
  have hZ : (n : ℤ) = WW J w * ((n / K : ℕ) : ℤ) + (B : ℤ) := by
    have hcast : ((n : ℕ) : ℤ) = ((K * (n / K) + B : ℕ) : ℤ) := by exact_mod_cast hdec
    rw [Nat.cast_add, Nat.cast_mul, hKW] at hcast
    exact hcast
  have hdiv : ∀ q : ℕ, (q : ℤ) ∣ WW J w → (q : ℤ) ∣ (n : ℤ) - (B : ℤ) := by
    intro q hq
    have h1 : (WW J w) ∣ (n : ℤ) - (B : ℤ) := by
      refine ⟨((n / K : ℕ) : ℤ), ?_⟩
      linarith [hZ]
    exact hq.trans h1
  refine ⟨n / K, (B : ℤ), ?_, by exact_mod_cast hB1, hBK, hZ, (by omega : (1 : ℤ) ≤ WW J w),
    dms_W_dvd_216 J w hJ, ?_, ?_, ?_⟩
  · rw [Nat.one_le_div_iff hKpos]
    omega
  · rw [Int.isCoprime_iff_nat_coprime]
    have h1 : ((B : ℤ)).natAbs = B := Int.natAbs_natCast B
    have h2 : (WW J w).natAbs = K := by rw [← hKW]; simp
    rw [h1, h2, Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
    have hqB : q ∣ B := hqd.trans (Nat.gcd_dvd_left B K)
    have hqK : q ∣ K := hqd.trans (Nat.gcd_dvd_right B K)
    have hqn : q ∣ n := by
      rw [hdec]
      exact Nat.dvd_add (hqK.mul_right (n / K)) hqB
    have hqe : q = n := (Nat.prime_dvd_prime_iff_eq hq hnp).mp hqn
    have hnK : n ∣ K := hqe ▸ hqK
    have hle : n ≤ K := Nat.le_of_dvd hKpos hnK
    omega
  · intro q hq hq4 hq3 hqd hqB1
    have h1 : (q : ℤ) ∣ (n : ℤ) - (B : ℤ) := hdiv q hqd
    have h2 : (q : ℤ) ∣ ((n : ℤ) - (B : ℤ)) + ((B : ℤ) - 1) := dvd_add h1 hqB1
    have h3 : (q : ℤ) ∣ (n : ℤ) - 1 := by
      convert h2 using 2
      ring
    have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
    rw [hpred] at h3
    exact dms_no_sq_sum_dvd hq hq4 hxy h3
  · have hcong8 : (B : ℤ) ≡ (n : ℤ) [ZMOD 8] :=
      Int.modEq_iff_dvd.mpr (hdiv 8 (dms_W_dvd_8 J w hJ))
    have hB8 : (B : ℤ) - 1 ≡ 2 [ZMOD 8] := by
      have h1 : (B : ℤ) - 1 ≡ (n : ℤ) - 1 [ZMOD 8] := hcong8.sub (Int.ModEq.refl 1)
      exact h1.trans (dms_pstar_pred_mod_eight hPn hn3)
    obtain ⟨h, hh⟩ : ∃ h : ℤ, (B : ℤ) - 1 = 2 + 8 * h := by
      have hd : (8 : ℤ) ∣ 2 - ((B : ℤ) - 1) := Int.modEq_iff_dvd.mp hB8
      obtain ⟨c, hc⟩ := hd
      exact ⟨-c, by linarith⟩
    refine ⟨1, 0, h, ?_, ?_, dms_W_dvd_24 J w hJ⟩
    · have e : ((2 : ℤ) ^ 1 * 3 ^ (2 * 0) * (4 * h + 1)) = 2 * (4 * h + 1) := by norm_num
      rw [e]
      linarith
    · intro hthree
      have hB3 : (3 : ℤ) ∣ (B : ℤ) - 1 := by
        have hm : (3 : ℤ) ∣ 2 * (4 * h + 1) := dvd_mul_of_dvd_right hthree 2
        have e : 2 * (4 * h + 1) = (B : ℤ) - 1 := by linarith
        rwa [e] at hm
      have h1 : (3 : ℤ) ∣ (n : ℤ) - (B : ℤ) := hdiv 3 (dms_W_dvd_3 J w)
      have h2 : (3 : ℤ) ∣ ((n : ℤ) - (B : ℤ)) + ((B : ℤ) - 1) := dvd_add h1 hB3
      have h3 : (3 : ℤ) ∣ (n : ℤ) - 1 := by
        convert h2 using 2
        ring
      exact dms_pstar_three_not_dvd hPn h3

/-! ### The Mertens product bound `φ(W)/W ≤ 1/log w`

The pigeonhole step needs `log w ≤ W/φ(W)`, equivalently `φ(W)/W ≤ 1/log w`; Mathlib has no
Mertens product theorem.  The three lemmas below are the proof of
`LeanLab.AlmostPrimes.Decomp1528b.harmonic_mul_prod_le`,
`LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_upper` and
`LeanLab.Teravainen2016.NormalizationSplit.totient_ratio_le_inv_log`, reproduced here as private
lemmas so that the leaf closes on the imports of this file alone.  They are sorry-free there and
sorry-free here. -/

/-- `Nat.primesLE N` is already a finset of primes. -/
private theorem dms_primesLE_filter (N : ℕ) :
    (Nat.primesLE N).filter Nat.Prime = Nat.primesLE N := by
  ext p
  simp [Nat.mem_primesLE]

/-- Euler product against the harmonic sum: `H_N · ∏_{p ≤ N} (1 - 1/p) ≤ 1`, because
`∏_{p ≤ N} (1 - 1/p)⁻¹ = ∏_{p ≤ N} Σ_k p^{-k} ≥ Σ_{n ≤ N} 1/n`. -/
private theorem dms_harmonic_mul_prod_le (N : ℕ) :
    (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) ≤ 1 := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hsmall : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hseries := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) hsmall (Nat.primesLE N)
  have hfilter : (Nat.primesLE N).filter Nat.Prime = Nat.primesLE N := dms_primesLE_filter N
  have hmem : ∀ n ∈ Icc 1 N, n ∈ Nat.factoredNumbers (Nat.primesLE N) := by
    intro n hn
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    refine ⟨by have := (mem_Icc.mp hn).1; omega, ?_⟩
    intro p hpn hp _
    exact Nat.mem_primesLE.mpr ⟨le_trans hpn (mem_Icc.mp hn).2, hp⟩
  have hsum := sum_le_hasSum
    ((Icc 1 N).subtype (fun n => n ∈ Nat.factoredNumbers (Nat.primesLE N)))
    (fun n _ => show 0 ≤ f n by dsimp [f]; positivity) hseries.2
  rw [hfilter] at hsum
  have hH : (harmonic N : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p)⁻¹ := by
    change (∑ n ∈ (Icc 1 N).subtype (fun n => n ∈ Nat.factoredNumbers (Nat.primesLE N)),
      ((n : ℕ) : ℝ)⁻¹) ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ at hsum
    rw [sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) hmem] at hsum
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hsum
  have hP : 0 < ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) := by
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    exact sub_pos.mpr ((div_lt_one hp0).2 hp1)
  rw [prod_inv_distrib] at hH
  calc (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p)
      ≤ (∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p))⁻¹ *
          ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_right hH hP.le
    _ = 1 := inv_mul_cancel₀ hP.ne'

/-- Elementary Mertens product upper bound: `∏_{p ≤ x} (1 - 1/p) ≤ 1/log x` for real `x ≥ 2`. -/
private theorem dms_mertens_prod_upper {x : ℝ} (hx : 2 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) ≤ 1 / Real.log x := by
  set N := ⌊x⌋₊
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hl1 : Real.log x ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Real.log_le_log (by linarith) hxN.le
  have hH := log_add_one_le_harmonic N
  have hP := dms_harmonic_mul_prod_le N
  have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) := by
    refine prod_nonneg fun p hp => ?_
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  rw [le_div_iff₀ hlx]
  have : Real.log x * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) ≤
      (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) :=
    mul_le_mul_of_nonneg_right (le_trans hl1 hH) hP0
  linarith

/-- `w` is at least `10`. -/
private theorem dms_wBig_ge_ten : (10 : ℝ) ≤ wBig := by
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))

/-- `φ(W)/W ≤ 1/log w` for `W = 2^J · 27 · ∏_{5 ≤ p ≤ w} p`. -/
private theorem dms_phi_ratio_le (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    (Nat.totient (WW J w).toNat : ℝ) / WW J w ≤ 1 / Real.log w := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  push_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : Nat.primesLE w ⊆ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpw : p ≤ w := Nat.le_of_mem_primesLE hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hn0⟩
    rw [hn]
    by_cases h2 : p = 2
    · subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
    by_cases h3 : p = 3
    · subst h3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
    have h5 : 5 ≤ p := by
      have := hpp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
      · subst h4; exact absurd hpp (by decide)
      · exact h4
    apply Dvd.dvd.mul_left
    apply dvd_prod_of_mem
    simp only [Sw, mem_filter, mem_Icc]
    exact ⟨⟨h5, hpw⟩, hpp⟩
  have hfac : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hle : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ n.primeFactors \ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      prod_le_one₀ (fun p hp => (hfac p (sdiff_subset hp)).1)
        (fun p hp => (hfac p (sdiff_subset hp)).2)
    have h2 : 0 ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) :=
      prod_nonneg fun p hp => (hfac p (hsub hp)).1
    nlinarith
  have hm := dms_mertens_prod_upper (x := (w : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hm
  simp only [one_div] at hm ⊢
  exact hle.trans hm

/-- `log w ≤ W/φ(W)`. -/
private theorem dms_log_le_W_phi (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    Real.log w ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hW0 : (0 : ℤ) < WW J w := dms_W_pos J w
  have hpos : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by
    have : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hle := dms_phi_ratio_le J w hJ hw
  have hBpos : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW0
  rw [le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos hBpos hlw))
  have e1 : (Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ) * ((WW J w : ℝ) * Real.log w) =
      (Nat.totient (WW J w).toNat : ℝ) * Real.log w := by
    field_simp
  have e2 : (1 / Real.log w) * ((WW J w : ℝ) * Real.log w) = (WW J w : ℝ) := by
    field_simp
  rw [e1, e2] at hmul
  simpa [mul_comm] using hmul



/-! ### Elementary counting lemmas for the pigeonhole step (display (4.6)) -/

/-- `N/3 < n` in the integer form used by `dyad` and `fW`. -/
private theorem dms_win_lo (N n : ℕ) : (N : ℝ) / 3 < (n : ℝ) ↔ N < 3 * n := by
  have key : (N : ℝ) < (n : ℝ) * 3 ↔ (N : ℝ) < 3 * (n : ℝ) := by rw [mul_comm]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), key]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `n < 2N/3` in the integer form used by `dyad` and `fW`. -/
private theorem dms_win_hi (N n : ℕ) : (n : ℝ) < 2 * N / 3 ↔ 3 * n < 2 * N := by
  have key : (n : ℝ) * 3 < 2 * (N : ℝ) ↔ 3 * (n : ℝ) < 2 * (N : ℝ) := by rw [mul_comm]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), key]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `dyad M` has at least `M/6` elements for `M ≥ 12`. -/
private theorem dms_dyad_card_ge (M : ℕ) (hM : 12 ≤ M) :
    (M : ℝ) / 6 ≤ ((dyad M).card : ℝ) := by
  have hsub : Finset.Ico (M / 3 + 1) (2 * M / 3) ⊆ dyad M := by
    intro n hn
    simp only [dyad, mem_filter, mem_range, mem_Ico] at hn ⊢
    obtain ⟨h1, h2⟩ := hn
    refine ⟨by omega, ?_, (dms_win_hi M n).mpr (by omega)⟩
    have h3 : M ≤ 3 * n := by omega
    have h4 : (M : ℝ) ≤ 3 * n := by exact_mod_cast h3
    linarith
  have hle : (Finset.Ico (M / 3 + 1) (2 * M / 3)).card ≤ (dyad M).card :=
    Finset.card_le_card hsub
  have hgt : M / 3 + 1 ≤ 2 * M / 3 := by omega
  have hcard : ((Finset.Ico (M / 3 + 1) (2 * M / 3)).card : ℝ)
      = ((2 * M / 3 : ℕ) : ℝ) - (((M / 3 + 1) : ℕ) : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hgt]
  have hB : 2 * (M / 3) ≤ 2 * M / 3 := by omega
  have hB' : (2 : ℝ) * ((M / 3 : ℕ) : ℝ) ≤ ((2 * M / 3 : ℕ) : ℝ) := by exact_mod_cast hB
  have hA : (M : ℝ) / 3 - 2 / 3 ≤ ((M / 3 : ℕ) : ℝ) := by
    have hmod : M % 3 ≤ 2 := by
      have h := Nat.mod_lt M (by norm_num : 0 < 3); omega
    have hdec : 3 * (M / 3) + M % 3 = M := Nat.div_add_mod M 3
    have hdecR : 3 * ((M / 3 : ℕ) : ℝ) + ((M % 3 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hdec
    have hmodR : ((M % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hmod
    linarith
  have hA1 : ((M / 3 + 1 : ℕ) : ℝ) = ((M / 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hM' : (12 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h6 : (M : ℝ) / 6 ≤ ((2 * M / 3 : ℕ) : ℝ) - (((M / 3 + 1) : ℕ) : ℝ) := by
    rw [hA1]; linarith
  calc (M : ℝ) / 6
      ≤ ((Finset.Ico (M / 3 + 1) (2 * M / 3)).card : ℝ) := by rw [hcard]; exact h6
    _ ≤ ((dyad M).card : ℝ) := by exact_mod_cast hle

/-- The constant function `1` has Fourier complexity one. -/
private theorem dms_fourier_one : FourierComplexityLE (fun _ => (1 : ℝ)) 1 := by
  refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro k; simp
  · intro n
    simp [eC]

/-- A pigeonhole principle with real weights: if every `p b` is at least `x` and the sum of the
`c b` is at least `δ` times the sum of the `p b`, then some `c b` is at least `δ x`. -/
private theorem dms_pigeonhole {α : Type*} (s : Finset α) (c p : α → ℝ) (δ x : ℝ)
    (hne : s.Nonempty) (hx : ∀ b ∈ s, x ≤ p b) (hδ : 0 ≤ δ)
    (h : δ * (∑ b ∈ s, p b) ≤ ∑ b ∈ s, c b) :
    ∃ b ∈ s, δ * x ≤ c b := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ b ∈ s, c b < δ * (∑ b ∈ s, p b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro b hb
    have h1 : c b < δ * x := hcon b hb
    have h2 : δ * x ≤ δ * p b := mul_le_mul_of_nonneg_left (hx b hb) hδ
    linarith
  linarith

/-- `(log N)^(3/2) ≤ 6 √N`, the only growth estimate the pigeonhole step needs. -/
private theorem dms_log_pow_le_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ^ ((3 : ℝ) / 2) ≤ 6 * Real.sqrt (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log (N : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) hN0.le (by norm_num : (0 : ℝ) < 1 / 3)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) / (1 / 3) := h
      _ = 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by field_simp
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : Real.log (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
    refine Real.rpow_le_rpow hlog0 hlog (by norm_num)
  have h2 : (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      3 ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_mul hN0.le]
    norm_num
  have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
    have h : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
      rw [show ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    have : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have h4 : (N : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  rw [h2, h4] at h1
  have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [h4] at h5
  nlinarith


/-- An element of `𝒫*` has predecessor not divisible by `4`. -/
private theorem dms_pstar_four_not_dvd {n : ℕ} (hn : n ∈ PStar) : ¬ (4 : ℤ) ∣ (n : ℤ) - 1 := by
  obtain ⟨-, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  rw [hpred]
  exact dms_not_four_dvd hxy

/-- An element of `𝒫*` has predecessor not divisible by `9`. -/
private theorem dms_pstar_nine_not_dvd {n : ℕ} (hn : n ∈ PStar) : ¬ (9 : ℤ) ∣ (n : ℤ) - 1 := by
  intro h9
  refine dms_pstar_three_not_dvd hn ?_
  exact (show (3 : ℤ) ∣ 9 by norm_num).trans h9

/-- `4 ∣ W`. -/
private theorem dms_W_dvd_four (J w : ℕ) (hJ : 5 ≤ J) : (4 : ℤ) ∣ WW J w :=
  (by norm_num : (4 : ℤ) ∣ 8).trans (dms_W_dvd_8 J w hJ)

/-- `9 ∣ W`. -/
private theorem dms_W_dvd_nine (J w : ℕ) : (9 : ℤ) ∣ WW J w :=
  (by norm_num : (9 : ℤ) ∣ 27).trans (dms_W_dvd_27 J w)

/-- In a class `b` with `4 ∤ b - 1` and `9 ∤ b - 1`, a `Good` value `W m + b` is a prime of `𝒫*`:
the representation `W m + b - 1 = a² + c²` is primitive, since a common factor `2` or `3` of `a`
and `c` would force `4` or `9` to divide `W m + b - 1`. -/
private theorem dms_good_pstar (J w : ℕ) (hJ : 5 ≤ J) {b : ℤ}
    (hb4 : ¬ (4 : ℤ) ∣ b - 1) (hb9 : ¬ (9 : ℤ) ∣ b - 1)
    {m : ℕ} (hm : 1 ≤ m) (hg : Good (WW J w * (m : ℤ) + b)) :
    (WW J w * (m : ℤ) + b).toNat ∈ PStar := by
  obtain ⟨hpos, hpr, a, c, he, k, hk⟩ := hg
  have hgcd : Int.gcd a c = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq6 : q ∣ 6 := by
      have h1 : q ∣ 6 ^ k := hqd.trans (Int.natCast_dvd_natCast.mp hk)
      exact hq.dvd_of_dvd_pow h1
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 : q ∣ 2 * 3 := by simpa using hq6
      rcases hq.dvd_mul.mp h2 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    have hqa : (q : ℤ) ∣ a :=
      (Int.natCast_dvd_natCast.mpr hqd).trans (Int.gcd_dvd_left a c)
    have hqc : (q : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr hqd).trans (Int.gcd_dvd_right a c)
    have hq2dvd : (q : ℤ) ^ 2 ∣ a ^ 2 + c ^ 2 := by
      obtain ⟨a', ha'⟩ := hqa
      obtain ⟨c', hc'⟩ := hqc
      exact ⟨a' ^ 2 + c' ^ 2, by rw [ha', hc']; ring⟩
    have hxd : (q : ℤ) ^ 2 ∣ WW J w * (m : ℤ) + b - 1 := by
      rw [he]; exact hq2dvd
    rcases hq23 with rfl | rfl
    · have hxd4 : (4 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 := by simpa using hxd
      have h4W : (4 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_four J w hJ) _
      have hb1 : (4 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := dvd_sub hxd4 h4W
      have heq : b - 1 = WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := by ring
      exact hb4 (by rw [heq]; exact hb1)
    · have hxd9 : (9 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 := by simpa using hxd
      have h9W : (9 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_nine J w) _
      have hb1 : (9 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := dvd_sub hxd9 h9W
      have heq : b - 1 = WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := by ring
      exact hb9 (by rw [heq]; exact hb1)
  have hx : (((WW J w * (m : ℤ) + b).toNat : ℕ) : ℤ) = WW J w * (m : ℤ) + b :=
    Int.toNat_of_nonneg hpos.le
  refine ⟨hpr, a, c, hgcd, ?_⟩
  linarith


/-- Covering: every element of `𝒫*` above `W` lies in exactly one of the classes of `dmsCls`,
i.e. it is `W m + b` with `1 ≤ m`, `1 ≤ b < W`, `W m + b` amenable and `4 ∤ b - 1`, `9 ∤ b - 1`. -/
private theorem dms_cls_cover (J w : ℕ) (hJ : 5 ≤ J) {n : ℕ} (hn : n ∈ PStar)
    (hnW : (WW J w).toNat < n) :
    ∃ b ∈ (Finset.Ico 1 (WW J w).toNat).filter (fun b : ℕ =>
        Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1),
      ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ) := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWn : WW J w < (n : ℤ) := by
    have h1 : (((WW J w).toNat : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hnW
    rwa [Int.toNat_of_nonneg hWpos.le] at h1
  obtain ⟨m, B, hm, hB1, hBW, hdec, ham⟩ := dms_class J w hJ hn hWn
  have hBW' : B < WW J w := by
    rcases lt_or_eq_of_le hBW with h | h
    · exact h
    · exfalso
      have hdvd : (WW J w : ℤ) ∣ (n : ℤ) := ⟨(m : ℤ) + 1, by rw [hdec, h]; ring⟩
      have hdvd' : (((WW J w).toNat : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) := by
        rwa [Int.toNat_of_nonneg hWpos.le]
      have hnat : (WW J w).toNat ∣ n := Int.natCast_dvd_natCast.mp hdvd'
      have hpr : n.Prime := hn.1
      have h2 : 2 ≤ (WW J w).toNat := by
        have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ)
        omega
      rcases (Nat.dvd_prime hpr).mp hnat with h1 | h1 <;> omega
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hbZ : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg hB0
  have hb1 : 1 ≤ B.toNat := by
    have h : (1 : ℤ) ≤ ((B.toNat : ℕ) : ℤ) := by rw [hbZ]; exact hB1
    omega
  have hbW : B.toNat < (WW J w).toNat := by
    have h : ((B.toNat : ℕ) : ℤ) < (((WW J w).toNat : ℕ) : ℤ) := by
      rw [hbZ, Int.toNat_of_nonneg hWpos.le]; exact hBW'
    omega
  have h4 : ¬ (4 : ℤ) ∣ ((B.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro h4d
    refine dms_pstar_four_not_dvd hn ?_
    have h4W : (4 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_four J w hJ) _
    have e : (n : ℤ) - 1 = WW J w * (m : ℤ) + (B - 1) := by linarith
    rw [e]
    exact dvd_add h4W h4d
  have h9 : ¬ (9 : ℤ) ∣ ((B.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro h9d
    refine dms_pstar_nine_not_dvd hn ?_
    have h9W : (9 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_nine J w) _
    have e : (n : ℤ) - 1 = WW J w * (m : ℤ) + (B - 1) := by linarith
    rw [e]
    exact dvd_add h9W h9d
  refine ⟨B.toNat, ?_, m, hm, ?_⟩
  · simp only [mem_filter, mem_Ico]
    exact ⟨⟨hb1, hbW⟩, by rw [hbZ]; exact ham, h4, h9⟩
  · rw [hdec, hbZ]

/-- Two different classes are disjoint: `W m₁ + b₁ = W m₂ + b₂` with `0 ≤ bᵢ < W` forces
`b₁ = b₂`. -/
private theorem dms_cls_no_both (J w : ℕ) {b₁ b₂ : ℕ} {n : ℕ}
    (hb₁ : (b₁ : ℤ) < WW J w) (hb₂ : (b₂ : ℤ) < WW J w)
    (h₁ : ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b₁ : ℤ))
    (h₂ : ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b₂ : ℤ)) : b₁ = b₂ := by
  obtain ⟨m₁, -, he₁⟩ := h₁
  obtain ⟨m₂, -, he₂⟩ := h₂
  have hW : (0 : ℤ) < WW J w := dms_W_pos J w
  have hdvd : (WW J w : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) :=
    ⟨(m₁ : ℤ) - (m₂ : ℤ), by linarith⟩
  have hb1' : (0 : ℤ) ≤ (b₁ : ℤ) := Nat.cast_nonneg _
  have hb2' : (0 : ℤ) ≤ (b₂ : ℤ) := Nat.cast_nonneg _
  rcases le_total (b₁ : ℤ) (b₂ : ℤ) with h | h
  · have h0 : (0 : ℤ) ≤ (b₂ : ℤ) - (b₁ : ℤ) := by linarith
    have hlt : (b₂ : ℤ) - (b₁ : ℤ) < WW J w := by linarith
    have := Int.emod_eq_of_lt h0 hlt
    rw [Int.emod_eq_zero_of_dvd hdvd] at this
    omega
  · have h0 : (0 : ℤ) ≤ (b₁ : ℤ) - (b₂ : ℤ) := by linarith
    have hlt : (b₁ : ℤ) - (b₂ : ℤ) < WW J w := by linarith
    have hdvd' : (WW J w : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := by
      rw [show (b₁ : ℤ) - (b₂ : ℤ) = -((b₂ : ℤ) - (b₁ : ℤ)) by ring]
      exact dvd_neg.mpr hdvd
    have := Int.emod_eq_of_lt h0 hlt
    rw [Int.emod_eq_zero_of_dvd hdvd'] at this
    omega

/-- There is an amenable class `b` with `1 ≤ b < W`, `4 ∤ b - 1` and `9 ∤ b - 1`: take
`b ≡ 3 (mod 8)`, `b ≡ 2 (mod 3)` and `b ≢ 0, 1 (mod p)` for `5 ≤ p ≤ w`. -/
private theorem dms_exists_cls (J w : ℕ) (hJ : 5 ≤ J) :
    ((Finset.Ico 1 (WW J w).toNat).filter (fun b : ℕ =>
        Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1)).Nonempty := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hSwP : ∀ q ∈ Sw w, q.Prime := fun q hq => (Sw_spec w q hq).1
  have hSw5 : ∀ q ∈ Sw w, 5 ≤ q := fun q hq => (Sw_spec w q hq).2
  obtain ⟨b, hb⟩ := exists_avoid (Sw w) (fun q hq => Sw_spec w q hq) 2
  obtain ⟨B₀, hB0a, hB0b⟩ := crt2 (by norm_num : IsCoprime (8 : ℤ) 3) (3 : ℤ) (2 : ℤ)
  have hcP : IsCoprime ((24 : ℤ)) (∏ p ∈ Sw w, (p : ℤ)) := by
    apply isCoprime_of_primes
    intro p hp hp24 hprod
    have hmem : p ∈ Sw w := prime_dvd_prod hSwP hp hprod
    have h5 := hSw5 p hmem
    have hp24' : p ∣ 24 := Int.natCast_dvd_natCast.mp hp24
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [h24] at hp24'
    rcases hp.dvd_mul.mp hp24' with h | h
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      omega
  obtain ⟨B, hBa, hBb⟩ := crt2 hcP B₀ b
  set Bf : ℤ := B % WW J w with hBf
  have hBfl : 0 ≤ Bf := Int.emod_nonneg _ hWpos.ne'
  have hBfu : Bf < WW J w := Int.emod_lt_of_pos _ hWpos
  have hW1 : ∀ d : ℤ, d ∣ WW J w → Bf ≡ B [ZMOD d] :=
    fun d hd => (Int.mod_modEq B (WW J w)).of_dvd hd
  have hB8 : Bf ≡ (3 : ℤ) [ZMOD 8] :=
    ((hW1 8 (dms_W_dvd_8 J w hJ)).trans
      (hBa.of_dvd (show (8 : ℤ) ∣ 24 by norm_num))).trans hB0a
  have hB3 : Bf ≡ (2 : ℤ) [ZMOD 3] :=
    ((hW1 3 (dms_W_dvd_3 J w)).trans
      (hBa.of_dvd (show (3 : ℤ) ∣ 24 by norm_num))).trans hB0b
  have hB3' : Bf - 1 ≡ (1 : ℤ) [ZMOD 3] := by
    have h := hB3.sub_right 1
    norm_num at h
    exact h
  have hB27 : ¬ (3 : ℤ) ∣ Bf - 1 := by
    intro hcon
    have h1 : (3 : ℤ) ∣ (1 : ℤ) := dvd_of_modEq hB3' hcon
    norm_num at h1
  have hbZ : ((Bf.toNat : ℕ) : ℤ) = Bf := Int.toNat_of_nonneg hBfl
  have hneq0 : Bf ≠ 0 := by
    intro h0
    have hd : (8 : ℤ) ∣ (3 : ℤ) := by
      rw [h0] at hB8
      exact dvd_of_modEq hB8 (dvd_zero (8 : ℤ))
    norm_num at hd
  have hb1 : 1 ≤ Bf.toNat := by
    have h : (0 : ℤ) < ((Bf.toNat : ℕ) : ℤ) := by rw [hbZ]; omega
    omega
  have hbW : Bf.toNat < (WW J w).toNat := by
    have h : ((Bf.toNat : ℕ) : ℤ) < (((WW J w).toNat : ℕ) : ℤ) := by
      rw [hbZ, Int.toNat_of_nonneg hWpos.le]; exact hBfu
    omega
  have ham : Amenable (WW J w) ((Bf.toNat : ℕ) : ℤ) := by
    rw [hbZ]
    refine amenable_of_local (J := J) (S := Sw w) (by omega) hSwP (j := 1) (by omega) (by omega) ?_
      ?_ ?_ ?_ ?_
    · have h := hB8.sub_right 1
      norm_num at h ⊢
      exact h
    · intro hcon
      have h1 : (3 : ℤ) ∣ (2 : ℤ) := dvd_of_modEq hB3 hcon
      norm_num at h1
    · intro hcon
      exact hB27 ((show (3 : ℤ) ∣ 27 by norm_num).trans hcon)
    · intro hcon
      exact absurd hcon hB27
    · intro p hp
      have ep : Bf ≡ b [ZMOD (p : ℤ)] :=
        (hW1 _ (dvd_Wmod_of_mem hp)).trans
          (hBb.of_dvd (show (p : ℤ) ∣ ∏ q ∈ Sw w, (q : ℤ) from dvd_prod_of_mem _ hp))
      exact ⟨fun h => (hb p hp).1 (dvd_of_modEq ep h),
        fun h => (hb p hp).2.1 (dvd_of_modEq (ep.sub_right 1) h)⟩
  have h4 : ¬ (4 : ℤ) ∣ ((Bf.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro hcon
    have h4mod : Bf - 1 ≡ (2 : ℤ) [ZMOD 4] := by
      have h' : Bf - 1 ≡ ((3 : ℤ) - 1) [ZMOD 8] := hB8.sub_right 1
      have e : ((3 : ℤ) - 1) = (2 : ℤ) := by norm_num
      rw [e] at h'
      exact h'.of_dvd (show (4 : ℤ) ∣ 8 by norm_num)
    have h4d : (4 : ℤ) ∣ (2 : ℤ) := dvd_of_modEq h4mod hcon
    norm_num at h4d
  have h9 : ¬ (9 : ℤ) ∣ ((Bf.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    exact fun h => hB27 ((show (3 : ℤ) ∣ 9 by norm_num).trans h)
  refine ⟨Bf.toNat, ?_⟩
  simp only [mem_filter, mem_Ico]
  exact ⟨⟨hb1, hbW⟩, ham, h4, h9⟩


/-- The `χ ≡ 1` sum of Proposition 3.2 over `dyad M` is `#dyad M`. -/
private theorem dms_sum_one (M : ℕ) (t : ℤ) :
    ∑ n ∈ dyad M, (fun _ => (1 : ℝ)) (t - (n : ℤ)) = ((dyad M).card : ℝ) := by
  simp

/-- The `fW` sum of Proposition 3.2 over `dyad M` is the constant `(log M)^(3/2) (φ(W)/W)^(3/2)`
times the number of `n` in it with `Good (W n + b)`. -/
private theorem dms_sum_fW (J w : ℕ) (b : ℤ) (M : ℕ) :
    ∑ n ∈ dyad M, fW (WW J w) b M n =
      (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
        ((((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
            Good (WW J w * (n : ℤ) + b))).card : ℕ) : ℝ) := by
  simp only [fW]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A `Good` prime in a class counted by Proposition 3.2 gives a prime of `𝒫*` in the window of
the outer scale `N`, provided `W M ≤ N < W (M+1)`: the index window of `dyad M` sits inside the
window of `N`, except for at most one index at its top end. -/
private theorem dms_index_to_class (J w : ℕ) (hJ : 5 ≤ J) {M N : ℕ}
    (hWN : (WW J w).toNat * M ≤ N) (hWN' : N < (WW J w).toNat * (M + 1))
    {b : ℕ} (hb1 : 1 ≤ b) (hbW : (b : ℤ) < WW J w)
    (hb4 : ¬ (4 : ℤ) ∣ (b : ℤ) - 1) (hb9 : ¬ (9 : ℤ) ∣ (b : ℤ) - 1) :
    ((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
        Good (WW J w * (n : ℤ) + (b : ℤ)))).card
      ≤ ((range N).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ p ∈ PStar ∧
          ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) = WW J w * (m : ℤ) + (b : ℤ))).card + 1 := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnat : 0 < (WW J w).toNat := by omega
  set I : Finset ℕ := (dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
    Good (WW J w * (n : ℤ) + (b : ℤ))) with hI
  set Js : Finset ℕ := (range N).filter (fun p : ℕ => N < 3 * p ∧ 3 * p < 2 * N ∧ p ∈ PStar ∧
    ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) = WW J w * (m : ℤ) + (b : ℤ)) with hJs
  -- members of `I` give positive integers
  have hmemI : ∀ n ∈ I, (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
      Good (WW J w * (n : ℤ) + (b : ℤ)) := by
    intro n hn; rw [hI] at hn; exact (Finset.mem_filter.mp hn).2
  have hIge : ∀ n ∈ I, 1 ≤ n := by
    intro n hn
    have h1 := (hmemI n hn).1
    have h2 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (M:ℝ)/3) h1
    have : 0 < n := by exact_mod_cast h2
    omega
  have hpos : ∀ n ∈ I, (0 : ℤ) < WW J w * (n : ℤ) + (b : ℤ) := by
    intro n hn
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hIge n hn
    have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    nlinarith [hWpos]
  have htoNat : ∀ n ∈ I, (((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) =
      WW J w * (n : ℤ) + (b : ℤ) := fun n hn => Int.toNat_of_nonneg (hpos n hn).le
  -- the good part of `I` maps into `Js`
  set Ip : Finset ℕ := I.filter (fun n : ℕ => 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N) with hIp
  have hmap : Set.MapsTo (fun (n : ℕ) => (WW J w * (n : ℤ) + (b : ℤ)).toNat) ↑Ip ↑Js := by
    intro n hn
    simp only []
    rw [hIp, Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨hnI, hgood⟩ := hn
    obtain ⟨hlo, hhi, hGood⟩ := hmemI n hnI
    have hn1 : 1 ≤ n := hIge n hnI
    have hz := htoNat n hnI
    have hp1 : 1 ≤ (WW J w * (n : ℤ) + (b : ℤ)).toNat := by
      have h := hpos n hnI; omega
    rw [hJs, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, hgood, dms_good_pstar J w hJ hb4 hb9 hn1 hGood, n, hn1, by rw [hz]⟩
    · -- `(Wn+b).toNat < N`
      have hz' : (3 : ℤ) * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * (N : ℤ) := by
        exact_mod_cast hgood
      have hnn : (0 : ℤ) ≤ ((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
      have : ((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℤ) < (N : ℤ) := by linarith
      exact_mod_cast this
    · -- `N < 3 (Wn+b).toNat`
      have hM3 : (M : ℝ) < 3 * (n : ℝ) := by linarith
      have hM3' : M < 3 * n := (dms_win_lo M n).mp (by linarith)
      have h3n : M + 1 ≤ 3 * n := by omega
      have h3nZ : (M : ℤ) + 1 ≤ 3 * (n : ℤ) := by exact_mod_cast h3n
      have hWNZ : ((WW J w).toNat : ℤ) * (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hWN
      have hWNZ' : (N : ℤ) < ((WW J w).toNat : ℤ) * ((M : ℤ) + 1) := by exact_mod_cast hWN'
      have hWeq : (((WW J w).toNat : ℕ) : ℤ) = WW J w := Int.toNat_of_nonneg hWpos.le
      rw [hWeq] at hWNZ hWNZ'
      have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
      have hgoal : (N : ℤ) < 3 * (((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hz]
        nlinarith [h3nZ, hWpos]
      exact_mod_cast hgoal
  have hinj : Set.InjOn (fun (n : ℕ) => (WW J w * (n : ℤ) + (b : ℤ)).toNat) ↑Ip := by
    intro a ha c hc heq
    simp only [] at heq
    have h1 := htoNat a (by rw [hIp] at ha; exact (Finset.mem_filter.mp ha).1)
    have h2 := htoNat c (by rw [hIp] at hc; exact (Finset.mem_filter.mp hc).1)
    have : WW J w * (a : ℤ) + (b : ℤ) = WW J w * (c : ℤ) + (b : ℤ) := by
      rw [← h1, ← h2, heq]
    have h3 : (a : ℤ) = (c : ℤ) := by
      have := hWpos
      nlinarith
    exact_mod_cast h3
  have hcardIp : Ip.card ≤ Js.card := Finset.card_le_card_of_injOn _ hmap hinj
  -- the bad part of `I` has at most one element
  have hbad1 : (I.filter (fun n : ℕ => ¬ 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha c hc
    rw [Finset.mem_filter] at ha hc
    obtain ⟨haI, haneg⟩ := ha
    obtain ⟨hcI, hcneg⟩ := hc
    push_neg at haneg hcneg
    have hza := htoNat a haI
    have hzc := htoNat c hcI
    have hla : (M : ℝ) / 3 < (a : ℝ) := (hmemI a haI).1
    have hlc : (M : ℝ) / 3 < (c : ℝ) := (hmemI c hcI).1
    have hua : (a : ℝ) < 2 * M / 3 := (hmemI a haI).2.1
    have huc : (c : ℝ) < 2 * M / 3 := (hmemI c hcI).2.1
    -- integral forms
    have ha3 : 2 * (N : ℤ) ≤ 3 * ((WW J w * (a : ℤ) + (b : ℤ)).toNat) := by exact_mod_cast haneg
    have hc3 : 2 * (N : ℤ) ≤ 3 * ((WW J w * (c : ℤ) + (b : ℤ)).toNat) := by exact_mod_cast hcneg
    have haU : 3 * (a : ℤ) < 2 * (M : ℤ) := by
      have := (dms_win_hi M a).mp (by linarith)
      exact_mod_cast this
    have hcU : 3 * (c : ℤ) < 2 * (M : ℤ) := by
      have := (dms_win_hi M c).mp (by linarith)
      exact_mod_cast this
    have hWNZ : ((WW J w).toNat : ℤ) * (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hWN
    have hWeq : (((WW J w).toNat : ℕ) : ℤ) = WW J w := Int.toNat_of_nonneg hWpos.le
    rw [hWeq] at hWNZ
    have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    have hlt1 : (a : ℤ) - (c : ℤ) < 1 := by
      rw [← hza] at *
      nlinarith
    have hlt2 : (c : ℤ) - (a : ℤ) < 1 := by
      rw [← hzc] at *
      nlinarith
    have h1 : (a : ℤ) ≤ (c : ℤ) := by linarith
    have h2 : (c : ℤ) ≤ (a : ℤ) := by linarith
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := I)
    (fun n : ℕ => 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N)
  have : Ip.card ≤ Js.card := hcardIp
  rw [hIp] at this
  omega


/-- The numerical core of the pigeonhole step: with `M ≍ N/W`, `Lw = (log w)^(3/2)`,
`LM = (log M)^(3/2) ≤ LN = (log N)^(3/2)` and `φ ≤ 1/log w`, the per-class lower bound
`δ₀ (M/16)/(LM φ^(3/2)) - 1` dominates `(δ₀/64) Lw N/(W (log N)^(3/2))`. -/
private theorem dms_arith {δ₀ lw Lw LM LN WN M N φ : ℝ}
    (hδ₀ : 0 < δ₀) (hWN : 0 < WN) (hN : 0 < N)
    (hlw1 : 1 ≤ lw) (hLw : Lw = lw ^ ((3 : ℝ) / 2))
    (hφ0 : 0 < φ) (hφ : φ ≤ 1 / lw)
    (hLM0 : 0 < LM) (hLNL : LM ≤ LN)
    (hM : N / (2 * WN) ≤ M)
    (hbig : 64 * WN * LN ≤ δ₀ * N) :
    δ₀ / 64 * (Lw * N / (WN * LN)) ≤ δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) - 1 := by
  have hlwpos : (0 : ℝ) < lw := by linarith
  have hφ32 : 0 < φ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hφ0 _
  have hLw1 : 1 ≤ Lw := by rw [hLw]; exact Real.one_le_rpow hlw1 (by norm_num)
  have hLN0 : 0 < LN := lt_of_lt_of_le hLM0 hLNL
  have hWLN : 0 < WN * LN := mul_pos hWN hLN0
  -- `(log w)^(3/2) φ^(3/2) ≤ 1`
  have hlw32φ : lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2) ≤ 1 := by
    have h1 : lw * φ ≤ 1 := by
      rw [le_div_iff₀ hlwpos] at hφ
      linarith
    calc lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2) = (lw * φ) ^ ((3 : ℝ) / 2) :=
          (Real.mul_rpow hlwpos.le hφ0.le).symm
      _ ≤ (1 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 1 := Real.one_rpow _
  -- `N ≤ 2 W M`
  have hNLN : N ≤ 2 * WN * M := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * WN)] at hM
    linarith
  -- the key product inequality
  have hkey : Lw * N * LM * φ ^ ((3 : ℝ) / 2) ≤ 2 * M * WN * LN := by
    calc Lw * N * LM * φ ^ ((3 : ℝ) / 2)
        = (lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2)) * (N * LM) := by rw [hLw]; ring
      _ ≤ 1 * (N * LM) := mul_le_mul_of_nonneg_right hlw32φ (by positivity)
      _ = N * LM := one_mul _
      _ ≤ N * LN := mul_le_mul_of_nonneg_left hLNL (by positivity)
      _ ≤ (2 * WN * M) * LN := mul_le_mul_of_nonneg_right hNLN (by positivity)
      _ = 2 * M * WN * LN := by ring
  -- hence half of the left side is below the per-class bound
  have hhalf : δ₀ * (Lw * N / (WN * LN)) / 32 ≤ δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) := by
    have hdiv : Lw * N * LM * φ ^ ((3 : ℝ) / 2) / (WN * LN) ≤ 2 * M := by
      rw [div_le_iff₀ hWLN]; linarith
    have heq : Lw * N / (WN * LN) * (16 * LM * φ ^ ((3 : ℝ) / 2)) =
        16 * (Lw * N * LM * φ ^ ((3 : ℝ) / 2) / (WN * LN)) := by
      field_simp
    have h16 : Lw * N / (WN * LN) * (16 * LM * φ ^ ((3 : ℝ) / 2)) ≤ M * 32 := by
      rw [heq]; linarith
    have hgoal : Lw * N / (WN * LN) / 32 ≤ M / (16 * LM * φ ^ ((3 : ℝ) / 2)) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32)
        (by positivity : (0 : ℝ) < 16 * LM * φ ^ ((3 : ℝ) / 2))).mpr (by linarith)
    calc δ₀ * (Lw * N / (WN * LN)) / 32 = δ₀ * (Lw * N / (WN * LN) / 32) := by ring
      _ ≤ δ₀ * (M / (16 * LM * φ ^ ((3 : ℝ) / 2))) := by
          exact mul_le_mul_of_nonneg_left hgoal hδ₀.le
      _ = δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) := by
          field_simp
  -- `δ₀ Lw N/(W log N^(3/2)) ≥ 64`
  have h64 : 64 ≤ δ₀ * (Lw * N / (WN * LN)) := by
    have h1 : N / (WN * LN) ≤ Lw * N / (WN * LN) := by
      rw [show Lw * N / (WN * LN) = Lw * (N / (WN * LN)) by ring]
      nlinarith [hLw1, show (0 : ℝ) ≤ N / (WN * LN) by positivity]
    have h2 : (64 : ℝ) ≤ δ₀ * (N / (WN * LN)) := by
      have hdiv : (64 : ℝ) ≤ δ₀ * N / (WN * LN) := by
        rw [le_div_iff₀ hWLN]; linarith
      calc (64 : ℝ) ≤ δ₀ * N / (WN * LN) := hdiv
        _ = δ₀ * (N / (WN * LN)) := by ring
    nlinarith
  linarith

/-- LEAF: page 17, proof of Theorem 1.3, display (4.6). With `W`, `w`, `J` as in (3.3) and
`J = ⌊10/δ⌋`, the pigeonhole principle over the amenable residues `1 ≤ B ≤ W`, the lower bound
for `|𝒫* ∩ (N/3, 2N/3)|` from Proposition 3.2 with `χ ≡ 1`, and the Chinese remainder count
of at most `10^10 W (log w)^(-3/2)` amenable residues give one amenable `B` and an infinite
set `𝒩'` with `|A_B ∩ (N/3, 2N/3)| ≥ δ₁ δ (log w)^(3/2) N / (W (log N)^(3/2))`, where
`A_B = A ∩ {W n + B : n ≥ 1}` and `δ₁ > 0` is absolute. Class HARD. -/
theorem leaf_pigeonhole_4_6_T13 :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (A : Set ℕ), A ⊆ PStar → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
        δ * (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar} : ℝ) ≤
          (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A} : ℝ)) →
      ∃ w₁ : ℝ, ∀ w : ℕ, wBig ≤ w → w₁ ≤ w →
        ∃ B : ℤ, 1 ≤ B ∧ B ≤ WW (⌊10 / δ⌋₊) w ∧ Amenable (WW (⌊10 / δ⌋₊) w) B ∧
          ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
            δ₁ * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
                ((WW (⌊10 / δ⌋₊) w : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
              (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧
                  ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW (⌊10 / δ⌋₊) w * m + B} : ℝ) := by
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hP32⟩ := paper_weighted_prime_input_P06  -- COORD1 2026-12-25, the P06 split
  refine ⟨δ₀ / 64, by positivity, ?_⟩
  intro A hA δ hδ0 hδ1 hdense
  have hJ5 : 5 ≤ ⌊10 / δ⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ0]
    push_cast
    linarith
  refine ⟨max wBig ((24 * C₀) ^ 3 + 1), ?_⟩
  intro w hwBig hw1
  have hw10 : (10 : ℝ) ≤ (w : ℝ) := dms_wBig_ge_ten.trans hwBig
  have hwpos : (0 : ℝ) < (w : ℝ) := by linarith
  have hwC : C₀ / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 24 := by
    have h24 : 24 * C₀ ≤ (w : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (24 * C₀) ^ 3 ≤ (w : ℝ) := by
        have h0 : (24 * C₀) ^ 3 + 1 ≤ max wBig ((24 * C₀) ^ 3 + 1) := le_max_right _ _
        linarith
      have h2 : ((24 * C₀) ^ 3) ^ ((1 : ℝ) / 3) ≤ (w : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : ((24 * C₀) ^ 3) ^ ((1 : ℝ) / 3) = 24 * C₀ := by
        rw [← Real.rpow_natCast (24 * C₀) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hwpos _)]
    nlinarith
  set J : ℕ := ⌊10 / δ⌋₊ with hJdef
  have hJ5' : 5 ≤ J := by rw [hJdef]; exact hJ5
  set Wn : ℕ := (WW J w).toNat with hWndef
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnZ : ((Wn : ℕ) : ℤ) = WW J w := by
    rw [hWndef]; exact Int.toNat_of_nonneg hWpos.le
  have hWn216 : 216 ≤ Wn := by
    have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ5')
    have h2 : (216 : ℤ) ≤ ((Wn : ℕ) : ℤ) := by rwa [hWnZ]
    exact_mod_cast h2
  have hWnpos : 0 < Wn := by omega
  have hWnR : (0 : ℝ) < (Wn : ℝ) := by exact_mod_cast hWnpos
  have hφ0 : 0 < (Nat.totient (WW J w).toNat : ℝ) / (WW J w) := by
    have h1 : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hWpos
    exact div_pos h2 h3
  have hφle : (Nat.totient (WW J w).toNat : ℝ) / (WW J w) ≤ 1 / Real.log w :=
    dms_phi_ratio_le J w hJ5' hwBig
  have hlogw1 : (1 : ℝ) ≤ Real.log w := by
    rw [Real.le_log_iff_exp_le hwpos]
    have h := Real.exp_one_lt_d9
    linarith
  obtain ⟨N₀, hN₀⟩ := hP32 1 J w hJ5' hwBig (by
    have h1 : ((1 : ℕ) : ℝ) ^ 20 = 1 := by norm_num
    rw [h1]; linarith)
  set Cls : Finset ℕ := (Finset.Ico 1 Wn).filter (fun b : ℕ =>
    Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1) with hCls
  have hClsne : Cls.Nonempty := by
    have h := dms_exists_cls J w hJ5'
    rwa [hCls, hWndef]
  have hWnreal : ((Wn : ℕ) : ℝ) = ((WW J w : ℤ) : ℝ) := by
    rw [← hWnZ]; push_cast; ring
  -- the count set of a class
  let Count : ℕ → ℕ → Finset ℕ := fun b N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ))
  let PCount : ℕ → ℕ → Finset ℕ := fun b N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar ∧ ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ))
  let Pwin : ℕ → Finset ℕ := fun N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar)
  let Awin : ℕ → Finset ℕ := fun N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A)
  -- MAIN: every threshold admits a scale and a class with the required count
  have hmain : ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧ ∃ b ∈ Cls,
      δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
        ((Count b N).card : ℝ) := by
    intro X
    set Θ : ℕ := max ((N₀ + 1) * Wn) (max (16 * Wn) (max (3 * Wn + 1)
      (⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ + 1))) with hΘ
    obtain ⟨N, hNX, hdens⟩ := hdense (max X Θ)
    have hXN : X ≤ N := le_trans (le_max_left _ _) hNX
    have hΘN : Θ ≤ N := le_trans (le_max_right _ _) hNX
    have hN1 : (N₀ + 1) * Wn ≤ N := le_trans (le_max_left _ _) hΘN
    have hN2 : 16 * Wn ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΘN
    have hN3 : 3 * Wn + 1 ≤ N :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hΘN
    have hN4 : ⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ + 1 ≤ N :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hΘN
    set M : ℕ := N / Wn with hMdef
    have hNpos : 0 < N := by omega
    have hMpos : 0 < M := by
      rw [hMdef]; exact Nat.div_pos (by omega : Wn ≤ N) hWnpos
    have hMle : M ≤ N := Nat.div_le_self N Wn
    have hMgeN₀ : N₀ ≤ M := by
      rw [hMdef, Nat.le_div_iff_mul_le hWnpos]
      calc N₀ * Wn ≤ (N₀ + 1) * Wn := Nat.mul_le_mul_right _ (Nat.le_succ N₀)
        _ ≤ N := hN1
    have hMge16 : 16 ≤ M := by
      rw [hMdef, Nat.le_div_iff_mul_le hWnpos]
      exact hN2
    have hWM : Wn * M ≤ N := by rw [hMdef, mul_comm]; exact Nat.div_mul_le_self N Wn
    have hWM' : N < Wn * (M + 1) := by
      have h1 : N / Wn < M + 1 := by rw [hMdef]; exact Nat.lt_succ_self M
      have h2 := (Nat.div_lt_iff_lt_mul hWnpos).mp h1
      rwa [mul_comm] at h2
    -- every element of the window exceeds `W`
    have hwinlarge : ∀ n ∈ Pwin N, Wn < n := by
      intro n hn
      simp only [Pwin, Finset.mem_filter, Finset.mem_range] at hn
      omega
    have hmemcls : ∀ n ∈ Pwin N, ∃ b ∈ Cls, ∃ m : ℕ, 1 ≤ m ∧
        (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ) := by
      intro n hn
      have hn' := hn
      simp only [Pwin, Finset.mem_filter, Finset.mem_range] at hn'
      obtain ⟨-, -, -, hnP⟩ := hn'
      have h2 : (WW J w).toNat < n := by rw [← hWndef]; exact hwinlarge n hn
      exact dms_cls_cover J w hJ5' hnP h2
    have hb_lt : ∀ b ∈ Cls, (b : ℤ) < WW J w := by
      intro b hb
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hb
      have h1 : (b : ℤ) < ((Wn : ℕ) : ℤ) := by exact_mod_cast hb.1.2
      rwa [hWnZ] at h1
    -- the class sets partition the `A`-window
    have hAW : Awin N = Cls.biUnion (fun b => Count b N) := by
      ext n
      simp only [Awin, Count, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨h0, h1, h2, hnA⟩
        obtain ⟨b, hb, m, hm, he⟩ := hmemcls n (by
          simp only [Pwin, Finset.mem_filter, Finset.mem_range]
          exact ⟨h0, h1, h2, hA hnA⟩)
        exact ⟨b, hb, h0, h1, h2, hnA, m, hm, he⟩
      · rintro ⟨b, -, h0, h1, h2, hnA, -⟩
        exact ⟨h0, h1, h2, hnA⟩
    have hdisjC : (Cls : Set ℕ).PairwiseDisjoint (fun b => Count b N) := by
      intro b1 hb1 b2 hb2 hne
      show Disjoint (Count b1 N) (Count b2 N)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Count, Finset.mem_filter] at hn1 hn2
      obtain ⟨-, -, -, -, m1, hm1, he1⟩ := hn1
      obtain ⟨-, -, -, -, m2, hm2, he2⟩ := hn2
      exact hne (dms_cls_no_both J w (hb_lt b1 hb1) (hb_lt b2 hb2)
        ⟨m1, hm1, he1⟩ ⟨m2, hm2, he2⟩)
    have hdisjP : (Cls : Set ℕ).PairwiseDisjoint (fun b => PCount b N) := by
      intro b1 hb1 b2 hb2 hne
      show Disjoint (PCount b1 N) (PCount b2 N)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [PCount, Finset.mem_filter] at hn1 hn2
      obtain ⟨-, -, -, -, m1, hm1, he1⟩ := hn1
      obtain ⟨-, -, -, -, m2, hm2, he2⟩ := hn2
      exact hne (dms_cls_no_both J w (hb_lt b1 hb1) (hb_lt b2 hb2)
        ⟨m1, hm1, he1⟩ ⟨m2, hm2, he2⟩)
    have hPsub : Cls.biUnion (fun b => PCount b N) ⊆ Pwin N := by
      intro n hn
      simp only [Finset.mem_biUnion, PCount, Pwin, Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨b, -, h0, h1, h2, hnP, -⟩ := hn
      exact ⟨h0, h1, h2, hnP⟩
    have hPwge : (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ ((Pwin N).card : ℝ) := by
      have h1 : (Cls.biUnion (fun b => PCount b N)).card ≤ (Pwin N).card :=
        Finset.card_le_card hPsub
      rw [Finset.card_biUnion hdisjP] at h1
      exact_mod_cast h1
    have hAwcard : ((Awin N).card : ℝ) = ∑ b ∈ Cls, ((Count b N).card : ℝ) := by
      rw [hAW, Finset.card_biUnion hdisjC, Nat.cast_sum]
    -- the per-class lower bound
    have hcls : ∀ b ∈ Cls, δ₀ * ((M : ℝ) / 16) /
        (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2))
        - 1 ≤ ((PCount b N).card : ℝ) := by
      intro b hb
      have hbmem : b ∈ Cls := hb
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hb
      obtain ⟨⟨hb1, hbW⟩, ham, hb4, hb9⟩ := hb
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (show 0 ≤ b by omega)
      have ht1 : (M : ℝ) / 3 < (((M / 2 : ℕ)) : ℝ) := by
        have h : M < 3 * (M / 2) := by omega
        have h' : (M : ℝ) < 3 * (((M / 2 : ℕ)) : ℝ) := by exact_mod_cast h
        linarith
      have ht2 : (((M / 2 : ℕ)) : ℝ) < 2 * (M : ℝ) / 3 := by
        have h : (((M / 2 : ℕ)) : ℝ) ≤ (M : ℝ) / 2 := Nat.cast_div_le
        linarith
      have hP := hN₀ (fun _ => (1 : ℝ)) (fun _ => zero_le_one) dms_fourier_one (b : ℤ) hb0
        (hb_lt b hbmem) ham M hMgeN₀ (((M / 2 : ℕ)) : ℤ) ht1 ht2
      rw [dms_sum_one M (((M / 2 : ℕ)) : ℤ)] at hP
      have hone : ∀ n : ℕ, (fun _ => (1 : ℝ)) ((((M / 2 : ℕ)) : ℤ) - (n : ℤ)) = 1 := fun n => rfl
      simp only [hone, mul_one] at hP
      rw [dms_sum_fW J w (b : ℤ) M] at hP
      have hdyad : (M : ℝ) / 6 ≤ ((dyad M).card : ℝ) := dms_dyad_card_ge M (by omega)
      have hCw : C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) / 24 := by
        have h1 : (0 : ℝ) ≤ (M : ℝ) := by positivity
        calc C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3)
            = (C₀ / (w : ℝ) ^ ((1 : ℝ) / 3)) * (M : ℝ) := by ring
          _ ≤ (1 / 24) * (M : ℝ) := mul_le_mul_of_nonneg_right hwC h1
          _ = (M : ℝ) / 24 := by ring
      have hstep : δ₀ * ((M : ℝ) / 16) ≤
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
            (((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
              Good (WW J w * (n : ℤ) + (b : ℤ)))).card : ℝ) := by
        have hkey : (M : ℝ) / 16 ≤ ((dyad M).card : ℝ) - C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3) := by
          linarith
        calc δ₀ * ((M : ℝ) / 16)
            ≤ δ₀ * (((dyad M).card : ℝ) - C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hkey hδ₀.le
          _ ≤ _ := hP
      have hidx : ((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
          Good (WW J w * (n : ℤ) + (b : ℤ)))).card ≤ (PCount b N).card + 1 :=
        dms_index_to_class (J := J) (w := w) hJ5' hWM hWM' (b := b) hb1 (hb_lt b hbmem) hb4 hb9
      have hcpos : 0 < Real.log M ^ ((3 : ℝ) / 2) *
          ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2) := by
        have h1 : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
        positivity
      have hfin : δ₀ * ((M : ℝ) / 16) ≤
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
            (((PCount b N).card : ℝ) + 1) := by
        refine le_trans hstep ?_
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        have h' : (((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
            Good (WW J w * (n : ℤ) + (b : ℤ)))).card : ℝ) ≤ ((PCount b N).card : ℝ) + 1 := by
          exact_mod_cast hidx
        linarith
      have hfin2 : δ₀ * ((M : ℝ) / 16) /
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2))
          ≤ ((PCount b N).card : ℝ) + 1 := by
        rw [div_le_iff₀ hcpos]
        calc δ₀ * ((M : ℝ) / 16)
            ≤ (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
                (((PCount b N).card : ℝ) + 1) := hfin
          _ = (((PCount b N).card : ℝ) + 1) *
                (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) := by
              ring
      linarith
    -- pigeonhole over the classes
    have hpig : ∃ b ∈ Cls, δ * (δ₀ * ((M : ℝ) / 16) /
        (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1)
        ≤ ((Count b N).card : ℝ) := by
      have hsumP : δ * (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ ((Awin N).card : ℝ) := by
        have h2 : δ * (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ δ * ((Pwin N).card : ℝ) :=
          mul_le_mul_of_nonneg_left hPwge hδ0.le
        linarith [hdens]
      have hsumC : ((Awin N).card : ℝ) = ∑ b ∈ Cls, ((Count b N).card : ℝ) := hAwcard
      exact dms_pigeonhole Cls (fun b => ((Count b N).card : ℝ)) (fun b => ((PCount b N).card : ℝ))
        δ (δ₀ * ((M : ℝ) / 16) /
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1)
        hClsne (fun b hb => hcls b hb) hδ0.le (by
          rw [← hsumC]
          exact hsumP)
    obtain ⟨b, hbCls, hbC⟩ := hpig
    refine ⟨N, hXN, b, hbCls, ?_⟩
    -- the numerical step
    have hNbig : (N : ℝ) < (Wn : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hWM'
    have hMleR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMle
    have hMhalf : (N : ℝ) / (2 * (Wn : ℝ)) ≤ (M : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Wn : ℝ))]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith [hNbig, hM1, hWnR]
    have hLM0 : 0 < Real.log M ^ ((3 : ℝ) / 2) := by
      have h1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
      exact Real.rpow_pos_of_pos (Real.log_pos h1) _
    have hLMle : Real.log M ^ ((3 : ℝ) / 2) ≤ Real.log N ^ ((3 : ℝ) / 2) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      refine Real.rpow_le_rpow (Real.log_nonneg hM1) ?_ (by norm_num)
      exact Real.log_le_log (by positivity) hMleR
    have hbig : 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2) ≤ δ₀ * (N : ℝ) := by
      have hceil : (((384 : ℝ) * Wn) / δ₀) ^ 2 ≤ (N : ℝ) := by
        have h5 : ⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ ≤ N := by omega
        exact Nat.le_of_ceil_le h5
      have hlog := dms_log_pow_le_sqrt (N := N) (by omega)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hlow : (384 : ℝ) * Wn / δ₀ ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact hceil
      have hlow2 : (384 : ℝ) * Wn ≤ δ₀ * Real.sqrt (N : ℝ) := by
        have h6 := mul_le_mul_of_nonneg_right hlow hδ₀.le
        rw [div_mul_cancel₀ _ hδ₀.ne'] at h6
        linarith
      have hstep1 : 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2) ≤
          64 * (Wn : ℝ) * (6 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      calc 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)
          ≤ 64 * (Wn : ℝ) * (6 * Real.sqrt (N : ℝ)) := hstep1
        _ = ((384 : ℝ) * Wn) * Real.sqrt (N : ℝ) := by ring
        _ ≤ (δ₀ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hlow2 (Real.sqrt_nonneg _)
        _ = δ₀ * (N : ℝ) := by
            rw [show (δ₀ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)
                = δ₀ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring, hsq]
    have harith := dms_arith (δ₀ := δ₀) (lw := Real.log w) (Lw := Real.log w ^ ((3 : ℝ) / 2))
      (LM := Real.log M ^ ((3 : ℝ) / 2)) (LN := Real.log N ^ ((3 : ℝ) / 2)) (WN := (Wn : ℝ))
      (M := (M : ℝ)) (N := (N : ℝ)) (φ := (Nat.totient (WW J w).toNat : ℝ) / (WW J w))
      hδ₀ hWnR (by exact_mod_cast hNpos) hlogw1 rfl hφ0 hφle hLM0 hLMle hMhalf hbig
    have hsplit : δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
        ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2))
        = δ * (δ₀ / 64 * (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)))) := by
      field_simp
    calc δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2))
        = δ * (δ₀ / 64 * (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)))) := hsplit
      _ ≤ δ * (δ₀ * ((M : ℝ) / 16) /
            (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1) :=
          mul_le_mul_of_nonneg_left harith hδ0.le
      _ ≤ ((Count b N).card : ℝ) := hbC
  -- finite pigeonhole over the classes
  have hfix : ∃ b ∈ Cls, ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
        ((Count b N).card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    choose f hf using hcon
    let g : ℕ → ℕ := fun b => if h : b ∈ Cls then f b h else 0
    obtain ⟨N, hNX, b, hb, hbN⟩ := hmain (Cls.sup g + 1)
    have h1 : g b ≤ Cls.sup g := Finset.le_sup hb
    have h2 : g b = f b hb := by simp only [g]; rw [dif_pos hb]
    rw [h2] at h1
    exact not_le.mpr (hf b hb N (le_trans (le_trans h1 (Nat.le_succ _)) hNX)) hbN
  obtain ⟨b, hbCls, hbX⟩ := hfix
  refine ⟨(b : ℤ), ?_, ?_, ?_, ?_⟩
  · have hb1 : 1 ≤ b := by
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hbCls
      exact hbCls.1.1
    exact_mod_cast hb1
  · have hbW : b < Wn := by
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hbCls
      exact hbCls.1.2
    have h1 : (b : ℤ) < ((Wn : ℕ) : ℤ) := by exact_mod_cast hbW
    rw [hWnZ] at h1
    exact le_of_lt h1
  · simp only [hCls, Finset.mem_filter] at hbCls
    exact hbCls.2.1
  · intro X
    obtain ⟨N, hNX, hbound⟩ := hbX X
    refine ⟨N, hNX, ?_⟩
    rw [hWnreal] at hbound
    rw [hJdef] at hbound
    exact hbound


/-- A positive integer in `PStar` is `Good` as an integer. -/
private theorem dms_good_of_pstar {n : ℕ} (hn : n ∈ PStar) : Good (n : ℤ) := by
  obtain ⟨hp, x, y, hxy, he⟩ := hn
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hp.pos
  have hto : ((n : ℤ)).toNat = n := Int.toNat_natCast n
  refine ⟨hpos, ?_, ?_⟩
  · rw [hto]; exact hp
  · refine ⟨x, y, ?_, 0, ?_⟩
    · linarith
    · rw [hxy]; norm_num

/-- The dyadic block `[2^k, 2^(k+1)-1]` lies in the middle third window of `3 * 2^k - 1`. -/
private theorem dms_block_lo (k m : ℕ) (hm : 2 ^ k ≤ m) : 3 * 2 ^ k - 1 < 3 * m := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

private theorem dms_block_hi (k m : ℕ) (hm : m ≤ 2 ^ (k + 1) - 1) :
    3 * m < 2 * (3 * 2 ^ k - 1) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

private theorem dms_block_lt (k m : ℕ) (hm : m ≤ 2 ^ (k + 1) - 1) : m < 3 * 2 ^ k - 1 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

/-- The mass bound for one amenable residue class bounds the number of good values in the
dyadic block `[2^k, 2^(k+1)-1]` by `K * (3 * 2^k - 1)` divided by the logarithmic weight. -/
private theorem dms_block_count_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B) (k : ℕ) :
    (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        (Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) *
          ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
  set W0 : ℤ := WW J w with hW0
  set Nk : ℕ := 3 * 2 ^ k - 1 with hNk
  set Lw : ℝ := Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
      ((Nat.totient W0.toNat : ℝ) / (W0 : ℝ)) ^ ((3 : ℝ) / 2) with hLw
  have hWpos : (0 : ℤ) < W0 := hW0 ▸ dms_W_pos J w
  have hWreal : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hWpos
  have hWnatpos : 0 < W0.toNat := by
    have h1 : (0 : ℤ) < (W0.toNat : ℤ) := by rw [Int.toNat_of_nonneg hWpos.le]; exact hWpos
    omega
  have htotpos : (0 : ℝ) < (Nat.totient W0.toNat : ℝ) := by
    have : 0 < Nat.totient W0.toNat := Nat.totient_pos.mpr hWnatpos
    exact_mod_cast this
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNk2 : 2 ≤ Nk := by rw [hNk]; omega
  have hNkpos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast (by omega : 0 < Nk)
  have hlogpos : 0 < Real.log (Nk : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nk))
  have hrpos : 0 < (Nat.totient W0.toNat : ℝ) / (W0 : ℝ) := div_pos htotpos hWreal
  have hLwpos : 0 < Lw := by
    rw [hLw]
    exact mul_pos (Real.rpow_pos_of_pos hlogpos _) (Real.rpow_pos_of_pos hrpos _)
  set S : Finset ℕ := (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
      (fun m => Good (W0 * (m : ℤ) + B)) with hS
  have hSsub : S ⊆ range Nk := by
    intro m hm
    simp only [hS, mem_filter, mem_Icc] at hm
    rw [mem_range]
    have hlt := dms_block_lt k m hm.1.2
    rw [hNk]; exact hlt
  have hsup : ∀ m ∈ S, (Nk : ℝ) / 3 < (m : ℝ) ∧ (m : ℝ) < 2 * Nk / 3 := by
    intro m hm
    simp only [hS, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hm2⟩, hgood⟩ := hm
    have hlo : Nk < 3 * m := by rw [hNk]; exact dms_block_lo k m hm1
    have hhi : 3 * m < 2 * Nk := by rw [hNk]; exact dms_block_hi k m hm2
    exact ⟨(dms_win_lo Nk m).mpr hlo, (dms_win_hi Nk m).mpr hhi⟩
  have hfweq : ∀ m ∈ S, fW W0 B Nk m = Lw := by
    intro m hm
    obtain ⟨h1, h2⟩ := hsup m hm
    have hgood : Good (W0 * (m : ℤ) + B) := (mem_filter.mp hm).2
    unfold fW
    rw [if_pos ⟨h1, h2, hgood⟩]
  have hsumS : ∑ m ∈ S, fW W0 B Nk m = (S.card : ℝ) * Lw := by
    calc ∑ m ∈ S, fW W0 B Nk m = ∑ m ∈ S, Lw :=
          Finset.sum_congr rfl (fun m hm => hfweq m hm)
      _ = (S.card : ℝ) * Lw := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle : ∑ m ∈ S, fW W0 B Nk m ≤ ∑ n ∈ range Nk, fW W0 B Nk n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
    intro x hx hxnot
    exact fW_nonneg W0 B hWpos Nk x
  have hmassN : ∑ n ∈ range Nk, fW W0 B Nk n ≤ K * (Nk : ℝ) := by
    simpa [hW0] using hmass B hB0 hBW hBam Nk (by omega)
  have hbound : (S.card : ℝ) * Lw ≤ K * (Nk : ℝ) := by
    rw [← hsumS]; exact le_trans hle hmassN
  have hbound' : (S.card : ℝ) ≤ K * (Nk : ℝ) / Lw := by
    rw [le_div_iff₀ hLwpos]
    simpa [mul_comm] using hbound
  have hfinal : (S.card : ℝ) ≤ K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) /
      (Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) *
        ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
    simpa [hNk, hLw, hW0] using hbound'
  have hcard : (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) = (S.card : ℝ) := by
    simp only [hS, hW0]
  rw [hcard]
  simpa [hNk, hLw] using hfinal

private theorem dms_geom_two (K : ℕ) :
    ∑ k ∈ range (K + 1), ((2 : ℝ) ^ k) = (2 : ℝ) ^ (K + 1) - 1 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem dms_dyadic_term_le {k : ℕ} (hk : 1 ≤ k) :
    (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) * (2 : ℝ) ^ k := by
  set N : ℕ := 3 * 2 ^ k - 1 with hN
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNge : 2 ^ k ≤ N := by rw [hN]; omega
  have hNle : N ≤ 3 * 2 ^ k := by rw [hN]; omega
  have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  have hNreal_le : (N : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    have hcast : (N : ℝ) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hNle
    calc (N : ℝ) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := hcast
      _ = 3 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
      _ = 3 * (2 : ℝ) ^ k := by rw [hpowcast]
  have hlogN : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h1 := Real.log_le_log (by positivity) hle
    rw [hpowcast, Real.log_pow] at h1
    exact h1
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hkR hlog2pos.le]
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2pos hlog2_le
  have hpow_le : (Real.log 2) ^ ((3 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hlog2pos.le hlog2_le (by norm_num)
  have hdenpos : 0 < (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogNpos _
  have hden2pos : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
  calc (N : ℝ) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ (3 * (2 : ℝ) ^ k) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_right hNreal_le hdenpos.le
    _ ≤ (3 * (2 : ℝ) ^ k) / (Real.log 2) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden2pos hpow_le
    _ = (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) * (2 : ℝ) ^ k := by
        field_simp

private theorem dms_dyadic_term_high {X k : ℕ} (hX : 2 ≤ X)
    (hk : Nat.log 2 X / 2 < k) :
    (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ 8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) /
          (Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) := by
  set K : ℕ := Nat.log 2 X with hK
  set N : ℕ := 3 * 2 ^ k - 1 with hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact Nat.log_pos (by norm_num) (by exact_mod_cast hX)
  have hk1 : 1 ≤ k := by omega
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNge : 2 ^ k ≤ N := by rw [hN]; omega
  have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  have hlogN : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h1 := Real.log_le_log (by positivity) hle
    rw [hpowcast, Real.log_pow] at h1
    exact h1
  have hXlt : X < 2 ^ (K + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num : 1 < 2) X
    rwa [← hK] at h
  have hpowcastX : ((2 ^ (K + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (K + 1) := by push_cast; ring
  have hXltR : (X : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hXlt
  have hlogX_le : Real.log (X : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hXpos hXltR.le
    rw [hpowcastX, Real.log_pow] at h1
    exact h1
  have h2k : K + 1 ≤ 2 * k := by omega
  have hK1R : ((K + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
  have hlogX_le_k : Real.log (X : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have h3 : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (k : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hK1R hlog2pos.le
    linarith
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hklog_nonneg : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg hknonneg hlog2pos.le
  have hlog_ge4 : Real.log (X : ℝ) / 4 ≤ Real.log (N : ℝ) := by nlinarith
  have hden_ge : (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) ≤
      (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (div_nonneg hlogXpos.le (by norm_num)) hlog_ge4 (by norm_num)
  have hlogX4pos : 0 < Real.log (X : ℝ) / 4 := div_pos hlogXpos (by norm_num)
  have hden4pos : 0 < (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogX4pos _
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogX4pos hlog_ge4
  have h4eq : ((4 : ℝ) ^ ((3 : ℝ) / 2)) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  calc (N : ℝ) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ (N : ℝ) / (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden4pos hden_ge
    _ = 8 * (N : ℝ) / (Real.log (X : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [Real.div_rpow hlogXpos.le (by norm_num : (0 : ℝ) ≤ 4), h4eq]
        field_simp

private theorem dms_dyadic_sum_le (X : ℕ) (hX : 2 ≤ X) :
    (∑ k ∈ range (Nat.log 2 X + 1),
      (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)))
    ≤ (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
        (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
  set K : ℕ := Nat.log 2 X with hK
  set c2 : ℝ := 3 / (Real.log 2) ^ ((3 : ℝ) / 2) with hc2
  let T : ℕ → ℝ := fun k => (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
  let low : Finset ℕ := (range (K + 1)).filter (fun k => k ≤ K / 2)
  let high : Finset ℕ := (range (K + 1)).filter (fun k => ¬ k ≤ K / 2)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2pos : 0 < c2 := by rw [hc2]; positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpowK_nat : 2 ^ K ≤ X := by rw [hK]; exact Nat.pow_log_le_self 2 (by omega)
  have hpowK_cast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
  have hpowK : (2 : ℝ) ^ K ≤ (X : ℝ) := by
    rw [← hpowK_cast]; exact_mod_cast hpowK_nat
  have h2sq_nat : (2 ^ (K / 2) : ℕ) ^ 2 ≤ 2 ^ K := by
    have hle : (K / 2) * 2 ≤ K := by omega
    calc (2 ^ (K / 2) : ℕ) ^ 2 = 2 ^ ((K / 2) * 2) := by rw [← pow_mul]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hle
  have h2sqR : (((2 ^ (K / 2) : ℕ) : ℝ)) ^ 2 ≤ (X : ℝ) := by
    have h1 : (((2 ^ (K / 2) : ℕ) : ℝ)) ^ 2 =
        (((2 ^ (K / 2) : ℕ) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    exact_mod_cast le_trans h2sq_nat hpowK_nat
  have hsqrt_le : ((2 ^ (K / 2) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.le_sqrt_of_sq_le h2sqR
  have hsplit : ∑ k ∈ range (K + 1), T k = ∑ k ∈ low, T k + ∑ k ∈ high, T k := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (K + 1)) (fun k => k ≤ K / 2) T]
  have hlow : ∑ k ∈ low, T k ≤ c2 * (2 * Real.sqrt (X : ℝ)) := by
    have hterm : ∀ k ∈ low, T k ≤ c2 * (2 : ℝ) ^ k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        have hT : T 0 = 2 / (Real.log 2) ^ ((3 : ℝ) / 2) := by
          dsimp [T]
        rw [hT, hc2, pow_zero, mul_one]
        have hpos2 : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
        exact div_le_div_of_nonneg_right (by norm_num) hpos2.le
      · have hle := dms_dyadic_term_le hpos
        simpa [T, hc2] using hle
    calc ∑ k ∈ low, T k ≤ ∑ k ∈ low, c2 * (2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = c2 * ∑ k ∈ low, (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ c2 * ∑ k ∈ range (K / 2 + 1), (2 : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_left _ hc2pos.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [low, mem_filter, mem_range] at hk ⊢
            omega
          · intro x hx hxnot; positivity
      _ = c2 * ((2 : ℝ) ^ (K / 2 + 1) - 1) := by rw [dms_geom_two]
      _ ≤ c2 * (2 * Real.sqrt (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hc2pos.le
          have h2K1 : (2 : ℝ) ^ (K / 2 + 1) = 2 * (2 : ℝ) ^ (K / 2) := by
            rw [pow_succ]; ring
          have hcast : (2 : ℝ) ^ (K / 2) = ((2 ^ (K / 2) : ℕ) : ℝ) := by push_cast; ring
          rw [h2K1, hcast]
          linarith
  have hhigh : ∑ k ∈ high, T k ≤ 48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have hterm : ∀ k ∈ high, T k ≤
        8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
      intro k hk
      have hkgt : K / 2 < k := by
        have := (mem_filter.mp hk).2
        simpa [high] using this
      have hkgt' : Nat.log 2 X / 2 < k := by
        rw [← hK]; exact hkgt
      exact dms_dyadic_term_high hX hkgt'
    have hsum_le : ∑ k ∈ high, T k ≤
        (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
          ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
      calc ∑ k ∈ high, T k
          ≤ ∑ k ∈ high, 8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) /
              Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Finset.sum_le_sum hterm
        _ = (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
            ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
    have hsumN : ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 6 * (X : ℝ) := by
      have hsub : high ⊆ range (K + 1) := by
        intro k hk; simp only [high, mem_filter, mem_range] at hk ⊢; exact hk.1
      have h1 : ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx hxnot; positivity
      have h2 : ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 6 * (X : ℝ) := by
        have htermN : ∀ k ∈ range (K + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 3 * (2 : ℝ) ^ k := by
          intro k hk
          have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hnat : 3 * 2 ^ k - 1 ≤ 3 * 2 ^ k := by omega
          have hcast : (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast hnat
          calc (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := hcast
            _ = 3 * (2 : ℝ) ^ k := by push_cast; ring
        calc ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ))
            ≤ ∑ k ∈ range (K + 1), 3 * (2 : ℝ) ^ k := Finset.sum_le_sum htermN
          _ = 3 * ∑ k ∈ range (K + 1), (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
          _ = 3 * ((2 : ℝ) ^ (K + 1) - 1) := by rw [dms_geom_two]
          _ ≤ 6 * (X : ℝ) := by
              have hpow : (2 : ℝ) ^ (K + 1) ≤ 2 * (X : ℝ) := by
                rw [pow_succ]; nlinarith
              linarith
      linarith
    have hlogpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hlogXpos _
    calc ∑ k ∈ high, T k
        ≤ (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
            ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := hsum_le
      _ ≤ (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) * (6 * (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsumN
          positivity
      _ = 48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
          field_simp; ring
  have hlog_le := dms_log_pow_le_sqrt (N := X) (by omega : 1 ≤ X)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hsix : Real.sqrt (X : ℝ) ≤ 6 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have hdenpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogXpos _
    rw [le_div_iff₀ hdenpos]
    have hmul : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le hsqrt_nonneg
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hmul2 : Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ)) = 6 * (X : ℝ) := by
      calc Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ))
          = 6 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = 6 * (X : ℝ) := by rw [hsq]
    linarith [hmul, hmul2]
  have hlow_final : ∑ k ∈ low, T k ≤
      12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have htwo : 2 * Real.sqrt (X : ℝ) ≤
        12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
      calc 2 * Real.sqrt (X : ℝ)
          ≤ 2 * (6 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) := by linarith
        _ = 12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by ring
    calc ∑ k ∈ low, T k ≤ c2 * (2 * Real.sqrt (X : ℝ)) := hlow
      _ ≤ c2 * (12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left htwo hc2pos.le
      _ = 12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by ring
  rw [hsplit]
  have hlogpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogXpos _
  have hsum := add_le_add hlow_final hhigh
  have hrewrite : 12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) +
      48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) =
      (48 + 12 * c2) * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    field_simp; ring
  rw [← hrewrite]
  exact hsum

/-- Lower Mertens product bound: `φ(W)/W ≥ 1/(1500 log w)` for `W = WW J w`. -/
private theorem dms_phi_ratio_ge (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    (1 : ℝ) / (1500 * Real.log w) ≤ (Nat.totient (WW J w).toNat : ℝ) / WW J w := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hw2 : (2 : ℝ) ≤ w := by linarith
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, Int.cast_natCast, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : Nat.primesLE w ⊆ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpw : p ≤ w := Nat.le_of_mem_primesLE hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hn0⟩
    rw [hn]
    by_cases h2 : p = 2
    · subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
    by_cases h3 : p = 3
    · subst h3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
    have h5 : 5 ≤ p := by
      have := hpp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
      · subst h4; exact absurd hpp (by decide)
      · exact h4
    apply Dvd.dvd.mul_left
    apply dvd_prod_of_mem
    simp only [Sw, mem_filter, mem_Icc]
    exact ⟨⟨h5, hpw⟩, hpp⟩
  have hsup : n.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpdZ : (p : ℤ) ∣ Wmod J (Sw w) := by
      have h1 : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpd
      rw [← hWn] at h1
      simpa only [WW] using h1
    rcases prime_dvd_Wmod (fun q hq => (Sw_spec w q hq).1) hpp hpdZ with h2 | h3 | hSw
    · subst h2
      have hw10' : 10 ≤ w := by exact_mod_cast hw10
      exact Nat.mem_primesLE.mpr ⟨by omega, hpp⟩
    · subst h3
      have hw10' : 10 ≤ w := by exact_mod_cast hw10
      exact Nat.mem_primesLE.mpr ⟨by omega, hpp⟩
    · have hpw : p ≤ w := by
        simp only [Sw, mem_filter, mem_Icc] at hSw
        exact hSw.1.2
      exact Nat.mem_primesLE.mpr ⟨hpw, hpp⟩
  have hset : n.primeFactors = Nat.primesLE w := Finset.Subset.antisymm hsup hsub
  rw [hset]
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_lower (x := (w : ℝ)) hw2
  rw [Nat.floor_natCast] at hm
  simpa only [one_div] using hm

/-- Block count with the reciprocal totient ratio replaced by `2250000 (log w)^(3/2)`. -/
private theorem dms_good_count_block_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B) (k : ℕ) :
    (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hb := dms_block_count_le J w hJ hw K hK hmass B hB0 hBW hBam k
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlwpos : 0 < Real.log w := Real.log_pos (by linarith)
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWreal : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hWpos
  have hWnatpos : 0 < (WW J w).toNat := by
    have h1 : (0 : ℤ) < ((WW J w).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hWpos.le]; exact hWpos
    omega
  have htotpos : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by
    have : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnatpos
    exact_mod_cast this
  have hphipos : 0 < (Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ) :=
    div_pos htotpos hWreal
  have hphi_ge := dms_phi_ratio_ge J w hJ hw
  have hcpos : 0 < (1 : ℝ) / (1500 * Real.log w) := by positivity
  have hphi_pow : ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) ≤
      ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hcpos.le hphi_ge (by norm_num)
  have hcpowpos : 0 < ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hcpos _
  have hcpow_eq : ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) =
      1 / (1500 * Real.log w) ^ ((3 : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 1500 * Real.log w), one_div]
  have hstep1 : 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) :=
    one_div_le_one_div_of_le hcpowpos hphi_pow
  have hstep2 : 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2)
      = (1500 * Real.log w) ^ ((3 : ℝ) / 2) := by
    rw [hcpow_eq, one_div, one_div, inv_inv]
  have h1500 : (1500 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2250000 := by
    have hsquare : (1500 : ℝ) ^ ((3 : ℝ) / 2) = 1500 * Real.sqrt 1500 := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hsquare]
    have hle : Real.sqrt 1500 ≤ 1500 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hstep3 : (1500 * Real.log w) ^ ((3 : ℝ) / 2) ≤
      2250000 * Real.log w ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) hlwpos.le]
    have hlwnn : (0 : ℝ) ≤ Real.log w ^ ((3 : ℝ) / 2) :=
      (Real.rpow_pos_of_pos hlwpos _).le
    nlinarith
  have hinv : 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2) ≤
      2250000 * Real.log w ^ ((3 : ℝ) / 2) := by
    calc 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)
        ≤ 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) := hstep1
      _ = (1500 * Real.log w) ^ ((3 : ℝ) / 2) := hstep2
      _ ≤ 2250000 * Real.log w ^ ((3 : ℝ) / 2) := hstep3
  set Nk : ℕ := 3 * 2 ^ k - 1 with hNk
  have hNkposn : 0 < Nk := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [hNk]; omega
  have hNkpos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast hNkposn
  have hlogNkpos : 0 < Real.log (Nk : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nk))
  have hdenpos : 0 < Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogNkpos _
  have hfactor : 0 ≤ K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_nonneg hK.le (div_nonneg hNkpos.le hdenpos.le)
  have hb' : (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      K * ((Nk : ℝ)) / (Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
            ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
    simpa only [hNk] using hb
  calc (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ K * ((Nk : ℝ)) / (Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
            ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := hb'
    _ = (K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2))) *
          (1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
          field_simp
    _ ≤ (K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2))) *
          (2250000 * Real.log w ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hinv hfactor
    _ = 2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [hNk]; field_simp

/-- Count of `Good (W m + B)` in an initial segment `[1, Q]`, summing the block bounds. -/
private theorem dms_good_count_class_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    (((Finset.Icc 1 Q).filter (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
        Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
  set L : ℕ := Nat.log 2 Q with hL
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlwpos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlwnn : 0 ≤ Real.log w ^ ((3 : ℝ) / 2) := (Real.rpow_pos_of_pos hlwpos _).le
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQpowpos : 0 < Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogQpos _
  have hsub : Finset.Icc 1 Q ⊆
      (Finset.range (L + 1)).biUnion
        (fun k => Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 m, Finset.mem_range.mpr ?_, ?_⟩
    · have hmono : Nat.log 2 m ≤ L := by
        rw [hL]; exact Nat.log_mono_right (b := 2) hm2
      omega
    · rw [Finset.mem_Icc]
      refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
      omega
  have hsub2 : (Finset.Icc 1 Q).filter (fun m : ℕ => Good (WW J w * (m : ℤ) + B)) ⊆
      (Finset.range (L + 1)).biUnion
        (fun k => (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, hmG⟩ := hm
    have := hsub hmI
    rw [Finset.mem_biUnion] at this ⊢
    obtain ⟨k, hk, hkI⟩ := this
    exact ⟨k, hk, by rw [Finset.mem_filter]; exact ⟨hkI, hmG⟩⟩
  have hcard : (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      ∑ k ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) := by
    have h1 := Finset.card_le_card hsub2
    have h2 := Finset.card_biUnion_le (s := Finset.range (L + 1))
      (t := fun k => (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B)))
    have h3 : (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
        ((∑ k ∈ Finset.range (L + 1),
          ((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
            (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    rw [Nat.cast_sum] at h3
    exact h3
  have hsumle : ∑ k ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact dms_good_count_block_le J w hJ hw K hK hmass B hB0 hBW hBam k
  have hfac : ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      = 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hdyad := dms_dyadic_sum_le Q hQ
  have hLQ : L + 1 = Nat.log 2 Q + 1 := by rw [hL]
  have hdyad' : ∑ k ∈ Finset.range (L + 1),
      (((3 * 2 ^ k - 1 : ℕ) : ℝ) / Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hLQ]; exact hdyad
  have hconstnn : 0 ≤ 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) := by
    have := mul_nonneg (show (0:ℝ) ≤ 2250000 by norm_num) hK.le
    exact mul_nonneg this hlwnn
  have hbound2 : 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    calc 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
        ≤ 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ((48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
            (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hdyad' hconstnn
      _ = 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
          field_simp
  calc (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := le_trans hcard hsumle
    _ = 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := hfac
    _ ≤ 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hbound2

private theorem dms_small_squarefree_dvd_W {J w q : ℕ} (hJ : 1 ≤ J) (hq : Squarefree q) (hqw : q ≤ w) :
    (q : ℤ) ∣ WW J w := by
  have hprod : (∏ p ∈ q.primeFactors, (p:ℤ)) = q := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  rw [← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
      (fun hd => hab (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hb)).mp hd).resolve_left (Nat.prime_of_mem_primeFactors ha).ne_one)))
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      obtain ⟨c,hc⟩ := two_pow_dvd_Wmod (Sw w) hJ
      exact ⟨c,by simpa [WW] using hc⟩
    by_cases h3 : p = 3
    · subst p
      obtain ⟨c,hc⟩ := dvd27_Wmod J (Sw w)
      exact ⟨9*c,by change Wmod J (Sw w) = _; rw [hc]; ring⟩
    apply dvd_Wmod_of_mem
    simp only [Sw,mem_filter,mem_Icc]
    exact ⟨⟨by have := hpp.two_le; have h4 : p ≠ 4 := by rintro rfl; norm_num at hpp
               omega, (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hqw⟩,hpp⟩

/-- The Fourier coefficients of the uncapped majorant approximate those of the
constant function. Green and Tao, Lemma 6.1, pages 165 to 166. -/
private theorem dms_enveloping_fourier_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ M : ℕ, 1 ≤ M → ∀ ξ < M,
        ‖fhat M (envelopingBeta w (WW J w) b M) ξ - (if ξ = 0 then 1 else 0)‖ ≤
          K*((w:ℝ)^(-(1:ℝ)/2) + (M:ℝ)^(-(1:ℝ)/5)) := by
  obtain ⟨D,hD,H⟩ := paper_enveloping_fourier_decay_input
  let s : ℝ := 1/2
  have hs : 0 < s := by norm_num [s]
  refine ⟨3*D s,by linarith [hD s hs],?_⟩
  intro J w hJ hw b hb hbW ham M hM ξ hξ
  have hw1 : 1 ≤ w := by have := hw.trans' (show (1:ℝ) ≤ wBig by unfold wBig; exact Real.one_le_rpow (by norm_num) (by positivity)); exact_mod_cast this
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  let Q := ⌊(M:ℝ)^((1:ℝ)/5)⌋₊
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM1 (by norm_num : 0 ≤ (1:ℝ)/5))
  let F (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
  let U (q a : ℕ) := (M:ℂ)⁻¹ * ∑ n ∈ range M,
    eC (-((a:ℝ)*(if n=0 then M else n)/q)) * eC ((-(ξ:ℝ))*n/M)
  obtain ⟨v,hv1,hvzero,hv,hex⟩ := H J w hJ hw b hb hbW ham M hM
  let S (q : ℕ) := ∑ a ∈ F q, v q a * U q a
  have heq : fhat M (envelopingBeta w (WW J w) b M) ξ = ∑ q ∈ Icc 1 Q, S q := by
    unfold fhat
    rw [mul_sum]
    calc _ = ∑ n ∈ range M, ∑ q ∈ Icc 1 Q, ∑ a ∈ F q,
        (M:ℂ)⁻¹ * (v q a*eC (-((a:ℝ)*(if n=0 then M else n)/q))*eC ((-(ξ:ℝ))*n/M)) := by
          apply sum_congr rfl; intro n hn
          rw [hex n (mem_range.mp hn)]
          simp only [Q,F,sum_mul,mul_sum,neg_mul,neg_div]
         _ = ∑ q ∈ Icc 1 Q, ∑ n ∈ range M, ∑ a ∈ F q, _ := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro q hq
           rw [sum_comm]
           apply sum_congr rfl; intro a ha
           simp only [U,mul_sum]
           apply sum_congr rfl; intro n hn
           ring
  have hOne : S 1 = if ξ=0 then 1 else 0 := by
    have he (n:ℕ) : (-(ξ:ℝ))*n/M = (n:ℝ)*((-(ξ:ℤ):ℤ):ℝ)/M := by push_cast; ring
    have he0 : eC 0 = 1 := by simp [eC]
    have hF : F 1 = {0} := by decide
    simp only [S,hF,sum_singleton,hv1,one_mul,U,Nat.cast_zero,zero_mul,zero_div,neg_zero,he0]
    simp_rw [he]
    rw [lss_orth M (by omega)]
    simp only [dvd_neg,Int.natCast_dvd_natCast]
    by_cases hz : ξ = 0
    · simp [hz,show (M:ℂ) ≠ 0 by exact_mod_cast (show M ≠ 0 by omega)]
    · have hnd : ¬ M ∣ ξ := fun h => hξ.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      simp [hz,hnd]
  have hdis : Disjoint (Icc 1 (min w Q)) (Ioc w Q) := disjoint_left.mpr fun q h1 h2 =>
    (not_lt_of_ge ((mem_Icc.mp h1).2.trans (min_le_left _ _))) (mem_Ioc.mp h2).1
  have hsplit : Icc 1 Q = Icc 1 (min w Q) ∪ Ioc w Q := by ext q; simp; omega
  have hone : ∑ q ∈ Icc 1 (min w Q), S q = S 1 := by
    apply sum_eq_single 1
    · intro q hq hn
      apply sum_eq_zero; intro a _
      have hqw := (mem_Icc.mp hq).2.trans (min_le_left _ _)
      rw [hvzero q a (by by_cases h : Squarefree q; exact Or.inr (dms_small_squarefree_dvd_W (by omega) h hqw); exact Or.inl h) hn,zero_mul]
    · intro hn; exact (hn (mem_Icc.mpr ⟨le_rfl,le_min hw1 hQ⟩)).elim
  rw [heq,hsplit,sum_union hdis,hone,hOne,add_sub_cancel_left]
  let T (q a : ℕ) := 1/max 1 (2*M*LeanLab.PNTPort.LargeSieve.dist0 ((-(ξ:ℝ))/M-a/q))
  have hterms q (hq : q ∈ Ioc w Q) a (ha : a ∈ F q) :
      ‖v q a*U q a‖ ≤ D s*((q:ℝ)^(s-1)*T q a + 2/M) := by
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hwq := hv s hs q hq1 a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
    have hU := GT42SmallSet1122d.kernel_pointwise M q a hM hq1 (-(ξ:ℝ))
    change ‖U q a‖ ≤ T q a+2/M at hU
    have hqw : (q:ℝ)^(s-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1) (by norm_num [s])
    rw [norm_mul]
    calc _ ≤ _ := mul_le_mul hwq hU (norm_nonneg _) (mul_nonneg (hD s hs).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hqw (show 0 ≤ D s*(2/M) by have := hD s hs; positivity)]
  have hfrac := large_denominator_kernel M Q w hM hQ hw1 s ((-(ξ:ℝ))/M) (by norm_num [s])
  have hcount : ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, (2/(M:ℝ)) ≤ (Q:ℝ)^2*(2/M) := by
    calc _ ≤ ∑ _q ∈ Ioc w Q, (Q:ℝ)*(2/M) := by
              apply sum_le_sum; intro q hq
              simp only [sum_const,nsmul_eq_mul]
              gcongr
              exact_mod_cast ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Ioc.mp hq).2
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
           have h : ((Q-w:ℕ):ℝ) ≤ Q := by exact_mod_cast Nat.sub_le Q w
           nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (Q:ℝ)*(2/M) by positivity)]
  have hQf : (Q:ℝ) ≤ (M:ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
  have hQt (k : ℕ) (hk : k ≤ 4) : (Q:ℝ)^k/M ≤ (M:ℝ)^(-(1:ℝ)/5) := by
    rw [div_le_iff₀ hM0]
    calc (Q:ℝ)^k ≤ ((M:ℝ)^((1:ℝ)/5))^k := pow_le_pow_left₀ (by positivity) hQf _
         _ = (M:ℝ)^((1:ℝ)/5*k) := by rw [Real.rpow_mul hM0.le,Real.rpow_natCast]
         _ ≤ (M:ℝ)^(-(1:ℝ)/5)*(M:ℝ) := by
           rw [← Real.rpow_add_one hM0.ne']
           apply Real.rpow_le_rpow_of_exponent_le hM1
           have : (k:ℝ) ≤ 4 := by exact_mod_cast hk
           linarith
  have hD0 := (hD s hs).le
  calc _ ≤ _ := norm_sum_le _ _
       _ ≤ ∑ q ∈ Ioc w Q, ∑ a ∈ F q, ‖v q a*U q a‖ := sum_le_sum fun q _ => norm_sum_le _ _
       _ ≤ _ := sum_le_sum fun q hq => sum_le_sum fun a ha => hterms q hq a ha
       _ = D s*((∑ q ∈ Ioc w Q, ∑ a ∈ F q, (q:ℝ)^(s-1)*T q a)+ ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, 2/(M:ℝ)) := by
           simp only [← mul_sum,sum_add_distrib]
       _ ≤ D s*((w:ℝ)^(s-1)+(Q:ℝ)^4/M+(Q:ℝ)^2*(2/M)) :=
         mul_le_mul_of_nonneg_left (add_le_add hfrac hcount) hD0
       _ ≤ _ := by
         have hws : s-1 = -(1:ℝ)/2 := by norm_num [s]
         rw [hws]
         have h4 := hQt 4 le_rfl
         have h2 := hQt 2 (by decide)
         have hwpos := Real.rpow_nonneg (Nat.cast_nonneg w) (-(1:ℝ)/2)
         have he : (Q:ℝ)^2*(2/M) = 2*((Q:ℝ)^2/M) := by ring
         rw [he]
         calc _ ≤ D s*((w:ℝ)^(-(1:ℝ)/2)+(M:ℝ)^(-(1:ℝ)/5)+2*(M:ℝ)^(-(1:ℝ)/5)) := by gcongr
              _ ≤ _ := by nlinarith [mul_nonneg hD0 hwpos]

private theorem dms_compression_count (A : Set ℕ) (N W B p : ℕ) (hW : 0 < W) (hB : B ≤ W)
    (hp : N/W ≤ p) :
    #{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ≤
      ((range p).filter (fun m => N/W < 3*m ∧ 3*m < 2*(N/W) ∧ N < 3*(W*m+B) ∧
        3*(W*m+B) < 2*N ∧ W*m+B ∈ A)).card + 2*(W+2) := by
  let L := N/W
  let S := (range p).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ N < 3*(W*m+B) ∧
    3*(W*m+B) < 2*N ∧ W*m+B ∈ A)
  let lo := Icc (N/3) (N/3+W+1)
  let hi := Icc (2*N/3-W-1) (2*N/3)
  have hWL : W*L ≤ N := Nat.mul_div_le N W
  have hWL' : N < W*L+W := by
    dsimp [L]
    have := Nat.div_add_mod N W
    have := Nat.mod_lt N hW
    omega
  have hsub : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ⊆
      (S.image (fun m => W*m+B) ∪ lo) ∪ hi := by
    intro n hn
    obtain ⟨_,hlo,hhi,hA,m,_,rfl⟩ := mem_filter.mp hn
    by_cases h1 : L < 3*m
    · by_cases h2 : 3*m < 2*L
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨m,mem_filter.mpr
          ⟨mem_range.mpr (by change L ≤ p at hp; omega),h1,h2,hlo,hhi,hA⟩,rfl⟩))
      · apply mem_union_right _ (mem_Icc.mpr ⟨?_,by omega⟩)
        have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h2)
        have h0 : 2*N ≤ 3*(W*m+B)+2*W := by nlinarith
        omega
    · apply mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,?_⟩))
      have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h1)
      have h0 : 3*(W*m+B) ≤ N+3*W := by nlinarith
      omega
  have h1 : lo.card ≤ W+2 := by simp [lo,Nat.card_Icc]; omega
  have h2 : hi.card ≤ W+2 := by simp [hi,Nat.card_Icc]; omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' := card_union_le (S.image (fun m => W*m+B)) lo
  have hh : (S.image (fun m => W*m+B)).card ≤ S.card := card_image_le
  change _ ≤ S.card+2*(W+2)
  omega

private theorem dms_no_wrap {L p x y z : ℕ} (hp : L ≤ p) (hx : L < 3*x ∧ 3*x < 2*L)
    (hy : L < 3*y ∧ 3*y < 2*L) (hz : L < 3*z ∧ 3*z < 2*L)
    (he : (x : ZMod p) + z = 2*y) : x+z=2*y := by
  let d : ℤ := (x:ℤ)+z-2*y
  have hd : (p:ℤ) ∣ d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp
    dsimp [d]; push_cast; linear_combination he
  have h1 : -(p:ℤ) < d := by dsimp [d]; omega
  have h2 : d < (p:ℤ) := by dsimp [d]; omega
  have h3 : d.natAbs < (p:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd h3
  dsimp [d] at h0
  omega

private theorem dms_nondiagonal {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (a c : ℝ)
    (ha : 0 ≤ a) (hc : a^3 < c*p)
    (H : c*(p:ℝ)^2 ≤ ∑ x : ZMod p, ∑ y : ZMod p,
        (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
          (if (2*y-x).val ∈ S then a else 0)) :
    ∃ x y : ZMod p, x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S ∧ (2*y-x).val ∈ S := by
  by_contra! hn
  have hxy (x y : ZMod p) :
      (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
        (if (2*y-x).val ∈ S then a else 0) ≤ if y=x then a^3 else 0 := by
    by_cases he : x=y
    · subst y; rw [if_pos rfl]; split_ifs <;> first | positivity | nlinarith [pow_nonneg ha 3]
    · specialize hn x y he
      split_ifs <;> simp_all
  have hsum := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => hxy x y
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [mul_lt_mul_of_pos_left hc hp]


private theorem dms_eventual_log_small (r ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^r ≤ ε*N := by
  have h := ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ)<1)).bound hε)
  obtain ⟨N₀,H⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N₀,fun N hN => ?_⟩
  have hh := H N hN
  simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)] using hh

private theorem dms_eventual_decay (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n:ℝ)^(-a) ≤ ε := by
  obtain ⟨n₀,H⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_lt_const hε)
  exact ⟨n₀,fun n hn => (H n hn).le⟩

private theorem dms_amplitude_bound {w L N : ℕ} {r C u d : ℝ} (hu : u = (3:ℝ)/2)
    (hr : 0 ≤ r) (hC : 1 ≤ C) (hd : d = (r/2)^u/C)
    (hl : 0 < Real.log w) (hNL : Real.log N ≤ 2*Real.log L)
    {v : ℝ} (hv : 0 ≤ v) (h : r ≤ Real.log w*v) :
    (d*(Real.log N)^u/(Real.log w)^u)*C ≤ (Real.log L)^u*v^u := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  rw [hd]
  have ht : r/2 * Real.log N ≤ Real.log L*v*Real.log w := by
    have hh := mul_le_mul_of_nonneg_left hNL (show 0 ≤ r/2 by positivity)
    have hh' := mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg L)
    nlinarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_natCast_nonneg N)) ht (by rw [hu]; norm_num : 0 ≤ u)
  rw [Real.mul_rpow (by positivity) (Real.log_natCast_nonneg _),
    Real.mul_rpow (mul_nonneg (Real.log_natCast_nonneg _) hv) hl.le,
    Real.mul_rpow (Real.log_natCast_nonneg _) hv] at hpow
  have hw0 : 0 < Real.log w ^ u := Real.rpow_pos_of_pos hl _
  calc _ = ((r/2)^u*(Real.log N)^u)/(Real.log w)^u := by field_simp
       _ ≤ _ := (div_le_iff₀ hw0).mpr hpow

private theorem dms_sufficient_mass {δ δ₁ d u : ℝ} {N W w p s : ℕ} (hd : 0 < d)
    (hW : 0 < W) (hw : 0 < Real.log w) (hN : 0 < Real.log N)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hp : (p:ℝ)*W ≤ 2*N)
    (hcount : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ s+ (2*(W+2):ℕ))
    (hlarge : (Real.log N)^u ≤ (δ₁*δ*Real.log w^u/(2*(2*(W+2):ℕ)*W))*N) :
    (δ₁*δ*d/4)*(p:ℝ) ≤ s*(d*(Real.log N)^u/(Real.log w)^u) := by
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hwr := Real.rpow_pos_of_pos hw u
  have hNr := Real.rpow_pos_of_pos hN u
  have hE : (0:ℝ)<(2*(W+2):ℕ) := by positivity
  let E : ℝ := (2*(W+2):ℕ)
  have he : 2*E*W*Real.log N^u ≤ δ₁*δ*Real.log w^u*N := by
    change _ ≤ (_/(2*E*W))*_ at hlarge
    rw [div_mul_eq_mul_div,le_div_iff₀ (by dsimp [E]; positivity)] at hlarge
    linarith
  rw [div_le_iff₀ (mul_pos hWr hNr)] at hcount
  change _ ≤ ((s:ℝ)+E)*_ at hcount
  have hbase : δ₁*δ*Real.log w^u*N ≤ 2*s*W*Real.log N^u := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hwr]
  have huu := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ₁*δ*d*Real.log w^u by positivity)
  have hvv := mul_le_mul_of_nonneg_right hbase hd.le
  apply le_of_mul_le_mul_right (a:= (W:ℝ)) ?_ hWr
  nlinarith

/-- Lower bound for the totient normalization of `W = WW J w`, `3 ≤ w`: the product over the
prime divisors of `W` dominates the Mertens product over all primes up to `w`. -/
private theorem dms_totient_log_lower : ∃ c : ℝ, 0 < c ∧ ∀ J w : ℕ, 3 ≤ w →
    c ≤ Real.log w * ((Nat.totient (WW J w).toNat : ℝ) / WW J w) := by
  refine ⟨1 / 1500, by norm_num, ?_⟩
  intro J w hw
  have hlw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  push_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : n.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.mem_primesLE]
    refine ⟨?_, hpp⟩
    rw [hn] at hd
    rcases hpp.dvd_mul.mp hd with hd | hd
    · rcases hpp.dvd_mul.mp hd with hd | hd
      · have hp2 : p = 2 :=
          (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd)
        omega
      · have hp3 := hpp.dvd_of_dvd_pow (n := 3) (m := 3) (by norm_num at hd ⊢; exact hd)
        have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hp3
        omega
    · obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hpp (Sw_spec w q hq).1).mp hpq
      exact le_trans (le_of_eq this) (mem_Icc.mp (mem_filter.mp hq).1).2
  have hfac : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hfacW : ∀ p ∈ Nat.primesLE w, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hge : ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ Nat.primesLE w \ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      prod_le_one₀ (fun p hp => (hfacW p (sdiff_subset hp)).1)
        (fun p hp => (hfacW p (sdiff_subset hp)).2)
    have h2 : 0 ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
      prod_nonneg fun p hp => (hfac p hp).1
    calc (∏ p ∈ Nat.primesLE w \ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)
        ≤ 1 * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := one_mul _
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_lower (x := (w : ℝ))
    (by exact_mod_cast (show 2 ≤ w by omega))
  rw [Nat.floor_natCast] at hm
  have hm2 : (1500 * Real.log w)⁻¹ ≤
      ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    simpa only [one_div] using hm
  have hm' : (1500 * Real.log w)⁻¹ ≤
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := le_trans hm2 hge
  calc (1 : ℝ) / 1500 = Real.log w * (1500 * Real.log w)⁻¹ := by field_simp [hlw.ne']
    _ ≤ Real.log w * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hm' hlw.le

/-- Upper bound for the initial-segment count of `𝒫*`: of order `(log w)^(3/2) N/(log N)^(3/2)`.
Obtained from the first-moment mass bound `paper_prime_weight_mass_bound`, the amenable class
decomposition `dms_class`, and the Mertens product lower bound. -/
private theorem dms_pstar_count_upper
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (w : ℕ) (hw : wBig ≤ w) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (countIn PStar N : ℝ) ≤
        C * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
  set J : ℕ := ⌊10 / δ⌋₊ with hJdef
  have hJ : 5 ≤ J := by
    have h10 : (10 : ℝ) < 10 / δ := by
      rw [lt_div_iff₀ hδ]; nlinarith
    have hJ10 : 10 ≤ J := by
      rw [hJdef]; exact Nat.le_floor (le_of_lt h10)
    omega
  obtain ⟨K, hKpos, hmass⟩ := paper_prime_weight_mass_bound
  have hmassJ : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ) :=
    fun B hB0 hBW hBam N hN => hmass J w hJ hw B hB0 hBW hBam N hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow2pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h48pos : (0 : ℝ) < 48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) := by
    have h1 : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
    positivity
  set C1 : ℝ := 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) with hC1def
  have hC1pos : 0 < C1 := by
    rw [hC1def]
    have h1 : (0 : ℝ) < 2250000 * K := by positivity
    exact mul_pos h1 h48pos
  set C0 : ℝ := C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) + 1 with hC0def
  have hC0pos : 0 < C0 := by
    rw [hC0def]
    have h1 : 0 < C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) := mul_pos hC1pos hpow2pos
    linarith
  set Wn : ℕ := (WW J w).toNat with hWndef
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnZ : (Wn : ℤ) = WW J w := by rw [hWndef]; exact Int.toNat_of_nonneg hWpos.le
  have hWnpos : 0 < Wn := by
    have h1 : (0 : ℤ) < (Wn : ℤ) := by rw [hWnZ]; exact hWpos
    omega
  have hWnR : (0 : ℝ) < (Wn : ℝ) := by exact_mod_cast hWnpos
  have hWn216 : 216 ≤ Wn := by
    have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ)
    have h216' : (216 : ℤ) ≤ (Wn : ℤ) := by rwa [hWnZ]
    exact_mod_cast h216'
  have hlwpos : 0 < Real.log w := by
    have h10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
    exact Real.log_pos (by linarith)
  have hlwpowpos : 0 < Real.log w ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlwpos _
  refine ⟨C0, hC0pos, max (36 * Wn * Wn + 2) 2, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN36 : 36 * Wn * Wn + 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogNpowpos : 0 < Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogNpos _
  set Q : ℕ := N / Wn with hQdef
  have hNdec : N = Wn * Q + N % Wn := by
    rw [hQdef]
    exact (Nat.div_add_mod N Wn).symm
  have hmodlt : N % Wn < Wn := Nat.mod_lt N hWnpos
  have hNle : N ≤ Wn * (Q + 1) := by
    rw [hNdec]; nlinarith
  have hQ2Wn : 2 * Wn ≤ Q := by
    have h2' : 36 * Wn * Wn ≤ N := by omega
    have h4' : 36 * Wn * Wn ≤ Wn * (Q + 1) := le_trans h2' hNle
    have h1 : Wn * (36 * Wn) ≤ Wn * (Q + 1) := by
      calc Wn * (36 * Wn) = 36 * Wn * Wn := by ring
        _ ≤ Wn * (Q + 1) := h4'
    have h4 : 36 * Wn ≤ Q + 1 := Nat.le_of_mul_le_mul_left h1 hWnpos
    omega
  have hQ2 : 2 ≤ Q := by omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQpowpos : 0 < Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogQpos _
  have hC1nn : 0 ≤ C1 := hC1pos.le
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n ∈ PStar)
  have hcountS : countIn PStar N = S.card := rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun n => n ≤ Wn)
  let Acl : Finset ℕ := (Finset.range Wn).filter (fun b => Amenable (WW J w) (b : ℤ))
  let Sbig : Finset ℕ := S.filter (fun n => ¬ n ≤ Wn)
  have hsmall : (S.filter (fun n => n ≤ Wn)).card ≤ Wn := by
    have hsub : S.filter (fun n => n ≤ Wn) ⊆ Finset.Icc 1 Wn := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1.1.1, hn.2⟩
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 Wn).card = Wn := by
      rw [Nat.card_Icc]; omega
    rwa [hcard] at hle
  have hbigmem : ∀ n ∈ Sbig, n % Wn ∈ Acl := by
    intro n hn
    simp only [Sbig, S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hnP⟩, hnW⟩ := hn
    have hnW' : Wn < n := by omega
    obtain ⟨m, B, hm1, hB1, hBWle, hneq, hBam⟩ :=
      dms_class J w hJ hnP (by
        have h1 : (Wn : ℤ) < (n : ℤ) := by exact_mod_cast hnW'
        rwa [hWnZ] at h1)
    have hBpos : (0 : ℤ) < B := by omega
    have hBne : B ≠ (Wn : ℤ) := by
      intro hBeq
      have hdvd : Wn ∣ n := by
        have hZ : (n : ℤ) = (Wn : ℤ) * ((m : ℤ) + 1) := by
          have h1 : (n : ℤ) = WW J w * (m : ℤ) + B := hneq
          rw [← hWnZ, hBeq] at h1
          linarith [h1]
        have h2 : (Wn : ℤ) ∣ (n : ℤ) := ⟨(m : ℤ) + 1, by linarith⟩
        exact Int.natCast_dvd_natCast.mp h2
      rcases (Nat.dvd_prime hnP.1).mp hdvd with h1 | h1
      · omega
      · omega
    have hBltW : B < (Wn : ℤ) := by
      have hle : B ≤ (Wn : ℤ) := by rw [hWnZ]; exact hBWle
      exact lt_of_le_of_ne hle hBne
    set b : ℕ := B.toNat with hbdef
    have hb : (b : ℤ) = B := Int.toNat_of_nonneg hBpos.le
    have hbW : b < Wn := by
      have h1 : (b : ℤ) < (Wn : ℤ) := by rw [hb]; exact hBltW
      exact_mod_cast h1
    have hnEqZ : (n : ℤ) = (Wn : ℤ) * (m : ℤ) + (b : ℤ) := by
      rw [hb, hWnZ]; exact hneq
    have hnEq : n = Wn * m + b := by exact_mod_cast hnEqZ
    have hmod : n % Wn = b := by
      rw [hnEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    simp only [Acl, Finset.mem_filter, Finset.mem_range]
    exact ⟨by rw [hmod]; exact hbW, by rw [hmod, hb]; exact hBam⟩
  have hbigcard : Sbig.card = ∑ b ∈ Acl, (Sbig.filter (fun n => n % Wn = b)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun n => n % Wn) (s := Sbig) (t := Acl)
      (by simpa [Set.MapsTo] using hbigmem)
  have hfiber_le : ∀ b ∈ Acl,
      (Sbig.filter (fun n => n % Wn = b)).card ≤
        ((Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ)))).card := by
    intro b hb
    simp only [Acl, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbW, hbAm⟩ := hb
    refine Finset.card_le_card_of_injOn (fun n : ℕ => n / Wn) ?_ ?_
    · intro n hn
      have hn' : n ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn
      simp only [Sbig, S, Finset.mem_filter, Finset.mem_Icc] at hn'
      obtain ⟨⟨⟨⟨hn1, hnN⟩, hnP⟩, hnW⟩, hnb⟩ := hn'
      have hnW' : Wn < n := by omega
      have hm1 : 1 ≤ n / Wn := by
        have hpos : 0 < n / Wn := Nat.div_pos (by omega : Wn ≤ n) hWnpos
        omega
      have hmQ : n / Wn ≤ Q := by
        rw [hQdef]; exact Nat.div_le_div_right hnN
      have hnEq : n = Wn * (n / Wn) + b := by
        rw [← hnb]
        exact (Nat.div_add_mod n Wn).symm
      have hgood : Good (WW J w * (((n / Wn : ℕ) : ℤ)) + (b : ℤ)) := by
        have heq : WW J w * (((n / Wn : ℕ) : ℤ)) + (b : ℤ) = (n : ℤ) := by
          rw [← hWnZ]
          exact_mod_cast hnEq.symm
        rw [heq]
        exact dms_good_of_pstar hnP
      have hmem : n / Wn ∈ (Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ))) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmQ⟩, hgood⟩
      simpa using hmem
    · intro n1 hn1 n2 hn2 hEq
      have hn1' : n1 ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn1
      have hn2' : n2 ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn2
      simp only [Sbig, S, Finset.mem_filter] at hn1' hn2'
      have hb1 : n1 % Wn = b := hn1'.2
      have hb2 : n2 % Wn = b := hn2'.2
      have e1 : n1 = Wn * (n1 / Wn) + b := by
        rw [← hb1]
        exact (Nat.div_add_mod n1 Wn).symm
      have e2 : n2 = Wn * (n2 / Wn) + b := by
        rw [← hb2]
        exact (Nat.div_add_mod n2 Wn).symm
      rw [e1, e2]
      have hEq' : n1 / Wn = n2 / Wn := hEq
      rw [hEq']
  have hAcl_card : Acl.card ≤ Wn := by
    have hsubA : Acl ⊆ Finset.range Wn := by
      intro b hb; simp only [Acl, Finset.mem_filter] at hb; exact hb.1
    calc Acl.card ≤ (Finset.range Wn).card := Finset.card_le_card hsubA
      _ = Wn := Finset.card_range Wn
  have hconstnn : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
      Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) := mul_nonneg hC1nn hlwpowpos.le
    exact div_nonneg (mul_nonneg h1 hQposR.le) hlogQpowpos.le
  have hpoint : ∀ b ∈ Acl,
      ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    intro b hb
    simp only [Acl, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbW, hbAm⟩ := hb
    have h1 : ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        (((Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ)))).card : ℝ) := by
      exact_mod_cast hfiber_le b (by simp only [Acl, Finset.mem_filter, Finset.mem_range]; exact ⟨hbW, hbAm⟩)
    have hb0Z : (0 : ℤ) ≤ (b : ℤ) := by positivity
    have hbBW : (b : ℤ) < WW J w := by
      have h1' : (b : ℤ) < (Wn : ℤ) := by exact_mod_cast hbW
      rwa [hWnZ] at h1'
    have h2 := dms_good_count_class_le J w hJ hw K hKpos hmassJ (b : ℤ) hb0Z hbBW hbAm Q hQ2
    exact le_trans h1 (by simpa only [hC1def] using h2)
  have hsum_big : (Sbig.card : ℝ) ≤
      (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [hbigcard, Nat.cast_sum]
    have hsum_le : ∑ b ∈ Acl,
        ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        ∑ b ∈ Acl, (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hpoint
    have hsum_const : ∑ b ∈ Acl, (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) =
        (Acl.card : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ b ∈ Acl, ((Sbig.filter (fun n => n % Wn = b)).card : ℝ)
        ≤ (Acl.card : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by rw [← hsum_const]; exact hsum_le
      _ ≤ (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAcl_card) hconstnn
  have hNleQ2 : N ≤ Q * Q := by
    have h1 : Q + 1 ≤ 2 * Q := by omega
    have h2 : Wn * (Q + 1) ≤ Wn * (2 * Q) := Nat.mul_le_mul_left Wn h1
    have h3 : Wn * (2 * Q) = 2 * Wn * Q := by ring
    have h5 : 2 * Wn * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ2Wn
    calc N ≤ Wn * (Q + 1) := hNle
      _ ≤ Wn * (2 * Q) := h2
      _ = 2 * Wn * Q := h3
      _ ≤ Q * Q := h5
  have hNleQ2R : (N : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hNleQ2
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((Q : ℝ) ^ 2) :=
      Real.log_le_log hNpos (by simpa [pow_two] using hNleQ2R)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogQ_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Q : ℝ) := by linarith
  have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hpow_ge : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) ≤
      Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hhalfpos.le hlogQ_ge (by norm_num)
  have hhalf_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hinvQ : 1 / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hlogNpos.le]
      exact hpow_ge
    have h2 : 1 / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        1 / ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) :=
      one_div_le_one_div_of_le (mul_pos hhalf_pow_pos hlogNpowpos) h1
    have h3 : 1 / ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have e : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [e, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_inv_rev,
        inv_inv, div_eq_mul_inv]
      ring
    rw [h3] at h2
    exact h2
  have hWnQ_le : (Wn : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have h1 : Wn * Q ≤ N := by
      have h2 := Nat.div_mul_le_self N Wn
      rw [hQdef]; simpa [mul_comm] using h2
    exact_mod_cast h1
  have hmain : (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) ≤
      C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
        Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hstep1 : (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) =
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      field_simp
    have hstep2 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      apply div_le_div_of_nonneg_right _ hlogQpowpos.le
      have hcoef : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) := mul_nonneg hC1nn hlwpowpos.le
      exact mul_le_mul_of_nonneg_left hWnQ_le hcoef
    have hstep3 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
          ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [div_eq_mul_inv]
      have h' : (Real.log (Q : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (N : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        simpa only [one_div, one_mul, div_eq_mul_inv] using hinvQ
      have hcoef : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) :=
        mul_nonneg (mul_nonneg hC1nn hlwpowpos.le) hNpos.le
      have hres := mul_le_mul_of_nonneg_left h' hcoef
      simpa only [div_eq_mul_inv, mul_assoc] using hres
    have hstep4 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
          ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) =
        C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
          Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      field_simp
    calc (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2))
        = (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hstep1
      _ ≤ (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hstep2
      _ ≤ (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
            ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := hstep3
      _ = C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := hstep4
  have hsix_le : 6 * (Wn : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hnat : (6 * Wn) ^ 2 ≤ N := by
      have h2 : 36 * Wn * Wn + 2 ≤ N := hN36
      have h3 : (6 * Wn) ^ 2 = 36 * Wn * Wn := by ring
      rw [h3]; omega
    have hsq : (6 * (Wn : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hnat
    exact Real.le_sqrt_of_sq_le hsq
  have hsmall_le : (Wn : ℝ) ≤
      Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hlog_le := dms_log_pow_le_sqrt (N := N) (by omega : 1 ≤ N)
    have h1 : Real.sqrt (N : ℝ) / 6 ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [le_div_iff₀ hlogNpowpos]
      have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (div_nonneg hsqrt_nn (by norm_num : (0 : ℝ) ≤ 6))
      have hval : Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ)) = (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        calc Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ))
            = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
          _ = (N : ℝ) := hsq
      calc Real.sqrt (N : ℝ) / 6 * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)
          ≤ Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ)) := hmul
        _ = (N : ℝ) := hval
    have h2 : (Wn : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have h3 := hsix_le
      have h4 := h1
      linarith
    have hlw_ge1 : 1 ≤ Real.log w ^ ((3 : ℝ) / 2) := by
      have h10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
      have hlog10 : 1 ≤ Real.log (10 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 10)]
        linarith [Real.exp_one_lt_d9]
      have hlogw : 1 ≤ Real.log w := le_trans hlog10 (Real.log_le_log (by norm_num) h10)
      calc (1 : ℝ) = (1 : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.one_rpow]
        _ ≤ Real.log w ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hlogw (by norm_num)
    have hA_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg hNpos.le hlogNpowpos.le
    calc (Wn : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := h2
      _ = 1 * ((N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ Real.log w ^ ((3 : ℝ) / 2) * ((N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hlw_ge1 hA_nn
      _ = Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have htotal : (S.card : ℝ) ≤ (Wn : ℝ) + (Sbig.card : ℝ) := by
    have hsplitN : S.card = (S.filter (fun n => n ≤ Wn)).card + Sbig.card := by
      simpa [Sbig] using hsplit.symm
    rw [hsplitN, Nat.cast_add]
    have hsmallR : ((S.filter (fun n => n ≤ Wn)).card : ℝ) ≤ (Wn : ℝ) := by
      exact_mod_cast hsmall
    linarith
  have hC0eq : (1 : ℝ) + C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) = C0 := by rw [hC0def]; ring
  have hfinal : (S.card : ℝ) ≤
      C0 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (S.card : ℝ) ≤ (Wn : ℝ) + (Sbig.card : ℝ) := htotal
      _ ≤ (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) +
            C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
              Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
          add_le_add hsmall_le (le_trans hsum_big hmain)
      _ = C0 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← hC0eq]; ring
  rw [hcountS]
  exact hfinal

/- The relative transference argument is kept local to this helper: the four
   auxiliary functions are local `let`s, not new declarations. -/
private theorem dms_relative_progressions (δ K : ℝ) (hδ : 0 < δ) (hK : 1 ≤ K) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ f ν : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      δ*p ≤ ∑ x, f x →
      (∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ K) →
      (∀ i, ‖normalizedDFT (fun x => (ν x:ℂ)) i - (if i=0 then 1 else 0)‖ ≤ τ) →
      c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
  have dense_set_pairs (δ : ℝ) (hδ : 0 < δ) :
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
        ∀ A : Finset (ZMod p), δ*p ≤ A.card →
        c*(p:ℝ)^2 ≤ ((Finset.univ.filter (fun v : ZMod p × ZMod p =>
          v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)).card : ℝ) := by
    let K := max 1 (cornersTheoremBound ((δ/2)/3))
    have hk : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hkr : (0:ℝ) < K := by exact_mod_cast hk
    refine ⟨δ/(2*(K:ℝ)^2),by positivity,K,?_⟩
    intro p inst hK A hA
    let T := ZMod p × ZMod p
    let w (v : T) (i : ℕ) : ZMod p := v.1 + i*v.2
    let S (v : T) := (range K).filter (fun i => w v i ∈ A)
    let G := univ.filter (fun v : T => δ/2*K ≤ ((S v).card:ℝ))
    let P := univ.filter (fun v : T => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
    have htot : ∑ v : T, (S v).card = K*A.card*p := by
      simp only [S,card_filter]
      rw [sum_comm]
      have he (i : ℕ) : ∑ v : T, (if w v i ∈ A then 1 else 0 : ℕ) = A.card*p := by
        rw [Fintype.sum_prod_type]
        rw [sum_comm]
        have he' (d : ZMod p) : (∑ a : ZMod p, if a+(i:ZMod p)*d ∈ A then 1 else 0 : ℕ) = A.card := by
          calc _ = ∑ a : ZMod p, if a ∈ A then 1 else 0 :=
                 Equiv.sum_comp (Equiv.addRight ((i:ZMod p)*d)) _
               _ = _ := by simp
        simp only [w, he',sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        exact Nat.mul_comm _ _
      simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      ring
    have hG : δ/2*(p:ℝ)^2 ≤ G.card := by
      have hu (v : T) : ((S v).card:ℝ) ≤ (if v ∈ G then (K:ℝ) else 0) + δ/2*K := by
        split_ifs with h
        · have hS : (S v).card ≤ K := (card_filter_le _ _).trans_eq (card_range _)
          linarith [show ((S v).card:ℝ) ≤ K by exact_mod_cast hS, mul_nonneg hδ.le hkr.le]
        · have h' : ¬ δ/2*K ≤ ((S v).card:ℝ) := by simpa [G] using h
          linarith
      have H := sum_le_sum (s:=univ) (fun v _ => hu v)
      have heq : ∑ v : T, ((S v).card:ℝ) = (K:ℝ)*A.card*p := by exact_mod_cast htot
      rw [heq,sum_add_distrib] at H
      simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
      apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ hkr
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hkr.le) (show 0 ≤ (p:ℝ) by positivity)
      simp only [T,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
      nlinarith [H]
    have hex (v : {v // v ∈ G}) : ∃ i j : Fin K, i ≠ j ∧
        (w v i,w v j) ∈ P := by
      have hn := roth_3ap_theorem_nat (δ/2) (by positivity) (le_max_right 1 _) (S v)
        (filter_subset _ _) (mem_filter.mp v.property).2
      unfold ThreeAPFree at hn
      push_neg at hn
      obtain ⟨i,hi,j,hj,l,hl,heq,hne⟩ := hn
      obtain ⟨hiK,hiA⟩ := mem_filter.mp hi
      obtain ⟨hjK,hjA⟩ := mem_filter.mp hj
      obtain ⟨_,hlA⟩ := mem_filter.mp hl
      refine ⟨⟨i,mem_range.mp hiK⟩,⟨j,mem_range.mp hjK⟩,fun h => hne (congrArg Fin.val h),mem_filter.mpr ⟨mem_univ _,hiA,hjA,?_⟩⟩
      have hcast : (i:ZMod p) + l = (j:ZMod p) + j := by simpa using congrArg (fun t : ℕ => (t:ZMod p)) heq
      have h : 2*w v j - w v i = w v l := by dsimp [w]; linear_combination -v.val.2 * hcast
      rwa [h]
    choose i j hij hmem using hex
    let E (v : {v // v ∈ G}) : {v // v ∈ P} × (Fin K × Fin K) :=
      (⟨(w v (i v), w v (j v)),hmem v⟩,i v,j v)
    have hE : Function.Injective E := by
      intro v v' hv
      have hi : i v = i v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.1) hv
      have hj : j v = j v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.2) hv
      have h1 : w v (i v) = w v' (i v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.1) hv
      have h2 : w v (j v) = w v' (j v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.2) hv
      rw [← hi] at h1; rw [← hj] at h2
      have hne : ((i v:ℕ):ZMod p) ≠ ((j v:ℕ):ZMod p) := by
        intro h
        apply hij v
        apply Fin.ext
        simpa [ZMod.val_natCast_of_lt ((i v).isLt.trans_le hK),ZMod.val_natCast_of_lt ((j v).isLt.trans_le hK)] using congrArg ZMod.val h
      have hprod : (((i v:ℕ):ZMod p) - ((j v:ℕ):ZMod p))*(v.val.2-v'.val.2) = 0 := by
        dsimp [w] at h1 h2
        linear_combination h1-h2
      have hd := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
      apply Subtype.ext
      apply Prod.ext _ hd
      dsimp [w] at h1
      rw [hd] at h1
      exact add_right_cancel h1
    have hcard := Fintype.card_le_of_injective E hE
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hcard
    have hc : (G.card:ℝ) ≤ (P.card:ℝ)*((K:ℝ)*K) := by exact_mod_cast hcard
    change _ ≤ (P.card:ℝ)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have dense_weighted_progressions (δ : ℝ) (hδ : 0 < δ) :
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
        ∀ f : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → δ*p ≤ ∑ x, f x →
        c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
    obtain ⟨c,hc,K,H⟩ := dense_set_pairs (δ/2) (by positivity)
    refine ⟨c*(δ/2)^3,by positivity,K,?_⟩
    intro p inst hp f hf hav
    let A := univ.filter (fun x => δ/2 ≤ f x)
    have hA : δ/2*(p:ℝ) ≤ A.card := by
      have hu x : f x ≤ (if x ∈ A then 1 else 0 : ℝ)+δ/2 := by
        by_cases h : x ∈ A
        · rw [if_pos h]; linarith [(hf x).2]
        · rw [if_neg h]; have h' : ¬ δ/2 ≤ f x := by simpa [A] using h
          linarith
      have hh := sum_le_sum (s:=univ) (fun x _ => hu x)
      rw [sum_add_distrib] at hh
      simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_one] at hh
      linarith
    have hpair := H p hp A hA
    let P := univ.filter (fun v : ZMod p × ZMod p => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
    let F (v : ZMod p × ZMod p) := f v.1*f v.2*f (2*v.2-v.1)
    have hsum : (δ/2)^3*P.card ≤ ∑ v, F v := by
      calc _ = ∑ _v ∈ P, (δ/2)^3 := by simp [mul_comm]
           _ ≤ ∑ v ∈ P, F v := by
             apply sum_le_sum
             intro v hv
             obtain ⟨hx,hy,hz⟩ := (mem_filter.mp hv).2
             have h1 := (mem_filter.mp hx).2
             have h2 := (mem_filter.mp hy).2
             have h3 := (mem_filter.mp hz).2
             dsimp [F]
             rw [pow_succ,sq]
             exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hf _).1) h3 (by positivity) (mul_nonneg (hf _).1 (hf _).1)
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
             mul_nonneg (mul_nonneg (hf _).1 (hf _).1) (hf _).1)
    change c*(p:ℝ)^2 ≤ P.card at hpair
    rw [Fintype.sum_prod_type] at hsum
    dsimp [F] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hpair (show 0 ≤ (δ/2)^3 by positivity)]
  have half_product_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      Real.sqrt a*b*c ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
    let v := max a (max b c)
    have ha' : a ≤ v := le_max_left _ _
    have hb' : b ≤ v := (le_max_left b c).trans (le_max_right _ _)
    have hc' : c ≤ v := (le_max_right b c).trans (le_max_right _ _)
    have hv := ha.trans ha'
    have hmax : v^((5:ℝ)/2) ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
      have hvals : v = a ∨ v = b ∨ v = c := by
        dsimp [v]
        rcases le_total b c with h|h
        · rw [max_eq_right h]
          rcases le_total a c with h|h
          · exact Or.inr (Or.inr (max_eq_right h))
          · exact Or.inl (max_eq_left h)
        · rw [max_eq_left h]
          rcases le_total a b with h|h
          · exact Or.inr (Or.inl (max_eq_right h))
          · exact Or.inl (max_eq_left h)
      rcases hvals with h|h|h <;> rw [h] <;> linarith [Real.rpow_nonneg ha ((5:ℝ)/2),Real.rpow_nonneg hb ((5:ℝ)/2),Real.rpow_nonneg hc ((5:ℝ)/2)]
    calc _ ≤ Real.sqrt v*v*v := by gcongr
         _ = v^((5:ℝ)/2) := by
           rw [show (5:ℝ)/2 = 1/2+2 by norm_num, Real.rpow_add_of_nonneg hv (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_two]; ring
         _ ≤ _ := hmax
  let ft {p : ℕ} [NeZero p] (f : ZMod p → ℝ) := normalizedDFT (fun x => (f x:ℂ))
  let avg {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := (p:ℝ)⁻¹ * ∑ x, f x
  let convR {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
    (p:ℝ)⁻¹ * ∑ y, f y * g (x-y)
  let tri {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ :=
    (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ x, ∑ y, f x*f y*f (2*y-x))
  have ft_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ft f 0 = (avg f : ℝ) := by
    unfold ft normalizedDFT avg
    rw [ZMod.dft_apply_zero]
    push_cast
    ring
  have ft_norm {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (ξ : ZMod p) :
      ‖ft f ξ‖ ≤ avg f := by
    have hh := fhat_norm_le_mean p (fun n : ℕ => f n) (fun n => hf _) ξ.val
    rw [fhat_eq_normalizedDFT] at hh
    simp only [ZMod.natCast_zmod_val] at hh
    convert hh using 1
    unfold avg
    rw [← sum_zmod_val (fun n : ℕ => f n)]
    simp
  have ft_invert {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) :
      (f x:ℂ) = ∑ ξ, ft f ξ * ZMod.stdAddChar (x*ξ) := by
    let F (y : ZMod p) : ℂ := f y
    have hi := congrFun (ZMod.dft_dft F) (-x)
    rw [ZMod.dft_apply] at hi
    simp only [neg_neg,smul_eq_mul] at hi
    have hx (j : ZMod p) : -(j * -x) = x*j := by ring
    simp_rw [hx] at hi
    unfold ft normalizedDFT
    calc (f x : ℂ) = (p:ℂ)⁻¹ * ((p:ℂ) * F x) := by simp [F,show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
         _ = _ := by
           rw [← hi,mul_sum]
           apply sum_congr rfl
           intro i _
           dsimp [F]
           ring
  have ft_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (ξ : ZMod p) :
      ft (convR f g) ξ = ft f ξ * ft g ξ := by
    have h : (fun x => (convR f g x:ℂ)) = cyclicConv (fun x => (f x:ℂ)) (fun x => (g x:ℂ)) := by
      funext x; simp [convR,cyclicConv]
    unfold ft
    rw [h, normalizedDFT_conv]
  have tri_fourier {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
      (tri f:ℂ) = ∑ ξ, (ft f ξ)^2 * ft f (-2*ξ) := by
    let c (t : ZMod p) : ℂ := ZMod.stdAddChar t
    have hc (ξ x y : ZMod p) : c ((2*y-x)*ξ) = c (-(x*ξ))*c (-(y*(-2*ξ))) := by
      unfold c
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have hft (ξ : ZMod p) : ∑ x, (f x:ℂ)*c (-(x*ξ)) = (p:ℂ) * ft f ξ := by
      unfold c ft normalizedDFT
      rw [ZMod.dft_apply]
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p),one_mul]
      exact sum_congr rfl fun x _ => mul_comm _ _
    have ht (x y : ZMod p) : (f (2*y-x):ℂ) = ∑ ξ, ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ)))) := by
      rw [ft_invert f (2*y-x)]
      exact sum_congr rfl fun ξ _ => congrArg (ft f ξ * ·) (hc ξ x y)
    unfold tri
    push_cast
    simp_rw [ht,mul_sum]
    have swap (u : ZMod p → ZMod p → ZMod p → ℂ) :
        ∑ x, ∑ y, ∑ ξ, u x y ξ = ∑ ξ, ∑ x, ∑ y, u x y ξ := by
      calc _ = ∑ x, ∑ ξ, ∑ y, u x y ξ := sum_congr rfl fun x _ => sum_comm
           _ = _ := sum_comm
    rw [swap]
    apply sum_congr rfl
    intro ξ _
    have he (x y : ZMod p) :
        (p:ℂ)⁻¹*((p:ℂ)⁻¹*((f x:ℂ)*f y * (ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ))))))) =
        (p:ℂ)⁻¹*((p:ℂ)⁻¹*ft f ξ)*((f x:ℂ)*c (-(x*ξ)))*((f y:ℂ)*c (-(y*(-2*ξ)))) := by ring
    simp_rw [he,← mul_sum]
    rw [← sum_mul,← mul_sum,hft,hft]
    field_simp [show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
  have convolution_nonneg {p : ℕ} [NeZero p] {f g : ZMod p → ℝ}
      (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod p) : 0 ≤ convR f g x :=
    mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (hf _) (hg _))
  have convolution_mono {p : ℕ} [NeZero p] {f g b : ZMod p → ℝ}
      (h : ∀ x, f x ≤ g x) (hb : ∀ x, 0 ≤ b x) (x : ZMod p) : convR f b x ≤ convR g b x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h _) (hb _)) (by positivity)
  have fourier_approx_upper {p : ℕ} [NeZero p] (ν b : ZMod p → ℝ) {η L : ℝ} (hη : 0 ≤ η)
      (hm : avg b = 1) (hE : ∑ ξ, ‖ft b ξ‖^2 ≤ L)
      (hν : ∀ ξ, ‖ft ν ξ - (if ξ=0 then 1 else 0)‖ ≤ η) (x : ZMod p) :
      convR (convR ν b) b x ≤ 1 + η*L := by
    let ch (ξ : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)
    have hi := ft_invert (convR (convR ν b) b) x
    simp only [ft_conv] at hi
    have hzero : ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ = 1 := by
      simp [ch,ft_zero,hm]
    have he : (convR (convR ν b) b x:ℂ)-1 = ∑ ξ, (ft ν ξ-(if ξ=0 then 1 else 0)) * ft b ξ^2 * ch ξ := by
      calc
       _ = (∑ ξ, ft ν ξ * ft b ξ * ft b ξ * ch ξ) - ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ := congrArg₂ (· - ·) hi hzero.symm
       _ = _ := ?_
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro ξ _
      dsimp [ch]
      ring
    have hnorm : ‖(convR (convR ν b) b x:ℂ)-1‖ ≤ η*L := by
      rw [he]
      calc _ ≤ _ := norm_sum_le _ _
           _ ≤ ∑ ξ, η*‖ft b ξ‖^2 := by
             apply sum_le_sum
             intro ξ _
             simp only [norm_mul,norm_pow,ch,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
             exact mul_le_mul_of_nonneg_right (hν _) (sq_nonneg _)
           _ ≤ _ := by rw [← mul_sum]; gcongr
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hnorm
    linarith [(abs_le.mp hnorm).2]
  have smoothing_error {p : ℕ} [Fact p.Prime] (hp : 2 < p)
      (f b : ZMod p → ℝ) {t K : ℝ} (ht : 0 ≤ t)
      (hm : ∀ i, ‖ft b i‖ ≤ 1)
      (hs : ∀ i, ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2)
      (hK : ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K) :
      |tri f - tri (convR (convR f b) b)| ≤ 18*t*K := by
    let F := ft f
    let g := convR (convR f b) b
    let G := ft g
    have hG i : G i = F i*(ft b i)^2 := by dsimp [G,g,F]; rw [ft_conv,ft_conv]; ring
    have hm2 i : ‖(ft b i)^2‖ ≤ 1 := by simpa only [norm_pow,one_pow] using
      (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
    have hle i : ‖G i‖ ≤ ‖F i‖ := by rw [hG,norm_mul]; simpa using mul_le_mul_of_nonneg_left (hm2 i) (norm_nonneg (F i))
    have hsmall i : ‖F i-G i‖ ≤ t^2 := by rw [hG,← mul_one_sub,norm_mul]; exact hs i
    have hdiff i : ‖F i-G i‖ ≤ 2*‖F i‖ := (norm_sub_le _ _).trans (by linarith [hle i])
    have hsqrt i : ‖F i-G i‖ ≤ 2*t*Real.sqrt ‖F i‖ := by
      let d := ‖F i-G i‖
      have h1 : d*d ≤ t^2*(2*‖F i‖) := mul_le_mul (hsmall i) (hdiff i) (norm_nonneg _) (sq_nonneg _)
      have h2 : (2*t*Real.sqrt ‖F i‖)^2 = 4*t^2*‖F i‖ := by rw [mul_pow,Real.sq_sqrt]; ring; positivity
      have h3 : d^2 ≤ (2*t*Real.sqrt ‖F i‖)^2 := by rw [h2]; nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg (F i))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3
    let A i := ‖F i‖^((5:ℝ)/2)
    have he (i j : ZMod p) : ‖F i^2*F j-G i^2*G j‖ ≤ 6*t*(2*A i+A j) := by
      have hi := half_product_bound (norm_nonneg (F i)) (norm_nonneg (F i)) (norm_nonneg (F j))
      have hj := half_product_bound (norm_nonneg (F j)) (norm_nonneg (F i)) (norm_nonneg (F i))
      change Real.sqrt ‖F i‖ * ‖F i‖ * ‖F j‖ ≤ A i + A i + A j at hi
      change Real.sqrt ‖F j‖ * ‖F i‖ * ‖F i‖ ≤ A j + A i + A i at hj
      have u : ‖(F i-G i)*F i*F j‖ ≤ 2*t*(2*A i+A j) := by
        simp only [norm_mul]
        calc _ ≤ (2*t*Real.sqrt ‖F i‖)*‖F i‖*‖F j‖ := by gcongr; exact hsqrt _
             _ = (2*t)*(Real.sqrt ‖F i‖*‖F i‖*‖F j‖) := by ring
             _ ≤ _ := by gcongr; linarith
      have v : ‖(F i-G i)*G i*F j‖ ≤ 2*t*(2*A i+A j) := by
        refine le_trans ?_ u
        simp only [norm_mul]; gcongr; exact hle _
      have w : ‖(F j-G j)*G i*G i‖ ≤ 2*t*(2*A i+A j) := by
        simp only [norm_mul]
        calc _ ≤ (2*t*Real.sqrt ‖F j‖)*‖F i‖*‖F i‖ := by gcongr <;> first | apply hsqrt | apply hle
             _ = (2*t)*(Real.sqrt ‖F j‖*‖F i‖*‖F i‖) := by ring
             _ ≤ _ := by gcongr; linarith
      rw [show F i^2*F j-G i^2*G j = (F i-G i)*F i*F j + (F i-G i)*G i*F j + (F j-G j)*G i*G i by ring]
      linarith [norm_add_le ((F i-G i)*F i*F j) ((F i-G i)*G i*F j),
        norm_add_le ((F i-G i)*F i*F j+(F i-G i)*G i*F j) ((F j-G j)*G i*G i)]
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]; change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    have hperm : ∑ i, A (-2*i) = ∑ i, A i := Equiv.sum_comp (Equiv.mulLeft₀ (-2:ZMod p) h2) A
    have H : ‖(tri f:ℂ)-(tri g:ℂ)‖ ≤ 18*t*K := by
      rw [tri_fourier,tri_fourier,← sum_sub_distrib]
      calc _ ≤ _ := norm_sum_le _ _
           _ ≤ ∑ i, 6*t*(2*A i + A (-2*i)) := sum_le_sum fun i _ => he i _
           _ = (6*t)*(2*(∑ i,A i)+∑ i,A i) := by rw [← mul_sum,sum_add_distrib,← mul_sum,hperm]
           _ ≤ _ := by change (∑ i,A i) ≤ K at hK; nlinarith [mul_le_mul_of_nonneg_left hK ht]
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using H
  obtain ⟨c,hc,p₀,H⟩ := dense_weighted_progressions (δ/2) (by positivity)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let t := c/(18*K)
  have ht : 0 < t := by dsimp [t]; positivity
  let s := t^2/2
  have hs : 0 < s := by dsimp [s]; positivity
  let η := min (1/4:ℝ) (t^2/120)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  let k := ⌈K/s^((5:ℝ)/2)⌉₊
  obtain ⟨C,HC⟩ := paper_smooth_cutoff_input k η hη hη'
  let L := 1+((C:ℝ)^2/(η/2)^k)^2
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨c,L⁻¹,hc,inv_pos.mpr hL0,max p₀ 3,?_⟩
  intro p inst hp f ν hf hd hF hν
  change ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K at hF
  change ∀ i, ‖ft ν i - (if i=0 then 1 else 0)‖ ≤ L⁻¹ at hν
  have hp3 : 2 < p := by omega
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hτ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hν0 := hν 0
  rw [if_pos rfl, ft_zero] at hν0
  simp only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hν0
  have hav : avg f ≤ 2 := by
    have hh : avg f ≤ avg ν := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (hf x).2) (by positivity)
    linarith [(abs_le.mp hν0).2]
  let S := univ.filter (fun i : ZMod p => s ≤ ‖ft f i‖)
  let Ω := S.image ZMod.val
  have hΩ : Ω ⊆ range p := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr i.val_lt
  have hSc : (S.card:ℝ)*s^((5:ℝ)/2) ≤ K := by
    calc _ = ∑ _i ∈ S,s^((5:ℝ)/2) := by simp
         _ ≤ ∑ i ∈ S,‖ft f i‖^((5:ℝ)/2) := sum_le_sum fun i hi =>
           Real.rpow_le_rpow hs.le (mem_filter.mp hi).2 (by norm_num)
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hF
  have hΩc : Ω.card ≤ k := by
    refine card_image_le.trans ?_
    exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr hSc).trans (Nat.le_ceil _)
  obtain ⟨χ,hχ,hC⟩ := HC p (by omega) Ω hΩ hΩc
  let b (x : ZMod p) := (chiNorm p χ)⁻¹*χ x.val
  have hχ0 := chiNorm_pos hη hχ
  have hb x : 0 ≤ b x := mul_nonneg (inv_nonneg.mpr hχ0.le) (hχ.1 _)
  have hbm : avg b = 1 := by
    unfold avg b
    rw [← mul_sum,sum_zmod_val (fun n => χ (n:ℤ))]
    change (p:ℝ)⁻¹*((chiNorm p χ)⁻¹*_) = 1
    rw [mul_left_comm,← chiNorm,inv_mul_cancel₀ hχ0.ne']
  have hbF i : ft b i = fhat p (fun n => χ n) i.val / (chiNorm p χ : ℂ) := by
    have he := fhat_eq_normalizedDFT p (fun n => (chiNorm p χ)⁻¹*χ n) i.val
    rw [ZMod.natCast_zmod_val] at he
    change fhat p _ i.val = ft b i at he
    rw [← he]
    rw [fhat_real_smul]; push_cast; simp [div_eq_inv_mul]
  have hbm1 i : ‖ft b i‖ ≤ 1 := (ft_norm b hb i).trans_eq hbm
  have boundb x : b x ≤ (C:ℝ)^2/(η/2)^k := by
    have hden : (η/2)^k ≤ chiNorm p χ :=
      (pow_le_pow_of_le_one (by positivity) (by linarith) hΩc).trans hχ.2.2.2.2.2
    dsimp [b]; rw [inv_mul_eq_div]
    exact div_le_div₀ (by positivity) ((le_abs_self _).trans (fourierComplexity_abs_le hC _)) (by positivity) hden
  have hE : ∑ i, ‖ft b i‖^2 ≤ L := by
    have hh := normalized_parseval (fun x : ZMod p => (b x:ℂ))
    change ∑ x, ‖(b x:ℂ)‖^2 = (p:ℝ)*∑ i, ‖ft b i‖^2 at hh
    let U := (C:ℝ)^2/(η/2)^k
    have hv : ∑ x, ‖(b x:ℂ)‖^2 ≤ ∑ _x : ZMod p, U^2 := by
      apply sum_le_sum
      intro x _
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb x)]
      exact pow_le_pow_left₀ (hb x) (boundb x) 2
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hv
    rw [hh] at hv
    exact (le_of_mul_le_mul_left hv hp0).trans (by dsimp [L,U]; linarith)
  have hdef i : ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2 := by
    by_cases hi : i ∈ S
    · have h1 := chi_fourier_defect (N:=p) (by omega) hη (by linarith) hχ (mem_image_of_mem ZMod.val hi)
      rw [← hbF] at h1
      have hplus : ‖1+ft b i‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hbm1 i])
      rw [show (1:ℂ)-ft b i^2 = (1-ft b i)*(1+ft b i) by ring,norm_mul]
      have hηt := min_le_right (1/4:ℝ) (t^2/120)
      change η ≤ t^2/120 at hηt
      have hFn := (ft_norm f (fun x => (hf x).1) i).trans hav
      nlinarith [mul_le_mul h1 hplus (norm_nonneg _) (by positivity : 0 ≤ 30*η),
        mul_le_mul_of_nonneg_right hFn (mul_nonneg (norm_nonneg (1-ft b i)) (norm_nonneg (1+ft b i)))]
    · have hi' : ‖ft f i‖ ≤ s := by simpa [S,not_le] using (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
      have h2 : ‖1-ft b i^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hbm1 i) 2])
      exact (mul_le_mul hi' h2 (norm_nonneg _) hs.le).trans (by dsimp [s]; linarith)
  let g := convR (convR f b) b
  have hg x : 0 ≤ g x := convolution_nonneg (convolution_nonneg (fun x => (hf x).1) hb) hb x
  have hg2 x : g x ≤ 2 := by
    have h := fourier_approx_upper ν b (inv_nonneg.mpr hL0.le) hbm hE hν x
    rw [inv_mul_cancel₀ hL0.ne'] at h
    exact (convolution_mono (convolution_mono (fun x => (hf x).2) hb) hb x).trans (by linarith)
  have hag : avg g = avg f := by
    have h : ft g 0 = ft f 0 := by dsimp [g]; rw [ft_conv,ft_conv,ft_zero b,hbm]; simp
    simpa only [ft_zero,Complex.ofReal_inj] using h
  have hdg : δ/2*p ≤ ∑ x, g x/2 := by
    unfold avg at hag
    have eq := mul_left_cancel₀ (inv_ne_zero hp0.ne') hag
    rw [← sum_div,eq]; linarith
  have hmain := H p (by omega) (fun x => g x/2) (fun x => ⟨div_nonneg (hg x) (by norm_num), by linarith [hg2 x]⟩) hdg
  have hmain' : 8*c ≤ tri g := by
    have eq (x y : ZMod p) : g x/2*(g y/2)*(g (2*y-x)/2) = (g x*g y*g (2*y-x))/8 := by ring
    simp_rw [eq,← sum_div] at hmain
    unfold tri
    rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith
  have herr := smoothing_error hp3 f b ht.le hbm1 hdef hF
  have htc : 18*t*K = c := by dsimp [t]; field_simp
  rw [htc] at herr
  change |tri f - tri g| ≤ c at herr
  have hfin : c ≤ tri f := by linarith [(abs_le.mp herr).1]
  unfold tri at hfin
  rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hfin
  nlinarith

set_option maxHeartbeats 1000000 in
/-- LEAF: page 17, proof of Theorem 1.3, last paragraph. For the weight
`g = δ₂ (log N)^(3/2) (log w)^(-3/2) 1_{A_B ∩ (N/3, 2N/3)}` and the majorant
`ν = β 1_[1,N]` of Proposition 4.1, extended periodically to `ℤ_N`, the conditions (5.3) to
(5.6) of Green and Tao, Restriction theory of the Selberg sieve, Proposition 5.1, hold: (5.3)
from Proposition 4.1, (5.6) from Proposition 3.3, (5.5) from properties (i) to (v) of `β`, and
(5.4) from display (4.6). That proposition then yields, for `N` in `𝒩'`, a nontrivial three
term progression of `ℤ_N` inside `A_B ∩ (N/3, 2N/3)`. Class HARD: this is the cited transference
principle together with the majorant checks of Section 4. -/
theorem leaf_transference_T13 (A : Set ℕ) (hA : A ⊆ PStar) (δ δ₁ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hδ₁ : 0 < δ₁) :
    ∃ w₂ : ℝ, ∀ w : ℕ, wBig ≤ w → w₂ ≤ w → ∀ B : ℤ, 1 ≤ B → B ≤ WW (⌊10 / δ⌋₊) w →
      Amenable (WW (⌊10 / δ⌋₊) w) B →
      (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
        δ₁ * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
            ((WW (⌊10 / δ⌋₊) w : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
          (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧
              ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW (⌊10 / δ⌋₊) w * m + B} : ℝ)) →
      ∀ X : ℕ, ∃ N a b c : ℕ, X ≤ N ∧
        a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
        N < 3 * a ∧ 3 * a < 2 * N ∧
        N < 3 * b ∧ 3 * b < 2 * N ∧
        N < 3 * c ∧ 3 * c < 2 * N ∧
        a ≠ b ∧ (a : ZMod N) + c = 2 * b := by
  let u : ℝ := 3/2
  obtain ⟨r,hr,Hr⟩ := dms_totient_log_lower
  obtain ⟨C₀,hC₀,HC⟩ := paper_enveloping_domination_input
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let d := (r/2)^u/C
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,hK,HK⟩ := paper_cross_scale_restriction_input ((5:ℝ)/2) (by norm_num)
  obtain ⟨c,τ,hc,hτ,p₀,H⟩ := dms_relative_progressions (δ₁*δ*d/4) (max K 1) (by positivity) (le_max_right _ _)
  obtain ⟨U,hU,HU⟩ := dms_enveloping_fourier_uniform
  have hε : 0 < τ/(2*U) := by positivity
  obtain ⟨w₀,hw₀⟩ := dms_eventual_decay (1/2) _ (by norm_num) hε
  obtain ⟨p₁,hp₁⟩ := dms_eventual_decay (1/5) _ (by norm_num) hε
  refine ⟨max (w₀:ℝ) 3,?_⟩
  intro w hw hw' B hB hBW ham hmass X
  let J := ⌊10/δ⌋₊
  let W := (WW J w).toNat
  let b := B.toNat
  have hJ : 5 ≤ J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast; linarith))
  have hw3 : 3 ≤ w := by exact_mod_cast (le_max_right (w₀:ℝ) 3).trans hw'
  have hw0 : w₀ ≤ w := by exact_mod_cast (le_max_left (w₀:ℝ) 3).trans hw'
  have hWz : 0 < WW J w := ham.1
  have hWe : (W:ℤ) = WW J w := Int.toNat_of_nonneg hWz.le
  have hbe : (b:ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hW : 0 < W := by exact_mod_cast (show (0:ℤ)<W by rw [hWe]; exact hWz)
  have hbW : b ≤ W := by exact_mod_cast (show (b:ℤ)≤W by rw [hWe,hbe]; exact hBW)
  have hBW' : B < WW J w := by
    apply lt_of_le_of_ne hBW
    intro e
    have hdiv : (6:ℤ)^3 ∣ 1 := (ham.2.2.1.isUnit_of_dvd' (e ▸ ham.2.1) ham.2.1).dvd
    norm_num at hdiv
  have hlw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1<w by omega))
  let v := (Nat.totient W:ℝ)/(WW J w:ℝ)
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hWz.le)
  have hrv : r ≤ Real.log w*v := Hr J w hw3
  let E : ℝ := (2*(W+2):ℕ)
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨N₀,H₀⟩ := dms_eventual_log_small u (δ₁*δ*Real.log w^u/(2*E*W)) (by positivity)
  let k := (d/(Real.log w)^u)^3
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N₁,H₁⟩ := dms_eventual_log_small (u*3) (c/(4*W*k)) (by positivity)
  let T := max (max (max p₀ p₁) (2*W+4)) 3
  obtain ⟨N,hNX,hcount⟩ := hmass (max (max (max N₀ N₁) (W*T)) X)
  let L := N/W
  have hL : T ≤ L := (Nat.le_div_iff_mul_le hW).mpr (by rw [Nat.mul_comm]; omega)
  have hL0 : 1 ≤ L := by dsimp [T] at hL; omega
  have hN0 : 1 < N := by
    have := (Nat.mul_div_le N W)
    change W*L ≤ N at this
    dsimp [T] at hL
    nlinarith
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN0)
  obtain ⟨p,hprime,hLp,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  letI : Fact p.Prime := ⟨hprime⟩
  have hNW : W*L ≤ N := Nat.mul_div_le _ _
  have hNW' : N < W*L+W := by dsimp [L]; have := Nat.div_add_mod N W; have := Nat.mod_lt N hW; omega
  have hNL : N ≤ L^2 := by
    have hLW : 2*W+4 ≤ L := by dsimp [T] at hL; omega
    nlinarith [Nat.mul_le_mul_right L hLW]
  have hlogNL : Real.log N ≤ 2*Real.log L := by
    have H := Real.log_le_log (by positivity : 0 < (N:ℝ)) (show (N:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hNL)
    simpa only [Real.log_pow,Nat.cast_ofNat] using H
  have hpW : (p:ℝ)*W ≤ 2*N := by
    exact_mod_cast (show p*W ≤ 2*N by nlinarith [Nat.mul_le_mul_right W hpL])
  have hNWp : N < 2*W*p := by nlinarith [Nat.mul_le_mul_left W hLp]
  let S := (range p).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ N < 3*(W*m+b) ∧
    3*(W*m+b) < 2*N ∧ W*m+b ∈ A)
  have hei : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B} =
      {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+b} := by
    ext n
    simp only [mem_filter, ← hWe,← hbe, ← Nat.cast_mul,← Nat.cast_add,Nat.cast_inj]
  have hcount' : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ S.card+E := by
    change _ ≤ (#{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B}:ℝ) at hcount
    rw [hei,← hWe] at hcount
    push_cast at hcount
    exact hcount.trans (by dsimp only [S,L,E]; exact_mod_cast dms_compression_count A N W b p hW hbW hLp.le)
  let a := d*Real.log N^u/(Real.log w)^u
  have ha : 0 < a := by dsimp [a]; positivity
  let g (n : ℕ) := if n ∈ S then a else 0
  let f (x : ZMod p) := g x.val
  let ν (x : ZMod p) := envelopingBeta w (WW J w) B p x.val
  have hg n : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity
  have hdom (n : ℕ) : g n*C ≤ fW (WW J w) B L n := by
    by_cases hn : n ∈ S
    · obtain ⟨_,hm₁,hm₂,_,_,hmA⟩ := mem_filter.mp hn
      have hpstar := hA hmA
      obtain ⟨hpp,x,y,hxy,hp⟩ := hpstar
      have hy : Good (WW J w*n+B) := by
        rw [← hWe,← hbe,← Nat.cast_mul,← Nat.cast_add]
        refine ⟨by exact_mod_cast hpp.pos,by change (Int.toNat ((W*n+b:ℕ):ℤ)).Prime; simpa only [Int.toNat_natCast] using hpp,x,y,by linarith,0,?_⟩
        simp [hxy]
      have hwin : (L:ℝ)/3 < n ∧ (n:ℝ)<2*L/3 := by
        constructor
        · rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : L<n*3)
        · rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : n*3<2*L)
      rw [show g n = a by simp [g,hn],fW,if_pos ⟨hwin.1,hwin.2,hy⟩]
      exact dms_amplitude_bound rfl hr.le hC rfl hlw hlogNL hv hrv
    · simpa [g,hn] using fW_nonneg (WW J w) B hWz L n
  have hgW n : g n ≤ fW (WW J w) B L n :=
    (by simpa using mul_le_mul_of_nonneg_left hC (hg n) : g n ≤ g n*C).trans (hdom n)
  have hft (h : ℕ → ℝ) (ξ : ZMod p) :
      normalizedDFT (fun x : ZMod p => (h x.val:ℂ)) ξ = fhat p h ξ.val := by
    rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val]
  have hF : ∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ max K 1 := by
    simp only [f,hft]
    rw [sum_zmod_val (fun i => ‖fhat p g i‖^((5:ℝ)/2))]
    exact (HK J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL g hg (fun n _ => hgW n)).trans (le_max_left _ _)
  have hν ξ : ‖normalizedDFT (fun x => (ν x:ℂ)) ξ - (if ξ=0 then 1 else 0)‖ ≤ τ := by
    rw [show normalizedDFT (fun x => (ν x:ℂ)) ξ = _ from hft _ ξ]
    have hh := HU J w hJ hw B (by omega) hBW' ham p (by omega) ξ.val ξ.val_lt
    simp only [ZMod.val_eq_zero] at hh
    refine hh.trans ?_
    have h1 := hw₀ w hw0
    have h2 := hp₁ p (by dsimp [T] at hL; omega)
    rw [le_div_iff₀ (by positivity)] at h1 h2
    convert (show U*((w:ℝ)^(-(1/2:ℝ))+(p:ℝ)^(-(1/5:ℝ))) ≤ τ by linarith) using 1 <;> norm_num
  have hfv x : 0 ≤ f x ∧ f x ≤ ν x := by
    refine ⟨hg _,?_⟩
    have h := HC J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL x.val x.val_lt
    have hβ := envelopingBeta_nonneg w (WW J w) B p x.val
    have hh := mul_le_mul_of_nonneg_left (min_le_left (envelopingBeta w (WW J w) B p x.val) (envelopingCap p)) hC₀.le
    have h' := (hdom x.val).trans (h.trans (hh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hβ)))
    exact le_of_mul_le_mul_right (by simpa [mul_comm,C,ν,f] using h') hC0
  have hfsum : ∑ x, f x = S.card*a := by
    unfold f; rw [sum_zmod_val]; dsimp [g]; rw [← sum_filter]
    have heq : (range p).filter (fun n => n ∈ S) = S :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
    rw [heq]; simp
  have hden : (δ₁*δ*d/4)*(p:ℝ) ≤ ∑ x, f x := by
    rw [hfsum]
    exact dms_sufficient_mass hd hW hlw hlN hδ hδ₁ hpW hcount' (H₀ N (by omega))
  have Hmain := H p (by dsimp [T] at hL; omega) f ν hfv hden hF hν
  have ha3 : a^3 < c*p := by
    have hh := H₁ N (by omega)
    have hea : a^3 = k*Real.log N^(u*3) := by
      rw [show a = (d/Real.log w^u)*Real.log N^u by dsimp [a]; ring, mul_pow,← Real.rpow_mul_natCast hlN.le u 3]; norm_num [k]
    rw [hea]
    have hh2 : Real.log N^(u*3)*(4*W*k) ≤ c*N := (le_div_iff₀ (by positivity)).mp (hh.trans_eq (by ring))
    have hn : (N:ℝ)<2*W*p := by exact_mod_cast hNWp
    exact lt_of_mul_lt_mul_left (a:= (4:ℝ)*W) (by nlinarith [mul_lt_mul_of_pos_left hn hc]) (by positivity)
  obtain ⟨x,y,hne,hx,hy,hz⟩ := dms_nondiagonal S a c ha.le ha3 Hmain
  let z := 2*y-x
  obtain ⟨_,hx₁,hx₂,hx₃,hx₄,hxA⟩ := mem_filter.mp hx
  obtain ⟨_,hy₁,hy₂,hy₃,hy₄,hyA⟩ := mem_filter.mp hy
  obtain ⟨_,hz₁,hz₂,hz₃,hz₄,hzA⟩ := mem_filter.mp hz
  have hxz : x.val+z.val = 2*y.val := dms_no_wrap hLp.le ⟨hx₁,hx₂⟩ ⟨hy₁,hy₂⟩ ⟨hz₁,hz₂⟩ (by simp [z])
  refine ⟨N,W*x.val+b,W*y.val+b,W*z.val+b,by omega,hxA,hyA,hzA,hx₃,hx₄,hy₃,hy₄,hz₃,hz₄,?_,?_⟩
  · intro he
    exact hne (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hW (by omega)))
  · have e : W*x.val+b+(W*z.val+b)=2*(W*y.val+b) := by rw [show W*x.val+b+(W*z.val+b)=W*(x.val+z.val)+2*b by ring,hxz]; ring
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod N)) e

/-- The sealed modular output of Section 4, assembled from the three LEAF steps above.
CONDITIONAL ON those leaves. -/
theorem paper_dense_modular_progressions_input_of_leaves (A : Set ℕ)
    (hA : A ⊆ PStar) (hδ : PosUpperDensityIn A PStar) :
    ∀ X : ℕ, ∃ N a b c : ℕ, X ≤ N ∧
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      N < 3 * a ∧ 3 * a < 2 * N ∧
      N < 3 * b ∧ 3 * b < 2 * N ∧
      N < 3 * c ∧ 3 * c < 2 * N ∧
      a ≠ b ∧ (a : ZMod N) + c = 2 * b := by
  obtain ⟨δ, hδ0, hδ1, hmid⟩ := leaf_middle_third_density_T13 A hA hδ
  obtain ⟨δ₁, hδ₁, hpig⟩ := leaf_pigeonhole_4_6_T13
  obtain ⟨w₁, hw₁⟩ := hpig A hA δ hδ0 hδ1 hmid
  obtain ⟨w₂, hw₂⟩ := leaf_transference_T13 A hA δ δ₁ hδ0 hδ1 hδ₁
  obtain ⟨w, hw⟩ := exists_nat_ge (max wBig (max w₁ w₂))
  have hwB : wBig ≤ w := le_trans (le_max_left _ _) hw
  have hw1 : w₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hw2 : w₂ ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  obtain ⟨B, hB1, hBW, hBam, hcount⟩ := hw₁ w hwB hw1
  exact hw₂ w hwB hw2 B hB1 hBW hBam hcount

#print axioms paper_dense_modular_progressions_input_of_leaves

end LeanLab.Teravainen2016
