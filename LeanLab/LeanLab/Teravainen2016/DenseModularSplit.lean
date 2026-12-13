/-
Split of `paper_dense_modular_progressions_input`, the modular output of the proof of
Theorem 1.3 on page 17 of Teravainen 2016, arXiv 1611.08585v2. Three LEAF lemmas follow the
three steps of the printed proof: the middle third density step, the pigeonhole display (4.6),
and the Green Tao transference step with the wraparound remark. The assembly
`paper_dense_modular_progressions_input_of_leaves` restates the sealed statement and chains the
leaves with no `sorry` of its own. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs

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
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hP32⟩ := paper_weighted_prime_input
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
  -- The Green–Tao transference step on page 17 of Teräväinen 2016 requires
  -- (i) a pseudorandom majorant ν (Proposition 4.1, cited) and
  -- (ii) the relative Roth transference theorem (Green–Tao, Restriction theory of
  -- the Selberg sieve, Proposition 5.1, cited), plus verification of conditions
  -- (5.3)–(5.6). Neither (i) nor (ii) is formalized in Mathlib (Loogle search for
  -- "transference" returned no Mathlib result) or in this project
  -- (PROGRESS.md records them as cited). Without transference, a sparse set of
  -- size ≍ N/(W (log N)^(3/2)) cannot be shown to contain a 3AP.
  sorry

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
