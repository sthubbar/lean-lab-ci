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
  sorry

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
