/-
The box reduction of Wu page 120.
Split of the HARD LEAF `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 120 and 121. ROUTE BURST burst-20261212,
session S2, unit S2-01, target Cai2002, branch claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212.md.

* `wu_hb_box_reduction`: the l dyadic piece E''_m of relation 3.9 is at most the sum over
  j = 1 to 4 of binom(4, j) times the sum over dyadic boxes of |S_j|.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBId

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002


open Classical in
/-- Dyadic membership: the filter set of `wuHBSum` for N = 2^a is exactly the integers
t at least 1 with Nat.log 2 t = a. -/
lemma wuHB_dyadic_mem (a t : ℕ) :
    t ∈ (Icc 1 ⌊2 * (2 : ℝ) ^ a⌋₊).filter
        (fun t : ℕ => (2 : ℝ) ^ a ≤ (t : ℝ) ∧ (t : ℝ) < 2 * (2 : ℝ) ^ a) ↔
      1 ≤ t ∧ Nat.log 2 t = a := by
  have hfl : ⌊2 * (2 : ℝ) ^ a⌋₊ = 2 ^ (a + 1) := by
    have : (2 : ℝ) * 2 ^ a = ((2 ^ (a + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [Finset.mem_filter, Finset.mem_Icc, hfl]
  constructor
  · rintro ⟨⟨ht1, _⟩, h1, h2⟩
    refine ⟨ht1, ?_⟩
    have h1' : 2 ^ a ≤ t := by exact_mod_cast h1
    have h2' : t < 2 ^ (a + 1) := by
      have : (t : ℝ) < ((2 ^ (a + 1) : ℕ) : ℝ) := by push_cast; rw [pow_succ]; linarith
      exact_mod_cast this
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).2 ⟨h1', h2'⟩
  · rintro ⟨ht1, hl⟩
    have := (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).1 hl
    obtain ⟨h1', h2'⟩ := this
    refine ⟨⟨ht1, h2'.le⟩, ?_, ?_⟩
    · exact_mod_cast h1'
    · have : (t : ℝ) < ((2 ^ (a + 1) : ℕ) : ℝ) := by exact_mod_cast h2'
      push_cast at this; rw [pow_succ] at this; linarith

lemma wuHB_boxN_castSucc (j jl : ℕ) (i : Fin (2 * j) → ℕ) (k : Fin (2 * j)) :
    wuBoxN j jl i (Fin.castSucc k) = (2 : ℝ) ^ (i k) := by
  simp [wuBoxN]

lemma wuHB_boxN_last (j jl : ℕ) (i : Fin (2 * j) → ℕ) :
    wuBoxN j jl i (Fin.last (2 * j)) = (2 : ℝ) ^ jl := by
  simp [wuBoxN]

open Classical in
lemma wuHB_coeff_irrel (X : ℝ) (j : ℕ) (g g' : ℕ → ℝ) (k n : ℕ) (hk : k < 2 * j) :
    wuHBCoeff X j g k n = wuHBCoeff X j g' k n := by
  unfold wuHBCoeff
  split_ifs <;> first | rfl | (exfalso; omega)

open Classical in
lemma wuHB_coeff_last (X : ℝ) (j : ℕ) (hj : 1 ≤ j) (g : ℕ → ℝ) (n : ℕ) :
    wuHBCoeff X j g (2 * j) n = (g n : ℂ) := by
  have h1 : ¬ (2 * j = 0) := by omega
  have h2 : ¬ (2 * j < j) := by omega
  have h3 : ¬ (2 * j < 2 * j) := by omega
  simp [wuHBCoeff, h1, h2, h3]

lemma wuHB_le_prod {r : ℕ} (t : Fin r → ℕ) (h : ∀ k, 1 ≤ t k) (k : Fin r) :
    t k ≤ ∏ k, t k :=
  Nat.le_of_dvd (Finset.prod_pos fun k _ => h k) (Finset.dvd_prod_of_mem t (Finset.mem_univ k))

open Classical in
/-- Collapse of the sum over n and the tuples t with product n. -/
lemma wuHB_collapse {r : ℕ} (M : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → 1 ≤ n)
    (F : (Fin r → ℕ) → ℂ) :
    ∑ n ∈ (range (M + 1)).filter P,
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin r => Icc 1 n)).filter (fun t => ∏ k, t k = n), F t =
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin r => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter P), F t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Fintype.piFinset (fun _ : Fin r => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter P))
        (t := (range (M + 1)).filter P) (g := fun t => ∏ k, t k)
        (by intro t ht; exact (Finset.mem_filter.1 ht).2)]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  have hn1 : 1 ≤ n := hP n (Finset.mem_filter.1 hn).2
  have hnM : n ≤ M := by
    have := (Finset.mem_filter.1 hn).1
    rw [Finset.mem_range] at this; omega
  ext t
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hk, hp⟩
    refine ⟨⟨fun k => ⟨(hk k).1, ?_⟩, by rw [hp]; exact Finset.mem_filter.1 hn⟩, hp⟩
    have := wuHB_le_prod t (fun k => (hk k).1) k
    have := (hk k).2
    omega
  · rintro ⟨⟨hk, _⟩, hp⟩
    refine ⟨fun k => ⟨(hk k).1, ?_⟩, hp⟩
    have := wuHB_le_prod t (fun k => (hk k).1) k
    omega

open Classical in
/-- The identity for one j: the l, n, t triple sum equals the sum of the boxed sums. -/
lemma wuHB_identity (x : ℝ) (g : ℕ → ℝ) (LL m jl : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f)
    (z h : ℝ) (hzh : z + h ≤ 2 * x) (X : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = jl),
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 ⌊z + h⌋₊)).filter
          (fun t => (∏ k, t k) ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)),
        (g l : ℂ) * χ (l : ZMod f) * ∏ k : Fin (2 * j),
          (χ ((t k : ℕ) : ZMod f) * wuHBCoeff X j (fun _ => 0) k.val (t k)) =
    ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range (Nat.log 2 ⌊2 * x⌋₊ + 1)),
      wuHBSum X j (fun l => if l.Coprime m ∧ l ≤ LL then g l else 0) χ z h (wuBoxN j jl i) := by
  set M := ⌊z + h⌋₊ with hM
  set Lset := (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = jl) with hLset
  set gm : ℕ → ℝ := fun l => if l.Coprime m ∧ l ≤ LL then g l else 0 with hgm
  set s : Finset ((Fin (2 * j) → ℕ) × ℕ) :=
    ((Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)) ×ˢ Lset).filter
      (fun p => (∏ k, p.1 k) ∈ (range (M + 1)).filter (fun n =>
        z < ((p.2 * n : ℕ) : ℝ) ∧ ((p.2 * n : ℕ) : ℝ) ≤ z + h)) with hs
  set H : (Fin (2 * j) → ℕ) × ℕ → ℂ := fun p => (g p.2 : ℂ) * χ (p.2 : ZMod f) *
    ∏ k : Fin (2 * j), (χ ((p.1 k : ℕ) : ZMod f) * wuHBCoeff X j (fun _ => 0) k.val (p.1 k))
    with hH
  have step2 : ∑ l ∈ Lset, ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)),
        (g l : ℂ) * χ (l : ZMod f) * ∏ k : Fin (2 * j),
          (χ ((t k : ℕ) : ZMod f) * wuHBCoeff X j (fun _ => 0) k.val (t k)) = ∑ p ∈ s, H p := by
    rw [hs]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_filter]
  rw [step2]
  have hmaps : ∀ p ∈ s, (fun p : (Fin (2 * j) → ℕ) × ℕ => fun k => Nat.log 2 (p.1 k)) p ∈
      Fintype.piFinset (fun _ : Fin (2 * j) => range (Nat.log 2 ⌊2 * x⌋₊ + 1)) := by
    intro p hp
    simp only [hs, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_range] at hp ⊢
    intro k
    have hk := (hp.1.1 k)
    have : p.1 k ≤ ⌊2 * x⌋₊ := le_trans hk.2 (Nat.floor_mono hzh)
    have := Nat.log_mono_right (b := 2) this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hmem : ∀ n : Fin (2 * j + 1) → ℕ, n ∈ Fintype.piFinset (fun k : Fin (2 * j + 1) =>
      (Icc 1 ⌊2 * wuBoxN j jl i k⌋₊).filter (fun t : ℕ => wuBoxN j jl i k ≤ (t : ℝ) ∧
        (t : ℝ) < 2 * wuBoxN j jl i k)) ↔
      (∀ k' : Fin (2 * j), 1 ≤ n (Fin.castSucc k') ∧ Nat.log 2 (n (Fin.castSucc k')) = i k') ∧
        (1 ≤ n (Fin.last (2 * j)) ∧ Nat.log 2 (n (Fin.last (2 * j))) = jl) := by
    intro n
    rw [Fintype.mem_piFinset]
    constructor
    · intro H
      refine ⟨fun k' => ?_, ?_⟩
      · have := H (Fin.castSucc k')
        rw [wuHB_boxN_castSucc] at this
        exact (wuHB_dyadic_mem _ _).1 this
      · have := H (Fin.last (2 * j))
        rw [wuHB_boxN_last] at this
        exact (wuHB_dyadic_mem _ _).1 this
    · rintro ⟨H1, H2⟩ k
      induction k using Fin.lastCases with
      | last => rw [wuHB_boxN_last]; exact (wuHB_dyadic_mem _ _).2 H2
      | cast k' => rw [wuHB_boxN_castSucc]; exact (wuHB_dyadic_mem _ _).2 (H1 k')
  unfold wuHBSum
  rw [← Finset.sum_filter_of_ne (p := fun n : Fin (2 * j + 1) → ℕ =>
      (n (Fin.last (2 * j))).Coprime m ∧ n (Fin.last (2 * j)) ≤ LL)]
  · symm
    refine Finset.sum_nbij' (fun n => (Fin.init n, n (Fin.last (2 * j))))
      (fun p => Fin.snoc (α := fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_filter, hmem] at hn
      obtain ⟨⟨⟨H1, H2⟩, hprod⟩, hpl⟩ := hn
      have hP : ∏ k, n k = n (Fin.last (2 * j)) * ∏ k, Fin.init n k := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      rw [hP] at hprod
      have hpt : ∏ k, Fin.init n k ≤ M := by
        have h1 : ∏ k, Fin.init n k ≤ n (Fin.last (2 * j)) * ∏ k, Fin.init n k :=
          Nat.le_mul_of_pos_left _ H2.1
        exact Nat.le_floor (le_trans (by exact_mod_cast h1) hprod.2)
      simp only [hs, hLset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨⟨fun a => ⟨(H1 a).1, ?_⟩, ⟨H2.1, hpl.2⟩, hpl.1, H2.2⟩, by omega, hprod⟩,
        funext fun k => (H1 k).2⟩
      exact (wuHB_le_prod (Fin.init n) (fun k => (H1 k).1) a).trans hpt
    · rintro ⟨t, l⟩ hp
      simp only [hs, hLset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_Icc, Finset.mem_range] at hp
      obtain ⟨⟨⟨hk, ⟨hl1, hl2⟩, hcop, hlog⟩, hpm, hz1, hz2⟩, hti⟩ := hp
      have hP : ∏ k, (Fin.snoc (α := fun _ => ℕ) t l : Fin (2 * j + 1) → ℕ) k = l * ∏ k, t k := by
        rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      rw [Finset.mem_filter, Finset.mem_filter, hmem, hP]
      refine ⟨⟨⟨fun k' => ⟨?_, ?_⟩, ?_, ?_⟩, hz1, hz2⟩, ?_, ?_⟩
      · simp only [Fin.snoc_castSucc]; exact (hk k').1
      · simp only [Fin.snoc_castSucc]; exact congrFun hti k'
      · simp only [Fin.snoc_last]; exact hl1
      · simp only [Fin.snoc_last]; exact hlog
      · simp only [Fin.snoc_last]; exact hcop
      · simp only [Fin.snoc_last]; exact hl2
    · intro n _
      exact Fin.snoc_init_self n
    · rintro ⟨t, l⟩ _
      simp [Fin.init_snoc, Fin.snoc_last]
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_filter] at hn
      have hpl := hn.2
      rw [Fin.prod_univ_castSucc]
      have hc : ∀ k' : Fin (2 * j), wuHBCoeff X j gm (Fin.castSucc k').val (n (Fin.castSucc k')) =
          wuHBCoeff X j (fun _ => 0) k'.val (n (Fin.castSucc k')) :=
        fun k' => wuHB_coeff_irrel _ _ _ _ _ _ (by simpa using k'.isLt)
      have hgl : gm (n (Fin.last (2 * j))) = g (n (Fin.last (2 * j))) := by
        simp only [hgm]; rw [if_pos hpl]
      have hprodeq : ∏ k' : Fin (2 * j), (χ ((n (Fin.castSucc k') : ℕ) : ZMod f) *
            wuHBCoeff X j gm (Fin.castSucc k').val (n (Fin.castSucc k'))) =
          ∏ k' : Fin (2 * j), (χ ((Fin.init n k' : ℕ) : ZMod f) *
            wuHBCoeff X j (fun _ => 0) k'.val (Fin.init n k')) :=
        Finset.prod_congr rfl (fun k' _ => by rw [hc k']; rfl)
      rw [hprodeq, Fin.val_last, wuHB_coeff_last X j hj, hgl]
      simp only [hH]
      ring
  · intro n _ hne
    by_contra hpl
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last (2 * j))) ?_
    have : gm (n (Fin.last (2 * j))) = 0 := by
      simp only [hgm]; rw [if_neg hpl]
    rw [Fin.val_last, wuHB_coeff_last X j hj, this]; simp

open Classical in
/-- PROVED: Wu 1993 page 120, after relation 3.10: "En appliquant (3.10) a la somme
S = sum of Lambda(n) chi(n) over z < ln at most z + h, on peut facilement voir que la somme S
peut etre ecrite comme une combinaison lineaire de sommes suivantes", the sums over
z < ln_1 ... n_{2j} at most z + h of chi(n_1) log n_1 chi(n_2) ... chi(n_j) chi(n_{j+1})
mu(n_{j+1}) ... chi(n_{2j}) mu(n_{2j}), j = 1, 2, 3, 4, then each domain cut into dyadic
intervals. Finite and exact: with L' = 2^jl, X = (2x/L')^(1/4), z + h at most 2x, every n
with l n at most z + h and l at least L' has n at most X^4, where the second term of 3.10,
Lambda times (1 - zeta M)^4, has no coefficient (`wu_hb_cn_vanish`), so Lambda(n) is the sum
over j = 1 to 4 of (-1)^(j-1) binom(4, j) times the sum over n = n_1 ... n_{2j} of
log n_1 times the product of mu(n_k) cut at X, the factors zeta contributing the 1 of
n_2 to n_j. Each variable is at most 2x, so lies in a dyadic box 2^i, i at most log_2 (2x).
Hence the norm of the l dyadic piece E''_m of relation 3.9, with g_m(l) = g(l) 1_{(l, m) = 1}
and g(l) cut to 0 above LL, is at most the sum over j = 1 to 4 of binom(4, j) times the sum
over boxes of the norm of S_j. Class MEDIUM. -/
theorem wu_hb_box_reduction
    (x : ℝ) (hx : 1 ≤ x) (g : ℕ → ℝ) (LL m jl : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f)
    (z h : ℝ) (hz : 0 < z) (hh : 0 ≤ h) (hzh : z + h ≤ 2 * x) :
    ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = jl),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ∑ j ∈ Icc 1 4, (Nat.choose 4 j : ℝ) *
        ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range (Nat.log 2 ⌊2 * x⌋₊ + 1)),
          ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
              (fun l => if l.Coprime m ∧ l ≤ LL then g l else 0) χ z h (wuBoxN j jl i)‖ := by
  have hx0 : 0 < x := by linarith
  set M := ⌊z + h⌋₊ with hM
  set X : ℝ := (2 * x / 2 ^ jl) ^ (1 / 4 : ℝ) with hXdef
  have hXpos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hX4 : X ^ 4 = 2 * x / 2 ^ jl := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set Lset := (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = jl) with hLset
  set F : ∀ j : ℕ, ℕ → (Fin (2 * j) → ℕ) → ℂ := fun j l t => (g l : ℂ) * χ (l : ZMod f) *
    ∏ k : Fin (2 * j), (χ ((t k : ℕ) : ZMod f) * wuHBCoeff X j (fun _ => 0) k.val (t k))
    with hF
  have hPpos : ∀ l, ∀ n : ℕ, (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) → 1 ≤ n := by
    intro l n hn
    by_contra h0
    have : n = 0 := by omega
    subst this
    have := hn.1
    simp at this
    linarith
  have hn : ∀ l ∈ Lset, ∀ n ∈ (range (M + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
      (g l : ℂ) * χ (l : ZMod f) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
        ∑ j ∈ Icc 1 4, ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
          ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 n)).filter
            (fun t => ∏ k, t k = n), F j l t := by
    intro l hl n hnm
    rw [hLset, Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨hl1, _⟩, _, hlog⟩ := hl
    obtain ⟨_, hprod⟩ := Finset.mem_filter.1 hnm
    have hn1 : 1 ≤ n := hPpos l n hprod
    have hnX : (n : ℝ) ≤ X ^ 4 := by
      rw [hX4, le_div_iff₀ (by positivity)]
      have hpow : 2 ^ jl ≤ l := by
        rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 : ℝ) ^ jl) ≤ l := by exact_mod_cast hpow
      have h3 : (l : ℝ) * n ≤ z + h := by exact_mod_cast hprod.2
      calc (n : ℝ) * 2 ^ jl ≤ n * l := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = l * n := mul_comm _ _
        _ ≤ z + h := h3
        _ ≤ 2 * x := hzh
    rw [wu_hb_vonMangoldt_tuple X hXpos n hn1 hnX, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hT : ∀ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 n)).filter
        (fun t => ∏ k, t k = n), F j l t = (g l : ℂ) * χ (l : ZMod f) *
          ((∏ k : Fin (2 * j), wuHBCoeff X j (fun _ => 0) k.val (t k)) * χ (n : ZMod f)) := by
      intro t ht
      have hprod' := (Finset.mem_filter.1 ht).2
      have hchi : χ (n : ZMod f) = ∏ k, χ ((t k : ℕ) : ZMod f) := by
        rw [← hprod']; push_cast; exact map_prod χ _ _
      simp only [hF]
      rw [Finset.prod_mul_distrib, hchi]; ring
    rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have step : ∑ l ∈ Lset, (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
      ∑ j ∈ Icc 1 4, ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
        ∑ l ∈ Lset, ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)), F j l t := by
    calc _ = ∑ l ∈ Lset, ∑ j ∈ Icc 1 4, ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
          ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)), F j l t := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          rw [Finset.mul_sum, Finset.sum_congr rfl (hn l hl), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum]
          congr 1
          exact wuHB_collapse M _ (hPpos l) (F j l)
      _ = ∑ j ∈ Icc 1 4, ∑ l ∈ Lset, ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
          ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)), F j l t := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  rw [step]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j hj => ?_))
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hid : ∑ l ∈ Lset, ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 M)).filter
          (fun t => (∏ k, t k) ∈ (range (M + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)), F j l t =
      ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range (Nat.log 2 ⌊2 * x⌋₊ + 1)),
        wuHBSum X j (fun l => if l.Coprime m ∧ l ≤ LL then g l else 0) χ z h (wuBoxN j jl i) :=
    wuHB_identity x g LL m jl χ z h hzh X j hj1
  have hc : ‖((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ))‖ = (Nat.choose 4 j : ℝ) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simp
  rw [norm_mul, hc, hid]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)

#print axioms wu_hb_box_reduction

end LeanLab.Cai2002
