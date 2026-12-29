/-
Split of the open leaf `leaf_cell_principal_asymptotic` of the target file into two
one-sided leaf estimates: the upper envelope and the lower envelope of the principal
window average of one affine prime cell. The two leaves are strictly weaker than the
two-sided absolute value estimate, and their conjunction gives the sealed statement.
The assembly `leaf_cell_principal_asymptotic_split` has the exact statement of the
target and uses no sorry.
-/
import LeanLab.BHP1997.P02PrimeCellTask915
import LeanLab.BHP1997.PrimeCellGrid_m4x8
import LeanLab.BHP1997.CellPrincipalAux_m4x8

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators
open LeanLab.BHP1997.PrimeCellGrid_m4x8

set_option maxHeartbeats 4000000

private lemma forall_list_exists_eta_common_m4x8 {ρ : Type*} (rows : List ρ)
    (P : ρ → ℝ → Prop)
    (h : ∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η → P row u) :
    ∃ η : ℝ, 0 < η ∧ ∀ row ∈ rows, ∀ u : ℝ, 0 < u → u < η → P row u := by
  induction rows with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons row rest ih =>
    have hr := h row (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨e1, he1, h1⟩ := hr
    obtain ⟨e2, he2, h2⟩ := hrest
    refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
    intro x hx u hu0 hu
    rcases List.mem_cons.mp hx with rfl | htail
    · exact h1 u hu0 (lt_of_lt_of_le hu (min_le_left _ _))
    · exact h2 x htail u hu0 (lt_of_lt_of_le hu (min_le_right _ _))

private lemma cellMass_eq_integral_poly_m4x8 (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool))
    {m : ℕ} {A : Fin m → Fin (n + 1) → ℝ} {b : Fin m → ℝ} {strict : Fin m → Bool}
    (hPdef : ∀ α : Fin (n + 1) → ℝ,
      ((∀ i : Fin (n + 1), δ ≤ α i) ∧
        (∑ i : Fin (n + 1), α i) < 1 - δ ∧
        (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
          (if row.2.2 then
            (∑ i : Fin (n + 2), row.1 i *
              (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
          else
            (∑ i : Fin (n + 2), row.1 i *
              (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1)))
      ↔ ∀ r : Fin m, if strict r then (∑ i, A r i * α i) < b r
          else (∑ i, A r i * α i) ≤ b r) :
    cellMass (n + 2) δ rows =
      ∫ α in {α : Fin (n + 1) → ℝ | ∀ r : Fin m,
        if strict r then (∑ i, A r i * α i) < b r else (∑ i, A r i * α i) ≤ b r},
        1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
  classical
  let d := n + 1
  let P : Set (Fin d → ℝ) := {α | ∀ r : Fin m,
    if strict r then (∑ i, A r i * α i) < b r else (∑ i, A r i * α i) ≤ b r}
  have hPmeas : MeasurableSet P := polytope_measurable_m4x8 A b strict
  let S : Set (Fin d → ℝ) := {a | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
      let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
      (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
        let value := ∑ i, row.1 i * α i
        if row.2.2 then value < row.2.1 else value ≤ row.2.1)}
  have hS_eq_P : S = P := by
    ext a
    have hleft : a ∈ S ↔
        ((∀ i : Fin d, δ ≤ a i) ∧ (∑ i : Fin d, a i) < 1 - δ ∧
          (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) ≤ row.2.1))) := by
      constructor
      · rintro ⟨η, hη, h⟩
        have hmid := h (η / 2) (by positivity) (by linarith)
        have hcoord : ∀ i : Fin d, δ ≤ a i := by
          intro i
          have := hmid.1 i.castSucc
          simpa only [Fin.snoc_castSucc] using this
        have hlast : δ ≤ 1 - (∑ i : Fin d, a i) - η / 2 := by
          have h := hmid.1 (Fin.last (n + 1))
          rw [Fin.snoc_last] at h
          exact h
        have hsum : (∑ i : Fin d, a i) < 1 - δ := by
          have hd : (0 : ℝ) < η / 2 := by positivity
          linarith
        have hrows : ∀ row ∈ rows, ∃ η' : ℝ, 0 < η' ∧ ∀ u : ℝ, 0 < u → u < η' →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) ≤ row.2.1) := by
          intro row hrow
          refine ⟨η, hη, fun u hu0 huη => ?_⟩
          have hu := h u hu0 huη
          have htest := hu.2 row hrow
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using htest
        exact ⟨hcoord, hsum, hrows⟩
      · rintro ⟨hcoord, hsum, hrows⟩
        obtain ⟨ηr, hηr, hr⟩ := forall_list_exists_eta_common_m4x8 rows
          (fun row u =>
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) ≤ row.2.1)) hrows
        let η := min ((1 - δ - (∑ i : Fin d, a i)) / 2) ηr
        have hgap : 0 < (1 - δ - (∑ i : Fin d, a i)) / 2 := by linarith
        have hη : 0 < η := lt_min hgap hηr
        refine ⟨η, hη, fun u hu0 huη => ?_⟩
        have hu1 : u < (1 - δ - (∑ i : Fin d, a i)) / 2 :=
          lt_of_lt_of_le huη (min_le_left _ _)
        have hu2 : u < ηr := lt_of_lt_of_le huη (min_le_right _ _)
        constructor
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            linarith
          · simp only [Fin.snoc_castSucc]
            exact hcoord j
        · intro row hrow
          have hrowu := hr row hrow u hu0 hu2
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hrowu
    calc
      a ∈ S ↔ (∀ i : Fin d, δ ≤ a i) ∧ (∑ i : Fin d, a i) < 1 - δ ∧
          (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ j, a j) - u)) i) ≤ row.2.1)) := hleft
      _ ↔ ∀ r : Fin m, if strict r then (∑ i, A r i * a i) < b r
          else (∑ i, A r i * a i) ≤ b r := hPdef a
      _ ↔ a ∈ P := Iff.rfl
  change (∫ a in S, max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))) = _
  rw [show (∫ a in S, max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))) =
      ∫ a in S, 1 / ((∏ i, a i) * (1 - ∑ i, a i)) by
    apply setIntegral_congr_fun (by rw [hS_eq_P]; exact hPmeas)
    intro a ha
    rw [hS_eq_P] at ha
    have hL := (hPdef a).mpr ha
    have hcoord := hL.1
    have hsum := hL.2.1
    have hprod : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => hδ.trans_le (hcoord i))
    have hres : 0 < 1 - ∑ i, a i := by linarith
    have hden : 0 < (∏ i, a i) * (1 - ∑ i, a i) := mul_pos hprod hres
    exact max_eq_right (by positivity : (0 : ℝ) ≤ 1 / ((∏ i, a i) * (1 - ∑ i, a i)))]
  rw [hS_eq_P]


private lemma sum_primeCellCount_eq_card_tuples_m4x8 (r : ℕ) (hr : 0 < r)
    {δ x : ℝ} (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount r δ rows x k) =
      ((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 ⌊x⌋₊).filter
        (fun p =>
          (∏ i, p i) ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
          (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
          (∀ row ∈ rows,
            let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
            if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card := by
  classical
  let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  let rowCond : ((Fin r → ℝ) × ℝ × Bool) → (Fin r → ℕ) → Prop := fun row p =>
    let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
    if row.2.2 then α < row.2.1 else α ≤ row.2.1
  let Pk : ℕ → Finset (Fin r → ℕ) := fun k =>
    (Fintype.piFinset fun _ : Fin r => k.divisors).filter
      (fun p => (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows, rowCond row p))
  let Tp := (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 ⌊x⌋₊).filter
    (fun p => (∏ i, p i) ∈ W ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows, rowCond row p))
  change (∑ k ∈ W, primeCellCount r δ rows x k) = Tp.card
  have hpc : ∀ k, primeCellCount r δ rows x k = ((Pk k).card : ℝ) := by
    intro k
    unfold primeCellCount
    rfl
  simp_rw [hpc]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun s hs => s.2) ?hmem ?hinj ?hsurj
  · intro s hs
    rcases s with ⟨k, p⟩
    rw [Finset.mem_sigma] at hs
    obtain ⟨hk, hp⟩ := hs
    rw [Finset.mem_filter] at hp
    obtain ⟨hpA, hprod, hprime, hrows⟩ := hp
    rw [Finset.mem_filter]
    refine ⟨?_, by rw [hprod]; exact hk, hprime, hrows⟩
    rw [Fintype.mem_piFinset] at hpA ⊢
    intro i
    have hdiv := (Nat.mem_divisors.mp (hpA i)).1
    have hkpos : 0 < k := by
      have hlow : (⌊x - referenceWidth x⌋₊ : ℕ) < k := (Finset.mem_Ioc.mp hk).1
      omega
    have hle : p i ≤ k := Nat.le_of_dvd hkpos hdiv
    have hkfloor : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
    exact Finset.mem_Icc.mpr ⟨by have := (hprime i).1.two_le; omega, hle.trans hkfloor⟩
  · intro s1 hs1 s2 hs2 heq
    rcases s1 with ⟨k1, p1⟩
    rcases s2 with ⟨k2, p2⟩
    simp only at heq
    subst p2
    rw [Finset.mem_sigma] at hs1 hs2
    have hk1 : k1 = ∏ i, p1 i := ((Finset.mem_filter.mp hs1.2).2.1).symm
    have hk2 : k2 = ∏ i, p1 i := ((Finset.mem_filter.mp hs2.2).2.1).symm
    subst k1
    subst k2
    rfl
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpIcc, hprodW, hprime, hrows⟩ := hp
    let k := ∏ i, p i
    have hk : k ∈ W := by simpa [k] using hprodW
    have hkpos : 0 < k := by
      have hlow : (⌊x - referenceWidth x⌋₊ : ℕ) < k := (Finset.mem_Ioc.mp hk).1
      omega
    refine ⟨⟨k, p⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨hk, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, by simp [k], hprime, hrows⟩
    rw [Fintype.mem_piFinset] at hpIcc ⊢
    intro i
    refine Nat.mem_divisors.mpr ⟨?_, hkpos.ne'⟩
    exact Finset.dvd_prod_of_mem (fun j => p j) (Finset.mem_univ i)


private lemma card_tuples_eq_sum_last_m4x8 (n : ℕ) {δ x : ℝ}
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) :
    ((Fintype.piFinset fun _ : Fin (n + 2) => Finset.Icc 1 ⌊x⌋₊).filter
      (fun p =>
        (∏ i, p i) ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card =
    ∑ a ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊).filter
      (fun a => ∀ i, (a i).Prime ∧ δ ≤ Real.log (a i : ℝ) / Real.log x),
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun (q : ℕ) => q.Prime ∧ δ ≤ Real.log (q : ℝ) / Real.log x ∧
          ((∏ i, a i) * q ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) ∧
          (∀ row ∈ rows,
            let α := ∑ i : Fin (n + 2),
              row.1 i * (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / Real.log x)
            if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card := by
  classical
  let rowCond : ((Fin (n + 2) → ℝ) × ℝ × Bool) → (Fin (n + 2) → ℕ) → Prop := fun row p =>
    let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
    if row.2.2 then α < row.2.1 else α ≤ row.2.1
  let Tp := (Fintype.piFinset fun _ : Fin (n + 2) => Finset.Icc 1 ⌊x⌋₊).filter
    (fun p => (∏ i, p i) ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows, rowCond row p))
  let Rset := (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊).filter
    (fun a => ∀ i, (a i).Prime ∧ δ ≤ Real.log (a i : ℝ) / Real.log x)
  let lastSet : (Fin (n + 1) → ℕ) → Finset ℕ := fun a =>
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun (q : ℕ) => q.Prime ∧ δ ≤ Real.log (q : ℝ) / Real.log x ∧
        ((∏ i, a i) * q ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) ∧
        (∀ row ∈ rows, rowCond row (Fin.snoc (α := fun _ => ℕ) a q)))
  change Tp.card = ∑ a ∈ Rset, (lastSet a).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p hp => ⟨Fin.init p, p (Fin.last (n + 1))⟩)
    ?hmem ?hinj ?hsurj
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpIcc, hprod, hprime, hrows⟩ := hp
    rw [Fintype.mem_piFinset] at hpIcc
    rw [Finset.mem_sigma]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        exact hpIcc i.castSucc
      · intro i
        simpa only [Fin.init] using hprime i.castSucc
    · rw [Finset.mem_filter]
      refine ⟨hpIcc (Fin.last (n + 1)), ?_⟩
      refine ⟨hprime (Fin.last (n + 1)) |>.1, hprime (Fin.last (n + 1)) |>.2, ?_, ?_⟩
      · have hprod' : (∏ i : Fin (n + 1), Fin.init p i) * p (Fin.last (n + 1)) = ∏ i, p i := by
          simpa only [Fin.init] using
            (Fin.prod_univ_castSucc (fun i : Fin (n + 2) => p i)).symm
        change (∏ i : Fin (n + 1), Fin.init p i) * p (Fin.last (n + 1)) ∈
          Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
        rw [hprod']
        exact hprod
      · intro row hrow
        have hrow' := hrows row hrow
        have heq : Fin.snoc (α := fun _ => ℕ) (Fin.init p) (p (Fin.last (n + 1))) = p :=
          Fin.snoc_init_self p
        simpa only [rowCond, Sigma.fst, Sigma.snd, heq] using hrow'
  · intro p1 hp1 p2 hp2 heq
    have h1 : Fin.snoc (α := fun _ => ℕ) (Fin.init p1) (p1 (Fin.last (n + 1))) = p1 :=
      Fin.snoc_init_self p1
    have h2 : Fin.snoc (α := fun _ => ℕ) (Fin.init p2) (p2 (Fin.last (n + 1))) = p2 :=
      Fin.snoc_init_self p2
    have h12 : (⟨Fin.init p1, p1 (Fin.last (n + 1))⟩ : Sigma (fun _ => ℕ)) =
        ⟨Fin.init p2, p2 (Fin.last (n + 1))⟩ := heq
    have hs := congrArg Sigma.fst h12
    have hsnd := congrArg Sigma.snd h12
    dsimp at hs hsnd
    rw [← h1, ← h2, hs, hsnd]
  · intro s hs
    rcases s with ⟨a, q⟩
    rw [Finset.mem_sigma] at hs
    obtain ⟨ha, hq⟩ := hs
    rw [Finset.mem_filter] at ha hq
    obtain ⟨haIcc, haPrime⟩ := ha
    obtain ⟨hqIcc, hqPrime, hqδ, hqprod, hqrows⟩ := hq
    rw [Fintype.mem_piFinset] at haIcc
    let p := Fin.snoc (α := fun _ => ℕ) a q
    have hpEq : Fin.init p = a ∧ p (Fin.last (n + 1)) = q := by
      simp [p]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [p, hqIcc]
        · simpa [p] using haIcc j
      · have hprod' : (∏ i : Fin (n + 1), a i) * q = ∏ i, p i := by
          simpa [p] using
            (Fin.prod_univ_castSucc
              (fun i : Fin (n + 2) => Fin.snoc (α := fun _ => ℕ) a q i)).symm
        rw [← hprod']; exact hqprod
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [p] using And.intro hqPrime hqδ
        · simpa [p] using haPrime j
      · intro row hrow
        simpa [rowCond, p] using hqrows row hrow
    · change (⟨Fin.init p, p (Fin.last (n + 1))⟩ : Sigma (fun _ => ℕ)) = ⟨a, q⟩
      simp [p]


private lemma card_prime_tuples_prod_eq_le_m4x8 (r : ℕ) (hr : 0 < r) {B : ℕ} (hB : 2 ≤ B) :
    (((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 B).filter
      (fun p => (∏ i, p i) = B ∧ ∀ i, (p i).Prime)).card : ℝ) ≤
      (2 * Real.log B) ^ r := by
  have hcard := card_prime_tuples_prod_le_m4x8 hr
    ((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 B).filter
      (fun p => (∏ i, p i) = B ∧ ∀ i, (p i).Prime))
    (by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨hp.2.2, hp.2.1⟩)
  have hlen := primeFactorsList_length_le_log_m4x8 hB
  calc
    (((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 B).filter
      (fun p => (∏ i, p i) = B ∧ ∀ i, (p i).Prime)).card : ℝ)
        ≤ ((B.primeFactorsList.length ^ r : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (B.primeFactorsList.length : ℝ) ^ r := by push_cast; ring
    _ ≤ (2 * Real.log B) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlen r

private lemma sum_recip_pi_le_m4x8 (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ a ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc 1 ⌊x⌋₊,
      (∏ i, ((a i : ℕ) : ℝ)⁻¹)) ≤ (1 + Real.log x) ^ d := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hUpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hsum1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹) ≤ 1 + Real.log x := by
    have h := harmonic_le_one_add_log ⌊x⌋₊
    have h' : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹) ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
    have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hUpos) (Nat.floor_le hx0.le)
    linarith
  have hprod : (∑ a ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc 1 ⌊x⌋₊,
      (∏ i, ((a i : ℕ) : ℝ)⁻¹)) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹) ^ d := by
    rw [Finset.sum_prod_piFinset (Finset.Icc 1 ⌊x⌋₊) (fun (_ : Fin d) (n : ℕ) => (n : ℝ)⁻¹)]
    simp [Finset.prod_const]
  rw [hprod]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum1 d


private lemma rpow_sum_log_div_eq_prod_m4x8 {d : ℕ} {x L : ℝ} (hx : 0 < x)
    (hL : L = Real.log x) (hLpos : 0 < L) (a : Fin d → ℕ) (ha : ∀ i, a i ≠ 0) :
    x ^ (∑ i, Real.log (a i : ℝ) / L) = ∏ i, (a i : ℝ) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  have hsum : L * (∑ i, Real.log (a i : ℝ) / L) =
      ∑ i, Real.log (a i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hLpos.ne']
  rw [← hL, hsum]
  have hprodpos : 0 < ∏ i, (a i : ℝ) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.pos_of_ne_zero (ha i)
  rw [← Real.log_prod (fun i _ => by exact_mod_cast (ha i : a i ≠ 0))]
  rw [Real.exp_log hprodpos]

private lemma log_one_sub_ge_neg_two_exp_m4x8 {E : ℝ} (hE0 : 0 < E) (hE : E ≤ 1 / 4) :
    -2 * E ≤ Real.log (1 - E) := by
  have h1E : 0 < 1 - E := by linarith
  have hinvpos : 0 < 1 / (1 - E) := by positivity
  have hle := Real.log_le_sub_one_of_pos hinvpos
  have hlog : Real.log (1 / (1 - E)) = - Real.log (1 - E) := by
    rw [Real.log_div one_ne_zero h1E.ne']
    simp
  rw [hlog] at hle
  have hsub : 1 / (1 - E) - 1 = E / (1 - E) := by
    field_simp [h1E.ne']
    ring
  rw [hsub] at hle
  have hfrac : E / (1 - E) ≤ 2 * E := by
    rw [div_le_iff₀ h1E]
    nlinarith
  linarith


private lemma row_left_of_actual_outside_boundary_m4x8
    {n : ℕ} {row : (Fin (n + 2) → ℝ) × ℝ × Bool}
    {x L E : ℝ} (hL : L = Real.log x) (hLpos : 0 < L)
    (hE0 : 0 < E) (hE4 : E ≤ 1 / 4)
    {a : Fin (n + 1) → ℕ} {q : ℕ}
    (ht0 : 0 ≤ 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L)
    (htpos : 0 < 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L)
    (htle : 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L ≤ 2 * E / L)
    (hactual : (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) < row.2.1
      else
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) ≤ row.2.1))
    (hnotB : ¬ (row.1 (Fin.last (n + 1)) ≠ 0 ∧
      (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
      |(∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) *
          (Real.log (a i : ℝ) / L)) -
        (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
        2 * |row.1 (Fin.last (n + 1))| * E / L))
    (hzgs : row.1 (Fin.last (n + 1)) ≠ 0 →
      (∀ i : Fin (n + 1), row.1 i.castSucc = row.1 (Fin.last (n + 1))) →
      row.1 (Fin.last (n + 1)) ≠ row.2.1 →
      2 * |row.1 (Fin.last (n + 1))| * E / L <
        |row.1 (Fin.last (n + 1)) - row.2.1|) :
    (if (if row.2.2 then decide (row.1 (Fin.last (n + 1)) ≤ 0)
        else decide (row.1 (Fin.last (n + 1)) < 0)) then
      (row.1 (Fin.last (n + 1)) +
          ∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) *
            (Real.log (a i : ℝ) / L)) < row.2.1
     else
      (row.1 (Fin.last (n + 1)) +
          ∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) *
            (Real.log (a i : ℝ) / L)) ≤ row.2.1) := by
  classical
  let βa : Fin (n + 1) → ℝ := fun i => Real.log (a i : ℝ) / L
  let cl : ℝ := row.1 (Fin.last (n + 1))
  let b : ℝ := row.2.1
  let L0 : ℝ := cl + ∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i
  let t : ℝ := 1 - (∑ i : Fin (n + 1), βa i) - Real.log (q : ℝ) / L
  have ht_def : t = 1 - (∑ i : Fin (n + 1), βa i) - Real.log (q : ℝ) / L := rfl
  have hshift_iff :
      (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) ≤ b)
      ↔ (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b) := by
    simpa only [L0, cl, b] using row_left_at_m4x8 row βa (le_of_lt htpos)
  have hlogsnoc : (fun i : Fin (n + 2) =>
      Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L) =
      Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [ht_def]
      dsimp [βa]
      field_simp [hLpos.ne']
      ring
    · have h1 : (Fin.snoc (α := fun _ => ℕ) a q) j.castSucc = a j := by
        simp only [Fin.snoc_castSucc]
      have h2 : (Fin.snoc (α := fun _ => ℝ) βa
          (1 - (∑ j : Fin (n + 1), βa j) - t)) j.castSucc = βa j := by
        simp only [Fin.snoc_castSucc]
      rw [h1, h2]
  have hGiff :
      (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) ≤ b)
      ↔ (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) ≤ b) := by
    have hlogsnoc_apply : ∀ i : Fin (n + 2),
        Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L =
        (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i :=
      fun i => congrFun hlogsnoc i
    simp only [hlogsnoc_apply]
  have hshifted : (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b) :=
    hshift_iff.mp (hGiff.mp (by simpa only [b] using hactual))
  by_contra hleft
  have hdiff : ¬ ((if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
      L0 < b else L0 ≤ b) ↔ (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b)) := by
    intro hiff
    exact hleft (hiff.mpr hshifted)
  obtain ⟨hclne, hbound⟩ := row_mismatch_m4x8 (s := row.2.2) (cl := cl) (b := b)
    (L0 := L0) (t := t) (le_of_lt htpos) hdiff
  by_cases hgrad0 : ∀ i : Fin (n + 1), row.1 i.castSucc = cl
  · have hL0cl : L0 = cl := by
      dsimp [L0]
      have hzero : (∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := hgrad0 i
        rw [this]
        ring
      rw [hzero]; ring
    by_cases hclb : cl = b
    · have hzg := zero_gradient_match_m4x8 (s := row.2.2) (cl := cl) (b := b) (t := t)
        htpos hclb
      apply hleft
      have hbase : (if row.2.2 then cl - cl * t < b else cl - cl * t ≤ b) := by
        simpa only [L0, hL0cl] using hshifted
      simpa only [L0, hL0cl, cl, b, βa] using hzg.mpr hbase
    · have hlt := hzgs hclne hgrad0 hclb
      have hupper : |cl - b| ≤ |cl| * (2 * E / L) := by
        have h1 : |L0 - b| ≤ |cl| * t := hbound
        rw [hL0cl] at h1
        have h2 : |cl| * t ≤ |cl| * (2 * E / L) :=
          mul_le_mul_of_nonneg_left (by simpa [t, ht_def, βa] using htle) (abs_nonneg cl)
        exact h1.trans h2
      have h3 : |cl| * (2 * E / L) = 2 * |cl| * E / L := by ring
      rw [h3] at hupper
      linarith
  · push_neg at hgrad0
    have hbound2 : |(∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl)| ≤
        2 * |cl| * E / L := by
      have hL0b : L0 - b = (∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl) := by
        dsimp [L0]; ring
      have h1 : |(∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl)| =
          |L0 - b| := by rw [hL0b]
      rw [h1]
      have h2 : |L0 - b| ≤ |cl| * t := hbound
      have h3 : |cl| * t ≤ |cl| * (2 * E / L) :=
        mul_le_mul_of_nonneg_left (by simpa [t, ht_def, βa] using htle) (abs_nonneg cl)
      have h4 : |cl| * (2 * E / L) = 2 * |cl| * E / L := by ring
      linarith
    exact hnotB ⟨hclne, hgrad0, by simpa [cl, b, βa] using hbound2⟩

private lemma row_actual_of_left_outside_boundary_m4x8
    {n : ℕ} {row : (Fin (n + 2) → ℝ) × ℝ × Bool}
    {x L E : ℝ} (hL : L = Real.log x) (hLpos : 0 < L)
    (hE0 : 0 < E) (hE4 : E ≤ 1 / 4)
    {a : Fin (n + 1) → ℕ} {q : ℕ}
    (ht0 : 0 ≤ 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L)
    (htpos : 0 < 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L)
    (htle : 1 - (∑ i : Fin (n + 1), Real.log (a i : ℝ) / L) - Real.log (q : ℝ) / L ≤ 2 * E / L)
    (hleft : ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
      (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ)
            (fun i : Fin (n + 1) => Real.log (a i : ℝ) / L)
            (1 - (∑ j : Fin (n + 1), Real.log (a j : ℝ) / L) - u)) i) < row.2.1
      else
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ)
            (fun i : Fin (n + 1) => Real.log (a i : ℝ) / L)
            (1 - (∑ j : Fin (n + 1), Real.log (a j : ℝ) / L) - u)) i) ≤ row.2.1))
    (hnotB : ¬ (row.1 (Fin.last (n + 1)) ≠ 0 ∧
      (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
      |(∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) *
          (Real.log (a i : ℝ) / L)) -
        (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
        2 * |row.1 (Fin.last (n + 1))| * E / L))
    (hzgs : row.1 (Fin.last (n + 1)) ≠ 0 →
      (∀ i : Fin (n + 1), row.1 i.castSucc = row.1 (Fin.last (n + 1))) →
      row.1 (Fin.last (n + 1)) ≠ row.2.1 →
      2 * |row.1 (Fin.last (n + 1))| * E / L <
        |row.1 (Fin.last (n + 1)) - row.2.1|) :
    (if row.2.2 then
      (∑ i : Fin (n + 2), row.1 i *
        (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) < row.2.1
     else
      (∑ i : Fin (n + 2), row.1 i *
        (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) ≤ row.2.1) := by
  classical
  let βa : Fin (n + 1) → ℝ := fun i => Real.log (a i : ℝ) / L
  let cl : ℝ := row.1 (Fin.last (n + 1))
  let b : ℝ := row.2.1
  let L0 : ℝ := cl + ∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i
  let t : ℝ := 1 - (∑ i : Fin (n + 1), βa i) - Real.log (q : ℝ) / L
  have ht_def : t = 1 - (∑ i : Fin (n + 1), βa i) - Real.log (q : ℝ) / L := rfl
  have hleft_aff : (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
      L0 < b else L0 ≤ b) := by
    apply (row_leftSection_iff_m4x8 row βa).mpr
    simpa only [βa] using hleft
  have hshift_iff :
      (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) ≤ b)
      ↔ (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b) := by
    simpa only [L0, cl, b] using row_left_at_m4x8 row βa (le_of_lt htpos)
  have hlogsnoc : (fun i : Fin (n + 2) =>
      Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L) =
      Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [ht_def]
      dsimp [βa]
      field_simp [hLpos.ne']
      ring
    · have h1 : (Fin.snoc (α := fun _ => ℕ) a q) j.castSucc = a j := by
        simp only [Fin.snoc_castSucc]
      have h2 : (Fin.snoc (α := fun _ => ℝ) βa
          (1 - (∑ j : Fin (n + 1), βa j) - t)) j.castSucc = βa j := by
        simp only [Fin.snoc_castSucc]
      rw [h1, h2]
  have hGiff :
      (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) ≤ b)
      ↔ (if row.2.2 then
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) < b
       else
        (∑ i : Fin (n + 2), row.1 i *
          (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i) ≤ b) := by
    have hlogsnoc_apply : ∀ i : Fin (n + 2),
        Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L =
        (Fin.snoc (α := fun _ => ℝ) βa (1 - (∑ j : Fin (n + 1), βa j) - t)) i :=
      fun i => congrFun hlogsnoc i
    simp only [hlogsnoc_apply]
  by_contra hact
  have hnotshift : ¬ (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b) := by
    intro h
    exact hact (hGiff.mpr (hshift_iff.mpr h))
  have hdiff : ¬ ((if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
      L0 < b else L0 ≤ b) ↔ (if row.2.2 then L0 - cl * t < b else L0 - cl * t ≤ b)) := by
    intro hiff
    exact hnotshift (hiff.mp hleft_aff)
  obtain ⟨hclne, hbound⟩ := row_mismatch_m4x8 (s := row.2.2) (cl := cl) (b := b)
    (L0 := L0) (t := t) (le_of_lt htpos) hdiff
  by_cases hgrad0 : ∀ i : Fin (n + 1), row.1 i.castSucc = cl
  · have hL0cl : L0 = cl := by
      dsimp [L0]
      have hzero : (∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := hgrad0 i
        rw [this]
        ring
      rw [hzero]; ring
    by_cases hclb : cl = b
    · -- cl = b: zero_gradient_match gives equivalence
      have hzg := zero_gradient_match_m4x8 (s := row.2.2) (cl := cl) (b := b) (t := t)
        htpos hclb
      apply hnotshift
      have hbase : (if (if row.2.2 then decide (cl ≤ 0) else decide (cl < 0)) then
          cl < b else cl ≤ b) := by
        simpa only [L0, hL0cl] using hleft_aff
      have := hzg.mp hbase
      simpa only [hL0cl] using this
    · have hclbne : cl ≠ b := hclb
      have hlt := hzgs hclne hgrad0 hclbne
      have hupper : |cl - b| ≤ |cl| * (2 * E / L) := by
        have h1 : |L0 - b| ≤ |cl| * t := hbound
        rw [hL0cl] at h1
        have h2 : |cl| * t ≤ |cl| * (2 * E / L) :=
          mul_le_mul_of_nonneg_left (by simpa [t, ht_def, βa] using htle) (abs_nonneg cl)
        exact h1.trans h2
      have h3 : |cl| * (2 * E / L) = 2 * |cl| * E / L := by ring
      rw [h3] at hupper
      linarith
  · push_neg at hgrad0
    have hbound2 : |(∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl)| ≤
        2 * |cl| * E / L := by
      have hL0b : L0 - b = (∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl) := by
        dsimp [L0]; ring
      have h1 : |(∑ i : Fin (n + 1), (row.1 i.castSucc - cl) * βa i) - (b - cl)| =
          |L0 - b| := by rw [hL0b]
      rw [h1]
      have h2 : |L0 - b| ≤ |cl| * t := hbound
      have h3 : |cl| * t ≤ |cl| * (2 * E / L) :=
        mul_le_mul_of_nonneg_left (by simpa [t, ht_def, βa] using htle) (abs_nonneg cl)
      have h4 : |cl| * (2 * E / L) = 2 * |cl| * E / L := by ring
      linarith
    exact hnotB ⟨hclne, hgrad0, by simpa [cl, b, βa] using hbound2⟩

private theorem cell_principal_ge_two_two_sided_m4x8 (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin (n + 2) → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount (n + 2) δ rows x k) / referenceWidth x -
        cellMass (n + 2) δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  intro A hA
  by_cases hbig : 1 ≤ ((n + 2 : ℕ) : ℝ) * δ
  · have hmass0 : cellMass (n + 2) δ rows = 0 :=
      cellMass_mass_zero_m4x8 (n + 2) hδ rows hbig
    obtain ⟨C, X, hX⟩ :=
      window_zero_of_exponent_sum_ge_one_m4x8 (n + 2) hδ rows hbig A hA
    refine ⟨C, max X 1, fun x hx => ?_⟩
    have hXx : X ≤ x := (le_max_left _ _).trans hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hHpos : 0 < referenceWidth x := referenceWidth_pos hx0
    have hsum := hX x hXx
    have hnonneg : 0 ≤ (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount (n + 2) δ rows x k) := by
      apply Finset.sum_nonneg
      intro k hk
      unfold primeCellCount
      positivity
    have hnonnegdiv : 0 ≤ (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount (n + 2) δ rows x k) / referenceWidth x :=
      div_nonneg hnonneg hHpos.le
    rw [hmass0, zero_div, sub_zero, abs_of_nonneg hnonnegdiv]
    exact hsum
  · have hδlt1 : ((n + 2 : ℕ) : ℝ) * δ < 1 := lt_of_not_ge hbig
    have hδhalf : δ < 1 / 2 := by
      have hδlt1' : ((n : ℝ) + 2) * δ < 1 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hδlt1
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      nlinarith [hδ, hδlt1', h2]
    obtain ⟨m, Amat, bvec, strictFlag, hls⟩ := left_section_to_poly_m4x8 n hδ rows
    let P : Set (Fin (n + 1) → ℝ) := {α | ∀ r : Fin m,
      if strictFlag r then (∑ i, Amat r i * α i) < bvec r
      else (∑ i, Amat r i * α i) ≤ bvec r}
    have hPdef_aff : ∀ α : Fin (n + 1) → ℝ, α ∈ P ↔ ∀ r : Fin m,
        if strictFlag r then (∑ i, Amat r i * α i) < bvec r
        else (∑ i, Amat r i * α i) ≤ bvec r := fun α => Iff.rfl
    have hPmem : ∀ α : Fin (n + 1) → ℝ, α ∈ P ↔
        ((∀ i : Fin (n + 1), δ ≤ α i) ∧
          (∑ i : Fin (n + 1), α i) < 1 - δ ∧
          (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
            (if row.2.2 then
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) < row.2.1
            else
              (∑ i : Fin (n + 2), row.1 i *
                (Fin.snoc (α := fun _ => ℝ) α (1 - (∑ j : Fin (n + 1), α j) - u)) i) ≤ row.2.1))) := by
      intro α
      exact (hls α).symm
    have hmass_int : cellMass (n + 2) δ rows =
        ∫ α in P, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
      dsimp [P]
      exact cellMass_eq_integral_poly_m4x8 n hδ rows hls
    have hAe : 0 ≤ A + (n : ℝ) + 10 := by positivity
    have hPU : ∀ α : Fin (n + 1) → ℝ, α ∈ P → ∀ i : Fin (n + 1),
        δ / 2 < α i ∧ α i ≤ 1 := by
      intro α hα i
      have hL := (hPmem α).mp hα
      have hδle := hL.1 i
      have hsum := hL.2.1
      have hnonneg : ∀ j : Fin (n + 1), 0 ≤ α j := fun j => hδ.le.trans (hL.1 j)
      have hle_sum : α i ≤ ∑ j, α j :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      constructor
      · linarith
      · linarith
    have hres : ∀ α : Fin (n + 1) → ℝ, α ∈ P → δ / 2 ≤ 1 - ∑ i, α i := by
      intro α hα
      have hsum := ((hPmem α).mp hα).2.1
      linarith
    obtain ⟨Cp, Xp, hCp, hp⟩ := prime_polytope_density_m4x8 (n := n) (m := m)
      Amat bvec strictFlag P (fun α => Iff.rfl)
      (l := δ / 2) (u := 1) (η := δ / 2) (Ae := A + (n : ℝ) + 10)
      (by positivity) (by linarith) (by linarith) (by norm_num) (by positivity) hPU hres hAe
    obtain ⟨Cw, Xw, hCw, hwin⟩ :=
      prime_count_window_m4x8 (a := δ / 2) (by positivity) (A + (n : ℝ) + 5)
    obtain ⟨Cr, Xr, hCr, hrlay⟩ := rows_layer_sum_m4x8 (n := n) hδ rows
    obtain ⟨Cs, Xs, hCs, hsumlay⟩ := layer_reciprocal_sum_m4x8 (n := n) hδ
      (fun _ : Fin (n + 1) => (1 : ℝ)) ⟨0, Nat.succ_pos n⟩ one_ne_zero (1 - δ)
    obtain ⟨Xex, hXex⟩ := eventually_log_pow_le_referenceWidth_m4x8 (n + 3) hA.le
    obtain ⟨Cpoly, Xpoly, hCpoly, hpoly⟩ :=
      eventually_poly_log_mul_exp_le_m4x8 n A
    obtain ⟨Xpow, hXpow⟩ := eventually_atTop.mp (eventually_rpow_neg_le_exp_m4x8 hδ)
    obtain ⟨XE, hXE⟩ := eventually_atTop.mp
      (eventually_const_mul_exp_lt_m4x8 (M := 1) (C := 1 / 100) zero_le_one (by norm_num))
    have hev : ∀ᶠ x : ℝ in atTop,
        Xp ≤ x ∧ Xw ≤ x ∧ Xr ≤ x ∧ Xs ≤ x ∧ Xex ≤ x ∧ Xpoly ≤ x ∧
        Xpow ≤ x ∧ XE ≤ x ∧ 4 ≤ x ∧
        2 ≤ x ^ (δ / 2) ∧
        (2 : ℝ) ^ (n + 2) ≤ Real.log x ∧
        Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 / 100 ∧
        x ^ (-(δ / 2)) ≤ Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ∧
        (∀ row ∈ rows, row.1 (Fin.last (n + 1)) ≠ 0 →
          (∀ i : Fin (n + 1), row.1 i.castSucc = row.1 (Fin.last (n + 1))) →
          row.1 (Fin.last (n + 1)) ≠ row.2.1 →
          2 * |row.1 (Fin.last (n + 1))| *
            Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) / Real.log x <
            |row.1 (Fin.last (n + 1)) - row.2.1|) := by
      filter_upwards [eventually_ge_atTop Xp, eventually_ge_atTop Xw,
        eventually_ge_atTop Xr, eventually_ge_atTop Xs, eventually_ge_atTop Xex,
        eventually_ge_atTop Xpoly, eventually_ge_atTop Xpow, eventually_ge_atTop XE,
        eventually_ge_atTop (4 : ℝ),
        (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).eventually_ge_atTop 2,
        Real.tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ) ^ (n + 2)),
        eventually_const_mul_exp_lt_m4x8 (M := 1) (C := 1 / 100) zero_le_one (by norm_num),
        eventually_rpow_neg_le_exp_m4x8 hδ,
        eventually_zero_grad_slab_m4x8 rows]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14⟩
      simpa using h12.le
    obtain ⟨X0, hX0⟩ := eventually_atTop.mp hev
    let Cbcoef : ℝ := Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3))
    let Cbig : ℝ := Cp + Cw + 2 * Cbcoef + 10
    have hCbcoef_nn : 0 ≤ Cbcoef := by
      dsimp [Cbcoef]
      apply mul_nonneg hCpoly
      apply mul_nonneg (by linarith [hCr, hCs])
      positivity
    have hCbig : 0 ≤ Cbig := by dsimp [Cbig]; linarith [hCp, hCw, hCbcoef_nn]
    refine ⟨Cbig, max X0 1, fun x hx => ?_⟩
    have hX0x : X0 ≤ x := (le_max_left _ _).trans hx
    have hx1le : 1 ≤ x := (le_max_right X0 1).trans hx
    obtain ⟨hxp, hxw, hxr, hxs, hxex, hxpoly, hxpow, hxE, hx4', hxhalf, hL2pow, hE100, hpowE, hzgs_all⟩ :=
      hX0 x hX0x
    have hx4 : 4 ≤ x := hx4'
    have hx1 : 1 < x := by linarith
    have hx0 : 0 < x := zero_lt_one.trans hx1
    let L : ℝ := Real.log x
    have hL : 0 < L := Real.log_pos hx1
    have hL1 : 1 ≤ L := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
      linarith
    let E : ℝ := Real.exp (-3 * L ^ (1 / 3 : ℝ))
    have hE0 : 0 < E := Real.exp_pos _
    have hE4 : E ≤ 1 / 4 := by linarith [hE100]
    have hH : referenceWidth x = x * E := by dsimp [E, L, referenceWidth]
    have hHpos : 0 < referenceWidth x := referenceWidth_pos hx0
    have hHge1 : 1 ≤ referenceWidth x := by
      have hxpow1 : x ^ (-1 : ℝ) ≤ x ^ (-(δ / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        linarith
      have hinv : 1 / x ≤ x ^ (-(δ / 2)) := by
        have h1 : 1 / x = x ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        rwa [h1]
      have hprod : 1 / x ≤ E := hinv.trans hpowE
      have h1 : 1 ≤ x * E := by
        have := (div_le_iff₀ hx0).mp hprod
        simpa [mul_comm] using this
      rw [hH]
      exact h1
    let w : (Fin (n + 1) → ℕ) → ℝ := fun a => (∏ i, (a i : ℝ))⁻¹
    let beta : ℕ → ℝ := fun p => Real.log (p : ℝ) / L
    let AD : ℕ := ⌊x - referenceWidth x⌋₊
    let Bn : ℕ := ⌊x⌋₊
    let Rset : Finset (Fin (n + 1) → ℕ) :=
      (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 Bn).filter
        (fun a => ∀ i, (a i).Prime ∧ δ ≤ beta (a i))
    let zvec : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℝ) := fun a i => beta (a i)
    let pprod : (Fin (n + 1) → ℕ) → ℕ := fun a => ∏ i, a i
    let lastSet : (Fin (n + 1) → ℕ) → Finset ℕ := fun a =>
      (Finset.Icc 1 Bn).filter (fun q : ℕ =>
        q.Prime ∧ δ ≤ beta q ∧
        (pprod a * q ∈ Finset.Ioc AD Bn) ∧
        (∀ row ∈ rows,
          let α := ∑ i : Fin (n + 2),
            row.1 i * (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))
    let N : (Fin (n + 1) → ℕ) → ℝ := fun a => ((lastSet a).card : ℝ)
    let Pmain : Finset (Fin (n + 1) → ℕ) := Rset.filter (fun a => zvec a ∈ P)
    let Brow : Finset (Fin (n + 1) → ℕ) := Rset.filter (fun a => ∃ row ∈ rows,
      row.1 (Fin.last (n + 1)) ≠ 0 ∧
      (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
      |(∑ i, (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
        (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
        2 * |row.1 (Fin.last (n + 1))| * E / L)
    let Bsum : Finset (Fin (n + 1) → ℕ) := Rset.filter (fun a =>
      |(∑ i, beta (a i)) - (1 - δ)| ≤ 2 * E / L)
    let Bset : Finset (Fin (n + 1) → ℕ) := Brow ∪ Bsum
    let Tgood : Finset (Fin (n + 1) → ℕ) := Pmain \ Bset
    have hWsplit : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount (n + 2) δ rows x k) = ∑ a ∈ Rset, N a := by
      have hcard := sum_primeCellCount_eq_card_tuples_m4x8 (n + 2) (by omega)
        (δ := δ) (x := x) rows
      have hsplit := congrArg (fun m : ℕ => (m : ℝ))
        (card_tuples_eq_sum_last_m4x8 (n := n) (δ := δ) (x := x) rows)
      simp only [Nat.cast_sum] at hsplit
      rw [hcard, hsplit]
    have hBrowSum : (∑ a ∈ Brow, w a) ≤ Cr * (1 + L) ^ n * E := by
      have h := hrlay x hxr
      simpa [w, beta, L, E, Rset, Brow, Bn] using h
    have hτ0 : 0 ≤ 2 * E / L := by positivity
    have hτL : (2 * E / L) * L ≤ |(1 : ℝ)| / 2 := by
      have hT : (2 * E / L) * L = 2 * E := by field_simp [hL.ne']
      rw [hT]
      simp
      linarith
    have hBsumSum : (∑ a ∈ Bsum, w a) ≤ Cs * (1 + L) ^ n * (3 * E) := by
      have h := hsumlay x hxs (2 * E / L) hτ0 hτL
      have hτeq : (2 * E / L) * L + E = 3 * E := by field_simp [hL.ne']; ring
      rw [hτeq] at h
      simpa [w, beta, L, E, Rset, Bsum, Bn, Finset.filter_filter] using h
    have hBsetSum : (∑ a ∈ Bset, w a) ≤ (Cr + 3 * Cs) * (1 + L) ^ n * E := by
      have hsetEq : Bset = Brow ∪ (Bsum \ Brow) := by
        ext a
        simp only [Bset, Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [hsetEq, Finset.sum_union (Finset.disjoint_sdiff)]
      have hsub : (∑ a ∈ Bsum \ Brow, w a) ≤ ∑ a ∈ Bsum, w a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
          (fun a ha _ => by dsimp [w]; positivity)
      calc
        (∑ a ∈ Brow, w a) + ∑ a ∈ Bsum \ Brow, w a
            ≤ Cr * (1 + L) ^ n * E + Cs * (1 + L) ^ n * (3 * E) :=
          add_le_add hBrowSum (hsub.trans hBsumSum)
        _ = (Cr + 3 * Cs) * (1 + L) ^ n * E := by ring
    have hBpoly : (∑ a ∈ Bset, w a) ≤ ((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A) := by
      have h1 := hpoly x hxpoly
      have hpowA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL.le _
      have hbase : (Cr + 3 * Cs) * (1 + L) ^ n * E =
          (Cr + 3 * Cs) * ((1 + L) ^ n * E) := by ring
      have h2 : (Cr + 3 * Cs) * ((1 + L) ^ n * E) ≤ (Cr + 3 * Cs) * (Cpoly * L ^ (-A)) := by
        apply mul_le_mul_of_nonneg_left h1
        exact add_nonneg hCr (mul_nonneg (by norm_num) hCs)
      have h3 : (Cr + 3 * Cs) * (Cpoly * L ^ (-A)) ≤
          ((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A) := by
        have hcoef : (Cr + 3 * Cs) * Cpoly ≤ (Cr + 3 * Cs + 1) * Cpoly := by
          have hnn : 0 ≤ Cr + 3 * Cs := add_nonneg hCr (mul_nonneg (by norm_num) hCs)
          nlinarith [hCpoly]
        calc
          (Cr + 3 * Cs) * (Cpoly * L ^ (-A)) =
              ((Cr + 3 * Cs) * Cpoly) * L ^ (-A) := by ring
          _ ≤ ((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A) :=
              mul_le_mul_of_nonneg_right hcoef hpowA
      calc
        (∑ a ∈ Bset, w a) ≤ (Cr + 3 * Cs) * (1 + L) ^ n * E := hBsetSum
        _ = (Cr + 3 * Cs) * ((1 + L) ^ n * E) := hbase
        _ ≤ (Cr + 3 * Cs) * (Cpoly * L ^ (-A)) := h2
        _ ≤ ((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A) := h3
    let vfac : (Fin (n + 1) → ℕ) → ℝ := fun a => x / (pprod a : ℝ)
    let ufac : (Fin (n + 1) → ℕ) → ℝ := fun a => (x - referenceWidth x) / (pprod a : ℝ)
    let primesInt : (Fin (n + 1) → ℕ) → Finset ℕ := fun a =>
      (Finset.Ioc ⌊ufac a⌋₊ ⌊vfac a⌋₊).filter Nat.Prime
    let M : (Fin (n + 1) → ℕ) → ℝ := fun a => ((primesInt a).card : ℝ)
    let mainW : (Fin (n + 1) → ℕ) → ℝ := fun a =>
      (1 - (∑ i : Fin (n + 1), beta (a i)))⁻¹ *
        (∏ i : Fin (n + 1), ((a i : ℕ) : ℝ)⁻¹)
    let Exact : Finset (Fin (n + 2) → ℕ) :=
      (Fintype.piFinset fun _ : Fin (n + 2) => Finset.Icc 1 Bn).filter
        (fun p => (∏ i, p i) = Bn ∧ ∀ i, (p i).Prime)
    have hRset_data : ∀ a ∈ Rset,
        (∀ i, (a i).Prime ∧ δ ≤ beta (a i)) ∧ (∀ i, a i ∈ Finset.Icc 1 Bn) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨haI, hP⟩ := ha
      rw [Fintype.mem_piFinset] at haI
      exact ⟨hP, haI⟩
    have hLast_subset : ∀ a ∈ Rset, lastSet a ⊆ primesInt a := by
      intro a ha q hq
      obtain ⟨hpa, hIcc⟩ := hRset_data a ha
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      rw [Finset.mem_filter] at hq
      obtain ⟨hqIcc, hqPrime, hqδ, hqprod, hqrows⟩ := hq
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Ioc]
        constructor
        · dsimp [ufac]
          have hxHnonneg : 0 ≤ x - referenceWidth x := by
            have := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
            linarith
          apply (Nat.floor_lt (div_nonneg hxHnonneg hPpos.le)).mpr
          rw [div_lt_iff₀ hPpos]
          have hlt : x - referenceWidth x < ((pprod a * q : ℕ) : ℝ) := by
            exact (Nat.floor_lt hxHnonneg).mp (by simpa [AD] using (Finset.mem_Ioc.mp hqprod).1)
          have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
            push_cast; ring
          linarith
        · dsimp [vfac]
          apply Nat.le_floor
          rw [le_div_iff₀ hPpos]
          have hleProd : ((pprod a * q : ℕ) : ℝ) ≤ x := by
            have h := (Finset.mem_Ioc.mp hqprod).2
            have h1 : ((pprod a * q : ℕ) : ℝ) ≤ (Bn : ℝ) := by exact_mod_cast h
            have h2 : (Bn : ℝ) ≤ x := Nat.floor_le hx0.le
            exact h1.trans h2
          have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
            push_cast; ring
          linarith
      · exact hqPrime
    have hN_le_M : ∀ a ∈ Rset, N a ≤ M a := by
      intro a ha
      dsimp [N, M]
      exact_mod_cast Finset.card_le_card (hLast_subset a ha)
    have hPdata : ∀ a ∈ Pmain,
        (∀ i, δ ≤ beta (a i)) ∧ (∑ i, beta (a i)) < 1 - δ ∧
        (∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
          (if row.2.2 then
            (∑ i : Fin (n + 2), row.1 i *
              (Fin.snoc (α := fun _ => ℝ) (fun i => beta (a i))
                (1 - (∑ j : Fin (n + 1), beta (a j)) - u)) i) < row.2.1
          else
            (∑ i : Fin (n + 2), row.1 i *
              (Fin.snoc (α := fun _ => ℝ) (fun i => beta (a i))
                (1 - (∑ j : Fin (n + 1), beta (a j)) - u)) i) ≤ row.2.1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have h := (hPmem (zvec a)).mp ha.2
      simpa [zvec, beta, L] using h
    have hGood_u_ge : ∀ a ∈ Tgood, x ^ δ ≤ ufac a := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haPmain, haNotB⟩ := ha
      have haR : a ∈ Rset := by
        rw [Finset.mem_filter] at haPmain
        exact haPmain.1
      obtain ⟨hpa, hIcc⟩ := hRset_data a haR
      have hPdataa := hPdata a haPmain
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      have hs_lt : (∑ i, beta (a i)) < 1 - δ := hPdataa.2.1
      have hxpow_prod : x ^ (∑ i, beta (a i)) = (pprod a : ℝ) := by
        dsimp [pprod, beta]
        have h := rpow_sum_log_div_eq_prod_m4x8 hx0 (L := L) rfl hL a (fun i => (hpa i).1.ne_zero)
        simpa only [Nat.cast_prod] using h
      have hufac_eq : ufac a = x * (1 - E) / (pprod a : ℝ) := by
        dsimp [ufac]
        rw [hH]
        ring
      by_contra hcon
      push_neg at hcon
      have hlt1 : x * (1 - E) < x ^ δ * (pprod a : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hcon hPpos
        rw [hufac_eq] at hm
        field_simp [hPpos.ne'] at hm
        simpa [mul_comm] using hm
      have hrhs : x ^ δ * (pprod a : ℝ) = x ^ (δ + ∑ i, beta (a i)) := by
        rw [← hxpow_prod, ← Real.rpow_add hx0]
      have hx1Epos : 0 < x * (1 - E) := by
        have : 0 < 1 - E := by linarith [hE4]
        positivity
      have hxpowpos : 0 < x ^ (δ + ∑ i, beta (a i)) := Real.rpow_pos_of_pos hx0 _
      have hloglt : Real.log (x * (1 - E)) < Real.log (x ^ (δ + ∑ i, beta (a i))) := by
        apply Real.log_lt_log hx1Epos
        rwa [← hrhs]
      rw [Real.log_mul hx0.ne' (by linarith [hE4] : (1 - E) ≠ 0),
        Real.log_rpow hx0] at hloglt
      have hlogx : Real.log x = L := rfl
      rw [hlogx] at hloglt
      have hlogE := log_one_sub_ge_neg_two_exp_m4x8 hE0 hE4
      have hgap : 0 < 1 - δ - ∑ i, beta (a i) := by linarith [hs_lt]
      have hband : |(∑ i, beta (a i)) - (1 - δ)| ≤ 2 * E / L := by
        rw [abs_of_neg (by linarith [hs_lt])]
        rw [le_div_iff₀ hL]
        nlinarith
      have hBsum_mem : a ∈ Bsum := Finset.mem_filter.mpr ⟨haR, hband⟩
      have hBset_mem : a ∈ Bset := Finset.mem_union.mpr (Or.inr hBsum_mem)
      exact haNotB hBset_mem
    have hrow_hold : ∀ a ∈ Tgood, ∀ q ∈ primesInt a, (q : ℝ) < vfac a →
        ∀ row ∈ rows,
          (if row.2.2 then
            (∑ i : Fin (n + 2), row.1 i *
              (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) < row.2.1
           else
            (∑ i : Fin (n + 2), row.1 i *
              (Real.log ((Fin.snoc (α := fun _ => ℕ) a q) i : ℕ) / L)) ≤ row.2.1) := by
      intro a ha q hq hqv row hrow
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haPmain, haNotB⟩ := ha
      have haR : a ∈ Rset := by
        rw [Finset.mem_filter] at haPmain
        exact haPmain.1
      obtain ⟨hpa, hIcc⟩ := hRset_data a haR
      have hPdataa := hPdata a haPmain
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      have hxpow_prod : x ^ (∑ i, beta (a i)) = (pprod a : ℝ) := by
        dsimp [pprod, beta]
        have h := rpow_sum_log_div_eq_prod_m4x8 hx0 (L := L) rfl hL a
          (fun i => (hpa i).1.ne_zero)
        simpa only [Nat.cast_prod] using h
      have hlogP : Real.log (pprod a : ℝ) = ∑ i, Real.log (a i : ℝ) := by
        dsimp [pprod]
        rw [Nat.cast_prod, Real.log_prod]
        intro i _
        exact_mod_cast (hpa i).1.ne_zero
      rw [Finset.mem_filter] at hq
      obtain ⟨hqIoc, hqPrime⟩ := hq
      have hfloor_lt : ⌊ufac a⌋₊ < q := (Finset.mem_Ioc.mp hqIoc).1
      have hq_le_floor : q ≤ ⌊vfac a⌋₊ := (Finset.mem_Ioc.mp hqIoc).2
      have hqposR : 0 < (q : ℝ) := by exact_mod_cast hqPrime.pos
      have hxHnonneg : 0 ≤ x - referenceWidth x := by
        have := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
        linarith
      have hu_pos : 0 < ufac a := by
        dsimp [ufac]
        exact div_pos (by have := referenceWidth_lt_half_x (show 3 ≤ x by linarith); linarith) hPpos
      have hq_gt_u : ufac a < (q : ℝ) := by
        have h1 : ufac a < (⌊ufac a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : ((⌊ufac a⌋₊ : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast (show ⌊ufac a⌋₊ + 1 ≤ q by omega)
        linarith
      have hq_le_v : (q : ℝ) ≤ vfac a := by
        have h := hq_le_floor
        have h' : (q : ℝ) ≤ (⌊vfac a⌋₊ : ℝ) := by exact_mod_cast h
        have hvnn : 0 ≤ vfac a := by
          dsimp [vfac]
          exact div_nonneg hx0.le hPpos.le
        exact h'.trans (Nat.floor_le hvnn)
      have hPq_gt_real : x - referenceWidth x < (pprod a : ℝ) * (q : ℝ) := by
        have hm := (div_lt_iff₀ hPpos).mp hq_gt_u
        simpa [mul_comm] using hm
      have hPq_lt_real : (pprod a : ℝ) * (q : ℝ) < x := by
        have hm := (lt_div_iff₀ hPpos).mp hqv
        simpa [mul_comm] using hm
      have hPq_le_real : (pprod a : ℝ) * (q : ℝ) ≤ x := le_of_lt hPq_lt_real
      have hprodpos : 0 < (pprod a : ℝ) * (q : ℝ) := mul_pos hPpos hqposR
      have ht_eq : 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L =
          Real.log (x / ((pprod a : ℝ) * (q : ℝ))) / L := by
        rw [Real.log_div hx0.ne' hprodpos.ne',
          Real.log_mul hPpos.ne' hqposR.ne', hlogP]
        rw [show Real.log x = L from rfl]
        dsimp [beta]
        rw [← Finset.sum_div]
        field_simp [hL.ne']
        ring
      have htpos : 0 < 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L := by
        rw [ht_eq]
        apply div_pos
        · apply Real.log_pos
          rw [lt_div_iff₀ hprodpos]
          simpa using hPq_lt_real
        · exact hL
      have ht0 : 0 ≤ 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L := le_of_lt htpos
      have htle : 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L ≤ 2 * E / L := by
        rw [ht_eq]
        rw [div_le_iff₀ hL]
        have hR : (2 * E / L) * L = 2 * E := by field_simp [hL.ne']
        rw [hR]
        have h1Epos : 0 < 1 - E := by linarith [hE4]
        have hratio : x / ((pprod a : ℝ) * (q : ℝ)) < 1 / (1 - E) := by
          rw [div_lt_iff₀ hprodpos]
          rw [div_mul_eq_mul_div, lt_div_iff₀ h1Epos]
          have hh : referenceWidth x = x * E := hH
          nlinarith [hPq_gt_real]
        have hloglt := Real.log_lt_log (div_pos hx0 hprodpos) hratio
        have hloginv : Real.log (1 / (1 - E)) = - Real.log (1 - E) := by
          rw [Real.log_div one_ne_zero (by linarith [hE4] : (1 - E) ≠ 0)]
          simp
        rw [hloginv] at hloglt
        have hlogE := log_one_sub_ge_neg_two_exp_m4x8 hE0 hE4
        linarith
      have hnotBrow : ¬ (row.1 (Fin.last (n + 1)) ≠ 0 ∧
          (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
          |(∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
            (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
            2 * |row.1 (Fin.last (n + 1))| * E / L) := by
        intro hC
        have hBrow_mem : a ∈ Brow := Finset.mem_filter.mpr ⟨haR, ⟨row, hrow, hC⟩⟩
        have hBset_mem : a ∈ Bset := Finset.mem_union.mpr (Or.inl hBrow_mem)
        exact haNotB hBset_mem
      exact row_actual_of_left_outside_boundary_m4x8 (row := row) (L := L) (E := E)
        (show L = Real.log x from rfl) hL hE0 hE4 ht0 htpos htle
        (by simpa [beta] using hPdataa.2.2 row hrow) hnotBrow (hzgs_all row hrow)
    have hPrime_mem : ∀ a ∈ Tgood, ∀ q ∈ primesInt a,
        q ∈ lastSet a ∨ ((pprod a * q = Bn) ∧ x = (Bn : ℝ)) := by
      intro a ha q hq
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haPmain, haNotB⟩ := ha
      have haR : a ∈ Rset := by
        rw [Finset.mem_filter] at haPmain
        exact haPmain.1
      obtain ⟨hpa, hIcc⟩ := hRset_data a haR
      have hPdataa := hPdata a haPmain
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      rw [Finset.mem_filter] at hq
      obtain ⟨hqIoc, hqPrime⟩ := hq
      have hfloor_lt : ⌊ufac a⌋₊ < q := (Finset.mem_Ioc.mp hqIoc).1
      have hq_le_floor : q ≤ ⌊vfac a⌋₊ := (Finset.mem_Ioc.mp hqIoc).2
      have hqposR : 0 < (q : ℝ) := by exact_mod_cast hqPrime.pos
      have hxHnonneg : 0 ≤ x - referenceWidth x := by
        have := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
        linarith
      have hu_pos : 0 < ufac a := by
        dsimp [ufac]
        exact div_pos (by have := referenceWidth_lt_half_x (show 3 ≤ x by linarith); linarith) hPpos
      have hq_gt_u : ufac a < (q : ℝ) := by
        have h1 : ufac a < (⌊ufac a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : ((⌊ufac a⌋₊ : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast (show ⌊ufac a⌋₊ + 1 ≤ q by omega)
        linarith
      have hq_le_v : (q : ℝ) ≤ vfac a := by
        have h' : (q : ℝ) ≤ (⌊vfac a⌋₊ : ℝ) := by exact_mod_cast hq_le_floor
        have hvnn : 0 ≤ vfac a := div_nonneg hx0.le hPpos.le
        exact h'.trans (Nat.floor_le hvnn)
      have hPq_gt_real : x - referenceWidth x < (pprod a : ℝ) * (q : ℝ) := by
        have hm := (div_lt_iff₀ hPpos).mp hq_gt_u
        simpa [mul_comm] using hm
      have hPq_le_real : (pprod a : ℝ) * (q : ℝ) ≤ x := by
        have hm := (le_div_iff₀ hPpos).mp hq_le_v
        simpa [mul_comm] using hm
      rcases eq_or_lt_of_le hq_le_v with hqveq | hqvlt
      · -- q = v, exact product
        right
        have hPeq : (pprod a : ℝ) * (q : ℝ) = x := by
          rw [hqveq]
          dsimp [vfac]
          field_simp [hPpos.ne']
        have hcast : ((pprod a * q : ℕ) : ℝ) = x := by push_cast; exact hPeq
        have hfloor_eq : x = (Bn : ℝ) := by
          have hxnat : x = ((pprod a * q : ℕ) : ℝ) := hcast.symm
          dsimp [Bn]
          rw [hxnat, Nat.floor_natCast]
        refine ⟨?_, hfloor_eq⟩
        have : ((pprod a * q : ℕ) : ℝ) = (Bn : ℝ) := by rw [hcast, hfloor_eq]
        exact_mod_cast this
      · -- q < v, in lastSet
        left
        have hu_ge := hGood_u_ge a (by
          rw [Finset.mem_sdiff]
          exact ⟨haPmain, haNotB⟩)
        have hq_ge_xd : x ^ δ ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hu_ge hq_gt_u)
        have hq_gt_xd : x ^ δ < (q : ℝ) := lt_of_le_of_lt hu_ge hq_gt_u
        have hqδ : δ ≤ beta q := by
          have hlogq : δ * L < Real.log (q : ℝ) := by
            have := Real.log_lt_log (Real.rpow_pos_of_pos hx0 δ) hq_gt_xd
            rwa [Real.log_rpow hx0] at this
          dsimp [beta]
          rw [le_div_iff₀ hL]
          linarith
        rw [Finset.mem_filter]
        refine ⟨?_, hqPrime, hqδ, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          constructor
          · exact le_trans (by norm_num) hqPrime.two_le
          · apply Nat.le_floor
            have hvle : vfac a ≤ x := by
              dsimp [vfac]
              rw [div_le_iff₀ hPpos]
              have hPge1 : (1 : ℝ) ≤ (pprod a : ℝ) := by exact_mod_cast hPposNat
              nlinarith
            linarith
        · rw [Finset.mem_Ioc]
          constructor
          · apply (Nat.floor_lt hxHnonneg).mpr
            have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
              push_cast; ring
            rw [hcast]
            exact hPq_gt_real
          · dsimp [Bn]
            exact Nat.le_floor (by push_cast; exact hPq_le_real)
        · intro row hrow
          exact hrow_hold a (by rw [Finset.mem_sdiff]; exact ⟨haPmain, haNotB⟩) q
            (Finset.mem_filter.mpr ⟨hqIoc, hqPrime⟩) hqvlt row hrow
    have hA0 : 0 < δ / 2 := by positivity
    have hwin_bound : ∀ a : Fin (n + 1) → ℕ, 0 < (pprod a : ℝ) →
        (pprod a : ℝ) ≤ x ^ (1 - δ) →
        |(((Finset.Ioc ⌊ufac a⌋₊ ⌊vfac a⌋₊).filter Nat.Prime).card : ℝ) -
            (vfac a - ufac a) / Real.log (vfac a)| ≤
          Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) := by
      intro a hPpos hPle
      have hP1 : (1 : ℝ) ≤ (pprod a : ℝ) := by
        have hposN : 0 < pprod a := by exact_mod_cast hPpos
        have h1N : 1 ≤ pprod a := by omega
        exact_mod_cast h1N
      have hxHpos : 0 < x - referenceWidth x := by
        have := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
        linarith
      have hu_pos : 0 < ufac a := div_pos hxHpos hPpos
      have hu_ge : x ^ (δ / 2) ≤ ufac a := by
        have hPinv : x ^ (-(1 - δ)) ≤ 1 / (pprod a : ℝ) := by
          rw [le_div_iff₀ hPpos]
          calc
            x ^ (-(1 - δ)) * (pprod a : ℝ) ≤ x ^ (-(1 - δ)) * x ^ (1 - δ) :=
              mul_le_mul_of_nonneg_left hPle (Real.rpow_nonneg hx0.le _)
            _ = 1 := by
              rw [← Real.rpow_add hx0]; norm_num
        have hu_eq : ufac a = x * (1 - E) * (1 / (pprod a : ℝ)) := by
          dsimp [ufac]
          rw [hH]
          field_simp [hPpos.ne']
        have hq1 : x * (1 - E) * x ^ (-(1 - δ)) = x ^ δ * (1 - E) := by
          have hxpow : x * x ^ (-(1 - δ)) = x ^ δ := by
            nth_rw 1 [← Real.rpow_one x]
            rw [← Real.rpow_add hx0]
            congr 1; ring
          calc
            x * (1 - E) * x ^ (-(1 - δ)) = (x * x ^ (-(1 - δ))) * (1 - E) := by ring
            _ = x ^ δ * (1 - E) := by rw [hxpow]
        have h1E : (1 / 2 : ℝ) ≤ 1 - E := by linarith
        have hxδsplit : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        have hxhalfpos : 0 < x ^ (δ / 2) := Real.rpow_pos_of_pos hx0 _
        have hxd : x ^ (δ / 2) ≤ x ^ δ * (1 - E) := by
          nlinarith [hxhalf, hxδsplit, h1E, hxhalfpos]
        have hnonneg : 0 ≤ x * (1 - E) := by
          have : 0 ≤ 1 - E := by linarith
          positivity
        calc
          x ^ (δ / 2) ≤ x ^ δ * (1 - E) := hxd
          _ = x * (1 - E) * x ^ (-(1 - δ)) := hq1.symm
          _ ≤ x * (1 - E) * (1 / (pprod a : ℝ)) :=
            mul_le_mul_of_nonneg_left hPinv hnonneg
          _ = ufac a := hu_eq.symm
      have huv : ufac a ≤ vfac a := by
        dsimp [ufac, vfac]
        exact div_le_div_of_nonneg_right (by linarith) hPpos.le
      have hvx : vfac a ≤ x := by
        dsimp [vfac]
        rw [div_le_iff₀ hPpos]
        nlinarith
      have hdiff : vfac a - ufac a = vfac a * E := by
        dsimp [ufac, vfac]
        rw [hH]
        field_simp [hPpos.ne']
        ring
      have hEeq : E = Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
        dsimp [E, L]
      have hwidth : vfac a - ufac a ≤
          vfac a * (4 * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) := by
        rw [hdiff, ← hEeq]
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hx0.le hPpos.le)
        linarith [hE4]
      have h := hwin x hxw (ufac a) (vfac a) (le_trans hu_ge (le_refl _)) huv hvx hwidth
      -- h has |card - (v-u)/log v| ≤ Cw * v * exp(...) * log x ^ (-Aw)
      have hvlog : Real.log (vfac a) = Real.log (vfac a) := rfl
      simpa [E, L, hEeq] using h
    have hmain_term_any : ∀ a : Fin (n + 1) → ℕ, (∀ i, a i ≠ 0) →
        (∑ i, beta (a i)) < 1 →
        (vfac a - ufac a) / Real.log (vfac a) =
          (referenceWidth x / L) * mainW a := by
      intro a hane hs_lt
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (hane i))
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      have hlogP : Real.log (pprod a : ℝ) = ∑ i, Real.log (a i : ℝ) := by
        dsimp [pprod]
        rw [Nat.cast_prod, Real.log_prod]
        intro i _
        exact_mod_cast hane i
      have hlogv : Real.log (vfac a) = L * (1 - ∑ i, beta (a i)) := by
        dsimp [vfac]
        rw [Real.log_div hx0.ne' hPpos.ne', hlogP]
        have hlogx : Real.log x = L := rfl
        rw [hlogx]
        dsimp [beta]
        rw [mul_sub, mul_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hL.ne']
      have hdiffv : vfac a - ufac a = referenceWidth x / (pprod a : ℝ) := by
        dsimp [vfac, ufac]
        field_simp [hPpos.ne']
        ring
      have htpos : 0 < 1 - ∑ i, beta (a i) := by linarith
      rw [hdiffv, hlogv]
      have hprod : ∏ i, ((a i : ℕ) : ℝ)⁻¹ = (pprod a : ℝ)⁻¹ := by
        dsimp [pprod]
        rw [Nat.cast_prod, Finset.prod_inv_distrib]
      dsimp [mainW]
      rw [hprod]
      field_simp [hPpos.ne', hL.ne', htpos.ne']
    have hTgood_point : ∀ a ∈ Tgood,
        |N a - (referenceWidth x / L) * mainW a| ≤
          ((primesInt a \ lastSet a).card : ℝ) +
            Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haPmain, haNotB⟩ := ha
      have haR : a ∈ Rset := by
        rw [Finset.mem_filter] at haPmain
        exact haPmain.1
      obtain ⟨hpa, hIcc⟩ := hRset_data a haR
      have hPposNat : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      have hPpos : (0 : ℝ) < (pprod a : ℝ) := by exact_mod_cast hPposNat
      have hPdat := hPdata a haPmain
      have hs_lt : (∑ i, beta (a i)) < 1 - δ := hPdat.2.1
      have hxpowprod : x ^ (∑ i, beta (a i)) = (pprod a : ℝ) := by
        dsimp [pprod, beta]
        have h := rpow_sum_log_div_eq_prod_m4x8 hx0 (L := L) rfl hL a
          (fun i => (hpa i).1.ne_zero)
        simpa only [Nat.cast_prod] using h
      have hPle : (pprod a : ℝ) ≤ x ^ (1 - δ) := by
        have h1 : x ^ (∑ i, beta (a i)) ≤ x ^ (1 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le hs_lt.le
        rwa [hxpowprod] at h1
      have hw := hwin_bound a hPpos hPle
      have hmain := hmain_term_any a (fun i => (hpa i).1.ne_zero) (by linarith [hs_lt])
      have hscale : vfac a * E = referenceWidth x / (pprod a : ℝ) := by
        dsimp [vfac]
        rw [hH]
        ring
      have hsub := hLast_subset a haR
      have hcard := Finset.card_sdiff_of_subset hsub
      have hcardle := Finset.card_le_card hsub
      have hcast : ((primesInt a \ lastSet a).card : ℝ) =
          ((primesInt a).card : ℝ) - ((lastSet a).card : ℝ) := by
        rw [hcard]
        exact Nat.cast_sub hcardle
      have hNM : |N a - M a| = ((primesInt a \ lastSet a).card : ℝ) := by
        have hle : N a ≤ M a := hN_le_M a haR
        rw [abs_of_nonpos (by linarith)]
        dsimp [M, N]
        linarith [hcast]
      have hdiff_main : |M a - (referenceWidth x / L) * mainW a| ≤
          Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
        have hw' := hw
        rw [hmain] at hw'
        have hw'' : |M a - (referenceWidth x / L) * mainW a| ≤
            Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
          calc
            |M a - (referenceWidth x / L) * mainW a|
                ≤ Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) := by
              simpa [M, primesInt] using hw'
            _ = Cw * (vfac a * E) * L ^ (-(A + (n : ℝ) + 5)) := by ring
            _ = Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
              rw [hscale]
        exact hw''
      calc
        |N a - (referenceWidth x / L) * mainW a|
            = |(N a - M a) + (M a - (referenceWidth x / L) * mainW a)| := by ring_nf
        _ ≤ |N a - M a| + |M a - (referenceWidth x / L) * mainW a| := abs_add_le _ _
        _ ≤ ((primesInt a \ lastSet a).card : ℝ) +
              Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
          rw [hNM]
          linarith
    have hRset_pos : ∀ a ∈ Rset, 0 < (pprod a : ℝ) := by
      intro a ha
      obtain ⟨hpa, _⟩ := hRset_data a ha
      have hposN : 0 < pprod a := by
        dsimp [pprod]
        exact Finset.prod_pos (fun i _ => (hpa i).1.pos)
      exact_mod_cast hposN
    have hB_N_bound : ∀ a ∈ Bset, N a ≤
        (referenceWidth x / (pprod a : ℝ)) *
          (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) := by
      intro a haB
      have haR : a ∈ Rset := by
        simp only [Bset, Finset.mem_union] at haB
        rcases haB with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      obtain ⟨hpa, hIcc⟩ := hRset_data a haR
      have hPpos : 0 < (pprod a : ℝ) := hRset_pos a haR
      have hRHSnn : 0 ≤ (referenceWidth x / (pprod a : ℝ)) *
          (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) := by
        apply mul_nonneg (div_nonneg hHpos.le hPpos.le)
        apply add_nonneg
        · positivity
        · exact mul_nonneg hCw (Real.rpow_nonneg hL.le _)
      by_cases hPle : (pprod a : ℝ) ≤ x ^ (1 - δ)
      · have hlogP : Real.log (pprod a : ℝ) = ∑ i, Real.log (a i : ℝ) := by
          dsimp [pprod]
          rw [Nat.cast_prod, Real.log_prod]
          intro i _
          exact_mod_cast (hpa i).1.ne_zero
        have hs_le : (∑ i, beta (a i)) ≤ 1 - δ := by
          have hplelog := Real.log_le_log hPpos hPle
          rw [Real.log_rpow hx0] at hplelog
          rw [show Real.log x = L from rfl] at hplelog
          have hs_eq : (∑ i, beta (a i)) = Real.log (pprod a : ℝ) / L := by
            rw [hlogP]
            dsimp [beta]
            rw [← Finset.sum_div]
          rw [hs_eq, div_le_iff₀ hL]
          linarith
        have hM_abs := hwin_bound a hPpos hPle
        have hmain := hmain_term_any a (fun i => (hpa i).1.ne_zero) (by linarith [hs_le])
        have ht_ge : δ ≤ 1 - ∑ i, beta (a i) := by linarith [hs_le]
        have hmainW_le : mainW a ≤ 1 / (δ * (pprod a : ℝ)) := by
          dsimp [mainW]
          have hprod : ∏ i, ((a i : ℕ) : ℝ)⁻¹ = (pprod a : ℝ)⁻¹ := by
            dsimp [pprod]
            rw [Nat.cast_prod, Finset.prod_inv_distrib]
          rw [hprod]
          have hinv1 : (1 - ∑ i, beta (a i))⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht_ge
          have hinvP : 0 ≤ (pprod a : ℝ)⁻¹ := inv_nonneg.mpr hPpos.le
          calc
            (1 - ∑ i, beta (a i))⁻¹ * (pprod a : ℝ)⁻¹
                ≤ δ⁻¹ * (pprod a : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hinv1 hinvP
            _ = 1 / (δ * (pprod a : ℝ)) := by
              field_simp [hδ.ne', hPpos.ne']
        have hpartial : M a ≤ (referenceWidth x / L) * mainW a +
            Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) := by
          rw [hmain] at hM_abs
          have hle := (abs_le.mp hM_abs).2
          linarith
        have hscale : vfac a * E = referenceWidth x / (pprod a : ℝ) := by
          dsimp [vfac]
          rw [hH]
          ring
        have hterm1 : (referenceWidth x / L) * mainW a ≤
            (referenceWidth x / (pprod a : ℝ)) * (1 / (δ * L)) := by
          have h1 := mul_le_mul_of_nonneg_left hmainW_le
            (div_nonneg hHpos.le hL.le)
          have heq : (referenceWidth x / L) * (1 / (δ * (pprod a : ℝ))) =
              (referenceWidth x / (pprod a : ℝ)) * (1 / (δ * L)) := by
            field_simp [hL.ne', hδ.ne', hPpos.ne']
          linarith
        have hterm2 : Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) =
            Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
          calc
            Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) =
                Cw * (vfac a * E) * L ^ (-(A + (n : ℝ) + 5)) := by ring
            _ = Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
              rw [hscale]
        have hNle := hN_le_M a haR
        calc
          N a ≤ M a := hNle
          _ ≤ (referenceWidth x / L) * mainW a +
                Cw * vfac a * E * L ^ (-(A + (n : ℝ) + 5)) := hpartial
          _ ≤ (referenceWidth x / (pprod a : ℝ)) * (1 / (δ * L)) +
                Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) := by
            rw [hterm2]; linarith
          _ = (referenceWidth x / (pprod a : ℝ)) *
                (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) := by ring
      · have hlast_empty : lastSet a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          rw [Finset.mem_filter] at hq
          obtain ⟨hqIcc, hqPrime, hqδ, hqprod, hqrows⟩ := hq
          have hq_ge_xd : x ^ δ ≤ (q : ℝ) := by
            have hlog : δ * L ≤ Real.log (q : ℝ) := by
              have := (le_div_iff₀ hL).mp hqδ
              linarith
            have hxeq : Real.log (x ^ δ) = δ * L := Real.log_rpow hx0 δ
            rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 δ)
              (by exact_mod_cast hqPrime.pos)]
            rwa [hxeq]
          have hq_le_v : (q : ℝ) ≤ x / (pprod a : ℝ) := by
            have hmem := Finset.mem_Ioc.mp hqprod
            have hleProd : ((pprod a * q : ℕ) : ℝ) ≤ x := by
              have h1 : ((pprod a * q : ℕ) : ℝ) ≤ (Bn : ℝ) := by exact_mod_cast hmem.2
              have h2 : (Bn : ℝ) ≤ x := Nat.floor_le hx0.le
              exact h1.trans h2
            have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
              push_cast; ring
            rw [hcast] at hleProd
            rw [le_div_iff₀ hPpos]
            nlinarith
          have hvlt : x / (pprod a : ℝ) < x ^ δ := by
            rw [div_lt_iff₀ hPpos]
            have hgt : x ^ (1 - δ) < (pprod a : ℝ) := lt_of_not_ge hPle
            have hxdpos : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
            have hxpow : x ^ (1 - δ) * x ^ δ = x := by
              rw [← Real.rpow_add hx0]
              have hexp : 1 - δ + δ = (1 : ℝ) := by ring
              rw [hexp, Real.rpow_one]
            have := mul_lt_mul_of_pos_right hgt hxdpos
            nlinarith [this, hxpow]
          linarith
        have hN0 : N a = 0 := by dsimp [N]; rw [hlast_empty]; simp
        rw [hN0]
        exact hRHSnn
    let BadOut : Finset (Fin (n + 1) → ℕ) := Rset \ (Pmain ∪ Bset)
    have hBadOut_N : (∑ a ∈ BadOut, N a) ≤ (Exact.card : ℝ) := by
      let Dpairs : Finset (Sigma fun (_ : Fin (n + 1) → ℕ) => ℕ) :=
        BadOut.sigma lastSet
      let f : (Sigma fun (_ : Fin (n + 1) → ℕ) => ℕ) → (Fin (n + 2) → ℕ) :=
        fun s => Fin.snoc (α := fun _ => ℕ) s.1 s.2
      have himg : ∀ s ∈ Dpairs, f s ∈ Exact := by
        intro s hs
        rcases s with ⟨a, q⟩
        change Fin.snoc (α := fun _ => ℕ) a q ∈ Exact
        rw [Finset.mem_sigma] at hs
        obtain ⟨haBad, hqLast⟩ := hs
        rw [Finset.mem_sdiff] at haBad
        obtain ⟨haR, haNotUnion⟩ := haBad
        have haNotPmain : a ∉ Pmain := fun h =>
          haNotUnion (Finset.mem_union.mpr (Or.inl h))
        have haNotBset : a ∉ Bset := fun h =>
          haNotUnion (Finset.mem_union.mpr (Or.inr h))
        obtain ⟨hpa, hIcc⟩ := hRset_data a haR
        have hPpos : 0 < (pprod a : ℝ) := hRset_pos a haR
        rw [Finset.mem_filter] at hqLast
        obtain ⟨hqIcc, hqPrime, hqδ, hqprod, hqrows⟩ := hqLast
        have hqposR : 0 < (q : ℝ) := by exact_mod_cast hqPrime.pos
        have hPq_le : (pprod a : ℝ) * (q : ℝ) ≤ x := by
          have hmem := Finset.mem_Ioc.mp hqprod
          have h1 : ((pprod a * q : ℕ) : ℝ) ≤ (Bn : ℝ) := by exact_mod_cast hmem.2
          have h2 : (Bn : ℝ) ≤ x := Nat.floor_le hx0.le
          have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
            push_cast; ring
          linarith
        have hlogP : Real.log (pprod a : ℝ) = ∑ i, Real.log (a i : ℝ) := by
          dsimp [pprod]
          rw [Nat.cast_prod, Real.log_prod]
          intro i _
          exact_mod_cast (hpa i).1.ne_zero
        have hPq_eq : (pprod a : ℝ) * (q : ℝ) = x := by
          by_contra hne
          have hltPq : (pprod a : ℝ) * (q : ℝ) < x := lt_of_le_of_ne hPq_le hne
          have hs_lt : (∑ i, beta (a i)) < 1 - δ := by
            by_contra hge
            push_neg at hge
            have hnotBsum : a ∉ Bsum := fun h =>
              haNotBset (Finset.mem_union.mpr (Or.inr h))
            have hgt : 2 * E / L < |(∑ i, beta (a i)) - (1 - δ)| :=
              lt_of_not_ge (fun hle => hnotBsum (Finset.mem_filter.mpr ⟨haR, hle⟩))
            have hq_ge_xd : x ^ δ ≤ (q : ℝ) := by
              have hlog : δ * L ≤ Real.log (q : ℝ) := by
                have := (le_div_iff₀ hL).mp hqδ; linarith
              have hxeq : Real.log (x ^ δ) = δ * L := Real.log_rpow hx0 δ
              rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 δ) hqposR]
              rwa [hxeq]
            have hPPle : (pprod a : ℝ) ≤ x ^ (1 - δ) := by
              have hdiv : (pprod a : ℝ) ≤ x / (q : ℝ) := by
                rw [le_div_iff₀ hqposR]; exact hPq_le
              have h2 : x / (q : ℝ) ≤ x / x ^ δ :=
                div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 δ) hq_ge_xd
              have h3 : x / x ^ δ = x ^ (1 - δ) := by
                rw [show (1 : ℝ) - δ = 1 + (-δ) by ring, Real.rpow_add hx0, Real.rpow_one,
                  Real.rpow_neg hx0.le]
                field_simp [Real.rpow_pos_of_pos hx0 δ |>.ne']
              linarith
            have hlogle := Real.log_le_log hPpos hPPle
            rw [Real.log_rpow hx0] at hlogle
            rw [show Real.log x = L from rfl] at hlogle
            have hs_eq : (∑ i, beta (a i)) = Real.log (pprod a : ℝ) / L := by
              rw [hlogP]
              dsimp [beta]
              rw [← Finset.sum_div]
            have hs_le : (∑ i, beta (a i)) ≤ 1 - δ := by
              rw [hs_eq, div_le_iff₀ hL]
              linarith
            have hsge0 : 0 ≤ (∑ i, beta (a i)) - (1 - δ) := by linarith
            rw [abs_of_nonneg hsge0] at hgt
            linarith
          have hnotPz : zvec a ∉ P := fun h => haNotPmain (Finset.mem_filter.mpr ⟨haR, h⟩)
          have hnotAll : ¬ ∀ row ∈ rows, ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
              (if row.2.2 then
                (∑ i : Fin (n + 2), row.1 i *
                  (Fin.snoc (α := fun _ => ℝ) (fun i => beta (a i))
                    (1 - (∑ j : Fin (n + 1), beta (a j)) - u)) i) < row.2.1
              else
                (∑ i : Fin (n + 2), row.1 i *
                  (Fin.snoc (α := fun _ => ℝ) (fun i => beta (a i))
                    (1 - (∑ j : Fin (n + 1), beta (a j)) - u)) i) ≤ row.2.1) := by
            intro hall
            apply hnotPz
            apply (hPmem (zvec a)).mpr
            refine ⟨?_, ?_, hall⟩
            · intro i
              exact (hpa i).2
            · simpa [zvec, beta] using hs_lt
          push_neg at hnotAll
          obtain ⟨row, hrow, hleftfail⟩ := hnotAll
          have hactual := hqrows row hrow
          have hprodpos : 0 < (pprod a : ℝ) * (q : ℝ) := mul_pos hPpos hqposR
          have hxHnonneg : 0 ≤ x - referenceWidth x := by
            have := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
            linarith
          have ht_eq : 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L =
              Real.log (x / ((pprod a : ℝ) * (q : ℝ))) / L := by
            rw [Real.log_div hx0.ne' hprodpos.ne',
              Real.log_mul hPpos.ne' hqposR.ne', hlogP]
            rw [show Real.log x = L from rfl]
            dsimp [beta]
            rw [← Finset.sum_div]
            field_simp [hL.ne']
            ring
          have htpos : 0 < 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L := by
            rw [ht_eq]
            apply div_pos
            · apply Real.log_pos
              rw [lt_div_iff₀ hprodpos]
              simpa using hltPq
            · exact hL
          have ht0 : 0 ≤ 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L := le_of_lt htpos
          have hPq_gt_real : x - referenceWidth x < (pprod a : ℝ) * (q : ℝ) := by
            have had := (Finset.mem_Ioc.mp hqprod).1
            have hfl := (Nat.floor_lt hxHnonneg).mp (by simpa [AD] using had)
            have hcast : ((pprod a * q : ℕ) : ℝ) = (pprod a : ℝ) * (q : ℝ) := by
              push_cast; ring
            rwa [hcast] at hfl
          have htle : 1 - (∑ i, beta (a i)) - Real.log (q : ℝ) / L ≤ 2 * E / L := by
            rw [ht_eq, div_le_iff₀ hL]
            have hR : (2 * E / L) * L = 2 * E := by field_simp [hL.ne']
            rw [hR]
            have h1Epos : 0 < 1 - E := by linarith [hE4]
            have hratio : x / ((pprod a : ℝ) * (q : ℝ)) < 1 / (1 - E) := by
              rw [div_lt_iff₀ hprodpos]
              rw [div_mul_eq_mul_div, lt_div_iff₀ h1Epos]
              have hh : referenceWidth x = x * E := hH
              nlinarith [hPq_gt_real]
            have hloglt := Real.log_lt_log (div_pos hx0 hprodpos) hratio
            have hloginv : Real.log (1 / (1 - E)) = - Real.log (1 - E) := by
              rw [Real.log_div one_ne_zero (by linarith [hE4] : (1 - E) ≠ 0)]
              simp
            rw [hloginv] at hloglt
            have hlogE := log_one_sub_ge_neg_two_exp_m4x8 hE0 hE4
            linarith
          have hnotBrow : ¬ (row.1 (Fin.last (n + 1)) ≠ 0 ∧
              (∃ j : Fin (n + 1), row.1 j.castSucc ≠ row.1 (Fin.last (n + 1))) ∧
              |(∑ i : Fin (n + 1), (row.1 i.castSucc - row.1 (Fin.last (n + 1))) * beta (a i)) -
                (row.2.1 - row.1 (Fin.last (n + 1)))| ≤
                2 * |row.1 (Fin.last (n + 1))| * E / L) := by
            intro hC
            have hBrow_mem : a ∈ Brow := Finset.mem_filter.mpr ⟨haR, ⟨row, hrow, hC⟩⟩
            exact haNotBset (Finset.mem_union.mpr (Or.inl hBrow_mem))
          have hleftcond := row_left_of_actual_outside_boundary_m4x8
            (row := row) (L := L) (E := E) (show L = Real.log x from rfl) hL hE0 hE4
            ht0 htpos htle (by simpa [beta] using hactual) hnotBrow (hzgs_all row hrow)
          have hleft_exists := (row_leftSection_iff_m4x8 row (zvec a)).mp (by
            simpa [zvec, beta, L] using hleftcond)
          obtain ⟨η, hηpos, hηall⟩ := hleft_exists
          obtain ⟨u, hu0, huη, hnotcond⟩ := hleftfail η hηpos
          exact hnotcond (by simpa [zvec] using hηall u hu0 huη)
        have hcastPq : ((pprod a * q : ℕ) : ℝ) = x := by
          push_cast; exact hPq_eq
        have hxBn : x = (Bn : ℝ) := by
          have hxnat : x = ((pprod a * q : ℕ) : ℝ) := hcastPq.symm
          dsimp [Bn]
          rw [hxnat, Nat.floor_natCast]
        have hprodBn : (pprod a * q) = Bn := by
          have : ((pprod a * q : ℕ) : ℝ) = (Bn : ℝ) := by rw [hcastPq, hxBn]
          exact_mod_cast this
        rw [Finset.mem_filter]
        refine ⟨?_, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            exact hqIcc
          · simp only [Fin.snoc_castSucc]
            exact hIcc j
        · have hprod_p : (∏ i : Fin (n + 2), (Fin.snoc (α := fun _ => ℕ) a q) i) =
              (∏ i : Fin (n + 1), a i) * q := by
            rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) =>
              (Fin.snoc (α := fun _ => ℕ) a q) i)]
            simp
          rw [hprod_p]
          simpa [pprod] using hprodBn
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            exact hqPrime
          · simp only [Fin.snoc_castSucc]
            exact (hpa j).1
      have hinj : Set.InjOn f ↑Dpairs := by
        intro s1 hs1 s2 hs2 heq
        rcases s1 with ⟨a1, q1⟩
        rcases s2 with ⟨a2, q2⟩
        have h1 : Fin.snoc (α := fun _ => ℕ) a1 q1 = Fin.snoc (α := fun _ => ℕ) a2 q2 := heq
        have hinit : Fin.init (Fin.snoc (α := fun _ => ℕ) a1 q1) =
            Fin.init (Fin.snoc (α := fun _ => ℕ) a2 q2) := by rw [h1]
        have hinit' : a1 = a2 := by
          simpa only [Fin.init_snoc] using hinit
        have hlast : q1 = q2 := by
          have := congrFun h1 (Fin.last (n + 1))
          simpa only [Fin.snoc_last] using this
        subst a2; subst q2; rfl
      have hcard := Finset.card_le_card_of_injOn f himg hinj
      have hcs : (∑ a ∈ BadOut, (lastSet a).card) = Dpairs.card :=
        (Finset.card_sigma BadOut lastSet).symm
      have hcast : (∑ a ∈ BadOut, N a) = (Dpairs.card : ℝ) := by
        rw [← Nat.cast_sum, hcs]
      rw [hcast]
      exact_mod_cast hcard
    have hDiffSum : (∑ a ∈ Tgood, ((primesInt a \ lastSet a).card : ℝ)) ≤
        (Exact.card : ℝ) := by
      let Dpairs : Finset (Sigma fun (_ : Fin (n + 1) → ℕ) => ℕ) :=
        Tgood.sigma (fun a => primesInt a \ lastSet a)
      let f : (Sigma fun (_ : Fin (n + 1) → ℕ) => ℕ) → (Fin (n + 2) → ℕ) :=
        fun s => Fin.snoc (α := fun _ => ℕ) s.1 s.2
      have himg : ∀ s ∈ Dpairs, f s ∈ Exact := by
        intro s hs
        rcases s with ⟨a, q⟩
        change Fin.snoc (α := fun _ => ℕ) a q ∈ Exact
        rw [Finset.mem_sigma] at hs
        obtain ⟨haT, hqDiff⟩ := hs
        rw [Finset.mem_sdiff] at haT
        obtain ⟨haPmain, haNotB⟩ := haT
        have haR : a ∈ Rset := by
          rw [Finset.mem_filter] at haPmain
          exact haPmain.1
        obtain ⟨hpa, hIcc⟩ := hRset_data a haR
        have hPpos := hRset_pos a haR
        rw [Finset.mem_sdiff] at hqDiff
        obtain ⟨hqPi, hqNotLast⟩ := hqDiff
        rw [Finset.mem_filter] at hqPi
        obtain ⟨hqIoc, hqPrime⟩ := hqPi
        have hPmemT : a ∈ Pmain := haPmain
        have hqposR : 0 < (q : ℝ) := by exact_mod_cast hqPrime.pos
        have hexact := hPrime_mem a (by rw [Finset.mem_sdiff]; exact ⟨haPmain, haNotB⟩)
          q (Finset.mem_filter.mpr ⟨hqIoc, hqPrime⟩)
        have hprodBn : pprod a * q = Bn := by
          rcases hexact with hmem | hp
          · exact absurd hmem hqNotLast
          · exact hp.1
        rw [Finset.mem_filter]
        refine ⟨?_, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            rw [Finset.mem_Icc]
            constructor
            · exact le_trans (by norm_num) hqPrime.two_le
            · apply Nat.le_floor
              have hvnn : 0 ≤ vfac a := div_nonneg hx0.le hPpos.le
              have hle : (q : ℝ) ≤ vfac a := by
                have hqle := (Finset.mem_Ioc.mp hqIoc).2
                have h' : (q : ℝ) ≤ (⌊vfac a⌋₊ : ℝ) := by exact_mod_cast hqle
                exact h'.trans (Nat.floor_le hvnn)
              have hvx : vfac a ≤ x := by
                dsimp [vfac]
                rw [div_le_iff₀ hPpos]
                have hPge1 : (1 : ℝ) ≤ (pprod a : ℝ) := by
                  have hposN : 0 < pprod a := by exact_mod_cast hPpos
                  exact_mod_cast (show 1 ≤ pprod a by omega)
                nlinarith
              linarith
          · simp only [Fin.snoc_castSucc]
            exact hIcc j
        · have hprod_p : (∏ i : Fin (n + 2), (Fin.snoc (α := fun _ => ℕ) a q) i) =
              (∏ i : Fin (n + 1), a i) * q := by
            rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) =>
              (Fin.snoc (α := fun _ => ℕ) a q) i)]
            simp
          rw [hprod_p]
          simpa [pprod] using hprodBn
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            exact hqPrime
          · simp only [Fin.snoc_castSucc]
            exact (hpa j).1
      have hinj : Set.InjOn f ↑Dpairs := by
        intro s1 hs1 s2 hs2 heq
        rcases s1 with ⟨a1, q1⟩
        rcases s2 with ⟨a2, q2⟩
        have h1 : Fin.snoc (α := fun _ => ℕ) a1 q1 = Fin.snoc (α := fun _ => ℕ) a2 q2 := heq
        have hinit : Fin.init (Fin.snoc (α := fun _ => ℕ) a1 q1) =
            Fin.init (Fin.snoc (α := fun _ => ℕ) a2 q2) := by rw [h1]
        have hinit' : a1 = a2 := by
          simpa only [Fin.init_snoc] using hinit
        have hlast : q1 = q2 := by
          have := congrFun h1 (Fin.last (n + 1))
          simpa only [Fin.snoc_last] using this
        subst a2; subst q2; rfl
      have hcard := Finset.card_le_card_of_injOn f himg hinj
      have hcs : (∑ a ∈ Tgood, (primesInt a \ lastSet a).card) = Dpairs.card :=
        (Finset.card_sigma Tgood _).symm
      have hcast : (∑ a ∈ Tgood, ((primesInt a \ lastSet a).card : ℝ)) =
          (Dpairs.card : ℝ) := by
        rw [← Nat.cast_sum, hcs]
      rw [hcast]
      exact_mod_cast hcard
    have hHw : ∀ a : Fin (n + 1) → ℕ,
        referenceWidth x / (pprod a : ℝ) = referenceWidth x * w a := by
      intro a
      dsimp [w, pprod]
      rw [Nat.cast_prod, div_eq_mul_inv]
    have hsumW_T : (∑ a ∈ Tgood, w a) ≤ (1 + L) ^ (n + 1) := by
      have hle := sum_recip_pi_le_m4x8 (n + 1) (x := x) hx1.le
      have hsubT : Tgood ⊆ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 Bn) := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        have haR := (Finset.mem_filter.mp (Finset.mem_filter.mp ha.1).1).1
        exact haR
      have h1 : (∑ a ∈ Tgood, w a) ≤
          ∑ a ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 Bn), w a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun a ha _ => by dsimp [w]; positivity)
      have hBn : Bn = ⌊x⌋₊ := rfl
      have h2 : (∑ a ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 Bn), w a) =
          ∑ a ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊),
            (∏ i, ((a i : ℕ) : ℝ)⁻¹) := by
        simp [w, Bn]
      rw [h2] at h1
      exact h1.trans hle
    have hpowErr : Cw * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1) ≤
        Cw * L ^ (-A) := by
      have hnn : 0 ≤ Cw := hCw
      have hbase : (1 + L) ^ (n + 1) ≤ (2 * L) ^ (n + 1) := by
        apply pow_le_pow_left₀ (by linarith) (by linarith)
      have h2L : (2 * L) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * L ^ (n + 1) := by ring
      have h2n : (2 : ℝ) ^ (n + 1) ≤ L ^ (4 : ℕ) := by
        have h1 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 2) := by
          apply pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : L ≤ L ^ 4 := by
          have hLge1 : 1 ≤ L := hL1
          calc L = L ^ 1 := by ring
            _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        linarith
      have hLnat : L ^ (n + 1) = L ^ ((n + 1 : ℕ) : ℝ) := (Real.rpow_natCast L (n + 1)).symm
      have hL4nat : L ^ (4 : ℕ) = L ^ (4 : ℝ) := (Real.rpow_natCast L 4).symm
      have hcombine : L ^ (n + 1) * L ^ (-(A + (n : ℝ) + 5)) = L ^ (-(A + 4)) := by
        rw [hLnat, ← Real.rpow_add hL]
        congr 1; push_cast; ring
      calc
        Cw * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1)
            ≤ Cw * L ^ (-(A + (n : ℝ) + 5)) * ((2 : ℝ) ^ (n + 1) * L ^ (n + 1)) := by
          rw [h2L] at hbase
          apply mul_le_mul_of_nonneg_left hbase
          exact mul_nonneg hCw (Real.rpow_nonneg hL.le _)
        _ = Cw * ((2 : ℝ) ^ (n + 1) * (L ^ (n + 1) * L ^ (-(A + (n : ℝ) + 5)))) := by ring
        _ = Cw * ((2 : ℝ) ^ (n + 1) * L ^ (-(A + 4))) := by rw [hcombine]
        _ ≤ Cw * (L ^ (4 : ℕ) * L ^ (-(A + 4))) := by
          apply mul_le_mul_of_nonneg_left _ hCw
          exact mul_le_mul_of_nonneg_right h2n (Real.rpow_nonneg hL.le _)
        _ = Cw * L ^ (-A) := by
          rw [hL4nat, ← Real.rpow_add hL]
          congr 2; ring
    have hExact_div : (Exact.card : ℝ) / referenceWidth x ≤ L ^ (-A) := by
      have hB : 2 ≤ Bn := by
        dsimp [Bn]
        apply Nat.le_floor
        exact le_trans (by norm_num : ((2 : ℕ) : ℝ) ≤ 4) hx4
      have hcard0 := card_prime_tuples_prod_eq_le_m4x8 (n + 2) (by omega) hB
      have hlogBn_pos : 0 < Real.log (Bn : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (show 1 < Bn by omega)
      have hlogBn_le : Real.log (Bn : ℝ) ≤ L := by
        have hle : (Bn : ℝ) ≤ x := by
          dsimp [Bn]
          exact Nat.floor_le hx0.le
        have := Real.log_le_log (by exact_mod_cast (show 0 < Bn by omega)) hle
        simpa [L] using this
      have hcardE : (Exact.card : ℝ) ≤ (2 * L) ^ (n + 2) := by
        dsimp [Exact]
        have hle : 2 * Real.log (Bn : ℝ) ≤ 2 * L := by linarith
        calc
          (((Fintype.piFinset fun _ : Fin (n + 2) => Finset.Icc 1 Bn).filter
              (fun p => (∏ i, p i) = Bn ∧ ∀ i, (p i).Prime)).card : ℝ)
              ≤ (2 * Real.log (Bn : ℝ)) ^ (n + 2) := hcard0
          _ ≤ (2 * L) ^ (n + 2) :=
            pow_le_pow_left₀ (by linarith) hle (n + 2)
      have hLpow : (2 : ℝ) ^ (n + 2) ≤ L := by simpa [L] using hL2pow
      have hpow : (2 * L) ^ (n + 2) ≤ L ^ (n + 3) := by
        calc
          (2 * L) ^ (n + 2) = (2 : ℝ) ^ (n + 2) * L ^ (n + 2) := by ring
          _ ≤ L * L ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hLpow (by positivity)
          _ = L ^ (n + 3) := by ring
      have hxexL : L ^ (n + 3) ≤ referenceWidth x * L ^ (-A) := by
        simpa [L] using hXex x hxex
      calc
        (Exact.card : ℝ) / referenceWidth x
            ≤ (2 * L) ^ (n + 2) / referenceWidth x :=
          div_le_div_of_nonneg_right hcardE hHpos.le
        _ ≤ L ^ (n + 3) / referenceWidth x :=
          div_le_div_of_nonneg_right hpow hHpos.le
        _ ≤ (referenceWidth x * L ^ (-A)) / referenceWidth x :=
          div_le_div_of_nonneg_right hxexL hHpos.le
        _ = L ^ (-A) := by field_simp [hHpos.ne']
    have hExactNorm : (Exact.card : ℝ) / referenceWidth x ≤ L ^ (-A) := hExact_div
    have hExactUn : (Exact.card : ℝ) ≤ referenceWidth x * L ^ (-A) := by
      rw [div_le_iff₀ hHpos] at hExactNorm
      linarith
    have hTgood_abs0 : |(∑ a ∈ Tgood, N a) - (referenceWidth x / L) *
          (∑ a ∈ Tgood, mainW a)| ≤
        (Exact.card : ℝ) +
          Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1) := by
      have h1 : (∑ a ∈ Tgood, N a) - (referenceWidth x / L) * (∑ a ∈ Tgood, mainW a) =
          ∑ a ∈ Tgood, (N a - (referenceWidth x / L) * mainW a) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [h1]
      have h2 := Finset.abs_sum_le_sum_abs (fun a => N a - (referenceWidth x / L) * mainW a) Tgood
      have h3 : (∑ a ∈ Tgood, |N a - (referenceWidth x / L) * mainW a|) ≤
          ∑ a ∈ Tgood, (((primesInt a \ lastSet a).card : ℝ) +
            Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5))) :=
        Finset.sum_le_sum hTgood_point
      have h4 : (∑ a ∈ Tgood, (((primesInt a \ lastSet a).card : ℝ) +
            Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)))) =
          (∑ a ∈ Tgood, ((primesInt a \ lastSet a).card : ℝ)) +
            ∑ a ∈ Tgood, Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5)) :=
        Finset.sum_add_distrib
      have h5 : (∑ a ∈ Tgood, Cw * (referenceWidth x / (pprod a : ℝ)) *
            L ^ (-(A + (n : ℝ) + 5))) =
          Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (∑ a ∈ Tgood, w a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hHw a]
        ring
      calc
        |∑ a ∈ Tgood, (N a - (referenceWidth x / L) * mainW a)|
            ≤ ∑ a ∈ Tgood, |N a - (referenceWidth x / L) * mainW a| := h2
        _ ≤ ∑ a ∈ Tgood, (((primesInt a \ lastSet a).card : ℝ) +
              Cw * (referenceWidth x / (pprod a : ℝ)) * L ^ (-(A + (n : ℝ) + 5))) := h3
        _ = (∑ a ∈ Tgood, ((primesInt a \ lastSet a).card : ℝ)) +
              Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (∑ a ∈ Tgood, w a) := by
          rw [h4, h5]
        _ ≤ (Exact.card : ℝ) +
              Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1) := by
          apply add_le_add hDiffSum
          apply mul_le_mul_of_nonneg_left hsumW_T
          exact mul_nonneg (mul_nonneg hCw hHpos.le) (Real.rpow_nonneg hL.le _)
    have hBset_N_final : (∑ a ∈ Bset, N a) ≤ referenceWidth x * Cbcoef * L ^ (-A) := by
      have hsum := Finset.sum_le_sum hB_N_bound
      have hsum_eq : (∑ a ∈ Bset,
            (referenceWidth x / (pprod a : ℝ)) *
              (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5)))) =
          referenceWidth x * (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) *
            (∑ a ∈ Bset, w a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hHw a]
        ring
      have hKnn : 0 ≤ 1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5)) := by
        apply add_nonneg
        · positivity
        · exact mul_nonneg hCw (Real.rpow_nonneg hL.le _)
      have hKle : 1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5)) ≤ 1 / δ + Cw := by
        have h1 : 1 / (δ * L) ≤ 1 / δ := by
          rw [div_le_div_iff₀ (by positivity : 0 < δ * L) hδ]
          nlinarith [hL1]
        have h2 : L ^ (-(A + (n : ℝ) + 5)) ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos hL1
          linarith
        have h3 : Cw * L ^ (-(A + (n : ℝ) + 5)) ≤ Cw * 1 :=
          mul_le_mul_of_nonneg_left h2 hCw
        linarith
      have hBconst_nn : 0 ≤ Cpoly * ((Cr + 3 * Cs + 1) * L ^ (-A)) := by
        apply mul_nonneg hCpoly
        exact mul_nonneg (by linarith [hCr, hCs]) (Real.rpow_nonneg hL.le _)
      calc
        (∑ a ∈ Bset, N a) ≤ ∑ a ∈ Bset,
            (referenceWidth x / (pprod a : ℝ)) *
              (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) := hsum
        _ = referenceWidth x * (1 / (δ * L) + Cw * L ^ (-(A + (n : ℝ) + 5))) *
              (∑ a ∈ Bset, w a) := hsum_eq
        _ ≤ referenceWidth x * (1 / δ + Cw) * (∑ a ∈ Bset, w a) := by
          apply mul_le_mul_of_nonneg_right _
            (Finset.sum_nonneg fun a ha => by dsimp [w]; positivity)
          exact mul_le_mul_of_nonneg_left hKle hHpos.le
        _ ≤ referenceWidth x * (1 / δ + Cw) *
              (((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left hBpoly
          exact mul_nonneg hHpos.le (by positivity)
        _ ≤ referenceWidth x * Cbcoef * L ^ (-A) := by
          rw [show referenceWidth x * (1 / δ + Cw) *
                (((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A))
              = (referenceWidth x * (1 / δ + Cw) * ((Cr + 3 * Cs + 1) * Cpoly)) *
                  L ^ (-A) by ring]
          rw [show referenceWidth x * Cbcoef * L ^ (-A)
              = (referenceWidth x * Cbcoef) * L ^ (-A) by ring]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
          dsimp [Cbcoef]
          have h1 : 0 ≤ 1 / δ + Cw := by positivity
          have h2 : 0 ≤ Cr + 3 * Cs + 1 := by linarith [hCr, hCs]
          have hcoef : (1 / δ + Cw) * ((Cr + 3 * Cs + 1) * Cpoly) ≤
              Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3)) := by
            have hle : (1 / δ + Cw) ≤ 1 / δ + Cw + 3 := by linarith
            calc
              (1 / δ + Cw) * ((Cr + 3 * Cs + 1) * Cpoly)
                  = ((1 / δ + Cw) * (Cr + 3 * Cs + 1)) * Cpoly := by ring
              _ ≤ ((1 / δ + Cw + 3) * (Cr + 3 * Cs + 1)) * Cpoly := by
                apply mul_le_mul_of_nonneg_right _ hCpoly
                exact mul_le_mul_of_nonneg_right hle h2
              _ = Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3)) := by ring
          calc
            referenceWidth x * (1 / δ + Cw) * ((Cr + 3 * Cs + 1) * Cpoly) =
                referenceWidth x * ((1 / δ + Cw) * ((Cr + 3 * Cs + 1) * Cpoly)) := by ring
            _ ≤ referenceWidth x * (Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3))) :=
              mul_le_mul_of_nonneg_left hcoef hHpos.le
            _ = referenceWidth x * (Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3))) := by ring
    have hRset_rest_sum : (∑ a ∈ Rset \ Tgood, N a) ≤
        referenceWidth x * (Cbcoef + 1) * L ^ (-A) := by
      have hsub : Rset \ Tgood ⊆ Bset ∪ BadOut := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        obtain ⟨haR, haNotT⟩ := ha
        by_cases hB : a ∈ Bset
        · exact Finset.mem_union.mpr (Or.inl hB)
        · apply Finset.mem_union.mpr
          right
          rw [Finset.mem_sdiff]
          refine ⟨haR, ?_⟩
          intro hU
          rcases Finset.mem_union.mp hU with hP | hBb
          · exact haNotT (Finset.mem_sdiff.mpr ⟨hP, hB⟩)
          · exact hB hBb
      have hNnn : ∀ a : Fin (n + 1) → ℕ, 0 ≤ N a := by
        intro a; dsimp [N]; positivity
      have h1 : (∑ a ∈ Rset \ Tgood, N a) ≤ ∑ a ∈ Bset ∪ BadOut, N a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hNnn a)
      have h2 : (∑ a ∈ Bset ∪ BadOut, N a) ≤
          (∑ a ∈ Bset, N a) + ∑ a ∈ BadOut, N a := by
        rw [show Bset ∪ BadOut = Bset ∪ (BadOut \ Bset) by
          ext a; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto]
        rw [Finset.sum_union (Finset.disjoint_sdiff)]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := BadOut \ Bset) (t := BadOut)
          Finset.sdiff_subset (fun a ha _ => hNnn a)
        linarith
      calc
        (∑ a ∈ Rset \ Tgood, N a) ≤ (∑ a ∈ Bset, N a) + ∑ a ∈ BadOut, N a := h1.trans h2
        _ ≤ referenceWidth x * Cbcoef * L ^ (-A) + referenceWidth x * L ^ (-A) :=
          add_le_add hBset_N_final (hBadOut_N.trans hExactUn)
        _ = referenceWidth x * (Cbcoef + 1) * L ^ (-A) := by ring
    have hmainW_nonneg : ∀ a ∈ Pmain, 0 ≤ mainW a := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨haR, hzP⟩ := ha
      have hdat := hPdata a (Finset.mem_filter.mpr ⟨haR, hzP⟩)
      have ht : 0 < 1 - ∑ i, beta (a i) := by linarith [hdat.2.1, hδ]
      dsimp [mainW]
      apply mul_nonneg
      · exact inv_nonneg.mpr ht.le
      · exact Finset.prod_nonneg fun i _ => by positivity
    have hSTSP : |(∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)| ≤
        (1 / δ) * (∑ a ∈ Bset, w a) := by
      have hTsub : Tgood ⊆ Pmain := by
        intro a ha; exact (Finset.mem_sdiff.mp ha).1
      have hsplit := Finset.sum_sdiff (f := mainW) hTsub
      have hdiff_eq : (∑ a ∈ Pmain, mainW a) - (∑ a ∈ Tgood, mainW a) =
          ∑ a ∈ Pmain \ Tgood, mainW a := by
        linarith
      have hdiffsub : Pmain \ Tgood ⊆ Bset := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        obtain ⟨haP, haNotT⟩ := ha
        by_contra hB
        exact haNotT (Finset.mem_sdiff.mpr ⟨haP, hB⟩)
      have hmainW_le : ∀ a ∈ Pmain, mainW a ≤ (1 / δ) * w a := by
        intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨haR, hzP⟩ := ha
        obtain ⟨hpa, hIcc⟩ := hRset_data a haR
        have hdat := hPdata a (Finset.mem_filter.mpr ⟨haR, hzP⟩)
        have htge : δ ≤ 1 - ∑ i, beta (a i) := by linarith [hdat.2.1]
        dsimp [mainW]
        have hprod : ∏ i, ((a i : ℕ) : ℝ)⁻¹ = w a := by
          dsimp [w, pprod]
          rw [Finset.prod_inv_distrib]
        rw [hprod]
        have hinv1 : (1 - ∑ i, beta (a i))⁻¹ ≤ (1 / δ) := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le hδ htge
        exact mul_le_mul_of_nonneg_right hinv1 (by dsimp [w]; positivity)
      have hdiff_le : (∑ a ∈ Pmain \ Tgood, mainW a) ≤
          ∑ a ∈ Pmain \ Tgood, (1 / δ) * w a := by
        apply Finset.sum_le_sum
        intro a ha
        exact hmainW_le a (Finset.mem_sdiff.mp ha).1
      have hleB : (∑ a ∈ Pmain \ Tgood, (1 / δ) * w a) ≤
          ∑ a ∈ Bset, (1 / δ) * w a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hdiffsub
        intro a ha _; dsimp [w]; positivity
      have hBsumW := hBpoly
      have h1 : (∑ a ∈ Bset, (1 / δ) * w a) = (1 / δ) * (∑ a ∈ Bset, w a) := by
        rw [Finset.mul_sum]
      have h2 : (∑ a ∈ Pmain, mainW a) - (∑ a ∈ Tgood, mainW a) ≤
          (1 / δ) * (∑ a ∈ Bset, w a) := by
        rw [hdiff_eq]
        exact hdiff_le.trans (hleB.trans (le_of_eq h1))
      have hnonneg : 0 ≤ (∑ a ∈ Pmain, mainW a) - (∑ a ∈ Tgood, mainW a) := by
        have hTsub' := hTsub
        have hsum_le : (∑ a ∈ Tgood, mainW a) ≤ ∑ a ∈ Pmain, mainW a :=
          Finset.sum_le_sum_of_subset_of_nonneg hTsub'
            (fun a ha _ => hmainW_nonneg a ha)
        linarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      exact h2
    have hTset : (Finset.filter (fun p : Fin (n + 1) → ℕ =>
          (fun i => Real.log (p i : ℝ) / Real.log x) ∈ P ∧ ∀ i, (p i).Prime)
        (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 ⌊x⌋₊)) = Pmain := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨haIcc, hzP, hprime⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Fintype.mem_piFinset]; intro i; exact haIcc i
        · intro i
          exact ⟨hprime i, ((hPmem (fun i => Real.log (a i : ℝ) / Real.log x)).mp hzP).1 i⟩
        · simpa [zvec, beta, L] using hzP
      · intro haRf
        dsimp [Pmain] at haRf
        rw [Finset.mem_filter] at haRf
        obtain ⟨haRset, hzP⟩ := haRf
        rw [Finset.mem_filter] at haRset
        obtain ⟨haIcc, hP⟩ := haRset
        rw [Fintype.mem_piFinset] at haIcc
        refine ⟨?_, ?_, fun i => (hP i).1⟩
        · intro i; exact haIcc i
        · simpa [zvec, beta, L] using hzP
    have hpSP : |(∑ a ∈ Pmain, mainW a) - cellMass (n + 2) δ rows| ≤
        Cp * L ^ (-(A + (n : ℝ) + 10)) := by
      have h := hp x hxp
      simpa [hTset, mainW, beta, L, hmass_int] using h
    have hpSP_norm : |(∑ a ∈ Pmain, mainW a) - cellMass (n + 2) δ rows| / L ≤
        Cp * L ^ (-A) := by
      have h1 : |(∑ a ∈ Pmain, mainW a) - cellMass (n + 2) δ rows| / L ≤
          (Cp * L ^ (-(A + (n : ℝ) + 10))) / L := div_le_div_of_nonneg_right hpSP hL.le
      have h2 : (Cp * L ^ (-(A + (n : ℝ) + 10))) / L =
          Cp * L ^ (-(A + (n : ℝ) + 11)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hL]
        congr 2; ring
      have h3 : Cp * L ^ (-(A + (n : ℝ) + 11)) ≤ Cp * L ^ (-A) := by
        apply mul_le_mul_of_nonneg_left _ hCp
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
      linarith
    have hTsubR : Tgood ⊆ Rset := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      have hP := ha.1
      rw [Finset.mem_filter] at hP
      exact hP.1
    have hA1 : |((∑ a ∈ Tgood, N a) - (referenceWidth x / L) *
        (∑ a ∈ Tgood, mainW a)) / referenceWidth x| ≤ (1 + Cw) * L ^ (-A) := by
      rw [abs_div, abs_of_pos hHpos]
      rw [div_le_iff₀ hHpos]
      calc
        |(∑ a ∈ Tgood, N a) - (referenceWidth x / L) * (∑ a ∈ Tgood, mainW a)|
            ≤ (Exact.card : ℝ) +
              Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1) := hTgood_abs0
        _ ≤ referenceWidth x * L ^ (-A) +
              referenceWidth x * (Cw * L ^ (-A)) := by
          apply add_le_add hExactUn
          calc
            Cw * referenceWidth x * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1)
                = referenceWidth x * (Cw * L ^ (-(A + (n : ℝ) + 5)) * (1 + L) ^ (n + 1)) := by ring
            _ ≤ referenceWidth x * (Cw * L ^ (-A)) :=
              mul_le_mul_of_nonneg_left hpowErr hHpos.le
        _ = (1 + Cw) * L ^ (-A) * referenceWidth x := by ring
    have hA2 : |(∑ a ∈ Rset \ Tgood, N a) / referenceWidth x| ≤
        (Cbcoef + 1) * L ^ (-A) := by
      have hnn : 0 ≤ ∑ a ∈ Rset \ Tgood, N a :=
        Finset.sum_nonneg fun a ha => by dsimp [N]; positivity
      rw [abs_of_nonneg (div_nonneg hnn hHpos.le), div_le_iff₀ hHpos]
      calc
        (∑ a ∈ Rset \ Tgood, N a) ≤ referenceWidth x * (Cbcoef + 1) * L ^ (-A) := hRset_rest_sum
        _ = (Cbcoef + 1) * L ^ (-A) * referenceWidth x := by ring
    have hA3 : |((∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)) / L| ≤
        Cbcoef * L ^ (-A) := by
      have h1 : |((∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)) / L| =
          |(∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)| / L := by
        rw [abs_div, abs_of_pos hL]
      rw [h1, div_le_iff₀ hL]
      calc
        |(∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)|
            ≤ (1 / δ) * (∑ a ∈ Bset, w a) := hSTSP
        _ ≤ (1 / δ) * (((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left hBpoly (by positivity)
        _ ≤ Cbcoef * (L * L ^ (-A)) := by
          have hbconst_nn : 0 ≤ (Cr + 3 * Cs + 1) * Cpoly :=
            mul_nonneg (by linarith [hCr, hCs]) hCpoly
          have hcoef : (1 / δ) * ((Cr + 3 * Cs + 1) * Cpoly) ≤
              Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3)) := by
            have hb : 0 ≤ (Cr + 3 * Cs + 1) := by linarith [hCr, hCs]
            have hle : (1 / δ) ≤ 1 / δ + Cw + 3 := by linarith [hCw]
            calc
              (1 / δ) * ((Cr + 3 * Cs + 1) * Cpoly)
                  = ((1 / δ) * (Cr + 3 * Cs + 1)) * Cpoly := by ring
              _ ≤ ((1 / δ + Cw + 3) * (Cr + 3 * Cs + 1)) * Cpoly := by
                apply mul_le_mul_of_nonneg_right _ hCpoly
                exact mul_le_mul_of_nonneg_right hle hb
              _ = Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3)) := by ring
          calc
            (1 / δ) * (((Cr + 3 * Cs + 1) * Cpoly) * L ^ (-A))
                = ((1 / δ) * ((Cr + 3 * Cs + 1) * Cpoly)) * L ^ (-A) := by ring
            _ ≤ (Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3))) * L ^ (-A) :=
              mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL.le _)
            _ ≤ (Cpoly * ((Cr + 3 * Cs + 1) * (1 / δ + Cw + 3))) * (L * L ^ (-A)) := by
              apply mul_le_mul_of_nonneg_left _ hCbcoef_nn
              calc L ^ (-A) = 1 * L ^ (-A) := by ring
                _ ≤ L * L ^ (-A) := mul_le_mul_of_nonneg_right hL1 (Real.rpow_nonneg hL.le _)
        _ = Cbcoef * L ^ (-A) * L := by dsimp [Cbcoef]; ring
    have hmain_eq : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount (n + 2) δ rows x k) / referenceWidth x -
        cellMass (n + 2) δ rows / L =
        ((∑ a ∈ Tgood, N a) - (referenceWidth x / L) * (∑ a ∈ Tgood, mainW a)) / referenceWidth x +
        (∑ a ∈ Rset \ Tgood, N a) / referenceWidth x +
        ((∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)) / L +
        ((∑ a ∈ Pmain, mainW a) - cellMass (n + 2) δ rows) / L := by
      have hsplit := Finset.sum_sdiff (f := N) hTsubR
      rw [hWsplit, ← hsplit]
      field_simp [hHpos.ne', hL.ne']
      ring
    rw [hmain_eq]
    have h0 : (0 : ℝ) ≤ L ^ (-A) := Real.rpow_nonneg hL.le _
    set t1 := ((∑ a ∈ Tgood, N a) - (referenceWidth x / L) *
      (∑ a ∈ Tgood, mainW a)) / referenceWidth x
    set t2 := (∑ a ∈ Rset \ Tgood, N a) / referenceWidth x
    set t3 := ((∑ a ∈ Tgood, mainW a) - (∑ a ∈ Pmain, mainW a)) / L
    set t4 := ((∑ a ∈ Pmain, mainW a) - cellMass (n + 2) δ rows) / L
    have htri : |t1 + t2 + t3 + t4| ≤ |t1| + |t2| + |t3| + |t4| := by
      have h1 : |t1 + t2 + t3 + t4| ≤ |t1 + t2 + t3| + |t4| := abs_add_le _ _
      have h2 : |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ _
      have h3 : |t1 + t2| ≤ |t1| + |t2| := abs_add_le _ _
      linarith
    have ht4 : |t4| ≤ Cp * L ^ (-A) := by
      dsimp [t4]
      rw [abs_div, abs_of_pos hL]
      exact hpSP_norm
    calc
      |t1 + t2 + t3 + t4|
          ≤ |t1| + |t2| + |t3| + |t4| := htri
      _ ≤ (1 + Cw) * L ^ (-A) + (Cbcoef + 1) * L ^ (-A) +
            Cbcoef * L ^ (-A) + Cp * L ^ (-A) := by
        exact add_le_add (add_le_add (add_le_add hA1 hA2) hA3) ht4
      _ = (Cp + Cw + 2 * Cbcoef + 2) * L ^ (-A) := by ring
      _ ≤ Cbig * L ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ h0
        dsimp [Cbig]
        linarith

private theorem cell_principal_two_sided_m4x8 (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  rcases r with _ | _ | n
  · exact cell_principal_dim_zero_two_sided_m4x8 (δ := δ) rows
  · exact cell_principal_dim_one_two_sided_m4x8 (δ := δ) hδ rows
  · exact cell_principal_ge_two_two_sided_m4x8 n hδ rows

/-- LEAF: upper envelope of the principal prime cell window asymptotic. For every positive A
and all sufficiently large x, the window average of the affine prime cell count exceeds the
section mass divided by log x by at most C times log x to the minus A. This is the upper
half of the two-sided estimate, coming from the prime sum to integral comparison on the left
section and the Buchstab integral calculation for the selected cell. -/
theorem leaf_cell_principal_upper (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hC⟩ := cell_principal_two_sided_m4x8 r hδ rows A hA
  exact ⟨C, X, fun x hx => (abs_le.mp (hC x hx)).2⟩

/-- LEAF: lower envelope of the principal prime cell window asymptotic. For every positive A
and all sufficiently large x, the window average of the affine prime cell count falls below
the section mass divided by log x by at most C times log x to the minus A. This is the lower
half of the two-sided estimate, matching the left section integral from below. -/
theorem leaf_cell_principal_lower (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass r δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hC⟩ := cell_principal_two_sided_m4x8 r hδ rows A hA
  exact ⟨C, X, fun x hx => by
    have h := (abs_le.mp (hC x hx)).1
    linarith⟩

/-- A two-sided absolute value bound from one upper and one lower one-sided bound. -/
private theorem split_abs_le_of_two_sides {a b p Cu Cl : ℝ} (hp : 0 ≤ p)
    (hup : a - b ≤ Cu * p) (hlo : b - a ≤ Cl * p) :
    |a - b| ≤ max Cu Cl * p := by
  have h1 : a - b ≤ max Cu Cl * p :=
    hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  have h2 : -(max Cu Cl * p) ≤ a - b := by
    have h := mul_le_mul_of_nonneg_right (le_max_right Cu Cl) hp
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- The two one-sided envelope leaves give the principal cell reference asymptotic with
the sealed statement unchanged. -/
theorem leaf_cell_principal_asymptotic_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cu, Xu, hu⟩ := leaf_cell_principal_upper r hδ rows A hA
  obtain ⟨Cl, Xl, hl⟩ := leaf_cell_principal_lower r hδ rows A hA
  refine ⟨max Cu Cl, max (max Xu Xl) 1, ?_⟩
  intro x hx
  have hxXu : Xu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxXl : Xl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hp : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  exact split_abs_le_of_two_sides hp (hu x hxXu) (hl x hxXl)

end LeanLab.BHP1997.P02Buchstab.Task915
