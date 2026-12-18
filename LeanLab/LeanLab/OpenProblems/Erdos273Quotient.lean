import LeanLab.OpenProblems.Erdos273
import LeanLab.OpenProblems.LeafCandidateCountCertificate
import LeanLab.OpenProblems.Erdos273Reciprocal

/-!
# Quotient covering certificate for Erdős problem 273

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The capacity and translation arguments come from the task841 notebooks in this folder.
The best-class test comes from the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Erdos273Quotient

open LeanLab.OpenProblems.Erdos273
open LeanLab.OpenProblems.Novelty1615
open LeanLab.OpenProblems.Erdos273Reciprocal

private theorem countOr_le {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] <;>
      omega

private theorem countAny_le {α : Type} (xs : List α) (classes : List (α → Bool)) :
    xs.countP (fun x => classes.any (fun p => p x)) ≤
      (classes.map fun p => xs.countP p).sum := by
  induction classes with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.any_cons, List.map_cons, List.sum_cons] using
      Nat.le_trans (countOr_le xs p (fun x => ps.any fun q => q x)) (Nat.add_le_add_left ih _)

private theorem sumCapacity {α : Type} (xs : List α) (classes : List (α → Bool))
    (h : ∀ x ∈ xs, classes.any (fun p => p x)) :
    xs.length ≤ (classes.map fun p => xs.countP p).sum := by
  rw [← List.countP_eq_length.mpr h]
  exact countAny_le xs classes

/-- Each block of length d has the same residue count for p. -/
theorem countBlocks (k d : Nat) (p : Nat → Bool) :
    (List.range (k * d)).countP (fun x => p (x % d)) = k * (List.range d).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k d, List.range_eq_range', ← List.range'_append_1 (s := 0) (m := k * d) (n := d)]
    simp only [Nat.zero_add, ← List.range_eq_range' (n := k * d), List.countP_append]
    rw [ih, List.range'_eq_map_range, List.countP_map, Nat.succ_mul]
    congr 1
    apply List.countP_congr
    intro x hx
    simp only [Function.comp_apply, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hx)]

private theorem countResidue (k d r : Nat) (hr : r < d) :
    (List.range (k * d)).countP (fun x => x % d == r) = k := by
  rw [countBlocks k d (· == r)]
  have hr' : (List.range d).count r = 1 := (List.nodup_range).count_of_mem (List.mem_range.mpr hr)
  have he : (List.range d).countP (· == r) = (List.range d).count r := by
    unfold List.count
    exact List.countP_congr (fun x _ => by simp only [eq_comm])
  rw [he, hr', Nat.mul_one]


private theorem dvd_sub_of_mods {d x y : Nat} (h : x % d = y % d) : d ∣ x - y := by
  have hx : x = d * (x / d) + y % d := by rw [← h, Nat.div_add_mod]
  have hy : y = d * (y / d) + y % d := (Nat.div_add_mod _ _).symm
  refine ⟨x / d - y / d, ?_⟩
  calc
    x - y = (d * (x / d) + y % d) - (d * (y / d) + y % d) := by rw [← hx, ← hy]
    _ = d * (x / d - y / d) := by rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]

private theorem mods_of_dvd_sub {d x y : Nat} (h : d ∣ x - y) (hy : y ≤ x) :
    x % d = y % d := by
  calc
    x % d = (x - y + y) % d := congrArg (· % d) (Nat.sub_add_cancel hy).symm
    _ = ((x - y) % d + y % d) % d := Nat.add_mod _ _ _
    _ = y % d := by simp [Nat.mod_eq_zero_of_dvd h]

private theorem mods_joint {n m x y : Nat} (hn : x % n = y % n) (hm : x % m = y % m) :
    x % Nat.lcm n m = y % Nat.lcm n m := by
  rcases Nat.le_total y x with hy | hx
  · exact mods_of_dvd_sub (Nat.lcm_dvd (dvd_sub_of_mods hn) (dvd_sub_of_mods hm)) hy
  · exact (mods_of_dvd_sub
      (Nat.lcm_dvd (dvd_sub_of_mods hn.symm) (dvd_sub_of_mods hm.symm)) hx).symm

private theorem jointClassCount {L n m u a : Nat} (hn : 0 < n) (hm : 0 < m)
    (hL : Nat.lcm n m ∣ L) :
    (List.range L).countP (fun x => (x % n == u) && (x % m == a)) ≤ L / Nat.lcm n m := by
  classical
  by_cases h : ∃ x, x % n = u ∧ x % m = a
  · obtain ⟨y, hyN, hyM⟩ := h
    let d := Nat.lcm n m
    have hd : 0 < d := Nat.lcm_pos hn hm
    have hmono := List.countP_mono_left
      (l := List.range L)
      (p := fun x => (x % n == u) && (x % m == a))
      (q := fun x => x % d == y % d)
      (by
        intro x _ hx
        have hpair : x % n = u ∧ x % m = a := by simpa using hx
        simpa only [beq_iff_eq] using mods_joint (hpair.1.trans hyN.symm) (hpair.2.trans hyM.symm))
    obtain ⟨k, hk⟩ := hL
    change L = d * k at hk
    have hcount : (List.range L).countP (fun x => x % d == y % d) = L / d := by
      rw [hk, Nat.mul_comm d k, countResidue k d _ (Nat.mod_lt y hd), Nat.mul_div_cancel _ hd]
    exact hcount ▸ hmono
  · have hzero : (List.range L).countP (fun x => (x % n == u) && (x % m == a)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x _ hx
      exact h ⟨x, by simpa using hx⟩
    simp [hzero]


private theorem sum_map_le_map_of_mem {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem projectCount {L Q m a : Nat} {U : List Nat} (hQ : 0 < Q) (hm : 0 < m)
    (hL : Nat.lcm Q m ∣ L) :
    (List.range L).countP (fun x => (U.contains (x % Q)) && (x % m == a))
      ≤ (U.countP fun u => u % Nat.gcd Q m == a % Nat.gcd Q m) * (L / Nat.lcm Q m) := by
  let g := Nat.gcd Q m
  let bin := U.filter (fun u => u % g == a % g)
  let cover := fun u x : Nat => (x % Q == u) && (x % m == a)
  let xs := List.range L
  have hmono := List.countP_mono_left
    (l := xs)
    (p := fun x => U.contains (x % Q) && (x % m == a))
    (q := fun x => (bin.map cover).any (fun pred => pred x))
    (by
      intro x _ hx
      have h : x % Q ∈ U ∧ x % m = a := by simpa using hx
      have hmod : (x % Q) % g = a % g := by
        rw [Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left Q m),
          ← Nat.mod_mod_of_dvd x (Nat.gcd_dvd_right Q m), h.2]
      apply List.any_eq_true.mpr
      refine ⟨cover (x % Q), List.mem_map.mpr ⟨x % Q, ?_, rfl⟩, ?_⟩
      · simpa [bin, hmod] using h.1
      · simp [cover, h.2])
  have hunion := countAny_le xs (bin.map cover)
  have hbound :
      ((bin.map cover).map (fun pred => xs.countP pred)).sum ≤
        (bin.map fun _ => L / Nat.lcm Q m).sum := by
    rw [List.map_map]
    exact sum_map_le_map_of_mem (fun u _ => jointClassCount hQ hm hL (u := u) (a := a))
  have hfinal : (bin.map fun _ => L / Nat.lcm Q m).sum = bin.length * (L / Nat.lcm Q m) := by
    induction bin with
    | nil => simp
    | cons u us ih => simp [Nat.succ_mul, Nat.add_comm]
  have allLe := Nat.le_trans (Nat.le_trans hmono hunion) hbound
  rw [hfinal] at allLe
  simpa only [bin, ← List.countP_eq_length_filter] using allLe


private theorem seed_le_foldMax (xs : List Nat) (seed : Nat) : seed ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left seed x) (ih (max seed x))

private theorem mem_le_foldMax {xs : List Nat} {x : Nat} (hx : x ∈ xs) (seed : Nat) :
    x ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with hxy | hy
    · subst y
      exact Nat.le_trans (Nat.le_max_right seed x) (seed_le_foldMax ys (max seed x))
    · exact ih hy (max seed y)

private def maxBin (g : Nat) (U : List Nat) : Nat :=
  ((List.range g).map (fun a => U.countP (fun u => u % g == a))).foldl max 0

private theorem projectMax {L Q m a : Nat} {U : List Nat}
    (hQ : 0 < Q) (hm : 0 < m) (hL : Nat.lcm Q m ∣ L) :
    (List.range L).countP (fun x => (U.contains (x % Q)) && (x % m == a))
      ≤ maxBin (Nat.gcd Q m) U * (L / Nat.lcm Q m) := by
  refine Nat.le_trans (projectCount hQ hm hL) (Nat.mul_le_mul_right _ ?_)
  apply mem_le_foldMax
  apply List.mem_map.mpr
  exact ⟨a % Nat.gcd Q m, List.mem_range.mpr (Nat.mod_lt a (Nat.gcd_pos_of_pos_left _ hQ)), rfl⟩


private theorem shiftCover {L Q c : Nat} {mods : List Nat} {unfilled : Nat → Bool} (residue : Nat → Nat)
    (hL : 0 < L) (hQ : Q ∣ L) (hQshift : Q ∣ c) (hc : c ≤ L)
    (hmods : ∀ m ∈ mods, m ∣ L)
    (hcover : ∀ x < L, unfilled (x % Q) →
        ∃ m ∈ mods, x % m = residue m % m) :
    ∀ x < L, unfilled (x % Q) →
      ∃ m ∈ mods, x % m = (residue m + c) % m := by
  intro x _ hx
  let z := (x + (L - c)) % L
  have hQz : z % Q = x % Q := by
    dsimp [z]
    rw [Nat.mod_mod_of_dvd _ hQ, Nat.add_mod x,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hQ hQshift), Nat.add_zero, Nat.mod_mod]
  obtain ⟨m, hm, heq⟩ := hcover z (Nat.mod_lt _ hL) (hQz.symm ▸ hx)
  refine ⟨m, hm, ?_⟩
  have hMdvd := hmods m hm
  have hMz : z % m = (x + (L - c)) % m := Nat.mod_mod_of_dvd _ hMdvd
  calc
    x % m = (x + L) % m := by rw [Nat.add_mod x, Nat.mod_eq_zero_of_dvd hMdvd, Nat.add_zero, Nat.mod_mod]
    _ = (x + (L - c) + c) % m := by rw [Nat.add_assoc, Nat.sub_add_cancel hc]
    _ = (z + c) % m := by rw [Nat.add_mod z, hMz, ← Nat.add_mod]
    _ = (residue m + c) % m := by rw [Nat.add_mod z, heq, ← Nat.add_mod]

private def nextUnfilled (Q m r : Nat) (unfilled : Nat → Bool) (x : Nat) : Bool :=
  unfilled (x % Q) && x % m != r

private theorem nextCase {L Q m r : Nat} {mods : List Nat} {unfilled : Nat → Bool}
    {residue : Nat → Nat} (hr : residue m % m = r)
    (hcover : ∀ x < L, unfilled (x % Q) →
      ∃ n ∈ m :: mods, x % n = residue n % n) :
    ∀ x < L, nextUnfilled Q m r unfilled (x % Nat.lcm Q m) →
      ∃ n ∈ mods, x % n = residue n % n := by
  intro x hx hU
  have hAvoid : unfilled (x % Q) = true ∧ x % m ≠ r := by
    simpa [nextUnfilled, Nat.mod_mod_of_dvd x (Nat.dvd_lcm_left Q m),
      Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right Q m)] using hU
  obtain ⟨n, hn, hEq⟩ := hcover x hx hAvoid.1
  rcases List.mem_cons.mp hn with rfl | hn
  · exact False.elim (hAvoid.2 (hEq.trans hr))
  · exact ⟨n, hn, hEq⟩

private def projectedBudget (L Q : Nat) (mods U : List Nat) : Nat :=
  let groups := (mods.map (Nat.gcd Q)).eraseDups
  let maxima := groups.map (fun g => (g, maxBin g U))
  (mods.map fun m =>
    let maximum := (maxima.find? (fun entry => entry.1 == Nat.gcd Q m)).map Prod.snd
    maximum.getD 0 * (L / Nat.lcm Q m)).sum

private theorem maxBin_cached (Q m : Nat) (mods U : List Nat) (hm : m ∈ mods) :
    ((((mods.map (Nat.gcd Q)).eraseDups.map (fun g => (g, maxBin g U))).find?
      (fun entry => entry.1 == Nat.gcd Q m)).map Prod.snd).getD 0 =
      maxBin (Nat.gcd Q m) U := by
  let G := (mods.map (Nat.gcd Q)).eraseDups
  let g := Nat.gcd Q m
  have hg : g ∈ G := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩)
  have hfind : G.find? (fun z => z == g) = some g := by
    cases h : G.find? (fun z => z == g) with
    | none => exact False.elim ((List.find?_eq_none.mp h) g hg (by simp))
    | some z =>
      have hz := beq_iff_eq.mp (List.find?_some (p := fun z => z == g) h)
      subst z
      rfl
  rw [List.find?_map]
  change (((G.find? (fun z => z == g)).map _).map Prod.snd).getD 0 = _
  rw [hfind]
  rfl

private theorem meetBudget {L Q : Nat} {mods : List Nat} {unfilled : Nat → Bool}
    (residue : Nat → Nat) (hQ : 0 < Q) (hQl : Q ∣ L)
    (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L)
    (hcover : ∀ x < L, unfilled (x % Q) → ∃ m ∈ mods, x % m = residue m % m) :
    (L / Q) * ((List.range Q).filter unfilled).length ≤
      projectedBudget L Q mods ((List.range Q).filter unfilled) := by
  let R := (List.range L).filter (fun x => unfilled (x % Q))
  let U := (List.range Q).filter unfilled
  let hit := fun m x : Nat => x % m == residue m % m
  have hU (x : Nat) : U.contains (x % Q) = unfilled (x % Q) := by
    apply Bool.eq_iff_iff.mpr
    simp [U, Nat.mod_lt x hQ]
  have hAll : ∀ x ∈ R, (mods.map hit).any (fun p => p x) := by
    intro x hx
    obtain ⟨hxRange, hxU⟩ := List.mem_filter.mp hx
    obtain ⟨m, hm, heq⟩ := hcover x (List.mem_range.mp hxRange) hxU
    exact List.any_eq_true.mpr ⟨hit m, List.mem_map.mpr ⟨m, hm, rfl⟩, by simpa [hit] using heq⟩
  have hUpper : R.length ≤ projectedBudget L Q mods U := by
    refine Nat.le_trans (sumCapacity _ _ hAll) ?_
    rw [List.map_map]
    unfold projectedBudget
    apply sum_map_le_map_of_mem
    intro m hm
    obtain ⟨hmPos, hmDvd⟩ := hmods m hm
    simp only [Function.comp_apply, List.countP_filter, hit, R, maxBin_cached Q m mods U hm]
    simpa only [Bool.and_comm, hU] using
      (projectMax (L := L) (Q := Q) (m := m) (U := U) (a := residue m % m)
        hQ hmPos (Nat.lcm_dvd hQl hmDvd))
  have hDemand : R.length = (L / Q) * U.length := by
    simp only [R, U, ← List.countP_eq_length_filter]
    obtain ⟨k, hk⟩ := hQl
    rw [hk, Nat.mul_comm Q k, Nat.mul_div_cancel _ hQ]
    exact countBlocks k Q unfilled
  exact hDemand ▸ hUpper

private def shiftOK (L Q m : Nat) : Bool :=
  let g := Nat.gcd Q m
  (List.range m).all fun a =>
    (List.range (m / g)).any fun j =>
      decide (Q * j ≤ L) && ((a + Q * j) % m == a % g)

private theorem chooseShift {L Q m a : Nat} (h : shiftOK L Q m = true) (ha : a < m) :
    ∃ c, c ≤ L ∧ Q ∣ c ∧ (a + c) % m = a % Nat.gcd Q m := by
  have has := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp has
  simp only [Bool.and_eq_true] at hj
  obtain ⟨hbounded, hmod⟩ := hj
  exact ⟨Q * j, of_decide_eq_true hbounded, ⟨j, rfl⟩, beq_iff_eq.mp hmod⟩

private def refute (L : Nat) : List Nat → Nat → (Nat → Bool) → Bool
  | [], _, _ => false
  | m :: ms, Q, unfilled =>
    let U := (List.range Q).filter unfilled
    if projectedBudget L Q (m :: ms) U < (L / Q) * U.length then true
    else shiftOK L Q m && (List.range (Nat.gcd Q m)).all fun r =>
      refute L ms (Nat.lcm Q m) (nextUnfilled Q m r unfilled)

private theorem refuteSound {L Q : Nat} {mods : List Nat} {unfilled : Nat → Bool} (residue : Nat → Nat)
    (hL : 0 < L) (hQ : 0 < Q) (hQl : Q ∣ L)
    (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L) (hcheck : refute L mods Q unfilled = true) :
    ¬ ∀ x < L, unfilled (x % Q) → ∃ m ∈ mods, x % m = residue m % m := by
  induction mods generalizing Q unfilled residue with
  | nil => simp [refute] at hcheck
  | cons m ms ih =>
    intro hcover
    simp only [refute] at hcheck
    split at hcheck
    · rename_i hStrict
      exact Nat.not_lt_of_ge (meetBudget residue hQ hQl hmods hcover) hStrict
    · simp only [Bool.and_eq_true] at hcheck
      have hParts := hcheck
      obtain ⟨hm, hmL⟩ := hmods m (by simp)
      let a := residue m % m
      let g := Nat.gcd Q m
      let r := a % g
      obtain ⟨c, hc, hQc, hmod⟩ := chooseShift hParts.1 (a := a) (Nat.mod_lt _ hm)
      let shifted := fun n => residue n + c
      have hShiftedMod : shifted m % m = r := by
        change (residue m + c) % m = r
        calc
          (residue m + c) % m = (a + c) % m := by
            rw [Nat.add_mod (residue m) c, Nat.add_mod a c]
            simp [a]
          _ = r := hmod
      have hShiftedCover := shiftCover residue hL hQl hQc hc (fun n hn => (hmods n hn).2) hcover
      have hNext := nextCase hShiftedMod hShiftedCover
      have hChild := List.all_eq_true.mp hParts.2 r
        (List.mem_range.mpr (Nat.mod_lt a (Nat.gcd_pos_of_pos_left m hQ)))
      exact ih shifted (Nat.lcm_pos hQ hm) (Nat.lcm_dvd hQl hmL)
        (fun n hn => hmods n (by simp [hn])) hChild hNext

private theorem refuteRoot {L : Nat} {mods : List Nat} (residue : Nat → Nat)
    (hL : 0 < L) (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L)
    (hcheck : refute L mods 1 (fun _ => true) = true) :
    ¬ ∀ x < L, ∃ m ∈ mods, x % m = residue m % m := by
  intro h
  apply refuteSound residue hL (by decide : 0 < 1) (Nat.one_dvd _) hmods hcheck
  exact fun x hx _ => h x hx

/-- List the divisors of a positive period that pass the admissibility sieve. -/
def admissiblePool (L : ℕ) : List ℕ :=
  List.insertionSort (· ≤ ·) ((candidateDivisorList L.primeFactorsList).filter
    (fun m => decide (4 ≤ m) && primeScreen (m + 1)))

private theorem mem_pool {L m : ℕ} (hL : 0 < L) :
    m ∈ admissiblePool L ↔ m ∣ L ∧ 4 ≤ m ∧ primeScreen (m + 1) = true := by
  unfold admissiblePool
  rw [List.mem_insertionSort, List.mem_filter, ← List.mem_toFinset, candidateDivisorList_eq _
    (fun p hp => Nat.prime_of_mem_primeFactorsList hp), Nat.prod_primeFactorsList hL.ne']
  simp [Nat.mem_divisors, hL.ne']

/-- Check that no assignment of residue classes from the admissible pool covers the period. -/
def certificate (L : ℕ) : Bool :=
  refute L (admissiblePool L) 1 (fun _ => true)

/-- A successful certificate rules out a distinct admissible covering with the given period. -/
theorem no_cover_of_certificate (L : ℕ) (hL : 0 < L) (hcert : certificate L = true)
    (S : Finset (ℕ × ℤ)) (hS : Covers S) (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1)
    (hdvd : ∀ s ∈ S, s.1 ∣ L) : False := by
  classical
  let a : ℕ → ℤ := fun m => ∑ s ∈ S.filter (fun s => s.1 = m), s.2
  let residue : ℕ → ℕ := fun m => (a m % (m : ℤ)).toNat
  apply refuteRoot residue hL (fun m hm => by
    obtain ⟨hdiv, hfour, _⟩ := (mem_pool hL).1 hm
    exact ⟨by omega, hdiv⟩) hcert
  intro x _
  obtain ⟨s, hs, hxs⟩ := hS (x : ℤ)
  obtain ⟨p, hprime, hp5, hsp⟩ := hp s hs
  have hm4 : 4 ≤ s.1 := by omega
  have hprime' : (s.1 + 1).Prime := by
    have he : s.1 + 1 = p := by omega
    simpa [he] using hprime
  refine ⟨s.1, (mem_pool hL).2 ⟨hdvd s hs, hm4, primeScreen_of_prime hprime'⟩, ?_⟩
  have hfilter : S.filter (fun t => t.1 = s.1) = {s} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨ht, he⟩ => hi ht hs he, fun he => he.symm ▸ ⟨hs, rfl⟩⟩
  have has : a s.1 = s.2 := by simp [a, hfilter]
  have hm : (0 : ℤ) < (s.1 : ℤ) := by exact_mod_cast (by omega : 0 < s.1)
  have hr : 0 ≤ a s.1 % (s.1 : ℤ) := Int.emod_nonneg _ hm.ne'
  have hmodeq : (x : ℤ) % (s.1 : ℤ) = s.2 % (s.1 : ℤ) := by
    exact (Int.modEq_iff_dvd.mpr hxs).symm
  have hresidue : (residue s.1 : ℤ) = s.2 % (s.1 : ℤ) := by
    change (↑((a s.1 % (s.1 : ℤ)).toNat) : ℤ) = _
    rw [Int.toNat_of_nonneg hr, has]
  have hxres : ((x % s.1 : ℕ) : ℤ) = ((residue s.1 % s.1 : ℕ) : ℤ) := by
    push_cast
    rw [hresidue, Int.emod_emod, hmodeq]
  exact_mod_cast hxres

#print axioms no_cover_of_certificate

end LeanLab.OpenProblems.Erdos273Quotient
