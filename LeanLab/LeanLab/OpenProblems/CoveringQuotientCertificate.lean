import LeanLab.OpenProblems.Erdos273
import LeanLab.OpenProblems.LeafCandidateCountCertificate
import LeanLab.OpenProblems.ReciprocalCertificate

/-!
# Quotient certificates for the Erdős 273 residue search

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

This module promotes the task841 proofs in the quotient and search soundness notebooks.
The search projects uncovered residues to a running period and counts the largest classes
that the remaining moduli can cover. It checks its translation representatives explicitly.
The computational claim appears in the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.CoveringQuotientCertificate

theorem countOr_le {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] <;>
      omega

theorem countAny_le {α : Type} (xs : List α) (classes : List (α → Bool)) :
    xs.countP (fun x => classes.any (fun p => p x)) ≤
      (classes.map fun p => xs.countP p).sum := by
  induction classes with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.any_cons, List.map_cons, List.sum_cons] using
      Nat.le_trans (countOr_le xs p (fun x => ps.any fun q => q x)) (Nat.add_le_add_left ih _)

theorem sumCapacity {α : Type} (xs : List α) (classes : List (α → Bool))
    (h : ∀ x ∈ xs, classes.any (fun p => p x)) :
    xs.length ≤ (classes.map fun p => xs.countP p).sum := by
  rw [← List.countP_eq_length.mpr h]
  exact countAny_le xs classes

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

theorem countResidue (k d r : Nat) (hr : r < d) :
    (List.range (k * d)).countP (fun x => x % d == r) = k := by
  rw [countBlocks k d (· == r)]
  have hr' : (List.range d).count r = 1 := (List.nodup_range).count_of_mem (List.mem_range.mpr hr)
  have he : (List.range d).countP (· == r) = (List.range d).count r := by
    unfold List.count
    exact List.countP_congr (fun x _ => by simp only [eq_comm])
  rw [he, hr', Nat.mul_one]


theorem dvd_sub_of_mods {d x y : Nat} (h : x % d = y % d) : d ∣ x - y := by
  have hx : x = d * (x / d) + y % d := by rw [← h, Nat.div_add_mod]
  have hy : y = d * (y / d) + y % d := (Nat.div_add_mod _ _).symm
  refine ⟨x / d - y / d, ?_⟩
  calc
    x - y = (d * (x / d) + y % d) - (d * (y / d) + y % d) := by rw [← hx, ← hy]
    _ = d * (x / d - y / d) := by rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]

theorem mods_of_dvd_sub {d x y : Nat} (h : d ∣ x - y) (hy : y ≤ x) :
    x % d = y % d := by
  calc
    x % d = (x - y + y) % d := congrArg (· % d) (Nat.sub_add_cancel hy).symm
    _ = ((x - y) % d + y % d) % d := Nat.add_mod _ _ _
    _ = y % d := by simp [Nat.mod_eq_zero_of_dvd h]

theorem mods_joint {n m x y : Nat} (hn : x % n = y % n) (hm : x % m = y % m) :
    x % Nat.lcm n m = y % Nat.lcm n m := by
  rcases Nat.le_total y x with hy | hx
  · exact mods_of_dvd_sub (Nat.lcm_dvd (dvd_sub_of_mods hn) (dvd_sub_of_mods hm)) hy
  · exact (mods_of_dvd_sub
      (Nat.lcm_dvd (dvd_sub_of_mods hn.symm) (dvd_sub_of_mods hm.symm)) hx).symm

theorem jointClassCount {L n m u a : Nat} (hn : 0 < n) (hm : 0 < m)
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


theorem sum_map_le_map_of_mem {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem projectCount {L Q m a : Nat} {U : List Nat} (hQ : 0 < Q) (hm : 0 < m)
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


theorem seed_le_foldMax (xs : List Nat) (seed : Nat) : seed ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left seed x) (ih (max seed x))

theorem mem_le_foldMax {xs : List Nat} {x : Nat} (hx : x ∈ xs) (seed : Nat) :
    x ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with hxy | hy
    · subst y
      exact Nat.le_trans (Nat.le_max_right seed x) (seed_le_foldMax ys (max seed x))
    · exact ih hy (max seed y)

private def packCounts (base : ℕ) (positions : List ℕ) : ℕ :=
  (positions.map (base ^ ·)).sum

private theorem packCounts_parts {base : ℕ} (hb : 0 < base) (r : ℕ) (positions : List ℕ) :
    ∃ low high, packCounts base positions =
      low + base ^ r * (positions.count r + base * high) ∧
      low ≤ positions.length * base ^ (r - 1) ∧ (r = 0 → low = 0) := by
  induction positions with
  | nil =>
    exact ⟨0, 0, by simp [packCounts], by simp, by simp⟩
  | cons a as ih =>
    obtain ⟨low, high, heq, hlow, hzero⟩ := ih
    by_cases hlt : a < r
    · refine ⟨low + base ^ a, high, ?_, ?_, by omega⟩
      · have hne : a ≠ r := hlt.ne
        simp only [packCounts, List.map_cons, List.sum_cons, List.count_cons_of_ne hne]
        change base ^ a + packCounts base as = _
        rw [heq]
        ac_rfl
      · have hexp : a ≤ r - 1 := by omega
        have hp := Nat.pow_le_pow_right hb hexp
        simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hlow hp
    · by_cases hsame : a = r
      · subst a
        refine ⟨low, high, ?_, ?_, hzero⟩
        · simp only [packCounts, List.map_cons, List.sum_cons, List.count_cons_self]
          change base ^ r + packCounts base as = _
          rw [heq]
          ring
        · exact hlow.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      · have ha : r + (a - (r + 1) + 1) = a := by omega
        refine ⟨low, high + base ^ (a - (r + 1)), ?_, ?_, hzero⟩
        · simp only [packCounts, List.map_cons, List.sum_cons, List.count_cons_of_ne hsame]
          change base ^ a + packCounts base as = _
          have hpower : base ^ a = base ^ r * (base * base ^ (a - (r + 1))) := by
            conv_lhs => rw [← ha, pow_add, pow_succ']
          rw [heq, hpower]
          ring
        · exact hlow.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem packCounts_digit {base : ℕ} (r : ℕ) (positions : List ℕ)
    (hbase : positions.length < base) :
    packCounts base positions / base ^ r % base = positions.count r := by
  have hb : 0 < base := by omega
  obtain ⟨low, high, heq, hlow, hzero⟩ := packCounts_parts hb r positions
  have hr : 0 < base ^ r := pow_pos hb _
  have hlt : low < base ^ r := by
    cases r with
    | zero => simp [hzero]
    | succ r =>
      rw [pow_succ']
      exact hlow.trans_lt (Nat.mul_lt_mul_of_pos_right hbase (pow_pos hb _))
  rw [heq, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((List.count_le_length).trans_lt hbase)]

private theorem packedBinCount (U : List ℕ) (g r : ℕ) :
    packCounts (U.length + 1) (U.map (· % g)) / (U.length + 1) ^ r % (U.length + 1) =
      U.countP (fun u => u % g == r) := by
  rw [packCounts_digit _ _ (by simp)]
  simp only [List.count, List.countP_map]
  rfl

def maxBin (Q g : Nat) (U : List Nat) : Nat :=
  if g ≤ 40 then
    let base := U.length + 1
    let counts := packCounts base (U.map (· % g))
    ((List.range g).map (fun a => counts / base ^ a % base)).foldl max 0
  else Q / g

private theorem bin_le_maxBin {Q g a : Nat} {U : List Nat} (hg : 0 < g)
    (hgQ : g ∣ Q) (hU : List.Sublist U (List.range Q)) :
    (U.countP fun u => u % g == a % g) ≤ maxBin Q g U := by
  unfold maxBin
  split
  · rw [← packedBinCount U g (a % g)]
    apply mem_le_foldMax
    exact List.mem_map.mpr ⟨a % g, List.mem_range.mpr (Nat.mod_lt a hg), rfl⟩
  · refine hU.countP_le.trans ?_
    obtain ⟨k, hk⟩ := hgQ
    rw [hk, Nat.mul_comm g k, countResidue k g _ (Nat.mod_lt a hg), Nat.mul_div_cancel _ hg]

theorem projectMax {L Q m a : Nat} {U : List Nat}
    (hQ : 0 < Q) (hm : 0 < m) (hL : Nat.lcm Q m ∣ L) (hU : List.Sublist U (List.range Q)) :
    (List.range L).countP (fun x => (U.contains (x % Q)) && (x % m == a))
      ≤ maxBin Q (Nat.gcd Q m) U * (L / Nat.lcm Q m) :=
  (projectCount hQ hm hL).trans (Nat.mul_le_mul_right _
    (bin_le_maxBin (Nat.gcd_pos_of_pos_left _ hQ) (Nat.gcd_dvd_left Q m) hU))


theorem shiftCover {L Q c : Nat} {U mods : List Nat} (residue : Nat → Nat)
    (hL : 0 < L) (hQ : Q ∣ L) (hQshift : Q ∣ c) (hc : c ≤ L)
    (hmods : ∀ m ∈ mods, m ∣ L)
    (hcover : ∀ x < L, U.contains (x % Q) →
        ∃ m ∈ mods, x % m = residue m % m) :
    ∀ x < L, U.contains (x % Q) →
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

private theorem filter_contains_of_sublist {U R : List Nat} (hU : U.Sublist R)
    (hR : R.Nodup) : R.filter U.contains = U := by
  induction hU with
  | slnil => rfl
  | cons a h ih =>
    rename_i U R
    have ha : a ∉ U := fun hx => (List.nodup_cons.mp hR).1 (h.subset hx)
    simp [ha, ih (List.nodup_cons.mp hR).2]
  | cons_cons a h ih =>
    rename_i U R
    have ha := (List.nodup_cons.mp hR).1
    have hfilter : R.filter (a :: U).contains = R.filter U.contains := by
      apply List.filter_congr
      intro x hx
      have hxa : x ≠ a := fun he => ha (he ▸ hx)
      simp [hxa]
    simpa [hfilter] using congrArg (a :: ·) (ih (List.nodup_cons.mp hR).2)

private def repeatResidues (Q : Nat) (U : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => repeatResidues Q U k ++ U.map (fun u => k * Q + u)

private theorem repeatResidues_eq {Q : Nat} {U : List Nat} (hU : U.Sublist (List.range Q))
    (k : Nat) :
    repeatResidues Q U k = (List.range (k * Q)).filter (fun x => U.contains (x % Q)) := by
  induction k with
  | zero => simp [repeatResidues]
  | succ k ih =>
    rw [repeatResidues, ih, Nat.succ_mul k Q, List.range_eq_range' (n := k * Q + Q),
      ← List.range'_append_1 (s := 0) (m := k * Q) (n := Q)]
    simp only [Nat.zero_add, ← List.range_eq_range' (n := k * Q), List.filter_append]
    have hfilter :
        (List.range Q).filter (fun x => U.contains ((k * Q + x) % Q)) = U := by
      refine (List.filter_congr (fun x hx => ?_)).trans (filter_contains_of_sublist hU List.nodup_range)
      simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hx)]
    simp only [List.range'_eq_map_range, List.filter_map, Function.comp_def, hfilter]

/-- Lift the uncovered residues to the next period and remove the newly covered class. -/
def nextUnfilled (Q m r : Nat) (U : List Nat) : List Nat :=
  (repeatResidues Q U (Nat.lcm Q m / Q)).filter (fun x => x % m != r)

private theorem nextUnfilled_eq {Q m r : Nat} {U : List Nat} (hU : U.Sublist (List.range Q)) :
    nextUnfilled Q m r U =
      (List.range (Nat.lcm Q m)).filter (fun x => U.contains (x % Q) && x % m != r) := by
  rw [nextUnfilled, repeatResidues_eq hU, Nat.div_mul_cancel (Nat.dvd_lcm_left _ _),
    List.filter_filter]
  simp only [Bool.and_comm]

theorem nextCase {L Q m r : Nat} {U mods : List Nat} {residue : Nat → Nat}
    (hr : residue m % m = r) (hU : U.Sublist (List.range Q))
    (hcover : ∀ x < L, U.contains (x % Q) → ∃ n ∈ m :: mods, x % n = residue n % n) :
    ∀ x < L, (nextUnfilled Q m r U).contains (x % Nat.lcm Q m) →
      ∃ n ∈ mods, x % n = residue n % n := by
  intro x hx hUnfilled
  rw [nextUnfilled_eq hU] at hUnfilled
  have hmem := List.mem_filter.mp (List.contains_iff_mem.mp hUnfilled)
  have hAvoid : U.contains (x % Q) = true ∧ x % m ≠ r := by
    simpa [Nat.mod_mod_of_dvd x (Nat.dvd_lcm_left Q m),
      Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right Q m)] using hmem.2
  obtain ⟨n, hn, hEq⟩ := hcover x hx hAvoid.1
  rcases List.mem_cons.mp hn with rfl | hn
  · exact False.elim (hAvoid.2 (hEq.trans hr))
  · exact ⟨n, hn, hEq⟩

/-- Cache the capacity once for each gcd shared by the remaining moduli. -/
def projectedBudget (L Q : Nat) (mods U : List Nat) : Nat :=
  let gcds := (mods.map (Nat.gcd Q)).eraseDups
  let bins := gcds.map (fun g => (g, maxBin Q g U))
  (mods.map fun m => ((bins.lookup (Nat.gcd Q m)).getD 0) * (L / Nat.lcm Q m)).sum

private theorem countUnfilled {Q : Nat} {U : List Nat} (hU : List.Sublist U (List.range Q)) :
    (List.range Q).countP U.contains = U.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.sublist hU)).2
  intro x
  simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]
  exact fun hx => hU.subset hx

theorem meetBudget {L Q : Nat} {U mods : List Nat} (residue : Nat → Nat)
    (hQ : 0 < Q) (hQl : Q ∣ L) (hU : List.Sublist U (List.range Q)) (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L)
    (hcover : ∀ x < L, U.contains (x % Q) → ∃ m ∈ mods, x % m = residue m % m) :
    (L / Q) * U.length ≤ projectedBudget L Q mods U := by
  let R := (List.range L).filter (fun x => U.contains (x % Q))
  let hit := fun m x : Nat => x % m == residue m % m
  have hAll : ∀ x ∈ R, (mods.map hit).any (fun p => p x) := by
    intro x hx
    obtain ⟨hxRange, hxU⟩ := List.mem_filter.mp hx
    obtain ⟨m, hm, he⟩ := hcover x (List.mem_range.mp hxRange) hxU
    exact List.any_eq_true.mpr ⟨hit m, List.mem_map.mpr ⟨m, hm, rfl⟩, by simpa [hit] using he⟩
  have hUpper : R.length ≤ projectedBudget L Q mods U := by
    refine Nat.le_trans (sumCapacity _ _ hAll) ?_
    rw [List.map_map]
    unfold projectedBudget
    apply sum_map_le_map_of_mem
    intro m hm
    obtain ⟨hmPos, hmDvd⟩ := hmods m hm
    have hmem : Nat.gcd Q m ∈ (mods.map (Nat.gcd Q)).eraseDups := by
      simpa using (List.mem_map.mpr ⟨m, hm, rfl⟩ : Nat.gcd Q m ∈ mods.map (Nat.gcd Q))
    rw [List.lookup_graph _ hmem]
    simp only [Option.getD_some, Function.comp_apply, List.countP_filter, hit, R]
    simpa only [Bool.and_comm] using
      (projectMax (L := L) (Q := Q) (m := m) (U := U) (a := residue m % m)
        hQ hmPos (Nat.lcm_dvd hQl hmDvd) hU)
  have hDemand : R.length = (L / Q) * (List.range Q).countP U.contains := by
    rw [← List.countP_eq_length_filter]
    obtain ⟨k, hk⟩ := hQl
    rw [hk, Nat.mul_comm Q k, Nat.mul_div_cancel _ hQ]
    exact countBlocks k Q U.contains
  rw [countUnfilled hU] at hDemand
  exact hDemand ▸ hUpper


def shiftOK (L Q m : Nat) : Bool :=
  let g := Nat.gcd Q m
  (List.range m).all fun a =>
    (List.range (m / g)).any fun j =>
      decide (Q * j ≤ L) && ((a + Q * j) % m == a % g)

theorem chooseShift {L Q m a : Nat} (h : shiftOK L Q m = true) (ha : a < m) :
    ∃ c, c ≤ L ∧ Q ∣ c ∧ (a + c) % m = a % Nat.gcd Q m := by
  have has := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp has
  simp only [Bool.and_eq_true] at hj
  obtain ⟨hbounded, hmod⟩ := hj
  exact ⟨Q * j, of_decide_eq_true hbounded, ⟨j, rfl⟩, beq_iff_eq.mp hmod⟩

def refute (L : Nat) : List Nat → Nat → List Nat → Bool
  | [], _, _ => false
  | m :: ms, Q, U =>
    if projectedBudget L Q (m :: ms) U < (L / Q) * U.length then true
    else shiftOK L Q m && (List.range (Nat.gcd Q m)).all fun r =>
      refute L ms (Nat.lcm Q m) (nextUnfilled Q m r U)

theorem refute_of_children {L Q m : ℕ} {U ms : List ℕ}
    (hshift : shiftOK L Q m = true)
    (hchildren : ∀ r < Nat.gcd Q m, refute L ms (Nat.lcm Q m) (nextUnfilled Q m r U) = true) :
    refute L (m :: ms) Q U = true := by
  simp only [refute]
  split
  · rfl
  · simp only [hshift, Bool.true_and, List.all_eq_true, List.mem_range]
    exact hchildren

theorem refuteSound {L Q : Nat} {U mods : List Nat} (residue : Nat → Nat)
    (hL : 0 < L) (hQ : 0 < Q) (hQl : Q ∣ L) (hU : List.Sublist U (List.range Q))
    (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L) (hcheck : refute L mods Q U = true) :
    ¬ ∀ x < L, U.contains (x % Q) → ∃ m ∈ mods, x % m = residue m % m := by
  induction mods generalizing Q U residue with
  | nil => simp [refute] at hcheck
  | cons m ms ih =>
    intro hcover
    simp only [refute] at hcheck
    split at hcheck
    · rename_i hStrict
      exact Nat.not_lt_of_ge (meetBudget residue hQ hQl hU hmods hcover) hStrict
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
      have hNext := nextCase hShiftedMod hU hShiftedCover
      have hChild := List.all_eq_true.mp hParts.2 r
        (List.mem_range.mpr (Nat.mod_lt a (Nat.gcd_pos_of_pos_left m hQ)))
      exact ih shifted (Nat.lcm_pos hQ hm) (Nat.lcm_dvd hQl hmL)
        (by rw [nextUnfilled_eq hU]; exact List.filter_sublist ..) (fun n hn => hmods n (by simp [hn])) hChild hNext

theorem refuteRoot {L : Nat} {mods : List Nat} (residue : Nat → Nat)
    (hL : 0 < L) (hmods : ∀ m ∈ mods, 0 < m ∧ m ∣ L)
    (hcheck : refute L mods 1 [0] = true) :
    ¬ ∀ x < L, ∃ m ∈ mods, x % m = residue m % m := by
  intro h
  apply refuteSound residue hL (by decide : 0 < 1) (Nat.one_dvd _) (by simp) hmods hcheck
  exact fun x hx _ => h x hx

open LeanLab.OpenProblems.Erdos273
open LeanLab.OpenProblems.Novelty1615
open LeanLab.OpenProblems.ReciprocalCertificate

private def insertModulus (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | n :: ns => if m ≤ n then m :: n :: ns else n :: insertModulus m ns

private def sortModuli : List ℕ → List ℕ
  | [] => []
  | m :: ms => insertModulus m (sortModuli ms)

private theorem mem_insertModulus {d m : ℕ} {ms : List ℕ} :
    d ∈ insertModulus m ms ↔ d = m ∨ d ∈ ms := by
  induction ms with
  | nil => simp [insertModulus]
  | cons n ns ih =>
    unfold insertModulus
    split <;> simp [ih, or_left_comm]

private theorem mem_sortModuli {d : ℕ} {ms : List ℕ} : d ∈ sortModuli ms ↔ d ∈ ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [sortModuli, mem_insertModulus, ih]

/-- All even divisors with successors that pass the prime filter. Sorting puts small moduli first
in the quotient search. -/
def coveringPool (L : ℕ) : List ℕ :=
  sortModuli (((candidateDivisorList (L / 2).primeFactorsList).filter passesPrimeTest).map (2 * ·))

private theorem mem_coveringPool_iff {L m : ℕ} (hL : 0 < L / 2) :
    m ∈ coveringPool L ↔ ∃ d, d ∣ L / 2 ∧ passesPrimeTest d = true ∧ m = 2 * d := by
  have hdivs : (candidateDivisorList (L / 2).primeFactorsList).toFinset = (L / 2).divisors := by
    rw [candidateDivisorList_eq _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp),
      Nat.prod_primeFactorsList hL.ne']
  have hmem : ∀ d, d ∈ candidateDivisorList (L / 2).primeFactorsList ↔ d ∣ L / 2 := by
    intro d
    rw [← List.mem_toFinset, hdivs, Nat.mem_divisors, and_iff_left hL.ne']
  simp only [coveringPool, mem_sortModuli, List.mem_map, List.mem_filter, hmem]
  simp only [eq_comm, and_assoc]

def checkCoveringLCM (L : ℕ) : Bool :=
  refute L (coveringPool L) 1 [0]

/-- An accepted quotient search excludes a covering with eligible moduli dividing the supplied
even period. The residue function extends the given family to the whole screened pool. -/
theorem not_covers_of_checkCoveringLCM {L : ℕ} {S : Finset (ℕ × ℤ)}
    (hL : 0 < L) (heven : 2 ∣ L)
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hdiv : ∀ s ∈ S, s.1 ∣ L)
    (hprime : ∀ s ∈ S, (s.1 + 1).Prime ∧ 4 ≤ s.1)
    (hcheck : checkCoveringLCM L = true) : ¬ Covers S := by
  classical
  have hhalf : 0 < L / 2 := by omega
  have hdouble : 2 * (L / 2) = L := by omega
  have hpool : ∀ m ∈ coveringPool L, 0 < m ∧ m ∣ L := by
    intro m hm
    obtain ⟨d, hd, _, rfl⟩ := (mem_coveringPool_iff hhalf).mp hm
    refine ⟨by have := Nat.pos_of_dvd_of_pos hd hhalf; omega, ?_⟩
    simpa only [hdouble] using Nat.mul_dvd_mul_left 2 hd
  let residue (m : ℕ) : ℕ :=
    if h : ∃ s ∈ S, s.1 = m then (h.choose.2 % (m : ℤ)).toNat else 0
  intro hS
  apply refuteRoot residue hL hpool hcheck
  intro x _
  obtain ⟨s, hs, hx⟩ := hS x
  have hprime' := hprime s hs
  have hodd := hprime'.1.eq_two_or_odd.resolve_left (by omega)
  have hform : s.1 = 2 * (s.1 / 2) := by omega
  have hsDvd : s.1 / 2 ∣ L / 2 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    simpa only [← hform, hdouble] using hdiv s hs
  have hpForm : (2 * (s.1 / 2) + 1).Prime := by simpa only [← hform] using hprime'.1
  have hsPool : s.1 ∈ coveringPool L :=
    (mem_coveringPool_iff hhalf).mpr
      ⟨s.1 / 2, hsDvd, passesPrimeTest_of_prime (by omega) hpForm, hform⟩
  refine ⟨s.1, hsPool, ?_⟩
  have hExists : ∃ t ∈ S, t.1 = s.1 := ⟨s, hs, rfl⟩
  have htEq : hExists.choose = s := hinj hExists.choose_spec.1 hs hExists.choose_spec.2
  have hrEq : residue s.1 = (s.2 % (s.1 : ℤ)).toNat := by
    dsimp only [residue]
    rw [dite_eq_left hExists, htEq]
  have hmod : (x : ℤ) % (s.1 : ℤ) = s.2 % (s.1 : ℤ) :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hx)
  rw [hrEq]
  have hNat : x % s.1 = (s.2 % (s.1 : ℤ)).toNat := by
    simpa only [← Int.natCast_mod, Int.toNat_natCast] using congrArg Int.toNat hmod
  rw [← hNat, Nat.mod_mod]

end LeanLab.OpenProblems.CoveringQuotientCertificate
