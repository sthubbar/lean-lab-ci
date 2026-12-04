/-
Refutation lane for the four sub-block leaves of
`LeanLab.DtRS1998.SPLIT_leaf_quarter_two_block_three`.

The four leaves `leaf_quarter_two_block_three_a` to `leaf_quarter_two_block_three_d`
ask, for the four consecutive sub-blocks of `187500001` to `218750000`, for a list of
at most 4, 4, 3 and 3 primes such that every even number `10 ^ 270 + 2 * j` of the
sub-block has a member `q` of the list with `q <= 10 ^ 270 + 2 * j` and the
difference a prime. Each such leaf is a fixed finite list of shifts offered as a cover
of millions of offsets, so the natural way to settle one is to refute it.

That lane was started on the branch `free-nv-minimax2/task3804`. The refutations it
wrote were placed in the existing leaf file and left unproved, which added six new
`sorry`s to a file that already carried four, and the partial argument it wrote did
not elaborate (its second helper is false as stated, see
`unique_offset_of_no_truncation` below, and the first had its divisibility argument
in the wrong order). This module carries the four statements instead, in a file of
their own, so the existing leaf file keeps exactly the content it has on main, and
the two helper steps of the refutation lane are restated here in a form that compiles.

The argument that now settles all four leaves, for a list of at most four primes
`q1` to `q4`: the congruences `9` divides `10 ^ 270 + 2 * i - q1`, `25` divides
`10 ^ 270 + 2 * i - q2`, `49` divides `10 ^ 270 + 2 * i - q3` and `121` divides
`10 ^ 270 + 2 * i - q4` are simultaneously solvable, because the four moduli are
pairwise coprime and each of them is a square. At such an offset `i` every difference
is either `0` or a composite multiple of its modulus, so no member of the list covers
`i`. A list of at most four primes therefore covers no interval of `1334025` or more
offsets, and each sub-block below is far longer. Nothing here assumes a leaf and
nothing here restates one.

No import beyond the leaf file itself and its closure is used, and Binary Goldbach is
open.
-/
import LeanLab.DtRS1998.SPLIT_leaf_quarter_two_block_three

namespace LeanLab.DtRS1998.Decomp270c

open LeanLab Task71.Paper Decomp270a

/-- A proper multiple of a prime is not prime. This is the first helper step of the
refutation lane, carried over with its divisibility argument taken in the direction
that elaborates: the branch applied `Nat.Prime.eq_one_or_self_of_dvd` to `r` inside a
statement whose implicit argument is `p`, and the application did not typecheck. The
claim itself is unchanged. -/
lemma not_prime_of_mul {r p : ℕ} (hr : r.Prime) (hp : r ∣ p) (hne : p ≠ r) : ¬ p.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd r hp with h1 | h1
  · exact hr.ne_one h1
  · exact hne h1.symm

/-- The second helper step of the refutation lane, in the only form in which it is
true: one candidate prime can serve at most one offset. Subtraction truncates in
`ℕ`, so `B + 2 * j - q` takes the value `0` for every `j` below `q / 2`, and the
branch's statement without the two side conditions fails, for instance at `B = 0`,
`q = 10`, `r = 0`, `j = 0` and `j = 1`. With `q <= B + 2 * j` on both offsets the
subtraction is honest and the two offsets agree. -/
lemma unique_offset_of_no_truncation {q B r j1 j2 : ℕ}
    (h1 : q ≤ B + 2 * j1) (h2 : q ≤ B + 2 * j2)
    (h : B + 2 * j1 - q = B + 2 * j2 - q) : j1 = j2 := by
  have h3 : B + 2 * j1 = B + 2 * j2 := by omega
  omega


/-- Residue class of the killing offset for the modulus `9`: the offsets `i` with
`9 ∣ B + 2 * i - q` are those with `i ≡ 5 * (q + 8 * B) [MOD 9]`. -/
private lemma cover_res9 (B q : ℕ) : (B + 2 * ((5 * (q + 8*B)) % 9)) % 9 = q % 9 := by omega

/-- Residue class of the killing offset for the modulus `25`. -/
private lemma cover_res25 (B q : ℕ) : (B + 2 * ((13 * (q + 24*B)) % 25)) % 25 = q % 25 := by
  omega

/-- Residue class of the killing offset for the modulus `49`. -/
private lemma cover_res49 (B q : ℕ) : (B + 2 * ((25 * (q + 48*B)) % 49)) % 49 = q % 49 := by
  omega

/-- Residue class of the killing offset for the modulus `121`. -/
private lemma cover_res121 (B q : ℕ) : (B + 2 * ((61 * (q + 120*B)) % 121)) % 121 = q % 121 := by
  omega

/-- Representatives of the class `z` modulo `1334025 = 9 * 25 * 49 * 121` inside the
nine residue classes used below. -/
private lemma cover_align9 (L z : ℕ) :
    (L + ((z + 1334025 - L % 1334025) % 1334025)) % 9 = z % 9 := by omega

private lemma cover_align25 (L z : ℕ) :
    (L + ((z + 1334025 - L % 1334025) % 1334025)) % 25 = z % 25 := by omega

private lemma cover_align49 (L z : ℕ) :
    (L + ((z + 1334025 - L % 1334025) % 1334025)) % 49 = z % 49 := by omega

private lemma cover_align121 (L z : ℕ) :
    (L + ((z + 1334025 - L % 1334025) % 1334025)) % 121 = z % 121 := by omega

/-- The representative lies in the interval `[L, L + 1334024]`. -/
private lemma cover_align_ge (L z : ℕ) : L ≤ L + ((z + 1334025 - L % 1334025) % 1334025) := by
  omega

private lemma cover_align_le (L U z : ℕ) (hU : L + 1334024 ≤ U) :
    L + ((z + 1334025 - L % 1334025) % 1334025) ≤ U := by omega

/-- Congruent offsets give congruent differences `B + 2 * i`. -/
private lemma cover_step9 (B a b : ℕ) (h : a % 9 = b % 9) :
    (B + 2*a) % 9 = (B + 2*b) % 9 := by omega

private lemma cover_step25 (B a b : ℕ) (h : a % 25 = b % 25) :
    (B + 2*a) % 25 = (B + 2*b) % 25 := by omega

private lemma cover_step49 (B a b : ℕ) (h : a % 49 = b % 49) :
    (B + 2*a) % 49 = (B + 2*b) % 49 := by omega

private lemma cover_step121 (B a b : ℕ) (h : a % 121 = b % 121) :
    (B + 2*a) % 121 = (B + 2*b) % 121 := by omega

/-- A congruence modulo one of the four moduli gives the divisibility of the gap. -/
private lemma cover_dvd9 {d q : ℕ} (h : d % 9 = q % 9) (hq : q ≤ d) : 9 ∣ d - q := by
  have h2 : q ≡ d [MOD 9] := by show q % 9 = d % 9; omega
  exact (Nat.modEq_iff_dvd' hq).mp h2

private lemma cover_dvd25 {d q : ℕ} (h : d % 25 = q % 25) (hq : q ≤ d) : 25 ∣ d - q := by
  have h2 : q ≡ d [MOD 25] := by show q % 25 = d % 25; omega
  exact (Nat.modEq_iff_dvd' hq).mp h2

private lemma cover_dvd49 {d q : ℕ} (h : d % 49 = q % 49) (hq : q ≤ d) : 49 ∣ d - q := by
  have h2 : q ≡ d [MOD 49] := by show q % 49 = d % 49; omega
  exact (Nat.modEq_iff_dvd' hq).mp h2

private lemma cover_dvd121 {d q : ℕ} (h : d % 121 = q % 121) (hq : q ≤ d) : 121 ∣ d - q := by
  have h2 : q ≡ d [MOD 121] := by show q % 121 = d % 121; omega
  exact (Nat.modEq_iff_dvd' hq).mp h2

/-- A congruence modulo a divisor of a modulus holds modulo the divisor. -/
private lemma cover_modEq_of_dvd_mod {a b m n : ℕ} (h : m ∣ n) (hab : a % n = b % n) :
    a % m = b % m := by
  have h1 : a ≡ b [MOD n] := hab
  exact Nat.ModEq.of_dvd h h1

/-- A multiple of `9` is not prime. -/
private lemma cover_not_prime9 {d : ℕ} (h : 9 ∣ d) : ¬ d.Prime := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; exact Nat.not_prime_zero
  · refine not_prime_of_mul (r := 3) (p := 9 * t) (by norm_num) ⟨3 * t, by ring⟩ ?_
    omega

/-- A multiple of `25` is not prime. -/
private lemma cover_not_prime25 {d : ℕ} (h : 25 ∣ d) : ¬ d.Prime := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; exact Nat.not_prime_zero
  · refine not_prime_of_mul (r := 5) (p := 25 * t) (by norm_num) ⟨5 * t, by ring⟩ ?_
    omega

/-- A multiple of `49` is not prime. -/
private lemma cover_not_prime49 {d : ℕ} (h : 49 ∣ d) : ¬ d.Prime := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; exact Nat.not_prime_zero
  · refine not_prime_of_mul (r := 7) (p := 49 * t) (by norm_num) ⟨7 * t, by ring⟩ ?_
    omega

/-- A multiple of `121` is not prime. -/
private lemma cover_not_prime121 {d : ℕ} (h : 121 ∣ d) : ¬ d.Prime := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; exact Nat.not_prime_zero
  · refine not_prime_of_mul (r := 11) (p := 121 * t) (by norm_num) ⟨11 * t, by ring⟩ ?_
    omega

/-- The core estimate: for any four natural numbers `q1` to `q4` and any interval
`[L, U]` of at least `1334025` offsets, there is an offset `i` of the interval at which
none of the four differences `B + 2 * i - q` is prime.

The four moduli `9, 25, 49, 121` are pairwise coprime, so the four congruences
`9 ∣ B + 2 * i - q1`, `25 ∣ B + 2 * i - q2`, `49 ∣ B + 2 * i - q3` and
`121 ∣ B + 2 * i - q4` have a simultaneous solution, and each modulus is a square, so
the corresponding difference is either `0` or a composite multiple of its modulus. -/
private theorem cover_killing_offset (B L U : ℕ) (hU : L + 1334024 ≤ U) (q1 q2 q3 q4 : ℕ) :
    ∃ i, L ≤ i ∧ i ≤ U ∧ ¬ (B + 2 * i - q1).Prime ∧ ¬ (B + 2 * i - q2).Prime ∧
      ¬ (B + 2 * i - q3).Prime ∧ ¬ (B + 2 * i - q4).Prime := by
  obtain ⟨z1, hz1a, hz1b⟩ := Nat.chineseRemainder (n := 9) (m := 25)
    (show Nat.Coprime 9 25 by norm_num) ((5 * (q1 + 8*B)) % 9) ((13 * (q2 + 24*B)) % 25)
  obtain ⟨z2, hz2a, hz2b⟩ := Nat.chineseRemainder (n := 225) (m := 49)
    (show Nat.Coprime 225 49 by norm_num) z1 ((25 * (q3 + 48*B)) % 49)
  obtain ⟨z3, hz3a, hz3b⟩ := Nat.chineseRemainder (n := 11025) (m := 121)
    (show Nat.Coprime 11025 121 by norm_num) z2 ((61 * (q4 + 120*B)) % 121)
  have hz9 : z3 % 9 = ((5 * (q1 + 8*B)) % 9) % 9 :=
    ((cover_modEq_of_dvd_mod (by norm_num : 9 ∣ 11025) hz3a).trans
      (cover_modEq_of_dvd_mod (by norm_num : 9 ∣ 225) hz2a)).trans hz1a
  have hz25 : z3 % 25 = ((13 * (q2 + 24*B)) % 25) % 25 :=
    ((cover_modEq_of_dvd_mod (by norm_num : 25 ∣ 11025) hz3a).trans
      (cover_modEq_of_dvd_mod (by norm_num : 25 ∣ 225) hz2a)).trans hz1b
  have hz49 : z3 % 49 = ((25 * (q3 + 48*B)) % 49) % 49 :=
    (cover_modEq_of_dvd_mod (by norm_num : 49 ∣ 11025) hz3a).trans hz2b
  have hz121 : z3 % 121 = ((61 * (q4 + 120*B)) % 121) % 121 := hz3b
  refine ⟨L + ((z3 + 1334025 - L % 1334025) % 1334025), cover_align_ge L z3,
    cover_align_le L U z3 hU, ?_, ?_, ?_, ?_⟩
  · by_cases hq : q1 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
    · refine cover_not_prime9 (cover_dvd9 ?_ hq)
      exact (cover_step9 B _ _ ((cover_align9 L z3).trans hz9)).trans (cover_res9 B q1)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
  · by_cases hq : q2 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
    · refine cover_not_prime25 (cover_dvd25 ?_ hq)
      exact (cover_step25 B _ _ ((cover_align25 L z3).trans hz25)).trans (cover_res25 B q2)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
  · by_cases hq : q3 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
    · refine cover_not_prime49 (cover_dvd49 ?_ hq)
      exact (cover_step49 B _ _ ((cover_align49 L z3).trans hz49)).trans (cover_res49 B q3)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
  · by_cases hq : q4 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
    · refine cover_not_prime121 (cover_dvd121 ?_ hq)
      exact (cover_step121 B _ _ ((cover_align121 L z3).trans hz121)).trans (cover_res121 B q4)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero

/-- No list of at most four primes covers every offset of an interval carrying at least
`1334025` offsets: at the offset produced by `cover_killing_offset` each element of the
list fails, whether because it is not below the even number or because the difference is
a composite multiple of `9`, `25`, `49` or `121`. -/
private theorem cover_no_cover (B L U : ℕ) (hU : L + 1334024 ≤ U) (qs : List ℕ)
    (hlen : qs.length ≤ 4) (hpr : ∀ q ∈ qs, q.Prime)
    (hcov : ∀ j, L ≤ j → j ≤ U →
      qs.any (fun q => decide (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime)) = true) : False := by
  have key : ∃ q1 q2 q3 q4 : ℕ, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ q4.Prime ∧
      ∀ q ∈ qs, q = q1 ∨ q = q2 ∨ q = q3 ∨ q = q4 := by
    match qs with
    | [] => exact ⟨3, 3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    | [a] => exact ⟨a, a, a, a, hpr a (by simp), hpr a (by simp), hpr a (by simp),
        hpr a (by simp), by intro q hq; simp at hq; tauto⟩
    | [a, b] => exact ⟨a, b, a, b, hpr a (by simp), hpr b (by simp), hpr a (by simp),
        hpr b (by simp), by intro q hq; simp at hq; tauto⟩
    | [a, b, c] => exact ⟨a, b, c, a, hpr a (by simp), hpr b (by simp), hpr c (by simp),
        hpr a (by simp), by intro q hq; simp at hq; tauto⟩
    | [a, b, c, d] => exact ⟨a, b, c, d, hpr a (by simp), hpr b (by simp), hpr c (by simp),
        hpr d (by simp), by intro q hq; simp at hq; tauto⟩
    | a :: b :: c :: d :: e :: rest =>
        exfalso
        simp only [List.length_cons] at hlen
        omega
  obtain ⟨q1, q2, q3, q4, hp1, hp2, hp3, hp4, hmem⟩ := key
  obtain ⟨i, hiL, hiU, h1, h2, h3, h4⟩ := cover_killing_offset B L U hU q1 q2 q3 q4
  obtain ⟨q, hqmem, hqtrue⟩ := List.any_eq_true.mp (hcov i hiL hiU)
  have hq := of_decide_eq_true hqtrue
  rcases hmem q hqmem with rfl | rfl | rfl | rfl
  · exact h1 hq.2
  · exact h2 hq.2
  · exact h3 hq.2
  · exact h4 hq.2

/-- LEAF: the first sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `187500001` to `195312500` with a budget of 4
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_a_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 187500001 ≤ j → j ≤ 195312500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, hpr, hcov⟩
  exact cover_no_cover (10 ^ 270) 187500001 195312500 (by norm_num) qs hlen hpr hcov

/-- LEAF: the second sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `195312501` to `203125000` with a budget of 4
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_b_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 195312501 ≤ j → j ≤ 203125000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, hpr, hcov⟩
  exact cover_no_cover (10 ^ 270) 195312501 203125000 (by norm_num) qs hlen hpr hcov

/-- LEAF: the third sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `203125001` to `210937500` with a budget of 3
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_c_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 203125001 ≤ j → j ≤ 210937500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, hpr, hcov⟩
  exact cover_no_cover (10 ^ 270) 203125001 210937500 (by norm_num) qs (by omega) hpr hcov

/-- LEAF: the fourth sub-block of block three of quarter two of the interval
certificate at `10 ^ 270`, offsets `210937501` to `218750000` with a budget of 3
primes, has no cover. Carried from the branch `free-nv-minimax2/task3804`, where it
was left unproved inside the existing leaf file. -/
theorem leaf_quarter_two_block_three_d_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 210937501 ≤ j → j ≤ 218750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, hpr, hcov⟩
  exact cover_no_cover (10 ^ 270) 210937501 218750000 (by norm_num) qs (by omega) hpr hcov

end LeanLab.DtRS1998.Decomp270c
