import LeanLab.PerelliPintz1992.DivisorBound

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016

/-- Group ordered tuples of small divisors of n by their least common multiple. -/
private theorem restricted_divisor_tuples (n T k : ℕ) (hn : n ≠ 0) :
    ((n.divisors.filter (· ≤ T)).card) ^ k ≤
      ∑ d ∈ Icc 1 (T ^ k), if d ∣ n then d.divisors.card ^ k else 0 := by
  classical
  let S := n.divisors.filter (· ≤ T)
  let L := (Icc 1 (T ^ k)).filter (· ∣ n)
  let tuples (s : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => s)
  have hcard (s : Finset ℕ) : (tuples s).card = s.card ^ k := by
    simp [tuples, Fintype.card_piFinset]
  have hsub : tuples S ⊆ L.biUnion (fun d => tuples d.divisors) := by
    intro f hf
    have h i := mem_filter.mp (Fintype.mem_piFinset.mp hf i)
    have hn' : univ.lcm f ∣ n := lcm_dvd fun i _ => Nat.dvd_of_mem_divisors (h i).1
    have hp : 0 < ∏ i, f i := prod_pos fun i _ => Nat.pos_of_mem_divisors (h i).1
    have hprod : univ.lcm f ∣ ∏ i, f i := lcm_dvd fun i _ => dvd_prod_of_mem _ (mem_univ i)
    have hle : ∏ i, f i ≤ T ^ k := by
      simpa using (prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin k))) => (h i).2))
    have hd : univ.lcm f ≠ 0 := fun hz => hn (zero_dvd_iff.mp (hz ▸ hn'))
    exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hd, (Nat.le_of_dvd hp hprod).trans hle⟩, hn'⟩,
      Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨dvd_lcm (mem_univ i), hd⟩⟩
  calc S.card ^ k = (tuples S).card := (hcard _).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ d ∈ L, (tuples d.divisors).card := card_biUnion_le
    _ = _ := by simp only [hcard, L, sum_filter]

/-- Green and Tao, page 158 after display 4.6. For every positive integral moment k
and positive ε the sum up to N of the kth powers of the restricted divisor counts
is at most a constant times N times T to the power ε. -/
theorem restricted_divisor_moment_pos (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, 1 ≤ T →
      ∑ n ∈ range N, (((n + 1).divisors.filter (· ≤ T)).card : ℝ) ^ k ≤
        C * N * (T : ℝ) ^ ε := by
  classical
  let s := ε / (2 * k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨K, hK, hτ⟩ := LeanLab.PerelliPintz1992.Section6.divisors_card_le_rpow
    (s / k) (div_pos hs hk')
  let w (d : ℕ) := (d : ℝ) ^ (-1 - s)
  have hw (d : ℕ) : 0 ≤ w d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨K ^ k * (1 + ∑' d, w d), mul_pos (pow_pos hK _) (by linarith [show 0 ≤ ∑' d, w d from tsum_nonneg hw]), ?_⟩
  intro N T hT
  let L := Icc 1 (T ^ k)
  have hpoint (d : ℕ) (hd : d ∈ L) :
      (N / d : ℕ) * (d.divisors.card : ℝ) ^ k ≤
        (N * K ^ k * (T : ℝ) ^ ε) * w d := by
    obtain ⟨hd1, hdT⟩ := mem_Icc.mp hd
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have htau := pow_le_pow_left₀ (by positivity : 0 ≤ (d.divisors.card : ℝ))
      (hτ d (by omega)) k
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (s / k)) k,
      ← Real.rpow_mul hdp.le, div_mul_cancel₀ _ hk'.ne'] at htau
    have hcut : (d : ℝ) ^ (2 * s) ≤ (T : ℝ) ^ ε := by
      have ht := Real.rpow_le_rpow hdp.le (show (d : ℝ) ≤ (T : ℝ) ^ k by exact_mod_cast hdT)
        (by positivity : 0 ≤ 2 * s)
      rw [← Real.rpow_natCast (T : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg _)] at ht
      convert ht using 2
      dsimp [s]
      field_simp
    have heq : (d : ℝ) ^ s / d = (d : ℝ) ^ (2 * s) * w d := by
      dsimp only [w]
      rw [← Real.rpow_add hdp, ← Real.rpow_sub_one hdp.ne']
      congr 1
      ring
    calc (N / d : ℕ) * (d.divisors.card : ℝ) ^ k
        ≤ ((N : ℝ) / d) * (K ^ k * (d : ℝ) ^ s) :=
          mul_le_mul Nat.cast_div_le htau (by positivity) (by positivity)
      _ = (N * K ^ k) * ((d : ℝ) ^ s / d) := by ring
      _ ≤ _ := by rw [heq]; simpa [mul_assoc] using
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut (hw d))
                      (show 0 ≤ (N : ℝ) * K ^ k by positivity)
  calc
    _ ≤ ∑ n ∈ range N, ∑ d ∈ L, if d ∣ n+1 then (d.divisors.card : ℝ) ^ k else 0 := by
      apply sum_le_sum
      intro n _
      exact_mod_cast restricted_divisor_tuples (n+1) T k (by omega)
    _ = ∑ d ∈ L, ((N / d : ℕ) : ℝ) * (d.divisors.card : ℝ) ^ k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ ≤ _ := (sum_le_sum hpoint).trans (by
      rw [← mul_sum]
      have h := hsum.sum_le_tsum L (fun d _ => hw d)
      have hp : 0 ≤ (N : ℝ) * K ^ k * (T : ℝ) ^ ε := by positivity
      calc _ ≤ _ := mul_le_mul_of_nonneg_left (show ∑ d ∈ L, w d ≤ 1 + ∑' d, w d by linarith) hp
           _ = _ := by ring)

#print axioms restricted_divisor_moment_pos
end LeanLab.Teravainen2016
