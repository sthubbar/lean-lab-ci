/-
AI wrote this Lean code for AGY task247. Binary Goldbach is open.
Self-contained verified window checker for `primeCount p < liPV p` up to `10 ^ 8`,
using a GMP-friendly Eratosthenes prime bitmap and exact modular bit counting.
-/
import LeanLab.BS2022GRH.LiPV

namespace LeanLab.BS2022GRH.PiLtLiWindow247

open Real Finset MeasureTheory intervalIntegral Set

/-! ### Complete list of primes below 10000 -/

private def hasDiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDiv fuel n (d + 1)

private theorem hasDiv_sound : ∀ fuel n d, 2 ≤ d → hasDiv fuel n d = true → ¬ n.Prime
  | 0, _, _, _, h => by simp [hasDiv] at h
  | fuel + 1, n, d, hd, h => by
    simp only [hasDiv] at h
    split_ifs at h with h1 h2
    · simp at h
    · intro hp
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
      · omega
      · nlinarith
    · exact hasDiv_sound fuel n (d + 1) (by omega) h

private def cw : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, L =>
    if q < 2 || hasDiv q q 2 then cw fuel (q + 1) L else
      match L with
      | h :: t => h == q && cw fuel (q + 1) t
      | [] => false

private theorem cw_sound : ∀ fuel q L, cw fuel q L = true →
    ∀ m, q ≤ m → m < q + fuel → m.Prime → m ∈ L := by
  intro fuel
  induction fuel with
  | zero => intro q L _ m h1 h2; omega
  | succ k ih =>
    intro q L h m h1 h2 hm
    simp only [cw] at h
    by_cases hc : (q < 2 || hasDiv q q 2) = true
    · rw [if_pos hc] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | hc
        · exact absurd hm (by interval_cases q <;> norm_num)
        · exact absurd hm (hasDiv_sound q q 2 le_rfl hc)
      · exact ih (q + 1) L h m hlt (by omega) hm
    · rw [if_neg hc] at h
      match L, h with
      | (a :: t), h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨ha, hw⟩ := h
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · simp [ha]
        · exact List.mem_cons_of_mem _ (ih (q + 1) t hw m hlt (by omega) hm)

private def P10k : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
    1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
    1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
    1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
    1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
    1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
    1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
    1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
    1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
    2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
    2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
    2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
    2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
    2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
    2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
    2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
    3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
    3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
    3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
    3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
    3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
    3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
    3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
    3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
    4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
    4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
    4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
    4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
    4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
    4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
    4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
    5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
    5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
    5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
    5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
    5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
    5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
    5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
    6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
    6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
    6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
    6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
    6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
    6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
    6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
    6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
    7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
    7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
    7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
    7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
    7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853,
    7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
    8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161,
    8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291,
    8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443,
    8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609,
    8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
    8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861,
    8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011,
    9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161,
    9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311,
    9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433,
    9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587,
    9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733,
    9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857,
    9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

private theorem P10k_cw : cw 10000 0 P10k = true := by decide +kernel

private theorem P10k_complete : ∀ m, m < 10000 → m.Prime → m ∈ P10k :=
  fun m hm hp => cw_sound 10000 0 P10k P10k_cw m (Nat.zero_le _) (by omega) hp

/-! ### GMP-friendly window prime bitmap -/

private def dup (s r : ℕ) : ℕ := r ||| (r <<< s)

private def rep (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dup (d * 2 ^ j) (rep d j)

private theorem rep_lt (d : ℕ) (hd : 1 ≤ d) : ∀ j, rep d j < 2 ^ (d * 2 ^ j)
  | 0 => by
    have : 2 ^ 1 ≤ 2 ^ (d * 2 ^ 0) := Nat.pow_le_pow_right (by norm_num) (by simpa using hd)
    simp only [rep]; omega
  | j + 1 => by
    have ih := rep_lt d hd j
    simp only [rep, dup]
    have h2 : d * 2 ^ (j + 1) = d * 2 ^ j + d * 2 ^ j := by ring
    rw [h2]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by positivity)

private theorem testBit_one_iff (m : ℕ) : (1 : ℕ).testBit m = true ↔ m = 0 := by
  rcases m with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    rw [Nat.testBit_eq_false_of_lt]
    · simp
    · exact Nat.one_lt_two_pow (by omega)

private theorem testBit_rep (d : ℕ) (hd : 1 ≤ d) : ∀ j m,
    (rep d j).testBit m = true ↔ m < d * 2 ^ j ∧ d ∣ m
  | 0, m => by
    simp only [rep, pow_zero, mul_one, testBit_one_iff]
    constructor
    · rintro rfl; exact ⟨by omega, dvd_zero d⟩
    · rintro ⟨hm, k, rfl⟩
      have : k < 1 := Nat.lt_of_mul_lt_mul_left (by simpa using hm)
      have : k = 0 := by omega
      simp [this]
  | j + 1, m => by
    have ih := testBit_rep d hd j
    have hlt := rep_lt d hd j
    have h2 : d * 2 ^ (j + 1) = d * 2 ^ j + d * 2 ^ j := by ring
    have hds : d ∣ d * 2 ^ j := ⟨2 ^ j, rfl⟩
    simp only [rep, dup, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [h2]
    by_cases hm : m < d * 2 ^ j
    · rw [ih]
      constructor
      · rintro (⟨h1, h3⟩ | ⟨h1, _⟩)
        · exact ⟨by omega, h3⟩
        · omega
      · rintro ⟨_, h3⟩; exact Or.inl ⟨hm, h3⟩
    · have hb : (rep d j).testBit m = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hb, ih]
      have hdvd : d ∣ m - d * 2 ^ j ↔ d ∣ m := by
        constructor
        · intro h
          have := Nat.dvd_add h hds
          rwa [Nat.sub_add_cancel (by omega)] at this
        · intro h; exact Nat.dvd_sub h hds
      constructor
      · rintro (h | ⟨_, h1, h3⟩)
        · simp at h
        · exact ⟨by omega, hdvd.mp h3⟩
      · rintro ⟨h1, h3⟩
        exact Or.inr ⟨by omega, by omega, hdvd.mpr h3⟩

private def jOf (d L : ℕ) : ℕ := (L / d).log2 + 1

private theorem lt_jOf (d L : ℕ) (hd : 1 ≤ d) : L < d * 2 ^ jOf d L := by
  have h1 : L / d < 2 ^ ((L / d).log2 + 1) := Nat.lt_log2_self
  have h2 : L < d * (L / d + 1) := by
    have := Nat.div_add_mod L d
    have := Nat.mod_lt L (show d > 0 by omega)
    rw [mul_add]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left d h1)

private def firstMul (d t : ℕ) : ℕ := d * ((t + d - 1) / d)

private theorem le_firstMul (d t : ℕ) (hd : 1 ≤ d) : t ≤ firstMul d t := by
  unfold firstMul
  have h1 := Nat.div_add_mod (t + d - 1) d
  have h2 := Nat.mod_lt (t + d - 1) (show d > 0 by omega)
  omega

private theorem firstMul_le (d t k : ℕ) (hd : 1 ≤ d) (h : t ≤ d * k) : firstMul d t ≤ d * k := by
  unfold firstMul
  apply Nat.mul_le_mul_left
  have : (t + d - 1) / d < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [add_mul, one_mul, mul_comm k d]; omega
  omega

private theorem dvd_firstMul (d t : ℕ) : d ∣ firstMul d t := ⟨_, rfl⟩

private def D (L : ℕ) : List ℕ := P10k.filter (fun p => p * p < L)

private theorem mem_D {L p : ℕ} (hL : L ≤ 10 ^ 8) (hp : p.Prime) (hpL : p * p < L) : p ∈ D L := by
  unfold D
  rw [List.mem_filter]
  refine ⟨P10k_complete p ?_ hp, by simpa using hpL⟩
  by_contra h
  have h := not_lt.mp h
  have : 10000 * 10000 ≤ p * p := Nat.mul_le_mul h h
  omega

private def wsieve (lo W : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: t => (rep d (jOf d W) <<< (firstMul d (max lo (d * d)) - lo)) ||| wsieve lo W t

private theorem wsieve_of_dvd (lo W m d : ℕ) (hd : 1 ≤ d) (hdm : d * d ≤ m) (hlo : lo ≤ m)
    (hmW : m < lo + W) (hdv : d ∣ m) :
    ∀ ds : List ℕ, d ∈ ds → (wsieve lo W ds).testBit (m - lo) = true := by
  intro ds
  induction ds with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro hmem
    simp only [wsieve, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with rfl | h
    · left
      obtain ⟨k, rfl⟩ := hdv
      have hf1 := le_firstMul d (max lo (d * d)) hd
      have hf2 := firstMul_le d (max lo (d * d)) k hd (by omega)
      have hJ := lt_jOf d W hd
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, (testBit_rep d hd _ _).mpr ⟨by omega, ?_⟩⟩
      have : d * k - lo - (firstMul d (max lo (d * d)) - lo) =
          d * k - firstMul d (max lo (d * d)) := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_right d k) (dvd_firstMul _ _)
    · right; exact ih h

private def wpm (lo W : ℕ) : ℕ := (wsieve lo W (D (lo + W)) % 2 ^ W) ^^^ (2 ^ W - 1)

private theorem prime_of_wpm {lo W i : ℕ} (h2 : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8)
    (h : (wpm lo W).testBit i = true) : (lo + i).Prime := by
  simp only [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h
  by_cases hiW : i < W
  · simp only [hiW, decide_true, Bool.true_and] at h
    by_contra hp
    set m := lo + i with hm
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (show 0 < m by omega) hp
      simpa [sq] using this
    have hb := wsieve_of_dvd lo W m m.minFac hmf.one_lt.le hsq (by omega) (by omega)
      (Nat.minFac_dvd m) (D (lo + W)) (mem_D hW hmf (by omega))
    rw [show m - lo = i by omega] at hb
    rw [hb] at h
    simp at h
  · simp [hiW] at h

private theorem wsieve_bit_divisor (lo W i : ℕ) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) (h : (wsieve lo W ds).testBit i = true) :
    ∃ d, 2 ≤ d ∧ d * d ≤ lo + i ∧ d ∣ lo + i := by
  induction ds with
  | nil => simp [wsieve] at h
  | cons d ds ih =>
    simp only [wsieve, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hd | ht
    · have hd2 := hds d List.mem_cons_self
      set first := firstMul d (max lo (d * d)) with hf
      have hge : max lo (d * d) ≤ first := le_firstMul _ _ (by omega)
      change ((rep d (jOf d W)) <<< (first - lo)).testBit i = true at hd
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
      have hdiv := ((testBit_rep d (by omega) (jOf d W) _).mp hd.2).2
      have he : i - (first - lo) + first = lo + i := by omega
      exact ⟨d, hd2, by omega, he ▸ Nat.dvd_add hdiv (dvd_firstMul _ _)⟩
    · exact ih (fun p hp => hds p (List.mem_cons_of_mem d hp)) ht

set_option maxRecDepth 100000 in
private theorem wpm_bit_iff {lo W i : ℕ} (hlo : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8) :
    (wpm lo W).testBit i = true ↔ i < W ∧ (lo + i).Prime := by
  by_cases hi : i < W
  · simp only [hi, true_and]
    constructor
    · exact prime_of_wpm hlo hW
    · intro hp
      simp only [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        hi, decide_true, Bool.true_and]
      have hc : (wsieve lo W (D (lo + W))).testBit i = false := by
        cases hb : (wsieve lo W (D (lo + W))).testBit i
        · rfl
        · have hall : P10k.all (fun d => decide (2 ≤ d)) = true := by decide +kernel
          have hbound : ∀ d ∈ D (lo + W), 2 ≤ d := fun d hd =>
            of_decide_eq_true (List.all_eq_true.mp hall d (List.mem_of_mem_filter hd))
          obtain ⟨d, hd2, hs, hdvd⟩ := wsieve_bit_divisor lo W i _ hbound hb
          rcases (Nat.dvd_prime hp).mp hdvd with rfl | he
          · omega
          · rw [← he] at hs
            nlinarith
      simp [hc]
  · simp [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi]

/-! ### Bit counting for chunks of width ≤ 6144 -/

private theorem low_digit {k a : ℕ} (hk : 0 < k)
    (h : ∀ b, a.testBit b = true → k ∣ b) :
    a % 2 ^ k = if a.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow]
  cases b with
  | zero =>
    cases a.testBit 0 <;> simp [hk]
  | succ b =>
    have hf : (decide (b + 1 < k) && a.testBit (b + 1)) = false := by
      cases hbit : a.testBit (b + 1)
      · simp
      · have hge := Nat.le_of_dvd (by omega : 0 < b + 1) (h _ hbit)
        simp [not_lt_of_ge hge]
    change (decide (b + 1 < k) && a.testBit (b + 1)) = _
    rw [hf]
    split <;> simp [Nat.testBit_add_one]

private theorem sparse_mod_count {k : ℕ} (hk : 0 < k) (m a : ℕ)
    (hm : m < 2 ^ k - 1) (ha : a < 2 ^ (k * m))
    (h : ∀ b, a.testBit b = true → k ∣ b) :
    a % (2 ^ k - 1) = ((range m).filter (fun i => a.testBit (k * i))).card := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [ha0]
  | succ m ih =>
    set q := a / 2 ^ k with hq
    set b := if a.testBit 0 then 1 else 0 with hb
    have hlow := low_digit hk h
    change a % 2 ^ k = b at hlow
    have haEq : a = 2 ^ k * q + b := by
      rw [← hlow, hq, Nat.div_add_mod]
    have hqbound : q < 2 ^ (k * m) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ) ^ k)).2
      simpa only [Nat.mul_succ, pow_add] using ha
    have hqsparse (i : ℕ) (hi : q.testBit i = true) : k ∣ i := by
      have hi' : a.testBit (i + k) = true := by rwa [Nat.testBit_add]
      exact (Nat.dvd_add_iff_left (dvd_refl k)).2 (h _ hi')
    have hqm := ih q (by omega) hqbound hqsparse
    have hmod : 2 ^ k ≡ 1 [MOD 2 ^ k - 1] := by
      have he : 1 + (2 ^ k - 1) = (2 : ℕ) ^ k := by have := Nat.two_pow_pos k; omega
      have hh : 1 + (2 ^ k - 1) ≡ 1 [MOD 2 ^ k - 1] :=
        (Nat.add_modulus_modEq_iff).2 (Nat.ModEq.refl 1)
      conv_lhs => rw [← he]
      exact hh
    have hsum : ((range (m + 1)).filter (fun i => a.testBit (k * i))).card =
        ((range m).filter (fun i => q.testBit (k * i))).card + b := by
      simp only [card_filter]
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_succ, Nat.testBit_add, Nat.mul_zero, hq, hb]
    have hcap : ((range (m + 1)).filter (fun i => a.testBit (k * i))).card < 2 ^ k - 1 :=
      (card_filter_le _ _).trans_lt (by simpa using hm)
    have hr := (hmod.mul (Nat.ModEq.refl q)).add (Nat.ModEq.refl b)
    rw [one_mul, ← haEq] at hr
    have ht := hr.trans ((Nat.mod_modEq q (2 ^ k - 1)).symm.add_right b)
    rw [hqm, ← hsum] at ht
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hcap] using ht

/-- Count set bits in a natural number below `2 ^ 6144` using modular arithmetic. -/
def countBits12 (a : ℕ) : ℕ :=
  ((List.range 12).map (fun r => ((a >>> r) &&& rep 12 9) % (2 ^ 12 - 1))).sum

private theorem countBits12_correct (a : ℕ) :
    countBits12 a = ((range 6144).filter (fun i => a.testBit i)).card := by
  have hk : (0 : ℕ) < 12 := by decide
  have hm : (512 : ℕ) < 2 ^ 12 - 1 := by decide
  have hmask : ∀ b, (rep 12 9).testBit b = true ↔ b < 12 * 512 ∧ 12 ∣ b :=
    fun b => by simpa using testBit_rep 12 (by decide) 9 b
  have hrow (r : ℕ) :
      ((a >>> r) &&& rep 12 9) % (2 ^ 12 - 1) =
        ((range 512).filter (fun i => a.testBit (12 * i + r))).card := by
    have hs (b : ℕ) (hb : ((a >>> r) &&& rep 12 9).testBit b = true) := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, hmask] at hb
      exact hb.2
    have hn : ((a >>> r) &&& rep 12 9) < 2 ^ (12 * 512) := by
      by_contra! he
      have hne : ((a >>> r) &&& rep 12 9) ≠ 0 := ne_of_gt ((Nat.two_pow_pos _).trans_le he)
      have hlog := (Nat.le_log2 hne).2 he
      have hlast := hs _ (Nat.testBit_log2 hne)
      omega
    rw [sparse_mod_count hk 512 _ hm hn (fun i hi => (hs i hi).2)]
    congr 1
    apply filter_congr
    intro i hi
    simp only [mem_range] at hi
    simp [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Nat.mul_lt_mul_of_pos_left hi hk,
      dvd_mul_right, Nat.add_comm r]
  change (∑ r ∈ range 12, ((a >>> r) &&& rep 12 9) % (2 ^ 12 - 1)) = _
  simp_rw [hrow]
  simp only [card_filter]
  rw [← sum_product' (range 12) (range 512)
    (fun r i => if a.testBit (12 * i + r) then 1 else (0 : ℕ))]
  symm
  apply sum_bij (fun i _ => (i % 12, i / 12))
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).2 (by have := mem_range.mp hi; omega))⟩
  · intro i _ j _ hij
    have h1 : i % 12 = j % 12 := congrArg Prod.fst hij
    have h2 : i / 12 = j / 12 := congrArg Prod.snd hij
    rw [← Nat.div_add_mod i 12, ← Nat.div_add_mod j 12, h1, h2]
  · rintro ⟨r, i⟩ hp
    obtain ⟨hr, hi⟩ := mem_product.mp hp
    simp only [mem_range] at hr hi
    refine ⟨12 * i + r, mem_range.mpr (by omega), ?_⟩
    ext <;> simp [Nat.mul_add_div hk, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  · intro i _
    rw [Nat.div_add_mod]

private theorem countBits12_of_lt {a w : ℕ} (hw : w ≤ 6144) (ha : a < 2 ^ w) :
    countBits12 a = ((range w).filter (fun i => a.testBit i)).card := by
  rw [countBits12_correct]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hb⟩
    refine ⟨?_, hb⟩
    by_contra hge
    have hlt : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hlt] at hb
    simp at hb
  · rintro ⟨hi, hb⟩
    exact ⟨by omega, hb⟩

/-! ### Sub-block window checker -/

/-- Check `rem` sub-blocks of width `w` starting at index `k`, returning the updated prime count
if every sub-block satisfies the cross-multiplied `pi < li` lower bound. -/
def checkLoop (w T1 T2 T3 T4 : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _bm, _k, pi => some pi
  | rem + 1, bm, k, pi =>
    let pi' := pi + countBits12 (bm % 2 ^ w)
    let d := k * w
    if pi' * T1 + d * d * T2 < T3 + d * T4 then
      checkLoop w T1 T2 T3 T4 rem (bm >>> w) (k + 1) pi'
    else
      none

/-- Run `checkLoop` over `[A, A + m * w)` with `C = numC / denC` and `LA = numLA / denLA`. -/
def checkWindow (A w m pi0 numC denC numLA denLA : ℕ) : Option ℕ :=
  let T1 := 2 * A * numC * numC * denLA
  let T2 := denC * denC * denLA
  let T3 := numLA * (2 * A * numC * numC)
  let T4 := 2 * A * numC * denC * denLA
  checkLoop w T1 T2 T3 T4 m (wpm A (m * w)) 0 pi0

private theorem card_range_add_chunk {n w bm : ℕ} (hw : w ≤ 6144)
    (hbm : ∀ i < w, bm.testBit i = true ↔ (n + i).Prime) :
    ((range (n + w)).filter Nat.Prime).card =
      ((range n).filter Nat.Prime).card + countBits12 (bm % 2 ^ w) := by
  classical
  have hlt : bm % 2 ^ w < 2 ^ w := Nat.mod_lt bm (Nat.two_pow_pos w)
  rw [countBits12_of_lt hw hlt]
  have hsplit : ((range (n + w)).filter Nat.Prime).card =
      ((range n).filter Nat.Prime).card + ((Ico n (n + w)).filter Nat.Prime).card := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n w),
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 n (n + w)))]
  rw [hsplit]
  congr 1
  symm
  apply card_bij (fun i _ => n + i)
  · intro i hi
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (hbm i hi.1).mp hi.2.2⟩
  · intro a _ b _ h; omega
  · intro m hm
    obtain ⟨hI, hp⟩ := mem_filter.mp hm
    obtain ⟨h1, h2⟩ := mem_Ico.mp hI
    refine ⟨m - n, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨by omega, by omega, (hbm (m - n) (by omega)).mpr (by rwa [Nat.add_sub_of_le h1])⟩

private theorem checkLoop_sound {w A T1 T2 T3 T4 : ℕ} (hw : w ≤ 6144) :
    ∀ (rem bm k pi piEnd : ℕ),
      (∀ i, bm.testBit i = true ↔ i < rem * w ∧ (A + k * w + i).Prime) →
      ((range (A + k * w)).filter Nat.Prime).card = pi →
      checkLoop w T1 T2 T3 T4 rem bm k pi = some piEnd →
      ((range (A + (k + rem) * w)).filter Nat.Prime).card = piEnd ∧
      ∀ j < rem,
        ((range (A + (k + j + 1) * w)).filter Nat.Prime).card * T1 +
          ((k + j) * w) * ((k + j) * w) * T2 < T3 + ((k + j) * w) * T4
  | 0, bm, k, pi, piEnd, _, hpi, hcheck => by
    simp only [checkLoop, Option.some.injEq] at hcheck
    subst hcheck
    exact ⟨by simpa using hpi, fun j hj => by omega⟩
  | rem + 1, bm, k, pi, piEnd, hbm, hpi, hcheck => by
    simp only [checkLoop] at hcheck
    split_ifs at hcheck with hcond
    swap
    · simp at hcheck
    have hchunk : ∀ i < w, bm.testBit i = true ↔ (A + k * w + i).Prime := by
      intro i hi
      rw [hbm i]
      have : i < (rem + 1) * w := by nlinarith
      simp [this]
    have hpi' : ((range (A + (k + 1) * w)).filter Nat.Prime).card =
        pi + countBits12 (bm % 2 ^ w) := by
      have heq : A + (k + 1) * w = (A + k * w) + w := by ring
      rw [heq, card_range_add_chunk hw hchunk, hpi]
    have hbm' : ∀ i, (bm >>> w).testBit i = true ↔ i < rem * w ∧ (A + (k + 1) * w + i).Prime := by
      intro i
      rw [Nat.testBit_shiftRight, hbm (w + i)]
      have h1 : w + i < (rem + 1) * w ↔ i < rem * w := by
        rw [Nat.succ_mul]; omega
      have h2 : A + k * w + (w + i) = A + (k + 1) * w + i := by ring
      rw [h1, h2]
    have ih := checkLoop_sound hw rem (bm >>> w) (k + 1) (pi + countBits12 (bm % 2 ^ w))
      piEnd hbm' hpi' hcheck
    refine ⟨?_, ?_⟩
    · convert ih.1 using 2; ring
    · intro j hj
      cases j with
      | zero =>
        simpa [hpi'] using hcond
      | succ j' =>
        have hstep := ih.2 j' (by omega)
        convert hstep using 2 <;> ring

/-! ### Analytic bridge: tangent minorant and log series -/

private lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (log_pos (by linarith)).ne'

private lemma integral_one_div_one_add {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, 1 / (1 + t)) = log (1 + u) := by
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      linarith
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := u) (f := fun t : ℝ => log (1 + t))
    (f' := fun t : ℝ => 1 / (1 + t))
    (fun x hx => by
      rw [mem_uIcc] at hx
      have hx0 : 0 ≤ x := by rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hne : (1 + x : ℝ) ≠ 0 := by linarith
      simpa using ((hasDerivAt_id x).const_add 1).log hne)
    hii
  simpa using h

private lemma log_one_add_ge_quadratic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ log (1 + u) := by
  have hlog := integral_one_div_one_add hu
  have hlin : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 u :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 u
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      linarith
  have hmono : (∫ t in (0 : ℝ)..u, (1 - t)) ≤ ∫ t in (0 : ℝ)..u, 1 / (1 + t) := by
    apply intervalIntegral.integral_mono_on hu hlin hii
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]
    nlinarith
  have hval : (∫ t in (0 : ℝ)..u, (1 - t)) = u - u ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    ring
  linarith

private lemma integral_inv_log_ge_rat {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hC : log a ≤ C) (hC1 : 0 < C) :
    (b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2) ≤ ∫ t in a..b, 1 / log t := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hla : 0 < log a := log_pos ha1
  have ha0 : 0 < a := by linarith
  have hii1 := intervalIntegrable_inv_log ha1 hb1
  have hii2 : IntervalIntegrable (fun t : ℝ => 1 / (log a + (t - a) / a)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const a)
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : a ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have : 0 ≤ (t - a) / a := div_nonneg (by linarith) ha0.le
      linarith
  have hmono : (∫ t in a..b, 1 / (log a + (t - a) / a)) ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_mono_on hab hii2 hii1
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hlt : log t ≤ log a + (t - a) / a := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t / a by positivity)
      rw [Real.log_div ht0.ne' ha0.ne'] at h
      have e : t / a - 1 = (t - a) / a := by field_simp
      linarith
    exact one_div_le_one_div_of_le (log_pos ht1) hlt
  have hval : (∫ t in a..b, 1 / (log a + (t - a) / a))
      = a * log (1 + (b - a) / (a * log a)) := by
    have hd : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ => a * log (log a + (t - a) / a))
          (1 / (log a + (x - a) / a)) x := by
      intro x hx
      rw [mem_uIcc] at hx
      have hx1 : a ≤ x := by rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hg : HasDerivAt (fun t : ℝ => log a + (t - a) / a) (1 / a) x := by
        simpa using (((hasDerivAt_id x).sub_const a).div_const a).const_add (log a)
      have hne : (log a + (x - a) / a : ℝ) ≠ 0 := by
        have : 0 ≤ (x - a) / a := div_nonneg (by linarith) ha0.le
        linarith
      convert (hg.log hne).const_mul a using 1
      field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii2
    have hb' : log a + (b - a) / a = (1 + (b - a) / (a * log a)) * log a := by
      field_simp; ring
    have h1 : (0 : ℝ) < 1 + (b - a) / (a * log a) := by
      have : 0 ≤ (b - a) / (a * log a) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [hftc, hb', Real.log_mul h1.ne' hla.ne']
    have h0 : log a + ((a : ℝ) - a) / a = log a := by ring
    rw [h0]; ring
  set v : ℝ := (b - a) / (a * log a)
  set u : ℝ := (b - a) / (a * C)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have huv : u ≤ v := by
    change (b - a) / (a * C) ≤ (b - a) / (a * log a)
    gcongr
  have hlog : a * log (1 + u) ≤ a * log (1 + v) :=
    mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) ha0.le
  have hquad := mul_le_mul_of_nonneg_left (log_one_add_ge_quadratic hu0) ha0.le
  have e : a * (u - u ^ 2 / 2) = (b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2) := by
    change a * ((b - a) / (a * C) - ((b - a) / (a * C)) ^ 2 / 2) = _
    field_simp; ring
  linarith

private lemma liPV_add_int {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    liPV b = liPV a + ∫ t in a..b, 1 / log t := by
  have h1 := liPV_eq_add ha
  have h2 := liPV_eq_add (le_trans ha hab)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log (by linarith) (by linarith))
    (intervalIntegrable_inv_log (by linarith) (by linarith))
  linarith

/-- Rational step for `liPV` lower bounds. -/
theorem liPV_step_rat {A B numC denC numLA denLA numLB denLB : ℕ}
    (hLA : (numLA : ℝ) / denLA ≤ liPV (A : ℝ))
    (hC : log (A : ℝ) ≤ (numC : ℝ) / denC)
    (hA : 2 ≤ A) (hAB : A ≤ B) (hCpos : 0 < numC) (hdC : 0 < denC)
    (hdLA : 0 < denLA) (hdLB : 0 < denLB)
    (hq : (numLB : ℝ) / denLB ≤ (numLA : ℝ) / denLA + ((B : ℝ) - A) / ((numC : ℝ) / denC)
          - ((B : ℝ) - A) ^ 2 / (2 * (A : ℝ) * ((numC : ℝ) / denC) ^ 2)) :
    (numLB : ℝ) / denLB ≤ liPV (B : ℝ) := by
  have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hC1 : (0 : ℝ) < (numC : ℝ) / denC := div_pos (by exact_mod_cast hCpos) (by exact_mod_cast hdC)
  have hint := integral_inv_log_ge_rat hA' hAB' hC hC1
  have hsplit := liPV_add_int hA' hAB'
  linarith

/-- `log (2 ^ k * (1 - x)) ≤ k * 0.6931471808 - Σ_{i<12} x^{i+1}/(i+1) + 2 x^13` for `0 ≤ x ≤ 1/2`. -/
theorem log_le_ser {A : ℝ} (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hA : A = (2 : ℝ) ^ k * (1 - x)) :
    log A ≤ (k : ℝ) * 0.6931471808 - (∑ i ∈ Finset.range 12, x ^ (i + 1) / (i + 1))
      + 2 * x ^ 13 := by
  have hax : |x| = x := abs_of_nonneg hx0
  have hb := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hax]; linarith) 12
  rw [hax] at hb
  have hr : x ^ (12 + 1) / (1 - x) ≤ 2 * x ^ 13 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 13 := by positivity
    norm_num
    nlinarith
  have hlog := (abs_le.mp hb).2
  have h2 : log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  rw [hA, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  linarith

/-! ### Main window soundness theorem -/

private lemma liPV_mono_local {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : liPV a ≤ liPV b := by
  have hsplit := liPV_add_int ha hab
  have hnn : 0 ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    exact (one_div_pos.mpr (log_pos (by linarith [ht.1]))).le
  linarith

private lemma card_le_card_of_lt {p B : ℕ} (hpB : p < B) :
    (((range (p + 1)).filter Nat.Prime).card : ℝ) ≤ (((range B).filter Nat.Prime).card : ℝ) := by
  have hcard : ((range (p + 1)).filter Nat.Prime).card ≤ ((range B).filter Nat.Prime).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega)))
  exact_mod_cast hcard

/-- If `checkWindow` succeeds and returns `some piEnd`, then `piEnd` is the exact prime count
below `A + m * w`, and `π(p) < liPV p` holds for every prime `p ∈ [A, A + m * w)`. -/
theorem checkWindow_sound {A w m pi0 piEnd numC denC numLA denLA : ℕ}
    (hpi0 : ((range A).filter Nat.Prime).card = pi0)
    (hLA : (numLA : ℝ) / denLA ≤ liPV (A : ℝ))
    (hC : log (A : ℝ) ≤ (numC : ℝ) / denC)
    (hcheck : checkWindow A w m pi0 numC denC numLA denLA = some piEnd)
    (hA : 2 ≤ A) (hhi : A + m * w ≤ 10 ^ 8) (hw0 : 0 < w) (hw : w ≤ 6144)
    (hCpos : 0 < numC) (hdC : 0 < denC) (hdL : 0 < denLA) :
    ((range (A + m * w)).filter Nat.Prime).card = piEnd ∧
    (∀ p : ℕ, p.Prime → A ≤ p → p < A + m * w →
      (((range (p + 1)).filter Nat.Prime).card : ℝ) < liPV (p : ℝ)) := by
  have hbm : ∀ i, (wpm A (m * w)).testBit i = true ↔ i < m * w ∧ (A + 0 * w + i).Prime := by
    intro i
    simpa using wpm_bit_iff (lo := A) (W := m * w) hA hhi
  have hres := checkLoop_sound hw m (wpm A (m * w)) 0 pi0 piEnd hbm (by simpa using hpi0) hcheck
  refine ⟨by simpa using hres.1, ?_⟩
  intro p _ hAp hpB
  set j := (p - A) / w with hjdef
  have hjlt : j < m := (Nat.div_lt_iff_lt_mul hw0).mpr (by omega)
  have hdm := Nat.div_add_mod (p - A) w
  have hmod := Nat.mod_lt (p - A) hw0
  have hlow : A + j * w ≤ p := by
    rw [hjdef, mul_comm]; omega
  have hhigh : p < A + (j + 1) * w := by
    rw [hjdef, Nat.add_mul, one_mul, mul_comm j w]; omega
  have hcond := hres.2 j hjlt
  simp only [Nat.zero_add] at hcond
  have hcondR :
      ((((range (A + (j + 1) * w)).filter Nat.Prime).card : ℝ) *
          (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ) * (denLA : ℝ)) +
        ((j * w : ℕ) : ℝ) * ((j * w : ℕ) : ℝ) * ((denC : ℝ) * (denC : ℝ) * (denLA : ℝ)))
      < ((numLA : ℝ) * (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ)) +
          ((j * w : ℕ) : ℝ) * (2 * (A : ℝ) * (numC : ℝ) * (denC : ℝ) * (denLA : ℝ))) := by
    exact_mod_cast hcond
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hCposR : (0 : ℝ) < (numC : ℝ) := by exact_mod_cast hCpos
  have hdCR : (0 : ℝ) < (denC : ℝ) := by exact_mod_cast hdC
  have hdLR : (0 : ℝ) < (denLA : ℝ) := by exact_mod_cast hdL
  have hT1pos : (0 : ℝ) < 2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ) * (denLA : ℝ) := by positivity
  have hpi_lt :
      (((range (A + (j + 1) * w)).filter Nat.Prime).card : ℝ) <
        (numLA : ℝ) / denLA + ((j * w : ℕ) : ℝ) / ((numC : ℝ) / denC) -
          ((j * w : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((numC : ℝ) / denC) ^ 2) := by
    have hdiv := (div_lt_div_iff_of_pos_right hT1pos).mpr hcondR
    have hL :
        ((((range (A + (j + 1) * w)).filter Nat.Prime).card : ℝ) *
            (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ) * (denLA : ℝ)) +
          ((j * w : ℕ) : ℝ) * ((j * w : ℕ) : ℝ) * ((denC : ℝ) * (denC : ℝ) * (denLA : ℝ))) /
          (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ) * (denLA : ℝ)) =
        (((range (A + (j + 1) * w)).filter Nat.Prime).card : ℝ) +
          ((j * w : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((numC : ℝ) / denC) ^ 2) := by
      field_simp; ring
    have hR :
        ((numLA : ℝ) * (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ)) +
          ((j * w : ℕ) : ℝ) * (2 * (A : ℝ) * (numC : ℝ) * (denC : ℝ) * (denLA : ℝ))) /
          (2 * (A : ℝ) * (numC : ℝ) * (numC : ℝ) * (denLA : ℝ)) =
        (numLA : ℝ) / denLA + ((j * w : ℕ) : ℝ) / ((numC : ℝ) / denC) := by
      field_simp; ring
    rw [hL, hR] at hdiv
    linarith
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAB : (A : ℝ) ≤ ((A + j * w : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right A (j * w)
  have hdiff : ((A + j * w : ℕ) : ℝ) - (A : ℝ) = ((j * w : ℕ) : ℝ) := by push_cast; ring
  have hint := integral_inv_log_ge_rat hA2 hAB hC (div_pos hCposR hdCR)
  rw [hdiff] at hint
  have hliA :
      (numLA : ℝ) / denLA + ((j * w : ℕ) : ℝ) / ((numC : ℝ) / denC) -
        ((j * w : ℕ) : ℝ) ^ 2 / (2 * (A : ℝ) * ((numC : ℝ) / denC) ^ 2) ≤
      liPV ((A + j * w : ℕ) : ℝ) := by
    have hsplit := liPV_add_int hA2 hAB
    linarith
  have hli_mono : liPV ((A + j * w : ℕ) : ℝ) ≤ liPV (p : ℝ) :=
    liPV_mono_local (by linarith) (by exact_mod_cast hlow)
  have hpc_le := card_le_card_of_lt hhigh
  linarith

/-- Combine two adjacent prime-range proofs `[A, B)` and `[B, C)`. -/
theorem range_join {A B C : ℕ}
    (h1 : ∀ p : ℕ, p.Prime → A ≤ p → p < B → (((range (p + 1)).filter Nat.Prime).card : ℝ) < liPV (p : ℝ))
    (h2 : ∀ p : ℕ, p.Prime → B ≤ p → p < C → (((range (p + 1)).filter Nat.Prime).card : ℝ) < liPV (p : ℝ)) :
    ∀ p : ℕ, p.Prime → A ≤ p → p < C → (((range (p + 1)).filter Nat.Prime).card : ℝ) < liPV (p : ℝ) := by
  intro p hp hA hC
  by_cases h : p < B
  · exact h1 p hp hA h
  · exact h2 p hp (by omega) hC

#print axioms countBits12
#print axioms checkLoop
#print axioms checkWindow
#print axioms liPV_step_rat
#print axioms log_le_ser
#print axioms checkWindow_sound
#print axioms range_join

end LeanLab.BS2022GRH.PiLtLiWindow247
