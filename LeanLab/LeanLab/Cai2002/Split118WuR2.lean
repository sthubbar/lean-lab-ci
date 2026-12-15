/-
Split of the HARD LEAF `leaf_split118_wu_R2_nonprincipal`, Split118WuChar.lean: the non
principal part R2 of J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 117 to 119.
ROUTE BURST burst-20261210, session S1, KEEP GOING on target Cai2002, part p7 of
claude/Cai2002-S1-b1210.

Wu passes to primitive characters chi mod f, f | q, f > 1, with
E_m(z, h, chi) = sum over l at most L, (l, m) = 1, of g(l) chi(l) times the sum over
z < l n at most z + h, (n, m) = 1, of Lambda(n) chi(n), page 117, and splits the f range at
F = log x ^ r, display 3.4. The top display of page 118 puts the max over m outside the sum over
f and chi, though each q enters with m = q; see the QUESTION in
notes/burst-20261210/Cai2002-S1-b1210-p6.md. The split here states the reduction honestly,
with a choice of m, h and z for each pair f, chi:

* LEAF `leaf_wu_R2_primitive_reduction`, class MEDIUM: page 117, R2 at most K log x times the
  sum over 1 < f at most Q of 1/phi(f) times the sum over primitive chi mod f of |E_m(z, h, chi)|
  for some m at most Q, h at most y, z in (x/2, x] chosen for each chi.
* LEAF `leaf_wu_R2_small_conductor`, class HARD, a CITED wall, Wu Lemma 2.5: relations 3.5 and
  3.6, f at most log x ^ r, for every choice of m, h, z; the bound does not depend on m.
* LEAF `leaf_wu_R2_large_conductor`, class HARD: relations 3.7 to 3.17, f above log x ^ r, for
  every choice. Wu proves this for m fixed only; with m depending on chi it needs a repair, the
  QUESTION above.
* PROVED `wuR2_of_split`: the exact statement of `leaf_split118_wu_R2_nonprincipal`.

Definition added, for the reviewer: `wuEm`, Wu page 117. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- E_m(z, h, chi) of Wu 1993 page 117: the sum over l at most L with (l, m) = 1 of
g(l) chi(l) times the sum of Lambda(n) chi(n) over z < l n at most z + h with (n, m) = 1. -/
def wuEm (g : ℕ → ℝ) (L m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ) : ℂ :=
  ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)

open Classical in
/-- LEAF: Wu 1993 page 117, the reduction of R2 to primitive characters. A non principal chi mod
q is induced by a primitive chi* mod f, f | q, f > 1; chi(n) = chi*(n) for (n, q) = 1 and
chi(n) = 0 otherwise, so the inner sum of `wuR2Inner` is E_q(z, h, chi*), and |chi(a)| = 1.
Swapping the sums over q and f, the sum of 1/phi(q) over q at most Q with f | q is at most
(1/phi(f)) times the sum of 1/phi(r) over r at most Q, O(log x / phi(f)). For each f, chi* take
m, h, z from the q with f | q giving the largest |E_q|. This is the honest form of the top
display of page 118, with the choice of m inside the sum. Class MEDIUM. -/
theorem leaf_wu_R2_primitive_reduction :
    ∀ θ ε B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∃ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
          (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
            0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) ∧
          ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
              wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q) ≤
            K * log x * ∑ f ∈ Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ := by
  classical
    have h_triangle : ∀ (g : ℕ → ℝ) (L q a : ℕ), 1 ≤ q → a.Coprime q → ∀ z h : ℝ,
        wuR2Inner g L z h q a ≤
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := by
      intro g L q a hq ha z h
      have hq0 : q ≠ 0 := by omega
      have : NeZero q := ⟨hq0⟩
      unfold wuR2Inner
      rw [dif_neg hq0]
      have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
      set T := (Icc 1 L).filter (fun l => l.Coprime q) with hT
      set S : ℕ → DirichletCharacter ℂ q → ℂ := fun l χ =>
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hS
      have hswap : ∑ l ∈ T, (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) * S l χ) =
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            conj (χ (a : ZMod q)) * ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod q) * S l χ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        by_cases h1 : χ = 1
        · simp [h1]
        · rw [if_pos h1]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [if_neg h1]
          ring
      rw [hswap]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      congr 1
      · ext χ; simp
      funext χ
      have hn : ‖χ (a : ZMod q)‖ = 1 := by
        have := DirichletCharacter.unit_norm_eq_one χ hunit.unit
        rwa [IsUnit.unit_spec] at this
      rw [norm_mul, Complex.norm_conj, hn, one_mul]
    have h_induced : ∀ (g : ℕ → ℝ) (L q : ℕ), 1 ≤ q → ∀ z h : ℝ,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
          ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g L q χ z h‖ := by
      intro g L q hq z h
      have heq : ∀ χ : DirichletCharacter ℂ q,
          ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
            wuEm g L q χ.primitiveCharacter z h := by
        intro χ
        have hcop : ∀ m : ℕ, m.Coprime q →
            χ (m : ZMod q) = χ.primitiveCharacter (m : ZMod χ.conductor) := by
          intro m hm
          have hm' : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hm
          have := χ.primitiveCharacter_apply_of_isCoprime hm'
          simpa using this.symm
        unfold wuEm
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hlq : l.Coprime q := (Finset.mem_filter.mp hl).2
        rw [hcop l hlq]
        congr 1
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        by_cases hnq : n.Coprime q
        · rw [hcop n hnq]
          split_ifs <;> first | rfl | (exfalso; tauto)
        · have hnu : ¬ IsUnit (n : ZMod q) := by
            rw [ZMod.isUnit_iff_coprime]; exact hnq
          simp [hnq, χ.map_nonunit hnu]
      let σ : DirichletCharacter ℂ q → (Σ f : ℕ, DirichletCharacter ℂ f) :=
        fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
      let τ : (Σ f : ℕ, DirichletCharacter ℂ f) → DirichletCharacter ℂ q :=
        fun s => if hs : s.1 ∣ q then DirichletCharacter.changeLevel hs s.2 else 1
      have hleft : Function.LeftInverse τ σ := by
        intro χ
        simp only [τ, σ, dif_pos χ.conductor_dvd_level]
        exact χ.changeLevel_primitiveCharacter
      have hinj : ∀ s : Finset (DirichletCharacter ℂ q), Set.InjOn σ (s : Set _) :=
        fun _ _ _ _ _ e => hleft.injective e
      calc _ = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖wuEm g L q (σ χ).2 z h‖ := by
              refine Finset.sum_congr rfl (fun χ _ => ?_)
              rw [heq χ]
        _ = ∑ s ∈ ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).image σ,
              ‖wuEm g L q s.2 z h‖ := (Finset.sum_image
                (f := fun s : (Σ f : ℕ, DirichletCharacter ℂ f) => ‖wuEm g L q s.2 z h‖) (hinj _)).symm
        _ ≤ ∑ s ∈ (q.divisors.filter (fun f => 2 ≤ f)).sigma
              (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)),
              ‖wuEm g L q s.2 z h‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
              intro s hs
              obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hs
              have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
              haveI : NeZero q := ⟨by omega⟩
              rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
              refine ⟨⟨⟨χ.conductor_dvd_level, NeZero.ne q⟩, ?_⟩, Finset.mem_univ _,
                χ.primitiveCharacter_isPrimitive⟩
              have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
              have h1 : χ.conductor ≠ 1 := fun e =>
                hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr e)
              show 2 ≤ χ.conductor
              omega
        _ = _ := Finset.sum_sigma _ _ _
    have h_inner_primitive : ∀ (g : ℕ → ℝ) (L q a : ℕ), 1 ≤ q → a.Coprime q → ∀ z h : ℝ,
        wuR2Inner g L z h q a ≤
          ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g L q χ z h‖ := by
      intro g L q a hq ha z h
      exact (h_triangle g L q a hq ha z h).trans (h_induced g L q hq z h)
    have h_div_sum_le : ∀ (w : ℕ → ℝ), (∀ e, 0 ≤ w e) → ∀ s N : ℕ,
        ∑ r ∈ Icc 1 N, (∑ e ∈ r.divisors, w e) / (r : ℝ) ^ s ≤
          (∑ e ∈ Icc 1 N, w e / (e : ℝ) ^ s) * ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ^ s := by
      intro w hw s N
      set P := Icc 1 N ×ˢ Icc 1 N with hP
      set h : ℕ × ℕ → ℝ := fun x => w x.1 / (x.1 : ℝ) ^ s * (1 / (x.2 : ℝ) ^ s) with hh
      have h1 : ∀ r ∈ Icc 1 N, (∑ e ∈ r.divisors, w e) / (r : ℝ) ^ s =
          ∑ x ∈ (P.filter (fun x => x.1 * x.2 ∈ Icc 1 N)).filter (fun x => x.1 * x.2 = r), h x := by
        intro r hr
        have hr' := mem_Icc.mp hr
        rw [Finset.sum_div, ← Nat.sum_divisorsAntidiagonal (fun a _ => w a / (r : ℝ) ^ s)]
        have hset : r.divisorsAntidiagonal =
            (P.filter (fun x => x.1 * x.2 ∈ Icc 1 N)).filter (fun x => x.1 * x.2 = r) := by
          ext ⟨a, b⟩
          simp only [Nat.mem_divisorsAntidiagonal, mem_filter, hP, mem_product, mem_Icc]
          constructor
          · rintro ⟨hab, -⟩
            have ha : 1 ≤ a := by
              rcases Nat.eq_zero_or_pos a with h0 | h0
              · subst h0; simp at hab; omega
              · exact h0
            have hb : 1 ≤ b := by
              rcases Nat.eq_zero_or_pos b with h0 | h0
              · subst h0; simp at hab; omega
              · exact h0
            refine ⟨⟨⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩, ?_⟩, hab⟩
            · nlinarith
            · nlinarith
            · omega
          · rintro ⟨-, hab⟩
            exact ⟨hab, by omega⟩
        rw [hset]
        refine sum_congr rfl ?_
        rintro ⟨a, b⟩ hx
        simp only [mem_filter] at hx
        have hab := hx.2
        simp only [hh]
        rw [← hab]
        push_cast
        have ha : (a : ℝ) ≠ 0 := by
          intro h0; have : a = 0 := by exact_mod_cast h0
          subst this; simp at hab; omega
        have hb : (b : ℝ) ≠ 0 := by
          intro h0; have : b = 0 := by exact_mod_cast h0
          subst this; simp at hab; omega
        field_simp
        ring
      calc ∑ r ∈ Icc 1 N, (∑ e ∈ r.divisors, w e) / (r : ℝ) ^ s
          = ∑ r ∈ Icc 1 N, ∑ x ∈ (P.filter (fun x => x.1 * x.2 ∈ Icc 1 N)).filter (fun x => x.1 * x.2 = r), h x :=
            sum_congr rfl h1
        _ = ∑ x ∈ P with x.1 * x.2 ∈ Icc 1 N, h x :=
            sum_fiberwise_of_maps_to (fun x hx => (mem_filter.mp hx).2) h
        _ ≤ ∑ x ∈ P, h x := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro x _ _
            simp only [hh]
            have := hw x.1
            positivity
        _ = _ := by
            rw [hP, sum_product, sum_mul_sum]
    have h_div_totient_le : ∀ (r : ℕ), 1 ≤ r →
        (r : ℝ) / (r.totient : ℝ) ≤ ∑ e ∈ r.divisors, 1 / (e.totient : ℝ) := by
      intro r hr
      rw [← Nat.sum_div_divisors r (fun e => 1 / (e.totient : ℝ))]
      rw [show (r : ℝ) / (r.totient : ℝ) = ∑ d ∈ r.divisors, (d.totient : ℝ) / (r.totient : ℝ) by
        rw [← Finset.sum_div]; congr 1; exact_mod_cast (Nat.sum_totient r).symm]
      refine sum_le_sum fun d hd => ?_
      have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
      have hpos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hdr) (Nat.pos_of_mem_divisors hd)
      have h1 : 1 ≤ (r / d).totient := Nat.totient_pos.mpr hpos
      have h2 : 1 ≤ r.totient := Nat.totient_pos.mpr hr
      have hsup : d.totient * (r / d).totient ≤ r.totient := by
        have := Nat.totient_super_multiplicative d (r / d)
        rwa [Nat.mul_div_cancel' hdr] at this
      have h1' : (1 : ℝ) ≤ ((r / d).totient : ℝ) := by exact_mod_cast h1
      have h2' : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast h2
      have hsup' : (d.totient : ℝ) * ((r / d).totient : ℝ) ≤ (r.totient : ℝ) := by
        exact_mod_cast hsup
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h_sum_inv_totient_le :
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
          ∑ r ∈ Icc 1 N, 1 / (r.totient : ℝ) ≤ C * (1 + log N) := by
      set Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ
      have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
      have hsq : ∀ N : ℕ, ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ^ 2 ≤ Z :=
        fun N => hsum.sum_le_tsum _ (fun i _ => by positivity)
      have htot : ∀ e : ℕ, 0 ≤ 1 / (e.totient : ℝ) := fun e => by positivity
      refine ⟨Z * Z + 1, by positivity, fun N hN => ?_⟩
      have hlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      have hS2 : ∑ e ∈ Icc 1 N, (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1 ≤ Z * Z := by
        calc ∑ e ∈ Icc 1 N, (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1
            ≤ ∑ e ∈ Icc 1 N, (∑ k ∈ e.divisors, 1 / (k.totient : ℝ)) / (e : ℝ) ^ 2 := by
              refine sum_le_sum fun e he => ?_
              have he1 : 1 ≤ e := (mem_Icc.mp he).1
              have hep : (0 : ℝ) < e := by exact_mod_cast he1
              have := h_div_totient_le e he1
              have heq : (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1 =
                  ((e : ℝ) / (e.totient : ℝ)) / (e : ℝ) ^ 2 := by
                field_simp
              rw [heq]
              exact div_le_div_of_nonneg_right this (by positivity)
          _ ≤ (∑ k ∈ Icc 1 N, (1 / (k.totient : ℝ)) / (k : ℝ) ^ 2) *
                ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ^ 2 := h_div_sum_le _ htot 2 N
          _ ≤ Z * Z := by
              apply mul_le_mul _ (hsq N) (sum_nonneg fun i _ => by positivity) hZ0
              refine le_trans (sum_le_sum fun k hk => ?_) (hsq N)
              have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
              have : (1 : ℝ) ≤ (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
              have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
              have hk2 : (0:ℝ) < (k : ℝ) ^ 2 := by positivity
              rw [div_div]
              apply one_div_le_one_div_of_le hk2
              nlinarith
      have hH : ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ^ 1 ≤ 1 + log N := by
        have := harmonic_le_one_add_log N
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
        simpa [pow_one, one_div] using this
      calc ∑ r ∈ Icc 1 N, 1 / (r.totient : ℝ)
          ≤ ∑ r ∈ Icc 1 N, (∑ e ∈ r.divisors, 1 / (e.totient : ℝ)) / (r : ℝ) ^ 1 := by
            refine sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
            have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
            have := h_div_totient_le r hr1
            have heq : 1 / (r.totient : ℝ) = ((r : ℝ) / (r.totient : ℝ)) / (r : ℝ) ^ 1 := by
              field_simp
            rw [heq]
            exact div_le_div_of_nonneg_right this (by positivity)
        _ ≤ (∑ e ∈ Icc 1 N, (1 / (e.totient : ℝ)) / (e : ℝ) ^ 1) *
              ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ^ 1 := h_div_sum_le _ htot 1 N
        _ ≤ (Z * Z) * (1 + log N) :=
            mul_le_mul hS2 hH (sum_nonneg fun i _ => by positivity) (by positivity)
        _ ≤ (Z * Z + 1) * (1 + log N) := by nlinarith
    have h_inv_totient_multiples :
        ∃ C : ℝ, 0 < C ∧ ∀ N f : ℕ, 1 ≤ N → 1 ≤ f →
          ∑ q ∈ (Icc 1 N).filter (fun q => f ∣ q), 1 / (q.totient : ℝ) ≤
            C * (1 + log N) / (f.totient : ℝ) := by
      obtain ⟨C, hC, HC⟩ := h_sum_inv_totient_le
      refine ⟨C, hC, fun N f hN hf => ?_⟩
      have hft : (1 : ℝ) ≤ (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hf
      have hsub : (Icc 1 N).filter (fun q => f ∣ q) ⊆ (Icc 1 N).image (fun r => f * r) := by
        intro q hq
        rw [mem_filter, mem_Icc] at hq
        obtain ⟨⟨hq1, hqN⟩, hfq⟩ := hq
        rw [mem_image]
        refine ⟨q / f, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1 hfq) hf,
          (Nat.div_le_self q f).trans hqN⟩, Nat.mul_div_cancel' hfq⟩
      have hinj : Set.InjOn (fun r => f * r) (Icc 1 N : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hf hab
      calc ∑ q ∈ (Icc 1 N).filter (fun q => f ∣ q), 1 / (q.totient : ℝ)
          ≤ ∑ q ∈ (Icc 1 N).image (fun r => f * r), 1 / (q.totient : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ r ∈ Icc 1 N, 1 / ((f * r).totient : ℝ) := sum_image hinj
        _ ≤ ∑ r ∈ Icc 1 N, (1 / (f.totient : ℝ)) * (1 / (r.totient : ℝ)) := by
            refine sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
            have hrt : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
            have hs : (f.totient : ℝ) * (r.totient : ℝ) ≤ ((f * r).totient : ℝ) := by
              exact_mod_cast Nat.totient_super_multiplicative f r
            rw [div_mul_div_comm, one_mul]
            exact one_div_le_one_div_of_le (by positivity) hs
        _ = (1 / (f.totient : ℝ)) * ∑ r ∈ Icc 1 N, 1 / (r.totient : ℝ) := by rw [mul_sum]
        _ ≤ (1 / (f.totient : ℝ)) * (C * (1 + log N)) :=
            mul_le_mul_of_nonneg_left (HC N hN) (by positivity)
        _ = C * (1 + log N) / (f.totient : ℝ) := by ring
    have h_Q_ge_one : ∀ (θ B : ℝ), 3 / 5 ≤ θ →
        ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → 1 ≤ x ^ (θ - 1 / 2) / log x ^ B := by
      intro θ B hθ
      have hδ : 0 < θ - 1 / 2 := by linarith
      have hev := (isLittleO_log_rpow_rpow_atTop B hδ).bound (show (0 : ℝ) < 1 by norm_num)
      obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
      refine ⟨max x1 3, fun x hx => ?_⟩
      have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
      have hlog : 0 < log x := Real.log_pos (by linarith)
      have h := hx1 x ((le_max_left _ _).trans hx)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog B), one_mul]
      exact h
    intro θ ε B hε hθ hθ1 hB
    obtain ⟨C, hC, HC⟩ := h_inv_totient_multiples
    obtain ⟨x1, hx1⟩ := h_Q_ge_one θ B (by linarith)
    refine ⟨2 * C, by positivity, max x1 3, fun x hx g hg a h z ha hh hz => ?_⟩
    have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
    have hQ1 : 1 ≤ x ^ (θ - 1 / 2) / log x ^ B := hx1 x ((le_max_left _ _).trans hx)
    have hlog : 1 ≤ log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    set Q := x ^ (θ - 1 / 2) / log x ^ B with hQ
    set N := ⌊Q⌋₊ with hN
    set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ1)
    let E : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℝ := fun f χ q => ‖wuEm g L q χ (z q) (h q)‖
    let S : ℕ → Finset ℕ := fun f => (Icc 1 N).filter (fun q => f ∣ q)
    let M : (f : ℕ) → DirichletCharacter ℂ f → ℕ := fun f χ =>
      if hf : (S f).Nonempty then Classical.choose ((S f).exists_max_image (E f χ) hf) else 1
    have hMmem : ∀ f χ, (S f).Nonempty → M f χ ∈ S f := by
      intro f χ hf
      simp only [M, dite_cond_eq_true (eq_true hf)]
      exact (Classical.choose_spec ((S f).exists_max_image (E f χ) hf)).1
    have hMmax : ∀ f χ q, q ∈ S f → E f χ q ≤ E f χ (M f χ) := by
      intro f χ q hq
      have hf : (S f).Nonempty := ⟨q, hq⟩
      simp only [M, dite_cond_eq_true (eq_true hf)]
      exact (Classical.choose_spec ((S f).exists_max_image (E f χ) hf)).2 q hq
    have hMbd : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ Q := by
      intro f χ
      by_cases hf : (S f).Nonempty
      · have hm := hMmem f χ hf
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨hm.1.1, (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))⟩
      · simp only [M, dite_cond_eq_false (eq_false hf)]
        exact ⟨le_rfl, by exact_mod_cast hQ1⟩
    refine ⟨M, fun f χ => h (M f χ), fun f χ => z (M f χ), fun f χ =>
      ⟨(hMbd f χ).1, (hMbd f χ).2, (hh _).1, (hh _).2, (hz _).1, (hz _).2⟩, ?_⟩
    set P : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
      fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hP
    have step1 : ∑ q ∈ Icc 1 N, 1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q) ≤
        ∑ q ∈ Icc 1 N, ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (h_inner_primitive g L q (a q) hq1 (ha q) (z q) (h q)).trans ?_
      refine Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ _ => ?_))
      have hfq : f ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
      exact hMmax f χ q (Finset.mem_filter.mpr ⟨hq, hfq⟩)
    have step2 : ∑ q ∈ Icc 1 N, ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) =
        ∑ f ∈ Icc 2 N, ∑ q ∈ S f, 1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
      refine Finset.sum_comm' (fun q f => ?_)
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hq1, hqN⟩, ⟨hfq, hq0⟩, hf2⟩
        exact ⟨⟨⟨hq1, hqN⟩, hfq⟩, hf2, (Nat.le_of_dvd (by omega) hfq).trans hqN⟩
      · rintro ⟨⟨⟨hq1, hqN⟩, hfq⟩, hf2, hfN⟩
        exact ⟨⟨hq1, hqN⟩, ⟨hfq, by omega⟩, hf2⟩
    have hlogN : 1 + log N ≤ 2 * log x := by
      have hNx : (N : ℝ) ≤ x := by
        have h1 : (N : ℝ) ≤ Q := Nat.floor_le (by linarith)
        have h2 : Q ≤ x := by
          rw [hQ, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) B)]
          have hb : 1 ≤ log x ^ B := Real.one_le_rpow hlog hB.le
          have hxθ : x ^ (θ - 1 / 2) ≤ x := by
            calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = x := Real.rpow_one x
          nlinarith
        exact h1.trans h2
      have : log N ≤ log x := Real.log_le_log (by exact_mod_cast hN1) hNx
      linarith
    have step3 : ∀ f ∈ Icc 2 N, ∑ q ∈ S f, 1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) ≤
        2 * C * log x * (1 / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ)) := by
      intro f hf
      have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp hf).1; omega
      rw [← Finset.sum_mul]
      have hE : 0 ≤ ∑ χ ∈ P f, E f χ (M f χ) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have h1 := HC N f hN1 hf1
      have hφ : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      calc (∑ q ∈ S f, 1 / (q.totient : ℝ)) * ∑ χ ∈ P f, E f χ (M f χ)
          ≤ C * (1 + log N) / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) :=
            mul_le_mul_of_nonneg_right h1 hE
        _ ≤ C * (2 * log x) / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
            apply mul_le_mul_of_nonneg_right _ hE
            apply div_le_div_of_nonneg_right _ hφ.le
            exact mul_le_mul_of_nonneg_left hlogN hC.le
        _ = _ := by ring
    calc _ ≤ _ := step1
      _ = _ := step2
      _ ≤ ∑ f ∈ Icc 2 N, 2 * C * log x * (1 / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ)) :=
          Finset.sum_le_sum step3
      _ = _ := by rw [← Finset.mul_sum]

open Classical in
/-- LEAF: Wu 1993 page 118, relations 3.5 and 3.6, small conductors f at most F = log x ^ r:
(3.5) removes (n, m) = 1 at cost O(log^2 x), then Lemma 2.5, the prime number theorem for
primitive characters of small conductor in the short intervals (z/l, (z + h)/l], valid since
l at most x^((5 theta - 3)/2 - epsilon) gives y/l at least (x/l)^((3 + epsilon)/5); Cauchy
Schwarz on g. The bound does not depend on m, so it holds for every choice of m, h, z for each
chi. Every r and B. Class HARD, a CITED wall: Wu Lemma 2.5. -/
theorem leaf_wu_R2_small_conductor :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 pages 119 to 128, relations 3.7 to 3.17, large conductors f above
F = log x ^ r, r = 3A + lambda + 34 as on page 118, with B as on page 117: dyadic ranges
(Q', 2Q'] with the bound 3.8, by Perelli, Pintz and Salerno when L at most x^(1/2 + epsilon) and
by Ricci otherwise, through the hybrid large sieve and Heath-Brown's identity. Here m, h, z may
depend on chi; Wu proves 3.8 for each fixed m only, with coefficients g(l) 1_{(l, m) = 1},
so this LEAF needs a repair of that step, the QUESTION of part p6. Class HARD. -/
theorem leaf_wu_R2_large_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => log x ^ r < (f : ℝ)),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

/-- The exact statement of `leaf_split118_wu_R2_nonprincipal` from the three LEAFs: split the
f sum at log x ^ r, display 3.4, and log x / log x ^ (A + 1) = 1 / log x ^ A. -/
theorem wuR2_of_split : type_of% leaf_split118_wu_R2_nonprincipal := by
  classical
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, r, hr, K2, hK2, x2, H2⟩ := leaf_wu_R2_large_conductor θ ε A hε hθ hθ1 hA
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_conductor θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K0, hK0, x0, H0⟩ := leaf_wu_R2_primitive_reduction θ ε B hε hθ hθ1 hB
  refine ⟨B, hB, K0 * (K1 + K2), by positivity, max (max x0 x1) (max x2 3),
    fun x hx g hg a h z ha hh hz => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨M, H, Z, hMHZ, e0⟩ :=
    H0 x ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) g hg a h z ha hh hz
  have e1 := H1 x ((le_max_right _ _).trans ((le_max_left _ _).trans hx)) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) g hg M H Z hMHZ
  have hlog : 0 < log x := Real.log_pos (by linarith)
  set S := ∑ f ∈ Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (f.totient : ℝ) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ with hS
  have hsplit : S ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := by
    rw [hS, ← Finset.sum_filter_add_sum_filter_not _ (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r)]
    have hfil : (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
        (fun (f : ℕ) => ¬ (f : ℝ) ≤ log x ^ r) =
        (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => log x ^ r < (f : ℝ)) :=
      Finset.filter_congr (fun f _ => not_le)
    rw [hfil]
    exact add_le_add e1 e2
  have hpow : log x ^ (A + 1) = log x ^ A * log x := by
    rw [Real.rpow_add hlog, Real.rpow_one]
  have hA0 : 0 < log x ^ A := Real.rpow_pos_of_pos hlog A
  calc _ ≤ K0 * log x * S := e0
    _ ≤ K0 * log x * (K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1)) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = K0 * (K1 + K2) * x ^ θ / log x ^ A := by
        rw [hpow]; field_simp

#print axioms wuR2_of_split

end LeanLab.Cai2002
