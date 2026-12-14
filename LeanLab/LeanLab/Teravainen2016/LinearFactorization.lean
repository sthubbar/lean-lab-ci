import LeanLab.Teravainen2016.SemilinearWeights

open Real
open scoped Classical
namespace LeanLab.Teravainen2016

/-- The prefix bound used in Teräväinen, Lemma 9.1, pages 35 to 36. -/
private theorem linear_prefix (ps : List ℕ) (hord : ps.Pairwise (fun p q => q<p))
    (hprime : ∀ p ∈ ps, p.Prime) (H : ℝ)
    (hodd : ∀ k : ℕ, ∀ h : 2*k < ps.length,
      ((ps.take (2*k)).prod:ℝ)*(ps[2*k]:ℝ)^3 ≤ H)
    (i : ℕ) (hi : i < ps.length) :
    ((ps.take i).prod:ℝ)*(ps[i]:ℝ)^2 ≤ H := by
  by_cases he : i%2=0
  · have eq : i=2*(i/2) := by omega
    have h := hodd (i/2) (by omega)
    simp only [← eq] at h
    have hp : (1:ℝ) ≤ ps[i] := by exact_mod_cast (hprime _ (List.getElem_mem _)).one_le
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide : 2≤3)) (by positivity)) h
  · let j := 2*(i/2)
    have heq : i=j+1 := by dsimp [j]; omega
    have hj : j < ps.length := by omega
    have h := hodd (i/2) hj
    change ((ps.take j).prod:ℝ)*(ps[j]:ℝ)^3 ≤ H at h
    have hji : (ps[i]:ℝ) ≤ ps[j] := by exact_mod_cast (List.pairwise_iff_getElem.mp hord j i hj hi (by omega)).le
    have eq : (ps.take i).prod = (ps.take j).prod * ps[j] := by rw [heq,List.take_succ_eq_append_getElem hj]; simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    rw [eq,Nat.cast_mul]
    calc _ ≤ ((ps.take j).prod:ℝ)*ps[j]*(ps[j]:ℝ)^2 := by gcongr
         _ = _ := by ring
         _ ≤ _ := h

private theorem linear_bins (ps : List ℕ) (hord : ps.Pairwise (fun p q => q<p))
    (hprime : ∀ p ∈ ps, p.Prime) (U D H : ℝ) (hU : 1 ≤ U) (hD : U^2 ≤ D) (hH : D ≤ H)
    (hfirst : ∀ i : ℕ, ∀ hi : i < ps.length, (ps[i]:ℝ) ≤ D)
    (hpref : ∀ i : ℕ, ∀ hi : i < ps.length, ((ps.take i).prod:ℝ)*(ps[i]:ℝ)^2 ≤ H) :
    ∃ a b : ℕ, ps.prod=a*b ∧ (a:ℝ)≤D ∧ (b:ℝ)*D≤H ∧ (U≤a ∨ b=1) := by
  have hD0 : 0 < D := by nlinarith
  have step (i : ℕ) (hi : i ≤ ps.length) :
      ∃ a b : ℕ, (ps.take i).prod=a*b ∧ (a:ℝ)≤D ∧ (b:ℝ)*D≤H ∧ (U≤a ∨ b=1) := by
    induction i with
    | zero => exact ⟨1,1,by simp,by push_cast; nlinarith,by simpa,Or.inr rfl⟩
    | succ i ih =>
      have hi' : i < ps.length := by omega
      obtain ⟨a,b,hab,ha,hb,hbig⟩ := ih (by omega)
      let p := ps[i]
      have hp : 0 < p := (hprime _ (List.getElem_mem _)).pos
      have heq : (ps.take (i+1)).prod = a*b*p := by rw [List.take_succ_eq_append_getElem hi',List.prod_append,hab]; simp [p]
      by_cases hfit : (a:ℝ)*p ≤ D
      · refine ⟨a*p,b,by rw [heq]; ring,by exact_mod_cast hfit,hb,?_⟩
        exact hbig.imp (fun hh => hh.trans (by exact_mod_cast (Nat.le_mul_of_pos_right a hp))) id
      · have hbig' : U ≤ a := by
          by_contra! hh
          have hb1 := hbig.resolve_left hh.not_ge
          subst b
          rw [mul_one] at hab
          by_cases hi0 : i=0
          · subst i
            have ha1 : a=1 := by simpa using hab.symm
            exact hfit (by simpa [ha1,p] using hfirst 0 hi')
          · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            have hj : j<ps.length := by omega
            have hpos : 0 < (ps.take j).prod := List.prod_pos (fun q hq => (hprime _ (List.mem_of_mem_take hq)).pos)
            rw [List.take_succ_eq_append_getElem hj,List.prod_append] at hab
            simp only [List.prod_cons,List.prod_nil,mul_one] at hab
            have hpa : p ≤ a :=
              (List.pairwise_iff_getElem.mp hord j (j+1) hj hi' (by omega)).le.trans
                (by rw [← hab]; exact Nat.le_mul_of_pos_left _ hpos)
            have hp' : (p:ℝ) ≤ a := by exact_mod_cast hpa
            exact hfit ((mul_le_mul (le_of_lt hh) (hp'.trans hh.le) (by positivity) (by linarith)).trans (by nlinarith))
        have hs := hpref i hi'
        rw [hab,Nat.cast_mul] at hs
        have hs' : (b:ℝ)*p*D ≤ H := by
          have h := mul_le_mul_of_nonneg_left (le_of_not_ge hfit) (by positivity : 0≤(b:ℝ)*p)
          change (a:ℝ)*b*(p:ℝ)^2 ≤ H at hs
          nlinarith
        exact ⟨a,b*p,by rw [heq]; ring,ha,by exact_mod_cast hs',Or.inl hbig'⟩
  simpa using step ps.length le_rfl

/-- Teräväinen, Lemma 9.1, pages 35 to 36. The support is given by its list of
descending prime factors and its odd prefix inequalities. -/
theorem upper_linear_factorization (x θ ε D : ℝ) (hx : 1 ≤ x) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1/30) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : x^((1:ℝ)/5) ≤ D) (hD' : D ≤ x^((1-4*θ)/2-ε))
    (ps : List ℕ) (hord : ps.Pairwise (fun p q => q<p)) (hprime : ∀ p ∈ ps, p.Prime)
    (hodd : ∀ k : ℕ, ∀ h : 2*k < ps.length,
      ((ps.take (2*k)).prod:ℝ)*(ps[2*k]:ℝ)^3 ≤ x^((1-4*θ)/2-ε)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ps.prod = a*b ∧ (a:ℝ) ≤ D ∧
      (a:ℝ)*b^2 ≤ x^(1-4*θ-2*ε^2)/D ∧ (x^((1:ℝ)/10) ≤ a ∨ b=1) := by
  let ρ := (1-4*θ)/2-ε
  let U := x^((1:ℝ)/10)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hU : 1 ≤ U := Real.one_le_rpow hx (by norm_num)
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hx0 _).trans_le hD
  have hU2 : U^2 ≤ D := by
    dsimp [U]; rw [← Real.rpow_mul_natCast hx0.le]; norm_num; exact hD
  have hfirst (i : ℕ) (hi : i<ps.length) : (ps[i]:ℝ) ≤ D := by
    have hi0 : 0 < ps.length := by omega
    have h := hodd 0 hi0
    simp only [Nat.mul_zero,List.take_zero,List.prod_nil,Nat.cast_one,one_mul] at h
    have hh : (ps[i]:ℝ) ≤ ps[0] := by
      by_cases he : i=0
      · subst i; rfl
      · exact_mod_cast (List.pairwise_iff_getElem.mp hord 0 i hi0 hi (by omega)).le
    have h0 : (ps[0]:ℝ)^3 ≤ (x^((1:ℝ)/5))^3 := by
      rw [← Real.rpow_mul_natCast hx0.le]; exact h.trans (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith))
    exact hh.trans ((le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) h0).trans hD)
  obtain ⟨a,b,he,ha,hb,hlo⟩ := linear_bins ps hord hprime U D (x^ρ) hU hU2 hD' hfirst (linear_prefix ps hord hprime _ hodd)
  have hp0 : 0 < a*b := he ▸ List.prod_pos (fun q hq => (hprime q hq).pos)
  refine ⟨a,b,Nat.pos_of_mul_pos_right hp0,Nat.pos_of_mul_pos_left hp0,he,ha,(le_div_iff₀ hD0).mpr ?_,hlo⟩
  have hprod : (a:ℝ)*b ≤ x^ρ := by
    by_cases hnil : ps=[]
    · subst ps; rw [← Nat.cast_mul,← he]; simpa using (hU.trans (by nlinarith [hU2] : U ≤ D)).trans hD'
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hnil).ne'
      have hj' : j<ps.length := by omega
      have hv := linear_prefix ps hord hprime _ hodd j hj'
      have hpr : (1:ℝ)≤ps[j] := by exact_mod_cast (hprime _ (List.getElem_mem _)).one_le
      have he' : ps.prod = (ps.take j).prod*ps[j] := by
        calc _ = (ps.take ps.length).prod := by simp
             _ = _ := by rw [hj,List.take_succ_eq_append_getElem hj']; simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      rw [← Nat.cast_mul,← he,he',Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (ps[j]:ℝ) ≤ (ps[j]:ℝ)^2) (by positivity)).trans hv
  have h := mul_le_mul hprod hb (mul_nonneg (Nat.cast_nonneg _) hD0.le) (Real.rpow_nonneg hx0.le _)
  calc _ = ((a:ℝ)*b)*((b:ℝ)*D) := by ring
       _ ≤ _ := h
       _ = x^(ρ+ρ) := (Real.rpow_add hx0 _ _).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by dsimp [ρ]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')])

#print axioms upper_linear_factorization
end LeanLab.Teravainen2016
