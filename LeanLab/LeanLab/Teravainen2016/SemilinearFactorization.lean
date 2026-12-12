import LeanLab.Teravainen2016.SemilinearWeights
open Real
open scoped Classical
namespace LeanLab.Teravainen2016

private theorem prefix_partition {ps : List ℕ} {U V D H T : ℝ} (hps : ∀ p ∈ ps, 0<p)
    (hV : 0 < V) (hD : 1 ≤ D) (hUV : U*V ≤ D) (hDH : D ≤ H)
    (hT : H^2*V ≤ T) (hHD : D^2 ≤ T) (hprod : (ps.prod:ℝ) ≤ H)
    (hfirst : ∀ h : 0 < ps.length, (ps[0]:ℝ) ≤ D)
    (hrest : ∀ i : ℕ, 1 ≤ i → ∀ h : i < ps.length, (ps[i]:ℝ) ≤ V) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ ps.prod=a*b ∧ (a:ℝ)≤D ∧ (a:ℝ)*b^2*D≤T ∧ (U≤a ∨ b=1) := by
  have hd0 := List.prod_pos hps
  have hD0 := zero_lt_one.trans_le hD
  by_cases hf : (ps.prod:ℝ) ≤ D
  · refine ⟨ps.prod,1,hd0,by decide,by simp,hf,?_,Or.inr rfl⟩
    simp only [Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_right hf hD0.le).trans (by nlinarith)
  let bad (i : ℕ) := D < ((ps.take i).prod:ℝ)
  have hex : ∃ i : ℕ, bad i := ⟨ps.length,by simpa only [bad,List.take_length] using lt_of_not_ge hf⟩
  let i := Nat.find hex
  have hbad : bad i := Nat.find_spec hex
  have hil : i ≤ ps.length := Nat.find_min' hex (by simpa only [bad,List.take_length] using lt_of_not_ge hf)
  have hi0 : i ≠ 0 := by intro e; simpa [e,bad,not_lt_of_ge hD] using hbad
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hjl : j < ps.length := by omega
  let a := (ps.take j).prod
  let b := (ps.drop j).prod
  have he : ps.prod=a*b := by simpa [a,b,← List.prod_append]
  have ha0 : 0 < a := List.prod_pos (fun x h => hps _ (List.mem_of_mem_take h))
  have hb0 : 0 < b := List.prod_pos (fun x h => hps _ (List.mem_of_mem_drop h))
  have ha : (a:ℝ) ≤ D := le_of_not_gt (Nat.find_min hex (show j < i by omega))
  have hDnext : D < (a:ℝ)*ps[j] := by
    change D < ((ps.take i).prod:ℝ) at hbad
    rw [hj,List.take_succ_eq_append_getElem hjl,List.prod_append] at hbad
    simpa only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul] using hbad
  have hjpos : 1 ≤ j := by
    by_contra! hh
    have e : j=0 := by omega
    subst j
    have ha1 : a=1 := by simp [a]
    simpa [ha1,not_lt_of_ge (hfirst hjl)] using hDnext
  have hDV : D ≤ (a:ℝ)*V := hDnext.le.trans (mul_le_mul_of_nonneg_left (hrest j hjpos hjl) (by positivity))
  have hUV' : U ≤ a := le_of_mul_le_mul_right (hUV.trans hDV) hV
  have Hab : (a:ℝ)*b ≤ H := by exact_mod_cast (he ▸ hprod)
  have hbound : ((a:ℝ)*b)^2 ≤ H^2 := pow_le_pow_left₀ (by positivity) Hab _
  refine ⟨a,b,ha0,hb0,he,ha,?_,Or.inl hUV'⟩
  calc _ ≤ (a:ℝ)*b^2*(a*V) := by gcongr
       _ = ((a:ℝ)*b)^2*V := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right hbound hV.le).trans hT

/-- Teräväinen, Lemma 9.2 on pages 36 to 37. -/
theorem lower_semilinear_factorization (x θ ε D z : ℝ) (hx : 1 ≤ x)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/30) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hz : z ≤ x^((1:ℝ)/3-2*θ-2*ε^2)) (hD : x^((1:ℝ)/3-2*θ-2*ε^2) ≤ D)
    (hD' : D ≤ x^((3:ℝ)/7*(1-4*θ)-ε)) (d : ℕ)
    (hs : SemilinearSupport false (x^((3:ℝ)/7*(1-4*θ)-ε)) z d) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ d=a*b ∧ (a:ℝ)≤D ∧
      (a:ℝ)*b^2 ≤ x^(1-4*θ-2*ε^2)/D ∧ (x^((1:ℝ)/10)≤a ∨ b=1) := by
  let ρ := (3:ℝ)/7*(1-4*θ)-ε
  let σ := (1:ℝ)/3-2*θ-2*ε^2
  let t := 1-4*θ-2*ε^2
  have hx0 := zero_lt_one.trans_le hx
  obtain ⟨hd,ps,he,ho,hp,hs⟩ := hs
  have hε2 : ε^2 ≤ 1/100 := by nlinarith [mul_nonneg (sub_nonneg.mpr hε') (by linarith : 0 ≤ 1/10+ε)]
  have hD1 : 1 ≤ D := (Real.one_le_rpow hx (by dsimp [σ]; nlinarith : 0 ≤ σ)).trans hD
  have heS : (1:ℝ)/10+ρ/3 ≤ σ := by dsimp [σ,ρ]; nlinarith
  have hpow : (x^ρ)^2*x^(ρ/3) ≤ x^t := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    dsimp [ρ,t]; push_cast; nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1/10-ε)]
  have hD2 : D^2 ≤ x^t := by
    calc _ ≤ (x^ρ)^2 := pow_le_pow_left₀ (by linarith) hD' _
         _ = x^(ρ*(2:ℕ)) := (Real.rpow_mul_natCast hx0.le _ _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by dsimp [t,ρ]; push_cast; nlinarith)
  have hrest (i : ℕ) (hi : 1 ≤ i) (hil : i < ps.length) : (ps[i]:ℝ) ≤ x^(ρ/3) := by
    have hl : 1 < ps.length := by omega
    have h := hs 1 (by decide) (by simp; omega)
    have htake : (ps.take 1).prod = ps[0] := by rw [show 1=0+1 by decide,List.take_succ_eq_append_getElem (by omega : 0<ps.length)]; simp
    have h12 : (ps[1]:ℝ) ≤ ps[0] := by exact_mod_cast (List.pairwise_iff_getElem.mp ho 0 1 (by omega) hl (by decide)).le
    have hform : (ps[0]:ℝ)*(ps[1]:ℝ)^2 ≤ x^ρ := by
      simpa [List.getD,htake,show (ps[1]?:Option ℕ)=some ps[1] by simp [hl]] using h
    have hc : (ps[1]:ℝ)^3 ≤ (x^(ρ/3))^3 := by
      rw [← Real.rpow_mul_natCast hx0.le,show ρ/3*(3:ℕ)=ρ by push_cast; ring]
      nlinarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg (ps[1]:ℝ))]
    have h1 := le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Real.rpow_nonneg hx0.le _) hc
    by_cases hi1 : i=1
    · subst i; exact h1
    · exact (show (ps[i]:ℝ) ≤ ps[1] by exact_mod_cast (List.pairwise_iff_getElem.mp ho 1 i hl hil (by omega)).le).trans h1
  have huv : x^((1:ℝ)/10)*x^(ρ/3) ≤ D := by
    rw [← Real.rpow_add hx0]; exact (Real.rpow_le_rpow_of_exponent_le hx heS).trans hD
  obtain ⟨a,b,ha,hb,hab,haD,heT,hb'⟩ := prefix_partition (ps:=ps) (fun p hh => (hp p hh).1.pos)
    (Real.rpow_pos_of_pos hx0 (ρ/3)) hD1 huv hD' hpow hD2 (he ▸ hd)
    (fun hi => ((hp _ (List.getElem_mem _)).2.trans hz).trans hD) hrest
  exact ⟨a,b,ha,hb,he ▸ hab,haD,(le_div_iff₀ (zero_lt_one.trans_le hD1)).mpr heT,hb'⟩


/-- The upper semilinear factorization in Remark 9.4 on page 36. -/
theorem upper_semilinear_factorization (x θ ε D : ℝ) (hx : 1 ≤ x)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/40) (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hD : x^((1:ℝ)/3-2*θ-2*ε^2) ≤ D)
    (hD' : D ≤ x^((2:ℝ)/5*(1-4*θ)-ε)) (ps : List ℕ)
    (ho : ps.Pairwise (fun p q => q ≤ p)) (hp : ∀ p ∈ ps, p.Prime)
    (hd : (ps.prod:ℝ) ≤ x^((2:ℝ)/5*(1-4*θ)-ε))
    (hs : ∀ k : ℕ, ∀ h : 2*k < ps.length,
      ((ps.take (2*k)).prod:ℝ)*(ps[2*k]:ℝ)^2 ≤ x^((2:ℝ)/5*(1-4*θ)-ε)) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ ps.prod=a*b ∧ (a:ℝ)≤D ∧
      (a:ℝ)*b^2 ≤ x^(1-4*θ-2*ε^2)/D ∧ (x^((1:ℝ)/10)≤a ∨ b=1) := by
  let ρ := (2:ℝ)/5*(1-4*θ)-ε
  let σ := (1:ℝ)/3-2*θ-2*ε^2
  let t := 1-4*θ-2*ε^2
  have hx0 := zero_lt_one.trans_le hx
  have hε2 : ε^2 ≤ 1/10000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hε') (by linarith : 0 ≤ 1/100+ε)]
  have hD1 : 1 ≤ D := (Real.one_le_rpow hx (by dsimp [σ]; nlinarith : 0 ≤ σ)).trans hD
  have heS : (1:ℝ)/10+ρ/2 ≤ σ := by dsimp [σ,ρ]; nlinarith
  have hpow : (x^ρ)^2*x^(ρ/2) ≤ x^t := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    dsimp [ρ,t]; push_cast; nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1/100-ε)]
  have hD2 : D^2 ≤ x^t := by
    calc _ ≤ (x^ρ)^2 := pow_le_pow_left₀ (by linarith) hD' _
         _ = x^(ρ*(2:ℕ)) := (Real.rpow_mul_natCast hx0.le _ _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by dsimp [t,ρ]; push_cast; nlinarith)
  have hfirst (hl : 0 < ps.length) : (ps[0]:ℝ) ≤ x^(ρ/2) := by
    have h1 : (ps[0]:ℝ)^2 ≤ x^ρ := by simpa only [Nat.mul_zero,List.take_zero,List.prod_nil,Nat.cast_one,one_mul] using hs 0 hl
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Real.rpow_nonneg hx0.le _)
    rw [← Real.rpow_mul_natCast hx0.le,show ρ/2*(2:ℕ)=ρ by push_cast; ring]
    exact h1
  have huv : x^((1:ℝ)/10)*x^(ρ/2) ≤ D := by
    rw [← Real.rpow_add hx0]; exact (Real.rpow_le_rpow_of_exponent_le hx heS).trans hD
  have hVD : x^(ρ/2) ≤ D := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : ρ/2 ≤ σ)).trans hD
  obtain ⟨a,b,ha,hb,hab,haD,heT,hb'⟩ := prefix_partition (ps:=ps) (fun p hh => (hp p hh).pos)
    (Real.rpow_pos_of_pos hx0 (ρ/2)) hD1 huv hD' hpow hD2 hd
    (fun hi => (hfirst hi).trans hVD) (fun i hi hil =>
      (show (ps[i]:ℝ) ≤ ps[0] by exact_mod_cast (List.pairwise_iff_getElem.mp ho 0 i (by omega) hil (by omega))).trans (hfirst (by omega)))
  exact ⟨a,b,ha,hb,hab,haD,(le_div_iff₀ (zero_lt_one.trans_le hD1)).mpr heT,hb'⟩

#print axioms lower_semilinear_factorization
#print axioms upper_semilinear_factorization
end LeanLab.Teravainen2016
