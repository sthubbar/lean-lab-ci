import LeanLab.HelfgottMajor.DirichletPowerCertificate748
import LeanLab.HelfgottMajor.ZetaTenCutoff748
import LeanLab.HelfgottMajor.SPLIT_norm_main_part_sub_le

/-! Finite complex power enclosures for the derivative grid. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set

/-- Eight decimal logarithms for the ten Dirichlet terms. -/
noncomputable def principalGridLog : Fin 10 → ℝ := ![0.00000000, 0.69314718, 1.09861229, 1.38629436, 1.60943791, 1.79175947, 1.94591015, 2.07944154, 2.19722458, 2.30258509]

/-- The tabulated logarithms have absolute error at most three ten millionths. -/
theorem principal_grid_logarithms (j : Fin 10) :
    |Real.log ((j.val+1:ℕ):ℝ)-principalGridLog j| ≤ 0.0000003 := by
  have h2 := (zeta_anchor_prime_boxes 0).2.2
  have h3 := (zeta_anchor_prime_boxes 1).2.2
  have h5 := (zeta_anchor_prime_boxes 2).2.2
  have h7 := (zeta_anchor_prime_boxes 3).2.2
  change |Real.log 2-0.69314718| ≤ 0.00000001 at h2
  rw [abs_le] at h2
  change |Real.log 3-1.09861229| ≤ 0.00000001 at h3
  rw [abs_le] at h3
  change |Real.log 5-1.60943791| ≤ 0.00000001 at h5
  rw [abs_le] at h5
  change |Real.log 7-1.94591015| ≤ 0.00000001 at h7
  rw [abs_le] at h7
  have g4 : Real.log 4 = Real.log 2+Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have g6 : Real.log 6 = Real.log 2+Real.log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have g8 : Real.log 8 = Real.log 2+Real.log 4 := by
    rw [show (8:ℝ) = 2*4 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have g9 : Real.log 9 = Real.log 3+Real.log 3 := by
    rw [show (9:ℝ) = 3*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have g10 : Real.log 10 = Real.log 2+Real.log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  fin_cases j <;> norm_num [principalGridLog,abs_le,g10,g9,g8,g6,g4] <;>
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,h7.1,h7.2]

/-- Centers for the ten powers at the five grid points. The two indices
give the real coordinate and the integer base in increasing order. -/
noncomputable def principalGridPower : Fin 5 → Fin 10 → ℂ :=
  ![![⟨1.0000000000,0.0000000000⟩, ⟨0.2532305232,-0.4311314212⟩, ⟨-0.0256818931,-0.3323425210⟩, ⟨-0.1217486043,-0.2183512708⟩, ⟨-0.1493763895,-0.1329913324⟩, ⟨-0.1497867426,-0.0730869995⟩, ⟨-0.1393283734,-0.0315557856⟩, ⟨-0.1249685566,-0.0028035580⟩, ⟨-0.1097919917,0.0170703701⟩, ⟨-0.0951634038,0.0307233902⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.2446045623,-0.4164455023⟩, ⟨-0.0243092171,-0.3145790866⟩, ⟨-0.1135954645,-0.2037289396⟩, ⟨-0.1378267317,-0.1227085535⟩, ⟨-0.1369511910,-0.0668240157⟩, ⟨-0.1264109413,-0.0286301811⟩, ⟨-0.1126279695,-0.0025267079⟩, ⟨-0.0983690639,0.0152943425⟩, ⟨-0.0848144729,0.0273822504⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.2362724330,-0.4022598396⟩, ⟨-0.0230099095,-0.2977650930⟩, ⟨-0.1059883160,-0.1900858220⟩, ⟨-0.1271700839,-0.1132208306⟩, ⟨-0.1252155459,-0.0610977206⟩, ⟨-0.1146911119,-0.0259758156⟩, ⟨-0.1015060097,-0.0022771966⟩, ⟨-0.0881345951,0.0137030956⟩, ⟨-0.0755909787,0.0244044564⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.2282241265,-0.3885573926⟩, ⟨-0.0217800488,-0.2818497937⟩, ⟨-0.0988905957,-0.1773563430⟩, ⟨-0.1173373991,-0.1044666905⟩, ⟨-0.1144855537,-0.0558621241⟩, ⟨-0.1040578531,-0.0235675420⟩, ⟨-0.0914823382,-0.0020523245⟩, ⟨-0.0789649361,0.0122774045⟩, ⟨-0.0673705307,0.0217504948⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.2204499749,-0.3753217018⟩, ⟨-0.0206159230,-0.2667851543⟩, ⟨-0.0922681883,-0.1654793194⟩, ⟨-0.1082649694,-0.0963894132⟩, ⟨-0.1046750378,-0.0510751772⟩, ⟨-0.0944104265,-0.0213825446⟩, ⟨-0.0824484997,-0.0018496583⟩, ⟨-0.0707493026,0.0110000445⟩, ⟨-0.0600440488,0.0193851490⟩]]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 5000 in
/-- The powers in the ten term Dirichlet sum lie within two millionths of
their Gaussian rational centers at each grid point. -/
theorem principal_grid_power_enclosures (k : Fin 5) (j : Fin 10) :
    let s : ℂ := ⟨1+(k.val:ℝ)/20,1.5⟩
    ‖((j.val+1:ℕ):ℂ)^(-s)-principalGridPower k j‖ ≤ 0.000002 := by
  let A : Fin 5 → Fin 10 → ℂ :=
    ![![⟨1.0000000000,0.0000000000⟩, ⟨0.9092704143,-0.1188432961⟩, ⟨0.8532572503,-0.1782911952⟩, ⟨0.8126489573,-0.2161213861⟩, ⟨0.7808122814,-0.2430483217⟩, ⟨0.7546528602,-0.2635188129⟩, ⟨0.7324714461,-0.2797744333⟩, ⟨0.7132330764,-0.2930906628⟩, ⟨0.6962601850,-0.3042565099⟩, ⟨0.6810848433,-0.3137909532⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.9053398206,-0.1183295603⟩, ⟨0.8474185752,-0.1770711829⟩, ⟨0.8056383059,-0.2142569258⟩, ⟨0.7729974712,-0.2406157569⟩, ⟨0.7462490256,-0.2605842603⟩, ⟨0.7236171255,-0.2763924414⟩, ⟨0.7040235116,-0.2893061532⟩, ⟨0.6867640380,-0.3001068190⟩, ⟨0.6713534356,-0.3093074770⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.9014262180,-0.1178180453⟩, ⟨0.8416198530,-0.1758595189⟩, ⟨0.7986881347,-0.2124085500⟩, ⟨0.7652608762,-0.2382075386⟩, ⟨0.7379387764,-0.2576823870⟩, ⟨0.7148698383,-0.2730513319⟩, ⟨0.6949328646,-0.2855705108⟩, ⟨0.6773974070,-0.2960137249⟩, ⟨0.6617610713,-0.3048880612⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.8975295331,-0.1173087415⟩, ⟨0.8358608104,-0.1746561461⟩, ⟨0.7917979220,-0.2105761201⟩, ⟨0.7576017133,-0.2358234230⟩, ⟨0.7297210703,-0.2548128290⟩, ⟨0.7062282909,-0.2697506107⟩, ⟨0.6859595998,-0.2818831046⟩, ⟨0.6681585254,-0.2919764557⟩, ⟨0.6523057636,-0.3005317905⟩],
    ![⟨1.0000000000,0.0000000000⟩, ⟨0.8936496929,-0.1168016394⟩, ⟨0.8301411759,-0.1734610077⟩, ⟨0.7849671506,-0.2087594983⟩, ⟨0.7500192077,-0.2334631691⟩, ⟨0.7215948768,-0.2519752265⟩, ⟨0.6976912049,-0.2664897896⟩, ⟨0.6771022016,-0.2782433117⟩, ⟨0.6590456511,-0.2879942500⟩, ⟨0.6429855543,-0.2962377627⟩]]
  let s : ℂ := ⟨1+(k.val:ℝ)/20,1.5⟩
  let l := principalGridLog j
  have hc : (k.val:ℝ) ≤ 4 := by exact_mod_cast (show k.val ≤ 4 by omega)
  have hs : ‖s‖ ≤ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only [s]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k.val by positivity) (sub_nonneg.mpr hc)]
  have hr : 0 ≤ s.re := by dsimp [s]; positivity
  have hl : 0 ≤ l ∧ l ≤ 2.31 := by fin_cases j <;> norm_num [l,principalGridLog]
  have hz : ‖(-s)*(l:ℂ)/(8:ℕ)‖ ≤ 0.6 := by
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl.1,
      Nat.cast_ofNat,Complex.norm_ofNat]
    calc _ ≤ (2:ℝ)*2.31/8 := by gcongr <;> first | exact hl.1 | exact hl.2 | exact hs
         _ ≤ _ := by norm_num
  have hdata :
      ‖A k j‖ ≤ 1 ∧
      ‖(∑ m ∈ Finset.range 10, ((-s)*(l:ℂ)/8)^m/m.factorial)-A k j‖ ≤ 0.000000001 ∧
      ‖(A k j)^8-principalGridPower k j‖ ≤ 0.000000001 := by
    fin_cases k <;> fin_cases j <;> refine ⟨?_,?_,?_⟩
    all_goals apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    all_goals rw [Complex.sq_norm,Complex.normSq_apply]
    all_goals norm_num [A,s,l,principalGridLog,principalGridPower,Finset.sum_range_succ,Nat.factorial,
      pow_succ,div_re,div_im,mul_re,mul_im,add_re,add_im,sub_re,sub_im,Complex.normSq_apply]
  have h := nat_cpow_taylor_certificate (n := j.val+1) (K := 8) (by omega) (by decide)
    s (A k j) (principalGridPower k j) l 0.0000003 0.000000001 0.000000001
    hl.1 hr (principal_grid_logarithms j) (by linarith) hz hdata.1 hdata.2.1 hdata.2.2
  norm_num only [Nat.cast_ofNat] at h
  change ‖((j.val+1:ℕ):ℂ)^(-s)-principalGridPower k j‖ ≤ 0.000002
  linarith only [h,hs]

set_option maxHeartbeats 2500000 in
/-- Direct enclosures for the finite Dirichlet sum certify the five derivative values. -/
theorem principal_five_derivative_values : type_of% @B1129S3_sub.deriv_main_part_grid_le := by
  intro k hk z hz
  let i : Fin 5 := ⟨k,by omega⟩
  let s : ℂ := ⟨1+(i.val:ℝ)/20,1.5⟩
  have hez : z=s := by rw [hz]; apply Complex.ext <;> norm_num [s,i]
  rw [hez]
  let m := fun j : Fin 10 => j.val+1
  let T := fun j : Fin 10 => ((m j:ℕ):ℂ)^(-s)
  let B := principalGridPower i
  let L := principalGridLog
  let l := fun j : Fin 10 => Real.log (m j)
  let U := fun j : Fin 10 => s-1+(if j=9 then (10:ℂ) else 0)
  let C := fun (j : Fin 10) (r : ℝ) => 1-U j*(r:ℂ)
  have hbase (j : Fin 10) : ‖T j - B j‖ ≤ 0.000002 := principal_grid_power_enclosures i j
  have hlog (j : Fin 10) : |l j - L j| ≤ 0.0000003 := principal_grid_logarithms j
  have hL (j : Fin 10) : 0 ≤ L j ∧ L j ≤ 2.31 := by
    fin_cases j <;> norm_num [L,principalGridLog]
  have hU (j : Fin 10) : ‖U j‖ ≤ 13 := by
    have hs : ‖s-1‖ ≤ 3 := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      have hx : (i.val:ℝ) ≤ 4 := by exact_mod_cast hk
      norm_num [s,sub_re,sub_im, abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)/20)]
      linarith
    dsimp [U]
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> norm_num <;> linarith
  have hT (j : Fin 10) : ‖T j‖ ≤ 1 := by
    have hm : 1 ≤ m j := by dsimp [m]; omega
    have hm0 : (0:ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    dsimp only [T]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hm0]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm)
    rw [neg_re]
    exact neg_nonpos.mpr (by dsimp [s]; positivity)
  have hC (j : Fin 10) : ‖C j (L j)‖ ≤ 32 := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hL j).1]
    calc _ ≤ (1:ℝ)+13*2.31 := by gcongr <;> first | exact hU j | exact (hL j).1 | exact (hL j).2
         _ ≤ _ := by norm_num
  have hd (j : Fin 10) : ‖C j (l j)*T j-C j (L j)*B j‖ ≤ 0.00007 := by
    have heq : C j (l j)*T j-C j (L j)*B j =
        (-U j)*((l j-L j:ℝ):ℂ)*T j+C j (L j)*(T j-B j) := by dsimp [C]; push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ (13:ℝ)*0.0000003*1+32*0.000002 := by gcongr <;> first | exact hU j | exact hlog j | exact hT j | exact hC j | exact hbase j
         _ ≤ _ := by norm_num
  have hsum : ‖(∑ j, C j (l j)*T j) - ∑ j, C j (L j)*B j‖ ≤ 0.0007 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 10, (0.00007:ℝ) := Finset.sum_le_sum (fun j _ => hd j)
         _ = _ := by norm_num
  have hnum (v : Fin 5) :
      let z : ℂ := ⟨1+(v.val:ℝ)/20,1.5⟩
      ‖∑ j : Fin 10, (1-(z-1+(if j=9 then (10:ℂ) else 0))*(principalGridLog j:ℂ))*
        principalGridPower v j‖ ≤ 0.79 := by
    dsimp only
    fin_cases v <;> apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤0.79)).mp
    all_goals rw [Complex.sq_norm,Complex.normSq_apply]
    all_goals norm_num [Fin.sum_univ_succ,principalGridPower,principalGridLog,mul_re,mul_im,
      sub_re,sub_im,add_re,add_im,div_re,div_im,Complex.normSq_apply]
  have he (j : Fin 10) : C j (l j)*T j =
      (1-(s-1)*Complex.log (m j))*T j -
      (if j=9 then 10*T j*Complex.log (m j) else 0) := by
    have hm : (0:ℝ) ≤ m j := Nat.cast_nonneg _
    have hc : (l j:ℂ) = Complex.log (m j) := by
      dsimp [l]
      rw [Complex.ofReal_log hm, Complex.ofReal_natCast]
    dsimp only [C,U]
    rw [hc]
    split_ifs <;> ring
  have hindex (F : ℕ → ℂ) : (∑ j : Fin 10, F (m j)) = ∑ n ∈ Finset.Icc 1 10, F n := by
    norm_num [m,Fin.sum_univ_succ,Finset.sum_Icc_succ_top,add_assoc]
  have hrel : (∑ j, C j (l j)*T j) =
      (∑ n ∈ Finset.Icc (1:ℕ) 10, (1-(s-1)*Complex.log n)/(n:ℂ)^s) -
      (10:ℂ)^(1-s)*Complex.log 10 := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ,ite_true]
    have hidx := hindex (fun n => (1-(s-1)*Complex.log n)/(n:ℂ)^s)
    simp only [div_eq_mul_inv, ← Complex.cpow_neg] at hidx ⊢
    rw [← hidx]
    have h10 : (10:ℂ)^(1-s)=10*(10:ℂ)^(-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10:ℂ)≠0),Complex.cpow_one]
    rw [h10]
    rfl
  rw [← hrel]
  have hc := norm_le_insert' (∑ j, C j (l j)*T j) (∑ j, C j (L j)*B j)
  have hv : ‖∑ j, C j (L j)*B j‖ ≤ 0.79 := hnum i
  linarith only [hc,hsum,hv]

end LeanLab.HelfgottMajor
