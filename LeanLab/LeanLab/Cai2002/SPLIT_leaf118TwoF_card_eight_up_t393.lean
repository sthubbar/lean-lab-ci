import LeanLab.Cai2002.Split118SieveTwoRosser
import LeanLab.RieselVaughan1983.EulerGammaSharp

open Finset Real MeasureTheory

namespace LeanLab.Cai2002

/-!
# Helper lemmas for `leaf118TwoF_card_eight_up_inductive_half` (AGY task393)

AI wrote this Lean code. Binary Goldbach is open.
-/

/-! ### Section 1: Elementary transcendental bounds and the 1D PL rational certificate -/

def logUbExactQ_t393 (n : ℕ) : ℚ :=
  (2 : ℚ) / (2 * n + 1) + 1 / (6 * (2 * n + 1) * n * (n + 1))

def logUbList_t393 : List ℕ :=
  [28770, 22315, 18233, 15416, 13354, 11779, 10537, 9532, 8702, 8005, 7411, 6900, 6454, 6063, 5716, 5407, 5130, 4880]

def logUbQ_t393 (n : ℕ) : ℚ :=
  ((logUbList_t393.getD (n - 3) 0 : ℚ) / 100000)

lemma cert_logUb_t393 : ∀ i : Fin 18, logUbExactQ_t393 (3 + i.1) ≤ logUbQ_t393 (3 + i.1) := by
  intro i; fin_cases i <;> norm_num [logUbExactQ_t393, logUbQ_t393, logUbList_t393]

lemma cert_logUb_lb_t393 : ∀ i : Fin 18, (1 : ℚ) / (3 + i.1 + 1) ≤ logUbQ_t393 (3 + i.1) := by
  intro i; fin_cases i <;> norm_num [logUbQ_t393, logUbList_t393]

def linIntQ_t393 (n : ℕ) (ya yb : ℚ) : ℚ :=
  ((n + 1 : ℚ) * ya - (n : ℚ) * yb) * logUbQ_t393 n + (yb - ya)

def i0UbQ_t393 (m : ℕ) : ℚ :=
  if 6 ≤ m then 0
  else (1 / 2 : ℚ) * (3 * (∑ j ∈ Finset.Ico (3 + m) 9, logUbQ_t393 j) - (2 - (m : ℚ) / 3))

def g1StepQ_t393 : Fin 13 → ℚ := fun k =>
  ∑ j ∈ Finset.Ico k.1 12, linIntQ_t393 (6 + j) (i0UbQ_t393 j) (i0UbQ_t393 (j + 1))

def plI3Q_t393 (g : Fin 13 → ℚ) (k : ℕ) : ℚ :=
  g ⟨12, by decide⟩ / ((6 / 5 : ℚ) * 7) +
    ∑ j ∈ Finset.Ico k 12,
      linIntQ_t393 (9 + j) (if h : j < 13 then g ⟨j, h⟩ else 0)
        (if h : j + 1 < 13 then g ⟨j + 1, h⟩ else 0)

def plI1Q_t393 (g : Fin 13 → ℚ) (m : ℕ) : ℚ :=
  plI3Q_t393 g 0 + ∑ j ∈ Finset.Ico m 6, g ⟨0, by decide⟩ * logUbQ_t393 (3 + j)

def plIMinus2Q_t393 (g : Fin 13 → ℚ) (k : ℕ) : ℚ :=
  if k ≤ 6 then plI1Q_t393 g k else plI3Q_t393 g (k - 6)

def plCeffQ_t393 (g : Fin 13 → ℚ) : ℚ :=
  (Finset.Ico 6 12).sup' ⟨6, by decide⟩ (fun k =>
    max (g ⟨12, by decide⟩) ((if h : k < 13 then g ⟨k, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - k)))

def plNewTailQ_t393 (g : Fin 13 → ℚ) : ℚ :=
  plCeffQ_t393 g * (59 / 5 : ℚ) / ((6 / 5 : ℚ) ^ 2 * 30)

def plStepVecQ_t393 (g : Fin 13 → ℚ) : Fin 13 → ℚ := fun k =>
  plNewTailQ_t393 g +
    ∑ j ∈ Finset.Ico k.1 12,
      linIntQ_t393 (6 + j) (plIMinus2Q_t393 g j) (plIMinus2Q_t393 g (j + 1))

def mkVecQ_t393 (xs : List ℕ) : Fin 13 → ℚ := fun k =>
  ((xs.getD k.1 0 : ℚ) / 100000)

def g1Q_t393 : Fin 13 → ℚ :=
  mkVecQ_t393 [15050, 7048, 3027, 1110, 304, 45, 0, 0, 0, 0, 0, 0, 0]

def g2Q_t393 : Fin 13 → ℚ :=
  mkVecQ_t393 [6869, 4350, 2685, 1576, 852, 403, 159, 52, 15, 4, 1, 1, 0]

def g3Q_t393 : Fin 13 → ℚ :=
  mkVecQ_t393 [3509, 2295, 1479, 924, 549, 305, 156, 77, 37, 19, 11, 8, 6]

def g4Q_t393 : Fin 13 → ℚ :=
  mkVecQ_t393 [1848, 1220, 795, 505, 308, 178, 97, 52, 29, 16, 10, 8, 6]

def vQ_t393 : Fin 13 → ℚ :=
  mkVecQ_t393 [100000, 66270, 43470, 27830, 17160, 10080, 5660, 3140, 1790, 1060, 690, 490, 400]

private lemma plI3Q_succ_t400 (g : Fin 13 → ℚ) (k : ℕ) (hk : k < 12) :
    plI3Q_t393 g k = linIntQ_t393 (9 + k) (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) + plI3Q_t393 g (k + 1) := by
  unfold plI3Q_t393
  rw [Finset.sum_eq_sum_Ico_succ_bot hk]
  simp only [show k < 13 by omega, show k + 1 < 13 by omega, ↓reduceDIte]
  ring

private lemma plI1Q_succ_t400 (g : Fin 13 → ℚ) (m : ℕ) (hm : m < 6) :
    plI1Q_t393 g m = g ⟨0, by decide⟩ * logUbQ_t393 (3 + m) + plI1Q_t393 g (m + 1) := by
  unfold plI1Q_t393
  rw [Finset.sum_eq_sum_Ico_succ_bot hm]
  ring

private lemma plStepVecQ_succ_t400 (g : Fin 13 → ℚ) (k : ℕ) (hk : k < 12) :
    plStepVecQ_t393 g ⟨k, by omega⟩ =
      linIntQ_t393 (6 + k) (plIMinus2Q_t393 g k) (plIMinus2Q_t393 g (k + 1)) +
        plStepVecQ_t393 g ⟨k + 1, by omega⟩ := by
  unfold plStepVecQ_t393
  rw [Finset.sum_eq_sum_Ico_succ_bot hk]
  ring

private lemma g1StepQ_succ_t400 (k : ℕ) (hk : k < 12) :
    g1StepQ_t393 ⟨k, by omega⟩ =
      linIntQ_t393 (6 + k) (i0UbQ_t393 k) (i0UbQ_t393 (k + 1)) + g1StepQ_t393 ⟨k + 1, by omega⟩ := by
  unfold g1StepQ_t393
  rw [Finset.sum_eq_sum_Ico_succ_bot hk]

private lemma plI3Q_eval_t400 (g : Fin 13 → ℚ) (u : Fin 13 → ℚ)
    (h12 : plI3Q_t393 g 12 = u ⟨12, by decide⟩)
    (hstep : ∀ k : Fin 12, linIntQ_t393 (9 + k.1) (g ⟨k.1, by omega⟩) (g ⟨k.1 + 1, by omega⟩) +
      u ⟨k.1 + 1, by omega⟩ = u ⟨k.1, by omega⟩) :
    ∀ k : Fin 13, plI3Q_t393 g k.1 = u k := by
  intro ⟨k, hk⟩
  obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
  induction m generalizing k with
  | zero => have hk12 : k = 12 := by omega; subst hk12; exact h12
  | succ m ih =>
    have hk12 : k < 12 := by omega
    rw [plI3Q_succ_t400 g k hk12, ih (k + 1) (by omega) (by omega)]
    exact hstep ⟨k, hk12⟩

private lemma plI1Q_eval_t400 (g : Fin 13 → ℚ) (u : Fin 7 → ℚ)
    (h6 : plI3Q_t393 g 0 = u ⟨6, by decide⟩)
    (hstep : ∀ m : Fin 6, g ⟨0, by decide⟩ * logUbQ_t393 (3 + m.1) +
      u ⟨m.1 + 1, by omega⟩ = u ⟨m.1, by omega⟩) :
    ∀ m : Fin 7, plI1Q_t393 g m.1 = u m := by
  intro ⟨m, hm⟩
  obtain ⟨r, hr⟩ : ∃ r, m + r = 6 := ⟨6 - m, by omega⟩
  induction r generalizing m with
  | zero => have hm6 : m = 6 := by omega; subst hm6; simpa [plI1Q_t393] using h6
  | succ r ih =>
    have hm6 : m < 6 := by omega
    rw [plI1Q_succ_t400 g m hm6, ih (m + 1) (by omega) (by omega)]
    exact hstep ⟨m, hm6⟩

private lemma plStepVecQ_le_of_eval_t400 (g w : Fin 13 → ℚ) (im2 : Fin 13 → ℚ) (sv : Fin 13 → ℚ)
    (him2 : ∀ k : Fin 13, plIMinus2Q_t393 g k.1 = im2 k)
    (h12 : plNewTailQ_t393 g = sv ⟨12, by decide⟩)
    (hstep : ∀ k : Fin 12, linIntQ_t393 (6 + k.1) (im2 ⟨k.1, by omega⟩) (im2 ⟨k.1 + 1, by omega⟩) +
      sv ⟨k.1 + 1, by omega⟩ = sv ⟨k.1, by omega⟩)
    (hle : ∀ k : Fin 13, sv k ≤ w k) :
    ∀ k : Fin 13, plStepVecQ_t393 g k ≤ w k := by
  have heq : ∀ k : Fin 13, plStepVecQ_t393 g k = sv k := by
    intro ⟨k, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
    induction m generalizing k with
    | zero => have hk12 : k = 12 := by omega; subst hk12; simpa [plStepVecQ_t393] using h12
    | succ m ih =>
      have hk12 : k < 12 := by omega
      rw [plStepVecQ_succ_t400 g k hk12, ih (k + 1) (by omega) (by omega),
        him2 ⟨k, by omega⟩, him2 ⟨k + 1, by omega⟩]
      exact hstep ⟨k, hk12⟩
  intro k; rw [heq k]; exact hle k

private lemma plIMinus2Q_of_eval_t400 (g : Fin 13 → ℚ) (u3 : Fin 13 → ℚ) (u1 : Fin 7 → ℚ)
    (h3 : ∀ k : Fin 13, plI3Q_t393 g k.1 = u3 k)
    (h1 : ∀ m : Fin 7, plI1Q_t393 g m.1 = u1 m) :
    ∀ k : Fin 13, plIMinus2Q_t393 g k.1 =
      if h : k.1 ≤ 6 then u1 ⟨k.1, by omega⟩ else u3 ⟨k.1 - 6, by omega⟩ := by
  intro ⟨k, hk⟩
  unfold plIMinus2Q_t393
  split_ifs with h6
  · exact h1 ⟨k, by omega⟩
  · exact h3 ⟨k - 6, by omega⟩

private lemma g1StepQ_le_of_eval_t400 (i0v : Fin 13 → ℚ) (sv : Fin 13 → ℚ)
    (hi0 : ∀ j : Fin 13, i0UbQ_t393 j.1 = i0v j)
    (h12 : (0 : ℚ) = sv ⟨12, by decide⟩)
    (hstep : ∀ k : Fin 12, linIntQ_t393 (6 + k.1) (i0v ⟨k.1, by omega⟩) (i0v ⟨k.1 + 1, by omega⟩) +
      sv ⟨k.1 + 1, by omega⟩ = sv ⟨k.1, by omega⟩)
    (hle : ∀ k : Fin 13, sv k ≤ g1Q_t393 k) :
    ∀ k : Fin 13, g1StepQ_t393 k ≤ g1Q_t393 k := by
  have heq : ∀ k : Fin 13, g1StepQ_t393 k = sv k := by
    intro ⟨k, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
    induction m generalizing k with
    | zero => have hk12 : k = 12 := by omega; subst hk12; simpa [g1StepQ_t393] using h12
    | succ m ih =>
      have hk12 : k < 12 := by omega
      rw [g1StepQ_succ_t400 k hk12, ih (k + 1) (by omega) (by omega),
        hi0 ⟨k, by omega⟩, hi0 ⟨k + 1, by omega⟩]
      exact hstep ⟨k, hk12⟩
  intro k; rw [heq k]; exact hle k

private lemma plCeffQ_eq_t400 (g : Fin 13 → ℚ) :
    plCeffQ_t393 g =
      max (max (g ⟨12, by decide⟩) (g ⟨6, by decide⟩ * (671 / 1000 : ℚ) ^ 5))
      (max (max (g ⟨12, by decide⟩) (g ⟨7, by decide⟩ * (671 / 1000 : ℚ) ^ 4))
      (max (max (g ⟨12, by decide⟩) (g ⟨8, by decide⟩ * (671 / 1000 : ℚ) ^ 3))
      (max (max (g ⟨12, by decide⟩) (g ⟨9, by decide⟩ * (671 / 1000 : ℚ) ^ 2))
      (max (max (g ⟨12, by decide⟩) (g ⟨10, by decide⟩ * (671 / 1000 : ℚ) ^ 1))
           (max (g ⟨12, by decide⟩) (g ⟨11, by decide⟩ * (671 / 1000 : ℚ) ^ 0)))))) := by
  unfold plCeffQ_t393
  have hIco : Finset.Ico 6 12 = {6, 7, 8, 9, 10, 11} := by decide
  simp only [hIco, Finset.sup'_insert, Finset.sup'_singleton, sup_eq_max,
    show (6 : ℕ) < 13 by decide, show (7 : ℕ) < 13 by decide, show (8 : ℕ) < 13 by decide,
    show (9 : ℕ) < 13 by decide, show (10 : ℕ) < 13 by decide, show (11 : ℕ) < 13 by decide,
    ↓reduceDIte]

private def vec13_t400 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℚ) : Fin 13 → ℚ :=
  fun k => match k.1 with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6
    | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | _ => a12

private def vec7_t400 (a0 a1 a2 a3 a4 a5 a6 : ℚ) : Fin 7 → ℚ :=
  fun k => match k.1 with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

lemma cert_g1_t393 : ∀ k : Fin 13, g1StepQ_t393 k ≤ g1Q_t393 k := by
  let i0v := vec13_t400 (129601/200000) (229873/600000) (64519/300000) (21647/200000)
    (26197/600000) (6011/600000) 0 0 0 0 0 0 0
  let sv := vec13_t400 (3009802221/20000000000) (845646067/12000000000) (1816152163/60000000000)
    (221975019/20000000000) (45457997/15000000000) (3324083/7500000000) 0 0 0 0 0 0 0
  refine g1StepQ_le_of_eval_t400 i0v sv ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;>
      norm_num [i0v, vec13_t400, i0UbQ_t393, logUbQ_t393, logUbList_t393, Finset.sum_Ico_succ_top]
  · norm_num [sv, vec13_t400]
  · intro k; fin_cases k <;>
      (dsimp only [i0v, sv, vec13_t400]; norm_num [linIntQ_t393, logUbQ_t393, logUbList_t393])
  · intro k; fin_cases k <;> (dsimp only [sv, vec13_t400]; norm_num [g1Q_t393, mkVecQ_t393])

lemma cert_g2_t393 : ∀ k : Fin 13, plStepVecQ_t393 g1Q_t393 k ≤ g2Q_t393 k := by
  let u3 := vec13_t400 (190911991/10000000000) (2947059/400000000) (25313219/10000000000)
    (7173191/10000000000) (1463281/10000000000) (63/4000000) 0 0 0 0 0 0 0
  let u1 := vec7_t400 (1844410341/10000000000) (1411421841/10000000000) (1075581091/10000000000)
    (801174441/10000000000) (569163641/10000000000) (368185941/10000000000) (190911991/10000000000)
  let sv := vec13_t400 (68683974289083/1000000000000000) (43499690176227/1000000000000000)
    (26841916283013/1000000000000000) (3938856042331/250000000000000) (8512248888107/1000000000000000)
    (805511339619/200000000000000) (1581980597613/1000000000000000) (257819021349/500000000000000)
    (29297222733/200000000000000) (6700199553/200000000000000) (5419835951/1000000000000000)
    (22743/50000000000) 0
  have hu3 : ∀ k : Fin 13, plI3Q_t393 g1Q_t393 k.1 = u3 k :=
    plI3Q_eval_t400 g1Q_t393 u3
      (by dsimp only [u3, vec13_t400]; norm_num [plI3Q_t393, g1Q_t393, mkVecQ_t393])
      (fun k => by fin_cases k <;> (dsimp only [u3, vec13_t400]; norm_num [g1Q_t393, mkVecQ_t393, linIntQ_t393, logUbQ_t393, logUbList_t393]))
  have hu1 : ∀ m : Fin 7, plI1Q_t393 g1Q_t393 m.1 = u1 m :=
    plI1Q_eval_t400 g1Q_t393 u1
      (by rw [hu3 ⟨0, by decide⟩]; dsimp only [u3, u1, vec13_t400, vec7_t400]; norm_num)
      (fun m => by fin_cases m <;> (dsimp only [u1, vec7_t400]; norm_num [g1Q_t393, mkVecQ_t393, logUbQ_t393, logUbList_t393]))
  refine plStepVecQ_le_of_eval_t400 g1Q_t393 g2Q_t393 _ sv
    (plIMinus2Q_of_eval_t400 g1Q_t393 u3 u1 hu3 hu1) ?_ ?_ ?_
  · rw [plNewTailQ_t393, plCeffQ_eq_t400]; dsimp only [sv, vec13_t400]; norm_num [g1Q_t393, mkVecQ_t393]
  · intro k; fin_cases k <;>
      (dsimp only [u3, u1, sv, vec13_t400, vec7_t400]; norm_num [linIntQ_t393, logUbQ_t393, logUbList_t393])
  · intro k; fin_cases k <;> (dsimp only [sv, vec13_t400]; norm_num [g2Q_t393, mkVecQ_t393])

lemma cert_g3_t393 : ∀ k : Fin 13, plStepVecQ_t393 g2Q_t393 k ≤ g3Q_t393 k := by
  let u3 := vec13_t400 (129007423/10000000000) (69644443/10000000000) (35972443/10000000000)
    (27763/16000000) (1517711/2000000000) (364547/1250000000) (241319/2500000000) (14021/500000000)
    (9481/1250000000) (663/312500000) (761/1000000000) (31/125000000) 0
  let u1 := vec7_t400 (441841923/5000000000) (171515679/2500000000) (532780981/10000000000)
    (50942313/1250000000) (150823/5000000) (104958687/5000000000) (129007423/10000000000)
  let sv := vec13_t400 (252637885314950641577/7200000000000000000000)
    (165230452599955441577/7200000000000000000000) (106464210756638641577/7200000000000000000000)
    (66480965068025041577/7200000000000000000000) (39501941198969041577/7200000000000000000000)
    (21890743342265041577/7200000000000000000000) (11230652171441041577/7200000000000000000000)
    (5479189356053041577/7200000000000000000000) (2649614821927441577/7200000000000000000000)
    (1318335358327441577/7200000000000000000000) (736258483087441577/7200000000000000000000)
    (505640687429041577/7200000000000000000000) (425344167633841577/7200000000000000000000)
  have hu3 : ∀ k : Fin 13, plI3Q_t393 g2Q_t393 k.1 = u3 k :=
    plI3Q_eval_t400 g2Q_t393 u3
      (by dsimp only [u3, vec13_t400]; norm_num [plI3Q_t393, g2Q_t393, mkVecQ_t393])
      (fun k => by fin_cases k <;> (dsimp only [u3, vec13_t400]; norm_num [g2Q_t393, mkVecQ_t393, linIntQ_t393, logUbQ_t393, logUbList_t393]))
  have hu1 : ∀ m : Fin 7, plI1Q_t393 g2Q_t393 m.1 = u1 m :=
    plI1Q_eval_t400 g2Q_t393 u1
      (by rw [hu3 ⟨0, by decide⟩]; dsimp only [u3, u1, vec13_t400, vec7_t400]; norm_num)
      (fun m => by fin_cases m <;> (dsimp only [u1, vec7_t400]; norm_num [g2Q_t393, mkVecQ_t393, logUbQ_t393, logUbList_t393]))
  refine plStepVecQ_le_of_eval_t400 g2Q_t393 g3Q_t393 _ sv
    (plIMinus2Q_of_eval_t400 g2Q_t393 u3 u1 hu3 hu1) ?_ ?_ ?_
  · rw [plNewTailQ_t393, plCeffQ_eq_t400]; dsimp only [sv, vec13_t400]; norm_num [g2Q_t393, mkVecQ_t393]
  · intro k; fin_cases k <;>
      (dsimp only [u3, u1, sv, vec13_t400, vec7_t400]; norm_num [linIntQ_t393, logUbQ_t393, logUbList_t393])
  · intro k; fin_cases k <;> (dsimp only [sv, vec13_t400]; norm_num [g3Q_t393, mkVecQ_t393])

lemma cert_g4_t393 : ∀ k : Fin 13, plStepVecQ_t393 g3Q_t393 k ≤ g4Q_t393 k := by
  let u3 := vec13_t400 (62515597/8750000000) (285213611/70000000000) (158814191/70000000000)
    (17068483/14000000000) (1756343/2800000000) (10837129/35000000000) (5244479/35000000000)
    (260263/3500000000) (2775063/70000000000) (1650947/70000000000) (27039/1750000000)
    (4623/437500000) (1/140000)
  let u1 := vec7_t400 (3198787897/70000000000) (2492110387/70000000000) (971993521/35000000000)
    (1496129863/70000000000) (223493331/14000000000) (789452353/70000000000) (62515597/8750000000)
  let sv := vec13_t400 (232842125091143452519/12600000000000000000000)
    (153624833957941852519/12600000000000000000000) (100156226984507452519/12600000000000000000000)
    (63589257297864652519/12600000000000000000000) (38734555670613652519/12600000000000000000000)
    (22324702270833652519/12600000000000000000000) (12186974468313652519/12600000000000000000000)
    (6504826553109652519/12600000000000000000000) (3532170847183852519/12600000000000000000000)
    (2009345864083852519/12600000000000000000000) (1255819069825852519/12600000000000000000000)
    (896372365056052519/12600000000000000000000) (104329701495093217/1800000000000000000000)
  have hu3 : ∀ k : Fin 13, plI3Q_t393 g3Q_t393 k.1 = u3 k :=
    plI3Q_eval_t400 g3Q_t393 u3
      (by dsimp only [u3, vec13_t400]; norm_num [plI3Q_t393, g3Q_t393, mkVecQ_t393])
      (fun k => by fin_cases k <;> (dsimp only [u3, vec13_t400]; norm_num [g3Q_t393, mkVecQ_t393, linIntQ_t393, logUbQ_t393, logUbList_t393]))
  have hu1 : ∀ m : Fin 7, plI1Q_t393 g3Q_t393 m.1 = u1 m :=
    plI1Q_eval_t400 g3Q_t393 u1
      (by rw [hu3 ⟨0, by decide⟩]; dsimp only [u3, u1, vec13_t400, vec7_t400]; norm_num)
      (fun m => by fin_cases m <;> (dsimp only [u1, vec7_t400]; norm_num [g3Q_t393, mkVecQ_t393, logUbQ_t393, logUbList_t393]))
  refine plStepVecQ_le_of_eval_t400 g3Q_t393 g4Q_t393 _ sv
    (plIMinus2Q_of_eval_t400 g3Q_t393 u3 u1 hu3 hu1) ?_ ?_ ?_
  · rw [plNewTailQ_t393, plCeffQ_eq_t400]; dsimp only [sv, vec13_t400]; norm_num [g3Q_t393, mkVecQ_t393]
  · intro k; fin_cases k <;>
      (dsimp only [u3, u1, sv, vec13_t400, vec7_t400]; norm_num [linIntQ_t393, logUbQ_t393, logUbList_t393])
  · intro k; fin_cases k <;> (dsimp only [sv, vec13_t400]; norm_num [g4Q_t393, mkVecQ_t393])

lemma cert_g4_le_v_t393 : ∀ k : Fin 13, g4Q_t393 k ≤ (185 / 10000 : ℚ) * vQ_t393 k := by
  intro k; fin_cases k <;> norm_num [g4Q_t393, vQ_t393, mkVecQ_t393]

lemma cert_v_step_t393 : ∀ k : Fin 13, plStepVecQ_t393 vQ_t393 k ≤ (54 / 100 : ℚ) * vQ_t393 k := by
  let u3 := vec13_t400 (444922969/2100000000) (2602453801/21000000000) (1499992357/21000000000)
    (169223903/4200000000) (2916043/131250000) (6346909/525000000) (3484399/525000000)
    (19886299/5250000000) (24024047/10500000000) (15448487/10500000000) (2093869/2100000000)
    (182099/262500000) (1/2100)
  let u1 := vec7_t400 (2752129969/2100000000) (2147959969/2100000000) (1679344969/2100000000)
    (1296451969/2100000000) (972715969/2100000000) (692281969/2100000000) (444922969/2100000000)
  let sv := vec13_t400 (4045587995471208312529/7560000000000000000000)
    (2681434814275464312529/7560000000000000000000) (1758843000018528312529/7560000000000000000000)
    (1126233807647892312529/7560000000000000000000) (694666870175184312529/7560000000000000000000)
    (408124960300896312529/7560000000000000000000) (229347668180328312529/7560000000000000000000)
    (127324436183484312529/7560000000000000000000) (72406135156873512529/7560000000000000000000)
    (43149728595073512529/7560000000000000000000) (27849431796097512529/7560000000000000000000)
    (19956701948737512529/7560000000000000000000) (2271177347931644647/1080000000000000000000)
  have hu3 : ∀ k : Fin 13, plI3Q_t393 vQ_t393 k.1 = u3 k :=
    plI3Q_eval_t400 vQ_t393 u3
      (by dsimp only [u3, vec13_t400]; norm_num [plI3Q_t393, vQ_t393, mkVecQ_t393])
      (fun k => by fin_cases k <;> (dsimp only [u3, vec13_t400]; norm_num [vQ_t393, mkVecQ_t393, linIntQ_t393, logUbQ_t393, logUbList_t393]))
  have hu1 : ∀ m : Fin 7, plI1Q_t393 vQ_t393 m.1 = u1 m :=
    plI1Q_eval_t400 vQ_t393 u1
      (by rw [hu3 ⟨0, by decide⟩]; dsimp only [u3, u1, vec13_t400, vec7_t400]; norm_num)
      (fun m => by fin_cases m <;> (dsimp only [u1, vec7_t400]; norm_num [vQ_t393, mkVecQ_t393, logUbQ_t393, logUbList_t393]))
  refine plStepVecQ_le_of_eval_t400 vQ_t393 (fun k => (54 / 100 : ℚ) * vQ_t393 k) _ sv
    (plIMinus2Q_of_eval_t400 vQ_t393 u3 u1 hu3 hu1) ?_ ?_ ?_
  · rw [plNewTailQ_t393, plCeffQ_eq_t400]; dsimp only [sv, vec13_t400]; norm_num [vQ_t393, mkVecQ_t393]
  · intro k; fin_cases k <;>
      (dsimp only [u3, u1, sv, vec13_t400, vec7_t400]; norm_num [linIntQ_t393, logUbQ_t393, logUbList_t393])
  · intro k; fin_cases k <;> (dsimp only [sv, vec13_t400]; norm_num [vQ_t393, mkVecQ_t393])

lemma mkVecQ_anti_of_list_t400 (xs : List ℕ)
    (h : ∀ i j : Fin 13, i ≤ j → xs.getD j.1 0 ≤ xs.getD i.1 0) :
    Antitone (mkVecQ_t393 xs) ∧ ∀ k, 0 ≤ mkVecQ_t393 xs k := by
  refine ⟨fun i j hij => ?_, fun k => by unfold mkVecQ_t393; positivity⟩
  unfold mkVecQ_t393
  have hle : (xs.getD j.1 0 : ℚ) ≤ (xs.getD i.1 0 : ℚ) := by exact_mod_cast h i j hij
  linarith

lemma cert_g1_anti_t393 : Antitone g1Q_t393 ∧ ∀ k, 0 ≤ g1Q_t393 k :=
  mkVecQ_anti_of_list_t400 _ (by decide)
lemma cert_g2_anti_t393 : Antitone g2Q_t393 ∧ ∀ k, 0 ≤ g2Q_t393 k :=
  mkVecQ_anti_of_list_t400 _ (by decide)
lemma cert_g3_anti_t393 : Antitone g3Q_t393 ∧ ∀ k, 0 ≤ g3Q_t393 k :=
  mkVecQ_anti_of_list_t400 _ (by decide)
lemma cert_g4_anti_t393 : Antitone g4Q_t393 ∧ ∀ k, 0 ≤ g4Q_t393 k :=
  mkVecQ_anti_of_list_t400 _ (by decide)
lemma cert_v_anti_t393 : Antitone vQ_t393 ∧ ∀ k, 0 ≤ vQ_t393 k :=
  mkVecQ_anti_of_list_t400 _ (by decide)
lemma cert_exp_le_v_t393 :
    (∀ k : Fin 12, (671 / 1000 : ℚ) ^ (9 + k.1) ≤ vQ_t393 ⟨k.1 + 1, by omega⟩) ∧
    ((671 / 1000 : ℚ) ^ 21 ≤ vQ_t393 ⟨12, by decide⟩) := by
  constructor
  · intro k; fin_cases k <;> norm_num [vQ_t393, mkVecQ_t393]
  · norm_num [vQ_t393, mkVecQ_t393]

lemma cert_i0_coef_nn_t393 : ∀ j : Fin 12,
    (0 : ℚ) ≤ ((6 + j.1 + 1 : ℕ) : ℚ) * i0UbQ_t393 j.1 - ((6 + j.1 : ℕ) : ℚ) * i0UbQ_t393 (j.1 + 1) := by
  intro j; fin_cases j <;> norm_num [i0UbQ_t393, logUbQ_t393, logUbList_t393, Finset.sum_Ico_succ_top]

noncomputable section

lemma exp_gamma_rhs_lb_t393 :
    (42 / 1000 : ℝ) ≤
      (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 := by
  have hγ : (57721 / 100000 : ℝ) < Real.eulerMascheroniConstant :=
    LeanLab.RieselVaughan1983.gamma_gt_sharp
  have hexp : Real.exp (57721 / 100000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.exp_le_exp.mpr hγ.le
  have hsum := Real.sum_le_exp_of_nonneg (x := (57721 / 100000 : ℝ)) (by norm_num) 7
  have hbound : (1781 / 1000 : ℝ) ≤
      ∑ i ∈ Finset.range 7, ((57721 / 100000 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  linarith

lemma log_step_ub_t393 (n : ℕ) (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ (logUbQ_t393 n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heq : ((n : ℝ) + 1) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
    field_simp [hn0.ne']
  rw [heq]
  have h := LeanLab.RieselVaughan1983.log_one_add_inv_le n (by omega)
  have h1 : Real.log (1 + (n : ℝ)⁻¹) ≤ (logUbExactQ_t393 n : ℝ) := by
    simpa [logUbExactQ_t393] using h
  have h2 : logUbExactQ_t393 n ≤ logUbQ_t393 n := by
    have hi := cert_logUb_t393 ⟨n - 3, by omega⟩
    have hadd : 3 + (n - 3) = n := by omega
    simpa [hadd] using hi
  exact h1.trans (by exact_mod_cast h2)

lemma exp_two_fifths_ub_t393 :
    Real.exp (2 / 5 : ℝ) ≤ ((20 / 19 : ℚ) ^ 8 : ℝ) := by
  have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 20 : ℝ))
    linarith
  have h2 : Real.exp (1 / 20 : ℝ) ≤ (20 / 19 : ℝ) := by
    rw [← inv_inv (Real.exp (1 / 20 : ℝ)), ← Real.exp_neg]
    have hpos : (0 : ℝ) < 19 / 20 := by norm_num
    calc (Real.exp (-(1 / 20 : ℝ)))⁻¹ ≤ (19 / 20 : ℝ)⁻¹ := inv_anti₀ hpos h1
      _ = 20 / 19 := by norm_num
  have hpow : Real.exp (1 / 20 : ℝ) ^ 8 ≤ (20 / 19 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 8
  have heq : Real.exp (1 / 20 : ℝ) ^ 8 = Real.exp (2 / 5 : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [heq] at hpow
  simpa using hpow

lemma exp_twelve_fifths_ub_t393 :
    Real.exp (2 / 5 : ℝ) ^ 6 ≤ ((59 / 5 : ℚ) : ℝ) := by
  have h1 : Real.exp (2 / 5 : ℝ) ^ 6 ≤ (((20 / 19 : ℚ) ^ 8) ^ 6 : ℝ) := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le exp_two_fifths_ub_t393 6
    simpa using h
  refine h1.trans ?_
  norm_num

lemma exp_neg_two_fifths_ub_t393 :
    Real.exp (-(2 / 5 : ℝ)) ≤ ((671 / 1000 : ℚ) : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) 4
  have hlb : (559 / 375 : ℝ) ≤
      ∑ i ∈ Finset.range 4, ((2 / 5 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hge : (559 / 375 : ℝ) ≤ Real.exp (2 / 5 : ℝ) := hlb.trans hsum
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 559 / 375 := by norm_num
  calc (Real.exp (2 / 5 : ℝ))⁻¹ ≤ (559 / 375 : ℝ)⁻¹ := inv_anti₀ hpos hge
    _ ≤ ((671 / 1000 : ℚ) : ℝ) := by norm_num

/-! ### Section 2: Continuous PL function, 1D integral operators, and contraction -/

def plFun_t393 (g : Fin 13 → ℚ) (u : ℝ) : ℝ :=
  if u ≤ 3 then (g ⟨0, by decide⟩ : ℝ)
  else if u < 7 then
    let k := Nat.floor (3 * (u - 3))
    if hk : k < 12 then
      let s : ℝ := 3 * (u - 3) - (k : ℝ)
      (1 - s) * (g ⟨k, by omega⟩ : ℝ) + s * (g ⟨k + 1, by omega⟩ : ℝ)
    else (g ⟨12, by decide⟩ : ℝ)
  else (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7))

lemma plFun_of_le_three_t393 (g : Fin 13 → ℚ) {u : ℝ} (hu : u ≤ 3) :
    plFun_t393 g u = (g ⟨0, by decide⟩ : ℝ) := by
  simp [plFun_t393, hu]

lemma plFun_of_ge_seven_t393 (g : Fin 13 → ℚ) {u : ℝ} (hu : 7 ≤ u) :
    plFun_t393 g u = (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
  have h1 : ¬ u ≤ 3 := by linarith
  have h2 : ¬ u < 7 := by linarith
  simp [plFun_t393, h1, h2]

lemma plFun_on_bin_t393 (g : Fin 13 → ℚ) (k : ℕ) (hk : k < 12) {u : ℝ}
    (hlo : 3 + (k : ℝ) / 3 ≤ u) (hhi : u ≤ 3 + ((k : ℝ) + 1) / 3) :
    plFun_t393 g u =
      (1 - (3 * (u - 3) - (k : ℝ))) * (g ⟨k, by omega⟩ : ℝ) +
        (3 * (u - 3) - (k : ℝ)) * (g ⟨k + 1, by omega⟩ : ℝ) := by
  by_cases h3 : u ≤ 3
  · have hk0 : k = 0 := by
      have : (k : ℝ) / 3 ≤ 0 := by linarith
      have : (k : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hk0
    have hu3 : u = 3 := by linarith
    subst hu3
    simp [plFun_t393]
  · by_cases hhi_eq : u = 3 + ((k : ℝ) + 1) / 3
    · subst hhi_eq
      have h1 : 3 * (3 + ((k : ℝ) + 1) / 3 - 3) - (k : ℝ) = 1 := by ring
      rw [h1]
      simp only [sub_self, zero_mul, zero_add, one_mul]
      by_cases hk11 : k + 1 < 12
      · have hlt7 : 3 + ((k : ℝ) + 1) / 3 < 7 := by
          have : (k : ℝ) + 1 ≤ 11 := by exact_mod_cast (by omega : k + 1 ≤ 11)
          linarith
        have hfl : Nat.floor (3 * (3 + ((k : ℝ) + 1) / 3 - 3)) = k + 1 := by
          have heq : 3 * (3 + ((k : ℝ) + 1) / 3 - 3) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [heq, Nat.floor_natCast]
        simp only [plFun_t393, h3, ↓reduceIte, hlt7, hfl, hk11, ↓reduceDIte]
        have hs0 : 3 * (3 + ((k : ℝ) + 1) / 3 - 3) - ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        rw [hs0]; ring
      · have hk11' : k = 11 := by omega
        subst hk11'
        have h7' : 3 + (((11 : ℕ) : ℝ) + 1) / 3 = 7 := by norm_num
        rw [h7', plFun_of_ge_seven_t393 g le_rfl]
        simp
    · have hlt : u < 3 + ((k : ℝ) + 1) / 3 := lt_of_le_of_ne hhi hhi_eq
      have hlt7 : u < 7 := by
        have : (k : ℝ) + 1 ≤ 12 := by exact_mod_cast (by omega : k + 1 ≤ 12)
        linarith
      have hfl : Nat.floor (3 * (u - 3)) = k := by
        rw [Nat.floor_eq_iff (by linarith)]
        exact ⟨by linarith, by linarith⟩
      simp only [plFun_t393, h3, ↓reduceIte, hlt7, hfl, hk, ↓reduceDIte]

lemma plFun_nonneg_t393 (g : Fin 13 → ℚ) (hg : ∀ k, 0 ≤ g k) (u : ℝ) :
    0 ≤ plFun_t393 g u := by
  unfold plFun_t393
  by_cases h1 : u ≤ 3
  · rw [if_pos h1]; exact_mod_cast hg ⟨0, by decide⟩
  · rw [if_neg h1]
    by_cases h2 : u < 7
    · rw [if_pos h2]
      dsimp only
      by_cases h3 : Nat.floor (3 * (u - 3)) < 12
      · rw [dif_pos h3]
        have hnn : 0 ≤ 3 * (u - 3) := by linarith
        have hs0 : 0 ≤ 3 * (u - 3) - (Nat.floor (3 * (u - 3)) : ℝ) := by
          linarith [Nat.floor_le hnn]
        have hs1 : 3 * (u - 3) - (Nat.floor (3 * (u - 3)) : ℝ) ≤ 1 := by
          linarith [Nat.lt_floor_add_one (3 * (u - 3))]
        have hgk : (0 : ℝ) ≤ (g ⟨Nat.floor (3 * (u - 3)), by omega⟩ : ℝ) := by exact_mod_cast hg _
        have hgk1 : (0 : ℝ) ≤ (g ⟨Nat.floor (3 * (u - 3)) + 1, by omega⟩ : ℝ) := by exact_mod_cast hg _
        nlinarith
      · rw [dif_neg h3]; exact_mod_cast hg ⟨12, by decide⟩
    · rw [if_neg h2]
      exact mul_nonneg (by exact_mod_cast hg ⟨12, by decide⟩) (Real.exp_pos _).le

lemma plFun_at_grid_t393 (g : Fin 13 → ℚ) (k : Fin 13) :
    plFun_t393 g (3 + (k.1 : ℝ) / 3) = (g k : ℝ) := by
  by_cases hk : k.1 < 12
  · have h := plFun_on_bin_t393 g k.1 hk le_rfl (by linarith)
    rw [h]
    have hs : 3 * (3 + (k.1 : ℝ) / 3 - 3) - (k.1 : ℝ) = 0 := by ring
    rw [hs]; simp
  · have hklt := k.isLt
    have hk12 : k = ⟨12, by decide⟩ := Fin.ext (by omega)
    subst hk12
    have h7 : (3 : ℝ) + ((⟨12, by decide⟩ : Fin 13).1 : ℝ) / 3 = 7 := by norm_num
    rw [h7, plFun_of_ge_seven_t393 g le_rfl]
    simp

lemma plFun_antitone_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k) :
    Antitone (plFun_t393 g) := by
  have hbin_le : ∀ (k : ℕ) (hk : k < 12) (u : ℝ),
      3 + (k : ℝ) / 3 ≤ u → u ≤ 3 + ((k : ℝ) + 1) / 3 →
      (g ⟨k + 1, by omega⟩ : ℝ) ≤ plFun_t393 g u ∧ plFun_t393 g u ≤ (g ⟨k, by omega⟩ : ℝ) := by
    intro k hk u hlo hhi
    rw [plFun_on_bin_t393 g k hk hlo hhi]
    have hle : (g ⟨k + 1, by omega⟩ : ℝ) ≤ (g ⟨k, by omega⟩ : ℝ) := by
      exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega : k ≤ k + 1))
    have hs0 : 0 ≤ 3 * (u - 3) - (k : ℝ) := by linarith
    have hs1 : 3 * (u - 3) - (k : ℝ) ≤ 1 := by linarith
    constructor <;> nlinarith
  have hle_grid : ∀ u : ℝ, 3 ≤ u → u ≤ 7 →
      ∀ k : Fin 13, 3 + (k.1 : ℝ) / 3 ≤ u → plFun_t393 g u ≤ (g k : ℝ) := by
    intro u hu3 hu7 k hku
    by_cases hu7' : u = 7
    · subst hu7'
      rw [plFun_of_ge_seven_t393 g le_rfl]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      have hklt := k.isLt
      exact_mod_cast hanti (Fin.le_def.mpr (by omega : k.1 ≤ 12))
    · have hlt7 : u < 7 := lt_of_le_of_ne hu7 hu7'
      set j := Nat.floor (3 * (u - 3))
      have hj12 : j < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      have hjlo : 3 + (j : ℝ) / 3 ≤ u := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
      have hjhi : u ≤ 3 + ((j : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (u - 3))]
      have hkj : k.1 ≤ j := Nat.le_floor (by linarith)
      calc plFun_t393 g u ≤ (g ⟨j, by omega⟩ : ℝ) := (hbin_le j hj12 u hjlo hjhi).2
        _ ≤ (g k : ℝ) := by exact_mod_cast hanti (Fin.le_def.mpr (by dsimp; exact hkj))
  intro u v huv
  by_cases hu3 : u ≤ 3
  · rw [plFun_of_le_three_t393 g hu3]
    by_cases hv3 : v ≤ 3
    · rw [plFun_of_le_three_t393 g hv3]
    · by_cases hv7 : v ≤ 7
      · exact hle_grid v (by linarith) hv7 ⟨0, by decide⟩ (by norm_num; linarith)
      · rw [plFun_of_ge_seven_t393 g (by linarith)]
        have hexp : Real.exp (-(6 / 5 : ℝ) * (v - 7)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hg12 : (g ⟨12, by decide⟩ : ℝ) ≤ (g ⟨0, by decide⟩ : ℝ) := by
          exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega : 0 ≤ 12))
        have hnn12 : (0 : ℝ) ≤ (g ⟨12, by decide⟩ : ℝ) := by exact_mod_cast hnn ⟨12, by decide⟩
        nlinarith
  · by_cases hv7 : 7 ≤ v
    · rw [plFun_of_ge_seven_t393 g hv7]
      by_cases hu7 : 7 ≤ u
      · rw [plFun_of_ge_seven_t393 g hu7]
        apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hnn ⟨12, by decide⟩)
        exact Real.exp_le_exp.mpr (by nlinarith)
      · have hlt7 : u < 7 := by linarith
        set j := Nat.floor (3 * (u - 3))
        have hj12 : j < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
        have hjlo : 3 + (j : ℝ) / 3 ≤ u := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
        have hjhi : u ≤ 3 + ((j : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (u - 3))]
        have hexp : Real.exp (-(6 / 5 : ℝ) * (v - 7)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hnn12 : (0 : ℝ) ≤ (g ⟨12, by decide⟩ : ℝ) := by exact_mod_cast hnn ⟨12, by decide⟩
        have hg12 : (g ⟨12, by decide⟩ : ℝ) ≤ (g ⟨j + 1, by omega⟩ : ℝ) := by
          exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega : j + 1 ≤ 12))
        calc (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7))
            ≤ (g ⟨12, by decide⟩ : ℝ) := by nlinarith
          _ ≤ (g ⟨j + 1, by omega⟩ : ℝ) := hg12
          _ ≤ plFun_t393 g u := (hbin_le j hj12 u hjlo hjhi).1
    · have hu7 : u < 7 := by linarith
      have hv7' : v < 7 := by linarith
      set ju := Nat.floor (3 * (u - 3))
      set jv := Nat.floor (3 * (v - 3))
      have hju12 : ju < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      have hjv12 : jv < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      have hjulo : 3 + (ju : ℝ) / 3 ≤ u := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
      have hjuhi : u ≤ 3 + ((ju : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (u - 3))]
      have hjvlo : 3 + (jv : ℝ) / 3 ≤ v := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (v - 3))]
      have hjvhi : v ≤ 3 + ((jv : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (v - 3))]
      have hju_le_jv : ju ≤ jv := Nat.floor_mono (by linarith)
      by_cases heq : ju = jv
      · have hjvlo' : 3 + (ju : ℝ) / 3 ≤ v := by rwa [heq]
        have hjvhi' : v ≤ 3 + ((ju : ℝ) + 1) / 3 := by rwa [heq]
        rw [plFun_on_bin_t393 g ju hju12 hjulo hjuhi,
            plFun_on_bin_t393 g ju hju12 hjvlo' hjvhi']
        have hle : (g ⟨ju + 1, by omega⟩ : ℝ) ≤ (g ⟨ju, by omega⟩ : ℝ) := by
          exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega : ju ≤ ju + 1))
        nlinarith
      · have hlt : ju + 1 ≤ jv := by omega
        calc plFun_t393 g v ≤ (g ⟨jv, by omega⟩ : ℝ) := (hbin_le jv hjv12 v hjvlo hjvhi).2
          _ ≤ (g ⟨ju + 1, by omega⟩ : ℝ) := by
              exact_mod_cast hanti (Fin.mk_le_mk.mpr hlt)
          _ ≤ plFun_t393 g u := (hbin_le ju hju12 u hjulo hjuhi).1

lemma plFun_mono_vec_t393 (g1 g2 : Fin 13 → ℚ) (h : ∀ k, g1 k ≤ g2 k) (u : ℝ) :
    plFun_t393 g1 u ≤ plFun_t393 g2 u := by
  unfold plFun_t393
  by_cases h1 : u ≤ 3
  · rw [if_pos h1, if_pos h1]; exact_mod_cast h ⟨0, by decide⟩
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : u < 7
    · rw [if_pos h2, if_pos h2]
      dsimp only
      by_cases h3 : Nat.floor (3 * (u - 3)) < 12
      · rw [dif_pos h3, dif_pos h3]
        have hnn : 0 ≤ 3 * (u - 3) := by linarith
        have hs0 : 0 ≤ 3 * (u - 3) - (Nat.floor (3 * (u - 3)) : ℝ) := by
          linarith [Nat.floor_le hnn]
        have hs1 : 3 * (u - 3) - (Nat.floor (3 * (u - 3)) : ℝ) ≤ 1 := by
          linarith [Nat.lt_floor_add_one (3 * (u - 3))]
        have ha : (g1 ⟨Nat.floor (3 * (u - 3)), by omega⟩ : ℝ) ≤
            (g2 ⟨Nat.floor (3 * (u - 3)), by omega⟩ : ℝ) := by exact_mod_cast h _
        have hb : (g1 ⟨Nat.floor (3 * (u - 3)) + 1, by omega⟩ : ℝ) ≤
            (g2 ⟨Nat.floor (3 * (u - 3)) + 1, by omega⟩ : ℝ) := by exact_mod_cast h _
        nlinarith
      · rw [dif_neg h3, dif_neg h3]; exact_mod_cast h ⟨12, by decide⟩
    · rw [if_neg h2, if_neg h2]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h ⟨12, by decide⟩) (Real.exp_pos _).le

lemma plFun_scale_t393 (c : ℚ) (g : Fin 13 → ℚ) (u : ℝ) :
    plFun_t393 (fun k => c * g k) u = (c : ℝ) * plFun_t393 g u := by
  unfold plFun_t393
  by_cases h1 : u ≤ 3
  · rw [if_pos h1, if_pos h1]; push_cast; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : u < 7
    · rw [if_pos h2, if_pos h2]; dsimp only
      by_cases h3 : Nat.floor (3 * (u - 3)) < 12
      · rw [dif_pos h3, dif_pos h3]; push_cast; ring
      · rw [dif_neg h3, dif_neg h3]; push_cast; ring
    · rw [if_neg h2, if_neg h2]; push_cast; ring

lemma plFun_le_exp_tail_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    {u : ℝ} (hu : 5 ≤ u) :
    plFun_t393 g u ≤ (plCeffQ_t393 g : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
  by_cases hu7 : 7 ≤ u
  · rw [plFun_of_ge_seven_t393 g hu7]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h6 : (6 : ℕ) ∈ Finset.Ico 6 12 := by decide
    have hle : g ⟨12, by decide⟩ ≤ plCeffQ_t393 g := by
      calc g ⟨12, by decide⟩ ≤ max (g ⟨12, by decide⟩)
            ((if h : (6 : ℕ) < 13 then g ⟨6, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - 6)) := le_max_left _ _
        _ ≤ plCeffQ_t393 g := Finset.le_sup' (f := fun k =>
            max (g ⟨12, by decide⟩) ((if h : k < 13 then g ⟨k, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - k))) h6
    exact_mod_cast hle
  · have hlt7 : u < 7 := by linarith
    set k := Nat.floor (3 * (u - 3))
    have hk6 : 6 ≤ k := Nat.le_floor (by push_cast; linarith)
    have hk12 : k < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    have hklo : 3 + (k : ℝ) / 3 ≤ u := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
    have hkhi : u ≤ 3 + ((k : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (u - 3))]
    have hpl_le : plFun_t393 g u ≤ (g ⟨k, by omega⟩ : ℝ) := by
      calc plFun_t393 g u ≤ plFun_t393 g (3 + (k : ℝ) / 3) := plFun_antitone_t393 g hanti hnn hklo
        _ = (g ⟨k, by omega⟩ : ℝ) := plFun_at_grid_t393 g ⟨k, by omega⟩
    have hexp1 : Real.exp (-(6 / 5 : ℝ) * (3 + ((k : ℝ) + 1) / 3 - 7))
        ≤ Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_inv : Real.exp (-(6 / 5 : ℝ) * (7 - (3 + ((k : ℝ) + 1) / 3)))
        ≤ ((671 / 1000 : ℚ) ^ (11 - k) : ℝ) := by
      have heq : -(6 / 5 : ℝ) * (7 - (3 + ((k : ℝ) + 1) / 3)) = ((11 - k : ℕ) : ℝ) * (-(2 / 5 : ℝ)) := by
        rw [Nat.cast_sub (by omega : k ≤ 11)]; push_cast; ring
      rw [heq, Real.exp_nat_mul]
      have hbase := exp_neg_two_fifths_ub_t393
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase (11 - k)
      simpa using hpow
    have hmem : k ∈ Finset.Ico 6 12 := Finset.mem_Ico.mpr ⟨hk6, hk12⟩
    have hCeff : (g ⟨k, by omega⟩ : ℝ) * ((671 / 1000 : ℚ) ^ (11 - k) : ℝ) ≤ (plCeffQ_t393 g : ℝ) := by
      have hq : g ⟨k, by omega⟩ * (671 / 1000 : ℚ) ^ (11 - k) ≤ plCeffQ_t393 g := by
        have hk13 : k < 13 := by omega
        calc g ⟨k, by omega⟩ * (671 / 1000 : ℚ) ^ (11 - k)
            = (if h : k < 13 then g ⟨k, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - k) := by rw [dif_pos hk13]
          _ ≤ max (g ⟨12, by decide⟩) ((if h : k < 13 then g ⟨k, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - k)) :=
              le_max_right _ _
          _ ≤ plCeffQ_t393 g := Finset.le_sup' (f := fun j =>
              max (g ⟨12, by decide⟩) ((if h : j < 13 then g ⟨j, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - j))) hmem
      exact_mod_cast hq
    have hprod_one : Real.exp (-(6 / 5 : ℝ) * (7 - (3 + ((k : ℝ) + 1) / 3))) *
        Real.exp (-(6 / 5 : ℝ) * (3 + ((k : ℝ) + 1) / 3 - 7)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hgk_nn : (0 : ℝ) ≤ (g ⟨k, by omega⟩ : ℝ) := by exact_mod_cast hnn ⟨k, by omega⟩
    calc plFun_t393 g u ≤ (g ⟨k, by omega⟩ : ℝ) := hpl_le
      _ = (g ⟨k, by omega⟩ : ℝ) * (Real.exp (-(6 / 5 : ℝ) * (7 - (3 + ((k : ℝ) + 1) / 3))) *
            Real.exp (-(6 / 5 : ℝ) * (3 + ((k : ℝ) + 1) / 3 - 7))) := by rw [hprod_one, mul_one]
      _ = ((g ⟨k, by omega⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (7 - (3 + ((k : ℝ) + 1) / 3)))) *
            Real.exp (-(6 / 5 : ℝ) * (3 + ((k : ℝ) + 1) / 3 - 7)) := by ring
      _ ≤ ((g ⟨k, by omega⟩ : ℝ) * ((671 / 1000 : ℚ) ^ (11 - k) : ℝ)) *
            Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hexp_inv hgk_nn) hexp1
            (Real.exp_pos _).le (mul_nonneg hgk_nn (by positivity))
      _ ≤ (plCeffQ_t393 g : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) :=
          mul_le_mul_of_nonneg_right hCeff (Real.exp_pos _).le

lemma exp_le_plFun_vQ_t393 (u : ℝ) :
    Real.exp (-(6 / 5 : ℝ) * max u 3) ≤ plFun_t393 vQ_t393 u := by
  have hanti := cert_v_anti_t393.1
  have hnn := cert_v_anti_t393.2
  by_cases hu3 : u ≤ 3
  · rw [max_eq_right hu3, plFun_of_le_three_t393 vQ_t393 hu3]
    have hv0 : (vQ_t393 ⟨0, by decide⟩ : ℝ) = 1 := by norm_num [vQ_t393, mkVecQ_t393]
    rw [hv0]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · rw [max_eq_left (by linarith : 3 ≤ u)]
    by_cases hu7 : 7 ≤ u
    · rw [plFun_of_ge_seven_t393 vQ_t393 hu7]
      have hsplit : -(6 / 5 : ℝ) * u = ((21 : ℕ) : ℝ) * (-(2 / 5 : ℝ)) + (-(6 / 5 : ℝ) * (u - 7)) := by
        norm_num; ring
      rw [hsplit, Real.exp_add, Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc Real.exp (-(2 / 5 : ℝ)) ^ 21 ≤ ((671 / 1000 : ℚ) : ℝ) ^ 21 :=
            pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_fifths_ub_t393 21
        _ ≤ (vQ_t393 ⟨12, by decide⟩ : ℝ) := by exact_mod_cast cert_exp_le_v_t393.2
    · set k := Nat.floor (3 * (u - 3))
      have hk12 : k < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      have hklo : 3 + (k : ℝ) / 3 ≤ u := by linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
      have hkhi : u ≤ 3 + ((k : ℝ) + 1) / 3 := by linarith [Nat.lt_floor_add_one (3 * (u - 3))]
      have hexp_le : Real.exp (-(6 / 5 : ℝ) * u) ≤ Real.exp (-(6 / 5 : ℝ) * (3 + (k : ℝ) / 3)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have heq : -(6 / 5 : ℝ) * (3 + (k : ℝ) / 3) = ((9 + k : ℕ) : ℝ) * (-(2 / 5 : ℝ)) := by
        push_cast; ring
      rw [heq, Real.exp_nat_mul] at hexp_le
      have hpow : Real.exp (-(2 / 5 : ℝ)) ^ (9 + k) ≤ ((671 / 1000 : ℚ) : ℝ) ^ (9 + k) :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_fifths_ub_t393 (9 + k)
      have hcert : ((671 / 1000 : ℚ) : ℝ) ^ (9 + k) ≤ (vQ_t393 ⟨k + 1, by omega⟩ : ℝ) := by
        exact_mod_cast cert_exp_le_v_t393.1 ⟨k, hk12⟩
      have hpl_ge : (vQ_t393 ⟨k + 1, by omega⟩ : ℝ) ≤ plFun_t393 vQ_t393 u := by
        calc (vQ_t393 ⟨k + 1, by omega⟩ : ℝ) = plFun_t393 vQ_t393 (3 + ((k + 1 : ℕ) : ℝ) / 3) :=
              (plFun_at_grid_t393 vQ_t393 ⟨k + 1, by omega⟩).symm
          _ ≤ plFun_t393 vQ_t393 u := plFun_antitone_t393 vQ_t393 hanti hnn (by push_cast; linarith)
      linarith

lemma convex_tail_integral_t393 {φ : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hanti : AntitoneOn φ (Set.Icc a b))
    (hint : IntegrableOn φ (Set.Ioi a) volume) :
    (∫ t in Set.Ioi x, φ t) ≤
      ((b - x) * (∫ t in Set.Ioi a, φ t) + (x - a) * (∫ t in Set.Ioi b, φ t)) / (b - a) := by
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hunion1 : Set.Ioi a = Set.Ioc a x ∪ Set.Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hax).symm
  have hunion2 : Set.Ioi x = Set.Ioc x b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hxb).symm
  have hdisj1 : Disjoint (Set.Ioc a x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
  have hdisj2 : Disjoint (Set.Ioc x b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hint_x : IntegrableOn φ (Set.Ioi x) volume := hint.mono_set (Set.Ioi_subset_Ioi hax)
  have hint_b : IntegrableOn φ (Set.Ioi b) volume := hint.mono_set (Set.Ioi_subset_Ioi hab.le)
  have hint_ax : IntegrableOn φ (Set.Ioc a x) volume := hint.mono_set Set.Ioc_subset_Ioi_self
  have hint_xb : IntegrableOn φ (Set.Ioc x b) volume := hint_x.mono_set Set.Ioc_subset_Ioi_self
  have hsplit1 : (∫ t in Set.Ioi a, φ t) = (∫ t in Set.Ioc a x, φ t) + (∫ t in Set.Ioi x, φ t) := by
    rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi hint_ax hint_x]
  have hsplit2 : (∫ t in Set.Ioi x, φ t) = (∫ t in Set.Ioc x b, φ t) + (∫ t in Set.Ioi b, φ t) := by
    rw [hunion2, setIntegral_union hdisj2 measurableSet_Ioi hint_xb hint_b]
  have hupper : (∫ t in Set.Ioc x b, φ t) ≤ (b - x) * φ x := by
    have hconst : (∫ _t in Set.Ioc x b, φ x) = (b - x) * φ x := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
    rw [← hconst]
    refine setIntegral_mono_on hint_xb (integrableOn_const (by simp)) measurableSet_Ioc ?_
    intro t ht
    exact hanti hx ⟨le_trans hax ht.1.le, ht.2⟩ ht.1.le
  have hlower : (x - a) * φ x ≤ (∫ t in Set.Ioc a x, φ t) := by
    have hconst : (∫ _t in Set.Ioc a x, φ x) = (x - a) * φ x := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_ax measurableSet_Ioc ?_
    intro t ht
    exact hanti ⟨ht.1.le, le_trans ht.2 hxb⟩ hx ht.2
  rw [le_div_iff₀ (by linarith : 0 < b - a)]
  have hkey : (x - a) * (∫ t in Set.Ioc x b, φ t) ≤ (b - x) * (∫ t in Set.Ioc a x, φ t) := by
    calc (x - a) * (∫ t in Set.Ioc x b, φ t)
        ≤ (x - a) * ((b - x) * φ x) := mul_le_mul_of_nonneg_left hupper (by linarith)
      _ = (b - x) * ((x - a) * φ x) := by ring
      _ ≤ (b - x) * (∫ t in Set.Ioc a x, φ t) := mul_le_mul_of_nonneg_left hlower (by linarith)
  nlinarith [hsplit1, hsplit2, hkey]

lemma lin_div_integral_t393 {a b ya yb : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, (((b - x) * ya + (x - a) * yb) / (b - a)) / x) =
      ((b * ya - a * yb) / (b - a)) * Real.log (b / a) + (yb - ya) := by
  let F : ℝ → ℝ := fun x =>
    ((b * ya - a * yb) / (b - a)) * Real.log x + ((yb - ya) / (b - a)) * x
  have hba : b - a ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F ((((b - x) * ya + (x - a) * yb) / (b - a)) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t => ((b * ya - a * yb) / (b - a)) * Real.log t)
        (((b * ya - a * yb) / (b - a)) * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).const_mul _
    have h2 : HasDerivAt (fun t => ((yb - ya) / (b - a)) * t)
        (((yb - ya) / (b - a)) * 1) x :=
      (hasDerivAt_id x).const_mul _
    convert h1.add h2 using 1
    field_simp [hba, hx0]
    ring
  have hint : IntervalIntegrable
      (fun x => (((b - x) * ya + (x - a) * yb) / (b - a)) / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    intro x hx
    dsimp only [id_eq]
    exact ne_of_gt (by linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  have hb0 : b ≠ 0 := by linarith
  rw [Real.log_div hb0 ha.ne']
  field_simp [hba]
  ring

lemma exp_Ioi_integral_t393 {c a b : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi a, Real.exp (-c * (t - b))) = Real.exp (-c * (a - b)) / c := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-c * (t - b)) / c)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (Real.exp (-c * (t - b))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -c * (x - b)) (-c) t := by
      have := ((hasDerivAt_id t).sub_const b).const_mul (-c)
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * (x - b)))
        (Real.exp (-c * (t - b)) * (-c)) t := h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-c * (t - b)) * (-c) / c)) t :=
      (h2.div_const c).neg
    convert h3 using 1
    field_simp [hc.ne']
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * (t - b))) (Set.Ici a) := by fun_prop
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => -c * (t - b)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun t : ℝ => t - b) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_add tendsto_const_nhds
      exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h1
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-c * (t - b))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using (hexp.div_const c).neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t _ => (Real.exp_pos _).le) htend
  simpa [F] using h

lemma exp_Ioi_integrable_t393 {c a b : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * (t - b))) (Set.Ioi a) volume := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-c * (t - b)) / c)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (Real.exp (-c * (t - b))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -c * (x - b)) (-c) t := by
      simpa using ((hasDerivAt_id t).sub_const b).const_mul (-c)
    have h3 : HasDerivAt F (-(Real.exp (-c * (t - b)) * (-c) / c)) t :=
      (h1.exp.div_const c).neg
    convert h3 using 1
    field_simp [hc.ne']
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => t - b) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_add tendsto_const_nhds
    have hlin : Filter.Tendsto (fun t : ℝ => -c * (t - b)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h1
    simpa [F] using ((Real.tendsto_exp_atBot.comp hlin).div_const c).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) htend

def opI_t393 (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in Set.Ioi x, F v / v

def opT_t393 (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in Set.Ioi (max u 3), opI_t393 F (w - 2) / (w - 1)

def g0_t393 (u : ℝ) : ℝ :=
  if u < 3 then (3 - u) / 2 else 0

lemma plFun_div_integrable_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v => plFun_t393 g v / v) (Set.Ioi x) volume := by
  have hm : Measurable (fun v => plFun_t393 g v / v) :=
    (plFun_antitone_t393 g hanti hnn).measurable.div measurable_id
  set M := max x 7
  have hxM : x ≤ M := le_max_left _ _
  have h7M : 7 ≤ M := le_max_right _ _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hxM]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable.restrict
      ((g ⟨0, by decide⟩ : ℝ) / x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : 0 < v := lt_trans hx hv.1
    have hnnv : 0 ≤ plFun_t393 g v / v := div_nonneg (plFun_nonneg_t393 g hnn v) hv0.le
    rw [Real.norm_of_nonneg hnnv]
    have hle0 : plFun_t393 g v ≤ (g ⟨0, by decide⟩ : ℝ) := by
      calc plFun_t393 g v ≤ plFun_t393 g (min v 3) :=
            plFun_antitone_t393 g hanti hnn (min_le_left _ _)
        _ = (g ⟨0, by decide⟩ : ℝ) := plFun_of_le_three_t393 g (min_le_right _ _)
    exact div_le_div₀ (by exact_mod_cast hnn ⟨0, by decide⟩) hle0 hx hv.1.le
  · have hdom : IntegrableOn (fun v => ((g ⟨12, by decide⟩ : ℝ) / 7) *
        Real.exp (-(6 / 5 : ℝ) * (v - 7))) (Set.Ioi M) volume :=
      (exp_Ioi_integrable_t393 (c := 6 / 5) (a := M) (b := 7) (by norm_num)).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv7 : 7 ≤ v := le_trans h7M hv.le
    have hv0 : 0 < v := by linarith
    have hnnv : 0 ≤ plFun_t393 g v / v := div_nonneg (plFun_nonneg_t393 g hnn v) hv0.le
    rw [Real.norm_of_nonneg hnnv, plFun_of_ge_seven_t393 g hv7]
    have h1 : (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) / v
        ≤ (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) / 7 := by
      apply div_le_div_of_nonneg_left _ (by norm_num) hv7
      exact mul_nonneg (by exact_mod_cast hnn ⟨12, by decide⟩) (Real.exp_pos _).le
    linarith

lemma opI_plFun_seven_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k) :
    opI_t393 (plFun_t393 g) 7 ≤ ((g ⟨12, by decide⟩ : ℚ) / ((6 / 5 : ℚ) * 7) : ℝ) := by
  unfold opI_t393
  have hint1 := plFun_div_integrable_t393 g hanti hnn (x := 7) (by norm_num)
  have hint2 : IntegrableOn (fun v => ((g ⟨12, by decide⟩ : ℝ) / 7) *
      Real.exp (-(6 / 5 : ℝ) * (v - 7))) (Set.Ioi 7) volume :=
    (exp_Ioi_integrable_t393 (c := 6 / 5) (a := 7) (b := 7) (by norm_num)).const_mul _
  have hle : (∫ v in Set.Ioi (7 : ℝ), plFun_t393 g v / v)
      ≤ ∫ v in Set.Ioi (7 : ℝ), ((g ⟨12, by decide⟩ : ℝ) / 7) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi ?_
    intro v hv
    rw [plFun_of_ge_seven_t393 g hv.le]
    have h1 : (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) / v
        ≤ (g ⟨12, by decide⟩ : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) / 7 := by
      apply div_le_div_of_nonneg_left _ (by norm_num) hv.le
      exact mul_nonneg (by exact_mod_cast hnn ⟨12, by decide⟩) (Real.exp_pos _).le
    linarith
  rw [integral_const_mul, exp_Ioi_integral_t393 (by norm_num)] at hle
  simp only [sub_self, mul_zero, Real.exp_zero] at hle
  refine hle.trans_eq ?_
  push_cast
  ring

lemma opI_plFun_tail_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    {x : ℝ} (hx : 5 ≤ x) :
    opI_t393 (plFun_t393 g) x ≤
      ((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 5)) * Real.exp (-(6 / 5 : ℝ) * (x - 7)) := by
  unfold opI_t393
  have hint1 := plFun_div_integrable_t393 g hanti hnn (x := x) (by linarith)
  have hint2 : IntegrableOn (fun v => ((plCeffQ_t393 g : ℝ) / 5) *
      Real.exp (-(6 / 5 : ℝ) * (v - 7))) (Set.Ioi x) volume :=
    (exp_Ioi_integrable_t393 (c := 6 / 5) (a := x) (b := 7) (by norm_num)).const_mul _
  have hle : (∫ v in Set.Ioi x, plFun_t393 g v / v)
      ≤ ∫ v in Set.Ioi x, ((plCeffQ_t393 g : ℝ) / 5) * Real.exp (-(6 / 5 : ℝ) * (v - 7)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi ?_
    intro v hv
    have hv5 : 5 ≤ v := le_trans hx hv.le
    have h1 := plFun_le_exp_tail_t393 g hanti hnn hv5
    have h2 : plFun_t393 g v / v ≤ ((plCeffQ_t393 g : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7))) / 5 := by
      calc plFun_t393 g v / v ≤ plFun_t393 g v / 5 :=
            div_le_div_of_nonneg_left (plFun_nonneg_t393 g hnn v) (by norm_num) hv5
        _ ≤ ((plCeffQ_t393 g : ℝ) * Real.exp (-(6 / 5 : ℝ) * (v - 7))) / 5 :=
            div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  rw [integral_const_mul, exp_Ioi_integral_t393 (by norm_num)] at hle
  refine hle.trans_eq ?_
  ring

lemma opI_plFun_I3_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    (k : ℕ) (hk : k ≤ 12) :
    opI_t393 (plFun_t393 g) (3 + (k : ℝ) / 3) ≤ (plI3Q_t393 g k : ℝ) := by
  -- downward induction on k from 12 to 0
  obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
  induction m generalizing k with
  | zero =>
    have hk12 : k = 12 := by omega
    subst hk12
    have h7 : (3 : ℝ) + ((12 : ℕ) : ℝ) / 3 = 7 := by norm_num
    rw [h7]
    simpa [plI3Q_t393] using opI_plFun_seven_le_t393 g hanti hnn
  | succ m ih =>
    have hk12 : k < 12 := by omega
    have hih := ih (k + 1) (by omega) (by omega)
    set a : ℝ := 3 + (k : ℝ) / 3
    set b : ℝ := 3 + ((k : ℝ) + 1) / 3
    have ha0 : 0 < a := by positivity
    have hab : a < b := by simp only [a, b]; linarith
    have hint_a := plFun_div_integrable_t393 g hanti hnn ha0
    have hint_b := plFun_div_integrable_t393 g hanti hnn (lt_trans ha0 hab)
    have hsplit : opI_t393 (plFun_t393 g) a =
        (∫ v in Set.Ioc a b, plFun_t393 g v / v) + opI_t393 (plFun_t393 g) b := by
      unfold opI_t393
      rw [← Set.Ioc_union_Ioi_eq_Ioi hab.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_a.mono_set Set.Ioc_subset_Ioi_self) hint_b]
    have hbin : (∫ v in Set.Ioc a b, plFun_t393 g v / v)
        ≤ (linIntQ_t393 (9 + k) (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) : ℝ) := by
      rw [← intervalIntegral.integral_of_le hab.le]
      have hcongr : (∫ v in a..b, plFun_t393 g v / v) =
          ∫ v in a..b, (((b - v) * (g ⟨k, by omega⟩ : ℝ) + (v - a) * (g ⟨k + 1, by omega⟩ : ℝ)) / (b - a)) / v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hab.le] at hv
        dsimp only
        rw [plFun_on_bin_t393 g k hk12 hv.1 hv.2]
        congr 1
        simp only [a, b]
        ring
      rw [hcongr, lin_div_integral_t393 ha0 hab]
      have hcoef : (b * (g ⟨k, by omega⟩ : ℝ) - a * (g ⟨k + 1, by omega⟩ : ℝ)) / (b - a)
          = ((9 + k + 1 : ℕ) : ℝ) * (g ⟨k, by omega⟩ : ℝ) - ((9 + k : ℕ) : ℝ) * (g ⟨k + 1, by omega⟩ : ℝ) := by
        simp only [a, b]; push_cast; ring
      have hratio : b / a = (((9 + k : ℕ) : ℝ) + 1) / ((9 + k : ℕ) : ℝ) := by
        simp only [a, b]; push_cast; field_simp; ring
      rw [hcoef, hratio]
      have hya_ge_yb : (g ⟨k + 1, by omega⟩ : ℝ) ≤ (g ⟨k, by omega⟩ : ℝ) := by
        exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega : k ≤ k + 1))
      have hyb_nn : (0 : ℝ) ≤ (g ⟨k + 1, by omega⟩ : ℝ) := by exact_mod_cast hnn _
      have hcoef_nn : 0 ≤ ((9 + k + 1 : ℕ) : ℝ) * (g ⟨k, by omega⟩ : ℝ) -
          ((9 + k : ℕ) : ℝ) * (g ⟨k + 1, by omega⟩ : ℝ) := by
        push_cast; nlinarith
      have hlog := log_step_ub_t393 (9 + k) (by omega) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hlog hcoef_nn
      have hlin : (linIntQ_t393 (9 + k) (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) : ℝ)
          = (((9 + k + 1 : ℕ) : ℝ) * (g ⟨k, by omega⟩ : ℝ) -
              ((9 + k : ℕ) : ℝ) * (g ⟨k + 1, by omega⟩ : ℝ)) * (logUbQ_t393 (9 + k) : ℝ) +
            ((g ⟨k + 1, by omega⟩ : ℝ) - (g ⟨k, by omega⟩ : ℝ)) := by
        simp only [linIntQ_t393]; push_cast; ring
      linarith
    have hIco : plI3Q_t393 g k =
        linIntQ_t393 (9 + k) (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) + plI3Q_t393 g (k + 1) := by
      unfold plI3Q_t393
      rw [Finset.sum_eq_sum_Ico_succ_bot hk12]
      simp only [show k < 13 by omega, show k + 1 < 13 by omega, ↓reduceDIte]
      ring
    have hb_eq : b = 3 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
    rw [hb_eq] at hbin
    rw [hsplit, hb_eq]
    have hIcoR : (plI3Q_t393 g k : ℝ) =
        (linIntQ_t393 (9 + k) (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) : ℝ) + (plI3Q_t393 g (k + 1) : ℝ) := by
      exact_mod_cast hIco
    linarith

lemma opI_plFun_I1_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    (m : ℕ) (hm : m ≤ 6) :
    opI_t393 (plFun_t393 g) (1 + (m : ℝ) / 3) ≤ (plI1Q_t393 g m : ℝ) := by
  obtain ⟨r, hr⟩ : ∃ r, m + r = 6 := ⟨6 - m, by omega⟩
  induction r generalizing m with
  | zero =>
    have hm6 : m = 6 := by omega
    subst hm6
    have h3 : (1 : ℝ) + ((6 : ℕ) : ℝ) / 3 = 3 + ((0 : ℕ) : ℝ) / 3 := by norm_num
    rw [h3]
    simpa [plI1Q_t393] using opI_plFun_I3_le_t393 g hanti hnn 0 (by omega)
  | succ r ih =>
    have hm6 : m < 6 := by omega
    have hih := ih (m + 1) (by omega) (by omega)
    set a : ℝ := 1 + (m : ℝ) / 3
    set b : ℝ := 1 + ((m : ℝ) + 1) / 3
    have ha0 : 0 < a := by positivity
    have hab : a < b := by simp only [a, b]; linarith
    have hint_a := plFun_div_integrable_t393 g hanti hnn ha0
    have hint_b := plFun_div_integrable_t393 g hanti hnn (lt_trans ha0 hab)
    have hsplit : opI_t393 (plFun_t393 g) a =
        (∫ v in Set.Ioc a b, plFun_t393 g v / v) + opI_t393 (plFun_t393 g) b := by
      unfold opI_t393
      rw [← Set.Ioc_union_Ioi_eq_Ioi hab.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_a.mono_set Set.Ioc_subset_Ioi_self) hint_b]
    have hbin : (∫ v in Set.Ioc a b, plFun_t393 g v / v)
        ≤ (g ⟨0, by decide⟩ : ℝ) * (logUbQ_t393 (3 + m) : ℝ) := by
      rw [← intervalIntegral.integral_of_le hab.le]
      have hcongr : (∫ v in a..b, plFun_t393 g v / v) =
          ∫ v in a..b, (((b - v) * (g ⟨0, by decide⟩ : ℝ) + (v - a) * (g ⟨0, by decide⟩ : ℝ)) / (b - a)) / v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hab.le] at hv
        have hv3 : v ≤ 3 := by
          have : (m : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega : m + 1 ≤ 6)
          simp only [b] at hv; linarith [hv.2]
        dsimp only
        rw [plFun_of_le_three_t393 g hv3]
        congr 1
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]; ring
      rw [hcongr, lin_div_integral_t393 ha0 hab]
      have hba : b - a ≠ 0 := by linarith
      have hcoef : (b * (g ⟨0, by decide⟩ : ℝ) - a * (g ⟨0, by decide⟩ : ℝ)) / (b - a)
          = (g ⟨0, by decide⟩ : ℝ) := by field_simp [hba]
      have hratio : b / a = (((3 + m : ℕ) : ℝ) + 1) / ((3 + m : ℕ) : ℝ) := by
        simp only [a, b]; push_cast; field_simp; ring
      rw [hcoef, hratio, sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (log_step_ub_t393 (3 + m) (by omega) (by omega))
        (by exact_mod_cast hnn ⟨0, by decide⟩)
    have hIco : plI1Q_t393 g m =
        g ⟨0, by decide⟩ * logUbQ_t393 (3 + m) + plI1Q_t393 g (m + 1) := by
      unfold plI1Q_t393
      rw [Finset.sum_eq_sum_Ico_succ_bot hm6]
      ring
    have hb_eq : b = 1 + ((m + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
    rw [hb_eq] at hbin
    rw [hsplit, hb_eq]
    have hIcoR : (plI1Q_t393 g m : ℝ) =
        (g ⟨0, by decide⟩ : ℝ) * (logUbQ_t393 (3 + m) : ℝ) + (plI1Q_t393 g (m + 1) : ℝ) := by
      exact_mod_cast hIco
    linarith

lemma opI_plFun_minus2_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    (k : ℕ) (hk : k ≤ 12) :
    opI_t393 (plFun_t393 g) (1 + (k : ℝ) / 3) ≤ (plIMinus2Q_t393 g k : ℝ) := by
  unfold plIMinus2Q_t393
  split_ifs with h6
  · exact opI_plFun_I1_le_t393 g hanti hnn k h6
  · have heq : (1 : ℝ) + (k : ℝ) / 3 = 3 + ((k - 6 : ℕ) : ℝ) / 3 := by
      rw [Nat.cast_sub (by omega : 6 ≤ k)]; push_cast; ring
    rw [heq]
    exact opI_plFun_I3_le_t393 g hanti hnn (k - 6) (by omega)

lemma opI_plFun_antitone_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k) :
    AntitoneOn (opI_t393 (plFun_t393 g)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold opI_t393
  refine setIntegral_mono_set (plFun_div_integrable_t393 g hanti hnn hx) ?_
    (Set.Ioi_subset_Ioi hxy).eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact div_nonneg (plFun_nonneg_t393 g hnn v) (lt_trans hx hv).le

lemma opI_plFun_div_integrable_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    {u : ℝ} (hu : 3 ≤ u) :
    IntegrableOn (fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1)) (Set.Ioi u) volume := by
  have hanti_w : AntitoneOn (fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1)) (Set.Ioi u) := by
    intro w1 hw1 w2 hw2 hw12
    have h1 : 0 < w1 - 2 := by linarith [hw1.out]
    have h2 : 0 < w2 - 2 := by linarith [hw2.out]
    have hI_le := opI_plFun_antitone_t393 g hanti hnn h1 h2 (by linarith)
    have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w2 - 2) :=
      setIntegral_nonneg measurableSet_Ioi (fun v hv =>
        div_nonneg (plFun_nonneg_t393 g hnn v) (lt_trans h2 hv).le)
    exact div_le_div₀ (le_trans hI_nn hI_le) hI_le (by linarith [hw1.out]) (by linarith)
  have hm : AEStronglyMeasurable (fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
      (volume.restrict (Set.Ioi u)) := by
    let f' : ℝ → ℝ := fun w => if u < w then opI_t393 (plFun_t393 g) (w - 2) / (w - 1) else opI_t393 (plFun_t393 g) (u - 2) / (u - 1)
    have hf'_anti : Antitone f' := by
      intro w1 w2 hw12
      simp only [f']
      split_ifs with h1 h2
      · exact hanti_w h1 h2 hw12
      · exfalso; linarith
      · have h1' : 0 < u - 2 := by linarith
        have h2' : 0 < w2 - 2 := by linarith
        have hI_le := opI_plFun_antitone_t393 g hanti hnn h1' h2' (by linarith)
        have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w2 - 2) :=
          setIntegral_nonneg measurableSet_Ioi (fun v hv =>
            div_nonneg (plFun_nonneg_t393 g hnn v) (lt_trans h2' hv).le)
        exact div_le_div₀ (le_trans hI_nn hI_le) hI_le (by linarith) (by linarith)
      · exact le_rfl
    have heq : f' =ᵐ[volume.restrict (Set.Ioi u)] fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      simp only [f', ite_eq_left_iff, not_lt]
      intro h; exact absurd hw.out (not_lt.mpr h)
    exact hf'_anti.measurable.aestronglyMeasurable.restrict.congr heq
  set M := max u 7
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left u 7)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp) (hm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (opI_t393 (plFun_t393 g) 1 / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw2 : 1 < w - 2 := by linarith [hw.1, hu]
    have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w - 2) :=
      setIntegral_nonneg measurableSet_Ioi (fun v hv =>
        div_nonneg (plFun_nonneg_t393 g hnn v) (by linarith [hv.out, hw2]))
    rw [Real.norm_of_nonneg (div_nonneg hI_nn (by linarith [hw.1, hu]))]
    have hI_le := opI_plFun_antitone_t393 g hanti hnn (by norm_num) (by linarith) hw2.le
    exact div_le_div₀ (le_trans hI_nn hI_le) hI_le (by norm_num) (by linarith [hw.1, hu])
  · have hdom : IntegrableOn (fun w => ((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 30)) *
        Real.exp (-(6 / 5 : ℝ) * (w - 9))) (Set.Ioi M) volume :=
      (exp_Ioi_integrable_t393 (c := 6 / 5) (a := M) (b := 9) (by norm_num)).const_mul _
    refine hdom.mono' (hm.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi (le_max_left u 7)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw7 : 7 ≤ w := le_trans (le_max_right u 7) hw.le
    have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w - 2) :=
      setIntegral_nonneg measurableSet_Ioi (fun v hv =>
        div_nonneg (plFun_nonneg_t393 g hnn v) (by linarith [hv.out, hw7]))
    rw [Real.norm_of_nonneg (div_nonneg hI_nn (by linarith))]
    have h1 := opI_plFun_tail_le_t393 g hanti hnn (x := w - 2) (by linarith)
    have h2 : opI_t393 (plFun_t393 g) (w - 2) / (w - 1)
        ≤ (((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 5)) * Real.exp (-(6 / 5 : ℝ) * (w - 2 - 7))) / 6 := by
      calc opI_t393 (plFun_t393 g) (w - 2) / (w - 1)
          ≤ opI_t393 (plFun_t393 g) (w - 2) / 6 := div_le_div_of_nonneg_left hI_nn (by norm_num) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right h1 (by norm_num)
    have heq : (w - 2 - 7) = w - 9 := by ring
    rw [heq] at h2
    linarith

lemma opT_plFun_tail_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    {u : ℝ} (hu : 7 ≤ u) :
    opT_t393 (plFun_t393 g) u ≤
      (plNewTailQ_t393 g : ℝ) * Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by
  unfold opT_t393
  rw [max_eq_left (by linarith : 3 ≤ u)]
  have hint1 := opI_plFun_div_integrable_t393 g hanti hnn (u := u) (by linarith)
  have hint2 : IntegrableOn (fun w => ((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 30)) *
      Real.exp (-(6 / 5 : ℝ) * (w - 9))) (Set.Ioi u) volume :=
    (exp_Ioi_integrable_t393 (c := 6 / 5) (a := u) (b := 9) (by norm_num)).const_mul _
  have hle : (∫ w in Set.Ioi u, opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
      ≤ ∫ w in Set.Ioi u, ((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 30)) *
          Real.exp (-(6 / 5 : ℝ) * (w - 9)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi ?_
    intro w hw
    have hw7 : 7 ≤ w := le_trans hu hw.le
    have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w - 2) :=
      setIntegral_nonneg measurableSet_Ioi (fun v hv =>
        div_nonneg (plFun_nonneg_t393 g hnn v) (by linarith [hv.out, hw7]))
    have h1 := opI_plFun_tail_le_t393 g hanti hnn (x := w - 2) (by linarith)
    have h2 : opI_t393 (plFun_t393 g) (w - 2) / (w - 1)
        ≤ (((plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 5)) * Real.exp (-(6 / 5 : ℝ) * (w - 2 - 7))) / 6 := by
      calc opI_t393 (plFun_t393 g) (w - 2) / (w - 1)
          ≤ opI_t393 (plFun_t393 g) (w - 2) / 6 := div_le_div_of_nonneg_left hI_nn (by norm_num) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right h1 (by norm_num)
    have heq : (w - 2 - 7) = w - 9 := by ring
    rw [heq] at h2
    linarith
  rw [integral_const_mul, exp_Ioi_integral_t393 (by norm_num)] at hle
  have hsplit : -(6 / 5 : ℝ) * (u - 9) = ((6 : ℕ) : ℝ) * (2 / 5 : ℝ) + (-(6 / 5 : ℝ) * (u - 7)) := by
    norm_num; ring
  rw [hsplit, Real.exp_add, Real.exp_nat_mul] at hle
  have hexp6 : Real.exp (2 / 5 : ℝ) ^ 6 ≤ ((59 / 5 : ℚ) : ℝ) := exp_twelve_fifths_ub_t393
  have hCnn : (0 : ℝ) ≤ (plCeffQ_t393 g : ℝ) := by
    have h6 : (6 : ℕ) ∈ Finset.Ico 6 12 := by decide
    have hq : 0 ≤ plCeffQ_t393 g := by
      calc (0 : ℚ) ≤ g ⟨12, by decide⟩ := hnn ⟨12, by decide⟩
        _ ≤ max (g ⟨12, by decide⟩)
              ((if h : (6 : ℕ) < 13 then g ⟨6, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - 6)) := le_max_left _ _
        _ ≤ plCeffQ_t393 g := Finset.le_sup' (f := fun k =>
            max (g ⟨12, by decide⟩) ((if h : k < 13 then g ⟨k, h⟩ else 0) * (671 / 1000 : ℚ) ^ (11 - k))) h6
    exact_mod_cast hq
  refine hle.trans ?_
  have hrew : (plNewTailQ_t393 g : ℝ) =
      (plCeffQ_t393 g : ℝ) * ((59 / 5 : ℚ) : ℝ) / ((6 / 5 : ℝ) ^ 2 * 30) := by
    simp only [plNewTailQ_t393]; push_cast; ring
  rw [hrew]
  have h1 : (plCeffQ_t393 g : ℝ) / ((6 / 5 : ℝ) * 30) *
      (Real.exp (2 / 5 : ℝ) ^ 6 * Real.exp (-(6 / 5 : ℝ) * (u - 7)) / (6 / 5 : ℝ))
      = ((plCeffQ_t393 g : ℝ) * Real.exp (2 / 5 : ℝ) ^ 6 / ((6 / 5 : ℝ) ^ 2 * 30)) *
          Real.exp (-(6 / 5 : ℝ) * (u - 7)) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hexp6 hCnn

lemma opT_plFun_grid_le_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    (k : ℕ) (hk : k ≤ 12) :
    opT_t393 (plFun_t393 g) (3 + (k : ℝ) / 3) ≤ (plStepVecQ_t393 g ⟨k, by omega⟩ : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
  induction m generalizing k with
  | zero =>
    have hk12 : k = 12 := by omega
    subst hk12
    have h7 : (3 : ℝ) + ((12 : ℕ) : ℝ) / 3 = 7 := by norm_num
    rw [h7]
    have h := opT_plFun_tail_le_t393 g hanti hnn (u := 7) le_rfl
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
    simpa [plStepVecQ_t393] using h
  | succ m ih =>
    have hk12 : k < 12 := by omega
    have hih := ih (k + 1) (by omega) (by omega)
    set a : ℝ := 3 + (k : ℝ) / 3
    set b : ℝ := 3 + ((k : ℝ) + 1) / 3
    have ha3 : 3 ≤ a := by simp only [a]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 3 by positivity]
    have hab : a < b := by simp only [a, b]; linarith
    have hint_a := opI_plFun_div_integrable_t393 g hanti hnn ha3
    have hint_b := opI_plFun_div_integrable_t393 g hanti hnn (le_trans ha3 hab.le)
    have hsplit : opT_t393 (plFun_t393 g) a =
        (∫ w in Set.Ioc a b, opI_t393 (plFun_t393 g) (w - 2) / (w - 1)) +
          opT_t393 (plFun_t393 g) b := by
      unfold opT_t393
      rw [max_eq_left ha3, max_eq_left (le_trans ha3 hab.le), ← Set.Ioc_union_Ioi_eq_Ioi hab.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_a.mono_set Set.Ioc_subset_Ioi_self) hint_b]
    have hbin : (∫ w in Set.Ioc a b, opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
        ≤ (linIntQ_t393 (6 + k) (plIMinus2Q_t393 g k) (plIMinus2Q_t393 g (k + 1)) : ℝ) := by
      set ya : ℝ := (plIMinus2Q_t393 g k : ℝ)
      set yb : ℝ := (plIMinus2Q_t393 g (k + 1) : ℝ)
      have hdom_int : IntegrableOn (fun w =>
          (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1)) (Set.Ioc a b) volume := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro w hw; linarith [hw.1]
      have hpt : (∫ w in Set.Ioc a b, opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
          ≤ ∫ w in Set.Ioc a b, (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1) := by
        refine setIntegral_mono_on (hint_a.mono_set Set.Ioc_subset_Ioi_self) hdom_int measurableSet_Ioc ?_
        intro w hw
        apply div_le_div_of_nonneg_right _ (by linarith [hw.1])
        have hanti_v : AntitoneOn (fun v => plFun_t393 g v / v) (Set.Icc (a - 2) (b - 2)) := by
          intro v1 hv1 v2 hv2 hv12
          have hv1p : 0 < v1 := by linarith [hv1.1]
          exact div_le_div₀ (plFun_nonneg_t393 g hnn v1)
            (plFun_antitone_t393 g hanti hnn hv12) hv1p hv12
        have hconv := convex_tail_integral_t393 (φ := fun v => plFun_t393 g v / v)
          (a := a - 2) (b := b - 2) (x := w - 2) (by linarith) ⟨by linarith [hw.1], by linarith [hw.2]⟩
          hanti_v (plFun_div_integrable_t393 g hanti hnn (by linarith))
        have ha2 : a - 2 = 1 + (k : ℝ) / 3 := by simp only [a]; ring
        have hb2 : b - 2 = 1 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
        have hIa : opI_t393 (plFun_t393 g) (a - 2) ≤ ya := by
          rw [ha2]; exact opI_plFun_minus2_le_t393 g hanti hnn k (by omega)
        have hIb : opI_t393 (plFun_t393 g) (b - 2) ≤ yb := by
          rw [hb2]; exact opI_plFun_minus2_le_t393 g hanti hnn (k + 1) (by omega)
        have hsub : b - 2 - (w - 2) = b - w ∧ w - 2 - (a - 2) = w - a ∧ b - 2 - (a - 2) = b - a :=
          ⟨by ring, by ring, by ring⟩
        unfold opI_t393 at hIa hIb ⊢
        rw [hsub.1, hsub.2.1, hsub.2.2] at hconv
        refine hconv.trans ?_
        apply div_le_div_of_nonneg_right _ (by linarith)
        have h1 : (b - w) * (∫ v in Set.Ioi (a - 2), plFun_t393 g v / v) ≤ (b - w) * ya :=
          mul_le_mul_of_nonneg_left hIa (by linarith [hw.2])
        have h2 : (w - a) * (∫ v in Set.Ioi (b - 2), plFun_t393 g v / v) ≤ (w - a) * yb :=
          mul_le_mul_of_nonneg_left hIb (by linarith [hw.1])
        linarith
      refine hpt.trans ?_
      rw [← intervalIntegral.integral_of_le hab.le]
      have hshift : (∫ w in a..b, (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1)) =
          ∫ t in (a - 1)..(b - 1),
            ((((b - 1) - t) * ya + (t - (a - 1)) * yb) / ((b - 1) - (a - 1))) / t := by
        rw [← intervalIntegral.integral_comp_sub_right
          (f := fun t => ((((b - 1) - t) * ya + (t - (a - 1)) * yb) / ((b - 1) - (a - 1))) / t) 1]
        apply intervalIntegral.integral_congr
        intro w _; ring
      rw [hshift, lin_div_integral_t393 (by linarith) (by linarith)]
      have hcoef : ((b - 1) * ya - (a - 1) * yb) / ((b - 1) - (a - 1))
          = ((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb := by
        simp only [a, b]; push_cast; ring
      have hratio : (b - 1) / (a - 1) = (((6 + k : ℕ) : ℝ) + 1) / ((6 + k : ℕ) : ℝ) := by
        have hne : (6 : ℝ) + (k : ℝ) ≠ 0 := by positivity
        simp only [a, b]; push_cast; field_simp [hne]; ring
      rw [hcoef, hratio]
      -- Note: ya ≥ yb ≥ 0 follows from the definition of plIMinus2Q_t393
      have hyb_nn : 0 ≤ yb := by
        have hIb := opI_plFun_minus2_le_t393 g hanti hnn (k + 1) (by omega)
        have hnnI : 0 ≤ opI_t393 (plFun_t393 g) (1 + ((k + 1 : ℕ) : ℝ) / 3) :=
          setIntegral_nonneg measurableSet_Ioi (fun v hv =>
            div_nonneg (plFun_nonneg_t393 g hnn v)
              (by linarith [hv.out, show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 3 by positivity]))
        linarith
      have hya_ge_yb : yb ≤ ya := by
        simp only [ya, yb]
        have hq : plIMinus2Q_t393 g (k + 1) ≤ plIMinus2Q_t393 g k := by
          have hlin_nn : ∀ (j : ℕ) (hj : j < 12), 0 ≤ linIntQ_t393 (9 + j) (g ⟨j, by omega⟩) (g ⟨j + 1, by omega⟩) := by
            intro j hj
            have hgj : g ⟨j + 1, by omega⟩ ≤ g ⟨j, by omega⟩ :=
              hanti (Fin.mk_le_mk.mpr (by omega : j ≤ j + 1))
            have hgj_nn : 0 ≤ g ⟨j + 1, by omega⟩ := hnn _
            have hlog_lb : (1 : ℚ) / (9 + j + 1) ≤ logUbQ_t393 (9 + j) := by
              have hi := cert_logUb_lb_t393 ⟨6 + j, by omega⟩
              have hadd : 3 + (6 + j) = 9 + j := by omega
              have haddQ : (3 : ℚ) + ((6 + j : ℕ) : ℚ) + 1 = 9 + (j : ℚ) + 1 := by push_cast; ring
              simpa [hadd, haddQ] using hi
            unfold linIntQ_t393
            have hcoef_nn : (0 : ℚ) ≤ ((9 + j : ℕ) + 1 : ℚ) * g ⟨j, by omega⟩ - ((9 + j : ℕ) : ℚ) * g ⟨j + 1, by omega⟩ := by
              push_cast; nlinarith
            have hmul : (((9 + j : ℕ) + 1 : ℚ) * g ⟨j, by omega⟩ - ((9 + j : ℕ) : ℚ) * g ⟨j + 1, by omega⟩) *
                ((1 : ℚ) / (9 + j + 1)) ≤
                (((9 + j : ℕ) + 1 : ℚ) * g ⟨j, by omega⟩ - ((9 + j : ℕ) : ℚ) * g ⟨j + 1, by omega⟩) *
                logUbQ_t393 (9 + j) := mul_le_mul_of_nonneg_left hlog_lb hcoef_nn
            have hsimp : (((9 + j : ℕ) + 1 : ℚ) * g ⟨j, by omega⟩ - ((9 + j : ℕ) : ℚ) * g ⟨j + 1, by omega⟩) *
                ((1 : ℚ) / (9 + j + 1)) + (g ⟨j + 1, by omega⟩ - g ⟨j, by omega⟩)
                = (g ⟨j + 1, by omega⟩) / (9 + j + 1) := by
              have hne : ((9 + j : ℕ) + 1 : ℚ) ≠ 0 := by positivity
              push_cast; field_simp [hne]; ring
            have hpos_div : (0 : ℚ) ≤ g ⟨j + 1, by omega⟩ / (9 + j + 1) := by positivity
            linarith
          unfold plIMinus2Q_t393
          by_cases h6 : k + 1 ≤ 6
          · rw [if_pos h6, if_pos (by omega)]
            unfold plI1Q_t393
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 6)]
            have : (0 : ℚ) ≤ g ⟨0, by decide⟩ * logUbQ_t393 (3 + k) :=
              mul_nonneg (hnn _) (by unfold logUbQ_t393; positivity)
            linarith
          · by_cases hk6 : k ≤ 6
            · have hk_eq : k = 6 := by omega
              subst hk_eq
              rw [if_neg (by omega), if_pos (by omega)]
              simp only [plI1Q_t393, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.add_sub_cancel]
              unfold plI3Q_t393
              rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 12)]
              simp only [show (0 : ℕ) < 13 by decide, show (1 : ℕ) < 13 by decide, ↓reduceDIte]
              have := hlin_nn 0 (by omega)
              linarith
            · rw [if_neg h6, if_neg hk6]
              unfold plI3Q_t393
              have hsub : k + 1 - 6 = (k - 6) + 1 := by omega
              rw [hsub, Finset.sum_eq_sum_Ico_succ_bot (by omega : k - 6 < 12)]
              simp only [show k - 6 < 13 by omega, show k - 6 + 1 < 13 by omega, ↓reduceDIte]
              have := hlin_nn (k - 6) (by omega)
              linarith
        exact_mod_cast hq
      have hcoef_nn : 0 ≤ ((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb := by
        push_cast; nlinarith
      have hlog := log_step_ub_t393 (6 + k) (by omega) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hlog hcoef_nn
      have hlin : (linIntQ_t393 (6 + k) (plIMinus2Q_t393 g k) (plIMinus2Q_t393 g (k + 1)) : ℝ)
          = (((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb) * (logUbQ_t393 (6 + k) : ℝ) +
            (yb - ya) := by
        simp only [linIntQ_t393, ya, yb]; push_cast; ring
      linarith
    have hIco : plStepVecQ_t393 g ⟨k, by omega⟩ =
        linIntQ_t393 (6 + k) (plIMinus2Q_t393 g k) (plIMinus2Q_t393 g (k + 1)) +
          plStepVecQ_t393 g ⟨k + 1, by omega⟩ := by
      unfold plStepVecQ_t393
      rw [Finset.sum_eq_sum_Ico_succ_bot hk12]
      ring
    have hb_eq : b = 3 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
    rw [hb_eq] at hbin
    rw [hsplit, hb_eq]
    have hIcoR : (plStepVecQ_t393 g ⟨k, by omega⟩ : ℝ) =
        (linIntQ_t393 (6 + k) (plIMinus2Q_t393 g k) (plIMinus2Q_t393 g (k + 1)) : ℝ) +
          (plStepVecQ_t393 g ⟨k + 1, by omega⟩ : ℝ) := by
      exact_mod_cast hIco
    linarith

lemma opT_plFun_le_plFun_stepQ_t393 (g : Fin 13 → ℚ) (hanti : Antitone g) (hnn : ∀ k, 0 ≤ g k)
    (u : ℝ) :
    opT_t393 (plFun_t393 g) u ≤ plFun_t393 (plStepVecQ_t393 g) u := by
  by_cases hu3 : u ≤ 3
  · rw [plFun_of_le_three_t393 _ hu3]
    have hmax : opT_t393 (plFun_t393 g) u = opT_t393 (plFun_t393 g) (3 + ((0 : ℕ) : ℝ) / 3) := by
      unfold opT_t393; rw [max_eq_right hu3]; norm_num
    rw [hmax]
    exact opT_plFun_grid_le_t393 g hanti hnn 0 (by omega)
  · by_cases hu7 : 7 ≤ u
    · rw [plFun_of_ge_seven_t393 _ hu7]
      have h12 : plStepVecQ_t393 g ⟨12, by decide⟩ = plNewTailQ_t393 g := by
        simp [plStepVecQ_t393]
      rw [h12]
      exact opT_plFun_tail_le_t393 g hanti hnn hu7
    · set k := Nat.floor (3 * (u - 3))
      have hk12 : k < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      set a : ℝ := 3 + (k : ℝ) / 3
      set b : ℝ := 3 + ((k : ℝ) + 1) / 3
      have hklo : a ≤ u := by simp only [a]; linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
      have hkhi : u ≤ b := by simp only [b]; linarith [Nat.lt_floor_add_one (3 * (u - 3))]
      have ha3 : 3 ≤ a := by simp only [a]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 3 by positivity]
      have hab : a < b := by simp only [a, b]; linarith
      have hanti_w : AntitoneOn (fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1)) (Set.Icc a b) := by
        intro w1 hw1 w2 hw2 hw12
        have h1 : 0 < w1 - 2 := by linarith [hw1.1]
        have h2 : 0 < w2 - 2 := by linarith [hw2.1]
        have hI_le := opI_plFun_antitone_t393 g hanti hnn h1 h2 (by linarith)
        have hI_nn : 0 ≤ opI_t393 (plFun_t393 g) (w2 - 2) :=
          setIntegral_nonneg measurableSet_Ioi (fun v hv =>
            div_nonneg (plFun_nonneg_t393 g hnn v) (lt_trans h2 hv).le)
        exact div_le_div₀ (le_trans hI_nn hI_le) hI_le (by linarith [hw1.1]) (by linarith)
      have hconv := convex_tail_integral_t393
        (φ := fun w => opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
        hab ⟨hklo, hkhi⟩ hanti_w (opI_plFun_div_integrable_t393 g hanti hnn ha3)
      have hu_eq : opT_t393 (plFun_t393 g) u =
          ∫ w in Set.Ioi u, opI_t393 (plFun_t393 g) (w - 2) / (w - 1) := by
        unfold opT_t393; rw [max_eq_left (by linarith)]
      have ha_eq : (∫ w in Set.Ioi a, opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
          = opT_t393 (plFun_t393 g) a := by unfold opT_t393; rw [max_eq_left ha3]
      have hb_eq : (∫ w in Set.Ioi b, opI_t393 (plFun_t393 g) (w - 2) / (w - 1))
          = opT_t393 (plFun_t393 g) b := by unfold opT_t393; rw [max_eq_left (le_trans ha3 hab.le)]
      have hconv' : opT_t393 (plFun_t393 g) u ≤
          ((b - u) * opT_t393 (plFun_t393 g) a + (u - a) * opT_t393 (plFun_t393 g) b) / (b - a) := by
        rw [hu_eq, ← ha_eq, ← hb_eq]; exact hconv
      have hTa := opT_plFun_grid_le_t393 g hanti hnn k (by omega)
      have hTb : opT_t393 (plFun_t393 g) b ≤ (plStepVecQ_t393 g ⟨k + 1, by omega⟩ : ℝ) := by
        have : b = 3 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
        rw [this]; exact opT_plFun_grid_le_t393 g hanti hnn (k + 1) (by omega)
      rw [plFun_on_bin_t393 (plStepVecQ_t393 g) k hk12 hklo hkhi]
      refine hconv'.trans ?_
      have h1 : (b - u) * opT_t393 (plFun_t393 g) a ≤ (b - u) * (plStepVecQ_t393 g ⟨k, by omega⟩ : ℝ) :=
        mul_le_mul_of_nonneg_left hTa (by linarith)
      have h2 : (u - a) * opT_t393 (plFun_t393 g) b ≤ (u - a) * (plStepVecQ_t393 g ⟨k + 1, by omega⟩ : ℝ) :=
        mul_le_mul_of_nonneg_left hTb (by linarith)
      have h3 : ((b - u) * opT_t393 (plFun_t393 g) a + (u - a) * opT_t393 (plFun_t393 g) b) / (b - a)
          ≤ ((b - u) * (plStepVecQ_t393 g ⟨k, by omega⟩ : ℝ) +
              (u - a) * (plStepVecQ_t393 g ⟨k + 1, by omega⟩ : ℝ)) / (b - a) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      refine h3.trans_eq ?_
      simp only [a, b]; ring

lemma opI_g0_eq_t393 {x : ℝ} (hx0 : 0 < x) :
    opI_t393 g0_t393 x =
      if x < 3 then (1 / 2 : ℝ) * (3 * Real.log (3 / x) - (3 - x)) else 0 := by
  unfold opI_t393 g0_t393
  by_cases hx3 : x < 3
  · rw [if_pos hx3]
    have hsplit : (∫ v in Set.Ioi x, (if v < 3 then (3 - v) / 2 else 0) / v)
        = (∫ v in Set.Ioc x 3, (if v < 3 then (3 - v) / 2 else 0) / v) +
          (∫ v in Set.Ioi (3 : ℝ), (if v < 3 then (3 - v) / 2 else 0) / v) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hx3.le]
      refine setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi ?_ ?_
      · have hcongr : Set.EqOn (fun v => (if v < 3 then (3 - v) / 2 else 0) / v)
            (fun v => (3 - v) / 2 / v) (Set.Ioo x 3) := by
          intro v hv; dsimp only; rw [if_pos hv.2]
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        refine (ContinuousOn.integrableOn_Icc (f := fun v => (3 - v) / 2 / v) ?_).mono_set
            Set.Ioo_subset_Icc_self |>.congr_fun hcongr.symm measurableSet_Ioo
        apply ContinuousOn.div (by fun_prop) continuousOn_id
        intro v hv; dsimp only [id_eq]; exact ne_of_gt (by linarith [hv.1])
      · have hzero : Set.EqOn (fun v => (if v < 3 then (3 - v) / 2 else 0) / v)
            (fun _ => (0 : ℝ)) (Set.Ioi (3 : ℝ)) := by
          intro v hv; dsimp only; rw [if_neg (by linarith [hv.out]), zero_div]
        exact (integrableOn_zero).congr_fun hzero.symm measurableSet_Ioi
    rw [hsplit]
    have htail : (∫ v in Set.Ioi (3 : ℝ), (if v < 3 then (3 - v) / 2 else 0) / v) = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]
      intro v hv; rw [if_neg (by linarith [hv.out]), zero_div]
    rw [htail, add_zero, integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ v in Set.Ioo x 3, (if v < 3 then (3 - v) / 2 else 0) / v)
        = ∫ v in Set.Ioo x 3, ((3 - v) / 2) / v := by
      refine setIntegral_congr_fun measurableSet_Ioo ?_
      intro v hv; dsimp only; rw [if_pos hv.2]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx3.le]
    let F : ℝ → ℝ := fun v => (1 / 2 : ℝ) * (3 * Real.log v - v)
    have hderiv : ∀ v ∈ Set.uIcc x 3, HasDerivAt F (((3 - v) / 2) / v) v := by
      intro v hv
      rw [Set.uIcc_of_le hx3.le] at hv
      have hv0 : v ≠ 0 := ne_of_gt (by linarith [hv.1])
      have h1 : HasDerivAt (fun y : ℝ => 3 * Real.log y - y) (3 * v⁻¹ - 1) v := by
        simpa using ((Real.hasDerivAt_log hv0).const_mul 3).sub (hasDerivAt_id v)
      have h2 := h1.const_mul (1 / 2 : ℝ)
      convert h2 using 1
      field_simp [hv0]; ring
    have hint : IntervalIntegrable (fun v => ((3 - v) / 2) / v) volume x 3 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx3.le]
      apply ContinuousOn.div (by fun_prop) continuousOn_id
      intro v hv; dsimp only [id_eq]; exact ne_of_gt (by linarith [hv.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    rw [Real.log_div (by norm_num) hx0.ne']
    ring
  · rw [if_neg hx3, setIntegral_eq_zero_of_forall_eq_zero]
    intro v hv; rw [if_neg (by linarith [hv.out]), zero_div]

lemma opI_g0_grid_le_t393 (m : ℕ) :
    opI_t393 g0_t393 (1 + (m : ℝ) / 3) ≤ (i0UbQ_t393 m : ℝ) := by
  rw [opI_g0_eq_t393 (by positivity)]
  unfold i0UbQ_t393
  by_cases hm : 6 ≤ m
  · have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [if_pos hm, if_neg (by linarith)]
    simp
  · have hm6 : m < 6 := by omega
    have hm6R : (m : ℝ) < 6 := by exact_mod_cast hm6
    rw [if_neg hm, if_pos (by linarith)]
    have hlog : Real.log (3 / (1 + (m : ℝ) / 3))
        = ∑ j ∈ Finset.Ico (3 + m) 9, Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
      have htel : ∀ a b : ℕ, 0 < a → a ≤ b →
          ∑ j ∈ Finset.Ico a b, Real.log (((j : ℝ) + 1) / (j : ℝ)) = Real.log ((b : ℝ) / (a : ℝ)) := by
        intro a b ha hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero =>
          have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
          simp [div_self haR.ne']
        | succ d ih =>
          rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
          have had : (0 : ℝ) < ((a + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + d)
          have had1 : (0 : ℝ) < ((a + d : ℕ) : ℝ) + 1 := by positivity
          have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
          rw [← Real.log_mul (div_pos had haR).ne' (div_pos had1 had).ne']
          congr 1; push_cast; field_simp [had.ne', haR.ne']
      rw [htel (3 + m) 9 (by omega) (by omega)]
      have hne : (3 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      congr 1; push_cast; field_simp [hne]; ring
    rw [hlog]
    have hsum_le : ∑ j ∈ Finset.Ico (3 + m) 9, Real.log (((j : ℝ) + 1) / (j : ℝ))
        ≤ ∑ j ∈ Finset.Ico (3 + m) 9, (logUbQ_t393 j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact log_step_ub_t393 j (by have := (Finset.mem_Ico.mp hj).1; omega) (by have := (Finset.mem_Ico.mp hj).2; omega)
    push_cast
    linarith

lemma opT_g0_le_plFun_g1_t393 (u : ℝ) :
    opT_t393 g0_t393 u ≤ plFun_t393 g1Q_t393 u := by
  refine (?_ : opT_t393 g0_t393 u ≤ plFun_t393 g1StepQ_t393 u).trans
    (plFun_mono_vec_t393 g1StepQ_t393 g1Q_t393 cert_g1_t393 u)
  have hI0_zero : ∀ w : ℝ, 5 ≤ w → opI_t393 g0_t393 (w - 2) = 0 := by
    intro w hw
    rw [opI_g0_eq_t393 (by linarith), if_neg (by linarith)]
  have hI0_nn : ∀ x : ℝ, 0 < x → 0 ≤ opI_t393 g0_t393 x := by
    intro x hx
    unfold opI_t393 g0_t393
    refine setIntegral_nonneg measurableSet_Ioi (fun v hv => ?_)
    split_ifs with h
    · exact div_nonneg (by linarith) (lt_trans hx hv).le
    · exact div_nonneg le_rfl (lt_trans hx hv).le
  have hI0_anti : AntitoneOn (opI_t393 g0_t393) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx.out
    have hy0 : 0 < y := hy.out
    rw [opI_g0_eq_t393 hx0, opI_g0_eq_t393 hy0]
    split_ifs with hy3 hx3
    · have h1 : 3 * Real.log (3 / y) - (3 - y) ≤ 3 * Real.log (3 / x) - (3 - x) := by
        have hsub : 3 * Real.log (3 / x) - (3 - x) - (3 * Real.log (3 / y) - (3 - y))
            = 3 * Real.log (y / x) - (y - x) := by
          rw [Real.log_div (by norm_num) hx0.ne', Real.log_div (by norm_num) hy0.ne',
            Real.log_div hy0.ne' hx0.ne']
          ring
        have hlog_lb : (y - x) / y ≤ Real.log (y / x) := by
          have h := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hx0)
          have heq : 1 - (y / x)⁻¹ = (y - x) / y := by field_simp [hx0.ne', hy0.ne']
          rwa [heq] at h
        have h3y : (y - x) ≤ 3 * ((y - x) / y) := by
          have h1 : (y - x) * y ≤ 3 * (y - x) := by nlinarith
          have h2 : 3 * ((y - x) / y) = 3 * (y - x) / y := by ring
          rw [h2, le_div_iff₀ hy0]; exact h1
        linarith
      linarith
    · exfalso; linarith
    · have := hI0_nn x hx0; rw [opI_g0_eq_t393 hx0, if_pos hx3] at this; exact this
    · exact le_rfl
  have hI0_div_int : ∀ u0 : ℝ, 3 ≤ u0 →
      IntegrableOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (Set.Ioi u0) volume := by
    intro u0 hu0
    have hanti_all : AntitoneOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (Set.Ioi 2) := by
      intro w1 hw1 w2 hw2 hw12
      exact div_le_div₀ (hI0_nn (w1 - 2) (by linarith [Set.mem_Ioi.mp hw1]))
        (hI0_anti (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hw1]))
          (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hw2])) (by linarith))
        (by linarith [Set.mem_Ioi.mp hw1]) (by linarith)
    have hm : AEStronglyMeasurable (fun w => opI_t393 g0_t393 (w - 2) / (w - 1))
        (volume.restrict (Set.Ioi u0)) := by
      let f' : ℝ → ℝ := fun w => if u0 < w then opI_t393 g0_t393 (w - 2) / (w - 1) else opI_t393 g0_t393 (u0 - 2) / (u0 - 1)
      have hf'_anti : Antitone f' := by
        intro w1 w2 hw12
        simp only [f']
        split_ifs with h1 h2
        · exact hanti_all (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hw12
        · exfalso; linarith
        · exact hanti_all (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
        · exact le_rfl
      have heq : f' =ᵐ[volume.restrict (Set.Ioi u0)] fun w => opI_t393 g0_t393 (w - 2) / (w - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        simp only [f', ite_eq_left_iff, not_lt]
        intro h; exact absurd hw.out (not_lt.mpr h)
      exact hf'_anti.measurable.aestronglyMeasurable.restrict.congr heq
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left u0 5)]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.of_bound (by simp)
        (hm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
        (opI_t393 g0_t393 1 / 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hw2 : 1 < w - 2 := by linarith [hw.1, hu0]
      have hnnw : 0 ≤ opI_t393 g0_t393 (w - 2) / (w - 1) :=
        div_nonneg (hI0_nn (w - 2) (by linarith)) (by linarith [hw.1, hu0])
      rw [Real.norm_of_nonneg hnnw]
      exact div_le_div₀ (hI0_nn 1 (by norm_num))
        (hI0_anti (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hw2.le)
        (by norm_num) (by linarith [hw.1, hu0])
    · have hzero : Set.EqOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (fun _ => 0) (Set.Ioi (max u0 5)) := by
        intro w hw; dsimp only; rw [hI0_zero w (le_trans (le_max_right u0 5) hw.le), zero_div]
      exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
  have hgrid : ∀ (k : ℕ) (hk : k ≤ 12), opT_t393 g0_t393 (3 + (k : ℝ) / 3) ≤ (g1StepQ_t393 ⟨k, by omega⟩ : ℝ) := by
    intro k hk
    obtain ⟨m, hm⟩ : ∃ m, k + m = 12 := ⟨12 - k, by omega⟩
    induction m generalizing k with
    | zero =>
      have hk12 : k = 12 := by omega
      subst hk12
      unfold opT_t393 g1StepQ_t393
      rw [max_eq_left (by norm_num), setIntegral_eq_zero_of_forall_eq_zero]
      · simp
      · intro w hw; rw [hI0_zero w (by linarith [hw.out]), zero_div]
    | succ m ih =>
      have hk12 : k < 12 := by omega
      have hih := ih (k + 1) (by omega) (by omega)
      set a : ℝ := 3 + (k : ℝ) / 3
      set b : ℝ := 3 + ((k : ℝ) + 1) / 3
      have ha3 : 3 ≤ a := by simp only [a]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 3 by positivity]
      have hab : a < b := by simp only [a, b]; linarith
      have hint_a := hI0_div_int a ha3
      have hint_b := hI0_div_int b (le_trans ha3 hab.le)
      have hsplit : opT_t393 g0_t393 a =
          (∫ w in Set.Ioc a b, opI_t393 g0_t393 (w - 2) / (w - 1)) + opT_t393 g0_t393 b := by
        unfold opT_t393
        rw [max_eq_left ha3, max_eq_left (le_trans ha3 hab.le), ← Set.Ioc_union_Ioi_eq_Ioi hab.le,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_a.mono_set Set.Ioc_subset_Ioi_self) hint_b]
      have hbin : (∫ w in Set.Ioc a b, opI_t393 g0_t393 (w - 2) / (w - 1))
          ≤ (linIntQ_t393 (6 + k) (i0UbQ_t393 k) (i0UbQ_t393 (k + 1)) : ℝ) := by
        set ya : ℝ := (i0UbQ_t393 k : ℝ)
        set yb : ℝ := (i0UbQ_t393 (k + 1) : ℝ)
        have hdom_int : IntegrableOn (fun w =>
            (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1)) (Set.Ioc a b) volume := by
          refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro w hw; linarith [hw.1]
        have hpt : (∫ w in Set.Ioc a b, opI_t393 g0_t393 (w - 2) / (w - 1))
            ≤ ∫ w in Set.Ioc a b, (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1) := by
          refine setIntegral_mono_on (hint_a.mono_set Set.Ioc_subset_Ioi_self) hdom_int measurableSet_Ioc ?_
          intro w hw
          apply div_le_div_of_nonneg_right _ (by linarith [hw.1])
          have hanti_v : AntitoneOn (fun v => g0_t393 v / v) (Set.Icc (a - 2) (b - 2)) := by
            intro v1 hv1 v2 hv2 hv12
            have hv1p : 0 < v1 := by linarith [hv1.1]
            have hg0_anti : g0_t393 v2 ≤ g0_t393 v1 := by
              unfold g0_t393; split_ifs <;> linarith
            have hg0_nn : 0 ≤ g0_t393 v1 := by unfold g0_t393; split_ifs <;> linarith
            exact div_le_div₀ hg0_nn hg0_anti hv1p hv12
          have hint_g0 : IntegrableOn (fun v => g0_t393 v / v) (Set.Ioi (a - 2)) volume := by
            rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left (a - 2) 3)]
            refine IntegrableOn.union ?_ ?_
            · have hm : Measurable (fun v => g0_t393 v / v) := by
                have hanti : Antitone g0_t393 := by
                  intro x y hxy; unfold g0_t393; split_ifs <;> linarith
                exact hanti.measurable.div measurable_id
              refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable.restrict (3 / 2 / (a - 2)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
              have hv0 : 0 < v := by linarith [hv.1]
              have hnnv : 0 ≤ g0_t393 v / v := by unfold g0_t393; split_ifs <;> positivity
              rw [Real.norm_of_nonneg hnnv]
              have hle : g0_t393 v ≤ 3 / 2 := by unfold g0_t393; split_ifs <;> linarith
              exact div_le_div₀ (by norm_num) hle (by linarith) hv.1.le
            · have hzero : Set.EqOn (fun v => g0_t393 v / v) (fun _ => 0) (Set.Ioi (max (a - 2) 3)) := by
                intro v hv; dsimp only; unfold g0_t393; rw [if_neg (by linarith [le_max_right (a - 2) 3, Set.mem_Ioi.mp hv]), zero_div]
              exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
          have hconv := convex_tail_integral_t393 (φ := fun v => g0_t393 v / v)
            (a := a - 2) (b := b - 2) (x := w - 2) (by linarith) ⟨by linarith [hw.1], by linarith [hw.2]⟩
            hanti_v hint_g0
          have ha2 : a - 2 = 1 + (k : ℝ) / 3 := by simp only [a]; ring
          have hb2 : b - 2 = 1 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
          have hIa : opI_t393 g0_t393 (a - 2) ≤ ya := by rw [ha2]; exact opI_g0_grid_le_t393 k
          have hIb : opI_t393 g0_t393 (b - 2) ≤ yb := by rw [hb2]; exact opI_g0_grid_le_t393 (k + 1)
          have hsub : b - 2 - (w - 2) = b - w ∧ w - 2 - (a - 2) = w - a ∧ b - 2 - (a - 2) = b - a := by
            constructor <;> [ring; constructor <;> ring]
          unfold opI_t393 at hIa hIb ⊢
          rw [hsub.1, hsub.2.1, hsub.2.2] at hconv
          refine hconv.trans ?_
          apply div_le_div_of_nonneg_right _ (by linarith)
          have h1 := mul_le_mul_of_nonneg_left hIa (by linarith [hw.2] : 0 ≤ b - w)
          have h2 := mul_le_mul_of_nonneg_left hIb (by linarith [hw.1] : 0 ≤ w - a)
          linarith
        refine hpt.trans ?_
        rw [← intervalIntegral.integral_of_le hab.le]
        have hshift : (∫ w in a..b, (((b - w) * ya + (w - a) * yb) / (b - a)) / (w - 1)) =
            ∫ t in (a - 1)..(b - 1),
              ((((b - 1) - t) * ya + (t - (a - 1)) * yb) / ((b - 1) - (a - 1))) / t := by
          rw [← intervalIntegral.integral_comp_sub_right
            (f := fun t => ((((b - 1) - t) * ya + (t - (a - 1)) * yb) / ((b - 1) - (a - 1))) / t) 1]
          apply intervalIntegral.integral_congr
          intro w _; ring
        rw [hshift, lin_div_integral_t393 (by linarith) (by linarith)]
        have hcoef : ((b - 1) * ya - (a - 1) * yb) / ((b - 1) - (a - 1))
            = ((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb := by
          simp only [a, b]; push_cast; ring
        have hratio : (b - 1) / (a - 1) = (((6 + k : ℕ) : ℝ) + 1) / ((6 + k : ℕ) : ℝ) := by
          have hne : (6 : ℝ) + (k : ℝ) ≠ 0 := by positivity
          simp only [a, b]; push_cast; field_simp [hne]; ring
        rw [hcoef, hratio]
        have hcoef_nn : 0 ≤ ((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb := by
          simp only [ya, yb]
          exact_mod_cast cert_i0_coef_nn_t393 ⟨k, hk12⟩
        have hlog := log_step_ub_t393 (6 + k) (by omega) (by omega)
        have hmul := mul_le_mul_of_nonneg_left hlog hcoef_nn
        have hlin : (linIntQ_t393 (6 + k) (i0UbQ_t393 k) (i0UbQ_t393 (k + 1)) : ℝ)
            = (((6 + k + 1 : ℕ) : ℝ) * ya - ((6 + k : ℕ) : ℝ) * yb) * (logUbQ_t393 (6 + k) : ℝ) +
              (yb - ya) := by
          simp only [linIntQ_t393, ya, yb]; push_cast; ring
        linarith
      have hIco : g1StepQ_t393 ⟨k, by omega⟩ =
          linIntQ_t393 (6 + k) (i0UbQ_t393 k) (i0UbQ_t393 (k + 1)) + g1StepQ_t393 ⟨k + 1, by omega⟩ := by
        unfold g1StepQ_t393
        rw [Finset.sum_eq_sum_Ico_succ_bot hk12]
      have hb_eq : b = 3 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
      rw [hb_eq] at hbin
      rw [hsplit, hb_eq]
      have hIcoR : (g1StepQ_t393 ⟨k, by omega⟩ : ℝ) =
          (linIntQ_t393 (6 + k) (i0UbQ_t393 k) (i0UbQ_t393 (k + 1)) : ℝ) +
            (g1StepQ_t393 ⟨k + 1, by omega⟩ : ℝ) := by exact_mod_cast hIco
      linarith
  by_cases hu3 : u ≤ 3
  · rw [plFun_of_le_three_t393 _ hu3]
    have hmax : opT_t393 g0_t393 u = opT_t393 g0_t393 (3 + ((0 : ℕ) : ℝ) / 3) := by
      unfold opT_t393; rw [max_eq_right hu3]; norm_num
    rw [hmax]; exact hgrid 0 (by omega)
  · by_cases hu7 : 7 ≤ u
    · rw [plFun_of_ge_seven_t393 _ hu7]
      have h12 : (g1StepQ_t393 ⟨12, by decide⟩ : ℝ) = 0 := by simp [g1StepQ_t393]
      rw [h12, zero_mul]
      unfold opT_t393
      rw [max_eq_left (by linarith), setIntegral_eq_zero_of_forall_eq_zero]
      intro w hw; rw [hI0_zero w (by linarith [hw.out]), zero_div]
    · set k := Nat.floor (3 * (u - 3))
      have hk12 : k < 12 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      set a : ℝ := 3 + (k : ℝ) / 3
      set b : ℝ := 3 + ((k : ℝ) + 1) / 3
      have hklo : a ≤ u := by simp only [a]; linarith [Nat.floor_le (by linarith : 0 ≤ 3 * (u - 3))]
      have hkhi : u ≤ b := by simp only [b]; linarith [Nat.lt_floor_add_one (3 * (u - 3))]
      have ha3 : 3 ≤ a := by simp only [a]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 3 by positivity]
      have hab : a < b := by simp only [a, b]; linarith
      have hanti_w : AntitoneOn (fun w => opI_t393 g0_t393 (w - 2) / (w - 1)) (Set.Icc a b) := by
        intro w1 hw1 w2 hw2 hw12
        exact div_le_div₀ (hI0_nn (w1 - 2) (by linarith [hw1.1, ha3]))
          (hI0_anti (Set.mem_Ioi.mpr (by linarith [hw1.1, ha3]))
            (Set.mem_Ioi.mpr (by linarith [hw2.1, ha3])) (by linarith))
          (by linarith [hw1.1, ha3]) (by linarith)
      have hconv := convex_tail_integral_t393
        (φ := fun w => opI_t393 g0_t393 (w - 2) / (w - 1))
        hab ⟨hklo, hkhi⟩ hanti_w (hI0_div_int a ha3)
      have hu_eq : opT_t393 g0_t393 u =
          ∫ w in Set.Ioi u, opI_t393 g0_t393 (w - 2) / (w - 1) := by
        unfold opT_t393; rw [max_eq_left (by linarith)]
      have ha_eq : (∫ w in Set.Ioi a, opI_t393 g0_t393 (w - 2) / (w - 1))
          = opT_t393 g0_t393 a := by unfold opT_t393; rw [max_eq_left ha3]
      have hb_eq : (∫ w in Set.Ioi b, opI_t393 g0_t393 (w - 2) / (w - 1))
          = opT_t393 g0_t393 b := by unfold opT_t393; rw [max_eq_left (le_trans ha3 hab.le)]
      have hconv' : opT_t393 g0_t393 u ≤
          ((b - u) * opT_t393 g0_t393 a + (u - a) * opT_t393 g0_t393 b) / (b - a) := by
        rw [hu_eq, ← ha_eq, ← hb_eq]; exact hconv
      have hTa := hgrid k (by omega)
      have hTb : opT_t393 g0_t393 b ≤ (g1StepQ_t393 ⟨k + 1, by omega⟩ : ℝ) := by
        have : b = 3 + ((k + 1 : ℕ) : ℝ) / 3 := by simp only [b]; push_cast; ring
        rw [this]; exact hgrid (k + 1) (by omega)
      rw [plFun_on_bin_t393 g1StepQ_t393 k hk12 hklo hkhi]
      refine hconv'.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hTa (by linarith : 0 ≤ b - u)
      have h2 := mul_le_mul_of_nonneg_left hTb (by linarith : 0 ≤ u - a)
      have h3 : ((b - u) * opT_t393 g0_t393 a + (u - a) * opT_t393 g0_t393 b) / (b - a)
          ≤ ((b - u) * (g1StepQ_t393 ⟨k, by omega⟩ : ℝ) +
              (u - a) * (g1StepQ_t393 ⟨k + 1, by omega⟩ : ℝ)) / (b - a) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      refine h3.trans_eq ?_
      simp only [a, b]; ring

/-! ### Section 3: Discrete Abel summation for prime weights -/

lemma sum_by_parts_fwd_t393 (a y : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, a i * y (i + 1) =
      y 0 * (∑ i ∈ Finset.range m, a i) +
      ∑ j ∈ Finset.range m, (y (j + 1) - y j) *
        (∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have hfilt_last : (Finset.range (m + 1)).filter (fun i => m ≤ i) = {m} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt_last, Finset.sum_singleton]
    have hfilt_step : ∀ j ∈ Finset.range m,
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i => j ≤ i), a i =
          (∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i) + a m := by
      intro j hj
      have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
      have heq : (Finset.range (m + 1)).filter (fun i => j ≤ i) =
          insert m ((Finset.range m).filter (fun i => j ≤ i)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp)]
      ring
    have hsum_step : ∑ j ∈ Finset.range m, (y (j + 1) - y j) *
          (∑ i ∈ (Finset.range (m + 1)).filter (fun i => j ≤ i), a i)
        = (∑ j ∈ Finset.range m, (y (j + 1) - y j) *
            (∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i)) +
          (∑ j ∈ Finset.range m, (y (j + 1) - y j)) * a m := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfilt_step j hj]; ring
    have htel : ∑ j ∈ Finset.range m, (y (j + 1) - y j) = y m - y 0 :=
      Finset.sum_range_sub y m
    rw [hsum_step, htel]
    ring

lemma sum_by_parts_bwd_t393 (y h : ℕ → ℝ) (m : ℕ) :
    y 0 * h 0 + ∑ j ∈ Finset.range m, (y (j + 1) - y j) * h (j + 1) =
      y m * h (m + 1) + ∑ j ∈ Finset.range (m + 1), y j * (h j - h (j + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ (f := fun j => y j * (h j - h (j + 1))) (m + 1)]
    ring

open Classical in
lemma window_sum_le_t393 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ}
    {g : ℕ → ℝ} (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz : z' ≤ Real.sqrt D) :
    ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), g q ≤
      Real.log (Real.log z' / Real.log w) + K / Real.log w := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith : (1 : ℝ) < w)
  have hratio : 0 < Real.log z' / Real.log w :=
    div_pos (Real.log_pos (by linarith : (1 : ℝ) < z')) hlw
  have hB : 0 < 1 + K / Real.log w := by have := div_pos hK hlw; linarith
  have hfact : ∀ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
      (1 - g q)⁻¹ ≠ 0 ∧ 0 < (1 - g q)⁻¹ := by
    intro q hq
    have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
    have h1g : 0 < 1 - g q := by have := (hg q hqP).2; linarith
    exact ⟨inv_ne_zero (by linarith), inv_pos.mpr h1g⟩
  have hstep1 : ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), g q ≤
      ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), Real.log ((1 - g q)⁻¹) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
    have h1g : 0 < 1 - g q := by have := (hg q hqP).2; linarith
    have hle : (1 : ℝ) - g q ≤ Real.exp (-(g q)) := by linarith [Real.add_one_le_exp (-(g q))]
    have h2 : Real.log (1 - g q) ≤ -(g q) := by
      have h3 := Real.log_le_log h1g hle; rwa [Real.log_exp] at h3
    rw [Real.log_inv]; linarith
  have hstep2 : ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), Real.log ((1 - g q)⁻¹)
      = Real.log (∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹) := by
    rw [← Real.log_prod (fun q hq => (hfact q hq).1)]
  have hstep3 : Real.log (∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹)
      ≤ Real.log (Real.log z' / Real.log w * (1 + K / Real.log w)) :=
    Real.log_le_log (Finset.prod_pos (fun q hq => (hfact q hq).2)) (hA w z' hw hwz hz)
  have hstep4 := Real.log_mul hratio.ne' hB.ne'
  have hstep5 : Real.log (1 + K / Real.log w) ≤ K / Real.log w := by
    have := Real.log_le_sub_one_of_pos hB; linarith
  linarith

open Classical in
lemma abel_sum_g_le_t393 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M b : ℝ} (hM : Real.log 2 ≤ M) (hbpos : 0 < b) (hMb : M < Real.log b) (hb : b ≤ Real.sqrt D)
    {Ψ : ℝ → ℝ} (hΨ_nn : ∀ t ∈ Set.Icc M (Real.log b), 0 ≤ Ψ t)
    (hΨ_mono : MonotoneOn Ψ (Set.Icc M (Real.log b))) :
    ∑ p ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b), g p * Ψ (Real.log (p : ℝ))
      ≤ (1 + K / M) * (∫ t in M..(Real.log b), Ψ t / t) + (K / M) * Ψ (Real.log b) := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hexpM2 : 2 ≤ Real.exp M := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr hM
  have hexpM_lt_b : Real.exp M < b := by
    calc Real.exp M < Real.exp (Real.log b) := Real.exp_lt_exp.mpr hMb
      _ = b := Real.exp_log hbpos
  set S : Finset ℕ := PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < b) with hSdef
  set m : ℕ := S.card with hmdef
  have hint_all : IntervalIntegrable (fun t => Ψ t / t) volume M (Real.log b) := by
    have h1 : IntervalIntegrable Ψ volume M (Real.log b) := by
      have hmono' : MonotoneOn Ψ (Set.uIcc M (Real.log b)) := by
        rw [Set.uIcc_of_le hMb.le]; exact hΨ_mono
      exact hmono'.intervalIntegrable
    have h2 : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc M (Real.log b)) := by
      rw [Set.uIcc_of_le hMb.le]
      exact continuousOn_id.inv₀ (fun t ht => by linarith [ht.1])
    have h3 : (fun t => Ψ t / t) = fun t => Ψ t * t⁻¹ := by ext t; ring
    rw [h3]
    exact h1.mul_continuousOn h2
  by_cases hm0 : m = 0
  · have hSemp : S = ∅ := Finset.card_eq_zero.mp hm0
    rw [hSemp, Finset.sum_empty]
    have hint_nn : 0 ≤ ∫ t in M..(Real.log b), Ψ t / t := by
      apply intervalIntegral.integral_nonneg hMb.le
      intro t ht
      exact div_nonneg (hΨ_nn t ht) (by linarith [ht.1])
    have hKM : 0 ≤ K / M := div_nonneg hK.le hMpos.le
    have hΨb : 0 ≤ Ψ (Real.log b) := hΨ_nn (Real.log b) ⟨hMb.le, le_rfl⟩
    nlinarith
  · let e : Fin m ↪o ℕ := S.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin m, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
    have he_PP : ∀ i : Fin m, e i ∈ PP := fun i => (Finset.mem_filter.mp (he_mem i)).1
    have he_lo : ∀ i : Fin m, Real.exp M ≤ (e i : ℝ) := fun i => (Finset.mem_filter.mp (he_mem i)).2.1
    have he_hi : ∀ i : Fin m, (e i : ℝ) < b := fun i => (Finset.mem_filter.mp (he_mem i)).2.2
    have he_pos : ∀ i : Fin m, (0 : ℝ) < (e i : ℝ) := fun i => lt_of_lt_of_le (Real.exp_pos M) (he_lo i)
    let t : ℕ → ℝ := fun k =>
      if k = 0 then M
      else if h : k - 1 < m then Real.log (e ⟨k - 1, h⟩ : ℝ)
      else Real.log b
    have ht_mem : ∀ k ≤ m + 1, t k ∈ Set.Icc M (Real.log b) := by
      intro k hk
      simp only [t]
      split_ifs with h0 h1
      · exact ⟨le_rfl, hMb.le⟩
      · refine ⟨?_, ?_⟩
        · have := Real.log_le_log (Real.exp_pos M) (he_lo ⟨k - 1, h1⟩)
          rwa [Real.log_exp] at this
        · exact (Real.log_lt_log (he_pos ⟨k - 1, h1⟩) (he_hi ⟨k - 1, h1⟩)).le
      · exact ⟨hMb.le, le_rfl⟩
    have ht_mono : ∀ k ≤ m, t k ≤ t (k + 1) := by
      intro k hk
      simp only [t]
      by_cases hk0 : k = 0
      · subst hk0
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, hmpos,
          ↓reduceDIte]
        have := Real.log_le_log (Real.exp_pos M) (he_lo ⟨0, hmpos⟩)
        rwa [Real.log_exp] at this
      · have hk1 : k - 1 < m := by omega
        by_cases hkm : k < m
        · simp only [hk0, ↓reduceIte, hk1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, hkm]
          apply Real.log_le_log (he_pos ⟨k - 1, hk1⟩)
          have hle : e ⟨k - 1, hk1⟩ ≤ e ⟨k, hkm⟩ := e.monotone (show (⟨k - 1, hk1⟩ : Fin m) ≤ ⟨k, hkm⟩ by
            simp [Fin.le_iff_val_le_val]; omega)
          exact_mod_cast hle
        · have hkm_eq : k = m := by omega
          subst hkm_eq
          simp only [hk0, ↓reduceIte, hk1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, lt_irrefl]
          try exact (Real.log_lt_log (he_pos ⟨m - 1, hk1⟩) (he_hi ⟨m - 1, hk1⟩)).le
    let a : ℕ → ℝ := fun i => if h : i < m then g (e ⟨i, h⟩) else 0
    let y : ℕ → ℝ := fun k => Ψ (t k)
    let hfun : ℝ → ℝ := fun x => Real.log (Real.log b / x) + K / x
    let hv : ℕ → ℝ := fun k => hfun (t k)
    have hsum_eq : ∑ p ∈ S, g p * Ψ (Real.log (p : ℝ)) = ∑ i ∈ Finset.range m, a i * y (i + 1) := by
      have hbij : ∑ p ∈ S, g p * Ψ (Real.log (p : ℝ)) = ∑ i : Fin m, g (e i) * Ψ (Real.log (e i : ℝ)) := by
        symm
        refine Finset.sum_bij (fun i _ => e i) (fun i _ => he_mem i)
          (fun i1 _ i2 _ h => e.injective h) ?_ (fun i _ => rfl)
        intro p hp
        have hrange := Finset.range_orderEmbOfFin S rfl
        have hmem : p ∈ Set.range e := by rw [hrange]; exact hp
        obtain ⟨i, rfl⟩ := hmem
        exact ⟨i, Finset.mem_univ i, rfl⟩
      rw [hbij]
      symm
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a, y, t, i.isLt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Fin.eta]
    rw [hsum_eq, sum_by_parts_fwd_t393 a y m]
    have htail_le : ∀ j < m,
        ∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i ≤ hv (j + 1) := by
      intro j hj
      have hsub_eq : ∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i
          = ∑ p ∈ PP.filter (fun p : ℕ => (e ⟨j, hj⟩ : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < b), g p := by
        refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hji : j ≤ i := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨he_PP ⟨i, him⟩, ?_, he_hi ⟨i, him⟩⟩
          have hle : e ⟨j, hj⟩ ≤ e ⟨i, him⟩ := e.monotone (show (⟨j, hj⟩ : Fin m) ≤ ⟨i, him⟩ by
            simp [Fin.le_iff_val_le_val]; exact hji)
          exact_mod_cast hle
        · intro i1 hi1 i2 hi2 h
          have hinj := e.injective h
          exact congrArg Fin.val hinj
        · intro p hp
          have hpP := (Finset.mem_filter.mp hp).1
          have hp_lo := (Finset.mem_filter.mp hp).2.1
          have hp_hi := (Finset.mem_filter.mp hp).2.2
          have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpP, le_trans (he_lo ⟨j, hj⟩) hp_lo, hp_hi⟩
          have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hpS
          obtain ⟨⟨i, him⟩, rfl⟩ := hmem
          have hji : j ≤ i := by
            have hle : e ⟨j, hj⟩ ≤ e ⟨i, him⟩ := by exact_mod_cast hp_lo
            have := e.le_iff_le.mp hle
            simpa [Fin.le_iff_val_le_val] using this
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hji⟩, rfl⟩
        · intro i hi
          have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          simp only [a, him, ↓reduceDIte]
      rw [hsub_eq]
      have hw2 : (2 : ℝ) ≤ (e ⟨j, hj⟩ : ℝ) := le_trans hexpM2 (he_lo ⟨j, hj⟩)
      have hwin := window_sum_le_t393 K hK hg hA hw2 (he_hi ⟨j, hj⟩) hb
      simpa only [hv, hfun, t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hj, ↓reduceDIte] using hwin
    have hfull_le : ∑ i ∈ Finset.range m, a i ≤ hv 0 := by
      have hsub_eq : ∑ i ∈ Finset.range m, a i = ∑ p ∈ S, g p := by
        refine Finset.sum_bij (fun i hi => e ⟨i, Finset.mem_range.mp hi⟩)
          (fun i hi => he_mem ⟨i, Finset.mem_range.mp hi⟩)
          (fun i1 _ i2 _ h => congrArg Fin.val (e.injective h)) ?_ ?_
        · intro p hp
          have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hp
          obtain ⟨⟨i, him⟩, rfl⟩ := hmem
          exact ⟨i, Finset.mem_range.mpr him, rfl⟩
        · intro i hi
          have him : i < m := Finset.mem_range.mp hi
          simp only [a, him, ↓reduceDIte]
      rw [hsub_eq]
      have hwin := window_sum_le_t393 K hK hg hA hexpM2 hexpM_lt_b hb
      simpa only [hv, hfun, t, ↓reduceIte, Real.log_exp] using hwin
    have hstep1 : y 0 * (∑ i ∈ Finset.range m, a i) +
          ∑ j ∈ Finset.range m, (y (j + 1) - y j) *
            (∑ i ∈ (Finset.range m).filter (fun i => j ≤ i), a i)
        ≤ y 0 * hv 0 + ∑ j ∈ Finset.range m, (y (j + 1) - y j) * hv (j + 1) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hfull_le (hΨ_nn (t 0) (ht_mem 0 (by omega)))
      · apply Finset.sum_le_sum
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hdiff : 0 ≤ y (j + 1) - y j := by
          have := hΨ_mono (ht_mem j (by omega)) (ht_mem (j + 1) (by omega)) (ht_mono j (by omega))
          linarith
        exact mul_le_mul_of_nonneg_left (htail_le j hjm) hdiff
    rw [sum_by_parts_bwd_t393 y hv m] at hstep1
    refine hstep1.trans ?_
    have hterm_last : y m * hv (m + 1) ≤ (K / M) * Ψ (Real.log b) := by
      have htm : t (m + 1) = Real.log b := by
        simp [t]
      have hhv : hv (m + 1) = K / Real.log b := by
        simp only [hv, hfun, htm]
        rw [div_self (by linarith : Real.log b ≠ 0), Real.log_one, zero_add]
      rw [hhv]
      have hym : y m ≤ Ψ (Real.log b) :=
        hΨ_mono (ht_mem m (by omega)) ⟨hMb.le, le_rfl⟩ (ht_mem m (by omega)).2
      have hKdiv : K / Real.log b ≤ K / M := div_le_div_of_nonneg_left hK.le hMpos hMb.le
      have hnn_ym : 0 ≤ y m := hΨ_nn (t m) (ht_mem m (by omega))
      calc y m * (K / Real.log b) ≤ Ψ (Real.log b) * (K / M) :=
            mul_le_mul hym hKdiv (div_nonneg hK.le (by linarith)) (hΨ_nn _ ⟨hMb.le, le_rfl⟩)
        _ = (K / M) * Ψ (Real.log b) := by ring
    have hterm_j : ∀ j ∈ Finset.range (m + 1),
        y j * (hv j - hv (j + 1)) ≤ (1 + K / M) * (∫ x in (t j)..(t (j + 1)), Ψ x / x) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle : t j ≤ t (j + 1) := ht_mono j hjm
      have htj_mem := ht_mem j (by omega)
      have htj1_mem := ht_mem (j + 1) (by omega)
      have hdiff_int : hv j - hv (j + 1) = ∫ x in (t j)..(t (j + 1)), (1 / x + K / x ^ 2) := by
        have hderiv : ∀ x ∈ Set.uIcc (t j) (t (j + 1)),
            HasDerivAt (fun s => -(hfun s)) (1 / x + K / x ^ 2) x := by
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          have hx0 : 0 < x := lt_of_lt_of_le hMpos (le_trans htj_mem.1 hx.1)
          have h1 : HasDerivAt (fun s => Real.log (Real.log b / s)) (-1 / x) x := by
            have hlogeq : ∀ s ∈ Set.Ioi (0 : ℝ), Real.log (Real.log b / s) = Real.log (Real.log b) - Real.log s :=
              fun s hs => Real.log_div (by linarith) hs.ne'
            have hd : HasDerivAt (fun s => Real.log (Real.log b) - Real.log s) (0 - x⁻¹) x :=
              (hasDerivAt_const x _).sub (Real.hasDerivAt_log hx0.ne')
            have hcongr := hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx0) hlogeq)
            convert hcongr using 1; field_simp [hx0.ne']; ring
          have h2 : HasDerivAt (fun s => K / s) (-K / x ^ 2) x := by
            have hd := ((hasDerivAt_id x).inv hx0.ne').const_mul K
            convert hd using 1
            · ext s; simp [div_eq_mul_inv]
            · simp [id_eq]; ring
          have h3 := (h1.add h2).neg
          convert h3 using 1; ring
        have hint : IntervalIntegrable (fun x => 1 / x + K / x ^ 2) volume (t j) (t (j + 1)) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hle]
          apply ContinuousOn.add
          · exact continuousOn_const.div continuousOn_id (fun x hx => by linarith [htj_mem.1, hx.1])
          · exact continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero 2 (by linarith [htj_mem.1, hx.1]))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        simp only [hv]
        linarith
      rw [hdiff_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun x => y j * (1 / x + K / x ^ 2)) volume (t j) (t (j + 1)) := by
        apply IntervalIntegrable.const_mul
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hle]
        apply ContinuousOn.add
        · exact continuousOn_const.div continuousOn_id (fun x hx => by linarith [htj_mem.1, hx.1])
        · exact continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero 2 (by linarith [htj_mem.1, hx.1]))
      have hint2 : IntervalIntegrable (fun x => (1 + K / M) * (Ψ x / x)) volume (t j) (t (j + 1)) :=
        (hint_all.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hMb.le]; exact htj_mem)
          (by rw [Set.uIcc_of_le hMb.le]; exact htj1_mem))).const_mul _
      refine intervalIntegral.integral_mono_on hle hint1 hint2 ?_
      intro x hx
      have hxM : M ≤ x := le_trans htj_mem.1 hx.1
      have hx0 : 0 < x := lt_of_lt_of_le hMpos hxM
      have hyx : y j ≤ Ψ x := hΨ_mono htj_mem ⟨hxM, le_trans hx.2 htj1_mem.2⟩ hx.1
      have hrate : 1 / x + K / x ^ 2 ≤ (1 + K / M) * (1 / x) := by
        have h1 : K / x ^ 2 ≤ (K / M) * (1 / x) := by
          have h2 : K / x ^ 2 = (K / x) * (1 / x) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK.le hMpos hxM) (by positivity)
        linarith
      have hnn1 : 0 ≤ 1 / x + K / x ^ 2 := by positivity
      calc y j * (1 / x + K / x ^ 2) ≤ Ψ x * ((1 + K / M) * (1 / x)) :=
            mul_le_mul hyx hrate hnn1 (hΨ_nn x ⟨hxM, le_trans hx.2 htj1_mem.2⟩)
        _ = (1 + K / M) * (Ψ x / x) := by ring
    have hsum_int : ∑ j ∈ Finset.range (m + 1), y j * (hv j - hv (j + 1))
        ≤ (1 + K / M) * (∫ x in M..(Real.log b), Ψ x / x) := by
      calc ∑ j ∈ Finset.range (m + 1), y j * (hv j - hv (j + 1))
          ≤ ∑ j ∈ Finset.range (m + 1), (1 + K / M) * (∫ x in (t j)..(t (j + 1)), Ψ x / x) :=
            Finset.sum_le_sum hterm_j
        _ = (1 + K / M) * ∑ j ∈ Finset.range (m + 1), ∫ x in (t j)..(t (j + 1)), Ψ x / x := by
            rw [← Finset.mul_sum]
        _ = (1 + K / M) * (∫ x in (t 0)..(t (m + 1)), Ψ x / x) := by
            congr 1
            exact intervalIntegral.sum_integral_adjacent_intervals (fun j hj =>
              hint_all.mono_set (Set.uIcc_subset_uIcc
                (by rw [Set.uIcc_of_le hMb.le]; exact ht_mem j (by omega))
                (by rw [Set.uIcc_of_le hMb.le]; exact ht_mem (j + 1) (by omega))))
        _ = (1 + K / M) * (∫ x in M..(Real.log b), Ψ x / x) := by
            have h0 : t 0 = M := by simp [t]
            have hm1 : t (m + 1) = Real.log b := by simp [t]
            rw [h0, hm1]
    linarith

/-! ### Section 4: Clean-chain inductive bound -/

open Classical in
def cleanSum_t393 (PP : Finset ℕ) (g : ℕ → ℝ) (M : ℝ) (r : ℕ) (Y z : ℝ) : ℝ :=
  ∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < z),
    (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ T.card = 2 * r ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T, g p

open Classical in
lemma telescope_t393 (g : ℕ → ℝ) (S : Finset ℕ) :
    ∑ q ∈ S, (∏ p ∈ S.filter (fun p => p < q), (1 - g p)) * g q = 1 - ∏ p ∈ S, (1 - g p) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · set m := S.max' hne
      have hmS : m ∈ S := Finset.max'_mem S hne
      have hsub : S.erase m ⊂ S := Finset.erase_ssubset hmS
      have hih := ih (S.erase m) hsub
      rw [← Finset.add_sum_erase S _ hmS]
      have hfilt_m : S.filter (fun p => p < m) = S.erase m := by
        ext p; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpS, hpm⟩; exact ⟨ne_of_lt hpm, hpS⟩
        · rintro ⟨hne, hpS⟩; exact ⟨hpS, lt_of_le_of_ne (Finset.le_max' S p hpS) hne⟩
      have hfilt_q : ∀ q ∈ S.erase m, S.filter (fun p => p < q) = (S.erase m).filter (fun p => p < q) := by
        intro q hq
        have hqm : q < m := lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_of_mem_erase hq)) (Finset.mem_erase.mp hq).1
        ext p; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpS, hpq⟩; exact ⟨⟨ne_of_lt (lt_trans hpq hqm), hpS⟩, hpq⟩
        · rintro ⟨⟨_, hpS⟩, hpq⟩; exact ⟨hpS, hpq⟩
      have hsum_eq : ∑ q ∈ S.erase m, (∏ p ∈ S.filter (fun p => p < q), (1 - g p)) * g q
          = ∑ q ∈ S.erase m, (∏ p ∈ (S.erase m).filter (fun p => p < q), (1 - g p)) * g q := by
        apply Finset.sum_congr rfl; intro q hq; rw [hfilt_q q hq]
      rw [hfilt_m, hsum_eq, hih, ← Finset.mul_prod_erase S (fun p => 1 - g p) hmS]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

open Classical in
lemma telescope_window_t393 (PP : Finset ℕ) (g : ℕ → ℝ) {w z' : ℝ} (hwz : w ≤ z') :
    ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q
      = (∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)) -
        (∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z'), (1 - g p)) := by
  have h1 := telescope_t393 g (PP.filter (fun p : ℕ => (p : ℝ) < z'))
  have h2 := telescope_t393 g (PP.filter (fun p : ℕ => (p : ℝ) < w))
  have hfilt1 : ∀ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < z'),
      (PP.filter (fun p : ℕ => (p : ℝ) < z')).filter (fun p => p < q) = PP.filter (fun p => p < q) := by
    intro q hq
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hpq⟩; exact ⟨hp, hpq⟩
    · rintro ⟨hp, hpq⟩
      have hqz : (q : ℝ) < z' := (Finset.mem_filter.mp hq).2
      have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      exact ⟨⟨hp, lt_trans hpqR hqz⟩, hpq⟩
  have hfilt2 : ∀ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < w),
      (PP.filter (fun p : ℕ => (p : ℝ) < w)).filter (fun p => p < q) = PP.filter (fun p => p < q) := by
    intro q hq
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hpq⟩; exact ⟨hp, hpq⟩
    · rintro ⟨hp, hpq⟩
      have hqw : (q : ℝ) < w := (Finset.mem_filter.mp hq).2
      have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      exact ⟨⟨hp, lt_trans hpqR hqw⟩, hpq⟩
  have hs1 : ∑ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < z'),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q
      = 1 - ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z'), (1 - g p) := by
    rw [← h1]
    apply Finset.sum_congr rfl
    intro q hq; rw [hfilt1 q hq]
  have hs2 : ∑ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < w),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q
      = 1 - ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p) := by
    rw [← h2]
    apply Finset.sum_congr rfl
    intro q hq; rw [hfilt2 q hq]
  have hsplit : ∑ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < z'),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q
      = (∑ q ∈ PP.filter (fun p : ℕ => (p : ℝ) < w),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) +
        (∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hq, hqz⟩
        by_cases hqw : (q : ℝ) < w
        · exact Or.inl ⟨hq, hqw⟩
        · exact Or.inr ⟨hq, not_lt.mp hqw, hqz⟩
      · rintro (⟨hq, hqw⟩ | ⟨hq, _, hqz⟩)
        · exact ⟨hq, lt_of_lt_of_le hqw hwz⟩
        · exact ⟨hq, hqz⟩
    · rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1' := (Finset.mem_filter.mp hq1).2
      have h2' := (Finset.mem_filter.mp hq2).2.1
      linarith
  linarith

open Classical in
lemma prod_lt_div_V_le_t393 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hDpos : 0 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {z : ℝ} (hz2 : 2 ≤ z) (hzD : z ≤ Real.sqrt D) :
    ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z), (1 - g p) ≤
      (∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log z) * (1 + K / Real.log z)) := by
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsplit : (∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z), (1 - g p)) *
      (∏ p ∈ PP.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D), (1 - g p))
      = ∏ p ∈ PP, (1 - g p) := by
    rw [← Finset.prod_union]
    · apply Finset.prod_congr _ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases hpz : (p : ℝ) < z
        · exact Or.inl ⟨hp, hpz⟩
        · exact Or.inr ⟨hp, not_lt.mp hpz, (hPP p hp).2⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      linarith [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2.1]
  have hrest_pos : 0 < ∏ p ∈ PP.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D), (1 - g p) :=
    Finset.prod_pos (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
  have hVz_eq : ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z), (1 - g p) =
      (∏ p ∈ PP, (1 - g p)) *
        ∏ p ∈ PP.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D), (1 - g p)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← hsplit]
    field_simp [hrest_pos.ne']
  rw [hVz_eq]
  apply mul_le_mul_of_nonneg_left _ hVpos.le
  by_cases hlt : z < Real.sqrt D
  · have hAz := hA z (Real.sqrt D) hz2 hlt le_rfl
    rw [Real.log_sqrt hDpos.le] at hAz
    refine hAz.trans_eq ?_
    ring
  · have heq : z = Real.sqrt D := le_antisymm hzD (not_lt.mp hlt)
    have hemp : PP.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p _ h; linarith [h.1, h.2]
    rw [hemp, Finset.prod_empty, heq, Real.log_sqrt hDpos.le]
    have hlogD : 0 < Real.log D := by
      have : 2 ≤ Real.sqrt D := by linarith
      have : (4 : ℝ) ≤ D := by nlinarith [Real.sq_sqrt hDpos.le]
      exact Real.log_pos (by linarith)
    have h1 : Real.log D / (2 * (Real.log D / 2)) = 1 := by field_simp [hlogD.ne']
    rw [h1, one_mul]
    have : 0 ≤ K / (Real.log D / 2) := by positivity
    linarith

open Classical in
lemma cleanSum_zero_le_t393 (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {M Y z : ℝ} (hM : Real.log 2 ≤ M) (hY : 1 < Y) (hz0 : 0 < z) (hzD : z ≤ Real.sqrt D) :
    cleanSum_t393 PP g M 0 Y z ≤
      (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
        ((1 + K / M) * g0_t393 (Real.log Y / Real.log z) +
          (3 * (1 + K / M) * (K / M) / 2) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
  have hMpos : 0 < M := lt_of_lt_of_le (Real.log_pos (by norm_num)) hM
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < Real.log D := Real.log_pos hD1
  have hYpos : 0 < Real.log Y := Real.log_pos hY
  have hVpos : 0 < ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hRHS_nn : 0 ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / Real.log Y) *
      ((1 + K / M) * g0_t393 (Real.log Y / Real.log z) +
        (3 * (1 + K / M) * (K / M) / 2) * plFun_t393 vQ_t393 (Real.log Y / Real.log z)) := by
    apply mul_nonneg (mul_nonneg hVpos.le (div_nonneg hLpos.le hYpos.le))
    have hg0_nn : 0 ≤ g0_t393 (Real.log Y / Real.log z) := by
      unfold g0_t393; split_ifs <;> linarith
    have hv_nn : 0 ≤ plFun_t393 vQ_t393 (Real.log Y / Real.log z) :=
      plFun_nonneg_t393 vQ_t393 cert_v_anti_t393.2 _
    have hKM : 0 ≤ K / M := div_nonneg hK.le hMpos.le
    positivity
  -- Simplify cleanSum_t393 at r = 0
  have hinner0 : ∀ q : ℕ,
      (∑ T ∈ (PP.filter (fun p => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ T.card = 2 * 0 ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T, g p) = if Y ≤ (q : ℝ) ^ 3 then 1 else 0 := by
    intro q
    by_cases hq3 : Y ≤ (q : ℝ) ^ 3
    · rw [if_pos hq3]
      have hsing : (PP.filter (fun p => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ T.card = 2 * 0 ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) = {∅} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, hcard, _⟩
          exact Finset.card_eq_zero.mp (by simpa using hcard)
        · rintro rfl
          refine ⟨Finset.empty_subset _, ?_, by simp, ?_⟩
          · intro r hr; exact absurd hr (Finset.notMem_empty r)
          · simpa using hq3
      rw [hsing, Finset.sum_singleton, Finset.prod_empty]
    · rw [if_neg hq3]
      have hemp : (PP.filter (fun p => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ T.card = 2 * 0 ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) = ∅ := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hcard, hY3⟩
        have hTe : T = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
        subst hTe
        simp at hY3
        exact hq3 hY3
      rw [hemp, Finset.sum_empty]
  set w : ℝ := max (Real.exp M) (Real.exp (Real.log Y / 3)) with hwdef
  have hclean0 : cleanSum_t393 PP g M 0 Y z =
      ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q := by
    unfold cleanSum_t393
    have h1 : (∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < z),
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (if Y ≤ (q : ℝ) ^ 3 then 1 else 0))
        = ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z),
            (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => by ring)
      ext q
      simp only [Finset.mem_filter, hwdef, max_le_iff]
      constructor
      · rintro ⟨⟨hqP, hqM, hqz⟩, hq3⟩
        refine ⟨hqP, ⟨hqM, ?_⟩, hqz⟩
        have hqpos : 0 < (q : ℝ) := lt_of_lt_of_le (Real.exp_pos M) hqM
        have hlog : Real.log Y ≤ 3 * Real.log (q : ℝ) := by
          have h := Real.log_le_log (by linarith) hq3
          rw [Real.log_pow] at h; simpa using h
        calc Real.exp (Real.log Y / 3) ≤ Real.exp (Real.log (q : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (q : ℝ) := Real.exp_log hqpos
      · rintro ⟨hqP, ⟨hqM, hqY⟩, hqz⟩
        refine ⟨⟨hqP, hqM, hqz⟩, ?_⟩
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hqY 3
        have hexp3 : Real.exp (Real.log Y / 3) ^ 3 = Y := by
          rw [← Real.exp_nat_mul]
          have : ((3 : ℕ) : ℝ) * (Real.log Y / 3) = Real.log Y := by norm_num; ring
          rw [this, Real.exp_log (by linarith)]
        rwa [hexp3] at hpow
    rw [← h1]
    apply Finset.sum_congr rfl
    intro q _; rw [hinner0 q]
  rw [hclean0]
  by_cases hwz : w < z
  · have hexpM2 : 2 ≤ Real.exp M := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp M := Real.exp_le_exp.mpr hM
    have hw2 : 2 ≤ w := le_trans hexpM2 (le_max_left _ _)
    have hz2 : 2 ≤ z := le_trans hw2 hwz.le
    have hlogw_ge_M : M ≤ Real.log w := by
      have h := Real.log_le_log (Real.exp_pos M) (le_max_left (Real.exp M) (Real.exp (Real.log Y / 3)))
      rwa [Real.log_exp] at h
    have hlogw_ge_Y3 : Real.log Y / 3 ≤ Real.log w := by
      have h := Real.log_le_log (Real.exp_pos _) (le_max_right (Real.exp M) (Real.exp (Real.log Y / 3)))
      rwa [Real.log_exp] at h
    have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hMpos hlogw_ge_M
    have hlogz_gt_w : Real.log w < Real.log z := Real.log_lt_log (by linarith) hwz
    have hlogz_pos : 0 < Real.log z := lt_trans hlogw_pos hlogz_gt_w
    have hu_lt3 : Real.log Y / Real.log z < 3 := by
      rw [div_lt_iff₀ hlogz_pos]
      linarith
    rw [telescope_window_t393 PP g hwz.le]
    set Vw := ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)
    set Vz := ∏ p ∈ PP.filter (fun p : ℕ => (p : ℝ) < z), (1 - g p)
    have hVz_pos : 0 < Vz := Finset.prod_pos (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
    have hVw_Vz : Vw = Vz * ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ := by
      have hprod : Vw * (∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)) = Vz := by
        simp only [Vw, Vz]
        rw [← Finset.prod_union]
        · apply Finset.prod_congr _ (fun _ _ => rfl)
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hp, hpw⟩ | ⟨hp, _, hpz⟩)
            · exact ⟨hp, lt_trans hpw hwz⟩
            · exact ⟨hp, hpz⟩
          · rintro ⟨hp, hpz⟩
            by_cases hpw : (p : ℝ) < w
            · exact Or.inl ⟨hp, hpw⟩
            · exact Or.inr ⟨hp, not_lt.mp hpw, hpz⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2; linarith [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2.1]
      have hmid_pos : 0 < ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p) :=
        Finset.prod_pos (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
      rw [Finset.prod_inv_distrib, ← hprod]
      field_simp [hmid_pos.ne']
    have hAwz := hA w z hw2 hwz hzD
    have hratio_le : Real.log z / Real.log w ≤ 3 * Real.log z / Real.log Y := by
      have h1 : 1 / Real.log w ≤ 3 / Real.log Y := by
        rw [div_le_div_iff₀ hlogw_pos hYpos]; linarith
      calc Real.log z / Real.log w = Real.log z * (1 / Real.log w) := by ring
        _ ≤ Real.log z * (3 / Real.log Y) := mul_le_mul_of_nonneg_left h1 hlogz_pos.le
        _ = 3 * Real.log z / Real.log Y := by ring
    have hKw : K / Real.log w ≤ K / M := div_le_div_of_nonneg_left hK.le hMpos hlogw_ge_M
    have hKz : K / Real.log z ≤ K / M := div_le_div_of_nonneg_left hK.le hMpos (le_trans hlogw_ge_M hlogz_gt_w.le)
    have hsub_le : Vw - Vz ≤ Vz * (3 * Real.log z / Real.log Y * (1 + K / M) - 1) := by
      rw [hVw_Vz]
      have h1 : ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹
          ≤ 3 * Real.log z / Real.log Y * (1 + K / M) := by
        calc _ ≤ Real.log z / Real.log w * (1 + K / Real.log w) := hAwz
          _ ≤ 3 * Real.log z / Real.log Y * (1 + K / M) :=
              mul_le_mul hratio_le (by linarith) (by positivity) (by positivity)
      nlinarith [hVz_pos]
    have hVz_le : Vz ≤ (∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log z) * (1 + K / M)) := by
      have h1 := prod_lt_div_V_le_t393 K hK hDpos hPP hg hA hz2 hzD
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left _ hVpos.le
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfactor_nn : 0 ≤ 3 * Real.log z / Real.log Y * (1 + K / M) - 1 := by
      have h1 : 1 < 3 * Real.log z / Real.log Y := by rw [one_lt_div hYpos]; linarith
      have h2 : 0 ≤ K / M := div_nonneg hK.le hMpos.le
      nlinarith
    have hcomb : Vw - Vz ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.log D / (2 * Real.log z) * (1 + K / M)) *
          (3 * Real.log z / Real.log Y * (1 + K / M) - 1) :=
      hsub_le.trans (mul_le_mul_of_nonneg_right hVz_le hfactor_nn)
    refine hcomb.trans ?_
    have hv1 : plFun_t393 vQ_t393 (Real.log Y / Real.log z) = 1 := by
      rw [plFun_of_le_three_t393 vQ_t393 hu_lt3.le]
      norm_num [vQ_t393, mkVecQ_t393]
    have hg0_eq : g0_t393 (Real.log Y / Real.log z) = (3 - Real.log Y / Real.log z) / 2 := by
      unfold g0_t393; rw [if_pos hu_lt3]
    rw [hv1, hg0_eq, mul_one]
    have hident : (Real.log D / (2 * Real.log z) * (1 + K / M)) *
        (3 * Real.log z / Real.log Y * (1 + K / M) - 1)
        = (Real.log D / Real.log Y) *
          ((1 + K / M) * ((3 - Real.log Y / Real.log z) / 2) +
            3 * (1 + K / M) * (K / M) / 2) := by
      field_simp [hlogz_pos.ne', hYpos.ne']; ring
    rw [mul_assoc, hident, ← mul_assoc]
  · have hemp : PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) = ∅ := by
      apply Finset.filter_false_of_mem
      intro q _ hq; linarith [hq.1, hq.2]
    rw [hemp, Finset.sum_empty]
    exact hRHS_nn

lemma rosser_erase_top_two_t393 {Y : ℝ} {T : Finset ℕ} {p1 p2 : ℕ}
    (hp1 : p1 ∈ T) (hp2 : p2 ∈ T.erase p1)
    (hmax1 : ∀ x ∈ T, x ≤ p1) (hmax2 : ∀ x ∈ T.erase p1, x ≤ p2)
    (hross : rosserUpper118TwoI Y T) (hp1_pos : (0 : ℝ) < (p1 : ℝ)) (hp2_pos : (0 : ℝ) < (p2 : ℝ)) :
    (p1 : ℝ) ^ 3 < Y ∧
      rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) ((T.erase p1).erase p2) ∧
      ((∏ p ∈ T, p : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * ((∏ p ∈ (T.erase p1).erase p2, p : ℕ) : ℝ) := by
  have hp2_ne_p1 : p2 ≠ p1 := (Finset.mem_erase.mp hp2).1
  have hp2_T : p2 ∈ T := Finset.mem_of_mem_erase hp2
  have hp2_lt_p1 : p2 < p1 := lt_of_le_of_ne (hmax1 p2 hp2_T) hp2_ne_p1
  have hp1_cube : (p1 : ℝ) ^ 3 < Y := by
    have hfilt1 : T.filter (fun p => p1 ≤ p) = {p1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxT, hle⟩; exact le_antisymm (hmax1 x hxT) hle
      · rintro rfl; exact ⟨hp1, le_rfl⟩
    have hfilt2 : T.filter (fun p => p1 < p) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x hxT hlt; exact absurd hlt (not_lt.mpr (hmax1 x hxT))
    have hodd : Odd (T.filter (fun p => p1 ≤ p)).card := by rw [hfilt1]; simp
    have h := hross p1 hp1 hodd
    rw [hfilt2] at h; simpa using h
  set T' := (T.erase p1).erase p2 with hT'def
  have hprod : ((∏ p ∈ T, p : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * ((∏ p ∈ T', p : ℕ) : ℝ) := by
    have h1 : p1 * ∏ p ∈ T.erase p1, p = ∏ p ∈ T, p := Finset.mul_prod_erase T (fun p => p) hp1
    have h2 : p2 * ∏ p ∈ T', p = ∏ p ∈ T.erase p1, p := Finset.mul_prod_erase (T.erase p1) (fun p => p) hp2
    have hnat : ∏ p ∈ T, p = p1 * p2 * ∏ p ∈ T', p := by
      calc ∏ p ∈ T, p = p1 * ∏ p ∈ T.erase p1, p := h1.symm
        _ = p1 * (p2 * ∏ p ∈ T', p) := by rw [h2]
        _ = p1 * p2 * ∏ p ∈ T', p := by ring
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa [Nat.cast_mul] using hcast
  have hross' : rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' := by
    intro x hx hodd
    have hx_e1 : x ∈ T.erase p1 := Finset.mem_of_mem_erase hx
    have hx_T : x ∈ T := Finset.mem_of_mem_erase hx_e1
    have hx_lt_p2 : x < p2 := lt_of_le_of_ne (hmax2 x hx_e1) (Finset.mem_erase.mp hx).1
    have hx_lt_p1 : x < p1 := lt_trans hx_lt_p2 hp2_lt_p1
    have hfilt_le : T.filter (fun p => x ≤ p) = insert p1 (insert p2 (T'.filter (fun p => x ≤ p))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, hT'def, Finset.mem_erase]
      constructor
      · rintro ⟨hyT, hxy⟩
        by_cases h1 : y = p1
        · exact Or.inl h1
        · by_cases h2 : y = p2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨⟨h2, h1, hyT⟩, hxy⟩)
      · rintro (rfl | rfl | ⟨⟨_, _, hyT⟩, hxy⟩)
        · exact ⟨hp1, hx_lt_p1.le⟩
        · exact ⟨hp2_T, hx_lt_p2.le⟩
        · exact ⟨hyT, hxy⟩
    have hfilt_lt : T.filter (fun p => x < p) = insert p1 (insert p2 (T'.filter (fun p => x < p))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, hT'def, Finset.mem_erase]
      constructor
      · rintro ⟨hyT, hxy⟩
        by_cases h1 : y = p1
        · exact Or.inl h1
        · by_cases h2 : y = p2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨⟨h2, h1, hyT⟩, hxy⟩)
      · rintro (rfl | rfl | ⟨⟨_, _, hyT⟩, hxy⟩)
        · exact ⟨hp1, hx_lt_p1⟩
        · exact ⟨hp2_T, hx_lt_p2⟩
        · exact ⟨hyT, hxy⟩
    have hp1_not1 : p1 ∉ insert p2 (T'.filter (fun p => x ≤ p)) := by
      simp [hT'def, hp2_ne_p1.symm]
    have hp2_not1 : p2 ∉ T'.filter (fun p => x ≤ p) := by simp [hT'def]
    have hp1_not2 : p1 ∉ insert p2 (T'.filter (fun p => x < p)) := by
      simp [hT'def, hp2_ne_p1.symm]
    have hp2_not2 : p2 ∉ T'.filter (fun p => x < p) := by simp [hT'def]
    have hodd_T : Odd (T.filter (fun p => x ≤ p)).card := by
      rw [hfilt_le, Finset.card_insert_of_notMem hp1_not1, Finset.card_insert_of_notMem hp2_not1]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have h := hross x hx_T hodd_T
    rw [hfilt_lt, Finset.prod_insert hp1_not2, Finset.prod_insert hp2_not2] at h
    push_cast at h
    rw [lt_div_iff₀ (mul_pos hp1_pos hp2_pos)]
    push_cast
    linarith
  exact ⟨hp1_cube, hross', hprod⟩

open Classical in
lemma cleanSum_succ_le_t393 {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime) (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (M : ℝ) (r : ℕ) {Y z : ℝ} (hY : 1 < Y) :
    cleanSum_t393 PP g M (r + 1) Y z ≤
      ∑ p1 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3))),
        g p1 *
        ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p2 * cleanSum_t393 PP g M r (Y / ((p1 : ℝ) * (p2 : ℝ))) (p2 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  set P1 : Finset ℕ := PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < min z (Real.exp (Real.log Y / 3)))
  set Q0 : Finset ℕ := PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < z)
  -- For each q ∈ Q0, decompose the T-sum by (p1, p2) = (max T, max (T.erase p1))
  have hinner : ∀ q ∈ Q0,
      ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
          rosserUpper118TwoI Y T ∧ T.card = 2 * (r + 1) ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
        ∏ p ∈ T, g p
      ≤ ∑ p1 ∈ P1, g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 *
            (if (q : ℝ) < (p2 : ℝ) then
              ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                  rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                  Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                ∏ p ∈ T', g p
            else 0) := by
    intro q hq
    have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
    have hqM : Real.exp M ≤ (q : ℝ) := (Finset.mem_filter.mp hq).2.1
    set Sq := (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
        rosserUpper118TwoI Y T ∧ T.card = 2 * (r + 1) ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
    let top2 : Finset ℕ → ℕ × ℕ := fun T =>
      if h1 : T.Nonempty then
        let p1 := T.max' h1
        if h2 : (T.erase p1).Nonempty then (p1, (T.erase p1).max' h2) else (0, 0)
      else (0, 0)
    set Pairs : Finset (ℕ × ℕ) := P1.biUnion (fun p1 =>
      (PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).image (fun p2 => (p1, p2)))
    have hmaps : ∀ T ∈ Sq, top2 T ∈ Pairs := by
      intro T hT
      have hTpow := (Finset.mem_filter.mp hT).1
      have hTcond := (Finset.mem_filter.mp hT).2
      have hTcard : T.card = 2 * (r + 1) := hTcond.2.1
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      set p1 := T.max' hTne
      have hp1T : p1 ∈ T := Finset.max'_mem T hTne
      have hT1ne : (T.erase p1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1T, hTcard]; omega)
      set p2 := (T.erase p1).max' hT1ne
      have hp2e : p2 ∈ T.erase p1 := Finset.max'_mem _ hT1ne
      have hp2T : p2 ∈ T := Finset.mem_of_mem_erase hp2e
      have hp1f := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hp1T)
      have hp2f := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hp2T)
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hPP p1 hp1f.1).pos
      have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hPP p2 hp2f.1).pos
      have hros := rosser_erase_top_two_t393 hp1T hp2e
        (fun x hx => Finset.le_max' T x hx) (fun x hx => Finset.le_max' (T.erase p1) x hx)
        hTcond.1 hp1_pos hp2_pos
      have hp1_lt_exp : (p1 : ℝ) < Real.exp (Real.log Y / 3) := by
        have hlog : 3 * Real.log (p1 : ℝ) < Real.log Y := by
          have h := Real.log_lt_log (by positivity) hros.1
          rw [Real.log_pow] at h; simpa using h
        calc (p1 : ℝ) = Real.exp (Real.log (p1 : ℝ)) := (Real.exp_log hp1_pos).symm
          _ < Real.exp (Real.log Y / 3) := Real.exp_lt_exp.mpr (by linarith)
      have hp1_P1 : p1 ∈ P1 := Finset.mem_filter.mpr
        ⟨hp1f.1, le_trans hqM (by exact_mod_cast hp1f.2.1.le), lt_min hp1f.2.2 hp1_lt_exp⟩
      have hp2_lt_p1 : p2 < p1 :=
        lt_of_le_of_ne (Finset.le_max' T p2 hp2T) (Finset.mem_erase.mp hp2e).1
      have hp2_mem : p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) :=
        Finset.mem_filter.mpr ⟨hp2f.1, le_trans hqM (by exact_mod_cast hp2f.2.1.le), by exact_mod_cast hp2_lt_p1⟩
      have htop : top2 T = (p1, p2) := by simp only [top2, hTne, hT1ne, ↓reduceDIte, p1, p2]
      rw [htop]
      exact Finset.mem_biUnion.mpr ⟨p1, hp1_P1, Finset.mem_image.mpr ⟨p2, hp2_mem, rfl⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hPairs_sum : ∑ x ∈ Pairs, ∑ T ∈ Sq.filter (fun T => top2 T = x), ∏ p ∈ T, g p
        = ∑ p1 ∈ P1, ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            ∑ T ∈ Sq.filter (fun T => top2 T = (p1, p2)), ∏ p ∈ T, g p := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro p1 _
        rw [Finset.sum_image]
        intro a _ b _ h; exact (Prod.mk.inj h).2
      · intro a _ b _ hab
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
        exact hab (Prod.mk.inj h2).1.symm
    rw [hPairs_sum]
    apply Finset.sum_le_sum
    intro p1 hp1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p2 hp2
    have hp1P : p1 ∈ PP := (Finset.mem_filter.mp hp1).1
    have hp2P : p2 ∈ PP := (Finset.mem_filter.mp hp2).1
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hPP p1 hp1P).pos
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hPP p2 hp2P).pos
    set F := Sq.filter (fun T => top2 T = (p1, p2))
    by_cases hqp2 : (q : ℝ) < (p2 : ℝ)
    · rw [if_pos hqp2]
      have hfactor : ∑ T ∈ F, ∏ p ∈ T, g p =
          g p1 * (g p2 * ∑ T ∈ F, ∏ p ∈ (T.erase p1).erase p2, g p) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hTtop := (Finset.mem_filter.mp hT).2
        have hTcard : T.card = 2 * (r + 1) := (Finset.mem_filter.mp hTS).2.2.1
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne), hTcard]; omega)
        simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
        obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
        have hp1T : p1 ∈ T := by rw [← hp1eq]; exact Finset.max'_mem T hTne
        have hp2e : p2 ∈ T.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
        calc ∏ p ∈ T, g p = g p1 * ∏ p ∈ T.erase p1, g p := (Finset.mul_prod_erase T g hp1T).symm
          _ = g p1 * (g p2 * ∏ p ∈ (T.erase p1).erase p2, g p) := by
              rw [Finset.mul_prod_erase (T.erase p1) g hp2e]
      rw [hfactor]
      apply mul_le_mul_of_nonneg_left _ (hg p1 hp1P).1
      apply mul_le_mul_of_nonneg_left _ (hg p2 hp2P).1
      let φ : Finset ℕ → Finset ℕ := fun T => (T.erase p1).erase p2
      have hinj : Set.InjOn φ (F : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 hEq
        have h1 : insert p1 (insert p2 (φ T1)) = T1 := by
          have hTS := (Finset.mem_filter.mp hT1).1
          have hTtop := (Finset.mem_filter.mp hT1).2
          have hTcard : T1.card = 2 * (r + 1) := (Finset.mem_filter.mp hTS).2.2.1
          have hTne : T1.Nonempty := Finset.card_pos.mp (by omega)
          have hT1ne : (T1.erase (T1.max' hTne)).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T1 hTne), hTcard]; omega)
          simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
          obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
          have hp1T : p1 ∈ T1 := by rw [← hp1eq]; exact Finset.max'_mem T1 hTne
          have hp2e : p2 ∈ T1.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
          simp only [φ, Finset.insert_erase hp2e, Finset.insert_erase hp1T]
        have h2 : insert p1 (insert p2 (φ T2)) = T2 := by
          have hTS := (Finset.mem_filter.mp hT2).1
          have hTtop := (Finset.mem_filter.mp hT2).2
          have hTcard : T2.card = 2 * (r + 1) := (Finset.mem_filter.mp hTS).2.2.1
          have hTne : T2.Nonempty := Finset.card_pos.mp (by omega)
          have hT1ne : (T2.erase (T2.max' hTne)).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T2 hTne), hTcard]; omega)
          simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
          obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
          have hp1T : p1 ∈ T2 := by rw [← hp1eq]; exact Finset.max'_mem T2 hTne
          have hp2e : p2 ∈ T2.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
          simp only [φ, Finset.insert_erase hp2e, Finset.insert_erase hp1T]
        rw [← h1, ← h2, hEq]
      rw [← Finset.sum_image (f := fun T' => ∏ p ∈ T', g p) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T' hT'
        obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp hT'
        have hTS := (Finset.mem_filter.mp hTF).1
        have hTtop := (Finset.mem_filter.mp hTF).2
        have hTpow := (Finset.mem_filter.mp hTS).1
        have hTcond := (Finset.mem_filter.mp hTS).2
        have hTcard : T.card = 2 * (r + 1) := hTcond.2.1
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne), hTcard]; omega)
        simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
        obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
        have hp1T : p1 ∈ T := by rw [← hp1eq]; exact Finset.max'_mem T hTne
        have hp2e : p2 ∈ T.erase p1 := by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne
        have hmax1 : ∀ x ∈ T, x ≤ p1 := fun x hx => by rw [← hp1eq]; exact Finset.le_max' T x hx
        have hmax2 : ∀ x ∈ T.erase p1, x ≤ p2 := fun x hx => by
          rw [← hp2eq, ← hp1eq]; exact Finset.le_max' _ x hx
        have hros := rosser_erase_top_two_t393 hp1T hp2e hmax1 hmax2 hTcond.1 hp1_pos hp2_pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hros.2.1, ?_, ?_⟩
        · intro x hx
          have hxe1 : x ∈ T.erase p1 := Finset.mem_of_mem_erase hx
          have hxT : x ∈ T := Finset.mem_of_mem_erase hxe1
          have hxf := Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hxT)
          have hx_lt_p2 : x < p2 := lt_of_le_of_ne (hmax2 x hxe1) (Finset.mem_erase.mp hx).1
          exact Finset.mem_filter.mpr ⟨hxf.1, hxf.2.1, by exact_mod_cast hx_lt_p2⟩
        · simp only [φ]
          rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1T, hTcard]; omega
        · rw [div_le_iff₀ (mul_pos hp1_pos hp2_pos)]
          have hDle := hTcond.2.2
          rw [hros.2.2] at hDle
          linarith
      · intro T' hT' _
        apply Finset.prod_nonneg
        intro p hp
        exact (hg p (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1 hp)).1).1
    · rw [if_neg hqp2, mul_zero]
      have hFemp : F = ∅ := by
        ext T
        simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hTS, hTtop⟩
        have hTpow := (Finset.mem_filter.mp hTS).1
        have hTcard : T.card = 2 * (r + 1) := (Finset.mem_filter.mp hTS).2.2.1
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hT1ne : (T.erase (T.max' hTne)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne), hTcard]; omega)
        simp only [top2, hTne, hT1ne, ↓reduceDIte] at hTtop
        obtain ⟨hp1eq, hp2eq⟩ := Prod.mk.inj hTtop
        have hp2T : p2 ∈ T := Finset.mem_of_mem_erase (by rw [← hp2eq, ← hp1eq]; exact Finset.max'_mem _ hT1ne)
        have hqp2' : q < p2 := (Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hp2T)).2.1
        exact hqp2 (by exact_mod_cast hqp2')
      rw [hFemp, Finset.sum_empty]
  -- Now sum hinner over q ∈ Q0 and swap sums!
  unfold cleanSum_t393
  have hstep1 : ∑ q ∈ Q0, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < z)).powerset.filter (fun T =>
            rosserUpper118TwoI Y T ∧ T.card = 2 * (r + 1) ∧ Y ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3),
          ∏ p ∈ T, g p
      ≤ ∑ q ∈ Q0, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (∑ p1 ∈ P1, g p1 *
            ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              g p2 *
              (if (q : ℝ) < (p2 : ℝ) then
                ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                    rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                    Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                  ∏ p ∈ T', g p
              else 0)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).1
    have hVq_nn : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q :=
      mul_nonneg (Finset.prod_nonneg (fun p hp => by linarith [(hg p (Finset.mem_filter.mp hp).1).2]))
        (hg q hqP).1
    exact mul_le_mul_of_nonneg_left (hinner q hq) hVq_nn
  refine hstep1.trans_eq ?_
  -- Swap ∑ q ∈ Q0 with ∑ p1 ∈ P1 and ∑ p2
  calc ∑ q ∈ Q0, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (∑ p1 ∈ P1, g p1 *
            ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              g p2 *
              (if (q : ℝ) < (p2 : ℝ) then
                ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                    rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                    Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                  ∏ p ∈ T', g p
              else 0))
      = ∑ p1 ∈ P1, g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 *
            ∑ q ∈ Q0, if (q : ℝ) < (p2 : ℝ) then
              (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
                ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                    rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                    Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                  ∏ p ∈ T', g p
            else 0 := by
        trans (∑ q ∈ Q0, ∑ p1 ∈ P1, ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
          g p1 * (g p2 * (if (q : ℝ) < (p2 : ℝ) then
            (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
              ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                  rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                  Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                ∏ p ∈ T', g p
          else 0)))
        · apply Finset.sum_congr rfl; intro q _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p1 _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p2 _
          split_ifs <;> ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p1 _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p2 _
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ p1 ∈ P1, g p1 *
          ∑ p2 ∈ PP.filter (fun p : ℕ => Real.exp M ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            g p2 *
            ∑ q ∈ PP.filter (fun q : ℕ => Real.exp M ≤ (q : ℝ) ∧ (q : ℝ) < (p2 : ℝ)),
              (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
                ∑ T' ∈ (PP.filter (fun p : ℕ => q < p ∧ (p : ℝ) < (p2 : ℝ))).powerset.filter (fun T' =>
                    rosserUpper118TwoI (Y / ((p1 : ℝ) * (p2 : ℝ))) T' ∧ T'.card = 2 * r ∧
                    Y / ((p1 : ℝ) * (p2 : ℝ)) ≤ ((∏ p ∈ T', p : ℕ) : ℝ) * (q : ℝ) ^ 3),
                  ∏ p ∈ T', g p := by
        apply Finset.sum_congr rfl; intro p1 hp1
        congr 1; apply Finset.sum_congr rfl; intro p2 hp2
        congr 1
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext q
        have hp1z : (p1 : ℝ) < z := lt_of_lt_of_le (Finset.mem_filter.mp hp1).2.2 (min_le_left _ _)
        have hp2p1 : (p2 : ℝ) < (p1 : ℝ) := (Finset.mem_filter.mp hp2).2.2
        simp only [Q0, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hqP, hqM, _⟩, hqp2⟩; exact ⟨hqP, hqM, hqp2⟩
        · rintro ⟨hqP, hqM, hqp2⟩; exact ⟨⟨hqP, hqM, lt_trans hqp2 (lt_trans hp2p1 hp1z)⟩, hqp2⟩

end
end LeanLab.Cai2002
