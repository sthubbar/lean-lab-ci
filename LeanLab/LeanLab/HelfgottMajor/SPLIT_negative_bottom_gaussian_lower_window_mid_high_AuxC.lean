import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_AuxB

namespace LeanLab.HelfgottMajor.Decomp431a

open Real Complex MeasureTheory Set LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

section SmallDeltaAux
open Real Complex MeasureTheory Filter Set
open scoped BigOperators Topology
open P2MP1.GaussSmallBridge

namespace TestSD

lemma bEx_eq_p1_p2 : P2MP1.GaussSmallBridge.bEx = P2MP2.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP2.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

lemma bEx_eq_p1_p3 : P2MP1.GaussSmallBridge.bEx = P2MP3.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP3.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

lemma bEx_eq_p1_p4 : P2MP1.GaussSmallBridge.bEx = P2MP4.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP4.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

lemma polyJ0_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP2.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP2.GaussSmallBridge.polyJ0, bEx_eq_p1_p2]
lemma polyJdRaw_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP2.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP2.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p2]
lemma polyJt_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJt = P2MP2.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP2.GaussSmallBridge.polyJt, bEx_eq_p1_p2]
lemma polyJt2_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP2.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP2.GaussSmallBridge.polyJt2, bEx_eq_p1_p2]

lemma polyJ0_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP3.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP3.GaussSmallBridge.polyJ0, bEx_eq_p1_p3]
lemma polyJdRaw_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP3.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP3.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p3]
lemma polyJt_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJt = P2MP3.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP3.GaussSmallBridge.polyJt, bEx_eq_p1_p3]
lemma polyJt2_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP3.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP3.GaussSmallBridge.polyJt2, bEx_eq_p1_p3]

lemma polyJ0_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP4.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP4.GaussSmallBridge.polyJ0, bEx_eq_p1_p4]
lemma polyJdRaw_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP4.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP4.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p4]
lemma polyJt_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJt = P2MP4.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP4.GaussSmallBridge.polyJt, bEx_eq_p1_p4]
lemma polyJt2_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP4.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP4.GaussSmallBridge.polyJt2, bEx_eq_p1_p4]

lemma S_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.S_nat = P2MP2.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP2.GaussSmallBridge.S_nat_eq]
lemma Z_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP2.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP2.GaussSmallBridge.Z_nat_eq]
lemma PAD_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP2.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP2.GaussSmallBridge.PAD_nat_eq]
lemma PI0_DEN_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP2.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP2.GaussSmallBridge.PI0_DEN_nat_eq]
lemma W6_NUM_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP2.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP2.GaussSmallBridge.W6_NUM_nat_eq]
lemma W6_HI_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP2.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP2.GaussSmallBridge.W6_HI_nat_eq]
lemma ERR0_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP2.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP2.GaussSmallBridge.ERR0_nat_eq]
lemma ERRD_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP2.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP2.GaussSmallBridge.ERRD_nat_eq]
lemma ERRT_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP2.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP2.GaussSmallBridge.ERRT_nat_eq]
lemma ERRT2_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP2.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP2.GaussSmallBridge.ERRT2_nat_eq]
lemma pi0R_eq_p1_p2 :
    P2MP1.GaussSmallBridge.pi0R = P2MP2.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP2.GaussSmallBridge.pi0R
  rfl
lemma S_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.S_nat = P2MP3.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP3.GaussSmallBridge.S_nat_eq]
lemma Z_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP3.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP3.GaussSmallBridge.Z_nat_eq]
lemma PAD_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP3.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP3.GaussSmallBridge.PAD_nat_eq]
lemma PI0_DEN_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP3.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP3.GaussSmallBridge.PI0_DEN_nat_eq]
lemma W6_NUM_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP3.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP3.GaussSmallBridge.W6_NUM_nat_eq]
lemma W6_HI_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP3.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP3.GaussSmallBridge.W6_HI_nat_eq]
lemma ERR0_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP3.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP3.GaussSmallBridge.ERR0_nat_eq]
lemma ERRD_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP3.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP3.GaussSmallBridge.ERRD_nat_eq]
lemma ERRT_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP3.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP3.GaussSmallBridge.ERRT_nat_eq]
lemma ERRT2_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP3.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP3.GaussSmallBridge.ERRT2_nat_eq]
lemma pi0R_eq_p1_p3 :
    P2MP1.GaussSmallBridge.pi0R = P2MP3.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP3.GaussSmallBridge.pi0R
  rfl
lemma S_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.S_nat = P2MP4.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP4.GaussSmallBridge.S_nat_eq]
lemma Z_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP4.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP4.GaussSmallBridge.Z_nat_eq]
lemma PAD_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP4.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP4.GaussSmallBridge.PAD_nat_eq]
lemma PI0_DEN_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP4.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP4.GaussSmallBridge.PI0_DEN_nat_eq]
lemma W6_NUM_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP4.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP4.GaussSmallBridge.W6_NUM_nat_eq]
lemma W6_HI_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP4.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP4.GaussSmallBridge.W6_HI_nat_eq]
lemma ERR0_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP4.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP4.GaussSmallBridge.ERR0_nat_eq]
lemma ERRD_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP4.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP4.GaussSmallBridge.ERRD_nat_eq]
lemma ERRT_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP4.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP4.GaussSmallBridge.ERRT_nat_eq]
lemma ERRT2_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP4.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP4.GaussSmallBridge.ERRT2_nat_eq]
lemma pi0R_eq_p1_p4 :
    P2MP1.GaussSmallBridge.pi0R = P2MP4.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP4.GaussSmallBridge.pi0R
  rfl
lemma onatMulDiv_zero_num_p2 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP2.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP2.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

lemma onatAdd_zero_right_p2 (z u : Nat) :
    P2MP2.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP2.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

theorem strip23_q_bounds_p2
    {bt : P2MP2.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP2.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat (P2MP2.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP2.GaussSmallBridge.S_nat : ℝ) * P2MP2.GaussSmallBridge.bEx ω n| ≤ P2MP2.GaussSmallBridge.uSeq n ∧
      |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat (P2MP2.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP2.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP2.GaussSmallBridge.checkStrip P2MP2.GaussSmallBridge.S_nat P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.W6_HI_nat P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP2.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP2.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP2.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP2.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p2, onatAdd_zero_right_p2] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP2.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat v0r - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat v0i - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vtr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vti - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vt2r - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vt2i - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP2.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP2.GaussSmallBridge.E_SUM)
      (hok : (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) * (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) * (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP2.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP2.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP2.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP2.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP2.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hokUd)


theorem leaf_extract_p2
    {bt : P2MP2.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP2.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP2.GaussSmallBridge.checkFastDTree P2MP2.GaussSmallBridge.S_nat
      P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.PI0_DEN_nat
      P2MP2.GaussSmallBridge.W6_NUM_nat P2MP2.GaussSmallBridge.W6_HI_nat
      P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat
      P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP2.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP2.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP2.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP2.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP2.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP2.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP2.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP2.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP2.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP2.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP2.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP2.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP2.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP2.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP2.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP2.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP2.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP2.GaussSmallBridge.pi0R := by
    unfold P2MP2.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP2.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP2.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP2.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP2.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP2.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP2.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP2.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0r -
      P2MP2.GaussSmallBridge.PAD_nat
    let iLo := P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0i -
      P2MP2.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP2.GaussSmallBridge.PAD_nat ≤
          P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP2.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
          (P2MP2.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP2.GaussSmallBridge.PAD_nat ≤
          P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP2.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
          (P2MP2.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP2.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP2.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dvdr +
          P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
        (P2MP2.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dvdi +
          P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
        (P2MP2.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP2.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p2 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP2.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP2.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP2.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP2.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p2, ← S_nat_eq_p1_p2, ← ERRD_nat_eq_p1_p2,
      ← ERR0_nat_eq_p1_p2] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p2, ← S_nat_eq_p1_p2, ← ERRD_nat_eq_p1_p2, ← ERR0_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hnum



lemma onatMulDiv_zero_num_p3 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP3.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP3.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

lemma onatAdd_zero_right_p3 (z u : Nat) :
    P2MP3.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP3.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

theorem strip23_q_bounds_p3
    {bt : P2MP3.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP3.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat (P2MP3.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP3.GaussSmallBridge.S_nat : ℝ) * P2MP3.GaussSmallBridge.bEx ω n| ≤ P2MP3.GaussSmallBridge.uSeq n ∧
      |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat (P2MP3.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP3.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP3.GaussSmallBridge.checkStrip P2MP3.GaussSmallBridge.S_nat P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.W6_HI_nat P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP3.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP3.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP3.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP3.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p3, onatAdd_zero_right_p3] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP3.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat v0r - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat v0i - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vtr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vti - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vt2r - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vt2i - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP3.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP3.GaussSmallBridge.E_SUM)
      (hok : (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) * (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) * (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP3.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP3.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP3.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP3.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP3.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hokUd)


theorem leaf_extract_p3
    {bt : P2MP3.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP3.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP3.GaussSmallBridge.checkFastDTree P2MP3.GaussSmallBridge.S_nat
      P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.PI0_DEN_nat
      P2MP3.GaussSmallBridge.W6_NUM_nat P2MP3.GaussSmallBridge.W6_HI_nat
      P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat
      P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP3.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP3.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP3.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP3.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP3.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP3.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP3.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP3.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP3.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP3.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP3.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP3.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP3.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP3.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP3.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP3.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP3.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP3.GaussSmallBridge.pi0R := by
    unfold P2MP3.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP3.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP3.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP3.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP3.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP3.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP3.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP3.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0r -
      P2MP3.GaussSmallBridge.PAD_nat
    let iLo := P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0i -
      P2MP3.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP3.GaussSmallBridge.PAD_nat ≤
          P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP3.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
          (P2MP3.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP3.GaussSmallBridge.PAD_nat ≤
          P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP3.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
          (P2MP3.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP3.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP3.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dvdr +
          P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
        (P2MP3.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dvdi +
          P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
        (P2MP3.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP3.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p3 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP3.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP3.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP3.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP3.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p3, ← S_nat_eq_p1_p3, ← ERRD_nat_eq_p1_p3,
      ← ERR0_nat_eq_p1_p3] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p3, ← S_nat_eq_p1_p3, ← ERRD_nat_eq_p1_p3, ← ERR0_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hnum



lemma onatMulDiv_zero_num_p4 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP4.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP4.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

lemma onatAdd_zero_right_p4 (z u : Nat) :
    P2MP4.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP4.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

theorem strip23_q_bounds_p4
    {bt : P2MP4.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP4.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat (P2MP4.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP4.GaussSmallBridge.S_nat : ℝ) * P2MP4.GaussSmallBridge.bEx ω n| ≤ P2MP4.GaussSmallBridge.uSeq n ∧
      |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat (P2MP4.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP4.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP4.GaussSmallBridge.checkStrip P2MP4.GaussSmallBridge.S_nat P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.W6_HI_nat P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP4.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP4.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP4.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP4.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p4, onatAdd_zero_right_p4] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP4.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat v0r - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat v0i - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vtr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vti - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vt2r - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vt2i - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP4.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP4.GaussSmallBridge.E_SUM)
      (hok : (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) * (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) * (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP4.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP4.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP4.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP4.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP4.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hokUd)


theorem leaf_extract_p4
    {bt : P2MP4.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP4.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP4.GaussSmallBridge.checkFastDTree P2MP4.GaussSmallBridge.S_nat
      P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.PI0_DEN_nat
      P2MP4.GaussSmallBridge.W6_NUM_nat P2MP4.GaussSmallBridge.W6_HI_nat
      P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat
      P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP4.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP4.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP4.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP4.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP4.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP4.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP4.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP4.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP4.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP4.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP4.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP4.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP4.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP4.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP4.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP4.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP4.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP4.GaussSmallBridge.pi0R := by
    unfold P2MP4.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP4.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP4.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP4.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP4.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP4.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP4.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP4.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0r -
      P2MP4.GaussSmallBridge.PAD_nat
    let iLo := P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0i -
      P2MP4.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP4.GaussSmallBridge.PAD_nat ≤
          P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP4.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
          (P2MP4.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP4.GaussSmallBridge.PAD_nat ≤
          P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP4.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
          (P2MP4.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP4.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP4.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dvdr +
          P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
        (P2MP4.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dvdi +
          P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
        (P2MP4.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP4.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p4 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP4.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP4.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP4.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP4.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p4, ← S_nat_eq_p1_p4, ← ERRD_nat_eq_p1_p4,
      ← ERR0_nat_eq_p1_p4] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p4, ← S_nat_eq_p1_p4, ← ERRD_nat_eq_p1_p4, ← ERR0_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hnum





theorem cfast_split_p1
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP1.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP1.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP1.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h

theorem leaf_extract_dt_p1
    {bt : P2MP1.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP1.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP1.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP1.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP1.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP1.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP1.GaussSmallBridge.checkFastDTree P2MP1.GaussSmallBridge.S_nat
      P2MP1.GaussSmallBridge.Z_nat P2MP1.GaussSmallBridge.PI0_DEN_nat
      P2MP1.GaussSmallBridge.W6_NUM_nat P2MP1.GaussSmallBridge.W6_HI_nat
      P2MP1.GaussSmallBridge.ERR0_nat P2MP1.GaussSmallBridge.ERRD_nat
      P2MP1.GaussSmallBridge.ERRT_nat P2MP1.GaussSmallBridge.ERRT2_nat dNeg dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP1.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p1 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p1_lit
    {bt : P2MP1.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP1.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP1.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP1.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP1.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP1.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP1.GaussSmallBridge.checkFastDTree 1208925819614629174706176
      1329227995784915872903807060280344576 100000000000
      1884955592154 22787714841819531240894044
      1549904896941832275265 201487636602438195785
      60446290980731458736 120892581961462917471 dNeg dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP1.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact leaf_extract_dt_p1 dt hdt hk_inv (by
    simpa only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.Z_nat_eq, P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP1.GaussSmallBridge.ERRT2_nat_eq] using hchk)
    hnum δ hδbox h1lo h1hi h2lo h2hi

theorem cfast_split_p2
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP2.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP2.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP2.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


theorem cfast_split_p3
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP3.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP3.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP3.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


theorem cfast_split_p4
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP4.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP4.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP4.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


theorem leaf_extract_dt_p2
    {bt : P2MP2.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP2.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP2.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP2.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP2.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP2.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP2.GaussSmallBridge.checkFastDTree P2MP2.GaussSmallBridge.S_nat
      P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.PI0_DEN_nat
      P2MP2.GaussSmallBridge.W6_NUM_nat P2MP2.GaussSmallBridge.W6_HI_nat
      P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat
      P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP2.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p2 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p2_lit
    {bt : P2MP2.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP2.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP2.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP2.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP2.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP2.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP2.GaussSmallBridge.checkFastDTree 1208925819614629174706176
      1329227995784915872903807060280344576 100000000000
      1884955592154 22787714841819531240894044
      1549904896941832275265 201487636602438195785
      60446290980731458736 120892581961462917471 dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP2.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact leaf_extract_dt_p2 dt hdt hk_inv (by
    simpa only [P2MP2.GaussSmallBridge.S_nat_eq, P2MP2.GaussSmallBridge.Z_nat_eq, P2MP2.GaussSmallBridge.PI0_DEN_nat_eq, P2MP2.GaussSmallBridge.W6_NUM_nat_eq, P2MP2.GaussSmallBridge.W6_HI_nat_eq, P2MP2.GaussSmallBridge.ERR0_nat_eq, P2MP2.GaussSmallBridge.ERRD_nat_eq, P2MP2.GaussSmallBridge.ERRT_nat_eq, P2MP2.GaussSmallBridge.ERRT2_nat_eq] using hchk)
    hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p3
    {bt : P2MP3.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP3.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP3.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP3.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP3.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP3.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP3.GaussSmallBridge.checkFastDTree P2MP3.GaussSmallBridge.S_nat
      P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.PI0_DEN_nat
      P2MP3.GaussSmallBridge.W6_NUM_nat P2MP3.GaussSmallBridge.W6_HI_nat
      P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat
      P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP3.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p3 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p3_lit
    {bt : P2MP3.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP3.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP3.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP3.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP3.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP3.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP3.GaussSmallBridge.checkFastDTree 1208925819614629174706176
      1329227995784915872903807060280344576 100000000000
      1884955592154 22787714841819531240894044
      1549904896941832275265 201487636602438195785
      60446290980731458736 120892581961462917471 dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP3.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact leaf_extract_dt_p3 dt hdt hk_inv (by
    simpa only [P2MP3.GaussSmallBridge.S_nat_eq, P2MP3.GaussSmallBridge.Z_nat_eq, P2MP3.GaussSmallBridge.PI0_DEN_nat_eq, P2MP3.GaussSmallBridge.W6_NUM_nat_eq, P2MP3.GaussSmallBridge.W6_HI_nat_eq, P2MP3.GaussSmallBridge.ERR0_nat_eq, P2MP3.GaussSmallBridge.ERRD_nat_eq, P2MP3.GaussSmallBridge.ERRT_nat_eq, P2MP3.GaussSmallBridge.ERRT2_nat_eq] using hchk)
    hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p4
    {bt : P2MP4.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP4.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP4.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP4.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP4.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP4.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP4.GaussSmallBridge.checkFastDTree P2MP4.GaussSmallBridge.S_nat
      P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.PI0_DEN_nat
      P2MP4.GaussSmallBridge.W6_NUM_nat P2MP4.GaussSmallBridge.W6_HI_nat
      P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat
      P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP4.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p4 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

theorem leaf_extract_dt_p4_lit
    {bt : P2MP4.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP4.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP4.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP4.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP4.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP4.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP4.GaussSmallBridge.checkFastDTree 1208925819614629174706176
      1329227995784915872903807060280344576 100000000000
      1884955592154 22787714841819531240894044
      1549904896941832275265 201487636602438195785
      60446290980731458736 120892581961462917471 dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP4.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  exact leaf_extract_dt_p4 dt hdt hk_inv (by
    simpa only [P2MP4.GaussSmallBridge.S_nat_eq, P2MP4.GaussSmallBridge.Z_nat_eq, P2MP4.GaussSmallBridge.PI0_DEN_nat_eq, P2MP4.GaussSmallBridge.W6_NUM_nat_eq, P2MP4.GaussSmallBridge.W6_HI_nat_eq, P2MP4.GaussSmallBridge.ERR0_nat_eq, P2MP4.GaussSmallBridge.ERRD_nat_eq, P2MP4.GaussSmallBridge.ERRT_nat_eq, P2MP4.GaussSmallBridge.ERRT2_nat_eq] using hchk)
    hnum δ hδbox h1lo h1hi h2lo h2hi



end TestSD

end SmallDeltaAux

end LeanLab.HelfgottMajor.Decomp431a
