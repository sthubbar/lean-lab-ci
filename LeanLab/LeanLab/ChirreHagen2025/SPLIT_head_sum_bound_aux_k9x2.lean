import LeanLab.LiuWang2002.P2M655Range28
import LeanLab.Ported.Prove2Me.LL_Decomp368b_primorial_c3

/-!
Auxiliary certificates for `ChirreHagen2025/SPLIT_head_sum_bound` (chat tag k9x2).
All declarations are new and carry the `_k9x2` tag. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ818

open LeanLab.LiuWang2002.P2M655.ThetaSieve
open LeanLab.Ported.Prove2Me.Task664

set_option Elab.async false

theorem p2m_two_sided_k9x2 :
    ∀ (s : Seg) (l : List Seg),
      chainOK (s :: l) = true →
      (∀ x ∈ s :: l, (Seg.bok x) = true) →
      ((((Seg.lo s : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L s) - 1) ∧
        (Q : ℝ) * th ((Seg.L s) - 1) ≤ ((Seg.hi s : ℕ) : ℝ))) →
      ∀ x ∈ s :: l,
        ((((Seg.lo x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) - 1) ∧
          (Q : ℝ) * th ((Seg.L x) - 1) ≤ ((Seg.hi x : ℕ) : ℝ)) ∧
         (((Seg.lo' x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) + 2 * (Seg.W x) - 1) ∧
           (Q : ℝ) * th ((Seg.L x) + 2 * (Seg.W x) - 1) ≤ ((Seg.hi' x : ℕ) : ℝ))) := by
  intro s l
  induction l generalizing s with
  | nil =>
    intro hc hbok hI x hx
    rw [List.mem_singleton] at hx
    subst x
    exact ⟨hI, bseg_sound s (hbok s List.mem_cons_self) hI⟩
  | cons t r ih =>
    intro hc hbok hI x hx
    have hc' := hc
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hc'
    rcases hc' with ⟨⟨⟨hL, hlo⟩, hhi⟩, hrest⟩
    have hs := bseg_sound s (hbok s List.mem_cons_self) hI
    have hIt : ((((Seg.lo t : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L t) - 1) ∧
        (Q : ℝ) * th ((Seg.L t) - 1) ≤ ((Seg.hi t : ℕ) : ℝ))) := by
      rw [← hL, ← hlo, ← hhi]
      exact hs
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨hI, hs⟩
    · exact ih t hrest (fun y hy => hbok y (List.mem_cons_of_mem s hy)) hIt x hxr

theorem p2m_all_seg_bounds_k9x2
    (x : Seg) (hx : x ∈ LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll) :
    ((((Seg.lo x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) - 1) ∧
      (Q : ℝ) * th ((Seg.L x) - 1) ≤ ((Seg.hi x : ℕ) : ℝ)) ∧
     (((Seg.lo' x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) + 2 * (Seg.W x) - 1) ∧
       (Q : ℝ) * th ((Seg.L x) + 2 * (Seg.W x) - 1) ≤ ((Seg.hi' x : ℕ) : ℝ))) := by
  have hmem : x ∈ PrimData0.s0 :: LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll.tail :=
    hx
  have hI : ((((Seg.lo PrimData0.s0 : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L PrimData0.s0) - 1) ∧
      (Q : ℝ) * th ((Seg.L PrimData0.s0) - 1) ≤ ((Seg.hi PrimData0.s0 : ℕ) : ℝ))) := by
    have hs := LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll_s0
    rw [hs.1, hs.2.1, hs.2.2]
    exact Inv_three
  have hc : chainOK (PrimData0.s0 :: LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll.tail) = true :=
    LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll_chain
  have hb : ∀ y ∈ PrimData0.s0 :: LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll.tail,
      (Seg.bok y) = true :=
    LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll_bok
  exact p2m_two_sided_k9x2 PrimData0.s0 _ hc hb hI x hmem

theorem p2m_prim10_lo_k9x2 :
    (183678989964445108978597099 : ℝ) ≤ (Q : ℝ) * th (9961475 - 1) := by
  have hmem : PrimData10.s6 ∈ LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll := by
    simp [LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll, PrimData10.segs]
  have hb := (p2m_all_seg_bounds_k9x2 PrimData10.s6 hmem).1.1
  have hlo : (Seg.lo PrimData10.s6 : ℕ) = 183678989964445108978597099 := by decide +kernel
  have hL : Seg.L PrimData10.s6 = 9961475 := by decide +kernel
  rw [hlo, hL] at hb
  simpa using hb

theorem p2m_prim10_hi_k9x2 :
    (Q : ℝ) * th (9961475 - 1) ≤ (183678989964445112461770436 : ℝ) := by
  have hmem : PrimData10.s6 ∈ LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll := by
    simp [LeanLab.LiuWang2002.P2M655.Range28.Certificate.PAll, PrimData10.segs]
  have hb := (p2m_all_seg_bounds_k9x2 PrimData10.s6 hmem).1.2
  have hhi : (Seg.hi PrimData10.s6 : ℕ) = 183678989964445112461770436 := by decide +kernel
  have hL : Seg.L PrimData10.s6 = 9961475 := by decide +kernel
  rw [hhi, hL] at hb
  simpa using hb

theorem p2m_seg_to_10m_lo_k9x2 :
    (184378514847330196837213373 : ℝ) ≤ (Q : ℝ) * th (10000000) := by
  let s : Seg := ⟨183678989964445108978597099, 183678989964445112461770436, 9961475, 19263, [],
    184378514847330196837213373, 184378514847330200333654995⟩
  have hbok : (Seg.bok s) = true := by decide +kernel
  have hlo : (Seg.lo s : ℕ) = 183678989964445108978597099 := rfl
  have hL : Seg.L s = 9961475 := rfl
  have hI : ((((Seg.lo s : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L s) - 1) ∧
      (Q : ℝ) * th ((Seg.L s) - 1) ≤ ((Seg.hi s : ℕ) : ℝ))) := by
    rw [hlo, hL]
    exact ⟨p2m_prim10_lo_k9x2, p2m_prim10_hi_k9x2⟩
  have hs := (bseg_sound s hbok hI).1
  have hlo' : (Seg.lo' s : ℕ) = 184378514847330196837213373 := rfl
  have hend : Seg.L s + 2 * Seg.W s - 1 = 10000000 := by decide +kernel
  rw [hlo', hend] at hs
  simpa using hs


section LowerCheckK9x2

open LeanLab.Ported.Prove2Me.Task664

theorem log_lin_lo_k9x2 (L a : ℕ) (hL : 1 ≤ L) (hLa : L ≤ a)
    (logL : ℕ) (hlogL : (logL : ℝ) ≤ (ThetaSieve.Q : ℝ) * Real.log (L : ℝ)) :
    (((logL + (ThetaSieve.Q * (a - L)) / a : ℕ) : ℝ) ≤
      (ThetaSieve.Q : ℝ) * Real.log (a : ℝ)) := by
  have hapos : (0 : ℝ) < (a : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < L) hLa)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hdiv : (((ThetaSieve.Q * (a - L)) / a : ℕ) : ℝ) ≤
      (ThetaSieve.Q : ℝ) * ((a - L : ℕ) : ℝ) / (a : ℝ) := by
    have h := PrimC3Cert.floor_div_le (ThetaSieve.Q * (a - L)) a (by omega : 0 < a)
    simpa [Nat.cast_mul] using h
  have hratio : ((a - L : ℕ) : ℝ) / (a : ℝ) ≤ Real.log (a : ℝ) - Real.log (L : ℝ) := by
    have hx : 0 < (L : ℝ) / (a : ℝ) := div_pos hLpos hapos
    have hle := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div hLpos.ne' hapos.ne'] at hle
    have hsub : ((a - L : ℕ) : ℝ) = (a : ℝ) - (L : ℝ) := by
      rw [Nat.cast_sub hLa]
    have h2 : (1 : ℝ) - (L : ℝ) / (a : ℝ) = ((a : ℝ) - (L : ℝ)) / (a : ℝ) := by
      field_simp [hapos.ne']
    rw [hsub]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio (le_of_lt PrimC3Cert.Q_pos)
  have hQeq : (ThetaSieve.Q : ℝ) * ((a - L : ℕ) : ℝ) / (a : ℝ) =
      (ThetaSieve.Q : ℝ) * (((a - L : ℕ) : ℝ) / (a : ℝ)) := by ring
  have hdiv' : (((ThetaSieve.Q * (a - L)) / a : ℕ) : ℝ) ≤
      (ThetaSieve.Q : ℝ) * (((a - L : ℕ) : ℝ) / (a : ℝ)) := by
    linarith [hdiv, hQeq]
  have hsum : (((logL + (ThetaSieve.Q * (a - L)) / a : ℕ)) : ℝ) ≤
      (ThetaSieve.Q : ℝ) * Real.log (L : ℝ) +
        (ThetaSieve.Q : ℝ) * (((a - L : ℕ) : ℝ) / (a : ℝ)) := by
    push_cast
    exact add_le_add hlogL hdiv'
  calc (((logL + (ThetaSieve.Q * (a - L)) / a : ℕ)) : ℝ)
      ≤ (ThetaSieve.Q : ℝ) * Real.log (L : ℝ) +
          (ThetaSieve.Q : ℝ) * (((a - L : ℕ) : ℝ) / (a : ℝ)) := hsum
    _ ≤ (ThetaSieve.Q : ℝ) * Real.log (L : ℝ) +
          (ThetaSieve.Q : ℝ) * (Real.log (a : ℝ) - Real.log (L : ℝ)) := by linarith
    _ = (ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by ring

theorem oblock_ge_lg_k9x2 (a w lg : ℕ) (ha : 1 ≤ a)
    (hlg : (lg : ℝ) ≤ (ThetaSieve.Q : ℝ) * Real.log (a : ℝ)) :
    (PrimC3Cert.ocount a w : ℝ) * (lg : ℝ) ≤ (ThetaSieve.Q : ℝ) * PrimC3Cert.oblock a w := by
  have hQ0 : (0 : ℝ) ≤ ThetaSieve.Q := le_of_lt PrimC3Cert.Q_pos
  have haposR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  set S := (Finset.range w).filter (fun i => (a + 2 * i).Prime) with hS
  have hterm : ∀ i ∈ S, (lg : ℝ) ≤ (ThetaSieve.Q : ℝ) * Real.log (a + 2 * i : ℕ) := by
    intro i hi
    have hiw : i < w := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hmono : (a : ℝ) ≤ (a + 2 * i : ℕ) := by push_cast; linarith
    have hlog := Real.log_le_log haposR hmono
    have hm := mul_le_mul_of_nonneg_left hlog hQ0
    linarith [hlg, hm]
  have hsum := Finset.sum_le_sum (s := S) hterm
  have hleft : (∑ i ∈ S, (lg : ℝ)) = (PrimC3Cert.ocount a w : ℝ) * (lg : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hright : (∑ i ∈ S, (ThetaSieve.Q : ℝ) * Real.log (a + 2 * i : ℕ)) =
      (ThetaSieve.Q : ℝ) * PrimC3Cert.oblock a w := by
    rw [← Finset.mul_sum]
    congr 1
    unfold PrimC3Cert.oblock
    rw [← Finset.sum_filter]
  rw [hleft, hright] at hsum
  exact hsum

end LowerCheckK9x2


section ChainSoundK9x2

open LeanLab.Ported.Prove2Me.Task664

theorem lo_update_k9x2 (Ls off Wseg w : ℕ)
    (hodd : Ls % 2 = 1) (h3 : 3 ≤ Ls) (hw : 0 < w) (hwW : w ≤ Wseg)
    (hoff : off ≤ Wseg) (hoffw : off + w ≤ Wseg)
    (hB : Ls + 2 * Wseg ≤ 60001 * 60001)
    (lo : ℕ) (hlo : (lo : ℝ) ≤ (ThetaSieve.Q : ℝ) * PrimC3Cert.th (Ls + 2 * off - 1))
    (x : ℕ) (hx : x = ThetaSieve.survivors Ls Wseg >>> off) :
    let a := Ls + 2 * off
    let lg := ThetaSieve.LLo Ls + (ThetaSieve.Q * (2 * off)) / a
    (((lo + ThetaSieve.popcountW w (x % 2 ^ w) * lg : ℕ) : ℝ) ≤
      (ThetaSieve.Q : ℝ) * PrimC3Cert.th (Ls + 2 * (off + w) - 1)) := by
  intro a lg
  have haodd : a % 2 = 1 := by omega
  have ha3 : 3 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hLs1 : 1 ≤ Ls := by omega
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hQpos : (0 : ℝ) < (ThetaSieve.Q : ℝ) := PrimC3Cert.Q_pos
  have hLL : (ThetaSieve.LLo Ls : ℝ) ≤ (ThetaSieve.Q : ℝ) * Real.log (Ls : ℝ) :=
    PrimC3Cert.LLo_le hLs1
  have hlgR : ((lg : ℕ) : ℝ) ≤ (ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
    simpa [lg, a] using log_lin_lo_k9x2 Ls a hLs1 (by omega : Ls ≤ a) (ThetaSieve.LLo Ls) hLL
  have hx2 : x % 2 ^ w = ((ThetaSieve.survivors Ls Wseg >>> off) % 2 ^ w) := by rw [hx]
  have hcnt : ThetaSieve.popcountW w (x % 2 ^ w) = PrimC3Cert.ocount a w := by
    rw [hx2]
    have hwin := PrimC3Cert.window_count (L := Ls) (W := Wseg) (off := off) (w := w)
      hodd h3 hB hoffw
    simpa [a] using hwin
  have hob := oblock_ge_lg_k9x2 a w lg ha1 hlgR
  have hblk := PrimC3Cert.th_block (a := a) ha3 haodd w
  have hlo' : (lo : ℝ) ≤ (ThetaSieve.Q : ℝ) * PrimC3Cert.th (a - 1) := by
    simpa [a, mul_comm] using hlo
  have hnext : (lo + ThetaSieve.popcountW w (x % 2 ^ w) * lg : ℕ) =
      lo + PrimC3Cert.ocount a w * lg := by rw [hcnt]
  have htarget : Ls + 2 * (off + w) - 1 = a + 2 * w - 1 := by omega
  rw [hnext, htarget, hblk]
  have hcast : ((lo + PrimC3Cert.ocount a w * lg : ℕ) : ℝ) =
      (lo : ℝ) + (PrimC3Cert.ocount a w : ℝ) * (lg : ℝ) := by push_cast; ring
  rw [hcast]
  nlinarith [hlo', hob]

theorem nat_rec_shift_k9x2 {α : Type} (a : α) (g : α → α) :
    ∀ n : ℕ,
      Nat.rec (motive := fun _ : ℕ => α) a (fun _ s => g s) (n + 1) =
      Nat.rec (motive := fun _ : ℕ => α) (g a) (fun _ s => g s) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show g (Nat.rec (motive := fun _ : ℕ => α) a (fun _ s => g s) (k + 1)) =
      g (Nat.rec (motive := fun _ : ℕ => α) (g a) (fun _ s => g s) k)
    exact congrArg g ih

theorem lo_step_iter_k9x2
    (Wseg w : ℕ) (hw : 0 < w) (hwW : w ≤ Wseg) (hWmod : Wseg % w = 0)
    (step : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat))
    (hstep : step = fun st => match st with
      | none => none
      | some (Ls, off, lo, x) =>
          if off + w ≤ Wseg then
            let a := Ls + 2 * off
            let lg := ThetaSieve.LLo Ls + (ThetaSieve.Q * (2 * off)) / a
            some (Ls, off + w, lo + ThetaSieve.popcountW w (x % 2 ^ w) * lg, x >>> w)
          else
            let a := Ls + 2 * off
            let x' := ThetaSieve.survivors a Wseg
            let lg := ThetaSieve.LLo a
            some (a, w, lo + ThetaSieve.popcountW w (x' % 2 ^ w) * lg, x' >>> w))
    : ∀ (N Ls off lo x M : ℕ),
        Ls % 2 = 1 → 3 ≤ Ls → off ≤ Wseg → off % w = 0 →
        Ls + 2 * off + 2 * N * w ≤ M →
        M + 2 * Wseg ≤ 60001 * 60001 →
        (lo : ℝ) ≤ (ThetaSieve.Q : ℝ) * PrimC3Cert.th (Ls + 2 * off - 1) →
        x = ThetaSieve.survivors Ls Wseg >>> off →
        match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
            (some (Ls, off, lo, x)) (fun _ s => step s) N with
        | none => True
        | some t => (t.2.2.1 : ℝ) ≤ (ThetaSieve.Q : ℝ) *
            PrimC3Cert.th (t.1 + 2 * t.2.1 - 1) := by
  intro N
  induction N with
  | zero =>
    intro Ls off lo x M hodd h3 hoff hmod hM hMB hlo hx
    simpa using hlo
  | succ n ih =>
    intro Ls off lo x M hodd h3 hoff hmod hM hMB hlo hx
    rw [nat_rec_shift_k9x2 (some (Ls, off, lo, x)) step n]
    by_cases hcase : off + w ≤ Wseg
    · have hinit : step (some (Ls, off, lo, x)) =
          some (Ls, off + w,
            lo + ThetaSieve.popcountW w (x % 2 ^ w) *
              (ThetaSieve.LLo Ls + (ThetaSieve.Q * (2 * off)) / (Ls + 2 * off)),
            x >>> w) := by
        rw [hstep]
        dsimp only
        rw [if_pos hcase]
      rw [hinit]
      have hM'' : Ls + 2 * (off + w) + 2 * n * w ≤ M := by
        rw [show Ls + 2 * (off + w) + 2 * n * w =
          Ls + 2 * off + 2 * (n + 1) * w by ring]
        exact hM
      have hmod' : (off + w) % w = 0 := by
        rw [Nat.add_mod, Nat.mod_self, add_zero, hmod]
        exact Nat.zero_mod w
      have hx' : x >>> w = ThetaSieve.survivors Ls Wseg >>> (off + w) := by
        rw [hx, Nat.shiftRight_add]
      have hlg := lo_update_k9x2 Ls off Wseg w hodd h3 hw hwW hoff hcase
        (by omega : Ls + 2 * Wseg ≤ 60001 * 60001) lo hlo x hx
      exact ih Ls (off + w)
        (lo + ThetaSieve.popcountW w (x % 2 ^ w) *
          (ThetaSieve.LLo Ls + (ThetaSieve.Q * (2 * off)) / (Ls + 2 * off)))
        (x >>> w) M hodd h3 hcase hmod' hM'' hMB hlg hx'
    · have hoffeq : off = Wseg := by
        have hdw : ∃ t, off = w * t := by
          refine ⟨off / w, ?_⟩
          have hdvd : w ∣ off := Nat.dvd_of_mod_eq_zero hmod
          rw [Nat.mul_comm]
          exact (Nat.div_mul_cancel hdvd).symm
        have hdW : ∃ s, Wseg = w * s := by
          refine ⟨Wseg / w, ?_⟩
          have hdvd : w ∣ Wseg := Nat.dvd_of_mod_eq_zero hWmod
          rw [Nat.mul_comm]
          exact (Nat.div_mul_cancel hdvd).symm
        rcases hdw with ⟨t, ht⟩
        rcases hdW with ⟨s, hs⟩
        have hts : t ≤ s := by
          have hle : w * t ≤ Wseg := by rw [← ht]; exact hoff
          rw [hs] at hle
          exact Nat.le_of_mul_le_mul_left hle hw
        have hgt : ¬ (t + 1 ≤ s) := by
          intro hle
          apply hcase
          rw [ht, hs]
          have hstepw : w * t + w ≤ w * s := by
            calc w * t + w = w * (t + 1) := by ring
              _ ≤ w * s := Nat.mul_le_mul_left w hle
          linarith
        have hts' : t = s := by omega
        rw [ht, hs, hts']
      have hinit : step (some (Ls, off, lo, x)) =
          some (Ls + 2 * off, w,
            lo + ThetaSieve.popcountW w
              (ThetaSieve.survivors (Ls + 2 * off) Wseg % 2 ^ w) *
              ThetaSieve.LLo (Ls + 2 * off),
            ThetaSieve.survivors (Ls + 2 * off) Wseg >>> w) := by
        rw [hstep]
        dsimp only
        rw [if_neg hcase]
      rw [hinit]
      have hoddA : (Ls + 2 * off) % 2 = 1 := by omega
      have h3A : 3 ≤ Ls + 2 * off := by omega
      have hB : (Ls + 2 * off) + 2 * Wseg ≤ 60001 * 60001 := by
        have hleM : Ls + 2 * off ≤ M := by omega
        omega
      have hstepres := lo_update_k9x2 (Ls + 2 * off) 0 Wseg w hoddA h3A hw hwW
        (by omega) (by omega) hB lo (by simpa using hlo)
        (ThetaSieve.survivors (Ls + 2 * off) Wseg) (by simp)
      have hstepres' : (((lo + ThetaSieve.popcountW w
            (ThetaSieve.survivors (Ls + 2 * off) Wseg % 2 ^ w) *
              ThetaSieve.LLo (Ls + 2 * off) : ℕ) : ℝ) ≤
          (ThetaSieve.Q : ℝ) * PrimC3Cert.th ((Ls + 2 * off) + 2 * w - 1)) := by
        simpa [mul_zero, zero_div, add_zero] using hstepres
      have hM'' : (Ls + 2 * off) + 2 * w + 2 * n * w ≤ M := by
        rw [show (Ls + 2 * off) + 2 * w + 2 * n * w =
          Ls + 2 * off + 2 * (n + 1) * w by ring]
        exact hM
      exact ih (Ls + 2 * off) w
        (lo + ThetaSieve.popcountW w
          (ThetaSieve.survivors (Ls + 2 * off) Wseg % 2 ^ w) *
          ThetaSieve.LLo (Ls + 2 * off))
        (ThetaSieve.survivors (Ls + 2 * off) Wseg >>> w) M
        hoddA h3A (by omega : w ≤ Wseg) (by simp : w % w = 0)
        hM'' hMB hstepres' rfl

theorem upper_chain_aux_k9x2 (c A k w : ℕ) :
    ∀ (t : ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ)),
      ((t :: rest).all (fun u => decide (PrimC3Cert.primSeg c A u.1 k w u.2.1 = some u.2.2)) = true) →
      (((t :: rest).zip (t :: rest).tail).all
        (fun p => decide (p.2.1 = p.1.1 + 2 * (k * w) ∧ p.2.2.1 = p.1.2.2)) = true) →
      ((ThetaSieve.Q : ℝ) * PrimC3Cert.th (t.1 - 1) ≤ (t.2.1 : ℝ)) →
      ((∀ n : ℕ, A < n → t.1 ≤ n →
          n < t.1 + (t :: rest).length * (2 * (k * w)) → (ThetaSieve.Q : ℝ) * PrimC3Cert.th n < n * c) ∧
       ∀ (last : ℕ × ℕ × ℕ), (t :: rest).getLast? = some last →
         (ThetaSieve.Q : ℝ) * PrimC3Cert.th (last.1 + 2 * (k * w) - 1) ≤ (last.2.2 : ℝ)) := by
  intro t rest
  induction rest generalizing t with
  | nil =>
    intro hok hchain hI
    have hokall := List.all_eq_true.mp hok
    have hseg : PrimC3Cert.primSeg c A t.1 k w t.2.1 = some t.2.2 :=
      of_decide_eq_true (hokall t (by simp))
    have hres := PrimC3Cert.primSeg_sound
      (c := c) (A := A) (L := t.1) (k := k) (w := w)
      (hi := t.2.1) (hi' := t.2.2) hseg hI
    constructor
    · intro n hAn hlo hhi
      exact hres.2 n hAn hlo (by simpa using hhi)
    · intro last hlast
      have hlast' : last = t := Option.some.inj hlast.symm
      subst hlast'
      exact hres.1
  | cons u rest ih =>
    intro hok hchain hI
    have hokall := List.all_eq_true.mp hok
    have hseg_t : PrimC3Cert.primSeg c A t.1 k w t.2.1 = some t.2.2 :=
      of_decide_eq_true (hokall t (by simp))
    have hseg_tail : ((u :: rest).all (fun x => decide (PrimC3Cert.primSeg c A x.1 k w x.2.1 = some x.2.2)) = true) := by
      apply List.all_eq_true.mpr
      intro x hx
      exact hokall x (List.mem_cons_of_mem t hx)
    have hchain_all := List.all_eq_true.mp hchain
    have hp_mem : (t, u) ∈ (t :: u :: rest).zip (t :: u :: rest).tail := by simp
    have hp := of_decide_eq_true (hchain_all (t, u) hp_mem)
    have huL : u.1 = t.1 + 2 * (k * w) := hp.1
    have huHi : u.2.1 = t.2.2 := hp.2
    have hchain_tail : (((u :: rest).zip (u :: rest).tail).all
        (fun p => decide (p.2.1 = p.1.1 + 2 * (k * w) ∧ p.2.2.1 = p.1.2.2)) = true) := by
      apply List.all_eq_true.mpr
      intro p hp
      have hmem : p ∈ (t :: u :: rest).zip (t :: u :: rest).tail := by
        rcases p with ⟨aa, bb⟩
        simp only [List.zip_cons_cons, List.tail_cons] at hp ⊢
        simp only [List.mem_cons] at hp ⊢
        exact Or.inr hp
      exact hchain_all p hmem
    have hres := PrimC3Cert.primSeg_sound
      (c := c) (A := A) (L := t.1) (k := k) (w := w)
      (hi := t.2.1) (hi' := t.2.2) hseg_t hI
    have hI_tail : (ThetaSieve.Q : ℝ) * PrimC3Cert.th (u.1 - 1) ≤ (u.2.1 : ℝ) := by
      rw [huL, huHi]; exact hres.1
    have hIH := ih u hseg_tail hchain_tail hI_tail
    constructor
    · intro n hAn hlo hhi
      by_cases hn : n < t.1 + 2 * (k * w)
      · exact hres.2 n hAn hlo hn
      · apply hIH.1 n hAn
        · omega
        · have hlen : (t :: u :: rest).length = 1 + (u :: rest).length := by
            simp only [List.length_cons]; omega
          rw [hlen] at hhi
          have hEq : (t.1 + (1 + (u :: rest).length) * (2 * (k * w)))
              = u.1 + (u :: rest).length * (2 * (k * w)) := by
            rw [huL]; ring_nf
          exact (by rw [hEq] at hhi; exact hhi)
    · intro last hlast
      have hlast' : (u :: rest).getLast? = some last := by simpa using hlast
      exact hIH.2 last hlast'

end ChainSoundK9x2


section Leaf2K9x2

theorem sqrt_scaled_ge_k9x2 (p : ℕ) (hp : 1 ≤ p) :
    ((Nat.sqrt (p * 10000000000) : ℕ) : ℝ) / 100000 ≤ Real.sqrt (p : ℝ) := by
  have hsq : (Nat.sqrt (p * 10000000000)) ^ 2 ≤ p * 10000000000 := Nat.sqrt_le' _
  have hsqR : (((Nat.sqrt (p * 10000000000)) ^ 2 : ℕ) : ℝ) ≤ (p * 10000000000 : ℕ) := by exact_mod_cast hsq
  have h0 : (0 : ℝ) ≤ ((Nat.sqrt (p * 10000000000) : ℕ) : ℝ) / 100000 := by positivity
  have hpow : (((Nat.sqrt (p * 10000000000) : ℕ) : ℝ) / 100000) ^ 2 ≤ (p : ℝ) := by
    have hcast : (((Nat.sqrt (p * 10000000000)) ^ 2 : ℕ) : ℝ) = (((Nat.sqrt (p * 10000000000) : ℕ) : ℝ)) ^ 2 := by push_cast; ring
    rw [hcast] at hsqR
    have hdiv : (((Nat.sqrt (p * 10000000000) : ℕ) : ℝ)) ^ 2 / 10000000000 ≤
        (p * 10000000000 : ℕ) / 10000000000 := by
      apply div_le_div_of_nonneg_right hsqR (by norm_num)
    have e : (((Nat.sqrt (p * 10000000000) : ℕ) : ℝ) / 100000) ^ 2 =
        (((Nat.sqrt (p * 10000000000) : ℕ) : ℝ)) ^ 2 / 10000000000 := by
      norm_num [div_pow]
    rw [e]
    have hcancel : ((p * 10000000000 : ℕ) : ℝ) / 10000000000 = (p : ℝ) := by push_cast; norm_num
    rwa [hcancel] at hdiv
  have hs := (Real.le_sqrt h0 (by exact_mod_cast Nat.zero_le p)).mpr hpow
  simpa [Real.sqrt_sq h0] using hs

theorem ceil_div_le_k9x2 (A M D : ℕ) (hM : 0 < M) (hD : 0 < D) :
    (A : ℝ) / (M : ℝ) ≤ (((A * D + M - 1) / M : ℕ) : ℝ) / (D : ℝ) := by
  set q : ℕ := (A * D + M - 1) / M with hq_def
  set t : ℕ := q * M with ht_def
  have hdiv : t + (A * D + M - 1) % M = A * D + M - 1 := by
    rw [ht_def, hq_def, mul_comm]
    exact Nat.div_add_mod (A * D + M - 1) M
  have hmodlt : (A * D + M - 1) % M < M := Nat.mod_lt _ hM
  have hqM : A * D ≤ t := by omega
  have hqM' : A * D ≤ q * M := by rwa [← ht_def]
  have hqR : (A : ℝ) * (D : ℝ) ≤ (q : ℝ) * (M : ℝ) := by exact_mod_cast hqM'
  rw [div_le_div_iff₀ (by exact_mod_cast hM) (by exact_mod_cast hD)]
  have hqdef : q = (A * D + M - 1) / M := hq_def
  rw [hqdef]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hqR

theorem term_le_cert_k9x2 (p : ℕ) (hp : 2 ≤ p) :
    (if p.Prime then
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
    else 0)
    ≤ ((((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
        (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
           (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) : ℕ)) : ℝ)
      / (1000000000000000 : ℝ) := by
  by_cases hpr : p.Prime
  · rw [if_pos hpr]
    have hp1 : 1 ≤ p := by omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hQpos : (0 : ℝ) < (18446744073709551616 : ℝ) := by norm_num
    have hQeq : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) = 18446744073709551616 := by
      unfold LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q
      norm_num
    have hLHi := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.le_LHi (n := p) hp1
    have hLHi' : (18446744073709551616 : ℝ) * Real.log (p : ℝ) ≤
        ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p : ℕ) : ℝ) := by
      rw [← hQeq]
      exact hLHi
    have hlog : Real.log (p : ℝ) ≤
        ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p : ℕ) : ℝ) / (18446744073709551616 : ℝ) := by
      rw [le_div_iff₀ hQpos]
      simpa [mul_comm] using hLHi'
    set s : ℕ := Nat.sqrt (p * 10000000000) with hs_def
    have hs0 : 0 < s := by
      rw [hs_def]
      apply Nat.sqrt_pos.mpr
      nlinarith
    have hs0R : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
    have hsge : (s : ℝ) / 100000 ≤ Real.sqrt (p : ℝ) := sqrt_scaled_ge_k9x2 p hp1
    have hsqrtpos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    have hdenpos : 0 < (s : ℝ) * ((p : ℝ) - 1) := mul_pos hs0R hpm1
    have hweight : 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
        (100000 : ℝ) / ((s : ℝ) * ((p : ℝ) - 1)) := by
      have hsmall : (0 : ℝ) < ((s : ℝ) / 100000) * ((p : ℝ) - 1) :=
        mul_pos (div_pos hs0R (by norm_num)) hpm1
      have hsmall_le : ((s : ℝ) / 100000) * ((p : ℝ) - 1) ≤
          Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hsge hpm1.le
      have h1 : 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
          1 / (((s : ℝ) / 100000) * ((p : ℝ) - 1)) :=
        one_div_le_one_div_of_le hsmall hsmall_le
      have e : (100000 : ℝ) / ((s : ℝ) * ((p : ℝ) - 1)) =
          1 / (((s : ℝ) / 100000) * ((p : ℝ) - 1)) := by field_simp
      rw [e]
      exact h1
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
    have hmain : Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
        (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p : ℕ) : ℝ) / (18446744073709551616 : ℝ)) *
          ((100000 : ℝ) / ((s : ℝ) * ((p : ℝ) - 1))) := by
      calc Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
          = Real.log (p : ℝ) * (1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by ring
        _ ≤ Real.log (p : ℝ) * ((100000 : ℝ) / ((s : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hweight hlog0
        _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)
    have halg : (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p : ℕ) : ℝ) / (18446744073709551616 : ℝ)) *
          ((100000 : ℝ) / ((s : ℝ) * ((p : ℝ) - 1))) =
        (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000 : ℕ) : ℝ)) /
          ((18446744073709551616 * s * (p - 1) : ℕ) : ℝ) := by
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
      rw [show ((18446744073709551616 * s * (p - 1) : ℕ) : ℝ) =
          18446744073709551616 * (s : ℝ) * ((p : ℝ) - 1) by
        push_cast; rw [hsub]]
      rw [show (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000 : ℕ) : ℝ)) =
          ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p : ℕ) : ℝ) * 100000 by push_cast; ring]
      field_simp
    rw [halg] at hmain
    have hMpos : 0 < 18446744073709551616 * s * (p - 1) := by
      have h1 : 0 < p - 1 := by omega
      positivity
    have hceil := ceil_div_le_k9x2
      (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000)
      (18446744073709551616 * s * (p - 1)) 1000000000000000 hMpos (by norm_num)
    have he : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 =
        LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000 * 1000000000000000 := by ring
    rw [he, hs_def]
    exact hmain.trans hceil
  · rw [if_neg hpr]
    apply div_nonneg (by positivity)
    positivity

theorem leaf2_block_le_k9x2 (b : ℕ) (hb : b < 7734) :
    (∑ i ∈ Finset.range 64,
      if (10001 + 128 * b + 2 * i).Prime then
        Real.log ((10001 + 128 * b + 2 * i : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 128 * b + 2 * i : ℕ) : ℝ) *
            (((10001 + 128 * b + 2 * i : ℕ) : ℝ) - 1))
      else 0)
    ≤ (((∑ i ∈ Finset.range 64,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * b)) % 2 ^ 64) i = true then
            (let p := 10001 + 128 * b + 2 * i
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0) : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  classical
  calc (∑ i ∈ Finset.range 64,
      if (10001 + 128 * b + 2 * i).Prime then
        Real.log ((10001 + 128 * b + 2 * i : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 128 * b + 2 * i : ℕ) : ℝ) *
            (((10001 + 128 * b + 2 * i : ℕ) : ℝ) - 1))
      else 0)
      ≤ ∑ i ∈ Finset.range 64,
          ((if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * b)) % 2 ^ 64) i = true then
            (let p := 10001 + 128 * b + 2 * i
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        set p : ℕ := 10001 + 128 * b + 2 * i with hpdef
        have hp2 : 2 ≤ p := by omega
        have hL : 10001 % 2 = 1 := by norm_num
        have h3 : 3 ≤ 10001 := by norm_num
        have hB : 10001 + 2 * 495000 ≤ 60001 * 60001 := by norm_num
        have hbit_eq : Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * b)) % 2 ^ 64) i =
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * b + i) := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simp [hi]
        by_cases hbit : Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * b)) % 2 ^ 64) i = true
        · have hbit' : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * b + i) = true := by
            rw [← hbit_eq]; exact hbit
          have hprime : p.Prime := by
            have hsp := (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.survivors_prime hL h3 hB
              (i := 64 * b + i) (by omega)).1 hbit'
            have heq : 10001 + 2 * (64 * b + i) = p := by omega
            rwa [heq] at hsp
          rw [if_pos hprime]
          have hterm := term_le_cert_k9x2 p hp2
          rw [if_pos hprime] at hterm
          rw [if_pos hbit]
          simpa [hpdef] using hterm
        · have hnp : ¬ p.Prime := by
            intro hp
            have hp' : (10001 + 2 * (64 * b + i)).Prime := by
              have heq : 10001 + 2 * (64 * b + i) = p := by omega
              rwa [heq]
            have htrue' : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * b + i) = true :=
              (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.survivors_prime hL h3 hB
                (i := 64 * b + i) (by omega)).2 hp'
            apply hbit
            rw [hbit_eq]; exact htrue'
          rw [if_neg hnp, if_neg hbit]
          simp
    _ = (((∑ i ∈ Finset.range 64,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * b)) % 2 ^ 64) i = true then
            (let p := 10001 + 128 * b + 2 * i
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0) : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
        rw [← Finset.sum_div]
        congr 1
        push_cast
        rfl

theorem leaf2_last_le_k9x2 :
    (∑ i ∈ Finset.range 24,
      if (10001 + 2 * (494976 + i)).Prime then
        Real.log ((10001 + 2 * (494976 + i) : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 2 * (494976 + i) : ℕ) : ℝ) *
            (((10001 + 2 * (494976 + i) : ℕ) : ℝ) - 1))
      else 0)
    ≤ (((∑ i ∈ Finset.range 24,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64) i = true then
            (let p := 10001 + 2 * (494976 + i)
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0) : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  classical
  calc (∑ i ∈ Finset.range 24,
      if (10001 + 2 * (494976 + i)).Prime then
        Real.log ((10001 + 2 * (494976 + i) : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 2 * (494976 + i) : ℕ) : ℝ) *
            (((10001 + 2 * (494976 + i) : ℕ) : ℝ) - 1))
      else 0)
      ≤ ∑ i ∈ Finset.range 24,
          ((if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64) i = true then
            (let p := 10001 + 2 * (494976 + i)
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        set p : ℕ := 10001 + 2 * (494976 + i) with hpdef
        have hp2 : 2 ≤ p := by omega
        have hL : 10001 % 2 = 1 := by norm_num
        have h3 : 3 ≤ 10001 := by norm_num
        have hB : 10001 + 2 * 495000 ≤ 60001 * 60001 := by norm_num
        have hbit_eq : Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64) i =
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * 7734 + i) := by
          have hi64 : i < 64 := by omega
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simp [hi64]
        by_cases hbit : Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64) i = true
        · have hbit' : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * 7734 + i) = true := by
            rw [← hbit_eq]; exact hbit
          have hprime : p.Prime := by
            have hsp := (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.survivors_prime hL h3 hB
              (i := 64 * 7734 + i) (by omega)).1 hbit'
            have heq : 10001 + 2 * (64 * 7734 + i) = p := by omega
            rwa [heq] at hsp
          rw [if_pos hprime]
          have hterm := term_le_cert_k9x2 p hp2
          rw [if_pos hprime] at hterm
          rw [if_pos hbit]
          simpa [hpdef] using hterm
        · have hnp : ¬ p.Prime := by
            intro hp
            have hp' : (10001 + 2 * (64 * 7734 + i)).Prime := by
              have heq : 10001 + 2 * (64 * 7734 + i) = p := by omega
              rwa [heq]
            have htrue' : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000).testBit (64 * 7734 + i) = true :=
              (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.survivors_prime hL h3 hB
                (i := 64 * 7734 + i) (by omega)).2 hp'
            apply hbit
            rw [hbit_eq]; exact htrue'
          rw [if_neg hnp, if_neg hbit]
          simp
    _ = (((∑ i ∈ Finset.range 24,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64) i = true then
            (let p := 10001 + 2 * (494976 + i)
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0) : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
        rw [← Finset.sum_div]
        congr 1
        push_cast
        rfl

theorem sum_range_blocks_k9x2 {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (step k : ℕ) :
    (∑ j ∈ Finset.range (step * k), g j)
      = ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range step, g (step * b + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : step * (k + 1) = step * k + step := by ring
    rw [hkn, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem leaf2_sum_target_k9x2 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))
    = ∑ i ∈ Finset.range 495000,
        if (10001 + 2 * i).Prime then
          Real.log ((10001 + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((10001 + 2 * i : ℕ) : ℝ) * (((10001 + 2 * i : ℕ) : ℝ) - 1))
        else 0 := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => 10001 + 2 * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hir, hpr⟩ := hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hpr⟩
  · intro i hi j hj hij
    omega
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp1, hp2⟩, hpr⟩ := hp
    have hpodd := hpr.odd_of_ne_two (by omega : p ≠ 2)
    rcases hpodd with ⟨k, hk⟩
    refine ⟨k - 5000, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · have hpk : 10001 + 2 * (k - 5000) = p := by omega
        simpa [hpk] using hpr
    · omega
  · intro i hi
    rfl



section Leaf2ChunksK9x2

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem leaf2_chunk_00_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (0 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (0 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 6711181837734 := by decide +kernel
theorem leaf2_chunk_01_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 2636531081979 := by decide +kernel
theorem leaf2_chunk_02_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 1489557552990 := by decide +kernel
theorem leaf2_chunk_03_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 1014788461245 := by decide +kernel
theorem leaf2_chunk_04_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 725652063196 := by decide +kernel
theorem leaf2_chunk_05_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 563858658326 := by decide +kernel
theorem leaf2_chunk_06_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 452564506490 := by decide +kernel
theorem leaf2_chunk_07_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 370238715813 := by decide +kernel
theorem leaf2_chunk_08_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 311978561125 := by decide +kernel
theorem leaf2_chunk_09_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 269702258994 := by decide +kernel
theorem leaf2_chunk_10_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 232759269462 := by decide +kernel
theorem leaf2_chunk_11_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 204587533555 := by decide +kernel
theorem leaf2_chunk_12_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 180687750772 := by decide +kernel
theorem leaf2_chunk_13_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 165406911578 := by decide +kernel
theorem leaf2_chunk_14_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 148273484084 := by decide +kernel
theorem leaf2_chunk_15_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 135199583718 := by decide +kernel
theorem leaf2_chunk_16_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 122437437696 := by decide +kernel
theorem leaf2_chunk_17_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 111707611138 := by decide +kernel
theorem leaf2_chunk_18_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 105087942588 := by decide +kernel
theorem leaf2_chunk_19_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (1900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (1900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 95814146556 := by decide +kernel
theorem leaf2_chunk_20_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 91013863342 := by decide +kernel
theorem leaf2_chunk_21_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 83736472246 := by decide +kernel
theorem leaf2_chunk_22_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 77313773841 := by decide +kernel
theorem leaf2_chunk_23_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 74399653400 := by decide +kernel
theorem leaf2_chunk_24_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 71093330699 := by decide +kernel
theorem leaf2_chunk_25_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 65375154902 := by decide +kernel
theorem leaf2_chunk_26_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 63088193155 := by decide +kernel
theorem leaf2_chunk_27_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 58044220573 := by decide +kernel
theorem leaf2_chunk_28_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 54300764847 := by decide +kernel
theorem leaf2_chunk_29_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (2900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (2900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 54112163081 := by decide +kernel
theorem leaf2_chunk_30_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 48891474354 := by decide +kernel
theorem leaf2_chunk_31_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 48833468658 := by decide +kernel
theorem leaf2_chunk_32_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 46189291485 := by decide +kernel
theorem leaf2_chunk_33_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 45096394352 := by decide +kernel
theorem leaf2_chunk_34_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 40837442038 := by decide +kernel
theorem leaf2_chunk_35_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 40310079365 := by decide +kernel
theorem leaf2_chunk_36_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 39353890516 := by decide +kernel
theorem leaf2_chunk_37_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 37348471051 := by decide +kernel
theorem leaf2_chunk_38_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 35502263445 := by decide +kernel
theorem leaf2_chunk_39_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (3900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (3900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 35170788987 := by decide +kernel
theorem leaf2_chunk_40_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 33181452139 := by decide +kernel
theorem leaf2_chunk_41_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 31605382910 := by decide +kernel
theorem leaf2_chunk_42_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 31207820158 := by decide +kernel
theorem leaf2_chunk_43_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 29890674769 := by decide +kernel
theorem leaf2_chunk_44_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 29200129378 := by decide +kernel
theorem leaf2_chunk_45_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 28136602681 := by decide +kernel
theorem leaf2_chunk_46_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 27317870603 := by decide +kernel
theorem leaf2_chunk_47_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 26462837604 := by decide +kernel
theorem leaf2_chunk_48_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 25106664036 := by decide +kernel
theorem leaf2_chunk_49_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (4900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (4900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 24601080554 := by decide +kernel
theorem leaf2_chunk_50_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 23799426433 := by decide +kernel
theorem leaf2_chunk_51_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 23426256175 := by decide +kernel
theorem leaf2_chunk_52_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 22871729986 := by decide +kernel
theorem leaf2_chunk_53_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 21789739885 := by decide +kernel
theorem leaf2_chunk_54_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 22089540318 := by decide +kernel
theorem leaf2_chunk_55_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 20797855064 := by decide +kernel
theorem leaf2_chunk_56_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 20521091758 := by decide +kernel
theorem leaf2_chunk_57_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 19283322263 := by decide +kernel
theorem leaf2_chunk_58_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 19478756004 := by decide +kernel
theorem leaf2_chunk_59_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (5900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (5900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 18884840868 := by decide +kernel
theorem leaf2_chunk_60_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 18600963984 := by decide +kernel
theorem leaf2_chunk_61_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 18044486572 := by decide +kernel
theorem leaf2_chunk_62_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 17507089466 := by decide +kernel
theorem leaf2_chunk_63_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 17465430902 := by decide +kernel
theorem leaf2_chunk_64_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 16443923828 := by decide +kernel
theorem leaf2_chunk_65_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 16249550324 := by decide +kernel
theorem leaf2_chunk_66_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 16330242315 := by decide +kernel
theorem leaf2_chunk_67_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 15755502618 := by decide +kernel
theorem leaf2_chunk_68_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6800 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6800 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 15333907877 := by decide +kernel
theorem leaf2_chunk_69_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (6900 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (6900 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 14702906731 := by decide +kernel
theorem leaf2_chunk_70_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7000 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7000 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 14868144123 := by decide +kernel
theorem leaf2_chunk_71_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7100 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7100 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 14389018594 := by decide +kernel
theorem leaf2_chunk_72_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7200 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7200 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 14138587702 := by decide +kernel
theorem leaf2_chunk_73_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7300 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7300 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 13437061124 := by decide +kernel
theorem leaf2_chunk_74_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7400 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7400 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 13547124490 := by decide +kernel
theorem leaf2_chunk_75_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7500 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7500 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 13067993811 := by decide +kernel
theorem leaf2_chunk_76_k9x2 :
  (∑ b ∈ Finset.range 100,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7600 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7600 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 12852757258 := by decide +kernel
theorem leaf2_chunk_77_k9x2 :
  (∑ b ∈ Finset.range 34,
      let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * (7700 + b))) % 2 ^ 64
      ∑ i ∈ Finset.range 64,
        if x.testBit i then
          (let p := 10001 + 128 * (7700 + b) + 2 * i
           (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
             (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
        else 0) ≤ 4338303989 := by decide +kernel
theorem leaf2_chunk_78_k9x2 :
  (∑ i ∈ Finset.range 24,
    let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>> (64 * 7734)) % 2 ^ 64
    if x.testBit i then
      (let p := 10001 + 128 * 7734 + 2 * i
       (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
         (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
         (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
    else 0) ≤ 69080879 := by decide +kernel

end Leaf2ChunksK9x2


end Leaf2K9x2


set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem leaf2_range_bound_k9x2 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))
    ≤ (0.01792498 : ℝ) := by
  classical
  rw [leaf2_sum_target_k9x2]
  let f : ℕ → ℝ := fun i =>
    if (10001 + 2 * i).Prime then
      Real.log ((10001 + 2 * i : ℕ) : ℝ) /
        (Real.sqrt ((10001 + 2 * i : ℕ) : ℝ) * (((10001 + 2 * i : ℕ) : ℝ) - 1))
    else 0
  let blockCert : ℕ → ℕ := fun b =>
    let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>>
      (64 * b)) % 2 ^ 64
    ∑ i ∈ Finset.range 64,
      if x.testBit i then
        (let p := 10001 + 128 * b + 2 * i
         (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
           (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
           (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
      else 0
  let lastCert : ℕ :=
    let x := (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>>
      (64 * 7734)) % 2 ^ 64
    ∑ i ∈ Finset.range 24,
      if x.testBit i then
        (let p := 10001 + 128 * 7734 + 2 * i
         (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
           (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
           (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
      else 0
  have hDpos : (0 : ℝ) < (1000000000000000 : ℝ) := by norm_num
  have hblocks :
      (∑ b ∈ Finset.range 7734, ∑ i ∈ Finset.range 64, f (64 * b + i))
      ≤ (↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) / (1000000000000000 : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro b hb
    have hb' : b < 7734 := Finset.mem_range.mp hb
    have h := leaf2_block_le_k9x2 b hb'
    have hL : (∑ i ∈ Finset.range 64, f (64 * b + i)) =
        (∑ i ∈ Finset.range 64,
          if (10001 + 128 * b + 2 * i).Prime then
            Real.log ((10001 + 128 * b + 2 * i : ℕ) : ℝ) /
              (Real.sqrt ((10001 + 128 * b + 2 * i : ℕ) : ℝ) *
                (((10001 + 128 * b + 2 * i : ℕ) : ℝ) - 1))
          else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [f]
      have he : 10001 + 2 * (64 * b + i) = 10001 + 128 * b + 2 * i := by ring
      rw [he]
    have hRe : (↑(blockCert b) : ℝ) / (1000000000000000 : ℝ) =
        (↑(∑ i ∈ Finset.range 64,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>>
                (64 * b)) % 2 ^ 64) i = true then
            (let p := 10001 + 128 * b + 2 * i
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
      simp only [blockCert]
    rw [hL, hRe]
    exact h
  have hlast :
      (∑ i ∈ Finset.range 24, f (64 * 7734 + i))
      ≤ (↑lastCert : ℝ) / (1000000000000000 : ℝ) := by
    have h := leaf2_last_le_k9x2
    have hL : (∑ i ∈ Finset.range 24, f (64 * 7734 + i)) =
        (∑ i ∈ Finset.range 24,
          if (10001 + 2 * (494976 + i)).Prime then
            Real.log ((10001 + 2 * (494976 + i) : ℕ) : ℝ) /
              (Real.sqrt ((10001 + 2 * (494976 + i) : ℕ) : ℝ) *
                (((10001 + 2 * (494976 + i) : ℕ) : ℝ) - 1))
          else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [f]
    have hnat : lastCert =
        (∑ i ∈ Finset.range 24,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>>
                (64 * 7734)) % 2 ^ 64) i = true then
            (let p := 10001 + 2 * (494976 + i)
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0) := by
      simp only [lastCert]
      apply Finset.sum_congr rfl
      intro i hi
      have he : 10001 + 128 * 7734 + 2 * i = 10001 + 2 * (494976 + i) := by norm_num; ring
      rw [he]
    have hRe : (↑lastCert : ℝ) / (1000000000000000 : ℝ) =
        (↑(∑ i ∈ Finset.range 24,
          if Nat.testBit ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10001 495000 >>>
                (64 * 7734)) % 2 ^ 64) i = true then
            (let p := 10001 + 2 * (494976 + i)
             (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LHi p * 100000000000000000000 +
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)) - 1) /
               (18446744073709551616 * Nat.sqrt (p * 10000000000) * (p - 1)))
          else 0 : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
      rw [hnat]
    rw [hL, hRe]
    exact h
  have hIntCert : (∑ b ∈ Finset.range 7734, blockCert b) + lastCert ≤ 17924821673549 := by
    have hsplit :
        (∑ b ∈ Finset.range 7734, blockCert b)
        = (∑ c ∈ Finset.range 77, ∑ j ∈ Finset.range 100, blockCert (100 * c + j))
          + ∑ j ∈ Finset.range 34, blockCert (7700 + j) := by
      rw [show 7734 = 77 * 100 + 34 by norm_num, Finset.sum_range_add]
      have hstep : (∑ x ∈ Finset.range (77 * 100), blockCert x)
          = ∑ c ∈ Finset.range 77, ∑ j ∈ Finset.range 100, blockCert (100 * c + j) := by
        rw [show 77 * 100 = 100 * 77 by ring, sum_range_blocks_k9x2 blockCert 100 77]
      rw [hstep]
    rw [hsplit]
    let U : ℕ → ℕ := fun c => match c with | 0 => 6711181837734 | 1 => 2636531081979 | 2 => 1489557552990 | 3 => 1014788461245 | 4 => 725652063196 | 5 => 563858658326 | 6 => 452564506490 | 7 => 370238715813 | 8 => 311978561125 | 9 => 269702258994 | 10 => 232759269462 | 11 => 204587533555 | 12 => 180687750772 | 13 => 165406911578 | 14 => 148273484084 | 15 => 135199583718 | 16 => 122437437696 | 17 => 111707611138 | 18 => 105087942588 | 19 => 95814146556 | 20 => 91013863342 | 21 => 83736472246 | 22 => 77313773841 | 23 => 74399653400 | 24 => 71093330699 | 25 => 65375154902 | 26 => 63088193155 | 27 => 58044220573 | 28 => 54300764847 | 29 => 54112163081 | 30 => 48891474354 | 31 => 48833468658 | 32 => 46189291485 | 33 => 45096394352 | 34 => 40837442038 | 35 => 40310079365 | 36 => 39353890516 | 37 => 37348471051 | 38 => 35502263445 | 39 => 35170788987 | 40 => 33181452139 | 41 => 31605382910 | 42 => 31207820158 | 43 => 29890674769 | 44 => 29200129378 | 45 => 28136602681 | 46 => 27317870603 | 47 => 26462837604 | 48 => 25106664036 | 49 => 24601080554 | 50 => 23799426433 | 51 => 23426256175 | 52 => 22871729986 | 53 => 21789739885 | 54 => 22089540318 | 55 => 20797855064 | 56 => 20521091758 | 57 => 19283322263 | 58 => 19478756004 | 59 => 18884840868 | 60 => 18600963984 | 61 => 18044486572 | 62 => 17507089466 | 63 => 17465430902 | 64 => 16443923828 | 65 => 16249550324 | 66 => 16330242315 | 67 => 15755502618 | 68 => 15333907877 | 69 => 14702906731 | 70 => 14868144123 | 71 => 14389018594 | 72 => 14138587702 | 73 => 13437061124 | 74 => 13547124490 | 75 => 13067993811 | 76 => 12852757258 | _ => 0
    have hU : (∑ c ∈ Finset.range 77, U c) = 17920414288681 := by decide +kernel
    have hchunks :
        (∑ c ∈ Finset.range 77, ∑ j ∈ Finset.range 100, blockCert (100 * c + j))
        ≤ ∑ c ∈ Finset.range 77, U c := by
      apply Finset.sum_le_sum
      intro c hc
      rw [Finset.mem_range] at hc
      interval_cases c
      · simpa [U, blockCert] using leaf2_chunk_00_k9x2
      · simpa [U, blockCert] using leaf2_chunk_01_k9x2
      · simpa [U, blockCert] using leaf2_chunk_02_k9x2
      · simpa [U, blockCert] using leaf2_chunk_03_k9x2
      · simpa [U, blockCert] using leaf2_chunk_04_k9x2
      · simpa [U, blockCert] using leaf2_chunk_05_k9x2
      · simpa [U, blockCert] using leaf2_chunk_06_k9x2
      · simpa [U, blockCert] using leaf2_chunk_07_k9x2
      · simpa [U, blockCert] using leaf2_chunk_08_k9x2
      · simpa [U, blockCert] using leaf2_chunk_09_k9x2
      · simpa [U, blockCert] using leaf2_chunk_10_k9x2
      · simpa [U, blockCert] using leaf2_chunk_11_k9x2
      · simpa [U, blockCert] using leaf2_chunk_12_k9x2
      · simpa [U, blockCert] using leaf2_chunk_13_k9x2
      · simpa [U, blockCert] using leaf2_chunk_14_k9x2
      · simpa [U, blockCert] using leaf2_chunk_15_k9x2
      · simpa [U, blockCert] using leaf2_chunk_16_k9x2
      · simpa [U, blockCert] using leaf2_chunk_17_k9x2
      · simpa [U, blockCert] using leaf2_chunk_18_k9x2
      · simpa [U, blockCert] using leaf2_chunk_19_k9x2
      · simpa [U, blockCert] using leaf2_chunk_20_k9x2
      · simpa [U, blockCert] using leaf2_chunk_21_k9x2
      · simpa [U, blockCert] using leaf2_chunk_22_k9x2
      · simpa [U, blockCert] using leaf2_chunk_23_k9x2
      · simpa [U, blockCert] using leaf2_chunk_24_k9x2
      · simpa [U, blockCert] using leaf2_chunk_25_k9x2
      · simpa [U, blockCert] using leaf2_chunk_26_k9x2
      · simpa [U, blockCert] using leaf2_chunk_27_k9x2
      · simpa [U, blockCert] using leaf2_chunk_28_k9x2
      · simpa [U, blockCert] using leaf2_chunk_29_k9x2
      · simpa [U, blockCert] using leaf2_chunk_30_k9x2
      · simpa [U, blockCert] using leaf2_chunk_31_k9x2
      · simpa [U, blockCert] using leaf2_chunk_32_k9x2
      · simpa [U, blockCert] using leaf2_chunk_33_k9x2
      · simpa [U, blockCert] using leaf2_chunk_34_k9x2
      · simpa [U, blockCert] using leaf2_chunk_35_k9x2
      · simpa [U, blockCert] using leaf2_chunk_36_k9x2
      · simpa [U, blockCert] using leaf2_chunk_37_k9x2
      · simpa [U, blockCert] using leaf2_chunk_38_k9x2
      · simpa [U, blockCert] using leaf2_chunk_39_k9x2
      · simpa [U, blockCert] using leaf2_chunk_40_k9x2
      · simpa [U, blockCert] using leaf2_chunk_41_k9x2
      · simpa [U, blockCert] using leaf2_chunk_42_k9x2
      · simpa [U, blockCert] using leaf2_chunk_43_k9x2
      · simpa [U, blockCert] using leaf2_chunk_44_k9x2
      · simpa [U, blockCert] using leaf2_chunk_45_k9x2
      · simpa [U, blockCert] using leaf2_chunk_46_k9x2
      · simpa [U, blockCert] using leaf2_chunk_47_k9x2
      · simpa [U, blockCert] using leaf2_chunk_48_k9x2
      · simpa [U, blockCert] using leaf2_chunk_49_k9x2
      · simpa [U, blockCert] using leaf2_chunk_50_k9x2
      · simpa [U, blockCert] using leaf2_chunk_51_k9x2
      · simpa [U, blockCert] using leaf2_chunk_52_k9x2
      · simpa [U, blockCert] using leaf2_chunk_53_k9x2
      · simpa [U, blockCert] using leaf2_chunk_54_k9x2
      · simpa [U, blockCert] using leaf2_chunk_55_k9x2
      · simpa [U, blockCert] using leaf2_chunk_56_k9x2
      · simpa [U, blockCert] using leaf2_chunk_57_k9x2
      · simpa [U, blockCert] using leaf2_chunk_58_k9x2
      · simpa [U, blockCert] using leaf2_chunk_59_k9x2
      · simpa [U, blockCert] using leaf2_chunk_60_k9x2
      · simpa [U, blockCert] using leaf2_chunk_61_k9x2
      · simpa [U, blockCert] using leaf2_chunk_62_k9x2
      · simpa [U, blockCert] using leaf2_chunk_63_k9x2
      · simpa [U, blockCert] using leaf2_chunk_64_k9x2
      · simpa [U, blockCert] using leaf2_chunk_65_k9x2
      · simpa [U, blockCert] using leaf2_chunk_66_k9x2
      · simpa [U, blockCert] using leaf2_chunk_67_k9x2
      · simpa [U, blockCert] using leaf2_chunk_68_k9x2
      · simpa [U, blockCert] using leaf2_chunk_69_k9x2
      · simpa [U, blockCert] using leaf2_chunk_70_k9x2
      · simpa [U, blockCert] using leaf2_chunk_71_k9x2
      · simpa [U, blockCert] using leaf2_chunk_72_k9x2
      · simpa [U, blockCert] using leaf2_chunk_73_k9x2
      · simpa [U, blockCert] using leaf2_chunk_74_k9x2
      · simpa [U, blockCert] using leaf2_chunk_75_k9x2
      · simpa [U, blockCert] using leaf2_chunk_76_k9x2
    have h34 : (∑ j ∈ Finset.range 34, blockCert (7700 + j)) ≤ 4338303989 := by
      simpa [blockCert] using leaf2_chunk_77_k9x2
    have hlastCert : lastCert ≤ 69080879 := by
      simpa [lastCert] using leaf2_chunk_78_k9x2
    linarith [hchunks, hU, h34, hlastCert]
  have hrealCert :
      (↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) / (1000000000000000 : ℝ)
        + (↑lastCert : ℝ) / (1000000000000000 : ℝ) ≤ (0.01792498 : ℝ) := by
    have hsumcast : (↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) + (↑lastCert : ℝ) =
        ((∑ b ∈ Finset.range 7734, blockCert b) + lastCert : ℕ) := by push_cast; rfl
    have hle : ((↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) + (↑lastCert : ℝ)) ≤ (17924980000000 : ℝ) := by
      rw [hsumcast]
      exact_mod_cast (le_trans hIntCert (by norm_num : (17924821673549 : ℕ) ≤ 17924980000000))
    have hdiv : (↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) / (1000000000000000 : ℝ)
        + (↑lastCert : ℝ) / (1000000000000000 : ℝ)
        = ((↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) + (↑lastCert : ℝ)) / (1000000000000000 : ℝ) := by
      rw [add_div]
    rw [hdiv]
    calc ((↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) + (↑lastCert : ℝ)) / (1000000000000000 : ℝ)
        ≤ (17924980000000 : ℝ) / (1000000000000000 : ℝ) := div_le_div_of_nonneg_right hle (by norm_num)
      _ = (0.01792498 : ℝ) := by norm_num
  rw [show 495000 = 64 * 7734 + 24 by norm_num, Finset.sum_range_add,
    sum_range_blocks_k9x2 f 64 7734]
  calc (∑ b ∈ Finset.range 7734, ∑ i ∈ Finset.range 64, f (64 * b + i))
        + ∑ i ∈ Finset.range 24, f (64 * 7734 + i)
      ≤ (↑(∑ b ∈ Finset.range 7734, blockCert b) : ℝ) / (1000000000000000 : ℝ)
        + (↑lastCert : ℝ) / (1000000000000000 : ℝ) := add_le_add hblocks hlast
    _ ≤ (0.01792498 : ℝ) := hrealCert

end LeanLab.ChirreHagen2025.DecompJ818
