
/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212, primality certification.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.BigCert
import LeanLab.DtRS1998.Task933Fast

namespace LeanLab.DtRS1998.Task933

/-- A curve certificate step records n, q, the two curve coefficients and the point coordinates. -/
abbrev CurveStep := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The arithmetic check for a single curve certificate step. -/
def curveStepOK : CurveStep → Bool
  | (n, q, a, b, x, y) => stepOKFast n q a b x y

/-- Check the numerical links from a seed prime through the curve certificate chain. -/
def curveLinksOK (seed target : ℕ) : List CurveStep → Bool
  | [] => seed == target
  | (n, q, _, _, _, _) :: steps => q == seed && curveLinksOK n target steps

/-- CONDITIONAL on a prime seed, accepted steps and accepted links. -/
theorem curveChain_prime {seed target : ℕ} {steps : List CurveStep}
    (hs : seed.Prime) (hc : curveLinksOK seed target steps = true)
    (hsteps : ∀ step ∈ steps, curveStepOK step = true) : target.Prime := by
  induction steps generalizing seed with
  | nil =>
    have he : seed = target := by simpa [curveLinksOK] using hc
    exact he ▸ hs
  | cons step tail ih =>
    obtain ⟨n, q, a, b, x, y⟩ := step
    simp only [curveLinksOK, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, htail⟩ := hc
    have hp : n.Prime := stepOKFast_sound hs (hsteps _ List.mem_cons_self)
    exact ih hp htail (fun step hstep => hsteps step (List.mem_cons_of_mem _ hstep))

/-- An offset with its Pratt seed chain and its elliptic curve chain. -/
abbrev OffsetCert := ℕ × List Big.Cert × List CurveStep

/-- Check the Pratt seed and bind the curve chain to the exact candidate. -/
def offsetLinksOK (base : ℕ) (cert : OffsetCert) : Bool :=
  match cert.2.1.getLast? with
  | none => false
  | some seed =>
    Big.chainB [] cert.2.1 && curveLinksOK seed.1 (base - cert.1) cert.2.2

/-- CONDITIONAL on the accepted Pratt seed, curve steps and numerical links. -/
theorem offset_prime {base : ℕ} {c : OffsetCert}
    (hcheck : offsetLinksOK base c = true)
    (hsteps : ∀ step ∈ c.2.2, curveStepOK step = true) : (base - c.1).Prime := by
  unfold offsetLinksOK at hcheck
  split at hcheck
  · contradiction
  · rename_i seed hseed
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨hpratt, hell⟩ := hcheck
    have hm : seed ∈ c.2.1 := List.mem_of_getLast? hseed
    exact curveChain_prime (Big.chain_sound _ [] (by simp) hpratt _ hm) hell hsteps

#print axioms curveChain_prime
#print axioms offset_prime

end LeanLab.DtRS1998.Task933
