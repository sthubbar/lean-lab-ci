import LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2
/-!
Private helper module (envelope A2+B) for Decomp359g, ported to top-level
tagged private lemmas to keep each local context small. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
namespace LeanLab.RamareSaouter2003.HelpersEnvC_k7q2
open Real Complex MeasureTheory Set
set_option maxHeartbeats 6000000
private theorem log_average_pow_le_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (a b : ℂ) (N : ℕ) (E : ℝ) (hE : 0 ≤ E) (ha : ‖a‖ ≤ Real.exp E) (hb : ‖b‖ ≤ Real.exp E) :
    Real.log ‖(a ^ N + b ^ N) / 2‖ ≤ (N : ℝ) * E := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.1 a b N E hE ha hb
private theorem center_euler_lower_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (σ T : ℝ) (hσ : 1 < σ) :
    ‖riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta ((σ : ℂ) + T * I)‖ := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.1 σ T hσ
private theorem logEnvelope_nonneg_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T φ : ℝ) (hT : 1400 ≤ T) :
    0 ≤ logEnv T φ := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.1 T φ hT
private theorem logEnvelope_integrable_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T : ℝ) :
    IntervalIntegrable (logEnv T) volume 0 π := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.1 T
private theorem zeta_norm_le_tsum_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (s : ℝ) (hs : 1 < s) :
    ‖riemannZeta (s : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.1 s hs
private theorem rpow_rat_le_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {n c : ℝ} (hn : 0 < n) {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hc : 0 < c) (h : 1 ≤ c ^ k * n ^ p) :
    n ^ (-((p : ℝ) / k)) ≤ c := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.1 n c hn p k hp hk hc h
private theorem tsum_rpow_le_of_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (s : ℝ) (hs : 1 < s) {S : ℝ} (hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-s) ≤ S) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ S + (19 : ℝ) ^ (1 - s) / (s - 1) := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.2.1 s hs S hS
private theorem zsum_54_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 4.609 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.1
private theorem zsum_32_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 2.620 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.1
private theorem zsum_74_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 1.967 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.2.1
private theorem zsum_2_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 1.648 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.2.2.1
private theorem zsum_94_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 1.463 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.2.2.2.1
private theorem zsum_52_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 1.344 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem zsum_mono_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    ∑' n : ℕ, (n : ℝ) ^ (-t) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t hs hst
private theorem log_zeta_chord_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {a b θ : ℝ} (ha : 1 < a) (hab : a ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {Ua Ub : ℝ} (hUa : 0 < Ua) (hUb : 0 < Ub) (hA : ∑' n : ℕ, (n : ℝ) ^ (-a) ≤ Ua) (hB : ∑' n : ℕ, (n : ℝ) ^ (-b) ≤ Ub) :
    Real.log ‖riemannZeta (((1 - θ) * a + θ * b : ℝ) : ℂ)‖ ≤ (1 - θ) * Real.log Ua + θ * Real.log Ub := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b θ ha hab hθ0 hθ1 Ua Ub hUa hUb hA hB
private theorem logEnvelope_branch1_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (π / 2)) :
    logEnv T φ = Real.log (max 1 ‖riemannZeta (((5 : ℝ) / 4 + 1.32 * Real.cos φ : ℝ))‖) := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T φ hφ
private theorem arcsin_sub_le_sqrt_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    Real.arcsin b - Real.arcsin a ≤ 2 * (Real.sqrt (1 - a) - Real.sqrt (1 - b)) / Real.sqrt (1 + a) := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact @hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b ha hab hb
private theorem asub_0_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    Real.arcsin ((25 : ℝ)/528) - Real.arcsin ((0 : ℝ)/528) ≤ 0.04793 := by
  have hh := LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2.envA1_bundle_k7q2 logEnv hlogEnv
  exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem asub_1_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((50 : ℝ)/528) - Real.arcsin ((25 : ℝ)/528) ≤ 0.04801 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (25 : ℝ)/528) (b := (50 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (25 : ℝ)/528) ≤ (0.9760387 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.9514741 : ℝ) ≤ Real.sqrt (1 - (50 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.0234004 : ℝ) ≤ Real.sqrt (1 + (25 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (25 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (25 : ℝ)/528) - Real.sqrt (1 - (50 : ℝ)/528)) /
      Real.sqrt (1 + (25 : ℝ)/528) ≤ (0.04801 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (25 : ℝ)/528) - Real.sqrt (1 - (50 : ℝ)/528)) ≤
        2 * ((0.9760387 : ℝ) - (0.9514741 : ℝ)) := by linarith
    have e2 : 2 * ((0.9760387 : ℝ) - (0.9514741 : ℝ)) ≤ (0.04801 : ℝ) * (1.0234004 : ℝ) := by norm_num
    have e3 : (0.04801 : ℝ) * (1.0234004 : ℝ) ≤
        (0.04801 : ℝ) * Real.sqrt (1 + (25 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_2_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((75 : ℝ)/528) - Real.arcsin ((50 : ℝ)/528) ≤ 0.04821 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (50 : ℝ)/528) (b := (75 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (50 : ℝ)/528) ≤ (0.9514742 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.9262583 : ℝ) ≤ Real.sqrt (1 - (75 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.0462776 : ℝ) ≤ Real.sqrt (1 + (50 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (50 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (50 : ℝ)/528) - Real.sqrt (1 - (75 : ℝ)/528)) /
      Real.sqrt (1 + (50 : ℝ)/528) ≤ (0.04821 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (50 : ℝ)/528) - Real.sqrt (1 - (75 : ℝ)/528)) ≤
        2 * ((0.9514742 : ℝ) - (0.9262583 : ℝ)) := by linarith
    have e2 : 2 * ((0.9514742 : ℝ) - (0.9262583 : ℝ)) ≤ (0.04821 : ℝ) * (1.0462776 : ℝ) := by norm_num
    have e3 : (0.04821 : ℝ) * (1.0462776 : ℝ) ≤
        (0.04821 : ℝ) * Real.sqrt (1 + (50 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_3_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((100 : ℝ)/528) - Real.arcsin ((75 : ℝ)/528) ≤ 0.04852 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (75 : ℝ)/528) (b := (100 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (75 : ℝ)/528) ≤ (0.9262584 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.9003366 : ℝ) ≤ Real.sqrt (1 - (100 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.0686652 : ℝ) ≤ Real.sqrt (1 + (75 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (75 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (75 : ℝ)/528) - Real.sqrt (1 - (100 : ℝ)/528)) /
      Real.sqrt (1 + (75 : ℝ)/528) ≤ (0.04852 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (75 : ℝ)/528) - Real.sqrt (1 - (100 : ℝ)/528)) ≤
        2 * ((0.9262584 : ℝ) - (0.9003366 : ℝ)) := by linarith
    have e2 : 2 * ((0.9262584 : ℝ) - (0.9003366 : ℝ)) ≤ (0.04852 : ℝ) * (1.0686652 : ℝ) := by norm_num
    have e3 : (0.04852 : ℝ) * (1.0686652 : ℝ) ≤
        (0.04852 : ℝ) * Real.sqrt (1 + (75 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_4_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((125 : ℝ)/528) - Real.arcsin ((100 : ℝ)/528) ≤ 0.04895 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (100 : ℝ)/528) (b := (125 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (100 : ℝ)/528) ≤ (0.9003367 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.8736461 : ℝ) ≤ Real.sqrt (1 - (125 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.0905933 : ℝ) ≤ Real.sqrt (1 + (100 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (100 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (100 : ℝ)/528) - Real.sqrt (1 - (125 : ℝ)/528)) /
      Real.sqrt (1 + (100 : ℝ)/528) ≤ (0.04895 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (100 : ℝ)/528) - Real.sqrt (1 - (125 : ℝ)/528)) ≤
        2 * ((0.9003367 : ℝ) - (0.8736461 : ℝ)) := by linarith
    have e2 : 2 * ((0.9003367 : ℝ) - (0.8736461 : ℝ)) ≤ (0.04895 : ℝ) * (1.0905933 : ℝ) := by norm_num
    have e3 : (0.04895 : ℝ) * (1.0905933 : ℝ) ≤
        (0.04895 : ℝ) * Real.sqrt (1 + (100 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_5_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((150 : ℝ)/528) - Real.arcsin ((125 : ℝ)/528) ≤ 0.04952 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (125 : ℝ)/528) (b := (150 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (125 : ℝ)/528) ≤ (0.8736462 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.8461141 : ℝ) ≤ Real.sqrt (1 - (150 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.1120892 : ℝ) ≤ Real.sqrt (1 + (125 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (125 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (125 : ℝ)/528) - Real.sqrt (1 - (150 : ℝ)/528)) /
      Real.sqrt (1 + (125 : ℝ)/528) ≤ (0.04952 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (125 : ℝ)/528) - Real.sqrt (1 - (150 : ℝ)/528)) ≤
        2 * ((0.8736462 : ℝ) - (0.8461141 : ℝ)) := by linarith
    have e2 : 2 * ((0.8736462 : ℝ) - (0.8461141 : ℝ)) ≤ (0.04952 : ℝ) * (1.1120892 : ℝ) := by norm_num
    have e3 : (0.04952 : ℝ) * (1.1120892 : ℝ) ≤
        (0.04952 : ℝ) * Real.sqrt (1 + (125 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_6_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((175 : ℝ)/528) - Real.arcsin ((150 : ℝ)/528) ≤ 0.05023 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (150 : ℝ)/528) (b := (175 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (150 : ℝ)/528) ≤ (0.8461142 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.8176555 : ℝ) ≤ Real.sqrt (1 - (175 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.1331773 : ℝ) ≤ Real.sqrt (1 + (150 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (150 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (150 : ℝ)/528) - Real.sqrt (1 - (175 : ℝ)/528)) /
      Real.sqrt (1 + (150 : ℝ)/528) ≤ (0.05023 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (150 : ℝ)/528) - Real.sqrt (1 - (175 : ℝ)/528)) ≤
        2 * ((0.8461142 : ℝ) - (0.8176555 : ℝ)) := by linarith
    have e2 : 2 * ((0.8461142 : ℝ) - (0.8176555 : ℝ)) ≤ (0.05023 : ℝ) * (1.1331773 : ℝ) := by norm_num
    have e3 : (0.05023 : ℝ) * (1.1331773 : ℝ) ≤
        (0.05023 : ℝ) * Real.sqrt (1 + (150 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_7_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((200 : ℝ)/528) - Real.arcsin ((175 : ℝ)/528) ≤ 0.05111 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (175 : ℝ)/528) (b := (200 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (175 : ℝ)/528) ≤ (0.8176556 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.7881701 : ℝ) ≤ Real.sqrt (1 - (200 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.1538801 : ℝ) ≤ Real.sqrt (1 + (175 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (175 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (175 : ℝ)/528) - Real.sqrt (1 - (200 : ℝ)/528)) /
      Real.sqrt (1 + (175 : ℝ)/528) ≤ (0.05111 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (175 : ℝ)/528) - Real.sqrt (1 - (200 : ℝ)/528)) ≤
        2 * ((0.8176556 : ℝ) - (0.7881701 : ℝ)) := by linarith
    have e2 : 2 * ((0.8176556 : ℝ) - (0.7881701 : ℝ)) ≤ (0.05111 : ℝ) * (1.1538801 : ℝ) := by norm_num
    have e3 : (0.05111 : ℝ) * (1.1538801 : ℝ) ≤
        (0.05111 : ℝ) * Real.sqrt (1 + (175 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_8_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((225 : ℝ)/528) - Real.arcsin ((200 : ℝ)/528) ≤ 0.05218 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (200 : ℝ)/528) (b := (225 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (200 : ℝ)/528) ≤ (0.7881702 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.7575378 : ℝ) ≤ Real.sqrt (1 - (225 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.1742179 : ℝ) ≤ Real.sqrt (1 + (200 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (200 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (200 : ℝ)/528) - Real.sqrt (1 - (225 : ℝ)/528)) /
      Real.sqrt (1 + (200 : ℝ)/528) ≤ (0.05218 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (200 : ℝ)/528) - Real.sqrt (1 - (225 : ℝ)/528)) ≤
        2 * ((0.7881702 : ℝ) - (0.7575378 : ℝ)) := by linarith
    have e2 : 2 * ((0.7881702 : ℝ) - (0.7575378 : ℝ)) ≤ (0.05218 : ℝ) * (1.1742179 : ℝ) := by norm_num
    have e3 : (0.05218 : ℝ) * (1.1742179 : ℝ) ≤
        (0.05218 : ℝ) * Real.sqrt (1 + (200 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_9_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((250 : ℝ)/528) - Real.arcsin ((225 : ℝ)/528) ≤ 0.05347 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (225 : ℝ)/528) (b := (250 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (225 : ℝ)/528) ≤ (0.7575379 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.7256136 : ℝ) ≤ Real.sqrt (1 - (250 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.1942095 : ℝ) ≤ Real.sqrt (1 + (225 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (225 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (225 : ℝ)/528) - Real.sqrt (1 - (250 : ℝ)/528)) /
      Real.sqrt (1 + (225 : ℝ)/528) ≤ (0.05347 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (225 : ℝ)/528) - Real.sqrt (1 - (250 : ℝ)/528)) ≤
        2 * ((0.7575379 : ℝ) - (0.7256136 : ℝ)) := by linarith
    have e2 : 2 * ((0.7575379 : ℝ) - (0.7256136 : ℝ)) ≤ (0.05347 : ℝ) * (1.1942095 : ℝ) := by norm_num
    have e3 : (0.05347 : ℝ) * (1.1942095 : ℝ) ≤
        (0.05347 : ℝ) * Real.sqrt (1 + (225 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_10_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((275 : ℝ)/528) - Real.arcsin ((250 : ℝ)/528) ≤ 0.05503 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (250 : ℝ)/528) (b := (275 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (250 : ℝ)/528) ≤ (0.7256137 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.6922186 : ℝ) ≤ Real.sqrt (1 - (275 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.2138718 : ℝ) ≤ Real.sqrt (1 + (250 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (250 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (250 : ℝ)/528) - Real.sqrt (1 - (275 : ℝ)/528)) /
      Real.sqrt (1 + (250 : ℝ)/528) ≤ (0.05503 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (250 : ℝ)/528) - Real.sqrt (1 - (275 : ℝ)/528)) ≤
        2 * ((0.7256137 : ℝ) - (0.6922186 : ℝ)) := by linarith
    have e2 : 2 * ((0.7256137 : ℝ) - (0.6922186 : ℝ)) ≤ (0.05503 : ℝ) * (1.2138718 : ℝ) := by norm_num
    have e3 : (0.05503 : ℝ) * (1.2138718 : ℝ) ≤
        (0.05503 : ℝ) * Real.sqrt (1 + (250 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_11_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((300 : ℝ)/528) - Real.arcsin ((275 : ℝ)/528) ≤ 0.05691 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (275 : ℝ)/528) (b := (300 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (275 : ℝ)/528) ≤ (0.6922187 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.6571287 : ℝ) ≤ Real.sqrt (1 - (300 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.2332207 : ℝ) ≤ Real.sqrt (1 + (275 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (275 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (275 : ℝ)/528) - Real.sqrt (1 - (300 : ℝ)/528)) /
      Real.sqrt (1 + (275 : ℝ)/528) ≤ (0.05691 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (275 : ℝ)/528) - Real.sqrt (1 - (300 : ℝ)/528)) ≤
        2 * ((0.6922187 : ℝ) - (0.6571287 : ℝ)) := by linarith
    have e2 : 2 * ((0.6922187 : ℝ) - (0.6571287 : ℝ)) ≤ (0.05691 : ℝ) * (1.2332207 : ℝ) := by norm_num
    have e3 : (0.05691 : ℝ) * (1.2332207 : ℝ) ≤
        (0.05691 : ℝ) * Real.sqrt (1 + (275 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_12_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((325 : ℝ)/528) - Real.arcsin ((300 : ℝ)/528) ≤ 0.05921 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (300 : ℝ)/528) (b := (325 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (300 : ℝ)/528) ≤ (0.6571288 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.6200562 : ℝ) ≤ Real.sqrt (1 - (325 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.2522706 : ℝ) ≤ Real.sqrt (1 + (300 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (300 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (300 : ℝ)/528) - Real.sqrt (1 - (325 : ℝ)/528)) /
      Real.sqrt (1 + (300 : ℝ)/528) ≤ (0.05921 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (300 : ℝ)/528) - Real.sqrt (1 - (325 : ℝ)/528)) ≤
        2 * ((0.6571288 : ℝ) - (0.6200562 : ℝ)) := by linarith
    have e2 : 2 * ((0.6571288 : ℝ) - (0.6200562 : ℝ)) ≤ (0.05921 : ℝ) * (1.2522706 : ℝ) := by norm_num
    have e3 : (0.05921 : ℝ) * (1.2522706 : ℝ) ≤
        (0.05921 : ℝ) * Real.sqrt (1 + (300 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_13_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((350 : ℝ)/528) - Real.arcsin ((325 : ℝ)/528) ≤ 0.06206 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (325 : ℝ)/528) (b := (350 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (325 : ℝ)/528) ≤ (0.6200563 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.5806214 : ℝ) ≤ Real.sqrt (1 - (350 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.2710351 : ℝ) ≤ Real.sqrt (1 + (325 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (325 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (325 : ℝ)/528) - Real.sqrt (1 - (350 : ℝ)/528)) /
      Real.sqrt (1 + (325 : ℝ)/528) ≤ (0.06206 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (325 : ℝ)/528) - Real.sqrt (1 - (350 : ℝ)/528)) ≤
        2 * ((0.6200563 : ℝ) - (0.5806214 : ℝ)) := by linarith
    have e2 : 2 * ((0.6200563 : ℝ) - (0.5806214 : ℝ)) ≤ (0.06206 : ℝ) * (1.2710351 : ℝ) := by norm_num
    have e3 : (0.06206 : ℝ) * (1.2710351 : ℝ) ≤
        (0.06206 : ℝ) * Real.sqrt (1 + (325 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_14_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((375 : ℝ)/528) - Real.arcsin ((350 : ℝ)/528) ≤ 0.06564 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (350 : ℝ)/528) (b := (375 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (350 : ℝ)/528) ≤ (0.5806215 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.5383054 : ℝ) ≤ Real.sqrt (1 - (375 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.2895265 : ℝ) ≤ Real.sqrt (1 + (350 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (350 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (350 : ℝ)/528) - Real.sqrt (1 - (375 : ℝ)/528)) /
      Real.sqrt (1 + (350 : ℝ)/528) ≤ (0.06564 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (350 : ℝ)/528) - Real.sqrt (1 - (375 : ℝ)/528)) ≤
        2 * ((0.5806215 : ℝ) - (0.5383054 : ℝ)) := by linarith
    have e2 : 2 * ((0.5806215 : ℝ) - (0.5383054 : ℝ)) ≤ (0.06564 : ℝ) * (1.2895265 : ℝ) := by norm_num
    have e3 : (0.06564 : ℝ) * (1.2895265 : ℝ) ≤
        (0.06564 : ℝ) * Real.sqrt (1 + (350 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_15_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((400 : ℝ)/528) - Real.arcsin ((375 : ℝ)/528) ≤ 0.07026 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (375 : ℝ)/528) (b := (400 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (375 : ℝ)/528) ≤ (0.5383055 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.4923659 : ℝ) ≤ Real.sqrt (1 - (400 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.3077565 : ℝ) ≤ Real.sqrt (1 + (375 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (375 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (375 : ℝ)/528) - Real.sqrt (1 - (400 : ℝ)/528)) /
      Real.sqrt (1 + (375 : ℝ)/528) ≤ (0.07026 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (375 : ℝ)/528) - Real.sqrt (1 - (400 : ℝ)/528)) ≤
        2 * ((0.5383055 : ℝ) - (0.4923659 : ℝ)) := by linarith
    have e2 : 2 * ((0.5383055 : ℝ) - (0.4923659 : ℝ)) ≤ (0.07026 : ℝ) * (1.3077565 : ℝ) := by norm_num
    have e3 : (0.07026 : ℝ) * (1.3077565 : ℝ) ≤
        (0.07026 : ℝ) * Real.sqrt (1 + (375 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_16_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((425 : ℝ)/528) - Real.arcsin ((400 : ℝ)/528) ≤ 0.07648 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (400 : ℝ)/528) (b := (425 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (400 : ℝ)/528) ≤ (0.4923660 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.4416738 : ℝ) ≤ Real.sqrt (1 - (425 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.3257359 : ℝ) ≤ Real.sqrt (1 + (400 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (400 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (400 : ℝ)/528) - Real.sqrt (1 - (425 : ℝ)/528)) /
      Real.sqrt (1 + (400 : ℝ)/528) ≤ (0.07648 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (400 : ℝ)/528) - Real.sqrt (1 - (425 : ℝ)/528)) ≤
        2 * ((0.4923660 : ℝ) - (0.4416738 : ℝ)) := by linarith
    have e2 : 2 * ((0.4923660 : ℝ) - (0.4416738 : ℝ)) ≤ (0.07648 : ℝ) * (1.3257359 : ℝ) := by norm_num
    have e3 : (0.07648 : ℝ) * (1.3257359 : ℝ) ≤
        (0.07648 : ℝ) * Real.sqrt (1 + (400 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_17_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((450 : ℝ)/528) - Real.arcsin ((425 : ℝ)/528) ≤ 0.08534 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (425 : ℝ)/528) (b := (450 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (425 : ℝ)/528) ≤ (0.4416739 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.3843530 : ℝ) ≤ Real.sqrt (1 - (450 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.3434746 : ℝ) ≤ Real.sqrt (1 + (425 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (425 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (425 : ℝ)/528) - Real.sqrt (1 - (450 : ℝ)/528)) /
      Real.sqrt (1 + (425 : ℝ)/528) ≤ (0.08534 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (425 : ℝ)/528) - Real.sqrt (1 - (450 : ℝ)/528)) ≤
        2 * ((0.4416739 : ℝ) - (0.3843530 : ℝ)) := by linarith
    have e2 : 2 * ((0.4416739 : ℝ) - (0.3843530 : ℝ)) ≤ (0.08534 : ℝ) * (1.3434746 : ℝ) := by norm_num
    have e3 : (0.08534 : ℝ) * (1.3434746 : ℝ) ≤
        (0.08534 : ℝ) * Real.sqrt (1 + (425 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_18_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((475 : ℝ)/528) - Real.arcsin ((450 : ℝ)/528) ≤ 0.09924 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (450 : ℝ)/528) (b := (475 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (450 : ℝ)/528) ≤ (0.3843531 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.3168261 : ℝ) ≤ Real.sqrt (1 - (475 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.3609822 : ℝ) ≤ Real.sqrt (1 + (450 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (450 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (450 : ℝ)/528) - Real.sqrt (1 - (475 : ℝ)/528)) /
      Real.sqrt (1 + (450 : ℝ)/528) ≤ (0.09924 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (450 : ℝ)/528) - Real.sqrt (1 - (475 : ℝ)/528)) ≤
        2 * ((0.3843531 : ℝ) - (0.3168261 : ℝ)) := by linarith
    have e2 : 2 * ((0.3843531 : ℝ) - (0.3168261 : ℝ)) ≤ (0.09924 : ℝ) * (1.3609822 : ℝ) := by norm_num
    have e3 : (0.09924 : ℝ) * (1.3609822 : ℝ) ≤
        (0.09924 : ℝ) * Real.sqrt (1 + (450 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem asub_19_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arcsin ((500 : ℝ)/528) - Real.arcsin ((475 : ℝ)/528) ≤ 0.12559 := by
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (475 : ℝ)/528) (b := (500 : ℝ)/528)
    (by norm_num) (by norm_num) (by norm_num)
  have hA : Real.sqrt (1 - (475 : ℝ)/528) ≤ (0.3168262 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB : (0.2302830 : ℝ) ≤ Real.sqrt (1 - (500 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hC : (1.3782674 : ℝ) ≤ Real.sqrt (1 + (475 : ℝ)/528) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < Real.sqrt (1 + (475 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
  have hkey : 2 * (Real.sqrt (1 - (475 : ℝ)/528) - Real.sqrt (1 - (500 : ℝ)/528)) /
      Real.sqrt (1 + (475 : ℝ)/528) ≤ (0.12559 : ℝ) := by
    rw [div_le_iff₀ hpos]
    have e1 : 2 * (Real.sqrt (1 - (475 : ℝ)/528) - Real.sqrt (1 - (500 : ℝ)/528)) ≤
        2 * ((0.3168262 : ℝ) - (0.2302830 : ℝ)) := by linarith
    have e2 : 2 * ((0.3168262 : ℝ) - (0.2302830 : ℝ)) ≤ (0.12559 : ℝ) * (1.3782674 : ℝ) := by norm_num
    have e3 : (0.12559 : ℝ) * (1.3782674 : ℝ) ≤
        (0.12559 : ℝ) * Real.sqrt (1 + (475 : ℝ)/528) := by nlinarith [hC]
    linarith
  linarith
private theorem len_0_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((0 : ℝ)/132) - Real.arccos ((25 : ℝ)/132) ≤ 0.19267 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [(asub_0_k7q2 logEnv hlogEnv), (asub_1_k7q2 logEnv hlogEnv), (asub_2_k7q2 logEnv hlogEnv), (asub_3_k7q2 logEnv hlogEnv)]
private theorem len_1_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((25 : ℝ)/132) - Real.arccos ((50 : ℝ)/132) ≤ 0.19981 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [(asub_4_k7q2 logEnv hlogEnv), (asub_5_k7q2 logEnv hlogEnv), (asub_6_k7q2 logEnv hlogEnv), (asub_7_k7q2 logEnv hlogEnv)]
private theorem len_2_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((50 : ℝ)/132) - Real.arccos ((75 : ℝ)/132) ≤ 0.21759 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [(asub_8_k7q2 logEnv hlogEnv), (asub_9_k7q2 logEnv hlogEnv), (asub_10_k7q2 logEnv hlogEnv), (asub_11_k7q2 logEnv hlogEnv)]
private theorem len_3_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((75 : ℝ)/132) - Real.arccos ((100 : ℝ)/132) ≤ 0.25717 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [(asub_12_k7q2 logEnv hlogEnv), (asub_13_k7q2 logEnv hlogEnv), (asub_14_k7q2 logEnv hlogEnv), (asub_15_k7q2 logEnv hlogEnv)]
private theorem len_4_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((100 : ℝ)/132) - Real.arccos ((125 : ℝ)/132) ≤ 0.38665 := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [(asub_16_k7q2 logEnv hlogEnv), (asub_17_k7q2 logEnv hlogEnv), (asub_18_k7q2 logEnv hlogEnv), (asub_19_k7q2 logEnv hlogEnv)]
private theorem sinj_0_k7q2 : (0.01808 : ℝ) ≤ Real.sqrt (1 - ((0 : ℝ)/132)^2) -
    Real.sqrt (1 - ((25 : ℝ)/132)^2) := by
  have s1 : (1.0000000 : ℝ) ≤ Real.sqrt (1 - ((0 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - ((25 : ℝ)/132)^2) ≤ (0.9819012 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
private theorem sinj_1_k7q2 : (0.05641 : ℝ) ≤ Real.sqrt (1 - ((25 : ℝ)/132)^2) -
    Real.sqrt (1 - ((50 : ℝ)/132)^2) := by
  have s1 : (0.9819011 : ℝ) ≤ Real.sqrt (1 - ((25 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - ((50 : ℝ)/132)^2) ≤ (0.9254836 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
private theorem sinj_2_k7q2 : (0.10256 : ℝ) ≤ Real.sqrt (1 - ((50 : ℝ)/132)^2) -
    Real.sqrt (1 - ((75 : ℝ)/132)^2) := by
  have s1 : (0.9254835 : ℝ) ≤ Real.sqrt (1 - ((50 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - ((75 : ℝ)/132)^2) ≤ (0.8229031 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
private theorem sinj_3_k7q2 : (0.17015 : ℝ) ≤ Real.sqrt (1 - ((75 : ℝ)/132)^2) -
    Real.sqrt (1 - ((100 : ℝ)/132)^2) := by
  have s1 : (0.8229030 : ℝ) ≤ Real.sqrt (1 - ((75 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - ((100 : ℝ)/132)^2) ≤ (0.6527473 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
private theorem sinj_4_k7q2 : (0.33141 : ℝ) ≤ Real.sqrt (1 - ((100 : ℝ)/132)^2) -
    Real.sqrt (1 - ((125 : ℝ)/132)^2) := by
  have s1 : (0.6527472 : ℝ) ≤ Real.sqrt (1 - ((100 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - ((125 : ℝ)/132)^2) ≤ (0.3213229 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith
private theorem len_last_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : Real.arccos ((125 : ℝ)/132) ≤ 0.3524 := by
  have hb0 : (0:ℝ) ≤ Real.sqrt (1 - ((125 : ℝ)/132)^2) := Real.sqrt_nonneg _
  have hb1 : Real.sqrt (1 - ((125 : ℝ)/132)^2) ≤ 0.32134 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have harccos : Real.arccos ((125 : ℝ)/132) = Real.arcsin (Real.sqrt (1 - ((125 : ℝ)/132)^2)) :=
    Real.arccos_eq_arcsin (by norm_num)
  rw [harccos]
  have hlt : Real.sqrt (1 - ((125 : ℝ)/132)^2) < 1 := by nlinarith [hb1]
  have h := arcsin_sub_le_sqrt_k7q2 logEnv hlogEnv (a := (0:ℝ)) (b := Real.sqrt (1 - ((125 : ℝ)/132)^2))
    (ha := by norm_num) (hab := hb0) (hb := hlt)
  have hB : (0.82380 : ℝ) ≤ Real.sqrt (1 - Real.sqrt (1 - ((125 : ℝ)/132)^2)) := by
    have hsq : (0.82380 : ℝ)^2 ≤ 1 - Real.sqrt (1 - ((125 : ℝ)/132)^2) := by nlinarith [hb1]
    calc (0.82380 : ℝ) = Real.sqrt ((0.82380 : ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - Real.sqrt (1 - ((125 : ℝ)/132)^2)) := Real.sqrt_le_sqrt hsq
  have hkey : 2 * (Real.sqrt (1 - 0) - Real.sqrt (1 - Real.sqrt (1 - ((125 : ℝ)/132)^2))) ≤
      (0.3524 : ℝ) := by
    have h1 : Real.sqrt (1 - 0) = (1:ℝ) := by norm_num
    rw [h1]
    have hX : 1 - Real.sqrt (1 - Real.sqrt (1 - ((125 : ℝ)/132)^2)) ≤ 1 - 0.82380 :=
      sub_le_sub_left hB 1
    have hm := mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hz : Real.arcsin (0:ℝ) = 0 := Real.arcsin_zero
  rw [hz, sub_zero, show Real.sqrt (1 + (0:ℝ)) = 1 by norm_num, div_one] at h
  exact h.trans hkey
private theorem chord_pt_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {u₀ u₁ La Lb Ua Ub : ℝ} {φ : ℝ} (hu0 : 0 ≤ u₀) (hu : u₀ < u₁)
    (hLa0 : 0 ≤ La) (hLb0 : 0 ≤ Lb) (hUa0 : 0 < Ua) (hUb0 : 0 < Ub)
    (hUa : ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ)/4 + 1.32 * u₀)) ≤ Ua)
    (hUb : ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ)/4 + 1.32 * u₁)) ≤ Ub)
    (hla : Real.log Ua ≤ La) (hlb : Real.log Ub ≤ Lb)
    (hc : Real.cos φ ∈ Set.Icc u₀ u₁) :
    Real.log (max 1 ‖riemannZeta (((5 : ℝ)/4 + 1.32 * Real.cos φ : ℝ) : ℂ)‖) ≤
      La + (Lb - La) / (u₁ - u₀) * (Real.cos φ - u₀) := by
  have hpos : (0:ℝ) < u₁ - u₀ := by linarith
  have hne : u₁ - u₀ ≠ 0 := ne_of_gt hpos
  set θ : ℝ := (Real.cos φ - u₀) / (u₁ - u₀) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hc.1]) hpos.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hpos]; linarith [hc.2]
  have hkey := log_zeta_chord_k7q2 logEnv hlogEnv (a := (5:ℝ)/4 + 1.32*u₀) (b := (5:ℝ)/4 + 1.32*u₁) (θ := θ)
    (by linarith) (by linarith) hθ0 hθ1 hUa0 hUb0 hUa hUb
  have hσ : (1 - θ) * ((5:ℝ)/4 + 1.32*u₀) + θ * ((5:ℝ)/4 + 1.32*u₁)
      = (5:ℝ)/4 + 1.32 * Real.cos φ := by
    rw [hθ]; field_simp; ring
  rw [hσ] at hkey
  have hbound : (1 - θ) * Real.log Ua + θ * Real.log Ub ≤ (1 - θ) * La + θ * Lb := by
    have h1 := mul_le_mul_of_nonneg_left hla (by linarith : (0:ℝ) ≤ 1 - θ)
    have h2 := mul_le_mul_of_nonneg_left hlb hθ0
    linarith
  have hnonneg : (0:ℝ) ≤ (1 - θ) * La + θ * Lb := by
    have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - θ) hLa0
    have h2 := mul_nonneg hθ0 hLb0
    linarith
  have hmax : Real.log (max 1 ‖riemannZeta (((5 : ℝ)/4 + 1.32 * Real.cos φ : ℝ) : ℂ)‖)
      = max 0 (Real.log ‖riemannZeta (((5 : ℝ)/4 + 1.32 * Real.cos φ : ℝ) : ℂ)‖) := by
    generalize hz : riemannZeta (((5 : ℝ)/4 + 1.32 * Real.cos φ : ℝ) : ℂ) = z
    have hz0 : (0:ℝ) ≤ ‖z‖ := norm_nonneg z
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hz0 h1)]
    · rw [max_eq_right h1.le, max_eq_right (Real.log_nonneg h1.le)]
  rw [hmax]
  refine le_trans (max_le hnonneg (le_trans hkey hbound)) (le_of_eq ?_)
  rw [hθ]; field_simp; ring
private theorem branch_one_piece_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {u₀ u₁ La Lb D S : ℝ} (T : ℝ)
    (hu0 : 0 ≤ u₀) (hu : u₀ < u₁) (hLa0 : 0 ≤ La) (hLb0 : 0 ≤ Lb) (hba : Lb ≤ La)
    (hD : Real.arccos u₀ - Real.arccos u₁ ≤ D)
    (hS : S ≤ Real.sqrt (1 - u₀ ^ 2) - Real.sqrt (1 - u₁ ^ 2))
    (hpt : ∀ φ ∈ Set.Icc (Real.arccos u₁) (Real.arccos u₀),
      logEnv T φ ≤ La + (Lb - La) / (u₁ - u₀) * (Real.cos φ - u₀)) :
    ∫ φ in (Real.arccos u₁)..(Real.arccos u₀), logEnv T φ ≤
      La * D + (Lb - La) / (u₁ - u₀) * (S - u₀ * D) := by
  set c : ℝ := (Lb - La) / (u₁ - u₀) with hc
  have hc0 : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hab : Real.arccos u₁ ≤ Real.arccos u₀ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_le_arcsin hu.le]
  have hInt : IntervalIntegrable (logEnv T) volume (Real.arccos u₁) (Real.arccos u₀) := by
    refine ((logEnvelope_integrable_k7q2 logEnv hlogEnv) T).mono_set ?_
    intro x hx
    simp only [Set.uIcc_of_le hab, Set.uIcc_of_le Real.pi_pos.le] at hx ⊢
    exact ⟨le_trans (Real.arccos_nonneg u₁) hx.1, le_trans hx.2 (Real.arccos_le_pi u₀)⟩
  have hcont : IntervalIntegrable (fun x : ℝ => La + c * (Real.cos x - u₀)) volume
      (Real.arccos u₁) (Real.arccos u₀) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hderiv : ∀ x ∈ Set.uIcc (Real.arccos u₁) (Real.arccos u₀),
      HasDerivAt (fun y : ℝ => La * y + c * (Real.sin y - u₀ * y)) (La + c * (Real.cos x - u₀)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => La * y) La x := by
      simpa using (hasDerivAt_id x).const_mul La
    have h2 : HasDerivAt (fun y : ℝ => c * (Real.sin y - u₀ * y)) (c * (Real.cos x - u₀)) x := by
      have hs : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
      have hl : HasDerivAt (fun y : ℝ => u₀ * y) u₀ x := by
        simpa using (hasDerivAt_id x).const_mul u₀
      exact (hs.sub hl).const_mul c
    exact h1.add h2
  have hval : (∫ φ in (Real.arccos u₁)..(Real.arccos u₀), (La + c * (Real.cos φ - u₀)))
      = La * (Real.arccos u₀ - Real.arccos u₁) +
        c * ((Real.sqrt (1 - u₀ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) -
          u₀ * (Real.arccos u₀ - Real.arccos u₁)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, Real.sin_arccos, Real.sin_arccos]
    ring
  have hmono : (∫ φ in (Real.arccos u₁)..(Real.arccos u₀), logEnv T φ)
      ≤ ∫ φ in (Real.arccos u₁)..(Real.arccos u₀), (La + c * (Real.cos φ - u₀)) := by
    apply intervalIntegral.integral_mono_on hab hInt hcont
    intro φ hφ
    exact hpt φ hφ
  rw [hval] at hmono
  refine le_trans hmono ?_
  have hA : Real.arccos u₀ - Real.arccos u₁ - D ≤ 0 := by linarith
  have hB : S - (Real.sqrt (1 - u₀ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) ≤ 0 := by linarith
  have p1 : (0:ℝ) ≤ La * (D - (Real.arccos u₀ - Real.arccos u₁)) :=
    mul_nonneg hLa0 (by linarith)
  have p2 : (0:ℝ) ≤ c * (S - (Real.sqrt (1 - u₀ ^ 2) - Real.sqrt (1 - u₁ ^ 2))) :=
    mul_nonneg_of_nonpos_of_nonpos hc0 hB
  have p3 : (0:ℝ) ≤ c * u₀ * (Real.arccos u₀ - Real.arccos u₁ - D) := by
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc0 hu0) hA
  have hp1 : La * (Real.arccos u₀ - Real.arccos u₁) + c * ((Real.sqrt (1 - u₀ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) - u₀ * (Real.arccos u₀ - Real.arccos u₁))
      ≤ La * D + c * (S - u₀ * D) := by nlinarith [p1, p2, p3]
  simpa only [hc] using hp1
private theorem log_le_of_exp_series_k7q2 {U L : ℝ} (hU : 0 < U) (hL : 0 < L) (n : ℕ)
    (h : U ≤ ∑ i ∈ Finset.range n, L^i / (Nat.factorial i : ℝ)) : Real.log U ≤ L := by
  rw [Real.log_le_iff_le_exp hU]
  exact h.trans (Real.sum_le_exp_of_nonneg hL.le n)
private theorem lU0_k7q2 : Real.log 4.609 ≤ 1.5284 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem lU1_k7q2 : Real.log 2.620 ≤ 0.9633 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem lU2_k7q2 : Real.log 1.967 ≤ 0.6767 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem lU3_k7q2 : Real.log 1.648 ≤ 0.4997 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem lU4_k7q2 : Real.log 1.463 ≤ 0.3806 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem lU5_k7q2 : Real.log 1.344 ≤ 0.2958 := by
  refine log_le_of_exp_series_k7q2 (by norm_num) (by norm_num) 14 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem cos_mem_Icc_of_mem_Icc_arccos_k7q2 {u₀ u₁ φ : ℝ} (hu0 : 0 ≤ u₀) (hu : u₀ ≤ u₁)
    (hu1 : u₁ ≤ 1) (hφ : φ ∈ Set.Icc (Real.arccos u₁) (Real.arccos u₀)) :
    Real.cos φ ∈ Set.Icc u₀ u₁ := by
  have h0 : 0 ≤ Real.arccos u₁ := Real.arccos_nonneg u₁
  have hpi : Real.arccos u₀ ≤ π := Real.arccos_le_pi u₀
  constructor
  · have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := φ) (y := Real.arccos u₀)
      (by linarith [hφ.1]) hpi hφ.2
    rwa [Real.cos_arccos (x := u₀) (by linarith) (by linarith)] at hc
  · have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.arccos u₁) (y := φ) h0
      (by linarith [hφ.2, hpi]) hφ.1
    rwa [Real.cos_arccos (x := u₁) (by linarith) (by linarith)] at hc
private theorem sinj_last_k7q2 : (0.32132 : ℝ) ≤ Real.sqrt (1 - ((125 : ℝ)/132)^2) - Real.sqrt (1 - (1:ℝ)^2) := by
  have s1 : (0.32132 : ℝ) ≤ Real.sqrt (1 - ((125 : ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - (1:ℝ)^2) = 0 := by norm_num
  rw [s2, sub_zero]
  exact s1
private theorem integral_branch1_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T : ℝ) :
    ∫ φ in (0 : ℝ)..(π/2), logEnv T φ ≤ 0.8809 := by
  have hsub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ π → b ≤ π →
      IntervalIntegrable (logEnv T) volume a b := by
    intro a b ha hb haπ hbπ
    refine ((logEnvelope_integrable_k7q2 logEnv hlogEnv) T).mono_set ?_
    intro x hx
    rw [Set.mem_uIcc] at hx
    rw [Set.uIcc_of_le Real.pi_pos.le]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hA : ∀ u : ℝ, 0 ≤ u → u ≤ 132 → 0 ≤ Real.arccos u ∧ Real.arccos u ≤ π := fun u hu _ =>
    ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
  have hpt0 : ∀ φ ∈ Set.Icc (Real.arccos ((25 : ℝ)/132)) (Real.arccos ((0 : ℝ)/132)),
      logEnv T φ ≤ 1.5284 + (0.9633 - 1.5284) / (((25 : ℝ)/132) - ((0 : ℝ)/132)) * (Real.cos φ - ((0 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((0 : ℝ)/132)) (u₁ := ((25 : ℝ)/132))
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((0 : ℝ)/132)) (u₁ := ((25 : ℝ)/132)) (La := 1.5284) (Lb := 0.9633)
      (Ua := 4.609) (Ub := 2.620) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((0 : ℝ)/132) = 5 / 4 := by norm_num
        rw [e]; exact (zsum_54_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * ((25 : ℝ)/132) = 3 / 2 := by norm_num
        rw [e]; exact (zsum_32_k7q2 logEnv hlogEnv)) lU0_k7q2 lU1_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg ((25 : ℝ)/132)],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((0 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd0 : ∫ φ in (Real.arccos ((25 : ℝ)/132))..(Real.arccos ((0 : ℝ)/132)), logEnv T φ ≤ 0.2405311 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((0 : ℝ)/132)) (u₁ := ((25 : ℝ)/132)) (La := 1.5284) (Lb := 0.9633)
      (D := 0.19267) (S := 0.01808)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((len_0_k7q2 logEnv hlogEnv)) (sinj_0_k7q2) hpt0
    refine h.trans ?_
    norm_num
  have hpt1 : ∀ φ ∈ Set.Icc (Real.arccos ((50 : ℝ)/132)) (Real.arccos ((25 : ℝ)/132)),
      logEnv T φ ≤ 0.9633 + (0.6767 - 0.9633) / (((50 : ℝ)/132) - ((25 : ℝ)/132)) * (Real.cos φ - ((25 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((25 : ℝ)/132)) (u₁ := ((50 : ℝ)/132))
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((25 : ℝ)/132)) (u₁ := ((50 : ℝ)/132)) (La := 0.9633) (Lb := 0.6767)
      (Ua := 2.620) (Ub := 1.967) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((25 : ℝ)/132) = 3 / 2 := by norm_num
        rw [e]; exact (zsum_32_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * ((50 : ℝ)/132) = 7 / 4 := by norm_num
        rw [e]; exact (zsum_74_k7q2 logEnv hlogEnv)) lU1_k7q2 lU2_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg ((50 : ℝ)/132)],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((25 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd1 : ∫ φ in (Real.arccos ((50 : ℝ)/132))..(Real.arccos ((25 : ℝ)/132)), logEnv T φ ≤ 0.1643802 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((25 : ℝ)/132)) (u₁ := ((50 : ℝ)/132)) (La := 0.9633) (Lb := 0.6767)
      (D := 0.19981) (S := 0.05641)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((len_1_k7q2 logEnv hlogEnv)) (sinj_1_k7q2) hpt1
    refine h.trans ?_
    norm_num
  have hpt2 : ∀ φ ∈ Set.Icc (Real.arccos ((75 : ℝ)/132)) (Real.arccos ((50 : ℝ)/132)),
      logEnv T φ ≤ 0.6767 + (0.4997 - 0.6767) / (((75 : ℝ)/132) - ((50 : ℝ)/132)) * (Real.cos φ - ((50 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((50 : ℝ)/132)) (u₁ := ((75 : ℝ)/132))
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((50 : ℝ)/132)) (u₁ := ((75 : ℝ)/132)) (La := 0.6767) (Lb := 0.4997)
      (Ua := 1.967) (Ub := 1.648) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((50 : ℝ)/132) = 7 / 4 := by norm_num
        rw [e]; exact (zsum_74_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * ((75 : ℝ)/132) = (2:ℝ) / 1 := by norm_num
        rw [e]; exact (zsum_2_k7q2 logEnv hlogEnv)) lU2_k7q2 lU3_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg ((75 : ℝ)/132)],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((50 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd2 : ∫ φ in (Real.arccos ((75 : ℝ)/132))..(Real.arccos ((50 : ℝ)/132)), logEnv T φ ≤ 0.1284216 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((50 : ℝ)/132)) (u₁ := ((75 : ℝ)/132)) (La := 0.6767) (Lb := 0.4997)
      (D := 0.21759) (S := 0.10256)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((len_2_k7q2 logEnv hlogEnv)) (sinj_2_k7q2) hpt2
    refine h.trans ?_
    norm_num
  have hpt3 : ∀ φ ∈ Set.Icc (Real.arccos ((100 : ℝ)/132)) (Real.arccos ((75 : ℝ)/132)),
      logEnv T φ ≤ 0.4997 + (0.3806 - 0.4997) / (((100 : ℝ)/132) - ((75 : ℝ)/132)) * (Real.cos φ - ((75 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((75 : ℝ)/132)) (u₁ := ((100 : ℝ)/132))
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((75 : ℝ)/132)) (u₁ := ((100 : ℝ)/132)) (La := 0.4997) (Lb := 0.3806)
      (Ua := 1.648) (Ub := 1.463) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((75 : ℝ)/132) = (2:ℝ) / 1 := by norm_num
        rw [e]; exact (zsum_2_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * ((100 : ℝ)/132) = 9 / 4 := by norm_num
        rw [e]; exact (zsum_94_k7q2 logEnv hlogEnv)) lU3_k7q2 lU4_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg ((100 : ℝ)/132)],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((75 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd3 : ∫ φ in (Real.arccos ((100 : ℝ)/132))..(Real.arccos ((75 : ℝ)/132)), logEnv T φ ≤ 0.1133963 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((75 : ℝ)/132)) (u₁ := ((100 : ℝ)/132)) (La := 0.4997) (Lb := 0.3806)
      (D := 0.25717) (S := 0.17015)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((len_3_k7q2 logEnv hlogEnv)) (sinj_3_k7q2) hpt3
    refine h.trans ?_
    norm_num
  have hpt4 : ∀ φ ∈ Set.Icc (Real.arccos ((125 : ℝ)/132)) (Real.arccos ((100 : ℝ)/132)),
      logEnv T φ ≤ 0.3806 + (0.2958 - 0.3806) / (((125 : ℝ)/132) - ((100 : ℝ)/132)) * (Real.cos φ - ((100 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((100 : ℝ)/132)) (u₁ := ((125 : ℝ)/132))
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((100 : ℝ)/132)) (u₁ := ((125 : ℝ)/132)) (La := 0.3806) (Lb := 0.2958)
      (Ua := 1.463) (Ub := 1.344) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((100 : ℝ)/132) = 9 / 4 := by norm_num
        rw [e]; exact (zsum_94_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * ((125 : ℝ)/132) = 5 / 2 := by norm_num
        rw [e]; exact (zsum_52_k7q2 logEnv hlogEnv)) lU4_k7q2 lU5_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg ((125 : ℝ)/132)],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((100 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd4 : ∫ φ in (Real.arccos ((125 : ℝ)/132))..(Real.arccos ((100 : ℝ)/132)), logEnv T φ ≤ 0.1299239 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((100 : ℝ)/132)) (u₁ := ((125 : ℝ)/132)) (La := 0.3806) (Lb := 0.2958)
      (D := 0.38665) (S := 0.33141)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((len_4_k7q2 logEnv hlogEnv)) (sinj_4_k7q2) hpt4
    refine h.trans ?_
    norm_num
  have hpt5 : ∀ φ ∈ Set.Icc (Real.arccos 1) (Real.arccos ((125 : ℝ)/132)),
      logEnv T φ ≤ 0.2958 + (0.2958 - 0.2958) / (1 - ((125 : ℝ)/132)) * (Real.cos φ - ((125 : ℝ)/132)) := by
    intro φ hφ
    have hmem := cos_mem_Icc_of_mem_Icc_arccos_k7q2 (u₀ := ((125 : ℝ)/132)) (u₁ := 1)
      (by norm_num) (by norm_num) (by norm_num) hφ
    have hbnd := chord_pt_k7q2 logEnv hlogEnv (u₀ := ((125 : ℝ)/132)) (u₁ := 1) (La := 0.2958) (Lb := 0.2958)
      (Ua := 1.344) (Ub := 1.344) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have e : (5:ℝ)/4 + 1.32 * ((125 : ℝ)/132) = 5 / 2 := by norm_num
        rw [e]; exact (zsum_52_k7q2 logEnv hlogEnv)) (by
        have e : (5:ℝ)/4 + 1.32 * (1:ℝ) = 257 / 100 := by norm_num
        rw [e]
        exact ((zsum_mono_k7q2 logEnv hlogEnv) (by norm_num : (1:ℝ) < 5 / 2) (by norm_num : (5:ℝ) / 2 ≤ 257 / 100)).trans (zsum_52_k7q2 logEnv hlogEnv)) lU5_k7q2 lU5_k7q2 hmem
    rw [logEnvelope_branch1_k7q2 logEnv hlogEnv (T := T) (φ := φ) ⟨by linarith [hφ.1, Real.arccos_nonneg 1],
      by linarith [hφ.2, Real.arccos_le_pi_div_two.mpr (by norm_num : (0:ℝ) ≤ ((125 : ℝ)/132))]⟩]
    exact hbnd
  have hbnd5 : ∫ φ in (0:ℝ)..(Real.arccos ((125 : ℝ)/132)), logEnv T φ ≤ 0.1042400 := by
    have h := branch_one_piece_k7q2 logEnv hlogEnv (T := T) (u₀ := ((125 : ℝ)/132)) (u₁ := 1) (La := 0.2958) (Lb := 0.2958)
      (D := 0.3524) (S := 0.32132)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by linarith [(len_last_k7q2 logEnv hlogEnv), Real.arccos_one])) (sinj_last_k7q2) hpt5
    rw [Real.arccos_one] at h
    refine h.trans ?_
    norm_num
  rw [← Real.arccos_zero]
  have E5 := intervalIntegral.integral_add_adjacent_intervals
    (hsub 0 (Real.arccos ((125 : ℝ)/132)) le_rfl (Real.arccos_nonneg _) Real.pi_pos.le
      (Real.arccos_le_pi _))
    (hsub (Real.arccos ((125 : ℝ)/132)) (Real.arccos 0) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
  have E4 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (Real.arccos ((125 : ℝ)/132)) (Real.arccos ((100 : ℝ)/132)) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
    (hsub (Real.arccos ((100 : ℝ)/132)) (Real.arccos 0) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
  have E3 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (Real.arccos ((100 : ℝ)/132)) (Real.arccos ((75 : ℝ)/132)) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
    (hsub (Real.arccos ((75 : ℝ)/132)) (Real.arccos 0) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
  have E2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (Real.arccos ((75 : ℝ)/132)) (Real.arccos ((50 : ℝ)/132)) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
    (hsub (Real.arccos ((50 : ℝ)/132)) (Real.arccos 0) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
  have E1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (Real.arccos ((50 : ℝ)/132)) (Real.arccos ((25 : ℝ)/132)) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
    (hsub (Real.arccos ((25 : ℝ)/132)) (Real.arccos 0) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _) (Real.arccos_le_pi _))
  have e0 : Real.arccos ((0 : ℝ)/132) = Real.arccos 0 := by norm_num
  rw [e0] at hbnd0
  have E5' : (∫ φ in (0:ℝ)..(Real.arccos ((125 : ℝ)/132)), logEnv T φ) +
      ∫ φ in (Real.arccos ((125 : ℝ)/132))..(Real.arccos 0), logEnv T φ
      = ∫ φ in (0:ℝ)..(Real.arccos 0), logEnv T φ := E5
  have E4' : (∫ φ in (Real.arccos ((125 : ℝ)/132))..(Real.arccos ((100 : ℝ)/132)), logEnv T φ) +
      ∫ φ in (Real.arccos ((100 : ℝ)/132))..(Real.arccos 0), logEnv T φ
      = ∫ φ in (Real.arccos ((125 : ℝ)/132))..(Real.arccos 0), logEnv T φ := E4
  have E3' : (∫ φ in (Real.arccos ((100 : ℝ)/132))..(Real.arccos ((75 : ℝ)/132)), logEnv T φ) +
      ∫ φ in (Real.arccos ((75 : ℝ)/132))..(Real.arccos 0), logEnv T φ
      = ∫ φ in (Real.arccos ((100 : ℝ)/132))..(Real.arccos 0), logEnv T φ := E3
  have E2' : (∫ φ in (Real.arccos ((75 : ℝ)/132))..(Real.arccos ((50 : ℝ)/132)), logEnv T φ) +
      ∫ φ in (Real.arccos ((50 : ℝ)/132))..(Real.arccos 0), logEnv T φ
      = ∫ φ in (Real.arccos ((75 : ℝ)/132))..(Real.arccos 0), logEnv T φ := E2
  have E1' : (∫ φ in (Real.arccos ((50 : ℝ)/132))..(Real.arccos ((25 : ℝ)/132)), logEnv T φ) +
      ∫ φ in (Real.arccos ((25 : ℝ)/132))..(Real.arccos 0), logEnv T φ
      = ∫ φ in (Real.arccos ((50 : ℝ)/132))..(Real.arccos 0), logEnv T φ := E1
  linarith [E1', E2', E3', E4', E5', hbnd0, hbnd1, hbnd2, hbnd3, hbnd4, hbnd5]
private theorem q_lo_k7q2 : 0.56531 ≤ Real.log 1.76 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 0.56531) (by norm_num) (by norm_num) (n := 12) (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem q_hi_k7q2 : Real.log 1.76 ≤ 0.56532 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine (by norm_num : (1.76 : ℝ) ≤
    ∑ m ∈ Finset.range 12, (0.56532 : ℝ) ^ m / (m.factorial : ℝ)).trans ?_
  exact Real.sum_le_exp_of_nonneg (by norm_num) 12
private theorem four_r_three_k7q2 : (4 * 1.32 / 3 : ℝ) = 1.76 := by norm_num
private theorem q_lo'_k7q2 : 0.56531 ≤ Real.log (4 * 1.32 / 3) := by
  rw [four_r_three_k7q2]; exact q_lo_k7q2
private theorem q_hi'_k7q2 : Real.log (4 * 1.32 / 3) ≤ 0.56532 := by
  rw [four_r_three_k7q2]; exact q_hi_k7q2
private theorem two_pi_q_lo_k7q2 : 3.5519 ≤ 2 * Real.pi * Real.log (4 * 1.32 / 3) := by
  have h1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2 : (0.56531 : ℝ) ≤ Real.log (4 * 1.32 / 3) := q_lo'_k7q2
  nlinarith
private theorem s_hi_k7q2 : 1 / (2 * Real.pi * Real.log (4 * 1.32 / 3)) ≤ 0.28154 := by
  have h := two_pi_q_lo_k7q2
  have hp : (0:ℝ) < 2 * Real.pi * Real.log (4 * 1.32 / 3) := by
    have := q_lo'_k7q2
    nlinarith [Real.pi_pos]
  rw [div_le_iff₀ hp]
  nlinarith
private theorem two_q_hi_k7q2 : 2 * Real.log (4 * 1.32 / 3) ≤ 1.13064 := by
  have := q_hi'_k7q2
  linarith
private theorem exp_le_rat_k7q2 {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n)
    (h : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) ≤ c) :
    Real.exp x ≤ c :=
  (Real.exp_bound' hx0 hx1 hn).trans h
private theorem log_ge_of_exp_le_k7q2 {x y : ℝ} (hy : 0 < y) (h : Real.exp x ≤ y) : x ≤ Real.log y :=
  (Real.le_log_iff_exp_le hy).mpr h
private theorem log_le_of_le_exp_k7q2 {x y : ℝ} (hx : 0 < x) (h : x ≤ Real.exp y) : Real.log x ≤ y :=
  (Real.log_le_iff_le_exp hx).mpr h
private theorem exp_7244_k7q2 : Real.exp 0.7244 ≤ 2.0635 := by
  refine exp_le_rat_k7q2 (x := 0.7244) (c := 2.0635) (by norm_num) (by norm_num) (n := 20)
    (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem pow_20635_k7q2 : (2.0635 : ℝ) ^ 10 ≤ 1400 := by norm_num
private theorem log_1400_ge_k7q2 : 7.244 ≤ Real.log 1400 := by
  refine log_ge_of_exp_le_k7q2 (by norm_num) ?_
  have h : Real.exp (7.244 : ℝ) = Real.exp (0.7244 : ℝ) ^ 10 := by
    rw [show (7.244 : ℝ) = (10 : ℕ) * 0.7244 by norm_num, Real.exp_nat_mul]
  rw [h]
  calc Real.exp 0.7244 ^ 10 ≤ (2.0635 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_7244_k7q2 10
    _ ≤ 1400 := pow_20635_k7q2
private theorem log_T_ge_k7q2 {T : ℝ} (hT : 1400 ≤ T) : 7.244 ≤ Real.log T :=
  log_1400_ge_k7q2.trans (Real.log_le_log (by norm_num) hT)
private theorem exp_099_k7q2 : Real.exp 0.99 ≤ 2.6914 := by
  refine exp_le_rat_k7q2 (x := 0.99) (c := 2.6914) (by norm_num) (by norm_num) (n := 18)
    (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem exp_198_le_k7q2 : Real.exp 1.98 ≤ 7.244 := by
  have h : Real.exp (1.98 : ℝ) = Real.exp (0.99 : ℝ) ^ 2 := by
    rw [show (1.98 : ℝ) = (2 : ℕ) * 0.99 by norm_num, Real.exp_nat_mul]
  rw [h]
  calc Real.exp 0.99 ^ 2 ≤ (2.6914 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_099_k7q2 2
    _ ≤ 7.244 := by norm_num
private theorem log_log_T_ge_k7q2 {T : ℝ} (hT : 1400 ≤ T) : 1.98 ≤ Real.log (Real.log T) :=
  (log_ge_of_exp_le_k7q2 (by norm_num : (0:ℝ) < 7.244) exp_198_le_k7q2).trans
    (Real.log_le_log (by norm_num) (log_T_ge_k7q2 hT))
private theorem exp_1837_k7q2 : Real.exp 0.1837 ≤ 1.20166 := by
  refine exp_le_rat_k7q2 (x := 0.1837) (c := 1.20166) (by norm_num) (by norm_num) (n := 18)
    (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
private theorem pow_12017_k7q2 : (1.20166 : ℝ) ^ 10 ≤ 6.2795 := by norm_num
private theorem log_two_pi_ge_k7q2 : 1.837 ≤ Real.log (2 * Real.pi) := by
  refine log_ge_of_exp_le_k7q2 (by have := Real.pi_pos; positivity) ?_
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2 : Real.exp (1.837 : ℝ) = Real.exp (0.1837 : ℝ) ^ 10 := by
    rw [show (1.837 : ℝ) = (10 : ℕ) * 0.1837 by norm_num, Real.exp_nat_mul]
  rw [h2]
  calc Real.exp 0.1837 ^ 10 ≤ (1.20166 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_1837_k7q2 10
    _ ≤ 6.2795 := pow_12017_k7q2
    _ ≤ 2 * Real.pi := by nlinarith
private theorem log_one_add_le_div_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    Real.log (T + 1.32) ≤ Real.log T + 0.000943 := by
  have hT0 : (0:ℝ) < T := by linarith
  have h1 : Real.log (T + 1.32) = Real.log T + Real.log (1 + 1.32 / T) := by
    rw [← Real.log_mul hT0.ne' (by positivity)]
    congr 1
    field_simp
  rw [h1]
  have h2 : Real.log (1 + 1.32 / T) ≤ 1.32 / T := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1.32 / T by positivity)
    linarith
  have h3 : 1.32 / T ≤ 0.000943 := by
    rw [div_le_iff₀ hT0]; nlinarith
  linarith
private theorem loglog_shift_le_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    Real.log (Real.log (T + 1.32)) ≤ Real.log (Real.log T) + 0.00014 := by
  have hT0 : (0:ℝ) < T := by linarith
  have hlog := log_T_ge_k7q2 hT
  have h1 : Real.log (T + 1.32) ≤ Real.log T + 0.000943 := log_one_add_le_div_k7q2 hT
  have hLT : (0:ℝ) < Real.log (T + 1.32) := by
    have := Real.log_pos (by linarith : (1:ℝ) < T + 1.32)
    linarith
  have hB : (0:ℝ) < Real.log T := by linarith
  have hratio : Real.log (T + 1.32) / Real.log T ≤ Real.exp (0.000943 / Real.log T) := by
    rw [div_le_iff₀ hB]
    have h3 : 1 + 0.000943 / Real.log T ≤ Real.exp (0.000943 / Real.log T) := by
      have := Real.add_one_le_exp (0.000943 / Real.log T)
      linarith
    have h4 : Real.log (T + 1.32) ≤ Real.log T * (1 + 0.000943 / Real.log T) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hB.ne']
      linarith
    exact h4.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h3 hB.le)
  have h2 : Real.log (Real.log (T + 1.32)) - Real.log (Real.log T) ≤ 0.000943 / Real.log T := by
    rw [← Real.log_div hLT.ne' hB.ne']
    calc Real.log (Real.log (T + 1.32) / Real.log T) ≤ Real.log (Real.exp (0.000943 / Real.log T)) :=
          Real.log_le_log (by positivity) hratio
      _ = 0.000943 / Real.log T := Real.log_exp _
  have h5 : 0.000943 / Real.log T ≤ 0.00014 := by
    rw [div_le_iff₀ hB]
    nlinarith
  linarith
private theorem c3_le_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) ≤ 2.045e-6 := by
  have hd : (0:ℝ) < (T - 1.32) ^ 2 - 4 := by nlinarith
  have h1 : (T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4) = 1 + 4 / ((T - 1.32) ^ 2 - 4) := by
    field_simp
    ring
  rw [h1, Real.log_le_iff_le_exp (by positivity)]
  have h2 : 1 + 4 / ((T - 1.32) ^ 2 - 4) ≤ Real.exp (2.045e-6 : ℝ) := by
    have h4 : 4 / ((T - 1.32) ^ 2 - 4) ≤ 2.045e-6 := by
      rw [div_le_iff₀ hd]
      nlinarith
    have h5 := Real.add_one_le_exp (2.045e-6 : ℝ)
    linarith
  exact h2
private theorem L_le_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    Real.log ((T + 1.32) / (2 * Real.pi)) ≤ Real.log T - 1.836 := by
  have hT0 : (0:ℝ) < T := by linarith
  rw [Real.log_div (by linarith) (by have := Real.pi_pos; positivity)]
  have h1 := log_one_add_le_div_k7q2 hT
  have h2 := log_two_pi_ge_k7q2
  linarith
private theorem rpow_rat_ge_k7q2 {n c : ℝ} (hn : 0 < n) {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hc : 0 < c)
    (h : c ^ k * n ^ p ≤ 1) : c ≤ n ^ (-((p : ℝ) / k)) := by
  rw [← neg_div]
  have hn0 : (0 : ℝ) ≤ n := le_of_lt hn
  have hc0 : (0 : ℝ) ≤ c := le_of_lt hc
  have hexp : (-(p : ℝ) / k) = (-(p : ℝ)) * (1 / (k : ℝ)) := by field_simp
  rw [hexp, Real.rpow_mul hn0]
  have key : c ^ (k : ℝ) ≤ n ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg hn0, Real.rpow_natCast, Real.rpow_natCast, ← one_div,
      le_div_iff₀ (pow_pos hn p)]
    simpa only [mul_comm] using h
  calc c = (c ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_mul hc0, show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one]
    _ ≤ (n ^ (-(p : ℝ))) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hc0 _) key (by positivity)
private theorem zeta_54_le_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) : ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ ≤ 4.609 :=
  ((zeta_norm_le_tsum_k7q2 logEnv hlogEnv) ((5:ℝ)/4) (by norm_num)).trans (zsum_54_k7q2 logEnv hlogEnv)
private theorem zeta_re_52_k7q2 : (riemannZeta (Complex.ofReal ((5:ℝ)/2))).re =
    ∑' n : ℕ, (n : ℝ) ^ (-((5:ℝ)/2)) := by
  have hp : Complex.ofReal ((5:ℝ)/2) = ((5:ℂ)/2) := by push_cast; ring
  have hre : 1 < (Complex.ofReal ((5:ℝ)/2)).re := by
    rw [hp]; norm_num
  have hsumm : Summable fun n : ℕ => (1:ℂ)/(n:ℂ)^(Complex.ofReal ((5:ℝ)/2)) :=
    Complex.summable_one_div_nat_cpow.mpr hre
  rw [zeta_eq_tsum_one_div_nat_cpow hre, Complex.re_tsum hsumm]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ((0:ℂ))^(Complex.ofReal ((5:ℝ)/2)) = 0 :=
      Complex.zero_cpow (x := Complex.ofReal ((5:ℝ)/2)) (by
        rw [Complex.ofReal_ne_zero]; norm_num)
    simp only [Nat.cast_zero, h0, div_zero, Complex.zero_re,
      Real.zero_rpow (x := -((5:ℝ)/2)) (by norm_num)]
  · have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have h1 : ((n:ℂ))^(Complex.ofReal ((5:ℝ)/2)) = Complex.ofReal ((n:ℝ)^((5:ℝ)/2)) := by
      have := (Complex.ofReal_cpow (x := (n:ℝ)) (le_of_lt hn') ((5:ℝ)/2)).symm
      simpa using this
    rw [h1, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, Real.rpow_neg (le_of_lt hn')]
private theorem zsum_52_ge_k7q2 : (1.3406:ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-((5:ℝ)/2)) := by
  have hsumm : Summable fun n : ℕ => (n:ℝ)^(-((5:ℝ)/2)) := Real.summable_nat_rpow.2 (by norm_num)
  have t2 : (0.176776:ℝ) ≤ (2:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 2) (p := 5) (k := 2) (c := 0.176776) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 : (0.06415:ℝ) ≤ (3:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 3) (p := 5) (k := 2) (c := 0.06415) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 : (0.03125:ℝ) ≤ (4:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 4) (p := 5) (k := 2) (c := 0.03125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 : (0.017888:ℝ) ≤ (5:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 5) (p := 5) (k := 2) (c := 0.017888) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 : (0.01134:ℝ) ≤ (6:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 6) (p := 5) (k := 2) (c := 0.01134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 : (0.007713:ℝ) ≤ (7:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 7) (p := 5) (k := 2) (c := 0.007713) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 : (0.005524:ℝ) ≤ (8:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 8) (p := 5) (k := 2) (c := 0.005524) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 : (0.004115:ℝ) ≤ (9:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 9) (p := 5) (k := 2) (c := 0.004115) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 : (0.003162:ℝ) ≤ (10:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 10) (p := 5) (k := 2) (c := 0.003162) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 : (0.002491:ℝ) ≤ (11:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 11) (p := 5) (k := 2) (c := 0.002491) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 : (0.002004:ℝ) ≤ (12:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 12) (p := 5) (k := 2) (c := 0.002004) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 : (0.001641:ℝ) ≤ (13:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 13) (p := 5) (k := 2) (c := 0.001641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 : (0.001363:ℝ) ≤ (14:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 14) (p := 5) (k := 2) (c := 0.001363) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 : (0.001147:ℝ) ≤ (15:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 15) (p := 5) (k := 2) (c := 0.001147) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 : (0.000976:ℝ) ≤ (16:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 16) (p := 5) (k := 2) (c := 0.000976) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 : (0.000839:ℝ) ≤ (17:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 17) (p := 5) (k := 2) (c := 0.000839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 : (0.000727:ℝ) ≤ (18:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 18) (p := 5) (k := 2) (c := 0.000727) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 : (0.000635:ℝ) ≤ (19:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 19) (p := 5) (k := 2) (c := 0.000635) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 : (0.000559:ℝ) ≤ (20:ℝ)^(-((5:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 20) (p := 5) (k := 2) (c := 0.000559) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS : (1.3343:ℝ) ≤ ∑ n ∈ Finset.range 21, (n:ℝ)^(-((5:ℝ)/2)) := by
    have z0 : (0:ℝ)^(-((5:ℝ)/2)) = 0 := Real.zero_rpow (x := -((5:ℝ)/2)) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
    norm_num
    linarith
  have hanti : AntitoneOn (fun t : ℝ => t^(-((5:ℝ)/2))) (Set.Ici (21:ℝ)) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have hx0 : (0:ℝ) < x := by linarith
    have hy0 : (0:ℝ) < y := by linarith
    have hxy' : x ^ ((5:ℝ)/2) ≤ y ^ ((5:ℝ)/2) :=
      Real.rpow_le_rpow hx0.le hxy (by norm_num)
    show y ^ (-((5:ℝ)/2)) ≤ x ^ (-((5:ℝ)/2))
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < x ^ ((5:ℝ)/2)) hxy'
  have hnn : ∀ t ∈ Set.Ioi (21:ℝ), 0 ≤ t^(-((5:ℝ)/2)) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    exact Real.rpow_nonneg (by linarith) _
  have htail := AntitoneOn.integral_le_tsum_comp_add (f := fun t : ℝ => t^(-((5:ℝ)/2))) 21 hanti hsumm hnn
  have hval : (∫ x : ℝ in Set.Ioi (21:ℝ), x^(-((5:ℝ)/2))) = (2/3) * (21:ℝ)^(-((3:ℝ)/2)) := by
    rw [integral_Ioi_rpow_of_lt (a := -((5:ℝ)/2)) (by norm_num) (by norm_num : (0:ℝ) < 21)]
    rw [show (-((5:ℝ)/2) + 1) = -((3:ℝ)/2) by norm_num]
    field_simp
  have h21 : (0.010391:ℝ) ≤ (21:ℝ)^(-((3:ℝ)/2)) := by
    simpa using rpow_rat_ge_k7q2 (n := 21) (p := 3) (k := 2) (c := 0.010391) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsp := hsumm.sum_add_tsum_nat_add 21
  linarith [hsp, htail, hval, h21, hS]
private theorem zeta_52_ge_k7q2 : (1.3406:ℝ) ≤ ‖riemannZeta (Complex.ofReal ((5:ℝ)/2))‖ := by
  have h1 : (1.3406:ℝ) ≤ (riemannZeta (Complex.ofReal ((5:ℝ)/2))).re := by
    rw [zeta_re_52_k7q2]; exact zsum_52_ge_k7q2
  exact h1.trans (Complex.re_le_norm _)
private theorem arccos_neg_25_ge_k7q2 : π/2 ≤ Real.arccos ((-(25:ℝ))/132) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin,
    show ((-(25:ℝ))/132) = -((25:ℝ)/132) by ring, Real.arcsin_neg]
  have h : (0:ℝ) ≤ Real.arcsin ((25:ℝ)/132) := (Real.arcsin_nonneg).mpr (by norm_num)
  linarith
private theorem loglog_nonneg_k7q2 {T : ℝ} (hT : 1400 ≤ T) : 0 ≤ Real.log (Real.log (T + 1.32)) := by
  apply Real.log_nonneg
  exact (by norm_num : (1:ℝ) ≤ 7.244).trans (log_T_ge_k7q2 (by linarith : 1400 ≤ T + 1.32))
private theorem loglog_ge_15284_k7q2 {T : ℝ} (hT : 1400 ≤ T) : (1.5284:ℝ) ≤ Real.log (Real.log (T + 1.32)) := by
  have h1 : (1.5284:ℝ) ≤ Real.log (Real.log T) := (by norm_num : (1.5284:ℝ) ≤ 1.98).trans (log_log_T_ge_k7q2 hT)
  have h2 : (0:ℝ) < Real.log T := by linarith [log_T_ge_k7q2 hT]
  refine h1.trans (Real.log_le_log h2 ?_)
  exact Real.log_le_log (by linarith [hT]) (by linarith)
private theorem c3_nonneg_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    0 ≤ Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) := by
  apply Real.log_nonneg
  have hd : (0:ℝ) < (T - 1.32) ^ 2 - 4 := by nlinarith
  rw [one_le_div hd]
  nlinarith
private theorem Lbranch_nonneg_k7q2 {T : ℝ} (hT : 1400 ≤ T) :
    0 ≤ Real.log ((T + 1.32) / (2 * Real.pi)) := by
  apply Real.log_nonneg
  rw [one_le_div (by have := Real.pi_pos; positivity)]
  nlinarith [Real.pi_lt_four]
private theorem sin_arccos_neg_25_k7q2 : Real.sin (Real.arccos ((-(25:ℝ))/132)) = Real.sqrt (1 - (25/132)^2) := by
  rw [Real.sin_arccos]
  norm_num
private theorem sin_arccos_neg_125_k7q2 : Real.sin (Real.arccos ((-(125:ℝ))/132)) = Real.sqrt (1 - (125/132)^2) := by
  rw [Real.sin_arccos]
  norm_num
private theorem arccos_neg_le_neg_k7q2 : Real.arccos ((-(25:ℝ))/132) ≤ Real.arccos ((-(125:ℝ))/132) := by
  apply Real.arccos_le_arccos
  norm_num
private theorem arccos_neg25_le_pi_k7q2 : Real.arccos ((-(25:ℝ))/132) ≤ π := Real.arccos_le_pi _
private theorem arccos_neg125_le_pi_k7q2 : Real.arccos ((-(125:ℝ))/132) ≤ π := Real.arccos_le_pi _
private theorem piece3_pt_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (Real.arccos ((-(25:ℝ))/132)) (Real.arccos ((-(125:ℝ))/132))) :
    logEnv T φ ≤
      Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) + Real.log (Real.log (T + 1.32)) +
        (1 - (5/4 + 1.32 * Real.cos φ)) / 2 * Real.log ((T + 1.32) / (2 * Real.pi)) := by
  obtain ⟨h1, h2⟩ := hφ
  have hcos_le : Real.cos φ ≤ -(25:ℝ)/132 := by
    have hc : Real.cos φ ≤ Real.cos (Real.arccos ((-(25:ℝ))/132)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.arccos ((-(25:ℝ))/132)) (y := φ)
        (Real.arccos_nonneg _) (by linarith [h2, arccos_neg125_le_pi_k7q2]) h1
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hc
  have hcos_ge : -(125:ℝ)/132 ≤ Real.cos φ := by
    have hc : Real.cos (Real.arccos ((-(125:ℝ))/132)) ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := φ) (y := Real.arccos ((-(125:ℝ))/132))
        (by linarith [h1, arccos_neg_25_ge_k7q2, Real.pi_pos]) arccos_neg125_le_pi_k7q2 h2
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hc
  have hσle : 5/4 + 1.32 * Real.cos φ ≤ 1 := by nlinarith
  have hσ2 : ¬ ((5:ℝ)/4 ≤ 5/4 + 1.32 * Real.cos φ) := by
    intro h; linarith
  have hσ3 : (0:ℝ) ≤ 5/4 + 1.32 * Real.cos φ := by nlinarith
  rw [hlogEnv]
  dsimp only
  rw [if_neg hσ2]
  by_cases hcase : (1:ℝ) ≤ 5/4 + 1.32 * Real.cos φ
  · rw [if_pos hcase]
    have hσeq : 5/4 + 1.32 * Real.cos φ = 1 := le_antisymm hσle hcase
    have hc3 := c3_nonneg_k7q2 hT
    rw [hσeq]
    linarith
  · rw [if_neg hcase, if_pos hσ3]
    linarith
private theorem piece3_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T) :
    ∫ φ in (Real.arccos ((-(25:ℝ))/132))..(Real.arccos ((-(125:ℝ))/132)), logEnv T φ ≤
      (Real.arccos ((-(125:ℝ))/132) - Real.arccos ((-(25:ℝ))/132)) *
        (Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) + Real.log (Real.log (T + 1.32))) +
      Real.log ((T + 1.32) / (2 * Real.pi)) *
        (-(Real.arccos ((-(125:ℝ))/132) - Real.arccos ((-(25:ℝ))/132)) / 8 +
          0.66 * (Real.sqrt (1 - (25/132)^2) - Real.sqrt (1 - (125/132)^2))) := by
  set a := Real.arccos ((-(25:ℝ))/132) with ha
  set b := Real.arccos ((-(125:ℝ))/132) with hb
  set c3 := Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) with hc3
  set L2 := Real.log (Real.log (T + 1.32)) with hL2
  set L := Real.log ((T + 1.32) / (2 * Real.pi)) with hL
  have hab : a ≤ b := arccos_neg_le_neg_k7q2
  have hInt1 : IntervalIntegrable (logEnv T) volume a b := by
    refine ((logEnvelope_integrable_k7q2 logEnv hlogEnv) T).mono_set ?_
    intro x hx
    simp only [Set.uIcc_of_le hab, Set.uIcc_of_le Real.pi_pos.le] at hx ⊢
    have ha0 : (0:ℝ) ≤ a := by rw [ha]; exact Real.arccos_nonneg _
    exact ⟨by linarith [hx.1, ha0], by linarith [hx.2, arccos_neg125_le_pi_k7q2]⟩
  have hInt2 : IntervalIntegrable
      (fun φ : ℝ => c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos φ)) / 2) * L) volume a b :=
    (by fun_prop : Continuous fun φ : ℝ => c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos φ)) / 2) * L)
      |>.intervalIntegrable _ _
  have hmono : (∫ φ in a..b, logEnv T φ) ≤
      ∫ φ in a..b, (c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos φ)) / 2) * L) := by
    apply intervalIntegral.integral_mono_on hab hInt1 hInt2
    intro φ hφ
    have := (piece3_pt_k7q2 logEnv hlogEnv) hT hφ
    simpa [ha, hb, hc3, hL2, hL] using this
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => (c3 + L2) * y + (-(1/8)) * L * y - 0.66 * L * Real.sin y)
        (c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos x)) / 2) * L) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (c3 + L2) * y) (c3 + L2) x := by
      simpa using (hasDerivAt_id x).const_mul (c3 + L2)
    have h2 : HasDerivAt (fun y : ℝ => (-(1/8)) * L * y) ((-(1/8)) * L) x := by
      simpa using (hasDerivAt_id x).const_mul ((-(1/8)) * L)
    have h3 : HasDerivAt (fun y : ℝ => 0.66 * L * Real.sin y) (0.66 * L * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul (0.66 * L)
    have h4 := (h1.add h2).sub h3
    have heq : (c3 + L2) + (-(1/8)) * L - 0.66 * L * Real.cos x
        = c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos x)) / 2) * L := by ring
    rw [heq] at h4
    exact h4
  have hval : (∫ φ in a..b, (c3 + L2 + ((1 - (5/4 + 1.32 * Real.cos φ)) / 2) * L)) =
      (c3 + L2) * (b - a) + (-(1/8)) * L * (b - a) - 0.66 * L * (Real.sin b - Real.sin a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt2]
    ring
  rw [hval] at hmono
  have hsa : Real.sin a = Real.sqrt (1 - (25/132)^2) := by
    rw [ha]; exact sin_arccos_neg_25_k7q2
  have hsb : Real.sin b = Real.sqrt (1 - (125/132)^2) := by
    rw [hb]; exact sin_arccos_neg_125_k7q2
  rw [hsa, hsb] at hmono
  calc (∫ φ in a..b, logEnv T φ) ≤
        (c3 + L2) * (b - a) + (-(1/8)) * L * (b - a) -
          0.66 * L * (Real.sqrt (1 - (125/132)^2) - Real.sqrt (1 - (25/132)^2)) := hmono
    _ = (b - a) * (c3 + L2) + L * (-(b - a) / 8 + 0.66 * (Real.sqrt (1 - (25/132)^2) -
          Real.sqrt (1 - (125/132)^2))) := by ring
private theorem piece4_pt_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (Real.arccos ((-(125:ℝ))/132)) π) :
    logEnv T φ ≤
      Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) + Real.log (Real.log (T + 1.32)) +
        (1/2 - (5/4 + 1.32 * Real.cos φ)) * Real.log ((T + 1.32) / (2 * Real.pi)) := by
  obtain ⟨h1, h2⟩ := hφ
  have hcos_le : Real.cos φ ≤ -(125:ℝ)/132 := by
    have hc : Real.cos φ ≤ Real.cos (Real.arccos ((-(125:ℝ))/132)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.arccos ((-(125:ℝ))/132)) (y := φ)
        (Real.arccos_nonneg _) h2 h1
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hc
  have hσle : 5/4 + 1.32 * Real.cos φ ≤ 0 := by nlinarith
  have hσ1 : ¬ ((5:ℝ)/4 ≤ 5/4 + 1.32 * Real.cos φ) := by
    intro h; linarith
  have hσ2 : ¬ ((1:ℝ) ≤ 5/4 + 1.32 * Real.cos φ) := by
    intro h; linarith
  rw [hlogEnv]
  dsimp only
  rw [if_neg hσ1, if_neg hσ2]
  by_cases hcase : (0:ℝ) ≤ 5/4 + 1.32 * Real.cos φ
  · rw [if_pos hcase]
    have hσeq : 5/4 + 1.32 * Real.cos φ = 0 := le_antisymm hσle hcase
    have hc3 := c3_nonneg_k7q2 hT
    rw [hσeq]
    linarith
  · rw [if_neg hcase]
    have hc3 := c3_nonneg_k7q2 hT
    linarith
private theorem piece4_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T) :
    ∫ φ in (Real.arccos ((-(125:ℝ))/132))..π, logEnv T φ ≤
      (π - Real.arccos ((-(125:ℝ))/132)) *
        (Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) + Real.log (Real.log (T + 1.32))) +
      Real.log ((T + 1.32) / (2 * Real.pi)) *
        (-(3/4) * (π - Real.arccos ((-(125:ℝ))/132)) + 1.32 * Real.sqrt (1 - (125/132)^2)) := by
  set b := Real.arccos ((-(125:ℝ))/132) with hb
  set c3 := Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) with hc3
  set L2 := Real.log (Real.log (T + 1.32)) with hL2
  set L := Real.log ((T + 1.32) / (2 * Real.pi)) with hL
  have hbpi : b ≤ π := arccos_neg125_le_pi_k7q2
  have hInt1 : IntervalIntegrable (logEnv T) volume b π := by
    refine ((logEnvelope_integrable_k7q2 logEnv hlogEnv) T).mono_set ?_
    intro x hx
    simp only [Set.uIcc_of_le hbpi, Set.uIcc_of_le Real.pi_pos.le] at hx ⊢
    have hb0 : (0:ℝ) ≤ b := by rw [hb]; exact Real.arccos_nonneg _
    exact ⟨by linarith [hx.1, hb0], hx.2⟩
  have hInt2 : IntervalIntegrable
      (fun φ : ℝ => c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos φ)) * L) volume b π :=
    (by fun_prop : Continuous fun φ : ℝ => c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos φ)) * L)
      |>.intervalIntegrable _ _
  have hmono : (∫ φ in b..π, logEnv T φ) ≤
      ∫ φ in b..π, (c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos φ)) * L) := by
    apply intervalIntegral.integral_mono_on hbpi hInt1 hInt2
    intro φ hφ
    have := (piece4_pt_k7q2 logEnv hlogEnv) hT hφ
    simpa [hb, hc3, hL2, hL] using this
  have hderiv : ∀ x ∈ Set.uIcc b π,
      HasDerivAt (fun y : ℝ => (c3 + L2) * y + (-(3/4)) * L * y - 1.32 * L * Real.sin y)
        (c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos x)) * L) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (c3 + L2) * y) (c3 + L2) x := by
      simpa using (hasDerivAt_id x).const_mul (c3 + L2)
    have h2 : HasDerivAt (fun y : ℝ => (-(3/4)) * L * y) ((-(3/4)) * L) x := by
      simpa using (hasDerivAt_id x).const_mul ((-(3/4)) * L)
    have h3 : HasDerivAt (fun y : ℝ => 1.32 * L * Real.sin y) (1.32 * L * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul (1.32 * L)
    have h4 := (h1.add h2).sub h3
    have heq : (c3 + L2) + (-(3/4)) * L - 1.32 * L * Real.cos x
        = c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos x)) * L := by ring
    rw [heq] at h4
    exact h4
  have hval : (∫ φ in b..π, (c3 + L2 + (1/2 - (5/4 + 1.32 * Real.cos φ)) * L)) =
      (c3 + L2) * (π - b) + (-(3/4)) * L * (π - b) - 1.32 * L * (Real.sin π - Real.sin b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt2]
    ring
  rw [hval] at hmono
  have hsb : Real.sin b = Real.sqrt (1 - (125/132)^2) := by
    rw [hb]; exact sin_arccos_neg_125_k7q2
  rw [hsb, Real.sin_pi] at hmono
  calc (∫ φ in b..π, logEnv T φ) ≤
        (c3 + L2) * (π - b) + (-(3/4)) * L * (π - b) - 1.32 * L * (0 - Real.sqrt (1 - (125/132)^2)) := hmono
    _ = (π - b) * (c3 + L2) + L * (-(3/4) * (π - b) + 1.32 * Real.sqrt (1 - (125/132)^2)) := by ring
private theorem arcsin_sandwich_k7q2 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1/2) :
    x + x ^ 3 / 6 ≤ Real.arcsin x ∧ Real.arcsin x ≤ x + x ^ 3 / 3 := by
  have hx1 : x < 1 := by linarith
  have hmem : ∀ t ∈ Set.uIcc (0:ℝ) x, t < 1 := by
    intro t ht
    simp only [Set.uIcc_of_le hx0, Set.mem_Icc] at ht
    linarith [ht.2]
  have hmem0 : ∀ t ∈ Set.uIcc (0:ℝ) x, -1 < t := by
    intro t ht
    simp only [Set.uIcc_of_le hx0, Set.mem_Icc] at ht
    linarith [ht.1]
  have hInt1 : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2)).continuousOn
    · intro t ht
      exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hmem t ht, hmem0 t ht]))
  have hfund : (∫ t in (0:ℝ)..x, 1 / Real.sqrt (1 - t ^ 2)) = Real.arcsin x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arcsin)
      (fun t ht => Real.hasDerivAt_arcsin (ne_of_gt (hmem0 t ht)) (ne_of_lt (hmem t ht))) hInt1, Real.arcsin_zero,
      sub_zero]
  constructor
  · have hInt2 : IntervalIntegrable (fun t : ℝ => 1 + t ^ 2 / 2) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2 / 2).intervalIntegrable _ _
    have hmono : (∫ t in (0:ℝ)..x, (1 + t ^ 2 / 2)) ≤
        ∫ t in (0:ℝ)..x, 1 / Real.sqrt (1 - t ^ 2) := by
      apply intervalIntegral.integral_mono_on hx0 hInt2 hInt1
      intro t ht
      simp only [Set.uIcc_of_le hx0, Set.mem_Icc] at ht
      have ht1 : (0:ℝ) < 1 - t ^ 2 := by nlinarith [ht.2]
      have hu : (0:ℝ) < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr ht1
      have hkey : (1 + t ^ 2 / 2) * Real.sqrt (1 - t ^ 2) ≤ 1 := by
        have hsq : ((1 + t ^ 2 / 2) * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht1.le]
          nlinarith [sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^4)]
        nlinarith [hsq, Real.sqrt_nonneg (1 - t ^ 2), ht1]
      exact (le_div_iff₀ hu).mpr hkey
    have hval : (∫ t in (0:ℝ)..x, (1 + t ^ 2 / 2)) = x + x ^ 3 / 6 := by
      have hderiv : ∀ y ∈ Set.uIcc (0:ℝ) x,
          HasDerivAt (fun y : ℝ => y + y ^ 3 / 6) (1 + y ^ 2 / 2) y := by
        intro y hy
        have h1 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (y ^ 2 / 2) y := by
          have := hasDerivAt_pow 3 y
          have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) ((3 : ℕ) * y ^ 2 / 6) y := this.div_const 6
          convert h3 using 1
          ring
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt2]
      norm_num
    rw [← hfund, ← hval]
    exact hmono
  · have hInt2 : IntervalIntegrable (fun t : ℝ => 1 + t ^ 2) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).intervalIntegrable _ _
    have hmono : (∫ t in (0:ℝ)..x, 1 / Real.sqrt (1 - t ^ 2)) ≤
        ∫ t in (0:ℝ)..x, (1 + t ^ 2) := by
      apply intervalIntegral.integral_mono_on hx0 hInt1 hInt2
      intro t ht
      simp only [Set.uIcc_of_le hx0, Set.mem_Icc] at ht
      have ht1 : (0:ℝ) < 1 - t ^ 2 := by nlinarith [ht.2]
      have hu : (0:ℝ) < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr ht1
      have hkey : 1 ≤ (1 + t ^ 2) * Real.sqrt (1 - t ^ 2) := by
        have hp : (0:ℝ) ≤ (1 + t ^ 2) * Real.sqrt (1 - t ^ 2) := by positivity
        have ht2 : t ^ 2 ≤ 1/4 := by nlinarith [ht.2, hx2, sq_nonneg t]
        have ht4 : t ^ 4 ≤ 1/16 := by nlinarith [ht2, sq_nonneg t]
        have hfac : (1 + t ^ 2) ^ 2 * (1 - t ^ 2) = 1 + t ^ 2 * (1 - t ^ 2 - t ^ 4) := by ring
        have hsq : (1:ℝ) ^ 2 ≤ ((1 + t ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht1.le, hfac]
          have h2 : (0:ℝ) ≤ 1 - t ^ 2 - t ^ 4 := by linarith
          have h3 := mul_nonneg (sq_nonneg t) h2
          linarith
        nlinarith [hsq, hp]
      exact (div_le_iff₀ hu).mpr (by linarith)
    have hval : (∫ t in (0:ℝ)..x, (1 + t ^ 2)) = x + x ^ 3 / 3 := by
      have hderiv : ∀ y ∈ Set.uIcc (0:ℝ) x,
          HasDerivAt (fun y : ℝ => y + y ^ 3 / 3) (1 + y ^ 2) y := by
        intro y hy
        have h1 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
          have := hasDerivAt_pow 3 y
          have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) ((3 : ℕ) * y ^ 2 / 3) y := this.div_const 3
          convert h3 using 1
          ring
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt2]
      norm_num
    rw [← hfund, ← hval]
    exact hmono
private theorem sqrt_sa_le_k7q2 : Real.sqrt (1 - ((25:ℝ)/132)^2) ≤ 0.98191 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num
private theorem sqrt_sb_le_k7q2 : Real.sqrt (1 - ((125:ℝ)/132)^2) ≤ 0.32133 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num
private theorem len2_le_k7q2 : Real.arccos ((-(25:ℝ))/132) - π/2 ≤ 0.19167 := by
  have h1 : Real.arccos ((-(25:ℝ))/132) = π/2 + Real.arcsin ((25:ℝ)/132) := by
    rw [show ((-(25:ℝ))/132) = -((25:ℝ)/132) by ring, Real.arccos_neg,
      Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  rw [h1]
  have h2 := (arcsin_sandwich_k7q2 (x := (25:ℝ)/132) (by norm_num) (by norm_num)).2
  have h3 : (25:ℝ)/132 + ((25:ℝ)/132)^3/3 ≤ 0.19167 := by norm_num
  linarith
private theorem len4_ge_k7q2 : (0.3268:ℝ) ≤ π - Real.arccos ((-(125:ℝ))/132) := by
  have h1 : Real.arccos ((-(125:ℝ))/132) = π - Real.arccos ((125:ℝ)/132) := by
    rw [show ((-(125:ℝ))/132) = -((125:ℝ)/132) by ring, Real.arccos_neg]
  rw [h1]
  have hπ : π - (π - Real.arccos ((125:ℝ)/132)) = Real.arccos ((125:ℝ)/132) := by ring
  rw [hπ]
  have h2 : Real.arccos ((125:ℝ)/132) = Real.arcsin (Real.sqrt (1 - ((125:ℝ)/132)^2)) :=
    Real.arccos_eq_arcsin (by norm_num)
  rw [h2]
  have hsb0 : (0:ℝ) ≤ Real.sqrt (1 - ((125:ℝ)/132)^2) := Real.sqrt_nonneg _
  have hsbl : (0.32132:ℝ) ≤ Real.sqrt (1 - ((125:ℝ)/132)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsb1 : Real.sqrt (1 - ((125:ℝ)/132)^2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsb2 : Real.sqrt (1 - ((125:ℝ)/132)^2) ≤ 1/2 := by
    have h := sqrt_sb_le_k7q2
    linarith
  have h3 := (arcsin_sandwich_k7q2 hsb0 hsb2).1
  have h4 : (0.32132:ℝ) + (0.32132)^3/6 ≤
      Real.sqrt (1 - ((125:ℝ)/132)^2) + (Real.sqrt (1 - ((125:ℝ)/132)^2))^3/6 := by
    have h5 : (0.32132:ℝ)^3/6 ≤ (Real.sqrt (1 - ((125:ℝ)/132)^2))^3/6 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact pow_le_pow_left₀ (by norm_num) hsbl 3
    linarith
  have h6 : (0.3268:ℝ) ≤ 0.32132 + (0.32132)^3/6 := by norm_num
  linarith
private theorem log_4609_k7q2 : Real.log 4.609 ≤ 1.5284 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (4.609:ℝ) ≤ (2.147:ℝ)^2 := by norm_num
  have h2 : (2.147:ℝ)^2 ≤ (Real.exp 0.7642)^2 := by
    apply pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.147)
    calc (2.147:ℝ) ≤ ∑ m ∈ Finset.range 10, (0.7642:ℝ)^m / (m.factorial:ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ Real.exp 0.7642 := Real.sum_le_exp_of_nonneg (by norm_num) 10
  have h3 : (Real.exp 0.7642)^2 = Real.exp 1.5284 := by
    rw [show (1.5284:ℝ) = (2:ℕ)*0.7642 by norm_num, Real.exp_nat_mul]
  calc (4.609:ℝ) ≤ (2.147:ℝ)^2 := h1
    _ ≤ (Real.exp 0.7642)^2 := h2
    _ = Real.exp 1.5284 := h3
private theorem piece2_pt_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T)
    (hz54 : ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ ≤ 4.609)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (π/2) (Real.arccos ((-(25:ℝ))/132))) :
    logEnv T φ ≤ Real.log (Real.log (T + 1.32)) := by
  obtain ⟨h1, h2⟩ := hφ
  have hcos_ge : -(25:ℝ)/132 ≤ Real.cos φ := by
    have hc : Real.cos (Real.arccos ((-(25:ℝ))/132)) ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := φ) (y := Real.arccos ((-(25:ℝ))/132))
        (by linarith [Real.pi_pos]) arccos_neg25_le_pi_k7q2 h2
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hc
  by_cases heq : φ = π/2
  · subst heq
    have hσ : (5:ℝ)/4 ≤ 5/4 + 1.32 * Real.cos (π/2) := by
      rw [Real.cos_pi_div_two]; norm_num
    have hcos0 : Real.cos (π/2) = 0 := Real.cos_pi_div_two
    rw [hlogEnv]
    dsimp only
    rw [if_pos hσ, hcos0]
    have hmax : max ((5:ℝ)/4) (5/4 + 1.32 * 0) = 5/4 := by norm_num
    rw [hmax]
    exact ((Real.log_le_log (by norm_num) (max_le (by norm_num) hz54)).trans log_4609_k7q2).trans
      (loglog_ge_15284_k7q2 hT)
  · have hlt : π/2 < φ := lt_of_le_of_ne h1 (Ne.symm heq)
    have hcos_lt : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [h2, arccos_neg25_le_pi_k7q2])
    have hσ1 : (1:ℝ) ≤ 5/4 + 1.32 * Real.cos φ := by nlinarith
    have hσ2 : ¬ ((5:ℝ)/4 ≤ 5/4 + 1.32 * Real.cos φ) := by
      intro h; linarith
    rw [hlogEnv]
    dsimp only
    rw [if_neg hσ2, if_pos hσ1]
private theorem piece2_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T)
    (hz54 : ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ ≤ 4.609) :
    ∫ φ in (π/2)..(Real.arccos ((-(25:ℝ))/132)), logEnv T φ ≤
      (Real.arccos ((-(25:ℝ))/132) - π/2) * Real.log (Real.log (T + 1.32)) := by
  have hle : π/2 ≤ Real.arccos ((-(25:ℝ))/132) := arccos_neg_25_ge_k7q2
  have hInt1 : IntervalIntegrable (logEnv T) volume (π/2) (Real.arccos ((-(25:ℝ))/132)) := by
    refine ((logEnvelope_integrable_k7q2 logEnv hlogEnv) T).mono_set ?_
    intro x hx
    simp only [Set.uIcc_of_le hle, Set.uIcc_of_le Real.pi_pos.le] at hx ⊢
    exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, arccos_neg25_le_pi_k7q2]⟩
  have hInt2 : IntervalIntegrable (fun _ : ℝ => Real.log (Real.log (T + 1.32)))
      volume (π/2) (Real.arccos ((-(25:ℝ))/132)) := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hle hInt1 hInt2 (fun φ hφ => (piece2_pt_k7q2 logEnv hlogEnv) hT hz54 hφ)
  rw [intervalIntegral.integral_const] at h
  simpa using h
private theorem log_ratio_ge_k7q2 : (-1.2351:ℝ) ≤ Real.log (1.3406 / 4.609) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp : (3.4386:ℝ) ≤ Real.exp 1.2351 := by
    refine (by norm_num : (3.4386:ℝ) ≤ ∑ m ∈ Finset.range 15,
      (1.2351:ℝ)^m / (m.factorial:ℝ)).trans ?_
    exact Real.sum_le_exp_of_nonneg (by norm_num) 15
  rw [Real.exp_neg, inv_eq_one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3.4386) hexp).trans (by norm_num)
private theorem tail_ge_k7q2 {T : ℝ} (hT : 1400 ≤ T) : 217 / (48 * Real.pi * T) ≤ 0.001028 := by
  have hπ : (3.141592:ℝ) < Real.pi := Real.pi_gt_d6
  have hT0 : (0:ℝ) < T := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hπ, hT0]
private theorem envelope_core_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) {T : ℝ} (hT : 1400 ≤ T)
    (hI1 : ∫ φ in (0:ℝ)..(π/2), logEnv T φ ≤ 0.8809)
    (hz54 : ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ ≤ 4.609)
    (hz25 : (1.3406:ℝ) ≤ ‖riemannZeta (Complex.ofReal ((5:ℝ)/2))‖) :
    (∫ φ in (0:ℝ)..π, logEnv T φ) / (2 * Real.pi * Real.log (4 * 1.32 / 3)) +
      1/2 + 217/(48*Real.pi*T) ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 +
        Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
          riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ / (2 * Real.log (4 * 1.32 / 3)) := by
  set a := Real.arccos ((-(25:ℝ))/132) with ha
  set b := Real.arccos ((-(125:ℝ))/132) with hb
  set L2 := Real.log (Real.log (T + 1.32)) with hL2
  set c3 := Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) with hc3
  set L := Real.log ((T + 1.32) / (2 * Real.pi)) with hL
  set sa := Real.sqrt (1 - (25/132)^2) with hsa
  set sb := Real.sqrt (1 - (125/132)^2) with hsb
  have hmid : π/2 ≤ a := arccos_neg_25_ge_k7q2
  have hab : a ≤ b := arccos_neg_le_neg_k7q2
  have hbpi : b ≤ π := arccos_neg125_le_pi_k7q2
  have hI0 : IntervalIntegrable (logEnv T) volume (0:ℝ) π := (logEnvelope_integrable_k7q2 logEnv hlogEnv) T
  have hint : ∀ u v : ℝ, 0 ≤ u → v ≤ π → u ≤ v →
      IntervalIntegrable (logEnv T) volume u v := by
    intro u v hu hv huv
    refine hI0.mono_set ?_
    intro x hx
    simp only [Set.uIcc_of_le huv, Set.uIcc_of_le Real.pi_pos.le] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e1 : (∫ φ in (0:ℝ)..(π/2), logEnv T φ) + ∫ φ in (π/2)..π, logEnv T φ
      = ∫ φ in (0:ℝ)..π, logEnv T φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (π/2) le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      (hint (π/2) π (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_pos]))
  have e2 : (∫ φ in (π/2)..a, logEnv T φ) + ∫ φ in a..π, logEnv T φ
      = ∫ φ in (π/2)..π, logEnv T φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint (π/2) a (by linarith [Real.pi_pos]) (by linarith [hab, hbpi]) hmid)
      (hint a π (by linarith [hmid, Real.pi_pos]) le_rfl (by linarith [hab, hbpi]))
  have e3 : (∫ φ in a..b, logEnv T φ) + ∫ φ in b..π, logEnv T φ
      = ∫ φ in a..π, logEnv T φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint a b (by linarith [hmid, Real.pi_pos]) (by linarith [hbpi]) hab)
      (hint b π (by linarith [hmid, hab, Real.pi_pos]) le_rfl hbpi)
  have p2 : (∫ φ in (π/2)..a, logEnv T φ) ≤ (a - π/2) * L2 := by
    simpa [ha, hL2] using (piece2_k7q2 logEnv hlogEnv) hT hz54
  have p3 : (∫ φ in a..b, logEnv T φ) ≤
      (b - a) * (c3 + L2) + L * (-(b - a) / 8 + 0.66 * (sa - sb)) := by
    have h := (piece3_k7q2 logEnv hlogEnv) hT
    rw [← ha, ← hb, ← hc3, ← hL2, ← hL] at h
    have hsa' : Real.sqrt (1 - (25/132)^2) = sa := hsa.symm
    have hsb' : Real.sqrt (1 - (125/132)^2) = sb := hsb.symm
    rw [hsa', hsb'] at h
    exact h
  have p4 : (∫ φ in b..π, logEnv T φ) ≤
      (π - b) * (c3 + L2) + L * (-(3/4) * (π - b) + 1.32 * sb) := by
    have h := (piece4_k7q2 logEnv hlogEnv) hT
    rw [← hb, ← hc3, ← hL2, ← hL] at h
    have hsb' : Real.sqrt (1 - (125/132)^2) = sb := hsb.symm
    rw [hsb'] at h
    exact h
  have hL2b : L2 ≤ Real.log (Real.log T) + 0.00014 := by
    rw [hL2]; exact loglog_shift_le_k7q2 hT
  have hc3b : c3 ≤ 2.045e-6 := by rw [hc3]; exact c3_le_k7q2 hT
  have hLb : L ≤ Real.log T - 1.836 := by rw [hL]; exact L_le_k7q2 hT
  have hℓ2 : a - π/2 ≤ 0.19167 := by rw [ha]; exact len2_le_k7q2
  have hℓ4 : (0.3268:ℝ) ≤ π - b := by rw [hb]; exact len4_ge_k7q2
  have hsa' : sa ≤ 0.98191 := by rw [hsa]; exact sqrt_sa_le_k7q2
  have hsb' : sb ≤ 0.32133 := by rw [hsb]; exact sqrt_sb_le_k7q2
  have hc3nn : (0:ℝ) ≤ c3 := by rw [hc3]; exact c3_nonneg_k7q2 hT
  have hLnn : (0:ℝ) ≤ L := by rw [hL]; exact Lbranch_nonneg_k7q2 hT
  have hL2nn : (0:ℝ) ≤ L2 := by rw [hL2]; exact loglog_nonneg_k7q2 hT
  have hπ : (3.141592:ℝ) < π := Real.pi_gt_d6
  have hπu : π ≤ 3.141593 := le_of_lt Real.pi_lt_d6
  have hLT : (7.244:ℝ) ≤ Real.log T := log_T_ge_k7q2 hT
  have hLLT : (1.98:ℝ) ≤ Real.log (Real.log T) := log_log_T_ge_k7q2 hT
  have hstep1 : (∫ φ in (0:ℝ)..π, logEnv T φ) ≤ 0.8809 +
      ((a - π/2) * L2 + ((b - a) * (c3 + L2) + L * (-(b - a) / 8 + 0.66 * (sa - sb))) +
        ((π - b) * (c3 + L2) + L * (-(3/4) * (π - b) + 1.32 * sb))) := by
    linarith [e1, e2, e3, hI1, p2, p3, p4]
  have hcoef : -(b - a) / 8 + 0.66 * (sa - sb) + (-(3/4) * (π - b) + 1.32 * sb) ≤ 0.48353 := by
    linarith [hℓ2, hℓ4, hsa', hsb', hπ, hπu, hab, hmid]
  have hLin : L * (-(b - a) / 8 + 0.66 * (sa - sb) + (-(3/4) * (π - b) + 1.32 * sb))
      ≤ 0.48353 * L := by
    calc L * (-(b - a) / 8 + 0.66 * (sa - sb) + (-(3/4) * (π - b) + 1.32 * sb))
        ≤ L * 0.48353 := by
          apply mul_le_mul_of_nonneg_left hcoef hLnn
      _ = 0.48353 * L := by ring
  have hfrac : (π - a) * c3 ≤ 1.570797 * 2.045e-6 := by
    have h1 : π - a ≤ 1.570797 := by linarith [hmid, hπu]
    have h2 : (0:ℝ) ≤ π - a := by linarith [hmid, Real.pi_pos]
    calc (π - a) * c3 ≤ 1.570797 * c3 := by
          apply mul_le_mul_of_nonneg_right h1 hc3nn
      _ ≤ 1.570797 * 2.045e-6 := by
          apply mul_le_mul_of_nonneg_left hc3b (by norm_num)
  have hB : (∫ φ in (0:ℝ)..π, logEnv T φ) ≤
      0.8809 + 1.570797 * Real.log (Real.log T) + 0.0002232 + 0.48353 * (Real.log T - 1.836) := by
    have hkey : ((a - π/2) * L2 + ((b - a) * (c3 + L2) + L * (-(b - a) / 8 + 0.66 * (sa - sb))) +
        ((π - b) * (c3 + L2) + L * (-(3/4) * (π - b) + 1.32 * sb)))
        = (π/2) * L2 + (π - a) * c3 +
          L * (-(b - a) / 8 + 0.66 * (sa - sb) + (-(3/4) * (π - b) + 1.32 * sb)) := by ring
    rw [hkey] at hstep1
    have h1 : (π/2) * L2 ≤ 1.570797 * (Real.log (Real.log T) + 0.00014) := by
      calc (π/2) * L2 ≤ 1.570797 * L2 := by
            apply mul_le_mul_of_nonneg_right (by linarith [hπu]) hL2nn
        _ ≤ 1.570797 * (Real.log (Real.log T) + 0.00014) := by
            apply mul_le_mul_of_nonneg_left hL2b (by norm_num)
    linarith [hstep1, h1, hLin, hfrac]
  have hBnn : (0:ℝ) ≤ 0.8809 + 1.570797 * Real.log (Real.log T) + 0.0002232 +
      0.48353 * (Real.log T - 1.836) := by linarith [hLT, hLLT]
  have hden : (0:ℝ) < 2 * Real.pi * Real.log (4 * 1.32 / 3) := by
    have h1 := Real.pi_pos
    have h2 : (0:ℝ) < Real.log (4 * 1.32 / 3) := Real.log_pos (by norm_num)
    positivity
  have hinv_le : (2 * Real.pi * Real.log (4 * 1.32 / 3))⁻¹ ≤ 0.28154 := by
    rw [inv_eq_one_div]
    exact s_hi_k7q2
  have hBC : (0.8809 + 1.570797 * Real.log (Real.log T) + 0.0002232 +
      0.48353 * (Real.log T - 1.836)) * 0.28154 ≤
      0.248009 + 0.442243 * Real.log (Real.log T) + 0.0000629 +
        0.136134 * Real.log T - 0.249943 := by
    have hLLT0 : (0:ℝ) ≤ Real.log (Real.log T) := by linarith
    have hLT0 : (0:ℝ) ≤ Real.log T - 1.836 := by linarith
    have hexp : (0.8809 + 1.570797 * Real.log (Real.log T) + 0.0002232 +
        0.48353 * (Real.log T - 1.836)) * 0.28154 =
        0.28154 * 0.8809 + (0.28154 * 1.570797) * Real.log (Real.log T) +
          0.28154 * 0.0002232 + (0.28154 * 0.48353) * (Real.log T - 1.836) := by ring
    have step1 : ((0.28154:ℝ) * 1.570797) * Real.log (Real.log T) ≤ 0.442243 * Real.log (Real.log T) :=
      mul_le_mul_of_nonneg_right (by norm_num : (0.28154:ℝ) * 1.570797 ≤ 0.442243) hLLT0
    have step2 : ((0.28154:ℝ) * 0.48353) * (Real.log T - 1.836) ≤ 0.136134 * (Real.log T - 1.836) :=
      mul_le_mul_of_nonneg_right (by norm_num : (0.28154:ℝ) * 0.48353 ≤ 0.136134) hLT0
    have c1 : (0.28154:ℝ) * 0.8809 ≤ 0.248009 := by norm_num
    have c3 : (0.28154:ℝ) * 0.0002232 ≤ 0.0000629 := by norm_num
    have c5 : (0.136134:ℝ) * 1.836 ≤ 0.249943 := by norm_num
    rw [hexp]
    linarith [step1, step2, c1, c3, c5]
  have hdiv : (∫ φ in (0:ℝ)..π, logEnv T φ) / (2 * Real.pi * Real.log (4 * 1.32 / 3))
      ≤ 0.248009 + 0.442243 * Real.log (Real.log T) + 0.0000629 +
        0.136134 * Real.log T - 0.249943 := by
    rw [div_eq_mul_inv]
    exact ((mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hden.le)).trans
      (mul_le_mul_of_nonneg_left hinv_le hBnn)).trans hBC
  have htail : 217 / (48 * Real.pi * T) ≤ 0.001028 := tail_ge_k7q2 hT
  have hzl : (-1.09244:ℝ) ≤ Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
      riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ / (2 * Real.log (4 * 1.32 / 3)) := by
    have hz54pos : (0:ℝ) < ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
    have hlt1 : (1.3406:ℝ) / 4.609 ≤ ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
        riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ := by
      rw [norm_div]
      have h1 : (1.3406:ℝ) / ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ ≤
          ‖riemannZeta (Complex.ofReal ((5:ℝ)/2))‖ /
            ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ :=
        div_le_div_of_nonneg_right hz25 hz54pos.le
      have h2 : (1.3406:ℝ) / 4.609 ≤ 1.3406 / ‖riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ :=
        div_le_div_of_nonneg_left (by norm_num) hz54pos hz54
      linarith
    have hlog : (-1.2351:ℝ) ≤ Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
        riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ := by
      refine log_ratio_ge_k7q2.trans (Real.log_le_log (by norm_num) hlt1)
    have h2q : (1.13062:ℝ) ≤ 2 * Real.log (4 * 1.32 / 3) := by
      have := q_lo'_k7q2
      linarith
    have h2qp : (0:ℝ) < 2 * Real.log (4 * 1.32 / 3) := by linarith
    have hmono : (-1.2351:ℝ) / (2 * Real.log (4 * 1.32 / 3)) ≤
        Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
          riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ / (2 * Real.log (4 * 1.32 / 3)) :=
      div_le_div_of_nonneg_right hlog h2qp.le
    have hQ : (1.2351:ℝ) / (2 * Real.log (4 * 1.32 / 3)) ≤ 1.2351 / 1.13062 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 1.13062) h2q
    have hA : (1.2351:ℝ) / (2 * Real.log (4 * 1.32 / 3)) ≤ 1.09244 :=
      hQ.trans (by norm_num)
    have hmono2 : -(1.2351 / (2 * Real.log (4 * 1.32 / 3))) ≤
        Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
          riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ / (2 * Real.log (4 * 1.32 / 3)) := by
      have he : (-1.2351:ℝ) / (2 * Real.log (4 * 1.32 / 3)) =
          -(1.2351 / (2 * Real.log (4 * 1.32 / 3))) := by ring
      rwa [he] at hmono
    linarith only [hmono2, hA]
  have key1 : (∫ φ in (0:ℝ)..π, logEnv T φ) / (2 * Real.pi * Real.log (4 * 1.32 / 3)) +
      1/2 + 217/(48*Real.pi*T) ≤
      0.248009 + 0.442243 * Real.log (Real.log T) + 0.0000629 + 0.136134 * Real.log T -
        0.249943 + 1/2 + 0.001028 := by
    linarith only [hdiv, htail]
  have key2 : (0.248009 + 0.442243 * Real.log (Real.log T) + 0.0000629 +
      0.136134 * Real.log T - 0.249943 + 1/2 + 0.001028 : ℝ) ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 +
        Real.log ‖riemannZeta (Complex.ofReal ((5:ℝ)/2)) /
          riemannZeta (Complex.ofReal ((5:ℝ)/4))‖ / (2 * Real.log (4 * 1.32 / 3)) := by
    linarith only [hzl, hLT, hLLT]
  linarith only [key1, key2]
private theorem envelope_budget_k7q2 (logEnv : ℝ → ℝ → ℝ) (hlogEnv : ∀ (T φ : ℝ), logEnv T φ = (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) (T : ℝ) (hT : 1400 ≤ T) :
    (∫ φ in (0 : ℝ)..π, logEnv T φ) /
        (2 * π * Real.log (4 * 1.32 / 3)) + 1 / 2 + 217 / (48 * π * T) ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 +
        Real.log ‖riemannZeta (5 / 2) / riemannZeta (5 / 4)‖ /
          (2 * Real.log (4 * 1.32 / 3)) := by
  have h2 : Complex.ofReal ((5 : ℝ) / 2) = (5 : ℂ) / 2 := by push_cast; ring
  have h4 : Complex.ofReal ((5 : ℝ) / 4) = (5 : ℂ) / 4 := by push_cast; ring
  have h := (envelope_core_k7q2 logEnv hlogEnv) hT ((integral_branch1_k7q2 logEnv hlogEnv) T) (zeta_54_le_k7q2 logEnv hlogEnv) zeta_52_ge_k7q2
  rw [h2, h4] at h
  exact h
theorem envC_bundle_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ =
      (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    (∀ (a b : ℂ) (N : ℕ) (E : ℝ), 0 ≤ E → ‖a‖ ≤ Real.exp E → ‖b‖ ≤ Real.exp E →
        Real.log ‖(a ^ N + b ^ N) / 2‖ ≤ (N : ℝ) * E) ∧
    (∀ (σ T : ℝ), 1 < σ →
        ‖riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (σ : ℂ)‖ ≤
          ‖riemannZeta ((σ : ℂ) + T * I)‖) ∧
    (∀ (T φ : ℝ), 1400 ≤ T → 0 ≤ logEnv T φ) ∧
    (∀ T : ℝ, IntervalIntegrable (logEnv T) volume 0 π) ∧
    (∀ T : ℝ, 1400 ≤ T →
        (∫ φ in (0 : ℝ)..π, logEnv T φ) /
            (2 * π * Real.log (4 * 1.32 / 3)) + 1 / 2 + 217 / (48 * π * T) ≤
          0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 +
            Real.log ‖riemannZeta (5 / 2) / riemannZeta (5 / 4)‖ /
              (2 * Real.log (4 * 1.32 / 3))) := by
  exact ⟨log_average_pow_le_k7q2 logEnv hlogEnv, center_euler_lower_k7q2 logEnv hlogEnv,
    logEnvelope_nonneg_k7q2 logEnv hlogEnv, logEnvelope_integrable_k7q2 logEnv hlogEnv,
    envelope_budget_k7q2 logEnv hlogEnv⟩
end LeanLab.RamareSaouter2003.HelpersEnvC_k7q2
