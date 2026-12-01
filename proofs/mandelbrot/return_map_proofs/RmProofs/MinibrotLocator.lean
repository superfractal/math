/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RmProofs.ReturnMap

/-!
# Return-Map Minibrot Locator Correctness (Block C, commit `5c55229`)

Formalizes the mathematical core of `MB2Locator::locateWithReturnMap`
(`pc/src/rff2/mb/MB2Locator.cpp`):
- **Theorem C1** (`hasDerivAt_mbOrbit_param`):
  Over any nontrivially normed field `K` (such as `ℂ` or `ℝ`), the FPG sequence `orbitB c 0 0 p`
  equals the exact analytic parameter derivative `d/dc (f_c^[p](0))`.
- **Theorem C2** (`locator_returnMap_eval_agrees`):
  Jumping from `(z_n, B_n)` across period `p ≥ 1` via Return-Map evaluation `G_p(z_n^2)` and
  `G'_p(z_n^2) * (2 z_n B_n + 1) + B_rem(z_n^2)` yields exact `(f_c^[n+p](0), d/dc f_c^[n+p](0))`.
- **Theorem C3** (`newton_step_scale_invariance`, `newton_step_linear_exact`):
  Scale invariance of `scaledDivByDD` and exact single-step convergence in the linear basin.
- **Theorem C4** (`secant_step_scale_invariance`, `secant_step_linear_exact`):
  Scale invariance of `scaledSecantQuotient` and exact agreement with the Newton step and root
  correction in the linear basin.
-/

namespace RmProofs

open Polynomial

section ParamDerivative

/-- **Theorem C1 (Exact analytic parameter derivative of critical orbit)**:
For every period `p : ℕ` over any nontrivially normed field `K` (including `ℂ`),
`d/dc (mbOrbit c 0 p) = orbitB c 0 0 p`. -/
theorem hasDerivAt_mbOrbit_param {K : Type*} [NontriviallyNormedField K] (c : K) (p : ℕ) :
    HasDerivAt (fun x : K ↦ mbOrbit x 0 p) (orbitB c 0 0 p) c := by
  induction p with
  | zero =>
    exact hasDerivAt_const c (0 : K)
  | succ p ih =>
    have hfun : (fun x : K ↦ mbOrbit x 0 (p + 1)) = fun x : K ↦ (mbOrbit x 0 p) ^ 2 + x := by
      funext x
      exact mbOrbit_succ x 0 p
    rw [hfun]
    have hsq : HasDerivAt (fun x : K ↦ (mbOrbit x 0 p) ^ 2)
        (2 * mbOrbit c 0 p * orbitB c 0 0 p) c := by
      have h := ih.pow 2
      rw [Nat.cast_ofNat, pow_one] at h
      exact h
    have hadd := hsq.add (hasDerivAt_id c)
    exact hadd

/-- **Theorem C2 (Return-Map locator jump preserves exact `(z, dz/dc)` state)**:
Matches `tryLocatorJump` in `MB2Locator.cpp`: advancing from `(z_n, B_n)` by period `p ≥ 1`
using `G_p(z_n^2)`, `G'_p(z_n^2)`, and `B_rem(z_n^2)` produces the exact critical orbit point
and parameter derivative at `n + p`. -/
theorem locator_returnMap_eval_agrees {R : Type*} [CommRing R] (c : R) (n : ℕ) {p : ℕ}
    (hp : 1 ≤ p) :
    let zₙ := mbOrbit c 0 n
    let Bₙ := orbitB c 0 0 n
    (rmPoly c p).eval (zₙ ^ 2) = mbOrbit c 0 (n + p) ∧
    (derivative (rmPoly c p)).eval (zₙ ^ 2) * (2 * zₙ * Bₙ + 1) +
      (bRemPoly c p).eval (zₙ ^ 2) = orbitB c 0 0 (n + p) := by
  intro zₙ Bₙ
  constructor
  · rw [eval_rmPoly_sq c zₙ hp, ← mbOrbit_add]
  · rw [← orbitB_returnMap_decomp c zₙ Bₙ hp, ← orbitB_add]

end ParamDerivative

section NewtonAndSecant

variable {K : Type*} [Field K]

/-- **Theorem C3a (Scale invariance of `scaledDivByDD`)**:
Rescaling both numerator `z` and denominator `B` by any nonzero `s` leaves the Newton step
`-(z / B)` invariant (`MB2Locator.cpp` lines 631–680). -/
theorem newton_step_scale_invariance (z B s : K) (hs : s ≠ 0) :
    -((s * z) / (s * B)) = -(z / B) := by
  rw [mul_div_mul_left _ _ hs]

/-- **Theorem C3b (Exact Newton convergence in the linear basin)**:
If `z(c) = B * (c - cRoot)` with `B ≠ 0`, one Newton step `c - z(c) / B` recovers `cRoot`. -/
theorem newton_step_linear_exact (c cRoot B : K) (hB : B ≠ 0) :
    c + -(B * (c - cRoot) / B) = cRoot := by
  field_simp [hB]
  ring

/-- **Theorem C4a (Scale invariance of `scaledSecantQuotient`)**:
Rescaling `(curZ, dzStep)` by `sZ ≠ 0` and `dcStep` by `sC ≠ 0` leaves the secant quotient
`curZ * dcStep / dzStep` invariant (`MB2Locator.cpp` lines 682–730). -/
theorem secant_step_scale_invariance (curZ dcStep dzStep sZ sC : K)
    (hsZ : sZ ≠ 0) (hsC : sC ≠ 0) :
    -((sZ * curZ) * (sC * dcStep) / ((sZ * dzStep) * sC)) = -(curZ * dcStep / dzStep) := by
  by_cases hdz : dzStep = 0
  · simp [hdz]
  · field_simp [hsZ, hsC, hdz]

/-- **Theorem C4b (Linear-basin agreement of Secant and Newton steps)**:
If `z(c) = B * (c - cRoot)` with `B ≠ 0` and `c₁ ≠ c₀`, then the secant step equals both the
Newton step `-z(c₁) / B` and the exact root correction `cRoot - c₁`. -/
theorem secant_step_linear_exact (c₀ c₁ cRoot B : K) (hB : B ≠ 0) (hne : c₁ - c₀ ≠ 0) :
    let z₀ := B * (c₀ - cRoot)
    let z₁ := B * (c₁ - cRoot)
    (-(z₁ * (c₁ - c₀) / (z₁ - z₀)) = -(z₁ / B)) ∧
    c₁ + -(z₁ * (c₁ - c₀) / (z₁ - z₀)) = cRoot := by
  intro z₀ z₁
  have hdz : z₁ - z₀ = B * (c₁ - c₀) := by simp only [z₀, z₁]; ring
  constructor
  · rw [hdz]
    field_simp [hB, hne]
  · rw [hdz]
    field_simp [hB, hne]
    simp only [z₁]
    field_simp [hB]
    ring

end NewtonAndSecant

end RmProofs
