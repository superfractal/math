/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RmProofs.ReturnMap

/-!
# Approximation Transform (AT) Coupling to RFF's MPA (Block D, commit `1dd95c7`)

Formalizes the RFF-MPA ↔ AT reduction implemented in `pc/src/rff2/mrthy/ATInfo.hpp` (adapted from
FractalShark / Imagina, GPL-3.0):
- **Theorem D1** (`at_full_period_map_from_mpa`):
  Exact absorption of the `r = 0` prepare step (`Δz₁ = z₀^2 + Δc`), `(p - 2)`-step MPA
  linearization (`a₀, b₀`), and final `r = p - 1` step (`2 z_{p-1} Δz_{p-1} + Δc`) into the
  full-period quadratic return map `z_{k+1} = A z_k^2 + B Δc + q` with `A = 2 z_{p-1} a₀` and
  `B = A + 2 z_{p-1} b₀ + 1`.
- **Theorem D2** (`at_conjugacy_step`, `at_conjugacy_iter`, `at_invZCoeff_complex`):
  Exact conjugacy via `w = A z` (`z = A⁻¹ w`) between the full-period quadratic return map and
  standard native Mandelbrot iteration `w_{k+1} = w_k^2 + c_w` (`c_w = A B Δc + A q`).
- **Theorem D3** (`at_radius_absorption_sound`, `at_escape_radius_equiv`):
  Soundness of the absorbed validity threshold `laThreshold = r₁ - dcMax` (`ATInfo.hpp`
  lines 153–167) and exact equivalence of the transformed escape radius
  `‖z‖² ≤ laThreshold ↔ ‖w‖² ≤ ‖A‖² * laThreshold` (`ATInfo.hpp` line 192).
-/

namespace RmProofs

section ATConjugacy

variable {R : Type*} [CommRing R]

/-- Full-period quadratic return map `z ↦ A * z^2 + B * dc + q` built from RFF's MPA table. -/
def atQuadStep (A B q dc z : R) : R :=
  A * z ^ 2 + B * dc + q

/-- **Theorem D1 (Absorption of `r = 0` and `r = p - 1` steps into the AT quadratic map)**:
Matches `ATInfo.hpp` lines 169–172: given `(p - 2)`-step MPA coefficients `(a₀, b₀)` and
`z₂ = 2 * z_{p-1}`, setting `A = a₀ * z₂`, `b₁ = b₀ * z₂ + 1`, and `B = A + b₁` collapses
1. `Δz₁ = z₀^2 + dc` (`r = 0`),
2. `Δz_{p-1} = a₀ * Δz₁ + b₀ * dc` (`r = 1 .. p - 2`),
3. `Δz_p = z₂ * Δz_{p-1} + dc` (`r = p - 1`),
4. `z_next = Δz_p + q` (rebase with `q = Z_p`)
identically into `atQuadStep A B q dc z₀`. -/
theorem at_full_period_map_from_mpa (a₀ b₀ z₂ q dc z₀ : R) :
    let dz₁ := z₀ ^ 2 + dc
    let dzPrev := a₀ * dz₁ + b₀ * dc
    let dzP := z₂ * dzPrev + dc
    let A := a₀ * z₂
    let b₁ := b₀ * z₂ + 1
    let B := A + b₁
    dzP + q = atQuadStep A B q dc z₀ := by
  simp only [atQuadStep]
  ring

/-- **Theorem D2a (Single-step AT conjugacy)**:
Under `w = A * z`, `atQuadStep A B q dc z` transforms into standard Mandelbrot iteration
`w ↦ w^2 + c_w` with `c_w = A * B * dc + A * q` (`ATInfo.hpp` lines 179, 186, 277). -/
theorem at_conjugacy_step (A B q dc z : R) :
    A * atQuadStep A B q dc z = mbStep (A * B * dc + A * q) (A * z) := by
  simp only [atQuadStep, mbStep]
  ring

/-- **Theorem D2b (Iterated `k`-step AT conjugacy)**:
Starting from `z = 0` (`w = 0`), `k` iterations of `atQuadStep A B q dc` satisfy
`A * (atQuadStep A B q dc)^[k] 0 = mbOrbit (A * B * dc + A * q) 0 k`. -/
theorem at_conjugacy_iter (A B q dc : R) (k : ℕ) :
    A * (atQuadStep A B q dc)^[k] 0 = mbOrbit (A * B * dc + A * q) 0 k := by
  induction k with
  | zero => simp [mbOrbit]
  | succ k ih =>
    rw [Function.iterate_succ_apply', at_conjugacy_step, ih, mbOrbit_succ]
    rfl

end ATConjugacy

section ATConjugacyField

variable {K : Type*} [Field K]

/-- **Theorem D2c (Inverse AT recovery `dz = invZCoeff * w`)**:
Matches `ATInfo::initializePixel` (`ATInfo.hpp` line 316): multiplying the final native
Mandelbrot iterate `w_k = mbOrbit (A * B * dc + A * q) 0 k` by `A⁻¹` recovers the exact
full-period quadratic iterate `(atQuadStep A B q dc)^[k] 0`. -/
theorem at_recover_iter (A B q dc : K) (hA : A ≠ 0) (k : ℕ) :
    A⁻¹ * mbOrbit (A * B * dc + A * q) 0 k = (atQuadStep A B q dc)^[k] 0 := by
  rw [← at_conjugacy_iter A B q dc k, inv_mul_cancel_left₀ hA]

/-- **Theorem D2d (Complex `invZCoeff` formula)**:
Matches `ATInfo.hpp` line 185 (`{A.re, -A.im} / aNormSqr`): over `ℂ`,
`conj(A) / ‖A‖² = A⁻¹`. -/
theorem at_invZCoeff_complex (A : ℂ) :
    starRingEnd ℂ A / (Complex.normSq A : ℂ) = A⁻¹ := by
  rw [Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv]

end ATConjugacyField

section ATRadiusBounds

variable {K : Type*} [NormedField K]

/-- **Theorem D3a (AT validity radius absorption soundness)**:
Matches `ATInfo.hpp` lines 153–167:
- `stepRad = (ε * ‖z₂‖ - ‖b₀‖ * dcMax) / ‖a₀‖`
- `r₁ = min r₀ stepRad`
- `laThreshold = r₁ - dcMax`
Whenever `0 < laThreshold`, `‖z₀‖² ≤ laThreshold`, and `‖dc‖ ≤ dcMax`:
1. `‖z₀^2 + dc‖ ≤ r₀` (valid input for the `(p - 2)`-step MPA table), and
2. `‖a₀ * (z₀^2 + dc) + b₀ * dc‖ ≤ ε * ‖z₂‖` (the absorbed final step `r = p - 1` stays within
   MPA linearity tolerance `ε * ‖2 * z_{p-1}‖`). -/
theorem at_radius_absorption_sound (a₀ b₀ z₂ z₀ dc : K) {r₀ ε dcMax : ℝ}
    (ha₀ : 0 < ‖a₀‖)
    (hdc : ‖dc‖ ≤ dcMax)
    (hz : ‖z₀‖ ^ 2 ≤ min r₀ ((ε * ‖z₂‖ - ‖b₀‖ * dcMax) / ‖a₀‖) - dcMax) :
    ‖z₀ ^ 2 + dc‖ ≤ r₀ ∧ ‖a₀ * (z₀ ^ 2 + dc) + b₀ * dc‖ ≤ ε * ‖z₂‖ := by
  set stepRad := (ε * ‖z₂‖ - ‖b₀‖ * dcMax) / ‖a₀‖
  set r₁ := min r₀ stepRad
  have hdz1_le_r1 : ‖z₀ ^ 2 + dc‖ ≤ r₁ := by
    calc ‖z₀ ^ 2 + dc‖
        ≤ ‖z₀ ^ 2‖ + ‖dc‖ := norm_add_le _ _
      _ = ‖z₀‖ ^ 2 + ‖dc‖ := by rw [norm_pow]
      _ ≤ (r₁ - dcMax) + dcMax := add_le_add hz hdc
      _ = r₁ := by ring
  have h1 : ‖z₀ ^ 2 + dc‖ ≤ r₀ := le_trans hdz1_le_r1 (min_le_left _ _)
  have h2_rad : ‖z₀ ^ 2 + dc‖ ≤ stepRad := le_trans hdz1_le_r1 (min_le_right _ _)
  have hmul : ‖a₀‖ * ‖z₀ ^ 2 + dc‖ ≤ ε * ‖z₂‖ - ‖b₀‖ * dcMax := by
    have h := (le_div_iff₀ ha₀).mp h2_rad
    linarith
  have hb : ‖b₀‖ * ‖dc‖ ≤ ‖b₀‖ * dcMax :=
    mul_le_mul_of_nonneg_left hdc (norm_nonneg b₀)
  refine ⟨h1, ?_⟩
  calc ‖a₀ * (z₀ ^ 2 + dc) + b₀ * dc‖
      ≤ ‖a₀ * (z₀ ^ 2 + dc)‖ + ‖b₀ * dc‖ := norm_add_le _ _
    _ = ‖a₀‖ * ‖z₀ ^ 2 + dc‖ + ‖b₀‖ * ‖dc‖ := by rw [norm_mul, norm_mul]
    _ ≤ (ε * ‖z₂‖ - ‖b₀‖ * dcMax) + ‖b₀‖ * dcMax := add_le_add hmul hb
    _ = ε * ‖z₂‖ := by ring

/-- **Theorem D3b (Exact escape-radius equivalence in AT coordinates)**:
Matches `ATInfo.hpp` lines 192 & 305 (`rawSqrEsc = ‖A‖² * laThreshold`):
for `A ≠ 0` and `w = A * z`, `‖z‖² ≤ laThreshold ↔ ‖w‖² ≤ ‖A‖² * laThreshold`. -/
theorem at_escape_radius_equiv (A z : K) {laThreshold : ℝ} (hA : A ≠ 0) :
    ‖z‖ ^ 2 ≤ laThreshold ↔ ‖A * z‖ ^ 2 ≤ ‖A‖ ^ 2 * laThreshold := by
  have hA2 : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  rw [norm_mul, mul_pow]
  exact (mul_le_mul_iff_right₀ hA2).symm

end ATRadiusBounds

end RmProofs
