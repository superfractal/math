/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import RmProofs.Trunc
import RmProofs.ReturnMap
import RmProofs.ParallelJetAndPromotion
import RmProofs.InteriorReconstruction
import RmProofs.SeriesCompose
import RmProofs.MPACompression
import RmProofs.SafetyGuards
import RmProofs.MinibrotLocator
import RmProofs.ApproximationTransform

/-!
# Concrete Non-Vacuity Sanity Checks

Instantiates the core Return-Map Series Skip theorems on concrete rational examples (`c = -1/2`,
`p = 3`, `m = 2`, `z = 1/10`) to confirm that all hypotheses are satisfiable and that every
formalized identity matches concrete arithmetic.
-/

namespace RmProofs.Audit

open Polynomial

/-- Concrete check of Theorem 1a: `G_3(z^2) = f_c^[3](z)` at `c = -1/2, z = 1/10` over `ℚ`. -/
example : (rmPoly (-1 / 2 : ℚ) 3).eval ((1 / 10 : ℚ) ^ 2) = mbOrbit (-1 / 2 : ℚ) (1 / 10 : ℚ) 3 :=
  eval_rmPoly_sq (-1 / 2 : ℚ) (1 / 10 : ℚ) (by decide)

/-- Concrete check of Theorem 1c: FPG decomposition at `p = 3`, `c = -1/2`, `z = 1/10`, `B = 7`. -/
example :
    orbitB (-1 / 2 : ℚ) (1 / 10 : ℚ) 7 3 =
      (derivative (rmPoly (-1 / 2 : ℚ) 3)).eval ((1 / 10 : ℚ) ^ 2) *
        (2 * (1 / 10 : ℚ) * 7 + 1) +
      (bRemPoly (-1 / 2 : ℚ) 3).eval ((1 / 10 : ℚ) ^ 2) :=
  orbitB_returnMap_decomp (-1 / 2 : ℚ) (1 / 10 : ℚ) 7 (by decide)

/-- Concrete check of Theorem 4b: exact MPA jump formula at `p = 3`, `c = -1/2`, `z = 1/10`. -/
example :
    mpaA (-1 / 2 : ℚ) (1 / 10 : ℚ) 3 =
      (derivative (rmPoly (-1 / 2 : ℚ) 3)).eval ((1 / 10 : ℚ) ^ 2) /
        (2 * mbOrbit (-1 / 2 : ℚ) (1 / 10 : ℚ) 2) := by
  apply mpaA_eq_div (-1 / 2 : ℚ) (1 / 10 : ℚ) (by decide)
  norm_num [mbOrbit, mbStep]

/-- Concrete check of Theorem 2a: 2-chunk jet composition with rescaling `s₁ = 1/4, invS₁ = 4`. -/
example :
    (chunkPoly (-1 / 2 : ℚ) (mbOrbit (-1 / 2 : ℚ) (-1 / 2 : ℚ) 2) (1 / 4 : ℚ) 3).comp
        (C (4 : ℚ) * chunkDelta (-1 / 2 : ℚ) (-1 / 2 : ℚ) (1 / 2 : ℚ) 2) =
      chunkPoly (-1 / 2 : ℚ) (-1 / 2 : ℚ) (1 / 2 : ℚ) 5 :=
  chunkPoly_comp_add (-1 / 2 : ℚ) (-1 / 2 : ℚ) (1 / 2 : ℚ) (by norm_num) 2 3

/-- Concrete check of Theorem 3a: hierarchical promotion `G_3 → G_6` (`p = 3, m = 1`). -/
example :
    rmPoly (-1 / 2 : ℚ) 6 = (rmPoly (-1 / 2 : ℚ) 3).comp ((rmPoly (-1 / 2 : ℚ) 3) ^ 2) := by
  simpa using rmPoly_mul_succ (-1 / 2 : ℚ) (p := 3) (m := 1) (by decide) (by decide)

/-- Concrete check of Theorem 5c: divided-difference `diffRatio` loop on a cubic polynomial. -/
example :
    let P : ℚ[X] := C 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3
    (1 / 5 : ℚ) * (diffRatioState P (1 / 2 : ℚ) (1 / 2 + 1 / 5 : ℚ) 2).2.2 =
      P.eval (1 / 2 + 1 / 5 : ℚ) - P.eval (1 / 2 : ℚ) := by
  intro P
  apply eval_sub_eval_eq_mul_diffRatio P (d := 3) (by decide)
  · refine Polynomial.natDegree_le_of_degree_le ?_
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro n hn
    have hgt : 3 < n := WithBot.coe_lt_coe.mp hn
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp [P, coeff_one, coeff_X, h0, h1, h2, h3]

/-- Concrete check of Theorem 6d: Brent-Kung composition with `gZeroConst = true`, `s = 2`,
`numBlocks = 3`, `degOut = 4`. -/
example (F : ℚ[X]) :
    let G : ℚ[X] := X + C 2 * X ^ 2
    trunc 4 (bkGiantStep F G 4 2 true 3 0) = trunc 4 (F.comp G) := by
  intro G
  apply bkComposeMod_eq F G 4 2 3 true
  · intro _; simp [G]
  · simp

/-! ### Blocks A–D Non-Vacuity Checks -/

private def sampleSRPCUnits : List SRPCUnit :=
  [⟨5, 7, 5⟩, ⟨12, 16, 9⟩]

private theorem sampleSRPCUnits_valid : ValidSRPCUnits sampleSRPCUnits where
  bounds i hi := by
    simp only [sampleSRPCUnits, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simp [sampleSRPCUnits]
    | 1 => simp [sampleSRPCUnits]
    | _ + 2 => omega
  prefix_ref i hi := by
    simp only [sampleSRPCUnits, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simp [sampleSRPCUnits, SRPCUnit.range]
    | 1 => simp [sampleSRPCUnits, SRPCUnit.range]
    | _ + 2 => omega
  disjoint i j hi hj hij := by
    simp only [sampleSRPCUnits, List.length_cons, List.length_nil] at hi hj
    match i, j with
    | 0, 1 => simp [sampleSRPCUnits]
    | 0, 0 => omega
    | 1, 0 => omega
    | 1, 1 => omega
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  recover_inv i hi := by
    simp only [sampleSRPCUnits, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simp [sampleSRPCUnits, prefixRemoved, SRPCUnit.range]
    | 1 => simp [sampleSRPCUnits, prefixRemoved, SRPCUnit.range]
    | _ + 2 => omega

/-- Concrete check of Block A (Theorem A1): `pullFast = pullLinear` on a 2-unit SRPC table. -/
example : pullFast sampleSRPCUnits 20 = pullLinear sampleSRPCUnits 20 :=
  pullFast_eq_pullLinear sampleSRPCUnits_valid 20

/-- Concrete check of Block A (Theorem A3b): `paMerge_radius_sound` on concrete reals. -/
example : ‖(1 / 2 : ℝ)‖ ≤ 1 ∧ ‖(2 : ℝ) * (1 / 2 : ℝ) + (1 : ℝ) * (1 / 2 : ℝ)‖ ≤ 4 :=
  paMerge_radius_sound (2 : ℝ) 1 (1 / 2 : ℝ) (1 / 2 : ℝ) (r₁ := 1) (r₂ := 4) (dcMax := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete check of Block B (Theorem B1): `innerFpgBound_prevents_termination` on reals. -/
example : ‖(2 : ℝ) * 2 * 1 + 1‖ * (1 / 100 : ℝ) ≤ ‖(2 : ℝ)‖ ^ 2 :=
  innerFpgBound_prevents_termination (2 : ℝ) 2 1 1 1 1
    (maxAOverR := 1) (maxBremOverR := 1) (maxInvR2 := 1 / 4) (dcMax := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete check of Block B (Theorem B3c): `jump_crossing_bounds` on concrete reals. -/
example :
    ‖(4 : ℝ)‖ / ‖(2 : ℝ)‖ ≤ 2 * ‖(2 : ℝ)‖ * (‖(3 : ℝ)‖ / ‖(2 : ℝ)‖) ∧
    ‖(9 : ℝ) - 4‖ / ‖(2 : ℝ)‖ ≤
      2 * (‖(5 : ℝ) - 2‖ * (‖(3 : ℝ)‖ / ‖(2 : ℝ)‖) + ‖(1 : ℝ)‖ / ‖(2 : ℝ)‖) ∧
    1 / ‖(2 : ℝ)‖ ^ 2 ≤ 2 * (1 / ‖(2 : ℝ)‖ ^ 2) :=
  jump_crossing_bounds (2 : ℝ) 2 3 2 5 1 4 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete check of Block C (Theorem C1): analytic parameter derivative at `c = -1/2, p = 3`. -/
example : HasDerivAt (fun x : ℝ ↦ mbOrbit x 0 3) (orbitB (-1 / 2 : ℝ) 0 0 3) (-1 / 2 : ℝ) :=
  hasDerivAt_mbOrbit_param (-1 / 2 : ℝ) 3

/-- Concrete check of Block C (Theorem C4b): secant step exactness on a linear model over `ℚ`. -/
example :
    let z₀ : ℚ := 2 * (1 - 5)
    let z₁ : ℚ := 2 * (3 - 5)
    (-(z₁ * (3 - 1) / (z₁ - z₀)) = -(z₁ / 2)) ∧
    (3 : ℚ) + -(z₁ * (3 - 1) / (z₁ - z₀)) = 5 :=
  secant_step_linear_exact (1 : ℚ) 3 5 2 (by norm_num) (by norm_num)

/-- Concrete check of Block D (Theorem D2c): inverse AT recovery over `ℚ` after `k = 3` steps. -/
example :
    (3 : ℚ)⁻¹ * mbOrbit ((3 : ℚ) * 2 * (1 / 7) + 3 * (1 / 5)) 0 3 =
      (atQuadStep (3 : ℚ) 2 (1 / 5) (1 / 7))^[3] 0 :=
  at_recover_iter (3 : ℚ) 2 (1 / 5) (1 / 7) (by norm_num) 3

/-- Concrete check of Block D (Theorem D3a): AT validity radius absorption soundness on reals. -/
example :
    ‖(1 / 2 : ℝ) ^ 2 + 1 / 4‖ ≤ 2 ∧
    ‖(2 : ℝ) * ((1 / 2 : ℝ) ^ 2 + 1 / 4) + 1 * (1 / 4)‖ ≤ 1 * ‖(10 : ℝ)‖ :=
  at_radius_absorption_sound (2 : ℝ) 1 10 (1 / 2) (1 / 4) (r₀ := 2) (ε := 1) (dcMax := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete check of Block D (Theorem D3b): exact AT escape-radius equivalence on reals. -/
example : ‖(1 / 2 : ℝ)‖ ^ 2 ≤ 1 ↔ ‖(3 : ℝ) * (1 / 2 : ℝ)‖ ^ 2 ≤ ‖(3 : ℝ)‖ ^ 2 * 1 :=
  at_escape_radius_equiv (3 : ℝ) (1 / 2 : ℝ) (laThreshold := 1) (by norm_num)

/-- Concrete check of Block D (Theorem D4b): folded view-offset conjugacy over `ℚ` at `k = 3`. -/
example :
    let viewRefC : ℚ := 3 * 2 * (1 / 11) + 3 * (1 / 5)
    3 * (atQuadStep (3 : ℚ) 2 (1 / 5) ((1 / 7 : ℚ) + 1 / 11))^[3] 0 =
      mbOrbit (3 * 2 * (1 / 7 : ℚ) + viewRefC) 0 3 :=
  at_view_offset_conjugacy_iter (3 : ℚ) 2 (1 / 5) (1 / 11) (1 / 7) 3

/-- Concrete check of Block D (Theorem D5a): analytic AT parameter derivative at `k = 3`. -/
example :
    let cw : ℝ := 3 * 2 * (1 / 7) + (3 * 2 * (1 / 11) + 3 * (1 / 5))
    HasDerivAt (fun x : ℝ ↦ mbOrbit x 0 3) (atDeriv cw 3) cw ∧
    HasDerivAt (fun x : ℝ ↦ mbOrbit (3 * 2 * x + (3 * 2 * (1 / 11) + 3 * (1 / 5))) 0 3)
      (atDeriv cw 3 * (3 * 2)) (1 / 7 : ℝ) :=
  hasDerivAt_at_conjugate_param (3 : ℝ) 2 (1 / 5) (1 / 11) (1 / 7) 3

/-- Concrete check of Block D (Theorem D5b): Chebyshev-to-Euclidean drift guard over `ℂ`. -/
example : ‖(⟨3, 4⟩ : ℂ)‖ ≤ Real.sqrt 2 * 4 * max 1 ‖(⟨1, 0⟩ : ℂ)‖ :=
  at_drift_guard_implies_euclidean_bound ⟨3, 4⟩ ⟨1, 0⟩ (T := 4) (by norm_num)
    (by simp only [atChebNorm]; norm_num)

/-- Concrete check of Block D (Theorem D6a): Dekker split algebraic exactness over `ℚ`. -/
example :
    (1 : ℚ) + (((((1 : ℚ) * (1 : ℚ) - 1) + 1 * (3 / 10)) + (1 / 10) * 1) + (1 / 10) * (3 / 10)) =
      (11 / 10 : ℚ) * (13 / 10) :=
  dekker_twoProd_algebraic_exact (11 / 10 : ℚ) 1 (1 / 10) (13 / 10) 1 (3 / 10) 1
    (by norm_num) (by norm_num)

end RmProofs.Audit
