/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Return-Map Tier 2 Safety Guards (Block B)

Formalizes the assumption-explicit sufficient conditions behind the runtime safety guards in
`MB2ReferenceGenerator::tryExecuteReturnMapJump` and `emitReturnMapInterior`:
- **Theorem B1** (`innerFpgBound_prevents_termination`):
  Shows that `innerFpgBound ≤ 0.5` (`MB2ReferenceGenerator.hpp` line 1909–1913) guarantees
  non-termination of the interior FPG test `‖2 * z_{n+k} * B_{n+k} + 1‖ * dcMax ≤ ‖z_{n+k}‖²`
  under explicit interior stability bounds (`‖z_{n+k}‖ ≥ (1/2) ‖z_k‖` and
  `‖B_{n+k}‖ ≤ 2 (‖A_k‖ ‖B_{n+1}‖ + ‖B_rem,k‖)`).
- **Theorem B2** (`srpc_direct_rel_dev_bound`):
  Shows that `maxAOverMinCoord * ‖u‖ < 0.25 * τ` (`MB2ReferenceGenerator.hpp` lines 1827–1830)
  guarantees component-wise relative error `< τ` for direct `O(1)` SRPC prefix emission.
- **Theorem B3** (`bRem_step_identity`, `jump_crossing_bounds`):
  Exact algebraic identity `B_{n+1} - A_{n+1} = 2 z_n (B_n - A_n) + 1` and conservative
  jump-crossing bound updates (`jumpAOverR`, `jumpBremOverR`, `jumpInvR2`, `jumpAOverMin`,
  `MB2ReferenceGenerator.hpp` lines 2025–2052) under `‖z_{n+k}‖² ≥ (1/2) ‖z_k‖²`.
-/

namespace RmProofs

section SafetyGuards

variable {K : Type*} [NormedField K]

/-- **Theorem B1 (Interior FPG non-termination sufficient condition)**:
Matches `MB2ReferenceGenerator.hpp` lines 1909–1913:
`innerFpgBound = (4 * (maxAOverR * ‖B_{n+1}‖ + maxBremOverR) + 2 * maxInvR2) * dcMax ≤ 1 / 2`.
Under the explicit interior stability hypotheses:
- `‖z_k‖ > 0` and `‖z_{n+k}‖ ≥ (1 / 2) * ‖z_k‖`,
- `‖B_{n+k}‖ ≤ 2 * (‖A_k‖ * ‖B_{n+1}‖ + ‖B_rem_k‖)`,
- prefix maxima `‖A_k‖ / ‖z_k‖ ≤ maxAOverR`, `‖B_rem_k‖ / ‖z_k‖ ≤ maxBremOverR`,
  `1 / ‖z_k‖² ≤ maxInvR2`,
the FPG termination condition does not fire at interior step `n + k`:
`‖2 * z_{n+k} * B_{n+k} + 1‖ * dcMax ≤ ‖z_{n+k}‖²`. -/
theorem innerFpgBound_prevents_termination
    (z_k z_nk A_k B_n1 B_rem_k B_nk : K)
    {maxAOverR maxBremOverR maxInvR2 dcMax : ℝ}
    (h2norm : ‖(2 : K)‖ ≤ 2)
    (hzk_pos : 0 < ‖z_k‖)
    (hznk_ge : (1 / 2 : ℝ) * ‖z_k‖ ≤ ‖z_nk‖)
    (hB_stab : ‖B_nk‖ ≤ 2 * (‖A_k‖ * ‖B_n1‖ + ‖B_rem_k‖))
    (hA_max : ‖A_k‖ / ‖z_k‖ ≤ maxAOverR)
    (hBr_max : ‖B_rem_k‖ / ‖z_k‖ ≤ maxBremOverR)
    (hR2_max : 1 / ‖z_k‖ ^ 2 ≤ maxInvR2)
    (hdc : 0 ≤ dcMax)
    (hguard : (4 * (maxAOverR * ‖B_n1‖ + maxBremOverR) + 2 * maxInvR2) * dcMax ≤ 1 / 2) :
    ‖(2 : K) * z_nk * B_nk + 1‖ * dcMax ≤ ‖z_nk‖ ^ 2 := by
  have hznk_pos : 0 < ‖z_nk‖ := by linarith
  have hinv_z : 1 / ‖z_nk‖ ≤ 2 / ‖z_k‖ := by
    rw [div_le_div_iff₀ hznk_pos hzk_pos]
    linarith
  have hinv_z2 : 1 / ‖z_nk‖ ^ 2 ≤ 4 / ‖z_k‖ ^ 2 := by
    have hsq : (1 / 4 : ℝ) * ‖z_k‖ ^ 2 ≤ ‖z_nk‖ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hznk_pos) (sq_pos_of_pos hzk_pos)]
    linarith
  have hterm1 : ‖B_nk‖ / ‖z_nk‖ ≤ 4 * (maxAOverR * ‖B_n1‖ + maxBremOverR) := by
    have h1 : ‖B_nk‖ / ‖z_nk‖ ≤ (2 * (‖A_k‖ * ‖B_n1‖ + ‖B_rem_k‖)) * (2 / ‖z_k‖) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hB_stab hinv_z (by positivity) (by positivity)
    have h2 : (2 * (‖A_k‖ * ‖B_n1‖ + ‖B_rem_k‖)) * (2 / ‖z_k‖) =
        4 * ((‖A_k‖ / ‖z_k‖) * ‖B_n1‖ + ‖B_rem_k‖ / ‖z_k‖) := by
      field_simp [ne_of_gt hzk_pos]
      ring
    have h3 : (‖A_k‖ / ‖z_k‖) * ‖B_n1‖ + ‖B_rem_k‖ / ‖z_k‖ ≤
        maxAOverR * ‖B_n1‖ + maxBremOverR :=
      add_le_add (mul_le_mul_of_nonneg_right hA_max (norm_nonneg _)) hBr_max
    linarith
  have hratio :
      (2 * ‖z_nk‖ * ‖B_nk‖ + 1) / ‖z_nk‖ ^ 2 ≤
        8 * (maxAOverR * ‖B_n1‖ + maxBremOverR) + 4 * maxInvR2 := by
    have hsplit : (2 * ‖z_nk‖ * ‖B_nk‖ + 1) / ‖z_nk‖ ^ 2 =
        2 * (‖B_nk‖ / ‖z_nk‖) + 1 / ‖z_nk‖ ^ 2 := by
      field_simp [ne_of_gt hznk_pos]
    rw [hsplit]
    have h4 : 4 / ‖z_k‖ ^ 2 = 4 * (1 / ‖z_k‖ ^ 2) := by ring
    linarith [hinv_z2, hR2_max, hterm1]
  have hnorm_bound : ‖(2 : K) * z_nk * B_nk + 1‖ ≤ 2 * ‖z_nk‖ * ‖B_nk‖ + 1 := by
    calc ‖(2 : K) * z_nk * B_nk + 1‖
        ≤ ‖(2 : K) * z_nk * B_nk‖ + ‖(1 : K)‖ := norm_add_le _ _
      _ = ‖(2 : K)‖ * ‖z_nk‖ * ‖B_nk‖ + 1 := by rw [norm_mul, norm_mul, norm_one]
      _ ≤ 2 * ‖z_nk‖ * ‖B_nk‖ + 1 := by
          have : ‖(2 : K)‖ * (‖z_nk‖ * ‖B_nk‖) ≤ 2 * (‖z_nk‖ * ‖B_nk‖) :=
            mul_le_mul_of_nonneg_right h2norm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith
  have htot : (2 * ‖z_nk‖ * ‖B_nk‖ + 1) / ‖z_nk‖ ^ 2 * dcMax ≤ 1 := by
    calc (2 * ‖z_nk‖ * ‖B_nk‖ + 1) / ‖z_nk‖ ^ 2 * dcMax
        ≤ (8 * (maxAOverR * ‖B_n1‖ + maxBremOverR) + 4 * maxInvR2) * dcMax :=
          mul_le_mul_of_nonneg_right hratio hdc
      _ = 2 * ((4 * (maxAOverR * ‖B_n1‖ + maxBremOverR) + 2 * maxInvR2) * dcMax) := by ring
      _ ≤ 2 * (1 / 2 : ℝ) := by linarith
      _ = 1 := by ring
  have hmul_z2 : (2 * ‖z_nk‖ * ‖B_nk‖ + 1) * dcMax ≤ ‖z_nk‖ ^ 2 := by
    have hpos2 : 0 < ‖z_nk‖ ^ 2 := sq_pos_of_pos hznk_pos
    have h := (div_le_one hpos2).mp (by rwa [div_mul_eq_mul_div] at htot)
    exact h
  exact le_trans (mul_le_mul_of_nonneg_right hnorm_bound hdc) hmul_z2

/-- **Theorem B2 (Direct SRPC component-wise relative deviation bound)**:
Matches `MB2ReferenceGenerator.hpp` lines 1827–1830 (`maxAOverMinCoord * ‖u‖ < 0.25 * τ`).
Over `ℂ`, if both coordinates of `z_k` satisfy `minCoord ≤ |z_k.re|` and `minCoord ≤ |z_k.im|`
(`0 < minCoord`), `‖A_k‖ / minCoord ≤ maxAOverMinCoord`, and the interior perturbation satisfies
`‖z_nk - z_k‖ ≤ 4 * ‖A_k‖ * ‖u‖`, then both real and imaginary relative deviations are strictly
below `τ`. -/
theorem srpc_direct_rel_dev_bound (z_k z_nk A_k u : ℂ) {minCoord maxAOverMinCoord τ : ℝ}
    (hmin : 0 < minCoord)
    (hre : minCoord ≤ |z_k.re|)
    (him : minCoord ≤ |z_k.im|)
    (hA : ‖A_k‖ / minCoord ≤ maxAOverMinCoord)
    (hpert : ‖z_nk - z_k‖ ≤ 4 * ‖A_k‖ * ‖u‖)
    (hguard : maxAOverMinCoord * ‖u‖ < (1 / 4 : ℝ) * τ) :
    |(z_nk - z_k).re| / |z_k.re| < τ ∧ |(z_nk - z_k).im| / |z_k.im| < τ := by
  have hrel : ‖z_nk - z_k‖ / minCoord < τ := by
    have h1 : ‖z_nk - z_k‖ / minCoord ≤ 4 * (‖A_k‖ / minCoord) * ‖u‖ := by
      have hdiv := div_le_div_of_nonneg_right hpert (le_of_lt hmin)
      have heq : 4 * ‖A_k‖ * ‖u‖ / minCoord = 4 * (‖A_k‖ / minCoord) * ‖u‖ := by ring
      rwa [heq] at hdiv
    have h2 : 4 * (‖A_k‖ / minCoord) * ‖u‖ ≤ 4 * maxAOverMinCoord * ‖u‖ := by
      have hm := mul_le_mul_of_nonneg_right hA (norm_nonneg u)
      linarith
    linarith
  have hre_pos : 0 < |z_k.re| := lt_of_lt_of_le hmin hre
  have him_pos : 0 < |z_k.im| := lt_of_lt_of_le hmin him
  constructor
  · calc |(z_nk - z_k).re| / |z_k.re|
        ≤ ‖z_nk - z_k‖ / |z_k.re| :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (le_of_lt hre_pos)
      _ ≤ ‖z_nk - z_k‖ / minCoord :=
          div_le_div_of_nonneg_left (norm_nonneg _) hmin hre
      _ < τ := hrel
  · calc |(z_nk - z_k).im| / |z_k.im|
        ≤ ‖z_nk - z_k‖ / |z_k.im| :=
          div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (le_of_lt him_pos)
      _ ≤ ‖z_nk - z_k‖ / minCoord :=
          div_le_div_of_nonneg_left (norm_nonneg _) hmin him
      _ < τ := hrel

/-- **Theorem B3a (Exact `B - A` one-step recurrence identity)**:
Justifies `MB2ReferenceGenerator.hpp` lines 2027–2028 (`b1Rem = 2 * z_n * (B_n - A_n) + 1`):
`B_{n+1} - A_{n+1} = 2 * z_n * (B_n - A_n) + 1`. -/
theorem bRem_step_identity {R : Type*} [CommRing R] (zₙ Aₙ Bₙ : R) :
    (2 * zₙ * Bₙ + 1) - (2 * zₙ * Aₙ) = 2 * zₙ * (Bₙ - Aₙ) + 1 := by
  ring

/-- **Theorem B3b (Exact linearized `B - A` jump decomposition)**:
`A_k * B_{n+1} + B_rem_k - A_k * A_{n+1} = A_k * (B_{n+1} - A_{n+1}) + B_rem_k`,
justifying `jumpBremOverR` in `MB2ReferenceGenerator.hpp` line 2034. -/
theorem bRem_linear_decomp {R : Type*} [CommRing R] (A_k A_n1 B_n1 B_rem_k : R) :
    (A_k * B_n1 + B_rem_k) - (A_k * A_n1) = A_k * (B_n1 - A_n1) + B_rem_k := by
  ring

/-- **Theorem B3c (Conservative jump-crossing bound updates)**:
Matches `MB2ReferenceGenerator.hpp` lines 2026–2048: under the interior non-collapse condition
`(1 / 2) * ‖z_k‖² ≤ ‖z_nk‖²` (equivalently relative drift below `1 - 1 / √2 ≈ 29.3%`) and
linearized derivative bounds `‖A_nk‖ ≤ ‖A_n1‖ * ‖A_k‖`,
`‖B_nk - A_nk‖ ≤ ‖B_n1 - A_n1‖ * ‖A_k‖ + ‖B_rem_k‖`, all three factor-2 jump-crossing bounds hold:
1. `‖A_nk‖ / ‖z_nk‖ ≤ 2 * ‖A_n1‖ * (‖A_k‖ / ‖z_k‖)` (`jumpAOverR`)
2. `‖B_nk - A_nk‖ / ‖z_nk‖ ≤ 2 * (‖B_n1 - A_n1‖ * (‖A_k‖ / ‖z_k‖) + ‖B_rem_k‖ / ‖z_k‖)`
   (`jumpBremOverR`)
3. `1 / ‖z_nk‖² ≤ 2 * (1 / ‖z_k‖²)` (`jumpInvR2`). -/
theorem jump_crossing_bounds (z_k z_nk A_k A_n1 B_n1 B_rem_k A_nk B_nk : K)
    (hzk_pos : 0 < ‖z_k‖)
    (hsq_ge : (1 / 2 : ℝ) * ‖z_k‖ ^ 2 ≤ ‖z_nk‖ ^ 2)
    (hA_lin : ‖A_nk‖ ≤ ‖A_n1‖ * ‖A_k‖)
    (hBr_lin : ‖B_nk - A_nk‖ ≤ ‖B_n1 - A_n1‖ * ‖A_k‖ + ‖B_rem_k‖) :
    ‖A_nk‖ / ‖z_nk‖ ≤ 2 * ‖A_n1‖ * (‖A_k‖ / ‖z_k‖) ∧
    ‖B_nk - A_nk‖ / ‖z_nk‖ ≤ 2 * (‖B_n1 - A_n1‖ * (‖A_k‖ / ‖z_k‖) + ‖B_rem_k‖ / ‖z_k‖) ∧
    1 / ‖z_nk‖ ^ 2 ≤ 2 * (1 / ‖z_k‖ ^ 2) := by
  have hznk_sq_pos : 0 < ‖z_nk‖ ^ 2 := by nlinarith [sq_pos_of_pos hzk_pos]
  have hznk_pos : 0 < ‖z_nk‖ := by
    by_contra h
    push Not at h
    have hz0 : ‖z_nk‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz0] at hznk_sq_pos
    norm_num at hznk_sq_pos
  have hznk_ge_half : (1 / 2 : ℝ) * ‖z_k‖ ≤ ‖z_nk‖ := by
    have h4 : ((1 / 2 : ℝ) * ‖z_k‖) ^ 2 ≤ ‖z_nk‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg z_nk]
  have hinv : 1 / ‖z_nk‖ ≤ 2 / ‖z_k‖ := by
    rw [div_le_div_iff₀ hznk_pos hzk_pos]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc ‖A_nk‖ / ‖z_nk‖
        = ‖A_nk‖ * (1 / ‖z_nk‖) := div_eq_mul_one_div _ _
      _ ≤ (‖A_n1‖ * ‖A_k‖) * (2 / ‖z_k‖) :=
          mul_le_mul hA_lin hinv (by positivity) (by positivity)
      _ = 2 * ‖A_n1‖ * (‖A_k‖ / ‖z_k‖) := by ring
  · calc ‖B_nk - A_nk‖ / ‖z_nk‖
        = ‖B_nk - A_nk‖ * (1 / ‖z_nk‖) := div_eq_mul_one_div _ _
      _ ≤ (‖B_n1 - A_n1‖ * ‖A_k‖ + ‖B_rem_k‖) * (2 / ‖z_k‖) :=
          mul_le_mul hBr_lin hinv (by positivity) (by positivity)
      _ = 2 * (‖B_n1 - A_n1‖ * (‖A_k‖ / ‖z_k‖) + ‖B_rem_k‖ / ‖z_k‖) := by ring
  · have hdiv : 1 / ‖z_nk‖ ^ 2 ≤ 2 / ‖z_k‖ ^ 2 := by
      rw [div_le_div_iff₀ hznk_sq_pos (sq_pos_of_pos hzk_pos)]
      linarith
    linarith [show (2 : ℝ) / ‖z_k‖ ^ 2 = 2 * (1 / ‖z_k‖ ^ 2) by ring]

end SafetyGuards

end RmProofs
