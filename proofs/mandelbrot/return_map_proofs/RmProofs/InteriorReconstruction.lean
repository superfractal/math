/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import RmProofs.ReturnMap

/-!
# Cancellation-Free Interior Orbit Reconstruction (Theorem 5)

Formalizes the algebraic identities underlying `MB2ReferenceGenerator::emitReturnMapInterior`:
- **Theorem 5a** (`mbStep_sub`, `l0PerturbDelta_add_ref`):
  L0 interior perturbation recurrence `dz_{k+1} = (2 * Z_k + dz_k) * dz_k`.
- **Theorem 5b** (`eval_sub_eval_zero_horner`):
  Zero-cancellation landing delta `P(u) - P(0) = u * ∑_{k=0}^{d-1} C_{k+1} * u^k`.
- **Theorem 5c** (`eval_sub_eval_divided_diff`, `eval_sub_eval_eq_mul_diffRatio`):
  Divided-difference polynomial identity `P(u + Δu) - P(u) = Δu * ∑ C_k ∑ (u+Δu)^r u^{k-1-r}`
  and exact equivalence with the C++ iterative `diffRatio` loop (lines 1883–1891).
- **Theorem 5d** (`macroDelta_add_ref`):
  Full hierarchical macro-step interior reconstruction `Z_j + Δz_j = f_c^[j * p](z_n)`.
-/

namespace RmProofs

open Polynomial Finset

section InteriorReconstruction

variable {R : Type*} [CommRing R]

/-- **Theorem 5a (Single-step perturbation difference)**:
`f_c(Z + dz) - f_c(Z) = (2 * Z + dz) * dz`, avoiding subtraction of near-equal squares. -/
theorem mbStep_sub (c Z dz : R) :
    mbStep c (Z + dz) - mbStep c Z = (2 * Z + dz) * dz := by
  unfold mbStep
  ring

/-- L0 interior perturbation delta sequence matching `emitReturnMapInterior` (lines 1837–1846).
Index `k` corresponds to orbit index `k + 1` (`dz_0 = z_n^2 = z_{n+1} - Z_1`). -/
def l0PerturbDelta (c zₙ : R) : ℕ → R
  | 0 => zₙ ^ 2
  | k + 1 => (2 * mbOrbit c 0 (k + 1) + l0PerturbDelta c zₙ k) * l0PerturbDelta c zₙ k

/-- **Theorem 5a (L0 interior reconstruction)**:
For every `k ≥ 0`, `Z_{k+1} + dz_k = mbOrbit c zₙ (k + 1)`. -/
theorem l0PerturbDelta_add_ref (c zₙ : R) (k : ℕ) :
    mbOrbit c 0 (k + 1) + l0PerturbDelta c zₙ k = mbOrbit c zₙ (k + 1) := by
  induction k with
  | zero =>
    simp [l0PerturbDelta, mbOrbit_succ]
    ring
  | succ k ih =>
    rw [mbOrbit_succ c 0 (k + 1), mbOrbit_succ c zₙ (k + 1), ← ih, l0PerturbDelta]
    ring

/-- **Theorem 5b (Zero-cancellation landing delta)**:
For any polynomial `P` with `P.natDegree ≤ d`, `P.eval u - P.eval 0` equals the Horner-factored
sum `u * ∑ k ∈ range d, P.coeff (k + 1) * u ^ k`, matching lines 1856–1860. -/
theorem eval_sub_eval_zero_horner (P : R[X]) {d : ℕ} (hdeg : P.natDegree ≤ d) (u : R) :
    P.eval u - P.eval 0 = u * ∑ k ∈ range d, P.coeff (k + 1) * u ^ k := by
  have heval : P.eval u = ∑ k ∈ range (d + 1), P.coeff k * u ^ k := by
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [heval, ← coeff_zero_eq_eval_zero, Finset.sum_range_succ', pow_zero, mul_one,
      add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/-- Geometric telescoping identity
`(uNew - u) * ∑_{r=0}^{k-1} uNew^r * u^{k-1-r} = uNew^k - u^k`. -/
theorem mul_geomSum_eq_pow_sub (u uNew : R) (k : ℕ) :
    (uNew - u) * ∑ r ∈ range k, uNew ^ r * u ^ (k - 1 - r) = uNew ^ k - u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit :
          (∑ r ∈ range (m + 2), uNew ^ r * u ^ (m + 1 - r)) =
            uNew * (∑ r ∈ range (m + 1), uNew ^ r * u ^ (m - r)) + u ^ (m + 1) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        have hsub : m + 1 - (r + 1) = m - r := by omega
        rw [hsub, pow_succ]
        ring
      have hsubm : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsubm, hsplit, mul_add]
      have hstep :
          (uNew - u) * (uNew * ∑ r ∈ range (m + 1), uNew ^ r * u ^ (m - r)) =
            uNew * ((uNew - u) * ∑ r ∈ range (m + 1), uNew ^ r * u ^ (m - r)) := by ring
      simp only [Nat.add_sub_cancel] at ih
      rw [hstep, ih]
      rw [pow_succ uNew (m + 1), pow_succ u (m + 1)]
      ring

/-- **Theorem 5c (Divided-difference polynomial identity)**:
For any polynomial `P` with `P.natDegree ≤ d` and any `u, du`,
`P(u + du) - P(u) = du * ∑_{k=1}^{d} C_k * ∑_{r=0}^{k-1} (u + du)^r * u^{k-1-r}`. -/
theorem eval_sub_eval_divided_diff (P : R[X]) {d : ℕ} (hdeg : P.natDegree ≤ d) (u du : R) :
    P.eval (u + du) - P.eval u =
      du * ∑ k ∈ range d,
        P.coeff (k + 1) * ∑ r ∈ range (k + 1), (u + du) ^ r * u ^ (k - r) := by
  have h1 : P.eval (u + du) = ∑ k ∈ range (d + 1), P.coeff k * (u + du) ^ k :=
    P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (u + du)
  have h2 : P.eval u = ∑ k ∈ range (d + 1), P.coeff k * u ^ k :=
    P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) u
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero, mul_one]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hgeo := mul_geomSum_eq_pow_sub u (u + du) (k + 1)
  have hdu : u + du - u = du := by ring
  have hksub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hdu, hksub] at hgeo
  calc P.coeff (k + 1) * (u + du) ^ (k + 1) - P.coeff (k + 1) * u ^ (k + 1)
      = P.coeff (k + 1) * ((u + du) ^ (k + 1) - u ^ (k + 1)) := by ring
    _ = P.coeff (k + 1) * (du * ∑ r ∈ range (k + 1), (u + du) ^ r * u ^ (k - r)) := by rw [← hgeo]
    _ = du * (P.coeff (k + 1) * ∑ r ∈ range (k + 1), (u + du) ^ r * u ^ (k - r)) := by ring

/-- Exact C++ iterative Horner state `(uBasePow, geomSum, diffRatio)` from
`MB2ReferenceGenerator.hpp` lines 1883–1891 (`m = 0` corresponds to `k = 1`, `m` steps compute up
to degree `m + 1`). -/
def diffRatioState (P : R[X]) (u uNew : R) : ℕ → R × R × R
  | 0 => (1, 1, P.coeff 1)
  | m + 1 =>
    let st := diffRatioState P u uNew m
    let uBasePow' := st.1 * u
    let geomSum' := st.2.1 * uNew + uBasePow'
    (uBasePow', geomSum', st.2.2 + P.coeff (m + 2) * geomSum')

theorem diffRatioState_spec (P : R[X]) (u uNew : R) (m : ℕ) :
    (diffRatioState P u uNew m).1 = u ^ m ∧
    (diffRatioState P u uNew m).2.1 = ∑ r ∈ range (m + 1), uNew ^ r * u ^ (m - r) ∧
    (diffRatioState P u uNew m).2.2 =
      ∑ k ∈ range (m + 1), P.coeff (k + 1) * ∑ r ∈ range (k + 1), uNew ^ r * u ^ (k - r) := by
  induction m with
  | zero =>
    simp [diffRatioState]
  | succ m ih =>
    rcases ih with ⟨hbp, hgs, hdr⟩
    simp only [diffRatioState]
    have hbp' : (diffRatioState P u uNew m).1 * u = u ^ (m + 1) := by
      rw [hbp, pow_succ]
    have hgs' :
        (diffRatioState P u uNew m).2.1 * uNew + (diffRatioState P u uNew m).1 * u =
          ∑ r ∈ range (m + 2), uNew ^ r * u ^ (m + 1 - r) := by
      rw [hgs, hbp', Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rw [hsub, pow_succ]
      ring
    refine ⟨hbp', hgs', ?_⟩
    rw [hdr, hgs', ← Finset.sum_range_succ]

/-- **Theorem 5c (Exact equivalence with C++ `diffRatio` loop)**:
For any polynomial `P` of degree `≤ d` (`d ≥ 1`), the C++ loop value
`du * (diffRatioState P u (u + du) (d - 1)).2.2` equals `P(u + du) - P(u)` identically. -/
theorem eval_sub_eval_eq_mul_diffRatio (P : R[X]) {d : ℕ} (hd : 1 ≤ d) (hdeg : P.natDegree ≤ d)
    (u du : R) :
    du * (diffRatioState P u (u + du) (d - 1)).2.2 = P.eval (u + du) - P.eval u := by
  have hspec := (diffRatioState_spec P u (u + du) (d - 1)).2.2
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hspec, hd1, ← eval_sub_eval_divided_diff P hdeg u du]

/-- Recursive hierarchical macro-step delta `Δz_j` at sub-step `j + 1` (period `p`), using the
exact landing delta and divided-difference step from `emitReturnMapInterior`. -/
noncomputable def macroDelta (c : R) (p : ℕ) (zₙ : R) : ℕ → R
  | 0 => (rmPoly c p).eval (zₙ ^ 2) - (rmPoly c p).eval 0
  | j + 1 =>
    let Zj := mbOrbit c 0 ((j + 1) * p)
    let dz := macroDelta c p zₙ j
    let uBase := Zj ^ 2
    let du := (2 * Zj + dz) * dz
    du * (diffRatioState (rmPoly c p) uBase (uBase + du) ((rmPoly c p).natDegree - 1)).2.2

/-- **Theorem 5d (Full hierarchical macro-step interior reconstruction)**:
For every parent period `p ≥ 1` with `(rmPoly c p).natDegree ≥ 1` (which holds whenever `p ≥ 1`),
`Z_{(j+1)p} + Δz_j = f_c^[(j+1)p](z_n)` for all `j : ℕ`. -/
theorem macroDelta_add_ref (c : R) {p : ℕ} (hp : 1 ≤ p)
    (hdeg : 1 ≤ (rmPoly c p).natDegree) (zₙ : R) (j : ℕ) :
    mbOrbit c 0 ((j + 1) * p) + macroDelta c p zₙ j = mbOrbit c zₙ ((j + 1) * p) := by
  induction j with
  | zero =>
    rw [Nat.zero_add, one_mul, macroDelta, eval_rmPoly_sq c zₙ hp]
    have h0 : (rmPoly c p).eval 0 = mbOrbit c 0 p := by
      simpa using eval_rmPoly_sq c (0 : R) hp
    rw [h0]
    ring
  | succ j ih =>
    simp only [macroDelta]
    set Zj := mbOrbit c 0 ((j + 1) * p)
    set dz := macroDelta c p zₙ j
    set du := (2 * Zj + dz) * dz
    have hdiff :=
      eval_sub_eval_eq_mul_diffRatio (rmPoly c p) hdeg (le_refl _) (Zj ^ 2) du
    rw [hdiff]
    have hsq : Zj ^ 2 + du = (Zj + dz) ^ 2 := by
      simp only [du]
      ring
    rw [hsq, ih, eval_rmPoly_sq c Zj hp, eval_rmPoly_sq c (mbOrbit c zₙ ((j + 1) * p)) hp]
    have hadd : (j + 1 + 1) * p = (j + 1) * p + p := Nat.succ_mul (j + 1) p
    rw [hadd, mbOrbit_add, mbOrbit_add]
    ring

end InteriorReconstruction

end RmProofs
