/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RmProofs.Trunc

/-!
# Return-Map Series Skip: Core Representation, Derivatives, FPG Decomposition, and MPA Jumps

Formalizes:
- **Theorem 1** (`eval_rmPoly_sq`, `orbitA_returnMap`, `orbitB_returnMap_decomp`,
  `truncRmAux_eq`, `truncBRemAux_eq`, `hasDerivAt_mbOrbit_returnMap`):
  Exact Return-Map representation `f_c^[p](z) = G_p(z^2)`, spatial derivative jump,
  FPG parameter-derivative decomposition `B_{n+p} = G'_p(z_n^2) * B_{n+1} + B_rem(z_n^2)`,
  rescaled truncated jet recurrences, and the analytic derivative bridge.
- **Theorem 4** (`mpaA_mul_two_z`, `mpaB_mul_two_z`, `mpaA_eq_div`, `mpaB_eq_div`,
  `srpc_mpaA_error`, `srpc_mpaB_error`, `srpc_mpaA_norm_error`, `srpc_mpaB_norm_error`,
  `paMerge_assoc`):
  Exact `(p - 2)`-step MPA jump formulas via `G'_p(z_n^2)` and `B_rem(z_n^2)`, exact
  SRPC root-substitution relative error identity, and associativity of affine PA merges.
-/

namespace RmProofs

open Polynomial

section Core

variable {R : Type*} [CommRing R]

/-- One Mandelbrot iteration `f_c(z) = z^2 + c`. -/
def mbStep (c z : R) : R := z ^ 2 + c

/-- `n`-fold Mandelbrot orbit starting from `z`. -/
def mbOrbit (c z : R) (n : ℕ) : R := (mbStep c)^[n] z

@[simp]
theorem mbOrbit_zero (c z : R) : mbOrbit c z 0 = z := rfl

theorem mbOrbit_succ (c z : R) (n : ℕ) :
    mbOrbit c z (n + 1) = (mbOrbit c z n) ^ 2 + c := by
  simp [mbOrbit, Function.iterate_succ_apply', mbStep]

theorem mbOrbit_succ_left (c z : R) (n : ℕ) :
    mbOrbit c z (n + 1) = mbOrbit c (z ^ 2 + c) n := by
  simp [mbOrbit, Function.iterate_succ_apply, mbStep]

theorem mbOrbit_add (c z : R) (m n : ℕ) :
    mbOrbit c z (m + n) = mbOrbit c (mbOrbit c z m) n := by
  rw [mbOrbit, mbOrbit, mbOrbit, Nat.add_comm m n, Function.iterate_add_apply]

/-- Spatial derivative recurrence `A_{k+1} = 2 * z_k * A_k` along the orbit starting at `z`. -/
def orbitA (c z A₀ : R) : ℕ → R
  | 0 => A₀
  | k + 1 => 2 * mbOrbit c z k * orbitA c z A₀ k

/-- Parameter (FPG) derivative recurrence `B_{k+1} = 2 * z_k * B_k + 1` along `mbOrbit c z`. -/
def orbitB (c z B₀ : R) : ℕ → R
  | 0 => B₀
  | k + 1 => 2 * mbOrbit c z k * orbitB c z B₀ k + 1

theorem orbitA_mul_left (c z A₀ s : R) (k : ℕ) :
    orbitA c z (s * A₀) k = s * orbitA c z A₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orbitA, ih]
    ring

theorem orbitA_add (c z A₀ : R) (m n : ℕ) :
    orbitA c z A₀ (m + n) = orbitA c (mbOrbit c z m) (orbitA c z A₀ m) n := by
  induction n with
  | zero => simp [orbitA]
  | succ n ih =>
    rw [← Nat.add_assoc, orbitA, orbitA, ih, mbOrbit_add]

theorem orbitB_add (c z B₀ : R) (m n : ℕ) :
    orbitB c z B₀ (m + n) = orbitB c (mbOrbit c z m) (orbitB c z B₀ m) n := by
  induction n with
  | zero => simp [orbitB]
  | succ n ih =>
    rw [← Nat.add_assoc, orbitB, orbitB, ih, mbOrbit_add]

theorem orbitB_decomp (c z B₀ : R) (k : ℕ) :
    orbitB c z B₀ k = orbitA c z 1 k * B₀ + orbitB c z 0 k := by
  induction k with
  | zero => simp [orbitA, orbitB]
  | succ k ih =>
    simp only [orbitA, orbitB, ih]
    ring

/-- Polynomial return-map sequence `P_0(u) = c + u`, `P_{k+1}(u) = P_k(u)^2 + c`.
Thus `rmPolyAux c (p - 1)` is `G_p(u) = f_c^[p - 1](c + u)`. -/
noncomputable def rmPolyAux (c : R) : ℕ → R[X]
  | 0 => C c + X
  | k + 1 => (rmPolyAux c k) ^ 2 + C c

/-- Return-map polynomial `G_p(u) = f_c^[p - 1](c + u)` for period `p ≥ 1`. -/
noncomputable def rmPoly (c : R) (p : ℕ) : R[X] :=
  rmPolyAux c (p - 1)

/-- Remainder parameter-derivative polynomial `B_rem` along `rmPolyAux`:
`B_rem,0(u) = 0`, `B_rem,{k+1}(u) = 2 * P_k(u) * B_rem,k(u) + 1`. -/
noncomputable def bRemPolyAux (c : R) : ℕ → R[X]
  | 0 => 0
  | k + 1 => 2 * rmPolyAux c k * bRemPolyAux c k + 1

/-- Period-`p` remainder parameter-derivative polynomial `B_rem(u)` for `p ≥ 1`. -/
noncomputable def bRemPoly (c : R) (p : ℕ) : R[X] :=
  bRemPolyAux c (p - 1)

theorem eval_rmPolyAux (c u : R) (k : ℕ) :
    (rmPolyAux c k).eval u = mbOrbit c (u + c) k := by
  induction k with
  | zero => simp [rmPolyAux, add_comm]
  | succ k ih =>
    simp only [rmPolyAux, eval_add, eval_pow, eval_C, ih, mbOrbit_succ]

/-- **Theorem 1a**: Exact Return-Map representation `G_p(z^2) = f_c^[p](z)` for all `p ≥ 1`. -/
theorem eval_rmPoly_sq (c z : R) {p : ℕ} (hp : 1 ≤ p) :
    (rmPoly c p).eval (z ^ 2) = mbOrbit c z p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simpa [rmPoly, mbOrbit_succ_left] using eval_rmPolyAux c (z ^ 2) k

theorem eval_derivative_rmPolyAux (c u : R) (k : ℕ) :
    (derivative (rmPolyAux c k)).eval u = orbitA c (u + c) 1 k := by
  induction k with
  | zero => simp [rmPolyAux, orbitA]
  | succ k ih =>
    simp only [rmPolyAux, derivative_add, derivative_pow, derivative_C, add_zero,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, eval_mul, eval_C, eval_rmPolyAux, ih, orbitA]

theorem eval_bRemPolyAux (c u : R) (k : ℕ) :
    (bRemPolyAux c k).eval u = orbitB c (u + c) 0 k := by
  induction k with
  | zero => simp [bRemPolyAux, orbitB]
  | succ k ih =>
    simp only [bRemPolyAux, eval_add, eval_mul, eval_ofNat, eval_one, eval_rmPolyAux, ih, orbitB]

/-- **Theorem 1b**: Exact spatial-derivative Return-Map jump
`A_{n+p} = 2 * z_n * G'_p(z_n^2) * A_n` for all `p ≥ 1`. -/
theorem orbitA_returnMap (c z Aₙ : R) {p : ℕ} (hp : 1 ≤ p) :
    orbitA c z Aₙ p = 2 * z * (derivative (rmPoly c p)).eval (z ^ 2) * Aₙ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_comm k 1, orbitA_add, orbitA, orbitA, mbOrbit_zero, mbOrbit_succ_left, mbOrbit_zero]
  rw [show 2 * z * Aₙ = (2 * z * Aₙ) * 1 by ring, orbitA_mul_left]
  rw [show rmPoly c (1 + k) = rmPolyAux c k by simp [rmPoly]]
  rw [eval_derivative_rmPolyAux]
  ring

/-- **Theorem 1c**: Exact FPG parameter-derivative Return-Map decomposition
`B_{n+p} = G'_p(z_n^2) * (2 * z_n * B_n + 1) + B_rem(z_n^2)` for all `p ≥ 1`. -/
theorem orbitB_returnMap_decomp (c z Bₙ : R) {p : ℕ} (hp : 1 ≤ p) :
    orbitB c z Bₙ p =
      (derivative (rmPoly c p)).eval (z ^ 2) * (2 * z * Bₙ + 1) +
      (bRemPoly c p).eval (z ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_comm k 1, orbitB_add, orbitB, orbitB, mbOrbit_zero, mbOrbit_succ_left, mbOrbit_zero]
  rw [orbitB_decomp]
  rw [show rmPoly c (1 + k) = rmPolyAux c k by simp [rmPoly],
      show bRemPoly c (1 + k) = bRemPolyAux c k by simp [bRemPoly]]
  rw [eval_derivative_rmPolyAux, eval_bRemPolyAux]

/-- Truncated rescaled polynomial recurrence matching `buildReturnMapPoly` (L0 sequential loop). -/
noncomputable def truncRmAux (c invS : R) (d : ℕ) : ℕ → R[X]
  | 0 => trunc d (C c + C invS * X)
  | k + 1 => trunc d ((truncRmAux c invS d k) ^ 2 + C c)

/-- Truncated degree-2 `B_rem` recurrence matching `buildReturnMapPoly` (`bRemDD[0..2]`). -/
noncomputable def truncBRemAux (c invS : R) (d : ℕ) : ℕ → R[X]
  | 0 => 0
  | k + 1 => trunc 2 (2 * truncRmAux c invS d k * truncBRemAux c invS d k + 1)

/-- **Theorem 1d (Return-Map jet)**: The rescaled truncated squaring loop computes the exact
degree-`d` jet of `G_p(invS * uTilde)`. -/
theorem truncRmAux_eq (c invS : R) (d k : ℕ) :
    truncRmAux c invS d k = trunc d (scaleX invS (rmPolyAux c k)) := by
  induction k with
  | zero =>
    simp [truncRmAux, rmPolyAux, scaleX]
  | succ k ih =>
    simp only [truncRmAux, rmPolyAux, scaleX, add_comp, pow_comp, C_comp, ih]
    rw [trunc_add, trunc_add, trunc_C, trunc_pow_trunc]

/-- **Theorem 1d (`B_rem` jet)**: For `d ≥ 2`, the degree-2 truncated `B_rem` loop computes the
exact degree-2 jet of `B_rem(invS * uTilde)`. -/
theorem truncBRemAux_eq (c invS : R) {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    truncBRemAux c invS d k = trunc 2 (scaleX invS (bRemPolyAux c k)) := by
  induction k with
  | zero =>
    simp [truncBRemAux, bRemPolyAux, scaleX]
  | succ k ih =>
    rw [truncBRemAux, truncRmAux_eq, ih, bRemPolyAux]
    have hscale :
        scaleX invS (2 * rmPolyAux c k * bRemPolyAux c k + 1) =
          2 * scaleX invS (rmPolyAux c k) * scaleX invS (bRemPolyAux c k) + 1 := by
      unfold scaleX
      rw [two_mul, two_mul, add_mul, add_mul, add_comp, add_comp, mul_comp, one_comp]
    rw [hscale, trunc_add, trunc_add, trunc_one]
    refine congrArg (· + 1) ?_
    have htr2 :
        trunc 2 (2 * trunc d (scaleX invS (rmPolyAux c k))) =
          trunc 2 (2 * scaleX invS (rmPolyAux c k)) := by
      rw [two_mul, two_mul, trunc_add, trunc_add, trunc_trunc_of_le hd]
    exact trunc_mul_congr htr2 (trunc_trunc 2 _)

end Core

section AnalyticBridge

/-- **Theorem 1e (Analytic derivative bridge)**: Over any nontrivially normed field `K` (such as
`ℂ` or `ℝ`), the formal polynomial derivative `G'_p(z^2)` yields the exact analytic derivative
of `z ↦ f_c^[p](z)`. -/
theorem hasDerivAt_mbOrbit_returnMap {K : Type*} [NontriviallyNormedField K]
    (c z : K) {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (fun w : K ↦ mbOrbit c w p)
      (2 * z * (derivative (rmPoly c p)).eval (z ^ 2)) z := by
  have hfun : (fun w : K ↦ mbOrbit c w p) = fun w ↦ (rmPoly c p).eval (w ^ 2) := by
    funext w
    exact (eval_rmPoly_sq c w hp).symm
  rw [hfun]
  have h1 : HasDerivAt (fun w : K ↦ w ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z)
  have h2 : HasDerivAt (fun u : K ↦ (rmPoly c p).eval u)
      ((derivative (rmPoly c p)).eval (z ^ 2)) (z ^ 2) :=
    (rmPoly c p).hasDerivAt (z ^ 2)
  have hc : HasDerivAt ((fun u : K ↦ (rmPoly c p).eval u) ∘ fun w : K ↦ w ^ 2)
      ((derivative (rmPoly c p)).eval (z ^ 2) * (2 * z)) z :=
    HasDerivAt.comp z h2 h1
  rwa [mul_comm] at hc

end AnalyticBridge

section MPAJump

variable {R : Type*} [CommRing R]

/-- The `(p - 2)`-step MPA spatial coefficient `A_MPA` starting at `n + 1` (`z_{n+1} = z^2 + c`). -/
def mpaA (c z : R) (p : ℕ) : R :=
  orbitA c (z ^ 2 + c) 1 (p - 2)

/-- The `(p - 2)`-step MPA parameter coefficient `B_MPA` starting at `n + 1`. -/
def mpaB (c z : R) (p : ℕ) : R :=
  orbitB c (z ^ 2 + c) 0 (p - 2)

/-- **Theorem 4a (Integral form)**: Exact relation between `(p - 2)`-step MPA coefficients and
Return-Map derivatives `G'_p(z^2)` and `B_rem(z^2)` for `p ≥ 2`. -/
theorem mpaA_mul_two_z (c z : R) {p : ℕ} (hp : 2 ≤ p) :
    2 * mbOrbit c z (p - 1) * mpaA c z p = (derivative (rmPoly c p)).eval (z ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hp1 : k + 2 - 1 = k + 1 := by omega
  have hp2 : k + 2 - 2 = k := by omega
  rw [mpaA, rmPoly, hp1, hp2, eval_derivative_rmPolyAux, orbitA, mbOrbit_succ_left]

/-- **Theorem 4a (`B_MPA` integral form)**: `2 * z_{n+p-1} * B_MPA + 1 = B_rem(z_n^2)`
for `p ≥ 2`. -/
theorem mpaB_mul_two_z (c z : R) {p : ℕ} (hp : 2 ≤ p) :
    2 * mbOrbit c z (p - 1) * mpaB c z p + 1 = (bRemPoly c p).eval (z ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hp1 : k + 2 - 1 = k + 1 := by omega
  have hp2 : k + 2 - 2 = k := by omega
  rw [mpaB, bRemPoly, hp1, hp2, eval_bRemPolyAux, orbitB, mbOrbit_succ_left]

/-- Affine PA merge operation `(A₂, B₂) ∘ (A₁, B₁) = (A₂ * A₁, A₂ * B₁ + B₂)` matching
`PAGenerator::merge`. -/
def paMerge (p₁ p₂ : R × R) : R × R :=
  (p₂.1 * p₁.1, p₂.1 * p₁.2 + p₂.2)

/-- Associativity of `PAGenerator::merge`, justifying parallel prefix MPA table construction. -/
theorem paMerge_assoc (p₁ p₂ p₃ : R × R) :
    paMerge (paMerge p₁ p₂) p₃ = paMerge p₁ (paMerge p₂ p₃) := by
  simp only [paMerge, Prod.mk.injEq]
  constructor <;> ring

end MPAJump

section MPAJumpField

variable {K : Type*} [Field K]

/-- **Theorem 4b (`A_MPA` exact jump formula)**: Matches `MPATable::evalRmJumpPA`. -/
theorem mpaA_eq_div (c z : K) {p : ℕ} (hp : 2 ≤ p) (hz : 2 * mbOrbit c z (p - 1) ≠ 0) :
    mpaA c z p = (derivative (rmPoly c p)).eval (z ^ 2) / (2 * mbOrbit c z (p - 1)) := by
  rw [← mpaA_mul_two_z c z hp, mul_div_cancel_left₀ _ hz]

/-- **Theorem 4b (`B_MPA` exact jump formula)**: Matches `MPATable::evalRmJumpPA`. -/
theorem mpaB_eq_div (c z : K) {p : ℕ} (hp : 2 ≤ p) (hz : 2 * mbOrbit c z (p - 1) ≠ 0) :
    mpaB c z p = ((bRemPoly c p).eval (z ^ 2) - 1) / (2 * mbOrbit c z (p - 1)) := by
  rw [← mpaB_mul_two_z c z hp, add_sub_cancel_right, mul_div_cancel_left₀ _ hz]

/-- **Theorem 4c (SRPC root-substitution error identity)**: Substituting root `z_{p-1}` for
`z_{n+p-1}` in `evalRmJumpPA` multiplies both `A_MPA` and `B_MPA` by the exact same relative
error `(z_{n+p-1} - z_{p-1}) / z_{p-1}`. -/
theorem srpc_mpaA_error (c z zRoot : K) {p : ℕ} (hp : 2 ≤ p)
    (h2 : (2 : K) ≠ 0) (hzRoot : zRoot ≠ 0) :
    (derivative (rmPoly c p)).eval (z ^ 2) / (2 * zRoot) - mpaA c z p =
      mpaA c z p * ((mbOrbit c z (p - 1) - zRoot) / zRoot) := by
  rw [← mpaA_mul_two_z c z hp]
  field_simp [h2, hzRoot]

theorem srpc_mpaB_error (c z zRoot : K) {p : ℕ} (hp : 2 ≤ p)
    (h2 : (2 : K) ≠ 0) (hzRoot : zRoot ≠ 0) :
    ((bRemPoly c p).eval (z ^ 2) - 1) / (2 * zRoot) - mpaB c z p =
      mpaB c z p * ((mbOrbit c z (p - 1) - zRoot) / zRoot) := by
  rw [← mpaB_mul_two_z c z hp]
  field_simp [h2, hzRoot]
  ring

end MPAJumpField

section MPAJumpNorm

variable {K : Type*} [NormedField K]

/-- Norm form of Theorem 4c: exact relative error bound for SRPC `evalRmJumpPA` over `ℂ` or any
normed field. -/
theorem srpc_mpaA_norm_error (c z zRoot : K) {p : ℕ} (hp : 2 ≤ p)
    (h2 : (2 : K) ≠ 0) (hzRoot : zRoot ≠ 0) :
    ‖(derivative (rmPoly c p)).eval (z ^ 2) / (2 * zRoot) - mpaA c z p‖ =
      ‖mpaA c z p‖ * (‖mbOrbit c z (p - 1) - zRoot‖ / ‖zRoot‖) := by
  rw [srpc_mpaA_error c z zRoot hp h2 hzRoot, norm_mul, norm_div]

theorem srpc_mpaB_norm_error (c z zRoot : K) {p : ℕ} (hp : 2 ≤ p)
    (h2 : (2 : K) ≠ 0) (hzRoot : zRoot ≠ 0) :
    ‖((bRemPoly c p).eval (z ^ 2) - 1) / (2 * zRoot) - mpaB c z p‖ =
      ‖mpaB c z p‖ * (‖mbOrbit c z (p - 1) - zRoot‖ / ‖zRoot‖) := by
  rw [srpc_mpaB_error c z zRoot hp h2 hzRoot, norm_mul, norm_div]

end MPAJumpNorm

end RmProofs
