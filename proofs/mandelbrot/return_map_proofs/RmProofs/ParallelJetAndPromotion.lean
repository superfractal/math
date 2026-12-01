/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RmProofs.ReturnMap

/-!
# Parallel Prefix Jet Composition (Theorem 2) and Hierarchical Promotion (Theorem 3)

Formalizes:
- **Theorem 2** (`chunkPoly_comp_add`, `chunkBRem_comp_add`, `trunc_chunkPoly_comp_add`,
  `trunc_two_chunkBRem_comp_add`):
  Exact chunk-jet semigroup composition and rescaled degree-2 `B_rem` propagation matching
  `MB2ReferenceGenerator::buildReturnMapPoly` (Parallel Prefix Jet Composition).
- **Theorem 3** (`rmPoly_mul_succ`, `bRemPoly_mul_succ`, `rmPoly_promote_scaled_step`,
  `trunc_two_promote_bRem_step`):
  Hierarchical Return-Map promotion `G_p → G_{m * p}` with cross-level rescaling and the exact
  two-stage degree-2 `B_rem` chain rule matching `MB2ReferenceGenerator::promoteReturnMapPoly`.
-/

namespace RmProofs

open Polynomial Finset

section ParallelPrefixJet

variable {R : Type*} [CommRing R]

/-- Chunk-local jet `Q(w)` starting at `(z₀, s)` (`Q_0(w) = z₀ + s * w`) for `k` steps. -/
noncomputable def chunkPoly (c z₀ s : R) : ℕ → R[X]
  | 0 => C z₀ + C s * X
  | k + 1 => (chunkPoly c z₀ s k) ^ 2 + C c

/-- Chunk-local parameter derivative `B_local(w)` along `chunkPoly c z₀ s`. -/
noncomputable def chunkBRem (c z₀ s : R) : ℕ → R[X]
  | 0 => 0
  | k + 1 => 2 * chunkPoly c z₀ s k * chunkBRem c z₀ s k + 1

@[simp]
theorem chunkPoly_coeff_zero (c z₀ s : R) (k : ℕ) :
    (chunkPoly c z₀ s k).coeff 0 = mbOrbit c z₀ k := by
  induction k with
  | zero => simp [chunkPoly]
  | succ k ih =>
    rw [chunkPoly, coeff_add, coeff_C_zero, sq, coeff_mul_zero', ih, ← sq, mbOrbit_succ]

theorem chunkPoly_eq_scaleX_rmPolyAux (c invS : R) (k : ℕ) :
    chunkPoly c c invS k = scaleX invS (rmPolyAux c k) := by
  induction k with
  | zero => simp [chunkPoly, rmPolyAux, scaleX]
  | succ k ih =>
    rw [chunkPoly, ih, rmPolyAux]
    unfold scaleX
    rw [add_comp, pow_comp, C_comp]

theorem chunkBRem_eq_scaleX_bRemPolyAux (c invS : R) (k : ℕ) :
    chunkBRem c c invS k = scaleX invS (bRemPolyAux c k) := by
  induction k with
  | zero => simp [chunkBRem, bRemPolyAux, scaleX]
  | succ k ih =>
    rw [chunkBRem, chunkPoly_eq_scaleX_rmPolyAux, ih, bRemPolyAux]
    unfold scaleX
    rw [two_mul, two_mul, add_mul, add_mul, add_comp, add_comp, mul_comp, one_comp]

/-- Displacement jet `Δ(u) = chunkPoly c z₀ s L - C z_L` has zero constant term. -/
noncomputable def chunkDelta (c z₀ s : R) (L : ℕ) : R[X] :=
  chunkPoly c z₀ s L - C (mbOrbit c z₀ L)

@[simp]
theorem chunkDelta_coeff_zero (c z₀ s : R) (L : ℕ) :
    (chunkDelta c z₀ s L).coeff 0 = 0 := by
  simp [chunkDelta]

/-- **Theorem 2a (Exact 2-chunk jet composition)**:
Composing chunk `2` (scaled by `s₁` with inverse `invS₁`) onto the rescaled displacement
`dScaled = C invS₁ * Δ₁` of chunk `1` reproduces the sequential jet over `L₁ + L₂` steps. -/
theorem chunkPoly_comp_add (c z₀ s₀ : R) {s₁ invS₁ : R} (hs : s₁ * invS₁ = 1) (L₁ L₂ : ℕ) :
    (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂).comp (C invS₁ * chunkDelta c z₀ s₀ L₁) =
      chunkPoly c z₀ s₀ (L₁ + L₂) := by
  induction L₂ with
  | zero =>
    rw [Nat.add_zero, chunkPoly, add_comp, C_comp, mul_comp, C_comp, X_comp,
        ← mul_assoc, ← C_mul, hs, map_one, one_mul, chunkDelta]
    ring
  | succ L₂ ih =>
    rw [← Nat.add_assoc, chunkPoly, chunkPoly, add_comp, pow_comp, C_comp, ih]

/-- **Theorem 2b (Exact 2-chunk `B_rem` composition)**:
Matches the chain rule `B_rem^{new} = invS₁ * Q₂'(dScaled) * B_rem^{(1)} + B_local₂(dScaled)`. -/
theorem chunkBRem_comp_add (c z₀ s₀ : R) {s₁ invS₁ : R} (hs : s₁ * invS₁ = 1) (L₁ L₂ : ℕ) :
    C invS₁ * (derivative (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂)).comp
        (C invS₁ * chunkDelta c z₀ s₀ L₁) * chunkBRem c z₀ s₀ L₁ +
      (chunkBRem c (mbOrbit c z₀ L₁) s₁ L₂).comp (C invS₁ * chunkDelta c z₀ s₀ L₁) =
      chunkBRem c z₀ s₀ (L₁ + L₂) := by
  set dScaled : R[X] := C invS₁ * chunkDelta c z₀ s₀ L₁
  induction L₂ with
  | zero =>
    rw [Nat.add_zero, chunkPoly, chunkBRem, zero_comp, add_zero]
    rw [derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X, mul_one, C_comp,
        ← C_mul, mul_comm invS₁ s₁, hs, map_one, one_mul]
  | succ L₂ ih =>
    rw [← Nat.add_assoc, chunkPoly, chunkBRem, chunkBRem]
    have hQ : (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂).comp dScaled = chunkPoly c z₀ s₀ (L₁ + L₂) :=
      chunkPoly_comp_add c z₀ s₀ hs L₁ L₂
    have hd :
        derivative ((chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂) ^ 2 + C c) =
          2 * chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂ *
            derivative (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂) := by
      rw [derivative_add, derivative_C, add_zero, sq, derivative_mul]
      ring
    rw [hd]
    have hcomp1 :
        (2 * chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂ *
            derivative (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂)).comp dScaled =
          2 * chunkPoly c z₀ s₀ (L₁ + L₂) *
            (derivative (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂)).comp dScaled := by
      rw [two_mul, two_mul, add_mul, add_mul, add_comp, mul_comp, hQ]
    have hcomp2 :
        (2 * chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂ *
            chunkBRem c (mbOrbit c z₀ L₁) s₁ L₂ + 1).comp dScaled =
          2 * chunkPoly c z₀ s₀ (L₁ + L₂) *
            (chunkBRem c (mbOrbit c z₀ L₁) s₁ L₂).comp dScaled + 1 := by
      rw [two_mul, two_mul, add_mul, add_mul, add_comp, add_comp, mul_comp, one_comp, hQ]
    rw [hcomp1, hcomp2, ← ih]
    ring

/-- **Theorem 2c (Truncated `mod u^(d+1)` chunk composition)**:
Truncating each chunk jet to degree `d` before composing preserves exactness modulo `u^(d+1)`. -/
theorem trunc_chunkPoly_comp_add (c z₀ s₀ : R) {s₁ invS₁ : R} (hs : s₁ * invS₁ = 1)
    (d L₁ L₂ : ℕ) :
    trunc d ((trunc d (chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂)).comp
        (C invS₁ * trunc d (chunkDelta c z₀ s₀ L₁))) =
      trunc d (chunkPoly c z₀ s₀ (L₁ + L₂)) := by
  have hd0 : (C invS₁ * trunc d (chunkDelta c z₀ s₀ L₁)).coeff 0 = 0 := by
    simp [coeff_trunc]
  have htr :
      trunc d (C invS₁ * trunc d (chunkDelta c z₀ s₀ L₁)) =
        trunc d (C invS₁ * chunkDelta c z₀ s₀ L₁) := by
    rw [trunc_C_mul, trunc_C_mul, trunc_trunc]
  rw [trunc_comp_congr_of_coeff_zero hd0 (trunc_trunc d _) htr, chunkPoly_comp_add c z₀ s₀ hs]

/-- **Theorem 2d (Exact degree-2 `B_rem` chunk composition coefficients)**:
Matches `MB2ReferenceGenerator.hpp` lines 1024–1040 term-for-term (`phiP0..2`, `bLoc0..2`,
`newB0..2`). -/
theorem trunc_two_chunkBRem_comp_add (c z₀ s₀ : R) {s₁ invS₁ : R} (hs : s₁ * invS₁ = 1)
    (L₁ L₂ : ℕ) :
    let Q₂ := chunkPoly c (mbOrbit c z₀ L₁) s₁ L₂
    let dScaled := C invS₁ * chunkDelta c z₀ s₀ L₁
    let bOld := chunkBRem c z₀ s₀ L₁
    let bLoc := chunkBRem c (mbOrbit c z₀ L₁) s₁ L₂
    let d₁ := dScaled.coeff 1
    let d₂ := dScaled.coeff 2
    let q₁ := Q₂.coeff 1
    let q₂ := Q₂.coeff 2
    let q₃ := Q₂.coeff 3
    let phiP0 := invS₁ * q₁
    let phiP1 := invS₁ * (2 * q₂ * d₁)
    let phiP2 := invS₁ * (2 * q₂ * d₂ + 3 * q₃ * d₁ ^ 2)
    let bL0 := bLoc.coeff 0
    let bL1 := bLoc.coeff 1 * d₁
    let bL2 := bLoc.coeff 1 * d₂ + bLoc.coeff 2 * d₁ ^ 2
    let newB0 := phiP0 * bOld.coeff 0 + bL0
    let newB1 := phiP0 * bOld.coeff 1 + phiP1 * bOld.coeff 0 + bL1
    let newB2 := phiP0 * bOld.coeff 2 + phiP1 * bOld.coeff 1 + phiP2 * bOld.coeff 0 + bL2
    trunc 2 (chunkBRem c z₀ s₀ (L₁ + L₂)) = quadPoly newB0 newB1 newB2 := by
  intro Q₂ dScaled bOld bLoc d₁ d₂ q₁ q₂ q₃ phiP0 phiP1 phiP2 bL0 bL1 bL2 newB0 newB1 newB2
  rw [← chunkBRem_comp_add c z₀ s₀ hs L₁ L₂, trunc_add]
  have hd0 : dScaled.coeff 0 = 0 := by simp [dScaled]
  have hQ' :
      trunc 2 ((derivative Q₂).comp dScaled) =
        quadPoly q₁ (2 * q₂ * d₁) (2 * q₂ * d₂ + 3 * q₃ * d₁ ^ 2) := by
    rw [trunc_two_comp_zeroConst (derivative Q₂) dScaled hd0]
    simp only [coeff_derivative, quadPoly_eq_iff, q₁, q₂, q₃, d₁, d₂]
    refine ⟨by simp, by push_cast; ring, by push_cast; ring⟩
  have hPhiP :
      trunc 2 (C invS₁ * (derivative Q₂).comp dScaled) = quadPoly phiP0 phiP1 phiP2 := by
    rw [trunc_C_mul, hQ', C_mul_quadPoly]
  have hBLoc : trunc 2 (bLoc.comp dScaled) = quadPoly bL0 bL1 bL2 :=
    trunc_two_comp_zeroConst bLoc dScaled hd0
  rw [← trunc_mul_trunc 2 (C invS₁ * (derivative Q₂).comp dScaled) bOld, hPhiP,
      trunc_two_eq_quadPoly bOld, trunc_two_quadPoly_mul, hBLoc, quadPoly_add, quadPoly_eq_iff]
  refine ⟨by ring, by ring, by ring⟩

end ParallelPrefixJet

section HierarchicalPromotion

variable {R : Type*} [CommRing R]

/-- Iterating `P ↦ P^2 + C c` on polynomials `k` times. -/
noncomputable def polyIter (c : R) (k : ℕ) (P : R[X]) : R[X] :=
  (fun Q : R[X] ↦ Q ^ 2 + C c)^[k] P

/-- Parameter-derivative recurrence along `polyIter c`:
`bRemIter c 0 P B = B`, `bRemIter c (k+1) P B = 2 * polyIter c k P * bRemIter c k P B + 1`. -/
noncomputable def bRemIter (c : R) : ℕ → R[X] → R[X] → R[X]
  | 0, _, B => B
  | k + 1, P, B => 2 * polyIter c k P * bRemIter c k P B + 1

theorem polyIter_succ (c : R) (k : ℕ) (P : R[X]) :
    polyIter c (k + 1) P = (polyIter c k P) ^ 2 + C c := by
  simp [polyIter, Function.iterate_succ_apply']

theorem polyIter_add (c : R) (m n : ℕ) (P : R[X]) :
    polyIter c (m + n) P = polyIter c n (polyIter c m P) := by
  rw [polyIter, polyIter, polyIter, Nat.add_comm m n, Function.iterate_add_apply]

theorem rmPolyAux_eq_polyIter (c : R) (k : ℕ) :
    rmPolyAux c k = polyIter c k (C c + X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rmPolyAux, ih, polyIter_succ]

theorem bRemPolyAux_eq_bRemIter (c : R) (k : ℕ) :
    bRemPolyAux c k = bRemIter c k (C c + X) 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bRemPolyAux, bRemIter, ih, rmPolyAux_eq_polyIter]

theorem bRemIter_add (c : R) (m n : ℕ) (P B : R[X]) :
    bRemIter c (m + n) P B = bRemIter c n (polyIter c m P) (bRemIter c m P B) := by
  induction n with
  | zero => simp [bRemIter]
  | succ n ih =>
    rw [← Nat.add_assoc, bRemIter, bRemIter, ih, polyIter_add]

theorem rmPolyAux_comp_sq (c : R) (k : ℕ) (Q : R[X]) :
    (rmPolyAux c k).comp (Q ^ 2) = polyIter c (k + 1) Q := by
  induction k with
  | zero =>
    rw [rmPolyAux, add_comp, C_comp, X_comp, polyIter_succ, polyIter, Function.iterate_zero_apply,
        add_comm]
  | succ k ih =>
    rw [rmPolyAux, add_comp, pow_comp, C_comp, ih, ← polyIter_succ]

/-- **Theorem 3a (Exact macro-step hierarchical promotion recurrence)**:
For any `p ≥ 1` and `m ≥ 1`, `G_{p * (m + 1)}(u) = G_p(G_{p * m}(u)^2)`. -/
theorem rmPoly_mul_succ (c : R) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    rmPoly c (p * (m + 1)) = (rmPoly c p).comp ((rmPoly c (p * m)) ^ 2) := by
  rw [rmPoly, rmPoly, rmPoly, rmPolyAux_comp_sq, rmPolyAux_eq_polyIter, rmPolyAux_eq_polyIter,
      ← polyIter_add]
  have hlen : p * m - 1 + (p - 1 + 1) = p * (m + 1) - 1 := by
    have hpm : 1 ≤ p * m := Nat.mul_pos hp hm
    have hmul : p * (m + 1) = p * m + p := Nat.mul_succ p m
    omega
  rw [hlen]

/-- **Theorem 3b (Parent-to-child rescaled macro-step identity)**:
If `P_parent(w) = scaleX invSp (rmPoly c p)` with `sp * invSp = 1`, then evaluating `P_parent` at
`uTilde = C sp * Q^2` equals `(rmPoly c p).comp (Q^2)` (matching `advanceJetOnce` in
`promoteReturnMapPoly`). -/
theorem rmPoly_promote_scaled_step (c : R) {sp invSp : R} (hsp : sp * invSp = 1)
    (p : ℕ) (Q : R[X]) :
    (scaleX invSp (rmPoly c p)).comp (C sp * Q ^ 2) = (rmPoly c p).comp (Q ^ 2) := by
  unfold scaleX
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_comm invSp sp, hsp,
      map_one, one_mul]

/-- Truncated macro-step jet propagation matches `trunc d (scaleX invSc (rmPoly c (p * m)))`. -/
noncomputable def promoteJetAux (F : R[X]) (sp : R) (d : ℕ) (Q₀ : R[X]) : ℕ → R[X]
  | 0 => trunc d Q₀
  | k + 1 => trunc d (F.comp (C sp * trunc d ((promoteJetAux F sp d Q₀ k) ^ 2)))

theorem promoteJetAux_eq (c : R) {sp invSp invDelta invSc : R}
    (hsp : sp * invSp = 1) (hscale : invSp * invDelta = invSc)
    (d : ℕ) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    promoteJetAux (scaleX invSp (rmPoly c p)) sp d
        (scaleX invDelta (scaleX invSp (rmPoly c p))) k =
      trunc d (scaleX invSc (rmPoly c (p * (k + 1)))) := by
  induction k with
  | zero =>
    simp [promoteJetAux, scaleX_scaleX, hscale]
  | succ k ih =>
    rw [promoteJetAux, ih]
    have htr :
        trunc d (C sp * trunc d ((trunc d (scaleX invSc (rmPoly c (p * (k + 1))))) ^ 2)) =
          trunc d (C sp * (scaleX invSc (rmPoly c (p * (k + 1)))) ^ 2) := by
      rw [trunc_C_mul, trunc_C_mul, trunc_trunc, trunc_pow_trunc]
    rw [trunc_comp_right_congr _ htr, rmPoly_promote_scaled_step c hsp p,
        rmPoly_mul_succ c hp (Nat.succ_pos k)]
    unfold scaleX
    rw [comp_assoc, pow_comp]

theorem bRemPolyAux_macro_step (c : R) (k : ℕ) (Q B : R[X]) :
    (derivative (rmPolyAux c k)).comp (Q ^ 2) * (2 * Q * B + 1) +
      (bRemPolyAux c k).comp (Q ^ 2) =
      bRemIter c (k + 1) Q B := by
  induction k with
  | zero =>
    rw [rmPolyAux, bRemPolyAux, bRemIter, bRemIter, polyIter, Function.iterate_zero_apply]
    simp
  | succ k ih =>
    rw [rmPolyAux, bRemPolyAux, bRemIter, ← ih]
    have hQ : (rmPolyAux c k).comp (Q ^ 2) = polyIter c (k + 1) Q := rmPolyAux_comp_sq c k Q
    have hd :
        derivative ((rmPolyAux c k) ^ 2 + C c) =
          2 * rmPolyAux c k * derivative (rmPolyAux c k) := by
      rw [derivative_add, derivative_C, add_zero, sq, derivative_mul]
      ring
    rw [hd]
    have hc1 :
        (2 * rmPolyAux c k * derivative (rmPolyAux c k)).comp (Q ^ 2) =
          2 * polyIter c (k + 1) Q * (derivative (rmPolyAux c k)).comp (Q ^ 2) := by
      rw [two_mul, two_mul, add_mul, add_mul, add_comp, mul_comp, hQ]
    have hc2 :
        (2 * rmPolyAux c k * bRemPolyAux c k + 1).comp (Q ^ 2) =
          2 * polyIter c (k + 1) Q * (bRemPolyAux c k).comp (Q ^ 2) + 1 := by
      rw [two_mul, two_mul, add_mul, add_mul, add_comp, add_comp, mul_comp, one_comp, hQ]
    rw [hc1, hc2]
    ring

/-- **Theorem 3c (Exact macro-step `B_rem` two-stage chain rule)**:
For any `p ≥ 1` and `m ≥ 1`, `B_rem,{p(m+1)}(u)` decomposes as
`G'_p(G_{pm}(u)^2) * (2 * G_{pm}(u) * B_rem,{pm}(u) + 1) + B_rem,p(G_{pm}(u)^2)`. -/
theorem bRemPoly_mul_succ (c : R) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    bRemPoly c (p * (m + 1)) =
      (derivative (rmPoly c p)).comp ((rmPoly c (p * m)) ^ 2) *
        (2 * rmPoly c (p * m) * bRemPoly c (p * m) + 1) +
      (bRemPoly c p).comp ((rmPoly c (p * m)) ^ 2) := by
  rw [bRemPoly, bRemPoly, bRemPoly, rmPoly, rmPoly, bRemPolyAux_macro_step,
      bRemPolyAux_eq_bRemIter, bRemPolyAux_eq_bRemIter, rmPolyAux_eq_polyIter, ← bRemIter_add]
  have hlen : p * m - 1 + (p - 1 + 1) = p * (m + 1) - 1 := by
    have hpm : 1 ≤ p * m := Nat.mul_pos hp hm
    have hmul : p * (m + 1) = p * m + p := Nat.mul_succ p m
    omega
  rw [hlen]

end HierarchicalPromotion

section HierarchicalPromotionDegree2

variable {K : Type*} [Field K]

/-- Third-derivative identity connecting `∑ choose k 2 * (F').coeff k * u₀^(k-2)` to
`(1/2) * F'''(u₀)`. -/
theorem sum_choose_two_derivative_eq_half_deriv3 (F : K[X]) (u₀ : K) (h2 : (2 : K) ≠ 0) :
    (∑ k ∈ range ((derivative F).natDegree + 1),
        (Nat.choose k 2 : K) * (derivative F).coeff k * u₀ ^ (k - 2)) =
      (2 : K)⁻¹ * (derivative (derivative (derivative F))).eval u₀ := by
  have hmul2 :
      (2 : K) * (∑ k ∈ range ((derivative F).natDegree + 1),
          (Nat.choose k 2 : K) * (derivative F).coeff k * u₀ ^ (k - 2)) =
        (derivative (derivative (derivative F))).eval u₀ := by
    rw [Finset.mul_sum]
    set G := derivative F
    have hG3 :
        (derivative (derivative G)).eval u₀ =
          ∑ k ∈ range (G.natDegree + 1),
            G.coeff k * ((k : K) * ((k - 1 : ℕ) : K) * u₀ ^ (k - 2)) := by
      conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
      rw [map_sum, map_sum, eval_finset_sum']
      apply Finset.sum_congr rfl
      intro k _
      rw [derivative_C_mul, derivative_X_pow, derivative_C_mul, derivative_C_mul, derivative_X_pow,
          eval_mul, eval_C, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub]
      ring
    rw [hG3]
    apply Finset.sum_congr rfl
    intro k _
    have hchoose : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hchooseK : (2 : K) * (Nat.choose k 2 : K) = (k : K) * ((k - 1 : ℕ) : K) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hchoose
    calc (2 : K) * ((Nat.choose k 2 : K) * G.coeff k * u₀ ^ (k - 2))
        = G.coeff k * (((2 : K) * (Nat.choose k 2 : K)) * u₀ ^ (k - 2)) := by ring
      _ = G.coeff k * ((k : K) * ((k - 1 : ℕ) : K) * u₀ ^ (k - 2)) := by rw [hchooseK]
  rw [← hmul2, inv_mul_cancel_left₀ h2]

/-- **Theorem 3d (Exact degree-2 `B_rem` promotion step)**:
Verifies `MB2ReferenceGenerator.hpp` lines 1311–1355 (`b1_0..2`, `gp0..2`, `brAt0..2`, and
`bRem[0..2]`) term-for-term modulo `uTilde^3` for any parent polynomial `F = scaleX invSp G_p`
and degree-2 parent `B_rem` polynomial `brP = quadPoly br0 br1 br2`. -/
theorem trunc_two_promote_bRem_step {sp invSp : K} (hsp : sp * invSp = 1) (h2 : (2 : K) ≠ 0)
    (G_p : K[X]) (br0 br1 br2 : K) (Q B : K[X]) :
    let F := scaleX invSp G_p
    let U := C sp * Q ^ 2
    let u₀ := U.coeff 0
    let u₁ := U.coeff 1
    let u₂ := U.coeff 2
    let q₀ := Q.coeff 0
    let q₁ := Q.coeff 1
    let q₂ := Q.coeff 2
    let b₀ := B.coeff 0
    let b₁ := B.coeff 1
    let b₂ := B.coeff 2
    let b1_0 := 2 * (q₀ * b₀) + 1
    let b1_1 := 2 * (q₀ * b₁ + q₁ * b₀)
    let b1_2 := 2 * (q₀ * b₂ + q₁ * b₁ + q₂ * b₀)
    let pD1 := (derivative F).eval u₀
    let pD2 := (derivative (derivative F)).eval u₀
    let pD3 := (derivative (derivative (derivative F))).eval u₀
    let gp0 := sp * pD1
    let gp1 := sp * (pD2 * u₁)
    let gp2 := sp * (pD2 * u₂ + (2 : K)⁻¹ * pD3 * u₁ ^ 2)
    let brAt0 := br0 + u₀ * (br1 + u₀ * br2)
    let brAt1 := (br1 + 2 * br2 * u₀) * u₁
    let brAt2 := (br1 + 2 * br2 * u₀) * u₂ + br2 * u₁ ^ 2
    trunc 2 ((derivative G_p).comp (Q ^ 2) * (2 * Q * B + 1) +
        (quadPoly br0 br1 br2).comp U) =
      quadPoly
        (gp0 * b1_0 + brAt0)
        (gp0 * b1_1 + gp1 * b1_0 + brAt1)
        (gp0 * b1_2 + gp1 * b1_1 + gp2 * b1_0 + brAt2) := by
  intro F U u₀ u₁ u₂ q₀ q₁ q₂ b₀ b₁ b₂ b1_0 b1_1 b1_2 pD1 pD2 pD3 gp0 gp1 gp2 brAt0 brAt1 brAt2
  have hGp' : (derivative G_p).comp (Q ^ 2) = C sp * (derivative F).comp U := by
    have hder : derivative F = C invSp * scaleX invSp (derivative G_p) :=
      derivative_scaleX invSp G_p
    rw [hder, mul_comp, C_comp, ← mul_assoc, ← C_mul, hsp, map_one, one_mul]
    unfold scaleX
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_comm invSp sp, hsp,
        map_one, one_mul]
  rw [hGp', trunc_add, ← trunc_mul_trunc 2 (C sp * (derivative F).comp U) (2 * Q * B + 1)]
  have hgp : trunc 2 (C sp * (derivative F).comp U) = quadPoly gp0 gp1 gp2 := by
    rw [trunc_C_mul, trunc_two_comp_eq_taylor (derivative F) U,
        sum_choose_two_derivative_eq_half_deriv3 F u₀ h2, C_mul_quadPoly]
  have hb1 : trunc 2 (2 * Q * B + 1) = quadPoly b1_0 b1_1 b1_2 := by
    rw [trunc_add, trunc_one, ← trunc_mul_trunc 2 (2 * Q) B,
        trunc_two_eq_quadPoly (2 * Q), trunc_two_eq_quadPoly B, trunc_two_quadPoly_mul]
    have h2Q0 : (2 * Q).coeff 0 = 2 * q₀ := by rw [two_mul, coeff_add, two_mul]
    have h2Q1 : (2 * Q).coeff 1 = 2 * q₁ := by rw [two_mul, coeff_add, two_mul]
    have h2Q2 : (2 * Q).coeff 2 = 2 * q₂ := by rw [two_mul, coeff_add, two_mul]
    rw [h2Q0, h2Q1, h2Q2]
    have h1 : (1 : K[X]) = quadPoly 1 0 0 := by simp [quadPoly]
    rw [h1, quadPoly_add, quadPoly_eq_iff]
    refine ⟨by ring, by ring, by ring⟩
  have hbr : trunc 2 ((quadPoly br0 br1 br2).comp U) = quadPoly brAt0 brAt1 brAt2 := by
    rw [← trunc_comp_right_congr _ (trunc_trunc 2 U), trunc_two_eq_quadPoly U]
    have hU2 :
        (quadPoly br0 br1 br2).comp (quadPoly u₀ u₁ u₂) =
          C br0 + C br1 * quadPoly u₀ u₁ u₂ + C br2 * (quadPoly u₀ u₁ u₂) ^ 2 := by
      simp [quadPoly]
    rw [hU2, trunc_add, trunc_add, trunc_C, trunc_C_mul, trunc_C_mul,
        show trunc 2 (quadPoly u₀ u₁ u₂) = quadPoly u₀ u₁ u₂ by
          rw [trunc_two_eq_quadPoly]; simp,
        sq, trunc_two_quadPoly_mul, C_mul_quadPoly, C_mul_quadPoly,
        show C br0 = quadPoly br0 0 0 by simp [quadPoly],
        quadPoly_add, quadPoly_add, quadPoly_eq_iff]
    refine ⟨by ring, by ring, by ring⟩
  rw [hgp, hb1, trunc_two_quadPoly_mul, hbr, quadPoly_add, quadPoly_eq_iff]
  refine ⟨by ring, by ring, by ring⟩

end HierarchicalPromotionDegree2

end RmProofs
