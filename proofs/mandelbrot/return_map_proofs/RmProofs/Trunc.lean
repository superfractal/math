/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Truncated Polynomial Arithmetic Modulo `X ^ (d + 1)`

Provides `RmProofs.trunc d P`, keeping terms of degree `≤ d` of a polynomial `P : R[X]`, together
with ring-congruence, scaling, degree-2 quadratic jet (`quadPoly`), and composition-truncation
lemmas used across the Return-Map Series Skip formalization.
-/

namespace RmProofs

open Polynomial Finset

section Trunc

variable {R : Type*} [CommRing R]

/-- Coefficient of a finite sum of polynomials. -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Evaluation of a finite sum of polynomials. -/
theorem eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

/-- Explicit degree-0 product coefficient. -/
theorem coeff_mul_zero' (P Q : R[X]) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 :=
  mul_coeff_zero P Q

/-- Explicit degree-1 product coefficient. -/
theorem coeff_mul_one' (P Q : R[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- Explicit degree-2 product coefficient. -/
theorem coeff_mul_two' (P Q : R[X]) :
    (P * Q).coeff 2 =
      P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- Truncate a polynomial `P` to degree at most `d`, i.e., `P mod X ^ (d + 1)`. -/
noncomputable def trunc (d : ℕ) (P : R[X]) : R[X] :=
  ∑ k ∈ range (d + 1), monomial k (P.coeff k)

@[simp]
theorem coeff_trunc (d : ℕ) (P : R[X]) (n : ℕ) :
    (trunc d P).coeff n = if n ≤ d then P.coeff n else 0 := by
  unfold trunc
  rw [coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hn : n ≤ d
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [hkn]
    · intro hmem
      exact False.elim (hmem (mem_range.mpr (Nat.lt_succ_of_le hn)))
  · simp only [hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    have hkn : k ≠ n := fun h ↦ hn (h ▸ Nat.le_of_lt_succ hk)
    simp [hkn]

theorem coeff_trunc_of_le {d n : ℕ} (P : R[X]) (h : n ≤ d) :
    (trunc d P).coeff n = P.coeff n := by
  simp [coeff_trunc, h]

theorem coeff_trunc_of_gt {d n : ℕ} (P : R[X]) (h : d < n) :
    (trunc d P).coeff n = 0 := by
  have h' : ¬n ≤ d := not_le.mpr h
  simp [coeff_trunc, h']

theorem trunc_eq_iff (d : ℕ) (P Q : R[X]) :
    trunc d P = trunc d Q ↔ ∀ n ≤ d, P.coeff n = Q.coeff n := by
  constructor
  · intro h n hn
    have h' := congrArg (fun f ↦ f.coeff n) h
    simpa [coeff_trunc, hn] using h'
  · intro h
    ext n
    by_cases hn : n ≤ d
    · simp [coeff_trunc, hn, h n hn]
    · simp [coeff_trunc, hn]

@[simp]
theorem trunc_zero (d : ℕ) : trunc d (0 : R[X]) = 0 := by
  ext n
  simp [coeff_trunc]

@[simp]
theorem trunc_C (d : ℕ) (a : R) : trunc d (C a) = C a := by
  ext n
  cases n with
  | zero => simp [coeff_trunc]
  | succ k => simp [coeff_trunc]

@[simp]
theorem trunc_one (d : ℕ) : trunc d (1 : R[X]) = 1 := by
  simpa using trunc_C (R := R) d 1

theorem trunc_add (d : ℕ) (P Q : R[X]) :
    trunc d (P + Q) = trunc d P + trunc d Q := by
  ext n
  by_cases hn : n ≤ d <;> simp [coeff_trunc, hn]

theorem trunc_sub (d : ℕ) (P Q : R[X]) :
    trunc d (P - Q) = trunc d P - trunc d Q := by
  ext n
  by_cases hn : n ≤ d <;> simp [coeff_trunc, hn]

theorem trunc_neg (d : ℕ) (P : R[X]) :
    trunc d (-P) = -trunc d P := by
  ext n
  by_cases hn : n ≤ d <;> simp [coeff_trunc, hn]

theorem trunc_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → R[X]) :
    trunc d (∑ i ∈ s, f i) = ∑ i ∈ s, trunc d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, trunc_add, ih]

theorem trunc_C_mul (d : ℕ) (a : R) (P : R[X]) :
    trunc d (C a * P) = C a * trunc d P := by
  ext n
  by_cases hn : n ≤ d <;> simp [coeff_trunc, hn]

theorem trunc_trunc_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (P : R[X]) :
    trunc d₁ (trunc d₂ P) = trunc d₁ P := by
  ext n
  by_cases hn : n ≤ d₁
  · have hn2 : n ≤ d₂ := le_trans hn h
    simp [coeff_trunc, hn, hn2]
  · simp [coeff_trunc, hn]

@[simp]
theorem trunc_trunc (d : ℕ) (P : R[X]) :
    trunc d (trunc d P) = trunc d P :=
  trunc_trunc_of_le (le_refl d) P

theorem trunc_eq_self_of_natDegree_le {d : ℕ} {P : R[X]} (h : P.natDegree ≤ d) :
    trunc d P = P := by
  ext n
  by_cases hn : n ≤ d
  · simp [coeff_trunc, hn]
  · simp only [coeff_trunc, hn, ↓reduceIte]
    symm
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (not_le.mp hn))

theorem natDegree_trunc_le (d : ℕ) (P : R[X]) : (trunc d P).natDegree ≤ d := by
  refine natDegree_le_of_degree_le ?_
  rw [degree_le_iff_coeff_zero]
  intro n hn
  exact coeff_trunc_of_gt P (WithBot.coe_lt_coe.mp hn)

theorem trunc_mul_congr {d : ℕ} {P₁ P₂ Q₁ Q₂ : R[X]}
    (hP : trunc d P₁ = trunc d P₂) (hQ : trunc d Q₁ = trunc d Q₂) :
    trunc d (P₁ * Q₁) = trunc d (P₂ * Q₂) := by
  rw [trunc_eq_iff] at hP hQ ⊢
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have h1 : x.1 ≤ d := le_trans (by omega) hn
  have h2 : x.2 ≤ d := le_trans (by omega) hn
  rw [hP x.1 h1, hQ x.2 h2]

theorem trunc_mul_trunc (d : ℕ) (P Q : R[X]) :
    trunc d (trunc d P * trunc d Q) = trunc d (P * Q) :=
  trunc_mul_congr (trunc_trunc d P) (trunc_trunc d Q)

theorem trunc_mul_left (d : ℕ) (P Q : R[X]) :
    trunc d (trunc d P * Q) = trunc d (P * Q) :=
  trunc_mul_congr (trunc_trunc d P) rfl

theorem trunc_mul_right (d : ℕ) (P Q : R[X]) :
    trunc d (P * trunc d Q) = trunc d (P * Q) :=
  trunc_mul_congr rfl (trunc_trunc d Q)

theorem trunc_pow_congr {d : ℕ} {P Q : R[X]} (h : trunc d P = trunc d Q) (k : ℕ) :
    trunc d (P ^ k) = trunc d (Q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact trunc_mul_congr ih h

theorem trunc_pow_trunc (d : ℕ) (P : R[X]) (k : ℕ) :
    trunc d (trunc d P ^ k) = trunc d (P ^ k) :=
  trunc_pow_congr (trunc_trunc d P) k

/-- If `G.coeff 0 = 0`, then `(G ^ k).coeff n = 0` whenever `n < k`. -/
theorem coeff_pow_eq_zero_of_lt {G : R[X]} (hG : G.coeff 0 = 0) :
    ∀ {k n : ℕ}, n < k → (G ^ k).coeff n = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hG, mul_zero]
    · have hx1 : x.1 < k := by omega
      rw [coeff_pow_eq_zero_of_lt hG hx1, zero_mul]

/-- If `P` vanishes below `a` and `Q` vanishes below `b`, then `P * Q` vanishes below `a + b`. -/
theorem coeff_mul_eq_zero_of_lt {P Q : R[X]} {a b : ℕ}
    (hP : ∀ i < a, P.coeff i = 0) (hQ : ∀ j < b, Q.coeff j = 0)
    {n : ℕ} (hn : n < a + b) : (P * Q).coeff n = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 < a
  · rw [hP x.1 h1, zero_mul]
  · have h2 : x.2 < b := by omega
    rw [hQ x.2 h2, mul_zero]

/-- If `Q` vanishes below `b`, then `trunc d (P * Q)` only depends on `trunc (d - b) P`. -/
theorem trunc_mul_left_of_vanish {d b : ℕ} {P₁ P₂ Q : R[X]}
    (hQ : ∀ j < b, Q.coeff j = 0) (hP : trunc (d - b) P₁ = trunc (d - b) P₂) :
    trunc d (P₁ * Q) = trunc d (P₂ * Q) := by
  rw [trunc_eq_iff] at hP ⊢
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h2 : x.2 < b
  · rw [hQ x.2 h2, mul_zero, mul_zero]
  · have h1 : x.1 ≤ d - b := by omega
    rw [hP x.1 h1]

theorem trunc_comp_right_congr {d : ℕ} (F : R[X]) {G₁ G₂ : R[X]}
    (hG : trunc d G₁ = trunc d G₂) :
    trunc d (F.comp G₁) = trunc d (F.comp G₂) := by
  induction F using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, add_comp, trunc_add, trunc_add, ihP, ihQ]
  | monomial k a =>
    rw [monomial_comp, monomial_comp, trunc_C_mul, trunc_C_mul, trunc_pow_congr hG k]

theorem trunc_comp_left_of_coeff_zero {d : ℕ} {F₁ F₂ G : R[X]}
    (hG : G.coeff 0 = 0) (hF : trunc d F₁ = trunc d F₂) :
    trunc d (F₁.comp G) = trunc d (F₂.comp G) := by
  have hcomp : ∀ F : R[X], trunc d (F.comp G) = trunc d ((trunc d F).comp G) := by
    intro F
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, trunc_sum, trunc_sum, Polynomial.sum_comp, trunc_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ≤ d
    · have htr : trunc d (C (F.coeff i) * X ^ i) = C (F.coeff i) * X ^ i := by
        apply trunc_eq_self_of_natDegree_le
        calc (C (F.coeff i) * X ^ i).natDegree
            ≤ (C (F.coeff i)).natDegree + (X ^ i : R[X]).natDegree := natDegree_mul_le
          _ ≤ 0 + i := Nat.add_le_add (by simp) (natDegree_X_pow_le i)
          _ = i := zero_add i
          _ ≤ d := hi
      rw [htr]
    · have htr : trunc d (C (F.coeff i) * X ^ i) = 0 := by
        ext n
        by_cases hn : n ≤ d
        · have hne : n ≠ i := by omega
          simp [coeff_trunc, hn, hne]
        · simp [coeff_trunc, hn]
      rw [htr, zero_comp, trunc_zero]
      ext n
      by_cases hn : n ≤ d
      · rw [coeff_trunc_of_le _ hn, mul_comp, C_comp, X_pow_comp, coeff_C_mul,
            coeff_pow_eq_zero_of_lt hG (by omega), mul_zero, coeff_zero]
      · rw [coeff_trunc_of_gt _ (not_le.mp hn), coeff_zero]
  rw [hcomp F₁, hcomp F₂, hF]

theorem trunc_comp_congr_of_coeff_zero {d : ℕ} {F₁ F₂ G₁ G₂ : R[X]}
    (hG₁ : G₁.coeff 0 = 0) (hF : trunc d F₁ = trunc d F₂) (hG : trunc d G₁ = trunc d G₂) :
    trunc d (F₁.comp G₁) = trunc d (F₂.comp G₂) := by
  calc trunc d (F₁.comp G₁)
      = trunc d (F₂.comp G₁) := trunc_comp_left_of_coeff_zero hG₁ hF
    _ = trunc d (F₂.comp G₂) := trunc_comp_right_congr F₂ hG

/-- Variable rescaling `P(s * X)` corresponding to `u = S⁻¹ * uTilde` in Return-Map Series Skip. -/
noncomputable def scaleX (s : R) (P : R[X]) : R[X] :=
  P.comp (C s * X)

@[simp]
theorem coeff_scaleX (s : R) (P : R[X]) (n : ℕ) :
    (scaleX s P).coeff n = P.coeff n * s ^ n := by
  unfold scaleX
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, coeff_add, coeff_add, ihP, ihQ, add_mul]
  | monomial k a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
        coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [Ne.symm h]

theorem eval_scaleX (s : R) (P : R[X]) (x : R) :
    (scaleX s P).eval x = P.eval (s * x) := by
  simp [scaleX, eval_comp]

theorem scaleX_scaleX (s₁ s₂ : R) (P : R[X]) :
    scaleX s₂ (scaleX s₁ P) = scaleX (s₁ * s₂) P := by
  ext n
  simp [coeff_scaleX, mul_pow]
  ring

@[simp]
theorem scaleX_one (P : R[X]) : scaleX 1 P = P := by
  ext n
  simp [coeff_scaleX]

theorem trunc_scaleX (d : ℕ) (s : R) (P : R[X]) :
    trunc d (scaleX s P) = scaleX s (trunc d P) := by
  ext n
  by_cases hn : n ≤ d <;> simp [coeff_trunc, coeff_scaleX, hn]

theorem derivative_scaleX (s : R) (P : R[X]) :
    derivative (scaleX s P) = C s * scaleX s (derivative P) := by
  unfold scaleX
  rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, mul_comm]

theorem eval_derivative_scaleX (s : R) (P : R[X]) (x : R) :
    (derivative (scaleX s P)).eval x = s * (derivative P).eval (s * x) := by
  rw [derivative_scaleX, eval_mul, eval_C, eval_scaleX]

/-- Recovering `P'(u)` from the rescaled derivative `(scaleX invS P)'(uTilde)` via `S = invS⁻¹`. -/
theorem eval_derivative_from_scaled {s invS : R} (h : s * invS = 1) (P : R[X]) (uTilde : R) :
    (derivative P).eval (invS * uTilde) = s * (derivative (scaleX invS P)).eval uTilde := by
  rw [eval_derivative_scaleX, ← mul_assoc, h, one_mul]

/-- Explicit degree-2 jet `a₀ + a₁ X + a₂ X²`. -/
noncomputable def quadPoly (a₀ a₁ a₂ : R) : R[X] :=
  C a₀ + C a₁ * X + C a₂ * X ^ 2

@[simp]
theorem coeff_quadPoly_zero (a₀ a₁ a₂ : R) : (quadPoly a₀ a₁ a₂).coeff 0 = a₀ := by
  simp [quadPoly]

@[simp]
theorem coeff_quadPoly_one (a₀ a₁ a₂ : R) : (quadPoly a₀ a₁ a₂).coeff 1 = a₁ := by
  simp [quadPoly]

@[simp]
theorem coeff_quadPoly_two (a₀ a₁ a₂ : R) : (quadPoly a₀ a₁ a₂).coeff 2 = a₂ := by
  simp [quadPoly]

@[simp]
theorem coeff_quadPoly_add_three (a₀ a₁ a₂ : R) (n : ℕ) :
    (quadPoly a₀ a₁ a₂).coeff (n + 3) = 0 := by
  rw [quadPoly, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have h2 : n + 3 ≠ 2 := by omega
  simp [h2]

theorem trunc_two_eq_quadPoly (P : R[X]) :
    trunc 2 P = quadPoly (P.coeff 0) (P.coeff 1) (P.coeff 2) := by
  ext n
  match n with
  | 0 => simp [coeff_trunc]
  | 1 => simp [coeff_trunc]
  | 2 => simp [coeff_trunc]
  | n + 3 =>
    rw [coeff_trunc_of_gt _ (by omega), coeff_quadPoly_add_three]

theorem quadPoly_eq_iff {a₀ a₁ a₂ b₀ b₁ b₂ : R} :
    quadPoly a₀ a₁ a₂ = quadPoly b₀ b₁ b₂ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun p ↦ p.coeff 0) h
    · simpa using congrArg (fun p ↦ p.coeff 1) h
    · simpa using congrArg (fun p ↦ p.coeff 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem trunc_two_quadPoly_mul (a₀ a₁ a₂ b₀ b₁ b₂ : R) :
    trunc 2 (quadPoly a₀ a₁ a₂ * quadPoly b₀ b₁ b₂) =
      quadPoly (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  rw [trunc_two_eq_quadPoly, coeff_mul_zero', coeff_mul_one', coeff_mul_two']
  simp

theorem C_mul_quadPoly (s a₀ a₁ a₂ : R) :
    C s * quadPoly a₀ a₁ a₂ = quadPoly (s * a₀) (s * a₁) (s * a₂) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 => simp

theorem quadPoly_add (a₀ a₁ a₂ b₀ b₁ b₂ : R) :
    quadPoly a₀ a₁ a₂ + quadPoly b₀ b₁ b₂ = quadPoly (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 => simp

theorem finset_sum_quadPoly {ι : Type*} (s : Finset ι) (f₀ f₁ f₂ : ι → R) :
    (∑ i ∈ s, quadPoly (f₀ i) (f₁ i) (f₂ i)) =
      quadPoly (∑ i ∈ s, f₀ i) (∑ i ∈ s, f₁ i) (∑ i ∈ s, f₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, quadPoly_add, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha]

/-- Truncated degree-2 Taylor composition of `F` with `U = u₀ + u₁ X + u₂ X²` modulo `X³`. -/
theorem trunc_two_comp_eq_taylor (F U : R[X]) :
    trunc 2 (F.comp U) =
      quadPoly
        (F.eval (U.coeff 0))
        ((derivative F).eval (U.coeff 0) * U.coeff 1)
        ((derivative F).eval (U.coeff 0) * U.coeff 2 +
         (∑ k ∈ range (F.natDegree + 1),
            (Nat.choose k 2 : R) * F.coeff k * U.coeff 0 ^ (k - 2)) * U.coeff 1 ^ 2) := by
  rw [← trunc_comp_right_congr F (trunc_trunc 2 U), trunc_two_eq_quadPoly U]
  set u₀ := U.coeff 0
  set u₁ := U.coeff 1
  set u₂ := U.coeff 2
  have hU₂_pow : ∀ k : ℕ,
      trunc 2 ((quadPoly u₀ u₁ u₂) ^ k) =
        quadPoly
          (u₀ ^ k)
          ((k : R) * u₀ ^ (k - 1) * u₁)
          ((k : R) * u₀ ^ (k - 1) * u₂ + (Nat.choose k 2 : R) * u₀ ^ (k - 2) * u₁ ^ 2) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, trunc_one]
      ext n
      match n with
      | 0 => simp
      | 1 => simp [coeff_one]
      | 2 => simp [coeff_one, Nat.choose]
      | n + 3 => simp [coeff_one]
    | succ k ih =>
      rw [pow_succ, ← trunc_mul_left 2 _ (quadPoly u₀ u₁ u₂), ih, trunc_two_quadPoly_mul,
          quadPoly_eq_iff]
      refine ⟨by rw [pow_succ], ?_, ?_⟩
      · cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ]
          ring
      · cases k with
        | zero => simp [Nat.choose]
        | succ m =>
          cases m with
          | zero =>
            simp [Nat.choose]
            ring
          | succ r =>
            have hch : Nat.choose (r + 2 + 1) 2 = Nat.choose (r + 2) 2 + (r + 2) := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            have hsub1 : r + 2 + 1 - 1 = r + 2 := by omega
            have hsub2 : r + 2 + 1 - 2 = r + 1 := by omega
            have hsub3 : r + 2 - 1 = r + 1 := by omega
            have hsub4 : r + 2 - 2 = r := by omega
            rw [hch, hsub1, hsub2, hsub3, hsub4]
            push_cast
            rw [pow_succ u₀ (r + 1), pow_succ u₀ r]
            ring
  have hLHS :
      trunc 2 (F.comp (quadPoly u₀ u₁ u₂)) =
        ∑ k ∈ range (F.natDegree + 1),
          trunc 2 ((C (F.coeff k) * X ^ k).comp (quadPoly u₀ u₁ u₂)) := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, trunc_sum]
  rw [hLHS]
  have hterm : ∀ k ∈ range (F.natDegree + 1),
      trunc 2 ((C (F.coeff k) * X ^ k).comp (quadPoly u₀ u₁ u₂)) =
        quadPoly
          (F.coeff k * u₀ ^ k)
          (F.coeff k * ((k : R) * u₀ ^ (k - 1)) * u₁)
          (F.coeff k * ((k : R) * u₀ ^ (k - 1)) * u₂ +
           (Nat.choose k 2 : R) * F.coeff k * u₀ ^ (k - 2) * u₁ ^ 2) := by
    intro k _
    rw [mul_comp, C_comp, X_pow_comp, trunc_C_mul, hU₂_pow k, C_mul_quadPoly, quadPoly_eq_iff]
    refine ⟨rfl, by ring, by ring⟩
  rw [Finset.sum_congr rfl hterm, finset_sum_quadPoly, quadPoly_eq_iff]
  have hderiv :
      (derivative F).eval u₀ =
        ∑ k ∈ range (F.natDegree + 1), F.coeff k * ((k : R) * u₀ ^ (k - 1)) := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [map_sum, eval_finset_sum']
    apply Finset.sum_congr rfl
    intro k _
    simp only [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  have heval : F.eval u₀ = ∑ k ∈ range (F.natDegree + 1), F.coeff k * u₀ ^ k := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [eval_finset_sum']
    apply Finset.sum_congr rfl
    intro k _
    simp
  rw [heval, hderiv]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Finset.sum_mul]
  · rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-- When `U.coeff 0 = 0`, `trunc 2 (F.comp U)` simplifies directly in terms of `F.coeff 0..2`. -/
theorem trunc_two_comp_zeroConst (F U : R[X]) (hU0 : U.coeff 0 = 0) :
    trunc 2 (F.comp U) =
      quadPoly
        (F.coeff 0)
        (F.coeff 1 * U.coeff 1)
        (F.coeff 1 * U.coeff 2 + F.coeff 2 * U.coeff 1 ^ 2) := by
  rw [trunc_two_comp_eq_taylor, hU0, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
      coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one]
  congr 1
  have hsum :
      (∑ k ∈ range (F.natDegree + 1), (Nat.choose k 2 : R) * F.coeff k * (0 : R) ^ (k - 2)) =
        F.coeff 2 := by
    by_cases h2 : 2 ∈ range (F.natDegree + 1)
    · rw [Finset.sum_eq_single 2]
      · simp [Nat.choose]
      · intro k _ hk2
        by_cases hk : k < 2
        · match k with
          | 0 => simp [Nat.choose]
          | 1 => simp [Nat.choose]
          | k + 2 => omega
        · have hpos : k - 2 ≠ 0 := by omega
          simp [zero_pow hpos]
      · intro h; exact (h h2).elim
    · rw [Finset.mem_range] at h2
      have hc2 : F.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc2]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      match k with
      | 0 => simp [Nat.choose]
      | 1 => simp [Nat.choose]
      | k + 2 => omega
  rw [hsum]

end Trunc

end RmProofs
