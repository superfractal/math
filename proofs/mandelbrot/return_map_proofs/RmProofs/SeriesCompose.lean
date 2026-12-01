/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import RmProofs.Trunc

/-!
# Truncated Series Multiplication and Brent-Kung Composition Modulo `X ^ (d + 1)` (Theorem 6)

Formalizes the algebraic correctness of every algorithm in `pc/src/rff2/calc/series_compose.hpp`:
- **Theorem 6a** (`coeff_sq_symmetric`):
  Symmetric squaring with leading-zero skip (`sqrSeriesMod`, lines 103–124).
- **Theorem 6b** (`karatsuba_trunc_mul_eq`):
  1-level Karatsuba multiplication modulo `X ^ (d + 1)` with leading-zero pruning
  (`mulSeriesMod`, lines 145–233).
- **Theorem 6c** (`hornerComposeMod_eq`):
  Horner composition with `gZeroConst` progressive degree pruning `degOut - m`
  (`composeSeriesMod`, lines 252–274).
- **Theorem 6d** (`bkComposeMod_eq`, `bkBabyPowers_eq`):
  Brent-Kung (1978) baby-step giant-step composition with binary-squaring baby steps and
  `gZeroConst` block pruning `degOut - j * s` (`composeSeriesMod`, lines 277–347).
-/

namespace RmProofs

open Polynomial Finset

section SymmetricSquaring

variable {R : Type*} [CommRing R]

/-- **Theorem 6a (Symmetric squaring with leading-zero skip)**:
Matches `series_compose::sqrSeriesMod` (`series_compose.hpp` lines 103–124): if `a` vanishes below
`aStart`, then `(a ^ 2).coeff k` equals `2 * ∑_{j=aStart}^{⌊(k-1)/2⌋} a_j a_{k-j}` plus
`a_{k/2}^2` when `k` is even and `aStart ≤ k / 2`. -/
theorem coeff_sq_symmetric (a : R[X]) {aStart : ℕ} (ha : ∀ j < aStart, a.coeff j = 0) (k : ℕ) :
    (a ^ 2).coeff k =
      2 * (∑ j ∈ Finset.Ico aStart ((k + 1) / 2), a.coeff j * a.coeff (k - j)) +
        if k % 2 = 0 ∧ aStart ≤ k / 2 then (a.coeff (k / 2)) ^ 2 else 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hzero_pair : ∀ j ∈ range (k + 1),
      j < aStart ∨ k - j < aStart → a.coeff j * a.coeff (k - j) = 0 := by
    intro j _ h
    rcases h with h1 | h2
    · rw [ha j h1, zero_mul]
    · rw [ha (k - j) h2, mul_zero]
  set m := (k + 1) / 2
  have hsplit :
      (∑ j ∈ range (k + 1), a.coeff j * a.coeff (k - j)) =
        (∑ j ∈ range m, a.coeff j * a.coeff (k - j)) +
        (∑ j ∈ Finset.Ico m (k + 1), a.coeff j * a.coeff (k - j)) := by
    have hm : m ≤ k + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hm]
  rw [hsplit]
  have hlow :
      (∑ j ∈ range m, a.coeff j * a.coeff (k - j)) =
        ∑ j ∈ Finset.Ico aStart m, a.coeff j * a.coeff (k - j) := by
    by_cases hle : aStart ≤ m
    · rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hz : (∑ j ∈ range aStart, a.coeff j * a.coeff (k - j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ha j (mem_range.mp hj), zero_mul]
      rw [hz, zero_add]
    · have hemp : Finset.Ico aStart m = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      apply Finset.sum_eq_zero
      intro j hj
      rw [ha j (by have := mem_range.mp hj; omega), zero_mul]
  have hhigh :
      (∑ j ∈ Finset.Ico m (k + 1), a.coeff j * a.coeff (k - j)) =
        (∑ j ∈ Finset.Ico aStart m, a.coeff j * a.coeff (k - j)) +
          if k % 2 = 0 ∧ aStart ≤ k / 2 then (a.coeff (k / 2)) ^ 2 else 0 := by
    by_cases heven : k % 2 = 0
    · have hk2 : m = k / 2 := by omega
      have hmid_mem : m ∈ Finset.Ico m (k + 1) := by
        rw [Finset.mem_Ico]
        omega
      have hico : Finset.Ico m (k + 1) = insert m (Finset.Ico (m + 1) (k + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp), hk2]
      have hupper :
          (∑ j ∈ Finset.Ico (k / 2 + 1) (k + 1), a.coeff j * a.coeff (k - j)) =
            ∑ j ∈ range m, a.coeff j * a.coeff (k - j) := by
        refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Ico] at hj₁ hj₂
          omega
        · intro b hb
          rw [mem_range] at hb
          refine ⟨k - b, ?_, by omega⟩
          rw [Finset.mem_Ico]
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have hkj : k - (k - j) = j := by omega
          rw [hkj, mul_comm]
      rw [hupper, hlow]
      have hmid_val :
          a.coeff (k / 2) * a.coeff (k - k / 2) =
            if k % 2 = 0 ∧ aStart ≤ k / 2 then (a.coeff (k / 2)) ^ 2 else 0 := by
        have hkk : k - k / 2 = k / 2 := by omega
        rw [hkk, ← sq]
        by_cases ha2 : aStart ≤ k / 2
        · simp [heven, ha2]
        · simp only [heven, ha2, and_false, ↓reduceIte]
          rw [ha (k / 2) (by omega)]
          ring
      rw [hmid_val, add_comm, hk2]
    · have hupper :
          (∑ j ∈ Finset.Ico m (k + 1), a.coeff j * a.coeff (k - j)) =
            ∑ j ∈ range m, a.coeff j * a.coeff (k - j) := by
        refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Ico] at hj₁ hj₂
          omega
        · intro b hb
          rw [mem_range] at hb
          refine ⟨k - b, ?_, by omega⟩
          rw [Finset.mem_Ico]
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have hkj : k - (k - j) = j := by omega
          rw [hkj, mul_comm]
      rw [hupper, hlow]
      simp [heven]
  rw [hlow, hhigh]
  ring

end SymmetricSquaring

section KaratsubaTruncated

variable {R : Type*} [CommRing R]

/-- Shift a polynomial down by `s` degrees: `(shiftDown s P).coeff k = P.coeff (s + k)`. -/
noncomputable def shiftDown (s : ℕ) (P : R[X]) : R[X] :=
  ∑ k ∈ range (P.natDegree + 1), monomial k (P.coeff (s + k))

@[simp]
theorem coeff_shiftDown (s : ℕ) (P : R[X]) (n : ℕ) :
    (shiftDown s P).coeff n = P.coeff (s + n) := by
  unfold shiftDown
  rw [coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hn : n < P.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hmem; exact (hmem (mem_range.mpr hn)).elim
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro k hk
      have hkn : k ≠ n := by have := mem_range.mp hk; omega
      simp [hkn]

/-- Lower `m` terms of a polynomial (`k < m`). -/
noncomputable def lowPart (m : ℕ) (P : R[X]) : R[X] :=
  ∑ k ∈ range m, monomial k (P.coeff k)

@[simp]
theorem coeff_lowPart (m : ℕ) (P : R[X]) (n : ℕ) :
    (lowPart m P).coeff n = if n < m then P.coeff n else 0 := by
  unfold lowPart
  rw [coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hn : n < m
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hmem; exact (hmem (mem_range.mpr hn)).elim
  · simp only [hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≠ n := by have := mem_range.mp hk; omega
    simp [hkn]

theorem lowPart_add_shiftDown (m : ℕ) (P : R[X]) :
    lowPart m P + X ^ m * shiftDown m P = P := by
  ext n
  rw [coeff_add, coeff_lowPart, coeff_X_pow_mul']
  by_cases hn : n < m
  · have hge : ¬m ≤ n := by omega
    simp [hn, hge]
  · have hge : m ≤ n := by omega
    simp only [hn, ↓reduceIte, hge, zero_add, coeff_shiftDown]
    have hsub : m + (n - m) = n := by omega
    rw [hsub]

theorem X_pow_mul_shiftDown_of_vanish {s : ℕ} {P : R[X]} (hP : ∀ i < s, P.coeff i = 0) :
    X ^ s * shiftDown s P = P := by
  have hlow : lowPart s P = 0 := by
    ext n
    by_cases hn : n < s
    · simp [coeff_lowPart, hn, hP n hn]
    · simp [coeff_lowPart, hn]
  have h := lowPart_add_shiftDown s P
  rw [hlow, zero_add] at h
  exact h

/-- Exact 1-level Karatsuba polynomial identity over any commutative ring. -/
theorem karatsuba_exact (m : ℕ) (A B : R[X]) :
    let aLo := lowPart m A
    let aHi := shiftDown m A
    let bLo := lowPart m B
    let bHi := shiftDown m B
    let z0 := aLo * bLo
    let z2 := aHi * bHi
    let z1 := (aLo + aHi) * (bLo + bHi) - z0 - z2
    z0 + X ^ m * z1 + X ^ (2 * m) * z2 = A * B := by
  intro aLo aHi bLo bHi z0 z2 z1
  have hA : A = aLo + X ^ m * aHi := (lowPart_add_shiftDown m A).symm
  have hB : B = bLo + X ^ m * bHi := (lowPart_add_shiftDown m B).symm
  rw [hA, hB]
  simp only [z1, z0, z2, two_mul, pow_add]
  ring

/-- **Theorem 6b (1-level Karatsuba truncated multiplication with leading-zero skip)**:
Matches `series_compose::mulSeriesMod` (`series_compose.hpp` lines 145–233): when `a` vanishes
below `aStart` and `b` vanishes below `bStart` (with `outStart = aStart + bStart ≤ d`), truncating
`z0`, `z1`, and `z2` to lengths `d - outStart`, `d - outStart - m`, and `d - outStart - 2 * m`
reproduces `trunc d (a * b)` identically. -/
theorem karatsuba_trunc_mul_eq (a b : R[X]) {aStart bStart d : ℕ}
    (ha : ∀ i < aStart, a.coeff i = 0) (hb : ∀ j < bStart, b.coeff j = 0)
    (hstart : aStart + bStart ≤ d) (m : ℕ) :
    let outStart := aStart + bStart
    let A := shiftDown aStart a
    let B := shiftDown bStart b
    let aLo := lowPart m A
    let aHi := shiftDown m A
    let bLo := lowPart m B
    let bHi := shiftDown m B
    let z0 := aLo * bLo
    let z2 := aHi * bHi
    let z1 := (aLo + aHi) * (bLo + bHi) - z0 - z2
    let rem := d - outStart
    trunc d (X ^ outStart *
      (trunc rem z0 + X ^ m * trunc (rem - m) z1 + X ^ (2 * m) * trunc (rem - 2 * m) z2)) =
      trunc d (a * b) := by
  intro outStart A B aLo aHi bLo bHi z0 z2 z1 rem
  have hab : a * b = X ^ outStart * (A * B) := by
    rw [← X_pow_mul_shiftDown_of_vanish ha, ← X_pow_mul_shiftDown_of_vanish hb]
    simp only [outStart, A, B, pow_add]
    ring
  rw [hab, ← karatsuba_exact m A B]
  ext n
  by_cases hn : n ≤ d
  · rw [coeff_trunc_of_le _ hn, coeff_trunc_of_le _ hn]
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    by_cases hge : outStart ≤ n
    · simp only [hge, ↓reduceIte, coeff_add, coeff_X_pow_mul']
      have h1 : n - outStart ≤ rem := by omega
      rw [coeff_trunc_of_le z0 h1]
      congr 1
      · congr 1
        by_cases hm : m ≤ n - outStart
        · simp only [hm, ↓reduceIte]
          rw [coeff_trunc_of_le z1 (by omega)]
        · simp [hm]
      · by_cases h2m : 2 * m ≤ n - outStart
        · simp only [h2m, ↓reduceIte]
          rw [coeff_trunc_of_le z2 (by omega)]
        · simp [h2m]
    · simp [hge]
  · rw [coeff_trunc_of_gt _ (not_le.mp hn), coeff_trunc_of_gt _ (not_le.mp hn)]

end KaratsubaTruncated

section HornerAndBrentKung

variable {R : Type*} [CommRing R]

/-- Horner truncated composition loop from index `m` up to `effDegF`, matching
`series_compose::composeSeriesMod` (lines 252–274) with optional `gZeroConst` degree pruning
`degOut - m`. -/
noncomputable def hornerComposeStep (F G : R[X]) (degOut : ℕ) (gZeroConst : Bool) :
    ℕ → ℕ → R[X]
  | 0, m => trunc (if gZeroConst then degOut - m else degOut) (C (F.coeff m))
  | r + 1, m =>
    let acc := hornerComposeStep F G degOut gZeroConst r (m + 1)
    let nextDeg := if gZeroConst then degOut - m else degOut
    trunc nextDeg (acc * G) + C (F.coeff m)

theorem hornerComposeStep_spec (F G : R[X]) (degOut : ℕ) (gZeroConst : Bool)
    (hG : gZeroConst = true → G.coeff 0 = 0) :
    ∀ (r m : ℕ),
      trunc (if gZeroConst then degOut - m else degOut)
        (hornerComposeStep F G degOut gZeroConst r m) =
        trunc (if gZeroConst then degOut - m else degOut)
          (∑ i ∈ range (r + 1), C (F.coeff (m + i)) * G ^ i)
  | 0, m => by
    simp [hornerComposeStep]
  | r + 1, m => by
    have ih := hornerComposeStep_spec F G degOut gZeroConst hG r (m + 1)
    simp only [hornerComposeStep]
    set nextDeg := if gZeroConst then degOut - m else degOut
    set prevDeg := if gZeroConst then degOut - (m + 1) else degOut
    rw [trunc_add, trunc_trunc, trunc_C]
    have hmul :
        trunc nextDeg (hornerComposeStep F G degOut gZeroConst r (m + 1) * G) =
          trunc nextDeg ((∑ i ∈ range (r + 1), C (F.coeff (m + 1 + i)) * G ^ i) * G) := by
      cases hg : gZeroConst with
      | false =>
        simp only [nextDeg, prevDeg, hg, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact trunc_mul_congr ih rfl
      | true =>
        simp only [nextDeg, prevDeg, hg, ↓reduceIte] at ih ⊢
        have hG0 : G.coeff 0 = 0 := hG hg
        have hvan : ∀ j < 1, G.coeff j = 0 := by
          intro j hj
          have hj0 : j = 0 := by omega
          rw [hj0, hG0]
        have hsub : degOut - m - 1 = degOut - (m + 1) := by omega
        rw [← hsub] at ih
        exact trunc_mul_left_of_vanish hvan ih
    rw [hmul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_zero, trunc_add, trunc_C]
    congr 1
    apply congrArg (trunc nextDeg)
    apply Finset.sum_congr rfl
    intro i _
    have hidx : m + (i + 1) = m + 1 + i := by omega
    rw [hidx, pow_succ]
    ring

/-- **Theorem 6c (Horner composition with `gZeroConst` progressive pruning)**:
Matches `series_compose::composeSeriesMod` (lines 252–274): evaluates `trunc degOut (F.comp G)`
identically for both `gZeroConst = false` (`F.natDegree ≤ effDegF`) and `gZeroConst = true`
(`G.coeff 0 = 0`, `min F.natDegree degOut ≤ effDegF`). -/
theorem hornerComposeMod_eq (F G : R[X]) (effDegF degOut : ℕ) (gZeroConst : Bool)
    (hG : gZeroConst = true → G.coeff 0 = 0)
    (hdeg : if gZeroConst then min F.natDegree degOut ≤ effDegF else F.natDegree ≤ effDegF) :
    trunc degOut (hornerComposeStep F G degOut gZeroConst effDegF 0) =
      trunc degOut (F.comp G) := by
  have hspec := hornerComposeStep_spec F G degOut gZeroConst hG effDegF 0
  have h0 : (if gZeroConst then degOut - 0 else degOut) = degOut := by
    cases gZeroConst <;> simp
  rw [h0] at hspec
  rw [hspec]
  simp only [zero_add]
  have hcomp_eq :
      trunc degOut (F.comp G) =
        trunc degOut (∑ i ∈ range (F.natDegree + 1), C (F.coeff i) * G ^ i) := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    apply congrArg (trunc degOut)
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comp, C_comp, X_pow_comp]
  rw [hcomp_eq]
  cases hg : gZeroConst with
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte] at hdeg
    have hle : F.natDegree + 1 ≤ effDegF + 1 := Nat.succ_le_succ hdeg
    rw [← Finset.sum_range_add_sum_Ico _ hle, trunc_add]
    have hz :
        (∑ i ∈ Finset.Ico (F.natDegree + 1) (effDegF + 1), C (F.coeff i) * G ^ i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [coeff_eq_zero_of_natDegree_lt hi.1, map_zero, zero_mul]
    rw [hz, trunc_zero, add_zero]
  | true =>
    simp only [hg, ↓reduceIte] at hdeg
    have hG0 : G.coeff 0 = 0 := hG hg
    ext n
    by_cases hn : n ≤ degOut
    · rw [coeff_trunc_of_le _ hn, coeff_trunc_of_le _ hn, coeff_finset_sum, coeff_finset_sum]
      set N := max (effDegF + 1) (F.natDegree + 1)
      have hpad : ∀ M : ℕ, min F.natDegree degOut ≤ M → M + 1 ≤ N →
          (∑ i ∈ range (M + 1), (C (F.coeff i) * G ^ i).coeff n) =
            ∑ i ∈ range N, (C (F.coeff i) * G ^ i).coeff n := by
        intro M hM hMN
        rw [← Finset.sum_range_add_sum_Ico _ hMN]
        have hz :
            (∑ i ∈ Finset.Ico (M + 1) N, (C (F.coeff i) * G ^ i).coeff n) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [coeff_C_mul]
          by_cases hgt : F.natDegree < i
          · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          · have hid : degOut < i := by omega
            rw [coeff_pow_eq_zero_of_lt hG0 (by omega), mul_zero]
        rw [hz, add_zero]
      rw [hpad effDegF hdeg (le_max_left _ _),
          hpad F.natDegree (min_le_left _ _) (le_max_right _ _)]
    · rw [coeff_trunc_of_gt _ (not_le.mp hn), coeff_trunc_of_gt _ (not_le.mp hn)]

/-- Binary-squaring baby-step power recurrence matching `series_compose::composeSeriesMod`
(lines 287–295): `r` even uses `gPow[r/2]^2`, `r` odd uses `gPow[r-1] * gPow[1]`. -/
noncomputable def bkBabyPow (G : R[X]) (degOut : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => trunc degOut G
  | r + 2 =>
    if (r + 2) % 2 = 0 then
      trunc degOut ((bkBabyPow G degOut ((r + 2) / 2)) ^ 2)
    else
      trunc degOut (bkBabyPow G degOut (r + 1) * trunc degOut G)

/-- **Theorem 6d (Baby-step power correctness)**:
For all `r`, `bkBabyPow G degOut r = trunc degOut (G ^ r)`. -/
theorem bkBabyPow_eq (G : R[X]) (degOut : ℕ) :
    ∀ r : ℕ, bkBabyPow G degOut r = trunc degOut (G ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [bkBabyPow]
    | 1 => simp [bkBabyPow]
    | r + 2 =>
      unfold bkBabyPow
      by_cases heven : (r + 2) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hlt : (r + 2) / 2 < r + 2 := by omega
        rw [ih ((r + 2) / 2) hlt, trunc_pow_trunc, ← pow_mul]
        have h2 : (r + 2) / 2 * 2 = r + 2 := by omega
        rw [h2]
      · simp only [heven, ↓reduceIte]
        have hlt : r + 1 < r + 2 := by omega
        rw [ih (r + 1) hlt, trunc_mul_trunc, ← pow_succ]

/-- One Brent-Kung block `B_j = ∑_{r=0}^{s-1} F_{j*s + r} * G^r` truncated to `limitDeg`
(matching `buildBlock`, lines 297–318). -/
noncomputable def bkBlock (F G : R[X]) (degOut s j limitDeg : ℕ) : R[X] :=
  trunc limitDeg (∑ r ∈ range s, C (F.coeff (j * s + r)) * bkBabyPow G degOut r)

/-- Brent-Kung giant-step Horner loop from `rem` blocks starting at block index `j`, matching
`series_compose::composeSeriesMod` (lines 320–339) with `gZeroConst` block degree pruning
`limitDeg = degOut - j * s`. -/
noncomputable def bkGiantStep (F G : R[X]) (degOut s : ℕ) (gZeroConst : Bool) :
    ℕ → ℕ → R[X]
  | 0, _ => 0
  | rem + 1, j =>
    let acc := bkGiantStep F G degOut s gZeroConst rem (j + 1)
    let limitDeg := if gZeroConst then degOut - j * s else degOut
    trunc limitDeg (acc * bkBabyPow G degOut s) + bkBlock F G degOut s j limitDeg

theorem bkGiantStep_spec (F G : R[X]) (degOut s : ℕ) (gZeroConst : Bool)
    (hG : gZeroConst = true → G.coeff 0 = 0) :
    ∀ (rem j : ℕ),
      trunc (if gZeroConst then degOut - j * s else degOut)
        (bkGiantStep F G degOut s gZeroConst rem j) =
        trunc (if gZeroConst then degOut - j * s else degOut)
          (∑ k ∈ range (rem * s), C (F.coeff (j * s + k)) * G ^ k)
  | 0, j => by
    simp [bkGiantStep]
  | rem + 1, j => by
    have ih := bkGiantStep_spec F G degOut s gZeroConst hG rem (j + 1)
    simp only [bkGiantStep]
    set limitDeg := if gZeroConst then degOut - j * s else degOut
    set prevDeg := if gZeroConst then degOut - (j + 1) * s else degOut
    have hlim_le : limitDeg ≤ degOut := by
      cases gZeroConst <;> simp [limitDeg]
    rw [trunc_add, trunc_trunc]
    have hblk :
        trunc limitDeg (bkBlock F G degOut s j limitDeg) =
          trunc limitDeg (∑ r ∈ range s, C (F.coeff (j * s + r)) * G ^ r) := by
      unfold bkBlock
      rw [trunc_trunc, trunc_sum, trunc_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [bkBabyPow_eq, trunc_C_mul, trunc_C_mul, trunc_trunc_of_le hlim_le]
    have hGs : bkBabyPow G degOut s = trunc degOut (G ^ s) := bkBabyPow_eq G degOut s
    have hmul :
        trunc limitDeg (bkGiantStep F G degOut s gZeroConst rem (j + 1) * bkBabyPow G degOut s) =
          trunc limitDeg
            ((∑ k ∈ range (rem * s), C (F.coeff ((j + 1) * s + k)) * G ^ k) * G ^ s) := by
      rw [hGs]
      have hGtr :
          trunc limitDeg (bkGiantStep F G degOut s gZeroConst rem (j + 1) * trunc degOut (G ^ s)) =
            trunc limitDeg (bkGiantStep F G degOut s gZeroConst rem (j + 1) * G ^ s) := by
        exact trunc_mul_congr rfl (trunc_trunc_of_le hlim_le _)
      rw [hGtr]
      cases hg : gZeroConst with
      | false =>
        simp only [limitDeg, prevDeg, hg, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact trunc_mul_congr ih rfl
      | true =>
        simp only [limitDeg, prevDeg, hg, ↓reduceIte] at ih ⊢
        have hG0 : G.coeff 0 = 0 := hG hg
        have hvan : ∀ n < s, (G ^ s).coeff n = 0 := fun _ hn ↦ coeff_pow_eq_zero_of_lt hG0 hn
        have hsub : degOut - j * s - s = degOut - (j + 1) * s := by
          rw [Nat.add_mul, one_mul]
          omega
        rw [← hsub] at ih
        exact trunc_mul_left_of_vanish hvan ih
    rw [hmul, hblk, ← trunc_add]
    apply congrArg (trunc limitDeg)
    have hlen : (rem + 1) * s = s + rem * s := by rw [Nat.add_mul, one_mul, add_comm]
    rw [hlen, Finset.sum_range_add, Finset.sum_mul, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hidx : j * s + (s + k) = (j + 1) * s + k := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hidx, pow_add]
    ring

/-- **Theorem 6d (Brent-Kung 1978 Baby-Step Giant-Step composition modulo `X ^ (degOut + 1)`)**:
Matches `series_compose::composeSeriesMod` (lines 277–347): for any block size `s` and block count
`numBlocks` covering the effective degree (`effDegF < numBlocks * s`), Brent-Kung composition with
binary-squaring baby steps and `gZeroConst` block pruning computes `trunc degOut (F.comp G)`
identically. -/
theorem bkComposeMod_eq (F G : R[X]) (degOut s numBlocks : ℕ) (gZeroConst : Bool)
    (hG : gZeroConst = true → G.coeff 0 = 0)
    (hcov : if gZeroConst then min F.natDegree degOut < numBlocks * s
            else F.natDegree < numBlocks * s) :
    trunc degOut (bkGiantStep F G degOut s gZeroConst numBlocks 0) =
      trunc degOut (F.comp G) := by
  have hspec := bkGiantStep_spec F G degOut s gZeroConst hG numBlocks 0
  have h0 : (if gZeroConst then degOut - 0 * s else degOut) = degOut := by
    cases gZeroConst <;> simp
  rw [h0] at hspec
  rw [hspec]
  simp only [Nat.zero_mul, zero_add]
  have hcomp_eq :
      trunc degOut (F.comp G) =
        trunc degOut (∑ i ∈ range (F.natDegree + 1), C (F.coeff i) * G ^ i) := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    apply congrArg (trunc degOut)
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comp, C_comp, X_pow_comp]
  rw [hcomp_eq]
  cases hg : gZeroConst with
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte] at hcov
    have hle : F.natDegree + 1 ≤ numBlocks * s := hcov
    rw [← Finset.sum_range_add_sum_Ico _ hle, trunc_add]
    have hz : (∑ i ∈ Finset.Ico (F.natDegree + 1) (numBlocks * s), C (F.coeff i) * G ^ i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [coeff_eq_zero_of_natDegree_lt hi.1, map_zero, zero_mul]
    rw [hz, trunc_zero, add_zero]
  | true =>
    simp only [hg, ↓reduceIte] at hcov
    have hG0 : G.coeff 0 = 0 := hG hg
    ext n
    by_cases hn : n ≤ degOut
    · rw [coeff_trunc_of_le _ hn, coeff_trunc_of_le _ hn, coeff_finset_sum, coeff_finset_sum]
      set N := max (numBlocks * s) (F.natDegree + 1)
      have hpad : ∀ M : ℕ, min F.natDegree degOut < M → M ≤ N →
          (∑ i ∈ range M, (C (F.coeff i) * G ^ i).coeff n) =
            ∑ i ∈ range N, (C (F.coeff i) * G ^ i).coeff n := by
        intro M hM hMN
        rw [← Finset.sum_range_add_sum_Ico _ hMN]
        have hz : (∑ i ∈ Finset.Ico M N, (C (F.coeff i) * G ^ i).coeff n) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [coeff_C_mul]
          by_cases hgt : F.natDegree < i
          · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          · have hid : degOut < i := by omega
            rw [coeff_pow_eq_zero_of_lt hG0 (by omega), mul_zero]
        rw [hz, add_zero]
      rw [hpad (numBlocks * s) hcov (le_max_left _ _),
          hpad (F.natDegree + 1) (Nat.lt_succ_of_le (min_le_left _ _)) (le_max_right _ _)]
    · rw [coeff_trunc_of_gt _ (not_le.mp hn), coeff_trunc_of_gt _ (not_le.mp hn)]

end HornerAndBrentKung

end RmProofs
