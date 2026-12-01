/-
Copyright (c) 2026 RFF_Ultra Contributors. All rights reserved.
Released under the GNU General Public License v3.0 or later.
Authors: RFF_Ultra Contributors
-/
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RmProofs.ReturnMap

/-!
# MPA Bottleneck Elimination and SRPC Index Compression (Block A)

Formalizes the exact algorithmic equivalences and soundness invariants introduced in commits
`2d52d2e` and `e652d72`:
- **Theorem A1** (`pullFast_eq_pullLinear`, `generateCompressionInfo_eq_linear`):
  Exact equivalence of the `O(log U)` binary-search + `recoverIndex` cumulative-removal formula
  in `SRPCUtils::pull` and `MPAInfo::generateCompressionInfo` with the original `O(U)` linear scan.
- **Theorem A2** (`upperBoundStart_spec`, `rebaseLoop_not_in_unit`):
  Correctness of binary search `upperBoundStart` in `SRPCUtils::rebase` and termination/soundness
  of recursive rebasing.
- **Theorem A3** (`paMerge_radius_sound`, `paMerge_affine_compose`):
  Soundness of the merged validity radius and affine perturbation map in `PAGenerator::merge`,
  underpinning parallel uncompressed prefix MPA generation (`cGenerateUncompressedPrefixParallel`).
- **Theorem A4** (`pulledMPA_level_guard`):
  Boundary invariant connecting the `generatedLevels > index` guard in
  `MPAInfo::generatePulledMPACompressor` to `MPATable::cTryJumpTableGeneration`.
-/

namespace RmProofs

open Finset

section SRPCCompression

/-- A single SRPC compression interval `[start, end_]` with its compressed `recoverIndex`. -/
structure SRPCUnit where
  /-- First uncompressed index in the compressed span (inclusive). -/
  start : ℕ
  /-- Last uncompressed index in the compressed span (inclusive). -/
  end_ : ℕ
  /-- Index in the compressed array right after this unit. -/
  recoverIndex : ℕ
  deriving DecidableEq, Repr

/-- Number of indices removed by compression unit `u`: `u.end_ - u.start + 1`. -/
def SRPCUnit.range (u : SRPCUnit) : ℕ :=
  u.end_ - u.start + 1

/-- Prefix sum of removed lengths over the first `k` compression units. -/
def prefixRemoved (units : List SRPCUnit) (k : ℕ) : ℕ :=
  ((units.take k).map SRPCUnit.range).sum

/-- Structural invariants maintained by `SRPCProcessor` and `MPAInfo::generatePulledMPACompressor`:
1. Every unit is non-empty with `1 ≤ start ≤ end_`.
2. Units are strictly disjoint and sorted: `i < j → units[i].end_ < units[j].start`.
3. `recoverIndex` encodes cumulative removed elements:
   `units[i].recoverIndex + prefixRemoved units (i + 1) = units[i].end_ + 1`. -/
structure ValidSRPCUnits (units : List SRPCUnit) : Prop where
  /-- Each unit has `1 ≤ start ≤ end_`. -/
  bounds : ∀ i (hi : i < units.length), 1 ≤ units[i].start ∧ units[i].start ≤ units[i].end_
  /-- Each unit copies a strictly earlier prefix `[1 .. range]`, so `range < start`. -/
  prefix_ref : ∀ i (hi : i < units.length), units[i].range < units[i].start
  /-- Units are strictly ordered and disjoint. -/
  disjoint : ∀ i j (hi : i < units.length) (hj : j < units.length),
    i < j → units[i].end_ < units[j].start
  /-- Cumulative removal invariant encoded in `recoverIndex`. -/
  recover_inv : ∀ i (hi : i < units.length),
    units[i].recoverIndex + prefixRemoved units (i + 1) = units[i].end_ + 1

theorem ValidSRPCUnits.end_strictMono {units : List SRPCUnit} (h : ValidSRPCUnits units)
    {i j : ℕ} (hi : i < units.length) (hj : j < units.length) (hij : i < j) :
    units[i].end_ < units[j].end_ :=
  lt_of_lt_of_le (h.disjoint i j hi hj hij) (h.bounds j hj).2

theorem ValidSRPCUnits.start_strictMono {units : List SRPCUnit} (h : ValidSRPCUnits units)
    {i j : ℕ} (hi : i < units.length) (hj : j < units.length) (hij : i < j) :
    units[i].start < units[j].start :=
  lt_of_le_of_lt (h.bounds i hi).2 (h.disjoint i j hi hj hij)

/-- Generic upper-bound binary search on `[lo, hi)` for a monotone predicate `p : ℕ → Bool`
(returning `true` on a prefix and `false` on the suffix), matching the `while (lo < hi)` loops in
`SRPCUtils::pull`, `SRPCUtils::rebase`, and `MPAInfo::generateCompressionInfo`. -/
def bsearchUpper (p : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if p mid then
      bsearchUpper p (mid + 1) hi
    else
      bsearchUpper p lo mid
  else
    lo
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Correctness of `bsearchUpper`: if `p` is antitone on `[lo, hi)`, `bsearchUpper p lo hi` returns
the unique partition index `k ∈ [lo, hi]` with `p i = true` for `i < k` and `p i = false` for
`k ≤ i < hi`. -/
theorem bsearchUpper_spec (p : ℕ → Bool)
    (hmono : ∀ i j, i ≤ j → p j = true → p i = true) :
    ∀ lo hi, lo ≤ hi →
      (lo ≤ bsearchUpper p lo hi ∧ bsearchUpper p lo hi ≤ hi) ∧
      (∀ i, lo ≤ i → i < bsearchUpper p lo hi → p i = true) ∧
      (∀ i, bsearchUpper p lo hi ≤ i → i < hi → p i = false) := by
  intro lo hi
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    intro hle
    unfold bsearchUpper
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      set mid := lo + (hi - lo) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_lt : mid < hi := by omega
      cases hpm : p mid with
      | true =>
        simp only [↓reduceIte]
        have hd1 : hi - (mid + 1) < d := by omega
        have ⟨⟨hb1, hb2⟩, htrue, hfalse⟩ := ih (hi - (mid + 1)) hd1 (mid + 1) hi rfl (by omega)
        refine ⟨⟨by omega, hb2⟩, ?_, hfalse⟩
        intro i hi1 hi2
        by_cases him : i ≤ mid
        · exact hmono i mid him hpm
        · exact htrue i (by omega) hi2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hd2 : mid - lo < d := by omega
        have ⟨⟨hb1, hb2⟩, htrue, hfalse⟩ := ih (mid - lo) hd2 lo mid rfl hmid_lo
        refine ⟨⟨hb1, by omega⟩, htrue, ?_⟩
        intro i hi1 hi2
        by_cases him : i < mid
        · exact hfalse i hi1 him
        · cases hpi : p i with
          | false => rfl
          | true =>
            have hcontra := hmono mid i (by omega) hpi
            rw [hpm] at hcontra
            exact absurd hcontra (by decide)
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨⟨le_refl _, le_refl _⟩, fun _ h1 h2 ↦ by omega, fun _ h1 h2 ↦ by omega⟩

/-- Original `O(U)` linear scan for `SRPCUtils::pull`: subtracts the range of every unit with
`u.end_ < rebased`. -/
def pullLinear (units : List SRPCUnit) (rebased : ℕ) : ℕ :=
  rebased - ((units.filter (fun u ↦ decide (u.end_ < rebased))).map SRPCUnit.range).sum

/-- New `O(log U)` `SRPCUtils::pull` using binary search on `end_` and the cumulative-removal
formula `(last.end_ + 1) - last.recoverIndex` (`SRPCUtils.hpp` lines 197–209). -/
def pullFast (units : List SRPCUnit) (rebased : ℕ) : ℕ :=
  let lo := bsearchUpper
    (fun i ↦ if hi : i < units.length then decide (units[i].end_ < rebased) else false)
    0 units.length
  if hlo : 0 < lo then
    if hlt : lo - 1 < units.length then
      let last := units[lo - 1]
      rebased - (last.end_ + 1 - last.recoverIndex)
    else
      rebased
  else
    rebased

/-- Helper: filtering a list by a prefix predicate `p` coincides with `List.take k`. -/
theorem filter_eq_take_of_prefix {α : Type*} (l : List α) (f : α → Bool) (k : ℕ)
    (hk : k ≤ l.length)
    (htrue : ∀ i (hi : i < l.length), i < k → f l[i] = true)
    (hfalse : ∀ i (hi : i < l.length), k ≤ i → f l[i] = false) :
    l.filter f = l.take k := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero =>
      have ha : f a = false := hfalse 0 (by simp) (Nat.zero_le 0)
      rw [List.filter_cons, ha, List.take_zero]
      have ht : t.filter f = t.take 0 := by
        apply ih 0 (Nat.zero_le _)
        · intro i _ h; exact (Nat.not_lt_zero _ h).elim
        · intro i hi _; exact hfalse (i + 1) (Nat.succ_lt_succ hi) (Nat.zero_le _)
      simpa using ht
    | succ k =>
      have ha : f a = true := htrue 0 (by simp) (Nat.succ_pos k)
      simp only [List.filter_cons, ha, ↓reduceIte, List.take_succ_cons]
      congr 1
      apply ih k (Nat.le_of_succ_le_succ hk)
      · intro i hi hik; exact htrue (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hik)
      · intro i hi hik; exact hfalse (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_le_succ hik)

/-- **Theorem A1 (`SRPCUtils::pull` `O(log U)` equivalence)**:
For any valid SRPC unit list, the `O(log U)` binary-search + `recoverIndex` formula equals the
original `O(U)` linear removal scan identically. -/
theorem pullFast_eq_pullLinear {units : List SRPCUnit} (hval : ValidSRPCUnits units)
    (rebased : ℕ) :
    pullFast units rebased = pullLinear units rebased := by
  set p : ℕ → Bool :=
    fun i ↦ if hi : i < units.length then decide (units[i].end_ < rebased) else false
  have hmono : ∀ i j, i ≤ j → p j = true → p i = true := by
    intro i j hij hpj
    simp only [p] at hpj ⊢
    by_cases hj : j < units.length
    · have hi : i < units.length := lt_of_le_of_lt hij hj
      simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hpj
      simp only [hi, ↓reduceDIte, decide_eq_true_eq]
      by_cases heq : i = j
      · simpa [heq] using hpj
      · exact lt_trans (hval.end_strictMono hi hj (lt_of_le_of_ne hij heq)) hpj
    · simp only [hj, ↓reduceDIte] at hpj
      exact absurd hpj (by decide)
  have ⟨⟨_, hle⟩, htrue, hfalse⟩ := bsearchUpper_spec p hmono 0 units.length (Nat.zero_le _)
  set lo := bsearchUpper p 0 units.length
  have hfilt : units.filter (fun u ↦ decide (u.end_ < rebased)) = units.take lo := by
    apply filter_eq_take_of_prefix units _ lo hle
    · intro i hi hlt
      have ht := htrue i (Nat.zero_le i) hlt
      simpa [p, hi] using ht
    · intro i hi hge
      have hf := hfalse i hge hi
      simpa [p, hi] using hf
  unfold pullFast pullLinear
  change (if hlo : 0 < lo then
    if hlt : lo - 1 < units.length then
      rebased - (units[lo - 1].end_ + 1 - units[lo - 1].recoverIndex)
    else rebased
  else rebased) =
    rebased - ((units.filter (fun u ↦ decide (u.end_ < rebased))).map SRPCUnit.range).sum
  rw [hfilt]
  by_cases hlo : 0 < lo
  · have hlt : lo - 1 < units.length := by omega
    simp only [hlo, ↓reduceDIte, hlt]
    have hinv := hval.recover_inv (lo - 1) hlt
    have hlo1 : lo - 1 + 1 = lo := Nat.sub_add_cancel hlo
    rw [hlo1] at hinv
    have hrem : units[lo - 1].end_ + 1 - units[lo - 1].recoverIndex = prefixRemoved units lo := by
      omega
    rw [hrem, prefixRemoved]
  · have hlo0 : lo = 0 := by omega
    simp [hlo0]

/-- **Theorem A1b (`MPAInfo::generateCompressionInfo` `O(log U)` equivalence)**:
When a period boundary `sic` does not fall inside any compression unit
(`u.start < sic ↔ u.end_ < sic`), the `O(log U)` binary-search formula in `MPAInfo.cpp`
lines 168–187 equals `sic - ∑_{start < sic} range`. -/
theorem generateCompressionInfo_eq_linear {units : List SRPCUnit} (hval : ValidSRPCUnits units)
    (sic : ℕ) (hclean : ∀ u ∈ units, u.start < sic ↔ u.end_ < sic) :
    let lo := bsearchUpper
      (fun i ↦ if hi : i < units.length then decide (units[i].start < sic) else false)
      0 units.length
    (if hlo : 0 < lo then
      if hlt : lo - 1 < units.length then
        sic - (units[lo - 1].end_ + 1 - units[lo - 1].recoverIndex)
      else sic
    else sic) =
      sic - ((units.filter (fun u ↦ decide (u.start < sic))).map SRPCUnit.range).sum := by
  have hp_eq :
      (fun i ↦ if hi : i < units.length then decide (units[i].start < sic) else false) =
      (fun i ↦ if hi : i < units.length then decide (units[i].end_ < sic) else false) := by
    funext i
    by_cases hi : i < units.length
    · simp only [hi, ↓reduceDIte, decide_eq_decide]
      exact hclean units[i] (List.getElem_mem hi)
    · simp [hi]
  have hf_eq :
      units.filter (fun u ↦ decide (u.start < sic)) =
      units.filter (fun u ↦ decide (u.end_ < sic)) := by
    apply List.filter_congr
    intro u hu
    simp only [decide_eq_decide]
    exact hclean u hu
  dsimp only
  rw [hp_eq, hf_eq]
  exact pullFast_eq_pullLinear hval sic

/-- Binary search `upperBoundStart` from `SRPCUtils::rebase` (`SRPCUtils.hpp` lines 122–134). -/
def upperBoundStart (units : List SRPCUnit) (hiLimit val : ℕ) : ℕ :=
  bsearchUpper
    (fun i ↦ if hi : i < units.length then decide (units[i].start ≤ val) else false)
    0 hiLimit

/-- **Theorem A2a (`upperBoundStart` specification)**:
For any valid SRPC unit list and `hiLimit ≤ units.length`, `upperBoundStart units hiLimit val`
returns the exact count of indices `i < hiLimit` with `units[i].start ≤ val`. -/
theorem upperBoundStart_spec {units : List SRPCUnit} (hval : ValidSRPCUnits units)
    {hiLimit : ℕ} (_hhi : hiLimit ≤ units.length) (val : ℕ) :
    let k := upperBoundStart units hiLimit val
    k ≤ hiLimit ∧
    (∀ i (hi : i < units.length), i < k → units[i].start ≤ val) ∧
    (∀ i (hi : i < units.length), k ≤ i → i < hiLimit → val < units[i].start) := by
  set p : ℕ → Bool :=
    fun i ↦ if hi : i < units.length then decide (units[i].start ≤ val) else false
  have hmono : ∀ i j, i ≤ j → p j = true → p i = true := by
    intro i j hij hpj
    simp only [p] at hpj ⊢
    by_cases hj : j < units.length
    · have hi : i < units.length := lt_of_le_of_lt hij hj
      simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hpj
      simp only [hi, ↓reduceDIte, decide_eq_true_eq]
      by_cases heq : i = j
      · simpa [heq] using hpj
      · exact le_trans (le_of_lt (hval.start_strictMono hi hj (lt_of_le_of_ne hij heq))) hpj
    · simp only [hj, ↓reduceDIte] at hpj
      exact absurd hpj (by decide)
  have ⟨⟨_, hle⟩, htrue, hfalse⟩ := bsearchUpper_spec p hmono 0 hiLimit (Nat.zero_le _)
  refine ⟨hle, ?_, ?_⟩
  · intro i hi hik
    have ht := htrue i (Nat.zero_le i) hik
    simpa [p, hi] using ht
  · intro i hi hki hlt
    have hf := hfalse i hki hlt
    simp only [p, hi, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hf
    exact hf

/-- Recursive binary-search rebase loop matching `SRPCUtils::rebase` (`SRPCUtils.hpp` lines
136–170). Terminates cleanly because `limit` strictly decreases on every iteration. -/
def rebaseLoop (units : List SRPCUnit) : ℕ → ℕ → ℕ
  | 0, rebased => rebased
  | limit + 1, rebased =>
    if hlt : limit < units.length then
      let u := units[limit]
      if rebased ≤ u.end_ then
        let rebased' := rebased - (u.start - 1)
        let nextLimit := upperBoundStart units limit rebased'
        rebaseLoop units (min nextLimit limit) rebased'
      else
        rebased
    else
      rebased
termination_by limit => limit
decreasing_by
  omega

/-- **Theorem A2b (Output independence of `rebaseLoop`)**:
Under `ValidSRPCUnits units`, if `limit = upperBoundStart units units.length index`, then the
final rebased value returned by `rebaseLoop` does not lie inside any unit `[u.start, u.end_]`
with index `< limit` (matching the precondition of `SRPCUtils::pull`). -/
theorem rebaseLoop_not_in_unit {units : List SRPCUnit} (hval : ValidSRPCUnits units) :
    ∀ limit, limit ≤ units.length → ∀ (rebased : ℕ),
      (∀ i (hi : i < units.length), limit ≤ i → rebased < units[i].start) →
      ∀ j (hj : j < units.length),
        ¬(units[j].start ≤ rebaseLoop units limit rebased ∧
          rebaseLoop units limit rebased ≤ units[j].end_) := by
  intro limit
  induction limit using Nat.strong_induction_on with
  | ind limit ih =>
    intro hlim rebased hgt j hj
    cases limit with
    | zero =>
      unfold rebaseLoop
      have hlt : rebased < units[j].start := hgt j hj (Nat.zero_le j)
      omega
    | succ l =>
      have hl : l < units.length := by omega
      unfold rebaseLoop
      simp only [hl, ↓reduceDIte]
      by_cases hle : rebased ≤ units[l].end_
      · simp only [hle, ↓reduceIte]
        set rebased' := rebased - (units[l].start - 1)
        set nextLimit := upperBoundStart units l rebased'
        have hspec := upperBoundStart_spec hval (hiLimit := l) (by omega) rebased'
        have hnle : nextLimit ≤ l := hspec.1
        have hnfalse := hspec.2.2
        have hmin : min nextLimit l = nextLimit := Nat.min_eq_left hnle
        rw [hmin]
        apply ih nextLimit (by omega) (by omega) rebased'
        intro i hi hni
        by_cases hil : i < l
        · exact hnfalse i hi hni hil
        · have hre_le : rebased' ≤ rebased := Nat.sub_le _ _
          by_cases heq : i = l
          · subst heq
            have h1 := (hval.bounds i hi).1
            have h2 := (hval.bounds i hi).2
            have hpr : units[i].end_ - units[i].start + 1 < units[i].start := hval.prefix_ref i hi
            omega
          · exact lt_of_le_of_lt hre_le (hgt i hi (by omega))
      · simp only [hle, ↓reduceIte]
        by_cases hjl : j < l
        · have hdisj := hval.disjoint j l hj hl hjl
          have hbe := (hval.bounds l hl).2
          omega
        · by_cases heq : j = l
          · subst heq; omega
          · have hlt := hgt j hj (by omega)
            omega

end SRPCCompression

section MPAMergeAndGuard

variable {K : Type*} [NormedField K]

/-- **Theorem A3a (Affine perturbation composition in `PAGenerator::merge`)**:
Composing two linear perturbation approximations `(a₁, b₁)` and `(a₂, b₂)` gives
`paMerge (a₁, b₁) (a₂, b₂) = (a₂ * a₁, a₂ * b₁ + b₂)`. -/
theorem paMerge_affine_compose (a₁ b₁ a₂ b₂ dz dc : K) :
    a₂ * (a₁ * dz + b₁ * dc) + b₂ * dc =
      (paMerge (a₁, b₁) (a₂, b₂)).1 * dz + (paMerge (a₁, b₁) (a₂, b₂)).2 * dc := by
  simp only [paMerge]
  ring

/-- **Theorem A3b (`PAGenerator::merge` validity radius soundness)**:
Matches `PAGenerator.h` line 148:
`rMerged = min r₁ (max 0 ((r₂ - ‖b₁‖ * dcMax) / ‖a₁‖))`.
Whenever `0 < rMerged`, any `(dz, dc)` with `‖dz‖ ≤ rMerged` and `‖dc‖ ≤ dcMax` satisfies BOTH:
1. `‖dz‖ ≤ r₁` (valid input for the first segment), and
2. `‖a₁ * dz + b₁ * dc‖ ≤ r₂` (output lands inside the second segment's validity disk). -/
theorem paMerge_radius_sound (a₁ b₁ dz dc : K) {r₁ r₂ dcMax : ℝ}
    (ha₁ : 0 < ‖a₁‖) (hdc : ‖dc‖ ≤ dcMax)
    (hvalid : 0 < min r₁ (max 0 ((r₂ - ‖b₁‖ * dcMax) / ‖a₁‖)))
    (hdz : ‖dz‖ ≤ min r₁ (max 0 ((r₂ - ‖b₁‖ * dcMax) / ‖a₁‖))) :
    ‖dz‖ ≤ r₁ ∧ ‖a₁ * dz + b₁ * dc‖ ≤ r₂ := by
  have h1 : ‖dz‖ ≤ r₁ := le_trans hdz (min_le_left _ _)
  have hpos_max : 0 < max 0 ((r₂ - ‖b₁‖ * dcMax) / ‖a₁‖) := lt_of_lt_of_le hvalid (min_le_right _ _)
  have hpos_quot : 0 < (r₂ - ‖b₁‖ * dcMax) / ‖a₁‖ := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hpos_max
    exact lt_irrefl 0 hpos_max
  have hmax_eq : max 0 ((r₂ - ‖b₁‖ * dcMax) / ‖a₁‖) = (r₂ - ‖b₁‖ * dcMax) / ‖a₁‖ :=
    max_eq_right (le_of_lt hpos_quot)
  have h2 : ‖dz‖ ≤ (r₂ - ‖b₁‖ * dcMax) / ‖a₁‖ := by
    rw [← hmax_eq]
    exact le_trans hdz (min_le_right _ _)
  have hmul : ‖a₁‖ * ‖dz‖ ≤ r₂ - ‖b₁‖ * dcMax := by
    have hmul' := (le_div_iff₀ ha₁).mp h2
    linarith
  have hb : ‖b₁‖ * ‖dc‖ ≤ ‖b₁‖ * dcMax :=
    mul_le_mul_of_nonneg_left hdc (norm_nonneg b₁)
  refine ⟨h1, ?_⟩
  calc ‖a₁ * dz + b₁ * dc‖
      ≤ ‖a₁ * dz‖ + ‖b₁ * dc‖ := norm_add_le _ _
    _ = ‖a₁‖ * ‖dz‖ + ‖b₁‖ * ‖dc‖ := by rw [norm_mul, norm_mul]
    _ ≤ (r₂ - ‖b₁‖ * dcMax) + ‖b₁‖ * dcMax := add_le_add hmul hb
    _ = r₂ := by ring

/-- **Theorem A4 (`MPAInfo::generatePulledMPACompressor` level guard invariant)**:
Enforcing `index < generatedLevels` at compression-unit creation (`MPAInfo.cpp` line 151) guarantees
both bounds checked by `MPATable::cTryJumpTableGeneration` (`MPATable.hpp` line 290):
`index < generatedLevels` and `index + 1 ≤ generatedLevels`. -/
theorem pulledMPA_level_guard {index generatedLevels : ℕ} (hguard : index < generatedLevels) :
    index < generatedLevels ∧ index + 1 ≤ generatedLevels :=
  ⟨hguard, hguard⟩

end MPAMergeAndGuard

end RmProofs
