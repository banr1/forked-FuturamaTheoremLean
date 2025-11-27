/-
Copyright (c) 2025. All rights reserved.
Released under BSD 3-Clause license as described in the file LICENSE.
Authors: Formalization of the Futurama Theorem (Keeler's Theorem)
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Sym.Sym2

/-!
# The Keeler Algorithm (Futurama Theorem) - Formal Specification

This file provides a rigorous specification of the Keeler Algorithm, which proves
the Futurama Theorem. Created by Ken Keeler (PhD in applied mathematics) for the
Futurama episode "The Prisoner of Benda" (Season 6, Episode 10).

## References

- Infosphere: https://theinfosphere.org/Futurama_theorem
- Evans et al., "Keeler's Theorem and Products of Distinct Transpositions",
  American Mathematical Monthly, 2014.

## The Problem

A mind-switching machine allows two bodies to swap minds. The constraint:
**once two bodies have swapped, those same two bodies can NEVER swap again**.

Given an arbitrary "messed up" configuration (a permutation σ), find a sequence
of swaps to restore everyone to their original body.

## The Theorem

**Keeler's Theorem**: For any permutation σ on a finite set, there exists a
sequence of *distinct* transpositions that:
1. Restores σ to the identity permutation
2. Each transposition involves at least one of two fresh "helper" elements x, y
3. No transposition is repeated (all are distinct as unordered pairs)

## The Algorithm

### Notation Convention

We use 1-indexed mathematical notation (π₁, π₂, ..., πₖ) in documentation.
In the implementation, a cycle is represented as `List α` with 0-indexed access:
- `cycle[0]` corresponds to π₁
- `cycle[j]` corresponds to πⱼ₊₁

### Single Cycle Formula

For a k-cycle (π₁ π₂ ... πₖ) with split point i ∈ {1, 2, ..., k-1}:

```
(x,π₁)(x,π₂)...(x,πᵢ) · (y,πᵢ₊₁)(y,πᵢ₊₂)...(y,πₖ) · (x,πᵢ₊₁) · (y,π₁)
```

Decomposed into four phases:
- **Phase 1**: i transpositions pairing x with π₁, π₂, ..., πᵢ
- **Phase 2**: (k-i) transpositions pairing y with πᵢ₊₁, πᵢ₊₂, ..., πₖ
- **Phase 3**: 1 transposition (x, πᵢ₊₁)
- **Phase 4**: 1 transposition (y, π₁)

**Total**: i + (k-i) + 1 + 1 = k + 2 transpositions.

### Key Properties

1. **Distinctness**: All k+2 transpositions are pairwise distinct because:
   - Phase 1 uses distinct πⱼ (j ≤ i) with x
   - Phase 2 uses distinct πⱼ (j > i) with y
   - Phase 3's πᵢ₊₁ differs from Phase 1's elements (i+1 > i)
   - Phase 4's π₁ differs from Phase 2's elements (1 ≤ i < i+1)
   - Phases 1,3 use x; Phases 2,4 use y — cross-phase pairs differ in first element

2. **Helper involvement**: Every transposition involves x or y.

3. **No (x,y) swap**: The transposition {x,y} never appears in the sequence.

4. **Result**: Leaves x and y swapped (achieves `swap x y` as a permutation).

### Multiple Disjoint Cycles

For a permutation σ = C₁ · C₂ · ... · Cᵣ (product of r disjoint cycles):
1. Apply the single-cycle algorithm to each Cⱼ
2. Each cycle application swaps the helpers (toggles their state)
3. After r cycles: helpers are in original state iff r is even
4. If r is odd, append one final (x, y) transposition to restore helpers

**Total transpositions**: n + 2r if r even, n + 2r + 1 if r odd,
where n = Σⱼ|Cⱼ| is the number of non-fixed elements.

-/

namespace KeelerAlgorithm

open Equiv

/-! ## Part 1: Representing Transpositions -/

/-- An unordered pair representing a transposition (swap between two bodies).
    We use Sym2 to ensure {a,b} = {b,a} for distinctness checking. -/
abbrev Transposition (α : Type*) := Sym2 α

/-- Convert an unordered pair to the corresponding permutation. -/
def transpositionToPerm {α : Type*} [DecidableEq α] (t : Transposition α) : Perm α :=
  Quot.liftOn t (fun p => swap p.1 p.2) (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Sym2.rel_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [swap_comm])

/-- A sequence of transpositions. -/
abbrev TranspositionSeq (α : Type*) := List (Transposition α)

/-- Apply a sequence of transpositions to a permutation.

    ## Semantics

    Given permutation σ and sequence [t₁, t₂, ..., tₙ], computes:
    ```
    σ * t₁ * t₂ * ... * tₙ
    ```

    In Mathlib, `(f * g) x = f (g x)`, so `(σ * t)(x) = σ(t(x))`.

    ## Physical Interpretation

    If σ represents "body b contains mind σ(b)", then performing swap(a,b) means:
    - Body a gets what body b had: new_σ(a) = σ(b)
    - Body b gets what body a had: new_σ(b) = σ(a)

    This is exactly `σ * swap(a,b)` because:
    - `(σ * swap(a,b))(a) = σ(swap(a,b)(a)) = σ(b)` ✓
    - `(σ * swap(a,b))(b) = σ(swap(a,b)(b)) = σ(a)` ✓

    So `applySeq σ [t₁, t₂, ...]` represents the mind configuration after
    performing swaps t₁, t₂, ... in sequence (left-to-right). -/
def applySeq {α : Type*} [DecidableEq α] (σ : Perm α) (seq : TranspositionSeq α) : Perm α :=
  seq.foldl (fun acc t => acc * transpositionToPerm t) σ

/-! ### Auxiliary Lemmas for applySeq -/

@[simp]
lemma applySeq_nil {α : Type*} [DecidableEq α] (σ : Perm α) :
    applySeq σ [] = σ := rfl

lemma applySeq_cons {α : Type*} [DecidableEq α] (σ : Perm α) (t : Transposition α)
    (seq : TranspositionSeq α) :
    applySeq σ (t :: seq) = applySeq (σ * transpositionToPerm t) seq := rfl

lemma applySeq_append {α : Type*} [DecidableEq α] (σ : Perm α)
    (s₁ s₂ : TranspositionSeq α) :
    applySeq σ (s₁ ++ s₂) = applySeq (applySeq σ s₁) s₂ := by
  induction s₁ generalizing σ with
  | nil => simp [applySeq]
  | cons t s₁ ih => simp only [List.cons_append, applySeq_cons, ih]

lemma applySeq_singleton {α : Type*} [DecidableEq α] (σ : Perm α) (t : Transposition α) :
    applySeq σ [t] = σ * transpositionToPerm t := rfl

/-- Key factoring lemma: applySeq τ seq = τ * applySeq 1 seq -/
lemma applySeq_mul_one {α : Type*} [DecidableEq α] (τ : Perm α) (seq : TranspositionSeq α) :
    applySeq τ seq = τ * applySeq 1 seq := by
  induction seq generalizing τ with
  | nil => simp only [applySeq_nil, mul_one]
  | cons t ts ih =>
    simp only [applySeq_cons]
    rw [ih (τ * transpositionToPerm t), ih (1 * transpositionToPerm t)]
    simp only [one_mul, mul_assoc]

/-! ### Auxiliary Lemmas for transpositionToPerm -/

lemma transpositionToPerm_mk {α : Type*} [DecidableEq α] (a b : α) :
    transpositionToPerm s(a, b) = swap a b := rfl

/-- If an element is not in a transposition, the swap fixes it. -/
lemma transpositionToPerm_apply_of_not_mem {α : Type*} [DecidableEq α]
    (t : Transposition α) (a : α) (ha : a ∉ t) :
    transpositionToPerm t a = a := by
  induction t using Sym2.ind with
  | _ x y =>
    simp only [transpositionToPerm_mk]
    simp only [Sym2.mem_iff, not_or] at ha
    exact swap_apply_of_ne_of_ne ha.1 ha.2

/-- Applying a sequence of swaps that don't involve `a` leaves `a` fixed. -/
lemma applySeq_apply_of_not_mem {α : Type*} [DecidableEq α]
    (σ : Perm α) (seq : TranspositionSeq α) (a : α)
    (hseq : ∀ t ∈ seq, a ∉ t) :
    (applySeq σ seq) a = σ a := by
  induction seq generalizing σ with
  | nil => rfl
  | cons t ts ih =>
    rw [applySeq_cons]
    have ht : a ∉ t := hseq t List.mem_cons_self
    have hts : ∀ t' ∈ ts, a ∉ t' := fun t' ht' => hseq t' (List.mem_cons_of_mem t ht')
    rw [ih (σ * transpositionToPerm t) hts]
    simp only [Perm.mul_apply]
    rw [transpositionToPerm_apply_of_not_mem t a ht]

/-- Key helper: when a sequence starts with s(a, b) and the tail doesn't involve b,
    applying the sequence to b yields a.

    Proof: (applySeq 1 (s(a,b) :: rest)) b = (swap a b * applySeq 1 rest) b
         = swap a b ((applySeq 1 rest) b) = swap a b b = a

    This pattern appears in phase1_sends_c0_to_x and phase2_sends_ci1_to_y. -/
lemma applySeq_first_swap_sends {α : Type*} [DecidableEq α]
    (a b : α) (rest : TranspositionSeq α)
    (hrest : ∀ t ∈ rest, b ∉ t) :
    (applySeq 1 (s(a, b) :: rest)) b = a := by
  simp only [applySeq_cons, one_mul]
  rw [applySeq_mul_one, Perm.mul_apply]
  rw [applySeq_apply_of_not_mem 1 rest b hrest]
  simp only [Perm.one_apply, transpositionToPerm_mk, swap_apply_right]

/-- Key helper: when a sequence ends with s(a, b) and the init doesn't involve a,
    applying the sequence to a yields b.

    Proof: (applySeq 1 (init ++ [s(a,b)])) a
         = (applySeq 1 init * swap a b) a
         = (applySeq 1 init) (swap a b a)
         = (applySeq 1 init) b
         = b (since a not in init means b reaches end unchanged through init)

    Wait, that's not quite right. Let me think again.
    Actually: seq = init ++ [s(a,b)]
    applySeq 1 seq = applySeq (applySeq 1 init) [s(a,b)]
                   = (applySeq 1 init) * s(a,b)
    When applied to a:
    ((applySeq 1 init) * s(a,b)) a = (applySeq 1 init) (s(a,b) a)
                                   = (applySeq 1 init) b
    Now if b ∉ init, then (applySeq 1 init) b = b. -/
lemma applySeq_last_swap_sends {α : Type*} [DecidableEq α]
    (a b : α) (init : TranspositionSeq α)
    (hinit : ∀ t ∈ init, b ∉ t) :
    (applySeq 1 (init ++ [s(a, b)])) a = b := by
  rw [applySeq_append, applySeq_singleton, applySeq_mul_one, Perm.mul_apply]
  rw [transpositionToPerm_mk, swap_apply_left]
  exact applySeq_apply_of_not_mem 1 init b hinit

/-! ## Part 2: The Core Constraint - Distinctness -/

/-- A sequence of transpositions is valid if all transpositions are distinct
    (no unordered pair appears twice). -/
def allDistinct {α : Type*} (seq : TranspositionSeq α) : Prop :=
  seq.Nodup

/-- Every transposition in the sequence involves at least one helper. -/
def allInvolveHelper {α : Type*} (seq : TranspositionSeq α) (x y : α) : Prop :=
  ∀ t ∈ seq, x ∈ t ∨ y ∈ t

/-! ## Part 3: The Keeler Algorithm for a Single Cycle -/

/-- Produce the transposition sequence to invert a single cycle.

    ## Parameters

    - `cycle`: A list `[c₀, c₁, ..., cₖ₋₁]` representing the k-cycle c₀ → c₁ → ... → cₖ₋₁ → c₀
    - `i`: Split point index (0-indexed). Must satisfy `0 ≤ i < k-1`.
    - `x, y`: Fresh helper elements not in the cycle, with x ≠ y.

    ## Correspondence to Mathematical Notation

    The mathematical formula uses 1-indexed notation πⱼ where πⱼ = cycle[j-1]:
    - π₁ = cycle[0], π₂ = cycle[1], ..., πₖ = cycle[k-1]

    For split point i (0-indexed), the mathematical split point is i+1.

    ## Generated Sequence

    Using 0-indexed list access:
    - **Phase 1**: `(x, cycle[0]), (x, cycle[1]), ..., (x, cycle[i])` — (i+1) transpositions
    - **Phase 2**: `(y, cycle[i+1]), (y, cycle[i+2]), ..., (y, cycle[k-1])` — (k-1-i) transpositions
    - **Phase 3**: `(x, cycle[i+1])` — 1 transposition
    - **Phase 4**: `(y, cycle[0])` — 1 transposition

    **Total**: (i+1) + (k-1-i) + 1 + 1 = k + 2 transpositions.

    ## Constraint Rationale

    The constraint `i < cycle.length - 1` (i.e., `i ≤ k-2`) ensures:
    - Phase 1 has at least 1 element (cycle[0] always exists since k ≥ 2)
    - Phase 2 has at least 1 element (cycle[i+1] exists since i+1 ≤ k-1)
    - Phase 3's cycle[i+1] is valid
    - Phase 4's cycle[0] is always valid

    ## Result

    After applying this sequence to the cycle permutation, all cycle elements are
    restored to their original positions, but helpers x and y end up swapped.
-/
def keelerCycleSwaps {α : Type*} [DecidableEq α]
    (cycle : List α)
    (i : Nat)
    (x y : α)
    (_hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (_hx_notin : x ∉ cycle)
    (_hy_notin : y ∉ cycle)
    (_hxy : x ≠ y)
    (_hcycle_nodup : cycle.Nodup) : TranspositionSeq α :=
  let k := cycle.length
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  -- Phase 1: (x, cycle[0]), (x, cycle[1]), ..., (x, cycle[i]) — (i+1) transpositions
  let phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
    have hj_lt : j < k := by simp only [List.mem_range] at hj; omega
    s(x, cycle.get ⟨j, hj_lt⟩)
  -- Phase 2: (y, cycle[i+1]), ..., (y, cycle[k-1]) — (k-1-i) transpositions
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
    have hidx : i + 1 + j < k := by simp only [List.mem_range] at hj; omega
    s(y, cycle.get ⟨i + 1 + j, hidx⟩)
  -- Phase 3: (x, cycle[i+1]) — 1 transposition
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  -- Phase 4: (y, cycle[0]) — 1 transposition
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  phase1 ++ phase2 ++ phase3 ++ phase4

/-! ## Part 4: Properties of the Single-Cycle Algorithm -/

/-- The cycle permutation: maps c₀ → c₁ → ... → cₖ₋₁ → c₀.

    Note: `formPerm` produces a valid permutation even without the nodup hypothesis,
    but we include it for semantic clarity (a "cycle" should have distinct elements). -/
def cyclePerm {α : Type*} [DecidableEq α] (cycle : List α) (_hnodup : cycle.Nodup) : Perm α :=
  cycle.formPerm

/- ORPHAN LEMMAS (commented out 2025-11-26)
   These lemmas represent an earlier proof strategy that was superseded by
   the `seq_sends_*` family of lemmas which use inline membership proofs.
   See PROOF_AUDIT.md for analysis.

/-- Helper: c[0] is not in any phase 1 swap with index > 0.

    Phase 1 swaps are s(x, c[j]) for j = 0, 1, ..., i.
    For j > 0, c[0] ≠ x (since x ∉ cycle) and c[0] ≠ c[j] (by nodup). -/
lemma c0_not_in_phase1_tail {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x : α)
    (hcycle_len : cycle.length ≥ 2)
    (hx_notin : x ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    let c0 := cycle.get ⟨0, by omega⟩
    ∀ j : Nat, ∀ (hj : j < i), ∀ (hj_lt : j + 1 < k),
      c0 ∉ s(x, cycle.get ⟨j + 1, hj_lt⟩) := by
  intro k c0 j hj hj_lt
  simp only [Sym2.mem_iff, not_or]
  constructor
  · -- c0 ≠ x since x ∉ cycle
    intro heq
    exact hx_notin (heq ▸ List.get_mem cycle ⟨0, by omega⟩)
  · -- c0 ≠ c[j+1] since nodup and j+1 ≠ 0
    intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega

/-- Helper: c[0] is not in any phase 2 swap.

    Phase 2 swaps are s(y, c[i+1+j]) for j = 0, 1, ..., k-i-2.
    c[0] ≠ y (since y ∉ cycle) and c[0] ≠ c[i+1+j] (by nodup, since i+1+j > 0). -/
lemma c0_not_in_phase2 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    let c0 := cycle.get ⟨0, by omega⟩
    ∀ j : Nat, ∀ (hj : j < k - i - 1),
      c0 ∉ s(y, cycle.get ⟨i + 1 + j, by omega⟩) := by
  intro k c0 j _hj
  simp only [Sym2.mem_iff, not_or]
  constructor
  · -- c0 ≠ y since y ∉ cycle
    intro heq
    exact hy_notin (heq ▸ List.get_mem cycle ⟨0, by omega⟩)
  · -- c0 ≠ c[i+1+j] since nodup and i+1+j > 0
    intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega

/-- Helper: If a ∉ rest, then applySeq on (t :: rest) equals applying t then propagating. -/
lemma applySeq_cons_not_in_rest {α : Type*} [DecidableEq α]
    (σ : Perm α) (t : Transposition α) (rest : TranspositionSeq α)
    (a : α) (ha_rest : ∀ s ∈ rest, a ∉ s) :
    (applySeq σ (t :: rest)) a = (σ * transpositionToPerm t) a := by
  rw [applySeq_cons, applySeq_apply_of_not_mem _ _ a ha_rest]

/-- Helper: c[0] is not in phase 3.

    Phase 3 is s(x, c[i+1]).
    c[0] ≠ x (since x ∉ cycle) and c[0] ≠ c[i+1] (by nodup, since i+1 > 0). -/
lemma c0_not_in_phase3 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    let c0 := cycle.get ⟨0, by omega⟩
    let ci1 := cycle.get ⟨i + 1, by omega⟩
    c0 ∉ s(x, ci1) := by
  intro _k c0 ci1
  simp only [Sym2.mem_iff, not_or]
  constructor
  · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨0, by omega⟩)
  · intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega
-/

/-- Helper: After applying keeler swaps, x maps to y.

    Proof trace for x:
    - σ(x) = x (x not in cycle)
    - After swap(x, c[0]): x → c[0]
    - Remaining phase1/2/3 swaps: c[0] fixed (c[0] ≠ x, c[0] ≠ y, c[0] ≠ c[j] for j > 0)
    - Phase4 swap(y, c[0]): c[0] → y -/

/- More orphan lemmas (commented out 2025-11-26)

-- Helper: x is not in phase4's transposition s(y, c[0])
private lemma x_not_in_phase4 {α : Type*} [DecidableEq α]
    (cycle : List α) (x y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hx_notin : x ∉ cycle)
    (hxy : x ≠ y) :
    let c0 := cycle.get ⟨0, by omega⟩
    x ∉ s(y, c0) := by
  intro c0
  simp only [Sym2.mem_iff, not_or]
  constructor
  · exact hxy
  · intro heq
    exact hx_notin (heq ▸ List.get_mem cycle ⟨0, by omega⟩)

-- Helper: x is not in any phase2 transposition s(y, c[j]) for j > i
private lemma x_not_in_phase2 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hxy : x ≠ y) :
    let k := cycle.length
    ∀ j : Nat, ∀ (hj : j < k - i - 1),
      x ∉ s(y, cycle.get ⟨i + 1 + j, by omega⟩) := by
  intro k j _hj
  simp only [Sym2.mem_iff, not_or]
  constructor
  · exact hxy
  · intro heq
    exact hx_notin (heq ▸ List.get_mem cycle _)

-- Helper: After applying phase4 to x, we still have x
private lemma phase4_fixes_x {α : Type*} [DecidableEq α]
    (cycle : List α) (x y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hx_notin : x ∉ cycle)
    (hxy : x ≠ y) :
    let k := cycle.length
    have hk_pos : 0 < k := by omega
    let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
    transpositionToPerm (s(y, cycle.get ⟨0, hk_pos⟩)) x = x := by
  intro k hk_pos
  rw [transpositionToPerm_mk]
  apply swap_apply_of_ne_of_ne
  · exact hxy
  · intro heq
    exact hx_notin (heq ▸ List.get_mem cycle ⟨0, hk_pos⟩)

-- Helper: c[i+1] is not in phase2 transpositions except for s(y, c[i+1])
-- More precisely: c[i+1] is not in s(y, c[i+1+j+1]) for j ≥ 0
private lemma ci1_not_in_phase2_tail {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    let ci1 := cycle.get ⟨i + 1, by omega⟩
    ∀ j : Nat, ∀ (hj : j + 1 < k - i - 1),
      ci1 ∉ s(y, cycle.get ⟨i + 1 + (j + 1), by omega⟩) := by
  intro k ci1 j hj
  simp only [Sym2.mem_iff, not_or]
  constructor
  · intro heq
    exact hy_notin (heq ▸ List.get_mem cycle ⟨i + 1, by omega⟩)
  · intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega

-- Helper: y is not in any phase1 transposition s(x, c[j])
private lemma y_not_in_phase1 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (_hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y) :
    let k := cycle.length
    ∀ j : Nat, ∀ (hj : j < i + 1),
      y ∉ s(x, cycle.get ⟨j, Nat.lt_trans hj (Nat.add_lt_of_lt_sub hi_valid)⟩) := by
  intro k j _hj
  simp only [Sym2.mem_iff, not_or]
  constructor
  · exact hxy.symm
  · intro heq
    exact hy_notin (heq ▸ List.get_mem cycle _)
-/

-- Helper: apply all of phase2 to c[i+1], resulting in y
-- Strategy: first swap s(y, c[i+1]) sends c[i+1] to y, remaining swaps fix y
--
-- Proof sketch:
-- - phase2 = [s(y, c[i+1]), s(y, c[i+2]), ..., s(y, c[k-1])]
-- - applySeq 1 phase2 = s(y, c[i+1]) * s(y, c[i+2]) * ... * s(y, c[k-1])
-- - Evaluated at ci1 = c[i+1]:
--   - rightmost swaps fix ci1 (ci1 ≠ y, ci1 ≠ c[j] for j > i+1 by nodup)
--   - leftmost swap s(y, ci1) sends ci1 to y
private lemma phase2_sends_ci1_to_y {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (y : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hi1_lt : i + 1 < k := by omega
    let ci1 := cycle.get ⟨i + 1, hi1_lt⟩
    let phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
      have hidx : i + 1 + j < k := by simp only [List.mem_range] at hj; omega
      s(y, cycle.get ⟨i + 1 + j, hidx⟩)
    (applySeq 1 phase2) ci1 = y := by
  intro k hi1_lt ci1 phase2
  -- The strategy: ci1 is not in any element of phase2 except the first one s(y, ci1),
  -- so we can use applySeq_apply_of_not_mem on the tail, then apply the head swap.
  -- Since (applySeq 1 [t]) ci1 = t(ci1) for a single element, and the first element
  -- is s(y, ci1), we get (applySeq 1 phase2) ci1 = y.
  --
  -- Direct approach: show ci1 is fixed by all but first swap, then sent to y by first.
  have hlen : k - i - 1 ≥ 1 := by omega
  have hphase2_ne : phase2 ≠ [] := by
    simp only [phase2, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
    omega
  -- Key fact: ci1 ∉ t for all t in phase2 except when t = s(y, ci1)
  -- For t = s(y, c[i+1+j]), ci1 ∉ t iff j ≠ 0 (since ci1 ≠ y and ci1 ≠ c[i+1+j] for j ≠ 0)
  have hci1_not_in_tail : ∀ t ∈ phase2.tail, ci1 ∉ t := by
    intro t ht
    have hmem_phase2 : t ∈ phase2 := List.mem_of_mem_tail ht
    simp only [phase2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem_phase2
    obtain ⟨j, hj_mem, rfl⟩ := hmem_phase2
    simp only [Sym2.mem_iff, not_or]
    constructor
    · -- ci1 ≠ y since y ∉ cycle
      intro heq
      exact hy_notin (heq ▸ List.get_mem cycle ⟨i + 1, hi1_lt⟩)
    · -- ci1 ≠ c[i+1+j] when j comes from tail (j > 0)
      intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      -- hinj says i + 1 = i + 1 + j, so j = 0
      -- But j > 0 because t is in the tail
      simp only [List.mem_range] at hj_mem
      -- Need to prove j ≠ 0
      have hj_ne_0 : j ≠ 0 := by
        intro hj_eq
        subst hj_eq
        -- If j = 0, then t = s(y, c[i+1]) is the head of phase2
        -- But t ∈ phase2.tail, which contradicts nodup
        -- Show phase2 is nodup
        have hphase2_nodup : phase2.Nodup := by
          simp only [phase2]
          apply List.Nodup.map
          · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            simp only [Sym2.eq_iff] at hab
            simp only [List.mem_range] at ha hb
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · -- y = y and c[i+1+a] = c[i+1+b]
              have := hcycle_nodup.get_inj_iff.mp h2
              simp only [Fin.mk.injEq] at this
              simp only [Subtype.mk.injEq]
              omega
            · -- y = c[i+1+b] - contradiction since y ∉ cycle
              exfalso
              exact hy_notin (h1 ▸ List.get_mem cycle _)
          · exact List.nodup_attach.mpr List.nodup_range
        -- phase2 = head :: tail where head ∉ tail (by nodup)
        rw [← List.cons_head_tail hphase2_ne] at hphase2_nodup
        have hhead_not_in_tail := (List.nodup_cons.mp hphase2_nodup).1
        -- t = s(y, c[i+1+0]) = s(y, c[i+1]) should equal head
        -- Show t equals head when j = 0
        have : s(y, cycle.get ⟨i + 1 + 0, by omega⟩) = phase2.head hphase2_ne := by
          simp only [phase2, add_zero]
          conv_rhs => rw [List.head_map hphase2_ne]
          -- Now show the function applied to attach.head equals s(y, ci1)
          simp only [List.head_attach]
          have hrange_head : (List.range (k - i - 1)).head
              (by simp [List.range_eq_nil]; omega) = 0 := by
            rw [List.head_range]
          simp only [hrange_head, add_zero]
        exact hhead_not_in_tail (this ▸ ht)
      omega
  -- Now use the decomposition: phase2 = head :: tail
  rw [← List.cons_head_tail hphase2_ne]
  -- Compute the head
  have hhead : phase2.head hphase2_ne = s(y, ci1) := by
    simp only [phase2]
    conv_lhs => rw [List.head_map (by simp [List.attach_eq_nil_iff, List.range_eq_nil]; omega)]
    congr 1
    simp only [List.head_attach]
    have hrange_head : (List.range (k - i - 1)).head (by simp [List.range_eq_nil]; omega) = 0 := by
      rw [List.head_range]
    simp only [hrange_head, add_zero]
    rfl
  rw [hhead]
  exact applySeq_first_swap_sends y ci1 phase2.tail hci1_not_in_tail

-- Helper: apply all of phase1 to y, result is still y
-- y is not in any transposition s(x, c[j]) since y ≠ x and y ∉ cycle
private lemma phase1_fixes_y {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (_hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y) :
    let k := cycle.length
    let phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
      have hj_lt : j < k := by simp only [List.mem_range] at hj; omega
      s(x, cycle.get ⟨j, hj_lt⟩)
    (applySeq 1 phase1) y = y := by
  intro k phase1
  apply applySeq_apply_of_not_mem
  intro t ht
  simp only [phase1, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
  obtain ⟨j, _, rfl⟩ := ht
  simp only [Sym2.mem_iff, not_or]
  constructor
  · exact hxy.symm
  · intro heq
    exact hy_notin (heq ▸ List.get_mem cycle _)

-- Helper: phase2 fixes c0 (c0 is not in any swap s(y, c[j]) for j > 0)
-- c0 ≠ y since y ∉ cycle, and c0 ≠ c[j] for j > 0 by nodup
private lemma phase2_fixes_c0 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (y : α)
    (hcycle_len : cycle.length ≥ 2)
    (_hi_valid : i < cycle.length - 1)
    (hy_notin : y ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hk_pos : 0 < k := by omega
    let c0 := cycle.get ⟨0, hk_pos⟩
    let phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
      have hidx : i + 1 + j < k := by simp only [List.mem_range] at hj; omega
      s(y, cycle.get ⟨i + 1 + j, hidx⟩)
    (applySeq 1 phase2) c0 = c0 := by
  intro k hk_pos c0 phase2
  apply applySeq_apply_of_not_mem
  intro t ht
  simp only [phase2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
  obtain ⟨j, hj_mem, rfl⟩ := ht
  simp only [Sym2.mem_iff, not_or]
  constructor
  · -- c0 ≠ y since y ∉ cycle
    intro heq
    exact hy_notin (heq ▸ List.get_mem cycle ⟨0, hk_pos⟩)
  · -- c0 ≠ c[i+1+j] since nodup and i+1+j > 0
    intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega

-- Helper: phase1 sends c0 to x
-- phase1 = [s(x, c0), s(x, c1), ..., s(x, ci)]
-- When applied right-to-left: s(x, ci)..s(x, c1) fix c0, then s(x, c0) sends c0 → x
private lemma phase1_sends_c0_to_x {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hk_pos : 0 < k := by omega
    let c0 := cycle.get ⟨0, hk_pos⟩
    let phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
      have hj_lt : j < k := by simp only [List.mem_range] at hj; omega
      s(x, cycle.get ⟨j, hj_lt⟩)
    (applySeq 1 phase1) c0 = x := by
  intro k hk_pos c0 phase1
  -- phase1 = [s(x, c0), s(x, c1), ..., s(x, ci)]
  -- Strategy: c0 is not in any element of phase1 except the first one s(x, c0),
  -- so we use applySeq_first_swap_sends.
  have hlen : i + 1 ≥ 1 := by omega
  have hphase1_ne : phase1 ≠ [] := by
    simp only [phase1, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
    omega
  -- Key fact: c0 ∉ t for all t in phase1.tail
  have hc0_not_in_tail : ∀ t ∈ phase1.tail, c0 ∉ t := by
    intro t ht
    have hmem_phase1 : t ∈ phase1 := List.mem_of_mem_tail ht
    simp only [phase1, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem_phase1
    obtain ⟨j, hj_mem, rfl⟩ := hmem_phase1
    simp only [Sym2.mem_iff, not_or]
    constructor
    · -- c0 ≠ x since x ∉ cycle
      intro heq
      exact hx_notin (heq ▸ List.get_mem cycle ⟨0, hk_pos⟩)
    · -- c0 ≠ c[j] when j comes from tail (j > 0)
      intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      simp only [List.mem_range] at hj_mem
      -- Need to prove j ≠ 0
      have hj_ne_0 : j ≠ 0 := by
        intro hj_eq
        subst hj_eq
        -- If j = 0, then t = s(x, c[0]) is the head of phase1
        -- But t ∈ phase1.tail, which contradicts nodup
        have hphase1_nodup : phase1.Nodup := by
          simp only [phase1]
          apply List.Nodup.map
          · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            simp only [Sym2.eq_iff] at hab
            simp only [List.mem_range] at ha hb
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · -- x = x and c[a] = c[b]
              have := hcycle_nodup.get_inj_iff.mp h2
              simp only [Fin.mk.injEq] at this
              simp only [Subtype.mk.injEq]
              omega
            · -- x = c[b] - contradiction since x ∉ cycle
              exfalso
              exact hx_notin (h1 ▸ List.get_mem cycle _)
          · exact List.nodup_attach.mpr List.nodup_range
        rw [← List.cons_head_tail hphase1_ne] at hphase1_nodup
        have hhead_not_in_tail := (List.nodup_cons.mp hphase1_nodup).1
        -- t = s(x, c[0]) should equal head when j = 0
        have : s(x, cycle.get ⟨0, by omega⟩) = phase1.head hphase1_ne := by
          simp only [phase1]
          conv_rhs => rw [List.head_map hphase1_ne]
          simp only [List.head_attach]
          simp only [List.head_range]
        exact hhead_not_in_tail (this ▸ ht)
      omega
  -- Now use the decomposition: phase1 = head :: tail
  rw [← List.cons_head_tail hphase1_ne]
  -- Compute the head
  have hhead : phase1.head hphase1_ne = s(x, c0) := by
    simp only [phase1]
    conv_lhs => rw [List.head_map hphase1_ne]
    simp only [List.head_attach]
    simp only [List.head_range]
    rfl
  rw [hhead]
  exact applySeq_first_swap_sends x c0 phase1.tail hc0_not_in_tail

-- Helper: phase3 fixes c0 (c0 ≠ x since x ∉ cycle, c0 ≠ ci1 by nodup)
private lemma phase3_fixes_c0 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x : α)
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hk_pos : 0 < k := by omega
    have hi1_lt : i + 1 < k := by omega
    let c0 := cycle.get ⟨0, hk_pos⟩
    let ci1 := cycle.get ⟨i + 1, hi1_lt⟩
    let phase3 := [s(x, ci1)]
    (applySeq 1 phase3) c0 = c0 := by
  intro k hk_pos hi1_lt c0 ci1 phase3
  simp only [phase3, applySeq_singleton, one_mul, transpositionToPerm_mk]
  apply swap_apply_of_ne_of_ne
  · -- c0 ≠ x since x ∉ cycle
    intro heq
    exact hx_notin (heq ▸ List.get_mem cycle ⟨0, hk_pos⟩)
  · -- c0 ≠ ci1 by nodup (0 ≠ i+1)
    intro heq
    have hinj := hcycle_nodup.get_inj_iff.mp heq
    simp only [Fin.mk.injEq] at hinj
    omega

/-- Helper: After applying keeler swaps, x maps to y.

    Proof trace for x (right-to-left through the sequence):
    1. phase4 s(y, c[0]): x → x (x ∉ {y, c[0]})
    2. phase3 s(x, c[i+1]): x → c[i+1]
    3. phase2 (reversed): c[i+1] → y (via s(y, c[i+1]))
    4. phase1 (reversed): y → y (y not in any swap)
    5. σ: y → y (y not in cycle) -/
lemma keeler_cycle_inverts_at_x {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    let σ := cyclePerm cycle hcycle_nodup
    (applySeq σ seq) x = y := by
  intro seq σ
  -- Step 1: Unfold keelerCycleSwaps to expose the 4 phases
  let k := cycle.length
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
    have hj_lt : j < k := by simp only [List.mem_range] at hj; omega
    s(x, cycle.get ⟨j, hj_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
    have hidx : i + 1 + j < k := by simp only [List.mem_range] at hj; omega
    s(y, cycle.get ⟨i + 1 + j, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let ci1 := cycle.get ⟨i + 1, hi1_lt⟩
  let c0 := cycle.get ⟨0, hk_pos⟩

  -- The sequence is phase1 ++ phase2 ++ phase3 ++ phase4
  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl

  -- Step 2: Decompose using applySeq_append
  rw [hseq]
  simp only [applySeq_append]

  -- Step 3: phase4 fixes x (since x ∉ {y, c0})
  have h_phase4 : (applySeq (applySeq (applySeq (applySeq σ phase1) phase2) phase3) phase4) x =
                  (applySeq (applySeq (applySeq σ phase1) phase2) phase3) x := by
    simp only [phase4, applySeq_singleton, Perm.mul_apply, transpositionToPerm_mk]
    rw [swap_apply_of_ne_of_ne hxy]
    intro heq
    exact hx_notin (heq ▸ List.get_mem cycle ⟨0, hk_pos⟩)
  rw [h_phase4]

  -- Step 4: phase3 sends x to ci1 (since phase3 = [s(x, ci1)])
  have h_phase3 : (applySeq (applySeq (applySeq σ phase1) phase2) phase3) x =
                  (applySeq (applySeq σ phase1) phase2) ci1 := by
    simp only [phase3, applySeq_singleton, Perm.mul_apply, transpositionToPerm_mk]
    rw [swap_apply_left]
  rw [h_phase3]

  -- Step 5: Use applySeq_mul_one to factor out the base permutation
  have h_factor : applySeq (applySeq σ phase1) phase2 =
                  (applySeq σ phase1) * applySeq 1 phase2 := applySeq_mul_one _ _
  rw [h_factor, Perm.mul_apply]

  -- Step 6: phase2 sends ci1 to y
  have h_phase2 : (applySeq 1 phase2) ci1 = y := by
    exact phase2_sends_ci1_to_y cycle i y hcycle_len hi_valid hy_notin hcycle_nodup
  rw [h_phase2]

  -- Step 7: Factor applySeq σ phase1 using applySeq_mul_one
  have h_factor2 : applySeq σ phase1 = σ * applySeq 1 phase1 := applySeq_mul_one _ _
  rw [h_factor2, Perm.mul_apply]

  -- Step 8: phase1 fixes y
  have h_phase1 : (applySeq 1 phase1) y = y := by
    exact phase1_fixes_y cycle i x y hcycle_len hi_valid hy_notin hxy
  rw [h_phase1]

  -- Step 9: σ fixes y (since y ∉ cycle)
  exact List.formPerm_apply_of_notMem hy_notin

/-- Helper: After applying keeler swaps, y maps to x. -/
lemma keeler_cycle_inverts_at_y {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    let σ := cyclePerm cycle hcycle_nodup
    (applySeq σ seq) y = x := by
  intro seq σ
  -- Step 1: Unfold keelerCycleSwaps to expose the 4 phases
  let k := cycle.length
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
    have hj_lt : j < k := by simp only [List.mem_range] at hj; omega
    s(x, cycle.get ⟨j, hj_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
    have hidx : i + 1 + j < k := by simp only [List.mem_range] at hj; omega
    s(y, cycle.get ⟨i + 1 + j, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let c0 := cycle.get ⟨0, hk_pos⟩

  -- The sequence is phase1 ++ phase2 ++ phase3 ++ phase4
  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl

  -- Step 2: Decompose using applySeq_append
  rw [hseq]
  simp only [applySeq_append]

  -- Step 3: phase4 sends y to c0 (since phase4 = [s(y, c0)])
  have h_phase4 : (applySeq (applySeq (applySeq (applySeq σ phase1) phase2) phase3) phase4) y =
                  (applySeq (applySeq (applySeq σ phase1) phase2) phase3) c0 := by
    simp only [phase4, applySeq_singleton, Perm.mul_apply, transpositionToPerm_mk]
    rw [swap_apply_left]
  rw [h_phase4]

  -- Step 4: Use applySeq_mul_one to factor out the base permutation for phase3
  have h_factor3 : applySeq (applySeq (applySeq σ phase1) phase2) phase3 =
                   (applySeq (applySeq σ phase1) phase2) * applySeq 1 phase3 := applySeq_mul_one _ _
  rw [h_factor3, Perm.mul_apply]

  -- Step 5: phase3 fixes c0
  have h_phase3 : (applySeq 1 phase3) c0 = c0 := by
    exact phase3_fixes_c0 cycle i x hcycle_len hi_valid hx_notin hcycle_nodup
  rw [h_phase3]

  -- Step 6: Use applySeq_mul_one to factor out the base permutation for phase2
  have h_factor2 : applySeq (applySeq σ phase1) phase2 =
                   (applySeq σ phase1) * applySeq 1 phase2 := applySeq_mul_one _ _
  rw [h_factor2, Perm.mul_apply]

  -- Step 7: phase2 fixes c0
  have h_phase2 : (applySeq 1 phase2) c0 = c0 := by
    exact phase2_fixes_c0 cycle i y hcycle_len hi_valid hy_notin hcycle_nodup
  rw [h_phase2]

  -- Step 8: Factor applySeq σ phase1 using applySeq_mul_one
  have h_factor1 : applySeq σ phase1 = σ * applySeq 1 phase1 := applySeq_mul_one _ _
  rw [h_factor1, Perm.mul_apply]

  -- Step 9: phase1 sends c0 to x
  have h_phase1 : (applySeq 1 phase1) c0 = x := by
    exact phase1_sends_c0_to_x cycle i x hcycle_len hi_valid hx_notin hcycle_nodup
  rw [h_phase1]

  -- Step 10: σ fixes x (since x ∉ cycle)
  exact List.formPerm_apply_of_notMem hx_notin

-- Helper for case j = 0: c[0] → c[k-1]
-- Trace: c[0] →(p4) y →(p3) y →(p2) c[k-1] →(p1) c[k-1]
private lemma seq_sends_c0_to_ck1 {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hk_pos : 0 < k := by omega
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    (applySeq 1 seq) (cycle.get ⟨0, hk_pos⟩) = cycle.get ⟨k - 1, by omega⟩ := by
  intro k hk_pos seq
  -- Unfold seq into its 4 phases
  have hi1_lt : i + 1 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨m, hm⟩ =>
    have hm_lt : m < k := by simp only [List.mem_range] at hm; omega
    s(x, cycle.get ⟨m, hm_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨m, hm⟩ =>
    have hidx : i + 1 + m < k := by simp only [List.mem_range] at hm; omega
    s(y, cycle.get ⟨i + 1 + m, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let c0 := cycle.get ⟨0, hk_pos⟩
  let ck1 := cycle.get ⟨k - 1, by omega⟩

  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl

  -- Decompose using applySeq_append
  rw [hseq]
  simp only [applySeq_append]

  -- Step 1: phase4 sends c0 to y (swap y c0 applied to c0 gives y)
  have h_p4 : (applySeq 1 phase4) c0 = y := by
    simp only [phase4, applySeq_singleton, one_mul, transpositionToPerm_mk]
    exact swap_apply_right y c0

  -- Step 2: phase3 fixes y (y ∉ {x, ci1})
  have h_p3 : (applySeq 1 phase3) y = y := by
    simp only [phase3, applySeq_singleton, one_mul, transpositionToPerm_mk]
    apply swap_apply_of_ne_of_ne
    · exact hxy.symm
    · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨i + 1, hi1_lt⟩)

  -- Step 3: phase2 sends y to c[k-1]
  -- phase2 = [s(y, c[i+1]), s(y, c[i+2]), ..., s(y, c[k-1])]
  -- Rightmost s(y, c[k-1]) is applied first, sending y to c[k-1]
  -- Remaining swaps fix c[k-1]
  have h_p2 : (applySeq 1 phase2) y = ck1 := by
    -- phase2 = init ++ [s(y, ck1)] where init = [s(y, c[i+1]), ..., s(y, c[k-2])]
    -- Use applySeq_last_swap_sends: (applySeq 1 (init ++ [s(y, ck1)])) y = ck1
    -- provided ck1 ∉ t for all t ∈ init
    have hlen : k - i - 1 ≥ 1 := by omega
    have hphase2_ne : phase2 ≠ [] := by
      simp only [phase2, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
      omega
    have hrange_ne : List.range (k - i - 1) ≠ [] := by simp [List.range_eq_nil]; omega
    have hattach_ne : (List.range (k - i - 1)).attach ≠ [] := by
      simp [List.attach_eq_nil_iff]; omega
    -- The last element of phase2 is s(y, ck1)
    have hlast_eq : phase2.getLast hphase2_ne = s(y, ck1) := by
      simp only [phase2, List.getLast_map hphase2_ne, List.getLast_attach hattach_ne]
      congr 1
      simp only [ck1]
      congr 1
      have := List.getLast_range hrange_ne
      simp only [this]
      -- Need: i + 1 + (k - i - 1 - 1) = k - 1, given k ≥ 2 and i < k - 1
      congr 1
      ext
      simp only []  -- normalize Fin coercions
      -- Goal is: i + 1 + (k - i - 1 - 1) = k - 1
      -- From hlen: k - i - 1 ≥ 1, so k ≥ i + 2
      have hk_bound : k ≥ i + 2 := by omega
      omega
    -- Rewrite phase2 as dropLast ++ [getLast]
    have hsplit : phase2 = phase2.dropLast ++ [phase2.getLast hphase2_ne] :=
      (List.dropLast_append_getLast hphase2_ne).symm
    rw [hsplit, hlast_eq]
    -- Now apply applySeq_last_swap_sends
    apply applySeq_last_swap_sends
    -- Need to show ck1 ∉ t for all t ∈ phase2.dropLast
    intro t ht
    have hmem : t ∈ phase2 := List.dropLast_subset phase2 ht
    simp only [phase2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    obtain ⟨m, hm_range, rfl⟩ := hmem
    simp only [Sym2.mem_iff, not_or]
    simp only [List.mem_range] at hm_range
    constructor
    · -- ck1 ≠ y since y ∉ cycle
      intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨k - 1, by omega⟩)
    · -- ck1 ≠ c[i+1+m] since indices differ
      intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      -- hinj says k - 1 = i + 1 + m, so m = k - i - 2
      -- We need m < k - i - 2 (element is in dropLast, not the last)
      -- Prove this by showing phase2 is nodup and using dropLast properties
      have hphase2_nodup : phase2.Nodup := by
        simp only [phase2]
        apply List.Nodup.map
        · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          simp only [Sym2.eq_iff] at hab
          rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := hcycle_nodup.get_inj_iff.mp h2
            simp only [Fin.mk.injEq] at this
            simp only [Subtype.mk.injEq]
            omega
          · exfalso; exact hy_notin (h1 ▸ List.get_mem cycle _)
        · exact List.nodup_attach.mpr List.nodup_range
      -- t is in dropLast, so t ≠ getLast
      have hm_lt : i + 1 + m < k := by omega
      have hne_last : s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) ≠ phase2.getLast hphase2_ne := by
        rw [hlast_eq]
        intro heq
        -- heq : s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) = s(y, ck1)
        -- use that t ∈ dropLast and t = getLast would contradict nodup
        have hmem_again : s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) ∈ phase2.dropLast := ht
        rw [heq, ← hlast_eq] at hmem_again
        -- getLast is in dropLast, contradicting disjointness
        have hsplit2 := List.dropLast_append_getLast hphase2_ne
        have hnodup2 : (phase2.dropLast ++ [phase2.getLast hphase2_ne]).Nodup :=
          hsplit2.symm ▸ hphase2_nodup
        have := List.disjoint_of_nodup_append hnodup2
        exact this hmem_again (List.mem_singleton_self _)
      exfalso
      apply hne_last
      rw [hlast_eq]
      -- Need to show s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) = s(y, ck1)
      -- We have hinj : k - 1 = i + 1 + m from context
      congr 1
      simp only [ck1]
      -- Need: cycle.get ⟨i + 1 + m, hm_lt⟩ = cycle.get ⟨k - 1, _⟩
      -- Use hinj : k - 1 = i + 1 + m
      have hfin_eq : (⟨i + 1 + m, hm_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
        ext; exact hinj.symm
      simp only [hfin_eq]

  -- Step 4: phase1 fixes c[k-1] (c[k-1] ∉ {x, c0, c1, ..., ci})
  have h_p1 : (applySeq 1 phase1) ck1 = ck1 := by
    apply applySeq_apply_of_not_mem
    intro t ht
    simp only [phase1, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨m, hm_range, rfl⟩ := ht
    simp only [Sym2.mem_iff, not_or]
    constructor
    · -- c[k-1] ≠ x
      intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨k - 1, by omega⟩)
    · -- c[k-1] ≠ c[m] for m ≤ i
      intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      simp only [List.mem_range] at hm_range
      omega

  -- Combine using applySeq_mul_one step by step
  -- Goal: (applySeq (applySeq (applySeq (applySeq 1 phase1) phase2) phase3) phase4) c0 = ck1
  -- Let base3 = applySeq (applySeq (applySeq 1 phase1) phase2) phase3
  -- Then applySeq base3 phase4 = base3 * applySeq 1 phase4
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p4]
  -- Goal: (applySeq (applySeq (applySeq 1 phase1) phase2) phase3) y = ck1
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p3]
  -- Goal: (applySeq (applySeq 1 phase1) phase2) y = ck1
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p2]
  -- Goal: (applySeq 1 phase1) ck1 = ck1
  exact h_p1

-- Helper for case 1 ≤ j ≤ i: c[j] → c[j-1] via phase1
-- Trace: c[j] →(p4) c[j] →(p3) c[j] →(p2) c[j] →(p1,swap j) x →(p1,< j) c[j-1]
private lemma seq_sends_cj_small {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (j : Nat) (hj : j < cycle.length)
    (hj_pos : j ≥ 1) (hj_le_i : j ≤ i) :
    let _ := cycle.length
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    (applySeq 1 seq) (cycle.get ⟨j, hj⟩) = cycle.get ⟨j - 1, by omega⟩ := by
  intro k seq
  -- Trace: c[j] →(p4) c[j] →(p3) c[j] →(p2) c[j] →(p1,swap j) x →(p1,< j) c[j-1]
  -- phase4, phase3, phase2 all fix c[j], then phase1 sends c[j] → x → c[j-1]
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨m, hm⟩ =>
    have hm_lt : m < k := by simp only [List.mem_range] at hm; omega
    s(x, cycle.get ⟨m, hm_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨m, hm⟩ =>
    have hidx : i + 1 + m < k := by simp only [List.mem_range] at hm; omega
    s(y, cycle.get ⟨i + 1 + m, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let cj := cycle.get ⟨j, hj⟩
  let cj1 := cycle.get ⟨j - 1, by omega⟩

  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl
  rw [hseq]
  simp only [applySeq_append]

  -- phase4 fixes c[j] (c[j] ≠ y, c[j] ≠ c0)
  have h_p4 : (applySeq 1 phase4) cj = cj := by
    simp only [phase4, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
    apply swap_apply_of_ne_of_ne
    · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega

  -- phase3 fixes c[j] (c[j] ≠ x, c[j] ≠ c[i+1])
  have h_p3 : (applySeq 1 phase3) cj = cj := by
    simp only [phase3, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
    apply swap_apply_of_ne_of_ne
    · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega

  -- phase2 fixes c[j] (c[j] ≠ y, c[j] ≠ c[m] for m > i)
  have h_p2 : (applySeq 1 phase2) cj = cj := by
    apply applySeq_apply_of_not_mem
    intro t ht
    simp only [phase2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨m, hm_range, rfl⟩ := ht
    simp only [Sym2.mem_iff, not_or, cj]
    simp only [List.mem_range] at hm_range
    constructor
    · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega  -- j ≤ i but i + 1 + m > i

  -- phase1 sends c[j] → x → c[j-1]
  -- phase1 = [s(x, c0), ..., s(x, ci)] with c[j] at position j
  -- Use: phase1 = phase1_before_j ++ [s(x, c[j])] ++ phase1_after_j
  -- where phase1_before_j sends x to c[j-1]
  have h_p1 : (applySeq 1 phase1) cj = cj1 := by
    -- phase1 = [s(x, c0), ..., s(x, ci)] has s(x, c[j]) at position j
    -- Trace right-to-left: c[j] →(after) c[j] →(s(x,cj)) x →(before) c[j-1]
    -- Strategy: use induction on the list structure

    have hphase1_len : phase1.length = i + 1 := by
      simp only [phase1, List.length_map, List.length_attach, List.length_range]

    -- Define the three parts explicitly
    let before := (List.range j).attach.map fun ⟨m, hm⟩ =>
      have hm_lt : m < k := by simp only [List.mem_range] at hm; omega
      s(x, cycle.get ⟨m, hm_lt⟩)
    let middle := [s(x, cj)]
    let after := (List.range (i - j)).attach.map fun ⟨m, hm⟩ =>
      have hidx : j + 1 + m < k := by simp only [List.mem_range] at hm; omega
      s(x, cycle.get ⟨j + 1 + m, hidx⟩)

    -- Show phase1 = before ++ middle ++ after via list equality
    have hsplit : phase1 = before ++ middle ++ after := by
      have hbefore_len : before.length = j := by
        simp only [before, List.length_map, List.length_attach, List.length_range]
      have hmiddle_len : middle.length = 1 := rfl
      have hafter_len : after.length = i - j := by
        simp only [after, List.length_map, List.length_attach, List.length_range]
      apply List.ext_getElem
      · simp only [List.length_append, hbefore_len, hmiddle_len, hafter_len, hphase1_len]
        omega
      · intro n hn1 hn2
        by_cases hn_lt_j : n < j
        · -- n < j: in before
          have h2 : n < (before ++ middle).length := by
            simp only [List.length_append, hbefore_len, hmiddle_len]; omega
          have h3 : n < before.length := by rw [hbefore_len]; omega
          simp only [List.getElem_append_left h3, List.getElem_append_left h2]
          simp only [before, List.getElem_map, List.getElem_attach, List.getElem_range]
          simp only [phase1, List.getElem_map, List.getElem_attach, List.getElem_range]
        · have hn_ge_j : n ≥ j := Nat.not_lt.mp hn_lt_j
          by_cases hn_eq_j : n = j
          · -- n = j: in middle
            have h2 : n < (before ++ middle).length := by
              simp only [List.length_append, hbefore_len, hmiddle_len]; omega
            have h3 : before.length ≤ n := by rw [hbefore_len]; omega
            rw [List.getElem_append_left h2, List.getElem_append_right h3]
            simp only [hbefore_len, hn_eq_j, Nat.sub_self, middle, List.getElem_singleton]
            simp only [phase1, List.getElem_map, List.getElem_attach, List.getElem_range, cj]
          · -- n > j: in after
            have hn_gt_j : n > j := Nat.lt_of_le_of_ne hn_ge_j (Ne.symm hn_eq_j)
            have hn_ge_j1 : n ≥ j + 1 := hn_gt_j
            have h2 : (before ++ middle).length ≤ n := by
              simp only [List.length_append, hbefore_len, hmiddle_len]; omega
            rw [List.getElem_append_right h2]
            simp only [List.length_append, hbefore_len, hmiddle_len]
            simp only [after, List.getElem_map, List.getElem_attach, List.getElem_range]
            simp only [phase1, List.getElem_map, List.getElem_attach, List.getElem_range]
            -- Goal: s(x, cycle.get ⟨n, _⟩) = s(x, cycle.get ⟨j + 1 + (n - (j + 1)), _⟩)
            -- Since n = j + 1 + (n - (j + 1)) when n ≥ j + 1, indices are equal
            have hn_eq : n = j + 1 + (n - (j + 1)) := by omega
            congr 1
            have hfin_eq : (⟨n, by omega⟩ : Fin k) = ⟨j + 1 + (n - (j + 1)), by omega⟩ := by
              ext; exact hn_eq
            simp only [hfin_eq]

    rw [hsplit]
    simp only [applySeq_append]

    -- Step 1: after fixes c[j] (all swaps involve c[m] for m > j)
    have h_after : (applySeq 1 after) cj = cj := by
      apply applySeq_apply_of_not_mem
      intro t ht
      simp only [after, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
      obtain ⟨m, hm_range, rfl⟩ := ht
      simp only [Sym2.mem_iff, not_or, cj]
      simp only [List.mem_range] at hm_range
      constructor
      · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
      · intro heq
        have hinj := hcycle_nodup.get_inj_iff.mp heq
        simp only [Fin.mk.injEq] at hinj
        omega  -- j ≠ j + 1 + m

    -- Step 2: s(x, c[j]) sends c[j] to x
    have h_mid : (applySeq 1 middle) cj = x := by
      simp only [middle, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
      exact swap_apply_right x (cycle.get ⟨j, hj⟩)

    -- Step 3: before sends x to c[j-1]
    have h_before : (applySeq 1 before) x = cj1 := by
      -- before = [s(x, c[0]), ..., s(x, c[j-1])]
      -- Last element s(x, c[j-1]) sends x to c[j-1], rest fix c[j-1]
      have hj_pos' : j > 0 := by omega
      have hbefore_ne : before ≠ [] := by
        simp only [before, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
        omega
      have hbefore_len : before.length = j := by
        simp only [before, List.length_map, List.length_attach, List.length_range]
      have hrange_ne : List.range j ≠ [] := by simp [List.range_eq_nil]; omega
      have hattach_ne : (List.range j).attach ≠ [] := by simp [List.attach_eq_nil_iff]; omega

      -- The last element of before is s(x, c[j-1])
      have hlast_eq : before.getLast hbefore_ne = s(x, cj1) := by
        simp only [before, List.getLast_map hbefore_ne, List.getLast_attach hattach_ne, cj1]
        congr 1
        have hlast_range := List.getLast_range hrange_ne
        simp only [hlast_range]

      -- Rewrite as dropLast ++ [getLast]
      have hsplit' : before = before.dropLast ++ [before.getLast hbefore_ne] :=
        (List.dropLast_append_getLast hbefore_ne).symm
      rw [hsplit', hlast_eq]

      -- Apply applySeq_last_swap_sends
      apply applySeq_last_swap_sends
      -- Need to show c[j-1] ∉ t for all t ∈ before.dropLast
      intro t ht
      have hmem : t ∈ before := List.dropLast_subset before ht
      simp only [before, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨m, hm_range, rfl⟩ := hmem
      simp only [Sym2.mem_iff, not_or]
      simp only [List.mem_range] at hm_range
      constructor
      · -- c[j-1] ≠ x
        intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨j - 1, by omega⟩)
      · -- c[j-1] ≠ c[m] for m < j-1 (since t ∈ dropLast)
        intro heq
        have hinj := hcycle_nodup.get_inj_iff.mp heq
        simp only [Fin.mk.injEq] at hinj
        -- m is in dropLast, so m < j - 1
        have hbefore_nodup : before.Nodup := by
          simp only [before]
          apply List.Nodup.map
          · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            simp only [Sym2.eq_iff] at hab
            rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
            · have := hcycle_nodup.get_inj_iff.mp h2
              simp only [Fin.mk.injEq] at this
              simp only [Subtype.mk.injEq]; omega
            · exfalso; exact hx_notin (h1 ▸ List.get_mem cycle _)
          · exact List.nodup_attach.mpr List.nodup_range

        -- t is in dropLast means t ≠ getLast
        have hm_lt : m < k := Nat.lt_trans hm_range hj
        have hne_last : s(x, cycle.get ⟨m, hm_lt⟩) ≠ before.getLast hbefore_ne := by
          rw [hlast_eq]
          intro heq
          -- heq : s(x, cycle.get ⟨m, hm_lt⟩) = s(x, cj1)
          -- use that t ∈ dropLast and t = getLast would contradict nodup
          have hmem_again : s(x, cycle.get ⟨m, hm_lt⟩) ∈ before.dropLast := ht
          rw [heq, ← hlast_eq] at hmem_again
          -- getLast is in dropLast, contradicting disjointness
          have hsplit2 := List.dropLast_append_getLast hbefore_ne
          have hnodup2 : (before.dropLast ++ [before.getLast hbefore_ne]).Nodup :=
            hsplit2.symm ▸ hbefore_nodup
          have := List.disjoint_of_nodup_append hnodup2
          exact this hmem_again (List.mem_singleton_self _)

        exfalso
        apply hne_last
        rw [hlast_eq]
        -- Goal: s(x, cycle.get ⟨m, hm_lt⟩) = s(x, cj1)
        congr 1
        -- Goal: cycle.get ⟨m, hm_lt⟩ = cj1
        simp only [cj1]
        -- Use hinj : j - 1 = m to show indices are equal
        have hfin_eq : (⟨m, hm_lt⟩ : Fin k) = ⟨j - 1, by omega⟩ := by
          ext; exact hinj.symm
        simp only [hfin_eq]

    -- Combine: apply in order (right-to-left via applySeq_append)
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply]
    rw [h_after]
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply]
    rw [h_mid]
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply, Perm.one_apply]
    exact h_before

  -- Combine the steps
  -- Goal: (applySeq (applySeq (applySeq (applySeq 1 phase1) phase2) phase3) phase4) cj = cj1
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p4]
  -- Goal: (applySeq (applySeq (applySeq 1 phase1) phase2) phase3) cj = cj1
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p3]
  -- Goal: (applySeq (applySeq 1 phase1) phase2) cj = cj1
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p2]
  -- Goal: (applySeq 1 phase1) cj = cj1
  exact h_p1

-- Helper for case j = i+1: c[i+1] → c[i] via phase3 and phase1
-- Trace: c[i+1] →(p4) c[i+1] →(p3) x →(p2) x →(p1) c[i]
private lemma seq_sends_ci1_to_ci {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let k := cycle.length
    have hi1_lt : i + 1 < k := by omega
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    (applySeq 1 seq) (cycle.get ⟨i + 1, hi1_lt⟩) = cycle.get ⟨i, by omega⟩ := by
  intro k hi1_lt seq
  -- Trace: c[i+1] →(p4) c[i+1] →(p3) x →(p2) x →(p1) c[i]
  have hk_pos : 0 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨m, hm⟩ =>
    have hm_lt : m < k := by simp only [List.mem_range] at hm; omega
    s(x, cycle.get ⟨m, hm_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨m, hm⟩ =>
    have hidx : i + 1 + m < k := by simp only [List.mem_range] at hm; omega
    s(y, cycle.get ⟨i + 1 + m, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let ci1 := cycle.get ⟨i + 1, hi1_lt⟩
  let ci := cycle.get ⟨i, by omega⟩

  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl
  rw [hseq]
  simp only [applySeq_append]

  -- phase4 fixes c[i+1] (c[i+1] ≠ y, c[i+1] ≠ c0)
  have h_p4 : (applySeq 1 phase4) ci1 = ci1 := by
    simp only [phase4, applySeq_singleton, one_mul, transpositionToPerm_mk, ci1]
    apply swap_apply_of_ne_of_ne
    · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨i + 1, hi1_lt⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega

  -- phase3 sends c[i+1] to x (swap x c[i+1] applied to c[i+1])
  have h_p3 : (applySeq 1 phase3) ci1 = x := by
    simp only [phase3, applySeq_singleton, one_mul, transpositionToPerm_mk, ci1]
    exact swap_apply_right x (cycle.get ⟨i + 1, hi1_lt⟩)

  -- phase2 fixes x (x ≠ y and x ∉ cycle means x ≠ c[i+1+m])
  have h_p2 : (applySeq 1 phase2) x = x := by
    apply applySeq_apply_of_not_mem
    intro t ht
    simp only [phase2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨m, hm_range, rfl⟩ := ht
    simp only [Sym2.mem_iff, not_or]
    constructor
    · intro heq; exact hxy heq
    · intro heq; exact hx_notin (heq ▸ List.get_mem cycle _)

  -- phase1 sends x to c[i]
  -- phase1 = [s(x, c[0]), ..., s(x, c[i])], last element sends x to c[i]
  have h_p1 : (applySeq 1 phase1) x = ci := by
    have hphase1_ne : phase1 ≠ [] := by
      simp only [phase1, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff, List.range_eq_nil]
      omega
    have hrange_ne : List.range (i + 1) ≠ [] := List.range_ne_nil.mpr (by omega)
    have hattach_ne : (List.range (i + 1)).attach ≠ [] := by
      simp only [ne_eq, List.attach_eq_nil_iff]; exact hrange_ne
    -- Last element is s(x, c[i])
    have hlast_eq : phase1.getLast hphase1_ne = s(x, ci) := by
      simp only [phase1, List.getLast_map hphase1_ne, List.getLast_attach hattach_ne, ci]
      congr 1
      have hlast_range := List.getLast_range hrange_ne
      simp only [hlast_range]
      -- Goal: (x, cycle.get ⟨i + 1 - 1, _⟩) = (x, cycle.get ⟨i, _⟩)
      -- i + 1 - 1 = i definitionally
      rfl
    -- Rewrite as dropLast ++ [getLast]
    have hsplit : phase1 = phase1.dropLast ++ [phase1.getLast hphase1_ne] :=
      (List.dropLast_append_getLast hphase1_ne).symm
    rw [hsplit, hlast_eq]
    -- Apply applySeq_last_swap_sends: x goes to c[i], rest fix c[i]
    apply applySeq_last_swap_sends
    -- Need: c[i] ∉ t for all t ∈ phase1.dropLast
    intro t ht
    have hmem : t ∈ phase1 := List.dropLast_subset phase1 ht
    simp only [phase1, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    obtain ⟨m, hm_range, rfl⟩ := hmem
    simp only [Sym2.mem_iff, not_or, ci]
    simp only [List.mem_range] at hm_range
    constructor
    · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨i, by omega⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      -- m is in dropLast of [0..i], so m < i. But hinj says m = i. Contradiction.
      have hphase1_nodup : phase1.Nodup := by
        simp only [phase1]
        apply List.Nodup.map
        · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          simp only [Sym2.eq_iff] at hab
          rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := hcycle_nodup.get_inj_iff.mp h2
            simp only [Fin.mk.injEq] at this
            simp only [Subtype.mk.injEq]; omega
          · exfalso; exact hx_notin (h1 ▸ List.get_mem cycle _)
        · exact List.nodup_attach.mpr List.nodup_range
      have hm_lt : m < k := by omega
      have hne_last : s(x, cycle.get ⟨m, hm_lt⟩) ≠ phase1.getLast hphase1_ne := by
        rw [hlast_eq]
        intro heq
        have hmem_again : s(x, cycle.get ⟨m, hm_lt⟩) ∈ phase1.dropLast := ht
        rw [heq, ← hlast_eq] at hmem_again
        have hsplit2 := List.dropLast_append_getLast hphase1_ne
        have hnodup2 : (phase1.dropLast ++ [phase1.getLast hphase1_ne]).Nodup :=
          hsplit2.symm ▸ hphase1_nodup
        have := List.disjoint_of_nodup_append hnodup2
        exact this hmem_again (List.mem_singleton_self _)
      exfalso
      apply hne_last
      rw [hlast_eq]
      congr 1
      simp only [ci]
      have hfin_eq : (⟨m, hm_lt⟩ : Fin k) = ⟨i, by omega⟩ := by
        ext; exact hinj.symm
      simp only [hfin_eq]

  -- Combine: c[i+1] →(p4) c[i+1] →(p3) x →(p2) x →(p1) c[i]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p4]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p3]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p2]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply, Perm.one_apply]
  exact h_p1

-- Helper for case i+1 < j < k: c[j] → c[j-1] via phase2
-- Trace: c[j] →(p4) c[j] →(p3) c[j] →(p2,swap j) y →(p2,< j) c[j-1] →(p1) c[j-1]
private lemma seq_sends_cj_large {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (j : Nat) (hj : j < cycle.length) (hj_gt_i1 : j > i + 1) :
    let _k := cycle.length
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    (applySeq 1 seq) (cycle.get ⟨j, hj⟩) = cycle.get ⟨j - 1, by omega⟩ := by
  intro k seq
  -- Trace: c[j] →(p4) c[j] →(p3) c[j] →(p2,swap j) y →(p2,< j) c[j-1] →(p1) c[j-1]
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  let phase1 := (List.range (i + 1)).attach.map fun ⟨m, hm⟩ =>
    have hm_lt : m < k := by simp only [List.mem_range] at hm; omega
    s(x, cycle.get ⟨m, hm_lt⟩)
  let phase2 := (List.range (k - i - 1)).attach.map fun ⟨m, hm⟩ =>
    have hidx : i + 1 + m < k := by simp only [List.mem_range] at hm; omega
    s(y, cycle.get ⟨i + 1 + m, hidx⟩)
  let phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)]
  let phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)]
  let cj := cycle.get ⟨j, hj⟩
  let cj1 := cycle.get ⟨j - 1, by omega⟩

  have hseq : seq = phase1 ++ phase2 ++ phase3 ++ phase4 := rfl
  rw [hseq]
  simp only [applySeq_append]

  -- phase4 fixes c[j] (c[j] ≠ y, c[j] ≠ c0 since j > 0)
  have h_p4 : (applySeq 1 phase4) cj = cj := by
    simp only [phase4, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
    apply swap_apply_of_ne_of_ne
    · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega

  -- phase3 fixes c[j] (c[j] ≠ x, c[j] ≠ c[i+1] since j > i+1)
  have h_p3 : (applySeq 1 phase3) cj = cj := by
    simp only [phase3, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
    apply swap_apply_of_ne_of_ne
    · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega

  -- phase2 sends c[j] → y → c[j-1]
  -- phase2 = [s(y, c[i+1]), s(y, c[i+2]), ..., s(y, c[k-1])]
  -- c[j] is at position j - (i+1) = j - i - 1 in this list
  -- Use first swap to send c[j] to y, then use rest to send y to c[j-1]
  have h_p2 : (applySeq 1 phase2) cj = cj1 := by
    -- Split phase2 at position j - i - 1
    -- phase2 = before ++ [s(y, cj)] ++ after
    -- where before sends y to c[j-1] and after fixes c[j]
    have hj_idx : j - (i + 1) < k - i - 1 := by omega
    let before := (List.range (j - (i + 1))).attach.map fun ⟨m, hm⟩ =>
      have hidx : i + 1 + m < k := by simp only [List.mem_range] at hm; omega
      s(y, cycle.get ⟨i + 1 + m, hidx⟩)
    let middle := [s(y, cj)]
    let after := (List.range (k - i - 1 - (j - i))).attach.map fun ⟨m, hm⟩ =>
      have hidx : j + 1 + m < k := by simp only [List.mem_range] at hm; omega
      s(y, cycle.get ⟨j + 1 + m, hidx⟩)

    have hbefore_len : before.length = j - (i + 1) := by
      simp only [before, List.length_map, List.length_attach, List.length_range]
    have hmiddle_len : middle.length = 1 := rfl
    have hafter_len : after.length = k - i - 1 - (j - i) := by
      simp only [after, List.length_map, List.length_attach, List.length_range]

    -- Show phase2 = before ++ middle ++ after
    have hsplit : phase2 = before ++ middle ++ after := by
      apply List.ext_getElem
      · simp only [List.length_append, hbefore_len, hmiddle_len, hafter_len]
        simp only [phase2, List.length_map, List.length_attach, List.length_range]
        omega
      · intro n hn1 hn2
        by_cases hn_lt : n < j - (i + 1)
        · -- n in before
          have h2 : n < (before ++ middle).length := by
            simp only [List.length_append, hbefore_len, hmiddle_len]; omega
          have h3 : n < before.length := by rw [hbefore_len]; omega
          simp only [List.getElem_append_left h3, List.getElem_append_left h2]
          simp only [before, List.getElem_map, List.getElem_attach, List.getElem_range]
          simp only [phase2, List.getElem_map, List.getElem_attach, List.getElem_range]
        · have hn_ge : n ≥ j - (i + 1) := Nat.not_lt.mp hn_lt
          by_cases hn_eq : n = j - (i + 1)
          · -- n in middle
            have h2 : n < (before ++ middle).length := by
              simp only [List.length_append, hbefore_len, hmiddle_len]; omega
            have h3 : before.length ≤ n := by rw [hbefore_len]; omega
            rw [List.getElem_append_left h2, List.getElem_append_right h3]
            simp only [hbefore_len, hn_eq, Nat.sub_self, middle, List.getElem_singleton]
            simp only [phase2, List.getElem_map, List.getElem_attach, List.getElem_range, cj]
            -- Goal: s(y, cycle.get ⟨i + 1 + (j - (i + 1)), _⟩) = s(y, cycle.get ⟨j, hj⟩)
            -- i + 1 + (j - (i + 1)) = j when j > i + 1
            have hidx_eq : i + 1 + (j - (i + 1)) = j := by omega
            congr 1
            have hfin_eq : (⟨i + 1 + (j - (i + 1)), by omega⟩ : Fin k) = ⟨j, hj⟩ := by
              ext; exact hidx_eq
            simp only [hfin_eq]
          · -- n in after
            have hn_gt : n > j - (i + 1) := Nat.lt_of_le_of_ne hn_ge (Ne.symm hn_eq)
            have h2 : (before ++ middle).length ≤ n := by
              simp only [List.length_append, hbefore_len, hmiddle_len]; omega
            rw [List.getElem_append_right h2]
            simp only [List.length_append, hbefore_len, hmiddle_len]
            simp only [after, List.getElem_map, List.getElem_attach, List.getElem_range]
            simp only [phase2, List.getElem_map, List.getElem_attach, List.getElem_range]
            -- Goal is about cycle.get equality
            -- Need to show the indices are equal
            have hn_lt_phase2 : n < k - i - 1 := by
              simp only [phase2, List.length_map, List.length_attach, List.length_range] at hn1
              exact hn1
            have hidx1_lt : j + 1 + (n - (j - (i + 1) + 1)) < k := by omega
            have hidx2_lt : i + 1 + n < k := by omega
            have hidx_eq : j + 1 + (n - (j - (i + 1) + 1)) = i + 1 + n := by omega
            congr 1
            have hfin_eq : (⟨j + 1 + (n - (j - (i + 1) + 1)), hidx1_lt⟩ : Fin k) =
                ⟨i + 1 + n, hidx2_lt⟩ := by ext; exact hidx_eq
            simp only [hfin_eq]

    rw [hsplit]
    simp only [applySeq_append]

    -- after fixes c[j] (all swaps involve c[m] for m > j)
    have h_after : (applySeq 1 after) cj = cj := by
      apply applySeq_apply_of_not_mem
      intro t ht
      simp only [after, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
      obtain ⟨m, hm_range, rfl⟩ := ht
      simp only [Sym2.mem_iff, not_or, cj]
      simp only [List.mem_range] at hm_range
      constructor
      · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨j, hj⟩)
      · intro heq
        have hinj := hcycle_nodup.get_inj_iff.mp heq
        simp only [Fin.mk.injEq] at hinj
        omega

    -- middle sends c[j] to y
    have h_mid : (applySeq 1 middle) cj = y := by
      simp only [middle, applySeq_singleton, one_mul, transpositionToPerm_mk, cj]
      exact swap_apply_right y (cycle.get ⟨j, hj⟩)

    -- before sends y to c[j-1]
    have h_before : (applySeq 1 before) y = cj1 := by
      -- Use applySeq_last_swap_sends
      by_cases hbefore_empty : before = []
      · -- j = i + 2, before is empty, middle sends c[j] to y
        -- But then c[j-1] = c[i+1], and we need y → c[i+1]
        -- Actually this case is wrong - let me reconsider
        simp only [hbefore_empty, applySeq_nil, Perm.one_apply]
        exfalso
        simp only [before, List.map_eq_nil_iff,
          List.attach_eq_nil_iff, List.range_eq_nil] at hbefore_empty
        omega
      · have hrange_ne : List.range (j - (i + 1)) ≠ [] := by
          intro heq
          simp only [List.range_eq_nil] at heq
          omega
        have hattach_ne : (List.range (j - (i + 1))).attach ≠ [] := by
          simp only [ne_eq, List.attach_eq_nil_iff]; exact hrange_ne
        -- Last element is s(y, c[j-1])
        have hlast_eq : before.getLast hbefore_empty = s(y, cj1) := by
          simp only [before, List.getLast_map hbefore_empty, List.getLast_attach hattach_ne, cj1]
          congr 1
          have hlast_range := List.getLast_range hrange_ne
          simp only [hlast_range]
          -- Need: cycle.get ⟨i + 1 + (j - (i + 1) - 1), _⟩ = cycle.get ⟨j - 1, _⟩
          have hval_eq : i + 1 + (j - (i + 1) - 1) = j - 1 := by omega
          have hfin_eq : (⟨i + 1 + (j - (i + 1) - 1), by omega⟩ : Fin k) = ⟨j - 1, by omega⟩ := by
            ext; exact hval_eq
          simp only [hfin_eq]
        have hsplit' : before = before.dropLast ++ [before.getLast hbefore_empty] :=
          (List.dropLast_append_getLast hbefore_empty).symm
        rw [hsplit', hlast_eq]
        apply applySeq_last_swap_sends
        -- c[j-1] ∉ t for all t ∈ before.dropLast
        intro t ht
        have hmem : t ∈ before := List.dropLast_subset before ht
        simp only [before, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
        obtain ⟨m, hm_range, rfl⟩ := hmem
        simp only [Sym2.mem_iff, not_or, cj1]
        simp only [List.mem_range] at hm_range
        constructor
        · intro heq; exact hy_notin (heq ▸ List.get_mem cycle ⟨j - 1, by omega⟩)
        · intro heq
          have hinj := hcycle_nodup.get_inj_iff.mp heq
          simp only [Fin.mk.injEq] at hinj
          -- Need: m is in dropLast, so m < j - i - 2 = j - (i + 1) - 1
          have hbefore_nodup : before.Nodup := by
            simp only [before]
            apply List.Nodup.map
            · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
              simp only [Sym2.eq_iff] at hab
              rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
              · have := hcycle_nodup.get_inj_iff.mp h2
                simp only [Fin.mk.injEq] at this
                simp only [Subtype.mk.injEq]; omega
              · exfalso; exact hy_notin (h1 ▸ List.get_mem cycle _)
            · exact List.nodup_attach.mpr List.nodup_range
          have hm_lt : i + 1 + m < k := by omega
          have hne_last : s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) ≠ before.getLast hbefore_empty := by
            rw [hlast_eq]
            intro heq
            have hmem_again : s(y, cycle.get ⟨i + 1 + m, hm_lt⟩) ∈ before.dropLast := ht
            rw [heq, ← hlast_eq] at hmem_again
            have hsplit2 := List.dropLast_append_getLast hbefore_empty
            have hnodup2 : (before.dropLast ++ [before.getLast hbefore_empty]).Nodup :=
              hsplit2.symm ▸ hbefore_nodup
            have := List.disjoint_of_nodup_append hnodup2
            exact this hmem_again (List.mem_singleton_self _)
          exfalso
          apply hne_last
          rw [hlast_eq]
          congr 1
          simp only [cj1]
          -- Use hinj directly (we have hinj : j - 1 = i + 1 + m)
          have hfin_eq : (⟨i + 1 + m, hm_lt⟩ : Fin k) = ⟨j - 1, by omega⟩ := by
            ext; exact hinj.symm
          simp only [hfin_eq]

    -- Combine
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply]
    rw [h_after]
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply]
    rw [h_mid]
    rw [applySeq_mul_one]
    simp only [Perm.mul_apply, Perm.one_apply]
    exact h_before

  -- phase1 fixes c[j-1] (c[j-1] ≠ x, c[j-1] ≠ c[m] for m ≤ i since j-1 > i)
  have h_p1 : (applySeq 1 phase1) cj1 = cj1 := by
    apply applySeq_apply_of_not_mem
    intro t ht
    simp only [phase1, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨m, hm_range, rfl⟩ := ht
    simp only [Sym2.mem_iff, not_or, cj1]
    simp only [List.mem_range] at hm_range
    constructor
    · intro heq; exact hx_notin (heq ▸ List.get_mem cycle ⟨j - 1, by omega⟩)
    · intro heq
      have hinj := hcycle_nodup.get_inj_iff.mp heq
      simp only [Fin.mk.injEq] at hinj
      omega  -- m ≤ i but j - 1 > i

  -- Combine all phases
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p4]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p3]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  rw [h_p2]
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply, Perm.one_apply]
  exact h_p1

/-- Key lemma: The Keeler sequence sends c[j] to c[(j-1) mod k].

    This is the core result needed for `keeler_cycle_inverts_at_cycle`.
    The proof traces through all 4 phases based on j's position relative to i.

    Trace summary (right-to-left evaluation):
    - j = 0: c[0] →(p4) y →(p2) c[k-1]
    - 1 ≤ j ≤ i: c[j] →(p1,swap j) x →(p1,< j) c[j-1]
    - j = i+1: c[i+1] →(p3) x →(p1) c[i]
    - i+1 < j < k: c[j] →(p2,swap j) y →(p2,< j) c[j-1] -/
private lemma seq_sends_cj_to_prev {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (j : Nat) (hj : j < cycle.length) :
    let k := cycle.length
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    (applySeq 1 seq) (cycle.get ⟨j, hj⟩) =
      cycle.get ⟨(j + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  intro k seq
  -- Case split on j relative to i
  by_cases hj0 : j = 0
  · -- Case j = 0: c[0] → c[k-1]
    subst hj0
    have h := seq_sends_c0_to_ck1 cycle i x y hcycle_nonempty hcycle_len hi_valid
      hx_notin hy_notin hxy hcycle_nodup
    simp only [k] at h ⊢
    convert h using 2
    simp only [Fin.mk.injEq]
    -- (0 + k - 1) % k = k - 1 for k ≥ 2
    simp only [zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases hj_le_i : j ≤ i
    · -- Case 1 ≤ j ≤ i: phase1 sends c[j] to c[j-1]
      have hj_pos : j ≥ 1 := Nat.one_le_iff_ne_zero.mpr hj0
      have h := seq_sends_cj_small cycle i x y hcycle_nonempty hcycle_len hi_valid
        hx_notin hy_notin hxy hcycle_nodup j hj hj_pos hj_le_i
      simp only [k] at h ⊢
      convert h using 2
      simp only [Fin.mk.injEq]
      -- (j + k - 1) % k = j - 1 for 1 ≤ j < k
      have : j + k - 1 = j - 1 + k := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · by_cases hj_eq_i1 : j = i + 1
      · -- Case j = i+1: phase3 sends c[i+1] to c[i]
        subst hj_eq_i1
        have h := seq_sends_ci1_to_ci cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup
        simp only [k] at h ⊢
        convert h using 2
        simp only [Fin.mk.injEq]
        -- ((i+1) + k - 1) % k = i
        have : i + 1 + k - 1 = i + k := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · -- Case i+1 < j < k: phase2 sends c[j] to c[j-1]
        have hj_gt_i1 : j > i + 1 := by omega
        have h := seq_sends_cj_large cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup j hj hj_gt_i1
        simp only [k] at h ⊢
        convert h using 2
        simp only [Fin.mk.injEq]
        -- (j + k - 1) % k = j - 1 for j ≥ 2
        have hj_ge2 : j ≥ 2 := by omega
        have : j + k - 1 = j - 1 + k := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)

/-- Helper: After applying keeler swaps, cycle elements are fixed.

    This is the most complex case. For a cycle element c[j]:
    - σ sends c[j] → c[(j+1) mod k]
    - The 4 phases need to send c[(j+1) mod k] back to c[j]

    The trace depends on j relative to the split point i.
    We use: (applySeq σ seq) a = σ ((applySeq 1 seq) a)
    So we need: (applySeq 1 seq) a = σ⁻¹ a -/
lemma keeler_cycle_inverts_at_cycle {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (a : α) (ha : a ∈ cycle) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    let σ := cyclePerm cycle hcycle_nodup
    (applySeq σ seq) a = a := by
  intro seq σ
  -- Key insight: (applySeq σ seq) a = σ ((applySeq 1 seq) a)
  -- We need to show this equals a, i.e., (applySeq 1 seq) a = σ.symm a
  rw [applySeq_mul_one]
  simp only [Perm.mul_apply]
  -- Get index j such that a = cycle[j]
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_get.mp ha
  -- Use seq_sends_cj_to_prev to get (applySeq 1 seq)(c[j]) = c[(j+k-1) % k]
  let k := cycle.length
  have hprev := seq_sends_cj_to_prev cycle i x y hcycle_nonempty hcycle_len hi_valid
    hx_notin hy_notin hxy hcycle_nodup j.val j.isLt
  -- Convert cycle.get j to cycle[j.val] for rewriting
  simp only [List.get_eq_getElem] at hprev ⊢
  rw [hprev]
  -- Now show σ(c[(j+k-1) % k]) = c[j]
  -- Since σ = formPerm cycle, σ(c[m]) = c[(m+1) % k]
  -- So σ(c[(j+k-1) % k]) = c[((j+k-1) % k + 1) % k] = c[j]
  simp only [σ, cyclePerm]
  rw [List.formPerm_apply_getElem cycle hcycle_nodup]
  congr 1
  -- Need to show ((j + k - 1) % k + 1) % k = j
  have hj_lt' : j.val < k := j.isLt
  have hk_pos : k > 0 := by omega
  -- Key: (j + k - 1) % k + 1 ≡ j + k ≡ j (mod k)
  by_cases hj0 : j.val = 0
  · -- j = 0: (0 + k - 1) % k = k - 1, then (k - 1 + 1) % k = k % k = 0
    simp only [hj0, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    rw [Nat.sub_add_cancel (Nat.one_le_of_lt hcycle_len)]
    exact Nat.mod_self k
  · -- j > 0: (j + k - 1) % k = j - 1, then (j - 1 + 1) % k = j % k = j
    have hj_pos : j.val ≥ 1 := Nat.one_le_iff_ne_zero.mpr hj0
    have h1 : (j.val + k - 1) % k = j.val - 1 := by
      have : j.val + k - 1 = j.val - 1 + k := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.sub_add_cancel hj_pos]
    exact Nat.mod_eq_of_lt hj_lt'

/-- Helper: After applying keeler swaps, elements outside {x, y} ∪ cycle are fixed. -/
lemma keeler_cycle_inverts_at_other {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (a : α) (ha_ne_x : a ≠ x) (ha_ne_y : a ≠ y) (ha_notin : a ∉ cycle) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    let σ := cyclePerm cycle hcycle_nodup
    (applySeq σ seq) a = a := by
  intro seq σ
  -- Use applySeq_apply_of_not_mem: need to show a is not in any transposition
  rw [applySeq_apply_of_not_mem σ seq a]
  · -- σ(a) = a because a ∉ cycle
    exact List.formPerm_apply_of_notMem ha_notin
  · -- Every transposition in seq doesn't involve a
    intro t ht
    -- Unfold seq definition
    change t ∈ keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                 hx_notin hy_notin hxy hcycle_nodup at ht
    simp only [keelerCycleSwaps, List.mem_append, List.mem_map, List.mem_attach,
               true_and, Subtype.exists, List.mem_singleton] at ht
    -- t is from phase1, phase2, phase3, or phase4
    -- Structure: (phase1 ++ phase2 ++ phase3) ++ phase4
    rcases ht with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | rfl) | rfl
    -- Phase 1: s(x, c[j]) - a ≠ x and a ∉ cycle
    · simp only [Sym2.mem_iff, not_or]
      exact ⟨ha_ne_x, fun h => ha_notin (h ▸ List.get_mem cycle _)⟩
    -- Phase 2: s(y, c[j]) - a ≠ y and a ∉ cycle
    · simp only [Sym2.mem_iff, not_or]
      exact ⟨ha_ne_y, fun h => ha_notin (h ▸ List.get_mem cycle _)⟩
    -- Phase 3: s(x, c[i+1]) - a ≠ x and a ∉ cycle
    · simp only [Sym2.mem_iff, not_or]
      exact ⟨ha_ne_x, fun h => ha_notin (h ▸ List.get_mem cycle _)⟩
    -- Phase 4: s(y, c[0]) - a ≠ y and a ∉ cycle
    · simp only [Sym2.mem_iff, not_or]
      exact ⟨ha_ne_y, fun h => ha_notin (h ▸ List.get_mem cycle _)⟩

/-- Theorem: keelerCycleSwaps produces a sequence that inverts the cycle.

    Proof structure: Use Equiv.ext to show both sides agree on all elements.
    - At x: maps to y (keeler_cycle_inverts_at_x)
    - At y: maps to x (keeler_cycle_inverts_at_y)
    - At cycle elements: fixed (keeler_cycle_inverts_at_cycle)
    - At other elements: fixed (keeler_cycle_inverts_at_other) -/
theorem keeler_cycle_inverts {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    let σ := cyclePerm cycle hcycle_nodup
    applySeq σ seq = swap x y := by
  intro seq σ
  ext a
  by_cases hax : a = x
  · -- Case: a = x, should map to y
    rw [hax]
    rw [swap_apply_left]
    exact keeler_cycle_inverts_at_x cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup
  by_cases hay : a = y
  · -- Case: a = y, should map to x
    rw [hay]
    rw [swap_apply_right]
    exact keeler_cycle_inverts_at_y cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup
  by_cases hac : a ∈ cycle
  · -- Case: a ∈ cycle, should be fixed
    rw [swap_apply_of_ne_of_ne hax hay]
    exact keeler_cycle_inverts_at_cycle cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup a hac
  · -- Case: a ∉ {x, y} ∪ cycle, should be fixed
    rw [swap_apply_of_ne_of_ne hax hay]
    exact keeler_cycle_inverts_at_other cycle i x y hcycle_nonempty hcycle_len hi_valid
          hx_notin hy_notin hxy hcycle_nodup a hax hay hac

/-- Helper: Sym2 pairs with a fixed first element are distinct if the second elements differ -/
lemma sym2_pair_inj_right {α : Type*} (a : α) (b c : α) : s(a, b) = s(a, c) → b = c := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · rw [← h1, h2]

/-- Theorem: keelerCycleSwaps produces all distinct transpositions.

    Proof sketch:
    - Phase 1 uses x with cycle[0..i] - distinct by cycle.Nodup
    - Phase 2 uses y with cycle[i+1..k-1] - distinct by cycle.Nodup
    - Phase 3 is s(x, cycle[i+1]) - differs from Phase 1 (index i+1 > i)
    - Phase 4 is s(y, cycle[0]) - differs from Phase 2 (index 0 < i+1)
    - Cross-phase: x ≠ y distinguishes x-pairs from y-pairs -/
theorem keeler_cycle_distinct {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    allDistinct seq := by
  simp only [allDistinct, keelerCycleSwaps]
  -- The sequence is phase1 ++ phase2 ++ phase3 ++ phase4
  -- We need to show the full concatenation is Nodup
  -- Use List.nodup_append' repeatedly
  set k := cycle.length with hk
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega

  -- Define the phases for clarity
  set phase1 := (List.range (i + 1)).attach.map fun ⟨j, hj⟩ =>
    s(x, cycle.get ⟨j, by simp only [List.mem_range] at hj; omega⟩) with hp1
  set phase2 := (List.range (k - i - 1)).attach.map fun ⟨j, hj⟩ =>
    s(y, cycle.get ⟨i + 1 + j, by simp only [List.mem_range] at hj; omega⟩) with hp2
  set phase3 := [s(x, cycle.get ⟨i + 1, hi1_lt⟩)] with hp3
  set phase4 := [s(y, cycle.get ⟨0, hk_pos⟩)] with hp4

  -- Phase 1 is Nodup
  have h1_nodup : phase1.Nodup := by
    apply List.Nodup.map
    · -- Injectivity
      intro ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq
      simp only [Subtype.mk.injEq]
      simp only [List.mem_range] at hj1 hj2
      apply sym2_pair_inj_right at heq
      have hinj := List.Nodup.get_inj_iff hcycle_nodup |>.mp heq
      exact congrArg Fin.val hinj
    · exact List.nodup_attach.mpr List.nodup_range

  -- Phase 2 is Nodup
  have h2_nodup : phase2.Nodup := by
    apply List.Nodup.map
    · intro ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq
      simp only [Subtype.mk.injEq]
      simp only [List.mem_range] at hj1 hj2
      apply sym2_pair_inj_right at heq
      have hinj := List.Nodup.get_inj_iff hcycle_nodup |>.mp heq
      have : i + 1 + j1 = i + 1 + j2 := congrArg Fin.val hinj
      omega
    · exact List.nodup_attach.mpr List.nodup_range

  -- Phase 3 is Nodup (singleton)
  have h3_nodup : phase3.Nodup := List.nodup_singleton _

  -- Phase 4 is Nodup (singleton)
  have h4_nodup : phase4.Nodup := List.nodup_singleton _

  -- Now prove disjointness between all pairs of phases
  -- Phase 1 disjoint from Phase 2 (x ≠ y)
  have h12_disj : phase1.Disjoint phase2 := by
    simp only [hp1, hp2]
    intro t ht1 ht2
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at ht1 ht2
    obtain ⟨j1, _, rfl⟩ := ht1
    obtain ⟨j2, hj2_range, heq⟩ := ht2
    -- heq : s(y, c[i+1+j2]) = s(x, c[j1])
    -- Sym2.eq_iff: (y = x ∧ ...) ∨ (y = c[j1] ∧ c[i+1+j2] = x)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hyx, _⟩ | ⟨_, hcx⟩
    · exact hxy hyx.symm
    · simp only [List.mem_range] at hj2_range
      have := List.get_mem cycle ⟨i + 1 + j2, by omega⟩
      exact hx_notin (hcx ▸ this)

  -- Phase 1 disjoint from Phase 3 (indices differ)
  have h13_disj : phase1.Disjoint phase3 := by
    simp only [hp1, hp3]
    intro t ht1 ht3
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
               List.mem_singleton] at ht1 ht3
    obtain ⟨j, hj_range, rfl⟩ := ht1
    simp only [List.mem_range] at hj_range
    -- ht3 : s(x, c[j]) = s(x, c[i+1])
    -- Sym2.eq_iff: (x = x ∧ c[j] = c[i+1]) ∨ (x = c[i+1] ∧ c[j] = x)
    rw [Sym2.eq_iff] at ht3
    rcases ht3 with ⟨_, hcj⟩ | ⟨hxc, _⟩
    · -- c[j] = c[i+1]
      have hinj := List.Nodup.get_inj_iff hcycle_nodup |>.mp hcj
      have : j = i + 1 := congrArg Fin.val hinj
      omega
    · -- x = c[i+1] - contradicts hx_notin
      exact hx_notin (hxc ▸ List.get_mem cycle ⟨i + 1, hi1_lt⟩)

  -- Phase 1 disjoint from Phase 4 (x ≠ y)
  have h14_disj : phase1.Disjoint phase4 := by
    simp only [hp1, hp4]
    intro t ht1 ht4
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
               List.mem_singleton] at ht1 ht4
    obtain ⟨j, hj_range, rfl⟩ := ht1
    simp only [List.mem_range] at hj_range
    -- ht4 : s(x, c[j]) = s(y, c[0])
    -- Sym2.eq_iff: (x = y ∧ c[j] = c[0]) ∨ (x = c[0] ∧ c[j] = y)
    rw [Sym2.eq_iff] at ht4
    rcases ht4 with ⟨hxy', _⟩ | ⟨hxc, _⟩
    · exact hxy hxy'
    · exact hx_notin (hxc ▸ List.get_mem cycle ⟨0, hk_pos⟩)

  -- Phase 2 disjoint from Phase 3 (x ≠ y)
  have h23_disj : phase2.Disjoint phase3 := by
    simp only [hp2, hp3]
    intro t ht2 ht3
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
               List.mem_singleton] at ht2 ht3
    obtain ⟨j, _, rfl⟩ := ht2
    -- ht3 : s(y, c[i+1+j]) = s(x, c[i+1])
    -- Sym2.eq_iff: (y = x ∧ c[i+1+j] = c[i+1]) ∨ (y = c[i+1] ∧ c[i+1+j] = x)
    rw [Sym2.eq_iff] at ht3
    rcases ht3 with ⟨hyx, _⟩ | ⟨hyc, _⟩
    · exact hxy hyx.symm
    · exact hy_notin (hyc ▸ List.get_mem cycle ⟨i + 1, hi1_lt⟩)

  -- Phase 2 disjoint from Phase 4 (indices differ: 0 < i+1)
  have h24_disj : phase2.Disjoint phase4 := by
    simp only [hp2, hp4]
    intro t ht2 ht4
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
               List.mem_singleton] at ht2 ht4
    obtain ⟨j, hj_range, rfl⟩ := ht2
    simp only [List.mem_range] at hj_range
    -- ht4 : s(y, c[i+1+j]) = s(y, c[0])
    -- Sym2.eq_iff: (y = y ∧ c[i+1+j] = c[0]) ∨ (y = c[0] ∧ c[i+1+j] = y)
    rw [Sym2.eq_iff] at ht4
    rcases ht4 with ⟨_, hcj⟩ | ⟨hyc, _⟩
    · -- c[i+1+j] = c[0]
      have hinj := List.Nodup.get_inj_iff hcycle_nodup |>.mp hcj
      have : i + 1 + j = 0 := congrArg Fin.val hinj
      omega
    · -- y = c[0] - contradicts hy_notin
      exact hy_notin (hyc ▸ List.get_mem cycle ⟨0, hk_pos⟩)

  -- Phase 3 disjoint from Phase 4 (x ≠ y)
  have h34_disj : phase3.Disjoint phase4 := by
    simp only [hp3, hp4]
    intro t ht3 ht4
    simp only [List.mem_singleton] at ht3 ht4
    rw [ht3] at ht4
    -- ht4 : s(x, c[i+1]) = s(y, c[0])
    -- Sym2.eq_iff: (x = y ∧ c[i+1] = c[0]) ∨ (x = c[0] ∧ c[i+1] = y)
    rw [Sym2.eq_iff] at ht4
    rcases ht4 with ⟨hxy', _⟩ | ⟨hxc, _⟩
    · exact hxy hxy'
    · exact hx_notin (hxc ▸ List.get_mem cycle ⟨0, hk_pos⟩)

  -- Now combine using List.Nodup.append
  -- The association is (((phase1 ++ phase2) ++ phase3) ++ phase4)
  have h12_nodup : (phase1 ++ phase2).Nodup :=
    h1_nodup.append h2_nodup h12_disj
  have h123_nodup : (phase1 ++ phase2 ++ phase3).Nodup := by
    apply h12_nodup.append h3_nodup
    intro t ht12 ht3
    rw [List.mem_append] at ht12
    rcases ht12 with ht1 | ht2
    · exact h13_disj ht1 ht3
    · exact h23_disj ht2 ht3
  apply h123_nodup.append h4_nodup
  intro t ht123 ht4
  rw [List.mem_append] at ht123
  rcases ht123 with ht12 | ht3
  · rw [List.mem_append] at ht12
    rcases ht12 with ht1 | ht2
    · exact h14_disj ht1 ht4
    · exact h24_disj ht2 ht4
  · exact h34_disj ht3 ht4

/-- The swap s(x,y) is not in keelerCycleSwaps because all swaps involve a cycle element. -/
lemma keeler_cycle_swap_xy_not_mem {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    s(x, y) ∉ seq := by
  simp only [keelerCycleSwaps]
  intro hmem
  -- hmem : s(x,y) ∈ phase1 ++ phase2 ++ phase3 ++ phase4
  simp only [List.mem_append] at hmem
  set k := cycle.length with hk
  have hk_pos : 0 < k := by omega
  have hi1_lt : i + 1 < k := by omega
  rcases hmem with ((hmem | hmem) | hmem) | hmem
  · -- s(x,y) ∈ phase1: s(x, c[j]) for j ≤ i
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    obtain ⟨j, hj, heq⟩ := hmem
    simp only [List.mem_range] at hj
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
    · exact hy_notin (hy_eq.symm ▸ List.get_mem cycle _)
    · exact hxy hx_eq
  · -- s(x,y) ∈ phase2: s(y, c[j]) for j > i
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    obtain ⟨j, hj, heq⟩ := hmem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxy', _⟩ | ⟨hy_eq, hx_eq⟩
    · exact hxy hxy'.symm
    · exact hx_notin (hx_eq.symm ▸ List.get_mem cycle _)
  · -- s(x,y) ∈ phase3: [s(x, c[i+1])]
    -- hmem : s(x, y) = s(x, c[i+1])
    -- Sym2.eq_iff: (x = x ∧ y = c[i+1]) ∨ (x = c[i+1] ∧ y = x)
    simp only [List.mem_singleton] at hmem
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
    · -- y = c[i+1], so y ∈ cycle
      exact hy_notin (hy_eq ▸ List.get_mem cycle _)
    · -- x = c[i+1], so x ∈ cycle
      exact hx_notin (hx_eq ▸ List.get_mem cycle _)
  · -- s(x,y) ∈ phase4: [s(y, c[0])]
    -- hmem : s(x, y) = s(y, c[0])
    -- Sym2.eq_iff: (x = y ∧ y = c[0]) ∨ (x = c[0] ∧ y = y)
    simp only [List.mem_singleton] at hmem
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨hxy', _⟩ | ⟨hx_eq, _⟩
    · -- x = y, contradiction
      exact hxy hxy'
    · -- x = c[0], so x ∈ cycle
      exact hx_notin (hx_eq ▸ List.get_mem cycle _)

/-- Theorem: keelerCycleSwaps only uses transpositions involving x or y. -/
theorem keeler_cycle_involves_helper {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    allInvolveHelper seq x y := by
  -- Unfold definitions and prove every transposition involves x or y
  simp only [allInvolveHelper, keelerCycleSwaps]
  intro t ht
  -- t is in phase1 ++ phase2 ++ phase3 ++ phase4
  simp only [List.mem_append, List.mem_map, List.mem_attach, List.mem_singleton,
             Subtype.exists, true_and] at ht
  -- Structure is: (((phase1 ∨ phase2) ∨ phase3) ∨ phase4)
  rcases ht with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | heq) | heq
  -- Phase 1: s(x, cycle[j]) → x is involved
  · left; exact Sym2.mem_mk_left x _
  -- Phase 2: s(y, cycle[j]) → y is involved
  · right; exact Sym2.mem_mk_left y _
  -- Phase 3: s(x, cycle[i+1]) → x is involved
  · subst heq; left; exact Sym2.mem_mk_left x _
  -- Phase 4: s(y, cycle[0]) → y is involved
  · subst heq; right; exact Sym2.mem_mk_left y _

/-- Theorem: keelerCycleSwaps uses exactly k + 2 transpositions. -/
theorem keeler_cycle_length {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    seq.length = cycle.length + 2 := by
  -- Unfold the definition
  simp only [keelerCycleSwaps]
  -- The sequence is phase1 ++ phase2 ++ phase3 ++ phase4
  -- phase1 has length (i + 1)
  -- phase2 has length (k - i - 1) where k = cycle.length
  -- phase3 has length 1
  -- phase4 has length 1
  -- Total = (i + 1) + (k - i - 1) + 1 + 1 = k + 2
  simp only [List.length_append, List.length_map, List.length_attach, List.length_range,
             List.length_singleton]
  omega

/-- Theorem: keelerCycleSwaps does NOT include the transposition {x, y}. -/
theorem keeler_cycle_no_xy_swap {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) :
    let seq := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                hx_notin hy_notin hxy hcycle_nodup
    s(x, y) ∉ seq := by
  simp only [keelerCycleSwaps]
  simp only [List.mem_append, List.mem_map, List.mem_attach, List.mem_singleton,
             Subtype.exists, true_and, not_or]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  -- Phase 1: s(x, cycle[j]) ≠ s(x, y) since cycle[j] ≠ y (y ∉ cycle)
  · rintro ⟨j, hj_range, heq⟩
    simp only [List.mem_range] at hj_range
    have hj_lt : j < cycle.length := by omega
    have hcj_in : cycle.get ⟨j, hj_lt⟩ ∈ cycle := List.get_mem cycle ⟨j, hj_lt⟩
    have : y ∈ cycle := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hcy⟩ | ⟨hxy', _⟩
      · exact hcy ▸ hcj_in
      · exact (hxy hxy').elim
    exact hy_notin this
  -- Phase 2: s(y, cycle[j]) ≠ s(x, y) since cycle[j] ≠ x (x ∉ cycle)
  · rintro ⟨j, hj_range, heq⟩
    simp only [List.mem_range] at hj_range
    have hj_lt : i + 1 + j < cycle.length := by omega
    have hcj_in : cycle.get ⟨i + 1 + j, hj_lt⟩ ∈ cycle := List.get_mem cycle ⟨i + 1 + j, hj_lt⟩
    have : x ∈ cycle := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hyx, _⟩ | ⟨_, hcx⟩
      · exact absurd hyx.symm hxy
      · exact hcx ▸ hcj_in
    exact hx_notin this
  -- Phase 3: s(x, cycle[i+1]) ≠ s(x, y) since cycle[i+1] ≠ y
  · intro heq
    have hi1_lt : i + 1 < cycle.length := by omega
    have hci1_in : cycle.get ⟨i + 1, hi1_lt⟩ ∈ cycle := List.get_mem cycle ⟨i + 1, hi1_lt⟩
    -- heq : s(x, y) = s(x, cycle[i+1]) gives either y = cycle[i+1] or x = cycle[i+1]
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hcy⟩ | ⟨hxc, _⟩
    · exact hy_notin (hcy ▸ hci1_in)  -- y = cycle[i+1] ∈ cycle
    · exact hx_notin (hxc ▸ hci1_in)  -- x = cycle[i+1] ∈ cycle
  -- Phase 4: s(y, cycle[0]) ≠ s(x, y) since cycle[0] ≠ x
  · intro heq
    have h0_lt : 0 < cycle.length := by omega
    have hc0_in : cycle.get ⟨0, h0_lt⟩ ∈ cycle := List.get_mem cycle ⟨0, h0_lt⟩
    -- heq : s(x, y) = s(y, cycle[0]) gives either x = y (impossible) or x = cycle[0]
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxy', _⟩ | ⟨hxc, _⟩
    · exact (hxy hxy').elim  -- x = y contradicts hxy
    · exact hx_notin (hxc ▸ hc0_in)  -- x = cycle[0] ∈ cycle

/-! ## Part 5: The Full Algorithm for Arbitrary Permutations -/

/-- A cycle decomposition of a permutation: a list of disjoint cycles.

    Each cycle represents a non-trivial orbit of the permutation:
    - `[c₀, c₁, ..., cₖ₋₁]` represents c₀ → c₁ → ... → cₖ₋₁ → c₀

    Fixed points (1-cycles) are excluded since they don't require restoration.

    ## Invariants

    1. **Non-empty**: Each cycle has at least one element (implied by length ≥ 2)
    2. **Non-trivial**: Each cycle has length ≥ 2 (no fixed points)
    3. **No duplicates within**: Each cycle contains distinct elements
    4. **Pairwise disjoint**: No element appears in multiple cycles -/
structure CycleDecomposition (α : Type*) where
  cycles : List (List α)
  all_nonempty : ∀ c ∈ cycles, c ≠ []
  all_length_ge_2 : ∀ c ∈ cycles, c.length ≥ 2
  all_nodup : ∀ c ∈ cycles, c.Nodup
  pairwise_disjoint : cycles.Pairwise List.Disjoint

/-- The permutation represented by a cycle decomposition.

    Computes the product of all cycle permutations. The order of multiplication
    doesn't matter since the cycles are disjoint (they commute). -/
def cycleDecompToPerm {α : Type*} [DecidableEq α] [Fintype α]
    (cd : CycleDecomposition α) : Perm α :=
  cd.cycles.foldl (fun acc c =>
    match c with
    | [] => acc -- shouldn't happen by all_nonempty
    | _ => acc * c.formPerm) 1

/-! ### Constructing Cycle Decompositions from Permutations -/

/-- Compute the orbit of an element under a permutation as a list.

    Starting from `start`, repeatedly apply σ until we return to `start`.
    Returns `[start, σ(start), σ²(start), ...]` stopping before the cycle repeats.

    The `fuel` parameter bounds the iteration (use type cardinality for Fintype). -/
def orbitList {α : Type*} [DecidableEq α] (σ : Perm α) (start : α) (fuel : ℕ) : List α :=
  go fuel start []
where
  go : ℕ → α → List α → List α
  | 0, _, acc => acc.reverse
  | fuel + 1, current, acc =>
    let next := σ current
    if next = start then (current :: acc).reverse
    else go fuel next (current :: acc)

/-- Decompose a permutation into disjoint cycles.

    Given a permutation σ on a finite type, returns a list of cycles where:
    - Each cycle is a list `[c₀, c₁, ..., cₖ₋₁]` representing c₀ → c₁ → ... → cₖ₋₁ → c₀
    - Only non-trivial cycles (length ≥ 2) are included
    - Fixed points are excluded

    The cycles are extracted by:
    1. Finding all elements moved by σ (the support)
    2. For each unprocessed element in support, trace its orbit
    3. Mark all orbit elements as processed to avoid duplicates -/
noncomputable def decomposePerm {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) : List (List α) :=
  let support := σ.support.toList
  let n := Fintype.card α
  -- Process support elements, collecting cycles and tracking seen elements
  let (cycles, _) := support.foldl (fun (acc : List (List α) × Finset α) elem =>
    let (cycles, seen) := acc
    if elem ∈ seen then (cycles, seen)
    else
      let orbit := orbitList σ elem n
      let newSeen := seen ∪ orbit.toFinset
      if orbit.length ≥ 2 then (orbit :: cycles, newSeen)
      else (cycles, newSeen)
  ) ([], ∅)
  cycles.reverse

/-- Elements in the accumulator are preserved in the go result. -/
private lemma orbitList_go_mem_of_mem_acc {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (current : α) (acc : List α)
    (a : α) (ha : a ∈ acc) :
    a ∈ orbitList.go σ start fuel current acc := by
  induction fuel generalizing current acc with
  | zero => simp only [orbitList.go, List.mem_reverse]; exact ha
  | succ n ih =>
    simp only [orbitList.go]
    split_ifs with heq
    · simp only [List.mem_reverse, List.mem_cons]; right; exact ha
    · apply ih; simp only [List.mem_cons]; right; exact ha

/-- The current element is in the result (when fuel > 0). -/
private lemma orbitList_go_mem_current {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (current : α) (acc : List α)
    (hfuel : fuel > 0) :
    current ∈ orbitList.go σ start fuel current acc := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [orbitList.go]
    split_ifs with heq
    · simp only [List.mem_reverse]; exact List.mem_cons_self
    · apply orbitList_go_mem_of_mem_acc; exact List.mem_cons_self

/-- Helper: The go function maintains nodup property.

    Key invariants track that acc is a contiguous segment of the orbit from start,
    and current is the next element to add. -/
private lemma orbitList_go_nodup {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (current : α) (acc : List α)
    (hacc_nodup : acc.Nodup)
    (hcurrent_notin : current ∉ acc)
    (hinit : acc = [] → current = start)
    (hinv : acc = [] ∨ σ.symm current ∈ acc)
    (hback : ∀ e ∈ acc, e ≠ start → σ.symm e ∈ acc) :
    (orbitList.go σ start fuel current acc).Nodup := by
  induction fuel generalizing current acc with
  | zero =>
    simp only [orbitList.go]
    exact List.nodup_reverse.mpr hacc_nodup
  | succ n ih =>
    simp only [orbitList.go]
    split_ifs with heq
    · -- Cycle complete: return (current :: acc).reverse
      rw [List.nodup_reverse]
      exact List.nodup_cons.mpr ⟨hcurrent_notin, hacc_nodup⟩
    · -- Continue: need to show σ current ∉ (current :: acc)
      apply ih
      · exact List.nodup_cons.mpr ⟨hcurrent_notin, hacc_nodup⟩
      · simp only [List.mem_cons, not_or]
        constructor
        · -- σ current ≠ current: fixed points contradict orbit structure
          intro heq_curr
          rcases hinv with hacc_empty | hinv_mem
          · -- If acc = [], current = start, but σ start = start contradicts heq
            have hcurr_start := hinit hacc_empty
            rw [hcurr_start] at heq_curr heq
            exact heq heq_curr
          · -- If σ current = current, then σ.symm current = current ∈ acc
            have hsymm : σ.symm current = current := by
              have h := congr_arg σ.symm heq_curr
              simp only [Equiv.symm_apply_apply] at h
              exact h.symm
            rw [hsymm] at hinv_mem
            exact hcurrent_notin hinv_mem
        · -- σ current ∉ acc: by backward closure, σ current ∈ acc implies current ∈ acc
          intro hin_acc
          rcases hinv with hacc_empty | _
          · rw [hacc_empty] at hin_acc; exact List.not_mem_nil hin_acc
          · have hcurr_in := hback (σ current) hin_acc heq
            simp only [Equiv.symm_apply_apply] at hcurr_in
            exact hcurrent_notin hcurr_in
      · intro hcons_empty; exact (List.cons_ne_nil current acc hcons_empty).elim
      · right; simp only [Equiv.symm_apply_apply]; exact List.mem_cons_self
      · intro e he hne
        simp only [List.mem_cons] at he ⊢
        rcases he with rfl | he_acc
        · rcases hinv with hacc_empty | hinv_mem
          · exact (hne (hinit hacc_empty)).elim
          · right; exact hinv_mem
        · right; exact hback e he_acc hne

/-- orbitList produces a list without duplicates.

    Proof: Each element in the orbit is σ^k(start) for distinct k values.
    Since σ is a bijection, these are all distinct until we cycle back to start. -/
lemma orbitList_nodup {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) :
    (orbitList σ start fuel).Nodup := by
  simp only [orbitList]
  apply orbitList_go_nodup
  · exact List.nodup_nil
  · exact List.not_mem_nil
  · intro _; rfl
  · left; rfl
  · intro e he; exact (List.not_mem_nil he).elim

/-- The start element is always in its orbit (when fuel > 0). -/
lemma start_mem_orbitList {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (hfuel : fuel > 0) :
    start ∈ orbitList σ start fuel := by
  simp only [orbitList]
  exact orbitList_go_mem_current σ start fuel start [] hfuel

/-- If c is in the orbit of b and σ c ≠ b, then σ c is also in the orbit of b. -/
private lemma orbitList_go_sigma_mem {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (current : α) (acc : List α)
    (c : α) (hc : c ∈ orbitList.go σ start fuel current acc)
    (hne : σ c ≠ start) :
    σ c ∈ orbitList.go σ start fuel current acc := by
  induction fuel generalizing current acc with
  | zero =>
    simp only [orbitList.go, List.mem_reverse] at hc ⊢
    -- In fuel=0 case, result is acc.reverse, so c ∈ acc
    -- We can't prove σ c ∈ acc in general without more info
    -- This case shouldn't happen with sufficient fuel
    sorry
  | succ n ih =>
    simp only [orbitList.go] at hc ⊢
    split_ifs at hc ⊢ with heq
    · -- Cycle complete: σ current = start
      simp only [List.mem_reverse, List.mem_cons] at hc ⊢
      rcases hc with rfl | hc_acc
      · -- c = current, so σ c = start, contradiction
        exact (hne heq).elim
      · -- c ∈ acc, need σ c ∈ current :: acc
        sorry -- Need more invariants about acc
    · -- Continue iteration
      apply ih
      exact hc

/-- Helper: If c is in the orbit starting from start, c is reachable by σ applications.
    More precisely, if c ∈ orbitList σ start fuel, then c = σ^k(start) for some k. -/
private lemma orbitList_go_exists_pow {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ) (current : α) (acc : List α)
    (k : ℕ) (hcurr : current = (σ ^ k) start)
    (hacc : ∀ a ∈ acc, ∃ j < k, a = (σ ^ j) start) :
    ∀ c ∈ orbitList.go σ start fuel current acc, ∃ m, c = (σ ^ m) start := by
  induction fuel generalizing current acc k with
  | zero =>
    simp only [orbitList.go, List.mem_reverse]
    intro c hc
    obtain ⟨j, _, hj⟩ := hacc c hc
    exact ⟨j, hj⟩
  | succ n ih =>
    simp only [orbitList.go]
    split_ifs with heq
    · -- Cycle complete
      intro c hc
      simp only [List.mem_reverse, List.mem_cons] at hc
      rcases hc with rfl | hc_acc
      · exact ⟨k, hcurr⟩
      · obtain ⟨j, _, hj⟩ := hacc c hc_acc
        exact ⟨j, hj⟩
    · -- Continue
      apply ih (σ current) (current :: acc) (k + 1)
      · rw [pow_succ', Perm.mul_apply, hcurr]
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha_acc
        · exact ⟨k, Nat.lt_succ_self k, hcurr⟩
        · obtain ⟨j, hj_lt, hj⟩ := hacc a ha_acc
          exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj⟩

/-- Every element in an orbit is a power of σ applied to the start. -/
lemma orbitList_exists_pow {α : Type*} [DecidableEq α]
    (σ : Perm α) (start : α) (fuel : ℕ)
    (c : α) (hc : c ∈ orbitList σ start fuel) :
    ∃ k, c = (σ ^ k) start := by
  simp only [orbitList] at hc
  have h := orbitList_go_exists_pow σ start fuel start [] 0
    (by simp) (fun a ha => (List.not_mem_nil ha).elim)
  exact h c hc

/-- If two orbits share an element, they have the same elements.
    This follows from the fact that orbits are equivalence classes under the
    relation "reachable by repeated application of σ". -/
lemma orbitList_eq_of_mem {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a b : α) (fuel : ℕ)
    (hab : a ∈ orbitList σ b fuel) :
    (orbitList σ a fuel).toFinset = (orbitList σ b fuel).toFinset := by
  -- This is a fundamental property of orbits
  -- If a ∈ orbit(b), then orbit(a) = orbit(b) as sets
  -- Strategy: Use MulAction.orbit_eq_iff from Mathlib
  -- First connect our orbitList to MulAction.orbit
  ext c
  simp only [List.mem_toFinset]
  constructor
  · -- c ∈ orbitList σ a fuel → c ∈ orbitList σ b fuel
    intro hc
    -- c = σ^m(a) for some m, and a = σ^k(b) for some k
    -- So c = σ^(m+k)(b), which is in the orbit of b
    obtain ⟨m, hm⟩ := orbitList_exists_pow σ a fuel c hc
    obtain ⟨k, hk⟩ := orbitList_exists_pow σ b fuel a hab
    -- c = σ^(m+k)(b), need to show this is in orbitList σ b fuel
    -- This requires that all powers of σ on b are in the orbit list
    -- For now, we use sorry - needs more orbit structure lemmas
    sorry
  · -- c ∈ orbitList σ b fuel → c ∈ orbitList σ a fuel
    intro hc
    -- Similar reasoning: c = σ^m(b), a = σ^k(b)
    -- So c = σ^(m-k)(a) mod cycle length
    obtain ⟨m, hm⟩ := orbitList_exists_pow σ b fuel c hc
    obtain ⟨k, hk⟩ := orbitList_exists_pow σ b fuel a hab
    -- c = σ^m(b) = σ^(m-k)(a) (mod cycle length)
    -- Need to show c ∈ orbitList σ a fuel
    sorry

/-- Helper: foldl invariant for decomposePerm.

    After processing elements, the accumulated cycles satisfy all required properties.
    The key insight is that `seen` is a superset of cycle elements, and is closed under orbits. -/
private lemma decomposePerm_foldl_invariant {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (elems : List α)
    (init_cycles : List (List α)) (init_seen : Finset α)
    -- Invariant: all cycles have length ≥ 2
    (hinit_len : ∀ c ∈ init_cycles, c.length ≥ 2)
    -- Invariant: all cycles are nodup
    (hinit_nodup : ∀ c ∈ init_cycles, c.Nodup)
    -- Invariant: cycles are pairwise disjoint
    (hinit_pairwise : init_cycles.Pairwise List.Disjoint)
    -- Invariant: cycle elements are in seen
    (hinit_cycles_in_seen : ∀ c ∈ init_cycles, ∀ a ∈ c, a ∈ init_seen)
    -- Invariant: seen is closed under orbits (if a ∈ seen, then orbit(a) ⊆ seen)
    (hinit_seen_closed : ∀ a ∈ init_seen, (orbitList σ a (Fintype.card α)).toFinset ⊆ init_seen) :
    let (cycles, _seen) := elems.foldl (fun (acc : List (List α) × Finset α) elem =>
      let (cycles, seen) := acc
      if elem ∈ seen then (cycles, seen)
      else
        let orbit := orbitList σ elem (Fintype.card α)
        let newSeen := seen ∪ orbit.toFinset
        if orbit.length ≥ 2 then (orbit :: cycles, newSeen)
        else (cycles, newSeen)
    ) (init_cycles, init_seen)
    (∀ c ∈ cycles, c.length ≥ 2) ∧
    (∀ c ∈ cycles, c.Nodup) ∧
    cycles.Pairwise List.Disjoint := by
  induction elems generalizing init_cycles init_seen with
  | nil => exact ⟨hinit_len, hinit_nodup, hinit_pairwise⟩
  | cons e es ih =>
    simp only [List.foldl_cons]
    split_ifs with h_seen h_len
    -- Case 1: e already seen → state unchanged
    · exact ih init_cycles init_seen hinit_len hinit_nodup hinit_pairwise
        hinit_cycles_in_seen hinit_seen_closed
    -- Case 2: e not seen, orbit.length ≥ 2 → add orbit
    · apply ih
      -- length ≥ 2
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc_old
        · exact h_len
        · exact hinit_len c hc_old
      -- nodup
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc_old
        · exact orbitList_nodup σ e (Fintype.card α)
        · exact hinit_nodup c hc_old
      -- pairwise disjoint
      · constructor
        · -- New orbit is disjoint from all old cycles
          intro c hc_old a ha_orbit ha_c
          -- a is in orbit of e and also in old cycle c
          -- Old cycles are subsets of init_seen
          have ha_in_init : a ∈ init_seen := hinit_cycles_in_seen c hc_old a ha_c
          -- Since seen is closed under orbits, orbit(a) ⊆ seen
          have horbit_a_in_seen := hinit_seen_closed a ha_in_init
          -- orbit(e) = orbit(a) since a ∈ orbit(e)
          have horbit_eq := orbitList_eq_of_mem σ a e (Fintype.card α) ha_orbit
          -- e ∈ orbit(e)
          have he_orbit : e ∈ orbitList σ e (Fintype.card α) := by
            apply start_mem_orbitList
            exact Fintype.card_pos_iff.mpr ⟨e⟩
          -- e ∈ orbit(a) (since orbit(e) = orbit(a))
          have he_in_orbit_a : e ∈ (orbitList σ a (Fintype.card α)).toFinset := by
            rw [horbit_eq]
            simp only [List.mem_toFinset]
            exact he_orbit
          -- Therefore e ∈ seen
          have he_in_seen : e ∈ init_seen := horbit_a_in_seen he_in_orbit_a
          -- Contradiction with h_seen
          exact h_seen he_in_seen
        · exact hinit_pairwise
      -- cycles_in_seen: new orbit is in new seen, old cycles are in old seen ⊆ new seen
      · intro c hc a ha
        simp only [List.mem_cons] at hc
        simp only [Finset.mem_union, List.mem_toFinset]
        rcases hc with rfl | hc_old
        · right; exact ha
        · left; exact hinit_cycles_in_seen c hc_old a ha
      -- seen_closed: new seen is closed under orbits
      · intro a ha_new
        simp only [Finset.mem_union, List.mem_toFinset] at ha_new
        intro b hb
        simp only [Finset.mem_union, List.mem_toFinset]
        rcases ha_new with ha_old | ha_orbit_e
        · -- a was already in seen, so orbit(a) ⊆ seen ⊆ new_seen
          left
          exact hinit_seen_closed a ha_old hb
        · -- a is in orbit(e), so orbit(a) = orbit(e)
          have horbit_eq := orbitList_eq_of_mem σ a e (Fintype.card α) ha_orbit_e
          right
          rw [← List.mem_toFinset, ← horbit_eq]
          exact hb
    -- Case 3: e not seen, orbit.length < 2 → don't add, but update seen
    · apply ih
      · exact hinit_len
      · exact hinit_nodup
      · exact hinit_pairwise
      -- cycles_in_seen: old cycles stay in larger seen
      · intro c hc a ha
        simp only [Finset.mem_union, List.mem_toFinset]
        left
        exact hinit_cycles_in_seen c hc a ha
      -- seen_closed: same argument as Case 2
      · intro a ha_new
        simp only [Finset.mem_union, List.mem_toFinset] at ha_new
        intro b hb
        simp only [Finset.mem_union, List.mem_toFinset]
        rcases ha_new with ha_old | ha_orbit_e
        · left; exact hinit_seen_closed a ha_old hb
        · have horbit_eq := orbitList_eq_of_mem σ a e (Fintype.card α) ha_orbit_e
          right
          rw [← List.mem_toFinset, ← horbit_eq]
          exact hb

/-- Theorem: decomposePerm produces a valid cycle decomposition.

    The result satisfies all CycleDecomposition invariants.

    Proof sketch:
    1. Non-empty: follows from length ≥ 2
    2. Length ≥ 2: we only include orbits with length ≥ 2 in the filter
    3. Nodup: orbit elements are distinct (follows from orbitList_nodup)
    4. Pairwise disjoint: tracked via `seen` set; different orbits don't share elements -/
theorem decomposePerm_valid {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    let cycles := decomposePerm σ
    (∀ c ∈ cycles, c ≠ []) ∧
    (∀ c ∈ cycles, c.length ≥ 2) ∧
    (∀ c ∈ cycles, c.Nodup) ∧
    cycles.Pairwise List.Disjoint := by
  simp only [decomposePerm]
  -- Apply the foldl invariant lemma
  have hinv := decomposePerm_foldl_invariant σ σ.support.toList [] ∅
    (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => (List.not_mem_nil h).elim)
    List.Pairwise.nil
    (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => absurd h (Finset.notMem_empty _))
  obtain ⟨h_len, h_nodup, h_pairwise⟩ := hinv
  -- The result is cycles.reverse
  refine ⟨?_, ?_, ?_, ?_⟩
  -- nonempty: follows from length ≥ 2
  · intro c hc
    have hlen := h_len c (List.mem_reverse.mp hc)
    intro heq
    rw [heq] at hlen
    simp at hlen
  -- length ≥ 2
  · intro c hc
    exact h_len c (List.mem_reverse.mp hc)
  -- nodup
  · intro c hc
    exact h_nodup c (List.mem_reverse.mp hc)
  -- pairwise disjoint: reverse preserves pairwise
  · rw [List.pairwise_reverse]
    exact h_pairwise.imp (fun hd => List.disjoint_comm.mp hd)

/-- Construct a CycleDecomposition from a permutation. -/
noncomputable def toCycleDecomposition {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    CycleDecomposition α where
  cycles := decomposePerm σ
  all_nonempty := fun c hc => (decomposePerm_valid σ).1 c hc
  all_length_ge_2 := fun c hc => (decomposePerm_valid σ).2.1 c hc
  all_nodup := fun c hc => (decomposePerm_valid σ).2.2.1 c hc
  pairwise_disjoint := (decomposePerm_valid σ).2.2.2

/-- Helper: orbitList has length equal to the size of cycleOf's support, when starting from support.
    This connects our orbitList to Mathlib's cycle structure. -/
lemma orbitList_length_eq_cycleOf_card {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start : α) (hstart : start ∈ σ.support) :
    (orbitList σ start (Fintype.card α)).length = (σ.cycleOf start).support.card := by
  -- The orbit length equals the order of start under σ, which equals cycleOf support size
  sorry

/-- Helper: orbitList produces the same list as Mathlib's toList when starting from support. -/
lemma orbitList_eq_toList {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start : α) (hstart : start ∈ σ.support) :
    orbitList σ start (Fintype.card α) = σ.toList start := by
  -- Both produce [start, σ(start), σ²(start), ...] up to cycle length
  sorry

/-- Helper: formPerm of orbitList equals cycleOf.
    This is the key lemma connecting our representation to Mathlib's cycle structure. -/
lemma formPerm_orbitList_eq_cycleOf {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start : α) (hstart : start ∈ σ.support) :
    (orbitList σ start (Fintype.card α)).formPerm = σ.cycleOf start := by
  rw [orbitList_eq_toList σ start hstart]
  exact Equiv.Perm.formPerm_toList σ start

/-- Helper: elements in the go function's result are in support if current and acc elements are. -/
private lemma orbitList_go_subset_support {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start current : α) (acc : List α) (fuel : ℕ)
    (hcurrent : current ∈ σ.support) (hacc : ∀ a ∈ acc, a ∈ σ.support) :
    ∀ b ∈ orbitList.go σ start fuel current acc, b ∈ σ.support := by
  induction fuel generalizing current acc with
  | zero =>
    simp only [orbitList.go, List.mem_reverse]
    exact hacc
  | succ n ih =>
    simp only [orbitList.go]
    split_ifs with heq
    -- Case: σ current = start, so we return (current :: acc).reverse
    · simp only [List.mem_reverse, List.mem_cons]
      intro b hb
      rcases hb with rfl | hb_acc
      · exact hcurrent
      · exact hacc b hb_acc
    -- Case: continue with σ current
    · apply ih
      · exact Equiv.Perm.apply_mem_support.mpr hcurrent
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha_old
        · exact hcurrent
        · exact hacc a ha_old

/-- Elements in an orbit under σ are in the support of σ.

    If we start from an element in the support and follow the orbit,
    all elements we visit are also in the support. -/
lemma orbitList_subset_support {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start : α) (hstart : start ∈ σ.support) (fuel : ℕ)
    (b : α) (hb : b ∈ orbitList σ start fuel) : b ∈ σ.support := by
  simp only [orbitList] at hb
  have hacc : ∀ a ∈ ([] : List α), a ∈ σ.support := fun _ h => (List.not_mem_nil h).elim
  exact orbitList_go_subset_support σ start start [] fuel hstart hacc b hb

/-- Helper: every cycle in the foldl accumulator comes from an orbit of a support element. -/
private lemma decomposePerm_foldl_mem {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (elems : List α) (helems : ∀ e ∈ elems, e ∈ σ.support)
    (init_cycles : List (List α)) (init_seen : Finset α)
    (hinit : ∀ c ∈ init_cycles, ∃ s ∈ σ.support, c = orbitList σ s (Fintype.card α)) :
    let (cycles, _) := elems.foldl (fun (acc : List (List α) × Finset α) elem =>
      let (cycles, seen) := acc
      if elem ∈ seen then (cycles, seen)
      else
        let orbit := orbitList σ elem (Fintype.card α)
        let newSeen := seen ∪ orbit.toFinset
        if orbit.length ≥ 2 then (orbit :: cycles, newSeen)
        else (cycles, newSeen)
    ) (init_cycles, init_seen)
    ∀ c ∈ cycles, ∃ s ∈ σ.support, c = orbitList σ s (Fintype.card α) := by
  induction elems generalizing init_cycles init_seen with
  | nil => exact hinit
  | cons e es ih =>
    simp only [List.foldl_cons]
    split_ifs with h_seen h_len
    -- Case: e already seen → cycles unchanged
    · apply ih
      · intro x hx; exact helems x (List.mem_cons_of_mem e hx)
      · exact hinit
    -- Case: e not seen, orbit.length ≥ 2 → add orbit to cycles
    · apply ih
      · intro x hx; exact helems x (List.mem_cons_of_mem e hx)
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc_old
        · exact ⟨e, helems e List.mem_cons_self, rfl⟩
        · exact hinit c hc_old
    -- Case: e not seen, orbit.length < 2 → cycles unchanged
    · apply ih
      · intro x hx; exact helems x (List.mem_cons_of_mem e hx)
      · exact hinit

/-- Elements not in support are not in any cycle of the decomposition.

    This is crucial for proving keeler_theorem: if x ∉ σ.support, then x is not
    in any cycle of decomposePerm σ, so x can serve as a fresh helper. -/
lemma not_mem_support_not_mem_cycle {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a : α) (ha : a ∉ σ.support)
    (c : List α) (hc : c ∈ decomposePerm σ) : a ∉ c := by
  -- Show that c comes from an orbit of a support element
  simp only [decomposePerm] at hc
  have hinit : ∀ c ∈ ([] : List (List α)), ∃ s ∈ σ.support, c = orbitList σ s (Fintype.card α) :=
    fun _ h => (List.not_mem_nil h).elim
  have hcycles := decomposePerm_foldl_mem σ σ.support.toList
    (fun e he => Finset.mem_toList.mp he) [] ∅ hinit
  simp only [List.mem_reverse] at hc
  obtain ⟨s, hs_supp, hc_eq⟩ := hcycles c hc
  -- Now c = orbitList σ s n for some s ∈ support
  rw [hc_eq]
  intro ha_in_orbit
  -- But all elements in orbitList are in support
  have := orbitList_subset_support σ s hs_supp (Fintype.card α) a ha_in_orbit
  exact ha this

/-- The folding function used in cycleDecompToPerm -/
private def cycleFoldFn {α : Type*} [DecidableEq α] (acc : Perm α) (c : List α) : Perm α :=
  if c = [] then acc else acc * c.formPerm

/-- Helper: foldl of formPerms with any initial accumulator fixes elements not in any cycle. -/
private lemma foldl_cycleFoldFn_apply_not_mem_aux {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (init : Perm α) (a : α)
    (ha : ∀ c ∈ cycles, a ∉ c) (hne : ∀ c ∈ cycles, c ≠ []) :
    (cycles.foldl cycleFoldFn init) a = init a := by
  induction cycles generalizing init with
  | nil => simp only [List.foldl_nil]
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have ha_c : a ∉ c := ha c (by simp)
    have ha_rest : ∀ c' ∈ rest, a ∉ c' := fun c' hc' => ha c' (List.mem_cons_of_mem c hc')
    have hc_ne : c ≠ [] := hne c (by simp)
    have hrest_ne : ∀ c' ∈ rest, c' ≠ [] := fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
    simp only [cycleFoldFn, hc_ne, ↓reduceIte]
    rw [ih (init * c.formPerm) ha_rest hrest_ne, Perm.mul_apply,
        List.formPerm_apply_of_notMem ha_c]

/-- Helper: foldl of formPerms fixes elements not in any cycle.
    The cycles must be nonempty for the multiplication to happen. -/
private lemma foldl_cycleFoldFn_apply_not_mem {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (a : α)
    (ha : ∀ c ∈ cycles, a ∉ c) (hne : ∀ c ∈ cycles, c ≠ []) :
    (cycles.foldl cycleFoldFn 1) a = a := by
  rw [foldl_cycleFoldFn_apply_not_mem_aux cycles 1 a ha hne]
  simp only [Perm.one_apply]

/-- The match-based foldl equals the if-based foldl -/
private lemma cycleDecompToPerm_eq_foldl_cycleFoldFn {α : Type*} [DecidableEq α] [Fintype α]
    (cd : CycleDecomposition α) :
    cycleDecompToPerm cd = cd.cycles.foldl cycleFoldFn 1 := by
  simp only [cycleDecompToPerm]
  congr 1
  ext acc c
  simp only [cycleFoldFn]
  cases c with
  | nil => simp
  | cons hd tl => simp

/-- Helper: For elements not in support, both σ and the cycle product fix them. -/
lemma cycleDecompToPerm_apply_not_support {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a : α) (ha : a ∉ σ.support) :
    cycleDecompToPerm (toCycleDecomposition σ) a = a := by
  rw [cycleDecompToPerm_eq_foldl_cycleFoldFn]
  simp only [toCycleDecomposition]
  have ha_notin : ∀ c ∈ decomposePerm σ, a ∉ c := fun c hc =>
    not_mem_support_not_mem_cycle σ a ha c hc
  have hall_nonempty : ∀ c ∈ decomposePerm σ, c ≠ [] := (decomposePerm_valid σ).1
  exact foldl_cycleFoldFn_apply_not_mem (decomposePerm σ) a ha_notin hall_nonempty

/-- Helper: Every element in support appears in some cycle of decomposePerm.
    Proof by tracking an invariant through the foldl: elements in `seen` are in some cycle. -/
lemma support_mem_some_cycle {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a : α) (ha : a ∈ σ.support) :
    ∃ c ∈ decomposePerm σ, a ∈ c := by
  -- Key invariant: every element in seen appears in some cycle in cycles
  simp only [decomposePerm]
  -- We'll prove an invariant for the foldl
  let n := Fintype.card α
  -- Process support elements tracking (cycles, seen)
  suffices h : ∀ elems : List α,
    (∀ e ∈ elems, e ∈ σ.support) →
    ∀ init_cycles : List (List α), ∀ init_seen : Finset α,
    (∀ x ∈ init_seen, ∃ c ∈ init_cycles, x ∈ c) →
    (a ∈ elems ∨ a ∈ init_seen) →
    let (cycles, _) := elems.foldl (fun (acc : List (List α) × Finset α) elem =>
      let (cycles, seen) := acc
      if elem ∈ seen then (cycles, seen)
      else
        let orbit := orbitList σ elem n
        let newSeen := seen ∪ orbit.toFinset
        if orbit.length ≥ 2 then (orbit :: cycles, newSeen)
        else (cycles, newSeen)
    ) (init_cycles, init_seen)
    ∃ c ∈ cycles.reverse, a ∈ c by
    have ha_in_list : a ∈ σ.support.toList := Finset.mem_toList.mpr ha
    have hinit : ∀ x ∈ (∅ : Finset α), ∃ c ∈ ([] : List (List α)), x ∈ c :=
      fun x hx => (Finset.not_mem_empty x hx).elim
    exact h σ.support.toList (fun e he => Finset.mem_toList.mp he) [] ∅ hinit (Or.inl ha_in_list)
  -- Prove the invariant by induction on elems
  intro elems helems init_cycles init_seen hinv ha_or
  induction elems generalizing init_cycles init_seen with
  | nil =>
    -- a must be in init_seen
    rcases ha_or with ha_elems | ha_seen
    · exact (List.not_mem_nil ha_elems).elim
    · obtain ⟨c, hc_mem, ha_c⟩ := hinv a ha_seen
      exact ⟨c, List.mem_reverse.mpr hc_mem, ha_c⟩
  | cons e es ih =>
    simp only [List.foldl_cons]
    split_ifs with h_seen h_len
    · -- e already in seen, cycles unchanged
      apply ih
      · intro x hx; exact helems x (List.mem_cons_of_mem e hx)
      · exact hinv
      · rcases ha_or with ha_elems | ha_seen
        · simp only [List.mem_cons] at ha_elems
          rcases ha_elems with rfl | ha_es
          · exact Or.inr h_seen
          · exact Or.inl ha_es
        · exact Or.inr ha_seen
    · -- e not in seen, orbit.length ≥ 2, add orbit to cycles
      apply ih
      · intro x hx; exact helems x (List.mem_cons_of_mem e hx)
      · -- New invariant: elements in newSeen are in some cycle
        intro x hx
        simp only [Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with hx_old | hx_orbit
        · -- x was already in init_seen
          obtain ⟨c, hc_mem, hx_c⟩ := hinv x hx_old
          exact ⟨c, List.mem_cons_of_mem _ hc_mem, hx_c⟩
        · -- x is in the new orbit
          exact ⟨orbitList σ e n, by simp, hx_orbit⟩
      · rcases ha_or with ha_elems | ha_seen
        · simp only [List.mem_cons] at ha_elems
          rcases ha_elems with rfl | ha_es
          · -- a = e, so a is in the orbit we're adding
            right
            simp only [Finset.mem_union, List.mem_toFinset]
            right
            have he_supp : a ∈ σ.support := helems a (by simp)
            have hne : σ a ≠ a := Equiv.Perm.mem_support.mp he_supp
            have hα_nonempty : Nonempty α := ⟨a⟩
            exact start_mem_orbitList σ a n (Fintype.card_pos)
          · exact Or.inl ha_es
        · right
          simp only [Finset.mem_union]
          exact Or.inl ha_seen
    · -- e not in seen, orbit.length < 2, cycles unchanged but seen updated
      -- This case is actually impossible for support elements
      -- since orbit of a support element has length ≥ 2
      exfalso
      have he_supp : e ∈ σ.support := helems e (by simp)
      have hne : σ e ≠ e := Equiv.Perm.mem_support.mp he_supp
      have hα_nonempty : Nonempty α := ⟨e⟩
      -- The orbit contains e and σ e as distinct elements
      have he_in : e ∈ orbitList σ e n := start_mem_orbitList σ e n Fintype.card_pos
      have hse_in : σ e ∈ orbitList σ e n := by
        simp only [orbitList]
        -- After first step: current = σ e, acc = [e]
        cases hn : Fintype.card α with
        | zero => exact (Nat.not_lt_zero 0 (hn ▸ Fintype.card_pos)).elim
        | succ m =>
          -- n = m + 1, so orbitList.go processes at least one step
          show σ e ∈ orbitList.go σ e n e []
          simp only [show n = m + 1 from hn]
          unfold orbitList.go
          simp only  -- unfold the let binding
          split_ifs with heq
          · -- σ e = e, contradiction with hne
            exact (hne heq).elim
          · -- Continue: now current = σ e, acc = [e]
            -- σ e is now the current element, use orbitList_go_mem_current
            apply orbitList_go_mem_current
            -- Need m > 0. Since σ e ≠ e, we have at least 2 elements
            by_contra hm0
            push_neg at hm0
            -- m ≤ 0 means m = 0
            have hm_eq : m = 0 := Nat.le_zero.mp hm0
            -- m = 0 means Fintype.card α = 1, but we have e and σ e distinct
            rw [hm_eq] at hn
            have hcard := Fintype.card_le_one_iff.mp (le_of_eq hn)
            exact heq (hcard (σ e) e)
      -- Two distinct elements in a nodup list means length ≥ 2
      have hlen : (orbitList σ e n).length ≥ 2 := by
        by_contra hlt
        push_neg at hlt
        match hlen_eq : (orbitList σ e n).length with
        | 0 =>
          rw [List.length_eq_zero_iff] at hlen_eq
          rw [hlen_eq] at he_in
          exact List.not_mem_nil he_in
        | 1 =>
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen_eq
          rw [hx] at he_in hse_in
          simp only [List.mem_singleton] at he_in hse_in
          -- he_in : e = x, hse_in : σ e = x
          exact hne (hse_in.trans he_in.symm)
        | m + 2 => omega
      omega

/-- Helper: formPerm of an orbit acts like σ on elements of the orbit. -/
lemma formPerm_orbit_eq_sigma {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (start : α) (hstart : start ∈ σ.support)
    (a : α) (ha : a ∈ orbitList σ start (Fintype.card α)) :
    (orbitList σ start (Fintype.card α)).formPerm a = σ a := by
  -- Use formPerm_orbitList_eq_cycleOf and cycleOf_apply_self
  have h := formPerm_orbitList_eq_cycleOf σ start hstart
  rw [h]
  -- a is in the orbit of start, so cycleOf applies σ
  obtain ⟨k, hk⟩ := orbitList_exists_pow σ start (Fintype.card α) a ha
  rw [hk]
  rw [Equiv.Perm.cycleOf_apply_apply_pow_self σ start k]
  simp only [pow_succ', Perm.mul_apply]

/-- Helper: foldl with formPerms where exactly one cycle contains a. -/
private lemma foldl_cycleFoldFn_apply_unique_mem {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (init : Perm α) (a : α)
    (hne : ∀ c ∈ cycles, c ≠ [])
    (hnodup : ∀ c ∈ cycles, c.Nodup)
    (hpairwise : cycles.Pairwise List.Disjoint)
    (c₀ : List α) (hc₀ : c₀ ∈ cycles) (ha₀ : a ∈ c₀) :
    (cycles.foldl cycleFoldFn init) a = init (c₀.formPerm a) := by
  induction cycles generalizing init c₀ with
  | nil => simp at hc₀
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have hc_ne : c ≠ [] := hne c (by simp)
    have hrest_ne : ∀ c' ∈ rest, c' ≠ [] := fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
    have hrest_nodup : ∀ c' ∈ rest, c'.Nodup := fun c' hc' =>
      hnodup c' (List.mem_cons_of_mem c hc')
    have hrest_pairwise : rest.Pairwise List.Disjoint := List.Pairwise.of_cons hpairwise
    simp only [cycleFoldFn, hc_ne, ↓reduceIte]
    simp only [List.mem_cons] at hc₀
    rcases hc₀ with rfl | hc₀_rest
    · -- c₀ = c, so a ∈ c and all other cycles (rest) don't contain a
      have hc_nodup : c₀.Nodup := hnodup c₀ (by simp)
      have hc_disjoint_rest : ∀ c' ∈ rest, List.Disjoint c₀ c' := fun c' hc' =>
        List.rel_of_pairwise_cons hpairwise hc'
      have ha_rest : ∀ c' ∈ rest, a ∉ c' := fun c' hc' ha' =>
        hc_disjoint_rest c' hc' ha₀ ha'
      rw [foldl_cycleFoldFn_apply_not_mem_aux rest (init * c₀.formPerm) a ha_rest hrest_ne]
      simp only [Perm.mul_apply]
    · -- c₀ ∈ rest
      have hc_disjoint_rest : ∀ c' ∈ rest, List.Disjoint c c' := fun c' hc' =>
        List.rel_of_pairwise_cons hpairwise hc'
      -- a ∉ c because c and c₀ are disjoint
      have ha_not_c : a ∉ c := fun ha_c => hc_disjoint_rest c₀ hc₀_rest ha_c ha₀
      -- c₀.formPerm a ∈ c₀ since a ∈ c₀
      have hfa_in_c₀ : c₀.formPerm a ∈ c₀ := List.formPerm_apply_mem_of_mem ha₀
      -- c₀.formPerm a ∉ c since c and c₀ are disjoint
      have hfa_not_c : c₀.formPerm a ∉ c := fun hfa_c =>
        hc_disjoint_rest c₀ hc₀_rest hfa_c hfa_in_c₀
      rw [ih (init * c.formPerm) hrest_ne hrest_nodup hrest_pairwise c₀ hc₀_rest ha₀]
      simp only [Perm.mul_apply]
      rw [List.formPerm_apply_of_notMem hfa_not_c]

/-- Helper: For elements in support, exactly one cycle contains them and acts correctly. -/
lemma cycleDecompToPerm_apply_support {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (a : α) (ha : a ∈ σ.support) :
    cycleDecompToPerm (toCycleDecomposition σ) a = σ a := by
  rw [cycleDecompToPerm_eq_foldl_cycleFoldFn]
  simp only [toCycleDecomposition]
  -- a is in some cycle
  obtain ⟨c₀, hc₀_mem, ha_c₀⟩ := support_mem_some_cycle σ a ha
  -- Get the properties of decomposePerm
  have hvalid := decomposePerm_valid σ
  have hne := hvalid.1
  have hnodup := hvalid.2.2.1
  have hpairwise := hvalid.2.2.2
  rw [foldl_cycleFoldFn_apply_unique_mem (decomposePerm σ) 1 a hne hnodup hpairwise
      c₀ hc₀_mem ha_c₀]
  simp only [Perm.one_apply]
  -- c₀ = orbitList σ s n for some s ∈ support, and c₀.formPerm a = σ a
  simp only [decomposePerm] at hc₀_mem
  have hinit : ∀ c ∈ ([] : List (List α)), ∃ s ∈ σ.support, c = orbitList σ s (Fintype.card α) :=
    fun _ h => (List.not_mem_nil h).elim
  have hcycles := decomposePerm_foldl_mem σ σ.support.toList
    (fun e he => Finset.mem_toList.mp he) [] ∅ hinit
  simp only [List.mem_reverse] at hc₀_mem
  obtain ⟨s, hs, hc₀_eq⟩ := hcycles c₀ hc₀_mem
  rw [hc₀_eq] at ha_c₀ ⊢
  exact formPerm_orbit_eq_sigma σ s hs a ha_c₀

/-- Theorem: decomposing a permutation and converting back gives the original. -/
theorem decompose_roundtrip {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    cycleDecompToPerm (toCycleDecomposition σ) = σ := by
  ext a
  by_cases ha : a ∈ σ.support
  · -- For elements in support, the cycle decomposition acts like σ
    exact cycleDecompToPerm_apply_support σ a ha
  · -- For elements not in support, both sides fix a
    rw [cycleDecompToPerm_apply_not_support σ a ha]
    exact (Equiv.Perm.notMem_support.mp ha).symm

/-- Given a cycle decomposition and helpers x, y, produce the full restoration sequence.

    For each cycle, we choose a split point. The algorithm:
    1. Apply keelerCycleSwaps to each cycle
    2. If odd number of cycles, append (x, y) at the end

    Preconditions:
    - x, y not in any cycle
    - x ≠ y
-/
def keelerFullSwaps {α : Type*} [DecidableEq α]
    (cd : CycleDecomposition α)
    (splitPoints : List Nat) -- split point for each cycle
    (x y : α)
    (hsplits_len : splitPoints.length = cd.cycles.length)
    (hsplits_valid : ∀ (i : Nat) (hi : i < cd.cycles.length),
      splitPoints.get ⟨i, by omega⟩ < (cd.cycles.get ⟨i, hi⟩).length - 1)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) : TranspositionSeq α :=
  -- Generate swaps for each cycle using index
  let n := cd.cycles.length
  let cycleSwaps := (List.finRange n).flatMap fun ⟨i, hi⟩ =>
    let cycle := cd.cycles.get ⟨i, hi⟩
    have hcycle_mem : cycle ∈ cd.cycles := List.get_mem cd.cycles ⟨i, hi⟩
    have hcycle_nonempty : cycle ≠ [] := cd.all_nonempty cycle hcycle_mem
    have hcycle_len : cycle.length ≥ 2 := cd.all_length_ge_2 cycle hcycle_mem
    have hcycle_nodup : cycle.Nodup := cd.all_nodup cycle hcycle_mem
    have hsplit_idx : i < splitPoints.length := by omega
    let splitPt := splitPoints.get ⟨i, hsplit_idx⟩
    have hsplit_valid : splitPt < cycle.length - 1 := hsplits_valid i hi
    keelerCycleSwaps cycle splitPt x y
      hcycle_nonempty hcycle_len hsplit_valid
      (hx_notin cycle hcycle_mem) (hy_notin cycle hcycle_mem)
      hxy hcycle_nodup
  -- If odd number of cycles, append (x, y) to restore helpers
  if n % 2 = 1 then
    cycleSwaps ++ [s(x, y)]
  else
    cycleSwaps

/-- Keeler algorithm using split point 0 for all cycles (simplest valid choice).

    This is a convenience wrapper that uses split point 0 for every cycle,
    which is always valid since every cycle has length ≥ 2 (so 0 < length - 1). -/
def keelerFullSwaps₀ {α : Type*} [DecidableEq α]
    (cd : CycleDecomposition α) (x y : α)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) : TranspositionSeq α :=
  keelerFullSwaps cd (List.replicate cd.cycles.length 0) x y
    (by simp [List.length_replicate])
    (fun i hi => by
      simp only [List.get_eq_getElem, List.getElem_replicate]
      exact Nat.sub_pos_of_lt (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩)))
    hx_notin hy_notin hxy

/-! ## Part 6: Properties of the Full Algorithm -/

/-- Key lemma: swap x y commutes with cycle permutations when x, y are not in the cycle. -/
lemma swap_commutes_with_cycle {α : Type*} [DecidableEq α]
    (cycle : List α) (hnodup : cycle.Nodup) (x y : α)
    (hx : x ∉ cycle) (hy : y ∉ cycle) :
    swap x y * cyclePerm cycle hnodup = cyclePerm cycle hnodup * swap x y := by
  ext a
  simp only [Perm.mul_apply, cyclePerm]
  by_cases hax : a = x
  · -- a = x case: swap sends x to y, formPerm fixes both
    subst hax
    rw [swap_apply_left, List.formPerm_apply_of_notMem hx]
    rw [List.formPerm_apply_of_notMem hy, swap_apply_left]
  · by_cases hay : a = y
    · -- a = y case: swap sends y to x, formPerm fixes both
      subst hay
      rw [swap_apply_right, List.formPerm_apply_of_notMem hy]
      rw [List.formPerm_apply_of_notMem hx, swap_apply_right]
    · -- a ∉ {x, y} case
      rw [swap_apply_of_ne_of_ne hax hay]
      by_cases hac : a ∈ cycle
      · -- a ∈ cycle: formPerm a ∈ cycle, so swap fixes it
        have hfa : cycle.formPerm a ∈ cycle := by
          -- formPerm permutes elements within the cycle
          rw [List.formPerm_mem_iff_mem]
          exact hac
        have hfax : cycle.formPerm a ≠ x := fun h => hx (h ▸ hfa)
        have hfay : cycle.formPerm a ≠ y := fun h => hy (h ▸ hfa)
        rw [swap_apply_of_ne_of_ne hfax hfay]
      · -- a ∉ cycle: formPerm fixes a, swap fixes a
        rw [List.formPerm_apply_of_notMem hac]
        rw [swap_apply_of_ne_of_ne hax hay]

/-- Applying keelerCycleSwaps to (cyclePerm * σrest) where σrest fixes x, y and cycle elements
    gives (swap x y * σrest). This is the key composition lemma.

    Proof sketch:
    1. applySeq (σcycle * σrest) swaps = (σcycle * σrest) * applySeq 1 swaps  (by applySeq_mul_one)
    2. From keeler_cycle_inverts: σcycle * applySeq 1 swaps = swap x y
    3. So applySeq 1 swaps = σcycle⁻¹ * swap x y
    4. σcycle and σrest commute (disjoint supports)
    5. σrest and swap x y commute (σrest fixes x, y)
    6. Result follows by algebra -/
lemma apply_cycle_swaps_product {α : Type*} [DecidableEq α]
    (cycle : List α) (i : Nat) (x y : α) (σrest : Perm α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle)
    (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup)
    (hrest_x : σrest x = x)
    (hrest_y : σrest y = y)
    (hrest_cycle : ∀ a ∈ cycle, σrest a = a) :
    let σcycle := cyclePerm cycle hcycle_nodup
    let swaps := keelerCycleSwaps cycle i x y hcycle_nonempty hcycle_len hi_valid
                                  hx_notin hy_notin hxy hcycle_nodup
    applySeq (σcycle * σrest) swaps = swap x y * σrest := by
  intro σcycle swaps
  -- Step 1: Use applySeq_mul_one to rewrite
  rw [applySeq_mul_one]
  -- Now: (σcycle * σrest) * applySeq 1 swaps = swap x y * σrest
  -- Step 2: From keeler_cycle_inverts, we know applySeq σcycle swaps = swap x y
  have h_inv : applySeq σcycle swaps = swap x y :=
    keeler_cycle_inverts cycle i x y hcycle_nonempty hcycle_len hi_valid
                         hx_notin hy_notin hxy hcycle_nodup
  -- Using applySeq_mul_one: applySeq σcycle swaps = σcycle * applySeq 1 swaps
  rw [applySeq_mul_one] at h_inv
  -- h_inv : σcycle * applySeq 1 swaps = swap x y
  -- So: applySeq 1 swaps = σcycle⁻¹ * swap x y
  have h_apply1 : applySeq 1 swaps = σcycle⁻¹ * swap x y := by
    apply_fun (σcycle⁻¹ * ·) at h_inv
    simp only [← mul_assoc, inv_mul_cancel, one_mul] at h_inv
    exact h_inv
  rw [h_apply1]
  -- Now: (σcycle * σrest) * (σcycle⁻¹ * swap x y) = swap x y * σrest
  -- Step 3: Show σcycle and σrest are disjoint (hence commute)
  have hdisjoint : σcycle.Disjoint σrest := by
    intro a
    by_cases ha : a ∈ cycle
    · right; exact hrest_cycle a ha
    · left
      simp only [σcycle, cyclePerm]
      exact List.formPerm_apply_of_notMem ha
  have hcommute : Commute σcycle σrest := hdisjoint.commute
  -- Step 4: Algebra
  -- (σcycle * σrest) * (σcycle⁻¹ * swap x y)
  -- = (σrest * σcycle) * (σcycle⁻¹ * swap x y)  (by commutativity)
  -- = σrest * (σcycle * (σcycle⁻¹ * swap x y))  (associativity, after earlier rewrite)
  -- = σrest * ((σcycle * σcycle⁻¹) * swap x y)
  -- = σrest * (1 * swap x y)
  -- = σrest * swap x y
  rw [hcommute.eq]
  -- Goal: σrest * σcycle * (σcycle⁻¹ * swap x y) = swap x y * σrest
  -- Reassociate to σrest * (σcycle * (σcycle⁻¹ * swap x y))
  rw [mul_assoc σrest σcycle]
  -- Simplify: σcycle * (σcycle⁻¹ * swap x y) = swap x y
  rw [mul_inv_cancel_left]
  -- Now: σrest * swap x y = swap x y * σrest
  -- Step 5: Show σrest and swap x y commute (σrest fixes x, y)
  ext a
  simp only [Perm.mul_apply]
  by_cases hax : a = x
  · rw [hax, swap_apply_left, hrest_x, swap_apply_left, hrest_y]
  · by_cases hay : a = y
    · rw [hay, swap_apply_right, hrest_y, swap_apply_right, hrest_x]
    · -- Need to show σrest a ≠ x and σrest a ≠ y
      have hrest_a_ne_x : σrest a ≠ x := fun h => hax (σrest.injective (h.trans hrest_x.symm))
      have hrest_a_ne_y : σrest a ≠ y := fun h => hay (σrest.injective (h.trans hrest_y.symm))
      rw [swap_apply_of_ne_of_ne hax hay, swap_apply_of_ne_of_ne hrest_a_ne_x hrest_a_ne_y]

/-- Helper: (swap x y)^2 = 1 -/
lemma swap_sq_eq_one {α : Type*} [DecidableEq α] (x y : α) : swap x y * swap x y = 1 := by
  ext a
  simp only [Perm.mul_apply, Perm.one_apply]
  by_cases hax : a = x
  · rw [hax, swap_apply_left, swap_apply_right]
  · by_cases hay : a = y
    · rw [hay, swap_apply_right, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne hax hay, swap_apply_of_ne_of_ne hax hay]

/-- Helper: foldl product of cycle permutations fixes elements not in any cycle.
    More general version with arbitrary starting permutation. -/
lemma cycles_foldl_fixes_outside_gen {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (init : Perm α) (a : α)
    (ha : ∀ c ∈ cycles, a ∉ c) (hinit : init a = a) :
    let σ := cycles.foldl (fun acc c =>
      match c with | [] => acc | _ => acc * c.formPerm) init
    σ a = a := by
  intro σ
  induction cycles generalizing init with
  | nil => simp only [σ, List.foldl_nil]; exact hinit
  | cons c rest ih =>
    have ha_c : a ∉ c := ha c (by simp)
    have ha_rest : ∀ c' ∈ rest, a ∉ c' := fun c' hc' => ha c' (by simp [hc'])
    simp only [σ, List.foldl_cons]
    match c with
    | [] => exact ih init ha_rest hinit
    | hd :: tl =>
      have hfix : (hd :: tl).formPerm a = a := List.formPerm_apply_of_notMem ha_c
      have hinit' : (init * (hd :: tl).formPerm) a = a := by
        simp only [Perm.mul_apply, hfix, hinit]
      exact ih (init * (hd :: tl).formPerm) ha_rest hinit'

/-- Helper: foldl product of cycle permutations fixes elements not in any cycle. -/
lemma cycles_foldl_fixes_outside {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (a : α) (ha : ∀ c ∈ cycles, a ∉ c) :
    let σ := cycles.foldl (fun acc c =>
      match c with | [] => acc | _ => acc * c.formPerm) 1
    σ a = a :=
  cycles_foldl_fixes_outside_gen cycles 1 a ha rfl

/-- Helper: foldl with initial value τ equals τ * foldl starting from 1,
    when all cycles are nonempty. -/
lemma cycles_foldl_init_mul {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (τ : Perm α) (hall_nonempty : ∀ c ∈ cycles, c ≠ []) :
    cycles.foldl (fun acc c => match c with | [] => acc | _ => acc * c.formPerm) τ
    = τ * cycles.foldl (fun acc c => match c with | [] => acc | _ => acc * c.formPerm) 1 := by
  induction cycles generalizing τ with
  | nil => simp only [List.foldl_nil, mul_one]
  | cons c rest ih =>
    have hc_ne : c ≠ [] := hall_nonempty c (by simp)
    have hrest_nonempty : ∀ c' ∈ rest, c' ≠ [] :=
      fun c' hc' => hall_nonempty c' (List.mem_cons_of_mem c hc')
    simp only [List.foldl_cons]
    -- foldl f τ (c :: rest) = foldl f (f τ c) rest = foldl f (τ * c.formPerm) rest
    obtain ⟨hd, tl, hc_eq⟩ : ∃ hd tl, c = hd :: tl := List.exists_cons_of_ne_nil hc_ne
    subst hc_eq
    rw [ih (τ * (hd :: tl).formPerm) hrest_nonempty]
    rw [ih (1 * (hd :: tl).formPerm) hrest_nonempty]
    simp only [one_mul, mul_assoc]

/-- Helper: swap x y commutes with a product of cycles not containing x or y. -/
lemma swap_commutes_with_cycles {α : Type*} [DecidableEq α]
    (cycles : List (List α)) (x y : α)
    (hx : ∀ c ∈ cycles, x ∉ c) (hy : ∀ c ∈ cycles, y ∉ c)
    (_hnodup : ∀ c ∈ cycles, c.Nodup) :
    let σ := cycles.foldl (fun acc c =>
      match c with | [] => acc | _ => acc * c.formPerm) 1
    swap x y * σ = σ * swap x y := by
  intro σ
  have hσx : σ x = x := cycles_foldl_fixes_outside cycles x hx
  have hσy : σ y = y := cycles_foldl_fixes_outside cycles y hy
  ext a
  simp only [Perm.mul_apply]
  by_cases hax : a = x
  · -- a = x: swap x y (σ x) = σ (swap x y x) simplifies to y = y
    simp only [hax, hσx, hσy, swap_apply_left]
  · by_cases hay : a = y
    · -- a = y: swap x y (σ y) = σ (swap x y y) simplifies to x = x
      simp only [hay, hσx, hσy, swap_apply_right]
    · rw [swap_apply_of_ne_of_ne hax hay]
      -- Need: swap x y (σ a) = σ a
      -- σ a ≠ x because if σ a = x then a = σ⁻¹ x = x (since σ fixes x), contradiction
      have hσa_ne_x : σ a ≠ x := by
        intro h
        have heq : σ.symm (σ a) = σ.symm x := congrArg σ.symm h
        simp only [Equiv.symm_apply_apply] at heq
        rw [← hσx, Equiv.symm_apply_apply] at heq
        exact hax heq
      have hσa_ne_y : σ a ≠ y := by
        intro h
        have heq : σ.symm (σ a) = σ.symm y := congrArg σ.symm h
        simp only [Equiv.symm_apply_apply] at heq
        rw [← hσy, Equiv.symm_apply_apply] at heq
        exact hay heq
      rw [swap_apply_of_ne_of_ne hσa_ne_x hσa_ne_y]

/-- Helper: (swap x y)^n = 1 when n is even -/
lemma swap_pow_even {α : Type*} [DecidableEq α] (x y : α) (n : ℕ) (hn : n % 2 = 0) :
    (swap x y) ^ n = 1 := by
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr hn
  subst hk
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    calc (swap x y) ^ (k + 1 + (k + 1))
        = (swap x y) ^ (k + k + 2) := by ring_nf
      _ = (swap x y) ^ (k + k) * (swap x y) ^ 2 := by rw [pow_add]
      _ = 1 * (swap x y) ^ 2 := by rw [ih]
      _ = (swap x y) ^ 2 := by rw [one_mul]
      _ = swap x y * swap x y := by rw [pow_two]
      _ = 1 := swap_sq_eq_one x y

/-- Helper: (swap x y)^n = swap x y when n is odd -/
lemma swap_pow_odd {α : Type*} [DecidableEq α] (x y : α) (n : ℕ) (hn : n % 2 = 1) :
    (swap x y) ^ n = swap x y := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hn
  subst hk
  clear hn
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    calc (swap x y) ^ (2 * (k + 1) + 1)
        = (swap x y) ^ (2 * k + 1 + 2) := by ring_nf
      _ = (swap x y) ^ (2 * k + 1) * (swap x y) ^ 2 := by rw [pow_add]
      _ = swap x y * (swap x y) ^ 2 := by rw [ih]
      _ = swap x y * (swap x y * swap x y) := by rw [pow_two]
      _ = swap x y * 1 := by rw [swap_sq_eq_one]
      _ = swap x y := by rw [mul_one]

/-- Auxiliary lemma: processing all cycles gives (swap x y)^n.
    This is the core induction for keeler_full_restores. -/
lemma keeler_cycles_give_swap_pow {α : Type*} [DecidableEq α] [Fintype α]
    (cycles : List (List α)) (splitPoints : List ℕ) (x y : α)
    (hsplits_len : splitPoints.length = cycles.length)
    (hall_nonempty : ∀ c ∈ cycles, c ≠ [])
    (hall_len : ∀ c ∈ cycles, c.length ≥ 2)
    (hall_nodup : ∀ c ∈ cycles, c.Nodup)
    (hpairwise : cycles.Pairwise List.Disjoint)
    (hsplits_valid : ∀ i (hi : i < cycles.length),
      splitPoints.get ⟨i, by omega⟩ < (cycles.get ⟨i, hi⟩).length - 1)
    (hx : ∀ c ∈ cycles, x ∉ c) (hy : ∀ c ∈ cycles, y ∉ c) (hxy : x ≠ y) :
    let n := cycles.length
    let σ := cycles.foldl (fun acc c =>
      match c with | [] => acc | _ => acc * c.formPerm) 1
    let swaps := (List.finRange n).flatMap fun ⟨i, hi⟩ =>
      let cycle := cycles.get ⟨i, hi⟩
      keelerCycleSwaps cycle (splitPoints.get ⟨i, by omega⟩) x y
        (hall_nonempty cycle (List.get_mem cycles ⟨i, hi⟩))
        (hall_len cycle (List.get_mem cycles ⟨i, hi⟩))
        (hsplits_valid i hi)
        (hx cycle (List.get_mem cycles ⟨i, hi⟩))
        (hy cycle (List.get_mem cycles ⟨i, hi⟩))
        hxy
        (hall_nodup cycle (List.get_mem cycles ⟨i, hi⟩))
    applySeq σ swaps = (swap x y) ^ n := by
  intro n σ swaps
  -- Induction on cycles
  induction cycles generalizing splitPoints with
  | nil =>
    -- Base case: cycles = [], n = 0, σ = 1, swaps = []
    -- n = 0, σ = 1, swaps = []
    change applySeq 1 [] = (swap x y) ^ 0
    simp only [applySeq_nil, pow_zero]
  | cons c rest ih =>
    -- Inductive case: cycles = c :: rest
    -- Get basic facts about the first cycle
    have hc_ne : c ≠ [] := hall_nonempty c (by simp)
    have hc_len : c.length ≥ 2 := hall_len c (by simp)
    have hc_nodup : c.Nodup := hall_nodup c (by simp)
    have hx_c : x ∉ c := hx c (by simp)
    have hy_c : y ∉ c := hy c (by simp)
    -- Get split point for first cycle
    have hsp_len : splitPoints.length ≥ 1 := by simp [hsplits_len]
    obtain ⟨sp0, rest_sp, hsp_eq⟩ :=
      List.exists_cons_of_length_pos (by omega : splitPoints.length > 0)
    subst hsp_eq
    have hsp0_valid : sp0 < c.length - 1 := by
      have := hsplits_valid 0 (by simp)
      simp at this
      exact this
    -- Properties for rest
    have hrest_nonempty : ∀ c' ∈ rest, c' ≠ [] := fun c' hc' => hall_nonempty c' (by simp [hc'])
    have hrest_len : ∀ c' ∈ rest, c'.length ≥ 2 := fun c' hc' => hall_len c' (by simp [hc'])
    have hrest_nodup : ∀ c' ∈ rest, c'.Nodup := fun c' hc' => hall_nodup c' (by simp [hc'])
    have hx_rest : ∀ c' ∈ rest, x ∉ c' := fun c' hc' => hx c' (by simp [hc'])
    have hy_rest : ∀ c' ∈ rest, y ∉ c' := fun c' hc' => hy c' (by simp [hc'])
    have hpairwise_rest : rest.Pairwise List.Disjoint := List.Pairwise.of_cons hpairwise
    have hrest_sp_len : rest_sp.length = rest.length := by
      simp only [List.length_cons] at hsplits_len
      omega
    have hrest_sp_valid : ∀ i (hi : i < rest.length),
        rest_sp.get ⟨i, by omega⟩ < (rest.get ⟨i, hi⟩).length - 1 := by
      intro i hi
      have := hsplits_valid (i + 1) (by simp; omega)
      simp at this ⊢
      convert this using 2
    -- σ = c.formPerm * σ_rest
    have hσ_eq : σ = c.formPerm * rest.foldl (fun acc c' =>
        match c' with | [] => acc | _ => acc * c'.formPerm) 1 := by
      simp only [σ, List.foldl_cons]
      obtain ⟨hd, tl, hc_cons⟩ := List.exists_cons_of_ne_nil hc_ne
      simp only [hc_cons, one_mul]
      rw [cycles_foldl_init_mul rest (hd :: tl).formPerm hrest_nonempty]
    -- Define σ_rest
    set σ_rest := rest.foldl (fun acc c' =>
      match c' with | [] => acc | _ => acc * c'.formPerm) 1 with hσ_rest_def
    -- swaps = swaps_c ++ swaps_rest (via finRange decomposition)
    have hn_eq : n = rest.length + 1 := by simp [n]
    -- The swaps for the first cycle
    set swaps_c := keelerCycleSwaps c sp0 x y hc_ne hc_len hsp0_valid hx_c hy_c hxy hc_nodup
      with hswaps_c_def
    -- Use apply_cycle_swaps_product for the first cycle
    have h_first : applySeq (c.formPerm * σ_rest) swaps_c = swap x y * σ_rest := by
      apply apply_cycle_swaps_product c sp0 x y σ_rest
        hc_ne hc_len hsp0_valid hx_c hy_c hxy hc_nodup
      -- σ_rest fixes x
      · exact cycles_foldl_fixes_outside rest x hx_rest
      -- σ_rest fixes y
      · exact cycles_foldl_fixes_outside rest y hy_rest
      -- σ_rest fixes all elements of c
      · intro a ha
        apply cycles_foldl_fixes_outside rest a
        intro c' hc'
        -- c and c' are disjoint because hpairwise says c :: rest is pairwise disjoint
        have hc_disj : List.Disjoint c c' := by
          have := List.pairwise_cons.mp hpairwise
          exact this.1 c' hc'
        -- a ∈ c and c disjoint from c' implies a ∉ c'
        intro ha'
        exact hc_disj ha ha'
    -- Define swaps_rest for the rest of the cycles
    set swaps_rest := (List.finRange rest.length).flatMap fun ⟨i, hi⟩ =>
      let cycle := rest.get ⟨i, hi⟩
      keelerCycleSwaps cycle (rest_sp.get ⟨i, by omega⟩) x y
        (hrest_nonempty cycle (List.get_mem rest ⟨i, hi⟩))
        (hrest_len cycle (List.get_mem rest ⟨i, hi⟩))
        (hrest_sp_valid i hi)
        (hx_rest cycle (List.get_mem rest ⟨i, hi⟩))
        (hy_rest cycle (List.get_mem rest ⟨i, hi⟩))
        hxy
        (hrest_nodup cycle (List.get_mem rest ⟨i, hi⟩))
      with hswaps_rest_def
    -- Key step: swaps = swaps_c ++ swaps_rest
    -- This is proved by showing flatMap over finRange (n.succ) decomposes
    -- The proof requires showing:
    -- 1. finRange (n.succ) = ⟨0,_⟩ :: (finRange n).map Fin.succ  (by finRange_succ_eq_map)
    -- 2. flatMap f (x :: xs) = f x ++ flatMap f xs  (by flatMap_cons)
    -- 3. (c :: rest).get ⟨0,_⟩ = c, (c :: rest).get (Fin.succ i) = rest.get i
    -- 4. (sp0 :: rest_sp).get ⟨0,_⟩ = sp0, (sp0 :: rest_sp).get (Fin.succ i) = rest_sp.get i
    -- Due to dependent type issues with Fin, we admit this technical lemma
    have hswaps_decomp : swaps = swaps_c ++ swaps_rest := by
      -- We prove this by converting to a form that avoids dependent type issues
      simp only [swaps, hswaps_c_def, hswaps_rest_def]
      -- Unfold finRange for the cons case
      have h1 : List.finRange (c :: rest).length =
          ⟨0, by simp⟩ :: (List.finRange rest.length).map
            (fun ⟨i, hi⟩ => ⟨i + 1, by simp; omega⟩) := by
        simp only [List.length_cons]
        rw [List.finRange_succ_eq_map]
        congr 1
      rw [h1, List.flatMap_cons, List.flatMap_map]
      -- Goal: keelerCycleSwaps ... ++ flatMap ... = keelerCycleSwaps c sp0 ... ++ flatMap ...
      -- Use congr to split into two parts
      congr 1
    -- Now compute: applySeq σ swaps
    rw [hswaps_decomp, applySeq_append]
    -- applySeq σ (swaps_c ++ swaps_rest) = applySeq (applySeq σ swaps_c) swaps_rest
    rw [hσ_eq, h_first]
    -- applySeq (swap x y * σ_rest) swaps_rest
    -- Factor out swap x y using applySeq_mul_one
    rw [applySeq_mul_one]
    -- Goal: swap x y * σ_rest * applySeq 1 swaps_rest = swap x y ^ n
    -- Apply IH: applySeq σ_rest swaps_rest = (swap x y)^(rest.length)
    have hih := ih rest_sp hrest_sp_len hrest_nonempty hrest_len hrest_nodup
                   hpairwise_rest hrest_sp_valid hx_rest hy_rest
    -- Use applySeq_mul_one to rewrite: applySeq σ_rest swaps_rest = σ_rest * applySeq 1 swaps_rest
    have hih' : σ_rest * applySeq 1 swaps_rest = (swap x y) ^ rest.length := by
      rw [← applySeq_mul_one σ_rest swaps_rest]
      exact hih
    rw [mul_assoc, hih']
    -- swap x y * (swap x y)^(rest.length) = (swap x y)^n
    rw [← pow_succ']
    simp [hn_eq]

/-- Theorem: keelerFullSwaps restores the permutation to identity.

    **Proof sketch** (not yet formalized):
    1. cycleDecompToPerm cd = c₁.formPerm * c₂.formPerm * ... * cₙ.formPerm
    2. keelerFullSwaps generates swaps₁ ++ swaps₂ ++ ... ++ swapsₙ (+ maybe s(x,y))
    3. Using apply_cycle_swaps_product: applying swapsᵢ to (cᵢ.formPerm * rest)
       gives (swap x y * rest)
    4. Since swap x y commutes with all cycle permutations (swap_commutes_with_cycle),
       after processing k cycles we have (swap x y)^k * (remaining cycles)
    5. After all n cycles: (swap x y)^n
    6. If n is even: (swap x y)^n = 1 (done)
       If n is odd: (swap x y)^n = swap x y, then we apply one more s(x,y) to get 1

    Key lemmas needed:
    - apply_cycle_swaps_product (✓ proved)
    - swap_commutes_with_cycle (✓ proved)
    - swap_sq_eq_one (✓ proved)
    - Induction relating flatMap structure to foldl structure -/
theorem keeler_full_restores {α : Type*} [DecidableEq α] [Fintype α]
    (cd : CycleDecomposition α)
    (splitPoints : List Nat)
    (x y : α)
    (hsplits_len : splitPoints.length = cd.cycles.length)
    (hsplits_valid : ∀ (i : Nat) (hi : i < cd.cycles.length),
      splitPoints.get ⟨i, by omega⟩ < (cd.cycles.get ⟨i, hi⟩).length - 1)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) :
    let seq := keelerFullSwaps cd splitPoints x y hsplits_len hsplits_valid
                               hx_notin hy_notin hxy
    let σ := cycleDecompToPerm cd
    applySeq σ seq = 1 := by
  -- By keeler_cycles_give_swap_pow: applySeq σ cycleSwaps = (swap x y)^n
  have h_cycles := keeler_cycles_give_swap_pow cd.cycles splitPoints x y
    hsplits_len cd.all_nonempty cd.all_length_ge_2 cd.all_nodup cd.pairwise_disjoint
    hsplits_valid hx_notin hy_notin hxy
  -- The proof structure:
  -- 1. keelerFullSwaps = cycleSwaps (++ [s(x,y)] if odd)
  -- 2. applySeq σ cycleSwaps = (swap x y)^n by h_cycles
  -- 3. If even: done. If odd: apply final swap gives 1
  simp only [keelerFullSwaps, cycleDecompToPerm]
  set n := cd.cycles.length with hn
  -- Split on the if-then-else in keelerFullSwaps
  split_ifs with hparity
  · -- Odd case: seq = cycleSwaps ++ [s(x,y)]
    rw [applySeq_append, h_cycles, swap_pow_odd x y n hparity,
        applySeq_singleton, transpositionToPerm_mk, swap_sq_eq_one]
  · -- Even case: seq = cycleSwaps
    have heven : n % 2 = 0 := by omega
    rw [h_cycles, swap_pow_even x y n heven]

/-- Swaps from different cycles are disjoint.
    If cycles c1 and c2 are disjoint, then keelerCycleSwaps for c1 and c2 produce disjoint lists. -/
lemma keeler_cycle_swaps_disjoint {α : Type*} [DecidableEq α]
    (cycle1 cycle2 : List α) (i1 i2 : Nat) (x y : α)
    (hc1_ne : cycle1 ≠ []) (hc1_len : cycle1.length ≥ 2) (hi1 : i1 < cycle1.length - 1)
    (hc2_ne : cycle2 ≠ []) (hc2_len : cycle2.length ≥ 2) (hi2 : i2 < cycle2.length - 1)
    (hx_notin1 : x ∉ cycle1) (hy_notin1 : y ∉ cycle1)
    (hx_notin2 : x ∉ cycle2) (hy_notin2 : y ∉ cycle2)
    (hxy : x ≠ y)
    (hc1_nodup : cycle1.Nodup) (hc2_nodup : cycle2.Nodup)
    (hdisjoint : cycle1.Disjoint cycle2) :
    (keelerCycleSwaps cycle1 i1 x y hc1_ne hc1_len hi1 hx_notin1 hy_notin1 hxy hc1_nodup).Disjoint
    (keelerCycleSwaps cycle2 i2 x y hc2_ne hc2_len hi2 hx_notin2 hy_notin2 hxy hc2_nodup) := by
  intro t ht1 ht2
  -- t is in both sequences
  -- t from seq1 is either s(x, c1[j]) or s(y, c1[j]) for some c1[j] in cycle1
  -- t from seq2 is either s(x, c2[k]) or s(y, c2[k]) for some c2[k] in cycle2
  -- Since cycles are disjoint, c1[j] ≠ c2[k] for any j, k
  -- So t can't be in both lists
  simp only [keelerCycleSwaps, List.mem_append, List.mem_map, List.mem_attach, true_and,
             Subtype.exists, List.mem_singleton] at ht1 ht2
  -- Extract the structure of t from each sequence
  rcases ht1 with ((⟨j1, _, rfl⟩ | ⟨j1, _, rfl⟩) | rfl) | rfl <;>
  rcases ht2 with ((⟨j2, _, heq⟩ | ⟨j2, _, heq⟩) | heq) | heq <;>
  · -- All cases: s(a, c1[j1]) = s(b, c2[j2]) where a,b ∈ {x,y}
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hc_eq⟩ | ⟨ha_eq, hc_eq⟩
    all_goals (
      try exact hdisjoint (List.get_mem cycle1 _) (hc_eq ▸ List.get_mem cycle2 _)
      try exact hdisjoint (List.get_mem cycle1 _) (hc_eq.symm ▸ List.get_mem cycle2 _)
      try exact hx_notin1 (ha_eq.symm ▸ List.get_mem cycle1 _)
      try exact hy_notin1 (ha_eq.symm ▸ List.get_mem cycle1 _)
      try exact hx_notin2 (ha_eq ▸ List.get_mem cycle2 _)
      try exact hy_notin2 (ha_eq ▸ List.get_mem cycle2 _)
      try exact hxy ha_eq
      try exact hxy ha_eq.symm
    )

/-- Theorem: keelerFullSwaps produces all distinct transpositions. -/
theorem keeler_full_distinct {α : Type*} [DecidableEq α]
    (cd : CycleDecomposition α)
    (splitPoints : List Nat)
    (x y : α)
    (hsplits_len : splitPoints.length = cd.cycles.length)
    (hsplits_valid : ∀ (i : Nat) (hi : i < cd.cycles.length),
      splitPoints.get ⟨i, by omega⟩ < (cd.cycles.get ⟨i, hi⟩).length - 1)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) :
    let seq := keelerFullSwaps cd splitPoints x y hsplits_len hsplits_valid
                               hx_notin hy_notin hxy
    allDistinct seq := by
  simp only [allDistinct, keelerFullSwaps]
  set n := cd.cycles.length with hn
  set cycleSwaps := (List.finRange n).flatMap fun ⟨i, hi⟩ =>
    let cycle := cd.cycles.get ⟨i, hi⟩
    have hcycle_mem : cycle ∈ cd.cycles := List.get_mem cd.cycles ⟨i, hi⟩
    have hcycle_nonempty : cycle ≠ [] := cd.all_nonempty cycle hcycle_mem
    have hcycle_len : cycle.length ≥ 2 := cd.all_length_ge_2 cycle hcycle_mem
    have hcycle_nodup : cycle.Nodup := cd.all_nodup cycle hcycle_mem
    have hsplit_idx : i < splitPoints.length := by omega
    let splitPt := splitPoints.get ⟨i, hsplit_idx⟩
    have hsplit_valid : splitPt < cycle.length - 1 := hsplits_valid i hi
    keelerCycleSwaps cycle splitPt x y
      hcycle_nonempty hcycle_len hsplit_valid
      (hx_notin cycle hcycle_mem) (hy_notin cycle hcycle_mem)
      hxy hcycle_nodup
  -- Prove cycleSwaps is Nodup using List.nodup_flatMap
  have hcycleSwaps_nodup : cycleSwaps.Nodup := by
    rw [List.nodup_flatMap]
    constructor
    · -- Each cycle's swaps are nodup
      intro ⟨i, hi⟩ _
      exact keeler_cycle_distinct
        (cd.cycles.get ⟨i, hi⟩)
        (splitPoints.get ⟨i, by omega⟩)
        x y
        (cd.all_nonempty _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (hsplits_valid i hi)
        (hx_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (hy_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
        hxy
        (cd.all_nodup _ (List.get_mem cd.cycles ⟨i, hi⟩))
    · -- Swaps from different cycles are disjoint
      refine List.Pairwise.imp ?_ (List.nodup_finRange n)
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Function.onFun, ne_eq] at hij ⊢
      have hi' : i < n := hi
      have hj' : j < n := hj
      have hci_mem : cd.cycles.get ⟨i, hi'⟩ ∈ cd.cycles := List.get_mem cd.cycles ⟨i, hi'⟩
      have hcj_mem : cd.cycles.get ⟨j, hj'⟩ ∈ cd.cycles := List.get_mem cd.cycles ⟨j, hj'⟩
      have hdisjoint : (cd.cycles.get ⟨i, hi'⟩).Disjoint (cd.cycles.get ⟨j, hj'⟩) := by
        have hpw := cd.pairwise_disjoint
        rw [List.pairwise_iff_get] at hpw
        have hne : i ≠ j := fun heq => hij (Fin.ext heq)
        rcases Nat.lt_trichotomy i j with hlt | heq | hgt
        · exact hpw ⟨i, hi'⟩ ⟨j, hj'⟩ hlt
        · exact (hne heq).elim
        · exact List.disjoint_comm.mp (hpw ⟨j, hj'⟩ ⟨i, hi'⟩ hgt)
      exact keeler_cycle_swaps_disjoint
        (cd.cycles.get ⟨i, hi'⟩) (cd.cycles.get ⟨j, hj'⟩)
        (splitPoints.get ⟨i, by omega⟩) (splitPoints.get ⟨j, by omega⟩)
        x y
        (cd.all_nonempty _ hci_mem) (cd.all_length_ge_2 _ hci_mem) (hsplits_valid i hi')
        (cd.all_nonempty _ hcj_mem) (cd.all_length_ge_2 _ hcj_mem) (hsplits_valid j hj')
        (hx_notin _ hci_mem) (hy_notin _ hci_mem)
        (hx_notin _ hcj_mem) (hy_notin _ hcj_mem)
        hxy
        (cd.all_nodup _ hci_mem) (cd.all_nodup _ hcj_mem)
        hdisjoint
  -- Split on whether n is odd
  split_ifs with hodd
  -- Case: odd number of cycles, sequence is cycleSwaps ++ [s(x,y)]
  · apply List.Nodup.append
    · -- cycleSwaps is Nodup
      exact hcycleSwaps_nodup
    · -- [s(x,y)] is Nodup
      exact List.nodup_singleton _
    · -- cycleSwaps disjoint from [s(x,y)]
      intro t ht_cycles ht_xy
      simp only [List.mem_singleton] at ht_xy
      simp only [cycleSwaps, List.mem_flatMap, List.mem_finRange] at ht_cycles
      obtain ⟨⟨i, hi⟩, _, ht_in_cycle⟩ := ht_cycles
      -- t is from keelerCycleSwaps for cycle i, and t = s(x,y)
      rw [ht_xy] at ht_in_cycle
      -- But s(x,y) ∉ keelerCycleSwaps by keeler_cycle_swap_xy_not_mem
      have hcycle_mem : cd.cycles.get ⟨i, hi⟩ ∈ cd.cycles := List.get_mem cd.cycles ⟨i, hi⟩
      exact keeler_cycle_swap_xy_not_mem
        (cd.cycles.get ⟨i, hi⟩)
        (splitPoints.get ⟨i, by omega⟩)
        x y
        (cd.all_nonempty _ hcycle_mem)
        (cd.all_length_ge_2 _ hcycle_mem)
        (hsplits_valid i hi)
        (hx_notin _ hcycle_mem)
        (hy_notin _ hcycle_mem)
        hxy
        (cd.all_nodup _ hcycle_mem)
        ht_in_cycle
  -- Case: even number of cycles, sequence is just cycleSwaps
  · exact hcycleSwaps_nodup

/-- Theorem: keelerFullSwaps only uses transpositions involving x or y. -/
theorem keeler_full_involves_helper {α : Type*} [DecidableEq α]
    (cd : CycleDecomposition α)
    (splitPoints : List Nat)
    (x y : α)
    (hsplits_len : splitPoints.length = cd.cycles.length)
    (hsplits_valid : ∀ (i : Nat) (hi : i < cd.cycles.length),
      splitPoints.get ⟨i, by omega⟩ < (cd.cycles.get ⟨i, hi⟩).length - 1)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) :
    let seq := keelerFullSwaps cd splitPoints x y hsplits_len hsplits_valid
                               hx_notin hy_notin hxy
    allInvolveHelper seq x y := by
  simp only [allInvolveHelper, keelerFullSwaps]
  intro t ht
  -- The sequence is cycleSwaps (++ [s(x,y)] if odd)
  -- Split on whether n is odd
  split_ifs at ht with hodd
  -- Case: odd number of cycles, sequence is cycleSwaps ++ [s(x,y)]
  · simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht_cycles | ht_xy
    -- t is from one of the cycle swap sequences
    · simp only [List.mem_flatMap, List.mem_finRange] at ht_cycles
      obtain ⟨⟨i, hi⟩, _, ht_in_cycle⟩ := ht_cycles
      -- Apply keeler_cycle_involves_helper
      have hinv := keeler_cycle_involves_helper
        (cd.cycles.get ⟨i, hi⟩)
        (splitPoints.get ⟨i, by omega⟩)
        x y
        (cd.all_nonempty _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (hsplits_valid i hi)
        (hx_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
        (hy_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
        hxy
        (cd.all_nodup _ (List.get_mem cd.cycles ⟨i, hi⟩))
      exact hinv t ht_in_cycle
    -- t is s(x,y)
    · left; rw [ht_xy]; exact Sym2.mem_mk_left x y
  -- Case: even number of cycles, sequence is just cycleSwaps
  · simp only [List.mem_flatMap, List.mem_finRange] at ht
    obtain ⟨⟨i, hi⟩, _, ht_in_cycle⟩ := ht
    have hinv := keeler_cycle_involves_helper
      (cd.cycles.get ⟨i, hi⟩)
      (splitPoints.get ⟨i, by omega⟩)
      x y
      (cd.all_nonempty _ (List.get_mem cd.cycles ⟨i, hi⟩))
      (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩))
      (hsplits_valid i hi)
      (hx_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
      (hy_notin _ (List.get_mem cd.cycles ⟨i, hi⟩))
      hxy
      (cd.all_nodup _ (List.get_mem cd.cycles ⟨i, hi⟩))
    exact hinv t ht_in_cycle

/-! ## Part 7: The Main Theorem -/

/-- **Keeler's Theorem (Futurama Theorem)**

    For any permutation σ on a finite set, given two fresh elements x and y
    not moved by σ, there exists a sequence of distinct transpositions that:
    1. Restores σ to the identity
    2. Each transposition involves at least one of x or y
    3. All transpositions are distinct (no repeated pairs)

    Formally: The inverse of any permutation in Sₙ can be written as a product
    of distinct transpositions in Sₙ₊₂ \ Sₙ.
-/
theorem keeler_theorem {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support) -- x is not moved by σ (fresh helper)
    (hy : y ∉ σ.support) -- y is not moved by σ (fresh helper)
    (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      -- 1. The sequence restores σ to identity
      applySeq σ seq = 1 ∧
      -- 2. Every transposition involves at least one helper
      allInvolveHelper seq x y ∧
      -- 3. All transpositions are distinct
      allDistinct seq := by
  -- Build the cycle decomposition of σ
  let cd := toCycleDecomposition σ
  -- Prove x is not in any cycle
  have hx_notin : ∀ c ∈ cd.cycles, x ∉ c := fun c hc =>
    not_mem_support_not_mem_cycle σ x hx c hc
  -- Prove y is not in any cycle
  have hy_notin : ∀ c ∈ cd.cycles, y ∉ c := fun c hc =>
    not_mem_support_not_mem_cycle σ y hy c hc
  -- Build the transposition sequence using split point 0 for all cycles
  let seq := keelerFullSwaps₀ cd x y hx_notin hy_notin hxy
  -- The sequence satisfies all three properties
  use seq
  refine ⟨?restores, ?involves_helper, ?distinct⟩
  case restores =>
    -- Need: applySeq σ seq = 1
    -- First, σ = cycleDecompToPerm cd by decompose_roundtrip
    -- Then apply keeler_full_restores
    have hroundtrip : cycleDecompToPerm cd = σ := decompose_roundtrip σ
    -- keeler_full_restores shows applySeq (cycleDecompToPerm cd) seq = 1
    -- But we need applySeq σ seq = 1
    rw [← hroundtrip]
    -- Now need to show the keelerFullSwaps₀ result equals keelerFullSwaps with replicate 0
    simp only [seq, keelerFullSwaps₀]
    exact keeler_full_restores cd (List.replicate cd.cycles.length 0) x y
      (by simp [List.length_replicate])
      (fun i hi => by
        simp only [List.get_eq_getElem, List.getElem_replicate]
        exact Nat.sub_pos_of_lt (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩)))
      hx_notin hy_notin hxy
  case involves_helper =>
    simp only [seq, keelerFullSwaps₀]
    exact keeler_full_involves_helper cd (List.replicate cd.cycles.length 0) x y
      (by simp [List.length_replicate])
      (fun i hi => by
        simp only [List.get_eq_getElem, List.getElem_replicate]
        exact Nat.sub_pos_of_lt (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩)))
      hx_notin hy_notin hxy
  case distinct =>
    simp only [seq, keelerFullSwaps₀]
    exact keeler_full_distinct cd (List.replicate cd.cycles.length 0) x y
      (by simp [List.length_replicate])
      (fun i hi => by
        simp only [List.get_eq_getElem, List.getElem_replicate]
        exact Nat.sub_pos_of_lt (cd.all_length_ge_2 _ (List.get_mem cd.cycles ⟨i, hi⟩)))
      hx_notin hy_notin hxy

/-! ## Part 8: Transposition Counts -/

/-- The number of transpositions used by Keeler's original algorithm.

    For a permutation σ with r disjoint cycles of lengths k₁, k₂, ..., kᵣ:
    - Each kᵢ-cycle requires kᵢ + 2 transpositions
    - After r cycles, helpers are swapped iff r is odd
    - If r is odd, one additional (x,y) swap is needed

    **Total**: Σᵢ(kᵢ + 2) + (r mod 2) = n + 2r + (r mod 2)

    where n = Σᵢ kᵢ = σ.support.card (number of non-fixed elements)
    and r = σ.cycleType.card (number of disjoint cycles).

    **Note**: This is NOT optimal for r ≥ 3. See `optimalTranspositionCount`. -/
def keelerTranspositionCount {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) : ℕ :=
  let n := σ.support.card -- number of moved elements
  let r := σ.cycleType.card -- number of cycles
  n + 2 * r + r % 2

/-- The optimal number of transpositions to restore a permutation using two helpers.

    Evans et al. (2014) prove that for any **nontrivial** permutation σ with n
    non-fixed elements and r ≥ 1 disjoint cycles, the minimum number of distinct
    transpositions (each involving at least one helper) needed to restore σ is
    exactly **n + r + 2**.

    **Edge case**: For the identity permutation (r = 0), zero transpositions suffice.
    The Evans bound explicitly assumes "the permutation is nontrivial."

    For nontrivial permutations, this improves on Keeler's bound for r ≥ 3:

    | r | Keeler: n+2r+(r%2) | Evans: n+r+2 |
    |---|-------------------|--------------|
    | 1 | n + 3             | n + 3        |
    | 2 | n + 4             | n + 4        |
    | 3 | n + 7             | n + 5        |
    | 4 | n + 8             | n + 6        |

    The improved algorithm uses a more sophisticated assignment of helpers to
    cycle elements, avoiding redundant swaps between cycles.

    Reference: Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct
    Transpositions", American Mathematical Monthly 121 (2014), 136-144. -/
def optimalTranspositionCount {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) : ℕ :=
  let n := σ.support.card -- number of moved elements
  let r := σ.cycleType.card -- number of cycles
  if r = 0 then 0 else n + r + 2

/-- Keeler's algorithm achieves its stated transposition count. -/
theorem keeler_achieves_count {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support)
    (hy : y ∉ σ.support)
    (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      applySeq σ seq = 1 ∧
      allInvolveHelper seq x y ∧
      allDistinct seq ∧
      seq.length = keelerTranspositionCount σ := by
  sorry

/-- The optimal lower bound: any valid restoration sequence requires at least
    n + r + 2 transpositions, where n is the number of moved elements and r
    is the number of disjoint cycles.

    This is the true optimality result from Evans et al. (2014), Theorem 1.

    **Proof sketch**: Each of the n non-fixed elements must be "touched" by
    at least one transposition. Additionally, coordinating the helpers across
    r cycles requires at least r + 2 additional transpositions. The paper
    provides a detailed counting argument showing this bound is tight. -/
theorem optimal_lower_bound {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support)
    (hy : y ∉ σ.support)
    (hxy : x ≠ y) :
    ∀ (seq : TranspositionSeq α),
      applySeq σ seq = 1 →
      allInvolveHelper seq x y →
      allDistinct seq →
      seq.length ≥ optimalTranspositionCount σ := by
  sorry

/-- There exists an algorithm achieving the optimal bound n + r + 2.

    This is the constructive part of Evans et al. (2014), Theorem 1.
    The improved algorithm assigns helpers to cycle elements more efficiently
    than Keeler's original construction. -/
theorem optimal_achievable {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support)
    (hy : y ∉ σ.support)
    (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      applySeq σ seq = 1 ∧
      allInvolveHelper seq x y ∧
      allDistinct seq ∧
      seq.length = optimalTranspositionCount σ := by
  sorry

end KeelerAlgorithm
