# Futurama Theorem Formalization: Pre-Proof Plan

**Date**: 2025-01-25
**Status**: Definitions complete, ready for proofs

## Overview

This document outlines the plan for completing the formal proofs of the Futurama Theorem (Keeler's Theorem) in Lean 4 with Mathlib.

## Current State

### Completed
- Core algorithm `keelerCycleSwaps` - generates transposition sequences for single cycles
- Full algorithm `keelerFullSwaps` - handles arbitrary permutations via cycle decomposition
- `CycleDecomposition` structure with invariants
- `decomposePerm` and `toCycleDecomposition` - construct cycles from permutations
- `applySeq` - applies transposition sequences to permutations
- Property-based tests via Plausible (all passing)
- Literate example `FuturamaTest.lean` demonstrating the algorithm

### Pending Proofs (14 theorems with `sorry`)
1. `keeler_cycle_inverts` - single cycle correctness
2. `keeler_cycle_distinct` - all transpositions distinct within a cycle
3. `keeler_cycle_involves_helper` - every swap uses x or y
4. `keeler_cycle_length` - exactly k+2 transpositions for k-cycle
5. `keeler_cycle_no_xy_swap` - {x,y} never appears in sequence
6. `decomposePerm_valid` - cycle decomposition satisfies invariants
7. `decompose_roundtrip` - decompose then recompose = identity
8. `keeler_full_restores` - full algorithm restores to identity
9. `keeler_full_distinct` - all transpositions distinct across cycles
10. `keeler_full_involves_helper` - every swap uses x or y
11. `keeler_theorem` - main existence theorem
12. `keeler_achieves_count` - achieves stated transposition count
13. `optimal_lower_bound` - n+r+2 is minimum (Evans et al.)
14. `optimal_achievable` - optimal bound is achievable

## Pre-Proof Tasks

### 1. Add Auxiliary Lemmas

Add to `KeelerAlgorithm.lean` after the `applySeq` definition:

```lean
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
  | cons t s₁ ih => simp [applySeq, ih]

lemma applySeq_singleton {α : Type*} [DecidableEq α] (σ : Perm α) (t : Transposition α) :
    applySeq σ [t] = σ * transpositionToPerm t := rfl

/-! ### Auxiliary Lemmas for transpositionToPerm -/

lemma transpositionToPerm_mk {α : Type*} [DecidableEq α] (a b : α) :
    transpositionToPerm s(a, b) = swap a b := rfl
```

### 2. Add Convenience Function

Add a simpler version that always uses split point 0:

```lean
/-- Keeler algorithm using split point 0 for all cycles (simplest valid choice) -/
def keelerFullSwaps₀ {α : Type*} [DecidableEq α]
    (cd : CycleDecomposition α) (x y : α)
    (hx_notin : ∀ c ∈ cd.cycles, x ∉ c)
    (hy_notin : ∀ c ∈ cd.cycles, y ∉ c)
    (hxy : x ≠ y) : TranspositionSeq α :=
  keelerFullSwaps cd (List.replicate cd.cycles.length 0) x y
    (by simp)
    (fun i hi => by simp; exact Nat.sub_pos_of_lt (cd.all_length_ge_2 _ (List.get_mem ..)))
    hx_notin hy_notin hxy
```

### 3. Add Support-Cycle Connection Lemma

```lean
/-- Elements not in support are not in any cycle -/
lemma not_mem_support_not_mem_cycle {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x : α) (hx : x ∉ σ.support)
    (c : List α) (hc : c ∈ (decomposePerm σ)) : x ∉ c := by
  sorry -- Prove this before keeler_theorem
```

### 4. Suppress Unused Variable Warnings

In `keelerCycleSwaps`, the hypotheses are used by the theorems, not the definition itself. Add locally:

```lean
set_option linter.unusedVariables false in
def keelerCycleSwaps ...
```

Or prefix with `_` (but this makes theorem statements uglier).

## Proof Dependency Order

```
                    ┌─────────────────────────┐
                    │   decomposePerm_valid   │ ← MUST prove first
                    └───────────┬─────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │   decompose_roundtrip   │
                    └───────────┬─────────────┘
                                │
    ┌───────────────────────────┼───────────────────────────┐
    │                           │                           │
┌───▼───────────────┐  ┌────────▼────────┐  ┌──────────────▼──────┐
│keeler_cycle_length│  │keeler_cycle_    │  │keeler_cycle_involves│
│    (easiest)      │  │   distinct      │  │      _helper        │
└───────┬───────────┘  └────────┬────────┘  └──────────┬──────────┘
        │                       │                      │
        │              ┌────────▼────────┐             │
        │              │keeler_cycle_    │             │
        │              │  no_xy_swap     │             │
        │              └────────┬────────┘             │
        │                       │                      │
        └───────────────────────┼──────────────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │  keeler_cycle_inverts   │ ← Core correctness
                    └───────────┬─────────────┘
                                │
    ┌───────────────────────────┼───────────────────────────┐
    │                           │                           │
┌───▼───────────────┐  ┌────────▼────────┐  ┌──────────────▼──────┐
│keeler_full_       │  │keeler_full_     │  │keeler_full_involves │
│   restores        │  │   distinct      │  │      _helper        │
└───────┬───────────┘  └────────┬────────┘  └──────────┬──────────┘
        │                       │                      │
        └───────────────────────┼──────────────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │    keeler_theorem       │ ← Main theorem
                    └───────────┬─────────────┘
                                │
            ┌───────────────────┼───────────────────┐
            │                   │                   │
    ┌───────▼───────┐  ┌────────▼────────┐  ┌──────▼──────┐
    │keeler_achieves│  │optimal_lower_   │  │  optimal_   │
    │    _count     │  │    bound        │  │ achievable  │
    └───────────────┘  └─────────────────┘  └─────────────┘
```

## Key Mathlib Lemmas Available

### For `swap`
- `Equiv.swap_apply_left : swap a b a = b`
- `Equiv.swap_apply_right : swap a b b = a`
- `Equiv.swap_apply_of_ne_of_ne : c ≠ a → c ≠ b → swap a b c = c`
- `Equiv.swap_comm : swap a b = swap b a`
- `Equiv.swap_self : swap a a = 1`

### For `formPerm`
- `List.formPerm_apply_of_notMem : x ∉ l → l.formPerm x = x`
- `List.formPerm_apply_getElem : l.formPerm l[i] = l[(i+1) % l.length]`
- `List.formPerm_pair : [x, y].formPerm = swap x y`
- `List.formPerm_nil : [].formPerm = 1`
- `List.support_formPerm_of_nodup : l.Nodup → l.formPerm.support = l.toFinset`

### For `Sym2`
- `Sym2.mem_iff : a ∈ s(b, c) ↔ a = b ∨ a = c`
- `Sym2.eq_iff : s(a, b) = s(c, d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c)`

## Recommended Proof Strategy

### For `keeler_cycle_inverts`

The key insight: track what happens to each element through all 4 phases.

1. **Setup**: Let σ = formPerm [c₀, c₁, ..., cₖ₋₁], so σ(cᵢ) = cᵢ₊₁ (mod k)
2. **Track cycle elements**: Show each cⱼ returns to itself after all swaps
3. **Track helpers**: Show x ↔ y after all swaps
4. **Track others**: Show elements outside cycle ∪ {x,y} are unchanged

Use `applySeq_append` to decompose into phases and analyze each phase's effect.

### For `keeler_cycle_distinct`

Show the 4 phases produce pairwise distinct transpositions:
- Phase 1: All (x, cⱼ) for j ≤ i — distinct since cycle is nodup
- Phase 2: All (y, cⱼ) for j > i — distinct since cycle is nodup
- Phase 3: (x, cᵢ₊₁) — not in Phase 1 since i+1 > i
- Phase 4: (y, c₀) — not in Phase 2 since 0 ≤ i < i+1
- Cross-phase: x ≠ y distinguishes Phase 1,3 from Phase 2,4

### For `decomposePerm_valid`

Use properties of `orbitList` and `Perm.support`:
- Orbits of elements in support have length ≥ 2
- Orbits are disjoint (element in one orbit can't be in another)
- Each orbit element is distinct (permutation is bijective)

## Testing the Proofs

The property-based tests in `KeelerAlgorithmTest.lean` provide confidence that:
- Single cycle algorithm works for various sizes and split points
- Multiple cycle algorithm works for 2 cycles (even) and 3 cycles (odd)
- All checked properties hold: length, distinctness, helper involvement, result = identity

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem)
- Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct Transpositions", American Mathematical Monthly 121 (2014), 136-144.
- Mathlib docs: https://leanprover-community.github.io/mathlib4_docs/

## Next Actions

1. [ ] Add auxiliary lemmas (applySeq_*, transpositionToPerm_mk)
2. [ ] Add keelerFullSwaps₀ convenience function
3. [ ] Add not_mem_support_not_mem_cycle lemma
4. [ ] Prove keeler_cycle_length (easiest)
5. [ ] Prove keeler_cycle_involves_helper
6. [ ] Prove keeler_cycle_no_xy_swap
7. [ ] Prove keeler_cycle_distinct
8. [ ] Prove keeler_cycle_inverts (core)
9. [ ] Prove decomposePerm_valid
10. [ ] Prove decompose_roundtrip
11. [ ] Prove keeler_full_* lemmas
12. [ ] Prove keeler_theorem
13. [ ] (Optional) Prove transposition count theorems
