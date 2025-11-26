# Futurama Theorem Formalization: Proof Plan

**Date**: 2025-01-25 (updated 2025-11-25)
**Status**: Single-cycle properties partially proven, continuing with remaining proofs

## Overview

This document outlines the plan for completing the formal proofs of the Futurama Theorem (Keeler's Theorem) in Lean 4 with Mathlib.

## Current State

### Completed ✅
- Core algorithm `keelerCycleSwaps` - generates transposition sequences for single cycles
- Full algorithm `keelerFullSwaps` - handles arbitrary permutations via cycle decomposition
- `CycleDecomposition` structure with invariants
- `decomposePerm` and `toCycleDecomposition` - construct cycles from permutations
- `applySeq` - applies transposition sequences to permutations
- Property-based tests via Plausible (all passing)
- Literate example `FuturamaTest.lean` demonstrating the algorithm
- Auxiliary lemmas: `applySeq_nil`, `applySeq_cons`, `applySeq_append`, `applySeq_singleton`, `transpositionToPerm_mk`
- Convenience function `keelerFullSwaps₀`
- **`keeler_cycle_length`** - exactly k+2 transpositions for k-cycle ✅
- **`keeler_cycle_involves_helper`** - every swap uses x or y ✅
- **`keeler_cycle_no_xy_swap`** - {x,y} never appears in sequence ✅
- **`keeler_cycle_distinct`** - all transpositions in single cycle are distinct ✅
- **`orbitList_subset_support`** - orbit elements stay in support ✅
- **`not_mem_support_not_mem_cycle`** - elements outside support aren't in any cycle ✅
- **`keeler_full_involves_helper`** - every swap uses x or y ✅

### Pending Proofs (with `sorry`)

#### Single-Cycle Properties
1. **`keeler_cycle_inverts`** - single cycle correctness (CORE)

#### Cycle Decomposition Properties
2. **`decomposePerm_valid`** - ✅ STRUCTURE COMPLETE (delegates to helper lemmas)
   - Helper: `orbitList_nodup` (sorry)
   - Helper: `start_mem_orbitList` (sorry)
   - Helper: `orbitList_eq_of_mem` (sorry)
   - Helper: `decomposePerm_foldl_invariant` (2 internal sorry's)
3. **`decompose_roundtrip`** - decompose then recompose = identity

#### Full Algorithm Properties
4. **`keeler_full_distinct`** - all transpositions distinct across cycles
5. **`keeler_full_restores`** - full algorithm restores to identity

#### Main Theorem
6. **`keeler_theorem`** - main existence theorem

#### Optional (Advanced)
7. `keeler_achieves_count` - achieves stated transposition count
8. `optimal_lower_bound` - n+r+2 is minimum (Evans et al.)
9. `optimal_achievable` - optimal bound is achievable

## Attack Order

### Phase 1: Quick Wins ✅ DONE
1. ~~**`keeler_full_involves_helper`**~~ ✅
2. ~~**`orbitList_subset_support`**~~ ✅
3. ~~**`not_mem_support_not_mem_cycle`**~~ ✅

### Phase 2: Decomposition Infrastructure
4. **`decomposePerm_valid`** - Prove 4 properties: non-empty, length≥2, nodup, pairwise disjoint

### Phase 3: Core Correctness (HARDEST)
5. **`keeler_cycle_inverts`** - Track elements through all 4 phases
6. **`decompose_roundtrip`** - Use cycle product properties

### Phase 4: Full Algorithm
7. **`keeler_full_distinct`** - Cross-cycle distinctness + within-cycle
8. **`keeler_full_restores`** - Compose cycle inversions

### Phase 5: Main Theorem
9. **`keeler_theorem`** - Combine all components

## Proof Dependency Graph

```
                    ┌─────────────────────────┐
                    │orbitList_subset_support ✅│
                    └───────────┬─────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │not_mem_support_not_mem_ │
                    │       cycle ✅          │
                    └───────────┬─────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │   decomposePerm_valid   │ ← NEXT
                    └───────────┬─────────────┘
                                │
                    ┌───────────▼─────────────┐
                    │   decompose_roundtrip   │
                    └───────────┬─────────────┘
                                │
    ┌───────────────────────────┼───────────────────────────┐
    │                           │                           │
┌───┴───────────────┐                          ┌───────────┴──────┐
│keeler_cycle_      │                          │keeler_cycle_     │
│   distinct  ✅    │                          │   inverts        │
└───────┬───────────┘                          └──────────┬───────┘
        │                                                 │
        └───────────────────────┬─────────────────────────┘
                                │
    ┌───────────────────────────┼───────────────────────────┐
    │                           │                           │
┌───▼───────────────┐  ┌────────▼────────┐  ┌──────────────▼──────┐
│keeler_full_       │  │keeler_full_     │  │keeler_full_involves │
│   restores        │  │   distinct      │  │      _helper  ✅    │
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

## Key Mathlib Lemmas

### For `swap`
- `Equiv.swap_apply_left : swap a b a = b`
- `Equiv.swap_apply_right : swap a b b = a`
- `Equiv.swap_apply_of_ne_of_ne : c ≠ a → c ≠ b → swap a b c = c`
- `Equiv.swap_comm : swap a b = swap b a`
- `Equiv.swap_self : swap a a = 1`
- `Equiv.swap_mul_self : swap a b * swap a b = 1`

### For `formPerm`
- `List.formPerm_apply_of_notMem : x ∉ l → l.formPerm x = x`
- `List.formPerm_apply_getElem : l.formPerm l[i] = l[(i+1) % l.length]`
- `List.formPerm_pair : [x, y].formPerm = swap x y`
- `List.formPerm_nil : [].formPerm = 1`
- `List.support_formPerm_of_nodup : l.Nodup → l.formPerm.support = l.toFinset`

### For `Sym2`
- `Sym2.mem_iff : a ∈ s(b, c) ↔ a = b ∨ a = c`
- `Sym2.eq_iff : s(a, b) = s(c, d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c)`
- `Sym2.mk_eq_mk_iff` - similar to eq_iff

### For `List.Nodup`
- `List.nodup_map_iff_inj_on` - nodup of mapped list
- `List.Nodup.append` - nodup of concatenation
- `List.nodup_attach` - attach preserves nodup (as iff)

### For `Perm.support`
- `Equiv.Perm.mem_support : a ∈ σ.support ↔ σ a ≠ a`
- `Equiv.Perm.apply_mem_support : σ a ∈ σ.support ↔ a ∈ σ.support`

## Proof Strategies

### `keeler_cycle_distinct`

The sequence has 4 phases concatenated. Need to show all elements are distinct.

**Within-phase distinctness:**
- Phase 1: `s(x, c[j])` for j ∈ [0..i] - distinct because c is Nodup
- Phase 2: `s(y, c[j])` for j ∈ [i+1..k-1] - distinct because c is Nodup
- Phase 3: singleton
- Phase 4: singleton

**Cross-phase distinctness:**
- P1 vs P2: x ≠ y, so s(x, _) ≠ s(y, _)
- P1 vs P3: s(x, c[j]) for j ≤ i, vs s(x, c[i+1]) - indices differ
- P1 vs P4: x ≠ y
- P2 vs P3: x ≠ y
- P2 vs P4: s(y, c[j]) for j > i, vs s(y, c[0]) - 0 ≤ i, so 0 ∉ [i+1..k-1]
- P3 vs P4: x ≠ y

### `keeler_cycle_inverts`

Track each element through all 4 phases:

For cycle element c[j]:
1. After Phase 1: Depends on j relative to i
2. After Phase 2: Depends on j relative to i
3. After Phase 3: Corrections applied
4. After Phase 4: Returns to original

For helpers x, y:
- x participates in Phases 1, 3
- y participates in Phases 2, 4
- Net effect: swap(x, y)

### `decomposePerm_valid`

Need to prove 4 properties of `decomposePerm σ`:
1. All cycles non-empty - orbitList always has start element
2. All cycles length ≥ 2 - only kept if length ≥ 2
3. All cycles nodup - orbitList produces distinct elements (permutation is bijective)
4. Pairwise disjoint - disjoint orbits

The key helper is `orbitList_subset_support` to connect orbits to support.

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem)
- Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct Transpositions", American Mathematical Monthly 121 (2014), 136-144.
- Mathlib docs: https://leanprover-community.github.io/mathlib4_docs/
