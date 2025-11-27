# Proof Structure Audit: KeelerAlgorithm.lean

**Date**: 2025-11-26
**File**: `PBenda/KeelerAlgorithm.lean` (~2672 lines)

## Executive Summary

- **Total lemmas/theorems**: 59
- **Fully proven**: 47
- **With `sorry`**: 8
- **Orphan lemmas**: 9 (potentially useful for future work)

---

## 1. Complete Inventory

### 1.1 Type Definitions

| Name | Line | Description |
|------|------|-------------|
| `Transposition` | 104 | Abbrev for `Sym2 α` (unordered pair) |
| `TranspositionSeq` | 114 | Abbrev for `List (Transposition α)` |
| `CycleDecomposition` | 1946 | Structure with cycles and validity invariants |

### 1.2 Function Definitions

| Name | Line | Description |
|------|------|-------------|
| `transpositionToPerm` | 107 | Convert Sym2 to swap permutation |
| `applySeq` | 139 | Apply sequence of transpositions to permutation |
| `allDistinct` | 247 | Check if all transpositions are distinct |
| `allInvolveHelper` | 251 | Check if all transpositions involve x or y |
| `keelerCycleSwaps` | 294 | Generate 4-phase sequence for single cycle |
| `cyclePerm` | 328 | Create cycle permutation via `formPerm` |
| `cycleDecompToPerm` | 1957 | Convert CycleDecomposition to Perm |
| `orbitList` | 1972 | Compute orbit of element as list |
| `decomposePerm` | 1993 | Decompose permutation into cycles |
| `toCycleDecomposition` | 2286 | Construct CycleDecomposition from Perm |
| `keelerFullSwaps` | 2406 | Full algorithm for arbitrary permutations |
| `keelerFullSwaps₀` | 2441 | Convenience wrapper using split point 0 |
| `keelerTranspositionCount` | 2586 | Keeler's count: n + 2r + (r % 2) |
| `optimalTranspositionCount` | 2615 | Optimal count: n + r + 2 (Evans et al.) |

### 1.3 Basic `applySeq` Lemmas

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `applySeq_nil` | 145 | ✅ | `applySeq_append` |
| `applySeq_cons` | 148 | ✅ | Many proofs |
| `applySeq_append` | 152 | ✅ | All phase decomposition proofs |
| `applySeq_singleton` | 159 | ✅ | Single-phase proofs |
| `applySeq_mul_one` | 163 | ✅ | KEY: All element trace proofs |

### 1.4 Basic `transpositionToPerm` Lemmas

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `transpositionToPerm_mk` | 174 | ✅ | Throughout |
| `transpositionToPerm_apply_of_not_mem` | 178 | ✅ | `applySeq_apply_of_not_mem` |

### 1.5 Core Element Tracing Lemmas

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `applySeq_apply_of_not_mem` | 188 | ✅ | "fixes" proofs |
| `applySeq_first_swap_sends` | 209 | ✅ | `phase2_sends_ci1_to_y`, `phase1_sends_c0_to_x`, `seq_sends_cj_small` |
| `applySeq_last_swap_sends` | 235 | ✅ | `seq_sends_c0_to_ck1`, `seq_sends_cj_small` |

### 1.6 Single-Cycle Helper Lemmas (ORPHANS)

These lemmas were written early but are **not currently used**:

| Name | Line | Status | Analysis |
|------|------|--------|----------|
| `c0_not_in_phase1_tail` | 335 | ✅ ORPHAN | Was intended for alternative proof approach. Could be deleted or repurposed. |
| `c0_not_in_phase2` | 360 | ✅ ORPHAN | Same as above. The `seq_sends_*` lemmas take a different approach. |
| `applySeq_cons_not_in_rest` | 383 | ✅ ORPHAN | Useful general lemma, but current proofs use `applySeq_apply_of_not_mem` instead. |
| `c0_not_in_phase3` | 393 | ✅ ORPHAN | Same as `c0_not_in_phase1_tail`. |
| `x_not_in_phase4` (private) | 420 | ✅ ORPHAN | Superseded by inline proofs in `keeler_cycle_inverts_at_x`. |
| `x_not_in_phase2` (private) | 435 | ✅ ORPHAN | Same as above. |
| `phase4_fixes_x` (private) | 452 | ✅ ORPHAN | Same as above. |
| `ci1_not_in_phase2_tail` (private) | 470 | ✅ ORPHAN | Same as above. |
| `y_not_in_phase1` (private) | 491 | ✅ ORPHAN | Same as above. |

**Recommendation**: These 9 orphan lemmas can be safely deleted. They represent an earlier proof approach that was superseded by the `seq_sends_*` lemma family which proved more tractable.

### 1.7 Single-Cycle Phase Lemmas (USED)

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `phase2_sends_ci1_to_y` (private) | 516 | ✅ | `keeler_cycle_inverts_at_x` |
| `phase1_fixes_y` (private) | 615 | ✅ | `keeler_cycle_inverts_at_x` |
| `phase2_fixes_c0` (private) | 639 | ✅ | `keeler_cycle_inverts_at_y` |
| `phase1_sends_c0_to_x` (private) | 671 | ✅ | `keeler_cycle_inverts_at_y` |
| `phase3_fixes_c0` (private) | 753 | ✅ | `keeler_cycle_inverts_at_y` |

### 1.8 Single-Cycle Main Proof Chain

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `keeler_cycle_inverts_at_x` | 786 | ✅ | `keeler_cycle_inverts` |
| `keeler_cycle_inverts_at_y` | 861 | ✅ | `keeler_cycle_inverts` |
| `seq_sends_c0_to_ck1` (private) | 937 | ✅ | `seq_sends_cj_to_prev` |
| `seq_sends_cj_small` (private) | 1107 | ✅ | `seq_sends_cj_to_prev` |
| `seq_sends_ci1_to_ci` (private) | 1366 | ⚠️ sorry | `seq_sends_cj_to_prev` |
| `seq_sends_cj_large` (private) | 1385 | ⚠️ sorry | `seq_sends_cj_to_prev` |
| `seq_sends_cj_to_prev` (private) | 1412 | ✅ | `keeler_cycle_inverts_at_cycle` |
| `keeler_cycle_inverts_at_cycle` | 1486 | ✅ | `keeler_cycle_inverts` |
| `keeler_cycle_inverts_at_other` | 1540 | ✅ | `keeler_cycle_inverts` |
| `keeler_cycle_inverts` | 1589 | ✅* | `keeler_full_restores` (pending) |

*Structurally complete but depends on two `sorry`-containing helpers.

### 1.9 Single-Cycle Property Theorems

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `sym2_pair_inj_right` | 1627 | ✅ | `keeler_cycle_distinct` |
| `keeler_cycle_distinct` | 1642 | ✅ | `keeler_full_distinct` (pending) |
| `keeler_cycle_involves_helper` | 1819 | ✅ | `keeler_full_involves_helper` |
| `keeler_cycle_length` | 1849 | ✅ | `keeler_achieves_count` (pending) |
| `keeler_cycle_no_xy_swap` | 1874 | ✅ | Could be used in distinctness proofs |

### 1.10 Orbit/Decomposition Lemmas

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `orbitList_go_mem_of_mem_acc` (private) | 2010 | ✅ | `orbitList_go_mem_current` |
| `orbitList_go_mem_current` (private) | 2023 | ✅ | `start_mem_orbitList` |
| `orbitList_go_nodup` (private) | 2039 | ✅ | `orbitList_nodup` |
| `orbitList_nodup` | 2097 | ✅ | `decomposePerm_foldl_invariant` |
| `start_mem_orbitList` | 2109 | ✅ | `decomposePerm_foldl_invariant` |
| `orbitList_eq_of_mem` | 2118 | ⚠️ sorry | `decomposePerm_foldl_invariant` |
| `decomposePerm_foldl_invariant` (private) | 2128 | ✅ | `decomposePerm_valid` |
| `decomposePerm_valid` | 2252 | ✅ | `toCycleDecomposition` |
| `decompose_roundtrip` | 2295 | ⚠️ sorry | `keeler_full_restores` (pending) |
| `orbitList_go_subset_support` (private) | 2300 | ✅ | `orbitList_subset_support` |
| `orbitList_subset_support` | 2330 | ✅ | `not_mem_support_not_mem_cycle` |
| `decomposePerm_foldl_mem` (private) | 2338 | ✅ | `not_mem_support_not_mem_cycle` |
| `not_mem_support_not_mem_cycle` | 2378 | ✅ | `keeler_theorem` (pending) |

### 1.11 Full Algorithm Theorems

| Name | Line | Status | Used By |
|------|------|--------|---------|
| `keeler_full_restores` | 2456 | ⚠️ sorry | `keeler_theorem` |
| `keeler_full_distinct` | 2473 | ⚠️ sorry | `keeler_theorem` |
| `keeler_full_involves_helper` | 2489 | ✅ | `keeler_theorem` |

### 1.12 Main Theorems

| Name | Line | Status | Dependencies |
|------|------|--------|--------------|
| `keeler_theorem` | 2557 | ⚠️ sorry | All above |
| `keeler_achieves_count` | 2621 | ⚠️ sorry | `keeler_theorem`, `keeler_cycle_length` |
| `optimal_lower_bound` | 2643 | ⚠️ sorry | None (independent bound proof) |
| `optimal_achievable` | 2660 | ⚠️ sorry | Requires different algorithm |

---

## 2. Dependency Graph

```
                    ┌─────────────────────────────────┐
                    │       BASIC LEMMAS              │
                    │ applySeq_nil/cons/append/       │
                    │ singleton/mul_one               │
                    │ transpositionToPerm_mk/apply    │
                    │ applySeq_apply_of_not_mem       │
                    │ applySeq_first/last_swap_sends  │
                    └───────────────┬─────────────────┘
                                    │
        ┌───────────────────────────┼───────────────────────────┐
        │                           │                           │
        ▼                           ▼                           ▼
┌───────────────────┐   ┌───────────────────────┐   ┌─────────────────────┐
│ phase*_sends/fixes│   │ seq_sends_c0_to_ck1   │   │ orbitList_*         │
│ (x,y helpers)     │   │ seq_sends_cj_small    │   │ orbitList_nodup     │
└────────┬──────────┘   │ seq_sends_ci1_to_ci ⚠️│   │ start_mem_orbitList │
         │              │ seq_sends_cj_large ⚠️ │   │ orbitList_eq_of_mem⚠️│
         │              └──────────┬────────────┘   └──────────┬──────────┘
         │                         │                           │
         ▼                         ▼                           ▼
┌────────────────────┐   ┌─────────────────────┐   ┌─────────────────────────┐
│keeler_cycle_inverts│   │seq_sends_cj_to_prev │   │decomposePerm_foldl_inv  │
│    _at_x           │   └──────────┬──────────┘   └──────────┬──────────────┘
│keeler_cycle_inverts│              │                         │
│    _at_y           │              │                         ▼
└────────┬───────────┘              │              ┌─────────────────────────┐
         │                          │              │    decomposePerm_valid  │
         │                          ▼              └──────────┬──────────────┘
         │              ┌─────────────────────┐               │
         │              │keeler_cycle_inverts │               ▼
         │              │    _at_cycle        │    ┌─────────────────────────┐
         │              │keeler_cycle_inverts │    │  toCycleDecomposition   │
         │              │    _at_other        │    └──────────┬──────────────┘
         │              └──────────┬──────────┘               │
         │                         │                          │
         └────────────┬────────────┘                          │
                      │                                       │
                      ▼                                       │
          ┌────────────────────────┐                          │
          │  keeler_cycle_inverts  │◄─────────────────────────┘
          │  keeler_cycle_distinct │
          │  keeler_cycle_involves │
          │  keeler_cycle_length   │
          │  keeler_cycle_no_xy    │
          └───────────┬────────────┘
                      │
    ┌─────────────────┼──────────────────────────┐
    │                 │                          │
    ▼                 ▼                          ▼
┌─────────────┐ ┌──────────────┐ ┌──────────────────────────┐
│keeler_full_ │ │keeler_full_  │ │keeler_full_involves_     │
│restores ⚠️  │ │distinct ⚠️   │ │helper ✅                 │
└──────┬──────┘ └──────┬───────┘ └────────────┬─────────────┘
       │               │                      │
       └───────────────┼──────────────────────┘
                       │
                       ▼
           ┌────────────────────────┐
           │    keeler_theorem ⚠️   │
           └───────────┬────────────┘
                       │
       ┌───────────────┼───────────────┐
       │               │               │
       ▼               ▼               ▼
┌──────────────┐ ┌───────────────┐ ┌───────────────┐
│keeler_achieves│ │optimal_lower_ │ │optimal_       │
│_count ⚠️     │ │bound ⚠️       │ │achievable ⚠️  │
└──────────────┘ └───────────────┘ └───────────────┘
```

---

## 3. Sorries Summary

| Lemma | Line | Blocking | Difficulty | Notes |
|-------|------|----------|------------|-------|
| `seq_sends_ci1_to_ci` | 1381 | `keeler_cycle_inverts` | Medium | Similar structure to `seq_sends_cj_small` |
| `seq_sends_cj_large` | 1400 | `keeler_cycle_inverts` | Medium | Similar structure to `seq_sends_cj_small` |
| `orbitList_eq_of_mem` | 2122 | `decomposePerm_valid` | Medium | Orbit equivalence class property |
| `decompose_roundtrip` | 2297 | `keeler_full_restores` | Hard | Requires `formPerm` product theory |
| `keeler_full_restores` | 2470 | `keeler_theorem` | Medium | Compose cycle inversions |
| `keeler_full_distinct` | 2486 | `keeler_theorem` | Medium | Cross-cycle distinctness |
| `keeler_theorem` | 2569 | Top-level | Easy | Just assembly once above done |
| `keeler_achieves_count` | 2631 | Optional | Medium | Count verification |
| `optimal_lower_bound` | 2653 | Optional | Hard | Evans et al. counting argument |
| `optimal_achievable` | 2670 | Optional | Hard | Requires different algorithm |

---

## 4. Orphan Analysis

### 4.1 Truly Orphan (COMMENTED OUT 2025-11-26)

These lemmas were not called by any other lemma and represented superseded proof approaches.
**They have been commented out in the source file.**

1. **`c0_not_in_phase1_tail`** - Early attempt at phase tracing
2. **`c0_not_in_phase2`** - Same
3. **`applySeq_cons_not_in_rest`** - Superseded by `applySeq_apply_of_not_mem`
4. **`c0_not_in_phase3`** - Same as above
5. **`x_not_in_phase4`** (private) - Inline in actual proof
6. **`x_not_in_phase2`** (private) - Same
7. **`phase4_fixes_x`** (private) - Same
8. **`ci1_not_in_phase2_tail`** (private) - Same
9. **`y_not_in_phase1`** (private) - Same

**Status**: Commented out in two blocks in KeelerAlgorithm.lean (search for "ORPHAN LEMMAS").

### 4.2 Unused but Potentially Useful

These are proven and could be useful for future proofs:

1. **`keeler_cycle_no_xy_swap`** (L1874) - Could strengthen distinctness proofs
2. **`keeler_cycle_length`** (L1849) - Needed for `keeler_achieves_count`

---

## 5. Critical Path to `keeler_theorem`

The minimal set of sorries blocking the main theorem:

1. **`seq_sends_ci1_to_ci`** - Case j = i+1 in cycle element tracing
2. **`seq_sends_cj_large`** - Case j > i+1 in cycle element tracing
3. **`orbitList_eq_of_mem`** - Orbit equivalence (used indirectly)
4. **`decompose_roundtrip`** - Only needed if proving via cycle product
5. **`keeler_full_restores`** - Composing cycle inversions
6. **`keeler_full_distinct`** - Cross-cycle distinctness

Once items 1-6 are proven, `keeler_theorem` is immediate assembly.

---

## 6. Recommendations

### Priority 1: Complete Element Tracing
- [ ] Prove `seq_sends_ci1_to_ci` (mirrors `seq_sends_cj_small` structure)
- [ ] Prove `seq_sends_cj_large` (mirrors `seq_sends_cj_small` structure)

### Priority 2: Decomposition Properties
- [ ] Prove `orbitList_eq_of_mem` (orbit equivalence class)
- [ ] Consider if `decompose_roundtrip` is actually needed

### Priority 3: Full Algorithm
- [ ] Prove `keeler_full_restores` using `keeler_cycle_inverts`
- [ ] Prove `keeler_full_distinct` using `keeler_cycle_distinct`

### Priority 4: Cleanup
- [ ] Delete 9 orphan lemmas (~200 lines)
- [ ] Add `@[simp]` attributes where appropriate

### Optional
- [ ] Prove count theorems (lower priority, nice to have)
- [ ] Prove optimality bounds (requires substantial new work)
