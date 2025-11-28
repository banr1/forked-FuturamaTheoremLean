# Proof Audit: KeelerAlgorithm.lean Dependency Graph

Generated: 2025-01-27

## Status: COMPLETE

The main `keeler_theorem` is fully proved with no `sorry` statements.

## Main Theorem

```
keeler_theorem : {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support) (hy : y ∉ σ.support) (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      applySeq σ seq = 1 ∧
      allInvolveHelper seq x y ∧
      allDistinct seq
```

## Dependency Tree from keeler_theorem

```
keeler_theorem (3404)
├── not_mem_support_not_mem_cycle (2436)
├── decompose_roundtrip (2675)
│   ├── cycleDecompToPerm_apply_support (2648)
│   │   ├── support_mem_some_cycle (2509)
│   │   ├── decomposePerm_valid (2343)
│   │   └── formPerm_orbit_eq_sigma (2595)
│   └── cycleDecompToPerm_apply_not_support (2497)
│       └── not_mem_support_not_mem_cycle (2436)
│
├── keeler_full_restores (3159)
│   ├── keeler_cycles_give_swap_pow (2988)
│   │   ├── apply_cycle_swaps_product (2786)
│   │   │   ├── keeler_cycle_inverts (1808)
│   │   │   │   ├── keeler_cycle_inverts_at_x (612)
│   │   │   │   ├── keeler_cycle_inverts_at_y (687)
│   │   │   │   ├── keeler_cycle_inverts_at_cycle (1705)
│   │   │   │   └── keeler_cycle_inverts_at_other (1759)
│   │   │   └── cycles_foldl_fixes_outside (2889)
│   │   │       └── cycles_foldl_fixes_outside_gen (2867)
│   │   ├── cycles_foldl_init_mul (2898)
│   │   └── swap_commutes_with_cycle (2745)
│   ├── swap_pow_odd (2970)
│   ├── swap_pow_even (2953)
│   └── swap_sq_eq_one (2856)
│
├── keeler_full_distinct (3231)
│   ├── keeler_cycle_distinct (1861)
│   │   └── sym2_pair_inj_right (1846)
│   ├── keeler_cycle_swaps_disjoint (3194)
│   └── keeler_cycle_swap_xy_not_mem (2038)
│
└── keeler_full_involves_helper (3336)
    └── keeler_cycle_involves_helper (2095)
```

## Key Definitions

| Name | Line | Description |
|------|------|-------------|
| `Transposition` | 104 | Type alias for `Sym2 α` |
| `TranspositionSeq` | 115 | Type alias for `List (Transposition α)` |
| `transpositionToPerm` | 109 | Convert transposition to permutation |
| `applySeq` | 141 | Apply sequence of transpositions |
| `allDistinct` | 249 | All transpositions in sequence are distinct |
| `allInvolveHelper` | 253 | All transpositions involve x or y |
| `keelerCycleSwaps` | 296 | 4-phase swaps for a single cycle |
| `cyclePerm` | 330 | Cycle permutation from list |
| `CycleDecomposition` | 2126 | Structure for valid cycle decomposition |
| `cycleDecompToPerm` | 2150 | Convert decomposition to permutation |
| `decomposePerm` | 2159 | Decompose permutation into cycles |
| `toCycleDecomposition` | 2378 | Create CycleDecomposition from σ |
| `keelerFullSwaps` | 2695 | Full transposition sequence for all cycles |
| `keelerFullSwaps₀` | 2730 | Convenience: keelerFullSwaps with split point 0 |

## Key Theorems in Dependency Chain

### Single Cycle Correctness
| Name | Line | Description |
|------|------|-------------|
| `keeler_cycle_inverts` | 1808 | Applying cycle swaps gives swap(x,y) |
| `keeler_cycle_distinct` | 1861 | All cycle swaps are distinct |
| `keeler_cycle_involves_helper` | 2095 | All cycle swaps involve helper |

### Cycle Decomposition
| Name | Line | Description |
|------|------|-------------|
| `decomposePerm_valid` | 2343 | decomposePerm produces valid decomposition |
| `decompose_roundtrip` | 2675 | cycleDecompToPerm ∘ toCycleDecomposition = id |
| `support_mem_some_cycle` | 2509 | Support elements appear in some cycle |
| `formPerm_orbit_eq_sigma` | 2595 | formPerm of orbit acts like σ |

### Full Algorithm
| Name | Line | Description |
|------|------|-------------|
| `keeler_cycles_give_swap_pow` | 2988 | Processing cycles gives swap^n |
| `keeler_full_restores` | 3159 | Full sequence restores to identity |
| `keeler_full_distinct` | 3231 | Full sequence has distinct transpositions |
| `keeler_full_involves_helper` | 3336 | Full sequence involves helpers |
| `keeler_theorem` | 3404 | **Main theorem** |

## Helper Lemmas Used

### applySeq properties
- `applySeq_nil` (147)
- `applySeq_cons` (150)
- `applySeq_append` (154)
- `applySeq_singleton` (161)
- `applySeq_mul_one` (165)
- `applySeq_apply_of_not_mem` (190)
- `applySeq_first_swap_sends` (211)
- `applySeq_last_swap_sends` (237)

### Swap properties
- `swap_sq_eq_one` (2856)
- `swap_pow_even` (2953)
- `swap_pow_odd` (2970)
- `swap_commutes_with_cycle` (2745)

### Cycle foldl properties
- `cycles_foldl_fixes_outside_gen` (2867)
- `cycles_foldl_fixes_outside` (2889)
- `cycles_foldl_init_mul` (2898)

### toList bridging lemmas
- `toList_subset_support` (2194)
- `toList_eq_of_sameCycle` (2200)

### Other
- `sym2_pair_inj_right` (1846)
- `keeler_cycle_swap_xy_not_mem` (2038)
- `keeler_cycle_swaps_disjoint` (3194)

## Orphan Lemmas (Removed)

The following lemma was identified as not being in the dependency chain and was removed:

- ~~`swap_commutes_with_cycles` (was line 2917)~~ - Never used; variant of `swap_commutes_with_cycle`

## Statistics

- **Total public declarations:** 40
- **Declarations in keeler_theorem dependency chain:** 40
- **Orphan lemmas removed:** 1
- **Lines of code:** ~3462
