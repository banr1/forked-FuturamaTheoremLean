# FuturamaTheorem: Formalization of the Futurama Theorem

This folder contains the Lean 4 formalization of **Keeler's Theorem** (the Futurama Theorem), which proves that any permutation can be inverted using distinct transpositions involving two helper elements.

## File Overview

| File | Description |
|------|-------------|
| `KeelerAlgorithm.lean` | Core algorithm, data structures, and main theorem (~3400 lines) |
| `OptimalityTheorems.lean` | Transposition count bounds (Keeler vs Evans optimal) |
| `FuturamaTest.lean` | Literate example using actual Futurama episode characters |
| `KeelerAlgorithmTest.lean` | Property-based tests using Plausible |

---

## KeelerAlgorithm.lean

### Main Theorem

```lean
theorem keeler_theorem {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support) (hy : y ∉ σ.support) (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      applySeq σ seq = 1 ∧           -- Restores to identity
      allInvolveHelper seq x y ∧      -- Every swap involves x or y
      allDistinct seq                  -- All swaps are distinct
```

**Interpretation**: Given any "messed up" permutation σ and two fresh helpers x, y not moved by σ, there exists a sequence of distinct transpositions (each involving at least one helper) that restores σ to the identity.

---

### Core Types

#### Transpositions

```lean
abbrev Transposition (α : Type*) := Sym2 α
```
An unordered pair `{a, b}` representing a swap. Using `Sym2` ensures `{a,b} = {b,a}` for distinctness checking.

```lean
abbrev TranspositionSeq (α : Type*) := List (Transposition α)
```
A sequence of transpositions to be applied in order.

#### Predicates

```lean
def allDistinct (seq : TranspositionSeq α) : Prop := seq.Nodup
```
All transpositions in the sequence are pairwise distinct.

```lean
def allInvolveHelper (seq : TranspositionSeq α) (x y : α) : Prop :=
  ∀ t ∈ seq, x ∈ t ∨ y ∈ t
```
Every transposition involves at least one helper element.

---

### The Algorithm

#### Single-Cycle Algorithm

```lean
def keelerCycleSwaps (cycle : List α) (i : Nat) (x y : α)
    (hcycle_nonempty : cycle ≠ [])
    (hcycle_len : cycle.length ≥ 2)
    (hi_valid : i < cycle.length - 1)
    (hx_notin : x ∉ cycle) (hy_notin : y ∉ cycle)
    (hxy : x ≠ y)
    (hcycle_nodup : cycle.Nodup) : TranspositionSeq α
```

For a k-cycle `[c₀, c₁, ..., c_{k-1}]` with split point `i`, generates k+2 transpositions in 4 phases:

| Phase | Transpositions | Count |
|-------|----------------|-------|
| 1 | `s(x, c₀), s(x, c₁), ..., s(x, cᵢ)` | i+1 |
| 2 | `s(y, c_{i+1}), s(y, c_{i+2}), ..., s(y, c_{k-1})` | k-i-1 |
| 3 | `s(x, c_{i+1})` | 1 |
| 4 | `s(y, c₀)` | 1 |

**Result**: Inverts the cycle but leaves helpers swapped (`swap x y`).

#### Full Algorithm

```lean
def keelerFullSwaps (cd : CycleDecomposition α) (splitPoints : List Nat)
    (x y : α) ... : TranspositionSeq α
```

Processes all cycles in a permutation's cycle decomposition:
1. Apply `keelerCycleSwaps` to each cycle
2. If odd number of cycles, append `s(x, y)` to restore helpers

```lean
def keelerFullSwaps₀ (cd : CycleDecomposition α) (x y : α) ... : TranspositionSeq α
```

Convenience wrapper using split point 0 for all cycles.

---

### Cycle Decomposition

```lean
structure CycleDecomposition (α : Type*) where
  cycles : List (List α)
  all_nonempty : ∀ c ∈ cycles, c ≠ []
  all_length_ge_2 : ∀ c ∈ cycles, c.length ≥ 2
  all_nodup : ∀ c ∈ cycles, c.Nodup
  pairwise_disjoint : cycles.Pairwise List.Disjoint
```

A valid decomposition of a permutation into disjoint, non-trivial cycles.

```lean
def decomposePerm (σ : Perm α) : List (List α)
```
Extracts the cycle decomposition from a permutation.

```lean
def toCycleDecomposition (σ : Perm α) : CycleDecomposition α
```
Constructs a `CycleDecomposition` with proofs of validity.

```lean
def cycleDecompToPerm (cd : CycleDecomposition α) : Perm α
```
Reconstructs a permutation from its cycle decomposition.

---

### Application Semantics

```lean
def applySeq (σ : Perm α) (seq : TranspositionSeq α) : Perm α :=
  seq.foldl (fun acc t => acc * transpositionToPerm t) σ
```

Computes `σ * t₁ * t₂ * ... * tₙ` for sequence `[t₁, t₂, ..., tₙ]`.

**Physical interpretation**: If σ represents "body b contains mind σ(b)", then `applySeq σ seq` represents the state after performing swaps left-to-right.

---

### Key Lemmas

#### Single-Cycle Properties

| Lemma | Statement |
|-------|-----------|
| `keeler_cycle_inverts` | `applySeq (cyclePerm cycle) seq = swap x y` |
| `keeler_cycle_distinct` | All k+2 transpositions are distinct |
| `keeler_cycle_involves_helper` | Every transposition involves x or y |
| `keeler_cycle_swap_xy_not_mem` | `s(x, y)` never appears in the sequence |

#### Helper Lemmas for Single-Cycle Correctness

| Lemma | What it proves |
|-------|----------------|
| `keeler_cycle_inverts_at_x` | The sequence sends x to y |
| `keeler_cycle_inverts_at_y` | The sequence sends y to x |
| `keeler_cycle_inverts_at_cycle` | Cycle elements return to predecessors |
| `keeler_cycle_inverts_at_other` | Elements outside cycle/helpers are fixed |
| `seq_sends_c0_to_ck1` | c₀ maps to c_{k-1} |
| `seq_sends_ci1_to_ci` | c_{i+1} maps to cᵢ |
| `seq_sends_cj_small` | For 1 ≤ j ≤ i: cⱼ maps to c_{j-1} |
| `seq_sends_cj_large` | For j > i+1: cⱼ maps to c_{j-1} |

#### Phase Behavior Lemmas

| Lemma | Behavior |
|-------|----------|
| `phase1_sends_c0_to_x` | Phase 1 sends c₀ to x |
| `phase1_fixes_y` | Phase 1 fixes y |
| `phase2_sends_ci1_to_y` | Phase 2 sends c_{i+1} to y |
| `phase2_fixes_c0` | Phase 2 fixes c₀ |
| `phase3_fixes_c0` | Phase 3 fixes c₀ |

#### Full Algorithm Properties

| Lemma | Statement |
|-------|-----------|
| `keeler_full_restores` | `applySeq σ seq = 1` |
| `keeler_full_distinct` | All transpositions across all cycles are distinct |
| `keeler_full_involves_helper` | Every transposition involves x or y |
| `keeler_cycles_give_swap_pow` | After r cycles: `applySeq σ seq = (swap x y)^r` |

#### Cycle Decomposition Properties

| Lemma | Statement |
|-------|-----------|
| `decomposePerm_valid` | `decomposePerm σ` satisfies all `CycleDecomposition` invariants |
| `decompose_roundtrip` | `cycleDecompToPerm (toCycleDecomposition σ) = σ` |
| `not_mem_support_not_mem_cycle` | Elements outside support aren't in any cycle |
| `support_mem_some_cycle` | Elements in support belong to some cycle |

---

## OptimalityTheorems.lean

### Transposition Counts

```lean
def keelerTranspositionCount (σ : Perm α) : ℕ :=
  let n := σ.support.card
  let r := σ.cycleType.card
  n + 2 * r + r % 2
```
Keeler's algorithm uses n + 2r + (r mod 2) transpositions.

```lean
def optimalTranspositionCount (σ : Perm α) : ℕ :=
  let n := σ.support.card
  let r := σ.cycleType.card
  if r = 0 then 0 else n + r + 2
```
The optimal bound (Evans et al. 2014) is n + r + 2.

### Theorems (currently `sorry`)

| Theorem | Statement | Notes |
|---------|-----------|-------|
| `keeler_achieves_count` | Keeler's algorithm achieves n + 2r + (r mod 2) | Provable with existing code |
| `optimal_lower_bound` | Any algorithm needs ≥ n + r + 2 | Evans's lower bound |
| `optimal_achievable` | There exists an algorithm achieving n + r + 2 | Requires implementing Evans's algorithm |

**Note**: Keeler's algorithm is optimal only for r ≤ 2 cycles.

---

## FuturamaTest.lean

A literate Lean file demonstrating the algorithm on the actual character swaps from "The Prisoner of Benda" (Season 6, Episode 10).

Defines:
- `Character` inductive type with Fry, Leela, Bender, Amy, Professor, Zoidberg, Hermes, SweetClyde, BubblegumTate
- The permutation representing the episode's mind-swap chaos
- Demonstration of restoration using Keeler's algorithm

---

## KeelerAlgorithmTest.lean

Property-based tests using the Plausible library:

| Property | What it tests |
|----------|---------------|
| `prop_length` | Sequence has exactly k+2 transpositions |
| `prop_helpers` | Every transposition involves a helper |
| `prop_distinct` | All transpositions are distinct |
| `prop_no_xy` | `s(x, y)` doesn't appear in single-cycle sequence |

---

## Dependencies

```
Mathlib.GroupTheory.Perm.Cycle.Concrete
Mathlib.Data.Sym.Sym2
```

Key Mathlib types used:
- `Equiv.Perm α` — permutations
- `Equiv.swap a b` — transposition
- `List.formPerm` — cycle permutation from list
- `Equiv.Perm.support` — elements moved by permutation
- `Sym2 α` — unordered pairs

---

## References

- [Futurama theorem - Infosphere](https://theinfosphere.org/Futurama_theorem)
- Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct Transpositions", American Mathematical Monthly 121 (2014), 136-144. [arXiv:1204.6086](https://arxiv.org/abs/1204.6086)
