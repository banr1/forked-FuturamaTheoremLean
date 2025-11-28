# Futurama Theorem Formalization

This project formalizes the **Futurama Theorem** (Keeler's Theorem) in Lean 4 with Mathlib.

## The Theorem

Created by Ken Keeler (PhD in applied mathematics) for the Futurama episode "The Prisoner of Benda" (Season 6, Episode 10).

### Problem Statement

A mind-switching machine allows two people to swap minds, but with a constraint: **once two bodies have swapped minds, those same two bodies can never swap directly again**.

### What the Theorem Proves

No matter how many mind swaps have occurred among a group of people, **all minds can be restored to their original bodies** using at most **two additional people** (helpers) who have not previously participated in any swaps.

### Mathematical Formulation

- Mind configurations are permutations on a finite set
- Each swap is a transposition (2-element cycle)
- The constraint means each transposition can only be used once
- **Theorem**: Any permutation σ can be expressed as a product of *distinct* transpositions, where each transposition involves exactly one of two helper elements x or y

## Project Structure

```
FuturamaTheoremLean/
├── FuturamaTheorem.lean              # Main module file (imports)
├── FuturamaTheorem/
│   ├── KeelerAlgorithm.lean # Core algorithm and proofs (~3400 lines)
│   ├── OptimalityTheorems.lean # Transposition count bounds (stubs)
│   ├── FuturamaTest.lean    # Literate example with Futurama characters
│   ├── KeelerAlgorithmTest.lean  # Property-based tests (Plausible)
│   └── README.md            # Documentation of all definitions and proofs
├── lakefile.toml            # Build configuration
└── lean-toolchain           # Lean version
```

### Key Files

- **`FuturamaTheorem/KeelerAlgorithm.lean`** - The main formalization containing:
  - `Transposition` and `TranspositionSeq` types using `Sym2` (unordered pairs)
  - `keelerCycleSwaps` - generates the 4-phase transposition sequence for a single cycle
  - `keelerFullSwaps` - handles arbitrary permutations via cycle decomposition
  - `CycleDecomposition` structure with validity invariants
  - `applySeq` - applies transposition sequences to permutations
  - Proofs of algorithm properties (distinctness, helper involvement, length)

- **`FuturamaTheorem/FuturamaTest.lean`** - A literate Lean file demonstrating the algorithm on the actual character swaps from the episode

- **`FuturamaTheorem/README.md`** - Complete documentation of all definitions and proofs

## Build Configuration

- **Lean**: v4.24.0
- **Mathlib**: v4.24.0
- Build with: `lake build`

The `lakefile.toml` defines two library targets:
- `FuturamaTheorem` - Main library (default target)
- `FuturamaTheoremTest` - Test files (`FuturamaTest.lean`, `KeelerAlgorithmTest.lean`)

## Key Mathlib Concepts

### Imports Used

```lean
import Mathlib.GroupTheory.Perm.Basic      -- Equiv.Perm, permutation basics
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type -- Cycle decomposition
import Mathlib.GroupTheory.Perm.Support    -- Support of permutations
import Mathlib.Data.Sym.Sym2               -- Unordered pairs for transpositions
```

### Key Types and Lemmas

- `Equiv.Perm α` - permutations on type α
- `Equiv.swap a b` - transposition swapping a and b
- `List.formPerm` - cycle permutation from a list
- `Equiv.Perm.support` - the Finset of elements moved by a permutation
- `Sym2 α` - unordered pairs (used for transpositions: `s(a, b)`)

**Important Mathlib conventions**:
- Permutation multiplication: `(σ * τ)(a) = σ(τ(a))` - τ applies first, then σ
- This means `applySeq σ [t1, t2, ..., tn]` applies transpositions right-to-left when evaluating on an element

## Proof Architecture

### The Algorithm (4 Phases)

For a k-cycle `[c₀, c₁, ..., cₖ₋₁]` with split point `i` (where `0 ≤ i < k-1`):

1. **Phase 1**: `s(x, c₀), s(x, c₁), ..., s(x, cᵢ)` — (i+1) swaps with x
2. **Phase 2**: `s(y, cᵢ₊₁), s(y, cᵢ₊₂), ..., s(y, cₖ₋₁)` — (k-1-i) swaps with y
3. **Phase 3**: `s(x, cᵢ₊₁)` — 1 swap
4. **Phase 4**: `s(y, c₀)` — 1 swap

Total: k+2 transpositions per k-cycle.

### Transposition Counts: Keeler vs Evans

This implementation uses **Keeler's original algorithm** from the Futurama episode:
- **Per k-cycle**: k+2 transpositions (leaves helpers swapped)
- **Total for r cycles**: n + 2r + (r mod 2), where n = elements moved
- **Optimal for**: r ≤ 2 cycles only

Evans, Huang, Nguyen (2014) proved a tighter **optimal bound**:
- **Optimal total**: n + r + 2 transpositions
- Uses a different algorithm that coordinates helpers across cycles more efficiently
- Proves n + r + 2 is the minimum possible

| r cycles | Keeler: n+2r+(r%2) | Evans optimal: n+r+2 |
|----------|-------------------|----------------------|
| r=1      | n+3               | n+3 (same)           |
| r=2      | n+4               | n+4 (same)           |
| r=3      | n+7               | n+5                  |
| r=4      | n+8               | n+6                  |

The `OptimalityTheorems.lean` file contains stubs for proving the Evans bounds (currently `sorry`).

### Core Theorem Structure

The main theorem `keeler_theorem` proves existence of a valid transposition sequence. The proof proceeds via:

1. **Single-cycle correctness** (`keeler_cycle_inverts`): For a single k-cycle, applying the algorithm yields `swap x y`
2. **Cycle decomposition** (`decomposePerm`): Any permutation decomposes into disjoint cycles
3. **Composition**: Process each cycle, final result is identity (with possible x↔y swap correction)

### Proof Status

The main theorem `keeler_theorem` and all supporting lemmas in `KeelerAlgorithm.lean` are **fully proven** (no `sorry`). Only the optimality bounds in `OptimalityTheorems.lean` remain as stubs.

## Conventions

- Use `DecidableEq` and `Fintype` for finite decidable types
- Represent permutations as `Equiv.Perm α`
- Transpositions are `Sym2 α` (unordered pairs): `s(a, b)` notation
- A "swap" means applying `Equiv.swap a b`
- Cycle permutation via `List.formPerm`

## Working practices

- When working on a complex or difficult theorem, a good approach is to decompose it using helper lemmas, then leave those lemmas unproved using `sorry` to revisit later. This is much better than creating a single huge unmanageable theorem, or quitting work on the proof because you are stuck. 
- When working on several theorems, do not EVER quit working on a difficult theorem and move on to the next theorem. Instead keep working, or if you are stuck, ask for user input / feedback. 

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem) — includes the original chalkboard proof image from the episode
- [Evans, Huang, Nguyen - "Keeler's Theorem and Products of Distinct Transpositions"](https://mathweb.ucsd.edu/~revans/keeler2014.pdf), American Mathematical Monthly 121 (2014)
- [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/)
