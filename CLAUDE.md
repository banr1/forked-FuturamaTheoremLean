# Futurama Theorem Formalization

This project formalizes the **Futurama Theorem** (also known as the Keeler Theorem) in Lean 4 with Mathlib.

## The Theorem

Created by Ken Keeler (PhD in applied mathematics) for the Futurama episode "The Prisoner of Benda" (Season 6).

### Problem Statement
A mind-switching machine allows two people to swap minds, but with a constraint: **once two bodies have swapped minds, those same two bodies can never swap directly again**.

### What the Theorem Proves
No matter how many mind swaps have occurred among a group of people, **all minds can be restored to their original bodies** using at most **two additional people** who have not previously participated in any swaps.

### Mathematical Formulation
- Mind configurations are permutations on a finite set
- Each swap is a transposition
- The constraint means each transposition can only be used once
- The theorem: any permutation σ can be expressed as a product of transpositions where no transposition appears twice, using at most 2 additional elements

## Project Structure

- `PBenda/` - Main source directory
- Uses Mathlib v4.26.0-rc2 on Lean 4.26.0-rc2

## Key Mathlib Concepts

Relevant imports and concepts for this formalization:

```lean
import Mathlib.GroupTheory.Perm.Basic      -- Equiv.Perm, permutation basics
import Mathlib.GroupTheory.Perm.Cycle.Type -- Cycle decomposition
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Support    -- Support of permutations
```

Key types and definitions:
- `Equiv.Perm α` - permutations on type α
- `Equiv.swap a b` - transposition swapping a and b
- `Equiv.Perm.IsCycle` - predicate for cycle permutations
- `Equiv.Perm.support` - the set of elements moved by a permutation
- `Equiv.Perm.cycleType` - multiset of cycle lengths

## Proof Strategy

1. **Model the problem**: Define what it means to restore a permutation using "fresh" transpositions
2. **Handle k-cycles**: Show any k-cycle can be undone with 2 helpers using k+1 transpositions
3. **Compose cycles**: Use cycle decomposition to handle arbitrary permutations
4. **Reuse helpers**: Show the same two helpers work across all cycles

## Conventions

- Use `Fintype` for finite sets of bodies/minds
- Represent the mind configuration as `Equiv.Perm α` where `α` is the set of bodies
- A "swap" is applying `Equiv.swap a b` (a transposition)
- Track "used" transpositions as a `Finset (α × α)` or `Set (Sym2 α)`

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem)
- [Original proof by Ken Keeler](https://theinfosphere.org/Futurama_theorem#Proof)
- Mathlib docs: https://leanprover-community.github.io/mathlib4_docs/
