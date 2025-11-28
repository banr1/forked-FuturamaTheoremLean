/-
Copyright (c) 2025. All rights reserved.
Released under BSD 3-Clause license as described in the file LICENSE.
Authors: Formalization of the Futurama Theorem (Keeler's Theorem)
-/
import FuturamaTheorem.KeelerAlgorithm

/-!
# Optimality Theorems for Mind-Swap Restoration

This file contains theorems about transposition counts for restoring permutations
using two helpers. It distinguishes between:

1. **Keeler's algorithm** (implemented in `KeelerAlgorithm.lean`): n + 2r + (r mod 2)
2. **Evans's optimal bound** (from the 2014 paper): n + r + 2

## Main Results (TODO - currently sorry)

* `keeler_achieves_count` - Keeler's algorithm achieves n + 2r + (r mod 2)
  (provable using the existing implementation)
* `optimal_lower_bound` - ANY algorithm needs ≥ n + r + 2 transpositions
  (Evans's lower bound - independent of which algorithm is used)
* `optimal_achievable` - There EXISTS an algorithm achieving n + r + 2
  (Evans's upper bound - requires implementing Evans's algorithm, NOT Keeler's)

## Important Note

The `optimal_achievable` theorem claims existence of an optimal algorithm, but
**this codebase only implements Keeler's algorithm**, which is NOT optimal for
r ≥ 3 cycles. Proving `optimal_achievable` would require implementing Evans's
different algorithm, which coordinates helpers across cycles more efficiently.

## References

* Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct Transpositions",
  American Mathematical Monthly 121 (2014), 136-144. [arXiv:1204.6086]
-/

namespace KeelerAlgorithm

open Equiv Equiv.Perm List

/-! ## Transposition Counts -/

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
    than Keeler's original construction.

    **WARNING**: Proving this theorem requires implementing Evans's algorithm,
    which is NOT the same as Keeler's algorithm implemented in this codebase.
    The existing `keelerFullSwaps` achieves n + 2r + (r mod 2), not n + r + 2.
    For r ≥ 3, Evans's algorithm uses fewer transpositions. -/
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
