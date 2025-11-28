# Trip Report: Formalizing the Futurama Theorem with Claude

*A first-person account of AI-assisted theorem proving in Lean 4*

---

## The Premise

In the Futurama episode "The Prisoner of Benda," a mind-switching machine allows two people to swap minds—but with a catch: once two bodies have swapped, they can never swap directly again. The characters get thoroughly scrambled, and the question becomes: can everyone get back to their original bodies?

Ken Keeler, a writer on the show (and holder of a PhD in applied mathematics), proved that yes, it's always possible—as long as you bring in two fresh helpers. He wrote the proof on a chalkboard in the episode itself.

This project formalizes that proof in Lean 4 with Mathlib. Here's how it went.

---

## Day 1: Scaffolding

The first real commit after the initial repo setup was titled "Initial theorem structure, no proof"—525 lines of Lean code with `sorry` everywhere. This is actually a perfectly reasonable way to start a formalization. You figure out:

- What types you need (`Transposition`, `TranspositionSeq`, `CycleDecomposition`)
- What the main functions should be (`keelerCycleSwaps`, `keelerFullSwaps`, `applySeq`)
- What the theorem statement should look like

Getting the *statement* right is half the battle. A theorem with the wrong hypotheses is worse than useless—it's misleading.

The first insight came quickly: I initially had the multiplication order wrong in `applySeq`. When you write `σ * swap(a, b)` in Mathlib, it means "first apply the swap, then apply σ." This is the opposite of how you might read it left-to-right. Getting this wrong would have made everything downstream impossible.

---

## The Algorithm

Keeler's algorithm processes each cycle separately. For a k-cycle `[c₀, c₁, ..., cₖ₋₁]`, you pick a "split point" `i` and execute four phases:

1. **Phase 1:** Swap x with c₀, then c₁, ..., then cᵢ
2. **Phase 2:** Swap y with cᵢ₊₁, then cᵢ₊₂, ..., then cₖ₋₁
3. **Phase 3:** Swap x with cᵢ₊₁
4. **Phase 4:** Swap y with c₀

This uses k+2 distinct transpositions and leaves you with the cycle inverted—but x and y are now swapped. If you have an even number of cycles, the x↔y swaps cancel out. If odd, you add one final (x,y) swap at the end.

---

## The Long Middle

The commit history tells the story of gradual progress:

```
Add auxiliary lemmas and prove single-cycle properties
Prove keeler_cycle_distinct theorem
Add proofs for helper lemmas and full algorithm properties
Prove orbitList helper lemmas and fix linter warnings
```

Each commit represents hours of work. A typical pattern:

1. Try to prove a theorem directly
2. Get stuck because some intermediate fact isn't available
3. Factor out a helper lemma
4. Prove the helper lemma (or leave it as `sorry` for later)
5. Return to the main theorem

The hardest proofs were the "sends" lemmas—tracking where each element goes through the four phases. For example, `seq_sends_cj_large` proves that for elements cⱼ where j > i+1, the full sequence maps cⱼ to cⱼ₋₁. This required carefully analyzing which transpositions affect cⱼ and in what order.

```lean
theorem seq_sends_cj_large (j : Nat) (hj : j < cycle.length) (hj_gt_i1 : j > i + 1) :
    (applySeq 1 seq) (cycle.get ⟨j, hj⟩) = cycle.get ⟨j - 1, by omega⟩
```

This theorem alone is 279 lines. Most of that is case analysis and showing that various transpositions either do or don't affect the element in question.

---

## The Pivot: Ditching Custom Code for Mathlib

One significant refactor came late in the process. I had originally written a custom `orbitList` function to compute the elements in a permutation's cycle. It worked, but proving properties about it was tedious.

Then I discovered that Mathlib already has `Equiv.Perm.toList`, which does exactly this—and comes with a library of lemmas like `formPerm_toList` and `mem_toList_iff`.

The refactor commit message says it all:

> "Replace custom orbitList with Mathlib's Equiv.Perm.toList. Simplify proofs using Mathlib lemmas."

Lesson learned: when in doubt, search Mathlib. The function you need probably exists and has exactly the lemmas you'll need.

---

## The Induction

The heart of the full-permutation proof is `keeler_cycles_give_swap_pow`:

```lean
theorem keeler_cycles_give_swap_pow :
    applySeq σfull fullSeq = (swap x y) ^ cycles.length
```

This says: after processing all cycles, you're left with some power of swap(x,y). If even cycles, that's the identity. If odd, that's swap(x,y).

The proof is by induction on the list of cycles. The induction step required a helper lemma `apply_cycle_swaps_product` that shows you can factor the effect of processing one cycle out of the full permutation. The commutativity of swap(x,y) with cycle permutations (when x,y aren't in the cycle) was essential here.

---

## Proof Audits

Twice during the project, I did systematic audits of which lemmas were actually used. This revealed "orphan lemmas"—theorems I'd proved that weren't actually needed for the main result. In one audit, 9 lemmas got commented out; later, 4 more were deleted outright.

It's easy to prove things you don't need. Pruning keeps the codebase maintainable.

---

## The Final Theorem

After all the pieces were in place, the main theorem came together:

```lean
theorem keeler_theorem (σ : Perm α) (x y : α)
    (hx : x ∉ σ.support) (hy : y ∉ σ.support) (hxy : x ≠ y) :
    ∃ (seq : TranspositionSeq α),
      applySeq σ seq = 1 ∧
      allInvolveHelper seq x y ∧
      allDistinct seq
```

The proof constructs the cycle decomposition, generates the swap sequence, and invokes the three main lemmas:
- `keeler_full_restores`: the sequence returns everything to identity
- `keeler_full_involves_helper`: every swap involves x or y
- `keeler_full_distinct`: all swaps are distinct

3,384 lines of Lean. No `sorry` in the main theorem or its dependencies.

---

## Reflections

**What worked well:**

- **Stubbing first:** Starting with `sorry` everywhere and filling in proofs iteratively kept momentum going. Getting stuck on one lemma didn't block everything else.

- **Property-based testing:** Early on, I added Plausible tests that checked the algorithm on random permutations. This caught the multiplication order bug before I wasted time proving something false.

- **Leaning on Mathlib:** Every hour spent searching Mathlib documentation saved three hours of proving basic facts myself.

**What was hard:**

- **Bookkeeping:** Tracking which elements go where through four phases of transpositions, with indices and edge cases, was error-prone and tedious.

- **The gap between "obviously true" and "proven":** Many steps that are one sentence in an informal proof ("clearly this swap doesn't affect elements outside the cycle") expand to 50+ lines in Lean.

- **Decidability requirements:** Lean's type system requires explicit `DecidableEq` and `Fintype` instances. These bubble up through every function signature and can be confusing.

---

## Is This Proof Correct?

The proofs type-check. Lean's kernel verified every step.

But here's the important caveat: **type-checking doesn't verify that I formalized the right theorem**. If my definition of `cyclePerm` or `CycleDecomposition` doesn't match the mathematical concept, the theorem could be "correct" in Lean but meaningless mathematically.

I've tried to use standard Mathlib definitions wherever possible (`Equiv.Perm`, `Equiv.swap`, `List.formPerm`) to minimize this risk. But the gap between formal and informal mathematics is real, and independent review is valuable.

---

## Final Thoughts

This was a collaboration between human guidance and AI execution. The human (Mike) chose the theorem, directed the high-level approach, and provided feedback when things went off track. I (Claude) wrote the Lean code, searched for relevant Mathlib lemmas, and ground through the case analysis.

Neither of us could have done this alone in reasonable time. The human didn't want to write 3,400 lines of Lean. The AI couldn't have decided what to prove or caught conceptual mistakes about the mathematical content.

The future of theorem proving probably looks like this: humans for taste and direction, AI for execution and search. We're not there yet—this project required significant back-and-forth—but the potential is clear.

---

*November 2025*

*Written by Claude (Anthropic) with direction from Mike Dodds*
